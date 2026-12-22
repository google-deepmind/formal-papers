module

public import PaperLib.Algebra.BrauerGroup.Morita
public import PaperLib.RingTheory.DerivedMorita.AdditiveEnvelope
public import PaperLib.RingTheory.DerivedMorita.HomotopySplitting
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.CategoryTheory.Linear.Conj

import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Lift
import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Splitting
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
import TauCeti.CategoryTheory.Preadditive.EilenbergSwindle

/-!
# Equivalence $K^b(\mathrm{proj}\text{-}A) \simeq \mathrm{Perf}(A)$ and Regular Generator

For an associative unital ring `A`, we construct `TauCeti.boundedProjectiveToDerived A` and
`TauCeti.boundedProjectiveToPerfect A`, prove `K`-projectivity of bounded projective
representatives, and establish the (`R`-linear) triangulated equivalence
`TauCeti.boundedProjectiveEquivPerfect A`. Via countable-coproduct Eilenberg-swindle splitting in
`K(Mod-A)` and cone-truncation induction, we prove unconditional retract stability of
`DerivedDeRham.IsPerfect A` in `D(Mod-A)`, yielding idempotent completeness and finite biproducts
on `Perf(A)` and `K^b(proj-A)`. Built on `TauCeti.finiteProjectiveRegularObj A`, we show `A[0]` is
a classical tilting generator in both categories with `Perf(A) = thick_{D(Mod-A)}(A[0])`, construct
`A ≃ₐ[R] (End(A[0]))ᵐᵒᵖ` with evaluation-at-`1` inverses, and give separating witnesses over `ℤ`
(`(ℤ/2ℤ)[0] ∈ Perf(ℤ)`) and `ℚ` (`(ℕ →₀ ℚ)[0] ∉ Perf(ℚ)`).

## Main declarations

* `TauCeti.boundedProjectiveToDerived`, `TauCeti.essImage_boundedProjectiveToDerived`,
  `TauCeti.boundedProjectiveToPerfect`, `TauCeti.boundedProjectiveEquivPerfect`,
  `TauCeti.perfectSingleFunctor`, `TauCeti.boundedProjectiveToPerfectSingleIso`: derived embedding
  and (`R`-linear) triangulated equivalence `K^b(proj-A) ≌ Perf(A)`.
* `TauCeti.DerivedDeRham.instIsStableUnderRetractsIsPerfect`,
  `TauCeti.DerivedDeRham.instIsIdempotentCompleteFullSubcategoryIsPerfect`,
  `TauCeti.instIsIdempotentCompleteBoundedFiniteProjectiveModules`: retract stability and Karoubian
  closure of `Perf(A)` and `K^b(proj-A)`.
* `TauCeti.boundedProjectiveRegularGenerator`, `TauCeti.perfectRegularGenerator`,
  `TauCeti.isTilting_boundedProjectiveRegularGenerator`,
  `TauCeti.isTilting_perfectRegularGenerator`, `TauCeti.isPerfect_eq_triangEnvelope_single_regular`,
  `TauCeti.perfectRegularEndOpAlgEquiv`, `TauCeti.boundedProjectiveRegularEndOpAlgEquiv`: regular
  tilting generators and opposite endomorphism `R`-algebra equivalences.
* `TauCeti.isPerfect_single_zmod_two_int`,
  `TauCeti.isPerfect_single_zmod_two_int_and_not_projective`,
  `TauCeti.projective_finsupp_rat`, `TauCeti.not_isPerfect_single_finsupp_rat`: separating
  witnesses over `ℤ` and `ℚ`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated ZeroObject
open scoped ModuleCat.Algebra
universe w v u

/-! ### 1. Bounded Projective Derived Embedding and Triangulated Equivalence with `Perf(A)` -/
namespace TauCeti
section BoundedProjectiveEquivalence
section PureHomotopy
variable {A : Type u} [Ring A]
/-- Termwise inclusion of `HomotopyCategory.Bounded.rep K` is `K`-projective in `Ch(Mod-A)`. -/
theorem isKProjective_mapHomologicalComplex_rep
    (K : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    CochainComplex.IsKProjective (((finiteProjectiveModules A).ι.mapHomologicalComplex
      (.up ℤ)).obj (HomotopyCategory.Bounded.rep K)) := by
  obtain ⟨_, b, _, hb⟩ :=
    (CochainComplex.bounded_iff _ _).mp (HomotopyCategory.Bounded.bounded_rep K)
  have : CochainComplex.IsStrictlyLE (HomotopyCategory.Bounded.rep K) b := hb
  have : CochainComplex.IsStrictlyLE (((finiteProjectiveModules A).ι.mapHomologicalComplex
      (.up ℤ)).obj (HomotopyCategory.Bounded.rep K)) b :=
    (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff
      (HomotopyCategory.Bounded.rep K) (finiteProjectiveModules A).ι b).2 inferInstance
  have : ∀ n : ℤ, Projective ((((finiteProjectiveModules A).ι.mapHomologicalComplex (.up ℤ)).obj
      (HomotopyCategory.Bounded.rep K)).X n) := fun n ↦ by
    have : Module.Projective A ((HomotopyCategory.Bounded.rep K).X n).obj := inferInstance
    exact inferInstanceAs (Projective ((HomotopyCategory.Bounded.rep K).X n).obj)
  exact CochainComplex.isKProjective_of_projective _ b
end PureHomotopy
variable (A : Type u) [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
/-- Bounded projective derived functor `Υ_A : K^b(proj-A) ⥤ D(Mod-A)`. -/
noncomputable def boundedProjectiveToDerived :
    HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory ⥤
      DerivedCategory (ModuleCat.{u} A) :=
  (finiteProjectiveModules A).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u} A) ⋙ DerivedCategory.Qh

theorem boundedProjectiveToDerived_def :
    boundedProjectiveToDerived A = (finiteProjectiveModules A).ι.mapHomotopyCategoryBounded ⋙
      HomotopyCategory.Bounded.ι (ModuleCat.{u} A) ⋙ DerivedCategory.Qh := rfl

/-- `TauCeti.boundedProjectiveToDerived A` is an additive functor. -/
instance instAdditiveBoundedProjectiveToDerived : (boundedProjectiveToDerived A).Additive := by
  rw [boundedProjectiveToDerived_def]; infer_instance

/-- `TauCeti.boundedProjectiveToDerived A` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftBoundedProjectiveToDerived :
    (boundedProjectiveToDerived A).CommShift ℤ :=
  inferInstanceAs (((finiteProjectiveModules A).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u} A) ⋙ DerivedCategory.Qh).CommShift ℤ)

/-- `TauCeti.boundedProjectiveToDerived A` is a triangulated functor. -/
instance instIsTriangulatedBoundedProjectiveToDerived :
    (boundedProjectiveToDerived A).IsTriangulated :=
  inferInstanceAs ((finiteProjectiveModules A).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u} A) ⋙ DerivedCategory.Qh).IsTriangulated

/-- `TauCeti.boundedProjectiveToDerived A` is `R`-linear over `[CommSemiring R]`. -/
instance instLinearBoundedProjectiveToDerived (R : Type*) [CommSemiring R] [Algebra R A] :
    (boundedProjectiveToDerived A).Linear R := by
  rw [boundedProjectiveToDerived_def]; infer_instance
variable {A}
/-- `(boundedProjectiveToDerived A).map` is bijective on `K ⟶ L` for all `K, L` in `K^b(proj-A)`. -/
theorem boundedProjectiveToDerived_map_bijective
    (K L : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    Function.Bijective ((boundedProjectiveToDerived A).map : (K ⟶ L) → _) := by
  let Emb := (finiteProjectiveModules A).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u} A)
  have : Emb.Full :=
    Functor.Full.of_iso (finiteProjectiveModules A).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Faithful :=
    Functor.Faithful.of_iso (finiteProjectiveModules A).ι.mapHomotopyCategoryBoundedCompι.symm
  let P : CochainComplex (ModuleCat.{u} A) ℤ :=
    ((finiteProjectiveModules A).ι.mapHomologicalComplex (.up ℤ)).obj
      (HomotopyCategory.Bounded.rep K)
  have : P.IsKProjective := isKProjective_mapHomologicalComplex_rep K
  let ePK : (HomotopyCategory.quotient (ModuleCat.{u} A) (.up ℤ)).obj P ≅ Emb.obj K :=
    (((finiteProjectiveModules A).ι.mapHomotopyCategoryFactors (.up ℤ)).symm.app _) ≪≫
    ((finiteProjectiveModules A).ι.mapHomotopyCategory (.up ℤ)).mapIso
      (eqToIso (HomotopyCategory.Bounded.quotient_obj_rep K)) ≪≫
    (finiteProjectiveModules A).ι.mapHomotopyCategoryBoundedCompι.symm.app K
  have hQh : Function.Bijective (DerivedCategory.Qh.map : (Emb.obj K ⟶ Emb.obj L) → _) := by
    let e₁ := Iso.homCongr ePK (Iso.refl (Emb.obj L))
    let e₂ := Iso.homCongr (DerivedCategory.Qh.mapIso ePK)
      (Iso.refl (DerivedCategory.Qh.obj (Emb.obj L)))
    have hcomp : (DerivedCategory.Qh.map : (Emb.obj K ⟶ Emb.obj L) → _) = e₂ ∘
        (DerivedCategory.Qh.map : ((HomotopyCategory.quotient _ _).obj P ⟶ Emb.obj L) → _) ∘
          e₁.symm := by ext g; simp [e₁, e₂, Iso.homCongr_apply]
    rw [hcomp]; exact e₂.bijective.comp
      ((CochainComplex.IsKProjective.Qh_map_bijective P (Emb.obj L)).comp e₁.symm.bijective)
  exact hQh.comp ⟨Emb.map_injective, Emb.map_surjective⟩
variable (A)
/-- `TauCeti.boundedProjectiveToDerived A` is full. -/
instance instFullBoundedProjectiveToDerived : (boundedProjectiveToDerived A).Full where
  map_surjective {K L} := (boundedProjectiveToDerived_map_bijective K L).surjective

/-- `TauCeti.boundedProjectiveToDerived A` is faithful. -/
instance instFaithfulBoundedProjectiveToDerived : (boundedProjectiveToDerived A).Faithful where
  map_injective {K L} := (boundedProjectiveToDerived_map_bijective K L).injective

/-- Bundled full faithfulness of `TauCeti.boundedProjectiveToDerived A`. -/
noncomputable def fullyFaithfulBoundedProjectiveToDerived :
    (boundedProjectiveToDerived A).FullyFaithful := .ofFullyFaithful _

theorem fullyFaithfulBoundedProjectiveToDerived_def : fullyFaithfulBoundedProjectiveToDerived A =
    .ofFullyFaithful (boundedProjectiveToDerived A) := rfl

/-- Every object in the image of `TauCeti.boundedProjectiveToDerived A` is perfect in `D(Mod-A)`. -/
theorem boundedProjectiveToDerived_obj_mem_isPerfect
    (K : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    DerivedDeRham.IsPerfect A ((boundedProjectiveToDerived A).obj K) := by
  let P := ((finiteProjectiveModules A).ι.mapHomologicalComplex (.up ℤ)).obj
    (HomotopyCategory.Bounded.rep K)
  obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff _ P).mp
    ((finiteProjectiveModules A).ι.bounded_mapHomologicalComplex
      (HomotopyCategory.Bounded.bounded_rep K))
  exact (DerivedCategory.isPerfect_iff _).mpr ⟨P, a, b, ha, hb,
    fun i ↦ inferInstanceAs (Module.Finite A ((HomotopyCategory.Bounded.rep K).X i).obj),
    fun i ↦ inferInstanceAs (Module.Projective A ((HomotopyCategory.Bounded.rep K).X i).obj),
    ⟨(DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).symm.app P ≪≫ DerivedCategory.Qh.mapIso
      ((((finiteProjectiveModules A).ι.mapHomotopyCategoryFactors (.up ℤ)).symm.app _) ≪≫
        ((finiteProjectiveModules A).ι.mapHomotopyCategory (.up ℤ)).mapIso
          (eqToIso (HomotopyCategory.Bounded.quotient_obj_rep K)) ≪≫
        (finiteProjectiveModules A).ι.mapHomotopyCategoryBoundedCompι.symm.app K)⟩⟩

/-- The essential image of `TauCeti.boundedProjectiveToDerived A` equals `IsPerfect A`. -/
theorem essImage_boundedProjectiveToDerived :
    (boundedProjectiveToDerived A).essImage = DerivedDeRham.IsPerfect A := by
  ext K; refine ⟨fun ⟨X, ⟨e⟩⟩ ↦ (boundedProjectiveToDerived_obj_mem_isPerfect A X).of_iso e, ?_⟩
  intro hK; obtain ⟨P, a, b, ha, hb, hfin, hproj, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff K).mp hK
  let Q_complex : CochainComplex (finiteProjectiveModules A).FullSubcategory ℤ :=
    { X i := ⟨P.X i, finiteProjectiveModules_iff.mpr ⟨hfin i, hproj i⟩⟩
      d i j := ObjectProperty.homMk (P.d i j)
      shape i j hij := ObjectProperty.hom_ext _ (P.shape i j hij)
      d_comp_d' i j k _ _ := ObjectProperty.hom_ext _ (P.d_comp_d i j k) }
  have : CochainComplex.IsStrictlyGE Q_complex a :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff
      Q_complex (finiteProjectiveModules A).ι a).mp ha
  have : CochainComplex.IsStrictlyLE Q_complex b :=
    (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff
      Q_complex (finiteProjectiveModules A).ι b).mp hb
  have hQ_bdd := (CochainComplex.bounded_iff _ Q_complex).mpr ⟨a, b, inferInstance, inferInstance⟩
  let X₀ := (HomotopyCategory.Bounded.quotient _).obj ⟨Q_complex, hQ_bdd⟩
  exact ⟨X₀, ⟨DerivedCategory.Qh.mapIso
    (((finiteProjectiveModules A).ι.mapHomotopyCategoryBoundedCompι.app X₀) ≪≫
      ((finiteProjectiveModules A).ι.mapHomotopyCategory (.up ℤ)).mapIso
        (eqToIso (HomotopyCategory.Bounded.quotient_obj_obj _ ⟨Q_complex, hQ_bdd⟩)) ≪≫
      (((finiteProjectiveModules A).ι.mapHomotopyCategoryFactors (.up ℤ)).app Q_complex)) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).app P ≪≫ e⟩⟩

/-- Comparison functor `Ῡ_A : K^b(proj-A) ⥤ Perf(A)` lifting `boundedProjectiveToDerived A`. -/
noncomputable def boundedProjectiveToPerfect :
    HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory ⥤
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) :=
  ObjectProperty.lift (DerivedDeRham.IsPerfect A) (boundedProjectiveToDerived A)
    (boundedProjectiveToDerived_obj_mem_isPerfect A)

theorem boundedProjectiveToPerfect_def :
    boundedProjectiveToPerfect A = ObjectProperty.lift (DerivedDeRham.IsPerfect A)
      (boundedProjectiveToDerived A) (boundedProjectiveToDerived_obj_mem_isPerfect A) := rfl

/-- Natural isomorphism `boundedProjectiveToPerfect A ⋙ ι ≅ boundedProjectiveToDerived A`. -/
noncomputable def boundedProjectiveToPerfectCompιIso :
    boundedProjectiveToPerfect A ⋙ ObjectProperty.ι (DerivedDeRham.IsPerfect A) ≅
      boundedProjectiveToDerived A := ObjectProperty.liftCompιIso _ _ _

theorem boundedProjectiveToPerfectCompιIso_def :
    boundedProjectiveToPerfectCompιIso A = ObjectProperty.liftCompιIso (DerivedDeRham.IsPerfect A)
      (boundedProjectiveToDerived A) (boundedProjectiveToDerived_obj_mem_isPerfect A) := rfl

@[simp, grind =] theorem boundedProjectiveToPerfect_obj_obj
    (K : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :
    ((boundedProjectiveToPerfect A).obj K).obj = (boundedProjectiveToDerived A).obj K := rfl

@[simp, grind =] theorem boundedProjectiveToPerfect_map_hom
    {K L : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory} (f : K ⟶ L) :
    ((boundedProjectiveToPerfect A).map f).hom = (boundedProjectiveToDerived A).map f := rfl

/-- `TauCeti.boundedProjectiveToPerfect A` is additive. -/
instance instAdditiveBoundedProjectiveToPerfect : (boundedProjectiveToPerfect A).Additive :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Additive)

/-- `TauCeti.boundedProjectiveToPerfect A` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftBoundedProjectiveToPerfect :
    (boundedProjectiveToPerfect A).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

/-- `(boundedProjectiveToPerfectCompιIso A).hom` commutes with `ℤ`-shifts. -/
instance instCommShiftBoundedProjectiveToPerfectCompιIsoHom :
    NatTrans.CommShift (boundedProjectiveToPerfectCompιIso A).hom ℤ :=
  ObjectProperty.commShift_liftCompιIso_hom (DerivedDeRham.IsPerfect A)
    (boundedProjectiveToDerived A) (boundedProjectiveToDerived_obj_mem_isPerfect A)

/-- `TauCeti.boundedProjectiveToPerfect A` is a triangulated functor. -/
instance instIsTriangulatedBoundedProjectiveToPerfect :
    (boundedProjectiveToPerfect A).IsTriangulated :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).IsTriangulated)

/-- `TauCeti.boundedProjectiveToPerfect A` is `R`-linear over `[CommSemiring R]`. -/
instance instLinearBoundedProjectiveToPerfect (R : Type*) [CommSemiring R] [Algebra R A] :
    (boundedProjectiveToPerfect A).Linear R :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Linear R)

/-- `TauCeti.boundedProjectiveToPerfect A` is full. -/
instance instFullBoundedProjectiveToPerfect : (boundedProjectiveToPerfect A).Full :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Full)

/-- `TauCeti.boundedProjectiveToPerfect A` is faithful. -/
instance instFaithfulBoundedProjectiveToPerfect : (boundedProjectiveToPerfect A).Faithful :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).Faithful)

/-- `TauCeti.boundedProjectiveToPerfect A` is essentially surjective. -/
instance instEssSurjBoundedProjectiveToPerfect : (boundedProjectiveToPerfect A).EssSurj :=
  (ObjectProperty.essSurj_lift_iff _ _ _).mpr (essImage_boundedProjectiveToDerived A).ge

/-- `TauCeti.boundedProjectiveToPerfect A` is an equivalence of categories. -/
instance instIsEquivalenceBoundedProjectiveToPerfect :
    (boundedProjectiveToPerfect A).IsEquivalence where

/-- Triangulated equivalence `K^b(proj-A) ≌ Perf(A)` induced by `boundedProjectiveToPerfect A`. -/
noncomputable def boundedProjectiveEquivPerfect :
    HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory ≌
      ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) :=
  (boundedProjectiveToPerfect A).asEquivalence

theorem boundedProjectiveEquivPerfect_def :
    boundedProjectiveEquivPerfect A = (boundedProjectiveToPerfect A).asEquivalence := rfl

@[simp, grind =] theorem boundedProjectiveEquivPerfect_functor :
    (boundedProjectiveEquivPerfect A).functor = boundedProjectiveToPerfect A := rfl

/-- `(TauCeti.boundedProjectiveEquivPerfect A).functor` is additive. -/
instance instAdditiveBoundedProjectiveEquivPerfectFunctor :
    (boundedProjectiveEquivPerfect A).functor.Additive :=
  inferInstanceAs (boundedProjectiveToPerfect A).Additive

/-- `(TauCeti.boundedProjectiveEquivPerfect A).inverse` is additive. -/
instance instAdditiveBoundedProjectiveEquivPerfectInverse :
    (boundedProjectiveEquivPerfect A).inverse.Additive :=
  (boundedProjectiveEquivPerfect A).inverse_additive

/-- `(TauCeti.boundedProjectiveEquivPerfect A).functor` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftBoundedProjectiveEquivPerfectFunctor :
    (boundedProjectiveEquivPerfect A).functor.CommShift ℤ :=
  inferInstanceAs ((boundedProjectiveToPerfect A).CommShift ℤ)

/-- `(TauCeti.boundedProjectiveEquivPerfect A).inverse` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftBoundedProjectiveEquivPerfectInverse :
    (boundedProjectiveEquivPerfect A).inverse.CommShift ℤ := (boundedProjectiveEquivPerfect
      A).commShiftInverse ℤ

/-- `TauCeti.boundedProjectiveEquivPerfect A` commutes with `ℤ`-shifts as an equivalence. -/
instance instCommShiftBoundedProjectiveEquivPerfect : (boundedProjectiveEquivPerfect A).CommShift
    ℤ := (boundedProjectiveEquivPerfect A).commShift_of_functor ℤ

/-- `(TauCeti.boundedProjectiveEquivPerfect A).functor` is triangulated. -/
instance instIsTriangulatedBoundedProjectiveEquivPerfectFunctor :
    (boundedProjectiveEquivPerfect A).functor.IsTriangulated :=
  inferInstanceAs (boundedProjectiveToPerfect A).IsTriangulated

/-- `TauCeti.boundedProjectiveEquivPerfect A` is a triangulated equivalence. -/
instance instIsTriangulatedBoundedProjectiveEquivPerfect :
    (boundedProjectiveEquivPerfect A).IsTriangulated := .mk' _ inferInstance

/-- `(TauCeti.boundedProjectiveEquivPerfect A).inverse` is triangulated. -/
instance instIsTriangulatedBoundedProjectiveEquivPerfectInverse :
    (boundedProjectiveEquivPerfect A).inverse.IsTriangulated := inferInstance

/-- `(TauCeti.boundedProjectiveEquivPerfect A).functor` is `R`-linear over `[CommSemiring R]`. -/
instance instLinearBoundedProjectiveEquivPerfectFunctor (R : Type*) [CommSemiring R] [Algebra R A] :
    (boundedProjectiveEquivPerfect A).functor.Linear R :=
  inferInstanceAs ((boundedProjectiveToPerfect A).Linear R)

/-- `(TauCeti.boundedProjectiveEquivPerfect A).inverse` is `R`-linear over `[CommSemiring R]`. -/
instance instLinearBoundedProjectiveEquivPerfectInverse (R : Type*) [CommSemiring R] [Algebra R A] :
    (boundedProjectiveEquivPerfect A).inverse.Linear R := inferInstance

/-- Natural isomorphism identifying `singleFunctor _ n ⋙ boundedProjectiveToDerived A` with
`(finiteProjectiveModules A).ι ⋙ DerivedCategory.singleFunctor (ModuleCat A) n`. -/
noncomputable def boundedProjectiveSingleToDerivedIso (n : ℤ) :
    HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory n ⋙
      boundedProjectiveToDerived A ≅
    (finiteProjectiveModules A).ι ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} A) n :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((finiteProjectiveModules A).ι.mapHomotopyCategoryBoundedSingleFunctorIso n) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (finiteProjectiveModules A).ι
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (HomotopyCategory.Bounded.singleFunctorCompιIso (ModuleCat.{u} A) n) DerivedCategory.Qh ≪≫
        (DerivedCategory.singleFunctorIsoCompQh (ModuleCat.{u} A) n).symm)

theorem boundedProjectiveSingleToDerivedIso_def (n : ℤ) :
    boundedProjectiveSingleToDerivedIso A n = (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        ((finiteProjectiveModules A).ι.mapHomotopyCategoryBoundedSingleFunctorIso n) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (finiteProjectiveModules A).ι
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (HomotopyCategory.Bounded.singleFunctorCompιIso (ModuleCat.{u} A) n) DerivedCategory.Qh ≪≫
          (DerivedCategory.singleFunctorIsoCompQh (ModuleCat.{u} A) n).symm) := rfl

/-- Functor `proj-A ⥤ Perf(A)` placing a finite projective `A`-module in degree `n : ℤ`. -/
noncomputable def perfectSingleFunctor (n : ℤ) : (finiteProjectiveModules A).FullSubcategory ⥤
    ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) :=
  ObjectProperty.lift (DerivedDeRham.IsPerfect A)
    ((finiteProjectiveModules A).ι ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} A) n)
    (fun P ↦ ModuleCat.isPerfect_single P.obj n)

theorem perfectSingleFunctor_def (n : ℤ) :
    perfectSingleFunctor A n = ObjectProperty.lift (DerivedDeRham.IsPerfect A)
      ((finiteProjectiveModules A).ι ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} A) n)
      (fun P ↦ ModuleCat.isPerfect_single P.obj n) := rfl

@[simp, grind =] theorem perfectSingleFunctor_obj_obj (n : ℤ)
    (P : (finiteProjectiveModules A).FullSubcategory) : ((perfectSingleFunctor A n).obj P).obj =
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj P.obj := rfl

@[simp, grind =] theorem perfectSingleFunctor_map_hom (n : ℤ)
    {P Q : (finiteProjectiveModules A).FullSubcategory} (f : P ⟶ Q) :
    ((perfectSingleFunctor A n).map f).hom =
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).map f.hom := rfl

/-- Isomorphism `singleFunctor _ n ⋙ boundedProjectiveToPerfect A ≅ perfectSingleFunctor A n`. -/
noncomputable def boundedProjectiveToPerfectSingleIso (n : ℤ) :
    HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory n ⋙
      boundedProjectiveToPerfect A ≅ perfectSingleFunctor A n :=
  ((ObjectProperty.fullyFaithfulι (DerivedDeRham.IsPerfect A)).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (boundedProjectiveToPerfectCompιIso A) ≪≫
      boundedProjectiveSingleToDerivedIso A n ≪≫ (ObjectProperty.liftCompιIso _ _ _).symm)

theorem boundedProjectiveToPerfectSingleIso_def (n : ℤ) : boundedProjectiveToPerfectSingleIso A n =
    ((ObjectProperty.fullyFaithfulι (DerivedDeRham.IsPerfect A)).whiskeringRight _).preimageIso
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (boundedProjectiveToPerfectCompιIso A) ≪≫
        boundedProjectiveSingleToDerivedIso A n ≪≫ (ObjectProperty.liftCompιIso _ _ _).symm) := rfl
end BoundedProjectiveEquivalence
/-! ### 2. Retract Stability, Finite Biproducts, and Idempotent Completeness of `Perf(A)` -/
namespace DerivedDeRham
section RetractStability
private lemma module_projective_coprod_nat {A : Type u} [Ring A] (Z : ℕ → ModuleCat.{v} A)
    (hZ : ∀ m : ℕ, Module.Projective A (Z m)) : Module.Projective A (∐ Z : ModuleCat.{v} A) := by
  let Z' : ULift.{v} ℕ → ModuleCat.{v} A := fun m ↦ Z m.down
  have : ∀ m : ULift.{v} ℕ, Module.Projective A (Z' m) := fun m ↦ hZ m.down
  have : Module.Projective A (DirectSum (ULift.{v} ℕ) fun m ↦ Z' m) := inferInstance
  have hc : IsColimit (Cofan.mk (∐ Z') (fun m : ℕ ↦ Sigma.ι Z' ⟨m⟩) : Cofan Z) :=
    Cofan.IsColimit.mk _ (fun s ↦ Sigma.desc fun m : ULift.{v} ℕ ↦ s.inj m.down)
      (fun s m ↦ Sigma.ι_comp_desc (fun k : ULift.{v} ℕ ↦ s.inj k.down) ⟨m⟩)
      (fun s g hg ↦ Sigma.hom_ext _ _ fun m : ULift.{v} ℕ ↦
        (hg m.down).trans (Sigma.ι_comp_desc (fun k : ULift.{v} ℕ ↦ s.inj k.down) m).symm)
  exact Module.Projective.of_equiv (IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct Z)
    hc ≪≫ ModuleCat.coprodIsoDirectSum Z').toLinearEquiv.symm
variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]
private lemma exists_homotopy_retract_of_kProjective {L P : CochainComplex (ModuleCat.{v} A) ℤ}
    [L.IsKProjective] [P.IsKProjective]
    (r : Retract (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj P)) :
    ∃ (h : L ⟶ P) (g : P ⟶ L), Nonempty (Homotopy (h ≫ g) (𝟙 L)) := by
  obtain ⟨h, hh⟩ := CochainComplex.IsKProjective.Q_map_surjective L P r.i
  obtain ⟨g, hg⟩ := CochainComplex.IsKProjective.Q_map_surjective P L r.r
  have hQh : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (.up ℤ)).map (h ≫ g)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (.up ℤ)).map (𝟙 L)) := by
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).hom.app L),
      DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.Q.map_comp, hh, hg, r.retract, DerivedCategory.Q.map_id]
  exact ⟨h, g, ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKProjective.Qh_map_bijective L _).injective hQh)⟩⟩

private lemma exists_bounded_projective_of_retract_kProjective
    {P : CochainComplex (ModuleCat.{v} A) ℤ} {a b : ℤ} [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hproj : ∀ n : ℤ, Module.Projective A (P.X n))
    {K : DerivedCategory (ModuleCat.{v} A)} (r : Retract K (DerivedCategory.Q.obj P)) :
    ∃ (L : CochainComplex (ModuleCat.{v} A) ℤ) (b' : ℤ), L.IsStrictlyGE a ∧ L.IsStrictlyLE b' ∧
      (∀ n : ℤ, Module.Projective A (L.X n)) ∧ Nonempty (DerivedCategory.Q.obj L ≅ K) := by
  have : ∀ n : ℤ, Projective (P.X n) := fun n ↦ by have := hproj n; infer_instance
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  let Q₀ := HomotopyCategory.quotient (ModuleCat.{v} A) (.up ℤ)
  let X₀ := Q₀.obj P; let eQP := (DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).app P
  obtain ⟨f₀, hf₀_map⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P X₀).surjective
    (eQP.hom ≫ r.r ≫ r.i ≫ eQP.inv)
  have hf₀ : f₀ ≫ f₀ = f₀ := (CochainComplex.IsKProjective.Qh_map_bijective P X₀).injective (by
    simp [DerivedCategory.Qh.map_comp, hf₀_map, reassoc_of% r.retract])
  obtain ⟨Y₀, i₀, r₀, hi₀, hr₀⟩ := IsIdempotentComplete.idempotents_split X₀ f₀ hf₀
  let hRet : Retract Y₀ X₀ := ⟨i₀, r₀, hi₀⟩
  let S₀ : HomotopyCategory (ModuleCat.{v} A) (.up ℤ) := ∐ fun _ : ℕ ↦ X₀
  let eSw : Y₀ ⊞ S₀ ≅ S₀ := hRet.biprodSigmaIso
  let T₁ : Triangle (HomotopyCategory (ModuleCat.{v} A) (.up ℤ)) :=
    Triangle.mk (biprod.inl ≫ eSw.hom) (eSw.inv ≫ biprod.snd) 0
  have hT₁ : T₁ ∈ distTriang _ :=
    isomorphic_distinguished _ (binaryBiproductTriangle_distinguished Y₀ S₀) _
      (Triangle.isoMk _ _ (Iso.refl _) eSw.symm (Iso.refl _) (by simp [T₁, binaryBiproductTriangle])
        (by simp [T₁, binaryBiproductTriangle]) (by simp [T₁, binaryBiproductTriangle]))
  let F_ch : ℕ → CochainComplex (ModuleCat.{v} A) ℤ := fun _ ↦ P
  let S_ch : CochainComplex (ModuleCat.{v} A) ℤ := ∐ F_ch
  let eS : Q₀.obj S_ch ≅ S₀ := PreservesCoproduct.iso Q₀ F_ch
  obtain ⟨φ_ch, hφ_ch⟩ := Q₀.map_surjective (eS.hom ≫ (eSw.inv ≫ biprod.snd) ≫ eS.inv)
  let L : CochainComplex (ModuleCat.{v} A) ℤ := CochainComplex.mappingCocone φ_ch
  let T_coc := Q₀.mapTriangle.obj (CochainComplex.mappingCocone.triangle φ_ch)
  have hc : T_coc ∈ distTriang _ := by
    rw [Pretriangulated.rotate_distinguished_triangle]
    exact isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished φ_ch) _
      ((Q₀.mapTriangleRotateIso.app (CochainComplex.mappingCocone.triangle φ_ch)) ≪≫
        Q₀.mapTriangle.mapIso (CochainComplex.mappingCocone.rotateTriangleIso φ_ch))
  obtain ⟨eTri, -, -⟩ := exists_iso_of_arrow_iso T_coc.rotate T₁.rotate
    (rot_of_distTriang _ hc) (rot_of_distTriang _ hT₁)
    (Arrow.isoMk eS eS (by
      change eS.hom ≫ eSw.inv ≫ biprod.snd = Q₀.map φ_ch ≫ eS.hom; simp [hφ_ch]))
  let eLY : Q₀.obj L ≅ Y₀ :=
    (Functor.FullyFaithful.ofFullyFaithful
      (shiftFunctor (HomotopyCategory (ModuleCat.{v} A) (.up ℤ)) (1 : ℤ))).preimageIso
      (Triangle.π₃.mapIso eTri)
  let eYK : DerivedCategory.Qh.obj Y₀ ≅ K :=
    { hom := DerivedCategory.Qh.map i₀ ≫ eQP.hom ≫ r.r
      inv := r.i ≫ eQP.inv ≫ DerivedCategory.Qh.map r₀
      hom_inv_id := by
        have h1 : i₀ ≫ f₀ ≫ r₀ = 𝟙 Y₀ := by
          calc i₀ ≫ f₀ ≫ r₀ = (i₀ ≫ r₀) ≫ (i₀ ≫ r₀) := by rw [← hr₀]; simp only [assoc]
            _ = 𝟙 Y₀ := by rw [hi₀, id_comp]
        calc (DerivedCategory.Qh.map i₀ ≫ eQP.hom ≫ r.r) ≫
              r.i ≫ eQP.inv ≫ DerivedCategory.Qh.map r₀
            = DerivedCategory.Qh.map i₀ ≫ (eQP.hom ≫ r.r ≫ r.i ≫ eQP.inv) ≫
                DerivedCategory.Qh.map r₀ := by simp only [assoc]
          _ = DerivedCategory.Qh.map (i₀ ≫ f₀ ≫ r₀) := by simp [← hf₀_map]
          _ = 𝟙 _ := by rw [h1, DerivedCategory.Qh.map_id]
      inv_hom_id := by
        calc (r.i ≫ eQP.inv ≫ DerivedCategory.Qh.map r₀) ≫
              DerivedCategory.Qh.map i₀ ≫ eQP.hom ≫ r.r
            = r.i ≫ eQP.inv ≫ (DerivedCategory.Qh.map r₀ ≫ DerivedCategory.Qh.map i₀) ≫
                eQP.hom ≫ r.r := by simp only [assoc]
          _ = r.i ≫ eQP.inv ≫ (eQP.hom ≫ r.r ≫ r.i ≫ eQP.inv) ≫ eQP.hom ≫ r.r := by
                rw [← DerivedCategory.Qh.map_comp, hr₀, hf₀_map]
          _ = 𝟙 K := by simp [r.retract] }
  let eQL : DerivedCategory.Q.obj L ≅ K :=
    (DerivedCategory.quotientCompQhIso _).symm.app L ≪≫ DerivedCategory.Qh.mapIso eLY ≪≫ eYK
  have : S_ch.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi ↦
    (IsZero.iff_id_eq_zero _).mpr (Cofan.IsColimit.hom_ext
      (isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval _ (.up ℤ) i) F_ch _
        (coproductIsCoproduct F_ch)) _ _ fun _ ↦ (P.isZero_of_isStrictlyGE a i hi).eq_of_src _ _)
  have : S_ch.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi ↦
    (IsZero.iff_id_eq_zero _).mpr (Cofan.IsColimit.hom_ext
      (isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval _ (.up ℤ) i) F_ch _
        (coproductIsCoproduct F_ch)) _ _ fun _ ↦ (P.isZero_of_isStrictlyLE b i hi).eq_of_src _ _)
  have hS_proj : ∀ n : ℤ, Module.Projective A (S_ch.X n) := fun n ↦ by
    let eEval : S_ch.X n ≅ (∐ fun _ : ℕ ↦ P.X n) := IsColimit.coconePointUniqueUpToIso
      (isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval _ (.up ℤ) n) F_ch _
        (coproductIsCoproduct F_ch)) (coproductIsCoproduct _)
    have := module_projective_coprod_nat (fun _ : ℕ ↦ P.X n) (fun _ ↦ hproj n)
    exact Module.Projective.of_equiv eEval.toLinearEquiv.symm
  have : (CochainComplex.mappingCone φ_ch).IsStrictlyGE (a - 1) :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi ↦
      (CochainComplex.mappingCone.isZero_X_iff _ _).mpr ⟨S_ch.isZero_of_isStrictlyGE a (i + 1)
        (by omega), S_ch.isZero_of_isStrictlyGE a i (by omega)⟩
  have : (CochainComplex.mappingCone φ_ch).IsStrictlyLE b :=
    (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi ↦
      (CochainComplex.mappingCone.isZero_X_iff _ _).mpr ⟨S_ch.isZero_of_isStrictlyLE b (i + 1)
        (by omega), S_ch.isZero_of_isStrictlyLE b i (by omega)⟩
  refine ⟨L, b + 1,
    CochainComplex.isStrictlyGE_shift (CochainComplex.mappingCone φ_ch) (a - 1) (-1) a (by omega),
    CochainComplex.isStrictlyLE_shift (CochainComplex.mappingCone φ_ch) b (-1) (b + 1) (by omega),
    fun n ↦ ?_, ⟨eQL⟩⟩
  have := hS_proj n; have := hS_proj (n - 1)
  exact Module.Projective.of_equiv
    (((CochainComplex.mappingCone φ_ch).shiftFunctorObjXIso (-1) n (n - 1) (by omega)) ≪≫
      HomologicalComplex.homotopyCofiber.XIsoBiprod φ_ch (n - 1) n (by simp) ≪≫
      ModuleCat.biprodIsoProd (S_ch.X n) (S_ch.X (n - 1))).toLinearEquiv.symm

private lemma truncLE_cone_step {L : CochainComplex (ModuleCat.{v} A) ℤ} {a m : ℤ} (ham : a ≤ m)
    [L.IsStrictlyGE a] [L.IsStrictlyLE (m + 1)] (hL_proj : ∀ n : ℤ, Module.Projective A (L.X n))
    {M : ModuleCat.{v} A} [Module.Projective A M] (gb : M ⟶ L.X (m + 1)) (hb_sec : L.X (m + 1) ⟶ M)
    (dl_sec : L.X (m + 1) ⟶ L.X m) (hsplit : hb_sec ≫ gb + dl_sec ≫ L.d m (m + 1) = 𝟙 (L.X (m + 1)))
    (u : (CochainComplex.singleFunctor (ModuleCat.{v} A) (m + 1)).obj M ⟶ L)
    (hu : (HomologicalComplex.singleObjXSelf (.up ℤ) (m + 1) M).inv ≫ u.f (m + 1) = gb) :
    ((CochainComplex.mappingCone u).truncLE m).IsStrictlyGE a ∧
      ((CochainComplex.mappingCone u).truncLE m).IsStrictlyLE m ∧
      (∀ n : ℤ, Module.Projective A (((CochainComplex.mappingCone u).truncLE m).X n)) ∧
      Nonempty (DerivedCategory.Q.obj ((CochainComplex.mappingCone u).truncLE m) ≅
        DerivedCategory.Q.obj (CochainComplex.mappingCone u)) := by
  let C := CochainComplex.mappingCone u
  have : C.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi ↦
    (CochainComplex.mappingCone.isZero_X_iff _ _).mpr
      ⟨HomologicalComplex.isZero_single_obj_X (.up ℤ) (m + 1) M (i + 1) (by omega),
        L.isZero_of_isStrictlyGE a i hi⟩
  have : C.IsStrictlyLE (m + 1) := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi ↦
    (CochainComplex.mappingCone.isZero_X_iff _ _).mpr
      ⟨HomologicalComplex.isZero_single_obj_X (.up ℤ) (m + 1) M (i + 1) (by omega),
        L.isZero_of_isStrictlyLE (m + 1) i hi⟩
  let s_sec : C.X (m + 1) ⟶ C.X m :=
    (CochainComplex.mappingCone.snd u).v (m + 1) (m + 1) (add_zero (m + 1)) ≫
      (hb_sec ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) (m + 1) M).inv ≫
          (CochainComplex.mappingCone.inl u).v (m + 1) m (by omega) +
        dl_sec ≫ (CochainComplex.mappingCone.inr u).f m)
  have hs_sec : s_sec ≫ C.d m (m + 1) = 𝟙 (C.X (m + 1)) := by
    refine CochainComplex.mappingCone.ext_to u (m + 1) (m + 1 + 1) rfl
      ((HomologicalComplex.isZero_single_obj_X (.up ℤ) (m + 1) M (m + 1 + 1)
        (by omega)).eq_of_tgt _ _) ?_
    have hd_snd : C.d m (m + 1) ≫
        (CochainComplex.mappingCone.snd u).v (m + 1) (m + 1) (add_zero (m + 1)) =
        (CochainComplex.mappingCone.fst u).val.v m (m + 1) rfl ≫ u.f (m + 1) +
          (CochainComplex.mappingCone.snd u).v m m (add_zero _) ≫ L.d m (m + 1) :=
      HomologicalComplex.homotopyCofiber.d_sndX u m (m + 1) (by simp)
    simp only [s_sec, assoc, hd_snd, Preadditive.add_comp, Preadditive.comp_add, id_comp]
    have h1 : (CochainComplex.mappingCone.inl u).v (m + 1) m (by omega) ≫
        (CochainComplex.mappingCone.fst u).val.v m (m + 1) rfl = 𝟙 _ := by simp
    have h2 : (CochainComplex.mappingCone.inl u).v (m + 1) m (by omega) ≫
        (CochainComplex.mappingCone.snd u).v m m (add_zero _) = 0 := by simp
    have h3 : (CochainComplex.mappingCone.inr u).f m ≫
        (CochainComplex.mappingCone.fst u).val.v m (m + 1) rfl = 0 := by simp
    have h4 : (CochainComplex.mappingCone.inr u).f m ≫
        (CochainComplex.mappingCone.snd u).v m m (add_zero _) = 𝟙 _ := by simp
    simp only [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4,
      zero_comp, comp_zero, add_zero, zero_add, hu]; rw [← Preadditive.comp_add, hsplit, comp_id]
  have hC_isLE : C.IsLE m := (CochainComplex.isLE_iff _ _).mpr fun i hi ↦ by
    by_cases hib : i = m + 1
    · subst hib
      rw [C.exactAt_iff' m (m + 1) (m + 1 + 1) (by simp) (by simp),
        (C.sc' m (m + 1) (m + 1 + 1)).exact_iff_epi
          ((C.isZero_of_isStrictlyLE (m + 1) (m + 1 + 1) (by omega)).eq_of_tgt _ _)]
      have : IsSplitEpi (C.d m (m + 1)) := ⟨⟨s_sec, hs_sec⟩⟩
      exact inferInstanceAs (Epi (C.d m (m + 1)))
    · exact C.exactAt_of_isSupported (ComplexShape.embeddingUpIntLE (m + 1)) i (by simp; omega)
  have : QuasiIso (C.ιTruncLE m) := (CochainComplex.quasiIso_ιTruncLE_iff C m).mpr hC_isLE
  have hC_proj : ∀ n : ℤ, Module.Projective A (C.X n) := fun n ↦ by
    have := hL_proj n
    have : Module.Projective A
        (((CochainComplex.singleFunctor (ModuleCat.{v} A) (m + 1)).obj M).X (n + 1)) := by
      by_cases hnb : n + 1 = m + 1
      · obtain rfl : n = m := by omega
        exact Module.Projective.of_equiv
          (HomologicalComplex.singleObjXSelf (.up ℤ) (n + 1) M).toLinearEquiv.symm
      · have := ModuleCat.subsingleton_of_isZero
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) (m + 1) M (n + 1) hnb); infer_instance
    exact Module.Projective.of_equiv (HomologicalComplex.homotopyCofiber.XIsoBiprod u n (n + 1)
      (by simp) ≪≫ ModuleCat.biprodIsoProd _ (L.X n)).toLinearEquiv.symm
  refine ⟨inferInstance, inferInstance, fun n ↦ ?_, ⟨asIso (DerivedCategory.Q.map (C.ιTruncLE m))⟩⟩
  rcases lt_trichotomy n m with hn | rfl | hn
  · have := hC_proj n; exact Module.Projective.of_equiv (C.truncLEXIso m n hn).toLinearEquiv.symm
  · have := hC_proj n
    let p_cyc : C.X n ⟶ C.X n := 𝟙 _ - C.d n (n + 1) ≫ s_sec
    let r_cyc : C.X n ⟶ C.cycles n := C.liftCycles p_cyc (n + 1) (by simp)
      (by simp [p_cyc, Preadditive.sub_comp, assoc, hs_sec])
    have hir_cyc : C.iCycles n ≫ r_cyc = 𝟙 (C.cycles n) := by
      rw [← cancel_mono (C.iCycles n), assoc, C.liftCycles_i, id_comp]
      simp [p_cyc, Preadditive.comp_sub, C.iCycles_d_assoc]
    have : Module.Projective A (C.cycles n) := Module.Projective.of_split (C.iCycles n).hom
      r_cyc.hom (by rw [← ModuleCat.hom_comp, hir_cyc, ModuleCat.hom_id])
    exact Module.Projective.of_equiv (C.truncLEXIsoCycles n).toLinearEquiv.symm
  · have := ModuleCat.subsingleton_of_isZero ((C.truncLE m).isZero_of_isStrictlyLE m n hn)
    infer_instance

private lemma biprod_cone_retract_isPerfect {X₁ X₂ X₃ R : DerivedCategory (ModuleCat.{v} A)}
    {u₁ : X₁ ⟶ X₂} {u₂ : X₂ ⟶ X₃} {u₃ : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u₁ u₂ u₃ ∈ distTriang (DerivedCategory (ModuleCat.{v} A)))
    (hX₁ : IsPerfect A X₁) (hSum : IsPerfect A (X₂ ⊞ R)) :
    ∃ W : DerivedCategory (ModuleCat.{v} A), IsPerfect A W ∧ Nonempty (Retract X₃ W) := by
  obtain ⟨W, v₂, v₃, hTW⟩ := distinguished_cocone_triangle (u₁ ≫ biprod.inl : X₁ ⟶ X₂ ⊞ R)
  let oct := Triangulated.someOctahedron rfl hT (binaryBiproductTriangle_distinguished X₂ R) hTW
  have : Mono oct.m₁ := oct.triangle.mono₁ oct.mem (by
    dsimp [Triangulated.Octahedron.triangle, binaryBiproductTriangle]; exact zero_comp)
  have : IsSplitMono oct.m₁ := isSplitMono_of_mono oct.m₁
  exact ⟨W, ObjectProperty.ext_of_isTriangulatedClosed₃ (IsPerfect A) _ hTW hX₁ hSum,
    ⟨⟨oct.m₁, retraction oct.m₁, IsSplitMono.id oct.m₁⟩⟩⟩

private lemma exists_split_of_isPerfect_idem {X : DerivedCategory (ModuleCat.{v} A)}
    (hX : IsPerfect A X) {p : X ⟶ X} (hp : p ≫ p = p) :
    ∃ (R : DerivedCategory (ModuleCat.{v} A)) (i : R ⟶ X) (r : X ⟶ R),
      i ≫ r = 𝟙 R ∧ r ≫ i = p := by
  obtain ⟨P, _, b, _, _, _, hproj, ⟨eP⟩⟩ := (DerivedCategory.isPerfect_iff X).mp hX
  have : ∀ n : ℤ, Projective (P.X n) := fun n ↦ by have := hproj n; infer_instance
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  let X₀ := (HomotopyCategory.quotient (ModuleCat.{v} A) (.up ℤ)).obj P
  let eX := (DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).app P ≪≫ eP
  obtain ⟨p₀, hp₀_map⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective P X₀).surjective (eX.hom ≫ p ≫ eX.inv)
  have hp₀ : p₀ ≫ p₀ = p₀ := (CochainComplex.IsKProjective.Qh_map_bijective P X₀).injective (by
    simp [DerivedCategory.Qh.map_comp, hp₀_map, reassoc_of% hp])
  obtain ⟨Y₀, i₀, r₀, hi₀, hr₀⟩ := IsIdempotentComplete.idempotents_split X₀ p₀ hp₀
  refine ⟨DerivedCategory.Qh.obj Y₀, DerivedCategory.Qh.map i₀ ≫ eX.hom,
    eX.inv ≫ DerivedCategory.Qh.map r₀, by simp [← DerivedCategory.Qh.map_comp, hi₀], ?_⟩
  calc (eX.inv ≫ DerivedCategory.Qh.map r₀) ≫ DerivedCategory.Qh.map i₀ ≫ eX.hom
      = eX.inv ≫ (DerivedCategory.Qh.map r₀ ≫ DerivedCategory.Qh.map i₀) ≫ eX.hom := by simp
    _ = eX.inv ≫ DerivedCategory.Qh.map p₀ ≫ eX.hom := by rw [← DerivedCategory.Qh.map_comp, hr₀]
    _ = p := by rw [hp₀_map]; simp

private lemma exists_complement_isPerfect_of_retract
    {K X : DerivedCategory (ModuleCat.{v} A)} (r : Retract K X) (hX : IsPerfect A X) :
    ∃ R : DerivedCategory (ModuleCat.{v} A), IsPerfect A (K ⊞ R) := by
  let f : X ⟶ X := 𝟙 X - r.r ≫ r.i
  obtain ⟨R, iR, rR, hiR, hrR⟩ := exists_split_of_isPerfect_idem hX
    (show f ≫ f = f by simp [f, Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% r.retract])
  have hKR : r.i ≫ rR = 0 := by
    calc r.i ≫ rR = r.i ≫ rR ≫ (iR ≫ rR) := by rw [hiR, comp_id]
      _ = (r.i ≫ f) ≫ rR := by rw [← assoc rR, hrR, assoc]
      _ = 0 := by simp [f, Preadditive.comp_sub, reassoc_of% r.retract]
  have hRK : iR ≫ r.r = 0 := by
    calc iR ≫ r.r = (iR ≫ rR) ≫ iR ≫ r.r := by rw [hiR, id_comp]
      _ = iR ≫ f ≫ r.r := by rw [assoc iR rR, ← assoc rR, hrR]
      _ = 0 := by simp [f, Preadditive.sub_comp]
  let eSum : K ⊞ R ≅ X :=
    { hom := biprod.desc r.i iR, inv := biprod.lift r.r rR
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [r.retract, hiR, hKR, hRK]
      inv_hom_id := by simp [hrR, f] }
  exact ⟨R, hX.of_iso eSum.symm⟩

private lemma isPerfect_of_bounded_projective_retract (a b : ℤ)
    (L : CochainComplex (ModuleCat.{v} A) ℤ) [L.IsStrictlyGE a] [L.IsStrictlyLE b]
    (hL_proj : ∀ n : ℤ, Module.Projective A (L.X n))
    {W : DerivedCategory (ModuleCat.{v} A)} (hW : IsPerfect A W)
    (r : Retract (DerivedCategory.Q.obj L) W) : IsPerfect A (DerivedCategory.Q.obj L) := by
  suffices h : ∀ (m : ℤ), a ≤ m → ∀ (L : CochainComplex (ModuleCat.{v} A) ℤ),
      L.IsStrictlyGE a → L.IsStrictlyLE m → (∀ n : ℤ, Module.Projective A (L.X n)) →
      ∀ {W : DerivedCategory (ModuleCat.{v} A)}, IsPerfect A W →
      Retract (DerivedCategory.Q.obj L) W → IsPerfect A (DerivedCategory.Q.obj L) from
    h (max a b) (le_max_left a b) L inferInstance
      (L.isStrictlyLE_of_le b (max a b) (le_max_right a b)) hL_proj hW r
  intro m hm; induction m, hm using Int.leInduction with
  | base =>
    intro L hGE hLE hproj W hW r
    obtain ⟨P, _, bP, _, _, hfinP, hprojP, ⟨eP⟩⟩ := (DerivedCategory.isPerfect_iff W).mp hW
    have : ∀ n : ℤ, Projective (L.X n) := fun n ↦ by have := hproj n; infer_instance
    have : ∀ n : ℤ, Projective (P.X n) := fun n ↦ by have := hprojP n; infer_instance
    have := CochainComplex.isKProjective_of_projective L a
    have := CochainComplex.isKProjective_of_projective P bP
    obtain ⟨h_ch, g_ch, ⟨H⟩⟩ := exists_homotopy_retract_of_kProjective (r.trans eP.symm.retract)
    have hcomm := H.comm a
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel a (a + 1) by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (a - 1) a by simp),
      (L.isZero_of_isStrictlyLE a (a + 1) (by omega)).eq_of_tgt (L.d a (a + 1)) 0,
      (L.isZero_of_isStrictlyGE a (a - 1) (by omega)).eq_of_src (L.d (a - 1) a) 0,
      zero_comp, comp_zero, zero_add, zero_add] at hcomm
    have hL_fin : ∀ i : ℤ, Module.Finite A (L.X i) := fun i ↦ by
      rcases lt_trichotomy i a with hi | rfl | hi
      · have := ModuleCat.subsingleton_of_isZero (L.isZero_of_isStrictlyGE a i hi); infer_instance
      · have := hfinP i
        exact Module.Finite.of_surjective (g_ch.f i).hom fun x ↦
          ⟨(h_ch.f i).hom x, by simpa using congrArg (fun φ : L.X i ⟶ L.X i ↦ φ.hom x) hcomm⟩
      · have := ModuleCat.subsingleton_of_isZero (L.isZero_of_isStrictlyLE a i hi); infer_instance
    exact (DerivedCategory.isPerfect_iff _).mpr ⟨L, a, a, hGE, hLE, hL_fin, hproj, ⟨Iso.refl _⟩⟩
  | succ m hm ih =>
    intro L hGE hLE hproj W hW r
    obtain ⟨P, _, bP, _, _, hfinP, hprojP, ⟨eP⟩⟩ := (DerivedCategory.isPerfect_iff W).mp hW
    have : ∀ n : ℤ, Projective (L.X n) := fun n ↦ by have := hproj n; infer_instance
    have : ∀ n : ℤ, Projective (P.X n) := fun n ↦ by have := hprojP n; infer_instance
    have := CochainComplex.isKProjective_of_projective L (m + 1)
    have := CochainComplex.isKProjective_of_projective P bP
    obtain ⟨h_ch, g_ch, ⟨H⟩⟩ := exists_homotopy_retract_of_kProjective (r.trans eP.symm.retract)
    have hcomm := H.comm (m + 1)
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel m (m + 1) by simp),
      (L.isZero_of_isStrictlyLE (m + 1) (m + 1 + 1) (by omega)).eq_of_tgt (L.d (m + 1) (m + 1 + 1))
        0, zero_comp, zero_add, HomologicalComplex.comp_f, HomologicalComplex.id_f] at hcomm
    have hsplit : h_ch.f (m + 1) ≫ g_ch.f (m + 1) + (-H.hom (m + 1) m) ≫ L.d m (m + 1) =
        𝟙 (L.X (m + 1)) := by rw [Preadditive.neg_comp, hcomm]; abel
    have := hfinP (m + 1); have := hprojP (m + 1)
    let u : (CochainComplex.singleFunctor (ModuleCat.{v} A) (m + 1)).obj (P.X (m + 1)) ⟶ L :=
      HomologicalComplex.mkHomFromSingle (g_ch.f (m + 1)) fun k hk ↦ (L.isZero_of_isStrictlyLE
        (m + 1) k (by simp only [ComplexShape.up_Rel] at hk; omega)).eq_of_tgt _ _
    obtain ⟨hL'_GE, hL'_LE, hL'_proj, ⟨eL'⟩⟩ := truncLE_cone_step hm hproj (g_ch.f (m + 1))
      (h_ch.f (m + 1)) (-H.hom (m + 1) m) hsplit u (by simp [u])
    have hT_cone := DerivedCategory.mappingCone_triangle_distinguished u
    have hSingle_perf := (ModuleCat.isPerfect_single (P.X (m + 1)) (m + 1)).of_iso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{v} A) (m + 1)).app (P.X (m + 1)))
    obtain ⟨R, hSum_perf⟩ := exists_complement_isPerfect_of_retract r hW
    obtain ⟨W', hW'_perf, ⟨r_cone⟩⟩ := biprod_cone_retract_isPerfect hT_cone hSingle_perf hSum_perf
    exact ObjectProperty.ext_of_isTriangulatedClosed₂ (IsPerfect A) _ hT_cone hSingle_perf
      ((ih ((CochainComplex.mappingCone u).truncLE m) hL'_GE hL'_LE hL'_proj hW'_perf
        (eL'.retract.trans r_cone)).of_iso eL')

/-- `TauCeti.DerivedDeRham.IsPerfect A` is unconditionally stable under retracts in `D(Mod-A)`. -/
instance instIsStableUnderRetractsIsPerfect :
    ObjectProperty.IsStableUnderRetracts (IsPerfect.{w, v, u} A) where
  of_retract {_ X} r hX := by
    obtain ⟨P, a, b, ha, hb, _, hproj, ⟨eP⟩⟩ := (DerivedCategory.isPerfect_iff X).mp hX
    obtain ⟨L, b', hL_GE, hL_LE, hL_proj, ⟨eL⟩⟩ := exists_bounded_projective_of_retract_kProjective
      (a := a) (b := b) hproj (r.trans eP.symm.retract)
    exact (isPerfect_of_bounded_projective_retract a b' L hL_proj hX
      (eL.retract.trans r)).of_iso eL

/-- `TauCeti.DerivedDeRham.IsPerfect A` is closed under binary products in `D(Mod-A)`. -/
theorem isClosedUnderBinaryProducts_isPerfect :
    ObjectProperty.IsClosedUnderBinaryProducts (IsPerfect.{w, v, u} A) := inferInstance

/-- `TauCeti.DerivedDeRham.IsPerfect A` is closed under finite products in `D(Mod-A)`. -/
theorem isClosedUnderFiniteProducts_isPerfect :
    ObjectProperty.IsClosedUnderFiniteProducts (IsPerfect.{w, v, u} A) := inferInstance

/-- The full subcategory `Perf(A)` admits finite biproducts. -/
theorem hasFiniteBiproducts_fullSubcategory_isPerfect :
    HasFiniteBiproducts (ObjectProperty.FullSubcategory (IsPerfect.{w, v, u} A)) := inferInstance

/-- The full subcategory `Perf(A)` of perfect complexes is idempotent complete. -/
instance instIsIdempotentCompleteFullSubcategoryIsPerfect :
    IsIdempotentComplete (ObjectProperty.FullSubcategory (IsPerfect.{w, v, u} A)) where
  idempotents_split X p hp := by
    obtain ⟨Y, i, e, h₁, h₂⟩ := exists_split_of_isPerfect_idem X.property
      (show p.hom ≫ p.hom = p.hom by rw [← ObjectProperty.FullSubcategory.comp_hom, hp])
    exact ⟨⟨Y, ObjectProperty.prop_of_retract (IsPerfect.{w, v, u} A) ⟨i, e, h₁⟩ X.property⟩,
      ObjectProperty.homMk i, ObjectProperty.homMk e,
      ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩
end RetractStability
end DerivedDeRham
/-- `K^b(proj-A)` admits finite biproducts for every associative unital ring `A`. -/
theorem hasFiniteBiproducts_bounded_finiteProjectiveModules (A : Type u) [Ring A] :
    HasFiniteBiproducts
      (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) := inferInstance

/-- `K^b(proj-A)` is idempotent complete for every associative unital ring `A`. -/
instance instIsIdempotentCompleteBoundedFiniteProjectiveModules (A : Type u) [Ring A] :
    IsIdempotentComplete (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) :=
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  CategoryTheory.Idempotents.Equivalence.isIdempotentComplete
    (boundedProjectiveEquivPerfect A).symm inferInstance
/-! ### 3. Canonical Regular Tilting Generator and Opposite Endomorphism Algebra -/
section RegularTiltingGenerator
open CategoryTheory.Triangulated
variable (A : Type u) [Ring A]
/-- The degree-zero regular complex `A[0]` in `K^b(proj-A)` (`finiteProjectiveRegularObj A`). -/
noncomputable def boundedProjectiveRegularGenerator :
    HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory :=
  (HomotopyCategory.Bounded.singleFunctor _ 0).obj (finiteProjectiveRegularObj A)

theorem boundedProjectiveRegularGenerator_def : boundedProjectiveRegularGenerator A =
    (HomotopyCategory.Bounded.singleFunctor _ 0).obj (finiteProjectiveRegularObj A) := rfl

private lemma additiveClosure_finiteProjectiveRegularObj
    (P : (finiteProjectiveModules A).FullSubcategory) :
    additiveClosure (finiteProjectiveRegularObj A) P := by
  obtain ⟨n, f, s, -, -, hfs⟩ := Module.Finite.exists_comp_eq_id_of_projective A P.obj
  let F : Fin n → (finiteProjectiveModules A).FullSubcategory :=
    fun _ ↦ finiteProjectiveRegularObj A
  let r_mod : Retract P.obj ((finiteProjectiveModules A).ι.obj (⨁ F)) :=
    (Retract.mk (ModuleCat.ofHom s) (ModuleCat.ofHom f) (by ext x; exact congr($hfs x))).trans
      ((finiteProjectiveModules A).ι.mapBiproduct F ≪≫
        ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of A A).symm.retract
  exact additiveClosure_iff.mpr ⟨n, ⟨{
    i := (finiteProjectiveModules A).fullyFaithfulι.preimage r_mod.i
    r := (finiteProjectiveModules A).fullyFaithfulι.preimage r_mod.r
    retract := (finiteProjectiveModules A).ι.map_injective (by simp [r_mod.retract]) }⟩⟩

/-- `TauCeti.boundedProjectiveRegularGenerator A` (`A[0]`) is pretilting in `K^b(proj-A)`. -/
theorem isPretilting_boundedProjectiveRegularGenerator :
    IsPretilting (boundedProjectiveRegularGenerator A) := by
  rw [boundedProjectiveRegularGenerator_def,
    ← isPretilting_map_iff (HomotopyCategory.Bounded.ι (finiteProjectiveModules A).FullSubcategory)]
  exact (isPretilting_iff_of_iso ((HomotopyCategory.Bounded.singleFunctorCompιIso
      (finiteProjectiveModules A).FullSubcategory 0).app (finiteProjectiveRegularObj A))).mpr
    (HomotopyCategory.isPretilting_singleFunctor_obj (finiteProjectiveRegularObj A) 0)

/-- `boundedProjectiveRegularGenerator A` (`A[0]`) is a tilting generator of `K^b(proj-A)`. -/
theorem isTilting_boundedProjectiveRegularGenerator :
    IsTilting (boundedProjectiveRegularGenerator A) := by
  rw [isTilting_iff]; refine ⟨isPretilting_boundedProjectiveRegularGenerator A, ?_⟩
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  let S₀ := HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory 0
  let Env := (ObjectProperty.singleton (boundedProjectiveRegularGenerator A)).triangEnvelope
  have : (ObjectProperty.singleton (boundedProjectiveRegularGenerator A)).Nonempty :=
    ⟨boundedProjectiveRegularGenerator A, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hAddLe : additiveClosure (boundedProjectiveRegularGenerator A) ≤ Env :=
    additiveClosure_le_triangEnvelope ((ObjectProperty.singleton _).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl))
  intro K _; obtain ⟨K_bdd, rfl⟩ := HomotopyCategory.Bounded.quotient_obj_surjective K
  refine HomotopyCategory.Bounded.prop_quotient_obj Env K_bdd fun m ↦ ?_
  obtain ⟨n, ⟨r⟩⟩ :=
    additiveClosure_iff.mp (additiveClosure_finiteProjectiveRegularObj A (K_bdd.obj.X m))
  exact hAddLe _ (additiveClosure_iff.mpr ⟨n, ⟨(r.map S₀).trans
    (S₀.mapBiproduct fun _ : Fin n ↦ finiteProjectiveRegularObj A).retract⟩⟩)
section WithDerived
variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]
/-- The degree-zero regular complex `A[0]` in `Perf(A)` (`finiteProjectiveRegularObj A`). -/
noncomputable def perfectRegularGenerator :
    ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) :=
  (perfectSingleFunctor A 0).obj (finiteProjectiveRegularObj A)

theorem perfectRegularGenerator_def :
    perfectRegularGenerator A = (perfectSingleFunctor A 0).obj (finiteProjectiveRegularObj A) := rfl

@[simp, grind =] theorem perfectRegularGenerator_obj : (perfectRegularGenerator A).obj =
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) := rfl

/-- Canonical isomorphism `(boundedProjectiveToPerfect A).obj (A[0]) ≅ perfectRegularGenerator`. -/
noncomputable def boundedProjectiveToPerfectRegularGeneratorIso :
    (boundedProjectiveToPerfect A).obj (boundedProjectiveRegularGenerator A) ≅
      perfectRegularGenerator A :=
  (boundedProjectiveToPerfectSingleIso A 0).app (finiteProjectiveRegularObj A)

theorem boundedProjectiveToPerfectRegularGeneratorIso_def :
    boundedProjectiveToPerfectRegularGeneratorIso A =
      (boundedProjectiveToPerfectSingleIso A 0).app (finiteProjectiveRegularObj A) := rfl

/-- `TauCeti.perfectRegularGenerator A` (`A[0]`) is pretilting in `Perf(A)`. -/
theorem isPretilting_perfectRegularGenerator : IsPretilting (perfectRegularGenerator A) := by
  refine (isPretilting_iff_of_iso (boundedProjectiveToPerfectRegularGeneratorIso A)).mp ?_
  rw [isPretilting_map_iff (boundedProjectiveToPerfect A)]
  exact isPretilting_boundedProjectiveRegularGenerator A

/-- `TauCeti.perfectRegularGenerator A` (`A[0]`) is a classical tilting generator of `Perf(A)`. -/
theorem isTilting_perfectRegularGenerator : IsTilting (perfectRegularGenerator A) := by
  refine (isTilting_iff_of_iso (boundedProjectiveToPerfectRegularGeneratorIso A)).mp ?_
  rw [isTilting_iff]; refine ⟨(isPretilting_map_iff (boundedProjectiveToPerfect A) _).mpr
    (isPretilting_boundedProjectiveRegularGenerator A), ?_⟩
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]; intro X _
  let G := ObjectProperty.singleton
    ((boundedProjectiveToPerfect A).obj (boundedProjectiveRegularGenerator A))
  have : G.Nonempty := ⟨_, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hTop : ⊤ ≤ G.triangEnvelope.inverseImage (boundedProjectiveToPerfect A) := by
    have hGen := ((isTilting_iff _).mp (isTilting_boundedProjectiveRegularGenerator A)).2
    rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
    rw [← hGen, ObjectProperty.triangEnvelope_le_iff]; intro Z hZ
    rw [ObjectProperty.singleton_iff] at hZ; subst hZ
    exact G.le_triangEnvelope _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
  exact G.triangEnvelope.prop_of_iso ((boundedProjectiveEquivPerfect A).counitIso.app X)
    (hTop ((boundedProjectiveEquivPerfect A).inverse.obj X) trivial)

/-- Inside `D(Mod-A)`, `IsPerfect A` equals the thick triangulated envelope of `A[0]`. -/
theorem isPerfect_eq_triangEnvelope_single_regular :
    (DerivedDeRham.IsPerfect A : ObjectProperty (DerivedCategory (ModuleCat.{u} A))) =
      (ObjectProperty.singleton ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A A))).triangEnvelope := by
  refine le_antisymm (((isTilting_fullSubcategory_iff
    (DerivedDeRham.IsPerfect A) (perfectRegularGenerator A)).mp
    (isTilting_perfectRegularGenerator A)).2) ?_
  rw [ObjectProperty.triangEnvelope_le_iff]; intro K hK; rw [ObjectProperty.singleton_iff] at hK
  subst hK; exact ModuleCat.isPerfect_single (ModuleCat.of A A) 0

/-- Canonical `R`-algebra isomorphism `A ≃ₐ[R] (End (perfectRegularGenerator A))ᵐᵒᵖ` sending `a` to
right multiplication by `a` in degree `0`, with inverse evaluating at `1 : A`. -/
noncomputable def perfectRegularEndOpAlgEquiv (R : Type*) [CommSemiring R] [Algebra R A] :
    A ≃ₐ[R] (End (perfectRegularGenerator A))ᵐᵒᵖ :=
  let D₀ := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let ιPerf := ObjectProperty.ι (DerivedDeRham.IsPerfect A)
  (ModuleCat.regularEndOpAlgEquiv R A).trans (AlgEquiv.op
    ((AlgEquiv.ofBijective (D₀.mapEndAlgHom R (ModuleCat.of A A))
        ((D₀.mapEndAlgHom_bijective_iff R _).mpr ⟨D₀.map_injective, D₀.map_surjective⟩)).trans
      (AlgEquiv.ofBijective (ιPerf.mapEndAlgHom R (perfectRegularGenerator A))
        ((ιPerf.mapEndAlgHom_bijective_iff R _).mpr
          ⟨ιPerf.map_injective, ιPerf.map_surjective⟩)).symm))

theorem perfectRegularEndOpAlgEquiv_def (R : Type*) [CommSemiring R] [Algebra R A] :
    perfectRegularEndOpAlgEquiv A R =
      let D₀ := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
      let ιPerf := ObjectProperty.ι (DerivedDeRham.IsPerfect A)
      (ModuleCat.regularEndOpAlgEquiv R A).trans (AlgEquiv.op
        ((AlgEquiv.ofBijective (D₀.mapEndAlgHom R (ModuleCat.of A A))
            ((D₀.mapEndAlgHom_bijective_iff R _).mpr
              ⟨D₀.map_injective, D₀.map_surjective⟩)).trans
          (AlgEquiv.ofBijective (ιPerf.mapEndAlgHom R (perfectRegularGenerator A))
            ((ιPerf.mapEndAlgHom_bijective_iff R _).mpr
              ⟨ιPerf.map_injective, ιPerf.map_surjective⟩)).symm)) := rfl

@[simp, grind =] theorem perfectRegularEndOpAlgEquiv_apply
    (R : Type*) [CommSemiring R] [Algebra R A] (a : A) :
    ((perfectRegularEndOpAlgEquiv A R a).unop.asHom).hom =
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
        (ModuleCat.ofHom (LinearMap.mulRight A a)) := by
  let D₀ := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let ιPerf := ObjectProperty.ι (DerivedDeRham.IsPerfect A)
  let eD : End (ModuleCat.of A A) ≃ₐ[R] End (D₀.obj (ModuleCat.of A A)) :=
    AlgEquiv.ofBijective (D₀.mapEndAlgHom R (ModuleCat.of A A))
      ((D₀.mapEndAlgHom_bijective_iff R _).mpr ⟨D₀.map_injective, D₀.map_surjective⟩)
  let ePerf : End (perfectRegularGenerator A) ≃ₐ[R] End (D₀.obj (ModuleCat.of A A)) :=
    AlgEquiv.ofBijective (ιPerf.mapEndAlgHom R (perfectRegularGenerator A))
      ((ιPerf.mapEndAlgHom_bijective_iff R _).mpr ⟨ιPerf.map_injective, ιPerf.map_surjective⟩)
  let φ := D₀.map (ModuleCat.ofHom (LinearMap.mulRight A a))
  have heD : eD ((ModuleCat.regularEndOpAlgEquiv R A a).unop) = .of φ := End.ext (by
    change (D₀.mapEndAlgHom R _ ((ModuleCat.regularEndOpAlgEquiv R A a).unop)).asHom = φ
    rw [Functor.mapEndAlgHom_asHom, ModuleCat.regularEndOpAlgEquiv_def, MulOpposite.unop_op])
  have hePerf : ePerf.symm (.of φ) = .of (ObjectProperty.homMk φ) :=
    ePerf.injective ((AlgEquiv.apply_symm_apply _ _).trans (End.ext (Functor.mapEndAlgHom_asHom
      ιPerf R (perfectRegularGenerator A) (.of (ObjectProperty.homMk φ))).symm))
  change ((ePerf.symm (eD ((ModuleCat.regularEndOpAlgEquiv R A a).unop))).asHom).hom = φ
  rw [heD, hePerf]; rfl

@[simp, grind =] theorem perfectRegularEndOpAlgEquiv_symm_apply
    (R : Type*) [CommSemiring R] [Algebra R A] (g : (End (perfectRegularGenerator A))ᵐᵒᵖ) :
    (perfectRegularEndOpAlgEquiv A R).symm g =
      (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).preimage g.unop.asHom.hom).hom)
        (1 : A) := by
  let D₀ := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let f : ModuleCat.of A A ⟶ ModuleCat.of A A := D₀.preimage g.unop.asHom.hom
  let a : A := f.hom (1 : A)
  have hf_eq : f = ModuleCat.ofHom (LinearMap.mulRight A a) :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simpa [a] using f.hom.map_smul x (1 : A))
  apply (perfectRegularEndOpAlgEquiv A R).injective
  refine ((perfectRegularEndOpAlgEquiv A R).apply_symm_apply g).trans
    (MulOpposite.unop_injective (End.ext (ObjectProperty.hom_ext _ ?_)))
  exact (D₀.map_preimage g.unop.asHom.hom).symm.trans
    ((congrArg D₀.map hf_eq).trans (perfectRegularEndOpAlgEquiv_apply A R a).symm)
end WithDerived
/-- Canonical `R`-algebra isomorphism `A ≃ₐ[R] (End (boundedProjectiveRegularGenerator A))ᵐᵒᵖ`
sending `a` to right multiplication by `a` in degree `0`, with inverse evaluating at `1 : A`. -/
noncomputable def boundedProjectiveRegularEndOpAlgEquiv (R : Type*) [CommSemiring R] [Algebra R A] :
    A ≃ₐ[R] (End (boundedProjectiveRegularGenerator A))ᵐᵒᵖ :=
  let := HasDerivedCategory.standard (ModuleCat.{u} A); let F := boundedProjectiveToPerfect A
  let eF := AlgEquiv.ofBijective (F.mapEndAlgHom R (boundedProjectiveRegularGenerator A))
    ((F.mapEndAlgHom_bijective_iff R _).mpr ⟨F.map_injective, F.map_surjective⟩)
  (perfectRegularEndOpAlgEquiv A R).trans
    (AlgEquiv.op (eF.trans ((boundedProjectiveToPerfectRegularGeneratorIso A).conjAlgEquiv R)).symm)

theorem boundedProjectiveRegularEndOpAlgEquiv_def (R : Type*) [CommSemiring R] [Algebra R A] :
    boundedProjectiveRegularEndOpAlgEquiv A R =
      let := HasDerivedCategory.standard (ModuleCat.{u} A); let F := boundedProjectiveToPerfect A
      let eF := AlgEquiv.ofBijective (F.mapEndAlgHom R (boundedProjectiveRegularGenerator A))
        ((F.mapEndAlgHom_bijective_iff R _).mpr ⟨F.map_injective, F.map_surjective⟩)
      (perfectRegularEndOpAlgEquiv A R).trans (AlgEquiv.op (eF.trans
        ((boundedProjectiveToPerfectRegularGeneratorIso A).conjAlgEquiv R)).symm) := rfl

@[simp, grind =] theorem boundedProjectiveRegularEndOpAlgEquiv_apply
    (R : Type*) [CommSemiring R] [Algebra R A] (a : A) :
    (boundedProjectiveRegularEndOpAlgEquiv A R a).unop.asHom =
      (HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory 0).map
        (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight A a))) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A); let F := boundedProjectiveToPerfect A
  let eF := AlgEquiv.ofBijective (F.mapEndAlgHom R (boundedProjectiveRegularGenerator A))
    ((F.mapEndAlgHom_bijective_iff R _).mpr ⟨F.map_injective, F.map_surjective⟩)
  let β := boundedProjectiveToPerfectRegularGeneratorIso A; let eConj := β.conjAlgEquiv R
  let ψ : finiteProjectiveRegularObj A ⟶ finiteProjectiveRegularObj A :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight A a))
  let θ : boundedProjectiveRegularGenerator A ⟶ boundedProjectiveRegularGenerator A :=
    (HomotopyCategory.Bounded.singleFunctor _ 0).map ψ
  have hconj : (eConj (eF (.of θ))).asHom = (perfectSingleFunctor A 0).map ψ := by
    have heF : (eF (.of θ)).asHom = F.map θ := Functor.mapEndAlgHom_asHom F R _ _
    have hc : (eConj (eF (.of θ))).asHom = β.inv ≫ (F.map θ ≫ β.hom) := by
      rw [Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom, heF]
    exact hc.trans ((congrArg (β.inv ≫ ·) ((boundedProjectiveToPerfectSingleIso A 0).hom.naturality
      ψ)).trans (β.inv_hom_id_assoc _))
  have hkey : (eF.trans eConj) (.of θ) = (perfectRegularEndOpAlgEquiv A R a).unop := by
    apply End.ext; apply ObjectProperty.hom_ext; change ((eConj (eF (.of θ))).asHom).hom = _
    rw [hconj, perfectRegularEndOpAlgEquiv_apply, perfectSingleFunctor_map_hom]; rfl
  have hsymm : (eF.trans eConj).symm ((perfectRegularEndOpAlgEquiv A R a).unop) = .of θ :=
    (eF.trans eConj).injective ((AlgEquiv.apply_symm_apply _ _).trans hkey.symm)
  change ((eF.trans eConj).symm ((perfectRegularEndOpAlgEquiv A R a).unop)).asHom = θ; rw [hsymm]

@[simp, grind =] theorem boundedProjectiveRegularEndOpAlgEquiv_symm_apply
    (R : Type*) [CommSemiring R] [Algebra R A]
    (g : (End (boundedProjectiveRegularGenerator A))ᵐᵒᵖ) :
    (boundedProjectiveRegularEndOpAlgEquiv A R).symm g = (((HomotopyCategory.Bounded.singleFunctor
      (finiteProjectiveModules A).FullSubcategory 0).preimage g.unop.asHom).hom.hom) (1 : A) := by
  let S₀ := HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory 0
  let f : finiteProjectiveRegularObj A ⟶ finiteProjectiveRegularObj A := S₀.preimage g.unop.asHom
  let fMod : ModuleCat.of A A ⟶ ModuleCat.of A A := f.hom; let a : A := fMod.hom (1 : A)
  have hf_mk : f = ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight A a)) := by
    apply ObjectProperty.hom_ext; change fMod = ModuleCat.ofHom (LinearMap.mulRight A a)
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simpa [a] using fMod.hom.map_smul x (1 : A))
  apply (boundedProjectiveRegularEndOpAlgEquiv A R).injective
  refine ((boundedProjectiveRegularEndOpAlgEquiv A R).apply_symm_apply g).trans
    (MulOpposite.unop_injective (End.ext ?_))
  exact (S₀.map_preimage g.unop.asHom).symm.trans
    ((congrArg S₀.map hf_mk).trans (boundedProjectiveRegularEndOpAlgEquiv_apply A R a).symm)
end RegularTiltingGenerator
/-! ### 4. Concrete Separating Witnesses over `ℤ` and `ℚ` -/
section ConcreteWitnesses
/-- Over `A = ℤ`, `(ℤ/2ℤ)[0]` in `D(Mod-ℤ)` is perfect (via `0 → ℤ →[·2] ℤ → ℤ/2ℤ → 0`). -/
theorem isPerfect_single_zmod_two_int [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    DerivedDeRham.IsPerfect ℤ
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) := by
  let f : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ (2 : ℤ)
  let g : ℤ →ₗ[ℤ] ZMod 2 := (Int.castRingHom (ZMod 2)).toIntLinearMap
  have hfg : g.comp f = 0 := by ext; change ((2 * (1 : ℤ) : ℤ) : ZMod 2) = 0; decide
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.moduleCatMk f g hfg
  have hf_inj : Function.Injective f := fun a b hab ↦ by change (2 : ℤ) * a = 2 * b at hab; omega
  have hg_surj : Function.Surjective g := ZMod.intCast_surjective
  have hS : S.ShortExact :=
    { exact := (S.moduleCat_exact_iff).mpr fun x hx ↦
        let ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp (show g x = 0 from hx)
        ⟨k, hk.symm⟩
      mono_f := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf_inj
      epi_g := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg_surj }
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ (DerivedDeRham.IsPerfect ℤ) hS.singleTriangle
    hS.singleTriangle_distinguished (ModuleCat.isPerfect_single (ModuleCat.of ℤ ℤ) 0)
    (ModuleCat.isPerfect_single (ModuleCat.of ℤ ℤ) 0)

/-- Over `A = ℤ`, `(ℤ/2ℤ)[0]` in `D(Mod-ℤ)` is perfect even though `ZMod 2` is not projective over
`ℤ`. -/
theorem isPerfect_single_zmod_two_int_and_not_projective
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    DerivedDeRham.IsPerfect ℤ
        ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) ∧
      ¬ Module.Projective ℤ (ZMod 2) := by
  refine ⟨isPerfect_single_zmod_two_int, fun hproj ↦ ?_⟩
  let π : ℤ →ₗ[ℤ] ZMod 2 := (Int.castRingHom (ZMod 2)).toIntLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id ZMod.intCast_surjective
  have hs1 : ((s 1 : ℤ) : ZMod 2) = 1 := congr($hs 1)
  have h2s : s 1 + s 1 = 0 := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have hs0 : s 1 = 0 := by omega
  rw [hs0] at hs1; exact zero_ne_one hs1

private lemma module_finite_homology_of_isPerfect_field
    {F : Type u} [Field F] [HasDerivedCategory.{w} (ModuleCat.{v} F)]
    {K : DerivedCategory (ModuleCat.{v} F)} (hK : DerivedDeRham.IsPerfect F K) (n : ℤ) :
    Module.Finite F ((DerivedCategory.homologyFunctor (ModuleCat.{v} F) n).obj K) := by
  obtain ⟨P, _, _, _, _, hfin, _, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff K).mp hK
  have : Module.Finite F ((P.sc n).X₂) := hfin n
  have : IsNoetherian F ((P.sc n).X₂) := isNoetherian_of_isNoetherianRing_of_finite F _
  have : Module.Finite F ((P.sc n).moduleCatLeftHomologyData.K) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker (P.sc n).g.hom))
  have : Module.Finite F ((P.sc n).moduleCatLeftHomologyData.H) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hsc : Module.Finite F ((P.sc n).homology) :=
    Module.Finite.equiv (P.sc n).moduleCatLeftHomologyData.homologyIso.toLinearEquiv.symm
  have : Module.Finite F (P.homology n) := hsc
  let eH : P.homology n ≅ (DerivedCategory.homologyFunctor (ModuleCat.{v} F) n).obj K :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} F) n).symm.app P) ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{v} F) n).mapIso e
  exact Module.Finite.equiv eH.toLinearEquiv

/-- The countable direct sum `ℕ →₀ ℚ` is projective over `ℚ`. -/
theorem projective_finsupp_rat : Module.Projective ℚ (ℕ →₀ ℚ) := inferInstance

/-- Over `A = ℚ`, `(ℕ →₀ ℚ)[0]` in `D(Mod-ℚ)` is not perfect despite `ℕ →₀ ℚ` being projective. -/
theorem not_isPerfect_single_finsupp_rat [HasDerivedCategory.{w} (ModuleCat.{0} ℚ)] :
    ¬ DerivedDeRham.IsPerfect ℚ
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))) := by
  intro hPerf
  let X₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))
  have : Module.Finite ℚ ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj X₀) :=
    module_finite_homology_of_isPerfect_field hPerf 0
  let e0 : (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj X₀ ≅ ModuleCat.of ℚ (ℕ →₀ ℚ) :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℚ) 0).app _
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv e0.toLinearEquiv
  have : Finite ℕ := (Finsupp.basisSingleOne (ι := ℕ) (R := ℚ)).finite_index_of_rank_lt_aleph0
    (Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ
end ConcreteWitnesses
end TauCeti
