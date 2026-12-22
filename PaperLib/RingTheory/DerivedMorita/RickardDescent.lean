module

public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Center
public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Witness
public import PaperLib.RingTheory.Morita.BoundedFgDerived.Defs

import PaperLib.RingTheory.DerivedMorita.CompactMilnor
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Homology.CochainComplex.Opcycles
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.DerivedCategory.ProjectiveResolution
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution

/-!
# Descent of Derived Equivalences to Perfect Complexes (Rickard Pillar 3)

This module proves Rickard's descent theorem: an `R`-linear triangulated equivalence between
`D(Mod-A)` and `D(Mod-B)`, between `D^b(Mod-A)` and `D^b(Mod-B)`, or (when `A` and `B` are left
Noetherian) between `D^b_{fg}(Mod-A)` and `D^b_{fg}(Mod-B)` restricts to an `R`-linear
triangulated equivalence `Perf(A) ≌ Perf(B)` and hence yields `IsDerivedMoritaEquivalent R A B`.

## Main declarations

* `TauCeti.isDerivedMoritaEquivalent_of_unbounded`: unbounded derived equivalence implies derived
  Morita equivalence.
* `TauCeti.isDerivedMoritaEquivalent_of_bounded`: bounded derived equivalence implies derived
  Morita equivalence.
* `TauCeti.isDerivedMoritaEquivalent_of_boundedFg`: bounded finitely generated derived equivalence
  over left Noetherian rings implies derived Morita equivalence.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated ZeroObject
open PaperLib.Triangulated (LinearTriangulatedEquivalence)
open scoped ModuleCat.Algebra

universe w w₁ w₂ u

namespace TauCeti
open PaperLib.RingTheory.Morita

namespace RickardDescent

/-! ### Section 1: Restriction of a Derived Equivalence to `Perf` -/

section RestrictToPerf

variable {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B]
  [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- An `R`-linear triangulated equivalence `D(Mod-A) ≌ D(Mod-B)` sending `A[0]` and `B[0]` into
`Perf` restricts to `Perf(A) ≌ Perf(B)` and yields `IsDerivedMoritaEquivalent R A B`. -/
private theorem isDerivedMoritaEquivalent_of_unbounded_perf
    (E : LinearTriangulatedEquivalence R
      (DerivedCategory (ModuleCat.{u} A))
      (DerivedCategory (ModuleCat.{u} B)))
    (hF0 : DerivedDeRham.IsPerfect B
      (E.eqv.functor.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A A))))
    (hG0 : DerivedDeRham.IsPerfect A
      (E.eqv.inverse.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B)))) :
    IsDerivedMoritaEquivalent R A B := by
  let PA : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) := DerivedDeRham.IsPerfect A
  let PB : ObjectProperty (DerivedCategory (ModuleCat.{u} B)) := DerivedDeRham.IsPerfect B
  have hF_all : ∀ X : PA.FullSubcategory, PB (E.eqv.functor.obj X.obj) := by
    let Q_A : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
      PB.inverseImage E.eqv.functor
    have : Q_A.IsStableUnderRetracts := ⟨fun r hY ↦ PB.prop_of_retract (r.map E.eqv.functor) hY⟩
    have hle : PA ≤ Q_A := by
      rw [show PA = (ObjectProperty.singleton
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
            (ModuleCat.of A A))).triangEnvelope from isPerfect_eq_triangEnvelope_single_regular A,
        ObjectProperty.triangEnvelope_le_iff]
      intro Z hZ
      rw [ObjectProperty.singleton_iff] at hZ
      subst hZ
      exact hF0
    exact fun X ↦ hle X.obj X.property
  have hG_all : ∀ Y : PB.FullSubcategory, PA (E.eqv.inverse.obj Y.obj) := by
    let Q_B : ObjectProperty (DerivedCategory (ModuleCat.{u} B)) :=
      PA.inverseImage E.eqv.inverse
    have : Q_B.IsStableUnderRetracts := ⟨fun r hY ↦ PA.prop_of_retract (r.map E.eqv.inverse) hY⟩
    have hle : PB ≤ Q_B := by
      rw [show PB = (ObjectProperty.singleton
          ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
            (ModuleCat.of B B))).triangEnvelope from isPerfect_eq_triangEnvelope_single_regular B,
        ObjectProperty.triangEnvelope_le_iff]
      intro Z hZ
      rw [ObjectProperty.singleton_iff] at hZ
      subst hZ
      exact hG0
    exact fun Y ↦ hle Y.obj Y.property
  let Fp : PA.FullSubcategory ⥤ PB.FullSubcategory := PB.lift (PA.ι ⋙ E.eqv.functor) hF_all
  let Gp : PB.FullSubcategory ⥤ PA.FullSubcategory := PA.lift (PB.ι ⋙ E.eqv.inverse) hG_all
  let e : PA.FullSubcategory ≌ PB.FullSubcategory :=
    { functor := Fp
      inverse := Gp
      unitIso := NatIso.ofComponents
        (fun X ↦ PA.fullyFaithfulι.preimageIso (E.eqv.unitIso.app X.obj))
        (fun {X Y} f ↦ by
          apply ObjectProperty.hom_ext
          exact E.eqv.unitIso.hom.naturality f.hom)
      counitIso := NatIso.ofComponents
        (fun Y ↦ PB.fullyFaithfulι.preimageIso (E.eqv.counitIso.app Y.obj))
        (fun {X Y} f ↦ by
          apply ObjectProperty.hom_ext
          exact E.eqv.counitIso.hom.naturality f.hom)
      functor_unitIso_comp := fun X ↦ by
        apply ObjectProperty.hom_ext
        simp [Fp, Gp] }
  have : Fp.Linear R :=
    { map_smul := fun {X Y} f r ↦ by
        apply ObjectProperty.hom_ext
        change E.eqv.functor.map (r • f.hom) = r • E.eqv.functor.map f.hom
        rw [Functor.map_smul] }
  exact ⟨DerivedMoritaEquivalence.ofPerfectEquivalence R e⟩

/-- Given triangulated full subcategories `P_A ⊆ D(Mod-A)` and `P_B ⊆ D(Mod-B)` containing
perfect complexes and an `R`-linear triangulated equivalence `E : P_A ≌ P_B` sending `A[0]` and
`B[0]` into `Perf`, restricting `E` to `Perf(A) ≌ Perf(B)` yields
`IsDerivedMoritaEquivalent R A B`. -/
private theorem isDerivedMoritaEquivalent_of_fullSubcategory_equiv
    {P_A : ObjectProperty (DerivedCategory (ModuleCat.{u} A))} [P_A.IsTriangulated]
    {P_B : ObjectProperty (DerivedCategory (ModuleCat.{u} B))} [P_B.IsTriangulated]
    (hPA : DerivedDeRham.IsPerfect A ≤ P_A) (hPB : DerivedDeRham.IsPerfect B ≤ P_B)
    (E : LinearTriangulatedEquivalence R P_A.FullSubcategory P_B.FullSubcategory)
    (hF0 : DerivedDeRham.IsPerfect B
      (E.eqv.functor.obj ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A A), hPA _ (ModuleCat.isPerfect_single (ModuleCat.of A A) 0)⟩).obj)
    (hG0 : DerivedDeRham.IsPerfect A
      (E.eqv.inverse.obj ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B), hPB _ (ModuleCat.isPerfect_single (ModuleCat.of B B) 0)⟩).obj) :
    IsDerivedMoritaEquivalent R A B := by
  let PA : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) := DerivedDeRham.IsPerfect A
  let PB : ObjectProperty (DerivedCategory (ModuleCat.{u} B)) := DerivedDeRham.IsPerfect B
  let ιA : PA.FullSubcategory ⥤ P_A.FullSubcategory := P_A.lift PA.ι (fun X ↦ hPA X.obj X.property)
  let ιB : PB.FullSubcategory ⥤ P_B.FullSubcategory := P_B.lift PB.ι (fun X ↦ hPB X.obj X.property)
  have hF_all : ∀ X : PA.FullSubcategory, PB (E.eqv.functor.obj (ιA.obj X)).obj := by
    let Q_A : ObjectProperty PA.FullSubcategory := PB.inverseImage (ιA ⋙ E.eqv.functor ⋙ P_B.ι)
    have : Q_A.IsStableUnderRetracts := ⟨fun r hY ↦
      PB.prop_of_retract (r.map (ιA ⋙ E.eqv.functor ⋙ P_B.ι)) hY⟩
    have hGen := (isTilting_perfectRegularGenerator A).generates
    rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
    have hTop : (⊤ : ObjectProperty PA.FullSubcategory) ≤ Q_A := by
      rw [← hGen, ObjectProperty.triangEnvelope_le_iff]
      intro Z hZ
      rw [ObjectProperty.singleton_iff] at hZ
      subst hZ
      exact hF0
    exact fun X ↦ hTop X trivial
  have hG_all : ∀ Y : PB.FullSubcategory, PA (E.eqv.inverse.obj (ιB.obj Y)).obj := by
    let Q_B : ObjectProperty PB.FullSubcategory := PA.inverseImage (ιB ⋙ E.eqv.inverse ⋙ P_A.ι)
    have : Q_B.IsStableUnderRetracts := ⟨fun r hY ↦
      PA.prop_of_retract (r.map (ιB ⋙ E.eqv.inverse ⋙ P_A.ι)) hY⟩
    have hGen := (isTilting_perfectRegularGenerator B).generates
    rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
    have hTop : (⊤ : ObjectProperty PB.FullSubcategory) ≤ Q_B := by
      rw [← hGen, ObjectProperty.triangEnvelope_le_iff]
      intro Z hZ
      rw [ObjectProperty.singleton_iff] at hZ
      subst hZ
      exact hG0
    exact fun Y ↦ hTop Y trivial
  let Fp : PA.FullSubcategory ⥤ PB.FullSubcategory := PB.lift (ιA ⋙ E.eqv.functor ⋙ P_B.ι) hF_all
  let Gp : PB.FullSubcategory ⥤ PA.FullSubcategory := PA.lift (ιB ⋙ E.eqv.inverse ⋙ P_A.ι) hG_all
  let e : PA.FullSubcategory ≌ PB.FullSubcategory :=
    { functor := Fp
      inverse := Gp
      unitIso := NatIso.ofComponents
        (fun X ↦ PA.fullyFaithfulι.preimageIso (P_A.ι.mapIso (E.eqv.unitIso.app (ιA.obj X))))
        (fun {X Y} f ↦ by
          apply ObjectProperty.hom_ext
          exact congrArg (fun g ↦ P_A.ι.map g) (E.eqv.unitIso.hom.naturality (ιA.map f)))
      counitIso := NatIso.ofComponents
        (fun Y ↦ PB.fullyFaithfulι.preimageIso (P_B.ι.mapIso (E.eqv.counitIso.app (ιB.obj Y))))
        (fun {X Y} f ↦ by
          apply ObjectProperty.hom_ext
          exact congrArg (fun g ↦ P_B.ι.map g) (E.eqv.counitIso.hom.naturality (ιB.map f)))
      functor_unitIso_comp := fun X ↦ by
        apply ObjectProperty.hom_ext
        exact congrArg (fun g ↦ P_B.ι.map g) (E.eqv.functor_unitIso_comp (ιA.obj X)) }
  have : Fp.Linear R :=
    { map_smul := fun {X Y} f r ↦ by
        apply ObjectProperty.hom_ext
        change P_B.ι.map (E.eqv.functor.map (ιA.map (r • f))) =
          r • P_B.ι.map (E.eqv.functor.map (ιA.map f))
        have hιA : ιA.map (r • f) = r • ιA.map f := by
          apply ObjectProperty.hom_ext; rfl
        rw [hιA, Functor.map_smul, Functor.map_smul] }
  exact ⟨DerivedMoritaEquivalence.ofPerfectEquivalence R e⟩

private theorem isPerfect_le_bounded (C : Type u) [Ring C]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    DerivedDeRham.IsPerfect C ≤ DerivedCategory.TStructure.t.bounded := by
  intro X hX
  obtain ⟨P, a, b, ha, hb, _, _, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff X).mp hX
  have hQge : (DerivedCategory.Q.obj P).IsGE a := inferInstance
  have hQle : (DerivedCategory.Q.obj P).IsLE b := inferInstance
  exact ⟨⟨a, DerivedCategory.TStructure.t.isGE_of_iso e a⟩,
    ⟨b, DerivedCategory.TStructure.t.isLE_of_iso e b⟩⟩

private theorem isPerfect_le_isBoundedFgDerived (C : Type u) [Ring C] [IsNoetherianRing C]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    DerivedDeRham.IsPerfect C ≤ isBoundedFgDerived C := by
  rw [isPerfect_eq_triangEnvelope_single_regular C, ObjectProperty.triangEnvelope_le_iff]
  intro X hX
  rw [ObjectProperty.singleton_iff] at hX
  subst hX
  exact isBoundedFgDerived_single_zero C (ModuleCat.of C C)

end RestrictToPerf

/-! ### Section 2: Unified t-Structure Amplitude Bound and Opcycles Truncation -/

section TStructureBound

private lemma exists_max_nonzero_int (P : ℤ → Prop) (d b : ℤ)
    (hb : ∀ i : ℤ, b < i → ¬ P i) (hex : ∃ i : ℤ, d < i ∧ P i) :
    ∃ q : ℤ, d < q ∧ P q ∧ ∀ i : ℤ, q < i → ¬ P i := by
  obtain ⟨i₀, hi₀, hPi₀⟩ := hex
  have hle : i₀ ≤ b := by
    by_contra h
    exact hb i₀ (by omega) hPi₀
  have haux : ∀ n : ℕ, (∃ i : ℤ, d < i ∧ i ≤ d + n ∧ P i) →
      ∃ q : ℤ, d < q ∧ P q ∧ ∀ i : ℤ, q < i → i ≤ d + n → ¬ P i := by
    intro n
    induction n with
    | zero =>
      rintro ⟨i, h1, h2, _⟩
      omega
    | succ k ih =>
      intro h
      by_cases htop : P (d + (k + 1 : ℕ))
      · exact ⟨d + (k + 1 : ℕ), by omega, htop, fun i h1 h2 ↦ by omega⟩
      · obtain ⟨i, h1, h2, hPi⟩ := h
        have hlt : i ≤ d + k := by
          rcases eq_or_lt_of_le h2 with rfl | hlt'
          · exact absurd hPi htop
          · omega
        obtain ⟨q, hq1, hPq, hmax⟩ := ih ⟨i, h1, hlt, hPi⟩
        refine ⟨q, hq1, hPq, fun j hj1 hj2 ↦ ?_⟩
        rcases eq_or_lt_of_le hj2 with rfl | hlt'
        · exact htop
        · exact hmax j hj1 (by omega)
  obtain ⟨q, hq1, hPq, hmax⟩ := haux (b - d).toNat ⟨i₀, hi₀, by omega, hPi₀⟩
  refine ⟨q, hq1, hPq, fun i hi ↦ ?_⟩
  by_cases hib : i ≤ b
  · exact hmax i hi (by omega)
  · exact hb i (by omega)

/-- If `H^r(X) ≠ 0`, there is a nonzero morphism `(B[0])⟦-r⟧ ⟶ X` in `D(Mod-B)`. -/
private lemma exists_nonzero_hom_from_single_regular
    {B : Type u} [Ring B] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (X : DerivedCategory (ModuleCat.{u} B)) (r : ℤ)
    (hX : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) r).obj X)) :
    ∃ f : ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B))⟦-r⟧ ⟶ X, f ≠ 0 := by
  let eH : (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).obj (X⟦r⟧) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) r).obj X :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).shiftIso r 0 r (by omega)).app X
  have hX0 : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).obj (X⟦r⟧)) :=
    fun h0 ↦ hX (IsZero.of_iso h0 eH.symm)
  have hv : ∃ v : (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).obj (X⟦r⟧), v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hX0
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hall x
  obtain ⟨v, hv⟩ := hv
  obtain ⟨g, hg⟩ := (evalH0_bijective (X⟦r⟧)).2 v
  have hg_nz : g ≠ 0 := fun h0 ↦ hv (by rw [← hg, h0, evalH0_zero])
  let eX : (X⟦r⟧)⟦-r⟧ ≅ X :=
    (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} B)) r (-r) 0 (by omega)).symm.app X ≪≫
      (shiftFunctorZero (DerivedCategory (ModuleCat.{u} B)) ℤ).app X
  refine ⟨g⟦-r⟧' ≫ eX.hom, fun h0 ↦ hg_nz ?_⟩
  have h1 : g⟦-r⟧' = 0 := by
    rw [← cancel_mono eX.hom, zero_comp]
    exact h0
  exact (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (-r)).map_injective
    (by rw [h1, Functor.map_zero])

/-- If `K` is strictly `≤ q` and `H^q(K) ≠ 0`, then `K.homology q ≅ K.opcycles q` and
`Q.map (K.toSingleOpcycles q) ≠ 0`. -/
private lemma toSingleOpcycles_of_isStrictlyLE
    {A : Type u} [Ring A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (q : ℤ) [K.IsStrictlyLE q]
    (hK : ¬ IsZero (K.homology q)) :
    Nonempty (K.homology q ≅ K.opcycles q) ∧
      DerivedCategory.Q.map (K.toSingleOpcycles q) ≠ 0 := by
  have hdK : K.d q (q + 1) = 0 :=
    (K.isZero_of_isStrictlyLE q (q + 1) (by omega)).eq_of_tgt _ _
  have hnext : (ComplexShape.up ℤ).next q = q + 1 := ComplexShape.next_eq' _ (by simp)
  have hprev : (ComplexShape.up ℤ).prev q = q - 1 := ComplexShape.prev_eq' _ (by simp)
  have : IsIso (K.homologyι q) := K.isIso_homologyι q (q + 1) hnext hdK
  refine ⟨⟨K.isoHomologyι q (q + 1) hnext hdK⟩, fun hQ0 ↦ hK ?_⟩
  let S := (HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) q).obj (K.opcycles q)
  have hdS_next : S.d q (q + 1) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
  have hdS_prev : S.d (q - 1) q = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
  have : IsIso (S.homologyι q) := S.isIso_homologyι q (q + 1) hnext hdS_next
  have : IsIso (S.pOpcycles q) := S.isIso_pOpcycles (q - 1) q hprev hdS_prev
  have hop : HomologicalComplex.opcyclesMap (K.toSingleOpcycles q) q =
      (HomologicalComplex.singleObjXSelf (.up ℤ) q (K.opcycles q)).inv ≫ S.pOpcycles q := by
    rw [← cancel_epi (K.pOpcycles q)]
    have hp := K.p_opcyclesMap (K.toSingleOpcycles q) q
    rw [hp, K.toSingleOpcycles_f_self q, Category.assoc]
  have : IsIso (HomologicalComplex.opcyclesMap (K.toSingleOpcycles q) q) := by
    rw [hop]; infer_instance
  have hH_iso : IsIso (HomologicalComplex.homologyMap (K.toSingleOpcycles q) q) := by
    have hnat := HomologicalComplex.homologyι_naturality (K.toSingleOpcycles q) q
    have hcomp : IsIso (HomologicalComplex.homologyMap (K.toSingleOpcycles q) q ≫
        S.homologyι q) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap (K.toSingleOpcycles q) q)
      (S.homologyι q)
  have hH_zero : HomologicalComplex.homologyMap (K.toSingleOpcycles q) q = 0 := by
    have hnat := DerivedCategory.homologyFunctorFactors_hom_naturality (K.toSingleOpcycles q) q
    have h0 : (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) q).hom.app K ≫
        HomologicalComplex.homologyMap (K.toSingleOpcycles q) q = 0 := by
      rw [← hnat, hQ0, Functor.map_zero, zero_comp]
    exact (cancel_epi
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) q).hom.app K)).mp
      (h0.trans comp_zero.symm)
  rw [IsZero.iff_id_eq_zero]
  let fH := HomologicalComplex.homologyMap (K.toSingleOpcycles q) q
  let gH := inv fH
  have hid : fH ≫ gH = 𝟙 (K.homology q) := IsIso.hom_inv_id fH
  have hf0 : fH = 0 := hH_zero
  rw [hf0, zero_comp] at hid
  exact hid.symm

/-- Unified t-structure vanishing theorem for any `R`-linear triangulated equivalence between
bounded triangulated subcategories `P_A ⊆ D^b(Mod-A)` and `P_B ⊆ D^b(Mod-B)` with compatible
hearts `H_A`, `H_B` (covering both `D^b(Mod)` and `D^b_{fg}(Mod)`). -/
private theorem vanishing_hom_to_single_of_fullSubcategory_equiv
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    {P_A : ObjectProperty (DerivedCategory (ModuleCat.{u} A))} [P_A.IsTriangulated]
    {P_B : ObjectProperty (DerivedCategory (ModuleCat.{u} B))} [P_B.IsTriangulated]
    (hPA_bdd : P_A ≤ DerivedCategory.TStructure.t.bounded)
    (H_A : ObjectProperty (ModuleCat.{u} A))
    (H_B : ObjectProperty (ModuleCat.{u} B))
    (hHA_iso : ∀ {X Y : ModuleCat.{u} A}, (X ≅ Y) → H_A X → H_A Y)
    (hHA_reg : H_A (ModuleCat.of A A))
    (hHB_reg : H_B (ModuleCat.of B B))
    (hA_single : ∀ N : ModuleCat.{u} A, H_A N →
      P_A ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N))
    (hB_single : ∀ M : ModuleCat.{u} B, H_B M →
      P_B ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M))
    (hA_hom : ∀ X : DerivedCategory (ModuleCat.{u} A), P_A X → ∀ n : ℤ,
      H_A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X))
    (E : LinearTriangulatedEquivalence R P_A.FullSubcategory P_B.FullSubcategory) :
    ∃ d : ℤ, ∀ (M : ModuleCat.{u} B), H_B M → ∀ n : ℤ, n < -d →
      ∀ f : (E.eqv.functor.obj ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A A), hA_single _ hHA_reg⟩).obj ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj M, f = 0 := by
  let F := E.eqv.functor
  let G := E.eqv.inverse
  let A₀ : P_A.FullSubcategory :=
    ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A),
      hA_single _ hHA_reg⟩
  let B₀ : P_B.FullSubcategory :=
    ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B),
      hB_single _ hHB_reg⟩
  obtain ⟨d, hd⟩ := (hPA_bdd _ (G.obj B₀).property).2
  -- Claim 1: For every `N ∈ H_A`, `F(N[0]) ∈ D^{≥ -d}`.
  have hClaim1 : ∀ (N : ModuleCat.{u} A) (hN : H_A N),
      (F.obj ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N,
        hA_single N hN⟩).obj.IsGE (-d) := by
    intro N hN
    let N₀ : P_A.FullSubcategory :=
      ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N, hA_single N hN⟩
    rw [DerivedCategory.isGE_iff]
    intro r hr
    by_contra hnz
    obtain ⟨f, hf_nz⟩ := exists_nonzero_hom_from_single_regular (F.obj N₀).obj r hnz
    let fP : B₀⟦-r⟧ ⟶ F.obj N₀ :=
      ObjectProperty.homMk ((P_B.ι.commShiftIso (-r)).hom.app B₀ ≫ f)
    let gP : (G.obj B₀)⟦-r⟧ ⟶ N₀ :=
      (G.commShiftIso (-r)).inv.app B₀ ≫ G.map fP ≫ (E.eqv.unitIso.inv.app N₀)
    have hg_nz : P_A.ι.map gP ≠ 0 := by
      intro h0
      have hgP0 : gP = 0 := P_A.ι.map_injective (by rw [h0, Functor.map_zero])
      have hGf0 : G.map fP = 0 := by
        rw [← cancel_epi ((G.commShiftIso (-r)).inv.app B₀),
          ← cancel_mono (E.eqv.unitIso.inv.app N₀), comp_zero, zero_comp]
        simpa [gP, Category.assoc] using hgP0
      have hfP0 : fP = 0 := G.map_injective (by rw [hGf0, Functor.map_zero])
      have hf0 : (P_B.ι.commShiftIso (-r)).hom.app B₀ ≫ f = 0 := by
        simpa [fP] using congrArg P_B.ι.map hfP0
      exact hf_nz (by
        rw [← cancel_epi ((P_B.ι.commShiftIso (-r)).hom.app B₀), comp_zero]
        exact hf0)
    have hGB_le₀ : DerivedCategory.TStructure.t.IsLE
        ((P_A.ι ⋙ shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-r)).obj (G.obj B₀))
        (d + r) :=
      DerivedCategory.TStructure.t.isLE_shift (G.obj B₀).obj d (-r) (d + r) (by omega)
    have hGB_le : (P_A.ι.obj ((G.obj B₀)⟦-r⟧)).IsLE (d + r) :=
      DerivedCategory.TStructure.t.isLE_of_iso ((P_A.ι.commShiftIso (-r)).symm.app (G.obj B₀))
        (d + r)
    have hN_ge : (P_A.ι.obj N₀).IsGE 0 := by
      change ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N).IsGE 0
      infer_instance
    exact hg_nz (DerivedCategory.TStructure.t.zero (P_A.ι.map gP) (d + r) 0 (by omega))
  -- Claim 2: For every `M ∈ H_B`, `G(M[0]) ∈ D^{≤ d}`.
  have hClaim2 : ∀ (M : ModuleCat.{u} B) (hM : H_B M),
      (G.obj ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M,
        hB_single M hM⟩).obj.IsLE d := by
    intro M hM
    let M₀ : P_B.FullSubcategory :=
      ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M, hB_single M hM⟩
    by_contra hnotle
    rw [DerivedCategory.isLE_iff] at hnotle
    push Not at hnotle
    obtain ⟨b₀, hb₀⟩ := (hPA_bdd _ (G.obj M₀).property).2
    have hb_van : ∀ i : ℤ, b₀ < i →
        ¬ ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (G.obj M₀).obj) :=
      fun i hi ↦ not_not.mpr (DerivedCategory.isZero_of_isLE (G.obj M₀).obj b₀ i hi)
    obtain ⟨q, hqd, hq_nz, hq_max⟩ := exists_max_nonzero_int
      (fun i ↦ ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (G.obj M₀).obj))
      d b₀ hb_van hnotle
    have hY_le_q : (G.obj M₀).obj.IsLE q :=
      (DerivedCategory.isLE_iff _ q).mpr fun i hi ↦ not_not.mp (hq_max i hi)
    obtain ⟨K, hKle, ⟨eK⟩⟩ := (G.obj M₀).obj.exists_iso_Q_obj_of_isLE q
    let eHq : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) q).obj (G.obj M₀).obj ≅
        K.homology q :=
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) q).mapIso eK ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) q).app K
    have hK_nz : ¬ IsZero (K.homology q) := fun h0 ↦ hq_nz (IsZero.of_iso h0 eHq)
    obtain ⟨⟨eHop⟩, hφ_nz⟩ := toSingleOpcycles_of_isStrictlyLE K q hK_nz
    let W := K.opcycles q
    have hW_mem : H_A W :=
      hHA_iso (eHq ≪≫ eHop) (hA_hom (G.obj M₀).obj (G.obj M₀).property q)
    let W₀ : P_A.FullSubcategory :=
      ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj W, hA_single W hW_mem⟩
    let eWsh : (DerivedCategory.singleFunctor (ModuleCat.{u} A) q).obj W ≅ W₀.obj⟦-q⟧ :=
      (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso (-q) q 0 (by omega)).app W).symm
    let φ : (G.obj M₀).obj ⟶ W₀.obj⟦-q⟧ :=
      eK.hom ≫ DerivedCategory.Q.map (K.toSingleOpcycles q) ≫ eWsh.hom
    have hφ'_nz : φ ≠ 0 := by
      intro h0
      apply hφ_nz
      rw [← cancel_epi eK.hom, ← cancel_mono eWsh.hom, comp_zero, zero_comp]
      simpa [φ, Category.assoc] using h0
    let φP : G.obj M₀ ⟶ W₀⟦-q⟧ :=
      ObjectProperty.homMk (φ ≫ (P_A.ι.commShiftIso (-q)).inv.app W₀)
    let ψP : M₀ ⟶ (F.obj W₀)⟦-q⟧ :=
      (E.eqv.counitIso.inv.app M₀) ≫ F.map φP ≫ (F.commShiftIso (-q)).hom.app W₀
    have hψ_nz : P_B.ι.map ψP ≠ 0 := by
      intro h0
      have hψP0 : ψP = 0 := P_B.ι.map_injective (by rw [h0, Functor.map_zero])
      have hFφ0 : F.map φP = 0 := by
        rw [← cancel_epi (E.eqv.counitIso.inv.app M₀),
          ← cancel_mono ((F.commShiftIso (-q)).hom.app W₀), comp_zero, zero_comp]
        simpa [ψP, Category.assoc] using hψP0
      have hφP0 : φP = 0 := F.map_injective (by rw [hFφ0, Functor.map_zero])
      have hφ0 : φ ≫ (P_A.ι.commShiftIso (-q)).inv.app W₀ = 0 := by
        simpa [φP] using congrArg P_A.ι.map hφP0
      exact hφ'_nz (by
        rw [← cancel_mono ((P_A.ι.commShiftIso (-q)).inv.app W₀), zero_comp]; exact hφ0)
    have hFW_ge : (F.obj W₀).obj.IsGE (-d) := hClaim1 W hW_mem
    have hFWsh_ge₀ : DerivedCategory.TStructure.t.IsGE
        ((P_B.ι ⋙ shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (-q)).obj (F.obj W₀))
        (q - d) :=
      DerivedCategory.TStructure.t.isGE_shift (F.obj W₀).obj (-d) (-q) (q - d) (by omega)
    have hFWsh_ge : (P_B.ι.obj ((F.obj W₀)⟦-q⟧)).IsGE (q - d) :=
      DerivedCategory.TStructure.t.isGE_of_iso ((P_B.ι.commShiftIso (-q)).symm.app (F.obj W₀))
        (q - d)
    have hM_le : (P_B.ι.obj M₀).IsLE 0 := by
      change ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M).IsLE 0
      infer_instance
    exact hψ_nz (DerivedCategory.TStructure.t.zero (P_B.ι.map ψP) 0 (q - d) (by omega))
  -- Deduce vanishing of `Hom(F(A[0]), M[n])` for `M ∈ H_B` and `n < -d`.
  refine ⟨d, fun M hM n hn f ↦ ?_⟩
  let M₀ : P_B.FullSubcategory :=
    ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M, hB_single M hM⟩
  let eMsh : (DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj M ≅ M₀.obj⟦-n⟧ :=
    (((DerivedCategory.singleFunctors (ModuleCat.{u} B)).shiftIso (-n) n 0 (by omega)).app M).symm
  let fP : F.obj A₀ ⟶ M₀⟦-n⟧ :=
    ObjectProperty.homMk (f ≫ eMsh.hom ≫ (P_B.ι.commShiftIso (-n)).inv.app M₀)
  let gP : A₀ ⟶ (G.obj M₀)⟦-n⟧ :=
    (E.eqv.unitIso.hom.app A₀) ≫ G.map fP ≫ (G.commShiftIso (-n)).hom.app M₀
  have hGM_le : (G.obj M₀).obj.IsLE d := hClaim2 M hM
  have hGMsh_le : ((G.obj M₀).obj⟦-n⟧).IsLE (d + n) :=
    DerivedCategory.TStructure.t.isLE_shift (G.obj M₀).obj d (-n) (d + n) (by omega)
  have hH0_zero : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
      ((G.obj M₀).obj⟦-n⟧)) :=
    DerivedCategory.isZero_of_isLE _ (d + n) 0 (by omega)
  have hg_zero : P_A.ι.map gP ≫ (P_A.ι.commShiftIso (-n)).hom.app (G.obj M₀) = 0 := by
    apply (evalH0_bijective ((G.obj M₀).obj⟦-n⟧)).1
    have hsub : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
        ((G.obj M₀).obj⟦-n⟧)) :=
      ⟨fun x y ↦ by
        have h1 : (𝟙 _ : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
            ((G.obj M₀).obj⟦-n⟧) ⟶ _) = 0 := (IsZero.iff_id_eq_zero _).mp hH0_zero
        have hx := congrArg (fun φ ↦ φ.hom x) h1
        have hy := congrArg (fun φ ↦ φ.hom y) h1
        exact hx.trans hy.symm⟩
    exact Subsingleton.elim _ _
  have hgP0 : gP = 0 := P_A.ι.map_injective (by
    rw [Functor.map_zero, ← cancel_mono ((P_A.ι.commShiftIso (-n)).hom.app (G.obj M₀)), zero_comp]
    exact hg_zero)
  have hGf0 : G.map fP = 0 := by
    rw [← cancel_epi (E.eqv.unitIso.hom.app A₀),
      ← cancel_mono ((G.commShiftIso (-n)).hom.app M₀), comp_zero, zero_comp]
    simpa [gP, Category.assoc] using hgP0
  have hfP0 : fP = 0 := G.map_injective (by rw [hGf0, Functor.map_zero])
  have hfe : f ≫ eMsh.hom ≫ (P_B.ι.commShiftIso (-n)).inv.app M₀ = 0 := by
    simpa [fP] using congrArg P_B.ι.map hfP0
  rw [← cancel_mono (eMsh.hom ≫ (P_B.ι.commShiftIso (-n)).inv.app M₀), zero_comp]
  exact hfe

/-- If `K` is bounded-above projective with `K.IsGE a`, `K.IsStrictlyLE b`, `Q(K) ≅ T`, and
`Hom_D(T, (K.opcycles (m - 1))[m - 1]) = 0` for `m ≤ min a b`, then `K.opcycles m` is a retract
of `K.X m`, `K.truncGE m` is strictly bounded on `[m, b]`, and `Q(K.truncGE m) ≅ T`. -/
private theorem truncGE_retract_opcycles
    {B : Type u} [Ring B] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    {T : DerivedCategory (ModuleCat.{u} B)}
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (a b m : ℤ)
    [K.IsGE a] [K.IsStrictlyLE b] (hKproj : ∀ i : ℤ, Projective (K.X i))
    (eK : DerivedCategory.Q.obj K ≅ T) (hma : m ≤ a) (hmb : m ≤ b)
    (hvan : ∀ f : T ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} B) (m - 1)).obj
        (K.opcycles (m - 1)), f = 0) :
    Nonempty (Retract (K.opcycles m) (K.X m)) ∧
      (K.truncGE m).IsStrictlyGE m ∧ (K.truncGE m).IsStrictlyLE b ∧
      Nonempty (DerivedCategory.Q.obj (K.truncGE m) ≅ T) := by
  have : K.IsKProjective := CochainComplex.isKProjective_of_projective K b
  have hQf : DerivedCategory.Q.map (K.toSingleOpcycles (m - 1)) = 0 := by
    rw [← cancel_epi eK.inv, comp_zero]
    exact hvan (eK.inv ≫ DerivedCategory.Q.map (K.toSingleOpcycles (m - 1)))
  have hQh : DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ _).map (K.toSingleOpcycles (m - 1))) = 0 := by
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)).hom.app _),
      DerivedCategory.quotientCompQhIso_hom_naturality, hQf, comp_zero, zero_comp]
  have hq : (HomotopyCategory.quotient _ _).map (K.toSingleOpcycles (m - 1)) = 0 :=
    (CochainComplex.IsKProjective.Qh_map_bijective K _).1 (by rw [hQh, Functor.map_zero])
  obtain ⟨h⟩ := (HomotopyCategory.quotient_map_eq_zero_iff (K.toSingleOpcycles (m - 1))).mp hq
  have hret : Retract (K.opcycles m) (K.X m) :=
    K.retractOpcyclesOfHomotopy (by omega : (m - 1) + 1 = m) h
  have hKge_m : K.IsGE m := K.isGE_of_ge m a hma
  have hqiso : QuasiIso (K.πTruncGE m) := (K.quasiIso_πTruncGE_iff m).mpr hKge_m
  have hle : (K.truncGE m).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact IsZero.of_iso (K.isZero_of_isStrictlyLE b i hi) (K.truncGEXIso m i (by omega))
  exact ⟨⟨hret⟩, inferInstance, hle,
    ⟨(asIso (DerivedCategory.Q.map (K.πTruncGE m))).symm ≪≫ eK⟩⟩

/-- For a bounded fg derived equivalence `D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)` over left Noetherian
rings, `F(A[0])` is perfect in `D(Mod-B)`. -/
private theorem isPerfect_of_boundedFgEquiv
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] [IsNoetherianRing A] [IsNoetherianRing B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (E : LinearTriangulatedEquivalence R
      (isBoundedFgDerived A).FullSubcategory
      (isBoundedFgDerived B).FullSubcategory) :
    DerivedDeRham.IsPerfect B (E.eqv.functor.obj (boundedFgDerivedRegularObj A)).obj := by
  let H_A : ObjectProperty (ModuleCat.{u} A) := fun M ↦ Module.Finite A M
  let H_B : ObjectProperty (ModuleCat.{u} B) := fun M ↦ Module.Finite B M
  obtain ⟨d, hd⟩ := vanishing_hom_to_single_of_fullSubcategory_equiv
    (P_A := isBoundedFgDerived A) (P_B := isBoundedFgDerived B)
    (fun _ h ↦ h.1) H_A H_B
    (fun e hX ↦ by have : Module.Finite A _ := hX; exact Module.Finite.equiv e.toLinearEquiv)
    inferInstance inferInstance
    (fun N hN ↦ by have : Module.Finite A N := hN; exact isBoundedFgDerived_single_zero A N)
    (fun M hM ↦ by have : Module.Finite B M := hM; exact isBoundedFgDerived_single_zero B M)
    (fun X hX n ↦ hX.2 n) E
  let T : DerivedCategory (ModuleCat.{u} B) :=
    (E.eqv.functor.obj (boundedFgDerivedRegularObj A)).obj
  have hT_prop : isBoundedFgDerived B T :=
    (E.eqv.functor.obj (boundedFgDerivedRegularObj A)).property
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hT_prop.1
  obtain ⟨K, hKle, ⟨eK⟩⟩ := T.exists_iso_Q_obj_of_isLE b
  have hK_fin : ∀ i : ℤ, Module.Finite B (K.homology i) := fun i ↦ by
    have : Module.Finite B ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj T) :=
      hT_prop.2 i
    exact Module.Finite.equiv (((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).mapIso eK ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) i).app K).toLinearEquiv)
  obtain ⟨L, φ, hLle, hφ, hLff⟩ := CochainComplex.exists_quasiIso_finite_free K b hK_fin
  let eL : DerivedCategory.Q.obj L ≅ T :=
    asIso (DerivedCategory.Q.map φ) ≪≫ eK.symm
  have hL_ge : L.IsGE a := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hZ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj T) :=
      DerivedCategory.isZero_of_isGE T a i hi
    exact IsZero.of_iso hZ
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).mapIso eL.symm ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) i).app L).symm)
  have hL_proj : ∀ i : ℤ, Projective (L.X i) := fun i ↦ by
    have : Module.Free B (L.X i) := (hLff i).1
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis B (L.X i))
  let m : ℤ := min (min a (-d)) b
  have hm_fin : Module.Finite B (L.opcycles (m - 1)) := by
    have : Module.Finite B (L.X (m - 1)) := (hLff (m - 1)).2
    exact Module.Finite.of_surjective (L.pOpcycles (m - 1)).hom
      ((ModuleCat.epi_iff_surjective (L.pOpcycles (m - 1))).mp inferInstance)
  obtain ⟨⟨rOp⟩, hge', hle', ⟨e'⟩⟩ := truncGE_retract_opcycles L a b m hL_proj eL
    (by omega) (by omega) (fun f ↦ hd (L.opcycles (m - 1)) hm_fin (m - 1) (by omega) f)
  rw [DerivedCategory.isPerfect_iff]
  refine ⟨L.truncGE m, m, b, hge', hle', fun i ↦ ?_, fun i ↦ ?_, ⟨e'⟩⟩
  · rcases lt_trichotomy i m with him | rfl | him
    · have hZ : IsZero ((L.truncGE m).X i) := (L.truncGE m).isZero_of_isStrictlyGE m i him
      have : Subsingleton ((L.truncGE m).X i) :=
        ⟨fun x y ↦ by
          have h1 : (𝟙 ((L.truncGE m).X i)) = 0 := (IsZero.iff_id_eq_zero _).mp hZ
          exact (congrArg (fun ψ ↦ ψ.hom x) h1).trans (congrArg (fun ψ ↦ ψ.hom y) h1).symm⟩
      exact Module.Finite.of_surjective (0 : B →ₗ[B] (L.truncGE m).X i)
        fun y ↦ ⟨0, Subsingleton.elim _ _⟩
    · have : Module.Finite B (L.X m) := (hLff m).2
      have hOp_fin : Module.Finite B (L.opcycles m) :=
        Module.Finite.of_surjective rOp.r.hom fun y ↦
          ⟨rOp.i.hom y, by
            change (rOp.i ≫ rOp.r).hom y = y
            rw [rOp.retract]; rfl⟩
      exact Module.Finite.equiv (L.truncGEXIsoOpcycles m).symm.toLinearEquiv
    · have : Module.Finite B (L.X i) := (hLff i).2
      exact Module.Finite.equiv (L.truncGEXIso m i him).symm.toLinearEquiv
  · rcases lt_trichotomy i m with him | rfl | him
    · have hZ : IsZero ((L.truncGE m).X i) := (L.truncGE m).isZero_of_isStrictlyGE m i him
      have : Subsingleton ((L.truncGE m).X i) :=
        ⟨fun x y ↦ by
          have h1 : (𝟙 ((L.truncGE m).X i)) = 0 := (IsZero.iff_id_eq_zero _).mp hZ
          exact (congrArg (fun ψ ↦ ψ.hom x) h1).trans (congrArg (fun ψ ↦ ψ.hom y) h1).symm⟩
      exact Module.Projective.of_split (0 : (L.truncGE m).X i →ₗ[B] B)
        (0 : B →ₗ[B] (L.truncGE m).X i) (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    · have : Module.Free B (L.X m) := (hLff m).1
      have hOp_proj : Module.Projective B (L.opcycles m) :=
        Module.Projective.of_split rOp.i.hom rOp.r.hom (by
          ext x
          change (rOp.i ≫ rOp.r).hom x = x
          rw [rOp.retract]; rfl)
      exact Module.Projective.of_equiv (L.truncGEXIsoOpcycles m).symm.toLinearEquiv
    · have : Module.Free B (L.X i) := (hLff i).1
      exact Module.Projective.of_equiv (L.truncGEXIso m i him).symm.toLinearEquiv

/-- For a bounded derived equivalence `D^b(Mod-A) ≌ D^b(Mod-B)`, `Bounded.ι(F(A[0]))` is isomorphic
to `Q(P)` for a bounded complex `P` of projective `B`-modules. -/
private theorem exists_bounded_projective_of_boundedEquiv
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (E : LinearTriangulatedEquivalence R
      (DerivedCategory.Bounded (ModuleCat.{u} A))
      (DerivedCategory.Bounded (ModuleCat.{u} B))) :
    ∃ (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ (∀ i : ℤ, Projective (P.X i)) ∧
        Nonempty (DerivedCategory.Q.obj P ≅
          DerivedCategory.Bounded.ι.obj (E.eqv.functor.obj
            ((DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} A) 0).obj
              (ModuleCat.of A A)))) := by
  obtain ⟨d, hd⟩ := vanishing_hom_to_single_of_fullSubcategory_equiv
    (P_A := DerivedCategory.TStructure.t.bounded)
    (P_B := DerivedCategory.TStructure.t.bounded)
    le_rfl (⊤ : ObjectProperty (ModuleCat.{u} A)) (⊤ : ObjectProperty (ModuleCat.{u} B))
    (fun _ _ ↦ trivial) trivial trivial
    (fun N _ ↦ ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩)
    (fun M _ ↦ ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩)
    (fun _ _ _ ↦ trivial) E
  let Tb : DerivedCategory.Bounded (ModuleCat.{u} B) :=
    E.eqv.functor.obj
      ((DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
  obtain ⟨K, a, b, hKge, hKle, hKproj, ⟨eK⟩⟩ :=
    DerivedCategory.exists_projective_isGE_isStrictlyLE_of_bounded Tb
  let m : ℤ := min (min a (-d)) b
  obtain ⟨⟨rOp⟩, hge', hle', ⟨e'⟩⟩ := truncGE_retract_opcycles K a b m hKproj eK
    (by omega) (by omega) (fun f ↦ hd (K.opcycles (m - 1)) trivial (m - 1) (by omega) f)
  refine ⟨K.truncGE m, m, b, hge', hle', fun i ↦ ?_, ⟨e'⟩⟩
  rcases lt_trichotomy i m with him | rfl | him
  · exact Projective.of_iso ((isZero_zero _).iso
      ((K.truncGE m).isZero_of_isStrictlyGE m i him)) inferInstance
  · have : Projective (K.X m) := hKproj m
    have hOp_proj : Projective (K.opcycles m) :=
      { factors := fun f e _ ↦
          ⟨rOp.i ≫ Projective.factorThru (rOp.r ≫ f) e, by
            rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, rOp.retract,
              Category.id_comp]⟩ }
    exact Projective.of_iso (K.truncGEXIsoOpcycles m).symm hOp_proj
  · exact Projective.of_iso (K.truncGEXIso m i him).symm (hKproj i)

end TStructureBound

/-! ### Section 3: Bottom-Up Free-Complex Shrinking -/

/-- A bounded cochain complex of free `B`-modules with explicit index types `I i : Type u` that are
empty outside `[a, b]`. -/
private structure BoundedFreeComplex (B : Type u) [Ring B] (a b : ℤ) where
  I : ℤ → Type u
  d : ∀ i j : ℤ, ModuleCat.of B (I i →₀ B) ⟶ ModuleCat.of B (I j →₀ B)
  shape : ∀ i j : ℤ, ¬ (ComplexShape.up ℤ).Rel i j → d i j = 0
  d_comp_d' : ∀ i j k : ℤ, (ComplexShape.up ℤ).Rel i j → (ComplexShape.up ℤ).Rel j k →
    d i j ≫ d j k = 0
  empty_out : ∀ i : ℤ, i < a ∨ b < i → IsEmpty (I i)

section FreeShrinking

variable {B : Type u} [Ring B]

private noncomputable def BoundedFreeComplex.toComplex {a b : ℤ} (F : BoundedFreeComplex B a b) :
    CochainComplex (ModuleCat.{u} B) ℤ where
  X i := ModuleCat.of B (F.I i →₀ B)
  d := F.d
  shape := F.shape
  d_comp_d' := F.d_comp_d'

private lemma BoundedFreeComplex.isStrictlyGE {a b : ℤ} (F : BoundedFreeComplex B a b) :
    F.toComplex.IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  have : IsEmpty (F.I i) := F.empty_out i (Or.inl hi)
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Finsupp.ext fun j ↦ (IsEmpty.false j).elim

private lemma BoundedFreeComplex.isStrictlyLE {a b : ℤ} (F : BoundedFreeComplex B a b) :
    F.toComplex.IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have : IsEmpty (F.I i) := F.empty_out i (Or.inr hi)
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Finsupp.ext fun j ↦ (IsEmpty.false j).elim

/-- Every bounded complex `P` of projective `B`-modules on `[a, b]` is a retract (in `Ch(Mod-B)`)
of a `BoundedFreeComplex B a b`. -/
private theorem exists_retract_boundedFreeComplex_of_bounded_projective
    (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hPproj : ∀ i : ℤ, Projective (P.X i)) :
    ∃ F : BoundedFreeComplex B a b, Nonempty (Retract P F.toComplex) := by
  let I : ℤ → Type u := fun i ↦ { x : P.X i // a ≤ i ∧ i ≤ b }
  let ε (i : ℤ) : ModuleCat.of B (I i →₀ B) ⟶ P.X i :=
    ModuleCat.ofHom (Finsupp.linearCombination B (fun x : I i ↦ x.val))
  have hσε : ∀ i : ℤ, ∃ σ : P.X i ⟶ ModuleCat.of B (I i →₀ B), σ ≫ ε i = 𝟙 (P.X i) := fun i ↦ by
    by_cases hi : a ≤ i ∧ i ≤ b
    · have hepi : Epi (ε i) := (ModuleCat.epi_iff_surjective (ε i)).mpr fun v ↦
        ⟨Finsupp.single ⟨v, hi⟩ (1 : B), by
          change Finsupp.linearCombination B (fun x : I i ↦ x.val) (Finsupp.single ⟨v, hi⟩ 1) = v
          rw [Finsupp.linearCombination_single, one_smul]⟩
      have : Projective (P.X i) := hPproj i
      exact ⟨Projective.factorThru (𝟙 (P.X i)) (ε i), Projective.factorThru_comp _ _⟩
    · have hZ : IsZero (P.X i) := by
        rcases lt_or_ge i a with hia | hia
        · exact P.isZero_of_isStrictlyGE a i hia
        · exact P.isZero_of_isStrictlyLE b i (by omega)
      exact ⟨0, hZ.eq_of_src _ _⟩
  choose σ hσ using hσε
  let F : BoundedFreeComplex B a b :=
    { I := I
      d := fun i j ↦ ε i ≫ P.d i j ≫ σ j
      shape := fun i j hij ↦ by rw [P.shape i j hij, zero_comp, comp_zero]
      d_comp_d' := fun i j k hij hjk ↦ by
        rw [Category.assoc, Category.assoc, ← Category.assoc (σ j), hσ j, Category.id_comp,
          ← Category.assoc (P.d i j), P.d_comp_d' i j k hij hjk, zero_comp, comp_zero]
      empty_out := fun i hi ↦ ⟨fun x ↦ by omega⟩ }
  refine ⟨F, ⟨{
    i :=
      { f := σ
        comm' := fun i j _ ↦ by
          change σ i ≫ ε i ≫ P.d i j ≫ σ j = P.d i j ≫ σ j
          rw [← Category.assoc, hσ i, Category.id_comp] }
    r :=
      { f := ε
        comm' := fun i j _ ↦ by
          change ε i ≫ P.d i j = (ε i ≫ P.d i j ≫ σ j) ≫ ε j
          rw [Category.assoc, Category.assoc, hσ j, Category.comp_id] }
    retract := by
      apply HomologicalComplex.hom_ext
      intro i
      exact hσ i }⟩⟩

/-- **Degree-`k` bottom-up shrinking step**: given `F : BoundedFreeComplex B a b` with
`∀ i < k, Finite (F.I i)` and `T` a retract of `Q(F)` satisfying `HasConstCoprodCompactness T`,
there exists a subcomplex `F' : BoundedFreeComplex B a b` with `∀ i < k + 1, Finite (F'.I i)`
such that `T` is still a retract of `Q(F')`. -/
private theorem shrink_at_degree [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    {T : DerivedCategory (ModuleCat.{u} B)} (hComp : HasConstCoprodCompactness T)
    {a b : ℤ} (F : BoundedFreeComplex B a b) (k : ℤ)
    (hfin : ∀ i : ℤ, i < k → Finite (F.I i))
    (r : Retract T (DerivedCategory.Q.obj F.toComplex)) :
    ∃ F' : BoundedFreeComplex B a b,
      (∀ i : ℤ, i < k + 1 → Finite (F'.I i)) ∧
      Nonempty (Retract T (DerivedCategory.Q.obj F'.toComplex)) := by
  -- Collect the finite subset `S₀ ⊆ F.I k` covering the image of `F.d (k - 1) k`.
  have : Finite (F.I (k - 1)) := hfin (k - 1) (by omega)
  let _ : DecidableEq (F.I k) := Classical.decEq (F.I k)
  let Uprev : Finset (F.I (k - 1)) := (Set.finite_univ (α := F.I (k - 1))).toFinset
  let S₀ : Finset (F.I k) :=
    Uprev.biUnion fun x ↦ ((F.d (k - 1) k).hom (Finsupp.single x (1 : B))).support
  have hsum_apply : ∀ (s : Finset (F.I (k - 1))) (g : F.I (k - 1) → (F.I k →₀ B)) (j : F.I k),
      (∑ x ∈ s, g x) j = ∑ x ∈ s, g x j := fun s g j ↦ by simp
  have hd_supp : ∀ (v : F.I (k - 1) →₀ B) (j : F.I k),
      ((F.d (k - 1) k).hom v) j ≠ 0 → j ∈ S₀ := by
    intro v j hj
    have hv : v = ∑ x ∈ v.support, v x • Finsupp.single x (1 : B) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun x _ ↦ by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hv, map_sum, hsum_apply] at hj
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [LinearMap.map_smul, smul_apply] at hx
    have hx' : ((F.d (k - 1) k).hom (Finsupp.single x (1 : B))) j ≠ 0 := by
      intro h0; exact hx (by rw [h0, smul_zero])
    exact Finset.mem_biUnion.mpr
      ⟨x, (Set.Finite.mem_toFinset _).mpr trivial, Finsupp.mem_support_iff.mpr hx'⟩
  -- Chain map `π₀ : F ⟶ single k (S₀ᶜ →₀ B)`.
  let p₀ : ModuleCat.of B (F.I k →₀ B) ⟶ ModuleCat.of B (↥((S₀ : Set (F.I k))ᶜ) →₀ B) :=
    ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B) (S₀ : Set (F.I k))ᶜ)
  let π₀ : F.toComplex ⟶
      (HomologicalComplex.single (ModuleCat.{u} B) (.up ℤ) k).obj
        (ModuleCat.of B (↥((S₀ : Set (F.I k))ᶜ) →₀ B)) :=
    HomologicalComplex.mkHomToSingle p₀ fun i hi ↦ by
      have hik : i = k - 1 := by
        change i + 1 = k at hi
        omega
      subst hik
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      ext ⟨j, hj⟩
      change ((F.d (k - 1) k).hom v) j = 0
      by_contra hnz
      exact hj (hd_supp v j hnz)
  -- Apply `HasConstCoprodCompactness T` to `r.i ≫ Q(π₀)`.
  let f₀ : T ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} B) k).obj
      (ModuleCat.of B (↥((S₀ : Set (F.I k))ᶜ) →₀ B)) :=
    r.i ≫ DerivedCategory.Q.map π₀
  obtain ⟨S₁, hS₁⟩ := hComp k (↥((S₀ : Set (F.I k))ᶜ)) f₀
  -- Enlarge `S₀` to `Fk := S₀ ∪ S₁.image Subtype.val`.
  let Fk : Finset (F.I k) := S₀ ∪ S₁.image Subtype.val
  have hS₀_sub : S₀ ⊆ Fk := Finset.subset_union_left
  let pFk : ModuleCat.of B (F.I k →₀ B) ⟶ ModuleCat.of B (↥((Fk : Set (F.I k))ᶜ) →₀ B) :=
    ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B) (Fk : Set (F.I k))ᶜ)
  let π : F.toComplex ⟶
      (HomologicalComplex.single (ModuleCat.{u} B) (.up ℤ) k).obj
        (ModuleCat.of B (↥((Fk : Set (F.I k))ᶜ) →₀ B)) :=
    HomologicalComplex.mkHomToSingle pFk fun i hi ↦ by
      have hik : i = k - 1 := by
        change i + 1 = k at hi
        omega
      subst hik
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      ext ⟨j, hj⟩
      change ((F.d (k - 1) k).hom v) j = 0
      by_contra hnz
      exact hj (hS₀_sub (hd_supp v j hnz))
  -- Factor `π` through `π₀ ≫ single(lsubtypeDomain S₁ᶜ)` to deduce `r.i ≫ Q(π) = 0`.
  let qmap : ↥((S₁ : Set ↥((S₀ : Set (F.I k))ᶜ))ᶜ) → ↥((Fk : Set (F.I k))ᶜ) := fun ⟨⟨j, hj₀⟩, hj₁⟩ ↦
    ⟨j, fun hjFk ↦ by
      rcases Finset.mem_union.mp hjFk with h0 | h1
      · exact hj₀ h0
      · obtain ⟨⟨j', hj'⟩, hj'S₁, heq⟩ := Finset.mem_image.mp h1
        dsimp at heq
        subst heq
        exact hj₁ hj'S₁⟩
  let q_lin : ModuleCat.of B (↥((S₁ : Set ↥((S₀ : Set (F.I k))ᶜ))ᶜ) →₀ B) ⟶
      ModuleCat.of B (↥((Fk : Set (F.I k))ᶜ) →₀ B) :=
    ModuleCat.ofHom (Finsupp.lmapDomain B B qmap)
  have hqmap_inj : Function.Injective qmap := fun ⟨⟨j₁, _⟩, _⟩ ⟨⟨j₂, _⟩, _⟩ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥((Fk : Set (F.I k))ᶜ) → F.I k) h))
  have hπ_fac : π = π₀ ≫
      (HomologicalComplex.single (ModuleCat.{u} B) (.up ℤ) k).map
        (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B)
          (S₁ : Set ↥((S₀ : Set (F.I k))ᶜ))ᶜ) ≫ q_lin) := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hik : i = k
    · subst hik
      have hπf : π.f i = pFk ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) i _).inv :=
        HomologicalComplex.mkHomToSingle_f (K := F.toComplex) pFk _
      have hπ₀f : π₀.f i = p₀ ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) i _).inv :=
        HomologicalComplex.mkHomToSingle_f (K := F.toComplex) p₀ _
      rw [HomologicalComplex.comp_f, hπf, hπ₀f]
      have hsing : ((HomologicalComplex.single (ModuleCat.{u} B) (.up ℤ) i).map
            (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B)
              (S₁ : Set ↥((S₀ : Set (F.I i))ᶜ))ᶜ) ≫ q_lin)).f i =
          (HomologicalComplex.singleObjXSelf (.up ℤ) i _).hom ≫
            (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B)
              (S₁ : Set ↥((S₀ : Set (F.I i))ᶜ))ᶜ) ≫ q_lin) ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) i _).inv := by
        rw [← Iso.inv_comp_eq, HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc]
      change pFk ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) i _).inv =
        (p₀ ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) i _).inv) ≫
          ((HomologicalComplex.single (ModuleCat.{u} B) (.up ℤ) i).map
            (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B)
              (S₁ : Set ↥((S₀ : Set (F.I i))ᶜ))ᶜ) ≫ q_lin)).f i
      rw [hsing, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc]
      congr 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      ext ⟨j, hjFk⟩
      have hj₀ : j ∉ S₀ := fun h ↦ hjFk (hS₀_sub h)
      have hj₁ : (⟨j, hj₀⟩ : ↥((S₀ : Set (F.I i))ᶜ)) ∉ S₁ := fun h ↦
        hjFk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hj₀⟩, h, rfl⟩))
      let z : ↥((S₁ : Set ↥((S₀ : Set (F.I i))ᶜ))ᶜ) := ⟨⟨j, hj₀⟩, hj₁⟩
      let w : ↥((S₁ : Set ↥((S₀ : Set (F.I i))ᶜ))ᶜ) →₀ B :=
        Finsupp.subtypeDomain (· ∈ (S₁ : Set ↥((S₀ : Set (F.I i))ᶜ))ᶜ)
          (Finsupp.subtypeDomain (· ∈ (S₀ : Set (F.I i))ᶜ) v)
      exact (Finsupp.mapDomain_apply_of_injective hqmap_inj w z).symm
    · exact ((HomologicalComplex.isZero_single_obj_X (.up ℤ) k _ i hik).eq_of_tgt _ _)
  have hriπ : r.i ≫ DerivedCategory.Q.map π = 0 := by
    rw [hπ_fac, DerivedCategory.Q.map_comp, ← Category.assoc]
    change (f₀ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B) k).map
      (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B)
        (S₁ : Set ↥((S₀ : Set (F.I k))ᶜ))ᶜ) ≫ q_lin)) = 0
    rw [Functor.map_comp, ← Category.assoc, hS₁, zero_comp]
  -- Define the subcomplex `F'` with `I' i := { x : F.I i // ∀ h : i = k, h ▸ x ∈ Fk }`.
  let P_sub (i : ℤ) : Set (F.I i) := { x : F.I i | ∀ h : i = k, h ▸ x ∈ Fk }
  let I' (i : ℤ) : Type u := ↥(P_sub i)
  let ι_f (i : ℤ) : ModuleCat.of B (I' i →₀ B) ⟶ ModuleCat.of B (F.I i →₀ B) :=
    ModuleCat.ofHom (Finsupp.lmapDomain B B (Subtype.val : I' i → F.I i))
  let ρ_f (i : ℤ) : ModuleCat.of B (F.I i →₀ B) ⟶ ModuleCat.of B (I' i →₀ B) :=
    ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B) (P_sub i))
  have hιρ : ∀ i : ℤ, ι_f i ≫ ρ_f i = 𝟙 _ := fun i ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    ext x
    change (Finsupp.mapDomain Subtype.val v) x.val = v x
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective v x
  have hρι_ne : ∀ {i : ℤ}, i ≠ k → ρ_f i ≫ ι_f i = 𝟙 _ := fun {i} hik ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    ext x
    have hx : x ∈ P_sub i := fun h ↦ absurd h hik
    change (Finsupp.mapDomain Subtype.val (Finsupp.subtypeDomain (· ∈ P_sub i) v))
        ((⟨x, hx⟩ : I' i).val) = v x
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    rfl
  have hι_mono : ∀ i : ℤ, Mono (ι_f i) := fun i ↦
    mono_of_mono_fac (hιρ i)
  have hd_comm : ∀ i j : ℤ, F.d i j ≫ ρ_f j ≫ ι_f j = F.d i j := fun i j ↦ by
    by_cases hjk : j = k
    · subst hjk
      by_cases hij : i + 1 = j
      · have hik : i = j - 1 := by omega
        subst hik
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        ext x
        by_cases hx : x ∈ Fk
        · have hxP : x ∈ P_sub j := fun h ↦ by cases h; exact hx
          change (Finsupp.mapDomain Subtype.val
              (Finsupp.subtypeDomain (· ∈ P_sub j) ((F.d (j - 1) j).hom v)))
              ((⟨x, hxP⟩ : I' j).val) = ((F.d (j - 1) j).hom v) x
          rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          rfl
        · have h0 : ((F.d (j - 1) j).hom v) x = 0 := by
            by_contra hnz
            exact hx (hS₀_sub (hd_supp v x hnz))
          rw [h0]
          change (Finsupp.mapDomain Subtype.val _) x = 0
          exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨y, hy⟩, hyx⟩ ↦ by
            dsimp at hyx; subst hyx; exact hx (hy rfl)
      · rw [F.shape i j hij, zero_comp]
    · rw [hρι_ne hjk, Category.comp_id]
  let F' : BoundedFreeComplex B a b :=
    { I := I'
      d := fun i j ↦ ι_f i ≫ F.d i j ≫ ρ_f j
      shape := fun i j hij ↦ by rw [F.shape i j hij, zero_comp, comp_zero]
      d_comp_d' := fun i j l hij hjl ↦ by
        have := hι_mono l
        rw [← cancel_mono (ι_f l), zero_comp]
        simp only [Category.assoc]
        rw [hd_comm j l, ← Category.assoc (F.d i j), ← Category.assoc (F.d i j ≫ ρ_f j),
          Category.assoc (F.d i j), hd_comm i j, F.d_comp_d' i j l hij hjl, comp_zero]
      empty_out := fun i hi ↦
        have : IsEmpty (F.I i) := F.empty_out i hi
        ⟨fun x ↦ IsEmpty.false x.val⟩ }
  let ι : F'.toComplex ⟶ F.toComplex :=
    { f := ι_f
      comm' := fun i j _ ↦ by
        change ι_f i ≫ F.d i j = (ι_f i ≫ F.d i j ≫ ρ_f j) ≫ ι_f j
        rw [Category.assoc, Category.assoc, hd_comm i j] }
  have hιπ : ι ≫ π = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hik : i = k
    · subst hik
      have hπf : π.f i = pFk ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) i _).inv :=
        HomologicalComplex.mkHomToSingle_f (K := F.toComplex) pFk _
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, hπf]
      change ι_f i ≫ pFk ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) i _).inv = 0
      rw [← Category.assoc]
      have h0 : ι_f i ≫ pFk = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        ext ⟨j, hjFk⟩
        change (Finsupp.mapDomain Subtype.val v) j = 0
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨y, hy⟩, hyj⟩ ↦ by
          dsimp at hyj; subst hyj; exact hjFk (hy rfl)
      rw [h0, zero_comp]
    · exact ((HomologicalComplex.isZero_single_obj_X (.up ℤ) k _ i hik).eq_of_tgt _ _)
  -- Prove `0 → F' → F → single k (Fkᶜ →₀ B) → 0` is short exact degreewise.
  have hSES : (ShortComplex.mk ι π hιπ).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    have hexact : ((ShortComplex.mk ι π hιπ).map (HomologicalComplex.eval _ _ i)).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      let x' : F.I i →₀ B := x
      by_cases hik : i = k
      · subst hik
        refine ⟨(ρ_f i).hom x', ?_⟩
        change (ι_f i).hom ((ρ_f i).hom x') = x'
        ext j
        by_cases hj : j ∈ Fk
        · have hjP : j ∈ P_sub i := fun h ↦ by cases h; exact hj
          change (Finsupp.mapDomain Subtype.val (Finsupp.subtypeDomain (· ∈ P_sub i) x'))
              ((⟨j, hjP⟩ : I' i).val) = x' j
          rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          rfl
        · have hxj : x' j = 0 := by
            let eSelf := HomologicalComplex.singleObjXSelf (.up ℤ) i
              (ModuleCat.of B (↥((Fk : Set (F.I i))ᶜ) →₀ B))
            have h1 := congrArg (fun u ↦ (eSelf.hom.hom u) ⟨j, hj⟩) hx
            rw [map_zero] at h1
            change ((π.f i ≫ eSelf.hom).hom x') ⟨j, hj⟩ = 0 at h1
            have h2 : π.f i ≫ eSelf.hom = pFk := by
              have hπf : π.f i = pFk ≫ eSelf.inv :=
                HomologicalComplex.mkHomToSingle_f (K := F.toComplex) pFk _
              rw [hπf]
              exact (Category.assoc pFk eSelf.inv eSelf.hom).trans
                (by rw [Iso.inv_hom_id, Category.comp_id])
            rw [h2] at h1
            exact h1
          rw [hxj]
          change (Finsupp.mapDomain Subtype.val _) j = 0
          exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨y, hy⟩, hyj⟩ ↦ by
            dsimp at hyj; subst hyj; exact hj (hy rfl)
      · refine ⟨(ρ_f i).hom x', ?_⟩
        change (ρ_f i ≫ ι_f i).hom x' = x'
        rw [hρι_ne hik]; rfl
    have hepi : Epi (((ShortComplex.mk ι π hιπ).map (HomologicalComplex.eval _ _ i)).g) := by
      change Epi (π.f i)
      by_cases hik : i = k
      · subst hik
        let eSelf := HomologicalComplex.singleObjXSelf (.up ℤ) i
          (ModuleCat.of B (↥((Fk : Set (F.I i))ᶜ) →₀ B))
        have hπf : π.f i = pFk ≫ eSelf.inv :=
          HomologicalComplex.mkHomToSingle_f (K := F.toComplex) pFk _
        have hepi_pFk : Epi pFk := (ModuleCat.epi_iff_surjective pFk).mpr fun w ↦
          ⟨Finsupp.mapDomain Subtype.val w, by
            ext ⟨j, hj⟩
            change (Finsupp.mapDomain Subtype.val w) ((⟨j, hj⟩ : ↥((Fk : Set (F.I i))ᶜ)).val) =
              w ⟨j, hj⟩
            exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective w ⟨j, hj⟩⟩
        rw [hπf]
        exact ⟨fun g h hgh ↦ (cancel_epi eSelf.inv).mp <|
          hepi_pFk.left_cancellation (eSelf.inv ≫ g) (eSelf.inv ≫ h)
            ((Category.assoc pFk eSelf.inv g).symm.trans
              (hgh.trans (Category.assoc pFk eSelf.inv h)))⟩
      · have hZ := HomologicalComplex.isZero_single_obj_X (.up ℤ) k
          (ModuleCat.of B (↥((Fk : Set (F.I k))ᶜ) →₀ B)) i hik
        exact ⟨fun _ _ _ ↦ hZ.eq_of_src _ _⟩
    exact ShortComplex.ShortExact.mk' hexact (hι_mono i) hepi
  -- Lift `r.i : T ⟶ Q(F)` along `Q(ι) : Q(F') ⟶ Q(F)` via the distinguished triangle of `hSES`.
  let tri := DerivedCategory.triangleOfSES hSES
  have htri : tri ∈ distTriang (DerivedCategory (ModuleCat.{u} B)) :=
    DerivedCategory.triangleOfSES_distinguished hSES
  obtain ⟨i', hi'⟩ := tri.coyoneda_exact₂ htri r.i hriπ
  let i'' : T ⟶ DerivedCategory.Q.obj F'.toComplex := i'
  have hi'' : i'' ≫ DerivedCategory.Q.map ι = r.i := hi'.symm
  refine ⟨F', fun i hi ↦ ?_, ⟨{
    i := i''
    r := DerivedCategory.Q.map ι ≫ r.r
    retract := by rw [← Category.assoc, hi'', r.retract] }⟩⟩
  rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hik | rfl
  · have : Finite (F.I i) := hfin i hik
    exact Finite.of_injective (Subtype.val : I' i → F.I i) Subtype.val_injective
  · have hFk_fin : Finite ↥(Fk : Set (F.I i)) := Fk.finite_toSet
    exact Finite.of_injective (fun x : I' i ↦ (⟨x.val, x.property rfl⟩ : ↥(Fk : Set (F.I i))))
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : ↥(Fk : Set (F.I i)) → F.I i) h)

/-- If `T : D(Mod-B)` has `HasConstCoprodCompactness T` and is a retract of `Q(P)` for a bounded
complex `P` of projective `B`-modules, then `T` is perfect. -/
private theorem isPerfect_of_retract_bounded_projective
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    {T : DerivedCategory (ModuleCat.{u} B)}
    (hComp : HasConstCoprodCompactness T)
    (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hPproj : ∀ i : ℤ, Projective (P.X i))
    (r : Retract T (DerivedCategory.Q.obj P)) :
    DerivedDeRham.IsPerfect B T := by
  obtain ⟨F₀, ⟨rP⟩⟩ := exists_retract_boundedFreeComplex_of_bounded_projective P a b hPproj
  have hstep : ∀ n : ℕ, ∃ F : BoundedFreeComplex B a b,
      (∀ i : ℤ, i < a + n → Finite (F.I i)) ∧
      Nonempty (Retract T (DerivedCategory.Q.obj F.toComplex)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨F₀, fun i hi ↦ ?_, ⟨r.trans (rP.map DerivedCategory.Q)⟩⟩
      have : IsEmpty (F₀.I i) := F₀.empty_out i (Or.inl (by omega))
      exact inferInstance
    | succ m ih =>
      obtain ⟨F, hFfin, ⟨rF⟩⟩ := ih
      obtain ⟨F', hF'fin, hrF'⟩ := shrink_at_degree hComp F (a + m) hFfin rF
      exact ⟨F', fun i hi ↦ hF'fin i (by omega), hrF'⟩
  obtain ⟨F, hFfin, ⟨rF⟩⟩ := hstep (b + 1 - a).toNat
  have hall_fin : ∀ i : ℤ, Finite (F.I i) := fun i ↦ by
    by_cases hib : i ≤ b
    · exact hFfin i (by omega)
    · have : IsEmpty (F.I i) := F.empty_out i (Or.inr (by omega))
      exact inferInstance
  have hperf_F : DerivedDeRham.IsPerfect B (DerivedCategory.Q.obj F.toComplex) := by
    rw [DerivedCategory.isPerfect_iff]
    refine ⟨F.toComplex, a, b, F.isStrictlyGE, F.isStrictlyLE, fun i ↦ ?_, fun i ↦ ?_,
      ⟨Iso.refl _⟩⟩
    · have : Finite (F.I i) := hall_fin i
      let _ : Fintype (F.I i) := Fintype.ofFinite (F.I i)
      exact Module.Finite.equiv (Finsupp.linearEquivFunOnFinite B B (F.I i)).symm
    · exact inferInstanceAs (Module.Projective B (F.I i →₀ B))
  let PB : ObjectProperty (DerivedCategory (ModuleCat.{u} B)) := DerivedDeRham.IsPerfect B
  exact PB.prop_of_retract rF hperf_F

end FreeShrinking

end RickardDescent

/-! ### Section 4: Main Public Theorems (Rickard Pillar 3) -/

section MainTheorems

variable {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B]
  [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- An unbounded `R`-linear triangulated derived equivalence `D(Mod-A) ≌ D(Mod-B)` implies
`IsDerivedMoritaEquivalent R A B`. -/
theorem isDerivedMoritaEquivalent_of_unbounded
    (h : IsUnboundedDerivedEquivalent R A B) : IsDerivedMoritaEquivalent R A B := by
  obtain ⟨E⟩ := h
  have hF0 : DerivedDeRham.IsPerfect B
      (E.eqv.functor.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A A))) := by
    have hComp_all : ∀ I : Type u, RickardDescent.IsCompactIn I
        (E.eqv.functor.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A A))) := fun I ↦
      RickardDescent.isCompactIn_of_equiv E.eqv
        (RickardDescent.isCompactIn_type_single_regular I)
    have hComp_nat : RickardDescent.IsCompactIn ℕ
        (E.eqv.functor.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A A))) :=
      RickardDescent.isCompactIn_of_equiv E.eqv RickardDescent.isCompactIn_nat_single_regular
    obtain ⟨P, a, b, hPge, hPle, hPproj, ⟨r⟩⟩ :=
      RickardDescent.exists_retract_bounded_projective_of_isCompactIn_nat hComp_nat
    exact RickardDescent.isPerfect_of_retract_bounded_projective
      (RickardDescent.hasConstCoprodCompactness_of_isCompactIn hComp_all) P a b hPproj r
  have hG0 : DerivedDeRham.IsPerfect A
      (E.eqv.inverse.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B))) := by
    have hComp_all : ∀ I : Type u, RickardDescent.IsCompactIn I
        (E.eqv.inverse.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
          (ModuleCat.of B B))) := fun I ↦
      RickardDescent.isCompactIn_of_equiv E.symm.eqv
        (RickardDescent.isCompactIn_type_single_regular I)
    have hComp_nat : RickardDescent.IsCompactIn ℕ
        (E.eqv.inverse.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
          (ModuleCat.of B B))) :=
      RickardDescent.isCompactIn_of_equiv E.symm.eqv RickardDescent.isCompactIn_nat_single_regular
    obtain ⟨P, a, b, hPge, hPle, hPproj, ⟨r⟩⟩ :=
      RickardDescent.exists_retract_bounded_projective_of_isCompactIn_nat hComp_nat
    exact RickardDescent.isPerfect_of_retract_bounded_projective
      (RickardDescent.hasConstCoprodCompactness_of_isCompactIn hComp_all) P a b hPproj r
  exact RickardDescent.isDerivedMoritaEquivalent_of_unbounded_perf E hF0 hG0

/-- A bounded `R`-linear triangulated derived equivalence `D^b(Mod-A) ≌ D^b(Mod-B)` implies
`IsDerivedMoritaEquivalent R A B`. -/
theorem isDerivedMoritaEquivalent_of_bounded
    (h : IsBoundedDerivedEquivalent R A B) : IsDerivedMoritaEquivalent R A B := by
  obtain ⟨E⟩ := h
  have hF0 : DerivedDeRham.IsPerfect B
      (E.eqv.functor.obj ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A A), RickardDescent.isPerfect_le_bounded A _
          (ModuleCat.isPerfect_single (ModuleCat.of A A) 0)⟩).obj := by
    obtain ⟨P, a, b, hPge, hPle, hPproj, ⟨eP⟩⟩ :=
      RickardDescent.exists_bounded_projective_of_boundedEquiv E
    exact RickardDescent.isPerfect_of_retract_bounded_projective
      (RickardDescent.hasConstCoprodCompactness_of_boundedEquiv E) P a b hPproj
      { i := eP.inv, r := eP.hom, retract := eP.inv_hom_id }
  have hG0 : DerivedDeRham.IsPerfect A
      (E.eqv.inverse.obj ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B), RickardDescent.isPerfect_le_bounded B _
          (ModuleCat.isPerfect_single (ModuleCat.of B B) 0)⟩).obj := by
    obtain ⟨P, a, b, hPge, hPle, hPproj, ⟨eP⟩⟩ :=
      RickardDescent.exists_bounded_projective_of_boundedEquiv E.symm
    exact RickardDescent.isPerfect_of_retract_bounded_projective
      (RickardDescent.hasConstCoprodCompactness_of_boundedEquiv E.symm) P a b hPproj
      { i := eP.inv, r := eP.hom, retract := eP.inv_hom_id }
  exact RickardDescent.isDerivedMoritaEquivalent_of_fullSubcategory_equiv
    (RickardDescent.isPerfect_le_bounded A) (RickardDescent.isPerfect_le_bounded B) E hF0 hG0

/-- A bounded finitely generated `R`-linear triangulated derived equivalence
`D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)` over left Noetherian rings implies
`IsDerivedMoritaEquivalent R A B`. -/
theorem isDerivedMoritaEquivalent_of_boundedFg
    [IsNoetherianRing A] [IsNoetherianRing B]
    (h : IsBoundedFgDerivedEquivalent R A B) : IsDerivedMoritaEquivalent R A B := by
  obtain ⟨E⟩ := h
  exact RickardDescent.isDerivedMoritaEquivalent_of_fullSubcategory_equiv
    (RickardDescent.isPerfect_le_isBoundedFgDerived A)
    (RickardDescent.isPerfect_le_isBoundedFgDerived B)
    E
    (RickardDescent.isPerfect_of_boundedFgEquiv E)
    (RickardDescent.isPerfect_of_boundedFgEquiv E.symm)

end MainTheorems

end TauCeti
