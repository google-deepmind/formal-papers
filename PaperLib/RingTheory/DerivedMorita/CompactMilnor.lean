module

public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Center
public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Witness
public import PaperLib.RingTheory.Morita.BoundedFgDerived.Defs

import PaperLib.RingTheory.DerivedMorita.HomotopySplitting
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.CochainComplex.ProjectiveResolution
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Compactness of `A[0]` and Milnor Compact Factorization in `D(Mod-A)`

This module establishes the compactness and Milnor sequential-colimit factorization machinery used
in Rickard's descent of derived equivalences to perfect complexes:

* `TauCeti.RickardDescent.evalH0` and `TauCeti.RickardDescent.evalH0_bijective`: natural additive
  bijection `(A[0] ⟶ Y) ≃ H⁰(Y)` in `D(Mod-A)`.
* `TauCeti.RickardDescent.IsCompactIn` and `TauCeti.RickardDescent.HasConstCoprodCompactness`:
  coproduct compactness for `A[0]` (both countable and `Type u`-indexed), equivalence transport,
  and constant-coproduct compactness in `D(Mod-B)` and `D^b(Mod-B)`.
* `TauCeti.RickardDescent.exists_retract_bounded_projective_of_isCompactIn_nat`: every `ℕ`-compact
  object of `D(Mod-B)` is a retract of `Q(P)` for a bounded complex `P` of projective `B`-modules,
  via Milnor short exact sequences for canonical (`truncLE`) and stupid (`stupidTrunc`) towers.

## Main declarations

* `TauCeti.RickardDescent.evalH0`, `TauCeti.RickardDescent.evalH0_bijective`,
  `TauCeti.RickardDescent.IsCompactIn`, `TauCeti.RickardDescent.HasConstCoprodCompactness`,
  `TauCeti.RickardDescent.isCompactIn_nat_single_regular`,
  `TauCeti.RickardDescent.isCompactIn_type_single_regular`,
  `TauCeti.RickardDescent.isCompactIn_of_equiv`,
  `TauCeti.RickardDescent.hasConstCoprodCompactness_of_isCompactIn`,
  `TauCeti.RickardDescent.hasConstCoprodCompactness_of_boundedEquiv`,
  `TauCeti.RickardDescent.exists_retract_bounded_projective_of_isCompactIn_nat`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated ZeroObject
open PaperLib.Triangulated (LinearTriangulatedEquivalence)
open scoped ModuleCat.Algebra DirectSum

universe w w₁ w₂ u v

namespace TauCeti
open PaperLib.RingTheory.Morita

namespace RickardDescent

/-! ### Section 1: Coproduct Comparison Helper and `evalH0` Bijection -/

private noncomputable def preservesCoproductIso {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {J : Type*} (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ F.obj (X j)] [PreservesColimit (Discrete.functor X) F] :
    (∐ fun j ↦ F.obj (X j)) ≅ F.obj (∐ X) :=
  (PreservesCoproduct.iso F X).symm

private lemma ι_preservesCoproductIso_hom {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {J : Type*} (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ F.obj (X j)] [PreservesColimit (Discrete.functor X) F] (j : J) :
    Sigma.ι (fun k ↦ F.obj (X k)) j ≫ (preservesCoproductIso F X).hom = F.map (Sigma.ι X j) := by
  simp [preservesCoproductIso]

private lemma map_ι_preservesCoproductIso_inv {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {J : Type*} (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ F.obj (X j)] [PreservesColimit (Discrete.functor X) F] (j : J) :
    F.map (Sigma.ι X j) ≫ (preservesCoproductIso F X).inv = Sigma.ι (fun k ↦ F.obj (X k)) j := by
  rw [Iso.comp_inv_eq, ι_preservesCoproductIso_hom]

/-- Evaluating a derived morphism `A[0] ⟶ Y` on the generator `1 : A` of `H⁰(A[0]) ≅ A`. -/
noncomputable def evalH0 {A : Type u} [Ring A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (Y : DerivedCategory (ModuleCat.{u} A))
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ Y) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj Y :=
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map f).hom
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
      (ModuleCat.of A A)).inv.hom (1 : A))

@[simp]
lemma evalH0_comp {A : Type u} [Ring A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    {Y Z : DerivedCategory (ModuleCat.{u} A)}
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ Y)
    (g : Y ⟶ Z) :
    evalH0 Z (f ≫ g) = ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map g).hom
      (evalH0 Y f) := by
  simp [evalH0]

@[simp]
lemma evalH0_add {A : Type u} [Ring A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (Y : DerivedCategory (ModuleCat.{u} A))
    (f g : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ Y) :
    evalH0 Y (f + g) = evalH0 Y f + evalH0 Y g := by
  simp [evalH0, Functor.map_add]

@[simp]
lemma evalH0_zero {A : Type u} [Ring A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (Y : DerivedCategory (ModuleCat.{u} A)) :
    evalH0 Y 0 = 0 := by
  simp [evalH0]

private lemma evalH0_sum {A : Type u} [Ring A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    {ι : Type*} (s : Finset ι) (Y : DerivedCategory (ModuleCat.{u} A))
    (f : ι → ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ Y)) :
    evalH0 Y (∑ i ∈ s, f i) = ∑ i ∈ s, evalH0 Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, evalH0_add, ih, Finset.sum_insert ha]

/-- For every `Y : D(Mod-A)`, `evalH0 Y : (A[0] ⟶ Y) → H⁰(Y)` is a bijection. -/
theorem evalH0_bijective {A : Type u} [Ring A]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (Y : DerivedCategory (ModuleCat.{u} A)) :
    Function.Bijective (evalH0 (A := A) Y) := by
  let K : CochainComplex (ModuleCat.{u} A) ℤ := DerivedCategory.Q.objPreimage Y
  let eY : DerivedCategory.Q.obj K ≅ Y := DerivedCategory.Q.objObjPreimageIso Y
  suffices hK : Function.Bijective (evalH0 (A := A) (DerivedCategory.Q.obj K)) by
    have hcomp : ∀ f, evalH0 (A := A) Y (f ≫ eY.hom) =
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso eY).hom.hom
          (evalH0 (A := A) (DerivedCategory.Q.obj K) f) := fun f ↦ evalH0_comp f eY.hom
    refine ⟨fun f₁ f₂ hf ↦ ?_, fun x ↦ ?_⟩
    · have h1 : f₁ ≫ eY.inv = f₂ ≫ eY.inv := hK.injective (by
        apply ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso
          eY).toLinearEquiv.injective
        change ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso eY).hom.hom _ =
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso eY).hom.hom _
        rw [← hcomp, ← hcomp]
        simp [hf])
      exact (cancel_mono eY.inv).mp h1
    · obtain ⟨f, hf⟩ := hK.surjective
        (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso eY).inv.hom x)
      refine ⟨f ≫ eY.hom, ?_⟩
      rw [hcomp, hf]
      change (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso eY).inv ≫
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso eY).hom).hom x = x
      simp
  let S₀ : CochainComplex (ModuleCat.{u} A) ℤ :=
    (HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) 0).obj (ModuleCat.of A A)
  have hProjS₀ : ∀ n : ℤ, Projective (S₀.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of A A)).symm inferInstance
    · exact Projective.of_iso ((isZero_zero _).iso
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A A) n hn)) inferInstance
  have : S₀.IsKProjective := CochainComplex.isKProjective_of_projective S₀ 0
  let eS : DerivedCategory.Q.obj S₀ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) :=
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).app (ModuleCat.of A A)).symm
  let eHS : S₀.homology 0 ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj (DerivedCategory.Q.obj S₀) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) 0).app S₀).symm
  let eHK : K.homology 0 ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj (DerivedCategory.Q.obj K) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) 0).app K).symm
  have : IsIso (S₀.iCycles 0) :=
    S₀.isIso_iCycles 0 1 (by simp)
      ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A A) 1
        (by omega)).eq_of_tgt _ _)
  have : IsIso (S₀.homologyπ 0) :=
    S₀.isIso_homologyπ (-1) 0 (by simp)
      ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A A) (-1)
        (by omega)).eq_of_src _ _)
  let eXtoH : S₀.X 0 ≅ S₀.homology 0 :=
    (asIso (S₀.iCycles 0)).symm ≪≫ asIso (S₀.homologyπ 0)
  let eHtoA : S₀.homology 0 ≅ ModuleCat.of A A :=
    eHS ≪≫ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso eS ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
        (ModuleCat.of A A)
  let ψ : S₀.X 0 ≃ₗ[A] A := (eXtoH ≪≫ eHtoA).toLinearEquiv
  let x₀ : S₀.X 0 := ψ.symm (1 : A)
  have hcompat : ∀ (φ : S₀ ⟶ K),
      eHK.inv.hom (evalH0 (A := A) (DerivedCategory.Q.obj K) (eS.inv ≫ DerivedCategory.Q.map φ)) =
        (HomologicalComplex.homologyMap φ 0).hom (eXtoH.hom.hom x₀) := by
    intro φ
    have hnat :
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map (DerivedCategory.Q.map φ) ≫
          eHK.inv = eHS.inv ≫ HomologicalComplex.homologyMap φ 0 :=
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) 0).hom.naturality φ
    have hx0_eq : eXtoH.hom.hom x₀ = eHtoA.inv.hom (1 : A) := by
      change (eXtoH.hom).hom ((eXtoH ≪≫ eHtoA).inv.hom (1 : A)) = _
      simp
    have heval_pt : eHS.hom.hom (eHtoA.inv.hom (1 : A)) =
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map eS.inv).hom
          (((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
            (ModuleCat.of A A)).inv.hom (1 : A)) := by
      change (eHtoA.inv ≫ eHS.hom).hom (1 : A) = _
      have hiso : eHtoA.inv ≫ eHS.hom =
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
            (ModuleCat.of A A)).inv ≫
            (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map eS.inv := by
        simp [eHtoA, Category.assoc]
      rw [hiso]; rfl
    have heval : evalH0 (A := A) (DerivedCategory.Q.obj K) (eS.inv ≫ DerivedCategory.Q.map φ) =
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map (DerivedCategory.Q.map φ)).hom
          (eHS.hom.hom (eHtoA.inv.hom (1 : A))) := by
      rw [evalH0, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, heval_pt]
    rw [heval, hx0_eq]
    have h1 := congrArg (fun m ↦ m.hom (eHS.hom.hom (eHtoA.inv.hom (1 : A)))) hnat
    simpa [ModuleCat.hom_comp] using h1
  let z₀ : S₀.cycles 0 := (asIso (S₀.iCycles 0)).inv.hom x₀
  have hz₀_i : (S₀.iCycles 0).hom z₀ = x₀ := by
    change ((asIso (S₀.iCycles 0)).inv ≫ S₀.iCycles 0).hom x₀ = x₀
    simp
  have hz₀_π : (S₀.homologyπ 0).hom z₀ = eXtoH.hom.hom x₀ := rfl
  constructor
  · intro f₁ f₂ hf
    suffices hker : ∀ f, evalH0 (A := A) (DerivedCategory.Q.obj K) f = 0 → f = 0 by
      have hdiff : evalH0 (A := A) (DerivedCategory.Q.obj K) (f₁ - f₂) = 0 := by
        rw [sub_eq_add_neg]
        have hneg : evalH0 (A := A) (DerivedCategory.Q.obj K) (-f₂) =
            -evalH0 (A := A) (DerivedCategory.Q.obj K) f₂ := by
          apply eq_neg_of_add_eq_zero_left
          rw [← evalH0_add, neg_add_cancel, evalH0_zero]
        rw [evalH0_add, hneg, hf, add_neg_cancel]
      exact sub_eq_zero.mp (hker (f₁ - f₂) hdiff)
    intro f hf
    obtain ⟨φ, hφ⟩ := CochainComplex.IsKProjective.Q_map_surjective S₀ K (eS.hom ≫ f)
    have hf_eq : f = eS.inv ≫ DerivedCategory.Q.map φ := by rw [hφ]; simp
    have hHφ : (HomologicalComplex.homologyMap φ 0).hom (eXtoH.hom.hom x₀) = 0 := by
      rw [← hcompat φ, ← hf_eq, hf, map_zero]
    rw [← hz₀_π, HomologicalComplex.moduleCat_homologyMap_homologyπ] at hHφ
    have hprev : (ComplexShape.up ℤ).prev 0 = -1 := by simp
    obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_zero_iff (n := 0) (m := -1) hprev
      (HomologicalComplex.cyclesMap φ 0 z₀)).mp hHφ
    have hφx : (φ.f 0).hom x₀ = (K.d (-1) 0).hom y := by
      have hcy : (K.iCycles 0).hom (HomologicalComplex.cyclesMap φ 0 z₀) = (φ.f 0).hom x₀ := by
        have h := congrArg (fun m ↦ m.hom z₀) (HomologicalComplex.cyclesMap_i φ 0)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hz₀_i] at h
        exact h
      have hbd : (K.iCycles 0).hom (HomologicalComplex.cyclesMap φ 0 z₀) = (K.d (-1) 0).hom y := by
        rw [← hy]
        exact congrArg (fun m ↦ m.hom y) (K.toCycles_i (-1) 0)
      exact hcy.symm.trans hbd
    let g₀ : S₀.X 0 ⟶ K.X (-1) :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton A (K.X (-1)) y).comp ψ.toLinearMap)
    have hg₀ : g₀ ≫ K.d (-1) 0 = φ.f 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = ψ v • x₀ := by
        simpa [x₀] using ψ.symm.map_smul (ψ v) (1 : A)
      rw [hv, map_smul, map_smul]
      congr 1
      change (K.d (-1) 0).hom (ψ x₀ • y) = (φ.f 0).hom x₀
      have hψx : ψ x₀ = 1 := ψ.apply_symm_apply 1
      rw [hψx, one_smul, hφx]
    let hfun : ∀ n : ℤ, S₀.X (n + 1) ⟶ K.X n := fun n ↦
      if hn : n = -1 then (S₀.XIsoOfEq (by omega : n + 1 = 0)).hom ≫ g₀ ≫
        (K.XIsoOfEq hn.symm).hom
      else 0
    have hnull : Homotopy φ 0 := Homotopy.mkCochainComplexInt φ hfun fun n ↦ by
      by_cases hn : n = -1
      · subst hn
        have hS0 : S₀.d 0 1 = 0 :=
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A A) 1
            (by omega)).eq_of_tgt _ _
        simp [hfun, hS0, hg₀]
      · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A A) (n + 1)
          (by omega)).eq_of_src _ _
    have hq0 : (HomotopyCategory.quotient (ModuleCat.{u} A) (.up ℤ)).map φ = 0 :=
      (HomotopyCategory.quotient_map_eq_zero_iff φ).mpr ⟨hnull⟩
    have hQ0 : DerivedCategory.Q.map φ = 0 := by
      have hnat := DerivedCategory.quotientCompQhIso_hom_naturality φ
      simp only [hq0, Functor.map_zero] at hnat
      exact (cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).hom.app S₀)).mp
        (by simpa using hnat.symm)
    rw [hf_eq, hQ0, comp_zero]
  · intro h
    obtain ⟨zc, hzc⟩ := K.moduleCat_homologyπ_surjective 0 (eHK.inv.hom h)
    let z : K.X 0 := (K.iCycles 0).hom zc
    have hdz : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 0 k → (K.d 0 k).hom z = 0 := fun k _ ↦
      K.iCycles_d_apply 0 k zc
    let u₀ : ModuleCat.of A A ⟶ K.X 0 :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton A (K.X 0) z)
    let ψ_A : S₀.X 0 ⟶ ModuleCat.of A A := ModuleCat.ofHom ψ.toLinearMap
    let φ_raw : ModuleCat.of A A ⟶ K.X 0 :=
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of A A)).inv ≫ ψ_A ≫ u₀
    have hφ_raw : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 0 k → φ_raw ≫ K.d 0 k = 0 := fun k hk ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply, φ_raw, u₀, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
      rw [map_smul, hdz k hk, smul_zero]
    let φ : S₀ ⟶ K := HomologicalComplex.mkHomFromSingle φ_raw hφ_raw
    refine ⟨eS.inv ≫ DerivedCategory.Q.map φ, ?_⟩
    apply eHK.symm.toLinearEquiv.injective
    change eHK.inv.hom (evalH0 (A := A) (DerivedCategory.Q.obj K)
      (eS.inv ≫ DerivedCategory.Q.map φ)) = eHK.inv.hom h
    rw [hcompat φ, ← hzc, ← hz₀_π, HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1
    apply K.moduleCat_iCycles_injective 0
    have h1 : (K.iCycles 0).hom (HomologicalComplex.cyclesMap φ 0 z₀) = (φ.f 0).hom x₀ := by
      have h := congrArg (fun m ↦ m.hom z₀) (HomologicalComplex.cyclesMap_i φ 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hz₀_i] at h
      exact h
    rw [h1]
    change (φ.f 0).hom x₀ = z
    have hφ0 : φ.f 0 = ψ_A ≫ u₀ := by simp [φ, φ_raw]
    rw [hφ0]
    change (ψ x₀) • z = z
    rw [ψ.apply_symm_apply 1, one_smul]

/-! ### Section 2: Homology Coproduct Preservation and Compactness -/

/-- `DerivedCategory.homologyFunctor` preserves `Discrete J`-coproducts whenever `AB4` holds. -/
private theorem preservesColimitsOfShape_homologyFunctor_of_discrete
    {A : Type u} [Ring A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (J : Type*) [HasCoproductsOfShape J (ModuleCat.{u} A)]
    [HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} A)] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n) where
  preservesColimit {F} := by
    let K : Discrete J ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
      Discrete.functor fun j ↦ DerivedCategory.Q.objPreimage (F.obj ⟨j⟩)
    let e : K ⋙ DerivedCategory.Q ≅ F :=
      Discrete.natIso fun ⟨j⟩ ↦ DerivedCategory.Q.objObjPreimageIso (F.obj ⟨j⟩)
    suffices PreservesColimit (K ⋙ DerivedCategory.Q)
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n) from
      preservesColimit_of_iso_diagram _ e
    refine preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves DerivedCategory.Q (colimit.isColimit K)) ?_
    have hH := isColimitOfPreserves
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) n) (colimit.isColimit K)
    let α : (K ⋙ DerivedCategory.Q) ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) n ≅
        K ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) n :=
      Functor.associator K DerivedCategory.Q _ ≪≫
        Functor.isoWhiskerLeft K (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n)
    let cIso : (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) n).mapCocone
        (colimit.cocone K) ≅
        (Cocone.precompose α.inv).obj
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).mapCocone
            (DerivedCategory.Q.mapCocone (colimit.cocone K))) :=
      Cocone.ext ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).symm.app _)
        (fun j ↦ by
          dsimp [α]
          rw [Category.comp_id]
          exact (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).inv.naturality
            (colimit.ι K j))
    exact (IsColimit.precomposeInvEquiv α _).toFun (IsColimit.ofIsoColimit hH cIso)

/-- Compactness of an object `X` with respect to `J`-indexed coproducts. -/
def IsCompactIn {C : Type*} [Category* C] [Preadditive C]
    (J : Type*) [HasCoproductsOfShape J C] (X : C) : Prop :=
  ∀ (Y : J → C) (f : X ⟶ ∐ Y),
    ∃ (S : Finset J) (g : ∀ j : J, X ⟶ Y j), f = ∑ j ∈ S, g j ≫ Sigma.ι Y j

@[simp]
theorem isCompactIn_iff {C : Type*} [Category* C] [Preadditive C]
    (J : Type*) [HasCoproductsOfShape J C] (X : C) :
    IsCompactIn J X ↔ ∀ (Y : J → C) (f : X ⟶ ∐ Y),
      ∃ (S : Finset J) (g : ∀ j : J, X ⟶ Y j), f = ∑ j ∈ S, g j ≫ Sigma.ι Y j :=
  Iff.rfl

/-- `A[0]` is `J`-compact in `D(Mod-A)` for every `J : Type u`. -/
theorem isCompactIn_type_single_regular {A : Type u} [Ring A]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] (J : Type u) :
    IsCompactIn J
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  classical
  have : PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0) :=
    preservesColimitsOfShape_homologyFunctor_of_discrete J 0
  intro Y f
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let Z : J → ModuleCat.{u} A := fun j ↦ H0.obj (Y j)
  let eH : H0.obj (∐ Y) ≅ ∐ Z := (preservesCoproductIso H0 Y).symm
  let eDS : ∐ Z ≅ ModuleCat.of A (⨁ j : J, Z j) := ModuleCat.coprodIsoDirectSum Z
  let x : ⨁ j : J, Z j := (eH ≪≫ eDS).hom.hom (evalH0 (∐ Y) f)
  let g : ∀ j : J,
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ Y j :=
    fun j ↦ ((evalH0_bijective (Y j)).surjective (x j)).choose
  have hg : ∀ j : J, evalH0 (Y j) (g j) = x j :=
    fun j ↦ ((evalH0_bijective (Y j)).surjective (x j)).choose_spec
  refine ⟨x.support, g, (evalH0_bijective (∐ Y)).injective ?_⟩
  apply (eH ≪≫ eDS).toLinearEquiv.injective
  change (eH ≪≫ eDS).hom.hom (evalH0 (∐ Y) f) =
    (eH ≪≫ eDS).hom.hom (evalH0 (∐ Y) (∑ j ∈ x.support, g j ≫ Sigma.ι Y j))
  rw [evalH0_sum, map_sum]
  have hterm : ∀ j : J, (eH ≪≫ eDS).hom.hom (evalH0 (∐ Y) (g j ≫ Sigma.ι Y j)) =
      DirectSum.lof A J (fun j ↦ Z j) j (x j) := fun j ↦ by
    rw [evalH0_comp, hg j]
    have hcomp : H0.map (Sigma.ι Y j) ≫ (eH ≪≫ eDS).hom =
        ModuleCat.ofHom (DirectSum.lof A J (fun j ↦ Z j) j) := by
      have h1 : H0.map (Sigma.ι Y j) ≫ eH.hom = Sigma.ι Z j :=
        map_ι_preservesCoproductIso_inv H0 Y j
      rw [Iso.trans_hom, ← Category.assoc, h1]
      exact ModuleCat.ι_coprodIsoDirectSum_hom Z j
    exact congrArg (fun m ↦ m.hom (x j)) hcomp
  simp_rw [hterm]
  exact (DFinsupp.sum_single (f := x)).symm

/-- `A[0]` is `ℕ`-compact in `D(Mod-A)`. -/
theorem isCompactIn_nat_single_regular {A : Type u} [Ring A]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] :
    IsCompactIn ℕ
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  intro Y f
  let Y' : ULift.{u} ℕ → DerivedCategory (ModuleCat.{u} A) := fun n ↦ Y n.down
  let φ : ∐ Y ⟶ ∐ Y' := Sigma.desc fun n ↦ Sigma.ι Y' (ULift.up n)
  let ψ : ∐ Y' ⟶ ∐ Y := Sigma.desc fun n ↦ Sigma.ι Y n.down
  have hφψ : φ ≫ ψ = 𝟙 (∐ Y) := Sigma.hom_ext _ _ fun n ↦ by simp [φ, ψ]
  obtain ⟨S', g', hg'⟩ := isCompactIn_type_single_regular (A := A) (ULift.{u} ℕ) Y' (f ≫ φ)
  refine ⟨S'.map (Equiv.ulift (α := ℕ)).toEmbedding, fun n ↦ g' (ULift.up n), ?_⟩
  calc f = (f ≫ φ) ≫ ψ := by rw [Category.assoc, hφψ, Category.comp_id]
    _ = (∑ n ∈ S', g' n ≫ Sigma.ι Y' n) ≫ ψ := by rw [hg']
    _ = ∑ n ∈ S', g' n ≫ Sigma.ι Y n.down := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun n _ ↦ by rw [Category.assoc, Sigma.ι_comp_desc]
    _ = ∑ n ∈ S'.map (Equiv.ulift (α := ℕ)).toEmbedding, g' (ULift.up n) ≫ Sigma.ι Y n := by
          rw [Finset.sum_map]
          rfl

/-- Compactness transfers along any additive equivalence of categories. -/
theorem isCompactIn_of_equiv {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (e : C ≌ D) [e.functor.Additive]
    {J : Type*} [HasCoproductsOfShape J C] [HasCoproductsOfShape J D]
    {X : C} (hX : IsCompactIn J X) : IsCompactIn J (e.functor.obj X) := by
  have : e.inverse.Additive := e.inverse_additive
  intro Y f
  let eCop : e.inverse.obj (∐ Y) ≅ ∐ (fun j ↦ e.inverse.obj (Y j)) :=
    (preservesCoproductIso e.inverse Y).symm
  let f' : X ⟶ ∐ (fun j ↦ e.inverse.obj (Y j)) :=
    e.unitIso.hom.app X ≫ e.inverse.map f ≫ eCop.hom
  obtain ⟨S, g, hg⟩ := hX (fun j ↦ e.inverse.obj (Y j)) f'
  refine ⟨S, fun j ↦ e.functor.map (g j) ≫ e.counitIso.hom.app (Y j), ?_⟩
  apply e.inverse.map_injective
  rw [← cancel_epi (e.unitIso.hom.app X), ← cancel_mono eCop.hom]
  rw [Category.assoc, Category.assoc]
  change f' = _
  rw [hg, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnat : e.unitIso.hom.app X ≫ e.inverse.map (e.functor.map (g j)) =
      g j ≫ e.unitIso.hom.app (e.inverse.obj (Y j)) :=
    (e.unitIso.hom.naturality (g j)).symm
  have htri : e.unitIso.hom.app (e.inverse.obj (Y j)) ≫
      e.inverse.map (e.counitIso.hom.app (Y j)) = 𝟙 _ := e.unit_inverse_comp (Y j)
  have hcop : e.inverse.map (Sigma.ι Y j) ≫ eCop.hom =
      Sigma.ι (fun j ↦ e.inverse.obj (Y j)) j := map_ι_preservesCoproductIso_inv e.inverse Y j
  simp only [Functor.map_comp, Category.assoc, hcop]
  rw [← Category.assoc (e.unitIso.hom.app X), hnat, Category.assoc,
    ← Category.assoc (e.unitIso.hom.app _), htri, Category.id_comp]

/-- Constant-coproduct compactness property used by the bottom-up shrinking step. -/
def HasConstCoprodCompactness {B : Type u} [Ring B]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : DerivedCategory (ModuleCat.{u} B)) : Prop :=
  ∀ (k : ℤ) (I : Type u)
    (f : T ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} B) k).obj (ModuleCat.of B (I →₀ B))),
    ∃ S : Finset I,
      f ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B) k).map
        (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (S : Set I)ᶜ)) = 0

@[simp]
theorem hasConstCoprodCompactness_iff {B : Type u} [Ring B]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : DerivedCategory (ModuleCat.{u} B)) :
    HasConstCoprodCompactness T ↔
      ∀ (k : ℤ) (I : Type u)
        (f : T ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} B) k).obj
          (ModuleCat.of B (I →₀ B))),
        ∃ S : Finset I,
          f ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B) k).map
            (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (S : Set I)ᶜ)) = 0 :=
  Iff.rfl

private noncomputable def coprodConstColimitCocone {B : Type u} [Ring B] (I : Type u) :
    ColimitCocone (Discrete.functor fun _ : I ↦ ModuleCat.of B B) where
  cocone :=
    Cofan.mk (ModuleCat.of B (I →₀ B)) fun i ↦ ModuleCat.ofHom (Finsupp.lsingle (R := B) i)
  isColimit :=
    { desc := fun s ↦
        ModuleCat.ofHom (Finsupp.linearCombination B fun i ↦ (s.ι.app ⟨i⟩).hom (1 : B))
      fac := fun s ⟨i⟩ ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (b : B)
        simp only [Cofan.mk_ι_app, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
        rw [Finsupp.lsingle_apply, Finsupp.linearCombination_single, ← LinearMap.map_smul,
          smul_eq_mul, mul_one]
      uniq := fun s m hm ↦ by
        apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro i
        apply LinearMap.ext; intro (b : B)
        have h := congrArg (fun φ ↦ φ.hom b) (hm ⟨i⟩)
        simp only [LinearMap.comp_apply, ModuleCat.hom_ofHom]
        rw [Finsupp.lsingle_apply, Finsupp.linearCombination_single, ← LinearMap.map_smul,
          smul_eq_mul, mul_one]
        exact h }

private noncomputable def coprodConstIsoFinsupp {B : Type u} [Ring B] (I : Type u) :
    ∐ (fun _ : I ↦ ModuleCat.of B B) ≅ ModuleCat.of B (I →₀ B) :=
  colimit.isoColimitCocone (coprodConstColimitCocone I)

private lemma ι_coprodConstIsoFinsupp_hom {B : Type u} [Ring B] (I : Type u) (i : I) :
    Sigma.ι (fun _ : I ↦ ModuleCat.of B B) i ≫ (coprodConstIsoFinsupp I).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := B) i) :=
  colimit.isoColimitCocone_ι_hom (coprodConstColimitCocone I) ⟨i⟩

private theorem preservesColimitsOfShape_singleFunctor_of_discrete
    {B : Type u} [Ring B] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (J : Type*) [HasCoproductsOfShape J (ModuleCat.{u} B)]
    [HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} B)] (k : ℤ) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.singleFunctor (ModuleCat.{u} B) k) :=
  preservesColimitsOfShape_of_natIso
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) k).symm

/-- For `T` compact in `D(Mod-B)` with respect to all `Type u`-coproducts, `T` has
`HasConstCoprodCompactness`. -/
theorem hasConstCoprodCompactness_of_isCompactIn
    {B : Type u} [Ring B] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    {T : DerivedCategory (ModuleCat.{u} B)}
    (hT : ∀ I : Type u, IsCompactIn I T) : HasConstCoprodCompactness T := by
  intro k I f
  have : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) k) :=
    preservesColimitsOfShape_singleFunctor_of_discrete I k
  let Dk := DerivedCategory.singleFunctor (ModuleCat.{u} B) k
  let e : ∐ (fun _ : I ↦ Dk.obj (ModuleCat.of B B)) ≅ Dk.obj (ModuleCat.of B (I →₀ B)) :=
    preservesCoproductIso Dk (fun _ : I ↦ ModuleCat.of B B) ≪≫
      Dk.mapIso (coprodConstIsoFinsupp I)
  obtain ⟨S, g, hg⟩ := hT I (fun _ ↦ Dk.obj (ModuleCat.of B B)) (f ≫ e.inv)
  refine ⟨S, ?_⟩
  have hf : f = ∑ i ∈ S, g i ≫ Dk.map (ModuleCat.ofHom (Finsupp.lsingle (R := B) i)) := by
    calc f = (f ≫ e.inv) ≫ e.hom := by simp
      _ = (∑ i ∈ S, g i ≫ Sigma.ι (fun _ : I ↦ Dk.obj (ModuleCat.of B B)) i) ≫ e.hom := by rw [hg]
      _ = ∑ i ∈ S, g i ≫ (Sigma.ι (fun _ : I ↦ Dk.obj (ModuleCat.of B B)) i ≫ e.hom) := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ ↦ Category.assoc _ _ _
      _ = ∑ i ∈ S, g i ≫ Dk.map (ModuleCat.ofHom (Finsupp.lsingle (R := B) i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            rw [Iso.trans_hom, ← Category.assoc, ι_preservesCoproductIso_hom, Functor.mapIso_hom,
              ← Dk.map_comp, ι_coprodConstIsoFinsupp_hom]
  rw [hf, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Category.assoc, ← Dk.map_comp]
  have h0 : ModuleCat.ofHom (Finsupp.lsingle (R := B) (M := B) i) ≫
      ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B) (S : Set I)ᶜ) = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (b : B); ext ⟨j, hj⟩
    have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [Finsupp.lsubtypeDomain_apply, Finsupp.single_eq_of_ne hne]
  rw [h0, Functor.map_zero, comp_zero]

/-- For a bounded derived equivalence `D^b(Mod-A) ≌ D^b(Mod-B)`, `Bounded.ι(F(A[0]))` has
`HasConstCoprodCompactness`. -/
theorem hasConstCoprodCompactness_of_boundedEquiv
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (E : LinearTriangulatedEquivalence R
      (DerivedCategory.Bounded (ModuleCat.{u} A))
      (DerivedCategory.Bounded (ModuleCat.{u} B))) :
    HasConstCoprodCompactness
      (DerivedCategory.Bounded.ι.obj
        (E.eqv.functor.obj ((DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A A)))) := by
  intro k I f
  let A₀b : DerivedCategory.Bounded (ModuleCat.{u} A) :=
    (DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let Bkb : DerivedCategory.Bounded (ModuleCat.{u} B) :=
    (DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} B) k).obj (ModuleCat.of B B)
  let Bfree : DerivedCategory.Bounded (ModuleCat.{u} B) :=
    (DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} B) k).obj (ModuleCat.of B (I →₀ B))
  let ι_B (i : I) : Bkb ⟶ Bfree :=
    (DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} B) k).map
      (ModuleCat.ofHom (Finsupp.lsingle i))
  have : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) k) :=
    preservesColimitsOfShape_singleFunctor_of_discrete I k
  let Dk := DerivedCategory.singleFunctor (ModuleCat.{u} B) k
  let eD : ∐ (fun _ : I ↦ Dk.obj (ModuleCat.of B B)) ≅ Dk.obj (ModuleCat.of B (I →₀ B)) :=
    preservesCoproductIso Dk (fun _ : I ↦ ModuleCat.of B B) ≪≫
      Dk.mapIso (coprodConstIsoFinsupp I)
  let cB : Cofan (fun _ : I ↦ Bkb) := Cofan.mk Bfree ι_B
  have hcB_map : IsColimit (DerivedCategory.Bounded.ι.mapCocone cB) := by
    let cIso : Cofan.mk (∐ (fun _ : I ↦ Dk.obj (ModuleCat.of B B)))
        (Sigma.ι (fun _ : I ↦ Dk.obj (ModuleCat.of B B))) ≅
        DerivedCategory.Bounded.ι.mapCocone cB :=
      Cocone.ext eD fun ⟨i⟩ ↦ by
        change Sigma.ι _ i ≫ eD.hom = Dk.map (ModuleCat.ofHom (Finsupp.lsingle i))
        rw [Iso.trans_hom, ← Category.assoc, ι_preservesCoproductIso_hom, Functor.mapIso_hom,
          ← Dk.map_comp, ι_coprodConstIsoFinsupp_hom]
    exact IsColimit.ofIsoColimit (coproductIsCoproduct _) cIso
  have hcB : IsColimit cB := isColimitOfReflects DerivedCategory.Bounded.ι hcB_map
  let G := E.eqv.inverse
  have hcG : IsColimit (Cofan.mk (G.obj Bfree) fun i ↦ G.map (ι_B i)) :=
    isColimitCofanMkObjOfIsColimit G (fun _ : I ↦ Bkb) ι_B hcB
  let Z : DerivedCategory (ModuleCat.{u} A) := DerivedCategory.Bounded.ι.obj (G.obj Bkb)
  have hZ_bounded : DerivedCategory.TStructure.t.bounded (∐ (fun _ : I ↦ Z)) := by
    rcases (G.obj Bkb).property with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    have hZ_ge : Z.IsGE a' := ha'
    have hZ_le : Z.IsLE b' := hb'
    refine ⟨⟨a', (DerivedCategory.isGE_iff _ a').mpr fun n hn ↦ ?_⟩,
      ⟨b', (DerivedCategory.isLE_iff _ b').mpr fun n hn ↦ ?_⟩⟩
    · have : PreservesColimitsOfShape (Discrete I)
          (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n) :=
        preservesColimitsOfShape_homologyFunctor_of_discrete I n
      let eHn := preservesCoproductIso (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n)
        (fun _ : I ↦ Z)
      refine IsZero.of_iso ?_ eHn.symm
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext; intro i
      simp only [Category.comp_id, comp_zero]
      exact ((DerivedCategory.isGE_iff Z a').mp hZ_ge n hn).eq_of_src _ _
    · have : PreservesColimitsOfShape (Discrete I)
          (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n) :=
        preservesColimitsOfShape_homologyFunctor_of_discrete I n
      let eHn := preservesCoproductIso (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n)
        (fun _ : I ↦ Z)
      refine IsZero.of_iso ?_ eHn.symm
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext; intro i
      simp only [Category.comp_id, comp_zero]
      exact ((DerivedCategory.isLE_iff Z b').mp hZ_le n hn).eq_of_src _ _
  let Wb : DerivedCategory.Bounded (ModuleCat.{u} A) := ⟨∐ (fun _ : I ↦ Z), hZ_bounded⟩
  let jW (i : I) : G.obj Bkb ⟶ Wb :=
    ObjectProperty.homMk (Sigma.ι (fun _ : I ↦ Z) i)
  let cW : Cofan (fun _ : I ↦ G.obj Bkb) := Cofan.mk Wb jW
  have hcW : IsColimit cW :=
    isColimitOfReflects DerivedCategory.Bounded.ι
      (IsColimit.ofIsoColimit (coproductIsCoproduct (fun _ : I ↦ Z))
        (Cocone.ext (Iso.refl _) fun ⟨_⟩ ↦ by simp [cW, jW]))
  let θ : G.obj Bfree ≅ Wb := IsColimit.coconePointUniqueUpToIso hcG hcW
  have hθ : ∀ i : I, G.map (ι_B i) ≫ θ.hom = jW i := fun i ↦
    IsColimit.comp_coconePointUniqueUpToIso_hom hcG hcW ⟨i⟩
  let fb : E.eqv.functor.obj A₀b ⟶ Bfree := ObjectProperty.homMk f
  let gA : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
      ∐ (fun _ : I ↦ Z) :=
    DerivedCategory.Bounded.ι.map (E.eqv.unitIso.hom.app A₀b ≫ G.map fb ≫ θ.hom)
  obtain ⟨S, α, hα⟩ := isCompactIn_type_single_regular (A := A) I (fun _ : I ↦ Z) gA
  refine ⟨S, ?_⟩
  let pS : Bfree ⟶ (DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} B) k).obj
      (ModuleCat.of B (↥((S : Set I)ᶜ) →₀ B)) :=
    (DerivedCategory.Bounded.singleFunctor (ModuleCat.{u} B) k).map
      (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B) (S : Set I)ᶜ))
  have hfb_pS : fb ≫ pS = 0 := by
    apply G.map_injective
    rw [Functor.map_zero, ← cancel_epi (E.eqv.unitIso.hom.app A₀b), comp_zero]
    have hfac : E.eqv.unitIso.hom.app A₀b ≫ G.map fb =
        ∑ i ∈ S, (ObjectProperty.homMk (X := A₀b) (Y := G.obj Bkb) (α i)) ≫ G.map (ι_B i) := by
      rw [← cancel_mono θ.hom, Category.assoc, Preadditive.sum_comp]
      apply DerivedCategory.Bounded.ι.map_injective
      rw [Functor.map_sum]
      refine hα.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hi := congrArg (fun m ↦ DerivedCategory.Bounded.ι.map m) (hθ i)
      simpa [jW, Category.assoc] using congrArg (α i ≫ ·) hi.symm
    rw [Functor.map_comp, ← Category.assoc, hfac, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Category.assoc, ← G.map_comp]
    have h0 : ι_B i ≫ pS = 0 := by
      apply ObjectProperty.hom_ext
      change Dk.map (ModuleCat.ofHom (Finsupp.lsingle (R := B) (M := B) i)) ≫
        Dk.map (ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B) (S : Set I)ᶜ)) = 0
      rw [← Dk.map_comp]
      have hlin : ModuleCat.ofHom (Finsupp.lsingle (R := B) (M := B) i) ≫
          ModuleCat.ofHom (Finsupp.lsubtypeDomain (R := B) (M := B) (S : Set I)ᶜ) = 0 := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (b : B); ext ⟨j, hj⟩
        have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
        simp [Finsupp.lsubtypeDomain_apply, Finsupp.single_eq_of_ne hne]
      rw [hlin, Functor.map_zero]
    rw [h0, Functor.map_zero, comp_zero]
  exact congrArg (fun m ↦ DerivedCategory.Bounded.ι.map m) hfb_pS

/-! ### Section 3: Milnor Short Exact Sequences and Compact Factorization in `D(Mod-B)` -/

section MilnorFactorization

variable {B : Type u} [Ring B]

private theorem milnor_shortExact_of_eventually_isIso
    (F : ℕ ⥤ CochainComplex (ModuleCat.{u} B) ℤ) (c : Cocone F)
    (hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsIso ((c.ι.app m).f i)) :
    let Φ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ ∐ (fun m : ℕ ↦ F.obj m) :=
      Sigma.desc fun m ↦
        Sigma.ι (fun k ↦ F.obj k) m - F.map (homOfLE (Nat.le_succ m)) ≫
          Sigma.ι (fun k ↦ F.obj k) (m + 1)
    let ψ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ c.pt := Sigma.desc fun m ↦ c.ι.app m
    have hΦψ : Φ ≫ ψ = 0 := Sigma.hom_ext _ _ fun m ↦ by
      simp [Φ, ψ, Preadditive.sub_comp, c.w]
    (ShortComplex.mk Φ ψ hΦψ).ShortExact := by
  classical
  intro Φ ψ hΦψ
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨N, hN⟩ := hevent i
  let ev := HomologicalComplex.eval (ModuleCat.{u} B) (.up ℤ) i
  let M : ℕ → ModuleCat.{u} B := fun m ↦ (F.obj m).X i
  let e : (∐ (fun m : ℕ ↦ F.obj m)).X i ≅ ModuleCat.of B (⨁ m : ℕ, M m) :=
    (preservesCoproductIso ev (fun m : ℕ ↦ F.obj m)).symm ≪≫ ModuleCat.coprodIsoDirectSum M
  have he_ι : ∀ m : ℕ, (Sigma.ι (fun k ↦ F.obj k) m).f i ≫ e.hom =
      ModuleCat.ofHom (DirectSum.lof B ℕ (fun k ↦ M k) m) := fun m ↦ by
    change ev.map (Sigma.ι (fun k ↦ F.obj k) m) ≫
      (preservesCoproductIso ev (fun k ↦ F.obj k)).inv ≫ (ModuleCat.coprodIsoDirectSum M).hom = _
    rw [← Category.assoc, map_ι_preservesCoproductIso_inv]
    exact ModuleCat.ι_coprodIsoDirectSum_hom M m
  let t (m n : ℕ) (h : m ≤ n) : M m ⟶ M n := (F.map (homOfLE h)).f i
  let φ_DS : ModuleCat.of B (⨁ m : ℕ, M m) ⟶ ModuleCat.of B (⨁ m : ℕ, M m) :=
    e.inv ≫ Φ.f i ≫ e.hom
  let ψ_DS : ModuleCat.of B (⨁ m : ℕ, M m) ⟶ c.pt.X i := e.inv ≫ ψ.f i
  have hφ_lof : ∀ (m : ℕ) (x : M m),
      φ_DS.hom (DirectSum.lof B ℕ (fun k ↦ M k) m x) =
        DirectSum.lof B ℕ (fun k ↦ M k) m x -
          DirectSum.lof B ℕ (fun k ↦ M k) (m + 1) ((t m (m + 1) (Nat.le_succ m)).hom x) := by
    intro m x
    have h1 : ModuleCat.ofHom (DirectSum.lof B ℕ (fun k ↦ M k) m) ≫ φ_DS =
        (Sigma.ι (fun k ↦ F.obj k) m ≫ Φ).f i ≫ e.hom := by
      simp [φ_DS, ← he_ι m]
    have h2 : (Sigma.ι (fun k ↦ F.obj k) m ≫ Φ).f i ≫ e.hom =
        ModuleCat.ofHom (DirectSum.lof B ℕ (fun k ↦ M k) m) -
          t m (m + 1) (Nat.le_succ m) ≫
            ModuleCat.ofHom (DirectSum.lof B ℕ (fun k ↦ M k) (m + 1)) := by
      rw [Sigma.ι_comp_desc]
      simp [Preadditive.sub_comp, he_ι, t]
    exact congrArg (fun f ↦ f.hom x) (h1.trans h2)
  have hψ_lof : ∀ (m : ℕ) (x : M m),
      ψ_DS.hom (DirectSum.lof B ℕ (fun k ↦ M k) m x) = ((c.ι.app m).f i).hom x := by
    intro m x
    have h1 : ModuleCat.ofHom (DirectSum.lof B ℕ (fun k ↦ M k) m) ≫ ψ_DS = (c.ι.app m).f i := by
      rw [← he_ι m, Category.assoc, Iso.hom_inv_id_assoc]
      change (Sigma.ι (fun k ↦ F.obj k) m ≫ ψ).f i = _
      simp [ψ]
    exact congrArg (fun f ↦ f.hom x) h1
  have hφψ_DS : φ_DS ≫ ψ_DS = 0 := by
    simp only [φ_DS, ψ_DS, Category.assoc, Iso.hom_inv_id_assoc]
    have h0 : Φ.f i ≫ ψ.f i = 0 := by rw [← HomologicalComplex.comp_f, hΦψ]; rfl
    rw [h0, comp_zero]
  let S_DS : ShortComplex (ModuleCat.{u} B) := ShortComplex.mk φ_DS ψ_DS hφψ_DS
  have hS_DS : S_DS.ShortExact := by
    have hsum_single : ∀ z : ⨁ m : ℕ, M m,
        ∑ m ∈ z.support, DirectSum.lof B ℕ (fun k ↦ M k) m (z m) = z := fun z ↦
      DFinsupp.sum_single (f := z)
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ⨁ m : ℕ, M m) (k : ℕ),
        (∑ m ∈ s, f m) k = ∑ m ∈ s, f m k := fun s f k ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hcoord0 : ∀ z : ⨁ m : ℕ, M m, (φ_DS.hom z) 0 = z 0 := fun z ↦ by
      conv_lhs => rw [← hsum_single z]
      rw [map_sum, hsum_apply]
      have hterm : ∀ m : ℕ, (φ_DS.hom (DirectSum.lof B ℕ (fun k ↦ M k) m (z m))) 0 =
          if m = 0 then z 0 else 0 := fun m ↦ by
        rw [hφ_lof m (z m), DFinsupp.sub_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne (m + 1) 0 _ (Nat.succ_ne_zero m).symm, sub_zero]
        by_cases hm : m = 0
        · subst hm; simp
        · simp only [hm, ↓reduceIte]
          exact DirectSum.of_eq_of_ne (β := fun j ↦ M j) m 0 (z m) (Ne.symm hm)
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with h0
      · rfl
      · exact (DFinsupp.notMem_support_iff.mp h0).symm
    have hcoordS : ∀ (z : ⨁ m : ℕ, M m) (k : ℕ),
        (φ_DS.hom z) (k + 1) = z (k + 1) - (t k (k + 1) (Nat.le_succ k)).hom (z k) := fun z k ↦ by
      conv_lhs => rw [← hsum_single z]
      rw [map_sum, hsum_apply]
      have hterm : ∀ m : ℕ, (φ_DS.hom (DirectSum.lof B ℕ (fun k ↦ M k) m (z m))) (k + 1) =
          (if m = k + 1 then z (k + 1) else 0) -
            (if m = k then (t k (k + 1) (Nat.le_succ k)).hom (z k) else 0) := fun m ↦ by
        rw [hφ_lof m (z m), DFinsupp.sub_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
        congr 1
        · by_cases hm : m = k + 1
          · subst hm; simp
          · simp only [hm, ↓reduceIte]
            exact DirectSum.of_eq_of_ne (β := fun j ↦ M j) m (k + 1) (z m) (Ne.symm hm)
        · by_cases hm : m = k
          · subst hm; simp
          · simp only [hm, ↓reduceIte]
            exact DirectSum.of_eq_of_ne (m + 1) (k + 1) _ (by omega)
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      congr 1
      · split_ifs with h1
        · rfl
        · exact (DFinsupp.notMem_support_iff.mp h1).symm
      · split_ifs with h2
        · rfl
        · rw [DFinsupp.notMem_support_iff.mp h2, map_zero]
    have htelescope : ∀ (m K : ℕ) (h : m ≤ K) (x : M m),
        DirectSum.lof B ℕ (fun k ↦ M k) m x -
          DirectSum.lof B ℕ (fun k ↦ M k) K ((t m K h).hom x) ∈ LinearMap.range φ_DS.hom := by
      intro m K h
      induction h with
      | refl =>
        intro x
        have hid : t m m (le_refl m) = 𝟙 (M m) := by dsimp [t, M]; simp
        rw [hid]; simp
      | @step K h ih =>
        intro x
        have hcomp : t m (K + 1) (Nat.le_succ_of_le h) =
            t m K h ≫ t K (K + 1) (Nat.le_succ K) := by
          dsimp [t]
          rw [← HomologicalComplex.comp_f, ← F.map_comp]
          rfl
        have hstep : DirectSum.lof B ℕ (fun k ↦ M k) K ((t m K h).hom x) -
            DirectSum.lof B ℕ (fun k ↦ M k) (K + 1)
              ((t m (K + 1) (Nat.le_succ_of_le h)).hom x) ∈ LinearMap.range φ_DS.hom := by
          refine ⟨DirectSum.lof B ℕ (fun k ↦ M k) K ((t m K h).hom x), ?_⟩
          rw [hφ_lof K, hcomp]; rfl
        have hsum := Submodule.add_mem _ (ih x) hstep
        simpa [sub_add_sub_cancel] using hsum
    refine
      { exact := (S_DS.moduleCat_exact_iff).mpr fun z hz ↦ ?_
        mono_f := (ModuleCat.mono_iff_injective φ_DS).mpr ?_
        epi_g := (ModuleCat.epi_iff_surjective ψ_DS).mpr ?_ }
    · let K : ℕ := max N (z.support.sup id)
      have hK_le : ∀ m ∈ z.support, m ≤ K := fun m hm ↦
        le_trans (Finset.le_sup (f := id) hm) (le_max_right N _)
      let w' : M K := ∑ m ∈ z.support.attach, (t m.val K (hK_le m.val m.property)).hom (z m.val)
      have hdiff : z - DirectSum.lof B ℕ (fun k ↦ M k) K w' ∈ LinearMap.range φ_DS.hom := by
        have hz_eq : z = ∑ m ∈ z.support.attach,
            DirectSum.lof B ℕ (fun k ↦ M k) m.val (z m.val) := by
          rw [Finset.sum_attach (s := z.support)
            (f := fun m ↦ DirectSum.lof B ℕ (fun k ↦ M k) m (z m))]
          exact (hsum_single z).symm
        have hw_eq : DirectSum.lof B ℕ (fun k ↦ M k) K w' =
            ∑ m ∈ z.support.attach, DirectSum.lof B ℕ (fun k ↦ M k) K
              ((t m.val K (hK_le m.val m.property)).hom (z m.val)) := by
          simp [w', map_sum]
        rw [hz_eq, hw_eq, ← Finset.sum_sub_distrib]
        exact Submodule.sum_mem _ fun m _ ↦ htelescope m.val K (hK_le m.val m.property) (z m.val)
      obtain ⟨u, hu⟩ := hdiff
      have hw0 : ((c.ι.app K).f i).hom w' = 0 := by
        rw [← hψ_lof K w']
        have hψu : ψ_DS.hom (φ_DS.hom u) = 0 := congrArg (fun f ↦ f.hom u) hφψ_DS
        rw [hu, map_sub, hz, zero_sub, neg_eq_zero] at hψu
        exact hψu
      have : IsIso ((c.ι.app K).f i) := hN K (le_max_left N _)
      have hw'_zero : w' = 0 := by
        have h1 := congrArg (inv ((c.ι.app K).f i)).hom hw0
        simpa using h1
      rw [hw'_zero, map_zero, sub_zero] at hu
      exact ⟨u, hu⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      ext m
      induction m with
      | zero => simpa [hcoord0 z] using congrArg (fun v : ⨁ k : ℕ, M k ↦ v 0) hz
      | succ k ih =>
        have hk := congrArg (fun v : ⨁ k : ℕ, M k ↦ v (k + 1)) hz
        rw [hcoordS z k, ih, DFinsupp.zero_apply, map_zero, sub_zero] at hk
        exact hk
    · intro y
      have : IsIso ((c.ι.app N).f i) := hN N (le_refl N)
      refine ⟨DirectSum.lof B ℕ (fun k ↦ M k) N ((inv ((c.ι.app N).f i)).hom y), ?_⟩
      rw [hψ_lof N]
      change (inv ((c.ι.app N).f i) ≫ (c.ι.app N).f i).hom y = y
      simp
  let eS : S_DS ≅ (ShortComplex.mk Φ ψ hΦψ).map ev :=
    ShortComplex.isoMk e.symm e.symm (Iso.refl _) (by simp [S_DS, φ_DS, ev])
      (by simp [S_DS, ψ_DS, ev])
  exact ShortComplex.shortExact_of_iso eS hS_DS

private theorem exists_retract_of_eventually_isIso_cocone
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (F : ℕ ⥤ CochainComplex (ModuleCat.{u} B) ℤ) (c : Cocone F)
    (hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsIso ((c.ι.app m).f i))
    {T : DerivedCategory (ModuleCat.{u} B)}
    (hT : IsCompactIn ℕ T) (eL : T ≅ DerivedCategory.Q.obj c.pt) :
    ∃ N : ℕ, Nonempty (Retract T (DerivedCategory.Q.obj (F.obj N))) := by
  have : AB4OfSize.{0} (ModuleCat.{u} B) := AB4OfSize_shrink.{0, u} _
  let Φ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ ∐ (fun m : ℕ ↦ F.obj m) :=
    Sigma.desc fun m ↦
      Sigma.ι (fun k ↦ F.obj k) m - F.map (homOfLE (Nat.le_succ m)) ≫
        Sigma.ι (fun k ↦ F.obj k) (m + 1)
  let ψ : ∐ (fun m : ℕ ↦ F.obj m) ⟶ c.pt := Sigma.desc fun m ↦ c.ι.app m
  have hΦψ : Φ ≫ ψ = 0 := Sigma.hom_ext _ _ fun m ↦ by
    simp [Φ, ψ, Preadditive.sub_comp, c.w]
  have hSES : (ShortComplex.mk Φ ψ hΦψ).ShortExact :=
    milnor_shortExact_of_eventually_isIso F c hevent
  let δ : DerivedCategory.Q.obj c.pt ⟶
      (DerivedCategory.Q.obj (∐ fun m : ℕ ↦ F.obj m))⟦(1 : ℤ)⟧ :=
    (DerivedCategory.triangleOfSES hSES).mor₃
  let tri := Triangle.mk (DerivedCategory.Q.map Φ) (DerivedCategory.Q.map ψ) δ
  have htri : tri ∈ distTriang (DerivedCategory (ModuleCat.{u} B)) :=
    DerivedCategory.triangleOfSES_distinguished hSES
  have hδ0 : eL.hom ≫ δ = 0 := by
    let Y : ℕ → DerivedCategory (ModuleCat.{u} B) :=
      fun m ↦ (DerivedCategory.Q.obj (F.obj m))⟦(1 : ℤ)⟧
    let s : ∀ m : ℕ, Y m ⟶ Y (m + 1) :=
      fun m ↦ (DerivedCategory.Q.map (F.map (homOfLE (Nat.le_succ m))))⟦(1 : ℤ)⟧'
    let eQ : DerivedCategory.Q.obj (∐ (fun m : ℕ ↦ F.obj m)) ≅
        ∐ (fun m : ℕ ↦ DerivedCategory.Q.obj (F.obj m)) :=
      (preservesCoproductIso DerivedCategory.Q (fun m : ℕ ↦ F.obj m)).symm
    let eSh : (DerivedCategory.Q.obj (∐ (fun m : ℕ ↦ F.obj m)))⟦(1 : ℤ)⟧ ≅ ∐ Y :=
      (shiftFunctor _ (1 : ℤ)).mapIso eQ ≪≫
        (preservesCoproductIso (shiftFunctor _ (1 : ℤ))
          (fun m : ℕ ↦ DerivedCategory.Q.obj (F.obj m))).symm
    let Φ' : ∐ Y ⟶ ∐ Y :=
      Sigma.desc fun m ↦ Sigma.ι Y m - s m ≫ Sigma.ι Y (m + 1)
    have hΦ'_comm : (DerivedCategory.Q.map Φ)⟦(1 : ℤ)⟧' ≫ eSh.hom = eSh.hom ≫ Φ' := by
      have hι_sh : ∀ m : ℕ,
          (DerivedCategory.Q.map (Sigma.ι (fun k ↦ F.obj k) m))⟦(1 : ℤ)⟧' ≫ eSh.hom =
            Sigma.ι Y m := fun m ↦ by
        dsimp only [eSh, eQ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [← Category.assoc, ← Functor.map_comp,
          map_ι_preservesCoproductIso_inv DerivedCategory.Q (fun k ↦ F.obj k) m]
        exact map_ι_preservesCoproductIso_inv (shiftFunctor _ (1 : ℤ))
          (fun k ↦ DerivedCategory.Q.obj (F.obj k)) m
      rw [← Iso.inv_comp_eq]
      apply Sigma.hom_ext; intro m
      have hι_inv : Sigma.ι Y m ≫ eSh.inv =
          (DerivedCategory.Q.map (Sigma.ι (fun k ↦ F.obj k) m))⟦(1 : ℤ)⟧' := by
        rw [Iso.comp_inv_eq, hι_sh m]
      rw [Sigma.ι_comp_desc, ← Category.assoc (Sigma.ι Y m) eSh.inv, hι_inv,
        ← Functor.map_comp_assoc, ← DerivedCategory.Q.map_comp, Sigma.ι_comp_desc]
      simp only [DerivedCategory.Q.map_sub, Functor.map_sub, Preadditive.sub_comp,
        DerivedCategory.Q.map_comp, Functor.map_comp, Category.assoc, hι_sh, s]
    have hkill : (eL.hom ≫ δ ≫ eSh.hom) ≫ Φ' = 0 := by
      have h31 : δ ≫ (DerivedCategory.Q.map Φ)⟦(1 : ℤ)⟧' = 0 :=
        comp_distTriang_mor_zero₃₁ tri htri
      calc (eL.hom ≫ δ ≫ eSh.hom) ≫ Φ'
          = eL.hom ≫ δ ≫ (eSh.hom ≫ Φ') := by simp only [Category.assoc]
        _ = eL.hom ≫ δ ≫ ((DerivedCategory.Q.map Φ)⟦(1 : ℤ)⟧' ≫ eSh.hom) := by
              rw [← hΦ'_comm]
        _ = eL.hom ≫ (δ ≫ (DerivedCategory.Q.map Φ)⟦(1 : ℤ)⟧') ≫ eSh.hom := by
              rw [Category.assoc δ]
        _ = 0 := by rw [h31, zero_comp, comp_zero]
    obtain ⟨S, β₀, hβ₀⟩ := hT Y (eL.hom ≫ δ ≫ eSh.hom)
    let M : ℕ := S.sup id + 1
    let β : ∀ m : ℕ, T ⟶ Y m := fun m ↦ if m ∈ S then β₀ m else 0
    have hβ_sum : ∀ K : ℕ, M ≤ K →
        eL.hom ≫ δ ≫ eSh.hom = ∑ m ∈ Finset.range K, β m ≫ Sigma.ι Y m := fun K hK ↦ by
      rw [hβ₀]
      have hsub : S ⊆ Finset.range K := fun m hm ↦ Finset.mem_range.mpr (by
        have h1 : m ≤ S.sup id := Finset.le_sup (f := id) hm
        omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm ↦ by simp [β, hm]
      · intro m _ hm; simp [β, hm]
    let π (k : ℕ) : ∐ Y ⟶ Y k :=
      Sigma.desc fun m ↦ if h : m = k then eqToHom (congrArg Y h) else 0
    have hπ_eq : ∀ k : ℕ, Sigma.ι Y k ≫ π k = 𝟙 (Y k) := fun k ↦ by simp [π]
    have hπ_ne : ∀ {m k : ℕ}, m ≠ k → Sigma.ι Y m ≫ π k = 0 := fun hmk ↦ by simp [π, hmk]
    have hβ_zero : ∀ k : ℕ, β k = 0 := by
      intro k
      induction k with
      | zero =>
        have h0 : (eL.hom ≫ δ ≫ eSh.hom) ≫ Φ' ≫ π 0 = 0 := by
          rw [← Category.assoc, hkill, zero_comp]
        rw [hβ_sum (max M 1) (le_max_left M 1), Preadditive.sum_comp] at h0
        have hterm : ∀ m : ℕ, (β m ≫ Sigma.ι Y m) ≫ Φ' ≫ π 0 =
            if m = 0 then β 0 else 0 := fun m ↦ by
          rw [Category.assoc, ← Category.assoc (Sigma.ι Y m), Sigma.ι_comp_desc,
            Preadditive.sub_comp, Category.assoc, hπ_ne (Nat.succ_ne_zero m), comp_zero, sub_zero]
          by_cases hm : m = 0
          · subst hm; simp [hπ_eq 0]
          · simp [hm, hπ_ne hm]
        simp_rw [hterm] at h0
        rw [Finset.sum_ite_eq'] at h0
        have h0mem : (0 : ℕ) ∈ Finset.range (max M 1) := Finset.mem_range.mpr (by omega)
        simpa [h0mem] using h0
      | succ k ih =>
        have h0 : (eL.hom ≫ δ ≫ eSh.hom) ≫ Φ' ≫ π (k + 1) = 0 := by
          rw [← Category.assoc, hkill, zero_comp]
        rw [hβ_sum (max M (k + 2)) (le_max_left M _), Preadditive.sum_comp] at h0
        have hterm : ∀ m : ℕ, (β m ≫ Sigma.ι Y m) ≫ Φ' ≫ π (k + 1) =
            (if m = k + 1 then β (k + 1) else 0) -
              (if m = k then β k ≫ s k else 0) := fun m ↦ by
          rw [Category.assoc, ← Category.assoc (Sigma.ι Y m), Sigma.ι_comp_desc,
            Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
          congr 1
          · by_cases hm : m = k + 1
            · subst hm; simp [hπ_eq _]
            · simp [hm, hπ_ne hm]
          · by_cases hm : m = k
            · subst hm; simp [hπ_eq _]
            · have hne : m + 1 ≠ k + 1 := by omega
              simp [hm, hπ_ne hne]
        simp_rw [hterm] at h0
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at h0
        have hk1 : k + 1 ∈ Finset.range (max M (k + 2)) := Finset.mem_range.mpr (by omega)
        have hk : k ∈ Finset.range (max M (k + 2)) := Finset.mem_range.mpr (by omega)
        simp only [hk1, hk, ↓reduceIte, ih, zero_comp, sub_zero] at h0
        exact h0
    have hzero_eSh : eL.hom ≫ δ ≫ eSh.hom = 0 := by
      rw [hβ_sum M (le_refl M)]
      refine Finset.sum_eq_zero fun m _ ↦ by rw [hβ_zero m, zero_comp]
    apply (cancel_mono eSh.hom).mp
    rw [Category.assoc, hzero_eSh, zero_comp]
  obtain ⟨v, hv⟩ := tri.coyoneda_exact₃ htri eL.hom hδ0
  let eQ : DerivedCategory.Q.obj (∐ (fun m : ℕ ↦ F.obj m)) ≅
      ∐ (fun m : ℕ ↦ DerivedCategory.Q.obj (F.obj m)) :=
    (preservesCoproductIso DerivedCategory.Q (fun m : ℕ ↦ F.obj m)).symm
  obtain ⟨S, α, hα⟩ := hT (fun m ↦ DerivedCategory.Q.obj (F.obj m)) (v ≫ eQ.hom)
  let N : ℕ := S.sup id
  let iT : T ⟶ DerivedCategory.Q.obj (F.obj N) :=
    ∑ m ∈ S.attach, α m.val ≫ DerivedCategory.Q.map (F.map (homOfLE (Finset.le_sup (f :=
        id) m.property)))
  refine ⟨N, ⟨{ i := iT, r := DerivedCategory.Q.map (c.ι.app N) ≫ eL.inv, retract := ?_ }⟩⟩
  rw [← Category.assoc, Preadditive.sum_comp]
  have hcomp : (∑ m ∈ S.attach, (α m.val ≫
      DerivedCategory.Q.map (F.map (homOfLE (Finset.le_sup (f := id) m.property)))) ≫
      DerivedCategory.Q.map (c.ι.app N)) = eL.hom := by
    calc _ = ∑ m ∈ S.attach, α m.val ≫ DerivedCategory.Q.map (c.ι.app m.val) := by
          refine Finset.sum_congr rfl fun m _ ↦ by
            rw [Category.assoc, ← DerivedCategory.Q.map_comp, c.w]
      _ = ∑ m ∈ S, α m ≫ DerivedCategory.Q.map (c.ι.app m) :=
          Finset.sum_attach S (fun m ↦ α m ≫ DerivedCategory.Q.map (c.ι.app m))
      _ = ∑ m ∈ S, α m ≫ (Sigma.ι (fun k ↦ DerivedCategory.Q.obj (F.obj k)) m ≫ eQ.inv ≫
            DerivedCategory.Q.map ψ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          congr 1
          have hι : Sigma.ι (fun k ↦ DerivedCategory.Q.obj (F.obj k)) m ≫ eQ.inv =
              DerivedCategory.Q.map (Sigma.ι (fun k ↦ F.obj k) m) :=
            ι_preservesCoproductIso_hom DerivedCategory.Q (fun k ↦ F.obj k) m
          rw [← Category.assoc, hι, ← DerivedCategory.Q.map_comp, Sigma.ι_comp_desc]
      _ = (v ≫ eQ.hom) ≫ eQ.inv ≫ DerivedCategory.Q.map ψ := by
          rw [hα, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun m _ ↦ (Category.assoc _ _ _).symm
      _ = v ≫ DerivedCategory.Q.map ψ := by rw [Category.assoc, Iso.hom_inv_id_assoc]
      _ = eL.hom := hv.symm
  rw [hcomp, Iso.hom_inv_id]

private lemma isIso_ιTruncLE_f {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    [CategoryWithHomology C] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE]
    {i : ι} {i' : ι'} (hi' : e.f i = i') (hi : ¬ e.BoundaryLE i) :
    IsIso ((K.ιTruncLE e).f i') := by
  have h1 : IsIso ((K.op.restrictionToTruncGE' e.op).f i) :=
    K.op.isIso_restrictionToTruncGE' e.op i (by simpa using hi)
  have h2 : IsIso ((K.op.πTruncGE e.op).f i') := by
    dsimp [HomologicalComplex.πTruncGE, HomologicalComplex.truncGE]
    rw [e.op.isIso_liftExtend_f_iff _ _ hi']
    exact h1
  change IsIso ((K.op.πTruncGE e.op).f i').unop
  infer_instance

private theorem exists_isLE_of_isCompactIn_nat
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    {T : DerivedCategory (ModuleCat.{u} B)} (hT : IsCompactIn ℕ T) :
    ∃ N : ℤ, T.IsLE N := by
  let L : CochainComplex (ModuleCat.{u} B) ℤ := DerivedCategory.Q.objPreimage T
  let eL : T ≅ DerivedCategory.Q.obj L := (DerivedCategory.Q.objObjPreimageIso T).symm
  have hIso : ∀ (m n : ℕ), m ≤ n →
      IsIso ((L.truncLE (m : ℤ)).ιTruncLE (n : ℤ)) := fun m n h ↦ by
    have : (L.truncLE (m : ℤ)).IsStrictlyLE (n : ℤ) :=
      (L.truncLE (m : ℤ)).isStrictlyLE_of_le (m : ℤ) (n : ℤ) (Int.ofNat_le.mpr h)
    infer_instance
  have hMono : ∀ m : ℕ, Mono (L.ιTruncLE (m : ℤ)) := fun m ↦
    (L.shortComplexTruncLE_shortExact (m : ℤ)).mono_f
  let t (m n : ℕ) (h : m ≤ n) : L.truncLE (m : ℤ) ⟶ L.truncLE (n : ℤ) :=
    have := hIso m n h
    inv ((L.truncLE (m : ℤ)).ιTruncLE (n : ℤ)) ≫
      CochainComplex.truncLEMap (L.ιTruncLE (m : ℤ)) (n : ℤ)
  have ht_ι : ∀ (m n : ℕ) (h : m ≤ n), t m n h ≫ L.ιTruncLE (n : ℤ) = L.ιTruncLE (m : ℤ) := by
    intro m n h
    have := hIso m n h
    simp only [t, Category.assoc]
    have hnat : CochainComplex.truncLEMap (L.ιTruncLE (m : ℤ)) (n : ℤ) ≫ L.ιTruncLE (n : ℤ) =
        (L.truncLE (m : ℤ)).ιTruncLE (n : ℤ) ≫ L.ιTruncLE (m : ℤ) :=
      HomologicalComplex.ιTruncLE_naturality (L.ιTruncLE (m : ℤ))
        (ComplexShape.embeddingUpIntLE (n : ℤ))
    rw [hnat, IsIso.inv_hom_id_assoc]
  let F : ℕ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
    { obj := fun m ↦ L.truncLE (m : ℤ)
      map := fun {m n} f ↦ t m n (leOfHom f)
      map_id := fun m ↦ by
        have := hMono m
        rw [← cancel_mono (L.ιTruncLE (m : ℤ)), Category.id_comp, ht_ι m m (le_refl m)]
      map_comp := fun {m n k} f g ↦ by
        have := hMono k
        rw [← cancel_mono (L.ιTruncLE (k : ℤ)), ht_ι m k (leOfHom (f ≫ g)),
          Category.assoc, ht_ι n k (leOfHom g), ht_ι m n (leOfHom f)] }
  let c : Cocone F :=
    { pt := L
      ι :=
        { app := fun m ↦ L.ιTruncLE (m : ℤ)
          naturality := fun m n f ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            exact ht_ι m n (leOfHom f) } }
  have hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsIso ((c.ι.app m).f i) := fun i ↦ by
    refine ⟨i.toNat + 1, fun m hm ↦ ?_⟩
    have hle : (ComplexShape.embeddingUpIntLE (m : ℤ)).f ((m : ℤ) - i).natAbs = i := by
      simp only [ComplexShape.embeddingUpIntLE_f]
      have hnn : 0 ≤ (m : ℤ) - i := by omega
      rw [Int.natAbs_of_nonneg hnn]
      omega
    have hnb : ¬ (ComplexShape.embeddingUpIntLE (m : ℤ)).BoundaryLE ((m : ℤ) - i).natAbs := by
      rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff, Int.natAbs_eq_zero]
      omega
    exact isIso_ιTruncLE_f L (ComplexShape.embeddingUpIntLE (m : ℤ)) hle hnb
  obtain ⟨N, ⟨r⟩⟩ := exists_retract_of_eventually_isIso_cocone F c hevent hT eL
  refine ⟨(N : ℤ), (DerivedCategory.isLE_iff T (N : ℤ)).mpr fun i hi ↦ ?_⟩
  have hZ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj
      (DerivedCategory.Q.obj (L.truncLE (N : ℤ)))) :=
    DerivedCategory.isZero_of_isLE _ (N : ℤ) i hi
  have hrH := r.map (DerivedCategory.homologyFunctor (ModuleCat.{u} B) i)
  exact (IsZero.iff_id_eq_zero _).mpr
    (by rw [← hrH.retract, hZ.eq_of_src hrH.r 0, comp_zero])

/-- Any `ℕ`-compact object `T : D(Mod-B)` is a retract of `Q(P)` for a bounded complex `P` of
projective `B`-modules. -/
theorem exists_retract_bounded_projective_of_isCompactIn_nat
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    {T : DerivedCategory (ModuleCat.{u} B)} (hT : IsCompactIn ℕ T) :
    ∃ (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ (∀ i : ℤ, Projective (P.X i)) ∧
        Nonempty (Retract T (DerivedCategory.Q.obj P)) := by
  obtain ⟨b, hb⟩ := exists_isLE_of_isCompactIn_nat hT
  obtain ⟨K, hKle, ⟨eK⟩⟩ := T.exists_iso_Q_obj_of_isLE b
  obtain ⟨P, π, _, hPproj, hPle⟩ := CochainComplex.exists_quasiIso_projective K b
  let eP : T ≅ DerivedCategory.Q.obj P := eK ≪≫ (asIso (DerivedCategory.Q.map π)).symm
  let emb (m : ℕ) := ComplexShape.embeddingUpIntGE (-(m : ℤ))
  have hIso : ∀ (m n : ℕ), m ≤ n →
      IsIso ((P.stupidTrunc (emb m)).ιStupidTrunc (emb n)) := fun m n h ↦ by
    have : (P.stupidTrunc (emb m)).IsStrictlySupported (emb n) := by
      change CochainComplex.IsStrictlyGE (P.stupidTrunc (emb m)) (-(n : ℤ))
      exact CochainComplex.isStrictlyGE_of_ge (P.stupidTrunc (emb m)) (-(n : ℤ)) (-(m : ℤ))
        (by omega)
    infer_instance
  let u (m n : ℕ) (h : m ≤ n) : P.stupidTrunc (emb m) ⟶ P.stupidTrunc (emb n) :=
    have := hIso m n h
    inv ((P.stupidTrunc (emb m)).ιStupidTrunc (emb n)) ≫
      HomologicalComplex.stupidTruncMap (P.ιStupidTrunc (emb m)) (emb n)
  have hu_ι : ∀ (m n : ℕ) (h : m ≤ n),
      u m n h ≫ P.ιStupidTrunc (emb n) = P.ιStupidTrunc (emb m) := by
    intro m n h
    have := hIso m n h
    simp only [u, Category.assoc, HomologicalComplex.ιStupidTrunc_naturality,
      IsIso.inv_hom_id_assoc]
  let F : ℕ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
    { obj := fun m ↦ P.stupidTrunc (emb m)
      map := fun {m n} f ↦ u m n (leOfHom f)
      map_id := fun m ↦ by
        rw [← cancel_mono (P.ιStupidTrunc (emb m)), Category.id_comp, hu_ι m m (le_refl m)]
      map_comp := fun {m n k} f g ↦ by
        rw [← cancel_mono (P.ιStupidTrunc (emb k)), hu_ι m k (leOfHom (f ≫ g)),
          Category.assoc, hu_ι n k (leOfHom g), hu_ι m n (leOfHom f)] }
  let c : Cocone F :=
    { pt := P
      ι :=
        { app := fun m ↦ P.ιStupidTrunc (emb m)
          naturality := fun m n f ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            exact hu_ι m n (leOfHom f) } }
  have hevent : ∀ i : ℤ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsIso ((c.ι.app m).f i) := fun i ↦ by
    refine ⟨(-i).toNat, fun m hm ↦ ?_⟩
    refine P.isIso_ιStupidTrunc_f (emb m) (i := (i + (m : ℤ)).natAbs) ?_
    simp only [emb, ComplexShape.embeddingUpIntGE_f]
    have hnn : 0 ≤ i + (m : ℤ) := by omega
    rw [Int.natAbs_of_nonneg hnn]
    omega
  obtain ⟨M, ⟨r⟩⟩ := exists_retract_of_eventually_isIso_cocone F c hevent hT eP
  refine ⟨P.stupidTrunc (emb M), -(M : ℤ), b, inferInstance, inferInstance, fun i ↦ ?_, ⟨r⟩⟩
  by_cases hi : ∃ k : ℕ, (emb M).f k = i
  · obtain ⟨k, hk⟩ := hi
    exact Projective.of_iso (P.stupidTruncXIso (emb M) hk).symm (hPproj i)
  · exact Projective.of_iso ((isZero_zero _).iso
      (P.isZero_stupidTrunc_X (emb M) i (fun k hk ↦ hi ⟨k, hk⟩))) inferInstance

end MilnorFactorization

end RickardDescent

end TauCeti
