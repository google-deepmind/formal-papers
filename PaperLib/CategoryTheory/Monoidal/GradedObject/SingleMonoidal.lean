/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.GradedObject.Total

/-!
# Strong Monoidal Totalization and Concentrated Convolution of Graded Objects

This module establishes the strong and braided monoidal functor structures on categorical
totalization `CategoryTheory.GradedObject.total` and on the degree-zero embedding
`CategoryTheory.GradedObject.single₀` for categories of graded objects equipped with Day
convolution over an additive monoid `I`:

1. **Strong and braided monoidal totalization**: building on `TauCeti`'s lax monoidal structure
   `CategoryTheory.GradedObject.totalLaxMonoidal`, we construct the explicit inverse tensorator
   `PaperLib.CategoryTheory.GradedObject.totalTensorInv`, prove that both the unit `ε` and
   multiplication `μ` of `total I C` are isomorphisms, and upgrade `total I C` to a strong monoidal
   functor (`PaperLib.CategoryTheory.GradedObject.totalMonoidal`) and a braided strong monoidal
   functor (`PaperLib.CategoryTheory.GradedObject.totalBraided`).
2. **Convolution of single-degree objects and strong monoidal `single₀ I`**: assuming only an
   initial object in `C` preserved by tensoring in each variable (without global coproducts), we
   prove `PaperLib.CategoryTheory.GradedObject.hasTensor_single_single`, construct the convolution
   isomorphism `PaperLib.CategoryTheory.GradedObject.singleTensorSingleIso` identifying
   `(single i).obj X ⊗ (single j).obj Y ≅ (single (i + j)).obj (X ⊗ Y)`, and equip
   `single₀ I : C ⥤ GradedObject I C` with strong
   (`PaperLib.CategoryTheory.GradedObject.single₀Monoidal`) and braided
   (`PaperLib.CategoryTheory.GradedObject.single₀Braided`) monoidal structures, together with
   concrete `[Nontrivial]` module witnesses.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedObject.totalTensorInv`,
  `PaperLib.CategoryTheory.GradedObject.totalTensorIso`,
  `PaperLib.CategoryTheory.GradedObject.totalMonoidal`,
  `PaperLib.CategoryTheory.GradedObject.totalBraided`: explicit inverse tensorator, canonical
  tensorator isomorphism, and strong/braided monoidal instances on `total I C`.
* `PaperLib.CategoryTheory.GradedObject.isInitialSingleTensorSingleApply`,
  `PaperLib.CategoryTheory.GradedObject.singleTensorSingleCofan`,
  `PaperLib.CategoryTheory.GradedObject.singleTensorSingleCofanIsColimit`,
  `PaperLib.CategoryTheory.GradedObject.singleTensorSingleIso`,
  `PaperLib.CategoryTheory.GradedObject.singleTensorSingleIsoOfEq`,
  `PaperLib.CategoryTheory.GradedObject.single₀TensorIso`,
  `PaperLib.CategoryTheory.GradedObject.single₀Monoidal`,
  `PaperLib.CategoryTheory.GradedObject.single₀Braided`: colimit cofan and convolution isomorphism
  for concentrated single-degree objects and strong/braided monoidal structures on `single₀ I`.

## Main results

* `PaperLib.CategoryTheory.GradedObject.total_μ_totalTensorInv`,
  `PaperLib.CategoryTheory.GradedObject.totalTensorInv_total_μ`,
  `PaperLib.CategoryTheory.GradedObject.isIso_total_μ`,
  `PaperLib.CategoryTheory.GradedObject.isIso_total_ε`: invertibility of the lax monoidal unit
  and tensorator of `total I C`.
* `PaperLib.CategoryTheory.GradedObject.hasTensor_single_single`,
  `PaperLib.CategoryTheory.GradedObject.tensorHom_singleTensorSingleIso_hom`,
  `PaperLib.CategoryTheory.GradedObject.tensorHom_singleTensorSingleIsoOfEq_hom`,
  `PaperLib.CategoryTheory.GradedObject.isIso_total_μ_moduleCat`: existence and naturality of
  concentrated Day convolution without global coproducts and concrete module realization.

## References

* B. Day, *On closed categories of functors*, Reports of the Midwest Category Seminar IV,
  Lecture Notes in Mathematics 137, Springer, 1970, doi:10.1007/BFb0060438.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*,
  London Mathematical Society Lecture Note Series 64, Cambridge University Press, 1982.
-/

public section

noncomputable section

open CategoryTheory Category Limits MonoidalCategory MonObj GradedObject

namespace PaperLib.CategoryTheory.GradedObject

/-! ### 1. Strong and braided monoidal structure on categorical totalization -/

section TotalStrongMonoidal

universe v u

variable {I : Type} {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [MonoidalCategory C]
  [AddMonoid I]
  [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorRight A)]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

omit [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorRight A)] in
/-- Explicit inverse to the lax monoidal multiplication of `total I C`, descending the tensor
product of summand inclusions `ιTotal X i ⊗ₘ ιTotal Y j` from each homogeneous piece of `X ⊗ Y`. -/
@[expose]
def totalTensorInv (X Y : GradedObject I C) :
    (total I C).obj (X ⊗ Y) ⟶ (total I C).obj X ⊗ (total I C).obj Y :=
  descTotal fun _ ↦ Monoidal.tensorObjDesc fun i j _ ↦ ιTotal X i ⊗ₘ ιTotal Y j

omit [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorRight A)] in
/-- Definitional characterization of `totalTensorInv`. -/
theorem totalTensorInv_def (X Y : GradedObject I C) :
    totalTensorInv X Y =
      descTotal fun _ ↦ Monoidal.tensorObjDesc fun i j _ ↦ ιTotal X i ⊗ₘ ιTotal Y j :=
  rfl

omit [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorRight A)] in
@[reassoc (attr := simp)]
lemma ιTensorObj_ιTotal_totalTensorInv (X Y : GradedObject I C) (i j n : I) (h : i + j = n) :
    Monoidal.ιTensorObj X Y i j n h ≫ ιTotal (X ⊗ Y) n ≫ totalTensorInv X Y =
      ιTotal X i ⊗ₘ ιTotal Y j := by
  rw [totalTensorInv_def, ιTotal_descTotal, Monoidal.ι_tensorObjDesc]

/-- Composing the lax monoidal tensorator of `total I C` with `totalTensorInv` gives the identity
on `(total I C).obj X ⊗ (total I C).obj Y`. -/
@[reassoc (attr := simp)]
theorem total_μ_totalTensorInv (X Y : GradedObject I C) :
    Functor.LaxMonoidal.μ (total I C) X Y ≫ totalTensorInv X Y = 𝟙 _ := by
  refine total_tensor_hom_ext fun i j ↦ ?_
  rw [ιTotal_tensorHom_ιTotal_total_μ_assoc X Y i j (i + j) rfl,
    ιTensorObj_ιTotal_totalTensorInv, comp_id]

/-- Composing `totalTensorInv` with the lax monoidal tensorator of `total I C` gives the identity
on `(total I C).obj (X ⊗ Y)`. -/
@[reassoc (attr := simp)]
theorem totalTensorInv_total_μ (X Y : GradedObject I C) :
    totalTensorInv X Y ≫ Functor.LaxMonoidal.μ (total I C) X Y = 𝟙 _ := by
  refine total_hom_ext fun n ↦ ?_
  refine Monoidal.tensorObj_ext _ _ fun i j h ↦ ?_
  subst h
  simp only [comp_id, ιTensorObj_ιTotal_totalTensorInv_assoc,
    ιTotal_tensorHom_ιTotal_total_μ]

/-- The canonical tensorator isomorphism
`(total I C).obj X ⊗ (total I C).obj Y ≅ (total I C).obj (X ⊗ Y)` of `total I C`. -/
@[expose, simps]
def totalTensorIso (X Y : GradedObject I C) :
    (total I C).obj X ⊗ (total I C).obj Y ≅ (total I C).obj (X ⊗ Y) where
  hom := Functor.LaxMonoidal.μ (total I C) X Y
  inv := totalTensorInv X Y
  hom_inv_id := total_μ_totalTensorInv X Y
  inv_hom_id := totalTensorInv_total_μ X Y

/-- The lax monoidal multiplication of `total I C` is an isomorphism on every pair of graded
objects. -/
scoped instance isIso_total_μ (X Y : GradedObject I C) :
    IsIso (Functor.LaxMonoidal.μ (total I C) X Y) :=
  (totalTensorIso X Y).isIso_hom

omit [HasInitial C] in
/-- The lax monoidal unit of `total I C` agrees with the inverse of
`TauCeti.gradedObjectTotalSingleIso C (0 : I) (𝟙_ C)`. -/
theorem total_ε_eq_gradedObjectTotalSingleIso_inv :
    Functor.LaxMonoidal.ε (total I C) =
      (TauCeti.gradedObjectTotalSingleIso C (0 : I) (𝟙_ C)).inv := by
  rw [total_ε, TauCeti.gradedObjectTotalSingleIso_inv]
  rfl

/-- The lax monoidal unit of `total I C` is an isomorphism. -/
scoped instance isIso_total_ε : IsIso (Functor.LaxMonoidal.ε (total I C)) := by
  rw [total_ε_eq_gradedObjectTotalSingleIso_inv]
  exact (TauCeti.gradedObjectTotalSingleIso C (0 : I) (𝟙_ C)).isIso_inv

/-- Categorical totalization `total I C : GradedObject I C ⥤ C` is a strong monoidal functor when
tensoring on either side in `C` preserves `I`-indexed coproducts and initial objects. -/
@[expose, instance_reducible, scoped instance]
def totalMonoidal : (total I C).Monoidal :=
  Functor.Monoidal.ofLaxMonoidal (total I C)

@[scoped simp]
lemma total_δ (X Y : GradedObject I C) :
    Functor.OplaxMonoidal.δ (total I C) X Y = totalTensorInv X Y := by
  rw [← Functor.Monoidal.inv_μ]
  exact IsIso.inv_eq_of_hom_inv_id (total_μ_totalTensorInv X Y)

@[scoped simp]
lemma total_η :
    Functor.OplaxMonoidal.η (total I C) =
      (TauCeti.gradedObjectTotalSingleIso C (0 : I) (𝟙_ C)).hom := by
  rw [← Functor.Monoidal.inv_ε]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [total_ε_eq_gradedObjectTotalSingleIso_inv]
  exact (TauCeti.gradedObjectTotalSingleIso C (0 : I) (𝟙_ C)).inv_hom_id

end TotalStrongMonoidal

section TotalBraided

universe v u

variable {I : Type} {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [MonoidalCategory C]
  [AddCommMonoid I] [BraidedCategory C]
  [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete I) (tensorRight A)]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- When `I` is a commutative additive monoid and `C` is braided, categorical totalization
`total I C : GradedObject I C ⥤ C` is a braided strong monoidal functor. -/
scoped instance totalBraided : (total I C).Braided where
  braided := Functor.LaxBraided.braided

end TotalBraided

/-! ### 2. Convolution of single-degree objects and strong monoidal `single₀ I` -/

section SingleConvolution

variable {I : Type*} [AddMonoid I] [DecidableEq I] {C : Type*} [Category* C] [MonoidalCategory C]
  [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

/-- For `(i', j') ≠ (i, j)`, the `(i', j')`-summand `((single i).obj X i') ⊗ ((single j).obj Y j')`
is an initial object in `C`. -/
@[expose]
def isInitialSingleTensorSingleApply (i j : I) (X Y : C) (a : I × I) (ha : a ≠ (i, j)) :
    IsInitial ((((mapBifunctor (curriedTensor C) I I).obj ((single i).obj X)).obj
      ((single j).obj Y)) a) := by
  by_cases ha₁ : a.1 = i
  · have ha₂ : a.2 ≠ j := fun h₂ ↦ ha (Prod.ext ha₁ h₂)
    exact (isInitialSingleObjApply j Y a.2 ha₂).isInitialObj
      ((curriedTensor C).obj ((single i).obj X a.1))
  · exact (isInitialSingleObjApply i X a.1 ha₁).isInitialObj
      ((curriedTensor C).flip.obj ((single j).obj Y a.2))

/-- Explicit colimit cofan computing the degree-`k` convolution fiber of `(single i).obj X` and
`(single j).obj Y` with cocone point `((single (i + j)).obj (X ⊗ Y)) k`. -/
@[expose]
def singleTensorSingleCofan (i j : I) (X Y : C) (k : I) :
    (((mapBifunctor (curriedTensor C) I I).obj ((single i).obj X)).obj
      ((single j).obj Y)).CofanMapObjFun (fun a : I × I ↦ a.1 + a.2) k :=
  CofanMapObjFun.mk _ _ _ (((single (i + j)).obj (X ⊗ Y)) k) fun a ha ↦
    if h : a = (i, j) then
      ((singleObjApplyIsoOfEq i X a.1 (congrArg _root_.Prod.fst h)).hom ⊗ₘ
        (singleObjApplyIsoOfEq j Y a.2 (congrArg _root_.Prod.snd h)).hom) ≫
        (singleObjApplyIsoOfEq (i + j) (X ⊗ Y) k (by rw [← ha, h])).inv
    else
      (isInitialSingleTensorSingleApply i j X Y a h).to _

@[simp]
lemma singleTensorSingleCofan_inj (i j : I) (X Y : C) (k : I)
    (hmem : (i, j) ∈ (fun a : I × I ↦ a.1 + a.2) ⁻¹' {k}) :
    (singleTensorSingleCofan i j X Y k).inj ⟨(i, j), hmem⟩ =
      ((singleObjApplyIso i X).hom ⊗ₘ (singleObjApplyIso j Y).hom) ≫
        (singleObjApplyIsoOfEq (i + j) (X ⊗ Y) k
          (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem)).symm).inv := by
  simp [singleTensorSingleCofan]

/-- The cofan `singleTensorSingleCofan i j X Y k` is a colimit cofan for every `k : I`, without
assuming general coproducts in `C`. -/
@[expose]
def singleTensorSingleCofanIsColimit (i j : I) (X Y : C) (k : I) :
    IsColimit (singleTensorSingleCofan i j X Y k) := by
  by_cases hk : i + j = k
  · let idx : (fun a : I × I ↦ a.1 + a.2) ⁻¹' {k} :=
      ⟨(i, j), Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hk)⟩
    let c_inj : (single i).obj X i ⊗ (single j).obj Y j ⟶ (single (i + j)).obj (X ⊗ Y) k :=
      (singleTensorSingleCofan i j X Y k).inj idx
    have hinj : c_inj =
        ((singleObjApplyIso i X).hom ⊗ₘ (singleObjApplyIso j Y).hom) ≫
          (singleObjApplyIsoOfEq (i + j) (X ⊗ Y) k hk.symm).inv :=
      singleTensorSingleCofan_inj i j X Y k idx.property
    refine Cofan.IsColimit.mk _
      (fun s ↦
        let s_inj : (single i).obj X i ⊗ (single j).obj Y j ⟶ s.pt := s.inj idx
        (singleObjApplyIsoOfEq (i + j) (X ⊗ Y) k hk.symm).hom ≫
          ((singleObjApplyIso i X).inv ⊗ₘ (singleObjApplyIso j Y).inv) ≫ s_inj)
      (fun s ⟨a, ha⟩ ↦ ?_)
      (fun s m hm ↦ ?_)
    · by_cases h : a = (i, j)
      · rcases a with ⟨i', j'⟩
        cases h
        have hidx : (⟨(i, j), ha⟩ : (fun a : I × I ↦ a.1 + a.2) ⁻¹' {k}) = idx :=
          Subtype.ext rfl
        rw [hidx]
        let s_inj : (single i).obj X i ⊗ (single j).obj Y j ⟶ s.pt := s.inj idx
        change c_inj ≫ (singleObjApplyIsoOfEq (i + j) (X ⊗ Y) k hk.symm).hom ≫
            ((singleObjApplyIso i X).inv ⊗ₘ (singleObjApplyIso j Y).inv) ≫ s_inj = s_inj
        rw [hinj, assoc, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          Iso.hom_inv_id, Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id, id_comp]
      · exact (isInitialSingleTensorSingleApply i j X Y a h).hom_ext _ _
    · let m' : ((single (i + j)).obj (X ⊗ Y)) k ⟶ s.pt := m
      let s_inj : (single i).obj X i ⊗ (single j).obj Y j ⟶ s.pt := s.inj idx
      have hm_ij : c_inj ≫ m' = s_inj := hm idx
      rw [hinj] at hm_ij
      change m' =
        (singleObjApplyIsoOfEq (i + j) (X ⊗ Y) k hk.symm).hom ≫
          ((singleObjApplyIso i X).inv ⊗ₘ (singleObjApplyIso j Y).inv) ≫ s_inj
      rw [← hm_ij, assoc,
        ← assoc ((singleObjApplyIso i X).inv ⊗ₘ (singleObjApplyIso j Y).inv),
        MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom_id, id_comp, Iso.hom_inv_id_assoc]
  · have hk' : k ≠ i + j := Ne.symm hk
    refine Cofan.IsColimit.mk _
      (fun s ↦ (isInitialSingleObjApply (i + j) (X ⊗ Y) k hk').to s.pt)
      (fun s ⟨a, ha⟩ ↦ ?_)
      (fun s m _ ↦ (isInitialSingleObjApply (i + j) (X ⊗ Y) k hk').hom_ext _ _)
    have ha' : a ≠ (i, j) := by
      rintro rfl
      exact hk ha
    exact (isInitialSingleTensorSingleApply i j X Y a ha').hom_ext _ _

/-- Any two single-degree graded objects admit a convolution tensor product without assuming
general coproducts in `C`. -/
theorem hasTensor_single_single (i j : I) (X Y : C) :
    HasTensor ((single i).obj X) ((single j).obj Y) :=
  CofanMapObjFun.hasMap _ _ _ (singleTensorSingleCofanIsColimit i j X Y)

/-- Canonical convolution isomorphism
`Monoidal.tensorObj ((single i).obj X) ((single j).obj Y) ≅ (single (i + j)).obj (X ⊗ Y)`. -/
@[expose]
def singleTensorSingleIso (i j : I) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    Monoidal.tensorObj ((single i).obj X) ((single j).obj Y) ≅
      (single (i + j)).obj (X ⊗ Y) :=
  isoMk _ _ fun k ↦ (CofanMapObjFun.iso (singleTensorSingleCofanIsColimit i j X Y k)).symm

/-- Definitional characterization of `singleTensorSingleIso`. -/
theorem singleTensorSingleIso_def (i j : I) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    singleTensorSingleIso i j X Y =
      isoMk _ _ fun k ↦
        (CofanMapObjFun.iso (singleTensorSingleCofanIsColimit i j X Y k)).symm :=
  rfl

/-- Composing the convolution inclusion in degree `k` (along `hk : i + j = k`) with
`(singleTensorSingleIso i j X Y).hom k`. -/
@[reassoc]
lemma ιTensorObj_singleTensorSingleIso_hom_of_eq (i j k : I) (hk : i + j = k) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    Monoidal.ιTensorObj ((single i).obj X) ((single j).obj Y) i j k hk ≫
      (singleTensorSingleIso i j X Y).hom k =
      ((singleObjApplyIso i X).hom ⊗ₘ (singleObjApplyIso j Y).hom) ≫
        (singleObjApplyIsoOfEq (i + j) (X ⊗ Y) k hk.symm).inv := by
  change (((mapBifunctor (curriedTensor C) I I).obj ((single i).obj X)).obj
      ((single j).obj Y)).ιMapObj (fun a : I × I ↦ a.1 + a.2) (i, j) k hk ≫
    (CofanMapObjFun.iso (singleTensorSingleCofanIsColimit i j X Y k)).inv = _
  rw [CofanMapObjFun.ιMapObj_iso_inv (singleTensorSingleCofanIsColimit i j X Y k) (i, j) hk,
    singleTensorSingleCofan_inj i j X Y k (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hk))]

@[reassoc (attr := simp)]
lemma ιTensorObj_singleTensorSingleIso_hom (i j : I) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    Monoidal.ιTensorObj ((single i).obj X) ((single j).obj Y) i j (i + j) rfl ≫
      (singleTensorSingleIso i j X Y).hom (i + j) =
      ((singleObjApplyIso i X).hom ⊗ₘ (singleObjApplyIso j Y).hom) ≫
        (singleObjApplyIso (i + j) (X ⊗ Y)).inv :=
  ιTensorObj_singleTensorSingleIso_hom_of_eq i j (i + j) rfl X Y

@[simp]
lemma singleTensorSingleIso_inv_apply (i j : I) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    (singleTensorSingleIso i j X Y).inv (i + j) =
      (singleObjApplyIso (i + j) (X ⊗ Y)).hom ≫
        ((singleObjApplyIso i X).inv ⊗ₘ (singleObjApplyIso j Y).inv) ≫
        Monoidal.ιTensorObj ((single i).obj X) ((single j).obj Y) i j (i + j) rfl := by
  rw [← cancel_mono ((singleTensorSingleIso i j X Y).hom (i + j)), Iso.inv_hom_id_eval, assoc,
    assoc, ιTensorObj_singleTensorSingleIso_hom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
    MonoidalCategory.id_tensorHom_id, id_comp, Iso.hom_inv_id]

/-- Naturality of `singleTensorSingleIso` in both objects `X` and `Y`. -/
@[reassoc]
theorem tensorHom_singleTensorSingleIso_hom (i j : I) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    [HasTensor ((single i).obj X) ((single j).obj Y)]
    [HasTensor ((single i).obj X') ((single j).obj Y')] :
    Monoidal.tensorHom ((single i).map f) ((single j).map g) ≫
      (singleTensorSingleIso i j X' Y').hom =
      (singleTensorSingleIso i j X Y).hom ≫ (single (i + j)).map (f ⊗ₘ g) := by
  refine hom_ext _ _ fun k ↦ Monoidal.tensorObj_ext _ _ fun i' j' hk ↦ ?_
  by_cases h : (i', j') = (i, j)
  · cases h
    subst hk
    dsimp only [categoryOfGradedObjects_comp]
    rw [Monoidal.ι_tensorHom_assoc, ιTensorObj_singleTensorSingleIso_hom,
      ιTensorObj_singleTensorSingleIso_hom_assoc, singleObjApplyIso_inv_single_map,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, single_map_singleObjApplyIso_hom,
      single_map_singleObjApplyIso_hom, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  · exact (isInitialSingleTensorSingleApply i j X Y (i', j') h).hom_ext _ _

/-- Variant of `singleTensorSingleIso` targeting degree `k` along an equality `h : i + j = k`. -/
@[expose]
def singleTensorSingleIsoOfEq (i j k : I) (h : i + j = k) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    Monoidal.tensorObj ((single i).obj X) ((single j).obj Y) ≅ (single k).obj (X ⊗ Y) :=
  singleTensorSingleIso i j X Y ≪≫ eqToIso (congrArg (fun m ↦ (single m).obj (X ⊗ Y)) h)

@[reassoc (attr := simp)]
lemma ιTensorObj_singleTensorSingleIsoOfEq_hom (i j k : I) (h : i + j = k) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    Monoidal.ιTensorObj ((single i).obj X) ((single j).obj Y) i j k h ≫
      (singleTensorSingleIsoOfEq i j k h X Y).hom k =
      ((singleObjApplyIso i X).hom ⊗ₘ (singleObjApplyIso j Y).hom) ≫
        (singleObjApplyIso k (X ⊗ Y)).inv := by
  subst h
  simp [singleTensorSingleIsoOfEq]

@[simp]
lemma singleTensorSingleIsoOfEq_inv_apply (i j k : I) (h : i + j = k) (X Y : C)
    [HasTensor ((single i).obj X) ((single j).obj Y)] :
    (singleTensorSingleIsoOfEq i j k h X Y).inv k =
      (singleObjApplyIso k (X ⊗ Y)).hom ≫
        ((singleObjApplyIso i X).inv ⊗ₘ (singleObjApplyIso j Y).inv) ≫
        Monoidal.ιTensorObj ((single i).obj X) ((single j).obj Y) i j k h := by
  subst h
  simp [singleTensorSingleIsoOfEq]

/-- Naturality of `singleTensorSingleIsoOfEq` in both objects `X` and `Y`. -/
@[reassoc]
lemma tensorHom_singleTensorSingleIsoOfEq_hom (i j k : I) (h : i + j = k) {X X' Y Y' : C}
    (f : X ⟶ X') (g : Y ⟶ Y')
    [HasTensor ((single i).obj X) ((single j).obj Y)]
    [HasTensor ((single i).obj X') ((single j).obj Y')] :
    Monoidal.tensorHom ((single i).map f) ((single j).map g) ≫
      (singleTensorSingleIsoOfEq i j k h X' Y').hom =
      (singleTensorSingleIsoOfEq i j k h X Y).hom ≫ (single k).map (f ⊗ₘ g) := by
  subst h
  simpa [singleTensorSingleIsoOfEq] using tensorHom_singleTensorSingleIso_hom i j f g

end SingleConvolution

section SingleZeroMonoidal

variable {I : Type*} [AddMonoid I] [DecidableEq I] {C : Type*} [Category* C] [MonoidalCategory C]
  [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- Tensorator isomorphism `(single₀ I).obj X ⊗ (single₀ I).obj Y ≅ (single₀ I).obj (X ⊗ Y)`. -/
@[expose]
def single₀TensorIso (X Y : C) :
    (single₀ I).obj X ⊗ (single₀ I).obj Y ≅ (single₀ I).obj (X ⊗ Y) :=
  singleTensorSingleIsoOfEq (0 : I) 0 0 (zero_add 0) X Y

/-- Definitional characterization of `single₀TensorIso`. -/
theorem single₀TensorIso_def (X Y : C) :
    single₀TensorIso (I := I) X Y =
      singleTensorSingleIsoOfEq (0 : I) 0 0 (zero_add 0) X Y :=
  rfl

/-- The degree-zero inclusion `single₀ I : C ⥤ GradedObject I C` is a strong monoidal functor. -/
@[expose, instance_reducible, scoped instance]
def single₀Monoidal : (single₀ I : C ⥤ GradedObject I C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := single₀TensorIso
      μIso_hom_natural_left := fun {X Y} f Z ↦ by
        change Monoidal.tensorHom ((single₀ I).map f) (𝟙 ((single₀ I).obj Z)) ≫
          (single₀TensorIso Y Z).hom = (single₀TensorIso X Z).hom ≫ (single₀ I).map (f ▷ Z)
        rw [← (single₀ I).map_id, ← tensorHom_id]
        exact tensorHom_singleTensorSingleIsoOfEq_hom 0 0 0 (zero_add 0) f (𝟙 Z)
      μIso_hom_natural_right := fun {X Y} Z f ↦ by
        change Monoidal.tensorHom (𝟙 ((single₀ I).obj Z)) ((single₀ I).map f) ≫
          (single₀TensorIso Z Y).hom = (single₀TensorIso Z X).hom ≫ (single₀ I).map (Z ◁ f)
        rw [← (single₀ I).map_id, ← id_tensorHom]
        exact tensorHom_singleTensorSingleIsoOfEq_hom 0 0 0 (zero_add 0) (𝟙 Z) f
      associativity := fun X Y Z ↦ by
        ext n
        refine Monoidal.tensorObj₃'_ext _ _ fun i₁ i₂ i₃ hn ↦ ?_
        by_cases h₁ : i₁ = 0
        · subst h₁
          by_cases h₂ : i₂ = 0
          · subst h₂
            by_cases h₃ : i₃ = 0
            · subst h₃
              obtain rfl : n = 0 := by simpa using hn.symm
              change Monoidal.ιTensorObj₃' ((single₀ I).obj X) ((single₀ I).obj Y)
                  ((single₀ I).obj Z) 0 0 0 0 hn ≫
                (Monoidal.tensorHom (single₀TensorIso X Y).hom (𝟙 _) ≫
                  (single₀TensorIso (X ⊗ Y) Z).hom ≫ (single₀ I).map (α_ X Y Z).hom) 0 =
                Monoidal.ιTensorObj₃' ((single₀ I).obj X) ((single₀ I).obj Y)
                  ((single₀ I).obj Z) 0 0 0 0 hn ≫
                ((Monoidal.associator _ _ _).hom ≫
                  Monoidal.tensorHom (𝟙 _) (single₀TensorIso Y Z).hom ≫
                  (single₀TensorIso X (Y ⊗ Z)).hom) 0
              dsimp only [categoryOfGradedObjects_comp, single₀TensorIso]
              conv_lhs =>
                rw [Monoidal.ιTensorObj₃'_eq _ _ _ 0 0 0 0 hn 0 (zero_add 0), assoc,
                  Monoidal.ι_tensorHom_assoc, categoryOfGradedObjects_id, tensorHom_id,
                  ← comp_whiskerRight_assoc,
                  ιTensorObj_singleTensorSingleIsoOfEq_hom (0 : I) 0 0 (zero_add 0) X Y,
                  comp_whiskerRight_assoc,
                  ιTensorObj_singleTensorSingleIsoOfEq_hom_assoc (0 : I) 0 0 (zero_add 0) (X ⊗ Y) Z,
                  whiskerRight_comp_tensorHom_assoc, Iso.inv_hom_id,
                  whiskerRight_comp_tensorHom_assoc, comp_id, singleObjApplyIso_inv_single_map,
                  associator_naturality_assoc]
              conv_rhs =>
                rw [Monoidal.ιTensorObj₃'_associator_hom_assoc,
                  Monoidal.ιTensorObj₃_eq _ _ _ 0 0 0 0 hn 0 (zero_add 0), assoc,
                  Monoidal.ι_tensorHom_assoc, categoryOfGradedObjects_id, id_tensorHom,
                  ← MonoidalCategory.whiskerLeft_comp_assoc,
                  ιTensorObj_singleTensorSingleIsoOfEq_hom (0 : I) 0 0 (zero_add 0) Y Z,
                  MonoidalCategory.whiskerLeft_comp_assoc,
                  ιTensorObj_singleTensorSingleIsoOfEq_hom (0 : I) 0 0 (zero_add 0) X (Y ⊗ Z),
                  whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id,
                  whiskerLeft_comp_tensorHom_assoc, comp_id]
            · exact ((isInitialSingleObjApply (0 : I) Z i₃ h₃).isInitialObj
                ((curriedTensor C).obj _)).hom_ext _ _
          · exact (((isInitialSingleObjApply (0 : I) Y i₂ h₂).isInitialObj
              ((curriedTensor C).obj _)).isInitialObj
                ((curriedTensor C).flip.obj _)).hom_ext _ _
        · exact (((isInitialSingleObjApply (0 : I) X i₁ h₁).isInitialObj
            ((curriedTensor C).flip.obj _)).isInitialObj
              ((curriedTensor C).flip.obj _)).hom_ext _ _
      left_unitality := fun X ↦ by
        rw [← cancel_epi (λ_ ((single₀ I).obj X)).inv, Iso.inv_hom_id]
        ext n
        by_cases hn : n = 0
        · subst hn
          change 𝟙 (((single (0 : I)).obj X) 0) =
            (Monoidal.leftUnitor ((single (0 : I)).obj X)).inv 0 ≫
              Monoidal.tensorHom (𝟙 Monoidal.tensorUnit) (𝟙 ((single (0 : I)).obj X)) 0 ≫
              (singleTensorSingleIsoOfEq (0 : I) 0 0 (zero_add 0) (𝟙_ C) X).hom 0 ≫
              ((single (0 : I)).map (λ_ X).hom) 0
          rw [Monoidal.id_tensorHom_id, categoryOfGradedObjects_id, id_comp,
            Monoidal.leftUnitor_inv_apply, assoc, assoc]
          change _ = (λ_ (((single (0 : I)).obj X) 0)).inv ≫
            ((singleObjApplyIso (0 : I) (𝟙_ C)).inv ▷ ((single (0 : I)).obj X) 0) ≫
            Monoidal.ιTensorObj ((single (0 : I)).obj (𝟙_ C)) ((single (0 : I)).obj X)
              0 0 0 (zero_add 0) ≫
            (singleTensorSingleIsoOfEq (0 : I) 0 0 (zero_add 0) (𝟙_ C) X).hom 0 ≫
            ((single (0 : I)).map (λ_ X).hom) 0
          rw [ιTensorObj_singleTensorSingleIsoOfEq_hom_assoc (0 : I) 0 0 (zero_add 0) (𝟙_ C) X,
            singleObjApplyIso_inv_single_map, ← tensorHom_id,
            MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_comp,
            id_tensorHom, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
        · exact (isInitialSingleObjApply (0 : I) X n hn).hom_ext _ _
      right_unitality := fun X ↦ by
        rw [← cancel_epi (ρ_ ((single₀ I).obj X)).inv, Iso.inv_hom_id]
        ext n
        by_cases hn : n = 0
        · subst hn
          change 𝟙 (((single (0 : I)).obj X) 0) =
            (Monoidal.rightUnitor ((single (0 : I)).obj X)).inv 0 ≫
              Monoidal.tensorHom (𝟙 ((single (0 : I)).obj X)) (𝟙 Monoidal.tensorUnit) 0 ≫
              (singleTensorSingleIsoOfEq (0 : I) 0 0 (zero_add 0) X (𝟙_ C)).hom 0 ≫
              ((single (0 : I)).map (ρ_ X).hom) 0
          rw [Monoidal.id_tensorHom_id, categoryOfGradedObjects_id, id_comp,
            Monoidal.rightUnitor_inv_apply, assoc, assoc]
          change _ = (ρ_ (((single (0 : I)).obj X) 0)).inv ≫
            (((single (0 : I)).obj X) 0 ◁ (singleObjApplyIso (0 : I) (𝟙_ C)).inv) ≫
            Monoidal.ιTensorObj ((single (0 : I)).obj X) ((single (0 : I)).obj (𝟙_ C))
              0 0 0 (zero_add 0) ≫
            (singleTensorSingleIsoOfEq (0 : I) 0 0 (zero_add 0) X (𝟙_ C)).hom 0 ≫
            ((single (0 : I)).map (ρ_ X).hom) 0
          rw [ιTensorObj_singleTensorSingleIsoOfEq_hom_assoc (0 : I) 0 0 (zero_add 0) X (𝟙_ C),
            singleObjApplyIso_inv_single_map, ← id_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_comp,
            tensorHom_id, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
        · exact (isInitialSingleObjApply (0 : I) X n hn).hom_ext _ _ }

@[scoped simp]
lemma single₀_ε : Functor.LaxMonoidal.ε (single₀ I : C ⥤ GradedObject I C) = 𝟙 _ := rfl

@[scoped simp]
lemma single₀_η : Functor.OplaxMonoidal.η (single₀ I : C ⥤ GradedObject I C) = 𝟙 _ := rfl

@[scoped simp]
lemma single₀_μ (X Y : C) :
    Functor.LaxMonoidal.μ (single₀ I : C ⥤ GradedObject I C) X Y = (single₀TensorIso X Y).hom :=
  rfl

@[scoped simp]
lemma single₀_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (single₀ I : C ⥤ GradedObject I C) X Y = (single₀TensorIso X Y).inv :=
  rfl

@[reassoc (attr := simp)]
lemma ιTensorObj_single₀TensorIso_hom (X Y : C) :
    Monoidal.ιTensorObj ((single₀ I).obj X) ((single₀ I).obj Y) 0 0 0 (zero_add 0) ≫
      (single₀TensorIso (I := I) X Y).hom 0 =
      ((singleObjApplyIso (0 : I) X).hom ⊗ₘ (singleObjApplyIso (0 : I) Y).hom) ≫
        (singleObjApplyIso (0 : I) (X ⊗ Y)).inv :=
  ιTensorObj_singleTensorSingleIsoOfEq_hom 0 0 0 (zero_add 0) X Y

/-- Composing the degree-zero convolution inclusion with the lax tensorator of `single₀ I` in
degree `0`. -/
@[reassoc]
lemma ιTensorObj_single₀_μ (X Y : C) :
    Monoidal.ιTensorObj ((single₀ I).obj X) ((single₀ I).obj Y) 0 0 0 (zero_add 0) ≫
      Functor.LaxMonoidal.μ (single₀ I : C ⥤ GradedObject I C) X Y 0 =
      ((singleObjApplyIso (0 : I) X).hom ⊗ₘ (singleObjApplyIso (0 : I) Y).hom) ≫
        (singleObjApplyIso (0 : I) (X ⊗ Y)).inv :=
  ιTensorObj_single₀TensorIso_hom X Y

end SingleZeroMonoidal

section SingleZeroBraided

variable {I : Type*} [AddCommMonoid I] [DecidableEq I] {C : Type*} [Category* C]
  [MonoidalCategory C] [BraidedCategory C] [HasInitial C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- When `I` is commutative and `C` is braided, `single₀ I : C ⥤ GradedObject I C` is a braided
strong monoidal functor. -/
scoped instance single₀Braided : (single₀ I : C ⥤ GradedObject I C).Braided where
  braided X Y := by
    ext n
    refine Monoidal.tensorObj_ext _ _ fun i j hn ↦ ?_
    by_cases h : (i, j) = (0, 0)
    · cases h
      obtain rfl : n = 0 := by simpa using hn.symm
      dsimp only [categoryOfGradedObjects_comp]
      rw [ιTensorObj_single₀_μ_assoc, singleObjApplyIso_inv_single_map,
        ιTensorObj_braiding_hom_assoc, ιTensorObj_single₀_μ,
        BraidedCategory.braiding_naturality_assoc]
    · exact (isInitialSingleTensorSingleApply 0 0 X Y (i, j) h).hom_ext _ _

end SingleZeroBraided

section ModuleWitness

universe u

/-- Concrete nontrivial realization: over any commutative ring `R`, categorical totalization
`total I (ModuleCat.{u} R)` on `I`-graded `R`-modules has invertible lax monoidal multiplication
for every small additive monoid `I` with decidable equality. -/
theorem isIso_total_μ_moduleCat {I : Type} {R : Type u} [AddMonoid I] [DecidableEq I] [CommRing R]
    (X Y : GradedObject I (ModuleCat.{u} R)) :
    IsIso (Functor.LaxMonoidal.μ (total I (ModuleCat.{u} R)) X Y) :=
  inferInstance

end ModuleWitness

end PaperLib.CategoryTheory.GradedObject
