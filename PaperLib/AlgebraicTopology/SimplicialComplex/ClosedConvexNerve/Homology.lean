/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ClosedConvexNerve.Homotopy
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Finite Cover Nerve Wrappers, Singular Homology Naturality, and Witnesses

Wraps `closedConvexNerveHomotopyEquiv` and `closedConvexNerve_functorial` for
`AbstractSimplicialComplex.nerve`, deduces singular homology isomorphisms and naturality squares,
and records concrete domain witnesses in `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `AbstractSimplicialComplex.nerveClosedConvexMap`,
  `AbstractSimplicialComplex.nerveClosedConvexHomotopyEquiv`,
  `AbstractSimplicialComplex.nerveClosedConvexHomotopyEquiv_toFun`,
  `AbstractSimplicialComplex.nerve_closedConvex_functorial_le`,
  `AbstractSimplicialComplex.nerve_closedConvex_functorial`.
- `AbstractSimplicialComplex.closedConvexNerveHomologyIso`,
  `AbstractSimplicialComplex.closedConvexNerveHomologyIso_hom`,
  `AbstractSimplicialComplex.closedConvexNerveHomologyIso_hom_naturality`,
  `AbstractSimplicialComplex.isIso_singularHomology_map_finsetNerveComplexInclusion_of_isIso`,
  `isIso_singularHomology_map_finsetNerveComplexInclusion_of_homotopyEquiv`
  (in `AbstractSimplicialComplex`).
- `AbstractSimplicialComplex.nerveClosedConvexHomologyIso`,
  `AbstractSimplicialComplex.nerveClosedConvexHomologyIso_hom`,
  `AbstractSimplicialComplex.nerveClosedConvexHomologyIso_hom_naturality`,
  `AbstractSimplicialComplex.isIso_singularHomology_map_nerveInclusion_of_isIso_closedConvex`.
- `AbstractSimplicialComplex.real_closedConvex_unbounded_empty_witness`,
  `AbstractSimplicialComplex.real_closedConvex_strictInclusion_witness`,
  `AbstractSimplicialComplex.euclideanFinTwo_threeBalls_witness`.

## References

* Nello Blaser, Morten Brun, Odin Hoff Gardaa, Lars M. Salbu, *Core Bifiltration*,
  arXiv:2405.01214 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Limits Set TauCeti TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

/-! ### 1. Finite Nonempty `AbstractSimplicialComplex.nerve` Wrappers -/

section FiniteNerve

variable {ι V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Canonical nerve map `↥(⋃ i, U i) → Realization (nerve U hU)` for a finite family
`U : ι → Set V` of nonempty closed subsets. -/
def nerveClosedConvexMap [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_closed : ∀ i, IsClosed (U i)) : C(↥(⋃ i, U i), Realization (nerve U hU)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := finsetNerveComplexUnivHomeomorph U hU
  exact (ContinuousMap.mk e e.continuous).comp
    ((closedConvexNerveMap Finset.univ U fun i _ ↦ hU_closed i).comp
      (ContinuousMap.mk (Homeomorph.setCongr (by ext x; simp : (⋃ i ∈ (Finset.univ : Finset ι),
        U i) = ⋃ i, U i)).symm (Homeomorph.setCongr _).symm.continuous))

/-- **Closed Convex Cover Nerve Theorem for `AbstractSimplicialComplex.nerve`.** -/
def nerveClosedConvexHomotopyEquiv [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_closed : ∀ i, IsClosed (U i)) (hU_conv : ∀ i, Convex ℝ (U i)) :
    ContinuousMap.HomotopyEquiv ↥(⋃ i, U i) (Realization (nerve U hU)) := by
  let : Fintype ι := Fintype.ofFinite ι
  exact (Homeomorph.setCongr (by ext x; simp : (⋃ i ∈ (Finset.univ : Finset ι),
      U i) = ⋃ i, U i)).symm.toHomotopyEquiv.trans
    ((closedConvexNerveHomotopyEquiv Finset.univ U (fun i _ ↦ hU_closed i)
      (fun i _ ↦ hU_conv i)).trans (finsetNerveComplexUnivHomeomorph U hU).toHomotopyEquiv)

@[simp]
theorem nerveClosedConvexHomotopyEquiv_toFun [Finite ι] (U : ι → Set V)
    (hU : ∀ i, (U i).Nonempty) (hU_closed : ∀ i, IsClosed (U i))
    (hU_conv : ∀ i, Convex ℝ (U i)) :
    (nerveClosedConvexHomotopyEquiv U hU hU_closed hU_conv).toFun =
      nerveClosedConvexMap U hU hU_closed := by
  rw [nerveClosedConvexHomotopyEquiv, nerveClosedConvexMap]
  ext x
  dsimp only [ContinuousMap.HomotopyEquiv.trans, Homeomorph.toHomotopyEquiv]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.coe_toContinuousMap,
    closedConvexNerveHomotopyEquiv_toFun]

/-- **Functoriality for `AbstractSimplicialComplex.nerve` (order-level inclusion).** -/
theorem nerve_closedConvex_functorial_le [Finite ι] {U W : ι → Set V}
    (hU : ∀ i, (U i).Nonempty) (hU_closed : ∀ i, IsClosed (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (hW : ∀ i, (W i).Nonempty) (hW_closed : ∀ i, IsClosed (W i)) (hW_conv : ∀ i, Convex ℝ (W i))
    (hUW : ∀ i, U i ⊆ W i) :
    ((ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _)).comp
        (nerveClosedConvexMap U hU hU_closed)).Homotopic
      ((nerveClosedConvexMap W hW hW_closed).comp
        (ContinuousMap.inclusion (Set.iUnion_mono hUW))) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hbase := closedConvexNerve_functorial (I := (Finset.univ : Finset ι)) (J := Finset.univ)
    (fun i _ ↦ hU_closed i) (fun i _ ↦ hU_conv i)
    (fun i _ ↦ hW_closed i) (fun i _ ↦ hW_conv i) Subset.rfl (fun i _ ↦ hUW i)
  let hU_univ : C(↥(⋃ i, U i), ↥(⋃ i ∈ (Finset.univ : Finset ι), U i)) :=
    ContinuousMap.mk (Homeomorph.setCongr (by ext x; simp)).symm
      (Homeomorph.setCongr _).symm.continuous
  let hW_univ : C(↥(⋃ i, W i), ↥(⋃ i ∈ (Finset.univ : Finset ι), W i)) :=
    ContinuousMap.mk (Homeomorph.setCongr (by ext x; simp)).symm
      (Homeomorph.setCongr _).symm.continuous
  let eU := ContinuousMap.mk (finsetNerveComplexUnivHomeomorph U hU)
    (finsetNerveComplexUnivHomeomorph U hU).continuous
  let eW := ContinuousMap.mk (finsetNerveComplexUnivHomeomorph W hW)
    (finsetNerveComplexUnivHomeomorph W hW).continuous
  have h1 : (ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _)).comp eU =
      eW.comp (finsetNerveComplexInclusion (Subset.rfl : Finset.univ ⊆ Finset.univ)
        (fun i _ ↦ hUW i)).realizationMap := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_mk, ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion
        (nerve_mono hU hW hUW)]
    exact finsetNerveComplexUnivHomeomorph_naturality hU hW hUW x
  have hlhs : ((ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _)).comp
        (nerveClosedConvexMap U hU hU_closed)) =
      eW.comp (((finsetNerveComplexInclusion (Subset.rfl : Finset.univ ⊆ Finset.univ)
        (fun i _ ↦ hUW i)).realizationMap.comp
          (closedConvexNerveMap Finset.univ U fun i _ ↦ hU_closed i)).comp hU_univ) := by
    rw [nerveClosedConvexMap, ← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc]
    erw [h1]
    simp only [ContinuousMap.comp_assoc]
    rfl
  have hrhs : (nerveClosedConvexMap W hW hW_closed).comp
        (ContinuousMap.inclusion (Set.iUnion_mono hUW)) =
      eW.comp ((closedConvexNerveMap Finset.univ W fun i _ ↦ hW_closed i).comp
        ((ContinuousMap.inclusion (Set.iUnion₂_subset fun i _ ↦
          (hUW i).trans (Set.subset_biUnion_of_mem (Finset.mem_univ i)))).comp hU_univ)) := by
    rw [nerveClosedConvexMap, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
    rfl
  rw [hlhs, hrhs]
  exact (ContinuousMap.Homotopic.refl eW).comp (hbase.comp (ContinuousMap.Homotopic.refl hU_univ))

/-- **Functoriality for `AbstractSimplicialComplex.nerve` (`nerveInclusion`).** -/
theorem nerve_closedConvex_functorial [DecidableEq ι] [Finite ι] {U W : ι → Set V}
    (hU : ∀ i, (U i).Nonempty) (hU_closed : ∀ i, IsClosed (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (hW : ∀ i, (W i).Nonempty) (hW_closed : ∀ i, IsClosed (W i)) (hW_conv : ∀ i, Convex ℝ (W i))
    (hUW : ∀ i, U i ⊆ W i) :
    ((nerveInclusion hU hW hUW).realizationMap.comp
        (nerveClosedConvexMap U hU hU_closed)).Homotopic
      ((nerveClosedConvexMap W hW hW_closed).comp
        (ContinuousMap.inclusion (Set.iUnion_mono hUW))) := by
  have heq : (nerveInclusion hU hW hUW).realizationMap =
      ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _) := by
    apply ContinuousMap.ext
    intro x
    exact congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion
      (nerve_mono hU hW hUW)) x
  rw [heq]
  exact nerve_closedConvex_functorial_le hU hU_closed hU_conv hW hW_closed hW_conv hUW

end FiniteNerve

/-! ### 2. Singular Homology Isomorphisms and Naturality -/

section SingularHomology

universe u v w

variable {ι V : Type u} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Homological Closed Convex Cover Nerve Theorem.** `closedConvexNerveMap I U hU_closed`
induces an isomorphism on degree-`n` singular homology with coefficients in `R : C`. -/
def closedConvexNerveHomologyIso (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of ↥(⋃ i ∈ I, U i)) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (Realization (finsetNerveComplex I U))) :=
  (closedConvexNerveHomotopyEquiv I U hU_closed hU_conv).singularHomologyIso R n

@[simp]
theorem closedConvexNerveHomologyIso_hom (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    (closedConvexNerveHomologyIso I U hU_closed hU_conv C R n).hom =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (closedConvexNerveMap I U hU_closed)) := by
  rw [closedConvexNerveHomologyIso, ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
    closedConvexNerveHomotopyEquiv_toFun]

/-- **Naturality of `closedConvexNerveHomologyIso`** under `I ⊆ J` and `∀ i ∈ I, U i ⊆ W i`. -/
@[reassoc]
theorem closedConvexNerveHomologyIso_hom_naturality [DecidableEq ι]
    {I J : Finset ι} {U W : ι → Set V}
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (hW_closed : ∀ j ∈ J, IsClosed (W j)) (hW_conv : ∀ j ∈ J, Convex ℝ (W j))
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i) (C : Type w) [Category.{v} C] [HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom
          (ContinuousMap.inclusion (Set.iUnion₂_subset fun i hi ↦
            (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi))))) ≫
        (closedConvexNerveHomologyIso J W hW_closed hW_conv C R n).hom =
      (closedConvexNerveHomologyIso I U hU_closed hU_conv C R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (finsetNerveComplexInclusion hIJ hUW).realizationMap) := by
  let F := (AlgebraicTopology.singularHomologyFunctor C n).obj R
  rw [closedConvexNerveHomologyIso_hom, closedConvexNerveHomologyIso_hom,
    ← F.map_comp, ← F.map_comp]
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (closedConvexNerve_functorial hU_closed hU_conv hW_closed hW_conv hIJ hUW).some R n).symm

/-- If `⋃ i ∈ I, U i ↪ ⋃ j ∈ J, W j` induces a singular homology isomorphism in degree `n`, then
so does `(finsetNerveComplexInclusion hIJ hUW).realizationMap`. -/
theorem isIso_singularHomology_map_finsetNerveComplexInclusion_of_isIso [DecidableEq ι]
    {I J : Finset ι} {U W : ι → Set V}
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (hW_closed : ∀ j ∈ J, IsClosed (W j)) (hW_conv : ∀ j ∈ J, Convex ℝ (W j))
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i) (C : Type w) [Category.{v} C] [HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ)
    [IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.iUnion₂_subset fun i hi ↦
        (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi))))))] :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (finsetNerveComplexInclusion hIJ hUW).realizationMap)) := by
  have : IsIso ((closedConvexNerveHomologyIso I U hU_closed hU_conv C R n).hom ≫
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (finsetNerveComplexInclusion hIJ hUW).realizationMap)) := by
    rw [← closedConvexNerveHomologyIso_hom_naturality
      hU_closed hU_conv hW_closed hW_conv hIJ hUW C R n]
    infer_instance
  exact IsIso.of_isIso_comp_left (closedConvexNerveHomologyIso I U hU_closed hU_conv C R n).hom _

/-- If `⋃ i ∈ I, U i ↪ ⋃ j ∈ J, W j` is a homotopy equivalence, then
`(finsetNerveComplexInclusion hIJ hUW).realizationMap` induces a homology isomorphism. -/
theorem isIso_singularHomology_map_finsetNerveComplexInclusion_of_homotopyEquiv [DecidableEq ι]
    {I J : Finset ι} {U W : ι → Set V}
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (hW_closed : ∀ j ∈ J, IsClosed (W j)) (hW_conv : ∀ j ∈ J, Convex ℝ (W j))
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i)
    (e : ContinuousMap.HomotopyEquiv ↥(⋃ i ∈ I, U i) ↥(⋃ j ∈ J, W j))
    (he : e.toFun = ContinuousMap.inclusion (Set.iUnion₂_subset fun i hi ↦
      (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi))))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (finsetNerveComplexInclusion hIJ hUW).realizationMap)) := by
  have : IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.iUnion₂_subset fun i hi ↦
        (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi)))))) := by
    rw [← he, ← ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
    infer_instance
  exact isIso_singularHomology_map_finsetNerveComplexInclusion_of_isIso
    hU_closed hU_conv hW_closed hW_conv hIJ hUW C R n

/-- **Homological Nerve Isomorphism for `AbstractSimplicialComplex.nerve`.** -/
def nerveClosedConvexHomologyIso [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_closed : ∀ i, IsClosed (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of ↥(⋃ i, U i)) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (Realization (nerve U hU))) :=
  (nerveClosedConvexHomotopyEquiv U hU hU_closed hU_conv).singularHomologyIso R n

@[simp]
theorem nerveClosedConvexHomologyIso_hom [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_closed : ∀ i, IsClosed (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    (nerveClosedConvexHomologyIso U hU hU_closed hU_conv C R n).hom =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (nerveClosedConvexMap U hU hU_closed)) := by
  rw [nerveClosedConvexHomologyIso, ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
    nerveClosedConvexHomotopyEquiv_toFun]

/-- **Naturality of `nerveClosedConvexHomologyIso` under pointwise inclusions `U i ⊆ W i`.** -/
@[reassoc]
theorem nerveClosedConvexHomologyIso_hom_naturality [DecidableEq ι] [Finite ι]
    {U W : ι → Set V} (hU : ∀ i, (U i).Nonempty) (hU_closed : ∀ i, IsClosed (U i))
    (hU_conv : ∀ i, Convex ℝ (U i)) (hW : ∀ i, (W i).Nonempty) (hW_closed : ∀ i, IsClosed (W i))
    (hW_conv : ∀ i, Convex ℝ (W i)) (hUW : ∀ i, U i ⊆ W i) (C : Type w) [Category.{v} C]
    [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.iUnion_mono hUW))) ≫
        (nerveClosedConvexHomologyIso W hW hW_closed hW_conv C R n).hom =
      (nerveClosedConvexHomologyIso U hU hU_closed hU_conv C R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (nerveInclusion hU hW hUW).realizationMap) := by
  let F := (AlgebraicTopology.singularHomologyFunctor C n).obj R
  rw [nerveClosedConvexHomologyIso_hom, nerveClosedConvexHomologyIso_hom,
    ← F.map_comp, ← F.map_comp]
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (nerve_closedConvex_functorial hU hU_closed hU_conv hW hW_closed hW_conv hUW).some R n).symm

/-- If `⋃ i, U i ↪ ⋃ i, W i` induces a degree-`n` homology isomorphism for finite nonempty
closed convex families, then so does `(nerveInclusion hU hW hUW).realizationMap`. -/
theorem isIso_singularHomology_map_nerveInclusion_of_isIso_closedConvex
    [DecidableEq ι] [Finite ι] {U W : ι → Set V}
    (hU : ∀ i, (U i).Nonempty) (hU_closed : ∀ i, IsClosed (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (hW : ∀ i, (W i).Nonempty) (hW_closed : ∀ i, IsClosed (W i)) (hW_conv : ∀ i, Convex ℝ (W i))
    (hUW : ∀ i, U i ⊆ W i) (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (n : ℕ)
    [IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.iUnion_mono hUW))))] :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (nerveInclusion hU hW hUW).realizationMap)) := by
  have : IsIso ((nerveClosedConvexHomologyIso U hU hU_closed hU_conv C R n).hom ≫
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (nerveInclusion hU hW hUW).realizationMap)) := by
    rw [← nerveClosedConvexHomologyIso_hom_naturality
      hU hU_closed hU_conv hW hW_closed hW_conv hUW C R n]
    infer_instance
  exact IsIso.of_isIso_comp_left (nerveClosedConvexHomologyIso U hU hU_closed hU_conv C R n).hom _

end SingularHomology

/-! ### 3. Concrete Domain Witnesses -/

section Witnesses

/-- Witness on `ℝ` combining `[-1, 1]`, `[0, ∞)`, and `∅`: index `2` is omitted from active
vertices and `closedConvexNerveHomotopyEquiv` yields the homotopy equivalence. -/
theorem real_closedConvex_unbounded_empty_witness :
    let U : Fin 3 → Set ℝ := ![Set.Icc (-1 : ℝ) 1, Set.Ici (0 : ℝ), ∅]
    (2 : Fin 3) ∉ (PreAbstractSimplicialComplex.finsetNerve
        (Finset.univ : Finset (Fin 3)) U).vertices ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(⋃ i ∈ (Finset.univ : Finset (Fin 3)), U i)
        (Realization (finsetNerveComplex (Finset.univ : Finset (Fin 3)) U))) := by
  intro U
  refine ⟨by simp [U], ⟨closedConvexNerveHomotopyEquiv Finset.univ U
    (fun i _ ↦ by fin_cases i <;> [exact isClosed_Icc; exact isClosed_Ici; exact isClosed_empty])
    (fun i _ ↦ by
      fin_cases i <;> [exact convex_Icc (-1) 1; exact convex_Ici 0; exact convex_empty])⟩⟩

/-- Functoriality witness on `ℝ`: the strict inclusion `[0, 1] ∪ [2, 3] ⊂ [0, 2] ∪ [1, 3]`
maps a disconnected nerve to a `1`-simplex nerve and instantiates `closedConvexNerve_functorial`. -/
theorem real_closedConvex_strictInclusion_witness :
    let U : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Icc (0 : ℝ) 1 else Set.Icc (2 : ℝ) 3
    let W : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Icc (0 : ℝ) 2 else Set.Icc (1 : ℝ) 3
    ({⟨0, (mem_vertices_finsetNerve_iff (U := U)).mpr ⟨Finset.mem_univ 0, ⟨0, by
          dsimp only [U]; simp only [↓reduceIte, Set.mem_Icc]; norm_num⟩⟩⟩,
        ⟨1, (mem_vertices_finsetNerve_iff (U := U)).mpr ⟨Finset.mem_univ 1, ⟨2, by
          dsimp only [U]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Set.mem_Icc]
          norm_num⟩⟩⟩} :
        Finset _) ∉ finsetNerveComplex (Finset.univ : Finset (Fin 2)) U ∧
      ({⟨0, (mem_vertices_finsetNerve_iff (U := W)).mpr ⟨Finset.mem_univ 0, ⟨0, by
          dsimp only [W]; simp only [↓reduceIte, Set.mem_Icc]; norm_num⟩⟩⟩,
        ⟨1, (mem_vertices_finsetNerve_iff (U := W)).mpr ⟨Finset.mem_univ 1, ⟨1, by
          dsimp only [W]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Set.mem_Icc]
          norm_num⟩⟩⟩} :
        Finset _) ∈ finsetNerveComplex (Finset.univ : Finset (Fin 2)) W ∧
      ((finsetNerveComplexInclusion (Subset.rfl : (Finset.univ : Finset (Fin 2)) ⊆ Finset.univ)
          (fun i _ x hx ↦ by
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              simp only [U, W, ↓reduceIte, one_ne_zero, Set.mem_Icc] at hx ⊢ <;>
              constructor <;> linarith)).realizationMap.comp
          (closedConvexNerveMap Finset.univ U
            (fun i _ ↦ by fin_cases i <;> exact isClosed_Icc))).Homotopic
        ((closedConvexNerveMap Finset.univ W
          (fun i _ ↦ by fin_cases i <;> exact isClosed_Icc)).comp
          (ContinuousMap.inclusion (Set.iUnion₂_subset fun i _ ↦ Set.Subset.trans
            (fun (x : ℝ) (hx : x ∈ U i) ↦ by
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
                simp only [U, W, ↓reduceIte, one_ne_zero, Set.mem_Icc] at hx ⊢ <;>
                constructor <;> linarith)
            (Set.subset_biUnion_of_mem (Finset.mem_univ i))))) := by
  intro U W
  have hsub (i : Fin 2) (_ : i ∈ (Finset.univ : Finset (Fin 2))) : U i ⊆ W i := fun _ hx ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [U, W, ↓reduceIte, one_ne_zero, Set.mem_Icc] at hx ⊢ <;>
      constructor <;> linarith
  refine ⟨?_, ?_, closedConvexNerve_functorial
    (fun i _ ↦ by fin_cases i <;> exact isClosed_Icc)
    (fun i _ ↦ by fin_cases i <;> exact convex_Icc _ _)
    (fun i _ ↦ by fin_cases i <;> exact isClosed_Icc)
    (fun i _ ↦ by fin_cases i <;> exact convex_Icc _ _) Subset.rfl hsub⟩
  · intro h
    obtain ⟨_, x, hx⟩ := mem_finsetNerveComplex_iff.mp h
    have hmem := Set.mem_iInter₂.mp hx
    have hx0 : x ∈ Set.Icc (0 : ℝ) 1 := hmem _ (Finset.mem_insert_self _ _)
    have hx1 : x ∈ Set.Icc (2 : ℝ) 3 :=
      hmem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    linarith [hx0.2, hx1.1]
  · refine mem_finsetNerveComplex_iff.mpr ⟨by simp, (3 / 2 : ℝ),
      Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [W, ↓reduceIte, Set.mem_Icc] <;>
      constructor <;> norm_num

/-- Witness in `EuclideanSpace ℝ (Fin 2)`: three closed disks of radius `6 / 5` centered at
`(0, 0)`, `(2, 0)`, and `(1, 2)` intersect pairwise (`{0, 1}` is a face), have empty triple
intersection (`{0, 1, 2}` is not a face), and their union is homotopy equivalent to `|nerve|`. -/
theorem euclideanFinTwo_threeBalls_witness :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[2, 0], !₂[1, 2]]
    let B : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.closedBall (c i) (6 / 5 : ℝ)
    let hB : ∀ i, (B i).Nonempty := fun i ↦ ⟨c i, Metric.mem_closedBall_self (by norm_num)⟩
    ({0, 1} : Finset (Fin 3)) ∈ nerve B hB ∧ ({0, 1, 2} : Finset (Fin 3)) ∉ nerve B hB ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(⋃ i : Fin 3, B i) (Realization (nerve B hB))) := by
  intro c B hB
  have hmem (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
      x ∈ B i ↔ (x 0 - c i 0) ^ 2 + (x 1 - c i 1) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - c i‖ ^ 2 = (x 0 - c i 0) ^ 2 + (x 1 - c i 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    exact ⟨fun h ↦ hsq ▸ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ le_of_sq_le_sq (hsq.symm ▸ h) (by norm_num)⟩
  refine ⟨?_, ?_, ⟨nerveClosedConvexHomotopyEquiv B hB
    (fun _ ↦ Metric.isClosed_closedBall) (fun _ ↦ convex_closedBall _ _)⟩⟩
  · refine mem_nerve_iff.mpr
      ⟨Finset.insert_nonempty _ _, !₂[1, 0], Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [hmem]
    rcases hi with rfl | rfl <;> simp [c] <;> norm_num
  · intro h
    obtain ⟨_, x, hx⟩ := mem_nerve_iff.mp h
    have h0 : (x 0) ^ 2 + (x 1) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
      simpa [c] using (hmem x 0).mp (Set.mem_iInter₂.mp hx 0 (by simp))
    have h1 : (x 0 - 2) ^ 2 + (x 1) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
      simpa [c] using (hmem x 1).mp (Set.mem_iInter₂.mp hx 1 (by simp))
    have h2 : (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
      simpa [c] using (hmem x 2).mp (Set.mem_iInter₂.mp hx 2 (by simp))
    have hb_sq : (x 1) ^ 2 ≤ 11 / 25 := by nlinarith [sq_nonneg (x 0 - 1)]
    have hb_lt : x 1 < 7 / 10 := by nlinarith
    have hb2_gt : (13 / 10 : ℝ) ^ 2 < (x 1 - 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x 0 - 1)]

end Witnesses

end AbstractSimplicialComplex
