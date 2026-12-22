module

public import PaperLib.CategoryTheory.Preadditive.CatCenter
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.Exact.Functor
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Semisimple.CatCenter
public import TauCeti.CategoryTheory.Semisimple.Multiplicity

import PaperLib.CategoryTheory.Semisimple.Functor
import Mathlib.Algebra.GroupWithZero.Indicator
import TauCeti.CategoryTheory.Semisimple.Biproduct

/-!
# Central Subset Idempotents, Functorial Isotypic Decomposition, and Categorical Centers

Even when a finite semisimple abelian category `C` carries no ground field and `SimpleClasses C` is
infinite, the canonical `ℤ`-linear enrichment of `C` allows indicator functions on
`SimpleClasses C` to act centrally via `TauCeti.simpleScalarsToCatCenter`. Taking categorical images
of these central idempotents produces functorial isotypic components, canonical biproduct
decompositions over the finite multiplicity support of each object, and an exact ring-theoretic
description of `CatCenter C`.

## Main declarations

* `TauCeti.centralSubsetIdempotent`, `TauCeti.isotypicProjector`,
  `TauCeti.sum_support_isotypicProjector_app`, `TauCeti.sum_univ_isotypicProjector`.
* `TauCeti.isotypicObj`, `TauCeti.isotypicι`, `TauCeti.isotypicπ`, `TauCeti.isotypicFunctor`,
  `TauCeti.isotypicιNatTrans`, `TauCeti.isotypicπNatTrans`,
  `TauCeti.simpleMultiplicities_isotypicObj`, `TauCeti.isotypicObjIsoBiproduct`,
  `TauCeti.isotypicIndexedBiproductIso`, `TauCeti.isotypicSupportBiproductIso`,
  `TauCeti.isotypicBiproductIso`.
* `TauCeti.isField_center_end_simpleRepr`, `TauCeti.bijective_pi_evalCenterRingHom`,
  `TauCeti.catCenterEquivProdSimpleEndCenter`, `TauCeti.simpleScalarsToCatCenter_injective`,
  `TauCeti.simpleScalarsCatCenterAlgEquiv`.

## References

* Sebastian Burciu, *On some Frobenius type divisibility results in a premodular category*,
  arXiv:2209.12530 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u w

/-! ### 1. Central subset idempotents and isotypic projectors -/

section Projectors

variable (C : Type u) [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

/-- Central subset idempotent in `CatCenter C` attached to a subset `S : Set (SimpleClasses C)`,
defined via `simpleScalarsToCatCenter ℤ C` applied to the indicator function `S.indicator 1`. -/
def centralSubsetIdempotent (S : Set (SimpleClasses C)) : CatCenter C :=
  simpleScalarsToCatCenter ℤ C (S.indicator 1)

/-- Explicit formula for `centralSubsetIdempotent C S`. -/
theorem centralSubsetIdempotent_def (S : Set (SimpleClasses C)) :
    centralSubsetIdempotent C S = simpleScalarsToCatCenter ℤ C (S.indicator 1) := rfl

/-- Central isotypic projector in `CatCenter C` attached to a simple isomorphism class
`S : SimpleClasses C`, defined as `centralSubsetIdempotent C {S}`. -/
def isotypicProjector (S : SimpleClasses C) : CatCenter C :=
  centralSubsetIdempotent C {S}

/-- Explicit formula for `isotypicProjector C S`. -/
theorem isotypicProjector_def (S : SimpleClasses C) :
    isotypicProjector C S = centralSubsetIdempotent C {S} := rfl

/-- The central subset idempotent of the empty set is `0`. -/
@[simp, grind =]
theorem centralSubsetIdempotent_empty : centralSubsetIdempotent C ∅ = 0 := by
  rw [centralSubsetIdempotent_def, Set.indicator_empty]
  exact map_zero (simpleScalarsToCatCenter ℤ C)

/-- The central subset idempotent of `Set.univ` is `1`. -/
@[simp, grind =]
theorem centralSubsetIdempotent_univ : centralSubsetIdempotent C Set.univ = 1 := by
  rw [centralSubsetIdempotent_def, Set.indicator_univ, map_one]

/-- Multiplication of central subset idempotents corresponds to set intersection. -/
@[simp, grind =]
theorem centralSubsetIdempotent_mul (S T : Set (SimpleClasses C)) :
    centralSubsetIdempotent C S * centralSubsetIdempotent C T =
      centralSubsetIdempotent C (S ∩ T) := by
  rw [centralSubsetIdempotent_def, centralSubsetIdempotent_def, centralSubsetIdempotent_def,
    ← map_mul, ← Set.inter_indicator_one]

/-- Complement identity `e_{Sᶜ} = 1 - e_S` in `CatCenter C`. -/
theorem centralSubsetIdempotent_compl (S : Set (SimpleClasses C)) :
    centralSubsetIdempotent C Sᶜ = 1 - centralSubsetIdempotent C S := by
  rw [eq_sub_iff_add_eq, centralSubsetIdempotent_def, centralSubsetIdempotent_def, ← map_add,
    Set.indicator_compl_add_self, map_one]

/-- Every central subset idempotent is an idempotent element of `CatCenter C`. -/
theorem isIdempotentElem_centralSubsetIdempotent (S : Set (SimpleClasses C)) :
    IsIdempotentElem (centralSubsetIdempotent C S) := by
  rw [IsIdempotentElem, centralSubsetIdempotent_mul, Set.inter_self]

/-- Every central isotypic projector is idempotent under multiplication in `CatCenter C`. -/
@[simp, grind =]
theorem isotypicProjector_mul_self (S : SimpleClasses C) :
    isotypicProjector C S * isotypicProjector C S = isotypicProjector C S := by
  rw [isotypicProjector_def, centralSubsetIdempotent_mul, Set.inter_self]

/-- Distinct central isotypic projectors are orthogonal in `CatCenter C`. -/
theorem isotypicProjector_mul_of_ne {S T : SimpleClasses C} (h : S ≠ T) :
    isotypicProjector C S * isotypicProjector C T = 0 := by
  rw [isotypicProjector_def, isotypicProjector_def, centralSubsetIdempotent_mul,
    (Set.disjoint_singleton.mpr h).inter_eq, centralSubsetIdempotent_empty]

/-- Every central isotypic projector is idempotent in `CatCenter C`. -/
theorem isIdempotentElem_isotypicProjector (S : SimpleClasses C) :
    IsIdempotentElem (isotypicProjector C S) := isotypicProjector_mul_self C S

variable {C}

/-- Objectwise composition of two central subset idempotents corresponds to set intersection. -/
@[simp, grind =, reassoc]
theorem centralSubsetIdempotent_app_comp_app (S T : Set (SimpleClasses C)) (X : C) :
    (centralSubsetIdempotent C S).app X ≫ (centralSubsetIdempotent C T).app X =
      (centralSubsetIdempotent C (S ∩ T)).app X := by
  rw [← CatCenter.mul_app, centralSubsetIdempotent_mul]

/-- Objectwise idempotence of `(isotypicProjector C S).app X`. -/
@[simp, grind =, reassoc]
theorem isotypicProjector_app_comp_self (S : SimpleClasses C) (X : C) :
    (isotypicProjector C S).app X ≫ (isotypicProjector C S).app X =
      (isotypicProjector C S).app X := by rw [← CatCenter.mul_app, isotypicProjector_mul_self]

/-- Objectwise orthogonality of distinct central isotypic projectors. -/
@[reassoc]
theorem isotypicProjector_app_comp_app_of_ne {S T : SimpleClasses C} (h : S ≠ T) (X : C) :
    (isotypicProjector C S).app X ≫ (isotypicProjector C T).app X = 0 := by
  rw [← CatCenter.mul_app, isotypicProjector_mul_of_ne C h, CatCenter.app_zero]

/-- Postcomposition with `(centralSubsetIdempotent C S).app X` fixes morphisms out of simple
objects in `S`. -/
@[simp, grind =, reassoc]
theorem comp_centralSubsetIdempotent_app_of_mem {S : Set (SimpleClasses C)} {T X : C} [Simple T]
    (h : SimpleClasses.classOf T ∈ S) (s : T ⟶ X) :
    s ≫ (centralSubsetIdempotent C S).app X = s := by
  rw [centralSubsetIdempotent_def, comp_simpleScalarsToCatCenter_app, Set.indicator_of_mem h,
    Pi.one_apply, one_smul]

/-- Postcomposition with `(centralSubsetIdempotent C S).app X` kills morphisms out of simple
objects outside `S`. -/
@[simp, grind =, reassoc]
theorem comp_centralSubsetIdempotent_app_of_notMem {S : Set (SimpleClasses C)} {T X : C} [Simple T]
    (h : SimpleClasses.classOf T ∉ S) (s : T ⟶ X) :
    s ≫ (centralSubsetIdempotent C S).app X = 0 := by
  rw [centralSubsetIdempotent_def, comp_simpleScalarsToCatCenter_app, Set.indicator_of_notMem h,
    zero_smul]

/-- Action of `centralSubsetIdempotent C S` on a morphism `s : T ⟶ X` out of a simple object
`T`. -/
theorem comp_centralSubsetIdempotent_app (S : Set (SimpleClasses C)) {T X : C} [Simple T]
    (s : T ⟶ X) :
    s ≫ (centralSubsetIdempotent C S).app X =
      @ite _ (SimpleClasses.classOf T ∈ S) (Classical.propDecidable _) s 0 := by
  classical split_ifs with h
  · exact comp_centralSubsetIdempotent_app_of_mem h s
  · exact comp_centralSubsetIdempotent_app_of_notMem h s

/-- `(centralSubsetIdempotent C S).app T` acts as `𝟙 T` when `T` belongs to `S`. -/
@[simp, grind =]
theorem centralSubsetIdempotent_app_of_mem {S : Set (SimpleClasses C)} {T : C} [Simple T]
    (h : SimpleClasses.classOf T ∈ S) : (centralSubsetIdempotent C S).app T = 𝟙 T := by
  have := comp_centralSubsetIdempotent_app_of_mem h (𝟙 T); rwa [Category.id_comp] at this

/-- `(centralSubsetIdempotent C S).app T` vanishes when `T` does not belong to `S`. -/
@[simp, grind =]
theorem centralSubsetIdempotent_app_of_notMem {S : Set (SimpleClasses C)} {T : C} [Simple T]
    (h : SimpleClasses.classOf T ∉ S) : (centralSubsetIdempotent C S).app T = 0 := by
  have := comp_centralSubsetIdempotent_app_of_notMem h (𝟙 T); rwa [Category.id_comp] at this

/-- Precomposition with `(centralSubsetIdempotent C S).app X` fixes morphisms into simple objects
in `S`. -/
@[simp, grind =, reassoc]
theorem centralSubsetIdempotent_app_comp_of_mem {S : Set (SimpleClasses C)} {X T : C} [Simple T]
    (h : SimpleClasses.classOf T ∈ S) (p : X ⟶ T) :
    (centralSubsetIdempotent C S).app X ≫ p = p := by
  rw [← (centralSubsetIdempotent C S).naturality p, centralSubsetIdempotent_app_of_mem h,
    Category.comp_id]

/-- Precomposition with `(centralSubsetIdempotent C S).app X` kills morphisms into simple objects
outside `S`. -/
@[simp, grind =, reassoc]
theorem centralSubsetIdempotent_app_comp_of_notMem {S : Set (SimpleClasses C)} {X T : C} [Simple T]
    (h : SimpleClasses.classOf T ∉ S) (p : X ⟶ T) :
    (centralSubsetIdempotent C S).app X ≫ p = 0 := by
  rw [← (centralSubsetIdempotent C S).naturality p, centralSubsetIdempotent_app_of_notMem h,
    comp_zero]

/-- Dual action of `centralSubsetIdempotent C S` on a morphism `p : X ⟶ T` into a simple
object. -/
theorem centralSubsetIdempotent_app_comp (S : Set (SimpleClasses C)) {X T : C} [Simple T]
    (p : X ⟶ T) :
    (centralSubsetIdempotent C S).app X ≫ p =
      @ite _ (SimpleClasses.classOf T ∈ S) (Classical.propDecidable _) p 0 := by
  classical split_ifs with h
  · exact centralSubsetIdempotent_app_comp_of_mem h p
  · exact centralSubsetIdempotent_app_comp_of_notMem h p

/-- Postcomposition with `(isotypicProjector C S).app X` fixes morphisms out of simple objects in
class `S`. -/
@[simp, grind =, reassoc]
theorem comp_isotypicProjector_app_of_eq {S : SimpleClasses C} {T X : C} [Simple T]
    (h : SimpleClasses.classOf T = S) (s : T ⟶ X) : s ≫ (isotypicProjector C S).app X = s :=
  isotypicProjector_def C S ▸
    comp_centralSubsetIdempotent_app_of_mem (Set.mem_singleton_iff.mpr h) s

/-- Postcomposition with `(isotypicProjector C S).app X` kills morphisms out of simple objects not
in class `S`. -/
@[simp, grind =, reassoc]
theorem comp_isotypicProjector_app_of_ne {S : SimpleClasses C} {T X : C} [Simple T]
    (h : SimpleClasses.classOf T ≠ S) (s : T ⟶ X) : s ≫ (isotypicProjector C S).app X = 0 :=
  isotypicProjector_def C S ▸
    comp_centralSubsetIdempotent_app_of_notMem (by rwa [Set.mem_singleton_iff]) s

/-- Action of `isotypicProjector C S` on a morphism `s : T ⟶ X` out of a simple object `T`. -/
theorem comp_isotypicProjector_app (S : SimpleClasses C) {T X : C} [Simple T] (s : T ⟶ X) :
    s ≫ (isotypicProjector C S).app X =
      @ite _ (SimpleClasses.classOf T = S) (Classical.propDecidable _) s 0 := by
  classical split_ifs with h
  · exact comp_isotypicProjector_app_of_eq h s
  · exact comp_isotypicProjector_app_of_ne h s

/-- A morphism `s : T ⟶ X` out of a simple object `T` is fixed by its own isotypic projector. -/
@[grind =, reassoc]
theorem comp_isotypicProjector_app_classOf {T X : C} [Simple T] (s : T ⟶ X) :
    s ≫ (isotypicProjector C (SimpleClasses.classOf T)).app X = s :=
  comp_isotypicProjector_app_of_eq rfl s

/-- `(isotypicProjector C S).app S.repr` is the identity on `S.repr`. -/
@[simp, grind =]
theorem isotypicProjector_app_repr_self (S : SimpleClasses C) :
    (isotypicProjector C S).app S.repr = 𝟙 S.repr := by
  have := comp_isotypicProjector_app_of_eq (SimpleClasses.classOf_repr S) (𝟙 S.repr)
  rwa [Category.id_comp] at this

/-- `(isotypicProjector C S).app T.repr` vanishes for distinct simple classes `T ≠ S`. -/
@[simp, grind =]
theorem isotypicProjector_app_repr_of_ne {S T : SimpleClasses C} (h : T ≠ S) :
    (isotypicProjector C S).app T.repr = 0 := by
  have := comp_isotypicProjector_app_of_ne (by rwa [SimpleClasses.classOf_repr]) (𝟙 T.repr)
  rwa [Category.id_comp] at this

/-- Precomposition with `(isotypicProjector C S).app X` fixes morphisms into simple objects in
class `S`. -/
@[simp, grind =, reassoc]
theorem isotypicProjector_app_comp_of_eq {S : SimpleClasses C} {X T : C} [Simple T]
    (h : SimpleClasses.classOf T = S) (p : X ⟶ T) : (isotypicProjector C S).app X ≫ p = p :=
  isotypicProjector_def C S ▸
    centralSubsetIdempotent_app_comp_of_mem (Set.mem_singleton_iff.mpr h) p

/-- Precomposition with `(isotypicProjector C S).app X` kills morphisms into simple objects not in
class `S`. -/
@[simp, grind =, reassoc]
theorem isotypicProjector_app_comp_of_ne {S : SimpleClasses C} {X T : C} [Simple T]
    (h : SimpleClasses.classOf T ≠ S) (p : X ⟶ T) : (isotypicProjector C S).app X ≫ p = 0 :=
  isotypicProjector_def C S ▸
    centralSubsetIdempotent_app_comp_of_notMem (by rwa [Set.mem_singleton_iff]) p

/-- Dual action of `isotypicProjector C S` on a morphism `p : X ⟶ T` into a simple object `T`. -/
theorem isotypicProjector_app_comp (S : SimpleClasses C) {X T : C} [Simple T] (p : X ⟶ T) :
    (isotypicProjector C S).app X ≫ p =
      @ite _ (SimpleClasses.classOf T = S) (Classical.propDecidable _) p 0 := by
  classical split_ifs with h
  · exact isotypicProjector_app_comp_of_eq h p
  · exact isotypicProjector_app_comp_of_ne h p

/-- A morphism `p : X ⟶ T` into a simple object `T` absorbs its own isotypic projector. -/
@[grind =, reassoc]
theorem isotypicProjector_app_classOf_comp {X T : C} [Simple T] (p : X ⟶ T) :
    (isotypicProjector C (SimpleClasses.classOf T)).app X ≫ p = p :=
  isotypicProjector_app_comp_of_eq rfl p

/-- **Support partition of unity.** For every object `X : C` (without assuming `SimpleClasses C` is
finite), the components `(isotypicProjector C S).app X` over `(simpleMultiplicities X).support` sum
to `𝟙 X`. -/
theorem sum_support_isotypicProjector_app (X : C) :
    ∑ S ∈ (simpleMultiplicities X).support, (isotypicProjector C S).app X = 𝟙 X := by
  refine (𝟭 C).hom_ext_of_simple fun T _ s ↦ ?_
  dsimp only [Functor.id_map, Functor.id_obj]
  rw [Category.comp_id, Preadditive.comp_sum]
  by_cases hs : s = 0
  · simp [hs]
  · rw [Finset.sum_eq_single (SimpleClasses.classOf T)]
    · exact comp_isotypicProjector_app_classOf s
    · intro S _ hS; exact comp_isotypicProjector_app_of_ne hS.symm s
    · intro hnot
      exact absurd (Finsupp.mem_support_iff.mpr
        ((simpleMultiplicities_apply_classOf_ne_zero_iff X T).mpr ⟨s, hs⟩)) hnot

variable (C) in
/-- When `SimpleClasses C` is finite, the central isotypic projectors sum to `1` in
`CatCenter C`. -/
@[simp]
theorem sum_univ_isotypicProjector [Fintype (SimpleClasses C)] :
    ∑ S : SimpleClasses C, isotypicProjector C S = 1 := by
  ext X
  rw [CatCenter.app_sum, CatCenter.app_one, ← sum_support_isotypicProjector_app X]
  refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_).symm
  refine (𝟭 C).hom_ext_of_simple fun T _ s ↦ ?_
  dsimp only [Functor.id_map, Functor.id_obj]
  rw [comp_zero]
  by_cases hTS : SimpleClasses.classOf T = S
  · subst hTS
    have hs0 : s = 0 := Classical.byContradiction fun hs ↦
      ((simpleMultiplicities_apply_classOf_ne_zero_iff X T).mpr ⟨s, hs⟩)
        (Finsupp.notMem_support_iff.mp hS)
    simp [hs0]
  · exact comp_isotypicProjector_app_of_ne hTS s

end Projectors

/-! ### 2. Functorial isotypic components and canonical biproduct decomposition -/

section IsotypicComponents

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The `S`-isotypic component `Limits.image ((isotypicProjector C S).app X)` of `X : C`. -/
def isotypicObj (S : SimpleClasses C) (X : C) : C :=
  Limits.image ((isotypicProjector C S).app X)

/-- Definitional unfolding of `isotypicObj S X`. -/
theorem isotypicObj_def (S : SimpleClasses C) (X : C) :
    isotypicObj S X = Limits.image ((isotypicProjector C S).app X) := rfl

/-- Canonical image monomorphism `isotypicObj S X ⟶ X`. -/
def isotypicι (S : SimpleClasses C) (X : C) : isotypicObj S X ⟶ X :=
  Limits.image.ι ((isotypicProjector C S).app X)

/-- Definitional unfolding of `isotypicι S X`. -/
theorem isotypicι_def (S : SimpleClasses C) (X : C) :
    isotypicι S X = Limits.image.ι ((isotypicProjector C S).app X) := rfl

/-- `isotypicι S X` is a monomorphism. -/
instance instMonoIsotypicι (S : SimpleClasses C) (X : C) : Mono (isotypicι S X) :=
  inferInstanceAs (Mono (Limits.image.ι ((isotypicProjector C S).app X)))

/-- Canonical image epimorphism `X ⟶ isotypicObj S X` factoring
`(isotypicProjector C S).app X`. -/
def isotypicπ (S : SimpleClasses C) (X : C) : X ⟶ isotypicObj S X :=
  Limits.factorThruImage ((isotypicProjector C S).app X)

/-- Definitional unfolding of `isotypicπ S X`. -/
theorem isotypicπ_def (S : SimpleClasses C) (X : C) :
    isotypicπ S X = Limits.factorThruImage ((isotypicProjector C S).app X) := rfl

/-- `isotypicπ S X` is an epimorphism. -/
instance instEpiIsotypicπ (S : SimpleClasses C) (X : C) : Epi (isotypicπ S X) :=
  inferInstanceAs (Epi (Limits.factorThruImage ((isotypicProjector C S).app X)))

/-- Image factorization `isotypicπ S X ≫ isotypicι S X = (isotypicProjector C S).app X`. -/
@[simp, grind =, reassoc]
theorem isotypicπ_comp_isotypicι (S : SimpleClasses C) (X : C) :
    isotypicπ S X ≫ isotypicι S X = (isotypicProjector C S).app X :=
  Limits.image.fac ((isotypicProjector C S).app X)

/-- Splitting identity `isotypicι S X ≫ isotypicπ S X = 𝟙 (isotypicObj S X)`. -/
@[simp, grind =, reassoc]
theorem isotypicι_comp_isotypicπ (S : SimpleClasses C) (X : C) :
    isotypicι S X ≫ isotypicπ S X = 𝟙 (isotypicObj S X) := by
  apply (cancel_mono (isotypicι S X)).mp; apply (cancel_epi (isotypicπ S X)).mp
  calc
    isotypicπ S X ≫ (isotypicι S X ≫ isotypicπ S X) ≫ isotypicι S X
      = (isotypicπ S X ≫ isotypicι S X) ≫ (isotypicπ S X ≫ isotypicι S X) := by
          simp only [Category.assoc]
    _ = isotypicπ S X ≫ 𝟙 (isotypicObj S X) ≫ isotypicι S X := by
          rw [isotypicπ_comp_isotypicι, isotypicProjector_app_comp_self, Category.id_comp,
            isotypicπ_comp_isotypicι]

/-- `isotypicι S X` is fixed by postcomposing with `(isotypicProjector C S).app X`. -/
@[simp, grind =, reassoc]
theorem isotypicι_comp_isotypicProjector_app (S : SimpleClasses C) (X : C) :
    isotypicι S X ≫ (isotypicProjector C S).app X = isotypicι S X := by
  rw [← isotypicπ_comp_isotypicι, isotypicι_comp_isotypicπ_assoc]

/-- `isotypicπ S X` absorbs precomposition with `(isotypicProjector C S).app X`. -/
@[simp, grind =, reassoc]
theorem isotypicProjector_app_comp_isotypicπ (S : SimpleClasses C) (X : C) :
    (isotypicProjector C S).app X ≫ isotypicπ S X = isotypicπ S X := by
  rw [← isotypicπ_comp_isotypicι, Category.assoc, isotypicι_comp_isotypicπ, Category.comp_id]

/-- `isotypicι S X` is a split monomorphism with retraction `isotypicπ S X`. -/
instance instIsSplitMonoIsotypicι (S : SimpleClasses C) (X : C) : IsSplitMono (isotypicι S X) :=
  IsSplitMono.mk' ⟨isotypicπ S X, isotypicι_comp_isotypicπ S X⟩

/-- `isotypicπ S X` is a split epimorphism with section `isotypicι S X`. -/
instance instIsSplitEpiIsotypicπ (S : SimpleClasses C) (X : C) : IsSplitEpi (isotypicπ S X) :=
  IsSplitEpi.mk' ⟨isotypicι S X, isotypicι_comp_isotypicπ S X⟩

/-- The functorial `S`-isotypic endofunctor `C ⥤ C`, sending `X ↦ isotypicObj S X` and
`f ↦ isotypicι S X ≫ f ≫ isotypicπ S Y`. -/
def isotypicFunctor (S : SimpleClasses C) : C ⥤ C where
  obj X := isotypicObj S X
  map f := isotypicι S _ ≫ f ≫ isotypicπ S _
  map_id X := by rw [Category.id_comp, isotypicι_comp_isotypicπ]
  map_comp f g := by
    simp only [Category.assoc, isotypicπ_comp_isotypicι_assoc,
      ← (isotypicProjector C S).naturality_assoc g, isotypicProjector_app_comp_isotypicπ]

/-- Object action of `isotypicFunctor S` is `isotypicObj S`. -/
@[simp, grind =]
theorem isotypicFunctor_obj (S : SimpleClasses C) (X : C) :
    (isotypicFunctor S).obj X = isotypicObj S X := rfl

/-- Morphism action of `isotypicFunctor S` conjugates by `isotypicι` and `isotypicπ`. -/
@[simp, grind =]
theorem isotypicFunctor_map (S : SimpleClasses C) {X Y : C} (f : X ⟶ Y) :
    (isotypicFunctor S).map f = isotypicι S X ≫ f ≫ isotypicπ S Y := rfl

/-- Explicit object and morphism equations for `isotypicFunctor S`. -/
theorem isotypicFunctor_def (S : SimpleClasses C) :
    (∀ X : C, (isotypicFunctor S).obj X = isotypicObj S X) ∧
      ∀ {X Y : C} (f : X ⟶ Y),
        (isotypicFunctor S).map f = isotypicι S X ≫ f ≫ isotypicπ S Y :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `isotypicFunctor S` is an additive endofunctor. -/
instance instAdditiveIsotypicFunctor (S : SimpleClasses C) : (isotypicFunctor S).Additive where
  map_add {X Y f g} := by
    change isotypicι S X ≫ (f + g) ≫ isotypicπ S Y =
      isotypicι S X ≫ f ≫ isotypicπ S Y + isotypicι S X ≫ g ≫ isotypicπ S Y
    rw [Preadditive.add_comp, Preadditive.comp_add]

/-- `isotypicFunctor S` preserves finite limits. -/
instance instPreservesFiniteLimitsIsotypicFunctor (S : SimpleClasses C) :
    PreservesFiniteLimits (isotypicFunctor S) := inferInstance

/-- `isotypicFunctor S` preserves finite colimits. -/
instance instPreservesFiniteColimitsIsotypicFunctor (S : SimpleClasses C) :
    PreservesFiniteColimits (isotypicFunctor S) := inferInstance

/-- `isotypicFunctor S` is conflation-exact for the canonical abelian exact structure on `C`. -/
theorem isConflationExact_isotypicFunctor (S : SimpleClasses C) :
    (ExactStructure.abelian C).IsConflationExact (ExactStructure.abelian C)
      (isotypicFunctor S) :=
  isConflationExact_abelian_of_isFiniteSemisimpleCategory (isotypicFunctor S)

/-- Canonical natural monomorphism `isotypicFunctor S ⟶ 𝟭 C`. -/
def isotypicιNatTrans (S : SimpleClasses C) : isotypicFunctor S ⟶ 𝟭 C where
  app X := isotypicι S X
  naturality _ _ f := by
    change (isotypicι S _ ≫ f ≫ isotypicπ S _) ≫ isotypicι S _ = isotypicι S _ ≫ f
    rw [Category.assoc, Category.assoc, isotypicπ_comp_isotypicι,
      (isotypicProjector C S).naturality f, isotypicι_comp_isotypicProjector_app_assoc]

/-- Definitional unfolding of `isotypicιNatTrans S`. -/
theorem isotypicιNatTrans_def (S : SimpleClasses C) :
    (isotypicιNatTrans S).app = isotypicι S := rfl

/-- The component of `isotypicιNatTrans S` at `X` is `isotypicι S X`. -/
@[simp, grind =]
theorem isotypicιNatTrans_app (S : SimpleClasses C) (X : C) :
    (isotypicιNatTrans S).app X = isotypicι S X := rfl

/-- Canonical natural epimorphism `𝟭 C ⟶ isotypicFunctor S`. -/
def isotypicπNatTrans (S : SimpleClasses C) : 𝟭 C ⟶ isotypicFunctor S where
  app X := isotypicπ S X
  naturality _ _ f := by
    change f ≫ isotypicπ S _ = isotypicπ S _ ≫ (isotypicι S _ ≫ f ≫ isotypicπ S _)
    rw [isotypicπ_comp_isotypicι_assoc, ← (isotypicProjector C S).naturality_assoc f,
      isotypicProjector_app_comp_isotypicπ]

/-- Definitional unfolding of `isotypicπNatTrans S`. -/
theorem isotypicπNatTrans_def (S : SimpleClasses C) :
    (isotypicπNatTrans S).app = isotypicπ S := rfl

/-- The component of `isotypicπNatTrans S` at `X` is `isotypicπ S X`. -/
@[simp, grind =]
theorem isotypicπNatTrans_app (S : SimpleClasses C) (X : C) :
    (isotypicπNatTrans S).app X = isotypicπ S X := rfl

/-- Composing `isotypicιNatTrans S` with `isotypicπNatTrans S` is the identity on
`isotypicFunctor S`. -/
@[simp, grind =, reassoc]
theorem isotypicιNatTrans_comp_isotypicπNatTrans (S : SimpleClasses C) :
    isotypicιNatTrans S ≫ isotypicπNatTrans S = 𝟙 (isotypicFunctor S) := by ext X; simp

/-- Composing `isotypicπNatTrans S` with `isotypicιNatTrans S` recovers
`isotypicProjector C S`. -/
theorem isotypicπNatTrans_comp_isotypicιNatTrans (S : SimpleClasses C) :
    isotypicπNatTrans S ≫ isotypicιNatTrans S = (isotypicProjector C S).asHom := by ext X; simp

/-- The `S`-isotypic component `isotypicObj S X` isolates the `S`-multiplicity of `X` and kills all
other simple classes. -/
@[simp, grind =]
theorem simpleMultiplicities_isotypicObj (S : SimpleClasses C) (X : C) :
    simpleMultiplicities (isotypicObj S X) = Finsupp.single S (simpleMultiplicities X S) := by
  let _ : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  let K : C := Limits.kernel ((isotypicProjector C S).app X)
  let κ : K ⟶ X := Limits.kernel.ι ((isotypicProjector C S).app X)
  let ρ : X ⟶ K :=
    Limits.kernel.lift ((isotypicProjector C S).app X) (𝟙 X - (isotypicProjector C S).app X)
      (by rw [Preadditive.sub_comp, Category.id_comp, isotypicProjector_app_comp_self, sub_self])
  have hκρ : κ ≫ ρ = 𝟙 K :=
    (cancel_mono κ).mp (by simp [ρ, κ, Preadditive.comp_sub, Limits.kernel.condition])
  have hιρ : isotypicι S X ≫ ρ = 0 :=
    (cancel_mono κ).mp
      (by simp [ρ, κ, Preadditive.comp_sub, isotypicι_comp_isotypicProjector_app])
  have hκπ : κ ≫ isotypicπ S X = 0 :=
    (cancel_mono (isotypicι S X)).mp (by
      rw [Category.assoc, isotypicπ_comp_isotypicι, zero_comp]
      exact Limits.kernel.condition ((isotypicProjector C S).app X))
  let eX : X ≅ isotypicObj S X ⊞ K :=
    { hom := biprod.lift (isotypicπ S X) ρ
      inv := biprod.desc (isotypicι S X) κ
      hom_inv_id := by
        rw [biprod.lift_desc, isotypicπ_comp_isotypicι, Limits.kernel.lift_ι, add_sub_cancel]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hιρ, hκπ, hκρ] }
  have hmul : simpleMultiplicities X =
      simpleMultiplicities (isotypicObj S X) + simpleMultiplicities K := by
    rw [simpleMultiplicities_eq_of_iso eX, simpleMultiplicities_biprod]
  have hIsoU {U : SimpleClasses C} (hU : U ≠ S) :
      simpleMultiplicities (isotypicObj S X) U = 0 := by
    rw [← SimpleClasses.classOf_repr U]; by_contra hne
    obtain ⟨u, hu⟩ := (simpleMultiplicities_apply_classOf_ne_zero_iff _ U.repr).mp hne
    have h1 : u ≫ isotypicι S X = (u ≫ isotypicι S X) ≫ (isotypicProjector C S).app X := by
      rw [Category.assoc, isotypicι_comp_isotypicProjector_app]
    have h2 : (u ≫ isotypicι S X) ≫ (isotypicProjector C S).app X = 0 :=
      comp_isotypicProjector_app_of_ne (by rwa [SimpleClasses.classOf_repr]) (u ≫ isotypicι S X)
    exact hu ((cancel_mono (isotypicι S X)).mp (by rw [h1, h2, zero_comp]))
  have hKS : simpleMultiplicities K S = 0 := by
    rw [← SimpleClasses.classOf_repr S]; by_contra hne
    obtain ⟨v, hv⟩ := (simpleMultiplicities_apply_classOf_ne_zero_iff K S.repr).mp hne
    have h1 : v ≫ κ = (v ≫ κ) ≫ (isotypicProjector C S).app X :=
      (comp_isotypicProjector_app_of_eq (SimpleClasses.classOf_repr S) (v ≫ κ)).symm
    have h2 : (v ≫ κ) ≫ (isotypicProjector C S).app X = 0 := by
      rw [Category.assoc, Limits.kernel.condition, comp_zero]
    exact hv ((cancel_mono κ).mp (by rw [h1, h2, zero_comp]))
  ext U; by_cases hUS : U = S
  · subst hUS
    simpa only [add_apply, hKS, add_zero, Finsupp.single_eq_same] using
      (DFunLike.congr_fun hmul U).symm
  · rw [hIsoU hUS, Finsupp.single_eq_of_ne hUS]

/-- `isotypicObj S X` is isomorphic to the finite homogeneous biproduct of
`simpleMultiplicities X S` copies of `S.repr`. -/
theorem nonempty_isotypicObj_iso_biproduct (S : SimpleClasses C) (X : C) :
    Nonempty (isotypicObj S X ≅ ⨁ fun _ : Fin (simpleMultiplicities X S) ↦ S.repr) := by
  rw [nonempty_iso_iff_simpleMultiplicities_eq, simpleMultiplicities_isotypicObj,
    simpleMultiplicities_biproduct]
  simp [simpleMultiplicities_simple]

/-- Chosen isomorphism
`isotypicObj S X ≅ ⨁ fun _ : Fin (simpleMultiplicities X S) ↦ S.repr`. -/
def isotypicObjIsoBiproduct (S : SimpleClasses C) (X : C) :
    isotypicObj S X ≅ ⨁ fun _ : Fin (simpleMultiplicities X S) ↦ S.repr :=
  (nonempty_isotypicObj_iso_biproduct S X).some

/-- Explicit specification of `isotypicObjIsoBiproduct S X`. -/
theorem isotypicObjIsoBiproduct_def (S : SimpleClasses C) (X : C) :
    isotypicObjIsoBiproduct S X = (nonempty_isotypicObj_iso_biproduct S X).some := rfl

/-- The `S`-isotypic component `isotypicObj S X` is zero iff `simpleMultiplicities X S = 0`. -/
@[simp, grind =]
theorem isZero_isotypicObj_iff (S : SimpleClasses C) (X : C) :
    IsZero (isotypicObj S X) ↔ simpleMultiplicities X S = 0 := by
  rw [← simpleMultiplicities_eq_zero_iff, simpleMultiplicities_isotypicObj,
    Finsupp.single_eq_zero]

/-- The `S`-isotypic projector vanishes at `X` iff `simpleMultiplicities X S = 0`. -/
@[simp, grind =]
theorem isotypicProjector_app_eq_zero_iff (S : SimpleClasses C) (X : C) :
    (isotypicProjector C S).app X = 0 ↔ simpleMultiplicities X S = 0 := by
  rw [← isZero_isotypicObj_iff, ← isotypicπ_comp_isotypicι]
  refine ⟨fun h ↦ (IsZero.iff_id_eq_zero _).mpr ?_, fun h ↦ ?_⟩
  · apply (cancel_mono (isotypicι S X)).mp; apply (cancel_epi (isotypicπ S X)).mp; simp [h]
  · rw [h.eq_of_tgt (isotypicπ S X) 0, zero_comp]

/-- Every morphism between isotypic components of distinct simple classes vanishes. -/
theorem hom_isotypicObj_eq_zero_of_ne {S T : SimpleClasses C} (hST : S ≠ T) {X Y : C}
    (f : isotypicObj S X ⟶ isotypicObj T Y) : f = 0 := by
  apply (cancel_mono (isotypicι T Y)).mp; apply (cancel_epi (isotypicπ S X)).mp
  calc
    isotypicπ S X ≫ f ≫ isotypicι T Y
      = (isotypicProjector C S).app X ≫ (isotypicπ S X ≫ f ≫ isotypicι T Y) ≫
          (isotypicProjector C T).app Y := by
          simp only [Category.assoc, isotypicι_comp_isotypicProjector_app,
            isotypicProjector_app_comp_isotypicπ_assoc]
    _ = ((isotypicProjector C S).app X ≫ (isotypicProjector C T).app X) ≫
          (isotypicπ S X ≫ f ≫ isotypicι T Y) := by
          rw [(isotypicProjector C T).naturality (isotypicπ S X ≫ f ≫ isotypicι T Y),
            Category.assoc]
    _ = isotypicπ S X ≫ 0 ≫ isotypicι T Y := by
          rw [isotypicProjector_app_comp_app_of_ne hST, zero_comp]; simp

/-- Hom-orthogonality of distinct isotypic components as a `Subsingleton` statement. -/
theorem subsingleton_hom_isotypicObj_of_ne {S T : SimpleClasses C} (hST : S ≠ T) (X Y : C) :
    Subsingleton (isotypicObj S X ⟶ isotypicObj T Y) :=
  subsingleton_of_forall_eq 0 (hom_isotypicObj_eq_zero_of_ne hST)

/-- Orthogonality `isotypicι S X ≫ isotypicπ T X = 0` for `S ≠ T`. -/
@[reassoc]
theorem isotypicι_comp_isotypicπ_of_ne {S T : SimpleClasses C} (hST : S ≠ T) (X : C) :
    isotypicι S X ≫ isotypicπ T X = 0 :=
  hom_isotypicObj_eq_zero_of_ne hST (isotypicι S X ≫ isotypicπ T X)

/-- Canonical biproduct decomposition of `X` over any finite index type `ι` embedding into
`SimpleClasses C` whose range covers `(simpleMultiplicities X).support`. -/
def isotypicIndexedBiproductIso {ι : Type*} [Fintype ι] (X : C) (j : ι → SimpleClasses C)
    (hj : Function.Injective j)
    (hsupp : ∀ S ∈ (simpleMultiplicities X).support, ∃ i : ι, j i = S) :
    (⨁ fun i : ι ↦ isotypicObj (j i) X) ≅ X where
  hom := biproduct.desc fun i ↦ isotypicι (j i) X
  inv := biproduct.lift fun i ↦ isotypicπ (j i) X
  hom_inv_id := by
    classical
    refine biproduct.hom_ext' _ _ fun a ↦ biproduct.hom_ext _ _ fun b ↦ ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases hab : a = b
    · subst hab; rw [isotypicι_comp_isotypicπ, biproduct.ι_π_self]
    · rw [isotypicι_comp_isotypicπ_of_ne (hj.ne hab), biproduct.ι_π_ne _ hab]
  inv_hom_id := by
    classical
    rw [biproduct.lift_desc]; simp_rw [isotypicπ_comp_isotypicι]
    rw [← Finset.sum_image (f := fun S ↦ (isotypicProjector C S).app X)
      (fun a _ b _ hab ↦ hj hab)]
    have hsub : (simpleMultiplicities X).support ⊆ Finset.univ.image j := fun S hS ↦ by
      obtain ⟨i, rfl⟩ := hsupp S hS; exact Finset.mem_image_of_mem j (Finset.mem_univ i)
    rw [← Finset.sum_subset hsub fun S _ hS ↦
      (isotypicProjector_app_eq_zero_iff S X).mpr (Finsupp.notMem_support_iff.mp hS)]
    exact sum_support_isotypicProjector_app X

/-- Explicit forward and inverse formulas for `isotypicIndexedBiproductIso`. -/
theorem isotypicIndexedBiproductIso_def {ι : Type*} [Fintype ι] (X : C)
    (j : ι → SimpleClasses C) (hj : Function.Injective j)
    (hsupp : ∀ S ∈ (simpleMultiplicities X).support, ∃ i : ι, j i = S) :
    (isotypicIndexedBiproductIso X j hj hsupp).hom =
        biproduct.desc (fun i ↦ isotypicι (j i) X) ∧
      (isotypicIndexedBiproductIso X j hj hsupp).inv =
        biproduct.lift (fun i ↦ isotypicπ (j i) X) := ⟨rfl, rfl⟩

/-- The forward morphism of `isotypicIndexedBiproductIso` is the biproduct descent of
`isotypicι`. -/
@[simp, grind =]
theorem isotypicIndexedBiproductIso_hom {ι : Type*} [Fintype ι] (X : C)
    (j : ι → SimpleClasses C) (hj : Function.Injective j)
    (hsupp : ∀ S ∈ (simpleMultiplicities X).support, ∃ i : ι, j i = S) :
    (isotypicIndexedBiproductIso X j hj hsupp).hom =
      biproduct.desc fun i ↦ isotypicι (j i) X := rfl

/-- The inverse morphism of `isotypicIndexedBiproductIso` is the biproduct lift of
`isotypicπ`. -/
@[simp, grind =]
theorem isotypicIndexedBiproductIso_inv {ι : Type*} [Fintype ι] (X : C)
    (j : ι → SimpleClasses C) (hj : Function.Injective j)
    (hsupp : ∀ S ∈ (simpleMultiplicities X).support, ∃ i : ι, j i = S) :
    (isotypicIndexedBiproductIso X j hj hsupp).inv =
      biproduct.lift fun i ↦ isotypicπ (j i) X := rfl

/-- Canonical biproduct decomposition of `X` over its finite multiplicity support
`(simpleMultiplicities X).support`, requiring no finiteness assumption on `SimpleClasses C`. -/
def isotypicSupportBiproductIso (X : C) :
    (⨁ fun S : (simpleMultiplicities X).support ↦ isotypicObj S.val X) ≅ X :=
  isotypicIndexedBiproductIso X Subtype.val Subtype.val_injective
    fun S hS ↦ ⟨⟨S, hS⟩, rfl⟩

/-- Explicit specialization formula for `isotypicSupportBiproductIso`. -/
theorem isotypicSupportBiproductIso_def (X : C) :
    isotypicSupportBiproductIso X =
      isotypicIndexedBiproductIso X Subtype.val Subtype.val_injective
        (fun S hS ↦ ⟨⟨S, hS⟩, rfl⟩) := rfl

/-- The forward morphism of `isotypicSupportBiproductIso X` is the biproduct descent of
`isotypicι` over the support of `simpleMultiplicities X`. -/
@[simp, grind =]
theorem isotypicSupportBiproductIso_hom (X : C) :
    (isotypicSupportBiproductIso X).hom =
      biproduct.desc (f := fun S : (simpleMultiplicities X).support ↦ isotypicObj S.val X)
        fun S ↦ isotypicι S.val X := by
  rw [isotypicSupportBiproductIso_def]
  exact isotypicIndexedBiproductIso_hom X Subtype.val Subtype.val_injective _

/-- The inverse morphism of `isotypicSupportBiproductIso X` is the biproduct lift of
`isotypicπ` over the support of `simpleMultiplicities X`. -/
@[simp, grind =]
theorem isotypicSupportBiproductIso_inv (X : C) :
    (isotypicSupportBiproductIso X).inv =
      biproduct.lift (f := fun S : (simpleMultiplicities X).support ↦ isotypicObj S.val X)
        fun S ↦ isotypicπ S.val X := by
  rw [isotypicSupportBiproductIso_def]
  exact isotypicIndexedBiproductIso_inv X Subtype.val Subtype.val_injective _

/-- Canonical biproduct decomposition of `X` over `SimpleClasses C` when `SimpleClasses C` is
finite. -/
def isotypicBiproductIso [Fintype (SimpleClasses C)] (X : C) :
    (⨁ fun S : SimpleClasses C ↦ isotypicObj S X) ≅ X :=
  isotypicIndexedBiproductIso X id Function.injective_id fun S _ ↦ ⟨S, rfl⟩

/-- Explicit specialization formula for `isotypicBiproductIso`. -/
theorem isotypicBiproductIso_def [Fintype (SimpleClasses C)] (X : C) :
    isotypicBiproductIso X =
      isotypicIndexedBiproductIso X id Function.injective_id (fun S _ ↦ ⟨S, rfl⟩) := rfl

/-- The forward morphism of `isotypicBiproductIso X` is the biproduct descent of
`isotypicι` over `SimpleClasses C`. -/
@[simp, grind =]
theorem isotypicBiproductIso_hom [Fintype (SimpleClasses C)] (X : C) :
    (isotypicBiproductIso X).hom = biproduct.desc fun S ↦ isotypicι S X :=
  isotypicIndexedBiproductIso_hom X id Function.injective_id fun S _ ↦ ⟨S, rfl⟩

/-- The inverse morphism of `isotypicBiproductIso X` is the biproduct lift of
`isotypicπ` over `SimpleClasses C`. -/
@[simp, grind =]
theorem isotypicBiproductIso_inv [Fintype (SimpleClasses C)] (X : C) :
    (isotypicBiproductIso X).inv = biproduct.lift fun S ↦ isotypicπ S X :=
  isotypicIndexedBiproductIso_inv X id Function.injective_id fun S _ ↦ ⟨S, rfl⟩

end IsotypicComponents

/-! ### 3. Intrinsic structure of the categorical center -/

section CatCenterStructure

section CenterField

/-- The center of the division endomorphism ring `End S.repr` of each simple representative
`S.repr` in a preadditive category with kernels is a commutative field. -/
theorem isField_center_end_simpleRepr {C : Type u} [Category.{v} C] [Preadditive C]
    [HasKernels C] (S : SimpleClasses C) :
    IsField (Subring.center (End S.repr)) := Field.toIsField (Subring.center (End S.repr))

private theorem eqToIso_conj_simpleEndCenter {C : Type u} [Category.{v} C] [Preadditive C]
    (c : ∀ S : SimpleClasses C, Subring.center (End S.repr))
    {S₁ S₂ : SimpleClasses C} (h : S₁ = S₂) :
    (eqToIso (congrArg SimpleClasses.repr h)).hom ≫ (c S₂).val.asHom ≫
      (eqToIso (congrArg SimpleClasses.repr h)).inv = (c S₁).val.asHom := by subst h; simp

end CenterField

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

private theorem exists_end_of_simpleEndCenter
    (c : ∀ S : SimpleClasses C, Subring.center (End S.repr)) (X : C) :
    ∃ a : X ⟶ X, ∀ (T : C) [Simple T] (s : T ⟶ X),
      s ≫ a =
        ((SimpleClasses.classOfReprIso T).inv ≫ (c (SimpleClasses.classOf T)).val.asHom ≫
          (SimpleClasses.classOfReprIso T).hom) ≫ s := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨ι, hι, b, hb, hbb, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hb; let _ := hbb
  let diag (i : ι) : b i ⟶ b i :=
    (SimpleClasses.classOfReprIso (b i)).inv ≫
      (c (SimpleClasses.classOf (b i))).val.asHom ≫ (SimpleClasses.classOfReprIso (b i)).hom
  refine ⟨d.hom ≫ biproduct.map diag ≫ d.inv, fun T _ s ↦ ?_⟩
  have h : s ≫ d.hom ≫ biproduct.map diag =
      ((SimpleClasses.classOfReprIso T).inv ≫ (c (SimpleClasses.classOf T)).val.asHom ≫
        (SimpleClasses.classOfReprIso T).hom) ≫ s ≫ d.hom := by
    refine biproduct.hom_ext _ _ fun i ↦ ?_
    simp only [Category.assoc, biproduct.map_π]
    by_cases hs : s ≫ d.hom ≫ biproduct.π b i = 0
    · rw [reassoc_of% hs, zero_comp, hs, comp_zero, comp_zero, comp_zero]
    · have hEq : SimpleClasses.classOf T = SimpleClasses.classOf (b i) :=
        SimpleClasses.classOf_eq_iff_exists_ne_zero.2 ⟨_, hs⟩
      let u := eqToIso (congrArg SimpleClasses.repr hEq)
      let eT := SimpleClasses.classOfReprIso T
      let ei := SimpleClasses.classOfReprIso (b i)
      let s_i : T ⟶ b i := s ≫ d.hom ≫ biproduct.π b i
      let f : (SimpleClasses.classOf T).repr ⟶ (SimpleClasses.classOf T).repr :=
        eT.hom ≫ s_i ≫ ei.inv ≫ u.inv
      have hcomm : f ≫ (c (SimpleClasses.classOf T)).val.asHom =
          (c (SimpleClasses.classOf T)).val.asHom ≫ f :=
        (congrArg End.asHom
          ((Subring.mem_center_iff.mp (c (SimpleClasses.classOf T)).property) (End.of f))).symm
      calc
        s ≫ d.hom ≫ biproduct.π b i ≫ diag i
          = s_i ≫ ei.inv ≫ u.inv ≫
              (u.hom ≫ (c (SimpleClasses.classOf (b i))).val.asHom ≫ u.inv) ≫
              u.hom ≫ ei.hom := by simp only [s_i, diag, ei, Category.assoc, Iso.inv_hom_id_assoc]
        _ = eT.inv ≫ (f ≫ (c (SimpleClasses.classOf T)).val.asHom) ≫ u.hom ≫ ei.hom := by
              rw [eqToIso_conj_simpleEndCenter c hEq]
              simp only [f, eT, Category.assoc, Iso.inv_hom_id_assoc]
        _ = eT.inv ≫ ((c (SimpleClasses.classOf T)).val.asHom ≫ f) ≫ u.hom ≫ ei.hom := by
              rw [hcomm]
        _ = eT.inv ≫ (c (SimpleClasses.classOf T)).val.asHom ≫ eT.hom ≫
              s ≫ d.hom ≫ biproduct.π b i := by
              simp only [f, s_i, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
                Category.comp_id]
  rw [reassoc_of% h, d.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]

variable (C) in
/-- Evaluation at simple representatives `z ↦ fun S ↦ CatCenter.evalCenterRingHom S.repr z` is
bijective between `CatCenter C` and `∀ S : SimpleClasses C, Subring.center (End S.repr)`. -/
theorem bijective_pi_evalCenterRingHom :
    Function.Bijective
      (RingHom.pi fun S : SimpleClasses C ↦ CatCenter.evalCenterRingHom S.repr) := by
  refine ⟨fun z₁ z₂ h ↦ ?_, fun c ↦ ?_⟩
  · apply End.ext
    refine natTrans_ext_of_simple (F := 𝟭 C) (G := 𝟭 C) fun T _ ↦ ?_
    let e := SimpleClasses.classOfReprIso T
    have hrepr :
        z₁.app (SimpleClasses.classOf T).repr = z₂.app (SimpleClasses.classOf T).repr :=
      congrArg (fun x : Subring.center (End (SimpleClasses.classOf T).repr) ↦ x.val.asHom)
        (congrFun h (SimpleClasses.classOf T))
    change z₁.app T = z₂.app T
    calc
      z₁.app T = e.inv ≫ (e.hom ≫ z₁.app T) := by simp only [Iso.inv_hom_id_assoc]
      _ = e.inv ≫ z₂.app (SimpleClasses.classOf T).repr ≫ e.hom := by
            rw [z₁.naturality e.hom, hrepr]
      _ = z₂.app T := by rw [← z₂.naturality e.hom, Iso.inv_hom_id_assoc]
  · refine ⟨End.of
      { app := fun X ↦ (exists_end_of_simpleEndCenter c X).choose
        naturality := fun X Y f ↦ (𝟭 C).hom_ext_of_simple fun T _ s ↦ by
          dsimp only [Functor.id_map, Functor.id_obj]
          have hX := (exists_end_of_simpleEndCenter c X).choose_spec T s
          have hY := (exists_end_of_simpleEndCenter c Y).choose_spec T (s ≫ f)
          rw [← Category.assoc, hY, ← Category.assoc s, hX]; simp only [Category.assoc] }, ?_⟩
    ext S : 1; apply Subtype.ext; apply End.ext
    change (exists_end_of_simpleEndCenter c S.repr).choose = (c S).val.asHom
    have hspec := (exists_end_of_simpleEndCenter c S.repr).choose_spec S.repr (𝟙 S.repr)
    rw [Category.id_comp, Category.comp_id] at hspec; rw [hspec]
    have hcls : S = SimpleClasses.classOf S.repr := (SimpleClasses.classOf_repr S).symm
    let u := eqToIso (congrArg SimpleClasses.repr hcls)
    let eS := SimpleClasses.classOfReprIso S.repr
    let g : S.repr ⟶ S.repr := eS.inv ≫ u.inv
    have hcomm : g ≫ (c S).val.asHom = (c S).val.asHom ≫ g :=
      (congrArg End.asHom ((Subring.mem_center_iff.mp (c S).property) (End.of g))).symm
    calc
      eS.inv ≫ (c (SimpleClasses.classOf S.repr)).val.asHom ≫ eS.hom
        = g ≫ (u.hom ≫ (c (SimpleClasses.classOf S.repr)).val.asHom ≫ u.inv) ≫
            u.hom ≫ eS.hom := by
            simp only [g, Category.assoc, Iso.inv_hom_id_assoc]
      _ = (c S).val.asHom ≫ (g ≫ u.hom ≫ eS.hom) := by
            rw [eqToIso_conj_simpleEndCenter c hcls, ← Category.assoc g, hcomm]
            simp only [Category.assoc]
      _ = (c S).val.asHom := by simp [g, Category.assoc]

variable (C) in
/-- Canonical ring isomorphism identifying the categorical center `CatCenter C` of a finite
semisimple abelian category with the Cartesian product
`∀ S : SimpleClasses C, Subring.center (End S.repr)` of the center fields of the simple
endomorphism division rings. -/
def catCenterEquivProdSimpleEndCenter :
    CatCenter C ≃+* ∀ S : SimpleClasses C, Subring.center (End S.repr) :=
  RingEquiv.ofBijective
    (RingHom.pi fun S : SimpleClasses C ↦ CatCenter.evalCenterRingHom S.repr)
    (bijective_pi_evalCenterRingHom C)

/-- Explicit evaluation formula for `catCenterEquivProdSimpleEndCenter C`. -/
@[simp, grind =]
theorem catCenterEquivProdSimpleEndCenter_apply (z : CatCenter C) (S : SimpleClasses C) :
    catCenterEquivProdSimpleEndCenter C z S = CatCenter.evalCenterRingHom S.repr z := rfl

/-- The component at `S.repr` of `(catCenterEquivProdSimpleEndCenter C).symm c` is the morphism
underlying `c S`. -/
@[simp, grind =]
theorem catCenterEquivProdSimpleEndCenter_symm_app_repr
    (c : ∀ S : SimpleClasses C, Subring.center (End S.repr)) (S : SimpleClasses C) :
    ((catCenterEquivProdSimpleEndCenter C).symm c).app S.repr = (c S).val.asHom := by
  have h := congrFun ((catCenterEquivProdSimpleEndCenter C).apply_symm_apply c) S
  simpa only [catCenterEquivProdSimpleEndCenter_apply,
    CatCenter.evalCenterRingHom_apply_coe_asHom] using
    congrArg (fun x : Subring.center (End S.repr) ↦ x.val.asHom) h

end General

section DivisionRingScalars

variable (k : Type w) [DivisionRing k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [IsFiniteSemisimpleCategory C]

/-- Over any division ring `k`, the scalar center homomorphism
`simpleScalarsToCatCenter k C : (SimpleClasses C → k) →+* CatCenter C` is injective. -/
theorem simpleScalarsToCatCenter_injective :
    Function.Injective (simpleScalarsToCatCenter k C) := by
  intro c d hcd; ext S; by_contra hne
  have happ : (simpleScalarsToCatCenter k C (c - d)).app S.repr = 0 := by
    rw [map_sub, CatCenter.app_sub, hcd, sub_self]
  rw [simpleScalarsToCatCenter_app_of_simple, SimpleClasses.classOf_repr, Pi.sub_apply] at happ
  have hid : 𝟙 S.repr = 0 := by
    calc
      𝟙 S.repr = ((c S - d S)⁻¹ * (c S - d S)) • 𝟙 S.repr := by
          rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
      _ = (c S - d S)⁻¹ • ((c S - d S) • 𝟙 S.repr) := mul_smul _ _ _
      _ = 0 := by rw [happ, smul_zero]
  exact CategoryTheory.id_ne_zero S.repr hid

end DivisionRingScalars

section AlgClosedCenter

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- Over an algebraically closed field `k` with finite-dimensional simple endomorphism spaces,
`simpleScalarsToCatCenter k C` promotes to a canonical `k`-algebra isomorphism
`(SimpleClasses C → k) ≃ₐ[k] CatCenter C`. -/
def simpleScalarsCatCenterAlgEquiv : (SimpleClasses C → k) ≃ₐ[k] CatCenter C where
  toFun := simpleScalarsToCatCenter k C
  invFun z S := endAlgEquivOfSimple k S.repr (End.of (z.app S.repr))
  left_inv c := by
    ext S; rw [endAlgEquivOfSimple_apply_eq_iff]
    change (simpleScalarsToCatCenter k C c).app S.repr = c S • 𝟙 S.repr
    rw [simpleScalarsToCatCenter_app_of_simple, SimpleClasses.classOf_repr]
  right_inv z := by
    symm; rw [CatCenter.eq_simpleScalarsToCatCenter_iff]; intro X _
    let e := SimpleClasses.classOfReprIso X
    let cX : k := endAlgEquivOfSimple k (SimpleClasses.classOf X).repr
      (End.of (z.app (SimpleClasses.classOf X).repr))
    have hrepr :
        z.app (SimpleClasses.classOf X).repr = cX • 𝟙 (SimpleClasses.classOf X).repr :=
      (endAlgEquivOfSimple_smul_id (End.of (z.app (SimpleClasses.classOf X).repr))).symm
    calc
      z.app X = e.inv ≫ (e.hom ≫ z.app X) := by simp only [Iso.inv_hom_id_assoc]
      _ = e.inv ≫ (cX • 𝟙 (SimpleClasses.classOf X).repr) ≫ e.hom := by
            rw [z.naturality e.hom, hrepr]
      _ = cX • 𝟙 X := by
            rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  map_mul' := (simpleScalarsToCatCenter k C).map_mul
  map_add' := (simpleScalarsToCatCenter k C).map_add
  map_smul' r c := by
    have hcomm : simpleScalarsToCatCenter k C (algebraMap k (SimpleClasses C → k) r) =
        algebraMap k (CatCenter C) r := by
      symm; rw [CatCenter.eq_simpleScalarsToCatCenter_iff]; intro X _
      change ((algebraMap k (End (𝟭 C)) r).asHom).app X =
        (algebraMap k (SimpleClasses C → k) r) (SimpleClasses.classOf X) • 𝟙 X
      rw [End.algebraMap_asHom, NatTrans.app_smul, NatTrans.id_app, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm]

variable {k C}

/-- Explicit forward formula for `simpleScalarsCatCenterAlgEquiv k C`. -/
@[simp, grind =]
theorem simpleScalarsCatCenterAlgEquiv_apply (c : SimpleClasses C → k) :
    simpleScalarsCatCenterAlgEquiv k C c = simpleScalarsToCatCenter k C c := rfl

/-- Explicit inverse formula for `simpleScalarsCatCenterAlgEquiv k C`. -/
theorem simpleScalarsCatCenterAlgEquiv_symm_apply (z : CatCenter C) (S : SimpleClasses C) :
    (simpleScalarsCatCenterAlgEquiv k C).symm z S =
      endAlgEquivOfSimple k S.repr (End.of (z.app S.repr)) := rfl

/-- Scaling `𝟙 S.repr` by `(simpleScalarsCatCenterAlgEquiv k C).symm z S` recovers `z.app S.repr`.
-/
@[simp, grind =]
theorem simpleScalarsCatCenterAlgEquiv_symm_smul_id (z : CatCenter C) (S : SimpleClasses C) :
    ((simpleScalarsCatCenterAlgEquiv k C).symm z) S • 𝟙 S.repr = z.app S.repr :=
  endAlgEquivOfSimple_smul_id (End.of (z.app S.repr))

/-- Scalar characterization of `(simpleScalarsCatCenterAlgEquiv k C).symm z S`. -/
theorem simpleScalarsCatCenterAlgEquiv_symm_apply_eq_iff (z : CatCenter C) (S : SimpleClasses C)
    (c : k) :
    (simpleScalarsCatCenterAlgEquiv k C).symm z S = c ↔ z.app S.repr = c • 𝟙 S.repr :=
  endAlgEquivOfSimple_apply_eq_iff (End.of (z.app S.repr)) c

end AlgClosedCenter

end CatCenterStructure

end TauCeti
