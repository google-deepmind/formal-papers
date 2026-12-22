module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.CategoryTheory.Exact.Functor
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Additive Functors, Simple-Object Detection, and the Semisimple Whitehead Criterion

Because every short exact sequence in a finite semisimple abelian category splits and every object
decomposes into Hom-orthogonal simple summands, additive functors out of a finite semisimple
category enjoy strong automatic exactness and simple-object detection properties.

This module develops the functorial theory of finite semisimple abelian categories:

1. **Dual simple extensionality and automatic exactness**:
   * Morphisms `Z ⟶ F.obj X` into the image of an object under an additive functor `F : C ⥤ D` out
     of a finite semisimple abelian category are jointly detected by postcomposing with `F.map p`
     along all morphisms `p : X ⟶ S` into simple objects
     (`CategoryTheory.Functor.hom_ext_to_simple`,
     `CategoryTheory.Functor.hom_eq_iff_forall_simple_to`), dual to
     `CategoryTheory.Functor.hom_ext_of_simple`
     (`CategoryTheory.Functor.hom_eq_iff_forall_simple_from`).
   * Natural transformations `α, β : G ⟶ F` into an additive functor `F : C ⥤ D` out of a finite
     semisimple abelian category (with no additivity assumption on `G`) are determined by their
     components at simple objects (`TauCeti.natTrans_ext_to_simple`,
     `TauCeti.natTrans_eq_iff_forall_simple_to`), dual to `TauCeti.natTrans_ext_of_simple`
     (`TauCeti.natTrans_eq_iff_forall_simple_from`).
   * Every additive functor `F : C ⥤ D` into an abelian category preserves short exact sequences
     (`CategoryTheory.ShortComplex.ShortExact.map_of_isFiniteSemisimpleCategory`), is
     conflation-exact for the canonical abelian Quillen exact structures
     (`TauCeti.isConflationExact_abelian_of_isFiniteSemisimpleCategory`), and preserves finite
     limits, finite colimits, monomorphisms, and epimorphisms
     (`TauCeti.preservesFiniteLimits_of_isFiniteSemisimpleCategory`,
     `TauCeti.preservesFiniteColimits_of_isFiniteSemisimpleCategory`,
     `TauCeti.preservesMonomorphisms_of_isFiniteSemisimpleCategory`,
     `TauCeti.preservesEpimorphisms_of_isFiniteSemisimpleCategory`).

2. **Simple-object detection of faithfulness, conservativity, and natural isomorphisms**:
   * An additive functor `F : C ⥤ D` into a preadditive category is faithful if and only if
     `F.obj S` is nonzero for every simple object `S : C`, or equivalently `F.obj S.repr` is nonzero
     for every simple isomorphism class `S : SimpleClasses C`
     (`TauCeti.faithful_iff_forall_simple_not_isZero`,
     `TauCeti.faithful_iff_forall_simpleClasses_not_isZero`, `TauCeti.faithful_tfae`).
   * Every faithful additive functor into an abelian category reflects isomorphisms
     (`TauCeti.reflectsIsomorphisms_of_faithful`).
   * A natural transformation `α : F ⟶ G` between additive functors into a preadditive category is a
     natural isomorphism if and only if `α.app S` is an isomorphism for every simple object `S : C`,
     or equivalently for every simple representative `S.repr`
     (`TauCeti.isIso_natTrans_iff_forall_simple`,
     `TauCeti.isIso_natTrans_iff_forall_simpleClasses`, `TauCeti.isIso_natTrans_tfae`).

3. **Full faithfulness and the semisimple Whitehead equivalence theorem**:
   * An additive functor `F : C ⥤ D` into a preadditive category is full and faithful if and only if
     it acts bijectively on the endomorphism group of every simple representative and maps distinct
     simple representatives to Hom-orthogonal objects
     (`TauCeti.full_and_faithful_iff_simpleClasses`,
     `TauCeti.full_and_faithful_iff_simpleClasses_subsingleton`,
     `TauCeti.nonempty_fullyFaithful_iff_simpleClasses`).
   * An additive functor `F : C ⥤ D` between finite semisimple abelian categories is an equivalence
     of categories if and only if it preserves simplicity, is essentially surjective and injective
     up to isomorphism on simple objects, and is surjective on simple endomorphism rings
     (`TauCeti.isEquivalence_iff_simple`).
   * Over an algebraically closed field `k` with finite-dimensional simple endomorphism spaces in
     `D`, surjectivity on simple endomorphisms holds automatically by Schur's lemma
     (`TauCeti.isEquivalence_iff_simple_of_isAlgClosed`).
   * Over `ℝ`, the `ℝ`-linear additive scalar-extension functor
     `ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ` (`TauCeti.scalarExtendRealToComplex`,
     specialized from `FGModuleCat.baseChange`) sends simple objects to simple objects and induces a
     bijection between the singleton sets of simple isomorphism classes
     (`TauCeti.instUniqueSimpleClassesFGModuleCat`,
     `TauCeti.scalarExtendRealToComplexSimpleClassesEquiv`), yet fails to be surjective on
     `End (FGModuleCat.of ℝ ℝ)`, fails to be full, and is not an equivalence of categories
     (`TauCeti.not_surjective_scalarExtendRealToComplex_end`,
     `TauCeti.not_full_scalarExtendRealToComplex`,
     `TauCeti.not_isEquivalence_scalarExtendRealToComplex`).

## Main declarations

* `CategoryTheory.Functor.hom_ext_to_simple`,
  `CategoryTheory.Functor.hom_eq_iff_forall_simple_to`,
  `CategoryTheory.Functor.hom_eq_iff_forall_simple_from`: dual simple-object extensionality for
  morphisms into and out of `F.obj X`.
* `TauCeti.natTrans_ext_to_simple`, `TauCeti.natTrans_eq_iff_forall_simple_to`,
  `TauCeti.natTrans_eq_iff_forall_simple_from`: simple-object extensionality for natural
  transformations into and out of an additive functor.
* `CategoryTheory.ShortComplex.ShortExact.map_of_isFiniteSemisimpleCategory`,
  `TauCeti.isConflationExact_abelian_of_isFiniteSemisimpleCategory`,
  `TauCeti.preservesFiniteLimits_of_isFiniteSemisimpleCategory`,
  `TauCeti.preservesFiniteColimits_of_isFiniteSemisimpleCategory`,
  `TauCeti.preservesMonomorphisms_of_isFiniteSemisimpleCategory`,
  `TauCeti.preservesEpimorphisms_of_isFiniteSemisimpleCategory`: automatic exactness of additive
  functors out of a finite semisimple abelian category.
* `TauCeti.faithful_iff_forall_simple_not_isZero`,
  `TauCeti.faithful_iff_forall_simpleClasses_not_isZero`, `TauCeti.faithful_tfae`,
  `TauCeti.reflectsIsomorphisms_of_faithful`,
  `TauCeti.isIso_natTrans_iff_forall_simple`,
  `TauCeti.isIso_natTrans_iff_forall_simpleClasses`, `TauCeti.isIso_natTrans_tfae`: simple-object
  detection of faithfulness, conservativity, and natural isomorphisms.
* `TauCeti.full_and_faithful_iff_simpleClasses`,
  `TauCeti.full_and_faithful_iff_simpleClasses_subsingleton`,
  `TauCeti.nonempty_fullyFaithful_iff_simpleClasses`,
  `TauCeti.isEquivalence_iff_simple`,
  `TauCeti.isEquivalence_iff_simple_of_isAlgClosed`: full faithfulness criteria and the semisimple
  Whitehead equivalence theorem.
* `FGModuleCat.baseChange`, `FGModuleCat.baseChangeSelfIso`,
  `FGModuleCat.instSimpleSelf`, `FGModuleCat.nonempty_iso_self_of_simple`,
  `TauCeti.instUniqueSimpleClassesFGModuleCat`,
  `TauCeti.scalarExtendRealToComplex`,
  `TauCeti.scalarExtendRealToComplexSimpleClassesEquiv`,
  `TauCeti.scalarExtendRealToComplex_simple`,
  `TauCeti.scalarExtendRealToComplex_essSurj_simple`,
  `TauCeti.scalarExtendRealToComplex_nonempty_iso_of_simple`,
  `TauCeti.scalarExtendRealToComplex_simple_conditions`,
  `TauCeti.not_surjective_scalarExtendRealToComplex_end`,
  `TauCeti.not_full_scalarExtendRealToComplex`,
  `TauCeti.not_isEquivalence_scalarExtendRealToComplex`,
  `TauCeti.isEquivalence_baseChange_complex_self`: base change on `FGModuleCat` and the
  nonsplit sharpness witness `ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ`.

## References

* Sebastian Burciu, *On some Frobenius type divisibility results in a premodular category*,
  arXiv:2209.12530 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

universe v v' u u' w

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Dual simple extensionality and automatic exactness of additive functors -/

section Extensionality

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- In a finite semisimple category, the images under an additive functor `F` of the morphisms from
`X` into simple objects are jointly monomorphic: two morphisms into `F.obj X` agreeing after
postcomposition with every `F.map p`, for `p : X ⟶ S` with `S` simple, are equal. -/
theorem _root_.CategoryTheory.Functor.hom_ext_to_simple (F : C ⥤ D) [F.Additive]
    {X : C} {Z : D} {f g : Z ⟶ F.obj X}
    (h : ∀ (S : C) [Simple S] (p : X ⟶ S), f ≫ F.map p = g ≫ F.map p) : f = g := by
  obtain ⟨ι, hι, a, ha, hba, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  have hX : 𝟙 X = ∑ i, (e.hom ≫ biproduct.π a i) ≫ biproduct.ι a i ≫ e.inv :=
    calc 𝟙 X = e.hom ≫ (∑ i, biproduct.π a i ≫ biproduct.ι a i) ≫ e.inv := by
          rw [biproduct.total, Category.id_comp, e.hom_inv_id]
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [← Category.comp_id f, ← Category.comp_id g, ← F.map_id, hX, F.map_sum,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.map_comp, ← Category.assoc, ← Category.assoc, h]

/-- Two morphisms into `F.obj X` under an additive functor `F` out of a finite semisimple category
are equal if and only if they agree after postcomposition with `F.map p` for every morphism
`p : X ⟶ S` into a simple object `S`. -/
theorem _root_.CategoryTheory.Functor.hom_eq_iff_forall_simple_to (F : C ⥤ D) [F.Additive]
    {X : C} {Z : D} {f g : Z ⟶ F.obj X} :
    f = g ↔ ∀ (S : C) [Simple S] (p : X ⟶ S), f ≫ F.map p = g ≫ F.map p :=
  ⟨fun h _ _ _ ↦ by rw [h], F.hom_ext_to_simple⟩

/-- Two morphisms out of `F.obj X` under an additive functor `F` out of a finite semisimple category
are equal if and only if they agree after precomposition with `F.map s` for every morphism
`s : S ⟶ X` from a simple object `S`. -/
theorem _root_.CategoryTheory.Functor.hom_eq_iff_forall_simple_from (F : C ⥤ D) [F.Additive]
    {X : C} {Z : D} {f g : F.obj X ⟶ Z} :
    f = g ↔ ∀ (S : C) [Simple S] (s : S ⟶ X), F.map s ≫ f = F.map s ≫ g :=
  ⟨fun h _ _ _ ↦ by rw [h], F.hom_ext_of_simple⟩

/-- In a finite semisimple category, a natural transformation into an additive functor `F` is
determined by its components at the simple objects (without requiring the source functor `G` to be
additive). -/
theorem natTrans_ext_to_simple {G F : C ⥤ D} [F.Additive] {α β : G ⟶ F}
    (h : ∀ (S : C) [Simple S], α.app S = β.app S) : α = β := by
  ext X
  refine F.hom_ext_to_simple fun S _ p ↦ ?_
  rw [← α.naturality, ← β.naturality, h]

/-- Two natural transformations into an additive functor `F` out of a finite semisimple category are
equal if and only if their components at every simple object are equal. -/
theorem natTrans_eq_iff_forall_simple_to {G F : C ⥤ D} [F.Additive] {α β : G ⟶ F} :
    α = β ↔ ∀ (S : C) [Simple S], α.app S = β.app S :=
  ⟨fun h _ _ ↦ by rw [h], natTrans_ext_to_simple⟩

/-- Two natural transformations out of an additive functor `F` out of a finite semisimple category
are equal if and only if their components at every simple object are equal. -/
theorem natTrans_eq_iff_forall_simple_from {F G : C ⥤ D} [F.Additive] {α β : F ⟶ G} :
    α = β ↔ ∀ (S : C) [Simple S], α.app S = β.app S :=
  ⟨fun h _ _ ↦ by rw [h], natTrans_ext_of_simple⟩

end Extensionality

section Exactness

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
variable {D : Type u'} [Category.{v'} D]

/-- Every additive functor from a finite semisimple abelian category into an abelian category
preserves short exact sequences. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.map_of_isFiniteSemisimpleCategory
    [Abelian D] {S : ShortComplex C} (hS : S.ShortExact) (F : C ⥤ D) [F.Additive] :
    (S.map F).ShortExact :=
  (hS.splittingOfInjective.map F).shortExact

/-- Every additive functor from a finite semisimple abelian category into an abelian category is
conflation-exact for the canonical abelian Quillen exact structures. -/
theorem isConflationExact_abelian_of_isFiniteSemisimpleCategory [Abelian D]
    (F : C ⥤ D) [F.Additive] :
    (ExactStructure.abelian C).IsConflationExact (ExactStructure.abelian D) F where
  map_conflation {S} hS :=
    (ExactStructure.abelian_conflation (S.map F)).mpr
      (((ExactStructure.abelian_conflation S).mp hS).map_of_isFiniteSemisimpleCategory F)

/-- Every additive functor out of a finite semisimple abelian category into an abelian category
preserves finite limits. -/
instance preservesFiniteLimits_of_isFiniteSemisimpleCategory [Abelian D]
    (F : C ⥤ D) [F.Additive] : PreservesFiniteLimits F :=
  ((ExactStructure.isConflationExact_abelian_iff F).mp
    (isConflationExact_abelian_of_isFiniteSemisimpleCategory F)).1

/-- Every additive functor out of a finite semisimple abelian category into an abelian category
preserves finite colimits. -/
instance preservesFiniteColimits_of_isFiniteSemisimpleCategory [Abelian D]
    (F : C ⥤ D) [F.Additive] : PreservesFiniteColimits F :=
  ((ExactStructure.isConflationExact_abelian_iff F).mp
    (isConflationExact_abelian_of_isFiniteSemisimpleCategory F)).2

/-- Every functor out of a finite semisimple abelian category preserves monomorphisms (since every
monomorphism in a finite semisimple category splits). -/
instance preservesMonomorphisms_of_isFiniteSemisimpleCategory
    (F : C ⥤ D) : F.PreservesMonomorphisms where
  preserves f _ := by
    have := isSplitMono_of_mono f
    infer_instance

/-- Every additive functor out of a finite semisimple abelian category into an abelian category
preserves epimorphisms. -/
instance preservesEpimorphisms_of_isFiniteSemisimpleCategory [Abelian D]
    (F : C ⥤ D) [F.Additive] : F.PreservesEpimorphisms :=
  inferInstance

end Exactness

/-! ### 2. Simple-object detection of faithfulness, conservativity, and natural isomorphisms -/

section FaithfulnessAndNatIso

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
variable {D : Type u'} [Category.{v'} D]

/-- An additive functor `F` out of a finite semisimple abelian category into a preadditive category
is faithful if and only if `F.obj S` is nonzero for every simple object `S`. -/
theorem faithful_iff_forall_simple_not_isZero [Preadditive D] (F : C ⥤ D) [F.Additive] :
    F.Faithful ↔ ∀ (S : C) [Simple S], ¬ IsZero (F.obj S) := by
  refine ⟨fun h S _ hZero ↦ Simple.not_isZero S (F.isZero_of_isZero_obj hZero), fun h ↦ ⟨?_⟩⟩
  intro X Y f g hfg
  rw [← sub_eq_zero]
  by_contra hne
  have hzero : ∃ (S : C) (_ : Simple S) (s : S ⟶ X), s ≫ (f - g) ≠ 0 := by
    by_contra! hall
    exact hne ((𝟭 C).hom_ext_of_simple fun S hS s ↦ by simpa using hall S hS s)
  obtain ⟨S, _, s, hs⟩ := hzero
  have := isSplitMono_of_nonzero_from_simple hs
  have hid : (s ≫ (f - g)) ≫ retraction (s ≫ (f - g)) = 𝟙 S := IsSplitMono.id _
  have hF : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
  have hidF : 𝟙 (F.obj S) = 0 := by
    rw [← F.map_id, ← hid, F.map_comp, F.map_comp, hF, comp_zero, zero_comp]
  exact h S ((IsZero.iff_id_eq_zero _).mpr hidF)

/-- An additive functor `F` out of a finite semisimple abelian category into a preadditive category
is faithful if and only if `F.obj S.repr` is nonzero for every simple isomorphism class
`S : SimpleClasses C`. -/
theorem faithful_iff_forall_simpleClasses_not_isZero [Preadditive D] (F : C ⥤ D) [F.Additive] :
    F.Faithful ↔ ∀ S : SimpleClasses C, ¬ IsZero (F.obj S.repr) := by
  rw [faithful_iff_forall_simple_not_isZero]
  refine ⟨fun h S ↦ h S.repr, fun h S _ hZero ↦ h (SimpleClasses.classOf S) ?_⟩
  exact hZero.of_iso (F.mapIso (SimpleClasses.classOfReprIso S))

/-- For an additive functor `F : C ⥤ D` out of a finite semisimple abelian category into a
preadditive category, the following are equivalent:
1. `F` is faithful;
2. `F.obj S` is not a zero object for every simple object `S : C`;
3. `F.obj S.repr` is not a zero object for every simple class `S : SimpleClasses C`. -/
theorem faithful_tfae [Preadditive D] (F : C ⥤ D) [F.Additive] :
    List.TFAE [F.Faithful, ∀ (S : C) [Simple S], ¬ IsZero (F.obj S),
      ∀ S : SimpleClasses C, ¬ IsZero (F.obj S.repr)] := by
  tfae_have 1 ↔ 2 := faithful_iff_forall_simple_not_isZero F
  tfae_have 1 ↔ 3 := faithful_iff_forall_simpleClasses_not_isZero F
  tfae_finish

/-- Every faithful additive functor out of a finite semisimple abelian category into an abelian
category reflects isomorphisms (is conservative). -/
instance reflectsIsomorphisms_of_faithful [Abelian D] (F : C ⥤ D) [F.Additive] [F.Faithful] :
    F.ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    have hker : IsZero (F.obj (kernel f)) :=
      (isZero_kernel_of_mono (F.map f)).of_iso (PreservesKernel.iso F f)
    have hcoker : IsZero (F.obj (cokernel f)) :=
      (isZero_cokernel_of_epi (F.map f)).of_iso (PreservesCokernel.iso F f)
    have : Mono f := Preadditive.mono_of_isZero_kernel f (F.isZero_of_isZero_obj hker)
    have : Epi f := Preadditive.epi_of_isZero_cokernel f (F.isZero_of_isZero_obj hcoker)
    exact isIso_of_mono_of_epi f

/-- A natural transformation `α : F ⟶ G` between additive functors out of a finite semisimple
abelian category into a preadditive category is a natural isomorphism if and only if `α.app S` is
an isomorphism for every simple object `S`. -/
theorem isIso_natTrans_iff_forall_simple [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) :
    IsIso α ↔ ∀ (S : C) [Simple S], IsIso (α.app S) := by
  refine ⟨fun _ S _ ↦ inferInstance, fun h ↦ ?_⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨ι, hι, a, ha, hba, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι
  let _ := ha
  let _ := hba
  have : ∀ i, IsIso (α.app (a i)) := fun i ↦ h (a i)
  have : PreservesBiproduct a F := preservesBiproduct_of_preservesProduct F
  have : PreservesBiproduct a G := preservesBiproduct_of_preservesProduct G
  let d : F.obj (⨁ a) ⟶ G.obj (⨁ a) :=
    (F.mapBiproduct a).hom ≫ (biproduct.mapIso fun i ↦ asIso (α.app (a i))).hom ≫
      (G.mapBiproduct a).inv
  have hdiag : α.app (⨁ a) = d := by
    apply (cancel_mono (G.mapBiproduct a).hom).mp
    simp only [d, Category.assoc, Iso.inv_hom_id, Category.comp_id, biproduct.mapIso_hom]
    refine biproduct.hom_ext _ _ fun i ↦ ?_
    dsimp only [Function.comp_def]
    simp only [Functor.mapBiproduct_hom, Category.assoc, biproduct.lift_π, biproduct.map_π,
      biproduct.lift_π_assoc, asIso_hom, α.naturality]
  have : IsIso (α.app (⨁ a)) := by
    rw [hdiag]
    infer_instance
  have hX : α.app X = F.map e.hom ≫ α.app (⨁ a) ≫ G.map e.inv := by
    rw [α.naturality_assoc, ← G.map_comp, e.hom_inv_id, G.map_id, Category.comp_id]
  rw [hX]
  infer_instance

/-- A natural transformation `α : F ⟶ G` between additive functors out of a finite semisimple
abelian category into a preadditive category is a natural isomorphism if and only if
`α.app S.repr` is an isomorphism for every simple isomorphism class `S : SimpleClasses C`. -/
theorem isIso_natTrans_iff_forall_simpleClasses [Preadditive D] {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) :
    IsIso α ↔ ∀ S : SimpleClasses C, IsIso (α.app S.repr) := by
  rw [isIso_natTrans_iff_forall_simple]
  refine ⟨fun h S ↦ h S.repr, fun h S _ ↦ ?_⟩
  have := h (SimpleClasses.classOf S)
  let e := SimpleClasses.classOfReprIso S
  have he : α.app S = F.map e.inv ≫ α.app (SimpleClasses.classOf S).repr ≫ G.map e.hom := by
    rw [α.naturality_assoc, ← G.map_comp, e.inv_hom_id, G.map_id, Category.comp_id]
  rw [he]
  infer_instance

/-- For a natural transformation `α : F ⟶ G` between additive functors out of a finite semisimple
abelian category into a preadditive category, the following are equivalent:
1. `α` is a natural isomorphism;
2. `α.app S` is an isomorphism for every simple object `S : C`;
3. `α.app S.repr` is an isomorphism for every simple class `S : SimpleClasses C`. -/
theorem isIso_natTrans_tfae [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) :
    List.TFAE [IsIso α, ∀ (S : C) [Simple S], IsIso (α.app S),
      ∀ S : SimpleClasses C, IsIso (α.app S.repr)] := by
  tfae_have 1 ↔ 2 := isIso_natTrans_iff_forall_simple α
  tfae_have 1 ↔ 3 := isIso_natTrans_iff_forall_simpleClasses α
  tfae_finish

end FaithfulnessAndNatIso

/-! ### 3. Full faithfulness and the semisimple Whitehead equivalence theorem -/

section Whitehead

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
variable {D : Type u'} [Category.{v'} D]

private theorem map_surjective_of_simpleClasses [Preadditive D] (F : C ⥤ D) [F.Additive]
    (hbij : ∀ S : SimpleClasses C,
      Function.Bijective (F.map : (S.repr ⟶ S.repr) → (F.obj S.repr ⟶ F.obj S.repr)))
    (horth : ∀ S T : SimpleClasses C, S ≠ T → ∀ g : F.obj S.repr ⟶ F.obj T.repr, g = 0)
    (X Y : C) :
    Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  have hsimple (A B : C) [Simple A] [Simple B] :
      Function.Surjective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
    intro g
    let eA := SimpleClasses.classOfReprIso A
    let eB := SimpleClasses.classOfReprIso B
    let g' : F.obj (SimpleClasses.classOf A).repr ⟶ F.obj (SimpleClasses.classOf B).repr :=
      F.map eA.hom ≫ g ≫ F.map eB.inv
    have hg_recover : F.map eA.inv ≫ g' ≫ F.map eB.hom = g := by
      calc F.map eA.inv ≫ (F.map eA.hom ≫ g ≫ F.map eB.inv) ≫ F.map eB.hom
          = (F.map eA.inv ≫ F.map eA.hom) ≫ g ≫ (F.map eB.inv ≫ F.map eB.hom) := by
            simp only [Category.assoc]
        _ = g := by
            rw [← F.map_comp, ← F.map_comp, eA.inv_hom_id, eB.inv_hom_id, F.map_id, F.map_id,
              Category.id_comp, Category.comp_id]
    by_cases hAB : SimpleClasses.classOf A = SimpleClasses.classOf B
    · let u : (SimpleClasses.classOf A).repr ≅ (SimpleClasses.classOf B).repr :=
        eqToIso (congrArg SimpleClasses.repr hAB)
      obtain ⟨f', hf'⟩ := (hbij (SimpleClasses.classOf A)).2 (g' ≫ F.map u.inv)
      refine ⟨eA.inv ≫ f' ≫ u.hom ≫ eB.hom, ?_⟩
      have hf'' : F.map f' ≫ F.map u.hom = g' := by
        rw [hf', Category.assoc, ← F.map_comp, u.inv_hom_id, F.map_id, Category.comp_id]
      calc F.map (eA.inv ≫ f' ≫ u.hom ≫ eB.hom)
          = F.map eA.inv ≫ (F.map f' ≫ F.map u.hom) ≫ F.map eB.hom := by
            simp only [F.map_comp, Category.assoc]
        _ = g := by rw [hf'', hg_recover]
    · rw [← hg_recover, horth _ _ hAB g', zero_comp, comp_zero]
      exact ⟨0, by simp⟩
  intro g
  obtain ⟨ι, hι, a, ha, hba, ⟨dX⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  obtain ⟨κ, hκ, b, hb, hbb, ⟨dY⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
  let _ := hι
  let _ := hκ
  let _ := ha
  let _ := hb
  let _ := hba
  let _ := hbb
  let entry (i : ι) (j : κ) : F.obj (a i) ⟶ F.obj (b j) :=
    F.map (biproduct.ι a i ≫ dX.inv) ≫ g ≫ F.map (dY.hom ≫ biproduct.π b j)
  choose f hf using fun i j ↦ hsimple (a i) (b j) (entry i j)
  refine ⟨∑ i, ∑ j, (dX.hom ≫ biproduct.π a i) ≫ f i j ≫ (biproduct.ι b j ≫ dY.inv), ?_⟩
  have hIdX : 𝟙 X = ∑ i, (dX.hom ≫ biproduct.π a i) ≫ biproduct.ι a i ≫ dX.inv :=
    calc 𝟙 X = dX.hom ≫ (∑ i, biproduct.π a i ≫ biproduct.ι a i) ≫ dX.inv := by
          rw [biproduct.total, Category.id_comp, dX.hom_inv_id]
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have hIdY : 𝟙 Y = ∑ j, (dY.hom ≫ biproduct.π b j) ≫ biproduct.ι b j ≫ dY.inv :=
    calc 𝟙 Y = dY.hom ≫ (∑ j, biproduct.π b j ≫ biproduct.ι b j) ≫ dY.inv := by
          rw [biproduct.total, Category.id_comp, dY.hom_inv_id]
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  calc F.map (∑ i, ∑ j, (dX.hom ≫ biproduct.π a i) ≫ f i j ≫ (biproduct.ι b j ≫ dY.inv))
      = ∑ i, ∑ j, F.map (dX.hom ≫ biproduct.π a i) ≫ F.map (f i j) ≫
          F.map (biproduct.ι b j ≫ dY.inv) := by
        simp only [F.map_sum, F.map_comp, Category.assoc]
    _ = ∑ i, ∑ j, F.map (dX.hom ≫ biproduct.π a i) ≫
          (F.map (biproduct.ι a i ≫ dX.inv) ≫ g ≫ F.map (dY.hom ≫ biproduct.π b j)) ≫
          F.map (biproduct.ι b j ≫ dY.inv) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hf i j]
    _ = (∑ i, F.map ((dX.hom ≫ biproduct.π a i) ≫ biproduct.ι a i ≫ dX.inv)) ≫ g ≫
          (∑ j, F.map ((dY.hom ≫ biproduct.π b j) ≫ biproduct.ι b j ≫ dY.inv)) := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F.map_comp, Category.assoc]
    _ = F.map (𝟙 X) ≫ g ≫ F.map (𝟙 Y) := by
        rw [← F.map_sum, ← F.map_sum, ← hIdX, ← hIdY]
    _ = g := by simp

/-- An additive functor `F : C ⥤ D` out of a finite semisimple abelian category into a preadditive
category is full and faithful if and only if `F` acts bijectively on the endomorphism group of
every simple representative and distinct simple representatives have Hom-orthogonal images in
`D`. -/
theorem full_and_faithful_iff_simpleClasses [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (F.Full ∧ F.Faithful) ↔
      (∀ S : SimpleClasses C,
        Function.Bijective (F.map : (S.repr ⟶ S.repr) → (F.obj S.repr ⟶ F.obj S.repr))) ∧
      (∀ S T : SimpleClasses C, S ≠ T → ∀ g : F.obj S.repr ⟶ F.obj T.repr, g = 0) := by
  refine ⟨fun ⟨hFull, hFaith⟩ ↦ ⟨fun S ↦ ⟨hFaith.map_injective, hFull.map_surjective⟩,
    fun S T hST g ↦ ?_⟩, fun ⟨hbij, horth⟩ ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := hFull.map_surjective g
    have := SimpleClasses.homOrthogonal_repr hST
    rw [Subsingleton.elim f 0, F.map_zero]
  · have hFaith : F.Faithful := by
      rw [faithful_iff_forall_simpleClasses_not_isZero]
      intro S hZero
      have hid : F.map (𝟙 S.repr) = F.map (0 : S.repr ⟶ S.repr) :=
        hZero.eq_of_src _ _
      exact CategoryTheory.id_ne_zero S.repr ((hbij S).1 hid)
    exact ⟨⟨fun {X Y} g ↦ map_surjective_of_simpleClasses F hbij horth X Y g⟩, hFaith⟩

/-- Subsingleton Hom-orthogonality variant of `full_and_faithful_iff_simpleClasses`. -/
theorem full_and_faithful_iff_simpleClasses_subsingleton [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (F.Full ∧ F.Faithful) ↔
      (∀ S : SimpleClasses C,
        Function.Bijective (F.map : (S.repr ⟶ S.repr) → (F.obj S.repr ⟶ F.obj S.repr))) ∧
      (∀ S T : SimpleClasses C, S ≠ T → Subsingleton (F.obj S.repr ⟶ F.obj T.repr)) := by
  rw [full_and_faithful_iff_simpleClasses]
  refine and_congr_right' (forall₂_congr fun S T ↦ imp_congr_right fun _ ↦ ?_)
  exact ⟨fun h ↦ subsingleton_of_forall_eq 0 h, fun _ g ↦ Subsingleton.elim g 0⟩

/-- `Nonempty F.FullyFaithful` characterization of full faithfulness on `SimpleClasses C`. -/
theorem nonempty_fullyFaithful_iff_simpleClasses [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Nonempty F.FullyFaithful ↔
      (∀ S : SimpleClasses C,
        Function.Bijective (F.map : (S.repr ⟶ S.repr) → (F.obj S.repr ⟶ F.obj S.repr))) ∧
      (∀ S T : SimpleClasses C, S ≠ T → ∀ g : F.obj S.repr ⟶ F.obj T.repr, g = 0) := by
  rw [← full_and_faithful_iff_simpleClasses]
  exact ⟨fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩, fun ⟨_, _⟩ ↦ ⟨Functor.FullyFaithful.ofFullyFaithful F⟩⟩

/-- **Semisimple Whitehead Equivalence Theorem.** An additive functor `F : C ⥤ D` between finite
semisimple abelian categories is an equivalence of categories if and only if:
1. `F.obj S` is simple in `D` for every simple object `S : C`;
2. every simple object `T : D` is isomorphic to `F.obj S` for some simple object `S : C`;
3. for any simple objects `S₁, S₂ : C`, `F.obj S₁ ≅ F.obj S₂` implies `S₁ ≅ S₂`;
4. for every simple object `S : C`, `F.map : (S ⟶ S) → (F.obj S ⟶ F.obj S)` is surjective. -/
theorem isEquivalence_iff_simple [Abelian D] [IsFiniteSemisimpleCategory D]
    (F : C ⥤ D) [F.Additive] :
    F.IsEquivalence ↔
      (∀ (S : C) [Simple S], Simple (F.obj S)) ∧
      (∀ (T : D) [Simple T], ∃ S : C, Simple S ∧ Nonempty (F.obj S ≅ T)) ∧
      (∀ (S₁ S₂ : C) [Simple S₁] [Simple S₂],
        Nonempty (F.obj S₁ ≅ F.obj S₂) → Nonempty (S₁ ≅ S₂)) ∧
      (∀ (S : C) [Simple S], Function.Surjective (F.map : (S ⟶ S) → (F.obj S ⟶ F.obj S))) := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hSimp, hSurjObj, hInjObj, hEndSurj⟩ ↦ ?_⟩
  · refine ⟨fun S _ ↦ CategoryTheory.simple_obj F S, fun T _ ↦ ?_, fun S₁ S₂ _ _ ⟨e⟩ ↦ ?_,
      fun S _ ↦ F.map_surjective⟩
    · refine ⟨F.asEquivalence.inverse.obj T, CategoryTheory.simple_obj F.asEquivalence.inverse T,
        ⟨F.asEquivalence.counitIso.app T⟩⟩
    · exact ⟨F.preimageIso e⟩
  · have hFaith : F.Faithful := by
      rw [faithful_iff_forall_simple_not_isZero]
      intro S _
      have := hSimp S
      exact Simple.not_isZero (F.obj S)
    have hbij : ∀ S : SimpleClasses C,
        Function.Bijective (F.map : (S.repr ⟶ S.repr) → (F.obj S.repr ⟶ F.obj S.repr)) :=
      fun S ↦ ⟨hFaith.map_injective, hEndSurj S.repr⟩
    have horth : ∀ S T : SimpleClasses C, S ≠ T → ∀ g : F.obj S.repr ⟶ F.obj T.repr, g = 0 := by
      intro S T hST g
      by_contra hg
      have := hSimp S.repr
      have := hSimp T.repr
      have := isIso_of_hom_simple hg
      exact hST ((SimpleClasses.eq_iff_nonempty_iso S T).mpr (hInjObj S.repr T.repr ⟨asIso g⟩))
    obtain ⟨hFull, _⟩ := (full_and_faithful_iff_simpleClasses F).mpr ⟨hbij, horth⟩
    have hEssSurj : F.EssSurj := ⟨fun Y ↦ by
      let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
      let _ : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
      obtain ⟨κ, hκ, b, hb, hbb, ⟨eY⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
      let _ := hκ
      let _ := hb
      let _ := hbb
      choose s hse using fun j ↦ hSurjObj (b j)
      have hs : ∀ j, Simple (s j) := fun j ↦ (hse j).1
      have he : ∀ j, Nonempty (F.obj (s j) ≅ b j) := fun j ↦ (hse j).2
      let _ := hs
      let isoJ (j : κ) : F.obj (s j) ≅ b j := (he j).some
      have : PreservesBiproduct s F := preservesBiproduct_of_preservesProduct F
      exact ⟨⨁ s, ⟨F.mapBiproduct s ≪≫ biproduct.mapIso isoJ ≪≫ eY.symm⟩⟩⟩
    exact ⟨hFaith, hFull, hEssSurj⟩

/-- **Algebraically closed split Whitehead criterion.** Over an algebraically closed field `k`, an
additive `k`-linear functor `F : C ⥤ D` between `k`-linear finite semisimple abelian categories in
which every simple object of `D` has finite-dimensional endomorphism space is an equivalence of
categories if and only if `F` preserves simplicity and induces a bijection on isomorphism classes of
simple objects (surjectivity on simple endomorphisms holds automatically by Schur's lemma). -/
theorem isEquivalence_iff_simple_of_isAlgClosed (k : Type w) [Field k] [IsAlgClosed k]
    [Linear k C] [Abelian D] [IsFiniteSemisimpleCategory D] [Linear k D]
    [∀ (T : D) [Simple T], FiniteDimensional k (T ⟶ T)]
    (F : C ⥤ D) [F.Additive] [F.Linear k] :
    F.IsEquivalence ↔
      (∀ (S : C) [Simple S], Simple (F.obj S)) ∧
      (∀ (T : D) [Simple T], ∃ S : C, Simple S ∧ Nonempty (F.obj S ≅ T)) ∧
      (∀ (S₁ S₂ : C) [Simple S₁] [Simple S₂],
        Nonempty (F.obj S₁ ≅ F.obj S₂) → Nonempty (S₁ ≅ S₂)) := by
  rw [isEquivalence_iff_simple]
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, fun S _ v ↦ ?_⟩⟩
  have := h1 S
  obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k v
  exact ⟨c • 𝟙 S, by rw [Functor.map_smul, F.map_id]⟩

end Whitehead

end TauCeti

/-! ### 4. Base change on `FGModuleCat` and sharpness over `ℝ` -/

namespace FGModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti

section BaseChange

/-- Base change (scalar extension) `A ⊗[R] -` as a functor `FGModuleCat.{v} R ⥤ FGModuleCat.{v} A`
for an algebra `A` over a commutative ring `R` in the same universe `v`. -/
def baseChange (R A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    FGModuleCat.{v} R ⥤ FGModuleCat.{v} A where
  obj M := FGModuleCat.of A (TensorProduct R A M)
  map f := FGModuleCat.ofHom (f.hom.hom.baseChange A)
  map_id M := by
    apply FGModuleCat.hom_ext
    exact LinearMap.baseChange_id
  map_comp f g := by
    apply FGModuleCat.hom_ext
    exact LinearMap.baseChange_comp _ _

/-- Definitional unfolding of `FGModuleCat.baseChange` on objects. -/
theorem baseChange_obj (R A : Type v) [CommRing R] [CommRing A] [Algebra R A]
    (M : FGModuleCat.{v} R) :
    (baseChange R A).obj M = FGModuleCat.of A (TensorProduct R A M) :=
  rfl

/-- Definitional unfolding of `FGModuleCat.baseChange` on morphisms. -/
theorem baseChange_map (R A : Type v) [CommRing R] [CommRing A] [Algebra R A]
    {M N : FGModuleCat.{v} R} (f : M ⟶ N) :
    (baseChange R A).map f = FGModuleCat.ofHom (f.hom.hom.baseChange A) :=
  rfl

/-- Underlying linear map of `(FGModuleCat.baseChange R A).map f`. -/
@[simp]
theorem baseChange_map_hom_hom (R A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] {M N : FGModuleCat.{v} R} (f : M ⟶ N) :
    ((baseChange R A).map f).hom.hom = f.hom.hom.baseChange A :=
  rfl

/-- Action of `(FGModuleCat.baseChange R A).map f` on pure tensors `a ⊗ₜ[R] m`. -/
theorem baseChange_map_tmul (R A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] {M N : FGModuleCat.{v} R} (f : M ⟶ N) (a : A) (m : M) :
    ((baseChange R A).map f).hom.hom (a ⊗ₜ[R] m) = a ⊗ₜ[R] f.hom.hom m :=
  rfl

/-- `FGModuleCat.baseChange R A` is an additive functor. -/
instance instAdditiveBaseChange (R A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] : (baseChange R A).Additive where
  map_add {X Y f g} := by
    apply FGModuleCat.hom_ext
    change ((f + g).hom.hom).baseChange A = f.hom.hom.baseChange A + g.hom.hom.baseChange A
    rw [FGModuleCat.hom_hom_add, LinearMap.baseChange_add]

/-- Over a field `k` and a commutative `k`-algebra `A`, `FGModuleCat.baseChange k A` is `k`-linear
(where `FGModuleCat.{v} A` carries its `k`-linear enrichment from `ModuleCat.linearOverField`). -/
instance instLinearBaseChange (k A : Type v) [Field k] [CommRing A]
    [Algebra k A] :
    (baseChange k A).Linear k where
  map_smul {X Y} f c := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro (z : TensorProduct k A X)
    change ((c • f).hom.hom.baseChange A) z = algebraMap k A c • (f.hom.hom.baseChange A z)
    rw [FGModuleCat.hom_hom_smul, LinearMap.baseChange_smul, LinearMap.smul_apply, algebraMap_smul]

/-- Base change `FGModuleCat.baseChange R A` sends the rank-one module `FGModuleCat.of R R`
isomorphically to `FGModuleCat.of A A`. -/
def baseChangeSelfIso (R A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    (baseChange R A).obj (FGModuleCat.of R R) ≅ FGModuleCat.of A A :=
  (TensorProduct.AlgebraTensorModule.rid R A A).toFGModuleCatIso

/-- Definitional unfolding of `FGModuleCat.baseChangeSelfIso`. -/
theorem baseChangeSelfIso_def (R A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] :
    baseChangeSelfIso R A =
      (TensorProduct.AlgebraTensorModule.rid R A A).toFGModuleCatIso :=
  rfl

/-- Evaluation of `(FGModuleCat.baseChangeSelfIso R A).hom` on pure tensors `a ⊗ₜ[R] r`. -/
@[simp]
theorem baseChangeSelfIso_hom_tmul (R A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] (a : A) (r : R) :
    (baseChangeSelfIso R A).hom.hom.hom (a ⊗ₜ[R] r) = r • a :=
  rfl

/-- Evaluation of `(FGModuleCat.baseChangeSelfIso R A).inv` on elements `a : A`. -/
@[simp]
theorem baseChangeSelfIso_inv_apply (R A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] (a : A) :
    (baseChangeSelfIso R A).inv.hom.hom a = a ⊗ₜ[R] (1 : R) :=
  rfl

/-- The rank-one free module `FGModuleCat.of K K` over a division ring `K` is simple. -/
instance instSimpleSelf (K : Type v) [DivisionRing K] :
    Simple (FGModuleCat.of K K) := by
  let F := forget₂ (FGModuleCat.{v} K) (ModuleCat.{v} K)
  let _ : Simple (F.obj (FGModuleCat.of K K)) := simple_of_isSimpleModule (R := K) (M := K)
  exact F.simple_of_simple_obj (FGModuleCat.of K K)

/-- Over a division ring `K`, every simple object of `FGModuleCat.{v} K` is isomorphic to the
one-dimensional space `FGModuleCat.of K K`. -/
theorem nonempty_iso_self_of_simple {K : Type v} [DivisionRing K]
    (X : FGModuleCat.{v} K) [Simple X] :
    Nonempty (X ≅ FGModuleCat.of K K) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact Simple.not_isZero X ((IsZero.iff_id_eq_zero _).mpr <|
      FGModuleCat.hom_ext <| LinearMap.ext fun y ↦ by simpa using h y)
  let f : FGModuleCat.of K K ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton K X x)
  have hf : f ≠ 0 := fun h0 ↦ hx <| by
    have h1 : (1 : K) • x = 0 := congrArg (fun g : FGModuleCat.of K K ⟶ X ↦ g.hom.hom 1) h0
    rwa [one_smul] at h1
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

end BaseChange

end FGModuleCat

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

section BaseChangeSharpness

/-- Over any division ring `K`, `SimpleClasses (FGModuleCat.{v} K)` has a unique element, namely
`SimpleClasses.classOf (FGModuleCat.of K K)`. -/
instance instUniqueSimpleClassesFGModuleCat (K : Type v) [DivisionRing K] :
    Unique (SimpleClasses (FGModuleCat.{v} K)) where
  default := SimpleClasses.classOf (FGModuleCat.of K K)
  uniq S := by
    obtain ⟨e⟩ := FGModuleCat.nonempty_iso_self_of_simple S.repr
    rw [← SimpleClasses.classOf_repr S, SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨e⟩

/-- Explicit `ℝ`-linear additive scalar-extension functor
`ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ`. -/
abbrev scalarExtendRealToComplex : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ :=
  FGModuleCat.baseChange ℝ ℂ

/-- Scalar extension `ℂ ⊗[ℝ] -` sends every simple object of `FGModuleCat.{0} ℝ` to a simple object
of `FGModuleCat.{0} ℂ`. -/
theorem scalarExtendRealToComplex_simple (S : FGModuleCat.{0} ℝ) [Simple S] :
    Simple (scalarExtendRealToComplex.obj S) := by
  obtain ⟨e⟩ := FGModuleCat.nonempty_iso_self_of_simple S
  exact Simple.of_iso
    (scalarExtendRealToComplex.mapIso e ≪≫ FGModuleCat.baseChangeSelfIso ℝ ℂ)

/-- Every simple object of `FGModuleCat.{0} ℂ` is isomorphic to `scalarExtendRealToComplex.obj S`
for some simple object `S : FGModuleCat.{0} ℝ`. -/
theorem scalarExtendRealToComplex_essSurj_simple (T : FGModuleCat.{0} ℂ) [Simple T] :
    ∃ S : FGModuleCat.{0} ℝ, Simple S ∧ Nonempty (scalarExtendRealToComplex.obj S ≅ T) := by
  obtain ⟨e⟩ := FGModuleCat.nonempty_iso_self_of_simple T
  exact ⟨FGModuleCat.of ℝ ℝ, inferInstance, ⟨FGModuleCat.baseChangeSelfIso ℝ ℂ ≪≫ e.symm⟩⟩

/-- Scalar extension `ℂ ⊗[ℝ] -` satisfies the simple-object isomorphism-reflection condition on
`FGModuleCat.{0} ℝ` (in fact any two simple objects of `FGModuleCat.{0} ℝ` are isomorphic). -/
theorem scalarExtendRealToComplex_nonempty_iso_of_simple (S₁ S₂ : FGModuleCat.{0} ℝ)
    [Simple S₁] [Simple S₂] :
    Nonempty (S₁ ≅ S₂) := by
  obtain ⟨e₁⟩ := FGModuleCat.nonempty_iso_self_of_simple S₁
  obtain ⟨e₂⟩ := FGModuleCat.nonempty_iso_self_of_simple S₂
  exact ⟨e₁ ≪≫ e₂.symm⟩

/-- Scalar extension `ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ` satisfies all three
simple-object conditions (a), (b), and (c) of `isEquivalence_iff_simple`. -/
theorem scalarExtendRealToComplex_simple_conditions :
    (∀ (S : FGModuleCat.{0} ℝ) [Simple S], Simple (scalarExtendRealToComplex.obj S)) ∧
    (∀ (T : FGModuleCat.{0} ℂ) [Simple T],
      ∃ S : FGModuleCat.{0} ℝ, Simple S ∧ Nonempty (scalarExtendRealToComplex.obj S ≅ T)) ∧
    (∀ (S₁ S₂ : FGModuleCat.{0} ℝ) [Simple S₁] [Simple S₂],
      Nonempty (scalarExtendRealToComplex.obj S₁ ≅ scalarExtendRealToComplex.obj S₂) →
        Nonempty (S₁ ≅ S₂)) :=
  ⟨fun S _ ↦ scalarExtendRealToComplex_simple S,
   fun T _ ↦ scalarExtendRealToComplex_essSurj_simple T,
   fun S₁ S₂ _ _ _ ↦ scalarExtendRealToComplex_nonempty_iso_of_simple S₁ S₂⟩

/-- Scalar extension `ℂ ⊗[ℝ] -` is not surjective on the endomorphisms of the simple object
`FGModuleCat.of ℝ ℝ` (multiplication by `Complex.I` is not in its image). -/
theorem not_surjective_scalarExtendRealToComplex_end :
    ¬ Function.Surjective (scalarExtendRealToComplex.map :
      (FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ) →
      (scalarExtendRealToComplex.obj (FGModuleCat.of ℝ ℝ) ⟶
        scalarExtendRealToComplex.obj (FGModuleCat.of ℝ ℝ))) := by
  intro hsurj
  let e := FGModuleCat.baseChangeSelfIso ℝ ℂ
  let mulI : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ :=
    FGModuleCat.ofHom (Complex.I • LinearMap.id)
  obtain ⟨f, hf⟩ := hsurj (e.hom ≫ mulI ≫ e.inv)
  let r : ℝ := f.hom.hom 1
  have hf1 : e.hom.hom.hom ((scalarExtendRealToComplex.map f).hom.hom ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ))) =
      (r : ℂ) := by
    change e.hom.hom.hom ((1 : ℂ) ⊗ₜ[ℝ] r) = (r : ℂ)
    change r • (1 : ℂ) = (r : ℂ)
    rw [Algebra.smul_def, mul_one]
    rfl
  have hcomp : ((scalarExtendRealToComplex.map f) ≫ e.hom) = e.hom ≫ mulI := by
    rw [hf, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hI1 : (e.hom ≫ mulI).hom.hom ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) = Complex.I := by
    change mulI.hom.hom (e.hom.hom.hom ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ))) = Complex.I
    change (Complex.I • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) ((1 : ℝ) • (1 : ℂ)) = Complex.I
    simp
  have hEq : (r : ℂ) = Complex.I := by
    calc (r : ℂ)
        = ((scalarExtendRealToComplex.map f) ≫ e.hom).hom.hom ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) := hf1.symm
      _ = (e.hom ≫ mulI).hom.hom ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) := by rw [hcomp]
      _ = Complex.I := hI1
  have him := congrArg Complex.im hEq
  simp at him

/-- Scalar extension `ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ` is not full. -/
theorem not_full_scalarExtendRealToComplex : ¬ scalarExtendRealToComplex.Full :=
  fun hFull ↦ not_surjective_scalarExtendRealToComplex_end hFull.map_surjective

/-- Scalar extension `ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ` is not an equivalence of
categories, showing that surjectivity on simple endomorphism rings in `isEquivalence_iff_simple`
cannot be omitted over a non-algebraically closed field. -/
theorem not_isEquivalence_scalarExtendRealToComplex :
    ¬ scalarExtendRealToComplex.IsEquivalence :=
  fun hEq ↦ not_full_scalarExtendRealToComplex hEq.full

/-- Scalar extension `ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ` is an additive functor. -/
instance instAdditiveScalarExtendRealToComplex : scalarExtendRealToComplex.Additive :=
  inferInstance

/-- Scalar extension `ℂ ⊗[ℝ] - : FGModuleCat.{0} ℝ ⥤ FGModuleCat.{0} ℂ` is an `ℝ`-linear functor. -/
instance instLinearScalarExtendRealToComplex : scalarExtendRealToComplex.Linear ℝ :=
  inferInstance

/-- Canonical bijection between the simple isomorphism classes of `FGModuleCat.{0} ℝ` and
`FGModuleCat.{0} ℂ` induced by scalar extension `ℂ ⊗[ℝ] -`. -/
def scalarExtendRealToComplexSimpleClassesEquiv :
    SimpleClasses (FGModuleCat.{0} ℝ) ≃ SimpleClasses (FGModuleCat.{0} ℂ) :=
  Equiv.ofUnique _ _

/-- `scalarExtendRealToComplexSimpleClassesEquiv` sends each simple class `S` to the class of
`scalarExtendRealToComplex.obj S.repr`. -/
@[simp]
theorem scalarExtendRealToComplexSimpleClassesEquiv_apply
    (S : SimpleClasses (FGModuleCat.{0} ℝ)) :
    scalarExtendRealToComplexSimpleClassesEquiv S =
      @SimpleClasses.classOf (FGModuleCat.{0} ℂ) _ _ (scalarExtendRealToComplex.obj S.repr)
        (scalarExtendRealToComplex_simple S.repr) :=
  Subsingleton.elim _ _

/-- Inverse evaluation of `scalarExtendRealToComplexSimpleClassesEquiv`. -/
@[simp]
theorem scalarExtendRealToComplexSimpleClassesEquiv_symm_apply
    (T : SimpleClasses (FGModuleCat.{0} ℂ)) :
    scalarExtendRealToComplexSimpleClassesEquiv.symm T =
      SimpleClasses.classOf (FGModuleCat.of ℝ ℝ) :=
  Subsingleton.elim _ _

/-- Positive witness over `ℂ`: `FGModuleCat.baseChange ℂ ℂ : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ`
is an equivalence of categories (verified via `isEquivalence_iff_simple_of_isAlgClosed`). -/
theorem isEquivalence_baseChange_complex_self :
    (FGModuleCat.baseChange ℂ ℂ : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ).IsEquivalence := by
  refine (isEquivalence_iff_simple_of_isAlgClosed ℂ (FGModuleCat.baseChange ℂ ℂ)).mpr
    ⟨fun S _ ↦ ?_, fun T _ ↦ ?_, fun S₁ S₂ _ _ _ ↦ ?_⟩
  · obtain ⟨e⟩ := FGModuleCat.nonempty_iso_self_of_simple S
    exact Simple.of_iso ((FGModuleCat.baseChange ℂ ℂ).mapIso e ≪≫ FGModuleCat.baseChangeSelfIso ℂ ℂ)
  · obtain ⟨e⟩ := FGModuleCat.nonempty_iso_self_of_simple T
    exact ⟨FGModuleCat.of ℂ ℂ, inferInstance, ⟨FGModuleCat.baseChangeSelfIso ℂ ℂ ≪≫ e.symm⟩⟩
  · obtain ⟨e₁⟩ := FGModuleCat.nonempty_iso_self_of_simple S₁
    obtain ⟨e₂⟩ := FGModuleCat.nonempty_iso_self_of_simple S₂
    exact ⟨e₁ ≪≫ e₂.symm⟩

end BaseChangeSharpness

end TauCeti
