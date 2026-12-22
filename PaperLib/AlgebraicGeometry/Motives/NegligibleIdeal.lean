module

public import PaperLib.AlgebraicGeometry.Motives.JannsenLemma
public import PaperLib.AlgebraicGeometry.Motives.SemisimpleKaroubi
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Basic
public import TauCeti.CategoryTheory.Quotient.Pivotal
public import TauCeti.CategoryTheory.Quotient.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.RepresentationTheory.FDRep.Pivotal

import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RingTheory.VonNeumannRegular

/-!
# Numerical Negligible Tensor Ideals and Jannsen's Semisimplicity Theorem for Pure Motives

This module constructs the categorical numerical (negligible) tensor ideal
`PaperLib.CategoryTheory.negligibleIdeal` inside any preadditive spherical pivotal rigid monoidal
category, proves André–Kahn maximality whenever `IsSimpleRing (End (𝟙_ C))` (in particular, for any
division ring `End (𝟙_ C)`), verifies unconditional nondegeneracy of the descended trace pairing on
`PaperLib.CategoryTheory.NumericalQuotient C`, and proves Jannsen's semisimplicity theorem for
`PaperLib.CategoryTheory.PseudoAbelianNumericalQuotient C`.

## Main definitions

- `PaperLib.CategoryTheory.MonoidalIdeal.instPartialOrder`,
  `PaperLib.CategoryTheory.MonoidalIdeal.instOrderTop`,
  `PaperLib.CategoryTheory.MonoidalIdeal.instOrderBot`.
- `PaperLib.CategoryTheory.negligibleIdeal`, `PaperLib.CategoryTheory.NumericalQuotient`,
  `PaperLib.CategoryTheory.toNumericalQuotient`,
  `PaperLib.CategoryTheory.PseudoAbelianNumericalQuotient`.
- `PaperLib.CategoryTheory.categoricalTraceLinearMap`,
  `PaperLib.CategoryTheory.numericalQuotientEndAlgEquiv`.
- `PaperLib.CategoryTheory.pseudoAbelianNumericalQuotientAbelian`,
  `PaperLib.CategoryTheory.numericalQuotientAbelianOfIsIdempotentComplete`.

## Main results

- `PaperLib.CategoryTheory.MonoidalIdeal.eq_top_iff_id_tensorUnit_mem`,
  `PaperLib.CategoryTheory.MonoidalQuotient.trace_toMonoidalQuotient_map`,
  `PaperLib.CategoryTheory.forall_trace_comp_eq_zero_iff_numericalQuotient`.
- `PaperLib.CategoryTheory.id_tensorUnit_notMem_iff_le_negligibleIdeal`,
  `PaperLib.CategoryTheory.ne_top_iff_le_negligibleIdeal`,
  `PaperLib.CategoryTheory.isCoatom_negligibleIdeal`.
- `PaperLib.CategoryTheory.isFiniteSemisimpleCategory_pseudoAbelianNumericalQuotient`,
  `PaperLib.CategoryTheory.jannsen_semisimplicity_of_algEquiv`.
- `PaperLib.CategoryTheory.negligibleIdeal_fgModuleCatRat_eq_bot`,
  `PaperLib.CategoryTheory.bot_lt_negligibleIdeal_fdRepZMod2`,
  `PaperLib.CategoryTheory.isFiniteSemisimpleCategory_pseudoAbelianNumericalQuotient_fdRepZMod2`.

## References

- U. Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Invent. Math. 107 (1992),
  447–452, doi:10.1007/BF01231898.
- Y. André, *Une introduction aux motifs (motifs purs, motifs mixtes, périodes)*, Panoramas et
  Synthèses 17, Société Mathématique de France, 2004.
- P. Deligne and J. S. Milne, *Tannakian Categories*, in *Hodge Cycles, Motives, and Shimura
  Varieties*, Lecture Notes in Math. 900, Springer, 1982, doi:10.1007/978-3-540-38955-2_4.
-/

public section

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory ExactPairing
open TauCeti

namespace PaperLib.CategoryTheory.MonoidalIdeal
open TauCeti.MonoidalIdeal
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Tensor ideals of `C` are partially ordered by morphismwise inclusion. -/
scoped instance instPartialOrder : PartialOrder (MonoidalIdeal C) :=
  PartialOrder.lift toMorphismIdeal toMorphismIdeal_injective

theorem le_def {I J : MonoidalIdeal C} :
    I ≤ J ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y → f ∈ J.hom X Y := Iff.rfl

/-- The improper tensor ideal `⊤` containing all morphisms of `C`. -/
scoped instance instTop : Top (MonoidalIdeal C) where
  top := { toMorphismIdeal := ⊤, whiskerLeft_mem := fun _ _ _ _ _ ↦ AddSubgroup.mem_top _,
           whiskerRight_mem := fun _ _ ↦ AddSubgroup.mem_top _ }

/-- Every tensor ideal is contained in `⊤`. -/
scoped instance instOrderTop : OrderTop (MonoidalIdeal C) where
  le_top _ := le_def.mpr fun _ _ _ _ ↦ AddSubgroup.mem_top _

@[scoped simp] theorem top_hom (X Y : C) : (⊤ : MonoidalIdeal C).hom X Y = ⊤ := rfl

theorem mem_top {X Y : C} (f : X ⟶ Y) : f ∈ (⊤ : MonoidalIdeal C).hom X Y := AddSubgroup.mem_top f

/-- A tensor ideal `I` equals `⊤` if and only if it contains `𝟙 (𝟙_ C)`. -/
theorem eq_top_iff_id_tensorUnit_mem {I : MonoidalIdeal C} :
    I = ⊤ ↔ 𝟙 (𝟙_ C) ∈ I.hom (𝟙_ C) (𝟙_ C) where
  mp h := h ▸ mem_top _
  mpr hid := ext fun X _ f ↦ ⟨fun _ ↦ mem_top f, fun _ ↦ by
    have h1 : 𝟙 (𝟙_ C ⊗ X) ∈ I.hom (𝟙_ C ⊗ X) (𝟙_ C ⊗ X) := by
      simpa only [MonoidalCategory.id_whiskerRight] using I.whiskerRight_mem X hid
    simpa only [Category.id_comp, Iso.inv_hom_id_assoc] using
      I.comp_mem_left (λ_ X).inv (I.comp_mem_right ((λ_ X).hom ≫ f) h1)⟩

section MonoidalPreadditive
variable [MonoidalPreadditive C]

/-- The zero tensor ideal `⊥` of a monoidal preadditive category `C`. -/
scoped instance instBot : Bot (MonoidalIdeal C) where
  bot := { toMorphismIdeal := ⊥
           whiskerLeft_mem := fun _ _ _ _ hf ↦ by
             rw [MorphismIdeal.bot_hom, AddSubgroup.mem_bot] at hf ⊢
             rw [hf, MonoidalPreadditive.whiskerLeft_zero]
           whiskerRight_mem := fun _ hf ↦ by
             rw [MorphismIdeal.bot_hom, AddSubgroup.mem_bot] at hf ⊢
             rw [hf, MonoidalPreadditive.zero_whiskerRight] }

@[scoped simp] theorem bot_hom (X Y : C) : (⊥ : MonoidalIdeal C).hom X Y = ⊥ := rfl

@[scoped grind =] theorem mem_bot {X Y : C} {f : X ⟶ Y} :
    f ∈ (⊥ : MonoidalIdeal C).hom X Y ↔ f = 0 :=
  AddSubgroup.mem_bot

/-- The zero tensor ideal `⊥` is contained in every tensor ideal. -/
scoped instance instOrderBot : OrderBot (MonoidalIdeal C) where
  bot_le _ := le_def.mpr fun _ _ _ hf ↦ (mem_bot.mp hf) ▸ zero_mem _
end MonoidalPreadditive
end PaperLib.CategoryTheory.MonoidalIdeal

namespace PaperLib.CategoryTheory.MonoidalQuotient
open TauCeti.MonoidalQuotient
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

section Pivotal
variable [RigidCategory C] [PivotalCategory C] (I : MonoidalIdeal C)

@[scoped simp] theorem leftTrace_toMonoidalQuotient_map {X : C} (f : X ⟶ X) :
    leftTrace ((toMonoidalQuotient I).map f) = (toMonoidalQuotient I).map (leftTrace f) := by
  simp [(toMonoidalQuotient I).leftTrace_map f]

@[scoped simp] theorem rightTrace_toMonoidalQuotient_map {X : C} (f : X ⟶ X) :
    rightTrace ((toMonoidalQuotient I).map f) = (toMonoidalQuotient I).map (rightTrace f) := by
  simp [(toMonoidalQuotient I).rightTrace_map f]

@[scoped simp] theorem trace_toMonoidalQuotient_map [SphericalCategory C] {X : C} (f : X ⟶ X) :
    trace ((toMonoidalQuotient I).map f) = (toMonoidalQuotient I).map (trace f) := by
  simp [(toMonoidalQuotient I).trace_map f]
end Pivotal
end PaperLib.CategoryTheory.MonoidalQuotient

namespace PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient
open PaperLib.CategoryTheory.Idempotents
universe w₁ w₂ w₃ v u

section ScalarHelpers
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

section Linear
variable {R : Type*} [CommRing R] [Linear R C]

/-- Canonical `R`-linear equivalence `(𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R` from `ε : End (𝟙_ C) ≃ₐ[R] R`. -/
def scalarHomLinearEquivOfEndAlgEquiv (ε : End (𝟙_ C) ≃ₐ[R] R) : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R :=
  (End.linearEquiv (R := R) (X := 𝟙_ C)).symm.trans ε.toLinearEquiv

theorem scalarHomLinearEquivOfEndAlgEquiv_def (ε : End (𝟙_ C) ≃ₐ[R] R) :
    scalarHomLinearEquivOfEndAlgEquiv ε =
      (End.linearEquiv (R := R) (X := 𝟙_ C)).symm.trans ε.toLinearEquiv := by
  rw [scalarHomLinearEquivOfEndAlgEquiv]

@[simp, grind =] theorem scalarHomLinearEquivOfEndAlgEquiv_apply (ε : End (𝟙_ C) ≃ₐ[R] R)
    (f : 𝟙_ C ⟶ 𝟙_ C) : scalarHomLinearEquivOfEndAlgEquiv ε f = ε (End.of f) := by
  rw [scalarHomLinearEquivOfEndAlgEquiv_def]; rfl

@[simp, grind =] theorem scalarHomLinearEquivOfEndAlgEquiv_symm_apply (ε : End (𝟙_ C) ≃ₐ[R] R)
    (r : R) : (scalarHomLinearEquivOfEndAlgEquiv ε).symm r = (ε.symm r).asHom := by
  rw [scalarHomLinearEquivOfEndAlgEquiv_def]; rfl
end Linear

private lemma exists_inv_comp_of_ne_zero [IsSimpleRing (End (𝟙_ C))] {u : 𝟙_ C ⟶ 𝟙_ C}
    (hu : u ≠ 0) : ∃ v : 𝟙_ C ⟶ 𝟙_ C, v ≫ u = 𝟙 (𝟙_ C) := by
  obtain ⟨_, htwo⟩ := isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing (End (𝟙_ C))›
  let I : Ideal (End (𝟙_ C)) := Ideal.span {End.of u}
  have hcomm : ∀ x y : End (𝟙_ C), x * y = y * x := fun x y ↦ End.ext (scalar_comm y.asHom x.asHom)
  have htwoI : I.IsTwoSided :=
    { mul_mem_of_left := fun {a} b ha ↦ by
        rw [Ideal.mem_span_singleton'] at ha ⊢
        obtain ⟨c, rfl⟩ := ha
        exact ⟨c * b, by rw [mul_assoc, hcomm b, ← mul_assoc]⟩ }
  have hne_bot : I ≠ ⊥ := fun hbot ↦ hu <| congrArg End.asHom <| by
    have hmem : End.of u ∈ I := Ideal.mem_span_singleton_self _
    rwa [hbot, Submodule.mem_bot] at hmem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp
    (((htwo I htwoI).resolve_left hne_bot) ▸ Submodule.mem_top : (1 : End (𝟙_ C)) ∈ I)
  exact ⟨v.asHom, (scalar_comm v.asHom u).trans (congrArg End.asHom hv)⟩
end ScalarHelpers

section NegligibleIdealCore
variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C]

/-- The categorical negligible tensor ideal `negligibleIdeal C` of `C`, consisting of morphisms
`f : X ⟶ Y` such that `trace (f ≫ g) = 0` for all `g : Y ⟶ X`. -/
noncomputable def negligibleIdeal : MonoidalIdeal C where
  hom X Y :=
    { carrier := {f | ∀ g : Y ⟶ X, trace (f ≫ g) = 0}
      zero_mem' := fun g ↦ by rw [zero_comp, trace_zero]
      add_mem' := fun hf₁ hf₂ g ↦ by rw [Preadditive.add_comp, trace_add, hf₁ g, hf₂ g, add_zero]
      neg_mem' := fun hf g ↦ by rw [Preadditive.neg_comp, trace_neg, hf g, neg_zero] }
  comp_mem_left {_ _ _} h {_} hf g := by
    rw [Category.assoc, trace_comm, Category.assoc]; exact hf (g ≫ h)
  comp_mem_right {_ _ _} {_} k hf g := by rw [Category.assoc]; exact hf (k ≫ g)
  whiskerLeft_mem W {X Y} {f} hf g := by
    rw [trace_eq_leftTrace, leftTrace_tensorObj ((W ◁ f) ≫ g)]
    have h1 : (λ_ X).inv ≫ (@coevaluation C _ _ Wᘁ W (pivotalExactPairing W) ▷ X ≫
        ((α_ Wᘁ W X).hom ≫ (Wᘁ : C) ◁ W ◁ f)) =
        f ≫ (λ_ Y).inv ≫ @coevaluation C _ _ Wᘁ W (pivotalExactPairing W) ▷ Y ≫
          (α_ Wᘁ W Y).hom := by
      rw [← associator_naturality_right, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
    have key : (λ_ X).inv ≫ @coevaluation C _ _ Wᘁ W (pivotalExactPairing W) ▷ X ≫
        (α_ Wᘁ W X).hom ≫ (Wᘁ : C) ◁ ((W ◁ f) ≫ g) ≫
        (α_ Wᘁ W X).inv ≫ ε_ W Wᘁ ▷ X ≫ (λ_ X).hom =
        f ≫ ((λ_ Y).inv ≫ @coevaluation C _ _ Wᘁ W (pivotalExactPairing W) ▷ Y ≫
          (α_ Wᘁ W Y).hom ≫ (Wᘁ : C) ◁ g ≫ (α_ Wᘁ W X).inv ≫ ε_ W Wᘁ ▷ X ≫ (λ_ X).hom) := by
      rw [MonoidalCategory.whiskerLeft_comp]
      simpa only [Category.assoc] using
        congrArg (· ≫ (Wᘁ : C) ◁ g ≫ (α_ Wᘁ W X).inv ≫ ε_ W Wᘁ ▷ X ≫ (λ_ X).hom) h1
    rw [key, ← trace_eq_leftTrace]; exact hf _
  whiskerRight_mem {X Y} {f} W hf g := by
    rw [trace_eq_rightTrace, rightTrace_tensorObj ((f ▷ W) ≫ g)]
    have h1 : (ρ_ X).inv ≫ (X ◁ η_ W Wᘁ ≫ ((α_ X W Wᘁ).inv ≫ (f ▷ W) ▷ (Wᘁ : C))) =
        f ≫ (ρ_ Y).inv ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv := by
      rw [← associator_inv_naturality_left, whisker_exchange_assoc,
        rightUnitor_inv_naturality_assoc]
    have key : (ρ_ X).inv ≫ X ◁ η_ W Wᘁ ≫ (α_ X W Wᘁ).inv ≫ ((f ▷ W) ≫ g) ▷ (Wᘁ : C) ≫
        (α_ X W Wᘁ).hom ≫ X ◁ @evaluation C _ _ Wᘁ W (pivotalExactPairing W) ≫ (ρ_ X).hom =
        f ≫ ((ρ_ Y).inv ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv ≫ g ▷ (Wᘁ : C) ≫
          (α_ X W Wᘁ).hom ≫ X ◁ @evaluation C _ _ Wᘁ W (pivotalExactPairing W) ≫ (ρ_ X).hom) := by
      rw [MonoidalCategory.comp_whiskerRight]
      simpa only [Category.assoc] using congrArg (· ≫ g ▷ (Wᘁ : C) ≫ (α_ X W Wᘁ).hom ≫
        X ◁ @evaluation C _ _ Wᘁ W (pivotalExactPairing W) ≫ (ρ_ X).hom) h1
    rw [key, ← trace_eq_rightTrace]; exact hf _

/-- The monoidal numerical quotient `C ⧸ negligibleIdeal C`. -/
abbrev NumericalQuotient : Type u := MonoidalQuotient (negligibleIdeal C)

/-- The canonical strict monoidal quotient functor `C ⥤ NumericalQuotient C`. -/
noncomputable abbrev toNumericalQuotient : C ⥤ NumericalQuotient C :=
  toMonoidalQuotient (negligibleIdeal C)

/-- The pseudo-abelian numerical quotient `Karoubi (NumericalQuotient C)`. -/
abbrev PseudoAbelianNumericalQuotient : Type (max u v) := Karoubi (NumericalQuotient C)

variable {C}

/-- Defining membership characterization of `negligibleIdeal C`. -/
@[grind =] theorem mem_negligibleIdeal_iff {X Y : C} {f : X ⟶ Y} :
    f ∈ (negligibleIdeal C).hom X Y ↔ ∀ g : Y ⟶ X, trace (f ≫ g) = 0 := Iff.rfl

/-- Left-composite characterization of membership in `negligibleIdeal C`. -/
theorem mem_negligibleIdeal_iff_comp_left {X Y : C} {f : X ⟶ Y} :
    f ∈ (negligibleIdeal C).hom X Y ↔ ∀ g : Y ⟶ X, trace (g ≫ f) = 0 := by
  simp only [mem_negligibleIdeal_iff, trace_comm f]

/-- Unconditionally, the only numerically trivial endomorphism of `𝟙_ C` is `0`. -/
@[simp] theorem negligibleIdeal_hom_unit : (negligibleIdeal C).hom (𝟙_ C) (𝟙_ C) = ⊥ := by
  ext f; rw [mem_negligibleIdeal_iff, AddSubgroup.mem_bot]
  exact ⟨fun h ↦ by simpa only [Category.comp_id, trace_unit] using h (𝟙 (𝟙_ C)),
    fun hf _ ↦ by rw [hf, zero_comp, trace_zero]⟩

/-- Unconditional nondegeneracy of the descended trace pairing on `NumericalQuotient C`. -/
@[simp] theorem forall_trace_comp_eq_zero_iff_numericalQuotient {X Y : NumericalQuotient C}
    {f : X ⟶ Y} : (∀ g : Y ⟶ X, trace (f ≫ g) = 0) ↔ f = 0 := by
  obtain ⟨X⟩ := X; obtain ⟨Y⟩ := Y; obtain ⟨f, rfl⟩ := (toNumericalQuotient C).map_surjective f
  rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff, mem_negligibleIdeal_iff]
  refine ⟨fun h g ↦ ?_, fun hf g ↦ ?_⟩
  · have hg := h ((toNumericalQuotient C).map g)
    rwa [← Functor.map_comp, MonoidalQuotient.trace_toMonoidalQuotient_map,
      MorphismIdeal.quotientFunctor_map_eq_zero_iff, negligibleIdeal_hom_unit,
      AddSubgroup.mem_bot] at hg
  · obtain ⟨g, rfl⟩ := (toNumericalQuotient C).map_surjective g
    rw [← Functor.map_comp, MonoidalQuotient.trace_toMonoidalQuotient_map, hf g, Functor.map_zero]

private lemma rightAdjointMate_mem_negligibleIdeal {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ (negligibleIdeal C).hom X Y) : fᘁ ∈ (negligibleIdeal C).hom Yᘁ Xᘁ := fun h ↦ by
  obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ X, gᘁ = h := ⟨ᘁh, rightAdjointMate_leftAdjointMate h⟩
  rw [← comp_rightAdjointMate, trace_rightAdjointMate, trace_comm]; exact hf g

/-- Taking right adjoint mates preserves numerical triviality. -/
@[grind =] theorem rightAdjointMate_mem_negligibleIdeal_iff {X Y : C} {f : X ⟶ Y} :
    fᘁ ∈ (negligibleIdeal C).hom Yᘁ Xᘁ ↔ f ∈ (negligibleIdeal C).hom X Y := by
  refine ⟨fun hf ↦ ?_, rightAdjointMate_mem_negligibleIdeal⟩
  have hf'' := rightAdjointMate_mem_negligibleIdeal hf
  rw [rightAdjointMate_rightAdjointMate] at hf''
  simpa only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    (negligibleIdeal C).comp_mem_left (pivotalIsoApp X).hom
      ((negligibleIdeal C).comp_mem_right (pivotalIsoApp Y).inv hf'')

/-- Taking left adjoint mates preserves numerical triviality. -/
@[grind =] theorem leftAdjointMate_mem_negligibleIdeal_iff {X Y : C} {f : X ⟶ Y} :
    (ᘁf) ∈ (negligibleIdeal C).hom (ᘁY) (ᘁX) ↔ f ∈ (negligibleIdeal C).hom X Y := by
  have heq : (ᘁf) = (leftDualIsoRightDual Y).hom ≫ fᘁ ≫ (leftDualIsoRightDual X).inv := by
    rw [← leftAdjointMate_comp_leftDualIsoRightDual_hom_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  refine ⟨fun h ↦ rightAdjointMate_mem_negligibleIdeal_iff.mp ?_, fun h ↦
    (negligibleIdeal C).comp_mem_left (leftDualIsoRightDual Y).hom
      ((negligibleIdeal C).comp_mem_right (leftDualIsoRightDual X).inv
        (rightAdjointMate_mem_negligibleIdeal_iff.mpr h))⟩
  simpa only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    (negligibleIdeal C).comp_mem_left (leftDualIsoRightDual Y).inv
      ((negligibleIdeal C).comp_mem_right (leftDualIsoRightDual X).hom h)

/-- Finite biproducts descend from `C` to `NumericalQuotient C`. -/
noncomputable scoped instance instHasFiniteBiproductsNumericalQuotient [HasFiniteBiproducts C] :
    HasFiniteBiproducts (NumericalQuotient C) := by
  let _ : HasFiniteProducts C := hasFiniteProducts_of_hasFiniteBiproducts C; exact inferInstance
end NegligibleIdealCore

section TraceRadical
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C]
  {R : Type*} [CommRing R] [Linear R C]

private lemma surjective_mapEndAlgHom (X : C) :
    Function.Surjective ((toNumericalQuotient C).mapEndAlgHom R X) := fun g ↦ by
  obtain ⟨f, hf⟩ := (toNumericalQuotient C).map_surjective g.asHom
  exact ⟨End.of f, End.ext ((Functor.mapEndAlgHom_asHom _ R X (End.of f)).trans hf)⟩

variable [MonoidalLinear R C]

/-- Given `ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R`, the `R`-linear categorical trace functional on `End X`
sending `f` to `ε (trace f.asHom)`. -/
noncomputable def categoricalTraceLinearMap (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R) (X : C) :
    End X →ₗ[R] R where
  toFun f := ε (trace f.asHom)
  map_add' f g := by rw [End.add_asHom, trace_add, map_add]
  map_smul' r f := by rw [End.smul_asHom, trace_smul, map_smul, RingHom.id_apply]

@[simp, grind =] theorem categoricalTraceLinearMap_apply (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R) (X : C)
    (f : End X) : categoricalTraceLinearMap ε X f = ε (trace f.asHom) := by
  rw [categoricalTraceLinearMap]; rfl

/-- Cyclicity (`τ(fg) = τ(gf)`) of `categoricalTraceLinearMap ε X` on `End X`. -/
theorem categoricalTraceLinearMap_mul_comm (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R) (X : C) (f g : End X) :
    categoricalTraceLinearMap ε X (f * g) = categoricalTraceLinearMap ε X (g * f) := by
  simp only [categoricalTraceLinearMap_apply, End.mul_asHom, trace_comm]

/-- Trace-radical identification on `End X`. -/
theorem end_mem_negligibleIdeal_iff_mem_traceRadical (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R) (X : C)
    (f : End X) : f.asHom ∈ (negligibleIdeal C).hom X X ↔
      f ∈ (categoricalTraceLinearMap ε X).traceRadical
        (categoricalTraceLinearMap_mul_comm ε X) := by
  rw [mem_negligibleIdeal_iff, LinearMap.mem_traceRadical]
  exact ⟨fun hf g ↦ by
      rw [categoricalTraceLinearMap_apply, End.mul_asHom, trace_comm, hf g.asHom, map_zero],
    fun hf g ↦ ε.injective (by rw [map_zero, trace_comm]; exact hf (End.of g))⟩

/-- `R`-algebra isomorphism `End ((toNumericalQuotient C).obj X) ≃ₐ[R] End X ⧸ rad(τ_X)`. -/
noncomputable def numericalQuotientEndAlgEquiv (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R) (X : C) :
    End ((toNumericalQuotient C).obj X) ≃ₐ[R]
      End X ⧸ (categoricalTraceLinearMap ε X).traceRadical
        (categoricalTraceLinearMap_mul_comm ε X) :=
  (Ideal.quotientKerAlgEquivOfSurjective (surjective_mapEndAlgHom (R := R) X)).symm.trans
    (Ideal.quotientEquivAlgOfEq R <| by
      ext f; rw [RingHom.mem_ker, End.ext_iff, AlgHom.coe_toRingHom, Functor.mapEndAlgHom_asHom,
        End.zero_asHom, MorphismIdeal.quotientFunctor_map_eq_zero_iff,
        end_mem_negligibleIdeal_iff_mem_traceRadical ε X f])

@[simp] theorem numericalQuotientEndAlgEquiv_symm_mk (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R) (X : C)
    (f : End X) : (numericalQuotientEndAlgEquiv ε X).symm
      (Ideal.Quotient.mk
        ((categoricalTraceLinearMap ε X).traceRadical (categoricalTraceLinearMap_mul_comm ε X)) f) =
      End.of ((toNumericalQuotient C).map f.asHom) := by
  rw [numericalQuotientEndAlgEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  exact End.ext ((toNumericalQuotient C).mapEndAlgHom_asHom R X f)

@[simp] theorem numericalQuotientEndAlgEquiv_apply (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[R] R) (X : C)
    (f : End X) : numericalQuotientEndAlgEquiv ε X (End.of ((toNumericalQuotient C).map f.asHom)) =
      Ideal.Quotient.mk
        ((categoricalTraceLinearMap ε X).traceRadical (categoricalTraceLinearMap_mul_comm ε X)) f :=
  (numericalQuotientEndAlgEquiv ε X).symm.injective
    (by rw [AlgEquiv.symm_apply_apply, numericalQuotientEndAlgEquiv_symm_mk])
end TraceRadical

section AndreKahnMaximality
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C]
  [IsSimpleRing (End (𝟙_ C))]

/-- When `End (𝟙_ C)` is a simple ring, `𝟙 (𝟙_ C)` is not negligible. -/
theorem id_tensorUnit_notMem_negligibleIdeal :
    𝟙 (𝟙_ C) ∉ (negligibleIdeal C).hom (𝟙_ C) (𝟙_ C) := by
  rw [negligibleIdeal_hom_unit, AddSubgroup.mem_bot]
  exact fun hid ↦ one_ne_zero (α := End (𝟙_ C)) (End.ext hid)

/-- When `End (𝟙_ C)` is a simple ring, `negligibleIdeal C ≠ ⊤`. -/
theorem negligibleIdeal_ne_top : negligibleIdeal C ≠ ⊤ :=
  mt MonoidalIdeal.eq_top_iff_id_tensorUnit_mem.mp id_tensorUnit_notMem_negligibleIdeal

/-- **André–Kahn Maximality** (unit-identity form): when `End (𝟙_ C)` is a simple ring,
`𝟙 (𝟙_ C) ∉ I.hom (𝟙_ C) (𝟙_ C) ↔ I ≤ negligibleIdeal C`. -/
theorem id_tensorUnit_notMem_iff_le_negligibleIdeal {I : MonoidalIdeal C} :
    𝟙 (𝟙_ C) ∉ I.hom (𝟙_ C) (𝟙_ C) ↔ I ≤ negligibleIdeal C where
  mp hnot _ Y f hf := mem_negligibleIdeal_iff.mpr fun g ↦ by
    by_contra hne
    have hw : (Yᘁ : C) ◁ (g ≫ f) ∈ I.hom ((Yᘁ : C) ⊗ Y) ((Yᘁ : C) ⊗ Y) :=
      I.whiskerLeft_mem (Yᘁ : C) (I.comp_mem_left g hf)
    have htr_eq : trace (g ≫ f) =
        @coevaluation C _ _ Yᘁ Y (pivotalExactPairing Y) ≫ (Yᘁ : C) ◁ (g ≫ f) ≫ ε_ Y Yᘁ := by
      rw [trace_eq_leftTrace, leftTrace_def]
    have hu_mem : trace (g ≫ f) ∈ I.hom (𝟙_ C) (𝟙_ C) :=
      htr_eq ▸ I.comp_mem_left _ (I.comp_mem_right _ hw)
    obtain ⟨v, hv⟩ := exists_inv_comp_of_ne_zero (u := trace (g ≫ f)) (by rwa [trace_comm])
    exact hnot (hv ▸ I.comp_mem_left v hu_mem)
  mpr hle hid := id_tensorUnit_notMem_negligibleIdeal (MonoidalIdeal.le_def.mp hle _ hid)

/-- **André–Kahn Maximality**: `I ≠ ⊤ ↔ I ≤ negligibleIdeal C` when `IsSimpleRing (End (𝟙_ C))`. -/
theorem ne_top_iff_le_negligibleIdeal {I : MonoidalIdeal C} :
    I ≠ ⊤ ↔ I ≤ negligibleIdeal C := by
  rw [ne_eq, MonoidalIdeal.eq_top_iff_id_tensorUnit_mem,
    id_tensorUnit_notMem_iff_le_negligibleIdeal]

/-- When `End (𝟙_ C)` is a simple ring, `negligibleIdeal C` is a coatom of `MonoidalIdeal C`. -/
theorem isCoatom_negligibleIdeal : IsCoatom (negligibleIdeal C) :=
  ⟨negligibleIdeal_ne_top, fun _ hlt ↦
    by_contra fun hne ↦ not_le_of_gt hlt (ne_top_iff_le_negligibleIdeal.mp hne)⟩
end AndreKahnMaximality

section JannsenMain
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C]
  {F : Type*} [Field F] [Linear F C] [MonoidalLinear F C]

section CovariantObjectwise
variable (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[F] F) {X : C} {K : Type w₁} [Field K] [Algebra F K]
  {ι : Type w₂} [Fintype ι] {V : ι → Type w₃} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, Module F (V i)] [∀ i, IsScalarTower F K (V i)] [∀ i, FiniteDimensional K (V i)]
  {σ : ∀ i, End X →ₐ[F] Module.End K (V i)} {w : ι → K}

/-- Part (1a) of Jannsen's theorem: `FiniteDimensional F (End ((toNumericalQuotient C).obj X))`. -/
theorem finiteDimensional_end_numericalQuotient_of_realization
    (hτ : PaperLib.LinearMap.IsWeightedTraceRealization σ w (categoricalTraceLinearMap ε X)) :
    FiniteDimensional F (End ((toNumericalQuotient C).obj X)) := by
  have _ := hτ.finiteDimensional_quotient
  exact Module.Finite.equiv (numericalQuotientEndAlgEquiv ε X).symm.toLinearEquiv

/-- Part (1b) of Jannsen's theorem (Betti-squared dimension bound). -/
theorem finrank_end_numericalQuotient_le_sum_sq_of_realization
    (hτ : PaperLib.LinearMap.IsWeightedTraceRealization σ w (categoricalTraceLinearMap ε X)) :
    Module.finrank F (End ((toNumericalQuotient C).obj X)) ≤ ∑ i, (Module.finrank K (V i)) ^ 2 := by
  rw [(numericalQuotientEndAlgEquiv ε X).toLinearEquiv.finrank_eq]
  exact hτ.finrank_quotient_le_sum_sq

/-- Part (1c) of Jannsen's theorem: semisimplicity of `End ((toNumericalQuotient C).obj X)`. -/
theorem isSemisimpleRing_end_numericalQuotient_of_realization
    (hτ : PaperLib.LinearMap.IsWeightedTraceRealization σ w (categoricalTraceLinearMap ε X)) :
    IsSemisimpleRing (End ((toNumericalQuotient C).obj X)) := by
  have _ := hτ.isSemisimpleRing_quotient
  exact (numericalQuotientEndAlgEquiv ε X).symm.toRingEquiv.isSemisimpleRing
end CovariantObjectwise

/-- Contravariant objectwise Jannsen semisimplicity and Betti-squared bound for `(End X)ᵐᵒᵖ`. -/
theorem isSemisimpleRing_end_numericalQuotient_of_mulOpposite_realization
    (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[F] F) {X : C} {K : Type w₁} [Field K] [Algebra F K]
    {ι : Type w₂} [Fintype ι] {V : ι → Type w₃} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module F (V i)] [∀ i, IsScalarTower F K (V i)] [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, (End X)ᵐᵒᵖ →ₐ[F] Module.End K (V i)} {w : ι → K}
    (hτ : PaperLib.LinearMap.IsWeightedTraceRealization σ w
      (PaperLib.LinearMap.mulOpposite (categoricalTraceLinearMap ε X))) :
    FiniteDimensional F (End ((toNumericalQuotient C).obj X)) ∧
      Module.finrank F (End ((toNumericalQuotient C).obj X)) ≤ ∑ i, (Module.finrank K (V i)) ^ 2 ∧
      IsSemisimpleRing (End ((toNumericalQuotient C).obj X)) := by
  obtain ⟨_, _, hfinrank_q, hss_q⟩ := hτ.isSemisimpleRing_quotient_of_mulOpposite
  let e := numericalQuotientEndAlgEquiv ε X
  refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, ?_, e.symm.toRingEquiv.isSemisimpleRing⟩
  rw [e.toLinearEquiv.finrank_eq]; exact hfinrank_q

/-- Objectwise Jannsen semisimplicity phrased directly in terms of `ε : End (𝟙_ C) ≃ₐ[F] F`. -/
theorem isSemisimpleRing_end_numericalQuotient_of_algEquiv
    (ε : End (𝟙_ C) ≃ₐ[F] F) {X : C} {K : Type w₁} [Field K] [Algebra F K]
    {ι : Type w₂} [Fintype ι] {V : ι → Type w₃} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module F (V i)] [∀ i, IsScalarTower F K (V i)] [∀ i, FiniteDimensional K (V i)]
    (σ : ∀ i, End X →ₐ[F] Module.End K (V i)) (w : ι → K)
    (hτ : ∀ f : End X,
      algebraMap F K (ε (End.of (trace f.asHom))) = ∑ i, w i * LinearMap.trace K (V i) (σ i f)) :
    FiniteDimensional F (End ((toNumericalQuotient C).obj X)) ∧
      Module.finrank F (End ((toNumericalQuotient C).obj X)) ≤ ∑ i, (Module.finrank K (V i)) ^ 2 ∧
      IsSemisimpleRing (End ((toNumericalQuotient C).obj X)) := by
  let εL := scalarHomLinearEquivOfEndAlgEquiv ε
  have hreal : PaperLib.LinearMap.IsWeightedTraceRealization σ w (categoricalTraceLinearMap εL X) :=
    PaperLib.LinearMap.isWeightedTraceRealization_iff.mpr fun f ↦ by
      simpa only [categoricalTraceLinearMap_apply, εL, scalarHomLinearEquivOfEndAlgEquiv_apply]
        using hτ f
  exact ⟨finiteDimensional_end_numericalQuotient_of_realization εL hreal,
    finrank_end_numericalQuotient_le_sum_sq_of_realization εL hreal,
    isSemisimpleRing_end_numericalQuotient_of_realization εL hreal⟩

section UniversalRealizations
variable (ε : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[F] F)
  (hreal : ∀ X : C,
    ∃ (K : Type w₁) (_ : Field K) (_ : Algebra F K) (ι : Type w₂) (_ : Fintype ι)
      (V : ι → Type w₃) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module K (V i))
      (_ : ∀ i, Module F (V i)) (_ : ∀ i, IsScalarTower F K (V i))
      (_ : ∀ i, FiniteDimensional K (V i)) (σ : ∀ i, End X →ₐ[F] Module.End K (V i)) (w : ι → K),
      PaperLib.LinearMap.IsWeightedTraceRealization σ w (categoricalTraceLinearMap ε X))

include hreal in
/-- Under objectwise weighted trace realizations, `HasSemisimpleEnd (NumericalQuotient C)`. -/
theorem hasSemisimpleEnd_numericalQuotient : HasSemisimpleEnd (NumericalQuotient C) where
  isSemisimpleRing_end Q := by
    obtain ⟨X⟩ := Q; obtain ⟨K, _, _, ι, _, V, _, _, _, _, _, σ, w, hτ⟩ := hreal X
    exact isSemisimpleRing_end_numericalQuotient_of_realization ε hτ

include hreal in
/-- Objectwise trace realizations imply `HasSemisimpleEnd (PseudoAbelianNumericalQuotient C)`. -/
theorem hasSemisimpleEnd_pseudoAbelianNumericalQuotient :
    HasSemisimpleEnd (PseudoAbelianNumericalQuotient C) :=
  (hasSemisimpleEnd_karoubi_iff (NumericalQuotient C)).mpr
    (hasSemisimpleEnd_numericalQuotient ε hreal)

section WithFiniteBiproducts
variable [HasFiniteBiproducts C]

include hreal in
/-- Part (2a) of Jannsen's theorem: every morphism space `P ⟶ Q` in `NumericalQuotient C` is
finite-dimensional over `F`. -/
theorem finiteDimensional_hom_numericalQuotient (P Q : NumericalQuotient C) :
    FiniteDimensional F (P ⟶ Q) := by
  let _ : HasBinaryBiproducts (NumericalQuotient C) :=
    hasBinaryBiproducts_of_finite_biproducts (NumericalQuotient C)
  have hfd : ∀ R : NumericalQuotient C, FiniteDimensional F (End R) := fun ⟨X⟩ ↦ by
    obtain ⟨K, _, _, ι, _, V, _, _, _, _, _, σ, w, hτ⟩ := hreal X
    exact finiteDimensional_end_numericalQuotient_of_realization ε hτ
  have _ : FiniteDimensional F (End (P ⊞ Q)) := hfd (P ⊞ Q)
  let incl : (P ⟶ Q) →ₗ[F] End (P ⊞ Q) :=
    { toFun := fun f ↦ End.of (biprod.fst ≫ f ≫ biprod.inr)
      map_add' := fun _ _ ↦
        End.ext (by simp only [End.add_asHom, Preadditive.add_comp, Preadditive.comp_add])
      map_smul' := fun _ _ ↦ End.ext (by
        simp only [End.smul_asHom, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]) }
  refine Module.Finite.of_injective incl fun f g hfg ↦ ?_
  have hhom : (biprod.fst : P ⊞ Q ⟶ P) ≫ f ≫ (biprod.inr : Q ⟶ P ⊞ Q) =
      biprod.fst ≫ g ≫ biprod.inr := congrArg End.asHom hfg
  simpa only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd, Category.comp_id] using
    (biprod.inl ≫= hhom =≫ biprod.snd)

include hreal in
/-- Part (2b) of Jannsen's theorem: every morphism space `P ⟶ Q` in
`PseudoAbelianNumericalQuotient C` is finite-dimensional over `F`. -/
theorem finiteDimensional_hom_pseudoAbelianNumericalQuotient
    (P Q : PseudoAbelianNumericalQuotient C) : FiniteDimensional F (P ⟶ Q) := by
  have _ : FiniteDimensional F (P.X ⟶ Q.X) :=
    finiteDimensional_hom_numericalQuotient ε hreal P.X Q.X
  let incl : (P ⟶ Q) →ₗ[F] (P.X ⟶ Q.X) :=
    { toFun := Karoubi.inclusionHom P Q, map_add' := map_add _, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective incl fun _ _ h ↦ Karoubi.hom_ext_iff.mpr h

include hreal in
/-- Part (3a) of Jannsen's theorem: `PseudoAbelianNumericalQuotient C` is an abelian category. -/
@[instance_reducible] noncomputable def pseudoAbelianNumericalQuotientAbelian :
    Abelian (PseudoAbelianNumericalQuotient C) := by
  let _ : HasSemisimpleEnd (NumericalQuotient C) := hasSemisimpleEnd_numericalQuotient ε hreal
  exact karoubiAbelianOfHasSemisimpleEnd (NumericalQuotient C)

/-- Part (3b) of Jannsen's theorem: equipped with `pseudoAbelianNumericalQuotientAbelian ε hreal`,
`PseudoAbelianNumericalQuotient C` is a finite semisimple abelian category. -/
theorem isFiniteSemisimpleCategory_pseudoAbelianNumericalQuotient :
    let _ : Abelian (PseudoAbelianNumericalQuotient C) :=
      pseudoAbelianNumericalQuotientAbelian ε hreal
    IsFiniteSemisimpleCategory (PseudoAbelianNumericalQuotient C) := by
  let _ : HasSemisimpleEnd (NumericalQuotient C) := hasSemisimpleEnd_numericalQuotient ε hreal
  exact isFiniteSemisimpleCategory_karoubi (NumericalQuotient C)

include hreal in
/-- Existential compatibility form of Jannsen's theorem on `PseudoAbelianNumericalQuotient C`. -/
theorem exists_abelian_and_isFiniteSemisimpleCategory_pseudoAbelianNumericalQuotient :
    ∃ instA : Abelian (PseudoAbelianNumericalQuotient C),
      instA.toPreadditive = (inferInstance : Preadditive (PseudoAbelianNumericalQuotient C)) ∧
        @IsFiniteSemisimpleCategory (PseudoAbelianNumericalQuotient C) _ instA :=
  (hasSemisimpleEnd_iff_nonempty_abelian_and_isFiniteSemisimpleCategory
    (PseudoAbelianNumericalQuotient C)).mp (hasSemisimpleEnd_pseudoAbelianNumericalQuotient ε hreal)

include hreal in
/-- When `NumericalQuotient C` is already idempotent-complete, `NumericalQuotient C` itself is an
abelian category (`abelianOfIsVonNeumannRegular`). -/
@[instance_reducible] noncomputable def numericalQuotientAbelianOfIsIdempotentComplete
    [IsIdempotentComplete (NumericalQuotient C)] : Abelian (NumericalQuotient C) := by
  let _ : HasSemisimpleEnd (NumericalQuotient C) := hasSemisimpleEnd_numericalQuotient ε hreal
  let _ : HasBinaryBiproducts (NumericalQuotient C) :=
    hasBinaryBiproducts_of_finite_biproducts (NumericalQuotient C)
  let _ : IsVonNeumannRegularCategory (NumericalQuotient C) :=
    HasSemisimpleEnd.isVonNeumannRegularCategory
  exact abelianOfIsVonNeumannRegular (NumericalQuotient C)

include hreal in
/-- Existential compatibility form on an idempotent-complete `NumericalQuotient C`. -/
theorem exists_abelian_and_isFiniteSemisimpleCategory_numericalQuotient
    [IsIdempotentComplete (NumericalQuotient C)] :
    ∃ instA : Abelian (NumericalQuotient C),
      instA.toPreadditive = (inferInstance : Preadditive (NumericalQuotient C)) ∧
        @IsFiniteSemisimpleCategory (NumericalQuotient C) _ instA :=
  (hasSemisimpleEnd_iff_nonempty_abelian_and_isFiniteSemisimpleCategory
    (NumericalQuotient C)).mp (hasSemisimpleEnd_numericalQuotient ε hreal)

end WithFiniteBiproducts
end UniversalRealizations

section AlgEquivMain
variable [HasFiniteBiproducts C]

/-- **Jannsen's Semisimplicity Theorem for Pure Numerical Motives** (`End (𝟙_ C) ≃ₐ[F] F` form). -/
theorem jannsen_semisimplicity_of_algEquiv (ε : End (𝟙_ C) ≃ₐ[F] F)
    (hreal : ∀ X : C,
      ∃ (K : Type w₁) (_ : Field K) (_ : Algebra F K) (ι : Type w₂) (_ : Fintype ι)
        (V : ι → Type w₃) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module K (V i))
        (_ : ∀ i, Module F (V i)) (_ : ∀ i, IsScalarTower F K (V i))
        (_ : ∀ i, FiniteDimensional K (V i)) (σ : ∀ i, End X →ₐ[F] Module.End K (V i)) (w : ι → K),
        ∀ f : End X,
          algebraMap F K (ε (End.of (trace f.asHom))) =
            ∑ i, w i * LinearMap.trace K (V i) (σ i f)) :
    (∀ P Q : NumericalQuotient C, FiniteDimensional F (P ⟶ Q)) ∧
      (∀ P Q : PseudoAbelianNumericalQuotient C, FiniteDimensional F (P ⟶ Q)) ∧
      (∃ instA : Abelian (PseudoAbelianNumericalQuotient C),
        instA.toPreadditive = (inferInstance : Preadditive (PseudoAbelianNumericalQuotient C)) ∧
          @IsFiniteSemisimpleCategory (PseudoAbelianNumericalQuotient C) _ instA) ∧
      (IsIdempotentComplete (NumericalQuotient C) →
        ∃ instA : Abelian (NumericalQuotient C),
          instA.toPreadditive = (inferInstance : Preadditive (NumericalQuotient C)) ∧
            @IsFiniteSemisimpleCategory (NumericalQuotient C) _ instA) := by
  let εL := scalarHomLinearEquivOfEndAlgEquiv ε
  have hreal' : ∀ X : C,
      ∃ (K : Type w₁) (_ : Field K) (_ : Algebra F K) (ι : Type w₂) (_ : Fintype ι)
        (V : ι → Type w₃) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module K (V i))
        (_ : ∀ i, Module F (V i)) (_ : ∀ i, IsScalarTower F K (V i))
        (_ : ∀ i, FiniteDimensional K (V i)) (σ : ∀ i, End X →ₐ[F] Module.End K (V i)) (w : ι → K),
        PaperLib.LinearMap.IsWeightedTraceRealization σ w (categoricalTraceLinearMap εL X) :=
          fun X ↦ by
    obtain ⟨K, hK, hAK, ι, hι, V, hAG, hMK, hMF, hST, hFD, σ, w, hτ⟩ := hreal X
    exact ⟨K, hK, hAK, ι, hι, V, hAG, hMK, hMF, hST, hFD, σ, w,
      PaperLib.LinearMap.isWeightedTraceRealization_iff.mpr fun f ↦ by
        simpa only [categoricalTraceLinearMap_apply, εL, scalarHomLinearEquivOfEndAlgEquiv_apply]
          using hτ f⟩
  exact ⟨finiteDimensional_hom_numericalQuotient εL hreal',
    finiteDimensional_hom_pseudoAbelianNumericalQuotient εL hreal',
    exists_abelian_and_isFiniteSemisimpleCategory_pseudoAbelianNumericalQuotient εL hreal',
    fun hIC ↦ @exists_abelian_and_isFiniteSemisimpleCategory_numericalQuotient C _ _ _ _ _ _ _
      F _ _ _ εL hreal' _ hIC⟩
end AlgEquivMain
end JannsenMain

section ConcreteWitnesses
private noncomputable def unitEndAlgEquivOfSurjective {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] {K : Type*} [Field K] [Linear K C] [Nontrivial (End (𝟙_ C))]
    (hsurj : Function.Surjective (algebraMap K (End (𝟙_ C)))) : End (𝟙_ C) ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (End (𝟙_ C))) (by
    rw [show ⇑(Algebra.ofId K (End (𝟙_ C))) = algebraMap K (End (𝟙_ C)) from
      funext (Algebra.ofId_apply _)]
    exact ⟨(algebraMap K (End (𝟙_ C))).injective, hsurj⟩)).symm

/-- On `FGModuleCat.{0} ℚ`, `negligibleIdeal (FGModuleCat.{0} ℚ) = ⊥`. -/
theorem negligibleIdeal_fgModuleCatRat_eq_bot : negligibleIdeal (FGModuleCat.{0} ℚ) = ⊥ := by
  ext X Y f; rw [mem_negligibleIdeal_iff, MonoidalIdeal.mem_bot]
  refine ⟨fun hf ↦ ?_, fun hf _ ↦ by rw [hf, zero_comp, trace_zero]⟩
  classical
  let bX := Module.Basis.ofVectorSpace ℚ X; let bY := Module.Basis.ofVectorSpace ℚ Y
  apply FGModuleCat.hom_ext; change f.hom.hom = 0; refine bX.ext fun i ↦ bY.repr.injective ?_
  rw [LinearMap.zero_apply, map_zero]; ext j; rw [zero_apply]
  let gLin : Y →ₗ[ℚ] X := LinearMap.toSpanSingleton ℚ X (bX i) ∘ₗ bY.coord j
  have htr := congrArg (fun u : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) ↦
    u.hom.hom (1 : ℚ)) (hf (FGModuleCat.ofHom gLin))
  rw [FGModuleCat.trace_hom_hom_one, FGModuleCat.hom_hom_comp] at htr
  change LinearMap.trace ℚ X (gLin ∘ₗ f.hom.hom) = 0 at htr
  rw [LinearMap.trace_eq_matrix_trace ℚ bX, Matrix.trace] at htr
  have hmat : ∀ k, (LinearMap.toMatrix bX bX (gLin ∘ₗ f.hom.hom)).diag k =
      if k = i then bY.repr (f.hom.hom (bX i)) j else 0 := fun k ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp only [gLin, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      Module.Basis.coord_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hki : k = i; · subst hki; simp
    · simp [hki]
  simp_rw [hmat] at htr; simpa using htr

private noncomputable def fgModuleCatUnitEndAlgEquiv (K : Type*) [Field K] :
    End (𝟙_ (FGModuleCat K)) ≃ₐ[K] K :=
  have _ : Nontrivial (End (𝟙_ (FGModuleCat K))) := ⟨1, 0, fun h ↦
    one_ne_zero (congrArg (fun f : End (𝟙_ (FGModuleCat K)) ↦ f.asHom.hom.hom (1 : K)) h)⟩
  unitEndAlgEquivOfSurjective fun f ↦ ⟨f.asHom.hom.hom (1 : K),
    End.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun (x : K) ↦ by
      have hx : x = x • (1 : K) := (mul_one x).symm
      conv_rhs => rw [hx, map_smul]
      exact mul_comm _ _⟩

/-- On `FGModuleCat.{0} ℚ`, `negligibleIdeal (FGModuleCat.{0} ℚ) < ⊤`. -/
theorem negligibleIdeal_fgModuleCatRat_lt_top : negligibleIdeal (FGModuleCat.{0} ℚ) < ⊤ := by
  have _ : IsSimpleRing (End (𝟙_ (FGModuleCat.{0} ℚ))) :=
    IsSimpleRing.of_ringEquiv (fgModuleCatUnitEndAlgEquiv ℚ).symm.toRingEquiv inferInstance
  exact lt_top_iff_ne_top.mpr negligibleIdeal_ne_top

private abbrev RepZMod2 : Type 1 := FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))

private noncomputable def fdRepUnitEndAlgEquiv (k G : Type*) [Field k] [Group G] :
    End (𝟙_ (FDRep k G)) ≃ₐ[k] k :=
  have _ : Nontrivial (End (𝟙_ (FDRep k G))) := ⟨1, 0, fun h ↦
    one_ne_zero (congrArg (fun f : End (𝟙_ (FDRep k G)) ↦ f.asHom.hom.hom.hom (1 : k)) h)⟩
  unitEndAlgEquivOfSurjective fun f ↦ ⟨f.asHom.hom.hom.hom (1 : k),
    End.ext <| Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun (x : k) ↦ by
      have hx : x = x • (1 : k) := (mul_one x).symm
      conv_rhs => rw [hx, map_smul]
      exact mul_comm _ _⟩

/-- `FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))` is a nontrivial category. -/
scoped instance instNontrivialFDRepZMod2 :
    Nontrivial (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))) := by
  let Z : RepZMod2 := FDRep.of (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) PUnit.{1})
  let U : RepZMod2 := FDRep.of (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
  refine ⟨Z, U, fun h ↦ ?_⟩
  have hzero : IsZero Z :=
    ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ Action.Hom.ext (FGModuleCat.hom_ext
      (LinearMap.ext fun x ↦ Subsingleton.elim x 0 ▸ map_zero f.hom.hom.hom))⟩⟩,
     fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ Action.Hom.ext (FGModuleCat.hom_ext
      (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))⟩⟩⟩
  rw [h] at hzero
  exact one_ne_zero (congrArg (fun f : U ⟶ U ↦ f.hom.hom.hom 1) (hzero.eq_of_src (𝟙 U) 0))

private def regSwap : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  { toFun := fun v i ↦ v (1 - i), map_add' := fun _ _ ↦ by ext; simp,
    map_smul' := fun _ _ ↦ by ext; simp }

private def regRepZMod2 :
    Representation (ZMod 2) (Multiplicative (ZMod 2)) (Fin 2 → ZMod 2) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else regSwap
  map_one' := by simp [toAdd_one]
  map_mul' g h := by
    have hsq : regSwap * regSwap = 1 := by ext v i; fin_cases v <;> fin_cases i <;> rfl
    rw [toAdd_mul]
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (Multiplicative.toAdd g) with hg | hg <;>
      rcases h2 (Multiplicative.toAdd h) with hh | hh <;>
      simp [hg, hh, CharTwo.add_self_eq_zero, hsq]

private def nilEndRegZMod2 : FDRep.of regRepZMod2 ⟶ FDRep.of regRepZMod2 where
  hom := FGModuleCat.ofHom (1 + regSwap)
  comm g := by
    apply FGModuleCat.hom_ext; change (1 + regSwap) * regRepZMod2 g = regRepZMod2 g * (1 + regSwap)
    dsimp only [regRepZMod2, MonoidHom.coe_mk, OneHom.coe_mk]; split_ifs <;> simp [add_mul, mul_add]

private lemma nilEndRegZMod2_ne_zero : nilEndRegZMod2 ≠ 0 := fun h0 ↦ by
  have hv := congrFun (congrArg (fun φ : FDRep.of regRepZMod2 ⟶ FDRep.of regRepZMod2 ↦
    φ.hom.hom.hom (Pi.single 0 1)) h0) 0
  change ((1 + regSwap) (Pi.single 0 1)) 0 = 0 at hv; simp [regSwap] at hv

private lemma nilEndRegZMod2_mem_negligibleIdeal :
    nilEndRegZMod2 ∈
      (negligibleIdeal RepZMod2).hom (FDRep.of regRepZMod2) (FDRep.of regRepZMod2) :=
  mem_negligibleIdeal_iff.mpr fun g ↦ by
    rw [FDRep.trace_eq_smul, Action.comp_hom, FGModuleCat.hom_hom_comp]
    have hswap : g.hom.hom.hom ∘ₗ regSwap = regSwap ∘ₗ g.hom.hom.hom := by
      simpa [regRepZMod2] using FDRep.hom_hom_hom_comm g (Multiplicative.ofAdd (1 : ZMod 2))
    have htr : LinearMap.trace (ZMod 2) (Fin 2 → ZMod 2)
        (g.hom.hom.hom ∘ₗ nilEndRegZMod2.hom.hom.hom) = 0 := by
      rw [LinearMap.trace_eq_matrix_trace (ZMod 2) (Pi.basisFun (ZMod 2) (Fin 2)),
        Matrix.trace, Fin.sum_univ_two]
      have h10 : regSwap (Pi.single 0 1) = Pi.single 1 1 := by ext i; fin_cases i <;> rfl
      have h01 : regSwap (Pi.single 1 1) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
      have hswap_g : g.hom.hom.hom (Pi.single 1 1) = regSwap (g.hom.hom.hom (Pi.single 0 1)) := by
        rw [← h10]; exact LinearMap.congr_fun hswap (Pi.single 0 1)
      change (g.hom.hom.hom (Pi.single 0 1 + regSwap (Pi.single 0 1))) 0 +
        (g.hom.hom.hom (Pi.single 1 1 + regSwap (Pi.single 1 1))) 1 = 0
      rw [h10, h01, map_add, map_add, hswap_g]
      have hs0 : regSwap (g.hom.hom.hom (Pi.single 0 1)) 0 = g.hom.hom.hom (Pi.single 0 1) 1 := rfl
      have hs1 : regSwap (g.hom.hom.hom (Pi.single 0 1)) 1 = g.hom.hom.hom (Pi.single 0 1) 0 := rfl
      simp only [Pi.add_apply, hs0, hs1]
      rw [add_comm (g.hom.hom.hom (Pi.single 0 1) 0) (g.hom.hom.hom (Pi.single 0 1) 1)]
      exact CharTwo.add_self_eq_zero _
    change LinearMap.trace (ZMod 2) (Fin 2 → ZMod 2)
      (g.hom.hom.hom ∘ₗ nilEndRegZMod2.hom.hom.hom) • 𝟙 (𝟙_ RepZMod2) = 0
    rw [htr, zero_smul]

/-- `FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))` fails `HasSemisimpleEnd`. -/
theorem not_hasSemisimpleEnd_fdRepZMod2 :
    ¬ HasSemisimpleEnd (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))) := fun hss ↦ by
  let _ : HasSemisimpleEnd RepZMod2 := hss
  obtain ⟨y, hy⟩ := TauCeti.IsVonNeumannRegularRing.exists_mul_mul_eq_self (End.of nilEndRegZMod2)
  have hswap : y.asHom.hom.hom.hom ∘ₗ regSwap = regSwap ∘ₗ y.asHom.hom.hom.hom := by
    simpa [regRepZMod2] using FDRep.hom_hom_hom_comm y.asHom (Multiplicative.ofAdd (1 : ZMod 2))
  have hcomm : (y.asHom.hom.hom.hom : Module.End (ZMod 2) (Fin 2 → ZMod 2)) * (1 + regSwap) =
      (1 + regSwap) * y.asHom.hom.hom.hom := by
    have hswap' : (y.asHom.hom.hom.hom : Module.End (ZMod 2) (Fin 2 → ZMod 2)) * regSwap =
        regSwap * y.asHom.hom.hom.hom := hswap
    rw [mul_add, add_mul, mul_one, one_mul, hswap']
  have hy_hom : nilEndRegZMod2 ≫ y.asHom ≫ nilEndRegZMod2 = nilEndRegZMod2 := by
    simpa only [End.mul_asHom, Category.assoc] using congrArg End.asHom hy
  have hlin : (1 + regSwap) * (y.asHom.hom.hom.hom * (1 + regSwap)) = 1 + regSwap :=
    congrArg (fun φ : FDRep.of regRepZMod2 ⟶ FDRep.of regRepZMod2 ↦ φ.hom.hom.hom) hy_hom
  have h0 : (1 + regSwap) * (1 + regSwap) = 0 := by ext v i; fin_cases v <;> fin_cases i <;> decide
  have hnil : nilEndRegZMod2.hom.hom.hom = 0 := by
    change (1 + regSwap) = 0; rw [← hlin, hcomm, ← mul_assoc, h0, zero_mul]
  exact nilEndRegZMod2_ne_zero (Action.Hom.ext (FGModuleCat.hom_ext hnil))

/-- In `FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))`, `⊥ < negligibleIdeal _`. -/
theorem bot_lt_negligibleIdeal_fdRepZMod2 :
    ⊥ < negligibleIdeal (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))) :=
  bot_lt_iff_ne_bot.mpr fun hbot ↦ nilEndRegZMod2_ne_zero <| by
    have hmem := nilEndRegZMod2_mem_negligibleIdeal; rwa [hbot, MonoidalIdeal.mem_bot] at hmem

/-- In `FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))`, `negligibleIdeal _ < ⊤`. -/
theorem negligibleIdeal_fdRepZMod2_lt_top :
    negligibleIdeal (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))) < ⊤ := by
  have _ : IsSimpleRing (End (𝟙_ RepZMod2)) := IsSimpleRing.of_ringEquiv
    (fdRepUnitEndAlgEquiv (ZMod 2) (Multiplicative (ZMod 2))).symm.toRingEquiv inferInstance
  exact lt_top_iff_ne_top.mpr negligibleIdeal_ne_top

private lemma fdRepZMod2_forall_realization (X : RepZMod2) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K) (ι : Type) (_ : Fintype ι)
      (V : ι → Type) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module K (V i))
      (_ : ∀ i, Module (ZMod 2) (V i)) (_ : ∀ i, IsScalarTower (ZMod 2) K (V i))
      (_ : ∀ i, FiniteDimensional K (V i)) (σ : ∀ i, End X →ₐ[ZMod 2] Module.End K (V i))
      (w : ι → K), PaperLib.LinearMap.IsWeightedTraceRealization σ w (categoricalTraceLinearMap
        (scalarHomLinearEquivOfEndAlgEquiv
          (fdRepUnitEndAlgEquiv (ZMod 2) (Multiplicative (ZMod 2)))) X) :=
  let forgetAlgHom : End X →ₐ[ZMod 2] Module.End (ZMod 2) X :=
    { toFun := fun f ↦ f.asHom.hom.hom.hom, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ by
        ext
        simp [Algebra.algebraMap_eq_smul_one] }
  ⟨ZMod 2, inferInstance, inferInstance, Fin 1, inferInstance, fun _ ↦ X,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ forgetAlgHom, fun _ ↦ 1,
    PaperLib.LinearMap.isWeightedTraceRealization_iff.mpr fun f ↦ by
      rw [Fin.sum_univ_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply,
        categoricalTraceLinearMap_apply, scalarHomLinearEquivOfEndAlgEquiv_apply,
        FDRep.trace_eq_smul, End.of_smul, End.of_id, map_smul, map_one, smul_eq_mul, mul_one]
      rfl⟩

/-- Applying Jannsen's theorem via the $1$-degree forgetful realization into `Module.End (ZMod 2) V`
makes `PseudoAbelianNumericalQuotient (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2)))` abelian. -/
@[instance_reducible] noncomputable def pseudoAbelianNumericalQuotientFDRepZMod2Abelian :
    Abelian (PseudoAbelianNumericalQuotient (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2)))) := by
  let _ : HasFiniteBiproducts RepZMod2 := Abelian.hasFiniteBiproducts
  exact pseudoAbelianNumericalQuotientAbelian
    (scalarHomLinearEquivOfEndAlgEquiv (fdRepUnitEndAlgEquiv (ZMod 2) (Multiplicative (ZMod 2))))
    fdRepZMod2_forall_realization

/-- Equipped with `pseudoAbelianNumericalQuotientFDRepZMod2Abelian`,
`PseudoAbelianNumericalQuotient (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2)))` is finite
semisimple. -/
theorem isFiniteSemisimpleCategory_pseudoAbelianNumericalQuotient_fdRepZMod2 :
    let _ : Abelian
      (PseudoAbelianNumericalQuotient (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2)))) :=
      pseudoAbelianNumericalQuotientFDRepZMod2Abelian
    IsFiniteSemisimpleCategory
      (PseudoAbelianNumericalQuotient (FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2)))) := by
  let _ : HasFiniteBiproducts RepZMod2 := Abelian.hasFiniteBiproducts
  exact isFiniteSemisimpleCategory_pseudoAbelianNumericalQuotient
    (scalarHomLinearEquivOfEndAlgEquiv (fdRepUnitEndAlgEquiv (ZMod 2) (Multiplicative (ZMod 2))))
    fdRepZMod2_forall_realization
end ConcreteWitnesses
end PaperLib.CategoryTheory
end
