module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.CategoryTheory.AlmostSplit.Basic
public import TauCeti.CategoryTheory.AlmostSplit.Irreducible.Basic
public import TauCeti.CategoryTheory.AlmostSplit.Irreducible.Criterion
public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Opposite
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.CategoryTheory.AlmostSplit.Completion
import TauCeti.CategoryTheory.AlmostSplit.Equivalence
import TauCeti.CategoryTheory.AlmostSplit.Minimal
import TauCeti.CategoryTheory.Minimal

/-!
# Right and Left Minimal Morphisms, Minimal Decompositions, and Sink/Source Morphisms

This module develops right and left minimal morphisms, minimal-version direct-summand
decompositions, and sink and source morphisms (minimal right and left almost split morphisms),
connecting them to categorical Jacobson radicals, Krull–Schmidt categories, irreducible morphisms,
and almost-split sequences. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.IsRightMinimal`, `PaperLib.CategoryTheory.IsLeftMinimal`: right and
  left minimal morphisms in an arbitrary category.
- `PaperLib.CategoryTheory.IsSinkMorphism`, `PaperLib.CategoryTheory.IsSourceMorphism`: sink and
  source morphisms (minimal right and left almost split morphisms).

## Main results

- `PaperLib.CategoryTheory.isRightMinimal_op_iff`,
  `PaperLib.CategoryTheory.isLeftMinimal_op_iff`,
  `PaperLib.CategoryTheory.IsRightMinimal.of_mono`,
  `PaperLib.CategoryTheory.IsLeftMinimal.of_epi`,
  `PaperLib.CategoryTheory.Functor.isRightMinimal_map_iff`,
  `PaperLib.CategoryTheory.Functor.isLeftMinimal_map_iff`: opposite duality, monomorphism/
  epimorphism criteria, zero specializations, cancellation, and functoriality.
- `PaperLib.CategoryTheory.isRightMinimal_iff_mem_jacobsonRadical`,
  `PaperLib.CategoryTheory.isLeftMinimal_iff_mem_jacobsonRadical`,
  `PaperLib.CategoryTheory.isRightMinimal_iff_forall_isSplitMono`,
  `PaperLib.CategoryTheory.isLeftMinimal_iff_forall_isSplitEpi`: Jacobson radical and split-summand
  characterizations of minimality.
- `PaperLib.CategoryTheory.exists_iso_of_iso_biprod_isRightMinimal`,
  `PaperLib.CategoryTheory.exists_iso_of_iso_biprod_isLeftMinimal`,
  `PaperLib.CategoryTheory.exists_iso_biprod_isRightMinimal`,
  `PaperLib.CategoryTheory.exists_iso_biprod_isLeftMinimal`: uniqueness and Krull–Schmidt existence
  of Miyashita–Auslander–Smalø minimal-version decompositions.
- `PaperLib.CategoryTheory.IsSinkMorphism.isIso_of_comp_eq`,
  `PaperLib.CategoryTheory.IsSinkMorphism.exists_iso`,
  `PaperLib.CategoryTheory.IsSourceMorphism.isIso_of_comp_eq`,
  `PaperLib.CategoryTheory.IsSourceMorphism.exists_iso`,
  `PaperLib.CategoryTheory.ShortComplex.IsAlmostSplit.isSinkMorphism_g`,
  `PaperLib.CategoryTheory.ShortComplex.IsAlmostSplit.isSourceMorphism_f`,
  `PaperLib.CategoryTheory.ShortComplex.IsAlmostSplit.exists_iso_τ₁_eq`,
  `PaperLib.CategoryTheory.exists_isSinkMorphism_iff_exists_isRightAlmostSplit`,
  `PaperLib.CategoryTheory.exists_isSourceMorphism_iff_exists_isLeftAlmostSplit`: rigidity,
  uniqueness, universal retract factorization, almost-split sequence bridges, left-end uniqueness,
  and Krull–Schmidt existence equivalences.

## References

- M. Auslander and I. Reiten, *Representation theory of Artin algebras. III. Almost split
  sequences*, Comm. Algebra **3** (1975), 239–294, `doi:10.1080/00927877508822046`.
- M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, J. Algebra **69**
  (1981), 426–454, `doi:10.1016/0021-8693(81)90214-3`.
- M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623608`.
- H. Krause and M. Saorín, *On minimal approximations of modules*, Contemp. Math. **229** (1998),
  227–236, `doi:10.1090/conm/229/03321`.
- H. Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  `doi:10.1017/9781108979108`.
* Raymundo Bautista Ramos, Verónica Cifuentes Vargas, *On the Auslander-Reiten quiver for the
  category of representations of partially ordered sets with an involution*, arXiv:2207.05311
  (2022) (source licensed under CC BY 4.0).

## Tags

minimal morphism, right minimal, left minimal, sink morphism, source morphism, Krull-Schmidt,
almost split sequence
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
universe v v' u u'

namespace PaperLib.CategoryTheory
/-! ### Right and left minimal morphisms -/
section Basic
variable {C : Type u} [Category.{v} C]

/-- A morphism `f : X ⟶ Y` is **right minimal** if every endomorphism `u : X ⟶ X` satisfying
`u ≫ f = f` is an isomorphism. -/
@[expose]
def IsRightMinimal {X Y : C} (f : X ⟶ Y) : Prop := ∀ ⦃u : X ⟶ X⦄, u ≫ f = f → IsIso u

/-- Propositional unfolding of `IsRightMinimal f`. -/
theorem isRightMinimal_def {X Y : C} (f : X ⟶ Y) :
    IsRightMinimal f = (∀ ⦃u : X ⟶ X⦄, u ≫ f = f → IsIso u) := rfl

/-- Characterization of `IsRightMinimal f` via endomorphisms fixing `f` on the left. -/
@[grind =] theorem isRightMinimal_iff {X Y : C} {f : X ⟶ Y} :
    IsRightMinimal f ↔ ∀ ⦃u : X ⟶ X⦄, u ≫ f = f → IsIso u := Iff.rfl

/-- An endomorphism `u : X ⟶ X` satisfying `u ≫ f = f` for a right minimal `f` is invertible. -/
theorem IsRightMinimal.isIso_of_comp_eq {X Y : C} {f : X ⟶ Y} (hf : IsRightMinimal f)
    {u : X ⟶ X} (hu : u ≫ f = f) : IsIso u := hf hu

/-- A morphism `f : X ⟶ Y` is **left minimal** if every endomorphism `u : Y ⟶ Y` satisfying
`f ≫ u = f` is an isomorphism. -/
@[expose]
def IsLeftMinimal {X Y : C} (f : X ⟶ Y) : Prop := ∀ ⦃u : Y ⟶ Y⦄, f ≫ u = f → IsIso u

/-- Propositional unfolding of `IsLeftMinimal f`. -/
theorem isLeftMinimal_def {X Y : C} (f : X ⟶ Y) :
    IsLeftMinimal f = (∀ ⦃u : Y ⟶ Y⦄, f ≫ u = f → IsIso u) := rfl

/-- Characterization of `IsLeftMinimal f` via endomorphisms fixing `f` on the right. -/
@[grind =] theorem isLeftMinimal_iff {X Y : C} {f : X ⟶ Y} :
    IsLeftMinimal f ↔ ∀ ⦃u : Y ⟶ Y⦄, f ≫ u = f → IsIso u := Iff.rfl

/-- An endomorphism `u : Y ⟶ Y` satisfying `f ≫ u = f` for a left minimal `f` is invertible. -/
theorem IsLeftMinimal.isIso_of_comp_eq {X Y : C} {f : X ⟶ Y} (hf : IsLeftMinimal f)
    {u : Y ⟶ Y} (hu : f ≫ u = f) : IsIso u := hf hu

/-- Opposite duality: `f.op` is right minimal in `Cᵒᵖ` iff `f` is left minimal in `C`. -/
@[simp] theorem isRightMinimal_op_iff {X Y : C} {f : X ⟶ Y} :
    IsRightMinimal f.op ↔ IsLeftMinimal f := by
  refine ⟨fun hf u hu ↦ ?_, fun hf u hu ↦ ?_⟩
  · have : IsIso u.op := hf (Quiver.Hom.unop_inj (by simpa using hu))
    exact isIso_of_op u
  · have : IsIso u.unop := hf (Quiver.Hom.op_inj (by simpa using hu))
    exact (isIso_unop_iff u).mp inferInstance

/-- Opposite duality: `f.op` is left minimal in `Cᵒᵖ` iff `f` is right minimal in `C`. -/
@[simp] theorem isLeftMinimal_op_iff {X Y : C} {f : X ⟶ Y} :
    IsLeftMinimal f.op ↔ IsRightMinimal f := by
  refine ⟨fun hf u hu ↦ ?_, fun hf u hu ↦ ?_⟩
  · have : IsIso u.op := hf (Quiver.Hom.unop_inj (by simpa using hu))
    exact isIso_of_op u
  · have : IsIso u.unop := hf (Quiver.Hom.op_inj (by simpa using hu))
    exact (isIso_unop_iff u).mp inferInstance

/-- Opposite duality: `f.unop` is right minimal in `C` iff `f` is left minimal in `Cᵒᵖ`. -/
@[simp] theorem isRightMinimal_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsRightMinimal f.unop ↔ IsLeftMinimal f := by
  rw [← isLeftMinimal_op_iff, Quiver.Hom.op_unop]

/-- Opposite duality: `f.unop` is left minimal in `C` iff `f` is right minimal in `Cᵒᵖ`. -/
@[simp] theorem isLeftMinimal_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsLeftMinimal f.unop ↔ IsRightMinimal f := by
  rw [← isRightMinimal_op_iff, Quiver.Hom.op_unop]

/-- Every monomorphism is right minimal. -/
theorem IsRightMinimal.of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : IsRightMinimal f := fun u hu ↦ by
  have : u = 𝟙 X := (cancel_mono f).mp (hu.trans (Category.id_comp f).symm)
  rw [this]; infer_instance

/-- Every epimorphism is left minimal. -/
theorem IsLeftMinimal.of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsLeftMinimal f := fun u hu ↦ by
  have : u = 𝟙 Y := (cancel_epi f).mp (hu.trans (Category.comp_id f).symm)
  rw [this]; infer_instance

/-- Every isomorphism is right minimal. -/
theorem isRightMinimal_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsRightMinimal f := .of_mono f

/-- Every isomorphism is left minimal. -/
theorem isLeftMinimal_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsLeftMinimal f := .of_epi f

/-- Every identity morphism is right minimal. -/
@[simp] theorem isRightMinimal_id (X : C) : IsRightMinimal (𝟙 X) := isRightMinimal_of_isIso (𝟙 X)

/-- Every identity morphism is left minimal. -/
@[simp] theorem isLeftMinimal_id (X : C) : IsLeftMinimal (𝟙 X) := isLeftMinimal_of_isIso (𝟙 X)

/-- Right minimality is preserved by postcomposing with an isomorphism of the target. -/
theorem IsRightMinimal.comp_iso {X Y Y' : C} {f : X ⟶ Y} (hf : IsRightMinimal f)
    (g : Y ⟶ Y') [IsIso g] : IsRightMinimal (f ≫ g) :=
  fun _ hu ↦ hf ((cancel_mono g).mp (by simpa [Category.assoc] using hu))

/-- Right minimality is preserved by precomposing with an isomorphism of the source. -/
theorem IsRightMinimal.iso_comp {X' X Y : C} {f : X ⟶ Y} (hf : IsRightMinimal f)
    (g : X' ⟶ X) [IsIso g] : IsRightMinimal (g ≫ f) := by
  intro u hu
  have : IsIso (inv g ≫ u ≫ g) := hf (by simp [Category.assoc, hu])
  have hueq : u = g ≫ (inv g ≫ u ≫ g) ≫ inv g := by simp
  rw [hueq]; infer_instance

/-- Left minimality is preserved by precomposing with an isomorphism of the source. -/
theorem IsLeftMinimal.iso_comp {X' X Y : C} {f : X ⟶ Y} (hf : IsLeftMinimal f)
    (g : X' ⟶ X) [IsIso g] : IsLeftMinimal (g ≫ f) := by
  rw [← isRightMinimal_op_iff, op_comp]; exact (isRightMinimal_op_iff.mpr hf).comp_iso g.op

/-- Left minimality is preserved by postcomposing with an isomorphism of the target. -/
theorem IsLeftMinimal.comp_iso {X Y Y' : C} {f : X ⟶ Y} (hf : IsLeftMinimal f)
    (g : Y ⟶ Y') [IsIso g] : IsLeftMinimal (f ≫ g) := by
  rw [← isRightMinimal_op_iff, op_comp]; exact (isRightMinimal_op_iff.mpr hf).iso_comp g.op

/-- Postcomposing with a target isomorphism preserves and reflects right minimality. -/
@[simp] theorem isRightMinimal_comp_iso_iff {X Y Y' : C} {f : X ⟶ Y} (g : Y ⟶ Y') [IsIso g] :
    IsRightMinimal (f ≫ g) ↔ IsRightMinimal f :=
  ⟨fun hf ↦ by simpa using hf.comp_iso (inv g), fun hf ↦ hf.comp_iso g⟩

/-- Precomposing with a source isomorphism preserves and reflects right minimality. -/
@[simp] theorem isRightMinimal_iso_comp_iff {X' X Y : C} {f : X ⟶ Y} (g : X' ⟶ X) [IsIso g] :
    IsRightMinimal (g ≫ f) ↔ IsRightMinimal f :=
  ⟨fun hf ↦ by simpa using hf.iso_comp (inv g), fun hf ↦ hf.iso_comp g⟩

/-- Postcomposing with a target isomorphism preserves and reflects left minimality. -/
@[simp] theorem isLeftMinimal_comp_iso_iff {X Y Y' : C} {f : X ⟶ Y} (g : Y ⟶ Y') [IsIso g] :
    IsLeftMinimal (f ≫ g) ↔ IsLeftMinimal f :=
  ⟨fun hf ↦ by simpa using hf.comp_iso (inv g), fun hf ↦ hf.comp_iso g⟩

/-- Precomposing with a source isomorphism preserves and reflects left minimality. -/
@[simp] theorem isLeftMinimal_iso_comp_iff {X' X Y : C} {f : X ⟶ Y} (g : X' ⟶ X) [IsIso g] :
    IsLeftMinimal (g ≫ f) ↔ IsLeftMinimal f :=
  ⟨fun hf ↦ by simpa using hf.iso_comp (inv g), fun hf ↦ hf.iso_comp g⟩

/-- Right minimality of a composite implies right minimality of its first factor. -/
theorem IsRightMinimal.of_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsRightMinimal (f ≫ g)) : IsRightMinimal f := fun _ hu ↦ h (by rw [← Category.assoc, hu])

/-- Left minimality of a composite implies left minimality of its second factor. -/
theorem IsLeftMinimal.of_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsLeftMinimal (f ≫ g)) : IsLeftMinimal g := fun _ hu ↦ h (by rw [Category.assoc, hu])

/-- Postcomposing with a monomorphism preserves and reflects right minimality. -/
theorem isRightMinimal_comp_iff_of_mono {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} [Mono g] :
    IsRightMinimal (f ≫ g) ↔ IsRightMinimal f :=
  ⟨.of_comp, fun hf _ hu ↦ hf ((cancel_mono g).mp (by simpa [Category.assoc] using hu))⟩

/-- Precomposing with an epimorphism preserves and reflects left minimality. -/
theorem isLeftMinimal_comp_iff_of_epi {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} [Epi f] :
    IsLeftMinimal (f ≫ g) ↔ IsLeftMinimal g :=
  ⟨.of_comp, fun hg _ hu ↦ hg ((cancel_epi f).mp (by simpa [← Category.assoc] using hu))⟩
end Basic

section ZeroMorphisms
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A zero morphism `0 : X ⟶ Y` is right minimal if and only if `X` is a zero object. -/
@[simp, grind =] theorem isRightMinimal_zero_iff {X Y : C} :
    IsRightMinimal (0 : X ⟶ Y) ↔ IsZero X := by
  refine ⟨fun h ↦ (IsZero.iff_id_eq_zero X).mpr (isIsoZeroSelfEquiv X (h (comp_zero))),
    fun hX u _ ↦ ?_⟩
  rw [hX.eq_of_src u (𝟙 X)]; infer_instance

/-- A zero morphism `0 : X ⟶ Y` is left minimal if and only if `Y` is a zero object. -/
@[simp, grind =] theorem isLeftMinimal_zero_iff {X Y : C} :
    IsLeftMinimal (0 : X ⟶ Y) ↔ IsZero Y := by
  rw [← isRightMinimal_op_iff, op_zero, isRightMinimal_zero_iff]
  exact ⟨IsZero.unop, IsZero.op⟩
end ZeroMorphisms

namespace Functor
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]

/-- Any fully faithful functor preserves and reflects right minimality. -/
@[simp, grind =] theorem isRightMinimal_map_iff (F : C ⥤ D) [F.Full] [F.Faithful] {X Y : C}
    (f : X ⟶ Y) : IsRightMinimal (F.map f) ↔ IsRightMinimal f := by
  refine ⟨fun hf u hu ↦ ?_, fun hf v hv ↦ ?_⟩
  · have : IsIso (F.map u) := hf (by rw [← F.map_comp, hu])
    exact isIso_of_fully_faithful F u
  · have : IsIso (F.map (F.preimage v)) :=
      have : IsIso (F.preimage v) := hf (F.map_injective (by simp [hv]))
      inferInstance
    rwa [F.map_preimage] at this

/-- Any fully faithful functor preserves and reflects left minimality. -/
@[simp, grind =] theorem isLeftMinimal_map_iff (F : C ⥤ D) [F.Full] [F.Faithful] {X Y : C}
    (f : X ⟶ Y) : IsLeftMinimal (F.map f) ↔ IsLeftMinimal f := by
  simpa only [Functor.op_map, Quiver.Hom.unop_op, isRightMinimal_op_iff] using
    Functor.isRightMinimal_map_iff F.op f.op
end Functor

/-! ### Radical and direct-summand characterizations -/
section Preadditive
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Radical criterion for right minimality**: `f : X ⟶ Y` is right minimal iff every `ψ : X ⟶ X`
with `ψ ≫ f = 0` lies in `TauCeti.jacobsonRadical X X`. -/
theorem isRightMinimal_iff_mem_jacobsonRadical {X Y : C} {f : X ⟶ Y} :
    IsRightMinimal f ↔ ∀ ⦃ψ : X ⟶ X⦄, ψ ≫ f = 0 → ψ ∈ TauCeti.jacobsonRadical X X := by
  refine ⟨fun hf ψ hψ ↦ TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_left.2 fun g ↦
    hf (by simp [Preadditive.sub_comp, Category.assoc, hψ]), fun hrad u hu ↦ ?_⟩
  have h : 𝟙 X - u ∈ TauCeti.jacobsonRadical X X := hrad (by simp [Preadditive.sub_comp, hu])
  simpa using TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.1 h (𝟙 X)

/-- **Radical criterion for left minimality**: `f : X ⟶ Y` is left minimal iff every `ψ : Y ⟶ Y`
with `f ≫ ψ = 0` lies in `TauCeti.jacobsonRadical Y Y`. -/
theorem isLeftMinimal_iff_mem_jacobsonRadical {X Y : C} {f : X ⟶ Y} :
    IsLeftMinimal f ↔ ∀ ⦃ψ : Y ⟶ Y⦄, f ≫ ψ = 0 → ψ ∈ TauCeti.jacobsonRadical Y Y := by
  refine ⟨fun hf ψ hψ ↦ TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.2 fun g ↦
    hf (by simp [Preadditive.comp_sub, ← Category.assoc, hψ]), fun hrad u hu ↦ ?_⟩
  have h : 𝟙 Y - u ∈ TauCeti.jacobsonRadical Y Y := hrad (by simp [Preadditive.comp_sub, hu])
  simpa using TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_left.1 h (𝟙 Y)

/-- A right minimal morphism kills no nonzero split direct summand of its source. -/
theorem IsRightMinimal.isZero_of_isSplitMono_comp_eq_zero {X Y : C} {f : X ⟶ Y}
    (hf : IsRightMinimal f) {Z : C} (i : Z ⟶ X) [IsSplitMono i] (hi : i ≫ f = 0) : IsZero Z := by
  let e : X ⟶ X := retraction i ≫ i
  have : IsIso (𝟙 X - e) := hf (by simp [e, Preadditive.sub_comp, Category.assoc, hi])
  have hi0 : i = 0 := (cancel_mono (𝟙 X - e)).mp
    (by simp [e, Preadditive.comp_sub, ← Category.assoc])
  refine (IsZero.iff_id_eq_zero Z).mpr ?_
  rw [← IsSplitMono.id i]
  exact (congrArg (· ≫ retraction i) hi0).trans (zero_comp (f := retraction i))

/-- A left minimal morphism vanishes onto no nonzero split direct summand of its target. -/
theorem IsLeftMinimal.isZero_of_comp_isSplitEpi_eq_zero {X Y : C} {f : X ⟶ Y}
    (hf : IsLeftMinimal f) {Z : C} (p : Y ⟶ Z) [IsSplitEpi p] (hp : f ≫ p = 0) : IsZero Z :=
  IsZero.unop ((isRightMinimal_op_iff.mpr hf).isZero_of_isSplitMono_comp_eq_zero p.op
    (Quiver.Hom.unop_inj (by simpa using hp)))
end Preadditive

/-! ### Uniqueness of Miyashita–Auslander–Smalø minimal decompositions -/
section MinimalDecompositionUniqueness
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- In two right minimal biproduct decompositions `e : X₁ ⊞ X₀ ≅ X` (`e.hom ≫ f = biprod.fst ≫ f₁`)
and `e' : X₁' ⊞ X₀' ≅ X` (`e'.hom ≫ f = biprod.fst ≫ f₁'`) of `f`, the upper-left entry `X₁ ⟶ X₁'`
of `e ≪≫ e'.symm` is invertible. -/
theorem isIso_inl_comp_fst_of_iso_biprod_isRightMinimal {X Y X₁ X₀ X₁' X₀' : C}
    {f : X ⟶ Y} {e : X₁ ⊞ X₀ ≅ X} {f₁ : X₁ ⟶ Y}
    (hf₁ : IsRightMinimal f₁) (he : e.hom ≫ f = biprod.fst ≫ f₁)
    {e' : X₁' ⊞ X₀' ≅ X} {f₁' : X₁' ⟶ Y}
    (hf₁' : IsRightMinimal f₁') (he' : e'.hom ≫ f = biprod.fst ≫ f₁') :
    IsIso (biprod.inl ≫ (e ≪≫ e'.symm).hom ≫ biprod.fst) := by
  let g : X₁ ⊞ X₀ ≅ X₁' ⊞ X₀' := e ≪≫ e'.symm
  let u : X₁ ⟶ X₁' := biprod.inl ≫ g.hom ≫ biprod.fst
  let v : X₁' ⟶ X₁ := biprod.inl ≫ g.inv ≫ biprod.fst
  have huf : u ≫ f₁' = f₁ := by
    calc u ≫ f₁' = biprod.inl ≫ e.hom ≫ e'.inv ≫ (e'.hom ≫ f) := by simp [u, g, he']
      _ = f₁ := by simp [he]
  have hvf : v ≫ f₁ = f₁' := by
    calc v ≫ f₁ = biprod.inl ≫ e'.hom ≫ e.inv ≫ (e.hom ≫ f) := by simp [v, g, he]
      _ = f₁' := by simp [he']
  have : IsIso (u ≫ v) := hf₁ (by rw [Category.assoc, hvf, huf])
  have : IsIso (v ≫ u) := hf₁' (by rw [Category.assoc, huf, hvf])
  have : Mono u := mono_of_mono u v
  have : IsSplitEpi u := .mk' ⟨inv (v ≫ u) ≫ v, by simp [Category.assoc]⟩
  exact isIso_of_mono_of_isSplitEpi u

/-- **Uniqueness of right minimal decompositions**: two right minimal decompositions of `f : X ⟶ Y`
admit isomorphisms `φ₁ : X₁ ≅ X₁'` (`φ₁.hom ≫ f₁' = f₁`) and `φ₀ : X₀ ≅ X₀'`. -/
theorem exists_iso_of_iso_biprod_isRightMinimal {X Y X₁ X₀ X₁' X₀' : C}
    {f : X ⟶ Y} {e : X₁ ⊞ X₀ ≅ X} {f₁ : X₁ ⟶ Y}
    (hf₁ : IsRightMinimal f₁) (he : e.hom ≫ f = biprod.fst ≫ f₁)
    {e' : X₁' ⊞ X₀' ≅ X} {f₁' : X₁' ⟶ Y}
    (hf₁' : IsRightMinimal f₁') (he' : e'.hom ≫ f = biprod.fst ≫ f₁') :
    have := isIso_inl_comp_fst_of_iso_biprod_isRightMinimal hf₁ he hf₁' he'
    ∃ (φ₁ : X₁ ≅ X₁') (φ₀ : X₀ ≅ X₀'),
      φ₁.hom ≫ f₁' = f₁ ∧ φ₀.hom = (Biprod.isoElim (e ≪≫ e'.symm)).hom := by
  have := isIso_inl_comp_fst_of_iso_biprod_isRightMinimal hf₁ he hf₁' he'
  refine ⟨asIso (biprod.inl ≫ (e ≪≫ e'.symm).hom ≫ biprod.fst), Biprod.isoElim (e ≪≫ e'.symm),
    ?_, rfl⟩
  calc (biprod.inl ≫ (e ≪≫ e'.symm).hom ≫ biprod.fst) ≫ f₁'
      = biprod.inl ≫ e.hom ≫ e'.inv ≫ (e'.hom ≫ f) := by simp [he']
    _ = f₁ := by simp [he]

/-- In two left minimal biproduct decompositions `e : Y ≅ Y₁ ⊞ Y₀` (`f ≫ e.hom = f₁ ≫ biprod.inl`)
and `e' : Y ≅ Y₁' ⊞ Y₀'` (`f ≫ e'.hom = f₁' ≫ biprod.inl`) of `f`, the upper-left entry `Y₁ ⟶ Y₁'`
of `e.symm ≪≫ e'` is invertible. -/
theorem isIso_inl_comp_fst_of_iso_biprod_isLeftMinimal {X Y Y₁ Y₀ Y₁' Y₀' : C}
    {f : X ⟶ Y} {e : Y ≅ Y₁ ⊞ Y₀} {f₁ : X ⟶ Y₁}
    (hf₁ : IsLeftMinimal f₁) (he : f ≫ e.hom = f₁ ≫ biprod.inl)
    {e' : Y ≅ Y₁' ⊞ Y₀'} {f₁' : X ⟶ Y₁'}
    (hf₁' : IsLeftMinimal f₁') (he' : f ≫ e'.hom = f₁' ≫ biprod.inl) :
    IsIso (biprod.inl ≫ (e.symm ≪≫ e').hom ≫ biprod.fst) := by
  let d : op Y₁ ⊞ op Y₀ ≅ op Y := (biprod.opIso Y₁ Y₀).symm ≪≫ e.op
  let d' : op Y₁' ⊞ op Y₀' ≅ op Y := (biprod.opIso Y₁' Y₀').symm ≪≫ e'.op
  have hd : d.hom ≫ f.op = biprod.fst ≫ f₁.op := by
    calc d.hom ≫ f.op = (biprod.opIso Y₁ Y₀).inv ≫ (f ≫ e.hom).op := by simp [d, op_comp]
      _ = biprod.fst ≫ f₁.op := by rw [he, op_comp]; simp
  have hd' : d'.hom ≫ f.op = biprod.fst ≫ f₁'.op := by
    calc d'.hom ≫ f.op = (biprod.opIso Y₁' Y₀').inv ≫ (f ≫ e'.hom).op := by simp [d', op_comp]
      _ = biprod.fst ≫ f₁'.op := by rw [he', op_comp]; simp
  have hop : IsIso (biprod.inl ≫ (d' ≪≫ d.symm).hom ≫ biprod.fst) :=
    isIso_inl_comp_fst_of_iso_biprod_isRightMinimal
      (isRightMinimal_op_iff.mpr hf₁') hd' (isRightMinimal_op_iff.mpr hf₁) hd
  have heq : biprod.inl ≫ (d' ≪≫ d.symm).hom ≫ biprod.fst =
      (biprod.inl ≫ (e.symm ≪≫ e').hom ≫ biprod.fst).op := by simp [d, d', op_comp]
  rw [heq] at hop; exact isIso_of_op _

/-- **Uniqueness of left minimal decompositions**: two left minimal decompositions of `f : X ⟶ Y`
admit isomorphisms `φ₁ : Y₁ ≅ Y₁'` (`f₁ ≫ φ₁.hom = f₁'`) and `φ₀ : Y₀ ≅ Y₀'`. -/
theorem exists_iso_of_iso_biprod_isLeftMinimal {X Y Y₁ Y₀ Y₁' Y₀' : C}
    {f : X ⟶ Y} {e : Y ≅ Y₁ ⊞ Y₀} {f₁ : X ⟶ Y₁}
    (hf₁ : IsLeftMinimal f₁) (he : f ≫ e.hom = f₁ ≫ biprod.inl)
    {e' : Y ≅ Y₁' ⊞ Y₀'} {f₁' : X ⟶ Y₁'}
    (hf₁' : IsLeftMinimal f₁') (he' : f ≫ e'.hom = f₁' ≫ biprod.inl) :
    have := isIso_inl_comp_fst_of_iso_biprod_isLeftMinimal hf₁ he hf₁' he'
    ∃ (φ₁ : Y₁ ≅ Y₁') (φ₀ : Y₀ ≅ Y₀'),
      f₁ ≫ φ₁.hom = f₁' ∧ φ₀.hom = (Biprod.isoElim (e.symm ≪≫ e')).hom := by
  have := isIso_inl_comp_fst_of_iso_biprod_isLeftMinimal hf₁ he hf₁' he'
  refine ⟨asIso (biprod.inl ≫ (e.symm ≪≫ e').hom ≫ biprod.fst), Biprod.isoElim (e.symm ≪≫ e'),
    ?_, rfl⟩
  calc f₁ ≫ (biprod.inl ≫ (e.symm ≪≫ e').hom ≫ biprod.fst)
      = (f₁ ≫ biprod.inl) ≫ e.inv ≫ e'.hom ≫ biprod.fst := by simp
    _ = (f ≫ e'.hom) ≫ biprod.fst := by rw [← he]; simp
    _ = f₁' := by rw [he']; simp
end MinimalDecompositionUniqueness

/-! ### Existence of minimal decompositions and summand criteria in Krull–Schmidt categories -/

section KrullSchmidt
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private def endOpRingEquiv (X : C) : (End X)ᵐᵒᵖ ≃+* End (op X) where
  toFun f := End.of f.unop.asHom.op
  invFun g := MulOpposite.op (End.of g.asHom.unop)
  left_inv _ := MulOpposite.unop_injective (End.ext rfl)
  right_inv _ := End.ext rfl
  map_mul' _ _ := End.ext rfl
  map_add' _ _ := End.ext rfl

private noncomputable def biproductOpIso {J : Type*} [Finite J] (P : J → C)
    [HasBiproduct (fun j ↦ op (P j))] : op (⨁ P) ≅ ⨁ fun j ↦ op (P j) where
  hom := biproduct.lift fun j ↦ (biproduct.ι P j).op
  inv := biproduct.desc fun j ↦ (biproduct.π P j).op
  hom_inv_id := by
    classical
    have : Fintype J := Fintype.ofFinite J
    rw [biproduct.lift_desc]; apply Quiver.Hom.unop_inj; simp [unop_sum]
  inv_hom_id := by
    classical
    ext j k
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      ← op_comp]
    by_cases h : k = j
    · subst h; simp
    · simp [biproduct.ι_π_ne _ h, Ne.symm h]

private theorem exists_biprod_shrink_of_not_isRightMinimal {J : Type*} [Finite J]
    (P : J → C) (hP : ∀ j, IsLocalRing (End (P j))) {Y : C} (f : ⨁ P ⟶ Y)
    (hf : ¬ IsRightMinimal f) :
    ∃ (j : J) (e : (⨁ Subtype.restrict (· ≠ j) P) ⊞ P j ≅ ⨁ P),
      e.hom ≫ f = biprod.fst ≫ (biproduct.fromSubtype P (· ≠ j) ≫ f) := by
  classical
  obtain ⟨ψ, hψ, hψrad⟩ :
      ∃ ψ : ⨁ P ⟶ ⨁ P, ψ ≫ f = 0 ∧ ψ ∉ TauCeti.jacobsonRadical (⨁ P) (⨁ P) := by
    by_contra! h; exact hf (isRightMinimal_iff_mem_jacobsonRadical.2 h)
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι P i ≫ ψ ∉ TauCeti.jacobsonRadical (P i) (⨁ P) := by
    by_contra! h; exact hψrad ((TauCeti.mem_jacobsonRadical_biproduct_left_iff P).2 h)
  obtain ⟨j, hj⟩ :
      ∃ j, (biproduct.ι P i ≫ ψ) ≫ biproduct.π P j ∉ TauCeti.jacobsonRadical (P i) (P j) := by
    by_contra! h; exact hi ((TauCeti.mem_jacobsonRadical_biproduct_right_iff P).2 h)
  have := hP i; have := hP j
  let u : P i ⟶ ⨁ P := biproduct.ι P i ≫ ψ
  have huf : u ≫ f = 0 := by simp [u, Category.assoc, hψ]
  have hc : IsIso (u ≫ biproduct.π P j) :=
    not_not.1 fun h ↦ hj (TauCeti.mem_jacobsonRadical_iff_not_isIso.2 h)
  let α : P j ⟶ ⨁ P := inv (u ≫ biproduct.π P j) ≫ u
  have hαf : α ≫ f = 0 := by simp [α, Category.assoc, huf]
  have hαπ : α ≫ biproduct.π P j = 𝟙 (P j) := by simp [α]
  let s : ⨁ Subtype.restrict (· ≠ j) P ⟶ ⨁ P := biproduct.fromSubtype P (· ≠ j)
  let r : ⨁ P ⟶ ⨁ Subtype.restrict (· ≠ j) P :=
    biproduct.toSubtype P (· ≠ j) - biproduct.π P j ≫ α ≫ biproduct.toSubtype P (· ≠ j)
  have htot : r ≫ s + biproduct.π P j ≫ α = 𝟙 (⨁ P) := by
    refine biproduct.hom_ext _ _ fun k ↦ ?_
    by_cases hk : k = j
    · subst hk; simp [r, s, hαπ]
    · simp [r, s, hk]
  let e : (⨁ Subtype.restrict (· ≠ j) P) ⊞ P j ≅ ⨁ P :=
    { hom := biprod.desc s α
      inv := biprod.lift r (biproduct.π P j)
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext
        · simp [s, r, Preadditive.comp_sub]
        · simp [s]
        · simp [r, Preadditive.comp_sub, reassoc_of% hαπ]
        · simp [hαπ]
      inv_hom_id := by simpa [biprod.lift_desc] using htot }
  exact ⟨j, e, by apply biprod.hom_ext' <;> simp [e, s, hαf]⟩

private theorem exists_iso_biprod_isRightMinimal_biproduct (n : ℕ) :
    ∀ {J : Type*} [Fintype J] (P : J → C), Fintype.card J = n →
      (∀ j, IsLocalRing (End (P j))) → ∀ {Y : C} (f : ⨁ P ⟶ Y),
        ∃ (X₁ X₀ : C) (f₁ : X₁ ⟶ Y) (e : X₁ ⊞ X₀ ≅ ⨁ P),
          IsRightMinimal f₁ ∧ e.hom ≫ f = biprod.fst ≫ f₁ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J _ P hn hP Y f
    by_cases hmin : IsRightMinimal f
    · exact ⟨⨁ P, ⨁ Empty.elim, f,
        (isoBiprodZero (TauCeti.isZero_biproduct_of_isEmpty Empty.elim)).symm, hmin, by simp⟩
    classical
    obtain ⟨j, e₀, he₀⟩ := exists_biprod_shrink_of_not_isRightMinimal P hP f hmin
    obtain ⟨X₁, X₀', f₁, e₁, hf₁, he₁⟩ := ih _ (hn ▸ Fintype.card_subtype_lt (x := j) (by simp))
      (Subtype.restrict (· ≠ j) P) rfl (fun k ↦ hP k.val) (biproduct.fromSubtype P (· ≠ j) ≫ f)
    let e : X₁ ⊞ (X₀' ⊞ P j) ≅ ⨁ P :=
      (biprod.associator X₁ X₀' (P j)).symm ≪≫ biprod.mapIso e₁ (Iso.refl (P j)) ≪≫ e₀
    refine ⟨X₁, X₀' ⊞ P j, f₁, e, hf₁, ?_⟩
    calc e.hom ≫ f
        = (biprod.associator X₁ X₀' (P j)).inv ≫ biprod.map e₁.hom (𝟙 (P j)) ≫ (e₀.hom ≫ f) := by
          simp [e]
      _ = (biprod.associator X₁ X₀' (P j)).inv ≫ biprod.fst ≫ e₁.hom ≫
            (biproduct.fromSubtype P (· ≠ j) ≫ f) := by rw [he₀]; simp
      _ = biprod.fst ≫ f₁ := by rw [he₁]; simp

variable [TauCeti.IsKrullSchmidt C]

/-- **Miyashita–Auslander–Smalø right minimal decomposition**: in a Krull–Schmidt category, every
morphism `f : X ⟶ Y` decomposes along `e : X₁ ⊞ X₀ ≅ X` as `e.hom ≫ f = biprod.fst ≫ f₁` with
`IsRightMinimal f₁`. -/
theorem exists_iso_biprod_isRightMinimal {X Y : C} (f : X ⟶ Y) :
    ∃ (X₁ X₀ : C) (f₁ : X₁ ⟶ Y) (e : X₁ ⊞ X₀ ≅ X),
      IsRightMinimal f₁ ∧ e.hom ≫ f = biprod.fst ≫ f₁ := by
  obtain ⟨n, P, hP, ⟨φ⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct X
  obtain ⟨X₁, X₀, f₁, e, hf₁, he⟩ :=
    exists_iso_biprod_isRightMinimal_biproduct n P (Fintype.card_fin n) hP (φ.inv ≫ f)
  exact ⟨X₁, X₀, f₁, e ≪≫ φ.symm, hf₁, by simpa using he⟩

private theorem isKrullSchmidt_op :
    @TauCeti.IsKrullSchmidt Cᵒᵖ _ _ TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts := by
  let hfb : HasFiniteBiproducts Cᵒᵖ := TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
  refine @TauCeti.IsKrullSchmidt.mk Cᵒᵖ _ _ hfb fun X ↦ ?_
  obtain ⟨n, P, hP, ⟨φ⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct (unop X)
  refine ⟨n, fun i ↦ op (P i), fun i ↦ ?_, ⟨φ.op.symm ≪≫ biproductOpIso P⟩⟩
  have := hP i; exact (endOpRingEquiv (P i)).isLocalRing

/-- **Miyashita–Auslander–Smalø left minimal decomposition**: in a Krull–Schmidt category, every
morphism `f : X ⟶ Y` decomposes along `e : Y ≅ Y₁ ⊞ Y₀` as `f ≫ e.hom = f₁ ≫ biprod.inl` with
`IsLeftMinimal f₁`. -/
theorem exists_iso_biprod_isLeftMinimal {X Y : C} (f : X ⟶ Y) :
    ∃ (Y₁ Y₀ : C) (f₁ : X ⟶ Y₁) (e : Y ≅ Y₁ ⊞ Y₀),
      IsLeftMinimal f₁ ∧ f ≫ e.hom = f₁ ≫ biprod.inl := by
  let hfb : HasFiniteBiproducts Cᵒᵖ := TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
  obtain ⟨Y₁, Y₀, f₁, e, hf₁, he⟩ :=
    @exists_iso_biprod_isRightMinimal Cᵒᵖ _ _ hfb isKrullSchmidt_op (op Y) (op X) f.op
  let d : op (unop Y₁ ⊞ unop Y₀) ≅ op Y := biprod.opIso (unop Y₁) (unop Y₀) ≪≫ e
  let e' : Y ≅ unop Y₁ ⊞ unop Y₀ := Iso.unop d
  refine ⟨unop Y₁, unop Y₀, f₁.unop, e', isLeftMinimal_unop_iff.mpr hf₁, Quiver.Hom.op_inj ?_⟩
  have he'' : f.op = e.inv ≫ biprod.fst ≫ f₁ := by rw [← he, Iso.inv_hom_id_assoc]
  have hhom : e'.hom.op = d.hom := rfl
  calc (f ≫ e'.hom).op = d.hom ≫ f.op := by rw [op_comp, hhom]
    _ = (biprod.opIso (unop Y₁) (unop Y₀)).hom ≫ e.hom ≫ f.op := by simp [d]
    _ = ((biprod.opIso (unop Y₁) (unop Y₀)).hom ≫ biprod.fst) ≫ f₁ := by
        rw [he'', Iso.hom_inv_id_assoc, Category.assoc]
    _ = (f₁.unop ≫ biprod.inl).op := by rw [biprod.opIso_hom_fst]; rfl

/-- **Direct-summand characterization of right minimality in Krull–Schmidt categories**: `f` is
right minimal iff every split monomorphism `i : Z ⟶ X` with `i ≫ f = 0` has `IsZero Z`. -/
theorem isRightMinimal_iff_forall_isSplitMono {X Y : C} {f : X ⟶ Y} :
    IsRightMinimal f ↔ ∀ (Z : C) (i : Z ⟶ X) [IsSplitMono i], i ≫ f = 0 → IsZero Z := by
  refine ⟨fun hf Z i _ hi ↦ hf.isZero_of_isSplitMono_comp_eq_zero i hi, fun h ↦ ?_⟩
  obtain ⟨X₁, X₀, f₁, e, hf₁, he⟩ := exists_iso_biprod_isRightMinimal f
  have hX₀ : IsZero X₀ := h X₀ (biprod.inr ≫ e.hom) (by rw [Category.assoc, he]; simp)
  have : IsIso (biprod.fst : X₁ ⊞ X₀ ⟶ X₁) := (isoBiprodZero hX₀).isIso_inv
  have hf : f = (e.inv ≫ biprod.fst) ≫ f₁ := by rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
  exact hf ▸ hf₁.iso_comp (e.inv ≫ biprod.fst)

/-- **Direct-summand characterization of left minimality in Krull–Schmidt categories**: `f` is left
minimal iff every split epimorphism `p : Y ⟶ Z` with `f ≫ p = 0` has `IsZero Z`. -/
theorem isLeftMinimal_iff_forall_isSplitEpi {X Y : C} {f : X ⟶ Y} :
    IsLeftMinimal f ↔ ∀ (Z : C) (p : Y ⟶ Z) [IsSplitEpi p], f ≫ p = 0 → IsZero Z := by
  refine ⟨fun hf Z p _ hp ↦ hf.isZero_of_comp_isSplitEpi_eq_zero p hp, fun h ↦ ?_⟩
  obtain ⟨Y₁, Y₀, f₁, e, hf₁, he⟩ := exists_iso_biprod_isLeftMinimal f
  have hY₀ : IsZero Y₀ := h Y₀ (e.hom ≫ biprod.snd) (by rw [← Category.assoc, he]; simp)
  have : IsIso (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₀) := (isoBiprodZero hY₀).isIso_hom
  have hf : f = f₁ ≫ (biprod.inl ≫ e.inv) := by
    rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hf ▸ hf₁.comp_iso (biprod.inl ≫ e.inv)
end KrullSchmidt

/-! ### Left almost split morphisms and dual comparison maps -/

section Radical
variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C} {f : X ⟶ Y}

/-- If `End X` is local, `f : X ⟶ Y` is left almost split iff it is radical and every radical
morphism out of `X` factors through `f`. -/
theorem isLeftAlmostSplit_iff_mem_jacobsonRadical_and_forall [IsLocalRing (End X)] :
    TauCeti.IsLeftAlmostSplit f ↔ f ∈ TauCeti.jacobsonRadical X Y ∧
      ∀ ⦃Z : C⦄ (g : X ⟶ Z), g ∈ TauCeti.jacobsonRadical X Z → ∃ h : Y ⟶ Z, f ≫ h = g := by
  simp only [TauCeti.isLeftAlmostSplit_iff, TauCeti.mem_jacobsonRadical_iff_not_isSplitMono]
end Radical

namespace IsLeftAlmostSplit
section Comparison
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {S S' : ShortComplex C}

/-- **Dual comparison morphism**: a morphism `e : S.X₁ ⟶ S'.X₁` out of the left-hand end of a short
complex `S` whose second map is a cokernel of its left almost split first map extends to
`φ : S ⟶ S'` with `φ.τ₁ = e` whenever `e ≫ S'.f` is not a split monomorphism. -/
theorem exists_hom_τ₁_eq_of_not_isSplitMono (hf : TauCeti.IsLeftAlmostSplit S.f)
    (hS : IsColimit (CokernelCofork.ofπ S.g S.zero)) (e : S.X₁ ⟶ S'.X₁)
    (he : ¬ IsSplitMono (e ≫ S'.f)) : ∃ φ : S ⟶ S', φ.τ₁ = e := by
  obtain ⟨β, hβ⟩ := hf.factors S'.X₂ (e ≫ S'.f) he
  have hzero : S.f ≫ (β ≫ S'.g) = 0 := by
    rw [← Category.assoc, hβ, Category.assoc, S'.zero, comp_zero]
  obtain ⟨γ, hγ⟩ := CokernelCofork.IsColimit.desc' hS (β ≫ S'.g) hzero
  exact ⟨⟨e, β, γ, hβ.symm, hγ.symm⟩, rfl⟩
end Comparison
end IsLeftAlmostSplit

/-! ### Sink and source morphisms, uniqueness, and bridges -/
section SinkSource
variable {C : Type u} [Category.{v} C]

/-- A morphism `f : X ⟶ Y` is a **sink morphism** (minimal right almost split) if it is both right
minimal and right almost split. -/
@[expose]
def IsSinkMorphism {X Y : C} (f : X ⟶ Y) : Prop := IsRightMinimal f ∧ TauCeti.IsRightAlmostSplit f

/-- Propositional unfolding of `IsSinkMorphism f`. -/
theorem isSinkMorphism_def {X Y : C} (f : X ⟶ Y) :
    IsSinkMorphism f = (IsRightMinimal f ∧ TauCeti.IsRightAlmostSplit f) := rfl

/-- Characterization of `IsSinkMorphism f` as right minimality and right almost-splitness. -/
@[grind =] theorem isSinkMorphism_iff {X Y : C} {f : X ⟶ Y} :
    IsSinkMorphism f ↔ IsRightMinimal f ∧ TauCeti.IsRightAlmostSplit f := Iff.rfl

/-- Every sink morphism is right minimal. -/
theorem IsSinkMorphism.isRightMinimal {X Y : C} {f : X ⟶ Y} (hf : IsSinkMorphism f) :
    IsRightMinimal f := hf.1

/-- Every sink morphism is right almost split. -/
theorem IsSinkMorphism.isRightAlmostSplit {X Y : C} {f : X ⟶ Y} (hf : IsSinkMorphism f) :
    TauCeti.IsRightAlmostSplit f := hf.2

/-- A morphism `f : X ⟶ Y` is a **source morphism** (minimal left almost split) if it is both left
minimal and left almost split. -/
@[expose]
def IsSourceMorphism {X Y : C} (f : X ⟶ Y) : Prop := IsLeftMinimal f ∧ TauCeti.IsLeftAlmostSplit f

/-- Propositional unfolding of `IsSourceMorphism f`. -/
theorem isSourceMorphism_def {X Y : C} (f : X ⟶ Y) :
    IsSourceMorphism f = (IsLeftMinimal f ∧ TauCeti.IsLeftAlmostSplit f) := rfl

/-- Characterization of `IsSourceMorphism f` as left minimality and left almost-splitness. -/
@[grind =] theorem isSourceMorphism_iff {X Y : C} {f : X ⟶ Y} :
    IsSourceMorphism f ↔ IsLeftMinimal f ∧ TauCeti.IsLeftAlmostSplit f := Iff.rfl

/-- Every source morphism is left minimal. -/
theorem IsSourceMorphism.isLeftMinimal {X Y : C} {f : X ⟶ Y} (hf : IsSourceMorphism f) :
    IsLeftMinimal f := hf.1

/-- Every source morphism is left almost split. -/
theorem IsSourceMorphism.isLeftAlmostSplit {X Y : C} {f : X ⟶ Y} (hf : IsSourceMorphism f) :
    TauCeti.IsLeftAlmostSplit f := hf.2

/-- Opposite duality exchanges sink morphisms and source morphisms. -/
@[simp, grind =] theorem isSinkMorphism_op_iff {X Y : C} {f : X ⟶ Y} :
    IsSinkMorphism f.op ↔ IsSourceMorphism f := by
  rw [isSinkMorphism_iff, isSourceMorphism_iff, isRightMinimal_op_iff,
    TauCeti.isRightAlmostSplit_op_iff]

/-- Opposite duality exchanges source morphisms and sink morphisms. -/
@[simp, grind =] theorem isSourceMorphism_op_iff {X Y : C} {f : X ⟶ Y} :
    IsSourceMorphism f.op ↔ IsSinkMorphism f := by
  rw [isSourceMorphism_iff, isSinkMorphism_iff, isLeftMinimal_op_iff,
    TauCeti.isLeftAlmostSplit_op_iff]

/-- Opposite duality: `f.unop` is a sink morphism in `C` iff `f` is a source morphism in `Cᵒᵖ`. -/
@[simp] theorem isSinkMorphism_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsSinkMorphism f.unop ↔ IsSourceMorphism f := by
  rw [← isSourceMorphism_op_iff, Quiver.Hom.op_unop]

/-- Opposite duality: `f.unop` is a source morphism in `C` iff `f` is a sink morphism in `Cᵒᵖ`. -/
@[simp] theorem isSourceMorphism_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsSourceMorphism f.unop ↔ IsSinkMorphism f := by
  rw [← isSinkMorphism_op_iff, Quiver.Hom.op_unop]

/-- Postcomposing a sink morphism with an isomorphism of the target yields a sink morphism. -/
theorem IsSinkMorphism.comp_iso {X Y Y' : C} {f : X ⟶ Y} (hf : IsSinkMorphism f)
    (g : Y ⟶ Y') [IsIso g] : IsSinkMorphism (f ≫ g) :=
  ⟨hf.isRightMinimal.comp_iso g, hf.isRightAlmostSplit.comp_iso g⟩

/-- Precomposing a sink morphism with an isomorphism of the source yields a sink morphism. -/
theorem IsSinkMorphism.iso_comp {X' X Y : C} {f : X ⟶ Y} (hf : IsSinkMorphism f)
    (g : X' ⟶ X) [IsIso g] : IsSinkMorphism (g ≫ f) :=
  ⟨hf.isRightMinimal.iso_comp g, hf.isRightAlmostSplit.iso_comp g⟩

/-- Postcomposing a source morphism with an isomorphism of the target yields a source morphism. -/
theorem IsSourceMorphism.comp_iso {X Y Y' : C} {f : X ⟶ Y} (hf : IsSourceMorphism f)
    (g : Y ⟶ Y') [IsIso g] : IsSourceMorphism (f ≫ g) :=
  ⟨hf.isLeftMinimal.comp_iso g, hf.isLeftAlmostSplit.comp_iso g⟩

/-- Precomposing a source morphism with an isomorphism of the source yields a source morphism. -/
theorem IsSourceMorphism.iso_comp {X' X Y : C} {f : X ⟶ Y} (hf : IsSourceMorphism f)
    (g : X' ⟶ X) [IsIso g] : IsSourceMorphism (g ≫ f) :=
  ⟨hf.isLeftMinimal.iso_comp g, hf.isLeftAlmostSplit.iso_comp g⟩

/-- Postcomposing with a target isomorphism preserves and reflects sink morphisms. -/
@[simp] theorem isSinkMorphism_comp_iso_iff {X Y Y' : C} {f : X ⟶ Y} (g : Y ⟶ Y') [IsIso g] :
    IsSinkMorphism (f ≫ g) ↔ IsSinkMorphism f :=
  ⟨fun hf ↦ by simpa using hf.comp_iso (inv g), fun hf ↦ hf.comp_iso g⟩

/-- Precomposing with a source isomorphism preserves and reflects sink morphisms. -/
@[simp] theorem isSinkMorphism_iso_comp_iff {X' X Y : C} {f : X ⟶ Y} (g : X' ⟶ X) [IsIso g] :
    IsSinkMorphism (g ≫ f) ↔ IsSinkMorphism f :=
  ⟨fun hf ↦ by simpa using hf.iso_comp (inv g), fun hf ↦ hf.iso_comp g⟩

/-- Postcomposing with a target isomorphism preserves and reflects source morphisms. -/
@[simp] theorem isSourceMorphism_comp_iso_iff {X Y Y' : C} {f : X ⟶ Y} (g : Y ⟶ Y') [IsIso g] :
    IsSourceMorphism (f ≫ g) ↔ IsSourceMorphism f :=
  ⟨fun hf ↦ by simpa using hf.comp_iso (inv g), fun hf ↦ hf.comp_iso g⟩

/-- Precomposing with a source isomorphism preserves and reflects source morphisms. -/
@[simp] theorem isSourceMorphism_iso_comp_iff {X' X Y : C} {f : X ⟶ Y} (g : X' ⟶ X) [IsIso g] :
    IsSourceMorphism (g ≫ f) ↔ IsSourceMorphism f :=
  ⟨fun hf ↦ by simpa using hf.iso_comp (inv g), fun hf ↦ hf.iso_comp g⟩

/-- **Rigidity of sink morphisms**: any morphism `u : X ⟶ X'` between the sources of two sink
morphisms `f : X ⟶ Y` and `g : X' ⟶ Y` satisfying `u ≫ g = f` is an isomorphism. -/
theorem IsSinkMorphism.isIso_of_comp_eq {X X' Y : C} {f : X ⟶ Y} {g : X' ⟶ Y}
    (hf : IsSinkMorphism f) (hg : IsSinkMorphism g) {u : X ⟶ X'} (hu : u ≫ g = f) : IsIso u := by
  obtain ⟨v, hv⟩ := hf.isRightAlmostSplit.factors X' g hg.isRightAlmostSplit.not_isSplitEpi
  have : IsIso (u ≫ v) := hf.isRightMinimal (by rw [Category.assoc, hv, hu])
  have : IsIso (v ≫ u) := hg.isRightMinimal (by rw [Category.assoc, hu, hv])
  have : Mono u := mono_of_mono u v
  have : IsSplitEpi u := .mk' ⟨inv (v ≫ u) ≫ v, by simp [Category.assoc]⟩
  exact isIso_of_mono_of_isSplitEpi u

/-- **Uniqueness of sink morphisms**: any two sink morphisms into `Y` are isomorphic over `Y`. -/
theorem IsSinkMorphism.exists_iso {X X' Y : C} {f : X ⟶ Y} {g : X' ⟶ Y}
    (hf : IsSinkMorphism f) (hg : IsSinkMorphism g) : ∃ e : X ≅ X', e.hom ≫ g = f :=
  hf.isRightAlmostSplit.exists_iso_of_minimal hg.isRightAlmostSplit
    (TauCeti.IsRightMinimal.mk fun _ hu ↦ hf.isRightMinimal hu)
    (TauCeti.IsRightMinimal.mk fun _ hu ↦ hg.isRightMinimal hu)

/-- **Universal retract property of sink morphisms**: a sink morphism `f : X ⟶ Y` is a retract of
every right almost split morphism `g : X' ⟶ Y`, via a split epimorphism `p : X' ⟶ X`. -/
theorem IsSinkMorphism.exists_isSplitEpi_of_isRightAlmostSplit {X Y : C} {f : X ⟶ Y}
    (hf : IsSinkMorphism f) {X' : C} {g : X' ⟶ Y} (hg : TauCeti.IsRightAlmostSplit g) :
    ∃ p : X' ⟶ X, IsSplitEpi p ∧ p ≫ f = g := by
  obtain ⟨p, hp⟩ := hf.isRightAlmostSplit.factors X' g hg.not_isSplitEpi
  obtain ⟨s, hs⟩ := hg.factors X f hf.isRightAlmostSplit.not_isSplitEpi
  have : IsIso (s ≫ p) := hf.isRightMinimal (by rw [Category.assoc, hp, hs])
  exact ⟨p, .mk' ⟨inv (s ≫ p) ≫ s, by simp [Category.assoc]⟩, hp⟩

/-- **Rigidity of source morphisms**: any morphism `u : Y ⟶ Y'` between the targets of two source
morphisms `f : X ⟶ Y` and `g : X ⟶ Y'` satisfying `f ≫ u = g` is an isomorphism. -/
theorem IsSourceMorphism.isIso_of_comp_eq {X Y Y' : C} {f : X ⟶ Y} {g : X ⟶ Y'}
    (hf : IsSourceMorphism f) (hg : IsSourceMorphism g) {u : Y ⟶ Y'} (hu : f ≫ u = g) :
    IsIso u := by
  have : IsIso u.op :=
    (isSinkMorphism_op_iff.mpr hg).isIso_of_comp_eq (isSinkMorphism_op_iff.mpr hf)
      (Quiver.Hom.unop_inj (by simpa using hu))
  exact isIso_of_op u

/-- **Uniqueness of source morphisms**: any two source morphisms out of `X` are isomorphic under
`X`. -/
theorem IsSourceMorphism.exists_iso {X Y Y' : C} {f : X ⟶ Y} {g : X ⟶ Y'}
    (hf : IsSourceMorphism f) (hg : IsSourceMorphism g) : ∃ e : Y ≅ Y', f ≫ e.hom = g := by
  obtain ⟨e, he⟩ := (isSinkMorphism_op_iff.mpr hg).exists_iso (isSinkMorphism_op_iff.mpr hf)
  exact ⟨e.unop, Quiver.Hom.op_inj (by simpa using he)⟩

/-- **Universal retract property of source morphisms**: a source morphism `f : X ⟶ Y` is a retract
of every left almost split morphism `g : X ⟶ Y'`, via a split monomorphism `i : Y ⟶ Y'`. -/
theorem IsSourceMorphism.exists_isSplitMono_of_isLeftAlmostSplit {X Y : C} {f : X ⟶ Y}
    (hf : IsSourceMorphism f) {Y' : C} {g : X ⟶ Y'} (hg : TauCeti.IsLeftAlmostSplit g) :
    ∃ i : Y ⟶ Y', IsSplitMono i ∧ f ≫ i = g := by
  obtain ⟨p, hp, hpcomp⟩ :=
    (isSinkMorphism_op_iff.mpr hf).exists_isSplitEpi_of_isRightAlmostSplit
      (TauCeti.isRightAlmostSplit_op_iff.mpr hg)
  exact ⟨p.unop, .mk' ⟨(section_ p).unop, Quiver.Hom.op_inj (by simp)⟩,
    Quiver.Hom.op_inj (by simpa using hpcomp)⟩

/-- A sink morphism that is not a split monomorphism is an irreducible morphism. -/
theorem IsSinkMorphism.isIrreducibleMorphism {X Y : C} {f : X ⟶ Y}
    (hf : IsSinkMorphism f) (hnot : ¬ IsSplitMono f) : TauCeti.IsIrreducibleMorphism f :=
  hf.isRightAlmostSplit.isIrreducibleMorphism_of_minimal hnot
    (TauCeti.IsRightMinimal.mk fun _ hu ↦ hf.isRightMinimal hu)

/-- A source morphism that is not a split epimorphism is an irreducible morphism. -/
theorem IsSourceMorphism.isIrreducibleMorphism {X Y : C} {f : X ⟶ Y}
    (hf : IsSourceMorphism f) (hnot : ¬ IsSplitEpi f) : TauCeti.IsIrreducibleMorphism f :=
  hf.isLeftAlmostSplit.isIrreducibleMorphism_of_minimal hnot
    (TauCeti.IsLeftMinimal.mk fun _ hu ↦ hf.isLeftMinimal hu)
end SinkSource

namespace Functor
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]

/-- Equivalences of categories preserve and reflect sink morphisms. -/
@[simp, grind =] theorem isSinkMorphism_map_iff (F : C ⥤ D) [F.IsEquivalence] {X Y : C}
    (f : X ⟶ Y) : IsSinkMorphism (F.map f) ↔ IsSinkMorphism f := by
  rw [isSinkMorphism_iff, isSinkMorphism_iff, Functor.isRightMinimal_map_iff,
    F.isRightAlmostSplit_map_iff]

/-- Equivalences of categories preserve and reflect source morphisms. -/
@[simp, grind =] theorem isSourceMorphism_map_iff (F : C ⥤ D) [F.IsEquivalence] {X Y : C}
    (f : X ⟶ Y) : IsSourceMorphism (F.map f) ↔ IsSourceMorphism f := by
  rw [isSourceMorphism_iff, isSourceMorphism_iff, Functor.isLeftMinimal_map_iff,
    F.isLeftAlmostSplit_map_iff]
end Functor

/-! ### Bridges to almost-split sequences and left-end uniqueness -/

namespace ShortComplex.IsAlmostSplit

section Preadditive
variable {C : Type u} [Category.{v} C] [Preadditive C] {S S' : ShortComplex C}

/-- A morphism of almost-split sequences invertible at the left-hand end is invertible at the
right-hand end whenever the second map of the target is a cokernel of its first map. -/
theorem isIso_τ₃_of_isIso_τ₁ (hS : S.IsAlmostSplit) (hS' : S'.IsAlmostSplit)
    (hc : IsColimit (CokernelCofork.ofπ S'.g S'.zero)) (φ : S ⟶ S') [IsIso φ.τ₁] :
    IsIso φ.τ₃ := by
  have := hS'.isRightAlmostSplit_g.isLocalRing_end
  obtain ⟨ψ, hψ⟩ := IsLeftAlmostSplit.exists_hom_τ₁_eq_of_not_isSplitMono
    hS'.isLeftAlmostSplit_f hc (inv φ.τ₁)
    (hS.isLeftAlmostSplit_f.iso_comp (inv φ.τ₁)).not_isSplitMono
  have hcomp : IsIso ((ψ ≫ φ).τ₃) :=
    _root_.CategoryTheory.ShortComplex.isIso_τ₃_of_τ₁_eq_id hc
      hS'.isRightAlmostSplit_g.not_isSplitEpi (ψ ≫ φ) (by simp [hψ])
  rw [_root_.CategoryTheory.ShortComplex.comp_τ₃] at hcomp
  have : IsSplitEpi φ.τ₃ := TauCeti.isSplitEpi_of_isSplitEpi_comp ψ.τ₃ φ.τ₃
  exact hS.isRightAlmostSplit_g.isIso_of_isSplitEpi_of_comm
    hS'.isRightAlmostSplit_g.not_isSplitEpi φ.τ₂ φ.τ₃ φ.comm₂₃.symm

variable [Balanced C]

/-- In a balanced preadditive category, the final map `S.g` of an almost-split sequence is a sink
morphism. -/
theorem isSinkMorphism_g (hS : S.IsAlmostSplit) : IsSinkMorphism S.g :=
  ⟨fun _ hu ↦ hS.isRightMinimal_g.isIso _ hu, hS.isRightAlmostSplit_g⟩

/-- In a balanced preadditive category, the initial map `S.f` of an almost-split sequence is a
source morphism. -/
theorem isSourceMorphism_f (hS : S.IsAlmostSplit) : IsSourceMorphism S.f :=
  ⟨fun _ hu ↦ hS.isLeftMinimal_f.isIso _ hu, hS.isLeftAlmostSplit_f⟩

/-- An isomorphism between the left-hand ends of two almost-split sequences extends to a morphism
of short complexes between them. -/
theorem exists_hom_τ₁_eq (hS : S.IsAlmostSplit) (hS' : S'.IsAlmostSplit) (e : S.X₁ ≅ S'.X₁) :
    ∃ φ : S ⟶ S', φ.τ₁ = e.hom :=
  IsLeftAlmostSplit.exists_hom_τ₁_eq_of_not_isSplitMono hS.isLeftAlmostSplit_f
    hS.shortExact.gIsCokernel e.hom (hS'.isLeftAlmostSplit_f.iso_comp e.hom).not_isSplitMono

/-- **Sharp left-end uniqueness**: any morphism between almost-split sequences in a balanced
preadditive category that is invertible at the left-hand end is an isomorphism. -/
theorem isIso_of_isIso_τ₁ (hS : S.IsAlmostSplit) (hS' : S'.IsAlmostSplit)
    (φ : S ⟶ S') [IsIso φ.τ₁] : IsIso φ := by
  have : IsIso φ.τ₃ := isIso_τ₃_of_isIso_τ₁ hS hS' hS'.shortExact.gIsCokernel φ
  have : IsIso φ.τ₂ := _root_.CategoryTheory.ShortComplex.isIso₂_of_shortExact_of_isIso₁₃
    φ hS.shortExact hS'.shortExact
  exact _root_.CategoryTheory.ShortComplex.isIso_of_isIso φ

/-- **Left-end uniqueness under a given isomorphism**: an isomorphism `e : S.X₁ ≅ S'.X₁` between
the left-hand ends of two almost-split sequences lifts to `f : S ≅ S'` with `f.hom.τ₁ = e.hom`. -/
theorem exists_iso_τ₁_eq (hS : S.IsAlmostSplit) (hS' : S'.IsAlmostSplit)
    (e : S.X₁ ≅ S'.X₁) : ∃ f : S ≅ S', f.hom.τ₁ = e.hom := by
  obtain ⟨φ, hφ⟩ := exists_hom_τ₁_eq hS hS' e
  have : IsIso φ.τ₁ := hφ ▸ inferInstanceAs (IsIso e.hom)
  have := isIso_of_isIso_τ₁ hS hS' φ
  exact ⟨asIso φ, hφ⟩

/-- Two almost-split sequences in a balanced preadditive category with isomorphic left-hand ends
are isomorphic as short complexes. -/
theorem nonempty_iso_of_iso_X₁ (hS : S.IsAlmostSplit) (hS' : S'.IsAlmostSplit)
    (e : S.X₁ ≅ S'.X₁) : Nonempty (S ≅ S') :=
  (exists_iso_τ₁_eq hS hS' e).elim fun f _ ↦ ⟨f⟩
end Preadditive
end ShortComplex.IsAlmostSplit

section AbelianCompletion
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C} {f : X ⟶ Y}

/-- Taking the kernel of a sink morphism into a non-projective object yields an almost-split
sequence. -/
theorem IsSinkMorphism.isAlmostSplit_kernelSequence [EnoughProjectives C]
    (hf : IsSinkMorphism f) (hY : ¬ Projective Y) :
    (ShortComplex.kernelSequence f).IsAlmostSplit :=
  hf.isRightAlmostSplit.isAlmostSplit_kernelSequence hY
    (TauCeti.IsRightMinimal.mk fun _ hu ↦ hf.isRightMinimal hu)

/-- Taking the cokernel of a source morphism out of a non-injective object yields an almost-split
sequence. -/
theorem IsSourceMorphism.isAlmostSplit_cokernelSequence [EnoughInjectives C]
    (hf : IsSourceMorphism f) (hX : ¬ Injective X) :
    (ShortComplex.cokernelSequence f).IsAlmostSplit :=
  hf.isLeftAlmostSplit.isAlmostSplit_cokernelSequence hX
    (TauCeti.IsLeftMinimal.mk fun _ hu ↦ hf.isLeftMinimal hu)
end AbelianCompletion

/-! ### Existence of sink and source morphisms in Krull–Schmidt categories -/

section KrullSchmidtSinkSource
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [TauCeti.IsKrullSchmidt C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- In a Krull–Schmidt category, `Y` admits a sink morphism iff it admits a right almost split
morphism. -/
theorem exists_isSinkMorphism_iff_exists_isRightAlmostSplit (Y : C) :
    (∃ (X : C) (f : X ⟶ Y), IsSinkMorphism f) ↔
      ∃ (X : C) (f : X ⟶ Y), TauCeti.IsRightAlmostSplit f := by
  refine ⟨fun ⟨X, f, hf⟩ ↦ ⟨X, f, hf.isRightAlmostSplit⟩, fun ⟨X, f, hf⟩ ↦ ?_⟩
  obtain ⟨X₁, X₀, f₁, e, hf₁, he⟩ := exists_iso_biprod_isRightMinimal f
  let r : Retract X₁ X := ⟨biprod.inl ≫ e.hom, e.inv ≫ biprod.fst, by simp⟩
  have hr : r.r ≫ r.i ≫ f = f := by
    calc r.r ≫ r.i ≫ f = e.inv ≫ biprod.fst ≫ biprod.inl ≫ (e.hom ≫ f) := by simp [r]
      _ = e.inv ≫ (biprod.fst ≫ f₁) := by rw [he]; simp
      _ = f := by rw [← he, Iso.inv_hom_id_assoc]
  have hf₁eq : r.i ≫ f = f₁ := by simp [r, Category.assoc, he]
  exact ⟨X₁, f₁, hf₁, hf₁eq ▸ hf.retract_i_comp r hr⟩

/-- In a Krull–Schmidt category, `X` admits a source morphism iff it admits a left almost split
morphism. -/
theorem exists_isSourceMorphism_iff_exists_isLeftAlmostSplit (X : C) :
    (∃ (Y : C) (f : X ⟶ Y), IsSourceMorphism f) ↔
      ∃ (Y : C) (f : X ⟶ Y), TauCeti.IsLeftAlmostSplit f := by
  refine ⟨fun ⟨Y, f, hf⟩ ↦ ⟨Y, f, hf.isLeftAlmostSplit⟩, fun ⟨Y, f, hf⟩ ↦ ?_⟩
  obtain ⟨Y₁, Y₀, f₁, e, hf₁, he⟩ := exists_iso_biprod_isLeftMinimal f
  let s : Retract Y₁ Y := ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have hs : f ≫ s.r ≫ s.i = f := by
    calc f ≫ s.r ≫ s.i = ((f ≫ e.hom) ≫ biprod.fst) ≫ biprod.inl ≫ e.inv := by
          simp [s, Category.assoc]
      _ = (f₁ ≫ biprod.inl) ≫ e.inv := by rw [he]; simp
      _ = f := by rw [← he]; simp
  have hf₁eq : f ≫ s.r = f₁ := by calc
    f ≫ s.r = (f ≫ e.hom) ≫ biprod.fst := by simp [s]
    _ = f₁ := by rw [he]; simp
  exact ⟨Y₁, f₁, hf₁, hf₁eq ▸ hf.comp_retract_r s hs⟩
end KrullSchmidtSinkSource

/-! ### Domain-authentic non-vacuity and non-tautology witnesses on `ModuleCat ℚ` -/
section Witnesses
/-- Positive non-vacuity witness for `PaperLib.CategoryTheory.IsRightMinimal` on `ModuleCat ℚ`. -/
theorem exists_isRightMinimal_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ, IsRightMinimal f :=
  ⟨𝟙 (ModuleCat.of ℚ ℚ), isRightMinimal_id _⟩

/-- Negative non-tautology witness for `PaperLib.CategoryTheory.IsRightMinimal` on
`ModuleCat ℚ`. -/
theorem exists_not_isRightMinimal_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ, ¬ IsRightMinimal f := by
  refine ⟨biprod.fst, fun h ↦ ?_⟩
  let u : ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ :=
    biprod.fst ≫ biprod.inl
  have : IsIso u := h (by simp [u])
  have h0 : (biprod.inr : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ) = 0 :=
    (cancel_mono u).mp (by simp [u])
  have hid : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := by
    simpa using congrArg (· ≫ biprod.snd) h0
  exact one_ne_zero (α := ℚ) congr($(hid).hom 1)

/-- Positive non-vacuity witness for `PaperLib.CategoryTheory.IsLeftMinimal` on `ModuleCat ℚ`. -/
theorem exists_isLeftMinimal_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ, IsLeftMinimal f :=
  ⟨𝟙 (ModuleCat.of ℚ ℚ), isLeftMinimal_id _⟩

/-- Negative non-tautology witness for `PaperLib.CategoryTheory.IsLeftMinimal` on `ModuleCat ℚ`. -/
theorem exists_not_isLeftMinimal_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ, ¬ IsLeftMinimal f := by
  refine ⟨biprod.inl, fun h ↦ ?_⟩
  let u : ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ :=
    biprod.fst ≫ biprod.inl
  have : IsIso u := h (by simp [u])
  have h0 : (biprod.snd : ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 :=
    (cancel_epi u).mp (by simp [u])
  have hid : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := by
    simpa using congrArg (biprod.inr ≫ ·) h0
  exact one_ne_zero (α := ℚ) congr($(hid).hom 1)

/-- Positive non-vacuity witness for `PaperLib.CategoryTheory.IsSinkMorphism` on `ModuleCat ℚ`. -/
theorem exists_isSinkMorphism_moduleRat :
    ∃ (X : ModuleCat ℚ) (f : X ⟶ ModuleCat.of ℚ ℚ), IsSinkMorphism f := by
  refine ⟨ModuleCat.of ℚ PUnit, 0,
    isRightMinimal_zero_iff.mpr (ModuleCat.isZero_of_subsingleton _),
    TauCeti.isRightAlmostSplit_iff.mpr ⟨fun h ↦ ?_, fun Z g hg ↦ ⟨0, ?_⟩⟩⟩
  · have hid := h.id
    rw [(ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit)).eq_of_tgt
      (section_ (0 : ModuleCat.of ℚ PUnit ⟶ ModuleCat.of ℚ ℚ)) 0, zero_comp] at hid
    exact one_ne_zero (α := ℚ) congr($(hid).hom 1).symm
  · rw [zero_comp]
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z : Z, g.hom z ≠ 0 := by
      by_contra! hall
      exact hne (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (hall x).symm))
    let s : ℚ →ₗ[ℚ] Z := LinearMap.toSpanSingleton ℚ Z ((g.hom z)⁻¹ • z)
    refine hg (IsSplitEpi.mk' ⟨ModuleCat.ofHom s, ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩)
    change g.hom (s 1) = 1; simp [s, hz]

/-- Negative non-tautology witness for `PaperLib.CategoryTheory.IsSinkMorphism` on
`ModuleCat ℚ`. -/
theorem exists_not_isSinkMorphism_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ, ¬ IsSinkMorphism f :=
  ⟨𝟙 (ModuleCat.of ℚ ℚ), fun h ↦ TauCeti.not_isRightAlmostSplit_id _ h.isRightAlmostSplit⟩

/-- Positive non-vacuity witness for `PaperLib.CategoryTheory.IsSourceMorphism` on
`ModuleCat ℚ`. -/
theorem exists_isSourceMorphism_moduleRat :
    ∃ (Y : ModuleCat ℚ) (f : ModuleCat.of ℚ ℚ ⟶ Y), IsSourceMorphism f := by
  refine ⟨ModuleCat.of ℚ PUnit, 0,
    isLeftMinimal_zero_iff.mpr (ModuleCat.isZero_of_subsingleton _),
    TauCeti.isLeftAlmostSplit_iff.mpr ⟨fun h ↦ ?_, fun Z g hg ↦ ⟨0, ?_⟩⟩⟩
  · have hid := h.id
    rw [(ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit)).eq_of_src
      (retraction (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ PUnit)) 0, comp_zero] at hid
    exact one_ne_zero (α := ℚ) congr($(hid).hom 1).symm
  · rw [comp_zero]
    by_contra hne
    have hg1 : g.hom 1 ≠ 0 := fun h1 ↦ hne (ModuleCat.hom_ext (LinearMap.ext_ring h1.symm))
    obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one ℚ hg1
    exact hg (IsSplitMono.mk' ⟨ModuleCat.ofHom r, ModuleCat.hom_ext (LinearMap.ext_ring hr)⟩)

/-- Negative non-tautology witness for `PaperLib.CategoryTheory.IsSourceMorphism` on
`ModuleCat ℚ`. -/
theorem exists_not_isSourceMorphism_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ, ¬ IsSourceMorphism f :=
  ⟨𝟙 (ModuleCat.of ℚ ℚ), fun h ↦ TauCeti.not_isLeftAlmostSplit_id _ h.isLeftAlmostSplit⟩
end Witnesses
end PaperLib.CategoryTheory
