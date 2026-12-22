module

public import PaperLib.CategoryTheory.Monoidal.CartesianLens.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Symmetric Monoidal Category of Asymmetric Cartesian Lenses

Given a braided (hence symmetric) cartesian monoidal category `C`, two monomorphic cartesian lenses
`f₁ : CartesianLens C V₁ S₁` and `f₂ : CartesianLens C V₂ S₂` compose in parallel on the product
view `V₁ ⊗ V₂` and product source `S₁ ⊗ S₂` via the middle-four interchange morphism `tensorμ`:
their parallel tensor product `f₁.tensor f₂` reads out via `f₁.get ⊗ₘ f₂.get` and updates via
`tensorμ S₁ S₂ V₁ V₂ ≫ (f₁.put ⊗ₘ f₂.put)`.

This module develops the parallel monoidal algebra of asymmetric cartesian lenses and packages them
into the symmetric monoidal category `CartesianLensCat C`:

1. **Monoidal core groupoid and opposite symmetry**: canonical `MonoidalCategory`,
   `BraidedCategory`, and `SymmetricCategory` scoped instances on `Core C` (making
   `Core.inclusion C` strict braided monoidal), together with `SymmetricCategory Cᵒᵖ` for
   symmetric monoidal `C`.
2. **Parallel tensor product, whiskering, and behavioral law preservation**: `CartesianLens.tensor`,
   `CartesianLens.whiskerLeft`, and `CartesianLens.whiskerRight`, generalized-element update
   formulas (`lift_tensor_put`, `lift_whiskerLeft_put`, `lift_whiskerRight_put`), bifunctoriality
   (`id_tensor_id`, `tensor_comp`), isomorphism equivariance and coordinate braiding
   (`ofIso_tensor`, `comp_ofIso_eq_ofIso_comp_iff`, `sndProj_comp_ofIso_braiding`), and
   preservation of `IsPutGet`, `IsGetPut`, `IsPutPut`, `IsWellBehaved`, `IsPutGetPutPut`, and
   `IsVeryWellBehaved`.
3. **Symmetric monoidal category and canonical functors**: the object-wrapped category
   `CartesianLensCat C` equipped with `MonoidalCategory`, `BraidedCategory`, and
   `SymmetricCategory`, the faithful strict braided monoidal core embedding
   `CartesianLensCat.coreFunctor : Core C ⥤ CartesianLensCat C`, and the strict braided monoidal
   contravariant readout functor `CartesianLensCat.getFunctor : CartesianLensCat C ⥤ Cᵒᵖ` (together
   with non-faithfulness of `getFunctor Type`).
4. **Isomorphism with opposite diagonal monoidal optics**: the full subcategory `DiagOpticCat C` of
   `OpticCat C C C` on diagonal pairs `⟨X, X⟩`, strict mutually inverse functors
   `CartesianLensCat.toDiagOpticOpFunctor` and `CartesianLensCat.fromDiagOpticOpFunctor`, and the
   resulting categorical equivalence `CartesianLensCat.diagOpticOpEquivalence`.

All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Core.instMonoidalCategory`,
  `PaperLib.CategoryTheory.Core.instBraidedCategory`,
  `PaperLib.CategoryTheory.Core.instSymmetricCategory`,
  `PaperLib.CategoryTheory.instSymmetricCategoryOp`.
- `PaperLib.CategoryTheory.CartesianLens.tensor`,
  `PaperLib.CategoryTheory.CartesianLens.whiskerLeft`,
  `PaperLib.CategoryTheory.CartesianLens.whiskerRight`.
- `PaperLib.CategoryTheory.CartesianLens.instIsPutGetTensor`,
  `PaperLib.CategoryTheory.CartesianLens.instIsGetPutTensor`,
  `PaperLib.CategoryTheory.CartesianLens.instIsPutPutTensor`,
  `PaperLib.CategoryTheory.CartesianLens.instIsWellBehavedTensor`,
  `PaperLib.CategoryTheory.CartesianLens.instIsPutGetPutPutTensor`,
  `PaperLib.CategoryTheory.CartesianLens.instIsVeryWellBehavedTensor`.
- `PaperLib.CategoryTheory.CartesianLensCat`,
  `PaperLib.CategoryTheory.CartesianLensCat.ofIso`,
  `PaperLib.CategoryTheory.CartesianLensCat.instCategory`,
  `PaperLib.CategoryTheory.CartesianLensCat.instMonoidalCategory`,
  `PaperLib.CategoryTheory.CartesianLensCat.instBraidedCategory`,
  `PaperLib.CategoryTheory.CartesianLensCat.instSymmetricCategory`.
- `PaperLib.CategoryTheory.CartesianLensCat.coreFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.getFunctor`,
  `PaperLib.CategoryTheory.DiagOpticCat`,
  `PaperLib.CategoryTheory.CartesianLensCat.toDiagOpticOpFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.fromDiagOpticOpFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.diagOpticOpEquivalence`.

## Main results

- Generalized-element and bifunctorial tensor identities:
  `PaperLib.CategoryTheory.CartesianLens.lift_tensor_put`,
  `PaperLib.CategoryTheory.CartesianLens.id_tensor_id`,
  `PaperLib.CategoryTheory.CartesianLens.tensor_comp`,
  `PaperLib.CategoryTheory.CartesianLens.ofIso_tensor`,
  `PaperLib.CategoryTheory.CartesianLens.comp_ofIso_eq_ofIso_comp_iff`,
  `PaperLib.CategoryTheory.CartesianLens.sndProj_comp_ofIso_braiding`.
- Functor properties and non-faithfulness:
  `PaperLib.CategoryTheory.CartesianLensCat.instFaithfulCoreFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.instMonoidalCoreFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.instBraidedCoreFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.instMonoidalGetFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.instBraidedGetFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.not_faithful_getFunctor_type`.
- Strict isomorphism with opposite diagonal optics:
  `PaperLib.CategoryTheory.CartesianLensCat.toDiagOpticOpFunctor_comp_fromDiagOpticOpFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.fromDiagOpticOpFunctor_comp_toDiagOpticOpFunctor`,
  `PaperLib.CategoryTheory.CartesianLensCat.instIsEquivalenceToDiagOpticOpFunctor`.

## References

- Mitchell Riley, *Categories of Optics* (2018), `doi:10.48550/arxiv.1809.00738`.
- Bryce Clarke, Derek Elkins, Jeremy Gibbons, Fosco Loregian, Bartosz Milewski, Emily Pillmore,
  and Mario Román, *Profunctor Optics, a Categorical Update*, Compositionality **6** (2024),
  `doi:10.32408/compositionality-6-1`.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York (1971), `doi:10.1007/978-1-4612-9839-7`.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications **50**, Cambridge University Press (1994),
  `doi:10.1017/cbo9780511525858`.
* Matt Wilson, *Categories of tagged lenses*, arXiv:2607.25706 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open CartesianMonoidalCategory MonoidalCategory Opposite

universe v u

/-! ### 1. Monoidal Structure on `Core C` and Opposite Symmetry -/

namespace Core

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Monoidal structure data on the core groupoid `Core C`, inherited objectwise and on isomorphisms
from `C`. -/
scoped instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (_root_.CategoryTheory.Core C) where
  tensorObj X Y := ⟨X.of ⊗ Y.of⟩
  whiskerLeft X _ _ f := ⟨whiskerLeftIso X.of f.iso⟩
  whiskerRight f Y := ⟨whiskerRightIso f.iso Y.of⟩
  tensorHom f g := ⟨f.iso ⊗ᵢ g.iso⟩
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := _root_.CategoryTheory.Core.isoMk (α_ X.of Y.of Z.of)
  leftUnitor X := _root_.CategoryTheory.Core.isoMk (λ_ X.of)
  rightUnitor X := _root_.CategoryTheory.Core.isoMk (ρ_ X.of)

@[simp, grind =] lemma tensorObj_of (X Y : _root_.CategoryTheory.Core C) :
    (X ⊗ Y).of = X.of ⊗ Y.of := rfl

@[simp, grind =] lemma tensorUnit_of :
    (𝟙_ (_root_.CategoryTheory.Core C)).of = 𝟙_ C := rfl

@[simp, grind =]
lemma whiskerLeft_iso (X : _root_.CategoryTheory.Core C)
    {Y₁ Y₂ : _root_.CategoryTheory.Core C} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).iso = whiskerLeftIso X.of f.iso := rfl

@[simp, grind =]
lemma whiskerRight_iso {X₁ X₂ : _root_.CategoryTheory.Core C} (f : X₁ ⟶ X₂)
    (Y : _root_.CategoryTheory.Core C) :
    (f ▷ Y).iso = whiskerRightIso f.iso Y.of := rfl

@[simp, grind =]
lemma tensorHom_iso {X₁ Y₁ X₂ Y₂ : _root_.CategoryTheory.Core C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).iso = f.iso ⊗ᵢ g.iso := rfl

@[simp, grind =]
lemma associator_hom_iso (X Y Z : _root_.CategoryTheory.Core C) :
    (α_ X Y Z).hom.iso = α_ X.of Y.of Z.of := rfl

@[simp, grind =]
lemma associator_inv_iso (X Y Z : _root_.CategoryTheory.Core C) :
    (α_ X Y Z).inv.iso = (α_ X.of Y.of Z.of).symm := rfl

@[simp, grind =] lemma leftUnitor_hom_iso (X : _root_.CategoryTheory.Core C) :
    (λ_ X).hom.iso = λ_ X.of := rfl

@[simp, grind =] lemma leftUnitor_inv_iso (X : _root_.CategoryTheory.Core C) :
    (λ_ X).inv.iso = (λ_ X.of).symm := rfl

@[simp, grind =] lemma rightUnitor_hom_iso (X : _root_.CategoryTheory.Core C) :
    (ρ_ X).hom.iso = ρ_ X.of := rfl

@[simp, grind =] lemma rightUnitor_inv_iso (X : _root_.CategoryTheory.Core C) :
    (ρ_ X).inv.iso = (ρ_ X.of).symm := rfl

/-- Monoidal category structure on `Core C`, induced along the faithful inclusion
`Core.inclusion C : Core C ⥤ C`. -/
scoped instance instMonoidalCategory : MonoidalCategory (_root_.CategoryTheory.Core C) :=
  Monoidal.induced (_root_.CategoryTheory.Core.inclusion C)
    { μIso := fun _ _ ↦ Iso.refl _
      εIso := Iso.refl _ }

/-- The inclusion functor `Core.inclusion C : Core C ⥤ C` is strict monoidal. -/
scoped instance instMonoidalInclusion :
    (_root_.CategoryTheory.Core.inclusion C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

@[simp] lemma inclusion_ε :
    Functor.LaxMonoidal.ε (_root_.CategoryTheory.Core.inclusion C) = 𝟙 (𝟙_ C) := rfl

@[simp] lemma inclusion_η :
    Functor.OplaxMonoidal.η (_root_.CategoryTheory.Core.inclusion C) = 𝟙 (𝟙_ C) := rfl

@[simp]
lemma inclusion_μ (X Y : _root_.CategoryTheory.Core C) :
    Functor.LaxMonoidal.μ (_root_.CategoryTheory.Core.inclusion C) X Y = 𝟙 (X.of ⊗ Y.of) := rfl

@[simp]
lemma inclusion_δ (X Y : _root_.CategoryTheory.Core C) :
    Functor.OplaxMonoidal.δ (_root_.CategoryTheory.Core.inclusion C) X Y = 𝟙 (X.of ⊗ Y.of) := rfl

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Braided monoidal structure on `Core C` inherited from `C`. -/
scoped instance instBraidedCategory : BraidedCategory (_root_.CategoryTheory.Core C) :=
  .ofFaithful (_root_.CategoryTheory.Core.inclusion C) fun X Y ↦
    _root_.CategoryTheory.Core.isoMk (β_ X.of Y.of)

@[simp, grind =] lemma braiding_hom_iso (X Y : _root_.CategoryTheory.Core C) :
    (β_ X Y).hom.iso = β_ X.of Y.of := rfl

@[simp, grind =]
lemma braiding_inv_iso (X Y : _root_.CategoryTheory.Core C) :
    (β_ X Y).inv.iso = (β_ X.of Y.of).symm := rfl

/-- The inclusion functor `Core.inclusion C : Core C ⥤ C` is braided monoidal. -/
scoped instance instBraidedInclusion :
    (_root_.CategoryTheory.Core.inclusion C).Braided where

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Symmetric monoidal structure on `Core C` inherited from `C`. -/
scoped instance instSymmetricCategory : SymmetricCategory (_root_.CategoryTheory.Core C) :=
  .ofFaithful (_root_.CategoryTheory.Core.inclusion C)

end Symmetric

end Core

/-- The opposite category `Cᵒᵖ` of a symmetric monoidal category `C` is symmetric monoidal. -/
scoped instance instSymmetricCategoryOp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : SymmetricCategory Cᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)

/-! ### 2. Parallel Tensor Product, Whiskering, and Law Preservation on `CartesianLens` -/

namespace CartesianLens

section IsomorphismNaturality

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Naturality criterion for isomorphism lenses: given lenses `f : CartesianLens C V S` and
`f' : CartesianLens C V' S'` together with isomorphisms `eV : V ≅ V'` and `eS : S ≅ S'` in `C`,
`f.comp (ofIso eS) = (ofIso eV).comp f'` holds if and only if `f.get ≫ eV.hom = eS.hom ≫ f'.get`
and `f.put ≫ eS.hom = (eS.hom ⊗ₘ eV.hom) ≫ f'.put`. -/
lemma comp_ofIso_eq_ofIso_comp_iff {V S V' S' : C}
    (f : CartesianLens C V S) (f' : CartesianLens C V' S') (eV : V ≅ V') (eS : S ≅ S') :
    f.comp (ofIso eS) = (ofIso eV).comp f' ↔
      f.get ≫ eV.hom = eS.hom ≫ f'.get ∧ f.put ≫ eS.hom = (eS.hom ⊗ₘ eV.hom) ≫ f'.put := by
  rw [CartesianLens.ext_iff, comp_get, comp_get, comp_put, comp_put,
    ofIso_get, ofIso_get, ofIso_put, ofIso_put]
  have hget : (eS.inv ≫ f.get = f'.get ≫ eV.inv) ↔ (f.get ≫ eV.hom = eS.hom ≫ f'.get) := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  have hput_lhs : lift (fst S' V) ((eS.inv ▷ V) ≫ f.put) ≫ snd S' S ≫ eS.hom =
      (eS.inv ▷ V) ≫ f.put ≫ eS.hom := by
    rw [← Category.assoc, lift_snd, Category.assoc]
  have hput_rhs : lift (fst S' V) ((f'.get ▷ V) ≫ snd V' V ≫ eV.hom) ≫ f'.put =
      (S' ◁ eV.hom) ≫ f'.put := by
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hget, hput_lhs, hput_rhs]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [tensorHom_def] using (eS.hom ▷ V) ≫= h
  · simpa [tensorHom_def] using (eS.inv ▷ V) ≫= h

private lemma hom_ext_tensor_prod {S₁ S₂ V₁ V₂ T : C}
    {h₁ h₂ : (S₁ ⊗ S₂) ⊗ (V₁ ⊗ V₂) ⟶ T}
    (H : ∀ {Γ : C} (s₁ : Γ ⟶ S₁) (s₂ : Γ ⟶ S₂) (v₁ : Γ ⟶ V₁) (v₂ : Γ ⟶ V₂),
      lift (lift s₁ s₂) (lift v₁ v₂) ≫ h₁ = lift (lift s₁ s₂) (lift v₁ v₂) ≫ h₂) :
    h₁ = h₂ := by
  have key := H (fst _ _ ≫ fst S₁ S₂) (fst _ _ ≫ snd S₁ S₂)
    (snd _ _ ≫ fst V₁ V₂) (snd _ _ ≫ snd V₁ V₂)
  have hid : lift (lift (fst (S₁ ⊗ S₂) (V₁ ⊗ V₂) ≫ fst S₁ S₂)
      (fst (S₁ ⊗ S₂) (V₁ ⊗ V₂) ≫ snd S₁ S₂))
      (lift (snd (S₁ ⊗ S₂) (V₁ ⊗ V₂) ≫ fst V₁ V₂)
      (snd (S₁ ⊗ S₂) (V₁ ⊗ V₂) ≫ snd V₁ V₂)) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;> simp
  rwa [hid, Category.id_comp, Category.id_comp] at key

end IsomorphismNaturality

section TensorAndWhisker

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

private lemma lift_tensorμ {Γ : C} (S₁ S₂ V₁ V₂ : C)
    (s₁ : Γ ⟶ S₁) (s₂ : Γ ⟶ S₂) (v₁ : Γ ⟶ V₁) (v₂ : Γ ⟶ V₂) :
    lift (lift s₁ s₂) (lift v₁ v₂) ≫ tensorμ S₁ S₂ V₁ V₂ =
      lift (lift s₁ v₁) (lift s₂ v₂) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Parallel tensor product `f₁.tensor f₂ : CartesianLens C (V₁ ⊗ V₂) (S₁ ⊗ S₂)` of two cartesian
lenses `f₁ : CartesianLens C V₁ S₁` and `f₂ : CartesianLens C V₂ S₂`, with readout
`f₁.get ⊗ₘ f₂.get` and update `tensorμ S₁ S₂ V₁ V₂ ≫ (f₁.put ⊗ₘ f₂.put)`. -/
@[expose]
def tensor {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁) (f₂ : CartesianLens C V₂ S₂) :
    CartesianLens C (V₁ ⊗ V₂) (S₁ ⊗ S₂) :=
  ⟨f₁.get ⊗ₘ f₂.get, tensorμ S₁ S₂ V₁ V₂ ≫ (f₁.put ⊗ₘ f₂.put)⟩

/-- Definitional unfolding of `CartesianLens.tensor f₁ f₂`. -/
lemma tensor_def {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) :
    f₁.tensor f₂ = ⟨f₁.get ⊗ₘ f₂.get, tensorμ S₁ S₂ V₁ V₂ ≫ (f₁.put ⊗ₘ f₂.put)⟩ := rfl

/-- The readout morphism of `f₁.tensor f₂` is `f₁.get ⊗ₘ f₂.get`. -/
@[simp, grind =]
lemma tensor_get {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) :
    (f₁.tensor f₂).get = f₁.get ⊗ₘ f₂.get := rfl

/-- The update morphism of `f₁.tensor f₂` is `tensorμ S₁ S₂ V₁ V₂ ≫ (f₁.put ⊗ₘ f₂.put)`. -/
@[simp, grind =]
lemma tensor_put {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) :
    (f₁.tensor f₂).put = tensorμ S₁ S₂ V₁ V₂ ≫ (f₁.put ⊗ₘ f₂.put) := rfl

/-- Generalized-element evaluation of `(f₁.tensor f₂).put` on `lift (lift s₁ s₂) (lift v₁ v₂)`. -/
@[reassoc, grind =]
lemma lift_tensor_put {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) {Γ : C} (s₁ : Γ ⟶ S₁) (s₂ : Γ ⟶ S₂)
    (v₁ : Γ ⟶ V₁) (v₂ : Γ ⟶ V₂) :
    lift (lift s₁ s₂) (lift v₁ v₂) ≫ (f₁.tensor f₂).put =
      lift (lift s₁ v₁ ≫ f₁.put) (lift s₂ v₂ ≫ f₂.put) := by
  rw [tensor_put, ← Category.assoc, lift_tensorμ, lift_map]

/-- Left whiskering `whiskerLeft X f : CartesianLens C (X ⊗ V) (X ⊗ S)` of a cartesian lens
`f : CartesianLens C V S` by an object `X : C`, defined as `(CartesianLens.id X).tensor f`. -/
@[expose]
def whiskerLeft (X : C) {V S : C} (f : CartesianLens C V S) : CartesianLens C (X ⊗ V) (X ⊗ S) :=
  (CartesianLens.id X).tensor f

/-- Definitional unfolding of `CartesianLens.whiskerLeft X f`. -/
lemma whiskerLeft_def (X : C) {V S : C} (f : CartesianLens C V S) :
    whiskerLeft X f = (CartesianLens.id X).tensor f := rfl

/-- The readout morphism of `whiskerLeft X f` is `X ◁ f.get`. -/
@[simp, grind =]
lemma whiskerLeft_get (X : C) {V S : C} (f : CartesianLens C V S) :
    (whiskerLeft X f).get = X ◁ f.get := by
  simp [whiskerLeft_def]

/-- The update morphism of `whiskerLeft X f` is `tensorμ X S X V ≫ (snd X X ⊗ₘ f.put)`. -/
@[simp, grind =]
lemma whiskerLeft_put (X : C) {V S : C} (f : CartesianLens C V S) :
    (whiskerLeft X f).put = tensorμ X S X V ≫ (snd X X ⊗ₘ f.put) := rfl

/-- Generalized-element evaluation of `(whiskerLeft X f).put`. -/
@[reassoc, grind =]
lemma lift_whiskerLeft_put (X : C) {V S : C} (f : CartesianLens C V S)
    {Γ : C} (x : Γ ⟶ X) (s : Γ ⟶ S) (x' : Γ ⟶ X) (v : Γ ⟶ V) :
    lift (lift x s) (lift x' v) ≫ (whiskerLeft X f).put = lift x' (lift s v ≫ f.put) := by
  rw [whiskerLeft_def, lift_tensor_put, id_put, lift_snd]

/-- Right whiskering `f.whiskerRight Y : CartesianLens C (V ⊗ Y) (S ⊗ Y)` of a cartesian lens
`f : CartesianLens C V S` by an object `Y : C`, defined as `f.tensor (CartesianLens.id Y)`. -/
@[expose]
def whiskerRight {V S : C} (f : CartesianLens C V S) (Y : C) : CartesianLens C (V ⊗ Y) (S ⊗ Y) :=
  f.tensor (CartesianLens.id Y)

/-- Definitional unfolding of `CartesianLens.whiskerRight f Y`. -/
lemma whiskerRight_def {V S : C} (f : CartesianLens C V S) (Y : C) :
    f.whiskerRight Y = f.tensor (CartesianLens.id Y) := rfl

/-- The readout morphism of `f.whiskerRight Y` is `f.get ▷ Y`. -/
@[simp, grind =]
lemma whiskerRight_get {V S : C} (f : CartesianLens C V S) (Y : C) :
    (f.whiskerRight Y).get = f.get ▷ Y := by
  simp [whiskerRight_def]

/-- The update morphism of `f.whiskerRight Y` is `tensorμ S Y V Y ≫ (f.put ⊗ₘ snd Y Y)`. -/
@[simp, grind =]
lemma whiskerRight_put {V S : C} (f : CartesianLens C V S) (Y : C) :
    (f.whiskerRight Y).put = tensorμ S Y V Y ≫ (f.put ⊗ₘ snd Y Y) := rfl

/-- Generalized-element evaluation of `(f.whiskerRight Y).put`. -/
@[reassoc, grind =]
lemma lift_whiskerRight_put {V S : C} (f : CartesianLens C V S) (Y : C)
    {Γ : C} (s : Γ ⟶ S) (y : Γ ⟶ Y) (v : Γ ⟶ V) (y' : Γ ⟶ Y) :
    lift (lift s y) (lift v y') ≫ (f.whiskerRight Y).put = lift (lift s v ≫ f.put) y' := by
  rw [whiskerRight_def, lift_tensor_put, id_put, lift_snd]

/-- Tensoring two identity cartesian lenses yields the identity lens on `V₁ ⊗ V₂`. -/
@[simp]
lemma id_tensor_id (V₁ V₂ : C) :
    (CartesianLens.id (C := C) V₁).tensor (CartesianLens.id V₂) = CartesianLens.id (V₁ ⊗ V₂) := by
  apply CartesianLens.ext
  · simp
  · simp only [tensor_put, id_put]
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Interchange law (bifunctoriality) of `CartesianLens.tensor` with sequential composition
`CartesianLens.comp`. -/
lemma tensor_comp {V₁ V₁' V₁'' V₂ V₂' V₂'' : C}
    (f₁ : CartesianLens C V₁ V₁') (g₁ : CartesianLens C V₁' V₁'')
    (f₂ : CartesianLens C V₂ V₂') (g₂ : CartesianLens C V₂' V₂'') :
    (f₁.comp g₁).tensor (f₂.comp g₂) = (f₁.tensor f₂).comp (g₁.tensor g₂) := by
  apply CartesianLens.ext
  · simp
  · apply hom_ext_tensor_prod
    intro Γ s₁ s₂ v₁ v₂
    rw [lift_tensor_put, lift_comp_put, lift_comp_put, lift_comp_put, tensor_get, lift_map,
      lift_tensor_put, lift_tensor_put]

/-- Left whiskering an identity lens yields the identity lens on the tensor product. -/
@[simp]
lemma whiskerLeft_id (W V : C) :
    whiskerLeft W (CartesianLens.id V) = CartesianLens.id (W ⊗ V) :=
  id_tensor_id W V

/-- Right whiskering an identity lens yields the identity lens on the tensor product. -/
@[simp]
lemma id_whiskerRight (V W : C) :
    (CartesianLens.id (C := C) V).whiskerRight W = CartesianLens.id (V ⊗ W) :=
  id_tensor_id V W

/-- Left whiskering distributes over sequential lens composition. -/
lemma whiskerLeft_comp (W : C) {V V' V'' : C}
    (f : CartesianLens C V V') (g : CartesianLens C V' V'') :
    whiskerLeft W (f.comp g) = (whiskerLeft W f).comp (whiskerLeft W g) := by
  rw [whiskerLeft_def, whiskerLeft_def, whiskerLeft_def, ← tensor_comp, id_comp]

/-- Right whiskering distributes over sequential lens composition. -/
lemma comp_whiskerRight {V V' V'' : C}
    (f : CartesianLens C V V') (g : CartesianLens C V' V'') (W : C) :
    (f.comp g).whiskerRight W = (f.whiskerRight W).comp (g.whiskerRight W) := by
  rw [whiskerRight_def, whiskerRight_def, whiskerRight_def, ← tensor_comp, id_comp]

/-- Decomposition of `f₁.tensor f₂` as `(f₁.whiskerRight V₂).comp (whiskerLeft S₁ f₂)`. -/
lemma whiskerRight_comp_whiskerLeft {V₁ S₁ V₂ S₂ : C}
    (f₁ : CartesianLens C V₁ S₁) (f₂ : CartesianLens C V₂ S₂) :
    (f₁.whiskerRight V₂).comp (whiskerLeft S₁ f₂) = f₁.tensor f₂ := by
  rw [whiskerRight_def, whiskerLeft_def, ← tensor_comp, comp_id, id_comp]

/-- Decomposition of `f₁.tensor f₂` as `(whiskerLeft V₁ f₂).comp (f₁.whiskerRight S₂)`. -/
lemma whiskerLeft_comp_whiskerRight {V₁ S₁ V₂ S₂ : C}
    (f₁ : CartesianLens C V₁ S₁) (f₂ : CartesianLens C V₂ S₂) :
    (whiskerLeft V₁ f₂).comp (f₁.whiskerRight S₂) = f₁.tensor f₂ := by
  rw [whiskerLeft_def, whiskerRight_def, ← tensor_comp, id_comp, comp_id]

/-- `CartesianLens.ofIso` commutes with parallel tensor products of isomorphisms. -/
@[simp]
lemma ofIso_tensor {V₁ S₁ V₂ S₂ : C} (e₁ : V₁ ≅ S₁) (e₂ : V₂ ≅ S₂) :
    (CartesianLens.ofIso e₁).tensor (CartesianLens.ofIso e₂) = CartesianLens.ofIso (e₁ ⊗ᵢ e₂) := by
  apply CartesianLens.ext
  · simp
  · apply hom_ext_tensor_prod
    intro Γ s₁ s₂ v₁ v₂
    rw [lift_tensor_put]
    simp

/-- Composing the second-coordinate projection lens `sndProj U V` with the braiding isomorphism
lens `ofIso (β_ U V)` yields the first-coordinate projection lens `fstProj V U`. -/
@[simp]
theorem sndProj_comp_ofIso_braiding (U V : C) :
    (sndProj U V).comp (ofIso (β_ U V)) = fstProj V U := by
  apply CartesianLens.ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-! ### 3. Preservation of Behavioral Lens Laws under Tensoring and Whiskering -/

/-- Parallel tensor product `f₁.tensor f₂` preserves `IsPutGet`. -/
instance instIsPutGetTensor {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) [f₁.IsPutGet] [f₂.IsPutGet] :
    (f₁.tensor f₂).IsPutGet where
  put_get := by
    rw [tensor_put, tensor_get, Category.assoc, tensorHom_comp_tensorHom, put_get, put_get]
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Parallel tensor product `f₁.tensor f₂` preserves `IsGetPut`. -/
instance instIsGetPutTensor {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) [f₁.IsGetPut] [f₂.IsGetPut] :
    (f₁.tensor f₂).IsGetPut :=
  IsGetPut.of_lift fun {Γ} s ↦ by
    calc
      lift s (s ≫ (f₁.tensor f₂).get) ≫ (f₁.tensor f₂).put
        = lift (lift (s ≫ fst S₁ S₂) (s ≫ snd S₁ S₂))
            (lift ((s ≫ fst S₁ S₂) ≫ f₁.get) ((s ≫ snd S₁ S₂) ≫ f₂.get)) ≫
            (f₁.tensor f₂).put := by
            congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply CartesianMonoidalCategory.hom_ext <;> simp
      _ = lift (lift (s ≫ fst S₁ S₂) ((s ≫ fst S₁ S₂) ≫ f₁.get) ≫ f₁.put)
            (lift (s ≫ snd S₁ S₂) ((s ≫ snd S₁ S₂) ≫ f₂.get) ≫ f₂.put) :=
            lift_tensor_put f₁ f₂ _ _ _ _
      _ = s := by
            rw [CartesianLens.lift_get_put, CartesianLens.lift_get_put, lift_comp_fst_snd]

/-- Parallel tensor product `f₁.tensor f₂` preserves `IsPutPut`. -/
instance instIsPutPutTensor {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) [f₁.IsPutPut] [f₂.IsPutPut] :
    (f₁.tensor f₂).IsPutPut :=
  IsPutPut.of_lift fun {Γ} s u v ↦ by
    calc
      lift (lift s u ≫ (f₁.tensor f₂).put) v ≫ (f₁.tensor f₂).put
        = lift (lift (lift (s ≫ fst S₁ S₂) (s ≫ snd S₁ S₂))
              (lift (u ≫ fst V₁ V₂) (u ≫ snd V₁ V₂)) ≫ (f₁.tensor f₂).put)
            (lift (v ≫ fst V₁ V₂) (v ≫ snd V₁ V₂)) ≫ (f₁.tensor f₂).put := by
            simp only [lift_comp_fst_snd]
      _ = lift (lift (s ≫ fst S₁ S₂) (v ≫ fst V₁ V₂) ≫ f₁.put)
            (lift (s ≫ snd S₁ S₂) (v ≫ snd V₁ V₂) ≫ f₂.put) := by
            rw [lift_tensor_put, lift_tensor_put, lift_put_put, lift_put_put]
      _ = lift (lift (s ≫ fst S₁ S₂) (s ≫ snd S₁ S₂))
            (lift (v ≫ fst V₁ V₂) (v ≫ snd V₁ V₂)) ≫ (f₁.tensor f₂).put :=
            (lift_tensor_put f₁ f₂ _ _ _ _).symm
      _ = lift s v ≫ (f₁.tensor f₂).put := by simp only [lift_comp_fst_snd]

/-- Parallel tensor product `f₁.tensor f₂` preserves `IsWellBehaved`. -/
instance instIsWellBehavedTensor {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) [f₁.IsWellBehaved] [f₂.IsWellBehaved] :
    (f₁.tensor f₂).IsWellBehaved where

/-- Parallel tensor product `f₁.tensor f₂` preserves `IsPutGetPutPut`. -/
instance instIsPutGetPutPutTensor {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) [f₁.IsPutGetPutPut] [f₂.IsPutGetPutPut] :
    (f₁.tensor f₂).IsPutGetPutPut where

/-- Parallel tensor product `f₁.tensor f₂` preserves `IsVeryWellBehaved`. -/
instance instIsVeryWellBehavedTensor {V₁ S₁ V₂ S₂ : C} (f₁ : CartesianLens C V₁ S₁)
    (f₂ : CartesianLens C V₂ S₂) [f₁.IsVeryWellBehaved] [f₂.IsVeryWellBehaved] :
    (f₁.tensor f₂).IsVeryWellBehaved where

/-- Left whiskering `whiskerLeft X f` preserves `IsPutGet`. -/
instance instIsPutGetWhiskerLeft (X : C) {V S : C} (f : CartesianLens C V S) [f.IsPutGet] :
    (whiskerLeft X f).IsPutGet :=
  whiskerLeft_def X f ▸ inferInstance

/-- Left whiskering `whiskerLeft X f` preserves `IsGetPut`. -/
instance instIsGetPutWhiskerLeft (X : C) {V S : C} (f : CartesianLens C V S) [f.IsGetPut] :
    (whiskerLeft X f).IsGetPut :=
  whiskerLeft_def X f ▸ inferInstance

/-- Left whiskering `whiskerLeft X f` preserves `IsPutPut`. -/
instance instIsPutPutWhiskerLeft (X : C) {V S : C} (f : CartesianLens C V S) [f.IsPutPut] :
    (whiskerLeft X f).IsPutPut :=
  whiskerLeft_def X f ▸ inferInstance

/-- Left whiskering `whiskerLeft X f` preserves `IsWellBehaved`. -/
instance instIsWellBehavedWhiskerLeft (X : C) {V S : C} (f : CartesianLens C V S)
    [f.IsWellBehaved] : (whiskerLeft X f).IsWellBehaved :=
  whiskerLeft_def X f ▸ inferInstance

/-- Left whiskering `whiskerLeft X f` preserves `IsPutGetPutPut`. -/
instance instIsPutGetPutPutWhiskerLeft (X : C) {V S : C} (f : CartesianLens C V S)
    [f.IsPutGetPutPut] : (whiskerLeft X f).IsPutGetPutPut :=
  whiskerLeft_def X f ▸ inferInstance

/-- Left whiskering `whiskerLeft X f` preserves `IsVeryWellBehaved`. -/
instance instIsVeryWellBehavedWhiskerLeft (X : C) {V S : C} (f : CartesianLens C V S)
    [f.IsVeryWellBehaved] : (whiskerLeft X f).IsVeryWellBehaved :=
  whiskerLeft_def X f ▸ inferInstance

/-- Right whiskering `f.whiskerRight Y` preserves `IsPutGet`. -/
instance instIsPutGetWhiskerRight {V S : C} (f : CartesianLens C V S) (Y : C) [f.IsPutGet] :
    (f.whiskerRight Y).IsPutGet :=
  whiskerRight_def f Y ▸ inferInstance

/-- Right whiskering `f.whiskerRight Y` preserves `IsGetPut`. -/
instance instIsGetPutWhiskerRight {V S : C} (f : CartesianLens C V S) (Y : C) [f.IsGetPut] :
    (f.whiskerRight Y).IsGetPut :=
  whiskerRight_def f Y ▸ inferInstance

/-- Right whiskering `f.whiskerRight Y` preserves `IsPutPut`. -/
instance instIsPutPutWhiskerRight {V S : C} (f : CartesianLens C V S) (Y : C) [f.IsPutPut] :
    (f.whiskerRight Y).IsPutPut :=
  whiskerRight_def f Y ▸ inferInstance

/-- Right whiskering `f.whiskerRight Y` preserves `IsWellBehaved`. -/
instance instIsWellBehavedWhiskerRight {V S : C} (f : CartesianLens C V S) (Y : C)
    [f.IsWellBehaved] : (f.whiskerRight Y).IsWellBehaved :=
  whiskerRight_def f Y ▸ inferInstance

/-- Right whiskering `f.whiskerRight Y` preserves `IsPutGetPutPut`. -/
instance instIsPutGetPutPutWhiskerRight {V S : C} (f : CartesianLens C V S) (Y : C)
    [f.IsPutGetPutPut] : (f.whiskerRight Y).IsPutGetPutPut :=
  whiskerRight_def f Y ▸ inferInstance

/-- Right whiskering `f.whiskerRight Y` preserves `IsVeryWellBehaved`. -/
instance instIsVeryWellBehavedWhiskerRight {V S : C} (f : CartesianLens C V S) (Y : C)
    [f.IsVeryWellBehaved] : (f.whiskerRight Y).IsVeryWellBehaved :=
  whiskerRight_def f Y ▸ inferInstance

end TensorAndWhisker

end CartesianLens

/-! ### 4. Symmetric Monoidal Category `CartesianLensCat C` -/

/-- Object wrapper for the category `CartesianLensCat C` of monomorphic cartesian lenses over `C`,
where morphisms `X ⟶ Y` are lenses `CartesianLens C X.as Y.as` from view `X.as` to source `Y.as`. -/
@[ext]
structure CartesianLensCat (C : Type u) : Type u where
  /-- Wrap an object of `C` as an object of `CartesianLensCat C`. -/
  of ::
  /-- Underlying object in `C`. -/
  as : C

namespace CartesianLensCat

/-- `CartesianLensCat C` inherits `Inhabited` from `C`. -/
instance instInhabited {C : Type u} [Inhabited C] : Inhabited (CartesianLensCat C) :=
  ⟨.of default⟩

/-- `CartesianLensCat C` inherits `Nontrivial` from `C`. -/
instance instNontrivial {C : Type u} [Nontrivial C] : Nontrivial (CartesianLensCat C) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne C
  ⟨⟨.of x, .of y, fun h ↦ hxy (congrArg CartesianLensCat.as h)⟩⟩

section Category

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Category structure on `CartesianLensCat C` with morphisms `CartesianLens C X.as Y.as`,
identities `CartesianLens.id X.as`, and composition `CartesianLens.comp`. -/
instance instCategory : Category.{v} (CartesianLensCat C) where
  Hom X Y := CartesianLens C X.as Y.as
  id X := CartesianLens.id X.as
  comp f g := f.comp g
  id_comp f := CartesianLens.id_comp f
  comp_id f := CartesianLens.comp_id f
  assoc f g h := CartesianLens.comp_assoc f g h

/-- Identity morphism in `CartesianLensCat C` as `CartesianLens.id X.as`. -/
@[simp]
lemma id_eq (X : CartesianLensCat C) : (𝟙 X : X ⟶ X) = CartesianLens.id X.as := rfl

/-- Composition of morphisms in `CartesianLensCat C` as `CartesianLens.comp`. -/
@[simp]
lemma comp_eq {X Y Z : CartesianLensCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = f.comp g := rfl

/-- Readout morphism of the identity lens `𝟙 X` in `CartesianLensCat C`. -/
@[simp, grind =]
lemma id_get (X : CartesianLensCat C) : CartesianLens.get (𝟙 X) = 𝟙 X.as := rfl

/-- Update morphism of the identity lens `𝟙 X` in `CartesianLensCat C`. -/
@[simp, grind =]
lemma id_put (X : CartesianLensCat C) : CartesianLens.put (𝟙 X) = snd X.as X.as := rfl

/-- Readout morphism of a composite `f ≫ g` in `CartesianLensCat C`. -/
@[simp, grind =]
lemma comp_get {X Y Z : CartesianLensCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    CartesianLens.get (f ≫ g) = g.get ≫ f.get := rfl

/-- Update morphism of a composite `f ≫ g` in `CartesianLensCat C`. -/
@[simp, grind =]
lemma comp_put {X Y Z : CartesianLensCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    CartesianLens.put (f ≫ g) = lift (fst Z.as X.as) ((g.get ▷ X.as) ≫ f.put) ≫ g.put := rfl

/-- Extensionality for morphisms in `CartesianLensCat C`. -/
@[ext]
lemma hom_ext {X Y : CartesianLensCat C} {f g : X ⟶ Y}
    (hget : f.get = g.get) (hput : f.put = g.put) : f = g :=
  CartesianLens.ext hget hput

/-- Lift an isomorphism `e : X ≅ Y` in `C` to an isomorphism
`CartesianLensCat.of X ≅ CartesianLensCat.of Y` in `CartesianLensCat C`. -/
@[expose, simps]
def ofIso {X Y : C} (e : X ≅ Y) : CartesianLensCat.of X ≅ CartesianLensCat.of Y where
  hom := CartesianLens.ofIso e
  inv := CartesianLens.ofIso e.symm
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- Definitional unfolding of `CartesianLensCat.ofIso e`. -/
lemma ofIso_def {X Y : C} (e : X ≅ Y) :
    ofIso e =
      { hom := CartesianLens.ofIso e
        inv := CartesianLens.ofIso e.symm
        hom_inv_id := by simp
        inv_hom_id := by simp } := rfl

/-- `CartesianLensCat.ofIso` sends `Iso.refl X` to `Iso.refl (.of X)`. -/
@[simp]
lemma ofIso_refl (X : C) : ofIso (Iso.refl X) = Iso.refl (CartesianLensCat.of X) := by
  ext <;> simp

/-- `CartesianLensCat.ofIso` preserves composition of isomorphisms (`e₁ ≪≫ e₂`). -/
@[simp]
lemma ofIso_trans {X Y Z : C} (e₁ : X ≅ Y) (e₂ : Y ≅ Z) :
    ofIso (e₁ ≪≫ e₂) = ofIso e₁ ≪≫ ofIso e₂ := by
  ext <;> simp

/-- `CartesianLensCat.ofIso` commutes with `.symm`. -/
@[simp]
lemma ofIso_symm {X Y : C} (e : X ≅ Y) : (ofIso e).symm = ofIso e.symm := rfl

end Category

section MonoidalAndSymmetric

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Monoidal structure data on `CartesianLensCat C` with unit `.of (𝟙_ C)`, object tensor
`.of (X.as ⊗ Y.as)`, morphism tensor `CartesianLens.tensor`, whiskerings
`CartesianLens.whiskerLeft` and `CartesianLens.whiskerRight`, and structural isomorphisms lifted via
`CartesianLensCat.ofIso`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (CartesianLensCat C) where
  tensorObj X Y := .of (X.as ⊗ Y.as)
  whiskerLeft X _ _ f := f.whiskerLeft X.as
  whiskerRight f Y := f.whiskerRight Y.as
  tensorHom f g := f.tensor g
  tensorUnit := .of (𝟙_ C)
  associator X Y Z := CartesianLensCat.ofIso (α_ X.as Y.as Z.as)
  leftUnitor X := CartesianLensCat.ofIso (λ_ X.as)
  rightUnitor X := CartesianLensCat.ofIso (ρ_ X.as)

@[simp, grind =] lemma tensorObj_as (X Y : CartesianLensCat C) : (X ⊗ Y).as = X.as ⊗ Y.as := rfl

@[simp, grind =] lemma tensorUnit_as : (𝟙_ (CartesianLensCat C)).as = 𝟙_ C := rfl

@[simp, grind =]
lemma tensorHom_eq {X₁ Y₁ X₂ Y₂ : CartesianLensCat C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) = f.tensor g := rfl

@[simp, grind =]
lemma whiskerLeft_eq (X : CartesianLensCat C) {Y₁ Y₂ : CartesianLensCat C} (f : Y₁ ⟶ Y₂) :
    (X ◁ f) = f.whiskerLeft X.as := rfl

@[simp, grind =]
lemma whiskerRight_eq {X₁ X₂ : CartesianLensCat C} (f : X₁ ⟶ X₂) (Y : CartesianLensCat C) :
    (f ▷ Y) = f.whiskerRight Y.as := rfl

@[simp, grind =]
lemma associator_hom (X Y Z : CartesianLensCat C) :
    (α_ X Y Z).hom = CartesianLens.ofIso (α_ X.as Y.as Z.as) := rfl

@[simp, grind =]
lemma associator_inv (X Y Z : CartesianLensCat C) :
    (α_ X Y Z).inv = CartesianLens.ofIso (α_ X.as Y.as Z.as).symm := rfl

@[simp, grind =]
lemma leftUnitor_hom (X : CartesianLensCat C) : (λ_ X).hom = CartesianLens.ofIso (λ_ X.as) := rfl

@[simp, grind =]
lemma leftUnitor_inv (X : CartesianLensCat C) :
    (λ_ X).inv = CartesianLens.ofIso (λ_ X.as).symm := rfl

@[simp, grind =]
lemma rightUnitor_hom (X : CartesianLensCat C) : (ρ_ X).hom = CartesianLens.ofIso (ρ_ X.as) := rfl

@[simp, grind =]
lemma rightUnitor_inv (X : CartesianLensCat C) :
    (ρ_ X).inv = CartesianLens.ofIso (ρ_ X.as).symm := rfl

/-- Monoidal category structure on `CartesianLensCat C`, constructed via
`MonoidalCategory.ofTensorHom`. -/
instance instMonoidalCategory : MonoidalCategory (CartesianLensCat C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ CartesianLens.id_tensor_id X₁.as X₂.as)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      (CartesianLens.tensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      change ((f₁.tensor f₂).tensor f₃).comp (CartesianLens.ofIso (α_ Y₁.as Y₂.as Y₃.as)) =
        (CartesianLens.ofIso (α_ X₁.as X₂.as X₃.as)).comp (f₁.tensor (f₂.tensor f₃))
      refine (CartesianLens.comp_ofIso_eq_ofIso_comp_iff _ _ _ _).mpr ⟨?_, ?_⟩
      · simp only [CartesianLens.tensor_get, associator_naturality]
      · simp only [CartesianLens.tensor_put, Category.assoc]
        rw [← whiskerRight_comp_tensorHom_assoc, associator_naturality,
          associator_monoidal_assoc, whiskerLeft_comp_tensorHom])
    (leftUnitor_naturality := fun {X Y} f ↦ by
      change ((CartesianLens.id (𝟙_ C)).tensor f).comp (CartesianLens.ofIso (λ_ Y.as)) =
        (CartesianLens.ofIso (λ_ X.as)).comp f
      refine (CartesianLens.comp_ofIso_eq_ofIso_comp_iff _ _ _ _).mpr ⟨by simp, ?_⟩
      simp [CartesianMonoidalCategory.leftUnitor_hom])
    (rightUnitor_naturality := fun {X Y} f ↦ by
      change (f.tensor (CartesianLens.id (𝟙_ C))).comp (CartesianLens.ofIso (ρ_ Y.as)) =
        (CartesianLens.ofIso (ρ_ X.as)).comp f
      refine (CartesianLens.comp_ofIso_eq_ofIso_comp_iff _ _ _ _).mpr ⟨by simp, ?_⟩
      simp [CartesianMonoidalCategory.rightUnitor_hom])
    (pentagon := fun W X Y Z ↦ by
      simp only [associator_hom, id_eq, ← CartesianLens.ofIso_refl, tensorHom_eq,
        CartesianLens.ofIso_tensor, comp_eq, CartesianLens.ofIso_trans]
      exact congrArg CartesianLens.ofIso (Iso.ext (by simp)))
    (triangle := fun X Y ↦ by
      simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, id_eq,
        ← CartesianLens.ofIso_refl, tensorHom_eq, CartesianLens.ofIso_tensor, comp_eq,
        CartesianLens.ofIso_trans]
      exact congrArg CartesianLens.ofIso (Iso.ext (by simp)))

/-- Braided monoidal category structure on `CartesianLensCat C` with braiding lifted from `C` via
`CartesianLensCat.ofIso (β_ X.as Y.as)`. -/
instance instBraidedCategory : BraidedCategory (CartesianLensCat C) where
  braiding X Y := CartesianLensCat.ofIso (β_ X.as Y.as)
  braiding_naturality_right X {Y Z} f := by
    change (f.whiskerLeft X.as).comp (CartesianLens.ofIso (β_ X.as Z.as)) =
      (CartesianLens.ofIso (β_ X.as Y.as)).comp (f.whiskerRight X.as)
    refine (CartesianLens.comp_ofIso_eq_ofIso_comp_iff _ _ _ _).mpr ⟨by simp, ?_⟩
    rw [CartesianLens.whiskerLeft_put, CartesianLens.whiskerRight_put, Category.assoc,
      BraidedCategory.braiding_naturality]
    have hμ : tensorμ X.as Z.as X.as Y.as ≫ (β_ (X.as ⊗ X.as) (Z.as ⊗ Y.as)).hom =
        ((β_ X.as Z.as).hom ⊗ₘ (β_ X.as Y.as).hom) ≫ tensorμ Z.as X.as Y.as X.as := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [-BraidedCategory.braiding_tensor_left_hom,
          -BraidedCategory.braiding_tensor_right_hom]
    rw [reassoc_of% hμ]
  braiding_naturality_left {X Y} f Z := by
    change (f.whiskerRight Z.as).comp (CartesianLens.ofIso (β_ Y.as Z.as)) =
      (CartesianLens.ofIso (β_ X.as Z.as)).comp (f.whiskerLeft Z.as)
    refine (CartesianLens.comp_ofIso_eq_ofIso_comp_iff _ _ _ _).mpr ⟨by simp, ?_⟩
    rw [CartesianLens.whiskerRight_put, CartesianLens.whiskerLeft_put, Category.assoc,
      BraidedCategory.braiding_naturality]
    have hμ : tensorμ Y.as Z.as X.as Z.as ≫ (β_ (Y.as ⊗ X.as) (Z.as ⊗ Z.as)).hom =
        ((β_ Y.as Z.as).hom ⊗ₘ (β_ X.as Z.as).hom) ≫ tensorμ Z.as Y.as Z.as X.as := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [-BraidedCategory.braiding_tensor_left_hom,
          -BraidedCategory.braiding_tensor_right_hom]
    rw [reassoc_of% hμ]
  hexagon_forward X Y Z := by
    simp only [ofIso_hom, associator_hom, whiskerRight_eq, whiskerLeft_eq,
      CartesianLens.whiskerRight_def, CartesianLens.whiskerLeft_def, ← CartesianLens.ofIso_refl,
      CartesianLens.ofIso_tensor, comp_eq, CartesianLens.ofIso_trans]
    exact congrArg CartesianLens.ofIso (Iso.ext (by simp))
  hexagon_reverse X Y Z := by
    simp only [ofIso_hom, associator_inv, whiskerRight_eq, whiskerLeft_eq,
      CartesianLens.whiskerRight_def, CartesianLens.whiskerLeft_def, ← CartesianLens.ofIso_refl,
      CartesianLens.ofIso_tensor, comp_eq, CartesianLens.ofIso_trans]
    exact congrArg CartesianLens.ofIso (Iso.ext (by simp))

@[simp, grind =]
lemma braiding_hom (X Y : CartesianLensCat C) :
    (β_ X Y).hom = CartesianLens.ofIso (β_ X.as Y.as) := rfl

@[simp, grind =]
lemma braiding_inv (X Y : CartesianLensCat C) :
    (β_ X Y).inv = CartesianLens.ofIso (β_ X.as Y.as).symm := rfl

/-- Symmetric monoidal category structure on `CartesianLensCat C`. -/
instance instSymmetricCategory : SymmetricCategory (CartesianLensCat C) where
  symmetry X Y := by
    rw [braiding_hom, braiding_hom, comp_eq, CartesianLens.ofIso_trans, id_eq,
      ← CartesianLens.ofIso_refl]
    exact congrArg CartesianLens.ofIso (Iso.ext (SymmetricCategory.symmetry X.as Y.as))

end MonoidalAndSymmetric

/-! ### 5. Canonical Core Embedding and Contravariant Readout Functor -/

section CanonicalFunctors

open scoped Core

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Canonical core groupoid embedding `Core C ⥤ CartesianLensCat C` sending `X` to `.of X.of` and
an isomorphism morphism `f : X ⟶ Y` in `Core C` to `CartesianLens.ofIso f.iso`. -/
@[expose]
def coreFunctor : _root_.CategoryTheory.Core C ⥤ CartesianLensCat C where
  obj X := .of X.of
  map f := CartesianLens.ofIso f.iso
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Definitional unfolding of `CartesianLensCat.coreFunctor C`. -/
lemma coreFunctor_def :
    coreFunctor C =
      { obj := fun X ↦ .of X.of
        map := fun f ↦ CartesianLens.ofIso f.iso
        map_id := fun _ ↦ by simp
        map_comp := fun _ _ ↦ by simp } := rfl

@[simp, grind =]
lemma coreFunctor_obj (X : _root_.CategoryTheory.Core C) :
    (coreFunctor C).obj X = CartesianLensCat.of X.of := rfl

@[simp, grind =]
lemma coreFunctor_map {X Y : _root_.CategoryTheory.Core C} (f : X ⟶ Y) :
    (coreFunctor C).map f = CartesianLens.ofIso f.iso := rfl

/-- `CartesianLensCat.coreFunctor C` is bijective on objects. -/
theorem bijective_coreFunctor_obj : Function.Bijective (coreFunctor C).obj :=
  ⟨fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _root_.CategoryTheory.Core.mk (congrArg CartesianLensCat.as h),
    fun ⟨X⟩ ↦ ⟨⟨X⟩, rfl⟩⟩

/-- The core groupoid embedding `CartesianLensCat.coreFunctor C` is faithful. -/
instance instFaithfulCoreFunctor : (coreFunctor C).Faithful where
  map_injective {X Y} f g h := by
    have hinv : f.iso.inv = g.iso.inv := congrArg CartesianLens.get h
    apply CoreHom.ext
    exact Iso.ext (by rw [← cancel_epi f.iso.inv, Iso.inv_hom_id, hinv, Iso.inv_hom_id])

/-- Contravariant readout ("get") functor `CartesianLensCat C ⥤ Cᵒᵖ` sending `X` to `op X.as` and
a lens `f : X ⟶ Y` to `f.get.op`. -/
@[expose]
def getFunctor : CartesianLensCat C ⥤ Cᵒᵖ where
  obj X := op X.as
  map f := f.get.op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional unfolding of `CartesianLensCat.getFunctor C`. -/
lemma getFunctor_def :
    getFunctor C =
      { obj := fun X ↦ op X.as
        map := fun f ↦ f.get.op
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
lemma getFunctor_obj (X : CartesianLensCat C) : (getFunctor C).obj X = op X.as := rfl

@[simp, grind =]
lemma getFunctor_map {X Y : CartesianLensCat C} (f : X ⟶ Y) :
    (getFunctor C).map f = f.get.op := rfl

/-- Composing `coreFunctor C` with `getFunctor C` sends `f : X ⟶ Y` in `Core C` to
`f.iso.inv.op`. -/
@[simp]
lemma coreFunctor_comp_getFunctor_map {X Y : _root_.CategoryTheory.Core C} (f : X ⟶ Y) :
    (coreFunctor C ⋙ getFunctor C).map f = f.iso.inv.op := rfl

section BraidedFunctors

variable [BraidedCategory C]

/-- Strong (strict) monoidal structure on `CartesianLensCat.coreFunctor C`. -/
instance instMonoidalCoreFunctor : (coreFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X' ↦ by
        dsimp
        rw [CartesianLens.comp_id, CartesianLens.id_comp, CartesianLens.whiskerRight_def,
          ← CartesianLens.ofIso_refl, CartesianLens.ofIso_tensor]
        exact congrArg CartesianLens.ofIso (Iso.ext (by simp [tensorHom_id]))
      μIso_hom_natural_right := fun X' f ↦ by
        dsimp
        rw [CartesianLens.comp_id, CartesianLens.id_comp, CartesianLens.whiskerLeft_def,
          ← CartesianLens.ofIso_refl, CartesianLens.ofIso_tensor]
        exact congrArg CartesianLens.ofIso (Iso.ext (by simp [id_tensorHom]))
      associativity := fun X Y Z ↦ by dsimp; simp
      left_unitality := fun X ↦ by dsimp; simp
      right_unitality := fun X ↦ by dsimp; simp }

@[simp]
lemma coreFunctor_ε : Functor.LaxMonoidal.ε (coreFunctor C) = 𝟙 (CartesianLensCat.of (𝟙_ C)) := rfl

@[simp]
lemma coreFunctor_η :
    Functor.OplaxMonoidal.η (coreFunctor C) = 𝟙 (CartesianLensCat.of (𝟙_ C)) := rfl

@[simp]
lemma coreFunctor_μ (X Y : _root_.CategoryTheory.Core C) :
    Functor.LaxMonoidal.μ (coreFunctor C) X Y = 𝟙 (CartesianLensCat.of (X.of ⊗ Y.of)) := rfl

@[simp]
lemma coreFunctor_δ (X Y : _root_.CategoryTheory.Core C) :
    Functor.OplaxMonoidal.δ (coreFunctor C) X Y = 𝟙 (CartesianLensCat.of (X.of ⊗ Y.of)) := rfl

/-- Braided (hence symmetric) monoidal functor structure on `CartesianLensCat.coreFunctor C`. -/
instance instBraidedCoreFunctor : (coreFunctor C).Braided where
  braided X Y := by dsimp; simp

/-- Strong (strict) monoidal structure on `CartesianLensCat.getFunctor C`. -/
instance instMonoidalGetFunctor : (getFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X' ↦ by dsimp; simp
      μIso_hom_natural_right := fun X' f ↦ by dsimp; simp
      associativity := fun X Y Z ↦ by dsimp; simp
      left_unitality := fun X ↦ by dsimp; simp
      right_unitality := fun X ↦ by dsimp; simp }

@[simp] lemma getFunctor_ε : Functor.LaxMonoidal.ε (getFunctor C) = 𝟙 (op (𝟙_ C)) := rfl

@[simp] lemma getFunctor_η : Functor.OplaxMonoidal.η (getFunctor C) = 𝟙 (op (𝟙_ C)) := rfl

@[simp]
lemma getFunctor_μ (X Y : CartesianLensCat C) :
    Functor.LaxMonoidal.μ (getFunctor C) X Y = 𝟙 (op (X.as ⊗ Y.as)) := rfl

@[simp]
lemma getFunctor_δ (X Y : CartesianLensCat C) :
    Functor.OplaxMonoidal.δ (getFunctor C) X Y = 𝟙 (op (X.as ⊗ Y.as)) := rfl

/-- Braided (hence symmetric) monoidal functor structure on `CartesianLensCat.getFunctor C`. -/
instance instBraidedGetFunctor : (getFunctor C).Braided where
  braided X Y := by
    dsimp
    simp [← SymmetricCategory.braiding_swap_eq_inv_braiding]

end BraidedFunctors

end CanonicalFunctors

/-- Unlike `CartesianLensCat.coreFunctor`, the readout functor `CartesianLensCat.getFunctor Type`
is not faithful: `𝟙 (.of Bool)` and `CartesianLens.putPutFlipLeft` share the identity readout on
`Bool` while differing on updates. -/
theorem not_faithful_getFunctor_type : ¬ (getFunctor Type).Faithful := by
  intro hF
  let B : CartesianLensCat Type := .of Bool
  let f₁ : B ⟶ B := 𝟙 B
  let f₂ : B ⟶ B := CartesianLens.putPutFlipLeft
  have heq : f₁ = f₂ := hF.map_injective rfl
  have hput : dsimp% f₁.put (false, true) = dsimp% f₂.put (false, true) :=
    congr($(congrArg CartesianLens.put heq) (false, true))
  exact Bool.noConfusion hput

end CartesianLensCat

/-! ### 6. Isomorphism with the Opposite Category of Diagonal Monoidal Optics -/

/-- Full subcategory of `OpticCat C C C` on diagonal object pairs `⟨X, X⟩` satisfying
`P.fst = P.snd`. -/
abbrev DiagOpticCat (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type u :=
  ObjectProperty.FullSubcategory (fun P : OpticCat C C C ↦ P.fst = P.snd)

namespace CartesianLensCat

section DiagOptic

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Canonical functor from `CartesianLensCat C` to the opposite of the diagonal full subcategory
`DiagOpticCat C` of `OpticCat C C C`, sending `.of V` to `op ⟨⟨V, V⟩, rfl⟩` and a lens
`f : X ⟶ Y` to `(ObjectProperty.homMk (CartesianLens.equivOptic X.as Y.as f)).op`. -/
@[expose]
def toDiagOpticOpFunctor : CartesianLensCat C ⥤ (DiagOpticCat C)ᵒᵖ where
  obj X := op ⟨⟨X.as, X.as⟩, rfl⟩
  map {X Y} f := (ObjectProperty.homMk (CartesianLens.equivOptic X.as Y.as f)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext _
    exact CartesianLens.equivOptic_id X.as
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext _
    exact CartesianLens.equivOptic_comp f g

/-- Definitional unfolding of `CartesianLensCat.toDiagOpticOpFunctor C`. -/
lemma toDiagOpticOpFunctor_def :
    toDiagOpticOpFunctor C =
      { obj := fun X ↦ op ⟨⟨X.as, X.as⟩, rfl⟩
        map := fun {X Y} f ↦ (ObjectProperty.homMk (CartesianLens.equivOptic X.as Y.as f)).op
        map_id := fun X ↦ by
          apply Quiver.Hom.unop_inj
          apply ObjectProperty.hom_ext _
          exact CartesianLens.equivOptic_id X.as
        map_comp := fun f g ↦ by
          apply Quiver.Hom.unop_inj
          apply ObjectProperty.hom_ext _
          exact CartesianLens.equivOptic_comp f g } := rfl

/-- Object evaluation of `CartesianLensCat.toDiagOpticOpFunctor C`. -/
@[simp, grind =]
lemma toDiagOpticOpFunctor_obj (X : CartesianLensCat C) :
    (toDiagOpticOpFunctor C).obj X = op ⟨⟨X.as, X.as⟩, rfl⟩ := rfl

/-- Morphism evaluation of `CartesianLensCat.toDiagOpticOpFunctor C`. -/
@[simp, grind =]
lemma toDiagOpticOpFunctor_map {X Y : CartesianLensCat C} (f : X ⟶ Y) :
    (toDiagOpticOpFunctor C).map f =
      (ObjectProperty.homMk (CartesianLens.equivOptic X.as Y.as f)).op := rfl

/-- `CartesianLensCat.toDiagOpticOpFunctor C` is bijective on objects. -/
theorem bijective_toDiagOpticOpFunctor_obj :
    Function.Bijective (toDiagOpticOpFunctor C).obj := by
  refine ⟨fun ⟨X⟩ ⟨Y⟩ h ↦
    congrArg (fun Z : (DiagOpticCat C)ᵒᵖ ↦ CartesianLensCat.of Z.unop.obj.fst) h, fun X ↦ ?_⟩
  rcases X with ⟨⟨⟨X₁, X₂⟩, hX⟩⟩
  cases hX
  exact ⟨.of X₁, rfl⟩

/-- `CartesianLensCat.toDiagOpticOpFunctor C` is faithful. -/
instance instFaithfulToDiagOpticOpFunctor : (toDiagOpticOpFunctor C).Faithful where
  map_injective {X Y} _ _ h :=
    (CartesianLens.equivOptic X.as Y.as).injective (congrArg (fun k ↦ k.unop.hom) h)

/-- `CartesianLensCat.toDiagOpticOpFunctor C` is full. -/
instance instFullToDiagOpticOpFunctor : (toDiagOpticOpFunctor C).Full where
  map_surjective {X Y} g :=
    ⟨(CartesianLens.equivOptic X.as Y.as).symm g.unop.hom,
      Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Equiv.apply_symm_apply _ _))⟩

/-- Strict inverse functor `(DiagOpticCat C)ᵒᵖ ⥤ CartesianLensCat C` to `toDiagOpticOpFunctor C`,
sending `X` to `.of X.unop.obj.fst` and a morphism `g : X ⟶ Y` to the cartesian lens corresponding
via `(CartesianLens.equivOptic X.unop.obj.fst Y.unop.obj.fst).symm` to `g.unop.hom` transported
along `Y.unop.property` and `X.unop.property`. -/
@[expose]
def fromDiagOpticOpFunctor : (DiagOpticCat C)ᵒᵖ ⥤ CartesianLensCat C where
  obj X := .of X.unop.obj.fst
  map {X Y} g :=
    (CartesianLens.equivOptic X.unop.obj.fst Y.unop.obj.fst).symm
      (cast (congrArg₂ (Optic C Y.unop.obj.fst · X.unop.obj.fst ·)
        Y.unop.property.symm X.unop.property.symm) g.unop.hom)
  map_id X := by
    rcases X with ⟨⟨⟨X₁, X₂⟩, hX⟩⟩
    cases hX
    exact CartesianLens.equivOptic_symm_id X₁
  map_comp {X Y Z} f g := by
    rcases X with ⟨⟨⟨X₁, X₂⟩, hX⟩⟩
    rcases Y with ⟨⟨⟨Y₁, Y₂⟩, hY⟩⟩
    rcases Z with ⟨⟨⟨Z₁, Z₂⟩, hZ⟩⟩
    cases hX; cases hY; cases hZ
    exact CartesianLens.equivOptic_symm_comp g.unop.hom f.unop.hom

/-- Definitional unfolding of `CartesianLensCat.fromDiagOpticOpFunctor C`. -/
lemma fromDiagOpticOpFunctor_def :
    fromDiagOpticOpFunctor C =
      { obj := fun X ↦ .of X.unop.obj.fst
        map := fun {X Y} g ↦
          (CartesianLens.equivOptic X.unop.obj.fst Y.unop.obj.fst).symm
            (cast (congrArg₂ (Optic C Y.unop.obj.fst · X.unop.obj.fst ·)
              Y.unop.property.symm X.unop.property.symm) g.unop.hom)
        map_id := fun X ↦ by
          rcases X with ⟨⟨⟨X₁, X₂⟩, hX⟩⟩
          cases hX
          exact CartesianLens.equivOptic_symm_id X₁
        map_comp := fun {X Y Z} f g ↦ by
          rcases X with ⟨⟨⟨X₁, X₂⟩, hX⟩⟩
          rcases Y with ⟨⟨⟨Y₁, Y₂⟩, hY⟩⟩
          rcases Z with ⟨⟨⟨Z₁, Z₂⟩, hZ⟩⟩
          cases hX; cases hY; cases hZ
          exact CartesianLens.equivOptic_symm_comp g.unop.hom f.unop.hom } := rfl

/-- Object evaluation of `CartesianLensCat.fromDiagOpticOpFunctor C`. -/
@[simp, grind =]
lemma fromDiagOpticOpFunctor_obj (X : (DiagOpticCat C)ᵒᵖ) :
    (fromDiagOpticOpFunctor C).obj X = .of X.unop.obj.fst := rfl

/-- Morphism evaluation of `CartesianLensCat.fromDiagOpticOpFunctor C` on canonical diagonal
objects `op ⟨⟨X, X⟩, rfl⟩` and `op ⟨⟨Y, Y⟩, rfl⟩`. -/
@[simp, grind =]
lemma fromDiagOpticOpFunctor_map_diag {X Y : C}
    (g : (op ⟨⟨X, X⟩, rfl⟩ : (DiagOpticCat C)ᵒᵖ) ⟶ op ⟨⟨Y, Y⟩, rfl⟩) :
    (fromDiagOpticOpFunctor C).map g = (CartesianLens.equivOptic X Y).symm g.unop.hom := rfl

/-- Composing `toDiagOpticOpFunctor C` with `fromDiagOpticOpFunctor C` is strictly equal to the
identity functor `𝟭 (CartesianLensCat C)`. -/
@[simp]
theorem toDiagOpticOpFunctor_comp_fromDiagOpticOpFunctor :
    toDiagOpticOpFunctor C ⋙ fromDiagOpticOpFunctor C = 𝟭 (CartesianLensCat C) :=
  Functor.hext (fun _ ↦ rfl) fun X Y f ↦
    heq_of_eq ((CartesianLens.equivOptic X.as Y.as).symm_apply_apply f)

/-- Composing `fromDiagOpticOpFunctor C` with `toDiagOpticOpFunctor C` is strictly equal to the
identity functor `𝟭 (DiagOpticCat C)ᵒᵖ`. -/
@[simp]
theorem fromDiagOpticOpFunctor_comp_toDiagOpticOpFunctor :
    fromDiagOpticOpFunctor C ⋙ toDiagOpticOpFunctor C = 𝟭 (DiagOpticCat C)ᵒᵖ := by
  refine Functor.hext ?_ fun X Y g ↦ ?_
  · rintro ⟨⟨⟨X₁, X₂⟩, hX⟩⟩
    cases hX
    rfl
  · rcases X with ⟨⟨⟨X₁, X₂⟩, hX⟩⟩
    rcases Y with ⟨⟨⟨Y₁, Y₂⟩, hY⟩⟩
    cases hX; cases hY
    exact heq_of_eq
      (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Equiv.apply_symm_apply _ _)))

/-- Equivalence of categories `CartesianLensCat C ≌ (DiagOpticCat C)ᵒᵖ` induced by the strict
mutually inverse functors `toDiagOpticOpFunctor C` and `fromDiagOpticOpFunctor C`. -/
@[expose]
def diagOpticOpEquivalence : CartesianLensCat C ≌ (DiagOpticCat C)ᵒᵖ where
  functor := toDiagOpticOpFunctor C
  inverse := fromDiagOpticOpFunctor C
  unitIso :=
    { hom := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp }
      inv := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp } }
  counitIso := eqToIso (fromDiagOpticOpFunctor_comp_toDiagOpticOpFunctor C)
  functor_unitIso_comp X := by
    suffices (ObjectProperty.homMk (Optic.id C X.as X.as)).op =
        𝟙 (op (⟨⟨X.as, X.as⟩, rfl⟩ : DiagOpticCat C)) by
      simpa using this
    rfl

/-- Definitional unfolding of `CartesianLensCat.diagOpticOpEquivalence C`. -/
lemma diagOpticOpEquivalence_def :
    diagOpticOpEquivalence C =
      { functor := toDiagOpticOpFunctor C
        inverse := fromDiagOpticOpFunctor C
        unitIso :=
          { hom := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp }
            inv := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp } }
        counitIso := eqToIso (fromDiagOpticOpFunctor_comp_toDiagOpticOpFunctor C)
        functor_unitIso_comp := fun X ↦ by
          suffices (ObjectProperty.homMk (Optic.id C X.as X.as)).op =
              𝟙 (op (⟨⟨X.as, X.as⟩, rfl⟩ : DiagOpticCat C)) by
            simpa using this
          rfl } := rfl

/-- Forward functor of `CartesianLensCat.diagOpticOpEquivalence C`. -/
@[simp, grind =]
lemma diagOpticOpEquivalence_functor :
    (diagOpticOpEquivalence C).functor = toDiagOpticOpFunctor C := rfl

/-- Inverse functor of `CartesianLensCat.diagOpticOpEquivalence C`. -/
@[simp, grind =]
lemma diagOpticOpEquivalence_inverse :
    (diagOpticOpEquivalence C).inverse = fromDiagOpticOpFunctor C := rfl

/-- `CartesianLensCat.toDiagOpticOpFunctor C` is an equivalence of categories. -/
instance instIsEquivalenceToDiagOpticOpFunctor :
    (toDiagOpticOpFunctor C).IsEquivalence :=
  (diagOpticOpEquivalence C).isEquivalence_functor

end DiagOptic

end CartesianLensCat

end PaperLib.CategoryTheory
