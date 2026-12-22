module

public import Mathlib.CategoryTheory.MarkovCategory.Basic

/-!
# Copy-Discard-Uniform Categories and Functors

A *CDU category* (copy-discard-uniform category) is a symmetric monoidal copy-discard category
(`CategoryTheory.CopyDiscardCategory`) equipped with a uniform state `uniform X : 𝟙_ C ⟶ X` for
every object `X` satisfying unit normalization `uniform X ≫ ε[X] = 𝟙 (𝟙_ C)`, together with tensor
and unit compatibility axioms (`uniform_unit` and `uniform_tensor`). A *CDU functor* is a braided
strong monoidal functor between CDU categories preserving the copy, discard, and uniform maps up to
its structural tensorator and unit comparisons. We also package the category `CDUFunctorCat C D` of
CDU functors and monoidal natural transformations, together with the abstract definition of a
`2`-comb (`IsTwoComb`) in any copy-discard category.

## Main declarations

- `CategoryTheory.CDUCategory`: symmetric monoidal copy-discard category equipped with compatible
  uniform states `uniform X : 𝟙_ C ⟶ X`.
- `CategoryTheory.CDUCategory.uniform_discard`, `CategoryTheory.CDUCategory.uniform_unit`,
  `CategoryTheory.CDUCategory.uniform_tensor`: normalization, unit, and tensor compatibility laws.
- `CategoryTheory.CDUFunctor`: typeclass for braided strong monoidal functors preserving copy,
  discard, and uniform maps.
- `CategoryTheory.CDUFunctor.map_comul`, `CategoryTheory.CDUFunctor.map_counit`,
  `CategoryTheory.CDUFunctor.map_uniform`, `CategoryTheory.CDUFunctor.comp`: preservation and
  composition API.
- `CategoryTheory.CDUFunctorCat`: category of bundled CDU functors and monoidal natural
  transformations.
- `CategoryTheory.CopyDiscardCategory.IsTwoComb`: predicate for a `2`-comb `A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂`
  factoring upon discarding `B₂`.

## References

* Bart Jacobs, Aleks Kissinger, Fabio Zanasi, *Causal Inference by String Diagram Surgery*,
  arXiv:1811.08338 (2018) (source licensed under CC BY 4.0).
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A *CDU category* (copy-discard-uniform category) is a copy-discard category equipped with a
uniform state `uniform X : 𝟙_ C ⟶ X` on each object, normalized by `uniform X ≫ ε[X] = 𝟙 (𝟙_ C)`
and compatible with the monoidal unit and tensor product. -/
class CDUCategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    extends CopyDiscardCategory.{v₁} C where
  /-- The uniform state `𝟙_ C ⟶ X` on an object `X`. -/
  uniform (X : C) : 𝟙_ C ⟶ X
  /-- Discarding the uniform state yields the identity on the tensor unit. -/
  uniform_discard (X : C) : uniform X ≫ ε[X] = 𝟙 (𝟙_ C)
  /-- The uniform state on the monoidal unit is the identity. -/
  uniform_unit : uniform (𝟙_ C) = 𝟙 (𝟙_ C) := by cat_disch
  /-- The uniform state on a tensor product is the tensor product of uniform states. -/
  uniform_tensor (X Y : C) :
    uniform (X ⊗ Y) = (λ_ (𝟙_ C)).inv ≫ (uniform X ⊗ₘ uniform Y) := by cat_disch

namespace CDUCategory

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory.{v₁} C]

attribute [reassoc (attr := simp)] uniform_discard
attribute [simp] uniform_unit

/-- Unfolding formula for `CDUCategory.uniform_tensor`. -/
lemma uniform_tensor_def (X Y : C) :
    uniform (X ⊗ Y) = (λ_ (𝟙_ C)).inv ≫ (uniform X ⊗ₘ uniform Y) :=
  CDUCategory.uniform_tensor X Y

/-- Uniform state on a tensor product followed by discarding the right factor equals the left
uniform state followed by right-unit inverse. -/
@[reassoc, simp]
theorem uniform_tensor_discard_right (X Y : C) :
    uniform (X ⊗ Y) ≫ X ◁ ε[Y] = uniform X ≫ (ρ_ X).inv := by
  rw [uniform_tensor, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    uniform_discard, tensorHom_def', MonoidalCategory.whiskerLeft_id, Category.id_comp,
    unitors_inv_equal, rightUnitor_inv_naturality]

/-- Uniform state on a tensor product followed by discarding the left factor equals the right
uniform state followed by left-unit inverse. -/
@[reassoc, simp]
theorem uniform_tensor_discard_left (X Y : C) :
    uniform (X ⊗ Y) ≫ ε[X] ▷ Y = uniform Y ≫ (λ_ Y).inv := by
  rw [uniform_tensor, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    uniform_discard, tensorHom_def, MonoidalCategory.id_whiskerRight, Category.id_comp,
    leftUnitor_inv_naturality]

/-- The constant endomorphism `ε[X] ≫ uniform X : X ⟶ X` is idempotent. -/
theorem discard_uniform_idem (X : C) :
    (ε[X] ≫ uniform X) ≫ (ε[X] ≫ uniform X) = ε[X] ≫ uniform X := by
  rw [Category.assoc, ← Category.assoc (uniform X), uniform_discard, Category.id_comp]

end

end CDUCategory

/-- A *CDU functor* is a braided strong monoidal functor between CDU categories preserving copy,
discard, and uniform maps compatibly with its unit and tensorator comparisons. -/
class CDUFunctor {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₂} D] [CDUCategory.{v₁} C] [CDUCategory.{v₂} D]
    (F : C ⥤ D) extends F.Braided where
  /-- Preservation of the comultiplication (copy) morphism. -/
  preserves_comul (X : C) : F.map Δ[X] ≫ Functor.OplaxMonoidal.δ F X X = Δ[F.obj X]
  /-- Preservation of the counit (discard) morphism. -/
  preserves_counit (X : C) : F.map ε[X] ≫ Functor.OplaxMonoidal.η F = ε[F.obj X]
  /-- Preservation of the uniform state. -/
  preserves_uniform (X : C) :
    Functor.LaxMonoidal.ε F ≫ F.map (CDUCategory.uniform X) = CDUCategory.uniform (F.obj X)

namespace CDUFunctor

section

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₂} D] [MonoidalCategory.{v₃} E]
  [CDUCategory.{v₁} C] [CDUCategory.{v₂} D] [CDUCategory.{v₃} E]

/-- Formula for the image of `Δ[X]` under a CDU functor. -/
@[simp, reassoc]
theorem map_comul (F : C ⥤ D) [CDUFunctor F] (X : C) :
    F.map Δ[X] = Δ[F.obj X] ≫ μ F X X := by
  rw [← preserves_comul (F := F) X, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]

/-- Formula for the image of `ε[X]` under a CDU functor. -/
@[simp, reassoc]
theorem map_counit (F : C ⥤ D) [CDUFunctor F] (X : C) :
    F.map ε[X] = ε[F.obj X] ≫ Functor.LaxMonoidal.ε F := by
  rw [← preserves_counit (F := F) X, Category.assoc, Functor.Monoidal.η_ε, Category.comp_id]

/-- Formula for the image of `CDUCategory.uniform X` under a CDU functor. -/
@[simp, reassoc]
theorem map_uniform (F : C ⥤ D) [CDUFunctor F] (X : C) :
    F.map (CDUCategory.uniform X) = η F ≫ CDUCategory.uniform (F.obj X) := by
  rw [← preserves_uniform (F := F) X, Functor.Monoidal.η_ε_assoc]

/-- The identity functor on any CDU category is a CDU functor. -/
instance id (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory.{v₁} C] :
    CDUFunctor (𝟭 C) where
  preserves_comul X := by simp
  preserves_counit X := by simp
  preserves_uniform X := by simp

/-- Composition of CDU functors is a CDU functor. -/
instance comp (F : C ⥤ D) (G : D ⥤ E) [CDUFunctor F] [CDUFunctor G] :
    CDUFunctor (F ⋙ G) where
  preserves_comul X := by
    simp only [Functor.comp_obj, Functor.comp_map, map_comul, Functor.map_comp, Category.assoc,
      Functor.OplaxMonoidal.comp_δ]
    rw [← G.map_comp_assoc, Functor.Monoidal.μ_δ, G.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ, Category.comp_id]
  preserves_counit X := by
    simp only [Functor.comp_obj, Functor.comp_map, map_counit, Functor.map_comp, Category.assoc,
      Functor.OplaxMonoidal.comp_η]
    rw [← G.map_comp_assoc, Functor.Monoidal.ε_η, G.map_id, Category.id_comp,
      Functor.Monoidal.ε_η, Category.comp_id]
  preserves_uniform X := by
    simp only [Functor.comp_obj, Functor.comp_map, map_uniform, Functor.map_comp,
      Functor.LaxMonoidal.comp_ε, Category.assoc]
    rw [← G.map_comp_assoc, Functor.Monoidal.ε_η, G.map_id, Category.id_comp,
      Functor.Monoidal.ε_η_assoc]

/-- A CDU functor preserves `ε[X] ≫ uniform X`. -/
@[reassoc]
theorem map_discard_uniform (F : C ⥤ D) [CDUFunctor F] (X : C) :
    F.map (ε[X] ≫ CDUCategory.uniform X) = ε[F.obj X] ≫ CDUCategory.uniform (F.obj X) := by
  rw [Functor.map_comp, map_counit, map_uniform, Category.assoc, Functor.Monoidal.ε_η_assoc]

end

end CDUFunctor

/-- Bundled category of CDU functors `C ⥤ D` and monoidal natural transformations between them. -/
structure CDUFunctorCat (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₂} D]
    [CDUCategory.{v₁} C] [CDUCategory.{v₂} D] extends C ⥤ D where
  /-- The underlying functor is a CDU functor. -/
  cduFunctor : CDUFunctor toFunctor := by infer_instance

namespace CDUFunctorCat

section

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₂} D]
  [CDUCategory.{v₁} C] [CDUCategory.{v₂} D]

attribute [instance] cduFunctor

/-- Construct a bundled CDU functor from an unbundled functor equipped with `CDUFunctor`. -/
@[expose] def of (F : C ⥤ D) [CDUFunctor F] : CDUFunctorCat C D where
  toFunctor := F

@[simp]
lemma of_toFunctor (F : C ⥤ D) [CDUFunctor F] : (of F).toFunctor = F := rfl

/-- The type of monoidal natural transformations between bundled CDU functors. -/
@[ext]
structure Hom (F G : CDUFunctorCat C D) where
  /-- Underlying natural transformation. -/
  hom : F.toFunctor ⟶ G.toFunctor
  isMonoidal : NatTrans.IsMonoidal hom := by infer_instance

attribute [instance] Hom.isMonoidal

instance : Category (CDUFunctorCat C D) where
  Hom := Hom
  id F := ⟨𝟙 F.toFunctor, inferInstance⟩
  comp α β := ⟨α.hom ≫ β.hom, by have := α.isMonoidal; have := β.isMonoidal; infer_instance⟩

/-- Morphisms in `CDUFunctorCat C D` are monoidal natural transformations. -/
@[expose] def homMk {F G : CDUFunctorCat C D} (τ : F.toFunctor ⟶ G.toFunctor)
    [NatTrans.IsMonoidal τ] : F ⟶ G :=
  ⟨τ, inferInstance⟩

/-- Underlying natural transformation of a morphism in `CDUFunctorCat C D`. -/
@[expose] def homNat {F G : CDUFunctorCat C D} (α : F ⟶ G) : F.toFunctor ⟶ G.toFunctor :=
  α.hom

instance {F G : CDUFunctorCat C D} (α : F ⟶ G) : NatTrans.IsMonoidal (homNat α) :=
  α.isMonoidal

@[simp]
lemma homNat_homMk {F G : CDUFunctorCat C D} (τ : F.toFunctor ⟶ G.toFunctor)
    [NatTrans.IsMonoidal τ] : homNat (homMk τ) = τ := rfl

@[simp]
lemma homNat_id (F : CDUFunctorCat C D) : homNat (𝟙 F) = 𝟙 F.toFunctor := rfl

@[simp, reassoc]
lemma homNat_comp {F G H : CDUFunctorCat C D} (α : F ⟶ G) (β : G ⟶ H) :
    homNat (α ≫ β) = homNat α ≫ homNat β := rfl

@[ext]
lemma hom_ext {F G : CDUFunctorCat C D} {α β : F ⟶ G} (h : homNat α = homNat β) : α = β :=
  Hom.ext h

/-- Construct an isomorphism in `CDUFunctorCat C D` from a monoidal natural isomorphism. -/
@[expose] def isoMk {F G : CDUFunctorCat C D} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : F ≅ G where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
lemma isoMk_hom_homNat {F G : CDUFunctorCat C D} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : homNat (isoMk e).hom = e.hom := rfl

@[simp]
lemma isoMk_inv_homNat {F G : CDUFunctorCat C D} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : homNat (isoMk e).inv = e.inv := rfl

/-- Precomposition with a CDU functor `H : E ⥤ C` induces a functor `CDUFunctorCat C D ⥤
CDUFunctorCat E D`. -/
@[expose] def precompose {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
    [CDUCategory.{v₃} E] (H : E ⥤ C) [CDUFunctor H] :
    CDUFunctorCat C D ⥤ CDUFunctorCat E D where
  obj F := of (H ⋙ F.toFunctor)
  map {F G} α :=
    { hom := Functor.whiskerLeft H (homNat α)
      isMonoidal := NatTrans.IsMonoidal.whiskerLeft (F₁ := H) (homNat α) }
  map_id F := by
    apply hom_ext
    change Functor.whiskerLeft H (𝟙 F.toFunctor) = 𝟙 (H ⋙ F.toFunctor)
    simp
  map_comp α β := by
    apply hom_ext
    change Functor.whiskerLeft H (homNat α ≫ homNat β) =
      Functor.whiskerLeft H (homNat α) ≫ Functor.whiskerLeft H (homNat β)
    simp

@[simp]
lemma precompose_obj_toFunctor {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
    [CDUCategory.{v₃} E] (H : E ⥤ C) [CDUFunctor H] (F : CDUFunctorCat C D) :
    ((precompose (D := D) H).obj F).toFunctor = H ⋙ F.toFunctor := rfl

@[simp]
lemma precompose_map_homNat {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E]
    [CDUCategory.{v₃} E] (H : E ⥤ C) [CDUFunctor H] {F G : CDUFunctorCat C D} (α : F ⟶ G) :
    homNat ((precompose (D := D) H).map α) = Functor.whiskerLeft H (homNat α) := rfl

end

end CDUFunctorCat

namespace CopyDiscardCategory

section TwoComb

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CopyDiscardCategory.{v₁} C]

/-- A `2`-comb in a copy-discard category is a morphism `f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂` whose `B₁`
marginal is independent of `A₂`, in the sense that discarding `B₂` factors through `f' ⊗ₘ ε[A₂]`
for some `f' : A₁ ⟶ B₁`. -/
@[expose] def IsTwoComb {A₁ A₂ B₁ B₂ : C} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) : Prop :=
  ∃ f' : A₁ ⟶ B₁, f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom = (f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom

/-- Unfolding formula for `CopyDiscardCategory.IsTwoComb`. -/
lemma isTwoComb_def {A₁ A₂ B₁ B₂ : C} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) :
    IsTwoComb f =
      ∃ f' : A₁ ⟶ B₁, f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom = (f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom :=
  rfl

/-- Characterization of `CopyDiscardCategory.IsTwoComb`. -/
@[simp, grind =]
lemma isTwoComb_iff {A₁ A₂ B₁ B₂ : C} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) :
    IsTwoComb f ↔
      ∃ f' : A₁ ⟶ B₁, f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom = (f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom :=
  Iff.rfl

/-- Any tensor product of a morphism `f' : A₁ ⟶ B₁` with a discard-preserving morphism `g : A₂ ⟶ B₂`
is a `2`-comb. -/
theorem isTwoComb_of_tensor {A₁ A₂ B₁ B₂ : C} (f' : A₁ ⟶ B₁) {g : A₂ ⟶ B₂}
    (hg : g ≫ ε[B₂] = ε[A₂]) : IsTwoComb (f' ⊗ₘ g) := by
  refine ⟨f', ?_⟩
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, hg]

end TwoComb

end CopyDiscardCategory

namespace CDUFunctor

open CopyDiscardCategory

section TwoCombPreservation

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory.{v₁} C] [MonoidalCategory.{v₂} D]
  [CDUCategory.{v₁} C] [CDUCategory.{v₂} D]

/-- A CDU functor maps a `2`-comb `f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂` to a `2`-comb (up to tensorators). -/
theorem map_isTwoComb (F : C ⥤ D) [CDUFunctor F] {A₁ A₂ B₁ B₂ : C} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) :
    IsTwoComb (μ F A₁ A₂ ≫ F.map f ≫ δ F B₁ B₂) := by
  rcases hf with ⟨f', hf'⟩
  refine ⟨F.map f', ?_⟩
  have hleft : δ F B₁ B₂ ≫ (𝟙 (F.obj B₁) ⊗ₘ ε[F.obj B₂]) ≫ (ρ_ (F.obj B₁)).hom =
      F.map (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ F.map (ρ_ B₁).hom := by
    rw [id_tensorHom, ← preserves_counit (F := F) B₂, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, δ_natural_right_assoc, Functor.OplaxMonoidal.right_unitality_hom,
      id_tensorHom]
  have hright : μ F A₁ A₂ ≫ F.map ((f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom) =
      (F.map f' ⊗ₘ ε[F.obj A₂]) ≫ (ρ_ (F.obj B₁)).hom := by
    rw [Functor.map_comp, tensorHom_def', Functor.map_comp, ← Category.assoc,
      ← μ_natural_right_assoc, map_counit, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, Category.assoc (μ F A₁ (𝟙_ C))]
    have hn : F.map (f' ▷ 𝟙_ C) ≫ F.map (ρ_ B₁).hom = F.map (ρ_ A₁).hom ≫ F.map f' := by
      rw [← Functor.map_comp, ← Functor.map_comp, rightUnitor_naturality]
    rw [hn, ← Category.assoc (μ F A₁ (𝟙_ C)),
      ← Category.assoc (F.obj A₁ ◁ Functor.LaxMonoidal.ε F),
      ← Functor.LaxMonoidal.right_unitality, ← rightUnitor_naturality, tensorHom_def',
      Category.assoc]
  calc (μ F A₁ A₂ ≫ F.map f ≫ δ F B₁ B₂) ≫ (𝟙 (F.obj B₁) ⊗ₘ ε[F.obj B₂]) ≫ (ρ_ (F.obj B₁)).hom
    _ = μ F A₁ A₂ ≫ F.map f ≫ (δ F B₁ B₂ ≫ (𝟙 (F.obj B₁) ⊗ₘ ε[F.obj B₂]) ≫
          (ρ_ (F.obj B₁)).hom) := by
      simp only [Category.assoc]
    _ = μ F A₁ A₂ ≫ F.map f ≫ (F.map (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ F.map (ρ_ B₁).hom) := by
      rw [hleft]
    _ = μ F A₁ A₂ ≫ F.map (f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom) := by
      simp only [Functor.map_comp]
    _ = μ F A₁ A₂ ≫ F.map ((f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom) := by
      rw [hf']
    _ = (F.map f' ⊗ₘ ε[F.obj A₂]) ≫ (ρ_ (F.obj B₁)).hom := hright

end TwoCombPreservation

end CDUFunctor

end CategoryTheory
