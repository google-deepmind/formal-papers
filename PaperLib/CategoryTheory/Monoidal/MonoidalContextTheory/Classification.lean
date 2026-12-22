module

public import PaperLib.CategoryTheory.Monoidal.MonoidalContextTheory.Biaction
public import PaperLib.CategoryTheory.Monoidal.MonoidalContextTheory.Optic
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Concrete Classifications of Monoidal Optics and Two-Sided Contexts

Varying the acting monoidal category `M` and its left action specializes
`PaperLib.CategoryTheory.Optic` to five canonical families of bidirectional transformations and
higher-order open morphisms:

1. **Adapters over `Discrete PUnit`**: `unitOpticEquivAdapter` identifies
   `Optic (Discrete PUnit) S T A B` with `(S ⟶ A) × (B ⟶ T)` for any left actions of
   `Discrete PUnit` (including `trivialPUnitLeftAction`), and `unitOpticCatEquivalence` upgrades
   `OpticCat.adapterFunctor` to `C × Dᵒᵖ ≌ OpticCat (Discrete PUnit) C D`.
2. **Concrete view-update lenses**: for `[CartesianMonoidalCategory C]`, `cartesianOpticEquivLens`
   identifies `Optic C S T A B` with `ConcreteLens C S T A B` (`view : S ⟶ A`,
   `update : S ⊗ B ⟶ T`), preserving `id` and `comp`, with distinct coordinate optics on
   `Bool × Bool` in `Type`.
3. **Concrete build-match prisms**: over `monoidalOfHasFiniteCoproducts C`,
   `cocartesianOpticEquivPrism` identifies `Optic C S T A B` with `ConcretePrism C S T A B`
   (`build : B ⟶ T`, `matchHom : S ⟶ T ⨿ A`), both directly and via `opticEquivDualCartesianLens`.
4. **Internal-hom reduction**: for `[Closed B]`, `rightTensorOpticEquivIhom` identifies
   `Optic Cᴹᵒᵖ S T A B` with `S ⟶ A ⊗ (B ⟶[C] T)`; for `[BraidedCategory C]`,
   `braidedOpticEquivMop` gives `Optic C S T A B ≃ Optic Cᴹᵒᵖ S T A B` and composes to
   `braidedClosedOpticEquivIhom`.
5. **Two-sided monoidal contexts and 1-combs**: for monoidal biactions of `(M, N)`,
   `TwoSidedOptic M N S T A B` has independent sliding, `liftOfLeftRight`, and `plug_mk`, giving
   `OneComb C S T A B` with `(C × C)` product (`oneCombEquivProdCoend`) and Fubini iterated
   (`oneCombEquivIteratedCoend`, `prodCoendEquivIteratedCoend`) coend presentations.

## Main declarations

- `PaperLib.CategoryTheory.MonoidalCategory.trivialPUnitLeftAction`,
  `PaperLib.CategoryTheory.unitOpticEquivAdapter`,
  `PaperLib.CategoryTheory.unitOpticCatEquivalence`.
- `PaperLib.CategoryTheory.ConcreteLens`, `PaperLib.CategoryTheory.cartesianOpticEquivLens`,
  `PaperLib.CategoryTheory.cartesianOpticEquivProd`,
  `PaperLib.CategoryTheory.fstCoordOptic_ne_sndCoordOptic`.
- `PaperLib.CategoryTheory.ConcretePrism`, `PaperLib.CategoryTheory.ConcretePrism.IsLawful`,
  `PaperLib.CategoryTheory.cocartesianOpticEquivPrism`,
  `PaperLib.CategoryTheory.cocartesianOpticEquivProd`,
  `PaperLib.CategoryTheory.opticEquivDualCartesianLens`.
- `PaperLib.CategoryTheory.rightTensorOpticEquivIhom`,
  `PaperLib.CategoryTheory.braidedOpticEquivMop`,
  `PaperLib.CategoryTheory.braidedClosedOpticEquivIhom`.
- `PaperLib.CategoryTheory.TwoSidedOptic`, `PaperLib.CategoryTheory.TwoSidedOptic.slide_left`,
  `PaperLib.CategoryTheory.TwoSidedOptic.slide_right`,
  `PaperLib.CategoryTheory.TwoSidedOptic.liftOfLeftRight`,
  `PaperLib.CategoryTheory.TwoSidedOptic.plug_mk`, `PaperLib.CategoryTheory.OneComb`,
  `PaperLib.CategoryTheory.OneComb.comp_mk`, `PaperLib.CategoryTheory.OneComb.plug_mk`,
  `PaperLib.CategoryTheory.oneCombProdDiagram`, `PaperLib.CategoryTheory.oneCombEquivProdCoend`,
  `PaperLib.CategoryTheory.oneCombInnerDiagram`,
  `PaperLib.CategoryTheory.oneCombIteratedDiagram`,
  `PaperLib.CategoryTheory.oneCombEquivIteratedCoend`,
  `PaperLib.CategoryTheory.prodCoendEquivIteratedCoend`.

## References

- M. Riley, *Categories of Optics*, 2018, `doi:10.48550/arxiv.1809.00738`.
- B. Clarke, D. Elkins, J. Gibbons, F. Loregian, B. Milewski, E. Pillmore, and M. Román,
  *Profunctor Optics, a Categorical Update*, Compositionality **6** (2024),
  `doi:10.32408/compositionality-6-1`.
- C. Pastro and R. Street, *Doubles for monoidal categories*, Theory Appl. Categ. **21** (2008),
  61–75, `doi:10.70930/tac/87sl7nfs`.
- B. Fong and D. I. Spivak, *An Invitation to Applied Category Theory: Seven Sketches in
  Compositionality*, Cambridge University Press, 2019.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  `doi:10.1007/978-1-4612-9839-7`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.MonoidalOpposite
open _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.MonoidalCategory.MonoidalRightAction

universe vₘ uₘ vₙ uₙ v₁ u₁ v₂ u₂

/-! ### 1. Trivial Monoidal Action and Adapter Equivalence -/

/-- Trivial strict left action of `Discrete PUnit` on a category `C`, acting as the identity on
objects and morphisms with identity associator and unitor isomorphisms. -/
@[expose, instance_reducible]
def MonoidalCategory.trivialPUnitLeftAction (C : Type u₁) [Category.{v₁} C] :
    MonoidalLeftAction (Discrete PUnit.{uₘ + 1}) C where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ g := g
  actionHom _ g := g
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

section TrivialPUnitLeftActionLemmas
attribute [local instance] MonoidalCategory.trivialPUnitLeftAction
variable {C : Type u₁} [Category.{v₁} C]
/-- Object evaluation of `trivialPUnitLeftAction C`. -/
@[simp, grind =] lemma trivialPUnitLeftAction_actionObj (u : Discrete PUnit.{uₘ + 1}) (X : C) :
    u ⊙ₗ X = X := rfl

/-- Left morphism action `⊵ₗ` of `trivialPUnitLeftAction C`. -/
@[simp, grind =] lemma trivialPUnitLeftAction_actionHomLeft {u u' : Discrete PUnit.{uₘ + 1}}
    (f : u ⟶ u') (X : C) : f ⊵ₗ X = 𝟙 X := rfl

/-- Right morphism action `⊴ₗ` of `trivialPUnitLeftAction C`. -/
@[simp, grind =] lemma trivialPUnitLeftAction_actionHomRight (u : Discrete PUnit.{uₘ + 1})
    {X Y : C} (g : X ⟶ Y) : u ⊴ₗ g = g := rfl

/-- Bifunctorial morphism action `⊙ₗₘ` of `trivialPUnitLeftAction C`. -/
@[simp, grind =] lemma trivialPUnitLeftAction_actionHom {u u' : Discrete PUnit.{uₘ + 1}} {X Y : C}
    (f : u ⟶ u') (g : X ⟶ Y) : f ⊙ₗₘ g = g := rfl

/-- Forward morphism of the action unitor for `trivialPUnitLeftAction C`. -/
@[simp, grind =] lemma trivialPUnitLeftAction_actionUnitIso_hom (X : C) :
    (λₗ[Discrete PUnit.{uₘ + 1}] X).hom = 𝟙 X := rfl

/-- Inverse morphism of the action unitor for `trivialPUnitLeftAction C`. -/
@[simp, grind =] lemma trivialPUnitLeftAction_actionUnitIso_inv (X : C) :
    (λₗ[Discrete PUnit.{uₘ + 1}] X).inv = 𝟙 X := rfl
end TrivialPUnitLeftActionLemmas

section UnitOpticAdapter
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction (Discrete PUnit.{uₘ + 1}) C] [MonoidalLeftAction (Discrete PUnit.{uₘ + 1}) D]
/-- Over any left actions of `Discrete PUnit` on `C` and `D`, `Optic (Discrete PUnit) S T A B`
corresponds bijectively to `(S ⟶ A) × (B ⟶ T)` via `Optic.adapter (Discrete PUnit)`. -/
@[expose, simps symm_apply]
def unitOpticEquivAdapter (S : C) (T : D) (A : C) (B : D) :
    Optic (Discrete PUnit.{uₘ + 1}) S T A B ≃ (S ⟶ A) × (B ⟶ T) where
  toFun := Optic.lift
    (fun u l r ↦
      (l ≫ (Discrete.eqToIso (Subsingleton.elim u.as (𝟙_ (Discrete PUnit.{uₘ + 1})).as)).hom ⊵ₗ A ≫
          (λₗ[Discrete PUnit.{uₘ + 1}] A).hom,
        (λₗ[Discrete PUnit.{uₘ + 1}] B).inv ≫
          (Discrete.eqToIso (Subsingleton.elim (𝟙_ (Discrete PUnit.{uₘ + 1})).as u.as)).hom ⊵ₗ B ≫
          r))
    (fun {u u'} f l r' ↦ by
      rcases u with ⟨⟨⟩⟩; rcases u' with ⟨⟨⟩⟩; rw [Subsingleton.elim f (𝟙 _)]; simp)
  invFun fg := Optic.adapter (Discrete PUnit.{uₘ + 1}) fg.1 fg.2
  left_inv p := by
    induction p using Optic.ind with
    | _ u l r =>
      rcases u with ⟨⟨⟩⟩; dsimp only; rw [Optic.lift_mk, Optic.adapter_def]
      change Optic.mk (𝟙_ (Discrete PUnit.{uₘ + 1})) _ _ =
        Optic.mk (𝟙_ (Discrete PUnit.{uₘ + 1})) l r
      congr 1 <;> simp
  right_inv fg := by
    rcases fg with ⟨f, g⟩; dsimp only; rw [Optic.adapter_def, Optic.lift_mk]; ext <;> simp

/-- Explicit evaluation of `unitOpticEquivAdapter` on `Optic.mk u l r`. -/
@[simp, grind =]
lemma unitOpticEquivAdapter_mk {S A : C} {T B : D} (u : Discrete PUnit.{uₘ + 1})
    (l : S ⟶ u ⊙ₗ A) (r : u ⊙ₗ B ⟶ T) :
    unitOpticEquivAdapter S T A B (Optic.mk u l r) =
      (l ≫ (Discrete.eqToIso (Subsingleton.elim u.as (𝟙_ (Discrete PUnit.{uₘ + 1})).as)).hom ⊵ₗ A ≫
          (λₗ[Discrete PUnit.{uₘ + 1}] A).hom,
        (λₗ[Discrete PUnit.{uₘ + 1}] B).inv ≫
          (Discrete.eqToIso (Subsingleton.elim (𝟙_ (Discrete PUnit.{uₘ + 1})).as u.as)).hom ⊵ₗ B ≫
          r) := rfl

/-- Evaluation of `unitOpticEquivAdapter` at `𝟙_ (Discrete PUnit)` strips `(λₗ A).hom` and
`(λₗ B).inv`. -/
@[grind =]
lemma unitOpticEquivAdapter_mk_unit {S A : C} {T B : D}
    (l : S ⟶ (𝟙_ (Discrete PUnit.{uₘ + 1})) ⊙ₗ A) (r : (𝟙_ (Discrete PUnit.{uₘ + 1})) ⊙ₗ B ⟶ T) :
    unitOpticEquivAdapter S T A B (Optic.mk (𝟙_ (Discrete PUnit.{uₘ + 1})) l r) =
      (l ≫ (λₗ[Discrete PUnit.{uₘ + 1}] A).hom, (λₗ[Discrete PUnit.{uₘ + 1}] B).inv ≫ r) := by
  simp

/-- `unitOpticEquivAdapter` sends `Optic.adapter (Discrete PUnit) f g` to `(f, g)`. -/
@[simp, grind =]
lemma unitOpticEquivAdapter_adapter {S A : C} {T B : D} (f : S ⟶ A) (g : B ⟶ T) :
    unitOpticEquivAdapter S T A B (Optic.adapter (Discrete PUnit.{uₘ + 1}) f g) = (f, g) :=
  (unitOpticEquivAdapter S T A B).apply_symm_apply (f, g)

/-- `unitOpticEquivAdapter` sends `Optic.id` to `(𝟙 A, 𝟙 B)`. -/
@[simp]
lemma unitOpticEquivAdapter_id (A : C) (B : D) :
    unitOpticEquivAdapter A B A B (Optic.id (Discrete PUnit.{uₘ + 1}) A B) = (𝟙 A, 𝟙 B) := by
  rw [← Optic.adapter_id, unitOpticEquivAdapter_adapter]

/-- `unitOpticEquivAdapter` transports `Optic.comp` to covariant/contravariant composition. -/
@[simp]
lemma unitOpticEquivAdapter_comp {S X A : C} {T Y B : D}
    (p : Optic (Discrete PUnit.{uₘ + 1}) S T X Y) (q : Optic (Discrete PUnit.{uₘ + 1}) X Y A B) :
    unitOpticEquivAdapter S T A B (Optic.comp p q) =
      ((unitOpticEquivAdapter S T X Y p).1 ≫ (unitOpticEquivAdapter X Y A B q).1,
        (unitOpticEquivAdapter X Y A B q).2 ≫ (unitOpticEquivAdapter S T X Y p).2) := by
  let fp := unitOpticEquivAdapter S T X Y p
  let fq := unitOpticEquivAdapter X Y A B q
  have hp : p = Optic.adapter (Discrete PUnit.{uₘ + 1}) fp.1 fp.2 :=
    ((unitOpticEquivAdapter S T X Y).symm_apply_apply p).symm
  have hq : q = Optic.adapter (Discrete PUnit.{uₘ + 1}) fq.1 fq.2 :=
    ((unitOpticEquivAdapter X Y A B).symm_apply_apply q).symm
  conv_lhs => rw [hp, hq]
  rw [Optic.adapter_comp, unitOpticEquivAdapter_adapter]

variable (C D) in
/-- Inverse functor `OpticCat (Discrete PUnit) C D ⥤ C × Dᵒᵖ` to `OpticCat.adapterFunctor`. -/
@[expose, simps]
def unitOpticCatInverse : OpticCat (Discrete PUnit.{uₘ + 1}) C D ⥤ C × Dᵒᵖ where
  obj X := (X.fst, op X.snd)
  map {X Y} f := ((unitOpticEquivAdapter X.fst X.snd Y.fst Y.snd f).1,
    (unitOpticEquivAdapter X.fst X.snd Y.fst Y.snd f).2.op)
  map_id X := by rw [OpticCat.id_eq, unitOpticEquivAdapter_id]; rfl
  map_comp f g := by rw [OpticCat.comp_eq, unitOpticEquivAdapter_comp]; rfl

variable (C D) in
/-- Equivalence of categories `C × Dᵒᵖ ≌ OpticCat (Discrete PUnit) C D` upgrading
`OpticCat.adapterFunctor (Discrete PUnit) C D`. -/
@[expose, simps]
def unitOpticCatEquivalence : C × Dᵒᵖ ≌ OpticCat (Discrete PUnit.{uₘ + 1}) C D where
  functor := OpticCat.adapterFunctor (Discrete PUnit.{uₘ + 1}) C D
  inverse := unitOpticCatInverse C D
  unitIso := NatIso.ofComponents
    (fun X ↦ { hom := 𝟙 X, inv := 𝟙 X, hom_inv_id := Category.id_comp _,
               inv_hom_id := Category.id_comp _ })
    (fun {X Y} fg ↦ by
      ext
      · change fg.1 ≫ 𝟙 Y.1 = 𝟙 X.1 ≫ (unitOpticEquivAdapter X.1 (unop X.2) Y.1 (unop Y.2)
          (Optic.adapter (Discrete PUnit.{uₘ + 1}) fg.1 fg.2.unop)).1
        rw [Category.comp_id, Category.id_comp, unitOpticEquivAdapter_adapter]
      · change 𝟙 (unop Y.2) ≫ fg.2.unop = (unitOpticEquivAdapter X.1 (unop X.2) Y.1 (unop Y.2)
          (Optic.adapter (Discrete PUnit.{uₘ + 1}) fg.1 fg.2.unop)).2 ≫ 𝟙 (unop X.2)
        rw [Category.id_comp, Category.comp_id, unitOpticEquivAdapter_adapter])
  counitIso := NatIso.ofComponents
    (fun X ↦ { hom := Optic.id (Discrete PUnit.{uₘ + 1}) X.fst X.snd,
               inv := Optic.id (Discrete PUnit.{uₘ + 1}) X.fst X.snd,
               hom_inv_id := Optic.id_comp _, inv_hom_id := Optic.id_comp _ })
    (fun {X Y} f ↦ by
      change Optic.comp (Optic.adapter (Discrete PUnit.{uₘ + 1})
          (unitOpticEquivAdapter X.fst X.snd Y.fst Y.snd f).1
          (unitOpticEquivAdapter X.fst X.snd Y.fst Y.snd f).2)
          (Optic.id (Discrete PUnit.{uₘ + 1}) Y.fst Y.snd) =
        Optic.comp (Optic.id (Discrete PUnit.{uₘ + 1}) X.fst X.snd) f
      rw [Optic.comp_id, Optic.id_comp]
      exact (unitOpticEquivAdapter X.fst X.snd Y.fst Y.snd).symm_apply_apply f)
  functor_unitIso_comp X := by
    change Optic.comp (Optic.adapter (Discrete PUnit.{uₘ + 1}) (𝟙 X.1) (𝟙 (unop X.2)))
        (Optic.id (Discrete PUnit.{uₘ + 1}) X.1 (unop X.2)) =
      Optic.id (Discrete PUnit.{uₘ + 1}) X.1 (unop X.2)
    rw [Optic.adapter_id, Optic.id_comp]

/-- `OpticCat.adapterFunctor (Discrete PUnit) C D` is an equivalence of categories. -/
scoped instance instIsEquivalenceAdapterFunctorPUnit :
    (OpticCat.adapterFunctor (Discrete PUnit.{uₘ + 1}) C D).IsEquivalence :=
  (unitOpticCatEquivalence.{uₘ} C D).isEquivalence_functor
end UnitOpticAdapter

/-! ### 2. Cartesian Monoidal Optics and Concrete View-Update Lenses -/

/-- A concrete bimodal view-update lens in a cartesian monoidal category `C`, consisting of a
forward `view : S ⟶ A` morphism and a backward `update : S ⊗ B ⟶ T` morphism. -/
@[ext]
structure ConcreteLens (C : Type u₁) [Category.{v₁} C] [CartesianMonoidalCategory C]
    (S T A B : C) : Type v₁ where
  /-- The forward view morphism `S ⟶ A`. -/
  view : S ⟶ A
  /-- The backward update morphism `S ⊗ B ⟶ T`. -/
  update : S ⊗ B ⟶ T

section CartesianLens
variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
/-- Equivalence between `ConcreteLens C S T A B` and `(S ⟶ A) × (S ⊗ B ⟶ T)`. -/
@[expose, simps]
def ConcreteLens.equivProd (S T A B : C) : ConcreteLens C S T A B ≃ (S ⟶ A) × (S ⊗ B ⟶ T) :=
  ⟨fun L ↦ (L.view, L.update), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The identity concrete lens on `(A, B)`, with `view = 𝟙 A` and `update = snd A B`. -/
@[expose]
def ConcreteLens.id (A B : C) : ConcreteLens C A B A B := ⟨𝟙 A, CartesianMonoidalCategory.snd A B⟩

/-- Definitional unfolding of `ConcreteLens.id A B`. -/
lemma ConcreteLens.id_def (A B : C) :
    ConcreteLens.id A B = ⟨𝟙 A, CartesianMonoidalCategory.snd A B⟩ := rfl

/-- The view morphism of `ConcreteLens.id A B` is `𝟙 A`. -/
@[simp, grind =] lemma ConcreteLens.id_view (A B : C) : (ConcreteLens.id A B).view = 𝟙 A := rfl

/-- The update morphism of `ConcreteLens.id A B` is `CartesianMonoidalCategory.snd A B`. -/
@[simp, grind =] lemma ConcreteLens.id_update (A B : C) :
    (ConcreteLens.id A B).update = CartesianMonoidalCategory.snd A B := rfl

/-- Sequential composition of concrete lenses, with `view = l₁.view ≫ l₂.view` and
`update = lift (fst S V) ((l₁.view ▷ V) ≫ l₂.update) ≫ l₁.update`. -/
@[expose]
def ConcreteLens.comp {S T A B U V : C}
    (l₁ : ConcreteLens C S T A B) (l₂ : ConcreteLens C A B U V) : ConcreteLens C S T U V :=
  ⟨l₁.view ≫ l₂.view, CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.fst S V) ((l₁.view ▷ V) ≫ l₂.update) ≫ l₁.update⟩

/-- Definitional unfolding of `ConcreteLens.comp l₁ l₂`. -/
lemma ConcreteLens.comp_def {S T A B U V : C}
    (l₁ : ConcreteLens C S T A B) (l₂ : ConcreteLens C A B U V) :
    ConcreteLens.comp l₁ l₂ = ⟨l₁.view ≫ l₂.view, CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst S V) ((l₁.view ▷ V) ≫ l₂.update) ≫ l₁.update⟩ := rfl

/-- The view morphism of `ConcreteLens.comp l₁ l₂` is `l₁.view ≫ l₂.view`. -/
@[simp, grind =] lemma ConcreteLens.comp_view {S T A B U V : C}
    (l₁ : ConcreteLens C S T A B) (l₂ : ConcreteLens C A B U V) :
    (ConcreteLens.comp l₁ l₂).view = l₁.view ≫ l₂.view := rfl

/-- The update morphism of `ConcreteLens.comp l₁ l₂`. -/
@[simp, grind =] lemma ConcreteLens.comp_update {S T A B U V : C}
    (l₁ : ConcreteLens C S T A B) (l₂ : ConcreteLens C A B U V) :
    (ConcreteLens.comp l₁ l₂).update = CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst S V) ((l₁.view ▷ V) ≫ l₂.update) ≫ l₁.update := rfl

/-- Left unitality of sequential composition of concrete lenses. -/
@[simp] lemma ConcreteLens.id_comp {S T A B : C} (l : ConcreteLens C S T A B) :
    ConcreteLens.comp (ConcreteLens.id S T) l = l := by ext <;> simp

/-- Right unitality of sequential composition of concrete lenses. -/
@[simp] lemma ConcreteLens.comp_id {S T A B : C} (l : ConcreteLens C S T A B) :
    ConcreteLens.comp l (ConcreteLens.id A B) = l := by ext <;> simp

/-- Associativity of sequential composition of concrete lenses. -/
lemma ConcreteLens.comp_assoc {S T A B U V W Z : C}
    (l₁ : ConcreteLens C S T A B) (l₂ : ConcreteLens C A B U V) (l₃ : ConcreteLens C U V W Z) :
    ConcreteLens.comp (ConcreteLens.comp l₁ l₂) l₃ =
      ConcreteLens.comp l₁ (ConcreteLens.comp l₂ l₃) := by
  ext
  · simp
  · simp only [ConcreteLens.comp_update, ConcreteLens.comp_view, comp_whiskerRight,
      Category.assoc, CartesianMonoidalCategory.comp_lift_assoc]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Explicit equivalence between cartesian monoidal optics `Optic C S T A B` and concrete
view-update lenses `ConcreteLens C S T A B`. -/
@[expose, simps symm_apply]
def cartesianOpticEquivLens (S T A B : C) : Optic C S T A B ≃ ConcreteLens C S T A B where
  toFun := Optic.lift
    (fun M l r ↦ ⟨l ≫ CartesianMonoidalCategory.snd M A,
      ((l ≫ CartesianMonoidalCategory.fst M A) ▷ B) ≫ r⟩)
    (fun {_ _} f l r' ↦ by ext <;> simp [comp_whiskerRight])
  invFun L := Optic.mk S (CartesianMonoidalCategory.lift (𝟙 S) L.view) L.update
  left_inv p := by
    induction p using Optic.ind with
    | _ M l r =>
      dsimp only; rw [Optic.lift_mk]
      have hslide := Optic.slide (M := C) (C := C) (D := C) (l ≫ CartesianMonoidalCategory.fst M A)
        (CartesianMonoidalCategory.lift (𝟙 S) (l ≫ CartesianMonoidalCategory.snd M A)) r
      have hl : CartesianMonoidalCategory.lift (𝟙 S) (l ≫ CartesianMonoidalCategory.snd M A) ≫
          ((l ≫ CartesianMonoidalCategory.fst M A) ⊵ₗ A) = l := by simp
      rw [hl] at hslide; exact hslide.symm
  right_inv L := by
    change (Optic.lift _ _
      (Optic.mk (M := C) S (CartesianMonoidalCategory.lift (𝟙 S) L.view) L.update)) = L
    rw [Optic.lift_mk]; ext <;> simp

/-- Evaluation of `cartesianOpticEquivLens` on `Optic.mk M l r`. -/
@[simp, grind =]
lemma cartesianOpticEquivLens_mk (S T A B M : C) (l : S ⟶ M ⊙ₗ A) (r : M ⊙ₗ B ⟶ T) :
    cartesianOpticEquivLens S T A B (Optic.mk M l r) =
      ⟨l ≫ CartesianMonoidalCategory.snd M A,
        ((l ≫ CartesianMonoidalCategory.fst M A) ▷ B) ≫ r⟩ := rfl

/-- `cartesianOpticEquivLens` sends `Optic.id C A B` to `ConcreteLens.id A B`. -/
@[simp]
theorem cartesianOpticEquivLens_id (A B : C) :
    cartesianOpticEquivLens A B A B (Optic.id C A B) = ConcreteLens.id A B := by
  rw [Optic.id_def, cartesianOpticEquivLens_mk]
  ext <;> simp [CartesianMonoidalCategory.whiskerRight_toUnit_comp_leftUnitor_hom]

/-- `cartesianOpticEquivLens` transports `Optic.comp` to `ConcreteLens.comp`. -/
@[simp]
theorem cartesianOpticEquivLens_comp {S T A B U V : C}
    (p : Optic C S T A B) (q : Optic C A B U V) :
    cartesianOpticEquivLens S T U V (Optic.comp p q) =
      ConcreteLens.comp
        (cartesianOpticEquivLens S T A B p) (cartesianOpticEquivLens A B U V q) := by
  let l₁ := cartesianOpticEquivLens S T A B p
  let l₂ := cartesianOpticEquivLens A B U V q
  have hp : p = (cartesianOpticEquivLens S T A B).symm l₁ :=
    ((cartesianOpticEquivLens S T A B).symm_apply_apply p).symm
  have hq : q = (cartesianOpticEquivLens A B U V).symm l₂ :=
    ((cartesianOpticEquivLens A B U V).symm_apply_apply q).symm
  conv_lhs => rw [hp, hq]
  change cartesianOpticEquivLens S T U V
      (Optic.comp (M := C) (Optic.mk S (CartesianMonoidalCategory.lift (𝟙 S) l₁.view) l₁.update)
        (Optic.mk A (CartesianMonoidalCategory.lift (𝟙 A) l₂.view) l₂.update)) =
    ConcreteLens.comp l₁ l₂
  rw [Optic.comp_mk, cartesianOpticEquivLens_mk]
  ext
  · simp
  · simp only [ConcreteLens.comp_update, selfLeftAction_actionObj,
      selfLeftAction_actionHomRight, selfLeftAction_actionAssocIso]
    have hfst : (CartesianMonoidalCategory.lift (𝟙 S) l₁.view ≫
        S ◁ CartesianMonoidalCategory.lift (𝟙 A) l₂.view ≫ (α_ S A U).inv) ≫
        CartesianMonoidalCategory.fst (S ⊗ A) U =
        CartesianMonoidalCategory.lift (𝟙 S) l₁.view := by simp
    rw [hfst]
    have hmid :
        (CartesianMonoidalCategory.lift (𝟙 S) l₁.view ▷ V) ≫ (α_ S A V).hom ≫ (S ◁ l₂.update) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst S V) ((l₁.view ▷ V) ≫ l₂.update) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc _ _ l₂.update, ← Category.assoc _ _ l₂.update]
        congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    simpa [Category.assoc] using hmid =≫ l₁.update

/-- `(cartesianOpticEquivLens A B A B).symm` maps `ConcreteLens.id A B` to `Optic.id C A B`. -/
lemma cartesianOpticEquivLens_symm_id (A B : C) :
    (cartesianOpticEquivLens A B A B).symm (ConcreteLens.id A B) = Optic.id C A B := by
  apply (cartesianOpticEquivLens A B A B).injective
  rw [Equiv.apply_symm_apply, cartesianOpticEquivLens_id]

/-- `(cartesianOpticEquivLens S T U V).symm` maps `ConcreteLens.comp` to `Optic.comp`. -/
lemma cartesianOpticEquivLens_symm_comp {S T A B U V : C}
    (l₁ : ConcreteLens C S T A B) (l₂ : ConcreteLens C A B U V) :
    (cartesianOpticEquivLens S T U V).symm (ConcreteLens.comp l₁ l₂) =
      Optic.comp ((cartesianOpticEquivLens S T A B).symm l₁)
        ((cartesianOpticEquivLens A B U V).symm l₂) := by
  apply (cartesianOpticEquivLens S T U V).injective
  rw [Equiv.apply_symm_apply, cartesianOpticEquivLens_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Equivalence between cartesian monoidal optics `Optic C S T A B` and
`(S ⟶ A) × (S ⊗ B ⟶ T)`. -/
@[expose, simps! symm_apply]
def cartesianOpticEquivProd (S T A B : C) : Optic C S T A B ≃ (S ⟶ A) × (S ⊗ B ⟶ T) :=
  (cartesianOpticEquivLens S T A B).trans (ConcreteLens.equivProd S T A B)

/-- Evaluation of `cartesianOpticEquivProd` on a representative `Optic.mk M l r`. -/
@[simp, grind =] lemma cartesianOpticEquivProd_mk (S T A B M : C)
    (l : S ⟶ M ⊙ₗ A) (r : M ⊙ₗ B ⟶ T) :
    cartesianOpticEquivProd S T A B (Optic.mk M l r) =
      (l ≫ CartesianMonoidalCategory.snd M A, ((l ≫ CartesianMonoidalCategory.fst M A) ▷ B) ≫ r) :=
  rfl
end CartesianLens

section CoordinateLensWitnesses
/-- Concrete lens accessing and updating the first coordinate of `Bool × Bool` in `Type`. -/
@[expose]
def fstCoordLens : ConcreteLens Type (Bool × Bool) (Bool × Bool) Bool Bool :=
  ⟨TypeCat.ofHom _root_.Prod.fst, TypeCat.ofHom fun p ↦ (p.2, p.1.2)⟩

/-- Definitional unfolding of `fstCoordLens`. -/
lemma fstCoordLens_def :
    fstCoordLens = ⟨TypeCat.ofHom _root_.Prod.fst, TypeCat.ofHom fun p ↦ (p.2, p.1.2)⟩ := rfl

/-- Concrete lens accessing and updating the second coordinate of `Bool × Bool` in `Type`. -/
@[expose]
def sndCoordLens : ConcreteLens Type (Bool × Bool) (Bool × Bool) Bool Bool :=
  ⟨TypeCat.ofHom _root_.Prod.snd, TypeCat.ofHom fun p ↦ (p.1.1, p.2)⟩

/-- Definitional unfolding of `sndCoordLens`. -/
lemma sndCoordLens_def :
    sndCoordLens = ⟨TypeCat.ofHom _root_.Prod.snd, TypeCat.ofHom fun p ↦ (p.1.1, p.2)⟩ := rfl

/-- First-coordinate cartesian monoidal optic on `Bool × Bool` in `Type`. -/
@[expose]
def fstCoordOptic : Optic Type (Bool × Bool) (Bool × Bool) Bool Bool :=
  (cartesianOpticEquivLens (Bool × Bool) (Bool × Bool) Bool Bool).symm fstCoordLens

/-- Definitional unfolding of `fstCoordOptic`. -/
lemma fstCoordOptic_def : fstCoordOptic =
    (cartesianOpticEquivLens (Bool × Bool) (Bool × Bool) Bool Bool).symm fstCoordLens := rfl

/-- Second-coordinate cartesian monoidal optic on `Bool × Bool` in `Type`. -/
@[expose]
def sndCoordOptic : Optic Type (Bool × Bool) (Bool × Bool) Bool Bool :=
  (cartesianOpticEquivLens (Bool × Bool) (Bool × Bool) Bool Bool).symm sndCoordLens

/-- Definitional unfolding of `sndCoordOptic`. -/
lemma sndCoordOptic_def : sndCoordOptic =
    (cartesianOpticEquivLens (Bool × Bool) (Bool × Bool) Bool Bool).symm sndCoordLens := rfl

/-- The first-coordinate and second-coordinate monoidal optics on `Bool × Bool` in `Type` are
distinct. -/
theorem fstCoordOptic_ne_sndCoordOptic : fstCoordOptic ≠ sndCoordOptic := by
  intro h
  have h' := congrArg (cartesianOpticEquivLens (Bool × Bool) (Bool × Bool) Bool Bool) h
  rw [fstCoordOptic_def, sndCoordOptic_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact Bool.noConfusion (congrArg (fun L ↦ L.view (true, false)) h')

/-- `Optic Type (Bool × Bool) (Bool × Bool) Bool Bool` is nontrivial. -/
scoped instance instNontrivialOpticBoolProd :
    Nontrivial (Optic Type (Bool × Bool) (Bool × Bool) Bool Bool) :=
  ⟨⟨fstCoordOptic, sndCoordOptic, fstCoordOptic_ne_sndCoordOptic⟩⟩
end CoordinateLensWitnesses

/-! ### 3. Dual Cocartesian Optics and Concrete Prisms -/

/-- A concrete bimodal prism in a category `C` with binary coproducts, consisting of a backward
constructor `build : B ⟶ T` and a forward pattern-matching morphism `matchHom : S ⟶ T ⨿ A`. -/
@[ext]
structure ConcretePrism (C : Type u₁) [Category.{v₁} C] [Limits.HasBinaryCoproducts C]
    (S T A B : C) : Type v₁ where
  /-- The backward constructor morphism `B ⟶ T`. -/
  build : B ⟶ T
  /-- The forward pattern-matching morphism `S ⟶ T ⨿ A`. -/
  matchHom : S ⟶ Limits.coprod T A

section CocartesianPrism
open Limits
variable {C : Type u₁} [Category.{v₁} C]
/-- Equivalence between `ConcretePrism C S T A B` and `(B ⟶ T) × (S ⟶ T ⨿ A)`. -/
@[expose, simps]
def ConcretePrism.equivProd [HasBinaryCoproducts C] (S T A B : C) :
    ConcretePrism C S T A B ≃ (B ⟶ T) × (S ⟶ T ⨿ A) :=
  ⟨fun P ↦ (P.build, P.matchHom), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The identity concrete prism on `(A, B)`, with `build = 𝟙 B` and `matchHom = coprod.inr`. -/
@[expose]
noncomputable def ConcretePrism.id [HasBinaryCoproducts C] (A B : C) :
    ConcretePrism C A B A B := ⟨𝟙 B, coprod.inr⟩

/-- Definitional unfolding of `ConcretePrism.id A B`. -/
lemma ConcretePrism.id_def [HasBinaryCoproducts C] (A B : C) :
    ConcretePrism.id A B = ⟨𝟙 B, coprod.inr⟩ := rfl

/-- The build morphism of `ConcretePrism.id A B` is `𝟙 B`. -/
@[simp, grind =] lemma ConcretePrism.id_build [HasBinaryCoproducts C] (A B : C) :
    (ConcretePrism.id A B).build = 𝟙 B := rfl

/-- The match morphism of `ConcretePrism.id A B` is `coprod.inr`. -/
@[simp, grind =] lemma ConcretePrism.id_matchHom [HasBinaryCoproducts C] (A B : C) :
    (ConcretePrism.id A B).matchHom = coprod.inr := rfl

/-- Sequential composition of concrete prisms `p₁ : ConcretePrism C S T A B` and
`p₂ : ConcretePrism C A B U V`. -/
@[expose]
noncomputable def ConcretePrism.comp [HasBinaryCoproducts C] {S T A B U V : C}
    (p₁ : ConcretePrism C S T A B) (p₂ : ConcretePrism C A B U V) : ConcretePrism C S T U V :=
  ⟨p₂.build ≫ p₁.build,
    p₁.matchHom ≫ coprod.desc coprod.inl (p₂.matchHom ≫ coprod.map p₁.build (𝟙 U))⟩

/-- Definitional unfolding of `ConcretePrism.comp p₁ p₂`. -/
lemma ConcretePrism.comp_def [HasBinaryCoproducts C] {S T A B U V : C}
    (p₁ : ConcretePrism C S T A B) (p₂ : ConcretePrism C A B U V) :
    ConcretePrism.comp p₁ p₂ = ⟨p₂.build ≫ p₁.build,
      p₁.matchHom ≫ coprod.desc coprod.inl (p₂.matchHom ≫ coprod.map p₁.build (𝟙 U))⟩ := rfl

/-- The build morphism of `ConcretePrism.comp p₁ p₂` is `p₂.build ≫ p₁.build`. -/
@[simp, grind =] lemma ConcretePrism.comp_build [HasBinaryCoproducts C] {S T A B U V : C}
    (p₁ : ConcretePrism C S T A B) (p₂ : ConcretePrism C A B U V) :
    (ConcretePrism.comp p₁ p₂).build = p₂.build ≫ p₁.build := rfl

/-- The match morphism of `ConcretePrism.comp p₁ p₂`. -/
@[simp, grind =] lemma ConcretePrism.comp_matchHom [HasBinaryCoproducts C] {S T A B U V : C}
    (p₁ : ConcretePrism C S T A B) (p₂ : ConcretePrism C A B U V) :
    (ConcretePrism.comp p₁ p₂).matchHom =
      p₁.matchHom ≫ coprod.desc coprod.inl (p₂.matchHom ≫ coprod.map p₁.build (𝟙 U)) := rfl

/-- Left unitality of sequential composition of concrete prisms. -/
@[simp] lemma ConcretePrism.id_comp [HasBinaryCoproducts C] {S T A B : C}
    (p : ConcretePrism C S T A B) :
    ConcretePrism.comp (ConcretePrism.id S T) p = p := by
  ext <;> simp

/-- Right unitality of sequential composition of concrete prisms. -/
@[simp] lemma ConcretePrism.comp_id [HasBinaryCoproducts C] {S T A B : C}
    (p : ConcretePrism C S T A B) :
    ConcretePrism.comp p (ConcretePrism.id A B) = p := by
  ext <;> simp

/-- Associativity of sequential composition of concrete prisms. -/
lemma ConcretePrism.comp_assoc [HasBinaryCoproducts C] {S T A B U V W Z : C}
    (p₁ : ConcretePrism C S T A B) (p₂ : ConcretePrism C A B U V)
    (p₃ : ConcretePrism C U V W Z) :
    ConcretePrism.comp (ConcretePrism.comp p₁ p₂) p₃ =
      ConcretePrism.comp p₁ (ConcretePrism.comp p₂ p₃) := by
  ext
  · simp
  · simp only [ConcretePrism.comp_matchHom, ConcretePrism.comp_build, Category.assoc]
    congr 1; apply coprod.hom_ext <;> simp

/-- Lawfulness of a monomorphic concrete prism `p : ConcretePrism C S S A A`:
building and matching recovers `coprod.inr` (`build_matchHom`), while matching and rebuilding
(leaving the residual branch unchanged) recovers `𝟙 S` (`matchHom_desc`). -/
structure ConcretePrism.IsLawful [HasBinaryCoproducts C] {S A : C}
    (p : ConcretePrism C S S A A) : Prop where
  /-- Match-build law: `p.build ≫ p.matchHom = coprod.inr`. -/
  build_matchHom : p.build ≫ p.matchHom = coprod.inr
  /-- Build-match and constant-residual law: `p.matchHom ≫ coprod.desc (𝟙 S) p.build = 𝟙 S`. -/
  matchHom_desc : p.matchHom ≫ coprod.desc (𝟙 S) p.build = 𝟙 S

/-- Characterization of `ConcretePrism.IsLawful p`. -/
lemma ConcretePrism.isLawful_iff [HasBinaryCoproducts C] {S A : C}
    (p : ConcretePrism C S S A A) :
    p.IsLawful ↔
      p.build ≫ p.matchHom = coprod.inr ∧
      p.matchHom ≫ coprod.desc (𝟙 S) p.build = 𝟙 S :=
  ⟨fun hp ↦ ⟨hp.build_matchHom, hp.matchHom_desc⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The identity concrete prism is lawful. -/
@[simp] theorem ConcretePrism.IsLawful.id [HasBinaryCoproducts C] (S : C) :
    (ConcretePrism.id S S).IsLawful where
  build_matchHom := by simp
  matchHom_desc := by simp

/-- Sequential composition of lawful monomorphic concrete prisms is lawful. -/
theorem ConcretePrism.IsLawful.comp [HasBinaryCoproducts C] {S A B : C}
    {p : ConcretePrism C S S A A} {q : ConcretePrism C A A B B}
    (hp : p.IsLawful) (hq : q.IsLawful) : (p.comp q).IsLawful where
  build_matchHom := by
    simp only [ConcretePrism.comp_build, ConcretePrism.comp_matchHom, Category.assoc]
    rw [reassoc_of% hp.build_matchHom, coprod.inr_desc, ← Category.assoc,
      hq.build_matchHom, coprod.inr_map, Category.id_comp]
  matchHom_desc := by
    simp only [ConcretePrism.comp_matchHom, ConcretePrism.comp_build]
    have hmid : coprod.desc coprod.inl (q.matchHom ≫ coprod.map p.build (𝟙 B)) ≫
        coprod.desc (𝟙 S) (q.build ≫ p.build) = coprod.desc (𝟙 S) p.build := by
      apply coprod.hom_ext
      · simp
      · rw [coprod.inr_desc_assoc, Category.assoc]
        have hmap : coprod.map p.build (𝟙 B) ≫ coprod.desc (𝟙 S) (q.build ≫ p.build) =
            coprod.desc (𝟙 A) q.build ≫ p.build := by
          apply coprod.hom_ext <;> simp
        rw [hmap, reassoc_of% hq.matchHom_desc, coprod.inr_desc]
    rw [Category.assoc, hmid, hp.matchHom_desc]

section CocartesianMonoidal
variable [HasInitial C] [HasBinaryCoproducts C]
attribute [local instance] monoidalOfHasFiniteCoproducts
/-- Explicit equivalence between cocartesian monoidal optics `Optic C S T A B` (over
`monoidalOfHasFiniteCoproducts C`) and concrete prisms `ConcretePrism C S T A B`. -/
@[expose, simps symm_apply]
noncomputable def cocartesianOpticEquivPrism (S T A B : C) :
    Optic C S T A B ≃ ConcretePrism C S T A B where
  toFun := Optic.lift (fun _ l r ↦ ⟨coprod.inr ≫ r, l ≫ coprod.map (coprod.inl ≫ r) (𝟙 A)⟩)
    (fun {_ _} f l r' ↦ by ext <;> simp)
  invFun P := Optic.mk T P.matchHom (coprod.desc (𝟙 T) P.build)
  left_inv p := by
    induction p using Optic.ind with
    | _ M l r =>
      dsimp only; rw [Optic.lift_mk]
      have hslide := Optic.slide (M := C) (C := C) (D := C)
        (coprod.inl ≫ r) l (coprod.desc (𝟙 T) (coprod.inr ≫ r))
      have hr : ((coprod.inl ≫ r) ⊵ₗ B) ≫ coprod.desc (𝟙 T) (coprod.inr ≫ r) = r := by
        dsimp; ext <;> simp
      rw [hr] at hslide; exact hslide
  right_inv P := by
    change (Optic.lift _ _ (Optic.mk (M := C) T P.matchHom (coprod.desc (𝟙 T) P.build))) = P
    rw [Optic.lift_mk]; ext <;> simp

/-- Evaluation of `cocartesianOpticEquivPrism` on `Optic.mk M l r`. -/
@[simp, grind =]
lemma cocartesianOpticEquivPrism_mk (S T A B M : C) (l : S ⟶ M ⊙ₗ A) (r : M ⊙ₗ B ⟶ T) :
    cocartesianOpticEquivPrism S T A B (Optic.mk M l r) =
      ⟨coprod.inr ≫ r, l ≫ coprod.map (coprod.inl ≫ r) (𝟙 A)⟩ := rfl

/-- Equivalence between cocartesian monoidal optics `Optic C S T A B` and
`(B ⟶ T) × (S ⟶ T ⨿ A)`. -/
@[expose, simps! symm_apply]
noncomputable def cocartesianOpticEquivProd (S T A B : C) :
    Optic C S T A B ≃ (B ⟶ T) × (S ⟶ T ⨿ A) :=
  (cocartesianOpticEquivPrism S T A B).trans (ConcretePrism.equivProd S T A B)

/-- Evaluation of `cocartesianOpticEquivProd` on a representative `Optic.mk M l r`. -/
@[simp, grind =] lemma cocartesianOpticEquivProd_mk (S T A B M : C)
    (l : S ⟶ M ⊙ₗ A) (r : M ⊙ₗ B ⟶ T) :
    cocartesianOpticEquivProd S T A B (Optic.mk M l r) =
      (coprod.inr ≫ r, l ≫ coprod.map (coprod.inl ≫ r) (𝟙 A)) := rfl

variable (C) in
/-- When `C` carries `monoidalOfHasFiniteCoproducts C`, `Cᵒᵖ` is a `CartesianMonoidalCategory`
extending `monoidalCategoryOp`. -/
@[expose, instance_reducible]
noncomputable def cartesianMonoidalCategoryOpOfHasFiniteCoproducts :
    CartesianMonoidalCategory Cᵒᵖ where
  isTerminalTensorUnit := IsTerminal.ofUniqueHom (fun X ↦ (initial.to (unop X)).op)
    (fun _ _ ↦ Quiver.Hom.unop_inj (initial.hom_ext _ _))
  fst X Y := (coprod.inl : unop X ⟶ unop X ⨿ unop Y).op
  snd X Y := (coprod.inr : unop Y ⟶ unop X ⨿ unop Y).op
  fst_def X Y := Quiver.Hom.unop_inj <| by dsimp; simp
  snd_def X Y := Quiver.Hom.unop_inj <| by dsimp; simp
  tensorProductIsBinaryProduct X Y :=
    BinaryFan.IsLimit.mk _ (fun f g ↦ (coprod.desc f.unop g.unop).op)
      (fun f g ↦ Quiver.Hom.unop_inj (by simp)) (fun f g ↦ Quiver.Hom.unop_inj (by simp))
      (fun f g m hf hg ↦ Quiver.Hom.unop_inj <| by
        dsimp; apply coprod.hom_ext
        · simpa using congrArg Quiver.Hom.unop hf
        · simpa using congrArg Quiver.Hom.unop hg)

section DualCartesianLens
attribute [local instance] cartesianMonoidalCategoryOpOfHasFiniteCoproducts
  MonoidalLeftAction.oppositeLeftAction
/-- Opposite-category duality between cocartesian optics in `C` and concrete cartesian lenses in
`Cᵒᵖ`, obtained by composing `Optic.dualEquiv.symm` with `cartesianOpticEquivLens`. -/
@[expose]
noncomputable def opticEquivDualCartesianLens (S T A B : C) :
    Optic C S T A B ≃ ConcreteLens Cᵒᵖ (op T) (op S) (op B) (op A) :=
  Optic.dualEquiv.symm.trans (cartesianOpticEquivLens (op T) (op S) (op B) (op A))

/-- Definitional unfolding of `opticEquivDualCartesianLens`. -/
lemma opticEquivDualCartesianLens_def (S T A B : C) :
    opticEquivDualCartesianLens S T A B =
      Optic.dualEquiv.symm.trans (cartesianOpticEquivLens (op T) (op S) (op B) (op A)) := rfl

/-- Forward evaluation of `opticEquivDualCartesianLens` via `Optic.dualEquiv.symm` and
`cartesianOpticEquivLens`. -/
@[simp, grind =] lemma opticEquivDualCartesianLens_apply (S T A B : C) (p : Optic C S T A B) :
    opticEquivDualCartesianLens S T A B p =
      cartesianOpticEquivLens (op T) (op S) (op B) (op A) (Optic.dualEquiv.symm p) := rfl

/-- Inverse evaluation of `opticEquivDualCartesianLens` via `cartesianOpticEquivLens.symm` and
`Optic.dualEquiv`. -/
@[simp, grind =] lemma opticEquivDualCartesianLens_symm_apply (S T A B : C)
    (L : ConcreteLens Cᵒᵖ (op T) (op S) (op B) (op A)) :
    (opticEquivDualCartesianLens S T A B).symm L =
      Optic.dualEquiv ((cartesianOpticEquivLens (op T) (op S) (op B) (op A)).symm L) := rfl

/-- Equivalence between concrete cartesian lenses in `Cᵒᵖ` at `(op T, op S, op B, op A)` and
concrete prisms in `C` at `(S, T, A, B)`. -/
@[expose, simps]
noncomputable def dualCartesianLensEquivPrism (S T A B : C) :
    ConcreteLens Cᵒᵖ (op T) (op S) (op B) (op A) ≃ ConcretePrism C S T A B :=
  ⟨fun L ↦ ⟨L.view.unop, L.update.unop⟩, fun P ↦ ⟨P.build.op, P.matchHom.op⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Composing `opticEquivDualCartesianLens` with `dualCartesianLensEquivPrism` recovers
`cocartesianOpticEquivPrism`. -/
theorem opticEquivDualCartesianLens_trans_prism (S T A B : C) :
    (opticEquivDualCartesianLens S T A B).trans (dualCartesianLensEquivPrism S T A B) =
      cocartesianOpticEquivPrism S T A B := by
  ext p : 1; induction p using Optic.ind with | _ M l r => ext <;> rfl

/-- `cocartesianOpticEquivPrism` sends `Optic.id C A B` to `ConcretePrism.id A B`. -/
@[simp]
theorem cocartesianOpticEquivPrism_id (A B : C) :
    cocartesianOpticEquivPrism A B A B (Optic.id C A B) = ConcretePrism.id A B := by
  rw [← opticEquivDualCartesianLens_trans_prism]
  dsimp only [Equiv.trans_apply, opticEquivDualCartesianLens_apply]
  rw [Optic.dualEquiv_symm_id, cartesianOpticEquivLens_id]; rfl

/-- `cocartesianOpticEquivPrism` transports `Optic.comp` to `ConcretePrism.comp`. -/
@[simp]
theorem cocartesianOpticEquivPrism_comp {S T A B U V : C}
    (p : Optic C S T A B) (q : Optic C A B U V) :
    cocartesianOpticEquivPrism S T U V (Optic.comp p q) =
      ConcretePrism.comp
        (cocartesianOpticEquivPrism S T A B p) (cocartesianOpticEquivPrism A B U V q) := by
  have h₁ : cocartesianOpticEquivPrism S T A B p =
      dualCartesianLensEquivPrism S T A B (opticEquivDualCartesianLens S T A B p) := by
    rw [← opticEquivDualCartesianLens_trans_prism]; rfl
  have h₂ : cocartesianOpticEquivPrism A B U V q =
      dualCartesianLensEquivPrism A B U V (opticEquivDualCartesianLens A B U V q) := by
    rw [← opticEquivDualCartesianLens_trans_prism]; rfl
  rw [← opticEquivDualCartesianLens_trans_prism, h₁, h₂]
  dsimp only [Equiv.trans_apply, opticEquivDualCartesianLens_apply]
  rw [Optic.dualEquiv_symm_comp, cartesianOpticEquivLens_comp]; ext <;> rfl
end DualCartesianLens
end CocartesianMonoidal
end CocartesianPrism

/-! ### 4. Closed and Braided Monoidal Optics: Internal-Hom Reduction -/

section ClosedOptics
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
/-- When `B : C` is closed (`[Closed B]`), right-tensor monoidal optics `Optic Cᴹᵒᵖ S T A B`
correspond bijectively to morphisms `S ⟶ A ⊗ (B ⟶[C] T)`. -/
@[expose, simps symm_apply]
def rightTensorOpticEquivIhom (S T A B : C) [Closed B] :
    Optic Cᴹᵒᵖ S T A B ≃ (S ⟶ A ⊗ (B ⟶[C] T)) where
  toFun := Optic.lift (fun _ l r ↦ l ≫ (A ◁ MonoidalClosed.curry r))
    (fun {_ _} f l r' ↦ by
      change (l ≫ (A ◁ f.unmop)) ≫ (A ◁ MonoidalClosed.curry r') =
        l ≫ (A ◁ MonoidalClosed.curry ((B ◁ f.unmop) ≫ r'))
      rw [MonoidalClosed.curry_natural_left, whiskerLeft_comp, Category.assoc])
  invFun k := Optic.mk (mop (B ⟶[C] T)) k ((ihom.ev B).app T)
  left_inv p := by
    induction p using Optic.ind with
    | _ m l r =>
      dsimp only; rw [Optic.lift_mk]
      have hslide := Optic.slide (M := Cᴹᵒᵖ) (C := C) (D := C)
        (Quiver.Hom.mop (X := m.unmop) (Y := (B ⟶[C] T)) (MonoidalClosed.curry r))
        l ((ihom.ev B).app T)
      change Optic.mk (mop (B ⟶[C] T)) (l ≫ (A ◁ MonoidalClosed.curry r)) ((ihom.ev B).app T) =
        Optic.mk m l ((B ◁ MonoidalClosed.curry r) ≫ (ihom.ev B).app T) at hslide
      rw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app] at hslide; exact hslide
  right_inv k := by
    change (Optic.lift _ _ (Optic.mk (M := Cᴹᵒᵖ) (mop (B ⟶[C] T)) k ((ihom.ev B).app T))) = k
    rw [Optic.lift_mk, ← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry,
      whiskerLeft_id]
    exact Category.comp_id k

/-- Evaluation of `rightTensorOpticEquivIhom` on `Optic.mk m l r`. -/
@[simp, grind =]
lemma rightTensorOpticEquivIhom_mk (S T A B : C) [Closed B] (m : Cᴹᵒᵖ)
    (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    rightTensorOpticEquivIhom S T A B (Optic.mk m l r) = l ≫ (A ◁ MonoidalClosed.curry r) := rfl

/-- Evaluation of `rightTensorOpticEquivIhom` on `Optic.mk (mop M) l r`. -/
@[grind =]
lemma rightTensorOpticEquivIhom_mk_mop (S T A B : C) [Closed B] (M : C)
    (l : S ⟶ A ⊗ M) (r : B ⊗ M ⟶ T) :
    rightTensorOpticEquivIhom S T A B (Optic.mk (mop M) l r) =
      l ≫ (A ◁ MonoidalClosed.curry r) := rfl

section Braided
variable [BraidedCategory C]
/-- In any braided monoidal category `C`, transporting legs along `(β_ M A).hom` and `(β_ M B).inv`
identifies `Optic C S T A B` with `Optic Cᴹᵒᵖ S T A B`. -/
@[expose, simps -isSimp]
def braidedOpticEquivMop (S T A B : C) : Optic C S T A B ≃ Optic Cᴹᵒᵖ S T A B where
  toFun := Optic.lift (fun M l r ↦ Optic.mk (mop M) (l ≫ (β_ M A).hom) ((β_ M B).inv ≫ r))
    (fun {M M'} f l r' ↦ by
      have hslide := Optic.slide (M := Cᴹᵒᵖ) (C := C) (D := C) f.mop
        (l ≫ (β_ M A).hom) ((β_ M' B).inv ≫ r')
      have hl : (l ≫ f ⊵ₗ A) ≫ (β_ M' A).hom = (l ≫ (β_ M A).hom) ≫ (f.mop ⊵ₗ A) := by
        change (l ≫ (f ▷ A)) ≫ (β_ M' A).hom = (l ≫ (β_ M A).hom) ≫ (A ◁ f); simp
      have hr : (f.mop ⊵ₗ B) ≫ ((β_ M' B).inv ≫ r') = (β_ M B).inv ≫ (f ⊵ₗ B ≫ r') := by
        change (B ◁ f) ≫ (β_ M' B).inv ≫ r' = (β_ M B).inv ≫ (f ▷ B) ≫ r'
        rw [BraidedCategory.braiding_inv_naturality_right_assoc]
      rw [hl, hslide, hr])
  invFun := Optic.lift
    (fun m l' r' ↦ Optic.mk m.unmop (l' ≫ (β_ m.unmop A).inv) ((β_ m.unmop B).hom ≫ r'))
    (fun {m m'} g l' r' ↦ by
      have hslide := Optic.slide (M := C) (C := C) (D := C) g.unmop
        (l' ≫ (β_ m.unmop A).inv) ((β_ m'.unmop B).hom ≫ r')
      have hl : (l' ≫ (g ⊵ₗ A)) ≫ (β_ m'.unmop A).inv =
          (l' ≫ (β_ m.unmop A).inv) ≫ (g.unmop ⊵ₗ A) := by
        change (l' ≫ (A ◁ g.unmop)) ≫ (β_ m'.unmop A).inv =
          (l' ≫ (β_ m.unmop A).inv) ≫ (g.unmop ▷ A)
        rw [Category.assoc, BraidedCategory.braiding_inv_naturality_right, Category.assoc]
      have hr : (g.unmop ⊵ₗ B) ≫ ((β_ m'.unmop B).hom ≫ r') =
          (β_ m.unmop B).hom ≫ ((g ⊵ₗ B) ≫ r') := by
        change (g.unmop ▷ B) ≫ (β_ m'.unmop B).hom ≫ r' =
          (β_ m.unmop B).hom ≫ (B ◁ g.unmop) ≫ r'
        rw [BraidedCategory.braiding_naturality_left_assoc]
      rw [hl, hslide, hr])
  left_inv p := by
    induction p using Optic.ind with
    | _ M l r => rw [Optic.lift_mk, Optic.lift_mk]; congr 1 <;> simp
  right_inv q := by
    induction q using Optic.ind with
    | _ m l' r' => rw [Optic.lift_mk, Optic.lift_mk]; congr 1 <;> simp

/-- Evaluation of `braidedOpticEquivMop` on `Optic.mk M l r`. -/
@[simp, grind =]
lemma braidedOpticEquivMop_mk (S T A B M : C) (l : S ⟶ M ⊙ₗ A) (r : M ⊙ₗ B ⟶ T) :
    braidedOpticEquivMop S T A B (Optic.mk M l r) =
      Optic.mk (mop M) (l ≫ (β_ M A).hom) ((β_ M B).inv ≫ r) := rfl

/-- Evaluation of `(braidedOpticEquivMop S T A B).symm` on `Optic.mk m l' r'`. -/
@[simp, grind =]
lemma braidedOpticEquivMop_symm_mk (S T A B : C) (m : Cᴹᵒᵖ)
    (l' : S ⟶ m ⊙ₗ A) (r' : m ⊙ₗ B ⟶ T) :
    (braidedOpticEquivMop S T A B).symm (Optic.mk m l' r') =
      Optic.mk m.unmop (l' ≫ (β_ m.unmop A).inv) ((β_ m.unmop B).hom ≫ r') := rfl

/-- `braidedOpticEquivMop` preserves the identity optic. -/
@[simp]
lemma braidedOpticEquivMop_id (A B : C) :
    braidedOpticEquivMop A B A B (Optic.id C A B) = Optic.id Cᴹᵒᵖ A B := by
  rw [Optic.id_def, Optic.id_def, braidedOpticEquivMop_mk]
  change Optic.mk (mop (𝟙_ C)) ((λ_ A).inv ≫ (β_ (𝟙_ C) A).hom) ((β_ (𝟙_ C) B).inv ≫ (λ_ B).hom) =
    Optic.mk (mop (𝟙_ C)) (ρ_ A).inv (ρ_ B).hom
  congr 1 <;> simp

/-- In a braided monoidal category `C` with `[Closed B]`, `Optic C S T A B` corresponds bijectively
to `S ⟶ A ⊗ (B ⟶[C] T)`. -/
@[expose]
def braidedClosedOpticEquivIhom (S T A B : C) [Closed B] :
    Optic C S T A B ≃ (S ⟶ A ⊗ (B ⟶[C] T)) :=
  (braidedOpticEquivMop S T A B).trans (rightTensorOpticEquivIhom S T A B)

/-- Definitional unfolding of `braidedClosedOpticEquivIhom`. -/
lemma braidedClosedOpticEquivIhom_def (S T A B : C) [Closed B] :
    braidedClosedOpticEquivIhom S T A B =
      (braidedOpticEquivMop S T A B).trans (rightTensorOpticEquivIhom S T A B) := rfl

/-- Evaluation of `braidedClosedOpticEquivIhom` on `Optic.mk M l r`. -/
@[simp, grind =]
lemma braidedClosedOpticEquivIhom_mk (S T A B M : C) [Closed B] (l : S ⟶ M ⊙ₗ A) (r : M ⊗ B ⟶ T) :
    braidedClosedOpticEquivIhom S T A B (Optic.mk M l r) =
      l ≫ (β_ M A).hom ≫ (A ◁ MonoidalClosed.curry ((β_ M B).inv ≫ r)) := by
  dsimp only [braidedClosedOpticEquivIhom, Equiv.trans_apply]
  rw [braidedOpticEquivMop_mk, rightTensorOpticEquivIhom_mk, Category.assoc]

/-- Inverse of `braidedClosedOpticEquivIhom` on `k : S ⟶ A ⊗ (B ⟶[C] T)`. -/
@[simp, grind =]
lemma braidedClosedOpticEquivIhom_symm_apply (S T A B : C) [Closed B] (k : S ⟶ A ⊗ (B ⟶[C] T)) :
    (braidedClosedOpticEquivIhom S T A B).symm k =
      Optic.mk (B ⟶[C] T) (k ≫ (β_ (B ⟶[C] T) A).inv)
        ((β_ (B ⟶[C] T) B).hom ≫ (ihom.ev B).app T) := by
  dsimp only [braidedClosedOpticEquivIhom, Equiv.symm_trans_apply]
  rw [rightTensorOpticEquivIhom_symm_apply, braidedOpticEquivMop_symm_mk]
end Braided
end ClosedOptics

/-! ### 5. Two-Sided Monoidal Contexts and 1-Combs -/

section TwoSidedContexts
open PaperLib.CategoryTheory.MonoidalCategory
attribute [local instance] MonoidalCategory.envelopeLeftAction
/-- A two-sided monoidal optic for monoidal biactions of `(M, N)` on `C` and `D`, defined as
`Optic (M × Nᴹᵒᵖ) S T A B` over `MonoidalCategory.envelopeLeftAction`. -/
@[expose]
def TwoSidedOptic (M : Type uₘ) (N : Type uₙ) {C : Type u₁} {D : Type u₂}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{vₙ} N] [MonoidalCategory N]
    [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C]
    [MonoidalLeftAction M D] [MonoidalRightAction N D] [MonoidalBiaction M N D]
    (S : C) (T : D) (A : C) (B : D) : Type (max (max uₘ uₙ) v₁ v₂) :=
  Optic (M × Nᴹᵒᵖ) S T A B

/-- Definitional unfolding of `TwoSidedOptic M N S T A B`. -/
lemma TwoSidedOptic_def (M : Type uₘ) (N : Type uₙ) {C : Type u₁} {D : Type u₂}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{vₙ} N] [MonoidalCategory N]
    [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C]
    [MonoidalLeftAction M D] [MonoidalRightAction N D] [MonoidalBiaction M N D]
    (S : C) (T : D) (A : C) (B : D) : TwoSidedOptic M N S T A B = Optic (M × Nᴹᵒᵖ) S T A B := rfl

section TwoSidedOpticAPI
open _root_.CategoryTheory.Prod
variable {M : Type uₘ} {N : Type uₙ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{vₙ} N] [MonoidalCategory N]
  [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalRightAction N C] [MonoidalBiaction M N C]
  [MonoidalLeftAction M D] [MonoidalRightAction N D] [MonoidalBiaction M N D]
/-- Construct a two-sided monoidal optic from residuals `m : M` and `n : N`, forward leg
`l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n`, and backward leg `r : (m ⊙ₗ B) ⊙ᵣ n ⟶ T`. -/
@[expose]
def TwoSidedOptic.mk {S A : C} {T B : D} (m : M) (n : N)
    (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r : (m ⊙ₗ B) ⊙ᵣ n ⟶ T) : TwoSidedOptic M N S T A B :=
  Optic.mk (m, mop n) l r

/-- Definitional unfolding of `TwoSidedOptic.mk m n l r`. -/
lemma TwoSidedOptic.mk_def {S A : C} {T B : D} (m : M) (n : N)
    (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r : (m ⊙ₗ B) ⊙ᵣ n ⟶ T) :
    TwoSidedOptic.mk m n l r = Optic.mk (M := M × Nᴹᵒᵖ) (m, mop n) l r := rfl

/-- Quotient induction principle for `TwoSidedOptic M N S T A B`. -/
@[elab_as_elim]
theorem TwoSidedOptic.ind {S A : C} {T B : D} {P : TwoSidedOptic M N S T A B → Prop}
    (h : ∀ (m : M) (n : N) (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r : (m ⊙ₗ B) ⊙ᵣ n ⟶ T),
      P (TwoSidedOptic.mk m n l r)) (p : TwoSidedOptic M N S T A B) : P p := by
  induction p using Optic.ind with | _ mn l r => exact h mn.1 mn.2.unmop l r

/-- Independent left sliding in `TwoSidedOptic M N S T A B` along `f : m ⟶ m'` in `M`. -/
theorem TwoSidedOptic.slide_left {S A : C} {T B : D} {m m' : M} (f : m ⟶ m') (n : N)
    (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r' : (m' ⊙ₗ B) ⊙ᵣ n ⟶ T) :
    TwoSidedOptic.mk m' n (l ≫ (f ⊵ₗ A) ⊵ᵣ n) r' =
      TwoSidedOptic.mk m n l ((f ⊵ₗ B) ⊵ᵣ n ≫ r') := by
  change Optic.mk (M := M × Nᴹᵒᵖ) (m', mop n) (l ≫ (f ⊵ₗ A) ⊵ᵣ n) r' =
    Optic.mk (M := M × Nᴹᵒᵖ) (m, mop n) l ((f ⊵ₗ B) ⊵ᵣ n ≫ r')
  simpa using Optic.slide (M := M × Nᴹᵒᵖ) (f ×ₘ 𝟙 (mop n)) l r'

/-- Independent right sliding in `TwoSidedOptic M N S T A B` along `g : n ⟶ n'` in `N`. -/
theorem TwoSidedOptic.slide_right {S A : C} {T B : D} (m : M) {n n' : N} (g : n ⟶ n')
    (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r'' : (m ⊙ₗ B) ⊙ᵣ n' ⟶ T) :
    TwoSidedOptic.mk m n' (l ≫ (m ⊙ₗ A) ⊴ᵣ g) r'' =
      TwoSidedOptic.mk m n l ((m ⊙ₗ B) ⊴ᵣ g ≫ r'') := by
  change Optic.mk (M := M × Nᴹᵒᵖ) (m, mop n') (l ≫ (m ⊙ₗ A) ⊴ᵣ g) r'' =
    Optic.mk (M := M × Nᴹᵒᵖ) (m, mop n) l ((m ⊙ₗ B) ⊴ᵣ g ≫ r'')
  simpa using Optic.slide (M := M × Nᴹᵒᵖ) (𝟙 m ×ₘ g.mop) l r''

/-- Joint sliding in `TwoSidedOptic M N S T A B` along `f : m ⟶ m'` and `g : n ⟶ n'`. -/
theorem TwoSidedOptic.slide_joint {S A : C} {T B : D} {m m' : M} {n n' : N}
    (f : m ⟶ m') (g : n ⟶ n') (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r' : (m' ⊙ₗ B) ⊙ᵣ n' ⟶ T) :
    TwoSidedOptic.mk m' n' (l ≫ ((f ⊵ₗ A) ⊙ᵣₘ g)) r' =
      TwoSidedOptic.mk m n l (((f ⊵ₗ B) ⊙ᵣₘ g) ≫ r') := by
  rw [MonoidalRightAction.actionHom_def (f ⊵ₗ A) g, MonoidalRightAction.actionHom_def (f ⊵ₗ B) g,
    ← Category.assoc l, TwoSidedOptic.slide_right, TwoSidedOptic.slide_left, Category.assoc]

section LiftOfLeftRight
variable {S A : C} {T B : D} {α : Sort*}
  (F : ∀ (m : M) (n : N), (S ⟶ (m ⊙ₗ A) ⊙ᵣ n) → ((m ⊙ₗ B) ⊙ᵣ n ⟶ T) → α)
  (hLeft : ∀ {m m' : M} (f : m ⟶ m') (n : N) (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r' : (m' ⊙ₗ B) ⊙ᵣ n ⟶ T),
    F m' n (l ≫ (f ⊵ₗ A) ⊵ᵣ n) r' = F m n l ((f ⊵ₗ B) ⊵ᵣ n ≫ r'))
  (hRight : ∀ (m : M) {n n' : N} (g : n ⟶ n') (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r'' : (m ⊙ₗ B) ⊙ᵣ n' ⟶ T),
    F m n' (l ≫ (m ⊙ₗ A) ⊴ᵣ g) r'' = F m n l ((m ⊙ₗ B) ⊴ᵣ g ≫ r''))
/-- Factored universal eliminator out of `TwoSidedOptic M N S T A B` from separate invariance under
left and right sliding. -/
@[expose]
def TwoSidedOptic.liftOfLeftRight : TwoSidedOptic M N S T A B → α :=
  Optic.lift (fun mn l r ↦ F mn.1 mn.2.unmop l r) (fun {_ _} fg l r' ↦ by
    rw [MonoidalCategory.envelopeLeftAction_actionHomLeft,
      MonoidalCategory.envelopeLeftAction_actionHomLeft,
      MonoidalRightAction.actionHom_def (fg.1 ⊵ₗ A) fg.2.unmop,
      MonoidalRightAction.actionHom_def (fg.1 ⊵ₗ B) fg.2.unmop,
      ← Category.assoc l, hRight, hLeft, Category.assoc])

/-- Definitional unfolding of `TwoSidedOptic.liftOfLeftRight`. -/
lemma TwoSidedOptic.liftOfLeftRight_def (p : TwoSidedOptic M N S T A B) :
    TwoSidedOptic.liftOfLeftRight F hLeft hRight p =
      Optic.lift (fun mn l r ↦ F mn.1 mn.2.unmop l r) (fun {_ _} fg l r' ↦ by
        rw [MonoidalCategory.envelopeLeftAction_actionHomLeft,
          MonoidalCategory.envelopeLeftAction_actionHomLeft,
          MonoidalRightAction.actionHom_def (fg.1 ⊵ₗ A) fg.2.unmop,
          MonoidalRightAction.actionHom_def (fg.1 ⊵ₗ B) fg.2.unmop,
          ← Category.assoc l, hRight, hLeft, Category.assoc]) p := rfl

/-- Evaluation of `TwoSidedOptic.liftOfLeftRight` on `TwoSidedOptic.mk m n l r`. -/
@[simp, grind =] lemma TwoSidedOptic.liftOfLeftRight_mk (m : M) (n : N)
    (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r : (m ⊙ₗ B) ⊙ᵣ n ⟶ T) :
    TwoSidedOptic.liftOfLeftRight F hLeft hRight (TwoSidedOptic.mk m n l r) = F m n l r := rfl
end LiftOfLeftRight

/-- Homogeneous two-sided hole evaluation: plugging `h : A ⟶ B` in `C` into
`TwoSidedOptic.mk m n l r` evaluates `l ≫ ((m ⊴ₗ h) ⊵ᵣ n) ≫ r : S ⟶ T`. -/
@[simp, grind =]
lemma TwoSidedOptic.plug_mk {S T A B : C} (m : M) (n : N)
    (l : S ⟶ (m ⊙ₗ A) ⊙ᵣ n) (r : (m ⊙ₗ B) ⊙ᵣ n ⟶ T) (h : A ⟶ B) :
    Optic.plug (TwoSidedOptic.mk m n l r) h = l ≫ ((m ⊴ₗ h) ⊵ᵣ n) ≫ r := by
  rw [TwoSidedOptic.mk_def, Optic.plug_mk, MonoidalCategory.envelopeLeftAction_actionHomRight]
end TwoSidedOpticAPI

section OneCombs
/-- A two-sided 1-comb in a monoidal category `C`, defined by specializing `TwoSidedOptic` to the
canonical tensor self-biaction of `C`. -/
@[expose]
def OneComb (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (S T A B : C) : Type (max u₁ v₁) :=
  TwoSidedOptic C C S T A B

/-- Definitional unfolding of `OneComb C S T A B`. -/
lemma OneComb_def (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (S T A B : C) :
    OneComb C S T A B = TwoSidedOptic C C S T A B := rfl
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
/-- Construct a 1-comb in `OneComb C S T A B` from wire residuals `L R : C`, forward splitting
`l : S ⟶ (L ⊗ A) ⊗ R`, and backward recombination `r : (L ⊗ B) ⊗ R ⟶ T`. -/
@[expose]
def OneComb.mk {S T A B : C} (L R : C) (l : S ⟶ (L ⊗ A) ⊗ R) (r : (L ⊗ B) ⊗ R ⟶ T) :
    OneComb C S T A B := TwoSidedOptic.mk (M := C) (N := C) L R l r

/-- Definitional unfolding of `OneComb.mk L R l r`. -/
lemma OneComb.mk_def {S T A B : C} (L R : C) (l : S ⟶ (L ⊗ A) ⊗ R) (r : (L ⊗ B) ⊗ R ⟶ T) :
    OneComb.mk L R l r = TwoSidedOptic.mk (M := C) (N := C) L R l r := rfl

/-- Quotient induction principle for `OneComb C S T A B`. -/
@[elab_as_elim]
theorem OneComb.ind {S T A B : C} {P : OneComb C S T A B → Prop}
    (h : ∀ (L R : C) (l : S ⟶ (L ⊗ A) ⊗ R) (r : (L ⊗ B) ⊗ R ⟶ T), P (OneComb.mk L R l r))
    (p : OneComb C S T A B) : P p := TwoSidedOptic.ind h p

/-- Left wire-residual tensor sliding in `OneComb C S T A B` along `f : L ⟶ L'`. -/
theorem OneComb.slide_left {S T A B L L' : C} (f : L ⟶ L') (R : C)
    (l : S ⟶ (L ⊗ A) ⊗ R) (r' : (L' ⊗ B) ⊗ R ⟶ T) :
    OneComb.mk L' R (l ≫ ((f ▷ A) ▷ R)) r' = OneComb.mk L R l (((f ▷ B) ▷ R) ≫ r') :=
  TwoSidedOptic.slide_left (M := C) (N := C) f R l r'

/-- Right wire-residual tensor sliding in `OneComb C S T A B` along `g : R ⟶ R'`. -/
theorem OneComb.slide_right {S T A B : C} (L : C) {R R' : C} (g : R ⟶ R')
    (l : S ⟶ (L ⊗ A) ⊗ R) (r'' : (L ⊗ B) ⊗ R' ⟶ T) :
    OneComb.mk L R' (l ≫ ((L ⊗ A) ◁ g)) r'' = OneComb.mk L R l (((L ⊗ B) ◁ g) ≫ r'') :=
  TwoSidedOptic.slide_right (M := C) (N := C) L g l r''

section OneCombLift
variable {S T A B : C} {α : Sort*}
  (F : ∀ (L R : C), (S ⟶ (L ⊗ A) ⊗ R) → ((L ⊗ B) ⊗ R ⟶ T) → α)
  (hLeft : ∀ {L L' : C} (f : L ⟶ L') (R : C) (l : S ⟶ (L ⊗ A) ⊗ R) (r' : (L' ⊗ B) ⊗ R ⟶ T),
    F L' R (l ≫ ((f ▷ A) ▷ R)) r' = F L R l (((f ▷ B) ▷ R) ≫ r'))
  (hRight : ∀ (L : C) {R R' : C} (g : R ⟶ R') (l : S ⟶ (L ⊗ A) ⊗ R) (r'' : (L ⊗ B) ⊗ R' ⟶ T),
    F L R' (l ≫ ((L ⊗ A) ◁ g)) r'' = F L R l (((L ⊗ B) ◁ g) ≫ r''))
/-- Factored universal eliminator out of `OneComb C S T A B` from separate invariance under left
and right wire sliding. -/
@[expose]
def OneComb.liftOfLeftRight : OneComb C S T A B → α :=
  TwoSidedOptic.liftOfLeftRight (M := C) (N := C) F hLeft hRight

/-- Definitional unfolding of `OneComb.liftOfLeftRight`. -/
lemma OneComb.liftOfLeftRight_def (p : OneComb C S T A B) :
    OneComb.liftOfLeftRight F hLeft hRight p =
      TwoSidedOptic.liftOfLeftRight (M := C) (N := C) F hLeft hRight p := rfl

/-- Evaluation of `OneComb.liftOfLeftRight` on a representative `OneComb.mk L R l r`. -/
@[simp, grind =] lemma OneComb.liftOfLeftRight_mk (L R : C)
    (l : S ⟶ (L ⊗ A) ⊗ R) (r : (L ⊗ B) ⊗ R ⟶ T) :
    OneComb.liftOfLeftRight F hLeft hRight (OneComb.mk L R l r) = F L R l r := rfl
end OneCombLift

/-- Sequential composition of 1-combs `OneComb.mk L₁ R₁ l₁ r₁` and `OneComb.mk L₂ R₂ l₂ r₂`
composes wire residuals via `(L₁ ⊗ L₂, R₂ ⊗ R₁)`. -/
theorem OneComb.comp_mk {S T A B U V : C}
    (L₁ R₁ : C) (l₁ : S ⟶ (L₁ ⊗ A) ⊗ R₁) (r₁ : (L₁ ⊗ B) ⊗ R₁ ⟶ T)
    (L₂ R₂ : C) (l₂ : A ⟶ (L₂ ⊗ U) ⊗ R₂) (r₂ : (L₂ ⊗ V) ⊗ R₂ ⟶ B) :
    Optic.comp (OneComb.mk L₁ R₁ l₁ r₁) (OneComb.mk L₂ R₂ l₂ r₂) =
      OneComb.mk (L₁ ⊗ L₂) (R₂ ⊗ R₁)
        (l₁ ≫ ((L₁ ◁ l₂) ▷ R₁) ≫ (((α_ L₁ (L₂ ⊗ U) R₂).inv ▷ R₁) ≫
          (((α_ L₁ L₂ U).inv ▷ R₂) ▷ R₁) ≫ (α_ ((L₁ ⊗ L₂) ⊗ U) R₂ R₁).hom))
        (((α_ ((L₁ ⊗ L₂) ⊗ V) R₂ R₁).inv ≫ (((α_ L₁ L₂ V).hom ▷ R₂) ▷ R₁) ≫
          ((α_ L₁ (L₂ ⊗ V) R₂).hom ▷ R₁)) ≫ ((L₁ ◁ r₂) ▷ R₁) ≫ r₁) := by
  rw [OneComb.mk_def, OneComb.mk_def, TwoSidedOptic.mk_def, TwoSidedOptic.mk_def, Optic.comp_mk]
  change Optic.mk (L₁ ⊗ L₂, mop (R₂ ⊗ R₁)) _ _ = OneComb.mk (L₁ ⊗ L₂) (R₂ ⊗ R₁) _ _
  rw [OneComb.mk_def, TwoSidedOptic.mk_def]; congr 1
  · simp [MonoidalCategory.envelopeLeftAction_actionAssocIso_inv]
  · simp [MonoidalCategory.envelopeLeftAction_actionAssocIso_hom]

/-- Hole evaluation of `OneComb.mk L R l r` on `h : A ⟶ B` sandwiches `h` as
`l ≫ ((L ◁ h) ▷ R) ≫ r : S ⟶ T`. -/
@[simp, grind =]
lemma OneComb.plug_mk {S T A B : C} (L R : C)
    (l : S ⟶ (L ⊗ A) ⊗ R) (r : (L ⊗ B) ⊗ R ⟶ T) (h : A ⟶ B) :
    Optic.plug (OneComb.mk L R l r) h = l ≫ ((L ◁ h) ▷ R) ≫ r :=
  TwoSidedOptic.plug_mk L R l r h

/-- Coend realization of 1-combs `OneComb C S T A B` over `C × Cᴹᵒᵖ`. -/
@[expose, simps!]
def oneCombEquivCoend (S T A B : C) :
    OneComb C S T A B ≃ Limits.Types.coend (opticDiagram (C × Cᴹᵒᵖ) S T A B) :=
  opticEquivCoend (C × Cᴹᵒᵖ) S T A B
end OneCombs
section OneCombCoendPresentations
open _root_.CategoryTheory.Prod
section Diagrams
variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
/-- Hom-product bifunctor `(C × C)ᵒᵖ ⥤ (C × C) ⥤ Type (max v₁ u₁)` realizing `OneComb C S T A B`. -/
@[expose]
def oneCombProdDiagram (S T A B : C) : (C × C)ᵒᵖ ⥤ (C × C) ⥤ Type (max v₁ u₁) where
  obj p₁ := { obj p₂ := ULift.{u₁} ((S ⟶ (p₂.1 ⊗ A) ⊗ p₂.2) × (((unop p₁).1 ⊗ B) ⊗ (unop p₁).2 ⟶ T))
              map fg := TypeCat.ofHom fun x ↦ ⟨(x.down.1 ≫ ((fg.1 ▷ A) ⊗ₘ fg.2), x.down.2)⟩
              map_id _ := by ext x <;> simp, map_comp _ _ := by ext x <;> simp }
  map fg := { app _ := TypeCat.ofHom fun x ↦ ⟨(x.down.1, ((fg.unop.1 ▷ B) ⊗ₘ fg.unop.2) ≫ x.down.2)⟩
              naturality {_ _} _ := by ext x <;> simp }
  map_id _ := by ext p₂ x <;> simp
  map_comp _ _ := by ext p₂ x <;> simp

/-- Definitional unfolding of `oneCombProdDiagram C S T A B`. -/
lemma oneCombProdDiagram_def (S T A B : C) : oneCombProdDiagram C S T A B =
    { obj p₁ :=
        { obj p₂ := ULift.{u₁} ((S ⟶ (p₂.1 ⊗ A) ⊗ p₂.2) × (((unop p₁).1 ⊗ B) ⊗ (unop p₁).2 ⟶ T))
          map fg := TypeCat.ofHom fun x ↦ ⟨(x.down.1 ≫ ((fg.1 ▷ A) ⊗ₘ fg.2), x.down.2)⟩
          map_id _ := by ext x <;> simp, map_comp _ _ := by ext x <;> simp }
      map fg := { app _ := TypeCat.ofHom fun x ↦
                    ⟨(x.down.1, ((fg.unop.1 ▷ B) ⊗ₘ fg.unop.2) ≫ x.down.2)⟩
                  naturality := ((oneCombProdDiagram C S T A B).map fg).naturality }
      map_id _ := by ext p₂ x <;> simp, map_comp _ _ := by ext p₂ x <;> simp } := rfl

/-- Object evaluation of `oneCombProdDiagram C S T A B` at `(p₁, p₂)`. -/
@[simp, grind =] lemma oneCombProdDiagram_obj_obj (S T A B : C) (p₁ : (C × C)ᵒᵖ) (p₂ : C × C) :
    ((oneCombProdDiagram C S T A B).obj p₁).obj p₂ =
      ULift.{u₁, v₁} ((S ⟶ (p₂.1 ⊗ A) ⊗ p₂.2) × (((unop p₁).1 ⊗ B) ⊗ (unop p₁).2 ⟶ T)) := rfl

/-- Covariant morphism action of `oneCombProdDiagram C S T A B` in the second pair variable. -/
@[simp, grind =] lemma oneCombProdDiagram_obj_map (S T A B : C) (p₁ : (C × C)ᵒᵖ) {p₂ p₂'}
    (fg : p₂ ⟶ p₂') : ((oneCombProdDiagram C S T A B).obj p₁).map fg = TypeCat.ofHom fun x ↦
      ULift.up ((ULift.down x).1 ≫ ((fg.1 ▷ A) ⊗ₘ fg.2), (ULift.down x).2) := rfl

/-- Contravariant morphism action of `oneCombProdDiagram C S T A B` in the first pair variable. -/
@[simp, grind =] lemma oneCombProdDiagram_map_app (S T A B : C) {p₁ p₁'} (fg : p₁ ⟶ p₁')
    (p₂ : C × C) : ((oneCombProdDiagram C S T A B).map fg).app p₂ = TypeCat.ofHom fun x ↦
      ULift.up ((ULift.down x).1, ((fg.unop.1 ▷ B) ⊗ₘ fg.unop.2) ≫ (ULift.down x).2) := rfl

/-- Inner `R`-indexed hom-product bifunctor `Cᵒᵖ ⥤ C ⥤ Type (max v₁ u₁)` at fixed `(L₁, L₂)`. -/
@[expose]
def oneCombInnerDiagram (S T A B L₁ L₂ : C) : Cᵒᵖ ⥤ C ⥤ Type (max v₁ u₁) where
  obj r₁ := { obj r₂ := ULift.{u₁} ((S ⟶ (L₂ ⊗ A) ⊗ r₂) × ((L₁ ⊗ B) ⊗ unop r₁ ⟶ T))
              map g := TypeCat.ofHom fun x ↦ ⟨(x.down.1 ≫ ((L₂ ⊗ A) ◁ g), x.down.2)⟩
              map_id _ := by ext x <;> simp, map_comp _ _ := by ext x <;> simp }
  map g := { app _ := TypeCat.ofHom fun x ↦ ⟨(x.down.1, ((L₁ ⊗ B) ◁ g.unop) ≫ x.down.2)⟩
             naturality {_ _} _ := by ext x <;> simp }
  map_id _ := by ext r₂ x <;> simp
  map_comp _ _ := by ext r₂ x <;> simp

/-- Definitional unfolding of `oneCombInnerDiagram C S T A B L₁ L₂`. -/
lemma oneCombInnerDiagram_def (S T A B L₁ L₂ : C) : oneCombInnerDiagram C S T A B L₁ L₂ =
    { obj r₁ :=
        { obj r₂ := ULift.{u₁} ((S ⟶ (L₂ ⊗ A) ⊗ r₂) × ((L₁ ⊗ B) ⊗ unop r₁ ⟶ T))
          map g := TypeCat.ofHom fun x ↦ ⟨(x.down.1 ≫ ((L₂ ⊗ A) ◁ g), x.down.2)⟩
          map_id _ := by ext x <;> simp, map_comp _ _ := by ext x <;> simp }
      map g := { app _ := TypeCat.ofHom fun x ↦ ⟨(x.down.1, ((L₁ ⊗ B) ◁ g.unop) ≫ x.down.2)⟩
                 naturality {_ _} _ := by ext x <;> simp }
      map_id _ := by ext r₂ x <;> simp, map_comp _ _ := by ext r₂ x <;> simp } := rfl

/-- Object evaluation of `oneCombInnerDiagram C S T A B L₁ L₂` at `(r₁, r₂)`. -/
@[simp, grind =] lemma oneCombInnerDiagram_obj_obj (S T A B L₁ L₂ : C) (r₁ : Cᵒᵖ) (r₂ : C) :
    ((oneCombInnerDiagram C S T A B L₁ L₂).obj r₁).obj r₂ =
      ULift.{u₁, v₁} ((S ⟶ (L₂ ⊗ A) ⊗ r₂) × ((L₁ ⊗ B) ⊗ unop r₁ ⟶ T)) := rfl

/-- Covariant morphism action of `oneCombInnerDiagram C S T A B L₁ L₂` in `r₂`. -/
@[simp, grind =] lemma oneCombInnerDiagram_obj_map (S T A B L₁ L₂ : C) (r₁ : Cᵒᵖ) {r₂ r₂'}
    (g : r₂ ⟶ r₂') : ((oneCombInnerDiagram C S T A B L₁ L₂).obj r₁).map g =
      TypeCat.ofHom fun x ↦ ULift.up ((ULift.down x).1 ≫ ((L₂ ⊗ A) ◁ g), (ULift.down x).2) := rfl

/-- Contravariant morphism action of `oneCombInnerDiagram C S T A B L₁ L₂` in `r₁`. -/
@[simp, grind =] lemma oneCombInnerDiagram_map_app (S T A B L₁ L₂ : C) {r₁ r₁'} (g : r₁ ⟶ r₁')
    (r₂ : C) : ((oneCombInnerDiagram C S T A B L₁ L₂).map g).app r₂ = TypeCat.ofHom fun x ↦
      ULift.up ((ULift.down x).1, ((L₁ ⊗ B) ◁ g.unop) ≫ (ULift.down x).2) := rfl

/-- Well-definedness of covariant left-wire transport on the inner coend relation of
`oneCombInnerDiagram`. -/
lemma oneCombInnerDiagram_mapCov_eq {S T A B L₁ L₂ L₂' : C} (f : L₂ ⟶ L₂') (p q)
    (h : Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁ L₂) p q) :
    Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁ L₂'))
        ⟨p.1, ULift.up (p.2.down.1 ≫ ((f ▷ A) ▷ p.1), p.2.down.2)⟩ =
      Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁ L₂'))
        ⟨q.1, ULift.up (q.2.down.1 ≫ ((f ▷ A) ▷ q.1), q.2.down.2)⟩ := by
  cases h with
  | @mk R R' g x =>
    rcases x with ⟨⟨l, r⟩⟩
    have hex : (l ≫ ((f ▷ A) ▷ R)) ≫ ((L₂' ⊗ A) ◁ g) = (l ≫ ((L₂ ⊗ A) ◁ g)) ≫ ((f ▷ A) ▷ R') := by
      rw [Category.assoc, Category.assoc, whisker_exchange]
    exact (Quot.sound (Limits.Types.coendRel.mk (F := oneCombInnerDiagram C S T A B L₁ L₂') g
      (ULift.up (l ≫ ((f ▷ A) ▷ R), r)))).trans (congrArg (fun u ↦ Quot.mk
        (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁ L₂')) ⟨R', ULift.up (u, r)⟩) hex)

/-- Well-definedness of contravariant left-wire transport on the inner coend relation of
`oneCombInnerDiagram`. -/
lemma oneCombInnerDiagram_mapContra_eq {S T A B L₁ L₁' L₂ : C} (f : L₁' ⟶ L₁) (p q)
    (h : Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁ L₂) p q) :
    Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁' L₂))
        ⟨p.1, ULift.up (p.2.down.1, ((f ▷ B) ▷ p.1) ≫ p.2.down.2)⟩ =
      Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁' L₂))
        ⟨q.1, ULift.up (q.2.down.1, ((f ▷ B) ▷ q.1) ≫ q.2.down.2)⟩ := by
  cases h with
  | @mk R R' g x =>
    rcases x with ⟨⟨l, r⟩⟩
    exact (congrArg (fun v ↦ Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L₁' L₂))
        ⟨R, ULift.up (l, v)⟩) (whisker_exchange_assoc (f ▷ B) g r).symm).trans
      (Quot.sound (Limits.Types.coendRel.mk (F := oneCombInnerDiagram C S T A B L₁' L₂) g
        (ULift.up (l, ((f ▷ B) ▷ R') ≫ r))))

/-- Outer `L`-indexed bifunctor `Cᵒᵖ ⥤ C ⥤ Type (max v₁ u₁)` sending `(op L₁, L₂)` to
`Limits.Types.coend (oneCombInnerDiagram C S T A B L₁ L₂)` (`∫^{L ∈ C} ∫^{R ∈ C}`). -/
@[expose]
def oneCombIteratedDiagram (S T A B : C) : Cᵒᵖ ⥤ C ⥤ Type (max v₁ u₁) where
  obj l₁ :=
    { obj L₂ := Limits.Types.coend.{v₁, v₁, u₁} (oneCombInnerDiagram C S T A B (unop l₁) L₂)
      map f := TypeCat.ofHom <| Quot.lift
        (fun p ↦ Quot.mk _ ⟨p.1, ULift.up (p.2.down.1 ≫ ((f ▷ A) ▷ p.1), p.2.down.2)⟩)
        (oneCombInnerDiagram_mapCov_eq C f)
      map_id L₂ := ConcreteCategory.hom_ext _ _ (Quot.ind fun ⟨R, ⟨_, r⟩⟩ ↦ congrArg (fun u ↦
        Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B (unop l₁) L₂))
          ⟨R, ULift.up (u, r)⟩) (by simp))
      map_comp {_ _ L₂''} _ _ := ConcreteCategory.hom_ext _ _ (Quot.ind fun ⟨R, ⟨_, r⟩⟩ ↦ congrArg
        (fun u ↦ Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B (unop l₁) L₂''))
          ⟨R, ULift.up (u, r)⟩) (by simp)) }
  map f :=
    { app _ := TypeCat.ofHom <| Quot.lift
        (fun p ↦ Quot.mk _ ⟨p.1, ULift.up (p.2.down.1, ((f.unop ▷ B) ▷ p.1) ≫ p.2.down.2)⟩)
        (oneCombInnerDiagram_mapContra_eq C f.unop)
      naturality {_ _} _ := ConcreteCategory.hom_ext _ _ (Quot.ind fun ⟨_, ⟨_, _⟩⟩ ↦ rfl) }
  map_id l₁ := NatTrans.ext <| funext fun L₂ ↦ ConcreteCategory.hom_ext _ _ (Quot.ind
    fun ⟨R, ⟨l, _⟩⟩ ↦ congrArg (fun v ↦ Quot.mk (Limits.Types.coendRel
      (oneCombInnerDiagram C S T A B (unop l₁) L₂)) ⟨R, ULift.up (l, v)⟩) (by simp))
  map_comp {_ _ l₁''} _ _ := NatTrans.ext <| funext fun L₂ ↦ ConcreteCategory.hom_ext _ _ (Quot.ind
    fun ⟨R, ⟨l, _⟩⟩ ↦ congrArg (fun v ↦ Quot.mk (Limits.Types.coendRel
      (oneCombInnerDiagram C S T A B (unop l₁'') L₂)) ⟨R, ULift.up (l, v)⟩) (by simp))

/-- Definitional unfolding of `oneCombIteratedDiagram C S T A B`. -/
lemma oneCombIteratedDiagram_def (S T A B : C) : oneCombIteratedDiagram C S T A B =
    { obj l₁ :=
        { obj L₂ := Limits.Types.coend.{v₁, v₁, u₁} (oneCombInnerDiagram C S T A B (unop l₁) L₂)
          map f := TypeCat.ofHom <| Quot.lift
            (fun p ↦ Quot.mk _ ⟨p.1, ULift.up (p.2.down.1 ≫ ((f ▷ A) ▷ p.1), p.2.down.2)⟩)
            (oneCombInnerDiagram_mapCov_eq C f)
          map_id := ((oneCombIteratedDiagram C S T A B).obj l₁).map_id
          map_comp := ((oneCombIteratedDiagram C S T A B).obj l₁).map_comp }
      map f :=
        { app _ := TypeCat.ofHom <| Quot.lift (fun p ↦ Quot.mk _
            ⟨p.1, ULift.up (p.2.down.1, ((f.unop ▷ B) ▷ p.1) ≫ p.2.down.2)⟩)
            (oneCombInnerDiagram_mapContra_eq C f.unop),
          naturality := ((oneCombIteratedDiagram C S T A B).map f).naturality }
      map_id := (oneCombIteratedDiagram C S T A B).map_id
      map_comp := (oneCombIteratedDiagram C S T A B).map_comp } := rfl

/-- Object evaluation of `oneCombIteratedDiagram C S T A B` at `(l₁, L₂)`. -/
@[simp, grind =] lemma oneCombIteratedDiagram_obj_obj (S T A B : C) (l₁ : Cᵒᵖ) (L₂ : C) :
    ((oneCombIteratedDiagram C S T A B).obj l₁).obj L₂ =
      Limits.Types.coend.{v₁, v₁, u₁} (oneCombInnerDiagram C S T A B (unop l₁) L₂) := rfl

/-- Covariant morphism action of `oneCombIteratedDiagram C S T A B` on an inner coend
representative. -/
@[simp, grind =] lemma oneCombIteratedDiagram_obj_map_mk (S T A B : C) (l₁ : Cᵒᵖ) {L₂ L₂'}
    (f : L₂ ⟶ L₂') (R : C) (x : ULift.{u₁} ((S ⟶ (L₂ ⊗ A) ⊗ R) × ((unop l₁ ⊗ B) ⊗ R ⟶ T))) :
    dsimp% (((oneCombIteratedDiagram C S T A B).obj l₁).map f)
      (Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B (unop l₁) L₂)) ⟨R, x⟩) =
      Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B (unop l₁) L₂'))
        ⟨R, ULift.up (x.down.1 ≫ ((f ▷ A) ▷ R), x.down.2)⟩ := rfl

/-- Contravariant morphism action of `oneCombIteratedDiagram C S T A B` on an inner coend
representative. -/
@[simp, grind =] lemma oneCombIteratedDiagram_map_app_mk (S T A B : C) {l₁ l₁'} (f : l₁ ⟶ l₁')
    (L₂ R : C) (x : ULift.{u₁} ((S ⟶ (L₂ ⊗ A) ⊗ R) × ((unop l₁ ⊗ B) ⊗ R ⟶ T))) :
    dsimp% (((oneCombIteratedDiagram C S T A B).map f).app L₂)
      (Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B (unop l₁) L₂)) ⟨R, x⟩) =
      Quot.mk (Limits.Types.coendRel (oneCombInnerDiagram C S T A B (unop l₁') L₂))
        ⟨R, ULift.up (x.down.1, ((f.unop ▷ B) ▷ R) ≫ x.down.2)⟩ := rfl
end Diagrams
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
/-- Explicit equivalence between `OneComb C S T A B` and the `(C × C)`-indexed product coend. -/
@[expose, simps symm_apply] def oneCombEquivProdCoend (S T A B : C) :
    OneComb C S T A B ≃ Limits.Types.coend.{v₁, v₁, u₁} (oneCombProdDiagram C S T A B) where
  toFun := OneComb.liftOfLeftRight (fun L R l r ↦ Quot.mk _ ⟨(L, R), ULift.up (l, r)⟩)
    (fun {_ _} f R l r' ↦ by
      rw [← tensorHom_id (f ▷ A), ← tensorHom_id (f ▷ B)]
      exact (Quot.sound (Limits.Types.coendRel.mk
        (F := oneCombProdDiagram C S T A B) (f ×ₘ 𝟙 R) (ULift.up (l, r')))).symm)
    (fun L {_ _} g l r'' ↦ by
      rw [← id_tensorHom _ g, ← id_whiskerRight L A, ← id_tensorHom _ g, ← id_whiskerRight L B]
      exact (Quot.sound (Limits.Types.coendRel.mk
        (F := oneCombProdDiagram C S T A B) (𝟙 L ×ₘ g) (ULift.up (l, r'')))).symm)
  invFun := Quot.lift (fun p ↦ OneComb.mk p.1.1 p.1.2 p.2.down.1 p.2.down.2) (fun _ _ h ↦ by
    cases h with | mk fg x =>
    exact (TwoSidedOptic.slide_joint (M := C) (N := C) fg.1 fg.2 x.down.1 x.down.2).symm)
  left_inv p := by induction p using OneComb.ind with | _ _ _ _ => rfl
  right_inv q := by rcases q with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl

/-- Evaluation of `oneCombEquivProdCoend` on `OneComb.mk L R l r`. -/
@[simp, grind =] lemma oneCombEquivProdCoend_mk (S T A B L R : C) (l : S ⟶ (L ⊗ A) ⊗ R)
    (r : (L ⊗ B) ⊗ R ⟶ T) : oneCombEquivProdCoend S T A B (OneComb.mk L R l r) = Quot.mk
      (Limits.Types.coendRel (oneCombProdDiagram C S T A B)) ⟨(L, R), ULift.up (l, r)⟩ := rfl

/-- Explicit equivalence between `OneComb C S T A B` and the iterated double coend
`Limits.Types.coend (oneCombIteratedDiagram C S T A B)` (`∫^{L ∈ C} ∫^{R ∈ C}`). -/
@[expose, simps symm_apply] def oneCombEquivIteratedCoend (S T A B : C) :
    OneComb C S T A B ≃ Limits.Types.coend.{v₁, v₁, u₁} (oneCombIteratedDiagram C S T A B) where
  toFun := OneComb.liftOfLeftRight (fun L R l r ↦ Quot.mk _ ⟨L, Quot.mk
      (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L L)) ⟨R, ULift.up (l, r)⟩⟩)
    (fun {L L'} f R l r' ↦ (Quot.sound (Limits.Types.coendRel.mk
      (F := oneCombIteratedDiagram C S T A B) f (Quot.mk (Limits.Types.coendRel
        (oneCombInnerDiagram C S T A B L' L)) ⟨R, ULift.up (l, r')⟩))).symm)
    (fun L {_ _} g l r'' ↦ congrArg
      (fun z ↦ Quot.mk (Limits.Types.coendRel (oneCombIteratedDiagram C S T A B)) ⟨L, z⟩)
      (Quot.sound (Limits.Types.coendRel.mk (F := oneCombInnerDiagram C S T A B L L) g
        (ULift.up (l, r'')))).symm)
  invFun := Quot.lift (fun p ↦ Quot.lift (fun q ↦ OneComb.mk p.1 q.1 q.2.down.1 q.2.down.2)
    (fun _ _ h ↦ by
      cases h with | mk g x => exact (OneComb.slide_right p.1 g x.down.1 x.down.2).symm) p.2)
    (fun _ _ h ↦ by cases h with | mk f qR =>
      rcases qR with ⟨⟨R, x⟩⟩; exact (OneComb.slide_left f R x.down.1 x.down.2).symm)
  left_inv p := by induction p using OneComb.ind with | _ _ _ _ => rfl
  right_inv q := by rcases q with ⟨⟨_, ⟨⟨_, ⟨_, _⟩⟩⟩⟩⟩; rfl

/-- Evaluation of `oneCombEquivIteratedCoend` on `OneComb.mk L R l r`. -/
@[simp, grind =] lemma oneCombEquivIteratedCoend_mk (S T A B L R : C) (l : S ⟶ (L ⊗ A) ⊗ R)
    (r : (L ⊗ B) ⊗ R ⟶ T) : oneCombEquivIteratedCoend S T A B (OneComb.mk L R l r) =
      Quot.mk (Limits.Types.coendRel (oneCombIteratedDiagram C S T A B)) ⟨L, Quot.mk
        (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L L)) ⟨R, ULift.up (l, r)⟩⟩ := rfl

/-- Fubini equivalence between the `(C × C)`-indexed product coend and the iterated double coend. -/
@[expose, simps!] def prodCoendEquivIteratedCoend (S T A B : C) :
    Limits.Types.coend.{v₁, v₁, u₁} (oneCombProdDiagram C S T A B) ≃
      Limits.Types.coend.{v₁, v₁, u₁} (oneCombIteratedDiagram C S T A B) :=
  (oneCombEquivProdCoend S T A B).symm.trans (oneCombEquivIteratedCoend S T A B)

/-- Definitional unfolding of `prodCoendEquivIteratedCoend S T A B`. -/
lemma prodCoendEquivIteratedCoend_def (S T A B : C) : prodCoendEquivIteratedCoend S T A B =
    (oneCombEquivProdCoend S T A B).symm.trans (oneCombEquivIteratedCoend S T A B) := rfl

/-- Evaluation of `prodCoendEquivIteratedCoend` on a product-coend representative. -/
@[grind =] lemma prodCoendEquivIteratedCoend_mk (S T A B L R : C) (l : S ⟶ (L ⊗ A) ⊗ R)
    (r : (L ⊗ B) ⊗ R ⟶ T) : prodCoendEquivIteratedCoend S T A B
      (Quot.mk (Limits.Types.coendRel (oneCombProdDiagram C S T A B)) ⟨(L, R), ULift.up (l, r)⟩) =
      Quot.mk (Limits.Types.coendRel (oneCombIteratedDiagram C S T A B)) ⟨L, Quot.mk
        (Limits.Types.coendRel (oneCombInnerDiagram C S T A B L L)) ⟨R, ULift.up (l, r)⟩⟩ := rfl
end OneCombCoendPresentations
end TwoSidedContexts
end PaperLib.CategoryTheory
