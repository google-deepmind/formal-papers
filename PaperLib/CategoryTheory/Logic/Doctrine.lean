module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Order.Category.PartOrd
public import PaperLib.Order.Semilattice.Implicative
public import PaperLib.CategoryTheory.Logic.Hyperdoctrine

/-!
# Lawvere Doctrines, Structural Mixins, and the 2-Category of Doctrines

This module develops general Lawvere doctrines (`CategoryTheory.Doctrine`), defined as
contravariant functors `P : Cᵒᵖ ⥤ PartOrd` from a category `C` with finite products into the
category of partially ordered sets and monotone functions. We build the strict 2-category of
doctrines (`Doctrine.Hom` for 1-morphisms preserving finite products and `Doctrine.TwoCell` for
2-cells), together with unbundled `Prop`-valued structural mixins for primary, bottomed, bounded,
join-semilattice, implicational, Heyting, Boolean, elementary, existential, and universal
doctrines and their morphism preservation predicates.

Because meets, joins, bounds, relative pseudocomplements, fibered equalities, and adjoint
quantifiers are uniquely determined by the fiber partial orders, stating every structural
enrichment as a `Prop`-valued mixin avoids competing operational typeclass diamonds while
exposing canonical operations, complete `@[simp]` APIs, and bridges to `SemilatticeInf`,
`BoundedOrder`, `Order.IsImplicativeSemilattice`, and `BooleanAlgebra`.

## Main declarations

- `CategoryTheory.Doctrine`, `CategoryTheory.Doctrine.fiber`, `CategoryTheory.Doctrine.reindex`:
  doctrines over categories with finite products and fiberwise reindexing.
- `CategoryTheory.Doctrine.Hom`, `CategoryTheory.Doctrine.TwoCell`,
  `CategoryTheory.Doctrine.instCategory`, `CategoryTheory.Doctrine.Hom.instCategory`:
  cross-universe doctrine morphisms, 2-cells, and the 2-category structure.
- `CategoryTheory.Doctrine.IsPrimary`, `CategoryTheory.Doctrine.HasBot`,
  `CategoryTheory.Doctrine.IsBounded`, `CategoryTheory.Doctrine.HasFiniteJoins`,
  `CategoryTheory.Doctrine.IsImplicative`, `CategoryTheory.Doctrine.IsHeyting`,
  `CategoryTheory.Doctrine.IsBoolean`, `CategoryTheory.Doctrine.IsElementary`,
  `CategoryTheory.Doctrine.IsExistential`, `CategoryTheory.Doctrine.IsUniversal`:
  unbundled structural mixins on doctrines, with canonical operations (`top`, `inf`, `bot`, `sup`,
  `imp`, `neg`, `eq`, `existsQuant`, `forallQuant`) and fiber order-algebra bridges.
- `CategoryTheory.Doctrine.IsElementary.reindex_diag_fst_inf_eq_le`,
  `CategoryTheory.Doctrine.IsElementary.eq_prod_eq`,
  `CategoryTheory.Doctrine.IsElementary.eq_le_reindex_swap`,
  `CategoryTheory.Doctrine.IsElementary.reindex_eq_trans`,
  `CategoryTheory.Doctrine.IsElementary.eq_le_reindex_map_prod`,
  `CategoryTheory.Doctrine.IsElementary.eq_unique`:
  fibered equality calculus (substitution, product decomposition, symmetry, transitivity,
  congruence, and uniqueness).
- `CategoryTheory.Doctrine.Hom.IsPrimary`, `CategoryTheory.Doctrine.Hom.HasBot`,
  `CategoryTheory.Doctrine.Hom.IsBounded`, `CategoryTheory.Doctrine.Hom.HasFiniteJoins`,
  `CategoryTheory.Doctrine.Hom.IsImplicative`, `CategoryTheory.Doctrine.Hom.IsHeyting`,
  `CategoryTheory.Doctrine.Hom.IsBoolean`, `CategoryTheory.Doctrine.Hom.IsElementary`,
  `CategoryTheory.Doctrine.Hom.IsExistential`, `CategoryTheory.Doctrine.Hom.IsUniversal`:
  structure-preserving doctrine morphisms closed under identity and composition.
- `CategoryTheory.Hyperdoctrine.toDoctrine`: forgetful bridge from Lawvere hyperdoctrines.

## References

* Francesca Guffanti, *Rich doctrines and Henkin's Theorem*, arXiv:2310.08374 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits Opposite

universe u v w u' v' w' u'' v'' w''

/-! ### Doctrines, doctrine morphisms, and 2-cells -/

/-- A *doctrine* consists of a base category `C` with finite products together with a contravariant
functor `P : Cᵒᵖ ⥤ PartOrd` into partially ordered sets and monotone functions. -/
structure Doctrine : Type (max (u + 1) (v + 1) (w + 1)) where
  /-- The base category of the doctrine. -/
  C : Type u
  /-- Category structure on the base category. -/
  [cat : Category.{v} C]
  /-- Finite products on the base category. -/
  [finProd : HasFiniteProducts C]
  /-- Contravariant indexed poset functor. -/
  P : Cᵒᵖ ⥤ PartOrd.{w}

attribute [instance] Doctrine.cat Doctrine.finProd

namespace Doctrine

/-- The fiber poset `P(X)` over an object `X` of the base category `D.C`. -/
abbrev fiber (D : Doctrine.{u, v, w}) (X : D.C) : PartOrd.{w} :=
  D.P.obj (op X)

/-- The monotone reindexing map `P(f) : P(Y) →o P(X)` along a base morphism `f : X ⟶ Y`. -/
def reindex (D : Doctrine.{u, v, w}) {X Y : D.C} (f : X ⟶ Y) :
    D.fiber Y →o D.fiber X :=
  (D.P.map f.op).hom

/-- Definitional unfolding of `Doctrine.reindex`. -/
theorem reindex_def (D : Doctrine.{u, v, w}) {X Y : D.C} (f : X ⟶ Y) :
    D.reindex f = (D.P.map f.op).hom := rfl

/-- Reindexing along an identity morphism is the identity. -/
@[simp, grind =] theorem reindex_id (D : Doctrine.{u, v, w}) (X : D.C) (α : D.fiber X) :
    D.reindex (𝟙 X) α = α := by
  change ((D.P.map (𝟙 (op X))).hom) α = α
  rw [D.P.map_id]
  rfl

/-- Contravariant functoriality of reindexing: `P(f ≫ g) α = P(f) (P(g) α)`. -/
@[simp, grind =] theorem reindex_comp (D : Doctrine.{u, v, w}) {X Y Z : D.C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (α : D.fiber Z) :
    D.reindex (f ≫ g) α = D.reindex f (D.reindex g α) := by
  change ((D.P.map (g.op ≫ f.op)).hom) α = _
  rw [D.P.map_comp]
  rfl

/-- Reindexing along any morphism is monotone. -/
theorem reindex_mono (D : Doctrine.{u, v, w}) {X Y : D.C} (f : X ⟶ Y) :
    Monotone (D.reindex f) :=
  (D.reindex f).monotone

/-- Reindexing along an isomorphism cancels its inverse. -/
@[simp] theorem reindex_inv_hom (D : Doctrine.{u, v, w}) {X Y : D.C} (e : X ≅ Y)
    (α : D.fiber X) :
    D.reindex e.hom (D.reindex e.inv α) = α := by
  rw [← D.reindex_comp, e.hom_inv_id, D.reindex_id]

/-- Reindexing along an inverse isomorphism cancels the forward morphism. -/
@[simp] theorem reindex_hom_inv (D : Doctrine.{u, v, w}) {X Y : D.C} (e : X ≅ Y)
    (α : D.fiber Y) :
    D.reindex e.inv (D.reindex e.hom α) = α := by
  rw [← D.reindex_comp, e.inv_hom_id, D.reindex_id]

/-- A *doctrine morphism* (1-arrow) from `P` to `R` consists of a finite-product-preserving
functor `base : P.C ⥤ R.C` and a family of monotone fiber maps `app X : P(X) →o R(F X)` natural
with respect to reindexing. Works uniformly across universes. -/
@[ext]
structure Hom (P : Doctrine.{u, v, w}) (R : Doctrine.{u', v', w'}) :
    Type (max u v u' v' w w') where
  /-- Underlying functor between base categories. -/
  base : P.C ⥤ R.C
  /-- Proof that `base` preserves finite products. -/
  [preservesFiniteProducts : PreservesFiniteProducts base]
  /-- Fiberwise monotone maps `f_X : P(X) →o R(F X)`. -/
  app : ∀ X : P.C, P.fiber X →o R.fiber (base.obj X)
  /-- Naturality of `app` with respect to reindexing. -/
  naturality : ∀ {X Y : P.C} (f : X ⟶ Y) (α : P.fiber Y),
    app X (P.reindex f α) = R.reindex (base.map f) (app Y α)

attribute [instance] Hom.preservesFiniteProducts

namespace Hom

/-- Naturality of a doctrine morphism with respect to reindexing. -/
@[simp, grind =] theorem app_reindex {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    (φ : Hom P R) {X Y : P.C} (f : X ⟶ Y) (α : P.fiber Y) :
    φ.app X (P.reindex f α) = R.reindex (φ.base.map f) (φ.app Y α) :=
  φ.naturality f α

/-- Each component `φ.app X` is monotone. -/
theorem app_mono {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    (φ : Hom P R) (X : P.C) : Monotone (φ.app X) :=
  (φ.app X).monotone

/-- Same-universe doctrine morphisms yield a natural transformation `P.P ⟶ φ.base.op ⋙ R.P`. -/
def toNatTrans {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w}} (φ : Hom P R) :
    P.P ⟶ φ.base.op ⋙ R.P where
  app X := PartOrd.ofHom (φ.app (unop X))
  naturality _ _ f := by
    ext α
    exact φ.naturality f.unop α

/-- Construct a same-universe doctrine morphism from a functor and natural transformation. -/
def ofNatTrans {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w}}
    (F : P.C ⥤ R.C) [PreservesFiniteProducts F] (η : P.P ⟶ F.op ⋙ R.P) : Hom P R where
  base := F
  app X := (η.app (op X)).hom
  naturality f α := congrArg (fun m ↦ m.hom α) (η.naturality f.op)

/-- Identity doctrine morphism on `P`. -/
def id (P : Doctrine.{u, v, w}) : Hom P P where
  base := 𝟭 P.C
  preservesFiniteProducts := inferInstance
  app _ := OrderHom.id
  naturality _ _ := rfl

/-- Composition of cross-universe doctrine morphisms `φ : Hom P Q` and `ψ : Hom Q R`. -/
def comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}} {R : Doctrine.{u'', v'', w''}}
    (φ : Hom P Q) (ψ : Hom Q R) : Hom P R where
  base := φ.base ⋙ ψ.base
  preservesFiniteProducts := inferInstance
  app X := (ψ.app (φ.base.obj X)).comp (φ.app X)
  naturality f α := by
    change ψ.app _ (φ.app _ (P.reindex f α)) = _
    rw [φ.naturality, ψ.naturality]
    rfl

theorem id_base (P : Doctrine.{u, v, w}) : (Hom.id P).base = 𝟭 P.C := rfl

@[simp] theorem id_app (P : Doctrine.{u, v, w}) (X : P.C) (α : P.fiber X) :
    (Hom.id P).app X α = α := rfl

theorem comp_base {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} (φ : Hom P Q) (ψ : Hom Q R) :
    (φ.comp ψ).base = φ.base ⋙ ψ.base := rfl

@[simp] theorem comp_app {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} (φ : Hom P Q) (ψ : Hom Q R) (X : P.C) (α : P.fiber X) :
    (φ.comp ψ).app X α = ψ.app (φ.base.obj X) (φ.app X α) := rfl

@[simp] theorem id_comp {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}} (φ : Hom P R) :
    (Hom.id P).comp φ = φ := by
  cases φ; rfl

@[simp] theorem comp_id {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}} (φ : Hom P R) :
    φ.comp (Hom.id R) = φ := by
  cases φ; rfl

@[simp] theorem comp_assoc {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} {S : Doctrine}
    (φ : Hom P Q) (ψ : Hom Q R) (χ : Hom R S) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := rfl

end Hom

/-- Category structure on same-universe doctrines `Doctrine.{u, v, w}`. -/
instance instCategory : Category.{max u v w} (Doctrine.{u, v, w}) where
  Hom P R := Hom P R
  id P := Hom.id P
  comp φ ψ := Hom.comp φ ψ
  id_comp φ := Hom.id_comp φ
  comp_id φ := Hom.comp_id φ
  assoc φ ψ χ := Hom.comp_assoc φ ψ χ

@[simp] theorem id_eq_hom_id (P : Doctrine.{u, v, w}) :
    (𝟙 P : Hom P P) = Hom.id P := rfl

@[simp] theorem comp_eq_hom_comp {P Q R : Doctrine.{u, v, w}} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    φ ≫ ψ = Hom.comp φ ψ := rfl

/-- A *2-cell* between doctrine morphisms `φ, ψ : Hom P R` is a natural transformation
`θ : φ.base ⟶ ψ.base` satisfying `φ_X(α) ≤ R(θ_X)(ψ_X(α))` for all `X` and `α ∈ P(X)`. -/
@[ext]
structure TwoCell {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    (φ ψ : Hom P R) : Type (max u v') where
  /-- Underlying natural transformation between base functors. -/
  natTrans : φ.base ⟶ ψ.base
  /-- Fiberwise inequality `φ_X(α) ≤ R(θ_X)(ψ_X(α))`. -/
  le_reindex : ∀ (X : P.C) (α : P.fiber X),
    φ.app X α ≤ R.reindex (natTrans.app X) (ψ.app X α)

namespace TwoCell

/-- Identity 2-cell on a doctrine morphism `φ`. -/
def id {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}} (φ : Hom P R) :
    TwoCell φ φ where
  natTrans := 𝟙 φ.base
  le_reindex X α := by simp

/-- Vertical composition of 2-cells `θ : φ ⇒ ψ` and `η : ψ ⇒ χ`. -/
def vcomp {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}} {φ ψ χ : Hom P R}
    (θ : TwoCell φ ψ) (η : TwoCell ψ χ) : TwoCell φ χ where
  natTrans := θ.natTrans ≫ η.natTrans
  le_reindex X α := by
    calc φ.app X α ≤ R.reindex (θ.natTrans.app X) (ψ.app X α) := θ.le_reindex X α
      _ ≤ R.reindex (θ.natTrans.app X) (R.reindex (η.natTrans.app X) (χ.app X α)) :=
        R.reindex_mono _ (η.le_reindex X α)
      _ = R.reindex (θ.natTrans.app X ≫ η.natTrans.app X) (χ.app X α) :=
        (R.reindex_comp _ _ _).symm

/-- Left whiskering of a 2-cell `θ : ψ₁ ⇒ ψ₂` along a precomposed 1-arrow `φ : P → Q`. -/
def whiskerLeft {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} (φ : Hom P Q) {ψ₁ ψ₂ : Hom Q R}
    (θ : TwoCell ψ₁ ψ₂) : TwoCell (φ.comp ψ₁) (φ.comp ψ₂) where
  natTrans := Functor.whiskerLeft φ.base θ.natTrans
  le_reindex X α := θ.le_reindex (φ.base.obj X) (φ.app X α)

/-- Right whiskering of a 2-cell `θ : φ₁ ⇒ φ₂` along a postcomposed 1-arrow `ψ : Q → R`. -/
def whiskerRight {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} {φ₁ φ₂ : Hom P Q} (θ : TwoCell φ₁ φ₂)
    (ψ : Hom Q R) : TwoCell (φ₁.comp ψ) (φ₂.comp ψ) where
  natTrans := Functor.whiskerRight θ.natTrans ψ.base
  le_reindex X α := by
    change ψ.app (φ₁.base.obj X) (φ₁.app X α) ≤
      R.reindex (ψ.base.map (θ.natTrans.app X)) (ψ.app (φ₂.base.obj X) (φ₂.app X α))
    rw [← ψ.app_reindex]
    exact ψ.app_mono _ (θ.le_reindex X α)

end TwoCell

/-- Hom-category structure on `Doctrine.Hom P R` with 2-cells as morphisms. -/
instance Hom.instCategory {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}} :
    Category.{max u v'} (Hom P R) where
  Hom φ ψ := TwoCell φ ψ
  id φ := TwoCell.id φ
  comp θ η := TwoCell.vcomp θ η
  id_comp θ := TwoCell.ext (Category.id_comp θ.natTrans)
  comp_id θ := TwoCell.ext (Category.comp_id θ.natTrans)
  assoc θ η ζ := TwoCell.ext (Category.assoc θ.natTrans η.natTrans ζ.natTrans)

@[simp] theorem TwoCell.id_natTrans {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    (φ : Hom P R) : (𝟙 φ : TwoCell φ φ).natTrans = 𝟙 φ.base := rfl

@[simp] theorem TwoCell.comp_natTrans {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    {φ ψ χ : Hom P R} (θ : φ ⟶ ψ) (η : ψ ⟶ χ) :
    (θ ≫ η).natTrans = θ.natTrans ≫ η.natTrans := rfl

/-! ### Structural mixins on doctrines -/

/-- A doctrine `P` is *primary* if every fiber has a top element and binary meets, preserved by
every reindexing map `P.reindex f`. -/
class IsPrimary (P : Doctrine.{u, v, w}) : Prop where
  /-- Every fiber possesses a top element. -/
  exists_top : ∀ X : P.C, ∃ t : P.fiber X, ∀ a : P.fiber X, a ≤ t
  /-- Every fiber possesses binary meets. -/
  exists_inf : ∀ (X : P.C) (a b : P.fiber X),
    ∃ m : P.fiber X, ∀ x : P.fiber X, x ≤ m ↔ x ≤ a ∧ x ≤ b
  /-- Reindexing preserves top elements. -/
  reindex_top : ∀ {X Y : P.C} (f : X ⟶ Y) (tY : P.fiber Y),
    (∀ a : P.fiber Y, a ≤ tY) → ∀ a : P.fiber X, a ≤ P.reindex f tY
  /-- Reindexing preserves binary meets. -/
  reindex_inf : ∀ {X Y : P.C} (f : X ⟶ Y) (a b m : P.fiber Y),
    (∀ x : P.fiber Y, x ≤ m ↔ x ≤ a ∧ x ≤ b) →
      ∀ x : P.fiber X, x ≤ P.reindex f m ↔ x ≤ P.reindex f a ∧ x ≤ P.reindex f b

/-- A doctrine `P` *has bottom elements* if every fiber has a least element preserved by
reindexing. -/
class HasBot (P : Doctrine.{u, v, w}) : Prop where
  /-- Every fiber possesses a bottom element. -/
  exists_bot : ∀ X : P.C, ∃ b : P.fiber X, ∀ a : P.fiber X, b ≤ a
  /-- Reindexing preserves bottom elements. -/
  reindex_bot : ∀ {X Y : P.C} (f : X ⟶ Y) (bY : P.fiber Y),
    (∀ a : P.fiber Y, bY ≤ a) → ∀ a : P.fiber X, P.reindex f bY ≤ a

/-- A doctrine `P` is *bounded* if every fiber has top and bottom elements preserved by
reindexing. -/
class IsBounded (P : Doctrine.{u, v, w}) : Prop extends HasBot P where
  /-- Every fiber possesses a top element. -/
  exists_top : ∀ X : P.C, ∃ t : P.fiber X, ∀ a : P.fiber X, a ≤ t
  /-- Reindexing preserves top elements. -/
  reindex_top : ∀ {X Y : P.C} (f : X ⟶ Y) (tY : P.fiber Y),
    (∀ a : P.fiber Y, a ≤ tY) → ∀ a : P.fiber X, a ≤ P.reindex f tY

/-- Every primary doctrine with bottom elements is bounded. -/
instance (priority := 100) isBounded_of_isPrimary_hasBot (P : Doctrine.{u, v, w})
    [P.IsPrimary] [P.HasBot] : P.IsBounded where
  exists_bot := HasBot.exists_bot
  reindex_bot := HasBot.reindex_bot
  exists_top := IsPrimary.exists_top
  reindex_top := IsPrimary.reindex_top

/-- A doctrine `P` *has finite joins* if every fiber has a bottom element and binary joins,
preserved by reindexing. -/
class HasFiniteJoins (P : Doctrine.{u, v, w}) : Prop extends HasBot P where
  /-- Every fiber possesses binary joins. -/
  exists_sup : ∀ (X : P.C) (a b : P.fiber X),
    ∃ j : P.fiber X, ∀ x : P.fiber X, j ≤ x ↔ a ≤ x ∧ b ≤ x
  /-- Reindexing preserves binary joins. -/
  reindex_sup : ∀ {X Y : P.C} (f : X ⟶ Y) (a b j : P.fiber Y),
    (∀ x : P.fiber Y, j ≤ x ↔ a ≤ x ∧ b ≤ x) →
      ∀ x : P.fiber X, P.reindex f j ≤ x ↔ P.reindex f a ≤ x ∧ P.reindex f b ≤ x

section PrimaryAPI

variable (P : Doctrine.{u, v, w}) [P.IsPrimary]

/-- Canonical top element in the fiber `P(X)` of a primary doctrine. -/
noncomputable def top (X : P.C) : P.fiber X :=
  (IsPrimary.exists_top (P := P) X).choose

/-- Canonical binary meet in the fiber `P(X)` of a primary doctrine. -/
noncomputable def inf (X : P.C) (a b : P.fiber X) : P.fiber X :=
  (IsPrimary.exists_inf (P := P) X a b).choose

@[simp] theorem le_top {X : P.C} (a : P.fiber X) : a ≤ P.top X :=
  (IsPrimary.exists_top (P := P) X).choose_spec a

@[simp] theorem top_le_iff {X : P.C} {a : P.fiber X} : P.top X ≤ a ↔ a = P.top X :=
  ⟨fun h ↦ le_antisymm (P.le_top a) h, fun h ↦ h ▸ le_rfl⟩

theorem eq_top_of_forall_le {X : P.C} {t : P.fiber X} (ht : ∀ a, a ≤ t) : t = P.top X :=
  le_antisymm (P.le_top t) (ht (P.top X))

@[simp, grind =] theorem reindex_top {X Y : P.C} (f : X ⟶ Y) :
    P.reindex f (P.top Y) = P.top X :=
  P.eq_top_of_forall_le (IsPrimary.reindex_top f (P.top Y) (fun _ ↦ P.le_top _))

@[simp, grind =] theorem le_inf_iff {X : P.C} {x a b : P.fiber X} :
    x ≤ P.inf X a b ↔ x ≤ a ∧ x ≤ b :=
  (IsPrimary.exists_inf (P := P) X a b).choose_spec x

theorem inf_le_left {X : P.C} (a b : P.fiber X) : P.inf X a b ≤ a :=
  (P.le_inf_iff.mp le_rfl).1

theorem inf_le_right {X : P.C} (a b : P.fiber X) : P.inf X a b ≤ b :=
  (P.le_inf_iff.mp le_rfl).2

theorem le_inf {X : P.C} {x a b : P.fiber X} (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ P.inf X a b :=
  P.le_inf_iff.mpr ⟨ha, hb⟩

theorem eq_inf_of_iff {X : P.C} {a b m : P.fiber X}
    (hm : ∀ x, x ≤ m ↔ x ≤ a ∧ x ≤ b) : m = P.inf X a b :=
  le_antisymm (P.le_inf_iff.mpr ((hm m).mp le_rfl))
    ((hm (P.inf X a b)).mpr (P.le_inf_iff.mp le_rfl))

@[simp, grind =] theorem reindex_inf {X Y : P.C} (f : X ⟶ Y) (a b : P.fiber Y) :
    P.reindex f (P.inf Y a b) = P.inf X (P.reindex f a) (P.reindex f b) :=
  P.eq_inf_of_iff (IsPrimary.reindex_inf f a b (P.inf Y a b) (fun _ ↦ P.le_inf_iff))

theorem inf_comm {X : P.C} (a b : P.fiber X) : P.inf X a b = P.inf X b a :=
  le_antisymm (P.le_inf (P.inf_le_right _ _) (P.inf_le_left _ _))
    (P.le_inf (P.inf_le_right _ _) (P.inf_le_left _ _))

theorem inf_assoc {X : P.C} (a b c : P.fiber X) :
    P.inf X (P.inf X a b) c = P.inf X a (P.inf X b c) :=
  le_antisymm
    (P.le_inf ((P.inf_le_left _ _).trans (P.inf_le_left _ _))
      (P.le_inf ((P.inf_le_left _ _).trans (P.inf_le_right _ _)) (P.inf_le_right _ _)))
    (P.le_inf (P.le_inf (P.inf_le_left _ _) ((P.inf_le_right _ _).trans (P.inf_le_left _ _)))
      ((P.inf_le_right _ _).trans (P.inf_le_right _ _)))

@[simp] theorem inf_idem {X : P.C} (a : P.fiber X) : P.inf X a a = a :=
  le_antisymm (P.inf_le_left _ _) (P.le_inf le_rfl le_rfl)

@[simp] theorem inf_top {X : P.C} (a : P.fiber X) : P.inf X a (P.top X) = a :=
  le_antisymm (P.inf_le_left _ _) (P.le_inf le_rfl (P.le_top a))

@[simp] theorem top_inf {X : P.C} (a : P.fiber X) : P.inf X (P.top X) a = a := by
  rw [P.inf_comm, P.inf_top]

theorem inf_le_inf {X : P.C} {a₁ a₂ b₁ b₂ : P.fiber X} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    P.inf X a₁ b₁ ≤ P.inf X a₂ b₂ :=
  P.le_inf ((P.inf_le_left _ _).trans ha) ((P.inf_le_right _ _).trans hb)

/-- Canonical `SemilatticeInf` structure on the fiber `P(X)` extending its `PartOrd` order. -/
@[instance_reducible]
noncomputable def fiberSemilatticeInf (X : P.C) : SemilatticeInf (P.fiber X) :=
  { (P.fiber X).str with
    inf := P.inf X
    inf_le_left := P.inf_le_left
    inf_le_right := P.inf_le_right
    le_inf := fun _ _ _ ha hb ↦ P.le_inf ha hb }

/-- Canonical `OrderTop` structure on the fiber `P(X)` of a primary doctrine. -/
@[instance_reducible]
noncomputable def fiberOrderTop (X : P.C) : OrderTop (P.fiber X) where
  top := P.top X
  le_top := P.le_top

end PrimaryAPI

section BotAndBoundedAPI

variable (P : Doctrine.{u, v, w})

/-- Canonical top element in the fiber `P(X)` of a bounded doctrine. -/
noncomputable def boundedTop [P.IsBounded] (X : P.C) : P.fiber X :=
  (IsBounded.exists_top (P := P) X).choose

theorem le_boundedTop [P.IsBounded] {X : P.C} (a : P.fiber X) : a ≤ P.boundedTop X :=
  (IsBounded.exists_top (P := P) X).choose_spec a

theorem boundedTop_eq_top [P.IsPrimary] [P.IsBounded] (X : P.C) :
    P.boundedTop X = P.top X :=
  P.eq_top_of_forall_le fun a ↦ P.le_boundedTop a

@[simp, grind =] theorem reindex_boundedTop [P.IsBounded] {X Y : P.C} (f : X ⟶ Y) :
    P.reindex f (P.boundedTop Y) = P.boundedTop X :=
  le_antisymm (P.le_boundedTop _)
    (IsBounded.reindex_top f (P.boundedTop Y) (fun _ ↦ P.le_boundedTop _) (P.boundedTop X))

/-- Canonical bottom element in the fiber `P(X)` of a doctrine with bottom elements. -/
noncomputable def bot [P.HasBot] (X : P.C) : P.fiber X :=
  (HasBot.exists_bot (P := P) X).choose

@[simp] theorem bot_le [P.HasBot] {X : P.C} (a : P.fiber X) : P.bot X ≤ a :=
  (HasBot.exists_bot (P := P) X).choose_spec a

@[simp] theorem le_bot_iff [P.HasBot] {X : P.C} {a : P.fiber X} : a ≤ P.bot X ↔ a = P.bot X :=
  ⟨fun h ↦ le_antisymm h (P.bot_le a), fun h ↦ h ▸ le_rfl⟩

theorem eq_bot_of_forall_le [P.HasBot] {X : P.C} {b : P.fiber X} (hb : ∀ a, b ≤ a) :
    b = P.bot X :=
  le_antisymm (hb (P.bot X)) (P.bot_le b)

@[simp, grind =] theorem reindex_bot [P.HasBot] {X Y : P.C} (f : X ⟶ Y) :
    P.reindex f (P.bot Y) = P.bot X :=
  P.eq_bot_of_forall_le (HasBot.reindex_bot f (P.bot Y) (fun _ ↦ P.bot_le _))

/-- Canonical `OrderBot` structure on the fiber `P(X)`. -/
@[instance_reducible]
noncomputable def fiberOrderBot [P.HasBot] (X : P.C) : OrderBot (P.fiber X) where
  bot := P.bot X
  bot_le := P.bot_le

/-- Canonical `BoundedOrder` structure on the fiber `P(X)` of a primary doctrine with bottom. -/
@[instance_reducible]
noncomputable def fiberBoundedOrder [P.IsPrimary] [P.HasBot] (X : P.C) :
    BoundedOrder (P.fiber X) where
  top := P.top X
  le_top := P.le_top
  bot := P.bot X
  bot_le := P.bot_le

/-- Canonical binary join in the fiber `P(X)` of a doctrine with finite joins. -/
noncomputable def sup [P.HasFiniteJoins] (X : P.C) (a b : P.fiber X) : P.fiber X :=
  (HasFiniteJoins.exists_sup (P := P) X a b).choose

@[simp, grind =] theorem sup_le_iff [P.HasFiniteJoins] {X : P.C} {a b x : P.fiber X} :
    P.sup X a b ≤ x ↔ a ≤ x ∧ b ≤ x :=
  (HasFiniteJoins.exists_sup (P := P) X a b).choose_spec x

theorem le_sup_left [P.HasFiniteJoins] {X : P.C} (a b : P.fiber X) : a ≤ P.sup X a b :=
  (P.sup_le_iff.mp le_rfl).1

theorem le_sup_right [P.HasFiniteJoins] {X : P.C} (a b : P.fiber X) : b ≤ P.sup X a b :=
  (P.sup_le_iff.mp le_rfl).2

theorem sup_le [P.HasFiniteJoins] {X : P.C} {a b x : P.fiber X} (ha : a ≤ x) (hb : b ≤ x) :
    P.sup X a b ≤ x :=
  P.sup_le_iff.mpr ⟨ha, hb⟩

theorem eq_sup_of_iff [P.HasFiniteJoins] {X : P.C} {a b j : P.fiber X}
    (hj : ∀ x, j ≤ x ↔ a ≤ x ∧ b ≤ x) : j = P.sup X a b :=
  le_antisymm ((hj (P.sup X a b)).mpr (P.sup_le_iff.mp le_rfl))
    (P.sup_le_iff.mpr ((hj j).mp le_rfl))

@[simp, grind =] theorem reindex_sup [P.HasFiniteJoins] {X Y : P.C} (f : X ⟶ Y)
    (a b : P.fiber Y) :
    P.reindex f (P.sup Y a b) = P.sup X (P.reindex f a) (P.reindex f b) :=
  P.eq_sup_of_iff (HasFiniteJoins.reindex_sup f a b (P.sup Y a b) (fun _ ↦ P.sup_le_iff))

end BotAndBoundedAPI

/-- A primary doctrine `P` is *implicational* if every fiber is an implicative meet-semilattice
and reindexing preserves relative pseudocomplements. -/
class IsImplicative (P : Doctrine.{u, v, w}) : Prop extends IsPrimary P where
  /-- Every fiber admits relative pseudocomplements. -/
  exists_imp : ∀ (X : P.C) (a b : P.fiber X),
    ∃ c : P.fiber X, ∀ x : P.fiber X, x ≤ c ↔ P.inf X x a ≤ b
  /-- Reindexing preserves relative pseudocomplements. -/
  reindex_imp : ∀ {X Y : P.C} (f : X ⟶ Y) (a b c : P.fiber Y),
    (∀ x : P.fiber Y, x ≤ c ↔ P.inf Y x a ≤ b) →
      ∀ x : P.fiber X, x ≤ P.reindex f c ↔ P.inf X x (P.reindex f a) ≤ P.reindex f b

section ImplicativeAPI

variable (P : Doctrine.{u, v, w}) [P.IsImplicative]

/-- Canonical implication `a → b` in the fiber `P(X)` of an implicational doctrine. -/
noncomputable def imp (X : P.C) (a b : P.fiber X) : P.fiber X :=
  (IsImplicative.exists_imp (P := P) X a b).choose

@[simp, grind =] theorem le_imp_iff {X : P.C} {x a b : P.fiber X} :
    x ≤ P.imp X a b ↔ P.inf X x a ≤ b :=
  (IsImplicative.exists_imp (P := P) X a b).choose_spec x

theorem inf_imp_le {X : P.C} (a b : P.fiber X) : P.inf X (P.imp X a b) a ≤ b :=
  P.le_imp_iff.mp le_rfl

theorem imp_inf_le {X : P.C} (a b : P.fiber X) : P.inf X a (P.imp X a b) ≤ b := by
  rw [P.inf_comm]; exact P.inf_imp_le a b

theorem le_imp_self_right {X : P.C} (a b : P.fiber X) : b ≤ P.imp X a b :=
  P.le_imp_iff.mpr (P.inf_le_left b a)

theorem imp_mono_right {X : P.C} {a b₁ b₂ : P.fiber X} (h : b₁ ≤ b₂) :
    P.imp X a b₁ ≤ P.imp X a b₂ :=
  P.le_imp_iff.mpr ((P.inf_imp_le a b₁).trans h)

theorem imp_anti_left {X : P.C} {a₁ a₂ b : P.fiber X} (h : a₁ ≤ a₂) :
    P.imp X a₂ b ≤ P.imp X a₁ b :=
  P.le_imp_iff.mpr ((P.inf_le_inf le_rfl h).trans (P.inf_imp_le a₂ b))

theorem eq_imp_of_iff {X : P.C} {a b c : P.fiber X}
    (hc : ∀ x, x ≤ c ↔ P.inf X x a ≤ b) : c = P.imp X a b :=
  le_antisymm (P.le_imp_iff.mpr ((hc c).mp le_rfl))
    ((hc (P.imp X a b)).mpr (P.le_imp_iff.mp le_rfl))

@[simp, grind =] theorem reindex_imp {X Y : P.C} (f : X ⟶ Y) (a b : P.fiber Y) :
    P.reindex f (P.imp Y a b) = P.imp X (P.reindex f a) (P.reindex f b) :=
  P.eq_imp_of_iff (IsImplicative.reindex_imp f a b (P.imp Y a b) (fun _ ↦ P.le_imp_iff))

theorem top_le_imp_iff {X : P.C} {a b : P.fiber X} :
    P.top X ≤ P.imp X a b ↔ a ≤ b := by
  rw [P.le_imp_iff, P.top_inf]

@[simp] theorem imp_eq_top_iff {X : P.C} {a b : P.fiber X} :
    P.imp X a b = P.top X ↔ a ≤ b := by
  rw [← P.top_le_iff, P.top_le_imp_iff]

/-- Every fiber of an implicational doctrine carries `Order.IsImplicativeSemilattice`. -/
theorem fiberIsImplicativeSemilattice (X : P.C) :
    @Order.IsImplicativeSemilattice (P.fiber X) (P.fiberSemilatticeInf X) :=
  @Order.IsImplicativeSemilattice.mk (P.fiber X) (P.fiberSemilatticeInf X)
    (fun a b ↦ ⟨P.imp X a b, fun _ ↦ P.le_imp_iff⟩)

/-- Pseudocomplement `¬a := a → ⊥` in a bounded implicational doctrine. -/
noncomputable def neg [P.HasBot] (X : P.C) (a : P.fiber X) : P.fiber X :=
  P.imp X a (P.bot X)

theorem neg_def [P.HasBot] (X : P.C) (a : P.fiber X) :
    P.neg X a = P.imp X a (P.bot X) := rfl

@[simp, grind =] theorem reindex_neg [P.HasBot] {X Y : P.C} (f : X ⟶ Y) (a : P.fiber Y) :
    P.reindex f (P.neg Y a) = P.neg X (P.reindex f a) := by
  rw [neg_def, neg_def, P.reindex_imp, P.reindex_bot]

theorem neg_le_imp [P.HasBot] {X : P.C} (a b : P.fiber X) :
    P.neg X a ≤ P.imp X a b :=
  P.imp_mono_right (P.bot_le b)

end ImplicativeAPI

/-- A doctrine `P` is *Heyting* if it is implicational and has finite joins. -/
class IsHeyting (P : Doctrine.{u, v, w}) : Prop extends IsImplicative P, HasFiniteJoins P

/-- A doctrine `P` is *Boolean* if it is Heyting and double negation `¬¬` is the identity on
every fiber. -/
class IsBoolean (P : Doctrine.{u, v, w}) : Prop extends IsHeyting P where
  /-- Double negation is involutive on every fiber. -/
  neg_neg : ∀ (X : P.C) (a : P.fiber X), P.neg X (P.neg X a) = a

section BooleanAPI

variable (P : Doctrine.{u, v, w}) [P.IsBoolean]

@[simp, grind =] theorem neg_neg (X : P.C) (a : P.fiber X) : P.neg X (P.neg X a) = a :=
  IsBoolean.neg_neg X a

/-- Excluded middle `a ⊔ ¬a = ⊤` in every fiber of a Boolean doctrine. -/
@[simp] theorem sup_neg_eq_top (X : P.C) (a : P.fiber X) :
    P.sup X a (P.neg X a) = P.top X := by
  apply le_antisymm (P.le_top _)
  have hneg_le : ∀ x y : P.fiber X, x ≤ P.neg X y ↔ y ≤ P.neg X x := fun x y ↦ by
    rw [P.neg_def, P.neg_def, P.le_imp_iff, P.le_imp_iff, P.inf_comm]
  rw [← P.neg_neg X (P.sup X a (P.neg X a)), hneg_le]
  refine le_trans ?_ (P.bot_le _)
  have h1 : P.neg X (P.sup X a (P.neg X a)) ≤ P.neg X a :=
    P.imp_anti_left (P.le_sup_left a (P.neg X a))
  have h2 : P.neg X (P.sup X a (P.neg X a)) ≤ P.neg X (P.neg X a) :=
    P.imp_anti_left (P.le_sup_right a (P.neg X a))
  have h3 : P.neg X (P.sup X a (P.neg X a)) ≤ P.inf X (P.neg X (P.neg X a)) (P.neg X a) :=
    P.le_inf h2 h1
  exact h3.trans (P.inf_imp_le (P.neg X a) (P.bot X))

/-- Characterization of involutive negation via bijectivity of `P.neg X`. -/
theorem neg_bijective (X : P.C) : Function.Bijective (P.neg X) :=
  Function.bijective_iff_has_inverse.mpr ⟨P.neg X, P.neg_neg X, P.neg_neg X⟩

end BooleanAPI

/-- A primary doctrine `P` is *elementary* if every object `A` has a fibered equality
`δ_A ∈ P(A ⨯ A)` satisfying reflexivity, substitution (`P(A) = Des_{δ_A}`), and product
compatibility `δ_A ⊠ δ_B ≤ δ_{A ⨯ B}`. -/
class IsElementary (P : Doctrine.{u, v, w}) : Prop extends IsPrimary P where
  /-- Existence of a family of fibered equalities satisfying the three elementary axioms. -/
  exists_eq : ∃ δ : ∀ A : P.C, P.fiber (A ⨯ A),
    (∀ A : P.C, P.top A ≤ P.reindex (prod.lift (𝟙 A) (𝟙 A)) (δ A)) ∧
    (∀ (A : P.C) (α : P.fiber A),
      P.inf (A ⨯ A) (P.reindex prod.fst α) (δ A) ≤ P.reindex prod.snd α) ∧
    (∀ A B : P.C,
      P.inf ((A ⨯ B) ⨯ (A ⨯ B))
        (P.reindex (prod.map prod.fst prod.fst) (δ A))
        (P.reindex (prod.map prod.snd prod.snd) (δ B)) ≤ δ (A ⨯ B))

namespace IsElementary

variable (P : Doctrine.{u, v, w}) [P.IsElementary]

/-- Canonical fibered equality `δ_A ∈ P(A ⨯ A)` in an elementary doctrine. -/
noncomputable def eq (A : P.C) : P.fiber (A ⨯ A) :=
  (IsElementary.exists_eq (P := P)).choose A

/-- Axiom (1) of an elementary doctrine: `⊤_A ≤ P(Δ_A)(δ_A)`. -/
theorem top_le_reindex_diag_eq (A : P.C) :
    P.top A ≤ P.reindex (prod.lift (𝟙 A) (𝟙 A)) (eq P A) :=
  (IsElementary.exists_eq (P := P)).choose_spec.1 A

@[simp] theorem reindex_diag_eq (A : P.C) :
    P.reindex (prod.lift (𝟙 A) (𝟙 A)) (eq P A) = P.top A :=
  le_antisymm (P.le_top _) (top_le_reindex_diag_eq P A)

/-- Axiom (2) of an elementary doctrine (descent / substitution):
`P(pr₁)(α) ∧ δ_A ≤ P(pr₂)(α)`. -/
theorem reindex_fst_inf_eq_le (A : P.C) (α : P.fiber A) :
    P.inf (A ⨯ A) (P.reindex prod.fst α) (eq P A) ≤ P.reindex prod.snd α :=
  (IsElementary.exists_eq (P := P)).choose_spec.2.1 A α

/-- Axiom (3) of an elementary doctrine: `δ_A ⊠ δ_B ≤ δ_{A ⨯ B}`. -/
theorem eq_box_le_eq_prod (A B : P.C) :
    P.inf ((A ⨯ B) ⨯ (A ⨯ B))
      (P.reindex (prod.map prod.fst prod.fst) (eq P A))
      (P.reindex (prod.map prod.snd prod.snd) (eq P B)) ≤ eq P (A ⨯ B) :=
  (IsElementary.exists_eq (P := P)).choose_spec.2.2 A B

/-- Diagonal substitution lemma: for any `γ ∈ P(C ⨯ C)`,
`P(⟨pr₁, pr₁⟩)(γ) ∧ δ_C ≤ γ`. -/
theorem reindex_diag_fst_inf_eq_le (C : P.C) (γ : P.fiber (C ⨯ C)) :
    P.inf (C ⨯ C) (P.reindex (prod.lift prod.fst prod.fst) γ) (eq P C) ≤ γ := by
  let u : C ⨯ C ⟶ (C ⨯ C) ⨯ (C ⨯ C) :=
    prod.lift (prod.lift prod.fst prod.fst) (𝟙 (C ⨯ C))
  have h1 : P.inf ((C ⨯ C) ⨯ (C ⨯ C)) (P.reindex prod.fst γ) (eq P (C ⨯ C)) ≤
      P.reindex prod.snd γ := reindex_fst_inf_eq_le P (C ⨯ C) γ
  have h2 := (P.inf_le_inf le_rfl (eq_box_le_eq_prod P C C)).trans h1
  have h3 := P.reindex_mono u h2
  rw [P.reindex_inf, P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp,
    ← P.reindex_comp, ← P.reindex_comp] at h3
  have hu1 : u ≫ prod.fst = prod.lift prod.fst prod.fst := by simp [u]
  have hu2 : u ≫ prod.snd = 𝟙 (C ⨯ C) := by simp [u]
  have hu3 : u ≫ prod.map prod.fst prod.fst = prod.fst ≫ prod.lift (𝟙 C) (𝟙 C) := by
    apply prod.hom_ext <;> simp [u]
  have hu4 : u ≫ prod.map prod.snd prod.snd = 𝟙 (C ⨯ C) := by
    apply prod.hom_ext <;> simp [u]
  rw [hu1, hu2, hu3, hu4, P.reindex_id, P.reindex_id, P.reindex_comp,
    reindex_diag_eq, P.reindex_top, P.top_inf] at h3
  exact h3

/-- Product equality decomposition:
`δ_{A ⨯ B} = P(⟨pr₁, pr₃⟩)(δ_A) ∧ P(⟨pr₂, pr₄⟩)(δ_B)`. -/
theorem eq_prod_eq (A B : P.C) :
    eq P (A ⨯ B) =
      P.inf ((A ⨯ B) ⨯ (A ⨯ B))
        (P.reindex (prod.map prod.fst prod.fst) (eq P A))
        (P.reindex (prod.map prod.snd prod.snd) (eq P B)) := by
  apply le_antisymm _ (eq_box_le_eq_prod P A B)
  apply P.le_inf
  · have h := reindex_diag_fst_inf_eq_le P (A ⨯ B)
      (P.reindex (prod.map prod.fst prod.fst) (eq P A))
    rw [← P.reindex_comp] at h
    have hm : (prod.lift prod.fst prod.fst : (A ⨯ B) ⨯ (A ⨯ B) ⟶ (A ⨯ B) ⨯ (A ⨯ B)) ≫
        prod.map prod.fst prod.fst =
        ((prod.fst : (A ⨯ B) ⨯ (A ⨯ B) ⟶ A ⨯ B) ≫ prod.fst) ≫ prod.lift (𝟙 A) (𝟙 A) := by
      apply prod.hom_ext <;> simp
    rw [hm, P.reindex_comp, reindex_diag_eq, P.reindex_top, P.top_inf] at h
    exact h
  · have h := reindex_diag_fst_inf_eq_le P (A ⨯ B)
      (P.reindex (prod.map prod.snd prod.snd) (eq P B))
    rw [← P.reindex_comp] at h
    have hm : (prod.lift prod.fst prod.fst : (A ⨯ B) ⨯ (A ⨯ B) ⟶ (A ⨯ B) ⨯ (A ⨯ B)) ≫
        prod.map prod.snd prod.snd =
        ((prod.fst : (A ⨯ B) ⨯ (A ⨯ B) ⟶ A ⨯ B) ≫ prod.snd) ≫ prod.lift (𝟙 B) (𝟙 B) := by
      apply prod.hom_ext <;> simp
    rw [hm, P.reindex_comp, reindex_diag_eq, P.reindex_top, P.top_inf] at h
    exact h

/-- Symmetry of fibered equality: `δ_X ≤ P(⟨pr₂, pr₁⟩)(δ_X)`. -/
theorem eq_le_reindex_swap (X : P.C) :
    eq P X ≤ P.reindex (prod.lift prod.snd prod.fst) (eq P X) := by
  have h := reindex_diag_fst_inf_eq_le P X (P.reindex (prod.lift prod.snd prod.fst) (eq P X))
  rw [← P.reindex_comp] at h
  have hm : (prod.lift prod.fst prod.fst : X ⨯ X ⟶ X ⨯ X) ≫ prod.lift prod.snd prod.fst =
      prod.fst ≫ prod.lift (𝟙 X) (𝟙 X) := by
    apply prod.hom_ext <;> simp
  rw [hm, P.reindex_comp, reindex_diag_eq, P.reindex_top, P.top_inf] at h
  exact h

/-- Symmetry equality: `P(⟨pr₂, pr₁⟩)(δ_X) = δ_X`. -/
@[simp] theorem reindex_swap_eq (X : P.C) :
    P.reindex (prod.lift prod.snd prod.fst) (eq P X) = eq P X := by
  apply le_antisymm _ (eq_le_reindex_swap P X)
  have h := P.reindex_mono (prod.lift prod.snd prod.fst) (eq_le_reindex_swap P X)
  rw [← P.reindex_comp] at h
  have hm : (prod.lift prod.snd prod.fst : X ⨯ X ⟶ X ⨯ X) ≫ prod.lift prod.snd prod.fst =
      𝟙 (X ⨯ X) := by
    apply prod.hom_ext <;> simp
  rwa [hm, P.reindex_id] at h

/-- Congruence of fibered equality along any morphism `f : X ⟶ Y`:
`δ_X ≤ P(f ⨯ f)(δ_Y)`. -/
theorem eq_le_reindex_map_prod {X Y : P.C} (f : X ⟶ Y) :
    eq P X ≤ P.reindex (prod.map f f) (eq P Y) := by
  have h := reindex_diag_fst_inf_eq_le P X (P.reindex (prod.map f f) (eq P Y))
  rw [← P.reindex_comp] at h
  have hm : (prod.lift prod.fst prod.fst : X ⨯ X ⟶ X ⨯ X) ≫ prod.map f f =
      (prod.fst ≫ f) ≫ prod.lift (𝟙 Y) (𝟙 Y) := by
    apply prod.hom_ext <;> simp
  rw [hm, P.reindex_comp, reindex_diag_eq, P.reindex_top, P.top_inf] at h
  exact h

/-- Transitivity of fibered equality: for `a, b, c : Z ⟶ X`,
`P(⟨a, b⟩)(δ_X) ∧ P(⟨b, c⟩)(δ_X) ≤ P(⟨a, c⟩)(δ_X)`. -/
theorem reindex_eq_trans {Z X : P.C} (a b c : Z ⟶ X) :
    P.inf Z (P.reindex (prod.lift a b) (eq P X)) (P.reindex (prod.lift b c) (eq P X)) ≤
      P.reindex (prod.lift a c) (eq P X) := by
  let u : Z ⟶ (X ⨯ X) ⨯ (X ⨯ X) := prod.lift (prod.lift b b) (prod.lift a c)
  have h1 := (P.inf_le_inf le_rfl (eq_box_le_eq_prod P X X)).trans
    (reindex_fst_inf_eq_le P (X ⨯ X) (eq P X))
  have h2 := P.reindex_mono u h1
  rw [P.reindex_inf, P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp,
    ← P.reindex_comp, ← P.reindex_comp] at h2
  have hu1 : u ≫ prod.fst = b ≫ prod.lift (𝟙 X) (𝟙 X) := by
    apply prod.hom_ext <;> simp [u]
  have hu2 : u ≫ prod.snd = prod.lift a c := by
    apply prod.hom_ext <;> simp [u]
  have hu3 : u ≫ prod.map prod.fst prod.fst = prod.lift a b ≫ prod.lift prod.snd prod.fst := by
    apply prod.hom_ext <;> simp [u]
  have hu4 : u ≫ prod.map prod.snd prod.snd = prod.lift b c := by
    apply prod.hom_ext <;> simp [u]
  rw [hu1, hu2, hu3, hu4, P.reindex_comp, reindex_diag_eq, P.reindex_top, P.top_inf,
    P.reindex_comp, reindex_swap_eq] at h2
  exact h2

/-- Uniqueness of fibered equality: any family `δ'` satisfying the three elementary axioms equals
the canonical `IsElementary.eq P`. -/
theorem eq_unique (δ' : ∀ A : P.C, P.fiber (A ⨯ A))
    (h1 : ∀ A : P.C, P.top A ≤ P.reindex (prod.lift (𝟙 A) (𝟙 A)) (δ' A))
    (h2 : ∀ (A : P.C) (α : P.fiber A),
      P.inf (A ⨯ A) (P.reindex prod.fst α) (δ' A) ≤ P.reindex prod.snd α)
    (h3 : ∀ A B : P.C,
      P.inf ((A ⨯ B) ⨯ (A ⨯ B))
        (P.reindex (prod.map prod.fst prod.fst) (δ' A))
        (P.reindex (prod.map prod.snd prod.snd) (δ' B)) ≤ δ' (A ⨯ B))
    (A : P.C) : δ' A = eq P A := by
  have htop' : P.reindex (prod.fst : A ⨯ A ⟶ A) (P.reindex (prod.lift (𝟙 A) (𝟙 A)) (δ' A)) =
      P.top (A ⨯ A) :=
    le_antisymm (P.le_top _)
      ((P.reindex_top (prod.fst : A ⨯ A ⟶ A)).symm ▸ P.reindex_mono (prod.fst : A ⨯ A ⟶ A) (h1 A))
  apply le_antisymm
  · let u : A ⨯ A ⟶ (A ⨯ A) ⨯ (A ⨯ A) :=
      prod.lift (prod.lift prod.fst prod.fst) (𝟙 (A ⨯ A))
    have hsub := (P.inf_le_inf le_rfl (h3 A A)).trans (h2 (A ⨯ A) (eq P A))
    have hr := P.reindex_mono u hsub
    rw [P.reindex_inf, P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp,
      ← P.reindex_comp, ← P.reindex_comp] at hr
    have hu1 : u ≫ prod.fst = prod.fst ≫ prod.lift (𝟙 A) (𝟙 A) := by
      apply prod.hom_ext <;> simp [u]
    have hu2 : u ≫ prod.snd = 𝟙 (A ⨯ A) := by simp [u]
    have hu3 : u ≫ prod.map prod.fst prod.fst = prod.fst ≫ prod.lift (𝟙 A) (𝟙 A) := by
      apply prod.hom_ext <;> simp [u]
    have hu4 : u ≫ prod.map prod.snd prod.snd = 𝟙 (A ⨯ A) := by
      apply prod.hom_ext <;> simp [u]
    rw [hu1, hu2, hu3, hu4, P.reindex_id, P.reindex_id, P.reindex_comp, reindex_diag_eq,
      P.reindex_top, P.top_inf, P.reindex_comp] at hr
    rwa [htop', P.top_inf] at hr
  · have h := reindex_diag_fst_inf_eq_le P A (δ' A)
    have hm : (prod.lift prod.fst prod.fst : A ⨯ A ⟶ A ⨯ A) =
        prod.fst ≫ prod.lift (𝟙 A) (𝟙 A) := by
      apply prod.hom_ext <;> simp
    rw [hm, P.reindex_comp] at h
    rwa [htop', P.top_inf] at h

end IsElementary

/-- A primary doctrine `P` is *existential* if every projection reindexing `P(pr₁)` has a left
adjoint `∃_C^B` satisfying Beck–Chevalley and Frobenius reciprocity. -/
class IsExistential (P : Doctrine.{u, v, w}) : Prop extends IsPrimary P where
  /-- Existence of left adjoints to projection reindexings with Beck–Chevalley and Frobenius. -/
  exists_quant : ∃ ex : ∀ (C B : P.C), P.fiber (C ⨯ B) →o P.fiber C,
    (∀ (C B : P.C) (α : P.fiber (C ⨯ B)) (β : P.fiber C),
      ex C B α ≤ β ↔ α ≤ P.reindex prod.fst β) ∧
    (∀ {C C' : P.C} (B : P.C) (f : C ⟶ C') (α : P.fiber (C' ⨯ B)),
      ex C B (P.reindex (prod.map f (𝟙 B)) α) = P.reindex f (ex C' B α)) ∧
    (∀ (C B : P.C) (α : P.fiber (C ⨯ B)) (β : P.fiber C),
      ex C B (P.inf (C ⨯ B) α (P.reindex prod.fst β)) = P.inf C (ex C B α) β)

section ExistentialAPI

variable (P : Doctrine.{u, v, w}) [P.IsExistential]

/-- Canonical existential quantifier `∃_C^B : P(C ⨯ B) →o P(C)`. -/
noncomputable def existsQuant (C B : P.C) : P.fiber (C ⨯ B) →o P.fiber C :=
  (IsExistential.exists_quant (P := P)).choose C B

@[simp, grind =] theorem existsQuant_le_iff {C B : P.C} {α : P.fiber (C ⨯ B)} {β : P.fiber C} :
    P.existsQuant C B α ≤ β ↔ α ≤ P.reindex prod.fst β :=
  (IsExistential.exists_quant (P := P)).choose_spec.1 C B α β

/-- Beck–Chevalley condition for `∃_C^B`. -/
@[simp, grind =] theorem existsQuant_reindex_map_id {C C' : P.C} (B : P.C) (f : C ⟶ C')
    (α : P.fiber (C' ⨯ B)) :
    P.existsQuant C B (P.reindex (prod.map f (𝟙 B)) α) = P.reindex f (P.existsQuant C' B α) :=
  (IsExistential.exists_quant (P := P)).choose_spec.2.1 B f α

/-- Frobenius reciprocity for `∃_C^B`. -/
theorem existsQuant_inf_reindex_fst (C B : P.C) (α : P.fiber (C ⨯ B)) (β : P.fiber C) :
    P.existsQuant C B (P.inf (C ⨯ B) α (P.reindex prod.fst β)) =
      P.inf C (P.existsQuant C B α) β :=
  (IsExistential.exists_quant (P := P)).choose_spec.2.2 C B α β

/-- Unit of the adjunction `∃_C^B ⊣ P(pr₁)`. -/
theorem le_reindex_fst_existsQuant {C B : P.C} (α : P.fiber (C ⨯ B)) :
    α ≤ P.reindex prod.fst (P.existsQuant C B α) :=
  P.existsQuant_le_iff.mp le_rfl

/-- Counit of the adjunction `∃_C^B ⊣ P(pr₁)`. -/
theorem existsQuant_reindex_fst_le {C B : P.C} (β : P.fiber C) :
    P.existsQuant C B (P.reindex prod.fst β) ≤ β :=
  P.existsQuant_le_iff.mpr le_rfl

/-- Uniqueness of left adjoints to `P(pr₁)`. -/
theorem eq_existsQuant_of_adj {C B : P.C} {α : P.fiber (C ⨯ B)} {γ : P.fiber C}
    (hγ : ∀ β, γ ≤ β ↔ α ≤ P.reindex prod.fst β) : γ = P.existsQuant C B α :=
  le_antisymm ((hγ _).mpr (P.le_reindex_fst_existsQuant α))
    (P.existsQuant_le_iff.mpr ((hγ γ).mp le_rfl))

/-- Existence of a section `s : C ⟶ B` implies `β ≤ ∃_C^B (P(pr₁) β)`. -/
theorem le_existsQuant_reindex_fst_of_hom {C B : P.C} (s : C ⟶ B) (β : P.fiber C) :
    β ≤ P.existsQuant C B (P.reindex prod.fst β) := by
  have h := P.reindex_mono (prod.lift (𝟙 C) s)
    (P.le_reindex_fst_existsQuant (P.reindex prod.fst β))
  rw [← P.reindex_comp, ← P.reindex_comp] at h
  simpa using h

/-- Iterated existential quantification along a binary product `(C ⨯ A) ⨯ B ≅ C ⨯ (A ⨯ B)`. -/
theorem existsQuant_prod (C A B : P.C) (α : P.fiber (C ⨯ (A ⨯ B))) :
    P.existsQuant C (A ⨯ B) α =
      P.existsQuant C A (P.existsQuant (C ⨯ A) B (P.reindex (prod.associator C A B).hom α)) := by
  apply le_antisymm
  · rw [P.existsQuant_le_iff]
    have h1 : P.reindex (prod.associator C A B).hom α ≤
        P.reindex prod.fst (P.existsQuant (C ⨯ A) B (P.reindex (prod.associator C A B).hom α)) :=
      P.le_reindex_fst_existsQuant _
    have h2 : P.existsQuant (C ⨯ A) B (P.reindex (prod.associator C A B).hom α) ≤
        P.reindex prod.fst (P.existsQuant C A
          (P.existsQuant (C ⨯ A) B (P.reindex (prod.associator C A B).hom α))) :=
      P.le_reindex_fst_existsQuant _
    have h3 := h1.trans (P.reindex_mono prod.fst h2)
    have h4 := P.reindex_mono (prod.associator C A B).inv h3
    rw [← P.reindex_comp, ← P.reindex_comp, ← P.reindex_comp] at h4
    have hl : (prod.associator C A B).inv ≫ (prod.associator C A B).hom = 𝟙 _ :=
      (prod.associator C A B).inv_hom_id
    have hr : ((prod.associator C A B).inv ≫ prod.fst) ≫ prod.fst = prod.fst := by
      simp [prod.associator]
    rwa [hl, P.reindex_id, hr] at h4
  · rw [P.existsQuant_le_iff, P.existsQuant_le_iff, ← P.reindex_comp]
    have h := P.reindex_mono (prod.associator C A B).hom (P.le_reindex_fst_existsQuant α)
    rw [← P.reindex_comp] at h
    have hm : (prod.associator C A B).hom ≫ prod.fst = prod.fst ≫ prod.fst := by
      simp [prod.associator]
    rwa [hm] at h

/-- Reindexing an existential quantifier along an isomorphism of the quantified factor. -/
theorem existsQuant_reindex_iso {C B B' : P.C} (e : B ≅ B') (α : P.fiber (C ⨯ B')) :
    P.existsQuant C B (P.reindex (prod.map (𝟙 C) e.hom) α) = P.existsQuant C B' α := by
  apply le_antisymm
  · rw [P.existsQuant_le_iff]
    have h := P.reindex_mono (prod.map (𝟙 C) e.hom) (P.le_reindex_fst_existsQuant α)
    rw [← P.reindex_comp] at h
    simpa using h
  · rw [P.existsQuant_le_iff]
    have h := P.reindex_mono (prod.map (𝟙 C) e.inv)
      (P.le_reindex_fst_existsQuant (P.reindex (prod.map (𝟙 C) e.hom) α))
    rw [← P.reindex_comp, ← P.reindex_comp] at h
    have h1 : prod.map (𝟙 C) e.inv ≫ prod.map (𝟙 C) e.hom = 𝟙 (C ⨯ B') := by
      apply prod.hom_ext <;> simp
    have h2 : prod.map (𝟙 C) e.inv ≫ prod.fst = prod.fst := by simp
    rwa [h1, P.reindex_id, h2] at h

end ExistentialAPI

/-- A doctrine `P` is *universal* if every projection reindexing `P(pr₁)` has a right adjoint
`∀_C^B` satisfying Beck–Chevalley. -/
class IsUniversal (P : Doctrine.{u, v, w}) : Prop where
  /-- Existence of right adjoints to projection reindexings satisfying Beck–Chevalley. -/
  exists_quant : ∃ fa : ∀ (C B : P.C), P.fiber (C ⨯ B) →o P.fiber C,
    (∀ (C B : P.C) (β : P.fiber C) (α : P.fiber (C ⨯ B)),
      β ≤ fa C B α ↔ P.reindex prod.fst β ≤ α) ∧
    (∀ {C C' : P.C} (B : P.C) (f : C ⟶ C') (α : P.fiber (C' ⨯ B)),
      P.reindex f (fa C' B α) = fa C B (P.reindex (prod.map f (𝟙 B)) α))

section UniversalAPI

variable (P : Doctrine.{u, v, w}) [P.IsUniversal]

/-- Canonical universal quantifier `∀_C^B : P(C ⨯ B) →o P(C)`. -/
noncomputable def forallQuant (C B : P.C) : P.fiber (C ⨯ B) →o P.fiber C :=
  (IsUniversal.exists_quant (P := P)).choose C B

@[simp, grind =] theorem le_forallQuant_iff {C B : P.C} {β : P.fiber C} {α : P.fiber (C ⨯ B)} :
    β ≤ P.forallQuant C B α ↔ P.reindex prod.fst β ≤ α :=
  (IsUniversal.exists_quant (P := P)).choose_spec.1 C B β α

/-- Beck–Chevalley condition for `∀_C^B`. -/
@[simp, grind =] theorem forallQuant_reindex_map_id {C C' : P.C} (B : P.C) (f : C ⟶ C')
    (α : P.fiber (C' ⨯ B)) :
    P.forallQuant C B (P.reindex (prod.map f (𝟙 B)) α) = P.reindex f (P.forallQuant C' B α) :=
  ((IsUniversal.exists_quant (P := P)).choose_spec.2 B f α).symm

/-- Uniqueness of right adjoints to `P(pr₁)`. -/
theorem eq_forallQuant_of_adj {C B : P.C} {α : P.fiber (C ⨯ B)} {γ : P.fiber C}
    (hγ : ∀ β, β ≤ γ ↔ P.reindex prod.fst β ≤ α) : γ = P.forallQuant C B α :=
  le_antisymm (P.le_forallQuant_iff.mpr ((hγ γ).mp le_rfl))
    ((hγ _).mpr (P.le_forallQuant_iff.mp le_rfl))

end UniversalAPI

/-- Every Boolean existential doctrine is universal, via `∀_C^B α := ¬ ∃_C^B (¬ α)`. -/
instance (priority := 50) isUniversal_of_isBoolean_isExistential (P : Doctrine.{u, v, w})
    [P.IsBoolean] [P.IsExistential] : P.IsUniversal where
  exists_quant := by
    refine ⟨fun C B ↦ ⟨fun α ↦ P.neg C (P.existsQuant C B (P.neg (C ⨯ B) α)), fun a b hab ↦ ?_⟩,
      ?_, ?_⟩
    · exact P.imp_anti_left ((P.existsQuant C B).monotone (P.imp_anti_left hab))
    · intro C B β α
      change β ≤ P.neg C (P.existsQuant C B (P.neg (C ⨯ B) α)) ↔ P.reindex prod.fst β ≤ α
      have hneg_le : ∀ {X : P.C} {x y : P.fiber X}, x ≤ P.neg X y ↔ y ≤ P.neg X x :=
        fun {X x y} ↦ by
          rw [P.neg_def, P.neg_def, P.le_imp_iff, P.le_imp_iff, P.inf_comm]
      rw [hneg_le, P.existsQuant_le_iff, P.reindex_neg, ← hneg_le, P.neg_neg]
    · intro C C' B f α
      change P.reindex f (P.neg C' (P.existsQuant C' B (P.neg (C' ⨯ B) α))) =
        P.neg C (P.existsQuant C B (P.neg (C ⨯ B) (P.reindex (prod.map f (𝟙 B)) α)))
      rw [P.reindex_neg, ← P.existsQuant_reindex_map_id, P.reindex_neg]

private lemma boolean_sup_eq_neg_inf_neg (D : Doctrine.{u, v, w}) [D.IsBoolean] (Y : D.C)
    (x y : D.fiber Y) : D.sup Y x y = D.neg Y (D.inf Y (D.neg Y x) (D.neg Y y)) := by
  symm
  apply D.eq_sup_of_iff
  intro z
  have hneg_le : ∀ u v : D.fiber Y, u ≤ D.neg Y v ↔ v ≤ D.neg Y u := fun u v ↦ by
    rw [D.neg_def, D.neg_def, D.le_imp_iff, D.le_imp_iff, D.inf_comm]
  have hanti : ∀ u v : D.fiber Y, u ≤ v ↔ D.neg Y v ≤ D.neg Y u := fun u v ↦ by
    conv_lhs => rw [← D.neg_neg Y v]
    exact hneg_le u (D.neg Y v)
  rw [hanti _ z, D.neg_neg, D.le_inf_iff, ← hanti, ← hanti]

private lemma boolean_forallQuant_eq_neg_existsQuant_neg (D : Doctrine.{u, v, w})
    [D.IsBoolean] [D.IsExistential] (X Y : D.C) (γ : D.fiber (X ⨯ Y)) :
    D.forallQuant X Y γ = D.neg X (D.existsQuant X Y (D.neg (X ⨯ Y) γ)) := by
  symm
  apply D.eq_forallQuant_of_adj
  intro β
  have hneg_le : ∀ {Z : D.C} {u v : D.fiber Z}, u ≤ D.neg Z v ↔ v ≤ D.neg Z u :=
    fun {Z u v} ↦ by
      rw [D.neg_def, D.neg_def, D.le_imp_iff, D.le_imp_iff, D.inf_comm]
  rw [hneg_le, D.existsQuant_le_iff, D.reindex_neg, ← hneg_le, D.neg_neg]

/-! ### Structure-preserving doctrine morphisms -/

namespace Hom

/-- A doctrine morphism is *primary* if every component preserves `⊤` and `⊓`. -/
structure IsPrimary {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsPrimary] [R.IsPrimary] (φ : Hom P R) : Prop where
  /-- Preservation of fiber top elements. -/
  map_top : ∀ X : P.C, φ.app X (P.top X) = R.top (φ.base.obj X)
  /-- Preservation of fiber binary meets. -/
  map_inf : ∀ (X : P.C) (a b : P.fiber X),
    φ.app X (P.inf X a b) = R.inf (φ.base.obj X) (φ.app X a) (φ.app X b)

/-- A doctrine morphism *preserves bottom elements* if every component preserves `⊥`. -/
structure HasBot {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.HasBot] [R.HasBot] (φ : Hom P R) : Prop where
  /-- Preservation of fiber bottom elements. -/
  map_bot : ∀ X : P.C, φ.app X (P.bot X) = R.bot (φ.base.obj X)

/-- A doctrine morphism is *bounded* if every component preserves `⊤` and `⊥`. -/
structure IsBounded {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsBounded] [R.IsBounded] (φ : Hom P R) : Prop extends φ.HasBot where
  /-- Preservation of fiber top elements. -/
  map_top : ∀ X : P.C, φ.app X (P.boundedTop X) = R.boundedTop (φ.base.obj X)

/-- A doctrine morphism *preserves finite joins* if every component preserves `⊥` and `⊔`. -/
structure HasFiniteJoins {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.HasFiniteJoins] [R.HasFiniteJoins] (φ : Hom P R) : Prop extends φ.HasBot where
  /-- Preservation of fiber binary joins. -/
  map_sup : ∀ (X : P.C) (a b : P.fiber X),
    φ.app X (P.sup X a b) = R.sup (φ.base.obj X) (φ.app X a) (φ.app X b)

/-- A doctrine morphism is *implicational* if it is primary and preserves implication `→`. -/
structure IsImplicative {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsImplicative] [R.IsImplicative] (φ : Hom P R) : Prop extends φ.IsPrimary where
  /-- Preservation of fiber implication. -/
  map_imp : ∀ (X : P.C) (a b : P.fiber X),
    φ.app X (P.imp X a b) = R.imp (φ.base.obj X) (φ.app X a) (φ.app X b)

/-- A doctrine morphism is *Heyting* if it is implicational and preserves finite joins. -/
structure IsHeyting {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsHeyting] [R.IsHeyting] (φ : Hom P R) : Prop
    extends φ.IsImplicative, φ.HasFiniteJoins

/-- A doctrine morphism between Boolean doctrines is *Boolean* if it is Heyting. -/
abbrev IsBoolean {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsBoolean] [R.IsBoolean] (φ : Hom P R) : Prop :=
  φ.IsHeyting

/-- A doctrine morphism is *elementary* if it is primary and preserves fibered equality up to
the canonical product comparison isomorphism. -/
structure IsElementary {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsElementary] [R.IsElementary] (φ : Hom P R) : Prop extends φ.IsPrimary where
  /-- Preservation of fibered equality along `prodComparison φ.base A A`. -/
  map_eq : ∀ A : P.C,
    φ.app (A ⨯ A) (Doctrine.IsElementary.eq P A) =
      R.reindex (prodComparison φ.base A A) (Doctrine.IsElementary.eq R (φ.base.obj A))

/-- A doctrine morphism is *existential* if it is primary and preserves existential quantifiers
up to the canonical product comparison isomorphism. -/
structure IsExistential {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsExistential] [R.IsExistential] (φ : Hom P R) : Prop extends φ.IsPrimary where
  /-- Preservation of existential quantifiers. -/
  map_exists : ∀ (C B : P.C) (α : P.fiber (C ⨯ B)),
    φ.app C (P.existsQuant C B α) =
      R.existsQuant (φ.base.obj C) (φ.base.obj B)
        (R.reindex (inv (prodComparison φ.base C B)) (φ.app (C ⨯ B) α))

/-- A doctrine morphism is *universal* if it preserves universal quantifiers up to the canonical
product comparison isomorphism. -/
structure IsUniversal {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsUniversal] [R.IsUniversal] (φ : Hom P R) : Prop where
  /-- Preservation of universal quantifiers. -/
  map_forall : ∀ (C B : P.C) (α : P.fiber (C ⨯ B)),
    φ.app C (P.forallQuant C B α) =
      R.forallQuant (φ.base.obj C) (φ.base.obj B)
        (R.reindex (inv (prodComparison φ.base C B)) (φ.app (C ⨯ B) α))

theorem IsPrimary.id (P : Doctrine.{u, v, w}) [P.IsPrimary] : (Hom.id P).IsPrimary :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem IsPrimary.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsPrimary] [Q.IsPrimary] [R.IsPrimary]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.IsPrimary) (hψ : ψ.IsPrimary) :
    (φ.comp ψ).IsPrimary :=
  ⟨fun X ↦ by rw [comp_app, hφ.map_top, hψ.map_top]; rfl,
   fun X a b ↦ by rw [comp_app, hφ.map_inf, hψ.map_inf]; rfl⟩

theorem HasBot.id (P : Doctrine.{u, v, w}) [P.HasBot] : (Hom.id P).HasBot :=
  ⟨fun _ ↦ rfl⟩

theorem HasBot.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.HasBot] [Q.HasBot] [R.HasBot]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.HasBot) (hψ : ψ.HasBot) :
    (φ.comp ψ).HasBot :=
  ⟨fun X ↦ by rw [comp_app, hφ.map_bot, hψ.map_bot]; rfl⟩

theorem IsBounded.id (P : Doctrine.{u, v, w}) [P.IsBounded] : (Hom.id P).IsBounded :=
  ⟨HasBot.id P, fun _ ↦ rfl⟩

theorem IsBounded.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsBounded] [Q.IsBounded] [R.IsBounded]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.IsBounded) (hψ : ψ.IsBounded) :
    (φ.comp ψ).IsBounded :=
  ⟨hφ.toHasBot.comp hψ.toHasBot,
   fun X ↦ by rw [comp_app, hφ.map_top, hψ.map_top]; rfl⟩

theorem IsBounded.of_isPrimary_hasBot {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsPrimary] [P.HasBot] [R.IsPrimary] [R.HasBot] {φ : Hom P R}
    (h1 : φ.IsPrimary) (h2 : φ.HasBot) : φ.IsBounded :=
  ⟨h2, fun X ↦ by rw [P.boundedTop_eq_top, R.boundedTop_eq_top]; exact h1.map_top X⟩

theorem HasFiniteJoins.id (P : Doctrine.{u, v, w}) [P.HasFiniteJoins] :
    (Hom.id P).HasFiniteJoins :=
  ⟨HasBot.id P, fun _ _ _ ↦ rfl⟩

theorem HasFiniteJoins.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.HasFiniteJoins] [Q.HasFiniteJoins] [R.HasFiniteJoins]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.HasFiniteJoins) (hψ : ψ.HasFiniteJoins) :
    (φ.comp ψ).HasFiniteJoins :=
  ⟨hφ.toHasBot.comp hψ.toHasBot,
   fun X a b ↦ by rw [comp_app, hφ.map_sup, hψ.map_sup]; rfl⟩

theorem IsImplicative.id (P : Doctrine.{u, v, w}) [P.IsImplicative] :
    (Hom.id P).IsImplicative :=
  ⟨IsPrimary.id P, fun _ _ _ ↦ rfl⟩

theorem IsImplicative.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsImplicative] [Q.IsImplicative] [R.IsImplicative]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.IsImplicative) (hψ : ψ.IsImplicative) :
    (φ.comp ψ).IsImplicative :=
  ⟨hφ.toIsPrimary.comp hψ.toIsPrimary,
   fun X a b ↦ by rw [comp_app, hφ.map_imp, hψ.map_imp]; rfl⟩

theorem IsImplicative.map_neg {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsImplicative] [P.HasBot] [R.IsImplicative] [R.HasBot] {φ : Hom P R}
    (hi : φ.IsImplicative) (hb : φ.HasBot) (X : P.C) (a : P.fiber X) :
    φ.app X (P.neg X a) = R.neg (φ.base.obj X) (φ.app X a) := by
  rw [P.neg_def, R.neg_def, hi.map_imp, hb.map_bot]

theorem IsHeyting.id (P : Doctrine.{u, v, w}) [P.IsHeyting] : (Hom.id P).IsHeyting :=
  ⟨IsImplicative.id P, HasFiniteJoins.id P⟩

theorem IsHeyting.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsHeyting] [Q.IsHeyting] [R.IsHeyting]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.IsHeyting) (hψ : ψ.IsHeyting) :
    (φ.comp ψ).IsHeyting :=
  ⟨hφ.toIsImplicative.comp hψ.toIsImplicative, hφ.toHasFiniteJoins.comp hψ.toHasFiniteJoins⟩

/-- Every implicational bottom-preserving morphism between Boolean doctrines is Boolean
(automatically preserving binary joins via De Morgan's law). -/
theorem IsBoolean.of_isImplicative_hasBot {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsBoolean] [R.IsBoolean] {φ : Hom P R} (hi : φ.IsImplicative) (hb : φ.HasBot) :
    φ.IsBoolean := by
  refine ⟨hi, ⟨hb, fun X a b ↦ ?_⟩⟩
  rw [boolean_sup_eq_neg_inf_neg P X a b, boolean_sup_eq_neg_inf_neg R (φ.base.obj X),
    hi.map_neg hb, hi.map_inf, hi.map_neg hb, hi.map_neg hb]

theorem IsElementary.id (P : Doctrine.{u, v, w}) [P.IsElementary] :
    (Hom.id P).IsElementary := by
  refine ⟨IsPrimary.id P, fun A ↦ ?_⟩
  change Doctrine.IsElementary.eq P A =
    P.reindex (prodComparison (𝟭 P.C) A A : A ⨯ A ⟶ A ⨯ A) (Doctrine.IsElementary.eq P A)
  have hc : (prodComparison (𝟭 P.C) A A : A ⨯ A ⟶ A ⨯ A) = 𝟙 (A ⨯ A) := by
    apply prod.hom_ext <;> simp [prodComparison]
  rw [hc]
  exact (P.reindex_id (A ⨯ A) _).symm

theorem IsElementary.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsElementary] [Q.IsElementary] [R.IsElementary]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.IsElementary) (hψ : ψ.IsElementary) :
    (φ.comp ψ).IsElementary := by
  refine ⟨hφ.toIsPrimary.comp hψ.toIsPrimary, fun A ↦ ?_⟩
  change ψ.app (φ.base.obj (A ⨯ A)) (φ.app (A ⨯ A) (Doctrine.IsElementary.eq P A)) = _
  rw [hφ.map_eq, ψ.app_reindex, hψ.map_eq, ← R.reindex_comp, ← prodComparison_comp]
  rfl

private lemma inv_prodComparison_id {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (C₁ B : C) : inv (prodComparison (𝟭 C) C₁ B) = 𝟙 (C₁ ⨯ B) := by
  apply IsIso.inv_eq_of_hom_inv_id
  apply prod.hom_ext <;> simp [prodComparison]

private lemma inv_prodComparison_comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} (φ : Hom P Q) (ψ : Hom Q R) (X Y : P.C) :
    inv (prodComparison (φ.base ⋙ ψ.base) X Y) =
      inv (prodComparison ψ.base (φ.base.obj X) (φ.base.obj Y)) ≫
        ψ.base.map (inv (prodComparison φ.base X Y)) := by
  rw [IsIso.inv_eq_of_hom_inv_id]
  rw [prodComparison_comp, Category.assoc, ← Category.assoc (prodComparison ψ.base _ _),
    IsIso.hom_inv_id, Category.id_comp, ← ψ.base.map_comp, IsIso.hom_inv_id, ψ.base.map_id]
  rfl

theorem IsExistential.id (P : Doctrine.{u, v, w}) [P.IsExistential] :
    (Hom.id P).IsExistential := by
  refine ⟨IsPrimary.id P, fun C B α ↦ ?_⟩
  change P.existsQuant C B α =
    P.existsQuant C B (P.reindex (inv (prodComparison (𝟭 P.C) C B)) α)
  rw [inv_prodComparison_id]
  exact (congrArg (P.existsQuant C B) (P.reindex_id (C ⨯ B) α)).symm

theorem IsExistential.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsExistential] [Q.IsExistential] [R.IsExistential]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.IsExistential) (hψ : ψ.IsExistential) :
    (φ.comp ψ).IsExistential := by
  refine ⟨hφ.toIsPrimary.comp hψ.toIsPrimary, fun C B α ↦ ?_⟩
  change ψ.app (φ.base.obj C) (φ.app C (P.existsQuant C B α)) = _
  rw [hφ.map_exists, hψ.map_exists, ψ.app_reindex, ← R.reindex_comp, ← inv_prodComparison_comp]
  rfl

theorem IsUniversal.id (P : Doctrine.{u, v, w}) [P.IsUniversal] :
    (Hom.id P).IsUniversal := by
  refine ⟨fun C B α ↦ ?_⟩
  change P.forallQuant C B α =
    P.forallQuant C B (P.reindex (inv (prodComparison (𝟭 P.C) C B)) α)
  rw [inv_prodComparison_id]
  exact (congrArg (P.forallQuant C B) (P.reindex_id (C ⨯ B) α)).symm

theorem IsUniversal.comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsUniversal] [Q.IsUniversal] [R.IsUniversal]
    {φ : Hom P Q} {ψ : Hom Q R} (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) :
    (φ.comp ψ).IsUniversal := by
  refine ⟨fun C B α ↦ ?_⟩
  change ψ.app (φ.base.obj C) (φ.app C (P.forallQuant C B α)) = _
  rw [hφ.map_forall, hψ.map_forall, ψ.app_reindex, ← R.reindex_comp, ← inv_prodComparison_comp]
  rfl

/-- Any Boolean existential doctrine morphism is automatically universal. -/
theorem IsUniversal.of_isBoolean_isExistential {P : Doctrine.{u, v, w}}
    {R : Doctrine.{u', v', w'}} [P.IsBoolean] [P.IsExistential] [R.IsBoolean] [R.IsExistential]
    {φ : Hom P R} (hb : φ.IsBoolean) (he : φ.IsExistential) : φ.IsUniversal := by
  refine ⟨fun C B α ↦ ?_⟩
  rw [boolean_forallQuant_eq_neg_existsQuant_neg P C B α,
    boolean_forallQuant_eq_neg_existsQuant_neg R (φ.base.obj C) (φ.base.obj B),
    hb.toIsImplicative.map_neg hb.toHasBot, he.map_exists,
    hb.toIsImplicative.map_neg hb.toHasBot, R.reindex_neg]

end Hom

end Doctrine

/-! ### Forgetful bridge from `CategoryTheory.Hyperdoctrine` -/

/-- Every Lawvere `Hyperdoctrine` over a category with finite products determines a `Doctrine`. -/
def Hyperdoctrine.toDoctrine {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (H : Hyperdoctrine.{w} C) : Doctrine.{u, v, w} where
  C := C
  P :=
    { obj := fun X ↦ PartOrd.of (H.fiber (unop X))
      map := fun f ↦ PartOrd.ofHom (H.reindex f.unop)
      map_id := fun X ↦ by
        ext α
        exact H.reindex_id (unop X) α
      map_comp := fun f g ↦ by
        ext α
        exact H.reindex_comp g.unop f.unop α }

@[simp] theorem Hyperdoctrine.toDoctrine_reindex {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] (H : Hyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (α : H.fiber Y) :
    H.toDoctrine.reindex f α = H.reindex f α := rfl

end CategoryTheory
