module

public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import PaperLib.CategoryTheory.Monad.Idempotent.ClosureOperator
public import PaperLib.CategoryTheory.Monad.Idempotent.Comonad
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Idempotent Endofunctors, Essential-Image Localizations, and Idempotent Adjunctions

This module develops pointed and copointed endofunctors, their idempotent structures and
costructures, unique promotion to idempotent monads and comonads, essential-image reflections and
coreflections, the six-way characterization of idempotent adjunctions, the Applegate–Tierney fixed
essential-image equivalence, and separating order-category witnesses on `ℕ` and `ℤ`.

## Main declarations

- `CategoryTheory.PointedEndofunctor`, `CategoryTheory.PointedEndofunctor.IsLocal`,
  `CategoryTheory.PointedEndofunctor.IsIdempotent`, `CategoryTheory.Functor.HasIdempotentStructure`,
  `CategoryTheory.CopointedEndofunctor`, `CategoryTheory.CopointedEndofunctor.IsColocal`,
  `CategoryTheory.CopointedEndofunctor.IsIdempotent`,
  `CategoryTheory.Functor.HasIdempotentCostructure`,
  `CategoryTheory.Adjunction.IsIdempotent`: pointed and copointed endofunctors, local/colocal
  objects, idempotent (co)structures, and idempotent adjunctions.
- `CategoryTheory.PointedEndofunctor.map_unit_eq_unit_app`,
  `CategoryTheory.PointedEndofunctor.essImage_iff_isLocal`,
  `CategoryTheory.PointedEndofunctor.toMonad`, `CategoryTheory.PointedEndofunctor.monad_mul_unique`,
  `CategoryTheory.PointedEndofunctor.equivIdempotentMonad`, and dual
  `CategoryTheory.CopointedEndofunctor.map_counit_eq_counit_app`,
  `CategoryTheory.CopointedEndofunctor.essImage_iff_isColocal`,
  `CategoryTheory.CopointedEndofunctor.toComonad`,
  `CategoryTheory.CopointedEndofunctor.comonad_comul_unique`,
  `CategoryTheory.CopointedEndofunctor.equivIdempotentComonad`: coherence, essential-image
  identification, unique (co)monad promotion, and bijections with idempotent (co)monads.
- `CategoryTheory.Functor.essImageInclusion`,
  `CategoryTheory.PointedEndofunctor.essImageAdjunction`,
  `CategoryTheory.PointedEndofunctor.instReflectiveEssImageInclusion`,
  `CategoryTheory.PointedEndofunctor.ofEssImageAdjunction`,
  `CategoryTheory.Functor.hasIdempotentStructure_iff_nonempty_adjunction`,
  `CategoryTheory.PointedEndofunctor.ofReflective`, and dual
  `CategoryTheory.CopointedEndofunctor.essImageAdjunction`,
  `CategoryTheory.CopointedEndofunctor.instCoreflectiveEssImageInclusion`,
  `CategoryTheory.CopointedEndofunctor.ofEssImageAdjunction`,
  `CategoryTheory.Functor.hasIdempotentCostructure_iff_nonempty_adjunction`,
  `CategoryTheory.CopointedEndofunctor.ofCoreflective`,
  `CategoryTheory.Functor.equivEssImageOfCoreflective`: reflective/coreflective essential-image
  localizations and coreflective essential-image equivalence.
- `CategoryTheory.Adjunction.nonempty_reflective_iff_isIso_counit`,
  `CategoryTheory.Adjunction.nonempty_coreflective_iff_isIso_unit`,
  `CategoryTheory.Adjunction.isIdempotent_tfae`,
  `CategoryTheory.Adjunction.isIso_unit_app_iff_essImage`,
  `CategoryTheory.Adjunction.isIso_counit_app_iff_essImage`,
  `CategoryTheory.Adjunction.essImageEquivalence`: reflectivity/coreflectivity criteria, six-way
  `List.TFAE` characterization of idempotent adjunctions, and Applegate–Tierney equivalence.
- `CategoryTheory.maxOnePointedEndofunctor`, `CategoryTheory.minZeroCopointedEndofunctor`,
  `CategoryTheory.natSuccEndofunctor`: threshold, truncation, and successor endofunctors on `ℕ`
  and `ℤ` separating idempotent structures and costructures.
-/

public section

namespace CategoryTheory

universe v v₁ v₂ u u₁ u₂

section Definitions

variable {C : Type u} [Category.{v} C]

/-- Canonical fully faithful inclusion functor of `F.EssImageSubcategory` into `D`. -/
abbrev Functor.essImageInclusion {D : Type u₁} [Category.{v₁} D] (F : C ⥤ D) :
    F.EssImageSubcategory ⥤ D := F.essImage.ι

/-- A pointed endofunctor `Q = (L, τ)` on `C`, represented canonically as an object of
`Under (𝟭 C)` (an endofunctor `L : C ⥤ C` equipped with `τ : 𝟭 C ⟶ L`). -/
abbrev PointedEndofunctor (C : Type u) [Category.{v} C] :=
  Under (𝟭 C)

namespace PointedEndofunctor

/-- The underlying endofunctor `C ⥤ C` of a pointed endofunctor. -/
abbrev toFunctor (Q : PointedEndofunctor C) : C ⥤ C :=
  Q.right

/-- The pointing natural transformation `𝟭 C ⟶ Q.toFunctor` of a pointed endofunctor. -/
abbrev unit (Q : PointedEndofunctor C) : 𝟭 C ⟶ Q.toFunctor :=
  Q.hom

/-- Construct a pointed endofunctor `(L, τ)` from `L : C ⥤ C` and `τ : 𝟭 C ⟶ L`. -/
abbrev mk (L : C ⥤ C) (τ : 𝟭 C ⟶ L) : PointedEndofunctor C :=
  Under.mk τ

/-- An object `X : C` is `Q`-local if `Q.unit.app X` is an isomorphism in `C`. -/
@[expose] def IsLocal (Q : PointedEndofunctor C) (X : C) : Prop := IsIso (Q.unit.app X)

/-- Characterization of `PointedEndofunctor.IsLocal` as invertibility of `Q.unit.app X`. -/
@[simp, grind =]
lemma isLocal_iff (Q : PointedEndofunctor C) (X : C) : Q.IsLocal X ↔ IsIso (Q.unit.app X) := Iff.rfl

/-- Two isomorphic objects of `C` are simultaneously `Q`-local. -/
theorem isLocal_iff_of_iso (Q : PointedEndofunctor C) {X Y : C} (e : X ≅ Y) :
    Q.IsLocal X ↔ Q.IsLocal Y := NatTrans.isIso_app_iff_of_iso Q.unit e

/-- A pointed endofunctor `Q = (L, τ)` on `C` is idempotent if both `L(τ_X)` and `τ_{L(X)}` are
isomorphisms in `C` for every `X : C`. -/
class IsIdempotent (Q : PointedEndofunctor C) : Prop where
  /-- Every mapped unit component `Q.toFunctor.map (Q.unit.app X)` is an isomorphism. -/
  isIso_map_unit (X : C) : IsIso (Q.toFunctor.map (Q.unit.app X))
  /-- Every unit component `Q.unit.app (Q.toFunctor.obj X)` on an image object is an isomorphism. -/
  isIso_unit_app (X : C) : IsIso (Q.unit.app (Q.toFunctor.obj X))

attribute [instance] IsIdempotent.isIso_map_unit IsIdempotent.isIso_unit_app

/-- Characterization of `PointedEndofunctor.IsIdempotent` via componentwise invertibility of
`Q.toFunctor.map (Q.unit.app X)` and `Q.unit.app (Q.toFunctor.obj X)`. -/
@[grind =] lemma isIdempotent_iff (Q : PointedEndofunctor C) :
    Q.IsIdempotent ↔ (∀ X : C, IsIso (Q.toFunctor.map (Q.unit.app X))) ∧
      (∀ X : C, IsIso (Q.unit.app (Q.toFunctor.obj X))) :=
  ⟨fun h ↦ ⟨h.isIso_map_unit, h.isIso_unit_app⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end PointedEndofunctor

/-- An endofunctor `L : C ⥤ C` admits an idempotent structure if there exists `τ : 𝟭 C ⟶ L` such
that `(L, τ)` is idempotent. -/
@[expose] def Functor.HasIdempotentStructure (L : C ⥤ C) : Prop :=
  ∃ τ : 𝟭 C ⟶ L, (PointedEndofunctor.mk L τ).IsIdempotent

/-- Characterization of `Functor.HasIdempotentStructure` as existence of an idempotent unit
`τ : 𝟭 C ⟶ L`. -/
@[grind =] lemma Functor.hasIdempotentStructure_iff (L : C ⥤ C) :
    L.HasIdempotentStructure ↔ ∃ τ : 𝟭 C ⟶ L, (PointedEndofunctor.mk L τ).IsIdempotent := Iff.rfl

/-- A copointed endofunctor `P = (K, σ)` on `C`, represented canonically as an object of
`Over (𝟭 C)` (an endofunctor `K : C ⥤ C` equipped with `σ : K ⟶ 𝟭 C`). -/
abbrev CopointedEndofunctor (C : Type u) [Category.{v} C] :=
  Over (𝟭 C)

namespace CopointedEndofunctor

/-- The underlying endofunctor `C ⥤ C` of a copointed endofunctor. -/
abbrev toFunctor (P : CopointedEndofunctor C) : C ⥤ C :=
  P.left

/-- The copointing natural transformation `P.toFunctor ⟶ 𝟭 C` of a copointed endofunctor. -/
abbrev counit (P : CopointedEndofunctor C) : P.toFunctor ⟶ 𝟭 C :=
  P.hom

/-- Construct a copointed endofunctor `(K, σ)` from `K : C ⥤ C` and `σ : K ⟶ 𝟭 C`. -/
abbrev mk (K : C ⥤ C) (σ : K ⟶ 𝟭 C) : CopointedEndofunctor C :=
  Over.mk σ

/-- An object `X : C` is `P`-colocal if `P.counit.app X` is an isomorphism in `C`. -/
@[expose] def IsColocal (P : CopointedEndofunctor C) (X : C) : Prop := IsIso (P.counit.app X)

/-- Characterization of `CopointedEndofunctor.IsColocal` as invertibility of `P.counit.app X`. -/
@[simp, grind =] lemma isColocal_iff (P : CopointedEndofunctor C) (X : C) :
    P.IsColocal X ↔ IsIso (P.counit.app X) := Iff.rfl

/-- Two isomorphic objects of `C` are simultaneously `P`-colocal. -/
theorem isColocal_iff_of_iso (P : CopointedEndofunctor C) {X Y : C} (e : X ≅ Y) :
    P.IsColocal X ↔ P.IsColocal Y := NatTrans.isIso_app_iff_of_iso P.counit e

/-- A copointed endofunctor `P = (K, σ)` on `C` is idempotent if both `K(σ_X)` and `σ_{K(X)}` are
isomorphisms in `C` for every `X : C`. -/
class IsIdempotent (P : CopointedEndofunctor C) : Prop where
  /-- Every mapped counit component `P.toFunctor.map (P.counit.app X)` is an isomorphism. -/
  isIso_map_counit (X : C) : IsIso (P.toFunctor.map (P.counit.app X))
  /-- Every counit component `P.counit.app (P.toFunctor.obj X)` on an image object is an
  isomorphism. -/
  isIso_counit_app (X : C) : IsIso (P.counit.app (P.toFunctor.obj X))

attribute [instance] IsIdempotent.isIso_map_counit IsIdempotent.isIso_counit_app

/-- Characterization of `CopointedEndofunctor.IsIdempotent` via componentwise invertibility of
`P.toFunctor.map (P.counit.app X)` and `P.counit.app (P.toFunctor.obj X)`. -/
@[grind =] lemma isIdempotent_iff (P : CopointedEndofunctor C) :
    P.IsIdempotent ↔ (∀ X : C, IsIso (P.toFunctor.map (P.counit.app X))) ∧
      (∀ X : C, IsIso (P.counit.app (P.toFunctor.obj X))) :=
  ⟨fun h ↦ ⟨h.isIso_map_counit, h.isIso_counit_app⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end CopointedEndofunctor

/-- An endofunctor `K : C ⥤ C` admits an idempotent costructure if there exists `σ : K ⟶ 𝟭 C` such
that `(K, σ)` is idempotent. -/
@[expose] def Functor.HasIdempotentCostructure (K : C ⥤ C) : Prop :=
  ∃ σ : K ⟶ 𝟭 C, (CopointedEndofunctor.mk K σ).IsIdempotent

/-- Characterization of `Functor.HasIdempotentCostructure` as existence of an idempotent counit
`σ : K ⟶ 𝟭 C`. -/
@[grind =] lemma Functor.hasIdempotentCostructure_iff (K : C ⥤ C) :
    K.HasIdempotentCostructure ↔ ∃ σ : K ⟶ 𝟭 C, (CopointedEndofunctor.mk K σ).IsIdempotent :=
  Iff.rfl

/-- An adjunction `adj : F ⊣ U` is idempotent if its induced monad `adj.toMonad` is idempotent. -/
class Adjunction.IsIdempotent {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) : Prop where
  /-- The induced monad `adj.toMonad` on `C` is idempotent. -/
  isIdempotent_toMonad : adj.toMonad.IsIdempotent

attribute [instance] Adjunction.IsIdempotent.isIdempotent_toMonad

/-- Characterization of `Adjunction.IsIdempotent` via idempotence of the induced monad
`adj.toMonad`. -/
@[simp, grind =] lemma Adjunction.isIdempotent_iff_toMonad {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    adj.IsIdempotent ↔ adj.toMonad.IsIdempotent :=
  ⟨fun h ↦ h.isIdempotent_toMonad, fun h ↦ ⟨h⟩⟩

end Definitions

section PointedAndCopointedPromotion

variable {C : Type u} [Category.{v} C]

namespace PointedEndofunctor

/-- Every image object `Q.toFunctor.obj X` of `[Q.IsIdempotent]` is `Q`-local. -/
theorem isLocal_obj (Q : PointedEndofunctor C) [Q.IsIdempotent] (X : C) :
    Q.IsLocal (Q.toFunctor.obj X) := inferInstanceAs (IsIso (Q.unit.app (Q.toFunctor.obj X)))

/-- For an idempotent pointed endofunctor `Q = (L, τ)`, naturality and invertibility force
`L(τ_X) = τ_{L(X)}` for every `X : C`. -/
theorem map_unit_eq_unit_app (Q : PointedEndofunctor C) [Q.IsIdempotent] (X : C) :
    Q.toFunctor.map (Q.unit.app X) = Q.unit.app (Q.toFunctor.obj X) := by
  have hnat : Q.unit.app X ≫ Q.unit.app (Q.toFunctor.obj X) =
      Q.unit.app X ≫ Q.toFunctor.map (Q.unit.app X) := by
    simpa using Q.unit.naturality (Q.unit.app X)
  have hL : Q.toFunctor.map (Q.unit.app (Q.toFunctor.obj X)) =
      Q.toFunctor.map (Q.toFunctor.map (Q.unit.app X)) :=
    (cancel_epi (Q.toFunctor.map (Q.unit.app X))).mp (by
      rw [← Q.toFunctor.map_comp, hnat, Q.toFunctor.map_comp])
  apply (cancel_mono (Q.unit.app (Q.toFunctor.obj (Q.toFunctor.obj X)))).mp
  have h1 := Q.unit.naturality (Q.toFunctor.map (Q.unit.app X))
  have h2 := Q.unit.naturality (Q.unit.app (Q.toFunctor.obj X))
  dsimp at h1 h2; rw [h1, ← hL, ← h2]

/-- For `[Q.IsIdempotent]`, `Z : C` lies in `Q.toFunctor.essImage` iff `Q.IsLocal Z`. -/
theorem essImage_iff_isLocal (Q : PointedEndofunctor C) [Q.IsIdempotent] (Z : C) :
    Q.toFunctor.essImage Z ↔ Q.IsLocal Z :=
  ⟨fun ⟨X, ⟨e⟩⟩ ↦ (Q.isLocal_iff_of_iso e).mp (Q.isLocal_obj X),
   fun hZ ↦ let _ := (Q.isLocal_iff Z).mp hZ; ⟨Z, ⟨(asIso (Q.unit.app Z)).symm⟩⟩⟩

/-- Unique monad promotion of `[Q.IsIdempotent]`, with
`μ.app X = inv (Q.unit.app (Q.toFunctor.obj X))`. -/
@[expose] noncomputable def toMonad (Q : PointedEndofunctor C) [Q.IsIdempotent] : Monad C where
  toFunctor := Q.toFunctor
  η := Q.unit
  μ :=
    { app X := inv (Q.unit.app (Q.toFunctor.obj X))
      naturality _ _ f := by
        dsimp; rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        have h := Q.unit.naturality (Q.toFunctor.map f); dsimp at h; exact h.symm }
  assoc X := by
    dsimp
    have hinv : Q.toFunctor.map (inv (Q.unit.app (Q.toFunctor.obj X))) =
        inv (Q.unit.app (Q.toFunctor.obj (Q.toFunctor.obj X))) :=
      IsIso.eq_inv_of_hom_inv_id (by
        rw [← Q.map_unit_eq_unit_app (Q.toFunctor.obj X), ← Q.toFunctor.map_comp,
          IsIso.hom_inv_id, Q.toFunctor.map_id])
    rw [hinv]
  left_unit X := IsIso.hom_inv_id (Q.unit.app (Q.toFunctor.obj X))
  right_unit X := by dsimp; rw [Q.map_unit_eq_unit_app X]; exact IsIso.hom_inv_id _

/-- Explicit characterization of the functor, unit, and multiplication of `Q.toMonad`. -/
lemma toMonad_def (Q : PointedEndofunctor C) [Q.IsIdempotent] :
    (Q.toMonad : C ⥤ C) = Q.toFunctor ∧ Q.toMonad.η = Q.unit ∧
      ∀ X : C, Q.toMonad.μ.app X = inv (Q.unit.app (Q.toFunctor.obj X)) := ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The underlying endofunctor of `Q.toMonad` is `Q.toFunctor`. -/
@[simp, grind =] theorem toMonad_toFunctor (Q : PointedEndofunctor C) [Q.IsIdempotent] :
    (Q.toMonad : C ⥤ C) = Q.toFunctor := rfl

/-- The unit of `Q.toMonad` is `Q.unit`. -/
@[simp, grind =] theorem toMonad_η (Q : PointedEndofunctor C) [Q.IsIdempotent] :
    Q.toMonad.η = Q.unit := rfl

/-- The multiplication component of `Q.toMonad` at `X` is `inv (Q.unit.app (Q.toFunctor.obj X))`. -/
@[simp, grind =] theorem toMonad_μ_app (Q : PointedEndofunctor C) [Q.IsIdempotent] (X : C) :
    Q.toMonad.μ.app X = inv (Q.unit.app (Q.toFunctor.obj X)) := rfl

/-- The monad `Q.toMonad` promoted from `[Q.IsIdempotent]` is idempotent. -/
instance isIdempotent_toMonad (Q : PointedEndofunctor C) [Q.IsIdempotent] :
    Q.toMonad.IsIdempotent :=
  Monad.IsIdempotent.of_isIso_μ_app fun X ↦
    inferInstanceAs (IsIso (inv (Q.unit.app (Q.toFunctor.obj X))))

/-- Any monad multiplication `μ'` on `(Q.toFunctor, Q.unit)` for `[Q.IsIdempotent]` satisfies
`μ'.app X = inv (Q.unit.app (Q.toFunctor.obj X))`. -/
theorem monad_mul_eq_inv_unit_app (Q : PointedEndofunctor C) [Q.IsIdempotent]
    {μ' : Q.toFunctor ⋙ Q.toFunctor ⟶ Q.toFunctor}
    (hleft : ∀ X : C, Q.unit.app (Q.toFunctor.obj X) ≫ μ'.app X = 𝟙 (Q.toFunctor.obj X))
    (X : C) : μ'.app X = inv (Q.unit.app (Q.toFunctor.obj X)) :=
  IsIso.eq_inv_of_hom_inv_id (hleft X)

/-- Uniqueness of monad multiplication on `[Q.IsIdempotent]`: any monad `T` with underlying functor
`Q.toFunctor` and unit `Q.unit` equals `Q.toMonad`. -/
theorem monad_mul_unique (Q : PointedEndofunctor C) [Q.IsIdempotent] (T : Monad C)
    (hF : T.toFunctor = Q.toFunctor) (hη : T.η = Q.unit ≫ eqToHom hF.symm) : T = Q.toMonad := by
  cases T with
  | mk F η μ assoc left_unit right_unit =>
    dsimp at hF hη; subst hF; rw [eqToHom_refl, Category.comp_id] at hη; subst hη
    have hμ : μ = Q.toMonad.μ := by ext X; exact Q.monad_mul_eq_inv_unit_app left_unit X
    cases hμ; rfl

/-- Underlying pointed endofunctor `(T.toFunctor, T.η)` of a monad `T : Monad C`. -/
@[expose] def ofMonad (T : Monad C) : PointedEndofunctor C := PointedEndofunctor.mk T.toFunctor T.η

/-- The underlying endofunctor of `ofMonad T` is `T.toFunctor`. -/
@[simp, grind =] lemma ofMonad_toFunctor (T : Monad C) :
    (ofMonad T).toFunctor = T.toFunctor := rfl

/-- The unit of `ofMonad T` is `T.η`. -/
@[simp, grind =] lemma ofMonad_unit (T : Monad C) :
    (ofMonad T).unit = T.η := rfl

/-- Explicit characterization of the functor and unit of `ofMonad T`. -/
lemma ofMonad_def (T : Monad C) :
    (ofMonad T).toFunctor = T.toFunctor ∧ (ofMonad T).unit = T.η := ⟨rfl, rfl⟩

/-- The underlying pointed endofunctor of `[T.IsIdempotent]` is idempotent. -/
instance isIdempotent_ofMonad (T : Monad C) [T.IsIdempotent] : (ofMonad T).IsIdempotent where
  isIso_map_unit X := inferInstanceAs (IsIso (T.map (T.η.app X)))
  isIso_unit_app X := inferInstanceAs (IsIso (T.η.app (T.obj X)))

/-- Extracting the underlying pointed endofunctor of `Q.toMonad` recovers `Q`. -/
@[simp, grind =] theorem ofMonad_toMonad (Q : PointedEndofunctor C) [Q.IsIdempotent] :
    ofMonad Q.toMonad = Q := rfl

/-- Promoting the underlying pointed endofunctor of an idempotent monad `T` recovers `T`. -/
@[simp, grind =] theorem toMonad_ofMonad (T : Monad C) [T.IsIdempotent] :
    (ofMonad T).toMonad = T := ((ofMonad T).monad_mul_unique T rfl (Category.comp_id _).symm).symm

/-- Canonical bijection `{ Q : PointedEndofunctor C // Q.IsIdempotent } ≃
{ T : Monad C // T.IsIdempotent }`. -/
@[expose] noncomputable def equivIdempotentMonad :
    { Q : PointedEndofunctor C // Q.IsIdempotent } ≃ { T : Monad C // T.IsIdempotent } where
  toFun Q := let _ := Q.property; ⟨Q.val.toMonad, inferInstance⟩
  invFun T := let _ := T.property; ⟨ofMonad T.val, inferInstance⟩
  left_inv _ := Subtype.ext rfl
  right_inv T := by rcases T with ⟨T, _⟩; exact Subtype.ext (toMonad_ofMonad T)

/-- Underlying monad of `equivIdempotentMonad Q`. -/
@[simp, grind =] theorem equivIdempotentMonad_apply_coe
    (Q : { Q : PointedEndofunctor C // Q.IsIdempotent }) :
    (equivIdempotentMonad Q).val = @toMonad C _ Q.val Q.property := rfl

/-- Underlying pointed endofunctor of `equivIdempotentMonad.symm T`. -/
@[simp, grind =] theorem equivIdempotentMonad_symm_apply_coe
    (T : { T : Monad C // T.IsIdempotent }) :
    (equivIdempotentMonad.symm T).val = ofMonad T.val := rfl

end PointedEndofunctor

namespace CopointedEndofunctor

/-- Every image object `P.toFunctor.obj X` of `[P.IsIdempotent]` is `P`-colocal. -/
theorem isColocal_obj (P : CopointedEndofunctor C) [P.IsIdempotent] (X : C) :
    P.IsColocal (P.toFunctor.obj X) := inferInstanceAs (IsIso (P.counit.app (P.toFunctor.obj X)))

/-- For an idempotent copointed endofunctor `P = (K, σ)`, naturality and invertibility force
`K(σ_X) = σ_{K(X)}` for every `X : C`. -/
theorem map_counit_eq_counit_app (P : CopointedEndofunctor C) [P.IsIdempotent] (X : C) :
    P.toFunctor.map (P.counit.app X) = P.counit.app (P.toFunctor.obj X) := by
  have hnat : P.toFunctor.map (P.counit.app X) ≫ P.counit.app X =
      P.counit.app (P.toFunctor.obj X) ≫ P.counit.app X := by simp
  have hK : P.toFunctor.map (P.toFunctor.map (P.counit.app X)) =
      P.toFunctor.map (P.counit.app (P.toFunctor.obj X)) :=
    (cancel_mono (P.toFunctor.map (P.counit.app X))).mp (by
      rw [← P.toFunctor.map_comp, hnat, P.toFunctor.map_comp])
  apply (cancel_epi (P.counit.app (P.toFunctor.obj (P.toFunctor.obj X)))).mp
  have h1 := P.counit.naturality (P.toFunctor.map (P.counit.app X))
  have h2 := P.counit.naturality (P.counit.app (P.toFunctor.obj X))
  dsimp at h1 h2; rw [h1.symm, hK, h2]

/-- For `[P.IsIdempotent]`, `Z : C` lies in `P.toFunctor.essImage` iff `P.IsColocal Z`. -/
theorem essImage_iff_isColocal (P : CopointedEndofunctor C) [P.IsIdempotent] (Z : C) :
    P.toFunctor.essImage Z ↔ P.IsColocal Z :=
  ⟨fun ⟨X, ⟨e⟩⟩ ↦ (P.isColocal_iff_of_iso e).mp (P.isColocal_obj X),
   fun hZ ↦ let _ := (P.isColocal_iff Z).mp hZ; ⟨Z, ⟨asIso (P.counit.app Z)⟩⟩⟩

/-- Unique comonad promotion of `[P.IsIdempotent]`, with
`δ.app X = inv (P.counit.app (P.toFunctor.obj X))`. -/
@[expose] noncomputable def toComonad (P : CopointedEndofunctor C) [P.IsIdempotent] :
    Comonad C where
  toFunctor := P.toFunctor
  ε := P.counit
  δ :=
    { app X := inv (P.counit.app (P.toFunctor.obj X))
      naturality {X Y} f := by
        change P.toFunctor.map f ≫ inv (P.counit.app (P.toFunctor.obj Y)) =
          inv (P.counit.app (P.toFunctor.obj X)) ≫ P.toFunctor.map (P.toFunctor.map f)
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        have h := P.counit.naturality (P.toFunctor.map f); dsimp at h; exact h.symm }
  coassoc X := by
    dsimp
    have hinv : P.toFunctor.map (inv (P.counit.app (P.toFunctor.obj X))) =
        inv (P.counit.app (P.toFunctor.obj (P.toFunctor.obj X))) :=
      IsIso.eq_inv_of_inv_hom_id (by
        rw [← P.map_counit_eq_counit_app (P.toFunctor.obj X), ← P.toFunctor.map_comp,
          IsIso.inv_hom_id, P.toFunctor.map_id])
    rw [hinv]
  left_counit X := IsIso.inv_hom_id (P.counit.app (P.toFunctor.obj X))
  right_counit X := by dsimp; rw [P.map_counit_eq_counit_app X]; exact IsIso.inv_hom_id _

/-- Explicit characterization of the functor, counit, and comultiplication of `P.toComonad`. -/
lemma toComonad_def (P : CopointedEndofunctor C) [P.IsIdempotent] :
    (P.toComonad : C ⥤ C) = P.toFunctor ∧ P.toComonad.ε = P.counit ∧
      ∀ X : C, P.toComonad.δ.app X = inv (P.counit.app (P.toFunctor.obj X)) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The underlying endofunctor of `P.toComonad` is `P.toFunctor`. -/
@[simp, grind =] theorem toComonad_toFunctor (P : CopointedEndofunctor C) [P.IsIdempotent] :
    (P.toComonad : C ⥤ C) = P.toFunctor := rfl

/-- The counit of `P.toComonad` is `P.counit`. -/
@[simp, grind =] theorem toComonad_ε (P : CopointedEndofunctor C) [P.IsIdempotent] :
    P.toComonad.ε = P.counit := rfl

/-- The comultiplication component of `P.toComonad` at `X` is
`inv (P.counit.app (P.toFunctor.obj X))`. -/
@[simp, grind =] theorem toComonad_δ_app (P : CopointedEndofunctor C) [P.IsIdempotent] (X : C) :
    P.toComonad.δ.app X = inv (P.counit.app (P.toFunctor.obj X)) := rfl

/-- The comonad `P.toComonad` promoted from `[P.IsIdempotent]` is idempotent. -/
instance isIdempotent_toComonad (P : CopointedEndofunctor C) [P.IsIdempotent] :
    P.toComonad.IsIdempotent :=
  (Comonad.isIdempotent_iff_forall_isIso_δ_app P.toComonad).mpr fun X ↦
    inferInstanceAs (IsIso (inv (P.counit.app (P.toFunctor.obj X))))

/-- Any comonad comultiplication `δ'` on `(P.toFunctor, P.counit)` for `[P.IsIdempotent]` satisfies
`δ'.app X = inv (P.counit.app (P.toFunctor.obj X))`. -/
theorem comonad_comul_eq_inv_counit_app (P : CopointedEndofunctor C) [P.IsIdempotent]
    {δ' : P.toFunctor ⟶ P.toFunctor ⋙ P.toFunctor}
    (hleft : ∀ X : C, δ'.app X ≫ P.counit.app (P.toFunctor.obj X) = 𝟙 (P.toFunctor.obj X))
    (X : C) : δ'.app X = inv (P.counit.app (P.toFunctor.obj X)) :=
  IsIso.eq_inv_of_inv_hom_id (hleft X)

/-- Uniqueness of comonad comultiplication on `[P.IsIdempotent]`: any comonad `G` with underlying
functor `P.toFunctor` and counit `P.counit` equals `P.toComonad`. -/
theorem comonad_comul_unique (P : CopointedEndofunctor C) [P.IsIdempotent] (G : Comonad C)
    (hF : G.toFunctor = P.toFunctor) (hε : G.ε = eqToHom hF ≫ P.counit) : G = P.toComonad := by
  cases G with
  | mk F ε δ coassoc left_counit right_counit =>
    dsimp at hF hε; subst hF; rw [eqToHom_refl, Category.id_comp] at hε; subst hε
    have hδ : δ = P.toComonad.δ := by ext X; exact P.comonad_comul_eq_inv_counit_app left_counit X
    cases hδ; rfl

/-- Underlying copointed endofunctor `(G.toFunctor, G.ε)` of a comonad `G : Comonad C`. -/
@[expose] def ofComonad (G : Comonad C) : CopointedEndofunctor C :=
  CopointedEndofunctor.mk G.toFunctor G.ε

/-- The underlying endofunctor of `ofComonad G` is `G.toFunctor`. -/
@[simp, grind =] lemma ofComonad_toFunctor (G : Comonad C) :
    (ofComonad G).toFunctor = G.toFunctor := rfl

/-- The counit of `ofComonad G` is `G.ε`. -/
@[simp, grind =] lemma ofComonad_counit (G : Comonad C) :
    (ofComonad G).counit = G.ε := rfl

/-- Explicit characterization of the functor and counit of `ofComonad G`. -/
lemma ofComonad_def (G : Comonad C) :
    (ofComonad G).toFunctor = G.toFunctor ∧ (ofComonad G).counit = G.ε := ⟨rfl, rfl⟩

/-- The underlying copointed endofunctor of `[G.IsIdempotent]` is idempotent. -/
instance isIdempotent_ofComonad (G : Comonad C) [G.IsIdempotent] : (ofComonad G).IsIdempotent where
  isIso_map_counit X := inferInstanceAs (IsIso (G.map (G.ε.app X)))
  isIso_counit_app X := inferInstanceAs (IsIso (G.ε.app (G.obj X)))

/-- Extracting the underlying copointed endofunctor of `P.toComonad` recovers `P`. -/
@[simp, grind =] theorem ofComonad_toComonad (P : CopointedEndofunctor C) [P.IsIdempotent] :
    ofComonad P.toComonad = P := rfl

/-- Promoting the underlying copointed endofunctor of an idempotent comonad `G` recovers `G`. -/
@[simp, grind =] theorem toComonad_ofComonad (G : Comonad C) [G.IsIdempotent] :
    (ofComonad G).toComonad = G :=
  ((ofComonad G).comonad_comul_unique G rfl (Category.id_comp _).symm).symm

/-- Canonical bijection `{ P : CopointedEndofunctor C // P.IsIdempotent } ≃
{ G : Comonad C // G.IsIdempotent }`. -/
@[expose] noncomputable def equivIdempotentComonad :
    { P : CopointedEndofunctor C // P.IsIdempotent } ≃ { G : Comonad C // G.IsIdempotent } where
  toFun P := let _ := P.property; ⟨P.val.toComonad, inferInstance⟩
  invFun G := let _ := G.property; ⟨ofComonad G.val, inferInstance⟩
  left_inv _ := Subtype.ext rfl
  right_inv G := by rcases G with ⟨G, _⟩; exact Subtype.ext (toComonad_ofComonad G)

/-- Underlying comonad of `equivIdempotentComonad P`. -/
@[simp, grind =] theorem equivIdempotentComonad_apply_coe
    (P : { P : CopointedEndofunctor C // P.IsIdempotent }) :
    (equivIdempotentComonad P).val = @toComonad C _ P.val P.property := rfl

/-- Underlying copointed endofunctor of `equivIdempotentComonad.symm G`. -/
@[simp, grind =] theorem equivIdempotentComonad_symm_apply_coe
    (G : { G : Comonad C // G.IsIdempotent }) :
    (equivIdempotentComonad.symm G).val = ofComonad G.val := rfl

end CopointedEndofunctor

end PointedAndCopointedPromotion

section EssentialImageReflections

variable {C : Type u} [Category.{v} C]

namespace PointedEndofunctor

/-- For `[Q.IsIdempotent]` and `Y : Q.toFunctor.EssImageSubcategory`, `Q.unit.app Y.obj` is an
isomorphism in `C`. -/
instance instIsIsoUnitAppEssImage (Q : PointedEndofunctor C) [Q.IsIdempotent]
    (Y : Q.toFunctor.EssImageSubcategory) : IsIso (Q.unit.app Y.obj) :=
  (Q.isLocal_iff Y.obj).mp ((Q.essImage_iff_isLocal Y.obj).mp Y.property)

/-- Every idempotent pointed endofunctor `Q = (L, τ)` induces a reflection adjunction
`L.toEssImage ⊣ L.essImageInclusion` with unit `τ` and counit `(τ_Y)⁻¹`. -/
@[expose] noncomputable def essImageAdjunction (Q : PointedEndofunctor C) [Q.IsIdempotent] :
    Q.toFunctor.toEssImage ⊣ Q.toFunctor.essImageInclusion :=
  Adjunction.mkOfUnitCounit
    { unit := Q.unit ≫ Q.toFunctor.toEssImageCompι.inv
      counit :=
        { app Y := ObjectProperty.homMk (inv (Q.unit.app Y.obj))
          naturality _ _ f := by
            ext; dsimp [Functor.toEssImage]; rw [IsIso.comp_inv_eq, Category.assoc]
            have hnat := Q.unit.naturality f.hom; dsimp at hnat
            rw [hnat, IsIso.inv_hom_id_assoc] }
      left_triangle := by
        ext X; dsimp [Functor.toEssImage, Functor.toEssImageCompι, ObjectProperty.liftCompιIso]
        rw [Category.comp_id, Category.id_comp, Q.map_unit_eq_unit_app X]
        exact IsIso.hom_inv_id _
      right_triangle := by
        ext Y; dsimp [Functor.toEssImage, Functor.toEssImageCompι, ObjectProperty.liftCompιIso]
        rw [Category.id_comp, Category.comp_id]; exact IsIso.hom_inv_id _ }

/-- Unit component of `Q.essImageAdjunction` at `X` equals `Q.unit.app X`. -/
@[simp, grind =] theorem essImageAdjunction_unit_app (Q : PointedEndofunctor C) [Q.IsIdempotent]
    (X : C) : Q.essImageAdjunction.unit.app X = Q.unit.app X := by
  dsimp [essImageAdjunction, Functor.toEssImage, Functor.toEssImageCompι,
    ObjectProperty.liftCompιIso]
  exact Category.comp_id (Q.unit.app X)

/-- Underlying morphism of the counit component of `Q.essImageAdjunction` at `Y`. -/
@[simp, grind =] theorem essImageAdjunction_counit_app_hom (Q : PointedEndofunctor C)
    [Q.IsIdempotent] (Y : Q.toFunctor.EssImageSubcategory) :
    (Q.essImageAdjunction.counit.app Y).hom = inv (Q.unit.app Y.obj) := rfl

/-- The essential-image inclusion `Q.toFunctor.essImageInclusion` of `[Q.IsIdempotent]` is
reflective (`CategoryTheory.Reflective`). -/
noncomputable instance instReflectiveEssImageInclusion (Q : PointedEndofunctor C)
    [Q.IsIdempotent] :
    Reflective Q.toFunctor.essImageInclusion := ⟨Q.toFunctor.toEssImage, Q.essImageAdjunction⟩

/-- Pointed endofunctor structure `(L, η)` induced by `adj : L.toEssImage ⊣ L.essImageInclusion`. -/
@[expose] def ofEssImageAdjunction {L : C ⥤ C} (adj : L.toEssImage ⊣ L.essImageInclusion) :
    PointedEndofunctor C := PointedEndofunctor.mk L (adj.unit ≫ L.toEssImageCompι.hom)

/-- The underlying endofunctor of `ofEssImageAdjunction adj` is `L`. -/
@[simp, grind =] lemma ofEssImageAdjunction_toFunctor {L : C ⥤ C}
    (adj : L.toEssImage ⊣ L.essImageInclusion) :
    (ofEssImageAdjunction adj).toFunctor = L := rfl

/-- The unit of `ofEssImageAdjunction adj` is `adj.unit ≫ L.toEssImageCompι.hom`. -/
@[simp, grind =] lemma ofEssImageAdjunction_unit {L : C ⥤ C}
    (adj : L.toEssImage ⊣ L.essImageInclusion) :
    (ofEssImageAdjunction adj).unit = adj.unit ≫ L.toEssImageCompι.hom := rfl

/-- Explicit characterization of the functor and unit of `ofEssImageAdjunction adj`. -/
lemma ofEssImageAdjunction_def {L : C ⥤ C} (adj : L.toEssImage ⊣ L.essImageInclusion) :
    (ofEssImageAdjunction adj).toFunctor = L ∧
      (ofEssImageAdjunction adj).unit = adj.unit ≫ L.toEssImageCompι.hom := ⟨rfl, rfl⟩

/-- Any adjunction `adj : L.toEssImage ⊣ L.essImageInclusion` equips `L` with an idempotent pointed
endofunctor structure. -/
instance isIdempotent_ofEssImageAdjunction {L : C ⥤ C}
    (adj : L.toEssImage ⊣ L.essImageInclusion) : (ofEssImageAdjunction adj).IsIdempotent where
  isIso_map_unit X := by
    dsimp [ofEssImageAdjunction, Functor.toEssImage, Functor.toEssImageCompι,
      ObjectProperty.liftCompιIso]
    rw [Category.comp_id]
    exact inferInstanceAs (IsIso (L.essImageInclusion.map (L.toEssImage.map (adj.unit.app X))))
  isIso_unit_app X := by
    dsimp [ofEssImageAdjunction, Functor.toEssImage, Functor.toEssImageCompι,
      ObjectProperty.liftCompιIso]
    rw [Category.comp_id]
    exact inferInstanceAs (IsIso (adj.unit.app (L.essImageInclusion.obj (L.toEssImage.obj X))))

/-- Pointed endofunctor `(reflector i ⋙ i, η)` induced on `C` by `[Reflective i]`. -/
@[expose] noncomputable def ofReflective {D : Type u₁} [Category.{v₁} D] (i : D ⥤ C)
    [Reflective i] :
    PointedEndofunctor C := PointedEndofunctor.mk (reflector i ⋙ i) (reflectorAdjunction i).unit

/-- The underlying endofunctor of `ofReflective i` is `reflector i ⋙ i`. -/
@[simp, grind =] lemma ofReflective_toFunctor {D : Type u₁} [Category.{v₁} D] (i : D ⥤ C)
    [Reflective i] : (ofReflective i).toFunctor = reflector i ⋙ i := rfl

/-- The unit of `ofReflective i` is `(reflectorAdjunction i).unit`. -/
@[simp, grind =] lemma ofReflective_unit {D : Type u₁} [Category.{v₁} D] (i : D ⥤ C)
    [Reflective i] : (ofReflective i).unit = (reflectorAdjunction i).unit := rfl

/-- Explicit characterization of the functor and unit of `ofReflective i`. -/
lemma ofReflective_def {D : Type u₁} [Category.{v₁} D] (i : D ⥤ C) [Reflective i] :
    (ofReflective i).toFunctor = reflector i ⋙ i ∧
      (ofReflective i).unit = (reflectorAdjunction i).unit := ⟨rfl, rfl⟩

/-- `PointedEndofunctor.ofReflective i` is idempotent for `[Reflective i]`. -/
instance isIdempotent_ofReflective {D : Type u₁} [Category.{v₁} D] (i : D ⥤ C) [Reflective i] :
    (ofReflective i).IsIdempotent :=
  PointedEndofunctor.isIdempotent_ofMonad (reflectorAdjunction i).toMonad

end PointedEndofunctor

/-- An endofunctor `L : C ⥤ C` admits an idempotent pointed structure if and only if
`L.toEssImage` is left adjoint to `L.essImageInclusion`. -/
theorem Functor.hasIdempotentStructure_iff_nonempty_adjunction (L : C ⥤ C) :
    L.HasIdempotentStructure ↔ Nonempty (L.toEssImage ⊣ L.essImageInclusion) :=
  ⟨fun ⟨τ, hQ⟩ ↦ let _ := hQ; ⟨(PointedEndofunctor.mk L τ).essImageAdjunction⟩,
   fun ⟨adj⟩ ↦ ⟨_, PointedEndofunctor.isIdempotent_ofEssImageAdjunction adj⟩⟩

namespace CopointedEndofunctor

/-- For `[P.IsIdempotent]` and `Y : P.toFunctor.EssImageSubcategory`, `P.counit.app Y.obj` is an
isomorphism in `C`. -/
instance instIsIsoCounitAppEssImage (P : CopointedEndofunctor C) [P.IsIdempotent]
    (Y : P.toFunctor.EssImageSubcategory) : IsIso (P.counit.app Y.obj) :=
  (P.isColocal_iff Y.obj).mp ((P.essImage_iff_isColocal Y.obj).mp Y.property)

/-- Every idempotent copointed endofunctor `P = (K, σ)` induces a coreflection adjunction
`K.essImageInclusion ⊣ K.toEssImage` with unit `(σ_Y)⁻¹` and counit `σ`. -/
@[expose] noncomputable def essImageAdjunction (P : CopointedEndofunctor C) [P.IsIdempotent] :
    P.toFunctor.essImageInclusion ⊣ P.toFunctor.toEssImage :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app Y := ObjectProperty.homMk (inv (P.counit.app Y.obj))
          naturality _ _ f := by
            ext; dsimp [Functor.toEssImage]; rw [IsIso.comp_inv_eq, Category.assoc]
            have hnat := P.counit.naturality f.hom; dsimp at hnat
            rw [hnat, IsIso.inv_hom_id_assoc] }
      counit := P.toFunctor.toEssImageCompι.hom ≫ P.counit
      left_triangle := by
        ext Y; dsimp [Functor.toEssImage, Functor.toEssImageCompι, ObjectProperty.liftCompιIso]
        rw [Category.id_comp, Category.id_comp]; exact IsIso.inv_hom_id _
      right_triangle := by
        ext X; dsimp [Functor.toEssImage, Functor.toEssImageCompι, ObjectProperty.liftCompιIso]
        rw [Category.id_comp, Category.id_comp, P.map_counit_eq_counit_app X]
        exact IsIso.inv_hom_id _ }

/-- Underlying morphism of the unit component of `P.essImageAdjunction` at `Y`. -/
@[simp, grind =] theorem essImageAdjunction_unit_app_hom (P : CopointedEndofunctor C)
    [P.IsIdempotent] (Y : P.toFunctor.EssImageSubcategory) :
    (P.essImageAdjunction.unit.app Y).hom = inv (P.counit.app Y.obj) := rfl

/-- Counit component of `P.essImageAdjunction` at `X` equals `P.counit.app X`. -/
@[simp, grind =] theorem essImageAdjunction_counit_app (P : CopointedEndofunctor C) [P.IsIdempotent]
    (X : C) : P.essImageAdjunction.counit.app X = P.counit.app X := by
  dsimp [essImageAdjunction, Functor.toEssImage, Functor.toEssImageCompι,
    ObjectProperty.liftCompιIso]
  exact Category.id_comp (P.counit.app X)

/-- The essential-image inclusion `P.toFunctor.essImageInclusion` of `[P.IsIdempotent]` is
coreflective (`CategoryTheory.Coreflective`). -/
noncomputable instance instCoreflectiveEssImageInclusion (P : CopointedEndofunctor C)
    [P.IsIdempotent] : Coreflective P.toFunctor.essImageInclusion :=
  ⟨P.toFunctor.toEssImage, P.essImageAdjunction⟩

/-- Copointed endofunctor structure `(K, ε)` induced by
`adj : K.essImageInclusion ⊣ K.toEssImage`. -/
@[expose] def ofEssImageAdjunction {K : C ⥤ C} (adj : K.essImageInclusion ⊣ K.toEssImage) :
    CopointedEndofunctor C := CopointedEndofunctor.mk K (K.toEssImageCompι.hom ≫ adj.counit)

/-- The underlying endofunctor of `ofEssImageAdjunction adj` is `K`. -/
@[simp, grind =] lemma ofEssImageAdjunction_toFunctor {K : C ⥤ C}
    (adj : K.essImageInclusion ⊣ K.toEssImage) :
    (ofEssImageAdjunction adj).toFunctor = K := rfl

/-- The counit of `ofEssImageAdjunction adj` is `K.toEssImageCompι.hom ≫ adj.counit`. -/
@[simp, grind =] lemma ofEssImageAdjunction_counit {K : C ⥤ C}
    (adj : K.essImageInclusion ⊣ K.toEssImage) :
    (ofEssImageAdjunction adj).counit = K.toEssImageCompι.hom ≫ adj.counit := rfl

/-- Explicit characterization of the functor and counit of `ofEssImageAdjunction adj`. -/
lemma ofEssImageAdjunction_def {K : C ⥤ C} (adj : K.essImageInclusion ⊣ K.toEssImage) :
    (ofEssImageAdjunction adj).toFunctor = K ∧
      (ofEssImageAdjunction adj).counit = K.toEssImageCompι.hom ≫ adj.counit := ⟨rfl, rfl⟩

/-- Any adjunction `adj : K.essImageInclusion ⊣ K.toEssImage` equips `K` with an idempotent
copointed endofunctor structure. -/
instance isIdempotent_ofEssImageAdjunction {K : C ⥤ C}
    (adj : K.essImageInclusion ⊣ K.toEssImage) : (ofEssImageAdjunction adj).IsIdempotent where
  isIso_map_counit X := by
    dsimp [ofEssImageAdjunction, Functor.toEssImage, Functor.toEssImageCompι,
      ObjectProperty.liftCompιIso]
    rw [Category.id_comp]
    exact inferInstanceAs (IsIso (K.essImageInclusion.map (K.toEssImage.map (adj.counit.app X))))
  isIso_counit_app X := by
    dsimp [ofEssImageAdjunction, Functor.toEssImage, Functor.toEssImageCompι,
      ObjectProperty.liftCompιIso]
    rw [Category.id_comp]
    exact inferInstanceAs (IsIso (adj.counit.app (K.essImageInclusion.obj (K.toEssImage.obj X))))

/-- Copointed endofunctor `(coreflector j ⋙ j, ε)` induced on `D` by `[Coreflective j]`. -/
@[expose] noncomputable def ofCoreflective {D : Type u₁} [Category.{v₁} D] (j : C ⥤ D)
    [Coreflective j] : CopointedEndofunctor D :=
  CopointedEndofunctor.mk (coreflector j ⋙ j) (coreflectorAdjunction j).counit

/-- The underlying endofunctor of `ofCoreflective j` is `coreflector j ⋙ j`. -/
@[simp, grind =] lemma ofCoreflective_toFunctor {D : Type u₁} [Category.{v₁} D] (j : C ⥤ D)
    [Coreflective j] : (ofCoreflective j).toFunctor = coreflector j ⋙ j := rfl

/-- The counit of `ofCoreflective j` is `(coreflectorAdjunction j).counit`. -/
@[simp, grind =] lemma ofCoreflective_counit {D : Type u₁} [Category.{v₁} D] (j : C ⥤ D)
    [Coreflective j] : (ofCoreflective j).counit = (coreflectorAdjunction j).counit := rfl

/-- Explicit characterization of the functor and counit of `ofCoreflective j`. -/
lemma ofCoreflective_def {D : Type u₁} [Category.{v₁} D] (j : C ⥤ D) [Coreflective j] :
    (ofCoreflective j).toFunctor = coreflector j ⋙ j ∧
      (ofCoreflective j).counit = (coreflectorAdjunction j).counit := ⟨rfl, rfl⟩

/-- `CopointedEndofunctor.ofCoreflective j` is idempotent for `[Coreflective j]`. -/
instance isIdempotent_ofCoreflective {D : Type u₁} [Category.{v₁} D] (j : C ⥤ D) [Coreflective j] :
    (ofCoreflective j).IsIdempotent :=
  CopointedEndofunctor.isIdempotent_ofComonad (coreflectorAdjunction j).toComonad

end CopointedEndofunctor

/-- An endofunctor `K : C ⥤ C` admits an idempotent copointed structure if and only if
`K.essImageInclusion` is left adjoint to `K.toEssImage`. -/
theorem Functor.hasIdempotentCostructure_iff_nonempty_adjunction (K : C ⥤ C) :
    K.HasIdempotentCostructure ↔ Nonempty (K.essImageInclusion ⊣ K.toEssImage) :=
  ⟨fun ⟨σ, hP⟩ ↦ let _ := hP; ⟨(CopointedEndofunctor.mk K σ).essImageAdjunction⟩,
   fun ⟨adj⟩ ↦ ⟨_, CopointedEndofunctor.isIdempotent_ofEssImageAdjunction adj⟩⟩

/-- For any `X : j.EssImageSubcategory` of `[Coreflective j]`,
`(coreflectorAdjunction j).counit.app X.obj` is an isomorphism in `D`. -/
instance instIsIsoCounitAppEssImageOfCoreflective {D : Type u₁} [Category.{v₁} D] (j : C ⥤ D)
    [Coreflective j] (X : j.EssImageSubcategory) :
    IsIso ((coreflectorAdjunction j).counit.app X.obj) :=
  Functor.essImage.counit_isIso X.property

attribute [local simp 900] ObjectProperty.ι_map in
attribute [local ext] Functor.essImage_ext in
/-- A coreflective functor `j : C ⥤ D` restricts to `C ≌ j.EssImageSubcategory` with forward
functor `j.toEssImage` and quasi-inverse `j.essImageInclusion ⋙ coreflector j`. -/
@[expose, simps] noncomputable def Functor.equivEssImageOfCoreflective
    {D : Type u₁} [Category.{v₁} D] (j : C ⥤ D) [Coreflective j] : C ≌ j.EssImageSubcategory where
  functor := j.toEssImage
  inverse := j.essImageInclusion ⋙ coreflector j
  unitIso := asIso (coreflectorAdjunction j).unit
  counitIso := Functor.fullyFaithfulCancelRight j.essImageInclusion <|
    NatIso.ofComponents (fun X ↦ asIso ((coreflectorAdjunction j).counit.app X.obj))

end EssentialImageReflections

section IdempotentAdjunctions

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F : C ⥤ D} {U : D ⥤ C}

namespace Adjunction

/-- Given `adj : F ⊣ U`, `U` admits a `Reflective` structure iff every `adj.counit.app Y` is an
isomorphism in `D`. -/
theorem nonempty_reflective_iff_isIso_counit (adj : F ⊣ U) :
    Nonempty (Reflective U) ↔ ∀ Y : D, IsIso (adj.counit.app Y) := by
  refine ⟨fun ⟨hR⟩ Y ↦ ?_, fun h ↦ ?_⟩
  · have := hR.toFull; have := hR.toFaithful; infer_instance
  · have : IsIso adj.counit := NatIso.isIso_of_isIso_app adj.counit
    have hFF := adj.fullyFaithfulROfIsIsoCounit
    have := hFF.full; have := hFF.faithful; exact ⟨{ L := F, adj := adj }⟩

/-- Given `adj : F ⊣ U`, `F` admits a `Coreflective` structure iff every `adj.unit.app X` is an
isomorphism in `C`. -/
theorem nonempty_coreflective_iff_isIso_unit (adj : F ⊣ U) :
    Nonempty (Coreflective F) ↔ ∀ X : C, IsIso (adj.unit.app X) := by
  refine ⟨fun ⟨hC⟩ X ↦ ?_, fun h ↦ ?_⟩
  · have := hC.toFull; have := hC.toFaithful; infer_instance
  · have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
    have hFF := adj.fullyFaithfulLOfIsIsoUnit
    have := hFF.full; have := hFF.faithful; exact ⟨{ R := U, adj := adj }⟩

/-- Six-way equivalence characterizing idempotence of an adjunction `adj : F ⊣ U` via:
(1) `adj.IsIdempotent`, (2) `adj.toComonad.IsIdempotent`,
(3) `∀ Y, IsIso (U.map (adj.counit.app Y))`, (4) `∀ X, IsIso (F.map (adj.unit.app X))`,
(5) `∀ X, IsIso (adj.counit.app (F.obj X))`, and (6) `∀ Y, IsIso (adj.unit.app (U.obj Y))`. -/
theorem isIdempotent_tfae (adj : F ⊣ U) :
    List.TFAE
      [adj.IsIdempotent, adj.toComonad.IsIdempotent,
       ∀ Y : D, IsIso (U.map (adj.counit.app Y)), ∀ X : C, IsIso (F.map (adj.unit.app X)),
       ∀ X : C, IsIso (adj.counit.app (F.obj X)), ∀ Y : D, IsIso (adj.unit.app (U.obj Y))] := by
  tfae_have 1 → 6 := fun h Y ↦ by
    have := h.isIdempotent_toMonad
    exact inferInstanceAs (IsIso (adj.toMonad.η.app ((Monad.comparison adj).obj Y).A))
  tfae_have 6 → 3 := fun h Y ↦ by
    have := h Y; exact isIso_of_hom_comp_eq_id _ (adj.right_triangle_components Y)
  tfae_have 3 → 6 := fun h Y ↦ by
    have := h Y; exact isIso_of_comp_hom_eq_id _ (adj.right_triangle_components Y)
  tfae_have 6 → 2 := fun h ↦
    (Comonad.isIdempotent_iff_forall_isIso_δ_app adj.toComonad).mpr fun Y ↦ by
      have := h Y; exact inferInstanceAs (IsIso (F.map (adj.unit.app (U.obj Y))))
  tfae_have 2 → 5 := fun h X ↦
    inferInstanceAs (IsIso (adj.toComonad.ε.app ((Comonad.comparison adj).obj X).A))
  tfae_have 5 → 4 := fun h X ↦ by
    have := h X; exact isIso_of_comp_hom_eq_id _ (adj.left_triangle_components X)
  tfae_have 4 → 5 := fun h X ↦ by
    have := h X; exact isIso_of_hom_comp_eq_id _ (adj.left_triangle_components X)
  tfae_have 5 → 1 := fun h ↦
    ⟨Monad.IsIdempotent.of_isIso_μ_app fun X ↦ by
      have := h X; exact inferInstanceAs (IsIso (U.map (adj.counit.app (F.obj X))))⟩
  tfae_finish

/-- `adj : F ⊣ U` is idempotent iff `adj.toComonad` is idempotent. -/
theorem isIdempotent_iff_toComonad (adj : F ⊣ U) :
    adj.IsIdempotent ↔ adj.toComonad.IsIdempotent := (adj.isIdempotent_tfae).out 1 2

/-- For `[adj.IsIdempotent]`, `adj.toComonad` is idempotent. -/
instance instIsIdempotentToComonad (adj : F ⊣ U) [adj.IsIdempotent] :
    adj.toComonad.IsIdempotent := adj.isIdempotent_iff_toComonad.mp inferInstance

/-- `adj : F ⊣ U` is idempotent iff `U.map (adj.counit.app Y)` is an isomorphism for all `Y : D`. -/
theorem isIdempotent_iff_isIso_map_counit (adj : F ⊣ U) :
    adj.IsIdempotent ↔ ∀ Y : D, IsIso (U.map (adj.counit.app Y)) := (adj.isIdempotent_tfae).out 1 3

/-- `adj : F ⊣ U` is idempotent iff `F.map (adj.unit.app X)` is an isomorphism for all `X : C`. -/
theorem isIdempotent_iff_isIso_map_unit (adj : F ⊣ U) :
    adj.IsIdempotent ↔ ∀ X : C, IsIso (F.map (adj.unit.app X)) := (adj.isIdempotent_tfae).out 1 4

/-- `adj : F ⊣ U` is idempotent iff `adj.counit.app (F.obj X)` is an isomorphism for all `X : C`. -/
theorem isIdempotent_iff_isIso_counit_app (adj : F ⊣ U) :
    adj.IsIdempotent ↔ ∀ X : C, IsIso (adj.counit.app (F.obj X)) := (adj.isIdempotent_tfae).out 1 5

/-- `adj : F ⊣ U` is idempotent iff `adj.unit.app (U.obj Y)` is an isomorphism for all `Y : D`. -/
theorem isIdempotent_iff_isIso_unit_app (adj : F ⊣ U) :
    adj.IsIdempotent ↔ ∀ Y : D, IsIso (adj.unit.app (U.obj Y)) := (adj.isIdempotent_tfae).out 1 6

/-- For `[adj.IsIdempotent]`, `U.map (adj.counit.app Y)` is an isomorphism for every `Y : D`. -/
instance instIsIsoMapCounitOfIsIdempotent (adj : F ⊣ U) [adj.IsIdempotent] (Y : D) :
    IsIso (U.map (adj.counit.app Y)) := adj.isIdempotent_iff_isIso_map_counit.mp inferInstance Y

/-- For `[adj.IsIdempotent]`, `F.map (adj.unit.app X)` is an isomorphism for every `X : C`. -/
instance instIsIsoMapUnitOfIsIdempotent (adj : F ⊣ U) [adj.IsIdempotent] (X : C) :
    IsIso (F.map (adj.unit.app X)) := adj.isIdempotent_iff_isIso_map_unit.mp inferInstance X

/-- For `[adj.IsIdempotent]`, `adj.counit.app (F.obj X)` is an isomorphism for every `X : C`. -/
instance instIsIsoCounitAppObjOfIsIdempotent (adj : F ⊣ U) [adj.IsIdempotent] (X : C) :
    IsIso (adj.counit.app (F.obj X)) := adj.isIdempotent_iff_isIso_counit_app.mp inferInstance X

/-- For `[adj.IsIdempotent]`, `adj.unit.app (U.obj Y)` is an isomorphism for every `Y : D`. -/
instance instIsIsoUnitAppObjOfIsIdempotent (adj : F ⊣ U) [adj.IsIdempotent] (Y : D) :
    IsIso (adj.unit.app (U.obj Y)) := adj.isIdempotent_iff_isIso_unit_app.mp inferInstance Y

/-- Any adjunction `adj : F ⊣ U` with invertible counit `adj.counit` is idempotent. -/
theorem isIdempotent_of_isIso_counit (adj : F ⊣ U) [IsIso adj.counit] : adj.IsIdempotent :=
  ⟨adj.isIdempotent_toMonad_of_isIso_counit⟩

/-- Any adjunction `adj : F ⊣ U` with invertible unit `adj.unit` is idempotent. -/
theorem isIdempotent_of_isIso_unit (adj : F ⊣ U) [IsIso adj.unit] : adj.IsIdempotent :=
  adj.isIdempotent_iff_toComonad.mpr adj.isIdempotent_toComonad_of_isIso_unit

/-- Every adjunction `adj : F ⊣ U` with reflective right adjoint `U` is idempotent. -/
theorem isIdempotent_of_reflective (adj : F ⊣ U) [Reflective U] : adj.IsIdempotent :=
  ⟨adj.isIdempotent_toMonad⟩

/-- Every adjunction `adj : F ⊣ U` with coreflective left adjoint `F` is idempotent. -/
theorem isIdempotent_of_coreflective (adj : F ⊣ U) [Coreflective F] : adj.IsIdempotent :=
  adj.isIdempotent_of_isIso_unit

/-- `reflectorAdjunction i` is idempotent for `[Reflective i]`. -/
instance instIsIdempotentReflectorAdjunction (i : D ⥤ C) [Reflective i] :
    (reflectorAdjunction i).IsIdempotent := (reflectorAdjunction i).isIdempotent_of_reflective

/-- `coreflectorAdjunction j` is idempotent for `[Coreflective j]`. -/
instance instIsIdempotentCoreflectorAdjunction (j : C ⥤ D) [Coreflective j] :
    (coreflectorAdjunction j).IsIdempotent := (coreflectorAdjunction j).isIdempotent_of_coreflective

/-- **Applegate–Tierney unit fixed-image characterization**: for an idempotent adjunction
`adj : F ⊣ U`, `IsIso (adj.unit.app X)` holds if and only if `X` lies in `U.essImage`. -/
theorem isIso_unit_app_iff_essImage (adj : F ⊣ U) (h : adj.IsIdempotent) (X : C) :
    IsIso (adj.unit.app X) ↔ U.essImage X := by
  let _ := h
  exact ⟨fun _ ↦ ⟨F.obj X, ⟨(asIso (adj.unit.app X)).symm⟩⟩,
    fun ⟨_, ⟨e⟩⟩ ↦ (NatTrans.isIso_app_iff_of_iso adj.unit e).mp inferInstance⟩

/-- **Applegate–Tierney counit fixed-image characterization**: for an idempotent adjunction
`adj : F ⊣ U`, `IsIso (adj.counit.app Y)` holds if and only if `Y` lies in `F.essImage`. -/
theorem isIso_counit_app_iff_essImage (adj : F ⊣ U) (h : adj.IsIdempotent) (Y : D) :
    IsIso (adj.counit.app Y) ↔ F.essImage Y := by
  let _ := h
  exact ⟨fun _ ↦ ⟨U.obj Y, ⟨asIso (adj.counit.app Y)⟩⟩,
    fun ⟨_, ⟨e⟩⟩ ↦ (NatTrans.isIso_app_iff_of_iso adj.counit e).mp inferInstance⟩

/-- **Applegate–Tierney fixed essential-image equivalence**: for any idempotent adjunction
`adj : F ⊣ U`, restricting `F` and `U` yields `U.EssImageSubcategory ≌ F.EssImageSubcategory`. -/
@[expose] noncomputable def essImageEquivalence (adj : F ⊣ U) (h : adj.IsIdempotent) :
    U.EssImageSubcategory ≌ F.EssImageSubcategory where
  functor := F.essImage.lift (U.essImageInclusion ⋙ F) (fun X ↦ Functor.obj_mem_essImage F X.obj)
  inverse := U.essImage.lift (F.essImageInclusion ⋙ U) (fun Y ↦ Functor.obj_mem_essImage U Y.obj)
  unitIso := NatIso.ofComponents
    (fun X ↦ U.essImage.isoMk
      (@asIso C _ X.obj (U.obj (F.obj X.obj)) (adj.unit.app X.obj)
        ((adj.isIso_unit_app_iff_essImage h X.obj).mpr X.property)))
    (fun f ↦ by ext; exact adj.unit.naturality f.hom)
  counitIso := NatIso.ofComponents
    (fun Y ↦ F.essImage.isoMk
      (@asIso D _ (F.obj (U.obj Y.obj)) Y.obj (adj.counit.app Y.obj)
        ((adj.isIso_counit_app_iff_essImage h Y.obj).mpr Y.property)))
    (fun g ↦ by ext; exact adj.counit.naturality g.hom)
  functor_unitIso_comp X := by ext; exact adj.left_triangle_components X.obj

/-- Object action of the forward functor of `adj.essImageEquivalence h`. -/
@[simp, grind =] theorem essImageEquivalence_functor_obj_obj (adj : F ⊣ U) (h : adj.IsIdempotent)
    (X : U.EssImageSubcategory) :
    ((adj.essImageEquivalence h).functor.obj X).obj = F.obj X.obj := rfl

/-- Morphism action of the forward functor of `adj.essImageEquivalence h`. -/
@[simp, grind =] theorem essImageEquivalence_functor_map_hom (adj : F ⊣ U) (h : adj.IsIdempotent)
    {X₁ X₂ : U.EssImageSubcategory} (f : X₁ ⟶ X₂) :
    ((adj.essImageEquivalence h).functor.map f).hom = F.map f.hom := rfl

/-- Object action of the inverse functor of `adj.essImageEquivalence h`. -/
@[simp, grind =] theorem essImageEquivalence_inverse_obj_obj (adj : F ⊣ U) (h : adj.IsIdempotent)
    (Y : F.EssImageSubcategory) :
    ((adj.essImageEquivalence h).inverse.obj Y).obj = U.obj Y.obj := rfl

/-- Morphism action of the inverse functor of `adj.essImageEquivalence h`. -/
@[simp, grind =] theorem essImageEquivalence_inverse_map_hom (adj : F ⊣ U) (h : adj.IsIdempotent)
    {Y₁ Y₂ : F.EssImageSubcategory} (g : Y₁ ⟶ Y₂) :
    ((adj.essImageEquivalence h).inverse.map g).hom = U.map g.hom := rfl

/-- Underlying morphism of the unit component of `adj.essImageEquivalence h`. -/
@[simp, grind =] theorem essImageEquivalence_unitIso_hom_app_hom (adj : F ⊣ U)
    (h : adj.IsIdempotent) (X : U.EssImageSubcategory) :
    ((adj.essImageEquivalence h).unitIso.hom.app X).hom = adj.unit.app X.obj := rfl

/-- Underlying morphism of the counit component of `adj.essImageEquivalence h`. -/
@[simp, grind =] theorem essImageEquivalence_counitIso_hom_app_hom (adj : F ⊣ U)
    (h : adj.IsIdempotent) (Y : F.EssImageSubcategory) :
    ((adj.essImageEquivalence h).counitIso.hom.app Y).hom = adj.counit.app Y.obj := rfl

end Adjunction

end IdempotentAdjunctions

section OrderCategoryWitnesses

/-- The threshold endofunctor `n ↦ max n 1` on `(ℕ, ≤)` viewed as a preorder category. -/
@[expose] def maxOneEndofunctor : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n ↦ max n 1) (fun _ _ h ↦ sup_le_sup_right h 1)

/-- Object action of `maxOneEndofunctor` at `n : ℕ`. -/
@[simp, grind =] lemma maxOneEndofunctor_obj (n : ℕ) : maxOneEndofunctor.obj n = max n 1 := rfl

/-- The pointed endofunctor `(n ↦ max n 1, n ≤ max n 1)` on `(ℕ, ≤)`. -/
@[expose] def maxOnePointedEndofunctor : PointedEndofunctor ℕ :=
  PointedEndofunctor.mk maxOneEndofunctor { app n := homOfLE (le_max_left n 1) }

/-- The underlying endofunctor of `maxOnePointedEndofunctor` is `maxOneEndofunctor`. -/
@[simp, grind =] lemma maxOnePointedEndofunctor_toFunctor :
    maxOnePointedEndofunctor.toFunctor = maxOneEndofunctor := rfl

/-- Unit component of `maxOnePointedEndofunctor` at `n : ℕ`. -/
@[simp, grind =] lemma maxOnePointedEndofunctor_unit_app (n : ℕ) :
    maxOnePointedEndofunctor.unit.app n = homOfLE (le_max_left n 1) := rfl

/-- Explicit characterization of the functor and unit of `maxOnePointedEndofunctor`. -/
lemma maxOnePointedEndofunctor_def :
    maxOnePointedEndofunctor.toFunctor = maxOneEndofunctor ∧
      ∀ n : ℕ, maxOnePointedEndofunctor.unit.app n = homOfLE (le_max_left n 1) := ⟨rfl, fun _ ↦ rfl⟩

/-- The underlying endofunctor of `maxOnePointedEndofunctor` on `ℕ` is distinct from `𝟭 ℕ`. -/
theorem maxOnePointedEndofunctor_toFunctor_ne_id : maxOnePointedEndofunctor.toFunctor ≠ 𝟭 ℕ := by
  intro h; have h0 : max 0 1 = 0 := congrArg (fun F : ℕ ⥤ ℕ ↦ F.obj 0) h; omega

/-- `maxOnePointedEndofunctor` on `ℕ` is an idempotent pointed endofunctor. -/
scoped instance instIsIdempotentMaxOnePointedEndofunctor :
    maxOnePointedEndofunctor.IsIdempotent where
  isIso_map_unit _ := ⟨⟨homOfLE (by simp), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  isIso_unit_app _ := ⟨⟨homOfLE (by simp), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- `maxOnePointedEndofunctor.toFunctor` admits an idempotent structure on `ℕ`. -/
theorem hasIdempotentStructure_maxOnePointedEndofunctor :
    maxOnePointedEndofunctor.toFunctor.HasIdempotentStructure :=
  ⟨maxOnePointedEndofunctor.unit, instIsIdempotentMaxOnePointedEndofunctor⟩

/-- Positive witness for `PointedEndofunctor.IsLocal`: `1 : ℕ` is `maxOnePointedEndofunctor`-local.
-/
theorem isLocal_maxOnePointedEndofunctor_one : maxOnePointedEndofunctor.IsLocal 1 :=
  maxOnePointedEndofunctor.isLocal_obj 0

/-- Negative witness for `PointedEndofunctor.IsLocal`: `0 : ℕ` is not
`maxOnePointedEndofunctor`-local. -/
theorem not_isLocal_maxOnePointedEndofunctor_zero : ¬ maxOnePointedEndofunctor.IsLocal 0 := by
  intro h
  have hle : 1 ≤ 0 := leOfHom (@inv _ _ _ _ (maxOnePointedEndofunctor.unit.app 0)
    ((maxOnePointedEndofunctor.isLocal_iff 0).mp h))
  omega

/-- Negative witness for `PointedEndofunctor.IsIdempotent`: for any nonempty `B : Type u₁`, the
underlying pointed endofunctor of `coprodMonad B` is not idempotent. -/
theorem not_isIdempotent_ofMonad_coprodMonad (B : Type u₁) [Nonempty B] :
    ¬ (PointedEndofunctor.ofMonad (coprodMonad B)).IsIdempotent := by
  intro h
  let _ := h
  have hEq := (PointedEndofunctor.ofMonad (coprodMonad B)).monad_mul_unique (coprodMonad B) rfl
    (Category.comp_id _).symm
  exact not_isIdempotent_coprodMonad B (hEq ▸ inferInstance)

/-- Positive witness for `Adjunction.IsIdempotent`: the essential-image reflection adjunction of
`maxOnePointedEndofunctor` on `(ℕ, ≤)` is idempotent. -/
theorem isIdempotent_essImageAdjunction_maxOne :
    maxOnePointedEndofunctor.essImageAdjunction.IsIdempotent :=
  maxOnePointedEndofunctor.essImageAdjunction.isIdempotent_of_reflective

/-- Negative witness for `Adjunction.IsIdempotent`: for any nonempty `B : Type u₁`, the
Eilenberg–Moore free–forgetful adjunction of `coprodMonad B` is not idempotent. -/
theorem not_isIdempotent_adj_coprodMonad (B : Type u₁) [Nonempty B] :
    ¬ (Monad.adj (coprodMonad B)).IsIdempotent :=
  fun h ↦ not_isIdempotent_coprodMonad B
    ((MonadIso.isIdempotent_iff (Adjunction.adjToMonadIso (coprodMonad B))).mp
      h.isIdempotent_toMonad)

/-- The truncation endofunctor `z ↦ min z 0` on `(ℤ, ≤)` viewed as a preorder category. -/
@[expose] def minZeroEndofunctor : ℤ ⥤ ℤ :=
  Monotone.functor (f := fun z ↦ min z 0) (fun _ _ h ↦ inf_le_inf_right 0 h)

/-- Object action of `minZeroEndofunctor` at `z : ℤ`. -/
@[simp, grind =] lemma minZeroEndofunctor_obj (z : ℤ) : minZeroEndofunctor.obj z = min z 0 := rfl

/-- The copointed endofunctor `(z ↦ min z 0, min z 0 ≤ z)` on `(ℤ, ≤)`. -/
@[expose] def minZeroCopointedEndofunctor : CopointedEndofunctor ℤ :=
  CopointedEndofunctor.mk minZeroEndofunctor { app z := homOfLE (min_le_left z 0) }

/-- The underlying endofunctor of `minZeroCopointedEndofunctor` is `minZeroEndofunctor`. -/
@[simp, grind =] lemma minZeroCopointedEndofunctor_toFunctor :
    minZeroCopointedEndofunctor.toFunctor = minZeroEndofunctor := rfl

/-- Counit component of `minZeroCopointedEndofunctor` at `z : ℤ`. -/
@[simp, grind =] lemma minZeroCopointedEndofunctor_counit_app (z : ℤ) :
    minZeroCopointedEndofunctor.counit.app z = homOfLE (min_le_left z 0) := rfl

/-- Explicit characterization of the functor and counit of `minZeroCopointedEndofunctor`. -/
lemma minZeroCopointedEndofunctor_def :
    minZeroCopointedEndofunctor.toFunctor = minZeroEndofunctor ∧
      ∀ z : ℤ, minZeroCopointedEndofunctor.counit.app z = homOfLE (min_le_left z 0) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The underlying endofunctor of `minZeroCopointedEndofunctor` on `ℤ` is distinct from `𝟭 ℤ`. -/
theorem minZeroCopointedEndofunctor_toFunctor_ne_id :
    minZeroCopointedEndofunctor.toFunctor ≠ 𝟭 ℤ := by
  intro h; have h1 : min (1 : ℤ) 0 = 1 := congrArg (fun F : ℤ ⥤ ℤ ↦ F.obj 1) h; omega

/-- `minZeroCopointedEndofunctor` on `ℤ` is an idempotent copointed endofunctor. -/
scoped instance instIsIdempotentMinZeroCopointedEndofunctor :
    minZeroCopointedEndofunctor.IsIdempotent where
  isIso_map_counit _ := ⟨⟨homOfLE (by simp), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  isIso_counit_app _ := ⟨⟨homOfLE (by simp), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- `minZeroCopointedEndofunctor.toFunctor` admits an idempotent costructure on `ℤ`. -/
theorem hasIdempotentCostructure_minZeroCopointedEndofunctor :
    minZeroCopointedEndofunctor.toFunctor.HasIdempotentCostructure :=
  ⟨minZeroCopointedEndofunctor.counit, instIsIdempotentMinZeroCopointedEndofunctor⟩

/-- Positive witness for `CopointedEndofunctor.IsColocal`: `0 : ℤ` is
`minZeroCopointedEndofunctor`-colocal. -/
theorem isColocal_minZeroCopointedEndofunctor_zero : minZeroCopointedEndofunctor.IsColocal 0 :=
  minZeroCopointedEndofunctor.isColocal_obj 0

/-- Negative witness for `CopointedEndofunctor.IsColocal`: `1 : ℤ` is not
`minZeroCopointedEndofunctor`-colocal. -/
theorem not_isColocal_minZeroCopointedEndofunctor_one :
    ¬ minZeroCopointedEndofunctor.IsColocal 1 := by
  intro h
  have hle : (1 : ℤ) ≤ 0 := leOfHom (@inv _ _ _ _ (minZeroCopointedEndofunctor.counit.app 1)
    ((minZeroCopointedEndofunctor.isColocal_iff 1).mp h))
  omega

/-- Negative witness for `CopointedEndofunctor.IsIdempotent`: the predecessor copointed endofunctor
`(z ↦ z - 1, z - 1 ≤ z)` on `(ℤ, ≤)` is not idempotent. -/
theorem not_isIdempotent_copointedEndofunctor_intPred :
    ¬ (CopointedEndofunctor.mk
        (Monotone.functor (f := fun z : ℤ ↦ z - 1) (fun _ _ h ↦ by dsimp; omega))
        { app z := homOfLE (by change z - 1 ≤ z; omega) }).IsIdempotent := by
  intro h
  have hIso := h.isIso_counit_app 0
  have hle : (-1 : ℤ) ≤ -2 := leOfHom (@inv _ _ _ _ _ hIso)
  omega

/-- The successor endofunctor `n ↦ n + 1` on `(ℕ, ≤)` viewed as a preorder category. -/
@[expose] def natSuccEndofunctor : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n ↦ n + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1)

/-- Object action of `natSuccEndofunctor` at `n : ℕ`. -/
@[simp, grind =] lemma natSuccEndofunctor_obj (n : ℕ) : natSuccEndofunctor.obj n = n + 1 := rfl

/-- The successor endofunctor `natSuccEndofunctor` on `(ℕ, ≤)` admits no idempotent pointed
structure. -/
theorem not_hasIdempotentStructure_natSuccEndofunctor :
    ¬ natSuccEndofunctor.HasIdempotentStructure := by
  rintro ⟨τ, h⟩; let _ := h
  have hIso : IsIso (τ.app 1) := (PointedEndofunctor.mk natSuccEndofunctor τ).isLocal_obj 0
  have hle : 2 ≤ 1 := leOfHom (@inv _ _ _ _ (τ.app 1) hIso); omega

/-- The successor endofunctor `natSuccEndofunctor` on `(ℕ, ≤)` admits no idempotent copointed
structure. -/
theorem not_hasIdempotentCostructure_natSuccEndofunctor :
    ¬ natSuccEndofunctor.HasIdempotentCostructure := by
  rintro ⟨σ, _⟩; have hle : 1 ≤ 0 := leOfHom (σ.app 0); omega

end OrderCategoryWitnesses

end CategoryTheory
