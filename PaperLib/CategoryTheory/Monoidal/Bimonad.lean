module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.SingleObj

public import Mathlib.Algebra.Ring.Int.Units

/-!
# Oplax Monoidal Natural Transformations and Bimonads

Dual to monoidal natural transformations between lax monoidal functors (`NatTrans.IsMonoidal`),
an **oplax monoidal natural transformation** (`NatTrans.IsOplaxMonoidal`) between oplax monoidal
functors `F₁ F₂ : C ⥤ D` intertwines their counits `η` and comultiplicators `δ`, and pushes forward
internal comonoid objects via `NatTrans.mapComon : F₁.mapComon ⟶ F₂.mapComon`.

Following Szlachányi and Bruguières–Lack–Virelizier, a **bimonad** (or **opmonoidal monad**,
`Monad.IsBimonad`) on a monoidal category `C` is a monad `T : Monad C` equipped with an oplax
monoidal structure `[(T : C ⥤ C).OplaxMonoidal]` whose unit `T.η` and multiplication `T.μ` are
oplax monoidal natural transformations. This module develops:

1. **Oplax monoidal natural transformations (`CategoryTheory.NatTrans.IsOplaxMonoidal`)**:
   `@[reassoc (attr := simp)]` coherence lemmas, `isOplaxMonoidal_iff`, closure under `𝟙`, `≫`,
   `◫`, `Functor.whiskerLeft`, `Functor.whiskerRight`, `NatTrans.prod'`, functor unitors and
   associators, inverses of natural isomorphisms (`Iso.instIsOplaxMonoidalInv`), strong-monoidal
   equivalence `NatTrans.isOplaxMonoidal_iff_isMonoidal`, and pushforward on internal comonoids
   (`NatTrans.mapComon`).
2. **Bimonads and monoidal adjunctions (`CategoryTheory.Monad.IsBimonad`)**:
   unpacked `@[reassoc]` coherence lemmas, `Monad.isBimonad_iff`, identity bimonad, oplax
   monoidality of `adj.unit`, `adj.counit`, and `adj.toMonad.μ` for any monoidal adjunction
   `adj : F ⊣ G` with `[F.OplaxMonoidal] [G.Monoidal] [adj.IsMonoidal]`, inducing
   `Adjunction.isBimonad_toMonad` (and doctrinal `Adjunction.isBimonad_toMonad_of_monoidal`).
3. **Monoidal category of Eilenberg–Moore algebras (`Monad.Algebra T`)**:
   `MonoidalCategory (Monad.Algebra T)` with `(X ⊗ Y).A = X.A ⊗ Y.A` and structure map
   `δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)`, strict `Functor.Monoidal` structure on
   `Monad.forget T`, `Functor.OplaxMonoidal` structure on `Monad.free T` making `(Monad.adj T)` a
   monoidal adjunction, and strong `Functor.Monoidal` structure on `Monad.comparison adj` making
   `Monad.comparisonForget adj` a monoidal natural isomorphism.
4. **Lifting bimonads to comonoids (`Monad.comonMonad` and `Monad.comonAlgebraEquiv`)**:
   the lifted monad `T.comonMonad : Monad (Comon C)` on `(T : C ⥤ C).mapComon` and the canonical
   categorical equivalence `Monad.comonAlgebraEquiv T : Comon (Monad.Algebra T) ≌
   Monad.Algebra T.comonMonad` commuting with the forgetful functors to `Comon C` and
   `Monad.Algebra T`.
5. **Cartesian bimonads, writer bimonads, and non-bimonad examples**:
   automatic oplax monoidality and bimonadicity in Cartesian monoidal categories, the nontrivial
   writer bimonad `Monad.typesWriterMonad` on `Type u`, and the twisted-identity monad
   `Monad.twistedIdMonadSingleObjIntUnits` on the nontrivial endofunctor category
   `SingleObj ℤˣ ⥤ SingleObj ℤˣ` whose unit and multiplication are not oplax monoidal.

## Main declarations

* `CategoryTheory.NatTrans.IsOplaxMonoidal`, `CategoryTheory.NatTrans.isOplaxMonoidal_iff`,
  `CategoryTheory.NatTrans.isOplaxMonoidal_iff_isMonoidal`, `CategoryTheory.NatTrans.mapComon`.
* `CategoryTheory.Monad.IsBimonad`, `CategoryTheory.Monad.isBimonad_iff`,
  `CategoryTheory.Adjunction.IsMonoidal.instIsOplaxMonoidalUnit`,
  `CategoryTheory.Adjunction.IsMonoidal.instIsOplaxMonoidalCounit`,
  `CategoryTheory.Adjunction.isBimonad_toMonad`,
  `CategoryTheory.Adjunction.isBimonad_toMonad_of_monoidal`.
* `CategoryTheory.Monad.Algebra.instMonoidalCategory`,
  `CategoryTheory.Monad.instMonoidalForget`, `CategoryTheory.Monad.instOplaxMonoidalFree`,
  `CategoryTheory.Monad.instIsMonoidalAdj`, `CategoryTheory.Monad.instMonoidalComparison`,
  `CategoryTheory.Monad.instIsMonoidalComparisonForgetHom`.
* `CategoryTheory.Monad.comonMonad`, `CategoryTheory.Monad.comonAlgebraEquiv`,
  `CategoryTheory.Monad.comonAlgebraEquivForgetIso`,
  `CategoryTheory.Monad.comonAlgebraEquivToAlgebraIso`.
* `CategoryTheory.NatTrans.IsOplaxMonoidal.of_cartesianMonoidalCategory`,
  `CategoryTheory.Monad.IsBimonad.of_cartesianMonoidalCategory`,
  `CategoryTheory.Monad.typesWriterMonad`,
  `CategoryTheory.Monad.isEmpty_typesWriterMonad_int_iso_id`,
  `CategoryTheory.Monad.twistedIdMonadSingleObjIntUnits`,
  `CategoryTheory.Monad.not_isBimonad_twistedIdMonadSingleObjIntUnits`.
-/

@[expose] public section

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory.Category CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal

namespace CategoryTheory

/-! ### 1. Oplax monoidal natural transformations -/

section IsOplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E']

namespace NatTrans

section Oplax

variable {F₁ F₂ F₃ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal] [F₃.OplaxMonoidal]

/-- A natural transformation `τ : F₁ ⟶ F₂` between oplax monoidal functors is **oplax monoidal**
if it commutes with the counits `η` and comultiplicators `δ`:
`τ.app (𝟙_ C) ≫ η F₂ = η F₁` and `τ.app (X ⊗ Y) ≫ δ F₂ X Y = δ F₁ X Y ≫ (τ.app X ⊗ₘ τ.app Y)`. -/
class IsOplaxMonoidal (τ : F₁ ⟶ F₂) : Prop where
  /-- Compatibility of an oplax monoidal natural transformation with the oplax counit `η`. -/
  counit : τ.app (𝟙_ C) ≫ η F₂ = η F₁ := by cat_disch
  /-- Compatibility of an oplax monoidal natural transformation with the comultiplicator `δ`. -/
  comul (X Y : C) : τ.app (X ⊗ Y) ≫ δ F₂ X Y = δ F₁ X Y ≫ (τ.app X ⊗ₘ τ.app Y) := by cat_disch

attribute [reassoc (attr := simp)] IsOplaxMonoidal.counit IsOplaxMonoidal.comul

lemma isOplaxMonoidal_iff (τ : F₁ ⟶ F₂) :
    IsOplaxMonoidal τ ↔
      τ.app (𝟙_ C) ≫ η F₂ = η F₁ ∧
        ∀ X Y : C, τ.app (X ⊗ Y) ≫ δ F₂ X Y = δ F₁ X Y ≫ (τ.app X ⊗ₘ τ.app Y) :=
  ⟨fun h ↦ ⟨h.counit, h.comul⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsOplaxMonoidal

/-- The identity natural transformation on an oplax monoidal functor is oplax monoidal. -/
instance id : IsOplaxMonoidal (𝟙 F₁) where

/-- Vertical composition of oplax monoidal natural transformations is oplax monoidal. -/
instance comp (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) [IsOplaxMonoidal τ] [IsOplaxMonoidal τ'] :
    IsOplaxMonoidal (τ ≫ τ') where
  counit := by simp
  comul X Y := by simp [tensorHom_comp_tensorHom]

/-- Horizontal composition of oplax monoidal natural transformations is oplax monoidal. -/
instance hcomp {G₁ G₂ : D ⥤ E} [G₁.OplaxMonoidal] [G₂.OplaxMonoidal]
    (τ : F₁ ⟶ F₂) (τ' : G₁ ⟶ G₂) [IsOplaxMonoidal τ] [IsOplaxMonoidal τ'] :
    IsOplaxMonoidal (τ ◫ τ') where
  counit := by
    simp only [comp_obj, comp_η, hcomp_app, assoc, ← G₂.map_comp_assoc, counit,
      ← τ'.naturality_assoc]
  comul X Y := by
    simp only [comp_obj, comp_δ, hcomp_app, assoc]
    rw [← G₂.map_comp_assoc, comul, G₂.map_comp_assoc, ← τ'.naturality_assoc, ← δ_natural,
      comul_assoc, tensorHom_comp_tensorHom]

/-- Right whiskering an oplax monoidal natural transformation by an oplax monoidal functor is
oplax monoidal. -/
instance whiskerRight {G₁ : D ⥤ E} [G₁.OplaxMonoidal] (τ : F₁ ⟶ F₂) [IsOplaxMonoidal τ] :
    IsOplaxMonoidal (Functor.whiskerRight τ G₁) := by
  rw [← Functor.hcomp_id]; infer_instance

/-- Left whiskering an oplax monoidal natural transformation by an oplax monoidal functor is
oplax monoidal. -/
instance whiskerLeft {G₁ G₂ : D ⥤ E} [G₁.OplaxMonoidal] [G₂.OplaxMonoidal]
    (τ' : G₁ ⟶ G₂) [IsOplaxMonoidal τ'] :
    IsOplaxMonoidal (Functor.whiskerLeft F₁ τ') := by
  rw [← Functor.id_hcomp]; infer_instance

/-- The left unitor natural transformation of an oplax monoidal functor is oplax monoidal. -/
instance instLeftUnitorHom (F : C ⥤ D) [F.OplaxMonoidal] : IsOplaxMonoidal F.leftUnitor.hom where

/-- The right unitor natural transformation of an oplax monoidal functor is oplax monoidal. -/
instance instRightUnitorHom (F : C ⥤ D) [F.OplaxMonoidal] : IsOplaxMonoidal F.rightUnitor.hom where

/-- The associator natural transformation of three oplax monoidal functors is oplax monoidal. -/
instance instAssociatorHom (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ E')
    [F.OplaxMonoidal] [G.OplaxMonoidal] [H.OplaxMonoidal] :
    IsOplaxMonoidal (Functor.associator F G H).hom where
  counit := by simp
  comul X Y := by simp

end IsOplaxMonoidal

/-- Pairing two oplax monoidal natural transformations into a product monoidal category is oplax
monoidal. -/
instance instIsOplaxMonoidalProd' {F G : C ⥤ D} {H K : C ⥤ E} (α : F ⟶ G) (β : H ⟶ K)
    [F.OplaxMonoidal] [G.OplaxMonoidal] [IsOplaxMonoidal α]
    [H.OplaxMonoidal] [K.OplaxMonoidal] [IsOplaxMonoidal β] :
    IsOplaxMonoidal (NatTrans.prod' α β) where
  counit := by
    ext
    · simp only [prod_comp, prod'_app_fst, prod'_η_fst, IsOplaxMonoidal.counit]
    · simp only [prod_comp, prod'_app_snd, prod'_η_snd, IsOplaxMonoidal.counit]
  comul X Y := by
    ext
    · simp only [prod_comp, prod'_app_fst, prod'_δ_fst, prodMonoidal_tensorHom,
        IsOplaxMonoidal.comul]
    · simp only [prod_comp, prod'_app_snd, prod'_δ_snd, prodMonoidal_tensorHom,
        IsOplaxMonoidal.comul]

end Oplax

section StrongMonoidal

variable {F₁ F₂ : C ⥤ D} [F₁.Monoidal] [F₂.Monoidal]

/-- Between strong monoidal functors, a natural transformation is oplax monoidal if and only if it
is monoidal with respect to their lax monoidal structures. -/
theorem isOplaxMonoidal_iff_isMonoidal (τ : F₁ ⟶ F₂) :
    IsOplaxMonoidal τ ↔ IsMonoidal τ :=
  ⟨fun h ↦
    ⟨by rw [← cancel_mono (η F₂), assoc, h.counit, ε_η, ε_η], fun X Y ↦ by
      rw [← cancel_epi (δ F₁ X Y), ← cancel_mono (δ F₂ X Y), δ_μ_assoc, assoc, h.comul,
        assoc, μ_δ, comp_id]⟩,
   fun h ↦
    ⟨by rw [← cancel_epi (ε F₁), ← assoc, h.unit, ε_η, ε_η], fun X Y ↦ by
      rw [← cancel_epi (μ F₁ X Y), ← cancel_mono (μ F₂ X Y), ← assoc, h.tensor, assoc, δ_μ,
        comp_id, ← assoc, μ_δ, id_comp]⟩⟩

end StrongMonoidal

section MapComon

open scoped ComonObj

attribute [local instance] Functor.obj.instComonObj

variable {F₁ F₂ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal]

/-- Each component `τ.app X` of an oplax monoidal natural transformation preserves internal
comonoid structures pushed forward along `F₁` and `F₂`. -/
instance instIsComonHomApp (τ : F₁ ⟶ F₂) [IsOplaxMonoidal τ] (X : C) [ComonObj X] :
    IsComonHom (M := F₁.obj X) (N := F₂.obj X) (τ.app X) where
  hom_counit := by simp only [Functor.obj.ε_def, ← τ.naturality_assoc, IsOplaxMonoidal.counit]
  hom_comul := by simp only [Functor.obj.Δ_def, ← τ.naturality_assoc, IsOplaxMonoidal.comul, assoc]

/-- An oplax monoidal natural transformation `τ : F₁ ⟶ F₂` induces a natural transformation
`F₁.mapComon ⟶ F₂.mapComon` between the pushed-forward comonoid functors. -/
@[simps]
def mapComon (τ : F₁ ⟶ F₂) [IsOplaxMonoidal τ] : F₁.mapComon ⟶ F₂.mapComon where
  app M :=
    { hom := τ.app M.X
      isComonHom_hom :=
        { hom_counit := by
            change τ.app M.X ≫ F₂.map ε[M.X] ≫ η F₂ = F₁.map ε[M.X] ≫ η F₁
            rw [← τ.naturality_assoc, IsOplaxMonoidal.counit]
          hom_comul := by
            change τ.app M.X ≫ F₂.map Δ[M.X] ≫ δ F₂ M.X M.X =
              (F₁.map Δ[M.X] ≫ δ F₁ M.X M.X) ≫ (τ.app M.X ⊗ₘ τ.app M.X)
            rw [← τ.naturality_assoc, IsOplaxMonoidal.comul, assoc] } }
  naturality _ _ f := by ext; exact τ.naturality f.hom

lemma mapComon_def (τ : F₁ ⟶ F₂) [IsOplaxMonoidal τ] (M : Comon C) :
    ((mapComon τ).app M).hom = τ.app M.X := rfl

@[simp]
lemma mapComon_id (F : C ⥤ D) [F.OplaxMonoidal] : mapComon (𝟙 F) = 𝟙 F.mapComon := by
  ext; exact rfl

@[simp]
lemma mapComon_comp {F₃ : C ⥤ D} [F₃.OplaxMonoidal]
    (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) [IsOplaxMonoidal τ] [IsOplaxMonoidal τ'] :
    mapComon (τ ≫ τ') = mapComon τ ≫ mapComon τ' := by
  ext; exact rfl

/-- `NatTrans.mapComon τ` commutes strictly with `Comon.forget D`. -/
@[simp]
lemma whiskerRight_mapComon_forget (τ : F₁ ⟶ F₂) [IsOplaxMonoidal τ] :
    Functor.whiskerRight (mapComon τ) (Comon.forget D) =
      Functor.whiskerLeft (Comon.forget C) τ := by
  ext; exact rfl

end MapComon

end NatTrans

namespace Iso

variable {F₁ F₂ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal]

/-- The inverse of an oplax monoidal natural isomorphism is oplax monoidal. -/
instance instIsOplaxMonoidalInv (e : F₁ ≅ F₂) [NatTrans.IsOplaxMonoidal e.hom] :
    NatTrans.IsOplaxMonoidal e.inv where
  counit := by rw [← NatTrans.IsOplaxMonoidal.counit (τ := e.hom), inv_hom_id_app_assoc]
  comul X Y := by
    rw [← cancel_epi (e.hom.app (X ⊗ Y)), hom_inv_id_app_assoc,
      NatTrans.IsOplaxMonoidal.comul_assoc, tensorHom_comp_tensorHom, hom_inv_id_app,
      hom_inv_id_app, id_tensorHom, MonoidalCategory.whiskerLeft_id, comp_id]

end Iso

end IsOplaxMonoidal

/-! ### 2. Bimonads (opmonoidal monads) and monoidal adjunctions -/

section IsBimonad

namespace Monad

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A **bimonad** (or **opmonoidal monad**) on a monoidal category `C` is a monad `T : Monad C`
equipped with an oplax monoidal structure `[(T : C ⥤ C).OplaxMonoidal]` whose unit `T.η` and
multiplication `T.μ` are oplax monoidal natural transformations (with respect to the canonical
identity and composite oplax monoidal structures on `𝟭 C` and `(T : C ⥤ C) ⋙ (T : C ⥤ C)`). -/
class IsBimonad (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] : Prop where
  /-- The monad unit `T.η : 𝟭 C ⟶ T` is an oplax monoidal natural transformation. -/
  [isOplaxMonoidal_η : NatTrans.IsOplaxMonoidal T.η]
  /-- The monad multiplication `T.μ : T ⋙ T ⟶ T` is an oplax monoidal natural transformation. -/
  [isOplaxMonoidal_μ : NatTrans.IsOplaxMonoidal T.μ]

attribute [instance] IsBimonad.isOplaxMonoidal_η IsBimonad.isOplaxMonoidal_μ

lemma isBimonad_iff (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] :
    T.IsBimonad ↔ NatTrans.IsOplaxMonoidal T.η ∧ NatTrans.IsOplaxMonoidal T.μ :=
  ⟨fun h ↦ ⟨h.isOplaxMonoidal_η, h.isOplaxMonoidal_μ⟩,
    fun ⟨h₁, h₂⟩ ↦ { isOplaxMonoidal_η := h₁, isOplaxMonoidal_μ := h₂ }⟩

section Axioms

variable (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad]

/-- First bimonad coherence: `T.η.app (𝟙_ C) ≫ OplaxMonoidal.η (T : C ⥤ C) = 𝟙 (𝟙_ C)`. -/
@[reassoc]
lemma η_app_unit_comp_η : T.η.app (𝟙_ C) ≫ OplaxMonoidal.η (T : C ⥤ C) = 𝟙 (𝟙_ C) :=
  NatTrans.IsOplaxMonoidal.counit (τ := T.η)

/-- Second bimonad coherence:
`T.η.app (X ⊗ Y) ≫ OplaxMonoidal.δ (T : C ⥤ C) X Y = T.η.app X ⊗ₘ T.η.app Y`. -/
@[reassoc]
lemma η_app_tensor_comp_δ (X Y : C) :
    T.η.app (X ⊗ Y) ≫ OplaxMonoidal.δ (T : C ⥤ C) X Y = T.η.app X ⊗ₘ T.η.app Y := by simp

/-- Third bimonad coherence:
`T.μ.app (𝟙_ C) ≫ OplaxMonoidal.η (T : C ⥤ C) =
  (T : C ⥤ C).map (OplaxMonoidal.η (T : C ⥤ C)) ≫ OplaxMonoidal.η (T : C ⥤ C)`. -/
@[reassoc]
lemma μ_app_unit_comp_η :
    T.μ.app (𝟙_ C) ≫ OplaxMonoidal.η (T : C ⥤ C) =
      (T : C ⥤ C).map (OplaxMonoidal.η (T : C ⥤ C)) ≫ OplaxMonoidal.η (T : C ⥤ C) :=
  NatTrans.IsOplaxMonoidal.counit (τ := T.μ)

/-- Fourth bimonad coherence:
`T.μ.app (X ⊗ Y) ≫ OplaxMonoidal.δ (T : C ⥤ C) X Y =
  (T : C ⥤ C).map (OplaxMonoidal.δ (T : C ⥤ C) X Y) ≫
    OplaxMonoidal.δ (T : C ⥤ C) (T.obj X) (T.obj Y) ≫ (T.μ.app X ⊗ₘ T.μ.app Y)`. -/
@[reassoc]
lemma μ_app_tensor_comp_δ (X Y : C) :
    T.μ.app (X ⊗ Y) ≫ OplaxMonoidal.δ (T : C ⥤ C) X Y =
      (T : C ⥤ C).map (OplaxMonoidal.δ (T : C ⥤ C) X Y) ≫
        OplaxMonoidal.δ (T : C ⥤ C) (T.obj X) (T.obj Y) ≫ (T.μ.app X ⊗ₘ T.μ.app Y) := by simp

end Axioms

/-- Canonical oplax monoidal structure on the underlying functor of `Monad.id C`. -/
@[instance_reducible]
def instOplaxMonoidalMonadId : ((Monad.id C : Monad C) : C ⥤ C).OplaxMonoidal :=
  inferInstanceAs (𝟭 C).OplaxMonoidal

attribute [instance] instOplaxMonoidalMonadId

/-- The identity monad `Monad.id C` on any monoidal category is a bimonad. -/
instance instIsBimonadId : (Monad.id C).IsBimonad where
  isOplaxMonoidal_η :=
    { counit := Category.id_comp (𝟙 (𝟙_ C))
      comul := fun X Y ↦ by change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y); simp }
  isOplaxMonoidal_μ :=
    { counit := by change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C); rfl
      comul := fun X Y ↦ by
        change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)) ≫ (𝟙 X ⊗ₘ 𝟙 Y); simp }

end Monad

namespace Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

namespace IsMonoidal

variable [F.OplaxMonoidal] [G.Monoidal] [adj.IsMonoidal]

/-- For a monoidal adjunction `F ⊣ G` with `F` oplax monoidal and `G` strong monoidal, the
adjunction unit `adj.unit : 𝟭 C ⟶ F ⋙ G` is oplax monoidal. -/
instance instIsOplaxMonoidalUnit : NatTrans.IsOplaxMonoidal adj.unit where
  counit := by simp only [comp_η, ← assoc, adj.unit_app_unit_comp_map_η, ε_η, id_η, id_obj]
  comul X Y := by
    simp only [comp_obj, comp_δ, id_δ, id_comp, id_obj]
    rw [← assoc, adj.unit_app_tensor_comp_map_δ, assoc, μ_δ]
    exact comp_id _

/-- For a monoidal adjunction `F ⊣ G` with `F` oplax monoidal and `G` strong monoidal, the
adjunction counit `adj.counit : G ⋙ F ⟶ 𝟭 D` is oplax monoidal. -/
instance instIsOplaxMonoidalCounit : NatTrans.IsOplaxMonoidal adj.counit where
  counit := by
    simp only [id_η, comp_id, comp_η]
    rw [← cancel_epi (F.map (ε G)), adj.map_ε_comp_counit_app_unit, ε_η_map_assoc]
  comul X Y := by
    simp only [comp_obj, id_δ, comp_id, comp_δ]
    rw [← cancel_epi (F.map (μ G X Y)), adj.map_μ_comp_counit_app_tensor, ← assoc, μ_δ_map_assoc]

end IsMonoidal

/-- Canonical composite oplax monoidal structure on `(adj.toMonad : C ⥤ C) = F ⋙ G`. -/
@[instance_reducible]
def instOplaxMonoidalToMonad [F.OplaxMonoidal] [G.OplaxMonoidal] :
    (adj.toMonad : C ⥤ C).OplaxMonoidal :=
  inferInstanceAs (F ⋙ G).OplaxMonoidal

attribute [instance] instOplaxMonoidalToMonad

/-- Every monoidal adjunction `F ⊣ G` with `F` oplax monoidal and `G` strong monoidal induces a
bimonad `adj.toMonad` on `C`. -/
instance isBimonad_toMonad [F.OplaxMonoidal] [G.Monoidal] [adj.IsMonoidal] :
    Monad.IsBimonad adj.toMonad where
  isOplaxMonoidal_η :=
    { counit := NatTrans.IsOplaxMonoidal.counit (τ := adj.unit)
      comul := fun X Y ↦ NatTrans.IsOplaxMonoidal.comul (τ := adj.unit) X Y }
  isOplaxMonoidal_μ :=
    { counit := by
        have h := NatTrans.IsOplaxMonoidal.counit
          (τ := Functor.whiskerRight (Functor.whiskerLeft F adj.counit) G)
        change G.map (adj.counit.app (F.obj (𝟙_ C))) ≫ OplaxMonoidal.η (F ⋙ G) =
          OplaxMonoidal.η ((F ⋙ G) ⋙ (F ⋙ G))
        rw [OplaxMonoidal.comp_η, OplaxMonoidal.comp_η, OplaxMonoidal.comp_η]
        simpa only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          Functor.whiskerRight_app, Functor.whiskerLeft_app, OplaxMonoidal.comp_η,
          OplaxMonoidal.id_η, Category.comp_id, Functor.map_comp, Category.assoc] using h
      comul := fun X Y ↦ by
        have h := NatTrans.IsOplaxMonoidal.comul
          (τ := Functor.whiskerRight (Functor.whiskerLeft F adj.counit) G) X Y
        change G.map (adj.counit.app (F.obj (X ⊗ Y))) ≫ OplaxMonoidal.δ (F ⋙ G) X Y =
          OplaxMonoidal.δ ((F ⋙ G) ⋙ (F ⋙ G)) X Y ≫
            (G.map (adj.counit.app (F.obj X)) ⊗ₘ G.map (adj.counit.app (F.obj Y)))
        rw [OplaxMonoidal.comp_δ, OplaxMonoidal.comp_δ, OplaxMonoidal.comp_δ]
        simpa only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          Functor.whiskerRight_app, Functor.whiskerLeft_app, OplaxMonoidal.comp_δ,
          OplaxMonoidal.id_δ, Category.comp_id, Functor.map_comp, Category.assoc] using h }

/-- When the right adjoint `G` is strong monoidal, equipping `F` with Kelly's doctrinal oplax
monoidal structure `adj.leftAdjointOplaxMonoidal` makes `adj.toMonad` a bimonad. -/
theorem isBimonad_toMonad_of_monoidal [G.Monoidal] :
    let _ : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
    Monad.IsBimonad adj.toMonad := by
  let _ : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
  infer_instance

end Adjunction

end IsBimonad

/-! ### 3. Monoidal category of Eilenberg–Moore algebras and monoidal comparison -/

section EilenbergMoore

section AlgebraMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad]

namespace Monad.Algebra

/-- Monoidal category structure data on Eilenberg–Moore algebras `Monad.Algebra T` of a bimonad. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Monad.Algebra T) where
  tensorObj X Y :=
    { A := X.A ⊗ Y.A
      a := OplaxMonoidal.δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)
      unit := by
        rw [Monad.η_app_tensor_comp_δ_assoc, tensorHom_comp_tensorHom, X.unit, Y.unit,
          id_tensorHom_id]
      assoc := by
        rw [Monad.μ_app_tensor_comp_δ_assoc, tensorHom_comp_tensorHom, X.assoc, Y.assoc,
          ← tensorHom_comp_tensorHom, Functor.map_comp_assoc, ← OplaxMonoidal.δ_natural_assoc] }
  whiskerLeft X _ _ g :=
    { f := X.A ◁ g.f
      h := by
        change (T : C ⥤ C).map (X.A ◁ g.f) ≫ OplaxMonoidal.δ (T : C ⥤ C) X.A _ ≫ (X.a ⊗ₘ _) =
          (OplaxMonoidal.δ (T : C ⥤ C) X.A _ ≫ (X.a ⊗ₘ _)) ≫ (X.A ◁ g.f)
        rw [← OplaxMonoidal.δ_natural_right_assoc, ← id_tensorHom, ← id_tensorHom,
          tensorHom_comp_tensorHom, Category.id_comp, g.h, Category.assoc,
          tensorHom_comp_tensorHom, Category.comp_id] }
  whiskerRight f Y :=
    { f := f.f ▷ Y.A
      h := by
        change (T : C ⥤ C).map (f.f ▷ Y.A) ≫ OplaxMonoidal.δ (T : C ⥤ C) _ Y.A ≫ (_ ⊗ₘ Y.a) =
          (OplaxMonoidal.δ (T : C ⥤ C) _ Y.A ≫ (_ ⊗ₘ Y.a)) ≫ (f.f ▷ Y.A)
        rw [← OplaxMonoidal.δ_natural_left_assoc, ← tensorHom_id, ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.id_comp, f.h, Category.assoc,
          tensorHom_comp_tensorHom, Category.comp_id] }
  tensorHom f g :=
    { f := f.f ⊗ₘ g.f
      h := by
        change (T : C ⥤ C).map (f.f ⊗ₘ g.f) ≫ OplaxMonoidal.δ (T : C ⥤ C) _ _ ≫ (_ ⊗ₘ _) =
          (OplaxMonoidal.δ (T : C ⥤ C) _ _ ≫ (_ ⊗ₘ _)) ≫ (f.f ⊗ₘ g.f)
        rw [← OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, f.h, g.h,
          ← tensorHom_comp_tensorHom, Category.assoc] }
  tensorUnit :=
    { A := 𝟙_ C
      a := OplaxMonoidal.η (T : C ⥤ C)
      unit := Monad.η_app_unit_comp_η T
      assoc := Monad.μ_app_unit_comp_η T }
  associator X Y Z :=
    Monad.Algebra.isoMk (α_ X.A Y.A Z.A) (by
      change (T : C ⥤ C).map (α_ X.A Y.A Z.A).hom ≫
          OplaxMonoidal.δ (T : C ⥤ C) X.A (Y.A ⊗ Z.A) ≫
            (X.a ⊗ₘ (OplaxMonoidal.δ (T : C ⥤ C) Y.A Z.A ≫ (Y.a ⊗ₘ Z.a))) =
        (OplaxMonoidal.δ (T : C ⥤ C) (X.A ⊗ Y.A) Z.A ≫
          ((OplaxMonoidal.δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)) ⊗ₘ Z.a)) ≫ (α_ X.A Y.A Z.A).hom
      rw [← Iso.cancel_iso_inv_left ((T : C ⥤ C).mapIso (α_ X.A Y.A Z.A)),
        Functor.mapIso_inv, ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id,
        Category.id_comp]
      have hleft :
          OplaxMonoidal.δ (T : C ⥤ C) X.A (Y.A ⊗ Z.A) ≫
              (X.a ⊗ₘ (OplaxMonoidal.δ (T : C ⥤ C) Y.A Z.A ≫ (Y.a ⊗ₘ Z.a))) =
            OplaxMonoidal.δ (T : C ⥤ C) X.A (Y.A ⊗ Z.A) ≫
              (T.obj X.A ◁ OplaxMonoidal.δ (T : C ⥤ C) Y.A Z.A) ≫ (X.a ⊗ₘ (Y.a ⊗ₘ Z.a)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← Category.comp_id X.a]
      have hright :
          ((OplaxMonoidal.δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)) ⊗ₘ Z.a) ≫ (α_ X.A Y.A Z.A).hom =
            (OplaxMonoidal.δ (T : C ⥤ C) X.A Y.A ▷ T.obj Z.A) ≫
              (α_ (T.obj X.A) (T.obj Y.A) (T.obj Z.A)).hom ≫ (X.a ⊗ₘ (Y.a ⊗ₘ Z.a)) := by
        rw [← tensorHom_id, ← associator_naturality, ← Category.assoc,
          tensorHom_comp_tensorHom, Category.id_comp, ← Category.comp_id Z.a]
      rw [hleft, Category.assoc, hright]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congr_arg
        (fun m ↦ m ≫ (α_ (T.obj X.A) (T.obj Y.A) (T.obj Z.A)).hom ≫ (X.a ⊗ₘ (Y.a ⊗ₘ Z.a)))
        (OplaxMonoidal.associativity_inv (T : C ⥤ C) X.A Y.A Z.A))
  leftUnitor X :=
    Monad.Algebra.isoMk (λ_ X.A) (by
      change (T : C ⥤ C).map (λ_ X.A).hom ≫ X.a =
        (OplaxMonoidal.δ (T : C ⥤ C) (𝟙_ C) X.A ≫ (OplaxMonoidal.η (T : C ⥤ C) ⊗ₘ X.a)) ≫
          (λ_ X.A).hom
      rw [tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality,
        OplaxMonoidal.left_unitality_hom_assoc])
  rightUnitor X :=
    Monad.Algebra.isoMk (ρ_ X.A) (by
      change (T : C ⥤ C).map (ρ_ X.A).hom ≫ X.a =
        (OplaxMonoidal.δ (T : C ⥤ C) X.A (𝟙_ C) ≫ (X.a ⊗ₘ OplaxMonoidal.η (T : C ⥤ C))) ≫
          (ρ_ X.A).hom
      rw [tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality,
        OplaxMonoidal.right_unitality_hom_assoc])

@[simp] lemma tensorObj_A (X Y : Monad.Algebra T) : (X ⊗ Y).A = X.A ⊗ Y.A := rfl

@[simp] lemma tensorObj_a (X Y : Monad.Algebra T) :
    (X ⊗ Y).a = OplaxMonoidal.δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a) := rfl

@[simp] lemma tensorUnit_A : (𝟙_ (Monad.Algebra T)).A = 𝟙_ C := rfl

@[simp] lemma tensorUnit_a : (𝟙_ (Monad.Algebra T)).a = OplaxMonoidal.η (T : C ⥤ C) := rfl

@[simp] lemma tensorHom_f {X₁ Y₁ X₂ Y₂ : Monad.Algebra T} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).f = f.f ⊗ₘ g.f := rfl

@[simp] lemma whiskerLeft_f (X : Monad.Algebra T) {Y₁ Y₂ : Monad.Algebra T} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).f = X.A ◁ g.f := rfl

@[simp] lemma whiskerRight_f {X₁ X₂ : Monad.Algebra T} (f : X₁ ⟶ X₂) (Y : Monad.Algebra T) :
    (f ▷ Y).f = f.f ▷ Y.A := rfl

@[simp] lemma associator_hom_f (X Y Z : Monad.Algebra T) :
    (α_ X Y Z).hom.f = (α_ X.A Y.A Z.A).hom := rfl

@[simp] lemma associator_inv_f (X Y Z : Monad.Algebra T) :
    (α_ X Y Z).inv.f = (α_ X.A Y.A Z.A).inv := rfl

@[simp] lemma leftUnitor_hom_f (X : Monad.Algebra T) : (λ_ X).hom.f = (λ_ X.A).hom := rfl

@[simp] lemma leftUnitor_inv_f (X : Monad.Algebra T) : (λ_ X).inv.f = (λ_ X.A).inv := rfl

@[simp] lemma rightUnitor_hom_f (X : Monad.Algebra T) : (ρ_ X).hom.f = (ρ_ X.A).hom := rfl

@[simp] lemma rightUnitor_inv_f (X : Monad.Algebra T) : (ρ_ X).inv.f = (ρ_ X.A).inv := rfl

/-- Inducing data witnessing that `Monad.forget T : Monad.Algebra T ⥤ C` strictly preserves all
monoidal structure operations. -/
def forgetInducingFunctorData : Monoidal.InducingFunctorData (Monad.forget T) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ := by simp
  whiskerRight_eq _ _ := by simp
  tensorHom_eq _ _ := by simp
  associator_eq _ _ _ := by simp
  leftUnitor_eq _ := by simp
  rightUnitor_eq _ := by simp

/-- For any bimonad `T` on a monoidal category `C`, the category `Monad.Algebra T` of
Eilenberg–Moore `T`-algebras is canonically a monoidal category. -/
instance instMonoidalCategory : MonoidalCategory (Monad.Algebra T) :=
  Monoidal.induced (Monad.forget T) (forgetInducingFunctorData T)

end Monad.Algebra

namespace Monad

/-- The Eilenberg–Moore forgetful functor `Monad.forget T : Monad.Algebra T ⥤ C` of a bimonad `T`
is strict strong monoidal. -/
instance instMonoidalForget : (Monad.forget T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ by simp
      μIso_hom_natural_right := fun _ _ ↦ by simp
      associativity := fun _ _ _ ↦ by simp
      left_unitality := fun _ ↦ by simp
      right_unitality := fun _ ↦ by simp }

@[simp] lemma forget_ε : LaxMonoidal.ε (Monad.forget T) = 𝟙 (𝟙_ C) := rfl

@[simp] lemma forget_η : OplaxMonoidal.η (Monad.forget T) = 𝟙 (𝟙_ C) := rfl

@[simp] lemma forget_μ (X Y : Monad.Algebra T) :
    LaxMonoidal.μ (Monad.forget T) X Y = 𝟙 (X.A ⊗ Y.A) := rfl

@[simp] lemma forget_δ (X Y : Monad.Algebra T) :
    OplaxMonoidal.δ (Monad.forget T) X Y = 𝟙 (X.A ⊗ Y.A) := rfl

/-- The free Eilenberg–Moore functor `Monad.free T : C ⥤ Monad.Algebra T` of a bimonad `T` carries
an oplax monoidal structure lifting `OplaxMonoidal.η (T : C ⥤ C)` and
`OplaxMonoidal.δ (T : C ⥤ C)`. -/
instance instOplaxMonoidalFree : (Monad.free T).OplaxMonoidal where
  η := { f := OplaxMonoidal.η (T : C ⥤ C), h := (Monad.μ_app_unit_comp_η T).symm }
  δ X Y := { f := OplaxMonoidal.δ (T : C ⥤ C) X Y, h := (Monad.μ_app_tensor_comp_δ T X Y).symm }
  δ_natural_left f Y := by ext; exact OplaxMonoidal.δ_natural_left (T : C ⥤ C) f Y
  δ_natural_right X g := by ext; exact OplaxMonoidal.δ_natural_right (T : C ⥤ C) X g
  oplax_associativity X Y Z := by ext; exact OplaxMonoidal.oplax_associativity (T : C ⥤ C) X Y Z
  oplax_left_unitality X := by ext; exact OplaxMonoidal.oplax_left_unitality (T : C ⥤ C) X
  oplax_right_unitality X := by ext; exact OplaxMonoidal.oplax_right_unitality (T : C ⥤ C) X

@[simp] lemma free_η_f : (OplaxMonoidal.η (Monad.free T)).f = OplaxMonoidal.η (T : C ⥤ C) := rfl

@[simp] lemma free_δ_f (X Y : C) :
    (OplaxMonoidal.δ (Monad.free T) X Y).f = OplaxMonoidal.δ (T : C ⥤ C) X Y := rfl

/-- For any bimonad `T`, the Eilenberg–Moore adjunction `Monad.adj T : T.free ⊣ T.forget` is a
monoidal adjunction. -/
instance instIsMonoidalAdj : (Monad.adj T).IsMonoidal where
  leftAdjoint_ε := by
    simp only [forget_obj, forget_ε, Monad.adj_unit, forget_map, free_η_f]
    exact (Monad.η_app_unit_comp_η T).symm
  leftAdjoint_μ X Y := by
    simp only [forget_obj, forget_μ, Monad.adj_unit, forget_map, Algebra.comp_f, free_δ_f,
      Algebra.tensorHom_f, Monad.adj_counit]
    change 𝟙 (X.A ⊗ Y.A) =
      T.η.app (X.A ⊗ Y.A) ≫ OplaxMonoidal.δ (T : C ⥤ C) X.A Y.A ≫ (X.a ⊗ₘ Y.a)
    rw [Monad.η_app_tensor_comp_δ_assoc, tensorHom_comp_tensorHom, X.unit, Y.unit,
      id_tensorHom_id]

end Monad

end AlgebraMonoidal

section ComparisonMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
  [F.OplaxMonoidal] [G.Monoidal] [adj.IsMonoidal]

namespace Monad

/-- Unit isomorphism `𝟙_ adj.toMonad.Algebra ≅ (Monad.comparison adj).obj (𝟙_ D)` lifting
`Functor.Monoidal.εIso G`. -/
@[simps!]
def comparisonεIso : 𝟙_ adj.toMonad.Algebra ≅ (Monad.comparison adj).obj (𝟙_ D) :=
  Monad.Algebra.isoMk (Functor.Monoidal.εIso G) (by
    change G.map (F.map (LaxMonoidal.ε G)) ≫ G.map (adj.counit.app (𝟙_ D)) =
      OplaxMonoidal.η (F ⋙ G) ≫ LaxMonoidal.ε G
    rw [← G.map_comp, adj.map_ε_comp_counit_app_unit, OplaxMonoidal.comp_η, Category.assoc,
      Monoidal.η_ε, Category.comp_id])

/-- Tensorator isomorphism
`(Monad.comparison adj).obj X ⊗ (Monad.comparison adj).obj Y ≅ (Monad.comparison adj).obj (X ⊗ Y)`
lifting `Functor.Monoidal.μIso G X Y`. -/
@[simps!]
def comparisonμIso (X Y : D) :
    (Monad.comparison adj).obj X ⊗ (Monad.comparison adj).obj Y ≅
      (Monad.comparison adj).obj (X ⊗ Y) :=
  Monad.Algebra.isoMk (Functor.Monoidal.μIso G X Y) (by
    change G.map (F.map (LaxMonoidal.μ G X Y)) ≫ G.map (adj.counit.app (X ⊗ Y)) =
      (OplaxMonoidal.δ (F ⋙ G) (G.obj X) (G.obj Y) ≫
        (G.map (adj.counit.app X) ⊗ₘ G.map (adj.counit.app Y))) ≫ LaxMonoidal.μ G X Y
    have hμ :
        (G.map (adj.counit.app X) ⊗ₘ G.map (adj.counit.app Y)) ≫ LaxMonoidal.μ G X Y =
          LaxMonoidal.μ G (F.obj (G.obj X)) (F.obj (G.obj Y)) ≫
            G.map (adj.counit.app X ⊗ₘ adj.counit.app Y) :=
      LaxMonoidal.μ_natural G (adj.counit.app X) (adj.counit.app Y)
    rw [← G.map_comp, adj.map_μ_comp_counit_app_tensor, G.map_comp, OplaxMonoidal.comp_δ,
      Category.assoc, Category.assoc, hμ, Monoidal.δ_μ_assoc])

/-- For any monoidal adjunction `adj : F ⊣ G` with `F` oplax monoidal and `G` strong monoidal, the
Eilenberg–Moore comparison functor `Monad.comparison adj : D ⥤ adj.toMonad.Algebra` is strong
monoidal. -/
instance instMonoidalComparison : (Monad.comparison adj).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := comparisonεIso adj
      μIso := comparisonμIso adj
      μIso_hom_natural_left := fun f X' ↦ by ext; exact LaxMonoidal.μ_natural_left G f X'
      μIso_hom_natural_right := fun X' f ↦ by ext; exact LaxMonoidal.μ_natural_right G X' f
      associativity := fun X Y Z ↦ by ext; exact LaxMonoidal.associativity G X Y Z
      left_unitality := fun X ↦ by ext; exact LaxMonoidal.left_unitality G X
      right_unitality := fun X ↦ by ext; exact LaxMonoidal.right_unitality G X }

@[simp] lemma comparison_ε_f : (LaxMonoidal.ε (Monad.comparison adj)).f = LaxMonoidal.ε G := rfl

@[simp] lemma comparison_η_f : (OplaxMonoidal.η (Monad.comparison adj)).f = OplaxMonoidal.η G := rfl

@[simp] lemma comparison_μ_f (X Y : D) :
    (LaxMonoidal.μ (Monad.comparison adj) X Y).f = LaxMonoidal.μ G X Y := rfl

@[simp] lemma comparison_δ_f (X Y : D) :
    (OplaxMonoidal.δ (Monad.comparison adj) X Y).f = OplaxMonoidal.δ G X Y := rfl

/-- The canonical isomorphism `Monad.comparisonForget adj : comparison adj ⋙ forget ≅ G` is a
monoidal natural isomorphism. -/
instance instIsMonoidalComparisonForgetHom :
    NatTrans.IsMonoidal (Monad.comparisonForget adj).hom where
  unit := by
    rw [LaxMonoidal.comp_ε, forget_ε, Category.id_comp, Monad.forget_map, comparison_ε_f,
      Monad.comparisonForget_hom_app]
    exact Category.comp_id _
  tensor X Y := by
    change (𝟙 _ ≫ (Monad.forget adj.toMonad).map (LaxMonoidal.μ (Monad.comparison adj) X Y)) ≫
        (Monad.comparisonForget adj).hom.app (X ⊗ Y) =
      ((Monad.comparisonForget adj).hom.app X ⊗ₘ (Monad.comparisonForget adj).hom.app Y) ≫
        LaxMonoidal.μ G X Y
    rw [Category.id_comp, Monad.forget_map, comparison_μ_f, Monad.comparisonForget_hom_app,
      Monad.comparisonForget_hom_app, Monad.comparisonForget_hom_app]
    change LaxMonoidal.μ G X Y ≫ 𝟙 (G.obj (X ⊗ Y)) =
      (𝟙 (G.obj X) ⊗ₘ 𝟙 (G.obj Y)) ≫ LaxMonoidal.μ G X Y
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]

/-- The canonical isomorphism `Monad.comparisonForget adj : comparison adj ⋙ forget ≅ G` is also
an oplax monoidal natural isomorphism. -/
instance instIsOplaxMonoidalComparisonForgetHom :
    NatTrans.IsOplaxMonoidal (Monad.comparisonForget adj).hom :=
  (NatTrans.isOplaxMonoidal_iff_isMonoidal _).2 inferInstance

end Monad

end ComparisonMonoidal

end EilenbergMoore

/-! ### 4. Lifting a bimonad to comonoids and comonoid-algebra equivalence -/

section ComonLift

open scoped ComonObj

attribute [local instance] Functor.obj.instComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] [T.IsBimonad]

namespace Monad

/-- The unit natural transformation `𝟭 (Comon C) ⟶ (T : C ⥤ C).mapComon` lifting `T.η`. -/
@[simps!]
def comonMonadUnit : 𝟭 (Comon C) ⟶ (T : C ⥤ C).mapComon where
  app M :=
    { hom := T.η.app M.X
      isComonHom_hom :=
        { hom_counit := by
            change T.η.app M.X ≫ (T : C ⥤ C).map ε[M.X] ≫ OplaxMonoidal.η (T : C ⥤ C) = ε[M.X]
            rw [← T.η.naturality_assoc, Monad.η_app_unit_comp_η, Functor.id_map]
            exact Category.comp_id _
          hom_comul := by
            change T.η.app M.X ≫ (T : C ⥤ C).map Δ[M.X] ≫ OplaxMonoidal.δ (T : C ⥤ C) M.X M.X =
              Δ[M.X] ≫ (T.η.app M.X ⊗ₘ T.η.app M.X)
            rw [← T.η.naturality_assoc, Monad.η_app_tensor_comp_δ, Functor.id_map] } }
  naturality _ _ f := by ext; exact T.η.naturality f.hom

/-- The multiplication natural transformation
`(T : C ⥤ C).mapComon ⋙ (T : C ⥤ C).mapComon ⟶ (T : C ⥤ C).mapComon` lifting `T.μ`. -/
@[simps!]
def comonMonadMul :
    (T : C ⥤ C).mapComon ⋙ (T : C ⥤ C).mapComon ⟶ (T : C ⥤ C).mapComon where
  app M :=
    { hom := T.μ.app M.X
      isComonHom_hom :=
        { hom_counit := by
            change T.μ.app M.X ≫ (T : C ⥤ C).map ε[M.X] ≫ OplaxMonoidal.η (T : C ⥤ C) =
              (T : C ⥤ C).map ((T : C ⥤ C).map ε[M.X] ≫ OplaxMonoidal.η (T : C ⥤ C)) ≫
                OplaxMonoidal.η (T : C ⥤ C)
            rw [← T.μ.naturality_assoc, Monad.μ_app_unit_comp_η, Functor.comp_map,
              Functor.map_comp_assoc]
          hom_comul := by
            change T.μ.app M.X ≫ (T : C ⥤ C).map Δ[M.X] ≫ OplaxMonoidal.δ (T : C ⥤ C) M.X M.X =
              ((T : C ⥤ C).map ((T : C ⥤ C).map Δ[M.X] ≫ OplaxMonoidal.δ (T : C ⥤ C) M.X M.X) ≫
                OplaxMonoidal.δ (T : C ⥤ C) (T.obj M.X) (T.obj M.X)) ≫
                  (T.μ.app M.X ⊗ₘ T.μ.app M.X)
            rw [← T.μ.naturality_assoc, Monad.μ_app_tensor_comp_δ, Functor.comp_map,
              Functor.map_comp_assoc, Category.assoc, Category.assoc] } }
  naturality _ _ f := by ext; exact T.μ.naturality f.hom

/-- Any bimonad `T` on a monoidal category `C` lifts to a monad `T.comonMonad` on the category
`Comon C` of internal comonoids, with underlying functor `(T : C ⥤ C).mapComon`, unit induced by
`NatTrans.mapComon T.η`, and multiplication induced by `NatTrans.mapComon T.μ`. -/
@[implicit_reducible]
def comonMonad : Monad (Comon C) where
  toFunctor := (T : C ⥤ C).mapComon
  η := comonMonadUnit T
  μ := comonMonadMul T
  assoc M := by ext; exact T.assoc M.X
  left_unit M := by ext; exact T.left_unit M.X
  right_unit M := by ext; exact T.right_unit M.X

lemma comonMonad_def : (T.comonMonad : Comon C ⥤ Comon C) = (T : C ⥤ C).mapComon := rfl

@[simp, grind =] lemma comonMonad_obj (M : Comon C) :
    T.comonMonad.obj M = (T : C ⥤ C).mapComon.obj M := rfl

@[simp, grind =] lemma comonMonad_map {M N : Comon C} (f : M ⟶ N) :
    T.comonMonad.map f = (T : C ⥤ C).mapComon.map f := rfl

@[simp, grind =] lemma comonMonad_η_app_hom (M : Comon C) :
    (T.comonMonad.η.app M).hom = T.η.app M.X := rfl

@[simp, grind =] lemma comonMonad_μ_app_hom (M : Comon C) :
    (T.comonMonad.μ.app M).hom = T.μ.app M.X := rfl

/-- Underlying `Comon C` object induced by a comonoid `M : Comon (Monad.Algebra T)`. -/
@[simps]
abbrev comonOfComonAlgebra (M : Comon (Monad.Algebra T)) : Comon C where
  X := M.X.A
  comon :=
    { counit := ε[M.X].f
      comul := Δ[M.X].f
      counit_comul := congr_arg Monad.Algebra.Hom.f (ComonObj.counit_comul M.X)
      comul_counit := congr_arg Monad.Algebra.Hom.f (ComonObj.comul_counit M.X)
      comul_assoc := congr_arg Monad.Algebra.Hom.f (ComonObj.comul_assoc M.X) }

/-- Forward functor `Comon (Monad.Algebra T) ⥤ Monad.Algebra T.comonMonad` sending a comonoid in
`T`-algebras to its underlying comonoid equipped with its comonoid-morphism `T`-action. -/
@[simps!, implicit_reducible]
def comonAlgebraToAlgebraComon :
    Comon (Monad.Algebra T) ⥤ Monad.Algebra T.comonMonad where
  obj M :=
    { A := comonOfComonAlgebra T M
      a := Comon.Hom.mk' (M := ((T : C ⥤ C).mapComon).obj (comonOfComonAlgebra T M))
        (N := comonOfComonAlgebra T M) M.X.a ε[M.X].h.symm (by
          change M.X.a ≫ Δ[M.X].f =
            ((T : C ⥤ C).map Δ[M.X].f ≫ OplaxMonoidal.δ (T : C ⥤ C) M.X.A M.X.A) ≫ (M.X.a ⊗ₘ M.X.a)
          have hΔ := Δ[M.X].h.symm; rw [Algebra.tensorObj_a] at hΔ
          simpa only [Category.assoc] using hΔ)
      unit := by ext; exact M.X.unit
      assoc := by ext; exact M.X.assoc }
  map {M₁ M₂} φ :=
    { f := Comon.Hom.mk' (M := comonOfComonAlgebra T M₁) (N := comonOfComonAlgebra T M₂) φ.hom.f
        (congr_arg Monad.Algebra.Hom.f (IsComonHom.hom_counit φ.hom))
        (congr_arg Monad.Algebra.Hom.f (IsComonHom.hom_comul φ.hom))
      h := by ext; exact φ.hom.h }

/-- Underlying `T`-algebra of an algebra for `T.comonMonad`. -/
@[simps]
abbrev forgetComonAlgebraObj (N : Monad.Algebra T.comonMonad) : Monad.Algebra T where
  A := N.A.X
  a := N.a.hom
  unit := congr_arg Comon.Hom.hom N.unit
  assoc := congr_arg Comon.Hom.hom N.assoc

/-- Underlying `Comon (Monad.Algebra T)` object induced by `N : Monad.Algebra T.comonMonad`. -/
@[simps]
abbrev comonAlgebraOfAlgebraComon (N : Monad.Algebra T.comonMonad) : Comon (Monad.Algebra T) where
  X := forgetComonAlgebraObj T N
  comon :=
    { counit := { f := ε[N.A.X], h := (IsComonHom.hom_counit N.a.hom).symm }
      comul :=
        { f := Δ[N.A.X]
          h := by
            have hcomul :
                N.a.hom ≫ Δ[N.A.X] =
                  ((T : C ⥤ C).map Δ[N.A.X] ≫ OplaxMonoidal.δ (T : C ⥤ C) N.A.X N.A.X) ≫
                    (N.a.hom ⊗ₘ N.a.hom) := IsComonHom.hom_comul N.a.hom
            rw [Category.assoc] at hcomul; exact hcomul.symm }
      counit_comul := by ext; exact ComonObj.counit_comul N.A.X
      comul_counit := by ext; exact ComonObj.comul_counit N.A.X
      comul_assoc := by ext; exact ComonObj.comul_assoc N.A.X }

/-- Inverse functor `Monad.Algebra T.comonMonad ⥤ Comon (Monad.Algebra T)` equipping the
underlying `T`-algebra of a `T.comonMonad`-algebra with its internal comonoid structure. -/
@[simps!, implicit_reducible]
def algebraComonToComonAlgebra :
    Monad.Algebra T.comonMonad ⥤ Comon (Monad.Algebra T) where
  obj N := comonAlgebraOfAlgebraComon T N
  map {N₁ N₂} ψ :=
    Comon.Hom.mk' (M := comonAlgebraOfAlgebraComon T N₁) (N := comonAlgebraOfAlgebraComon T N₂)
      { f := ψ.f.hom, h := congr_arg Comon.Hom.hom ψ.h }
      (by ext; exact IsComonHom.hom_counit ψ.f.hom)
      (by ext; exact IsComonHom.hom_comul ψ.f.hom)

/-- Bruguières–Lack–Virelizier equivalence `Comon (Monad.Algebra T) ≌ Monad.Algebra T.comonMonad`:
internal comonoids in the Eilenberg–Moore category of a bimonad `T` are canonically equivalent to
Eilenberg–Moore algebras for the lifted monad `T.comonMonad` on `Comon C`. -/
@[simps!, implicit_reducible]
def comonAlgebraEquiv :
    Comon (Monad.Algebra T) ≌ Monad.Algebra T.comonMonad where
  functor := comonAlgebraToAlgebraComon T
  inverse := algebraComonToComonAlgebra T
  unitIso := NatIso.ofComponents (fun M ↦
    Comon.mkIso
      (Monad.Algebra.isoMk (Iso.refl M.X.A) (by
        change (T : C ⥤ C).map (𝟙 M.X.A) ≫ M.X.a = M.X.a ≫ 𝟙 M.X.A
        rw [Functor.map_id, Category.id_comp, Category.comp_id]))
      (by ext; exact Category.id_comp _)
      (by
        ext; change 𝟙 M.X.A ≫ Δ[M.X].f = Δ[M.X].f ≫ (𝟙 M.X.A ⊗ₘ 𝟙 M.X.A)
        rw [Category.id_comp, id_tensorHom_id]; exact (Category.comp_id _).symm))
    (fun φ ↦ by ext; change φ.hom.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.f; rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun N ↦
    Monad.Algebra.isoMk
      (Comon.mkIso (Iso.refl N.A.X) (Category.id_comp _) (by
        change 𝟙 N.A.X ≫ Δ[N.A.X] = Δ[N.A.X] ≫ (𝟙 N.A.X ⊗ₘ 𝟙 N.A.X)
        rw [Category.id_comp, id_tensorHom_id, Category.comp_id]))
      (by
        ext; change (T : C ⥤ C).map (𝟙 N.A.X) ≫ N.a.hom = N.a.hom ≫ 𝟙 N.A.X
        rw [Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))
    (fun ψ ↦ by ext; change ψ.f.hom ≫ 𝟙 _ = 𝟙 _ ≫ ψ.f.hom; rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp M := by ext; change 𝟙 M.X.A ≫ 𝟙 M.X.A = 𝟙 M.X.A; exact Category.comp_id _

/-- Forgetful functor `Monad.Algebra T.comonMonad ⥤ Monad.Algebra T` forgetting the comonoid
structure while retaining the `T`-algebra structure. -/
@[simps!, implicit_reducible]
def forgetComonAlgebra : Monad.Algebra T.comonMonad ⥤ Monad.Algebra T where
  obj := forgetComonAlgebraObj T
  map ψ := { f := ψ.f.hom, h := congr_arg Comon.Hom.hom ψ.h }

/-- Naturality of `Monad.comonAlgebraEquiv T` with respect to the forgetful functors to `Comon C`:
`(comonAlgebraEquiv T).functor ⋙ T.comonMonad.forget ≅ (Monad.forget T).mapComon`. -/
@[simps!]
def comonAlgebraEquivForgetIso :
    (comonAlgebraEquiv T).functor ⋙ T.comonMonad.forget ≅ (Monad.forget T).mapComon :=
  NatIso.ofComponents (fun M ↦
    @Comon.mkIso C _ _
      (comonOfComonAlgebra T M)
      (@Comon.mk C _ _ M.X.A (Functor.obj.instComonObj M.X (Monad.forget T)))
      (Iso.refl M.X.A)
      ((Category.id_comp _).trans (Category.comp_id _))
      (by
        simp only [Iso.refl_hom, id_tensorHom_id, Category.comp_id]
        exact (Category.id_comp _).trans (Category.comp_id _)))
    (fun φ ↦ by ext; change φ.hom.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.f; rw [Category.comp_id, Category.id_comp])

/-- Naturality of `Monad.comonAlgebraEquiv T` with respect to the forgetful functors to
`Monad.Algebra T`:
`(comonAlgebraEquiv T).functor ⋙ forgetComonAlgebra T ≅ Comon.forget (Monad.Algebra T)`. -/
@[simps!]
def comonAlgebraEquivToAlgebraIso :
    (comonAlgebraEquiv T).functor ⋙ forgetComonAlgebra T ≅ Comon.forget (Monad.Algebra T) :=
  NatIso.ofComponents (fun M ↦
    Monad.Algebra.isoMk (Iso.refl M.X.A) (by
      change (T : C ⥤ C).map (𝟙 M.X.A) ≫ M.X.a = M.X.a ≫ 𝟙 M.X.A
      rw [Functor.map_id, Category.id_comp, Category.comp_id]))
    (fun φ ↦ by ext; change φ.hom.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.f; rw [Category.comp_id, Category.id_comp])

end Monad

end ComonLift

/-! ### 5. Cartesian bimonads, writer bimonads, and non-bimonad examples -/

noncomputable section Witnesses

section Cartesian

open CartesianMonoidalCategory

/-- Between Cartesian monoidal categories, every natural transformation between oplax monoidal
functors is automatically oplax monoidal. -/
theorem NatTrans.IsOplaxMonoidal.of_cartesianMonoidalCategory
    {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
    {F₁ F₂ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal] (τ : F₁ ⟶ F₂) :
    NatTrans.IsOplaxMonoidal τ where
  counit := toUnit_unique _ _
  comul X Y := by
    ext
    · rw [Category.assoc, OplaxMonoidal.δ_fst, ← τ.naturality, Category.assoc, tensorHom_fst,
        OplaxMonoidal.δ_fst_assoc]
    · rw [Category.assoc, OplaxMonoidal.δ_snd, ← τ.naturality, Category.assoc, tensorHom_snd,
        OplaxMonoidal.δ_snd_assoc]

/-- On a Cartesian monoidal category, every monad whose underlying endofunctor is equipped with its
Cartesian oplax monoidal structure is a bimonad. -/
theorem Monad.IsBimonad.of_cartesianMonoidalCategory
    {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    (T : Monad C) [(T : C ⥤ C).OplaxMonoidal] : T.IsBimonad where
  isOplaxMonoidal_η := NatTrans.IsOplaxMonoidal.of_cartesianMonoidalCategory T.η
  isOplaxMonoidal_μ := NatTrans.IsOplaxMonoidal.of_cartesianMonoidalCategory T.μ

namespace Monad

/-- The writer monad `X ↦ M × X` on `Type u` associated to a monoid `M`. -/
noncomputable def typesWriterMonad (M : Type u) [Monoid M] : Monad (Type u) where
  obj X := M × X
  map f := TypeCat.ofHom fun p ↦ (p.1, f p.2)
  η := { app := fun _ ↦ TypeCat.ofHom fun x ↦ (1, x) }
  μ := { app := fun _ ↦ TypeCat.ofHom fun p ↦ (p.1 * p.2.1, p.2.2) }
  assoc _ := by
    ext ⟨m₁, m₂, m₃, x⟩
    · exact (mul_assoc m₁ m₂ m₃).symm
    · rfl
  left_unit _ := by
    ext ⟨m, x⟩
    · exact one_mul m
    · rfl
  right_unit _ := by
    ext ⟨m, x⟩
    · exact mul_one m
    · rfl

lemma typesWriterMonad_obj (M : Type u) [Monoid M] (X : Type u) :
    (typesWriterMonad M).obj X = (M × X) := rfl

@[simp, grind =] lemma typesWriterMonad_map (M : Type u) [Monoid M] {X Y : Type u}
    (f : X ⟶ Y) :
    (typesWriterMonad M).map f = TypeCat.ofHom (fun p : M × X ↦ (p.1, f p.2)) := rfl

/-- Canonical Cartesian oplax monoidal structure on `Monad.typesWriterMonad M`. -/
@[instance_reducible]
noncomputable def instOplaxMonoidalTypesWriterMonad (M : Type u) [Monoid M] :
    ((typesWriterMonad M : Monad (Type u)) : Type u ⥤ Type u).OplaxMonoidal :=
  Functor.OplaxMonoidal.ofChosenFiniteProducts (typesWriterMonad M : Type u ⥤ Type u)

attribute [instance] instOplaxMonoidalTypesWriterMonad

/-- For any monoid `M`, `Monad.typesWriterMonad M` is a bimonad on `(Type u, ×, PUnit)`. -/
instance instIsBimonadTypesWriterMonad (M : Type u) [Monoid M] :
    (typesWriterMonad M).IsBimonad :=
  Monad.IsBimonad.of_cartesianMonoidalCategory (typesWriterMonad M)

/-- `Monad.typesWriterMonad (Multiplicative ℤ)` is a nontrivial bimonad on `Type 0` whose
underlying endofunctor is not naturally isomorphic to `𝟭 (Type 0)`. -/
theorem isEmpty_typesWriterMonad_int_iso_id :
    IsEmpty (((typesWriterMonad (Multiplicative ℤ) : Monad (Type 0)) : Type 0 ⥤ Type 0) ≅
      𝟭 (Type 0)) := by
  refine ⟨fun e ↦ ?_⟩
  have h01 :
      e.hom.app PUnit (Multiplicative.ofAdd (0 : ℤ), PUnit.unit) =
        e.hom.app PUnit (Multiplicative.ofAdd (1 : ℤ), PUnit.unit) :=
    Subsingleton.elim (α := PUnit) _ _
  have hinj := congr_arg (e.inv.app PUnit) h01
  have hleft := congr_arg (fun k ↦ k (Multiplicative.ofAdd (0 : ℤ), PUnit.unit))
    (e.hom_inv_id_app PUnit)
  have hright := congr_arg (fun k ↦ k (Multiplicative.ofAdd (1 : ℤ), PUnit.unit))
    (e.hom_inv_id_app PUnit)
  change e.inv.app PUnit (e.hom.app PUnit (Multiplicative.ofAdd (0 : ℤ), PUnit.unit)) =
    (Multiplicative.ofAdd (0 : ℤ), PUnit.unit) at hleft
  change e.inv.app PUnit (e.hom.app PUnit (Multiplicative.ofAdd (1 : ℤ), PUnit.unit)) =
    (Multiplicative.ofAdd (1 : ℤ), PUnit.unit) at hright
  rw [hleft, hright] at hinj
  have hzero_eq_one : (0 : ℤ) = 1 :=
    Multiplicative.ofAdd.injective (congr_arg _root_.Prod.fst hinj)
  omega

end Monad

end Cartesian

section TwistedIdentity

attribute [local instance] endofunctorMonoidalCategory

namespace Monad

/-- The endofunctor category `SingleObj ℤˣ ⥤ SingleObj ℤˣ` is nontrivial: the identity endofunctor
and the trivial constant endofunctor act differently on `-1 : ℤˣ`. -/
instance instNontrivialEndSingleObjIntUnits :
    Nontrivial (SingleObj ℤˣ ⥤ SingleObj ℤˣ) := by
  refine ⟨𝟭 (SingleObj ℤˣ), SingleObj.mapHom ℤˣ ℤˣ 1, fun h ↦ ?_⟩
  have hmap :
      (𝟭 (SingleObj ℤˣ)).map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) (-1 : ℤˣ) =
        (SingleObj.mapHom ℤˣ ℤˣ 1).map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ)
          (-1 : ℤˣ) := by
    rw [h]
  have hval : (-1 : ℤ) = 1 := congr_arg Units.val hmap
  omega

/-- Natural automorphism of any endofunctor `F : SingleObj ℤˣ ⥤ SingleObj ℤˣ` whose unique
component is `-1 : ℤˣ` (natural by commutativity of `ℤˣ`). -/
noncomputable def negOneEndApp (F : SingleObj ℤˣ ⥤ SingleObj ℤˣ) : F ⟶ F where
  app _ := (-1 : ℤˣ)
  naturality _ _ g := mul_comm (-1 : ℤˣ) (F.map g)

/-- Natural automorphism `τ : 𝟭 (SingleObj ℤˣ ⥤ SingleObj ℤˣ) ⟶ 𝟭 _` with component `-1 : ℤˣ`. -/
noncomputable def twistedIdNatTransSingleObjIntUnits :
    𝟭 (SingleObj ℤˣ ⥤ SingleObj ℤˣ) ⟶ 𝟭 (SingleObj ℤˣ ⥤ SingleObj ℤˣ) where
  app := negOneEndApp
  naturality _ _ α := by ext _; exact mul_comm (-1 : ℤˣ) (α.app _)

/-- `twistedIdNatTransSingleObjIntUnits` is a natural automorphism of
`𝟭 (SingleObj ℤˣ ⥤ SingleObj ℤˣ)` that is not oplax monoidal. -/
theorem not_isOplaxMonoidal_twistedIdNatTransSingleObjIntUnits :
    ¬ NatTrans.IsOplaxMonoidal twistedIdNatTransSingleObjIntUnits := by
  intro h
  have hc := congr_arg (fun β ↦ β.app (SingleObj.star ℤˣ)) h.counit
  dsimp [twistedIdNatTransSingleObjIntUnits, negOneEndApp] at hc
  rw [Category.comp_id] at hc
  have hval : (-1 : ℤ) = 1 := congr_arg Units.val hc
  omega

/-- The twisted-identity monad on `SingleObj ℤˣ ⥤ SingleObj ℤˣ` with underlying functor `𝟭 _`,
unit `twistedIdNatTransSingleObjIntUnits`, and multiplication
`twistedIdNatTransSingleObjIntUnits` (using `(-1) * (-1) = 1` in `ℤˣ`). -/
noncomputable def twistedIdMonadSingleObjIntUnits : Monad (SingleObj ℤˣ ⥤ SingleObj ℤˣ) where
  toFunctor := 𝟭 (SingleObj ℤˣ ⥤ SingleObj ℤˣ)
  η := twistedIdNatTransSingleObjIntUnits
  μ := twistedIdNatTransSingleObjIntUnits
  assoc _ := by ext _; rfl
  left_unit _ := by ext _; change (-1 : ℤˣ) * (-1 : ℤˣ) = (1 : ℤˣ); decide
  right_unit _ := by ext _; change (-1 : ℤˣ) * (-1 : ℤˣ) = (1 : ℤˣ); decide

/-- Canonical identity oplax monoidal structure on `twistedIdMonadSingleObjIntUnits`. -/
@[instance_reducible]
noncomputable def instOplaxMonoidalTwistedIdMonadSingleObjIntUnits :
    (twistedIdMonadSingleObjIntUnits :
      (SingleObj ℤˣ ⥤ SingleObj ℤˣ) ⥤ (SingleObj ℤˣ ⥤ SingleObj ℤˣ)).OplaxMonoidal :=
  inferInstanceAs (𝟭 (SingleObj ℤˣ ⥤ SingleObj ℤˣ)).OplaxMonoidal

attribute [instance] instOplaxMonoidalTwistedIdMonadSingleObjIntUnits

/-- The unit of `twistedIdMonadSingleObjIntUnits` fails `NatTrans.IsOplaxMonoidal`. -/
theorem not_isOplaxMonoidal_η_twistedIdMonadSingleObjIntUnits :
    ¬ NatTrans.IsOplaxMonoidal twistedIdMonadSingleObjIntUnits.η :=
  not_isOplaxMonoidal_twistedIdNatTransSingleObjIntUnits

/-- The multiplication of `twistedIdMonadSingleObjIntUnits` also fails
`NatTrans.IsOplaxMonoidal`. -/
theorem not_isOplaxMonoidal_μ_twistedIdMonadSingleObjIntUnits :
    ¬ NatTrans.IsOplaxMonoidal twistedIdMonadSingleObjIntUnits.μ := by
  intro h
  have hc := congr_arg (fun β ↦ β.app (SingleObj.star ℤˣ)) h.counit
  change ((-1 : ℤˣ) : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ) ≫ 𝟙 (SingleObj.star ℤˣ) =
    𝟙 (SingleObj.star ℤˣ) ≫ 𝟙 (SingleObj.star ℤˣ) at hc
  rw [Category.comp_id, Category.comp_id] at hc
  have hval : (-1 : ℤ) = 1 := congr_arg Units.val hc
  omega

/-- `twistedIdMonadSingleObjIntUnits` is a monad with an oplax monoidal underlying endofunctor on a
`[Nontrivial]` monoidal category that is **not** a bimonad. -/
theorem not_isBimonad_twistedIdMonadSingleObjIntUnits :
    ¬ twistedIdMonadSingleObjIntUnits.IsBimonad := fun h ↦
  not_isOplaxMonoidal_η_twistedIdMonadSingleObjIntUnits h.isOplaxMonoidal_η

end Monad

end TwistedIdentity

end Witnesses

end CategoryTheory
