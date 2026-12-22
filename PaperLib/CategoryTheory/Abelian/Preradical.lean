module

public import PaperLib.CategoryTheory.Adjunction.Idempotent
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Abelian.Preradical.Radical

/-!
# Subfunctors of the Identity, Preradicals, and Radicals

This module develops subfunctors and quotient functors of `𝟭 C` via copointed and pointed
endofunctors, proves unconditional idempotence coherence, constructs associated cokernel quotient
functors and kernel subfunctors, establishes radical--idempotence duality and kernel--cokernel
correspondence with functorial short exact sequences, bridges subfunctors of `𝟭 C` with Stenström
preradicals (`CategoryTheory.Abelian.Preradical`), `Subobject (𝟭 C)`, and functorial objectwise
subobjects, and proves two-way separation of idempotence and radicality over `ZMod 4`.

## Main declarations
- `CategoryTheory.CopointedEndofunctor.IsSubfunctorOfId`, `IsIdempotentSubfunctor`,
  `map_counit_app`, `isIdempotentSubfunctor_iff_isIdempotent`, `cokernelQuotient`, `IsRadical`,
  `isRadical_iff_isIdempotent_cokernelQuotient`, `cokernelQuotientKernelSubfunctorIso`,
  `shortExactSequenceFunctor`, `thinSkeletonSubfunctorOrderIsoSubobjectId`.
- `CategoryTheory.PointedEndofunctor.IsQuotientFunctorOfId`, `IsIdempotentQuotientFunctor`,
  `map_unit_app`, `isIdempotentQuotientFunctor_iff_isIdempotent`, `kernelSubfunctor`,
  `kernelSubfunctorCokernelQuotientIso`.
- `CategoryTheory.Abelian.Preradical.subobjectIdOrderIsoSubobjectFamily`, `isIdempotent_tfae`,
  `isRadical_iff_forall_isZero`, `isRadical_iff_isIdempotent_quotient`.
- `ModuleCat.torsionPreradical`, `ModuleCat.imagePreradical`,
  `ModuleCat.not_isRadical_torsionPreradical_zmodFour_two`,
  `ModuleCat.not_isIdempotent_imagePreradical_zmodFour_two`,
  `ModuleCat.not_isIdempotentSubfunctor_imagePreradical_zmodFour_two`,
  `ModuleCat.not_isIdempotentQuotientFunctor_torsionPreradical_zmodFour_two`.

## References

* Sebastian Pardo G., Gabriel A. Silva, *A category theory approach using preradicals to model
  information flows in networks*, arXiv:2012.02886 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory
universe v u

section GeneralCategory
variable {C : Type u} [Category.{v} C]

namespace CopointedEndofunctor
/-- Construct `P₁ ≅ P₂` in `CopointedEndofunctor C` from a counit-compatible natural isomorphism. -/
abbrev isoMk {P₁ P₂ : CopointedEndofunctor C} (e : P₁.toFunctor ≅ P₂.toFunctor)
    (w : e.hom ≫ P₂.counit = P₁.counit := by cat_disch) : P₁ ≅ P₂ :=
  Over.isoMk e w

/-- Underlying natural isomorphism `P₁.toFunctor ≅ P₂.toFunctor` of `e : P₁ ≅ P₂`. -/
abbrev toFunctorIso {P₁ P₂ : CopointedEndofunctor C} (e : P₁ ≅ P₂) :
    P₁.toFunctor ≅ P₂.toFunctor :=
  (Over.forget (𝟭 C)).mapIso e

/-- The identity copointed endofunctor `(𝟭 C, 𝟙 (𝟭 C))` on `C`. -/
def id (C : Type u) [Category.{v} C] : CopointedEndofunctor C :=
  CopointedEndofunctor.mk (𝟭 C) (𝟙 (𝟭 C))

/-- The underlying functor of `CopointedEndofunctor.id C` is `𝟭 C`. -/
@[simp, grind =] lemma id_toFunctor (C : Type u) [Category.{v} C] :
    (id C).toFunctor = 𝟭 C := rfl

/-- The counit of `CopointedEndofunctor.id C` is `𝟙 (𝟭 C)`. -/
@[simp, grind =] lemma id_counit (C : Type u) [Category.{v} C] :
    (id C).counit = 𝟙 (𝟭 C) := rfl

/-- Definitional characterization of `CopointedEndofunctor.id C`. -/
lemma id_def (C : Type u) [Category.{v} C] :
    (id C).toFunctor = 𝟭 C ∧ (id C).counit = 𝟙 (𝟭 C) := ⟨rfl, rfl⟩

/-- The identity copointed endofunctor `(𝟭 C, 𝟙 (𝟭 C))` is idempotent. -/
instance instIsIdempotentId : (id C).IsIdempotent :=
  ⟨fun X ↦ inferInstanceAs (IsIso (𝟙 X)), fun X ↦ inferInstanceAs (IsIso (𝟙 X))⟩

/-- `P = (F, σ)` is a subfunctor of `𝟭 C` if every `σ_X : F(X) ⟶ X` is a monomorphism in `C`. -/
class IsSubfunctorOfId (P : CopointedEndofunctor C) : Prop where
  /-- Every counit component `P.counit.app X` is a monomorphism in `C`. -/
  mono_counit_app (X : C) : Mono (P.counit.app X)

attribute [instance] IsSubfunctorOfId.mono_counit_app

/-- `P` is a subfunctor of `𝟭 C` iff every counit component `P.counit.app X` is a monomorphism. -/
@[grind =] lemma isSubfunctorOfId_iff (P : CopointedEndofunctor C) :
    P.IsSubfunctorOfId ↔ ∀ X : C, Mono (P.counit.app X) := ⟨fun h ↦ h.mono_counit_app, (⟨·⟩)⟩

/-- Full subcategory of `CopointedEndofunctor C` consisting of subfunctors of `𝟭 C`. -/
abbrev SubfunctorOfId (C : Type u) [Category.{v} C] :=
  ObjectProperty.FullSubcategory (IsSubfunctorOfId (C := C))

/-- For `[P.IsSubfunctorOfId]`, `P.counit : P.toFunctor ⟶ 𝟭 C` is a monomorphism in `C ⥤ C`. -/
instance instMonoCounit (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] : Mono P.counit :=
  NatTrans.mono_of_mono_app P.counit

/-- The identity copointed endofunctor `(𝟭 C, 𝟙 (𝟭 C))` is a subfunctor of `𝟭 C`. -/
instance instIsSubfunctorOfIdId : (id C).IsSubfunctorOfId := ⟨fun X ↦ inferInstanceAs (Mono (𝟙 X))⟩

/-- `P = (F, σ)` is idempotent as a subfunctor if `F(σ_X)` is an isomorphism for every `X : C`. -/
class IsIdempotentSubfunctor (P : CopointedEndofunctor C) : Prop where
  /-- Every mapped counit component `P.toFunctor.map (P.counit.app X)` is an isomorphism in `C`. -/
  isIso_map_counit (X : C) : IsIso (P.toFunctor.map (P.counit.app X))

attribute [instance] IsIdempotentSubfunctor.isIso_map_counit

/-- `P` is an idempotent subfunctor iff `P.toFunctor.map (P.counit.app X)` is an iso for all `X`. -/
@[grind =] lemma isIdempotentSubfunctor_iff (P : CopointedEndofunctor C) :
    P.IsIdempotentSubfunctor ↔ ∀ X : C, IsIso (P.toFunctor.map (P.counit.app X)) :=
  ⟨fun h ↦ h.isIso_map_counit, (⟨·⟩)⟩

/-- Every idempotent copointed endofunctor satisfies `IsIdempotentSubfunctor`. -/
instance instIsIdempotentSubfunctorOfIsIdempotent (P : CopointedEndofunctor C) [P.IsIdempotent] :
    P.IsIdempotentSubfunctor := ⟨IsIdempotent.isIso_map_counit⟩

/-- **Unconditional subfunctor coherence**: `F(σ_X) = σ_{F(X)}` for any subfunctor `P` of `𝟭 C`. -/
@[simp, grind =] theorem map_counit_app (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] (X : C) :
    P.toFunctor.map (P.counit.app X) = P.counit.app (P.toFunctor.obj X) := by
  rw [← cancel_mono (P.counit.app X)]; simp

/-- A subfunctor `P` of `𝟭 C` satisfies `IsIdempotentSubfunctor` iff `P.IsIdempotent`. -/
theorem isIdempotentSubfunctor_iff_isIdempotent (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] :
    P.IsIdempotentSubfunctor ↔ P.IsIdempotent := by
  simp [isIdempotentSubfunctor_iff, CopointedEndofunctor.isIdempotent_iff, P.map_counit_app]

/-- Any counit-compatible objectwise family into a subfunctor of `𝟭 C` is natural. -/
theorem naturality_of_counit_comp {F₁ F₂ : CopointedEndofunctor C} [F₂.IsSubfunctorOfId]
    (η : ∀ X : C, F₁.toFunctor.obj X ⟶ F₂.toFunctor.obj X)
    (hcomp : ∀ X : C, η X ≫ F₂.counit.app X = F₁.counit.app X) {X Y : C} (f : X ⟶ Y) :
    F₁.toFunctor.map f ≫ η Y = η X ≫ F₂.toFunctor.map f :=
  (cancel_mono (F₂.counit.app Y)).mp <| by
    have h1 : F₁.toFunctor.map f ≫ F₁.counit.app Y = F₁.counit.app X ≫ f := F₁.counit.naturality f
    have h2 : F₂.toFunctor.map f ≫ F₂.counit.app Y = F₂.counit.app X ≫ f := F₂.counit.naturality f
    rw [Category.assoc, hcomp Y, h1, Category.assoc, h2, ← Category.assoc, hcomp X]

/-- The category `SubfunctorOfId C` of subfunctors of `𝟭 C` is thin. -/
instance instIsThinSubfunctorOfId : Quiver.IsThin (SubfunctorOfId C) := fun _ P₂ ↦
  ⟨fun f g ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext <| by
    have := P₂.property
    exact (cancel_mono P₂.obj.counit).mp ((Over.w f.hom).trans (Over.w g.hom).symm))⟩

/-- Associated `MonoOver (𝟭 C)` object of a subfunctor `P` of `𝟭 C`. -/
def toMonoOver (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] : MonoOver (𝟭 C) :=
  MonoOver.mk P.counit

/-- Definitional formula for `P.toMonoOver`. -/
lemma toMonoOver_def (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] :
    P.toMonoOver = MonoOver.mk P.counit := rfl

/-- Underlying copointed endofunctor `Φ.obj` of `Φ : MonoOver (𝟭 C)`. -/
abbrev ofMonoOver (Φ : MonoOver (𝟭 C)) : CopointedEndofunctor C := Φ.obj

/-- Definitional characterization of `ofMonoOver Φ`. -/
lemma ofMonoOver_def (Φ : MonoOver (𝟭 C)) :
    (ofMonoOver Φ).toFunctor = Φ.obj.left ∧ (ofMonoOver Φ).counit = Φ.arrow := ⟨rfl, rfl⟩

/-- Round-trip identity `ofMonoOver P.toMonoOver = P`. -/
@[simp, grind =] theorem ofMonoOver_toMonoOver (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] :
    ofMonoOver P.toMonoOver = P := rfl
end CopointedEndofunctor

namespace PointedEndofunctor
/-- Construct `Q₁ ≅ Q₂` in `PointedEndofunctor C` from a unit-compatible natural isomorphism. -/
abbrev isoMk {Q₁ Q₂ : PointedEndofunctor C} (e : Q₁.toFunctor ≅ Q₂.toFunctor)
    (w : Q₁.unit ≫ e.hom = Q₂.unit := by cat_disch) : Q₁ ≅ Q₂ :=
  Under.isoMk e w

/-- Underlying natural isomorphism `Q₁.toFunctor ≅ Q₂.toFunctor` of `e : Q₁ ≅ Q₂`. -/
abbrev toFunctorIso {Q₁ Q₂ : PointedEndofunctor C} (e : Q₁ ≅ Q₂) :
    Q₁.toFunctor ≅ Q₂.toFunctor :=
  (Under.forget (𝟭 C)).mapIso e

/-- The identity pointed endofunctor `(𝟭 C, 𝟙 (𝟭 C))` on `C`. -/
def id (C : Type u) [Category.{v} C] : PointedEndofunctor C :=
  PointedEndofunctor.mk (𝟭 C) (𝟙 (𝟭 C))

/-- The underlying functor of `PointedEndofunctor.id C` is `𝟭 C`. -/
@[simp, grind =] lemma id_toFunctor (C : Type u) [Category.{v} C] :
    (id C).toFunctor = 𝟭 C := rfl

/-- The unit of `PointedEndofunctor.id C` is `𝟙 (𝟭 C)`. -/
@[simp, grind =] lemma id_unit (C : Type u) [Category.{v} C] :
    (id C).unit = 𝟙 (𝟭 C) := rfl

/-- Definitional characterization of `PointedEndofunctor.id C`. -/
lemma id_def (C : Type u) [Category.{v} C] :
    (id C).toFunctor = 𝟭 C ∧ (id C).unit = 𝟙 (𝟭 C) := ⟨rfl, rfl⟩

/-- The identity pointed endofunctor `(𝟭 C, 𝟙 (𝟭 C))` is idempotent. -/
instance instIsIdempotentId : (id C).IsIdempotent :=
  ⟨fun X ↦ inferInstanceAs (IsIso (𝟙 X)), fun X ↦ inferInstanceAs (IsIso (𝟙 X))⟩

/-- `Q = (G, τ)` is a quotient functor of `𝟭 C` if every `τ_X : X ⟶ G(X)` is an epimorphism. -/
class IsQuotientFunctorOfId (Q : PointedEndofunctor C) : Prop where
  /-- Every unit component `Q.unit.app X` is an epimorphism in `C`. -/
  epi_unit_app (X : C) : Epi (Q.unit.app X)

attribute [instance] IsQuotientFunctorOfId.epi_unit_app

/-- `Q` is a quotient functor of `𝟭 C` iff every unit component `Q.unit.app X` is an epimorphism. -/
@[grind =] lemma isQuotientFunctorOfId_iff (Q : PointedEndofunctor C) :
    Q.IsQuotientFunctorOfId ↔ ∀ X : C, Epi (Q.unit.app X) := ⟨fun h ↦ h.epi_unit_app, (⟨·⟩)⟩

/-- Full subcategory of `PointedEndofunctor C` consisting of quotient functors of `𝟭 C`. -/
abbrev QuotientFunctorOfId (C : Type u) [Category.{v} C] :=
  ObjectProperty.FullSubcategory (IsQuotientFunctorOfId (C := C))

/-- For `[Q.IsQuotientFunctorOfId]`, `Q.unit : 𝟭 C ⟶ Q.toFunctor` is an epimorphism in `C ⥤ C`. -/
instance instEpiUnit (Q : PointedEndofunctor C) [Q.IsQuotientFunctorOfId] : Epi Q.unit :=
  NatTrans.epi_of_epi_app Q.unit

/-- The identity pointed endofunctor `(𝟭 C, 𝟙 (𝟭 C))` is a quotient functor of `𝟭 C`. -/
instance instIsQuotientFunctorOfIdId : (id C).IsQuotientFunctorOfId :=
  ⟨fun X ↦ inferInstanceAs (Epi (𝟙 X))⟩

/-- `IsQuotientFunctorOfId` is invariant under isomorphism of pointed endofunctors. -/
theorem isQuotientFunctorOfId_iff_of_iso {Q₁ Q₂ : PointedEndofunctor C} (e : Q₁ ≅ Q₂) :
    Q₁.IsQuotientFunctorOfId ↔ Q₂.IsQuotientFunctorOfId := by
  let α := toFunctorIso e; simp only [isQuotientFunctorOfId_iff]
  refine forall_congr' fun X ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hw : Q₁.unit.app X ≫ (α.app X).hom = Q₂.unit.app X :=
      congrArg (fun η ↦ η.app X) (Under.w e.hom)
    rw [← hw]; exact epi_comp _ _
  · have hw : Q₁.unit.app X ≫ (α.app X).hom = Q₂.unit.app X :=
      congrArg (fun η ↦ η.app X) (Under.w e.hom)
    rw [← (Iso.comp_inv_eq (α.app X)).mpr hw.symm]; exact epi_comp _ _

/-- `Q = (G, τ)` is idempotent as a quotient functor if `G(τ_X)` is an isomorphism for all `X`. -/
class IsIdempotentQuotientFunctor (Q : PointedEndofunctor C) : Prop where
  /-- Every mapped unit component `Q.toFunctor.map (Q.unit.app X)` is an isomorphism in `C`. -/
  isIso_map_unit (X : C) : IsIso (Q.toFunctor.map (Q.unit.app X))

attribute [instance] IsIdempotentQuotientFunctor.isIso_map_unit

/-- `Q` is an idempotent quotient functor iff `Q.toFunctor.map (Q.unit.app X)` is an iso for all
`X`. -/
@[grind =] lemma isIdempotentQuotientFunctor_iff (Q : PointedEndofunctor C) :
    Q.IsIdempotentQuotientFunctor ↔ ∀ X : C, IsIso (Q.toFunctor.map (Q.unit.app X)) :=
  ⟨fun h ↦ h.isIso_map_unit, (⟨·⟩)⟩

/-- Every idempotent pointed endofunctor satisfies `IsIdempotentQuotientFunctor`. -/
instance instIsIdempotentQuotientFunctorOfIsIdempotent (Q : PointedEndofunctor C) [Q.IsIdempotent] :
    Q.IsIdempotentQuotientFunctor := ⟨IsIdempotent.isIso_map_unit⟩

/-- **Unconditional quotient coherence**: `G(τ_X) = τ_{G(X)}` for `[Q.IsQuotientFunctorOfId]`. -/
@[simp, grind =] theorem map_unit_app (Q : PointedEndofunctor C) [Q.IsQuotientFunctorOfId] (X : C) :
    Q.toFunctor.map (Q.unit.app X) = Q.unit.app (Q.toFunctor.obj X) := by
  rw [← cancel_epi (Q.unit.app X)]; simpa using (Q.unit.naturality (Q.unit.app X)).symm

/-- A quotient functor `Q` of `𝟭 C` satisfies `IsIdempotentQuotientFunctor` iff `Q.IsIdempotent`. -/
theorem isIdempotentQuotientFunctor_iff_isIdempotent (Q : PointedEndofunctor C)
    [Q.IsQuotientFunctorOfId] : Q.IsIdempotentQuotientFunctor ↔ Q.IsIdempotent := by
  simp [isIdempotentQuotientFunctor_iff, PointedEndofunctor.isIdempotent_iff, Q.map_unit_app]

/-- Any unit-compatible objectwise family out of a quotient functor of `𝟭 C` is natural. -/
theorem naturality_of_unit_comp {G₁ G₂ : PointedEndofunctor C} [G₁.IsQuotientFunctorOfId]
    (η : ∀ X : C, G₁.toFunctor.obj X ⟶ G₂.toFunctor.obj X)
    (hcomp : ∀ X : C, G₁.unit.app X ≫ η X = G₂.unit.app X) {X Y : C} (f : X ⟶ Y) :
    G₁.toFunctor.map f ≫ η Y = η X ≫ G₂.toFunctor.map f :=
  (cancel_epi (G₁.unit.app X)).mp <| by
    have h1 : f ≫ G₁.unit.app Y = G₁.unit.app X ≫ G₁.toFunctor.map f := G₁.unit.naturality f
    have h2 : f ≫ G₂.unit.app Y = G₂.unit.app X ≫ G₂.toFunctor.map f := G₂.unit.naturality f
    rw [← Category.assoc, ← h1, Category.assoc, hcomp Y, h2, ← Category.assoc, hcomp X]

/-- For quotient functors of `𝟭 C`, `IsIdempotent` is invariant under isomorphism. -/
theorem isIdempotent_iff_of_iso_of_isQuotientFunctorOfId {Q₁ Q₂ : PointedEndofunctor C}
    [Q₁.IsQuotientFunctorOfId] (e : Q₁ ≅ Q₂) : Q₁.IsIdempotent ↔ Q₂.IsIdempotent := by
  have := (isQuotientFunctorOfId_iff_of_iso e).mp inferInstance; let α := toFunctorIso e
  rw [← Q₁.isIdempotentQuotientFunctor_iff_isIdempotent,
    ← Q₂.isIdempotentQuotientFunctor_iff_isIdempotent]
  simp only [isIdempotentQuotientFunctor_iff, Q₁.map_unit_app, Q₂.map_unit_app]
  refine forall_congr' fun X ↦ ?_
  have hcomm : Q₁.unit.app (Q₁.toFunctor.obj X) ≫ (α.app (Q₁.toFunctor.obj X)).hom ≫
      (Q₂.toFunctor.mapIso (α.app X)).hom = (α.app X).hom ≫ Q₂.unit.app (Q₂.toFunctor.obj X) := by
    have hw : Q₁.unit.app (Q₁.toFunctor.obj X) ≫ e.hom.right.app (Q₁.toFunctor.obj X) =
        Q₂.unit.app (Q₁.toFunctor.obj X) :=
      congrArg (fun η ↦ η.app (Q₁.toFunctor.obj X)) (Under.w e.hom)
    change Q₁.unit.app _ ≫ e.hom.right.app _ ≫ Q₂.toFunctor.map (e.hom.right.app X) = _
    rw [← Category.assoc, hw]; exact (Q₂.unit.naturality (e.hom.right.app X)).symm
  exact ⟨fun _ ↦ IsIso.of_isIso_fac_left hcomm.symm, fun _ ↦ IsIso.of_isIso_fac_right hcomm⟩

/-- The category `QuotientFunctorOfId C` of quotient functors of `𝟭 C` is thin. -/
instance instIsThinQuotientFunctorOfId : Quiver.IsThin (QuotientFunctorOfId C) := fun Q₁ _ ↦
  ⟨fun f g ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext <| by
    have := Q₁.property
    exact (cancel_epi Q₁.obj.unit).mp ((Under.w f.hom).trans (Under.w g.hom).symm))⟩
end PointedEndofunctor
end GeneralCategory

section CokernelQuotientAndRadicals
variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [Limits.HasCokernels C]
namespace CopointedEndofunctor
/-- Associated cokernel quotient `(Id / σ, π_σ)` sending `X ↦ cokernel (P.counit.app X)`. -/
noncomputable def cokernelQuotient (P : CopointedEndofunctor C) : PointedEndofunctor C :=
  let G : C ⥤ C :=
    { obj X := Limits.cokernel (P.counit.app X)
      map {X Y} f := Limits.cokernel.desc (P.counit.app X) (f ≫ Limits.cokernel.π (P.counit.app Y))
        (by
          have h : P.toFunctor.map f ≫ P.counit.app Y = P.counit.app X ≫ f := P.counit.naturality f
          rw [← Category.assoc, ← h, Category.assoc, Limits.cokernel.condition, Limits.comp_zero])
      map_id X := (cancel_epi (Limits.cokernel.π (P.counit.app X))).mp (by simp)
      map_comp _ _ := (cancel_epi (Limits.cokernel.π (P.counit.app _))).mp (by simp) }
  PointedEndofunctor.mk G
    { app X := Limits.cokernel.π (P.counit.app X)
      naturality _ _ _ := (Limits.cokernel.π_desc _ _ _).symm }

/-- Object action of `P.cokernelQuotient`: `X ↦ Limits.cokernel (P.counit.app X)`. -/
@[simp, grind =] lemma cokernelQuotient_toFunctor_obj (P : CopointedEndofunctor C) (X : C) :
    P.cokernelQuotient.toFunctor.obj X = Limits.cokernel (P.counit.app X) := rfl

/-- Morphism action of `P.cokernelQuotient` via `Limits.cokernel.desc`. -/
@[simp, grind =] lemma cokernelQuotient_toFunctor_map (P : CopointedEndofunctor C)
    {X Y : C} (f : X ⟶ Y) :
    P.cokernelQuotient.toFunctor.map f =
      Limits.cokernel.desc (P.counit.app X) (f ≫ Limits.cokernel.π (P.counit.app Y)) (by
        have h : P.toFunctor.map f ≫ P.counit.app Y = P.counit.app X ≫ f := P.counit.naturality f
        rw [← Category.assoc, ← h, Category.assoc, Limits.cokernel.condition, Limits.comp_zero]) :=
  rfl

/-- Unit component of `P.cokernelQuotient` at `X` is `Limits.cokernel.π (P.counit.app X)`. -/
@[simp, grind =] lemma cokernelQuotient_unit_app (P : CopointedEndofunctor C) (X : C) :
    P.cokernelQuotient.unit.app X = Limits.cokernel.π (P.counit.app X) := rfl

/-- Definitional characterization of `P.cokernelQuotient` at `X : C`. -/
lemma cokernelQuotient_def (P : CopointedEndofunctor C) (X : C) :
    P.cokernelQuotient.toFunctor.obj X = Limits.cokernel (P.counit.app X) ∧
      P.cokernelQuotient.unit.app X = Limits.cokernel.π (P.counit.app X) := ⟨rfl, rfl⟩

/-- The composite `P.counit.app X ≫ P.cokernelQuotient.unit.app X` vanishes. -/
@[reassoc] lemma counit_comp_cokernelQuotient_unit_app (P : CopointedEndofunctor C)
    (X : C) : P.counit.app X ≫ P.cokernelQuotient.unit.app X = 0 :=
  Limits.cokernel.condition (P.counit.app X)

/-- The associated cokernel quotient `P.cokernelQuotient` is a quotient functor of `𝟭 C`. -/
instance instIsQuotientFunctorOfIdCokernelQuotient (P : CopointedEndofunctor C) :
    P.cokernelQuotient.IsQuotientFunctorOfId :=
  ⟨fun X ↦ inferInstanceAs (Epi (Limits.cokernel.π (P.counit.app X)))⟩

/-- Coherence `(Id / σ)(π_{σ, X}) = π_{σ, (Id / σ)(X)}` of the cokernel quotient functor. -/
theorem cokernelQuotient_map_unit_app (P : CopointedEndofunctor C) (X : C) :
    P.cokernelQuotient.toFunctor.map (P.cokernelQuotient.unit.app X) =
      P.cokernelQuotient.unit.app (P.cokernelQuotient.toFunctor.obj X) :=
  P.cokernelQuotient.map_unit_app X

/-- Functorial action of `cokernelQuotient` on `f : P₁ ⟶ P₂`. -/
noncomputable def cokernelQuotientMap {P₁ P₂ : CopointedEndofunctor C} (f : P₁ ⟶ P₂) :
    P₁.cokernelQuotient ⟶ P₂.cokernelQuotient :=
  let hcond (X : C) : P₁.counit.app X ≫ Limits.cokernel.π (P₂.counit.app X) = 0 := by
    have hw : f.left.app X ≫ P₂.counit.app X = P₁.counit.app X :=
      congrArg (fun η ↦ η.app X) (Over.w f)
    rw [← hw, Category.assoc, Limits.cokernel.condition, Limits.comp_zero]
  let φ : P₁.cokernelQuotient.toFunctor ⟶ P₂.cokernelQuotient.toFunctor :=
    { app X := Limits.cokernel.desc _ (Limits.cokernel.π (P₂.counit.app X)) (hcond X)
      naturality _ _ _ := (cancel_epi (Limits.cokernel.π (P₁.counit.app _))).mp (by simp) }
  Under.homMk φ (by ext X; exact Limits.cokernel.π_desc _ _ (hcond X))

/-- `P = (F, σ)` is a radical if `F(cokernel(σ_X))` is a zero object for every `X : C`. -/
class IsRadical (P : CopointedEndofunctor C) : Prop where
  /-- Every object `P.toFunctor.obj (Limits.cokernel (P.counit.app X))` is a zero object. -/
  isZero_obj_cokernel (X : C) : Limits.IsZero (P.toFunctor.obj (Limits.cokernel (P.counit.app X)))

/-- `P` is a radical iff `P.toFunctor.obj (Limits.cokernel (P.counit.app X))` is zero for all `X`.
-/
@[grind =] lemma isRadical_iff (P : CopointedEndofunctor C) :
    P.IsRadical ↔ ∀ X : C, Limits.IsZero (P.toFunctor.obj (Limits.cokernel (P.counit.app X))) :=
  ⟨fun h ↦ h.isZero_obj_cokernel, (⟨·⟩)⟩

/-- The identity copointed endofunctor `(𝟭 C, 𝟙 (𝟭 C))` is a radical (hence idempotent radical). -/
instance instIsRadicalId : (id C).IsRadical where
  isZero_obj_cokernel X := Limits.isZero_cokernel_of_epi (𝟙 X)

/-- **Radical--idempotence duality**: `[P.IsSubfunctorOfId]` satisfies
`P.IsRadical ↔ P.cokernelQuotient.IsIdempotent`. -/
theorem isRadical_iff_isIdempotent_cokernelQuotient (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] : P.IsRadical ↔ P.cokernelQuotient.IsIdempotent := by
  rw [isRadical_iff, ← P.cokernelQuotient.isIdempotentQuotientFunctor_iff_isIdempotent,
    PointedEndofunctor.isIdempotentQuotientFunctor_iff]
  refine forall_congr' fun X ↦ ?_; rw [P.cokernelQuotient_map_unit_app X]; dsimp [cokernelQuotient]
  set Q := Limits.cokernel (P.counit.app X); refine ⟨fun hZero ↦ ?_, fun hIso ↦ ?_⟩
  · rw [← Limits.π_comp_cokernelIsoOfEq_inv (hZero.eq_zero_of_src (P.counit.app Q))]; infer_instance
  · let _ := hIso
    exact Limits.IsZero.of_mono_eq_zero _ (Limits.eq_zero_of_mono_cokernel (P.counit.app Q))
end CopointedEndofunctor
end CokernelQuotientAndRadicals

section KernelSubfunctor
variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [Limits.HasKernels C]
namespace PointedEndofunctor
/-- Associated kernel copointed endofunctor `(ker(τ), ι_τ)` sending `X ↦ kernel (Q.unit.app X)`. -/
noncomputable def kernelSubfunctor (Q : PointedEndofunctor C) : CopointedEndofunctor C :=
  let F : C ⥤ C :=
    { obj X := Limits.kernel (Q.unit.app X)
      map {X Y} f := Limits.kernel.lift (Q.unit.app Y) (Limits.kernel.ι (Q.unit.app X) ≫ f) (by
        have h : f ≫ Q.unit.app Y = Q.unit.app X ≫ Q.toFunctor.map f := Q.unit.naturality f
        rw [Category.assoc, h, ← Category.assoc, Limits.kernel.condition, Limits.zero_comp])
      map_id X := (cancel_mono (Limits.kernel.ι (Q.unit.app X))).mp (by simp)
      map_comp _ _ := (cancel_mono (Limits.kernel.ι (Q.unit.app _))).mp (by simp) }
  CopointedEndofunctor.mk F
    { app X := Limits.kernel.ι (Q.unit.app X)
      naturality _ _ _ := Limits.kernel.lift_ι _ _ _ }

/-- Object action of `Q.kernelSubfunctor`: `X ↦ Limits.kernel (Q.unit.app X)`. -/
@[simp, grind =] lemma kernelSubfunctor_toFunctor_obj (Q : PointedEndofunctor C) (X : C) :
    Q.kernelSubfunctor.toFunctor.obj X = Limits.kernel (Q.unit.app X) := rfl

/-- Morphism action of `Q.kernelSubfunctor` via `Limits.kernel.lift`. -/
@[simp, grind =] lemma kernelSubfunctor_toFunctor_map (Q : PointedEndofunctor C)
    {X Y : C} (f : X ⟶ Y) :
    Q.kernelSubfunctor.toFunctor.map f =
      Limits.kernel.lift (Q.unit.app Y) (Limits.kernel.ι (Q.unit.app X) ≫ f) (by
        have h : f ≫ Q.unit.app Y = Q.unit.app X ≫ Q.toFunctor.map f := Q.unit.naturality f
        rw [Category.assoc, h, ← Category.assoc, Limits.kernel.condition, Limits.zero_comp]) := rfl

/-- Counit component of `Q.kernelSubfunctor` at `X` is `Limits.kernel.ι (Q.unit.app X)`. -/
@[simp, grind =] lemma kernelSubfunctor_counit_app (Q : PointedEndofunctor C) (X : C) :
    Q.kernelSubfunctor.counit.app X = Limits.kernel.ι (Q.unit.app X) := rfl

/-- Definitional characterization of `Q.kernelSubfunctor` at `X : C`. -/
lemma kernelSubfunctor_def (Q : PointedEndofunctor C) (X : C) :
    Q.kernelSubfunctor.toFunctor.obj X = Limits.kernel (Q.unit.app X) ∧
      Q.kernelSubfunctor.counit.app X = Limits.kernel.ι (Q.unit.app X) := ⟨rfl, rfl⟩

/-- The composite `Q.kernelSubfunctor.counit.app X ≫ Q.unit.app X` vanishes. -/
@[reassoc] lemma kernelSubfunctor_counit_comp_unit_app
    (Q : PointedEndofunctor C) (X : C) :
    Q.kernelSubfunctor.counit.app X ≫ Q.unit.app X = 0 := Limits.kernel.condition (Q.unit.app X)

/-- The associated kernel subfunctor `Q.kernelSubfunctor` is a subfunctor of `𝟭 C`. -/
instance instIsSubfunctorOfIdKernelSubfunctor (Q : PointedEndofunctor C) :
    Q.kernelSubfunctor.IsSubfunctorOfId :=
  ⟨fun X ↦ inferInstanceAs (Mono (Limits.kernel.ι (Q.unit.app X)))⟩

/-- Functorial action of `kernelSubfunctor` on `f : Q₁ ⟶ Q₂`. -/
noncomputable def kernelSubfunctorMap {Q₁ Q₂ : PointedEndofunctor C} (f : Q₁ ⟶ Q₂) :
    Q₁.kernelSubfunctor ⟶ Q₂.kernelSubfunctor :=
  let hcond (X : C) : Limits.kernel.ι (Q₁.unit.app X) ≫ Q₂.unit.app X = 0 := by
    have hw : Q₁.unit.app X ≫ f.right.app X = Q₂.unit.app X :=
      congrArg (fun η ↦ η.app X) (Under.w f)
    rw [← hw, ← Category.assoc, Limits.kernel.condition, Limits.zero_comp]
  let φ : Q₁.kernelSubfunctor.toFunctor ⟶ Q₂.kernelSubfunctor.toFunctor :=
    { app X := Limits.kernel.lift (Q₂.unit.app X) (Limits.kernel.ι (Q₁.unit.app X)) (hcond X)
      naturality _ _ _ := (cancel_mono (Limits.kernel.ι (Q₂.unit.app _))).mp (by simp) }
  Over.homMk φ (by ext X; exact Limits.kernel.lift_ι _ _ (hcond X))
end PointedEndofunctor
end KernelSubfunctor

section AbelianTheory
variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Abelian.Preradical
/-- Underlying copointed endofunctor `(Φ.r, Φ.ι)` of `Φ : Abelian.Preradical C`. -/
abbrev toCopointedEndofunctor (Φ : Preradical C) :
    CopointedEndofunctor C := Φ.obj

/-- Every preradical `Φ : Abelian.Preradical C` defines a subfunctor of `𝟭 C`. -/
instance instIsSubfunctorOfIdToCopointedEndofunctor (Φ : Preradical C) :
    Φ.toCopointedEndofunctor.IsSubfunctorOfId := ⟨fun X ↦ inferInstanceAs (Mono (Φ.ι.app X))⟩

/-- Round-trip identity `Φ.toCopointedEndofunctor.toMonoOver = Φ`. -/
@[simp, grind =] theorem toMonoOver_toCopointedEndofunctor
    (Φ : Preradical C) : Φ.toCopointedEndofunctor.toMonoOver = Φ := by
  rcases Φ with ⟨⟨_, ⟨⟨⟩⟩, _⟩, _⟩; rfl
end Abelian.Preradical

namespace CopointedEndofunctor
/-- Associated `Abelian.Preradical C` of a subfunctor `P` of `𝟭 C` in an abelian category. -/
abbrev toPreradical (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] : Abelian.Preradical C :=
  P.toMonoOver

/-- Categorical equivalence `SubfunctorOfId C ≌ Abelian.Preradical C`. -/
@[simps!] def subfunctorCatEquivPreradical : SubfunctorOfId C ≌ Abelian.Preradical C where
  functor := { obj P := let _ := P.property; P.obj.toMonoOver
               map f := MonoOver.homMk f.hom.left (Over.w f.hom)
               map_id _ := Subsingleton.elim _ _, map_comp _ _ := Subsingleton.elim _ _ }
  inverse := { obj Φ := ⟨Φ.toCopointedEndofunctor, inferInstance⟩
               map g := ObjectProperty.homMk g.hom
               map_id _ := Subsingleton.elim _ _, map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ MonoOver.isoMk (Iso.refl _) (Category.id_comp _))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Categorical equivalence `SubfunctorOfId C ≌ Subobject (𝟭 C)` via `Subobject.equivMonoOver`. -/
noncomputable def subfunctorCatEquivSubobjectId : SubfunctorOfId C ≌ Subobject (𝟭 C) :=
  subfunctorCatEquivPreradical.trans (Subobject.equivMonoOver (𝟭 C)).symm

/-- Order isomorphism `ThinSkeleton (SubfunctorOfId C) ≃o Subobject (𝟭 C)` via
`Subobject.equivMonoOver (𝟭 C)`. -/
noncomputable def thinSkeletonSubfunctorOrderIsoSubobjectId :
    ThinSkeleton (SubfunctorOfId C) ≃o Subobject (𝟭 C) :=
  let E := subfunctorCatEquivSubobjectId (C := C)
  { toFun := Quotient.lift E.functor.obj fun _ _ ⟨e⟩ ↦ Subobject.skeletal _ ⟨E.functor.mapIso e⟩
    invFun Q := ThinSkeleton.mk (E.inverse.obj Q)
    left_inv := Quotient.ind fun P ↦ Quotient.sound ⟨(E.unitIso.app P).symm⟩
    right_inv Q := Subobject.skeletal (𝟭 C) ⟨E.counitIso.app Q⟩
    map_rel_iff' {a b} := by
      induction a using Quotient.inductionOn with | _ P₁ =>
      induction b using Quotient.inductionOn with | _ P₂ =>
      change (E.functor.obj P₁ ≤ E.functor.obj P₂) ↔ Nonempty (P₁ ⟶ P₂)
      exact ⟨fun f ↦ ⟨E.functor.preimage (homOfLE f)⟩, fun ⟨g⟩ ↦ leOfHom (E.functor.map g)⟩ }

/-- Evaluation of `thinSkeletonSubfunctorOrderIsoSubobjectId` on a subfunctor class. -/
@[simp, grind =] theorem thinSkeletonSubfunctorOrderIsoSubobjectId_mk
    (P : CopointedEndofunctor C) [hP : P.IsSubfunctorOfId] :
    thinSkeletonSubfunctorOrderIsoSubobjectId (ThinSkeleton.mk ⟨P, hP⟩) =
      Subobject.mk P.counit := rfl

/-- Short complex `0 ⟶ P(X) ⟶ X ⟶ (Id / σ)(X) ⟶ 0` associated to `P` at `X : C`. -/
@[simps!] noncomputable def shortComplexObj (P : CopointedEndofunctor C) (X : C) : ShortComplex C :=
  ShortComplex.mk (P.counit.app X) (P.cokernelQuotient.unit.app X)
    (P.counit_comp_cokernelQuotient_unit_app X)

/-- For `[P.IsSubfunctorOfId]`, `0 ⟶ P(X) ⟶ X ⟶ P.cokernelQuotient(X) ⟶ 0` is short exact. -/
theorem shortExact_shortComplexObj (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] (X : C) :
    (P.shortComplexObj X).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel (P.counit.app X))
  mono_f := inferInstanceAs (Mono (P.counit.app X))
  epi_g := inferInstanceAs (Epi (Limits.cokernel.π (P.counit.app X)))

/-- Functor `C ⥤ ShortExactSequence C` sending `X` to `0 ⟶ P(X) ⟶ X ⟶ P.cokernelQuotient(X) ⟶ 0`. -/
noncomputable def shortExactSequenceFunctor (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] : C ⥤ ShortExactSequence C where
  obj X := ⟨P.shortComplexObj X, P.shortExact_shortComplexObj X⟩
  map f := ObjectProperty.homMk
    { τ₁ := P.toFunctor.map f, τ₂ := f, τ₃ := P.cokernelQuotient.toFunctor.map f
      comm₁₂ := P.counit.naturality f, comm₂₃ := (Limits.cokernel.π_desc _ _ _).symm }
  map_id X := ObjectProperty.hom_ext _ <| ShortComplex.hom_ext _ _
    (P.toFunctor.map_id X) rfl (P.cokernelQuotient.toFunctor.map_id X)
  map_comp f g := ObjectProperty.hom_ext _ <| ShortComplex.hom_ext _ _
    (P.toFunctor.map_comp f g) rfl (P.cokernelQuotient.toFunctor.map_comp f g)

/-- Underlying short complex of `P.shortExactSequenceFunctor.obj X`. -/
@[simp, grind =] theorem shortExactSequenceFunctor_obj_obj (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] (X : C) :
    (P.shortExactSequenceFunctor.obj X).obj = P.shortComplexObj X := rfl

/-- In `[Abelian C]`, `(P.cokernelQuotient).kernelSubfunctor ≅ P` compatibly with counits. -/
noncomputable def cokernelQuotientKernelSubfunctorIso (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] : P.cokernelQuotient.kernelSubfunctor ≅ P :=
  let K := P.cokernelQuotient.kernelSubfunctor
  let hlim (X : C) := (P.shortExact_shortComplexObj X).fIsKernel
  let isoObj (X : C) : K.toFunctor.obj X ≅ P.toFunctor.obj X :=
    Limits.IsLimit.conePointUniqueUpToIso (Limits.kernelIsKernel _) (hlim X)
  have hcomp (X : C) : (isoObj X).hom ≫ P.counit.app X = K.counit.app X :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp (Limits.kernelIsKernel _) (hlim X) .zero
  isoMk (NatIso.ofComponents isoObj (naturality_of_counit_comp (fun X ↦ (isoObj X).hom) hcomp))
    (by ext X; exact hcomp X)
end CopointedEndofunctor

namespace PointedEndofunctor
/-- Short complex `0 ⟶ Q.kernelSubfunctor(X) ⟶ X ⟶ Q(X) ⟶ 0` associated to `Q` at `X : C`. -/
@[simps!] noncomputable def shortComplexObj (Q : PointedEndofunctor C) (X : C) : ShortComplex C :=
  ShortComplex.mk (Q.kernelSubfunctor.counit.app X) (Q.unit.app X)
    (Q.kernelSubfunctor_counit_comp_unit_app X)

/-- For `[Q.IsQuotientFunctorOfId]`, `0 ⟶ Q.kernelSubfunctor(X) ⟶ X ⟶ Q(X) ⟶ 0` is short exact. -/
theorem shortExact_shortComplexObj (Q : PointedEndofunctor C) [Q.IsQuotientFunctorOfId] (X : C) :
    (Q.shortComplexObj X).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (Limits.kernelIsKernel (Q.unit.app X))
  mono_f := inferInstanceAs (Mono (Limits.kernel.ι (Q.unit.app X)))
  epi_g := inferInstanceAs (Epi (Q.unit.app X))

/-- In `[Abelian C]`, `(Q.kernelSubfunctor).cokernelQuotient ≅ Q` compatibly with units. -/
noncomputable def kernelSubfunctorCokernelQuotientIso (Q : PointedEndofunctor C)
    [Q.IsQuotientFunctorOfId] : Q.kernelSubfunctor.cokernelQuotient ≅ Q :=
  let F := Q.kernelSubfunctor.cokernelQuotient
  let hcolim (X : C) := (Q.shortExact_shortComplexObj X).gIsCokernel
  let isoObj (X : C) : F.toFunctor.obj X ≅ Q.toFunctor.obj X :=
    Limits.IsColimit.coconePointUniqueUpToIso (Limits.cokernelIsCokernel _) (hcolim X)
  have hcomp (X : C) : F.unit.app X ≫ (isoObj X).hom = Q.unit.app X :=
    Limits.IsColimit.comp_coconePointUniqueUpToIso_hom (Limits.cokernelIsCokernel _) (hcolim X) .one
  isoMk (NatIso.ofComponents isoObj (naturality_of_unit_comp (fun X ↦ (isoObj X).hom) hcomp))
    (by ext X; exact hcomp X)
end PointedEndofunctor

/-- Categorical equivalence `SubfunctorOfId C ≌ QuotientFunctorOfId C` via `cokernelQuotient` and
`kernelSubfunctor`. -/
@[simps!] noncomputable def CopointedEndofunctor.subfunctorCatEquivQuotientFunctorCat :
    CopointedEndofunctor.SubfunctorOfId C ≌ PointedEndofunctor.QuotientFunctorOfId C where
  functor := { obj P := ⟨P.obj.cokernelQuotient, inferInstance⟩
               map f := ObjectProperty.homMk (CopointedEndofunctor.cokernelQuotientMap f.hom)
               map_id _ := Subsingleton.elim _ _, map_comp _ _ := Subsingleton.elim _ _ }
  inverse := { obj Q := ⟨Q.obj.kernelSubfunctor, inferInstance⟩
               map g := ObjectProperty.homMk (PointedEndofunctor.kernelSubfunctorMap g.hom)
               map_id _ := Subsingleton.elim _ _, map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents
    (fun P ↦ let _ := P.property; ObjectProperty.isoMk _
      P.obj.cokernelQuotientKernelSubfunctorIso.symm) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun Q ↦ let _ := Q.property; ObjectProperty.isoMk _ Q.obj.kernelSubfunctorCokernelQuotientIso)
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _
namespace Abelian.Preradical
/-- Objectwise subobject `Subobject.mk (Φ.ι.app X) : Subobject X` of `Φ : Preradical C`. -/
noncomputable abbrev subobject (Φ : Preradical C) (X : C) : Subobject X := Subobject.mk (Φ.ι.app X)

/-- Definitional formula for `Φ.subobject X`. -/
lemma subobject_def (Φ : Preradical C) (X : C) : Φ.subobject X = Subobject.mk (Φ.ι.app X) := rfl

/-- Objectwise subobject factorization: `(Φ.subobject X).arrow ≫ f` factors through
`Φ.subobject Y` for every `f : X ⟶ Y`. -/
theorem factors_subobject_arrow_comp (Φ : Preradical C) ⦃X Y : C⦄ (f : X ⟶ Y) :
    (Φ.subobject Y).Factors ((Φ.subobject X).arrow ≫ f) := by
  have h : (Φ.subobject X).arrow ≫ f =
      (Subobject.underlyingIso (Φ.ι.app X)).hom ≫ Φ.ι.app X ≫ f := by simp
  rw [h]; exact Subobject.factors_of_factors_right _ ⟨Φ.r.map f, by simp⟩

/-- Construct `Preradical C` from a functorial family of subobjects `S : ∀ X : C, Subobject X`. -/
@[simps!] noncomputable def ofSubobjectFamily (S : ∀ X : C, Subobject X)
    (hS : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (S Y).Factors ((S X).arrow ≫ f)) : Preradical C :=
  let F : C ⥤ C :=
    { obj X := (S X : C), map f := (S _).factorThru ((S _).arrow ≫ f) (hS f),
      map_id _ := by ext; simp, map_comp _ _ := by ext; simp }
  let ι : F ⟶ 𝟭 C := { app X := (S X).arrow, naturality _ _ _ := by dsimp [F]; simp }
  have : Mono ι := NatTrans.mono_of_mono_app ι
  MonoOver.mk ι

/-- The objectwise subobject of `ofSubobjectFamily S hS` at `X` recovers `S X`. -/
@[simp, grind =] theorem ofSubobjectFamily_subobject (S : ∀ X : C, Subobject X)
    (hS : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (S Y).Factors ((S X).arrow ≫ f)) (X : C) :
    subobject (ofSubobjectFamily S hS) X = S X := Subobject.mk_arrow (S X)

/-- Order isomorphism between `Subobject (𝟭 C)` and functorial objectwise subobject families. -/
noncomputable def subobjectIdOrderIsoSubobjectFamily : Subobject (𝟭 C) ≃o
    { S : ∀ X : C, Subobject X // ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (S Y).Factors ((S X).arrow ≫ f) } where
  toFun P := ⟨_, factors_subobject_arrow_comp (Subobject.representative.obj P)⟩
  invFun S := Subobject.mk (ofSubobjectFamily S.val S.property).ι
  left_inv P := by
    let Φ : Preradical C := Subobject.representative.obj P
    let Ψ : Preradical C := ofSubobjectFamily (subobject Φ) (factors_subobject_arrow_comp Φ)
    let isoObj (X : C) : Ψ.toCopointedEndofunctor.toFunctor.obj X ≅
        Φ.toCopointedEndofunctor.toFunctor.obj X := Subobject.underlyingIso (Φ.ι.app X)
    have hcomp (X : C) : (isoObj X).hom ≫ Φ.toCopointedEndofunctor.counit.app X =
        Ψ.toCopointedEndofunctor.counit.app X := Subobject.underlyingIso_hom_comp_eq_mk (Φ.ι.app X)
    exact (Subobject.mk_eq_mk_of_comm Ψ.ι Φ.ι (NatIso.ofComponents isoObj
      (CopointedEndofunctor.naturality_of_counit_comp (fun X ↦ (isoObj X).hom) hcomp))
      (by ext X; exact hcomp X)).trans (Subobject.mk_arrow P)
  right_inv S := by
    rcases S with ⟨S, hS⟩; apply Subtype.ext; funext X
    let Ψ : Preradical C := ofSubobjectFamily S hS
    let e : Subobject.representative.obj (Subobject.mk Ψ.ι) ≅ Ψ := Subobject.representativeIso Ψ
    have : IsIso e.hom.hom.left := inferInstance
    have : IsIso (e.hom.hom.left.app X) := inferInstance
    exact (Subobject.mk_eq_mk_of_comm _ _ (asIso (e.hom.hom.left.app X))
      (congrArg (fun η ↦ η.app X) (MonoOver.w e.hom))).trans (ofSubobjectFamily_subobject S hS X)
  map_rel_iff' {P₁ P₂} := by
    let Φ₁ : Preradical C := Subobject.representative.obj P₁
    let Φ₂ : Preradical C := Subobject.representative.obj P₂
    refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
    · have hX : ∀ X : C, Subobject.mk (Φ₁.ι.app X) ≤ Subobject.mk (Φ₂.ι.app X) := h
      let fX (X : C) : Φ₁.r.obj X ⟶ Φ₂.r.obj X :=
        Subobject.ofMkLEMk (Φ₁.ι.app X) (Φ₂.ι.app X) (hX X)
      have h' : Subobject.mk Φ₁.ι ≤ Subobject.mk Φ₂.ι := Subobject.mk_le_mk_of_comm
        { app := fX
          naturality _ _ f := CopointedEndofunctor.naturality_of_counit_comp
            (F₁ := Φ₁.toCopointedEndofunctor) (F₂ := Φ₂.toCopointedEndofunctor) fX
            (fun X ↦ Subobject.ofMkLEMk_comp (hX X)) f }
        (by ext X; exact Subobject.ofMkLEMk_comp (hX X))
      simpa [Φ₁, Φ₂, Subobject.mk_arrow] using h'
    · have h' : Subobject.mk Φ₁.ι ≤ Subobject.mk Φ₂.ι := by simpa [Φ₁, Φ₂] using h
      exact Subobject.mk_le_mk_of_comm ((Subobject.ofMkLEMk Φ₁.ι Φ₂.ι h').app X)
        (congrArg (fun η ↦ η.app X) (Subobject.ofMkLEMk_comp h'))

/-- Five-way equivalence characterizing idempotence of a preradical `Φ : Preradical C`. -/
theorem isIdempotent_tfae (Φ : Preradical C) : List.TFAE
    [Φ.IsIdempotent, Φ.toCopointedEndofunctor.IsIdempotent,
     Φ.toCopointedEndofunctor.IsIdempotentSubfunctor,
     ∀ X : C, (Subobject.map (Φ.ι.app X)).obj (Subobject.mk (Φ.ι.app (Φ.r.obj X))) =
       Subobject.mk (Φ.ι.app X),
     ∀ X : C, Subobject.mk (Φ.ι.app (Φ.r.obj X)) = (⊤ : Subobject (Φ.r.obj X))] := by
  tfae_have 1 ↔ 2 := ⟨fun _ ↦ ⟨fun X ↦ inferInstanceAs (IsIso (Φ.r.map (Φ.ι.app X))),
    fun X ↦ inferInstanceAs (IsIso (Φ.ι.app (Φ.r.obj X)))⟩,
    fun h ↦ ⟨(NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ h.isIso_counit_app X⟩⟩
  tfae_have 2 ↔ 3 := Φ.toCopointedEndofunctor.isIdempotentSubfunctor_iff_isIdempotent.symm
  tfae_have 3 ↔ 5 := by
    rw [CopointedEndofunctor.isIdempotentSubfunctor_iff]; exact forall_congr' fun X ↦ by
      rw [Φ.r_map_ι_app X, Subobject.isIso_iff_mk_eq_top]
  tfae_have 4 ↔ 5 := forall_congr' fun X ↦ by
    rw [← Subobject.map_top (Φ.ι.app X), (Subobject.map_obj_injective (Φ.ι.app X)).eq_iff]
  tfae_finish

/-- `Φ : Preradical C` is idempotent iff `Φ.toCopointedEndofunctor` is idempotent. -/
theorem isIdempotent_iff_toCopointedEndofunctor (Φ : Preradical C) :
    Φ.IsIdempotent ↔ Φ.toCopointedEndofunctor.IsIdempotent := (Φ.isIdempotent_tfae).out 1 2

/-- `Φ : Preradical C` is idempotent iff `r(r(X)) = r(X)` as subobjects of `X` for all `X`. -/
theorem isIdempotent_iff_map_subobject_eq (Φ : Preradical C) :
    Φ.IsIdempotent ↔ ∀ X : C,
      (Subobject.map (Φ.ι.app X)).obj (Subobject.mk (Φ.ι.app (Φ.r.obj X))) =
        Subobject.mk (Φ.ι.app X) := (Φ.isIdempotent_tfae).out 1 4

/-- `Φ : Preradical C` is idempotent iff `Subobject.mk (Φ.ι.app (Φ.r.obj X)) = ⊤` for all `X`. -/
theorem isIdempotent_iff_subobject_r_eq_top (Φ : Preradical C) :
    Φ.IsIdempotent ↔ ∀ X : C, Subobject.mk (Φ.ι.app (Φ.r.obj X)) = ⊤ :=
  (Φ.isIdempotent_tfae).out 1 5

/-- Canonical isomorphism `Φ.toCopointedEndofunctor.cokernelQuotient ≅ (Φ.quotient, Φ.π)`. -/
noncomputable def cokernelQuotientIso (Φ : Preradical C) :
    Φ.toCopointedEndofunctor.cokernelQuotient ≅ PointedEndofunctor.mk Φ.quotient Φ.π :=
  let F := Φ.toCopointedEndofunctor.cokernelQuotient
  let G : PointedEndofunctor C := PointedEndofunctor.mk Φ.quotient Φ.π
  let isoObj (X : C) : F.toFunctor.obj X ≅ G.toFunctor.obj X :=
    (Limits.cokernelIsCokernel _).coconePointUniqueUpToIso (Φ.isColimitCokernelCoforkObj X)
  have hcomp (X : C) : F.unit.app X ≫ (isoObj X).hom = G.unit.app X :=
    (Limits.cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom
      (Φ.isColimitCokernelCoforkObj X) .one
  PointedEndofunctor.isoMk (NatIso.ofComponents isoObj
    (PointedEndofunctor.naturality_of_unit_comp (fun X ↦ (isoObj X).hom) hcomp))
    (by ext X; exact hcomp X)

/-- `Φ : Preradical C` is a radical iff `IsZero (Φ.r.obj (Φ.quotient.obj X))` for all `X : C`. -/
theorem isRadical_iff_forall_isZero (Φ : Preradical C) :
    isRadical C Φ ↔ ∀ X : C, Limits.IsZero (Φ.r.obj (Φ.quotient.obj X)) :=
  (isRadical_iff_isZero C Φ).trans (Functor.isZero_iff _)

/-- `Preradical.isRadical C Φ` agrees with `Φ.toCopointedEndofunctor.IsRadical`. -/
theorem isRadical_iff_toCopointedEndofunctor (Φ : Preradical C) :
    isRadical C Φ ↔ Φ.toCopointedEndofunctor.IsRadical := by
  rw [isRadical_iff_forall_isZero, CopointedEndofunctor.isRadical_iff]
  exact forall_congr' fun X ↦
    (Φ.r.mapIso ((PointedEndofunctor.toFunctorIso Φ.cokernelQuotientIso).app X)).symm.isZero_iff

/-- `Φ : Preradical C` is a radical iff `(Φ.quotient, Φ.π)` is idempotent. -/
theorem isRadical_iff_isIdempotent_quotient (Φ : Preradical C) :
    isRadical C Φ ↔ (PointedEndofunctor.mk Φ.quotient Φ.π).IsIdempotent :=
  Φ.isRadical_iff_toCopointedEndofunctor.trans <|
    Φ.toCopointedEndofunctor.isRadical_iff_isIdempotent_cokernelQuotient.trans
      (PointedEndofunctor.isIdempotent_iff_of_iso_of_isQuotientFunctorOfId Φ.cokernelQuotientIso)

/-- The top preradical `⊤ : Preradical C` is idempotent. -/
instance instIsIdempotentTop : (⊤ : Preradical C).IsIdempotent :=
  (isIdempotent_iff_toCopointedEndofunctor _).mpr CopointedEndofunctor.instIsIdempotentId

/-- The top preradical `⊤ : Preradical C` is a radical (hence an idempotent radical). -/
theorem isRadical_top : isRadical C (⊤ : Preradical C) :=
  (isRadical_iff_toCopointedEndofunctor _).mpr CopointedEndofunctor.instIsRadicalId
end Abelian.Preradical
end AbelianTheory
end CategoryTheory

namespace ModuleCat
open CategoryTheory Pointwise
universe v u

section CommRing
/-- Build a preradical on `ModuleCat.{v} A` from a functorial family of submodules. -/
def submodulePreradical {A : Type u} [CommRing A] (M : ∀ X : ModuleCat.{v} A, Submodule A X)
    (hM : ∀ {X Y : ModuleCat.{v} A} (f : X ⟶ Y) (x : X), x ∈ M X → f.hom x ∈ M Y) :
    Abelian.Preradical (ModuleCat.{v} A) :=
  let F : ModuleCat.{v} A ⥤ ModuleCat.{v} A :=
    { obj X := ModuleCat.of A ↥(M X)
      map f := ModuleCat.ofHom <|
        (f.hom.comp (M _).subtype).codRestrict (M _) fun x ↦ hM f x.val x.property
      map_id _ := by ext x; rfl, map_comp _ _ := by ext x; rfl }
  let ι : F ⟶ 𝟭 (ModuleCat.{v} A) :=
    { app X := ModuleCat.ofHom (M X).subtype, naturality _ _ _ := by ext x; rfl }
  have : Mono ι := @NatTrans.mono_of_mono_app _ _ _ _ _ _ ι
    (fun X ↦ ModuleCat.mono_as_hom'_subtype (M X))
  MonoOver.mk ι

private lemma subobject_submodulePreradical_eq {A : Type u} [CommRing A]
    {M : ∀ X : ModuleCat.{v} A, Submodule A X}
    {hM : ∀ {X Y : ModuleCat.{v} A} (f : X ⟶ Y) (x : X), x ∈ M X → f.hom x ∈ M Y}
    {X : ModuleCat.{v} A} {S : Subobject X} (N : Submodule A X) (hMN : M X = N)
    (e : (S : ModuleCat.{v} A) ≅ ModuleCat.of A ↥N)
    (he : e.hom ≫ ModuleCat.ofHom N.subtype = S.arrow) :
    (submodulePreradical M hM).subobject X = S := by
  have : Mono (ModuleCat.ofHom (M X).subtype) := ModuleCat.mono_as_hom'_subtype (M X)
  refine (Subobject.mk_eq_mk_of_comm (ModuleCat.ofHom (M X).subtype) S.arrow
    ((LinearEquiv.ofEq _ _ hMN).toModuleIso ≪≫ e.symm) ?_).trans (Subobject.mk_arrow S)
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]
  ext x; rfl

/-- The `r`-torsion submodule `ker(r • id_X) = {x : X | r • x = 0}` of `X : ModuleCat.{v} A`. -/
def torsionSubmodule (A : Type u) [CommRing A] (r : A) (X : ModuleCat.{v} A) : Submodule A X :=
  LinearMap.ker (LinearMap.lsmul A X r)

/-- Definitional formula for `torsionSubmodule A r X`. -/
lemma torsionSubmodule_def (A : Type u) [CommRing A] (r : A) (X : ModuleCat.{v} A) :
    torsionSubmodule A r X = LinearMap.ker (LinearMap.lsmul A X r) := rfl

/-- An element `x : X` belongs to `torsionSubmodule A r X` iff `r • x = 0`. -/
@[simp, grind =] lemma mem_torsionSubmodule_iff {A : Type u} [CommRing A] {r : A}
    {X : ModuleCat.{v} A} (x : X) :
    x ∈ torsionSubmodule A r X ↔ r • x = 0 := LinearMap.mem_ker

/-- The `r`-torsion preradical `X ↦ ker(r • 𝟙 X)` on `ModuleCat.{v} A`. -/
def torsionPreradical (A : Type u) [CommRing A] (r : A) : Abelian.Preradical (ModuleCat.{v} A) :=
  submodulePreradical (torsionSubmodule A r) fun f _ hx ↦ by
    rw [mem_torsionSubmodule_iff] at hx ⊢; rw [← (Hom.hom f).map_smul, hx, map_zero]

/-- Definitional characterization of `torsionPreradical A r` at `X`. -/
lemma torsionPreradical_def (A : Type u) [CommRing A] (r : A) (X : ModuleCat.{v} A) :
    (torsionPreradical.{v, u} A r).r.obj X = .of A ↥(torsionSubmodule A r X) ∧
      (torsionPreradical.{v, u} A r).ι.app X = ofHom (torsionSubmodule A r X).subtype := ⟨rfl, rfl⟩

/-- Object action of `torsionPreradical A r`: `X ↦ ModuleCat.of A ↥(torsionSubmodule A r X)`. -/
@[simp, grind =] lemma torsionPreradical_r_obj (A : Type u) [CommRing A] (r : A)
    (X : ModuleCat.{v} A) :
    (torsionPreradical.{v, u} A r).r.obj X = ModuleCat.of A ↥(torsionSubmodule A r X) := rfl

/-- Inclusion component of `torsionPreradical A r` at `X` is the submodule subtype map. -/
@[simp, grind =] lemma torsionPreradical_ι_app (A : Type u) [CommRing A] (r : A)
    (X : ModuleCat.{v} A) :
    (torsionPreradical.{v, u} A r).ι.app X = ModuleCat.ofHom (torsionSubmodule A r X).subtype := rfl

/-- Objectwise subobject of `torsionPreradical A r` equals `Limits.kernelSubobject (r • 𝟙 X)`. -/
theorem torsionPreradical_subobject_eq_kernelSubobject (A : Type u) [CommRing A] (r : A)
    (X : ModuleCat.{v} A) :
    (torsionPreradical.{v, u} A r).subobject X = Limits.kernelSubobject (r • 𝟙 X) :=
  subobject_submodulePreradical_eq (LinearMap.ker (r • (𝟙 X : X ⟶ X)).hom) (by ext; simp)
    (Limits.kernelSubobjectIso (r • 𝟙 X) ≪≫ ModuleCat.kernelIsoKer (r • 𝟙 X))
    (by rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      Limits.kernelSubobject_arrow])

/-- `torsionPreradical A r` on `ModuleCat.{v} A` is idempotent for every `r : A`. -/
instance instIsIdempotentTorsionPreradical (A : Type u) [CommRing A] (r : A) :
    (torsionPreradical.{v, u} A r).IsIdempotent := by
  rw [Abelian.Preradical.isIdempotent_iff_toCopointedEndofunctor,
    ← CopointedEndofunctor.isIdempotentSubfunctor_iff_isIdempotent,
    CopointedEndofunctor.isIdempotentSubfunctor_iff]
  intro X; change IsIso ((torsionPreradical A r).r.map ((torsionPreradical A r).ι.app X))
  rw [(torsionPreradical A r).r_map_ι_app X]
  exact ⟨ModuleCat.ofHom <| LinearMap.id.codRestrict
    (torsionSubmodule A r ((torsionPreradical A r).r.obj X))
    (fun x ↦ by rw [mem_torsionSubmodule_iff]; exact Subtype.ext x.property),
    by ext x; rfl, by ext x; rfl⟩

/-- The `r`-image submodule `im(r • id_X) = r • ⊤` of `X : ModuleCat.{v} A`. -/
def imageSubmodule (A : Type u) [CommRing A] (r : A) (X : ModuleCat.{v} A) : Submodule A X :=
  LinearMap.range (LinearMap.lsmul A X r)

/-- Definitional formula for `imageSubmodule A r X`. -/
lemma imageSubmodule_def (A : Type u) [CommRing A] (r : A) (X : ModuleCat.{v} A) :
    imageSubmodule A r X = LinearMap.range (LinearMap.lsmul A X r) := rfl

/-- An element `x : X` belongs to `imageSubmodule A r X` iff `∃ y, r • y = x`. -/
@[grind =] lemma mem_imageSubmodule_iff {A : Type u} [CommRing A] {r : A}
    {X : ModuleCat.{v} A} (x : X) :
    x ∈ imageSubmodule A r X ↔ ∃ y : X, r • y = x := LinearMap.mem_range

/-- `imageSubmodule A r X` coincides with `r • (⊤ : Submodule A X)`. -/
theorem imageSubmodule_eq_smul_top (A : Type u) [CommRing A] (r : A) (X : ModuleCat.{v} A) :
    imageSubmodule A r X = r • (⊤ : Submodule A X) := by
  ext x; rw [mem_imageSubmodule_iff, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy⟩, fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩⟩

/-- The `r`-image preradical `X ↦ im(r • 𝟙 X)` on `ModuleCat.{v} A`. -/
def imagePreradical (A : Type u) [CommRing A] (r : A) : Abelian.Preradical (ModuleCat.{v} A) :=
  submodulePreradical (imageSubmodule A r) fun f _ ⟨y, hy⟩ ↦
    ⟨f.hom y, by change r • f.hom y = f.hom _; rw [← (Hom.hom f).map_smul, ← hy]; rfl⟩

/-- Definitional characterization of `imagePreradical A r` at `X`. -/
lemma imagePreradical_def (A : Type u) [CommRing A] (r : A) (X : ModuleCat.{v} A) :
    (imagePreradical.{v, u} A r).r.obj X = .of A ↥(imageSubmodule A r X) ∧
      (imagePreradical.{v, u} A r).ι.app X = ofHom (imageSubmodule A r X).subtype := ⟨rfl, rfl⟩

/-- Object action of `imagePreradical A r`: `X ↦ ModuleCat.of A ↥(imageSubmodule A r X)`. -/
@[simp, grind =] lemma imagePreradical_r_obj (A : Type u) [CommRing A] (r : A)
    (X : ModuleCat.{v} A) :
    (imagePreradical.{v, u} A r).r.obj X = ModuleCat.of A ↥(imageSubmodule A r X) := rfl

/-- Inclusion component of `imagePreradical A r` at `X` is the submodule subtype map. -/
@[simp, grind =] lemma imagePreradical_ι_app (A : Type u) [CommRing A] (r : A)
    (X : ModuleCat.{v} A) :
    (imagePreradical.{v, u} A r).ι.app X = ModuleCat.ofHom (imageSubmodule A r X).subtype := rfl

/-- Objectwise subobject of `imagePreradical A r` equals `Limits.imageSubobject (r • 𝟙 X)`. -/
theorem imagePreradical_subobject_eq_imageSubobject (A : Type u) [CommRing A] (r : A)
    (X : ModuleCat.{v} A) :
    (imagePreradical.{v, u} A r).subobject X = Limits.imageSubobject (r • 𝟙 X) :=
  subobject_submodulePreradical_eq.{v, u} (M := imageSubmodule A r)
    (hM := fun f _ ⟨y, hy⟩ ↦
      ⟨f.hom y, by change r • f.hom y = f.hom _; rw [← (Hom.hom f).map_smul, ← hy]; rfl⟩)
    (LinearMap.range (r • (𝟙 X : X ⟶ X)).hom) (by ext; simp [mem_imageSubmodule_iff])
    (Limits.imageSubobjectIso (r • 𝟙 X) ≪≫ ModuleCat.imageIsoRange (r • 𝟙 X))
    (by rw [Iso.trans_hom, Category.assoc, ModuleCat.imageIsoRange_hom_subtype,
      Limits.imageSubobject_arrow])

/-- `imagePreradical A r` on `ModuleCat.{v} A` is a radical for every `r : A`. -/
theorem isRadical_imagePreradical (A : Type u) [CommRing A] (r : A) :
    Abelian.Preradical.isRadical (ModuleCat.{v} A) (imagePreradical.{v, u} A r) := by
  rw [Abelian.Preradical.isRadical_iff_toCopointedEndofunctor, CopointedEndofunctor.isRadical_iff]
  intro X; set ιX := (imagePreradical.{v, u} A r).toCopointedEndofunctor.counit.app X
  set π := Limits.cokernel.π ιX; rw [Limits.IsZero.iff_id_eq_zero]; ext y; apply Subtype.ext
  rcases y.property with ⟨q, hq⟩; obtain ⟨x, rfl⟩ :=
      ((ModuleCat.epi_iff_surjective π).mp inferInstance) q
  have hrx : π.hom (r • x) = 0 := by
    have hcond : (ιX ≫ π).hom ⟨r • x, ⟨x, rfl⟩⟩ = 0 := by rw [Limits.cokernel.condition]; rfl
    exact hcond
  change y.val = 0; have hq' : r • π.hom x = y.val := hq; rw [← hq', ← (Hom.hom π).map_smul, hrx]

/-- For `r ≠ 0` and `r ^ 2 = 0`, `torsionPreradical A r` on `ModuleCat.{max u v} A` is **not** a
radical. -/
theorem not_isRadical_torsionPreradical {A : Type u} [CommRing A] {r : A}
    (hr : r ≠ 0) (hr2 : r ^ 2 = 0) :
    ¬ Abelian.Preradical.isRadical (ModuleCat.{max u v} A)
      (torsionPreradical.{max u v, u} A r) := fun hRad ↦ by
  rw [Abelian.Preradical.isRadical_iff_toCopointedEndofunctor,
    CopointedEndofunctor.isRadical_iff] at hRad
  let X : ModuleCat.{max u v} A := ModuleCat.of A (ULift.{v} A)
  set ιX := (torsionPreradical.{max u v, u} A r).toCopointedEndofunctor.counit.app X
  set Q := Limits.cokernel ιX; set π := Limits.cokernel.π ιX
  have hr_mem : (ULift.up r : X) ∈ torsionSubmodule A r X := by
    rw [mem_torsionSubmodule_iff]; ext; change r * r = 0; rwa [← sq]
  have hq1_tor : π.hom (ULift.up 1) ∈ torsionSubmodule A r Q := by
    rw [mem_torsionSubmodule_iff, ← (Hom.hom π).map_smul]
    have h1 : (r • ULift.up (1 : A) : X) = ULift.up r := by ext; exact mul_one r
    have hcond : (ιX ≫ π).hom ⟨ULift.up r, hr_mem⟩ = 0 := by rw [Limits.cokernel.condition]; rfl
    rw [h1]; exact hcond
  have hq1_zero : π.hom (ULift.up 1) = 0 := by
    have hid := (Limits.IsZero.iff_id_eq_zero _).mp (hRad X)
    have hz : Hom.hom (𝟙 ((torsionPreradical.{max u v, u} A r).toCopointedEndofunctor.toFunctor.obj
        Q)) ⟨π.hom (ULift.up 1), hq1_tor⟩ = 0 := by rw [hid]; rfl
    exact congrArg Subtype.val hz
  let φ : X ⟶ X := ModuleCat.ofHom (LinearMap.lsmul A X r)
  let ψ : Q ⟶ X := Limits.cokernel.desc ιX φ (ModuleCat.hom_ext (LinearMap.ext fun z ↦ z.property))
  have hr0 : (ULift.up r : X) = 0 := by
    have hψπ : (π ≫ ψ).hom (ULift.up 1) = φ.hom (ULift.up 1) := by rw [Limits.cokernel.π_desc]
    have h1 : φ.hom (ULift.up 1) = ULift.up r := by ext; exact mul_one r
    rw [← h1, ← hψπ]; change ψ.hom (π.hom (ULift.up 1)) = 0; rw [hq1_zero, map_zero]
  exact hr (congrArg ULift.down hr0)

/-- Whenever `r ≠ 0` and `r ^ 2 = 0`, `imagePreradical A r` on `ModuleCat.{max u v} A` is **not**
idempotent. -/
theorem not_isIdempotent_imagePreradical {A : Type u} [CommRing A] {r : A}
    (hr : r ≠ 0) (hr2 : r ^ 2 = 0) :
    ¬ (imagePreradical.{max u v, u} A r).IsIdempotent := fun hIdem ↦ by
  let X : ModuleCat.{max u v} A := ModuleCat.of A (ULift.{v} A)
  let w : (imagePreradical.{max u v, u} A r).r.obj X :=
    ⟨ULift.up r, ⟨ULift.up 1, by ext; exact mul_one r⟩⟩
  obtain ⟨z, hz⟩ := ((ModuleCat.epi_iff_surjective ((imagePreradical.{max u v, u} A r).ι.app
    ((imagePreradical.{max u v, u} A r).r.obj X))).mp inferInstance) w
  rcases z.property with ⟨u, hu⟩; rcases u.property with ⟨x, hx⟩
  have hw : w.val = 0 := by
    have hz' : z.val = w := hz; have hu' : r • u = z.val := hu
    have h1 : w.val = r • u.val := congrArg Subtype.val (hz'.symm.trans hu'.symm)
    have hx' : r • x = u.val := hx
    rw [h1, ← hx', smul_smul, ← sq, hr2, zero_smul]
  exact hr (congrArg ULift.down hw)
end CommRing

section ZModFourSeparation
/-- On `ModuleCat.{v} (ZMod 4)`, the `2`-torsion preradical `ker(2 • -)` is idempotent. -/
theorem isIdempotent_torsionPreradical_zmodFour_two :
    (torsionPreradical.{v, 0} (ZMod 4) 2).IsIdempotent := inferInstance

/-- On `ModuleCat.{v} (ZMod 4)`, the `2`-torsion preradical `ker(2 • -)` is **not** a radical. -/
theorem not_isRadical_torsionPreradical_zmodFour_two :
    ¬ Abelian.Preradical.isRadical _ (torsionPreradical.{v, 0} (ZMod 4) 2) :=
  not_isRadical_torsionPreradical.{v, 0} (by decide) (by decide)

/-- On `ModuleCat.{v} (ZMod 4)`, the `2`-image preradical `im(2 • -)` is a radical. -/
theorem isRadical_imagePreradical_zmodFour_two :
    Abelian.Preradical.isRadical _ (imagePreradical.{v, 0} (ZMod 4) 2) :=
  isRadical_imagePreradical (ZMod 4) 2

/-- On `ModuleCat.{v} (ZMod 4)`, the `2`-image preradical `im(2 • -)` is **not** idempotent. -/
theorem not_isIdempotent_imagePreradical_zmodFour_two :
    ¬ (imagePreradical.{v, 0} (ZMod 4) 2).IsIdempotent :=
  not_isIdempotent_imagePreradical.{v, 0} (by decide) (by decide)

/-- On `ModuleCat.{v} (ZMod 4)`, `(𝟭, 0)` is not a subfunctor of `𝟭`. -/
theorem not_isSubfunctorOfId_zero_zmodFour :
    ¬ (CopointedEndofunctor.mk (𝟭 (ModuleCat.{v} (ZMod 4))) 0).IsSubfunctorOfId := fun h ↦ by
  let X : ModuleCat.{v} (ZMod 4) := ModuleCat.of (ZMod 4) (ULift.{v} (ZMod 4))
  have h10 : (1 : ZMod 4) = 0 := congrArg ULift.down <|
    ((ModuleCat.mono_iff_injective (0 : X ⟶ X)).mp (h.mono_counit_app X)) rfl
  exact absurd h10 (by decide)

/-- On `ModuleCat.{v} (ZMod 4)`, `(𝟭, 0)` is not a quotient functor of `𝟭`. -/
theorem not_isQuotientFunctorOfId_zero_zmodFour :
    ¬ (PointedEndofunctor.mk (𝟭 (ModuleCat.{v} (ZMod 4))) 0).IsQuotientFunctorOfId := fun h ↦ by
  let X : ModuleCat.{v} (ZMod 4) := ModuleCat.of (ZMod 4) (ULift.{v} (ZMod 4))
  obtain ⟨_, hx⟩ := ((ModuleCat.epi_iff_surjective (0 : X ⟶ X)).mp (h.epi_unit_app X))
    (ULift.up (1 : ZMod 4))
  have h01 : (0 : ZMod 4) = 1 := congrArg ULift.down hx
  exact absurd h01 (by decide)

/-- On `ModuleCat.{v} (ZMod 4)`, the copointed endofunctor of `imagePreradical (ZMod 4) 2` is
**not** an idempotent subfunctor of `𝟭`. -/
theorem not_isIdempotentSubfunctor_imagePreradical_zmodFour_two :
    ¬ (imagePreradical.{v, 0} (ZMod 4) 2).toCopointedEndofunctor.IsIdempotentSubfunctor := by
  rw [CopointedEndofunctor.isIdempotentSubfunctor_iff_isIdempotent,
    ← Abelian.Preradical.isIdempotent_iff_toCopointedEndofunctor]
  exact not_isIdempotent_imagePreradical_zmodFour_two

/-- On `ModuleCat.{v} (ZMod 4)`, the cokernel quotient functor of `torsionPreradical (ZMod 4) 2`
is **not** an idempotent quotient functor of `𝟭`. -/
theorem not_isIdempotentQuotientFunctor_torsionPreradical_zmodFour_two :
    ¬ PointedEndofunctor.IsIdempotentQuotientFunctor
      (torsionPreradical.{v, 0} (ZMod 4) 2).toCopointedEndofunctor.cokernelQuotient := by
  rw [PointedEndofunctor.isIdempotentQuotientFunctor_iff_isIdempotent,
    ← CopointedEndofunctor.isRadical_iff_isIdempotent_cokernelQuotient,
    ← Abelian.Preradical.isRadical_iff_toCopointedEndofunctor]
  exact not_isRadical_torsionPreradical_zmodFour_two
end ZModFourSeparation
end ModuleCat
