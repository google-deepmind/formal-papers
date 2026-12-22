module

public import PaperLib.CategoryTheory.Abelian.LocallyNoetherian
public import PaperLib.CategoryTheory.Abelian.ObjectLength.ModuleBridge

import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Locally Finite Abelian Categories: Chain Conditions and Serre Subobject Posets

This module develops complete subobject suprema (`HasSubobjectLUB`), finitely generated objects via
directed subobject unions (`IsFGObject`, `isFGObject`), general (non-cocomplete) Noetherian, length,
locally Noetherian, and locally finite abelian categories (`IsNoetherianAbelianCat`,
`IsLengthAbelianCat`, `IsLocallyNoetherianAbelian`, `IsLocallyFiniteAbelian`), Grothendieck locally
finite abelian categories (`IsLocallyFiniteCat`), small filtered posets of Serre and finite-length
subobjects (`SerreSubobject`, `FiniteLengthSubobject`), and `ModuleCat` chain-condition bridges.

## Main declarations

- `CategoryTheory.HasSubobjectLUB`, `CategoryTheory.IsFGObject`, `CategoryTheory.isFGObject`,
  `CategoryTheory.IsFGObject.iff_of_subobjectOrderIso`,
  `CategoryTheory.IsNoetherianObject.isFGObject`, `CategoryTheory.isFGObject_of_epi`,
  `ModuleCat.isFGObject_iff`: subobject LUBs, finitely generated objects via directed subobject
  unions, quotient and equivalence permanence, and `Module.Finite`.
- `CategoryTheory.IsNoetherianAbelianCat`, `CategoryTheory.IsLengthAbelianCat`,
  `CategoryTheory.IsLocallyNoetherianAbelian`, `CategoryTheory.IsLocallyFiniteAbelian`,
  `CategoryTheory.IsLocallyFiniteCat`: general and Grothendieck locally Noetherian and locally
  finite abelian categories, separating characterizations, and equivalence invariance.
- `CategoryTheory.SerreSubobject`, `CategoryTheory.FiniteLengthSubobject`,
  `CategoryTheory.FiniteLengthSubobject.isColimitCocone`: small filtered posets of Serre and
  finite-length subobjects and filtered colimit presentations in locally finite Grothendieck
  categories.
- `ModuleCat.isLocallyNoetherianAbelian_iff`, `ModuleCat.isLocallyFiniteCat_iff`,
  `ModuleCat.isLocallyFiniteAbelian_iff`: module-category chain-condition equivalences via
  Hopkins–Levitzki.
-/

@[expose] public section

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace CategoryTheory

/-! ### Complete subobject suprema and finitely generated objects -/

section FGObject

section GeneralCategory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- `HasSubobjectLUB X` asserts that every subset of `Subobject X` admits a least upper bound. -/
@[mk_iff]
class HasSubobjectLUB (X : C) : Prop where
  /-- Every subset of `Subobject X` admits a least upper bound. -/
  exists_isLUB : ∀ S : Set (Subobject X), ∃ U : Subobject X, IsLUB S U

/-- Any category with small coproducts, images, and well-powered subobjects satisfies
`HasSubobjectLUB` for every object. -/
instance instHasSubobjectLUB [LocallySmall.{w} C] [WellPowered.{w} C] [HasImages C]
    [HasCoproducts.{w} C] (X : C) : HasSubobjectLUB X where
  exists_isLUB S := ⟨Subobject.sSup.{w} S, Subobject.le_sSup.{w} S, Subobject.sSup_le.{w} S⟩

/-- An object `X` of `C` is **finitely generated** if every nonempty upward-directed subset of
`Subobject X` with least upper bound `⊤` contains `⊤`. -/
@[mk_iff]
class IsFGObject (X : C) : Prop where
  /-- Any nonempty upward-directed set of subobjects of `X` with LUB `⊤` contains `⊤`. -/
  top_mem_of_isLUB :
    ∀ {S : Set (Subobject X)}, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S ⊤ → ⊤ ∈ S

/-- The object property of finitely generated objects in `C`. -/
def isFGObject : ObjectProperty C := fun X ↦ IsFGObject X

@[simp, grind =]
theorem mem_isFGObject_iff (X : C) : isFGObject X ↔ IsFGObject X := Iff.rfl

/-- `X` is finitely generated if and only if `⊤ : Subobject X` is a compact element. -/
theorem isFGObject_iff_isCompactElement_top (X : C) :
    IsFGObject X ↔ IsCompactElement (⊤ : Subobject X) := by
  rw [isFGObject_iff, IsCompactElement]
  refine ⟨fun h S u hne hdir hlub htop ↦ ?_, fun h S hne hdir hlub ↦ ?_⟩
  · obtain rfl := top_unique htop
    exact ⟨⊤, h hne hdir hlub, le_rfl⟩
  · obtain ⟨x, hx, htop⟩ := h S ⊤ hne hdir hlub le_rfl
    exact top_unique htop ▸ hx

/-- For finitely generated `X`, any nonempty directed family `s : I → Subobject X` with
`IsLUB (Set.range s) ⊤` attains `⊤`. -/
theorem IsFGObject.exists_eq_top_of_isLUB {X : C} [IsFGObject X] {I : Sort*} [Nonempty I]
    {s : I → Subobject X} (hs : Directed (· ≤ ·) s) (hlub : IsLUB (Set.range s) ⊤) :
    ∃ i : I, s i = ⊤ :=
  IsFGObject.top_mem_of_isLUB (Set.range_nonempty s) hs.directedOn_range hlub

/-- For finitely generated `X` with complete subobject lattice, any nonempty directed family
`s : I → Subobject X` with `⨆ i, s i = ⊤` attains `⊤`. -/
theorem IsFGObject.exists_eq_top_of_iSup_eq_top [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasWidePullbacks.{w} C] [HasImages C] [HasCoproducts.{w} C] [InitialMonoClass C]
    {X : C} [IsFGObject X] {I : Sort*} [Nonempty I] {s : I → Subobject X}
    (hs : Directed (· ≤ ·) s) (hsup : ⨆ i, s i = ⊤) : ∃ i : I, s i = ⊤ :=
  IsFGObject.exists_eq_top_of_isLUB hs (hsup ▸ isLUB_iSup)

/-- `sSup` characterization of `IsFGObject X` when `Subobject X` is a complete lattice. -/
theorem isFGObject_iff_sSup [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasImages C] [HasCoproducts.{w} C] [InitialMonoClass C] (X : C) :
    IsFGObject X ↔
      ∀ S : Set (Subobject X), S.Nonempty → DirectedOn (· ≤ ·) S → sSup S = ⊤ → ⊤ ∈ S := by
  simp only [isFGObject_iff, isLUB_iff_sSup_eq]

/-- Indexed `iSup` characterization of `IsFGObject X` when `Subobject X` is a complete lattice. -/
theorem isFGObject_iff_iSup [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasImages C] [HasCoproducts.{w} C] [InitialMonoClass C] (X : C) :
    IsFGObject X ↔
      ∀ {I : Type w} [Nonempty I] (s : I → Subobject X),
        Directed (· ≤ ·) s → ⨆ i, s i = ⊤ → ∃ i, s i = ⊤ := by
  rw [isFGObject_iff_sSup]
  refine ⟨fun h I _ s hs hsup ↦ ?_, fun h S hne hdir hsup ↦ ?_⟩
  · have : IsFGObject X := (isFGObject_iff_sSup X).mpr h
    exact IsFGObject.exists_eq_top_of_iSup_eq_top hs hsup
  · have : Small.{w} S := small_subset (Set.subset_univ S)
    let I : Type w := Shrink.{w} S
    have : Nonempty I := Nonempty.map (equivShrink S) hne.to_subtype
    let s : I → Subobject X := fun i ↦ ((equivShrink S).symm i).val
    have hs : Directed (· ≤ ·) s := fun i₁ i₂ ↦ by
      obtain ⟨z, hz, h₁, h₂⟩ :=
          hdir ((equivShrink S).symm i₁).val ((equivShrink S).symm i₁).property
        ((equivShrink S).symm i₂).val ((equivShrink S).symm i₂).property
      exact ⟨equivShrink S ⟨z, hz⟩, by simpa [s] using h₁, by simpa [s] using h₂⟩
    have hiSup : (⨆ i : I, s i) = ⊤ := by
      rw [← hsup, sSup_eq_iSup']
      exact (equivShrink S).symm.iSup_comp (g := fun x : S ↦ (x : Subobject X))
    obtain ⟨i, hi⟩ := h s hs hiSup
    exact hi ▸ ((equivShrink S).symm i).property

/-- Every Noetherian object in a category is finitely generated. -/
instance IsNoetherianObject.isFGObject {X : C} [IsNoetherianObject X] : IsFGObject X where
  top_mem_of_isLUB {S} hne hdir hlub := by
    have : Nonempty S := hne.to_subtype
    have : WellFoundedGT (Subobject X) := isNoetherianObject.prop_of_is X
    obtain ⟨⟨x, hx⟩, rfl⟩ := (directedOn_iff_directed.mp hdir).exists_eq_top_of_unique_upperBound
      fun b hb ↦ top_unique (hlub.2 fun y hy ↦ hb ⟨y, hy⟩)
    exact hx

/-- Every zero object in a category is finitely generated. -/
theorem isFGObject_of_isZero {X : C} (hX : IsZero X) : IsFGObject X :=
  have := isNoetherianObject_of_isZero hX
  inferInstance

/-- `isFGObject` contains zero objects. -/
instance instContainsZeroIsFGObject [HasZeroObject C] :
    (isFGObject (C := C)).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, isFGObject_of_isZero (isZero_zero C)⟩

private lemma top_mem_of_isLUB_imp_of_orderIso {α β : Type*} [PartialOrder α] [OrderTop α]
    [PartialOrder β] [OrderTop β] (e : α ≃o β)
    (h : ∀ {S : Set α}, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S ⊤ → ⊤ ∈ S)
    {T : Set β} (hne : T.Nonempty) (hdir : DirectedOn (· ≤ ·) T) (hlub : IsLUB T ⊤) :
    ⊤ ∈ T := by
  have heTop : e ⊤ = ⊤ := top_unique (e.symm_apply_le.mp le_top)
  have hdir' : DirectedOn (· ≤ ·) (e.symm '' T) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.symm.monotone hxz, e.symm.monotone hyz⟩
  have hlub' : IsLUB (e.symm '' T) ⊤ := ⟨fun _ _ ↦ le_top, fun b hb ↦ by
    rw [← e.le_iff_le, heTop]
    exact hlub.2 fun y hy ↦ (e.apply_symm_apply y).symm.le.trans (e.monotone (hb ⟨y, hy, rfl⟩))⟩
  obtain ⟨y, hy, hy_top⟩ := h (hne.image _) hdir' hlub'
  have : y = ⊤ := by rw [← e.apply_symm_apply y, hy_top, heTop]
  exact this ▸ hy

private lemma top_mem_of_isLUB_iff_of_orderIso {α β : Type*} [PartialOrder α] [OrderTop α]
    [PartialOrder β] [OrderTop β] (e : α ≃o β) :
    (∀ {S : Set α}, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S ⊤ → ⊤ ∈ S) ↔
      (∀ {T : Set β}, T.Nonempty → DirectedOn (· ≤ ·) T → IsLUB T ⊤ → ⊤ ∈ T) :=
  ⟨top_mem_of_isLUB_imp_of_orderIso e, top_mem_of_isLUB_imp_of_orderIso e.symm⟩

/-- An order isomorphism `Subobject X ≃o Subobject Y` transfers `IsFGObject`. -/
theorem IsFGObject.iff_of_subobjectOrderIso {X : C} {Y : D} (e : Subobject X ≃o Subobject Y) :
    IsFGObject X ↔ IsFGObject Y := by
  rw [isFGObject_iff, isFGObject_iff]
  exact top_mem_of_isLUB_iff_of_orderIso e

/-- Isomorphic objects in a category are simultaneously finitely generated. -/
theorem isFGObject_iff_of_iso {X Y : C} (e : X ≅ Y) : IsFGObject X ↔ IsFGObject Y :=
  IsFGObject.iff_of_subobjectOrderIso (Subobject.mapIsoToOrderIso e)

/-- `isFGObject` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsFGObject :
    (isFGObject (C := C)).IsClosedUnderIsomorphisms where
  of_iso e hX := (isFGObject_iff_of_iso e).mp hX

/-- An equivalence of categories `e : C ≌ D` preserves and reflects finitely generated objects. -/
@[simp, grind =]
theorem Equivalence.isFGObject_functor_obj_iff (e : C ≌ D) (X : C) :
    IsFGObject (e.functor.obj X) ↔ IsFGObject X :=
  (IsFGObject.iff_of_subobjectOrderIso (e.subobjectOrderIso X)).symm

end GeneralCategory

section AbelianCategory

variable {A : Type*} [Category* A] [Abelian A]

/-- In an abelian category, any epimorphic quotient of a finitely generated object is finitely
generated. -/
theorem isFGObject_of_epi {X Y : A} (f : X ⟶ Y) [Epi f] [IsFGObject X] : IsFGObject Y where
  top_mem_of_isLUB {S} hne hdir hlub := by
    let e := Subobject.pullbackOrderIsoIcc f
    have heTop : (Subobject.pullback f).obj ⊤ = ⊤ :=
      top_unique (show (⟨⊤, le_top, le_top⟩ : Set.Icc (kernelSubobject f) ⊤) ≤ e ⊤ from
        e.symm_apply_le.mp le_top)
    let S' : Set (Subobject X) := (Subobject.pullback f).obj '' S
    have hdir' : DirectedOn (· ≤ ·) S' := by
      rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
      obtain ⟨T₃, hT₃, h₁₃, h₂₃⟩ := hdir T₁ hT₁ T₂ hT₂
      exact ⟨(Subobject.pullback f).obj T₃, ⟨T₃, hT₃, rfl⟩,
        (Subobject.pullback f).monotone h₁₃, (Subobject.pullback f).monotone h₂₃⟩
    have hlub' : IsLUB S' ⊤ := ⟨fun _ _ ↦ le_top, fun U hU ↦ by
      obtain ⟨T₀, hT₀⟩ := hne
      have hkU : kernelSubobject f ≤ U := (e T₀).property.1.trans (hU ⟨T₀, hT₀, rfl⟩)
      have heU : e ⊤ ≤ ⟨U, hkU, le_top⟩ :=
        e.le_symm_apply.mp (hlub.2 fun T hT ↦ e.le_symm_apply.mpr (hU ⟨T, hT, rfl⟩))
      exact heTop ▸ heU⟩
    obtain ⟨T, hT, hT_top⟩ := IsFGObject.top_mem_of_isLUB (hne.image _) hdir' hlub'
    exact Subobject.pullback_obj_injective_of_epi f (hT_top.trans heTop.symm) ▸ hT

/-- `isFGObject` is closed under quotients in an abelian category. -/
instance instIsClosedUnderQuotientsIsFGObject :
    (isFGObject (C := A)).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    have : IsFGObject _ := hX
    exact isFGObject_of_epi f

end AbelianCategory

end FGObject

end CategoryTheory

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- `M : ModuleCat.{v} R` is categorically finitely generated iff `Module.Finite R M`. -/
@[simp, grind =]
theorem isFGObject_iff (M : ModuleCat.{v} R) : IsFGObject M ↔ Module.Finite R M := by
  rw [Module.finite_def, Submodule.fg_iff_compact, IsCompactElement, CategoryTheory.isFGObject_iff]
  refine ⟨fun h S u hne hdir hlub htop ↦ ?_, fun h S hne hdir hlub ↦ ?_⟩
  · obtain rfl := top_unique htop
    exact ⟨⊤, (CategoryTheory.top_mem_of_isLUB_iff_of_orderIso
      (ModuleCat.subobjectModule M)).mp h hne hdir hlub, le_rfl⟩
  · exact (CategoryTheory.top_mem_of_isLUB_iff_of_orderIso (ModuleCat.subobjectModule M)).mpr
      (fun {_} hne' hdir' hlub' ↦ by
        obtain ⟨x, hx, htop⟩ := h _ ⊤ hne' hdir' hlub' le_rfl
        exact top_unique htop ▸ hx) hne hdir hlub

/-- The regular module `ModuleCat.of R R` is finitely generated in `ModuleCat.{u} R`. -/
instance isFGObject_self : IsFGObject (ModuleCat.of R R) :=
  (isFGObject_iff (ModuleCat.of R R)).mpr inferInstance

end ModuleCat

namespace CategoryTheory

/-! ### General locally Noetherian, Noetherian, length, and locally finite abelian categories -/

section LocallyNoetherianAndLocallyFinite

section SubobjectFamilies

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- Isomorphic objects simultaneously have finite length. -/
theorem isFiniteLengthObject_iff_of_iso {X Y : C} (e : X ≅ Y) :
    IsFiniteLengthObject X ↔ IsFiniteLengthObject Y := by
  rw [isFiniteLengthObject_iff, isFiniteLengthObject_iff, isArtinianObject_iff_of_iso e,
    isNoetherianObject_iff_of_iso e]

/-- An equivalence `e : C ≌ D` preserves and reflects finite-length objects. -/
@[simp, grind =]
theorem Equivalence.isFiniteLengthObject_functor_obj_iff (e : C ≌ D) (X : C) :
    IsFiniteLengthObject (e.functor.obj X) ↔ IsFiniteLengthObject X := by
  rw [isFiniteLengthObject_iff, isFiniteLengthObject_iff, e.isArtinianObject_functor_obj_iff,
    e.isNoetherianObject_functor_obj_iff]

/-- Canonical diagram `I ⥤ C` associated to a monotone family `s : I → Subobject X`. -/
noncomputable def Subobject.directedDiagram {I : Type*} [Preorder I] {X : C}
    (s : I → Subobject X) (hs : Monotone s) : I ⥤ C :=
  Subobject.monoOverFunctor s hs ⋙ MonoOver.forget X ⋙ Over.forget X

@[simp]
theorem Subobject.directedDiagram_obj {I : Type*} [Preorder I] {X : C}
    (s : I → Subobject X) (hs : Monotone s) (i : I) :
    (Subobject.directedDiagram s hs).obj i = (s i : C) := rfl

@[simp]
theorem Subobject.directedDiagram_map {I : Type*} [Preorder I] {X : C}
    (s : I → Subobject X) (hs : Monotone s) {i j : I} (h : i ⟶ j) :
    (Subobject.directedDiagram s hs).map h = Subobject.ofLE (s i) (s j) (hs (leOfHom h)) := rfl

/-- Canonical cocone with point `X` over `Subobject.directedDiagram s hs`. -/
@[simps]
noncomputable def Subobject.directedCocone {I : Type*} [Preorder I] {X : C}
    (s : I → Subobject X) (hs : Monotone s) : Cocone (Subobject.directedDiagram s hs) where
  pt := X
  ι :=
    { app i := (s i).arrow
      naturality _ _ h := Eq.trans (MonoOver.w ((Subobject.monoOverFunctor s hs).map h))
        (Category.comp_id _).symm }

variable {A : Type*} [Category* A] [Abelian A]

/-- The bottom subobject `⊥ : Subobject X` in an abelian category has finite length. -/
instance Subobject.isFiniteLengthObject_bot (X : A) :
    IsFiniteLengthObject ((⊥ : Subobject X) : A) := ⟨inferInstance, inferInstance⟩

/-- The binary join `S₁ ⊔ S₂` of two finite-length subobjects has finite length. -/
theorem Subobject.isFiniteLengthObject_sup {X : A} (S₁ S₂ : Subobject X)
    [IsFiniteLengthObject (S₁ : A)] [IsFiniteLengthObject (S₂ : A)] :
    IsFiniteLengthObject ((S₁ ⊔ S₂ : Subobject X) : A) :=
  ⟨Subobject.isArtinianObject_sup S₁ S₂, Subobject.isNoetherianObject_sup S₁ S₂⟩

/-- For every `X : A`, the set of Noetherian subobjects of `X` is nonempty. -/
theorem Subobject.nonempty_setOf_isNoetherianObject (X : A) :
    {S : Subobject X | IsNoetherianObject (S : A)}.Nonempty :=
  ⟨⊥, Subobject.isNoetherianObject_bot X⟩

/-- For every `X : A`, the set of Noetherian subobjects of `X` is upward-directed. -/
theorem Subobject.directedOn_setOf_isNoetherianObject (X : A) :
    DirectedOn (· ≤ ·) {S : Subobject X | IsNoetherianObject (S : A)} :=
  fun S₁ h₁ S₂ h₂ ↦
    have : IsNoetherianObject (S₁ : A) := h₁
    have : IsNoetherianObject (S₂ : A) := h₂
    ⟨S₁ ⊔ S₂, Subobject.isNoetherianObject_sup S₁ S₂, le_sup_left, le_sup_right⟩

/-- For every `X : A`, the set of finite-length subobjects of `X` is nonempty. -/
theorem Subobject.nonempty_setOf_isFiniteLengthObject (X : A) :
    {S : Subobject X | IsFiniteLengthObject (S : A)}.Nonempty :=
  ⟨⊥, Subobject.isFiniteLengthObject_bot X⟩

/-- For every `X : A`, the set of finite-length subobjects of `X` is upward-directed. -/
theorem Subobject.directedOn_setOf_isFiniteLengthObject (X : A) :
    DirectedOn (· ≤ ·) {S : Subobject X | IsFiniteLengthObject (S : A)} :=
  fun S₁ h₁ S₂ h₂ ↦
    have : IsFiniteLengthObject (S₁ : A) := h₁
    have : IsFiniteLengthObject (S₂ : A) := h₂
    ⟨S₁ ⊔ S₂, Subobject.isFiniteLengthObject_sup S₁ S₂, le_sup_left, le_sup_right⟩

end SubobjectFamilies

/-- An abelian category `A` is **Noetherian** if every object of `A` is Noetherian. -/
@[mk_iff]
class IsNoetherianAbelianCat (A : Type*) [Category* A] [Abelian A] : Prop where
  /-- Every object of `A` satisfies the ascending chain condition on subobjects. -/
  isNoetherianObject : ∀ X : A, IsNoetherianObject X

attribute [instance] IsNoetherianAbelianCat.isNoetherianObject

/-- An abelian category `A` is a **length category** if every object of `A` has finite length. -/
@[mk_iff]
class IsLengthAbelianCat (A : Type*) [Category* A] [Abelian A] : Prop where
  /-- Every object of `A` has finite length. -/
  isFiniteLengthObject : ∀ X : A, IsFiniteLengthObject X

attribute [instance] IsLengthAbelianCat.isFiniteLengthObject

/-- An abelian category `A` is **locally Noetherian** if every object `X : A` is the least upper
bound of its Noetherian subobjects. -/
@[mk_iff]
class IsLocallyNoetherianAbelian (A : Type*) [Category* A] [Abelian A] : Prop where
  /-- Every object is the least upper bound of its Noetherian subobjects. -/
  isLUB_isNoetherianObject : ∀ X : A, IsLUB {S : Subobject X | IsNoetherianObject (S : A)} ⊤

/-- An abelian category `A` is **locally finite** if every object `X : A` is the least upper bound
of its finite-length subobjects. -/
@[mk_iff]
class IsLocallyFiniteAbelian (A : Type*) [Category* A] [Abelian A] : Prop where
  /-- Every object is the least upper bound of its finite-length subobjects. -/
  isLUB_isFiniteLengthObject : ∀ X : A, IsLUB {S : Subobject X | IsFiniteLengthObject (S : A)} ⊤

/-- A `w`-Grothendieck abelian category `A` is **locally finite** if its class of finite-length
objects `isFiniteLengthObject (C := A)` is separating. -/
@[mk_iff, pp_with_univ]
class IsLocallyFiniteCat (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] : Prop where
  /-- The class of finite-length objects separates morphisms in `A`. -/
  isSeparating_isFiniteLengthObject : (isFiniteLengthObject (C := A)).IsSeparating

section ImplicationsAndCharacterizations

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- Every length abelian category is Noetherian. -/
instance IsLengthAbelianCat.isNoetherianAbelianCat [IsLengthAbelianCat A] :
    IsNoetherianAbelianCat A where
  isNoetherianObject X := (IsLengthAbelianCat.isFiniteLengthObject X).isNoetherianObject

/-- Every Noetherian abelian category is locally Noetherian. -/
instance IsNoetherianAbelianCat.isLocallyNoetherianAbelian [IsNoetherianAbelianCat A] :
    IsLocallyNoetherianAbelian A where
  isLUB_isNoetherianObject _ :=
    ⟨fun _ _ ↦ le_top, fun _ hU ↦ hU (IsNoetherianAbelianCat.isNoetherianObject _)⟩

/-- Every length abelian category is locally finite. -/
instance IsLengthAbelianCat.isLocallyFiniteAbelian [IsLengthAbelianCat A] :
    IsLocallyFiniteAbelian A where
  isLUB_isFiniteLengthObject _ :=
    ⟨fun _ _ ↦ le_top, fun _ hU ↦ hU (IsLengthAbelianCat.isFiniteLengthObject _)⟩

/-- Every locally finite abelian category is locally Noetherian. -/
instance IsLocallyFiniteAbelian.isLocallyNoetherianAbelian [IsLocallyFiniteAbelian A] :
    IsLocallyNoetherianAbelian A where
  isLUB_isNoetherianObject X :=
    ⟨fun _ _ ↦ le_top, fun _ hU ↦ (IsLocallyFiniteAbelian.isLUB_isFiniteLengthObject X).2
      fun _ hS ↦ hU hS.isNoetherianObject⟩

/-- Equivalence invariance of `IsNoetherianAbelianCat`. -/
theorem Equivalence.isNoetherianAbelianCat_iff (e : A ≌ B) :
    IsNoetherianAbelianCat A ↔ IsNoetherianAbelianCat B := by
  rw [CategoryTheory.isNoetherianAbelianCat_iff, CategoryTheory.isNoetherianAbelianCat_iff]
  exact ⟨fun h Y ↦ (e.symm.isNoetherianObject_functor_obj_iff Y).mp (h _),
    fun h X ↦ (e.isNoetherianObject_functor_obj_iff X).mp (h _)⟩

/-- Equivalence invariance of `IsLengthAbelianCat`. -/
theorem Equivalence.isLengthAbelianCat_iff (e : A ≌ B) :
    IsLengthAbelianCat A ↔ IsLengthAbelianCat B := by
  rw [CategoryTheory.isLengthAbelianCat_iff, CategoryTheory.isLengthAbelianCat_iff]
  exact ⟨fun h Y ↦ (e.symm.isFiniteLengthObject_functor_obj_iff Y).mp (h _),
    fun h X ↦ (e.isFiniteLengthObject_functor_obj_iff X).mp (h _)⟩

private lemma isLUB_serre_iff_isSeparating (P : ObjectProperty A) [P.IsSerreClass] :
    (∀ X : A, IsLUB {S : Subobject X | P (S : A)} ⊤) ↔ P.IsSeparating := by
  refine ⟨fun h X Y f₁ f₂ hfg ↦ ?_, fun hsep X ↦ ⟨fun _ _ ↦ le_top, fun T hT ↦ ?_⟩⟩
  · set f : X ⟶ Y := f₁ - f₂
    have hker : kernelSubobject f = ⊤ := top_unique <| (h X).2 fun S hS ↦ by
      rw [← Subobject.arrow_factors_iff_le, kernelSubobject_factors_iff, Preadditive.comp_sub,
        sub_eq_zero]
      exact hfg (S : A) hS S.arrow
    have : IsIso (kernelSubobject f).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr hker
    have hf : f = 0 := by
      rw [← cancel_epi (kernelSubobject f).arrow, kernelSubobject_arrow_comp, comp_zero]
    exact sub_eq_zero.mp hf
  · exact le_of_eq (Subobject.eq_top_of_isSeparating_imageSubobject_le hsep T fun M hM f ↦
      hT (P.prop_of_epi (factorThruImageSubobject f) hM)).symm

/-- `A` is locally Noetherian iff its class of Noetherian objects is separating. -/
theorem isLocallyNoetherianAbelian_iff_isSeparating :
    IsLocallyNoetherianAbelian A ↔ (isNoetherianObject (C := A)).IsSeparating := by
  rw [isLocallyNoetherianAbelian_iff]
  simpa only [IsNoetherianObject, ObjectProperty.is_iff] using
    isLUB_serre_iff_isSeparating (isNoetherianObject (C := A))

/-- `A` is locally finite iff its class of finite-length objects is separating. -/
theorem isLocallyFiniteAbelian_iff_isSeparating :
    IsLocallyFiniteAbelian A ↔ (isFiniteLengthObject (C := A)).IsSeparating := by
  rw [isLocallyFiniteAbelian_iff]
  exact isLUB_serre_iff_isSeparating (isFiniteLengthObject (C := A))

/-- If an indexed family of Noetherian objects separates `A`, then `A` is locally Noetherian. -/
theorem IsLocallyNoetherianAbelian.of_isSeparating_family {I : Type*} {G : I → A}
    (hG : ∀ i, IsNoetherianObject (G i)) (hsep : (ObjectProperty.ofObj G).IsSeparating) :
    IsLocallyNoetherianAbelian A :=
  isLocallyNoetherianAbelian_iff_isSeparating.mpr <| hsep.of_le <|
    (ObjectProperty.ofObj_le_iff G _).mpr fun i ↦ (isNoetherianObject.is_iff (G i)).mp (hG i)

/-- If an indexed family of finite-length objects separates `A`, then `A` is locally finite. -/
theorem IsLocallyFiniteAbelian.of_isSeparating_family {I : Type*} {G : I → A}
    (hG : ∀ i, IsFiniteLengthObject (G i)) (hsep : (ObjectProperty.ofObj G).IsSeparating) :
    IsLocallyFiniteAbelian A :=
  isLocallyFiniteAbelian_iff_isSeparating.mpr <| hsep.of_le <|
    (ObjectProperty.ofObj_le_iff G _).mpr hG

/-- `A` is locally Noetherian iff it admits a separating family of Noetherian objects. -/
theorem isLocallyNoetherianAbelian_iff_exists_separating_family :
    IsLocallyNoetherianAbelian A ↔
      ∃ (I : Type u) (G : I → A),
        (∀ i, IsNoetherianObject (G i)) ∧ (ObjectProperty.ofObj G).IsSeparating := by
  refine ⟨fun h ↦ ⟨{M : A // IsNoetherianObject M}, Subtype.val, Subtype.prop, ?_⟩,
    fun ⟨_, _, hG, hsep⟩ ↦ IsLocallyNoetherianAbelian.of_isSeparating_family hG hsep⟩
  exact (isLocallyNoetherianAbelian_iff_isSeparating.mp h).of_le fun M hM ↦
    ObjectProperty.ofObj_apply Subtype.val ⟨M, (isNoetherianObject.is_iff M).mpr hM⟩

/-- `A` is locally finite iff it admits a separating family of finite-length objects. -/
theorem isLocallyFiniteAbelian_iff_exists_separating_family :
    IsLocallyFiniteAbelian A ↔
      ∃ (I : Type u) (G : I → A),
        (∀ i, IsFiniteLengthObject (G i)) ∧ (ObjectProperty.ofObj G).IsSeparating := by
  refine ⟨fun h ↦ ⟨{M : A // IsFiniteLengthObject M}, Subtype.val, Subtype.prop, ?_⟩,
    fun ⟨_, _, hG, hsep⟩ ↦ IsLocallyFiniteAbelian.of_isSeparating_family hG hsep⟩
  exact (isLocallyFiniteAbelian_iff_isSeparating.mp h).of_le fun M hM ↦
    ObjectProperty.ofObj_apply Subtype.val ⟨M, hM⟩

/-- Complete-subobject-lattice `sSup` characterization of `IsLocallyNoetherianAbelian`. -/
theorem isLocallyNoetherianAbelian_iff_sSup_eq_top [LocallySmall.{w} A] [WellPowered.{w} A]
    [HasWidePullbacks.{w} A] [HasCoproducts.{w} A] :
    IsLocallyNoetherianAbelian A ↔
      ∀ X : A, sSup {S : Subobject X | IsNoetherianObject (S : A)} = ⊤ := by
  simp only [isLocallyNoetherianAbelian_iff, isLUB_iff_sSup_eq]

/-- Complete-subobject-lattice `sSup` characterization of `IsLocallyFiniteAbelian`. -/
theorem isLocallyFiniteAbelian_iff_sSup_eq_top [LocallySmall.{w} A] [WellPowered.{w} A]
    [HasWidePullbacks.{w} A] [HasCoproducts.{w} A] :
    IsLocallyFiniteAbelian A ↔
      ∀ X : A, sSup {S : Subobject X | IsFiniteLengthObject (S : A)} = ⊤ := by
  simp only [isLocallyFiniteAbelian_iff, isLUB_iff_sSup_eq]

/-- Equivalence invariance of `IsLocallyNoetherianAbelian`. -/
theorem Equivalence.isLocallyNoetherianAbelian_iff (e : A ≌ B) :
    IsLocallyNoetherianAbelian A ↔ IsLocallyNoetherianAbelian B := by
  rw [isLocallyNoetherianAbelian_iff_isSeparating, isLocallyNoetherianAbelian_iff_isSeparating]
  refine ⟨fun hA ↦ (hA.of_equivalence e).of_le ?_, fun hB ↦ (hB.of_equivalence e.symm).of_le ?_⟩
  · rintro _ ⟨X, hX⟩
    rw [← isNoetherianObject.is_iff] at hX ⊢
    exact (e.isNoetherianObject_functor_obj_iff X).mpr hX
  · rintro _ ⟨Y, hY⟩
    rw [← isNoetherianObject.is_iff] at hY ⊢
    exact (e.symm.isNoetherianObject_functor_obj_iff Y).mpr hY

/-- Equivalence invariance of `IsLocallyFiniteAbelian`. -/
theorem Equivalence.isLocallyFiniteAbelian_iff (e : A ≌ B) :
    IsLocallyFiniteAbelian A ↔ IsLocallyFiniteAbelian B := by
  rw [isLocallyFiniteAbelian_iff_isSeparating, isLocallyFiniteAbelian_iff_isSeparating]
  refine ⟨fun hA ↦ (hA.of_equivalence e).of_le ?_, fun hB ↦ (hB.of_equivalence e.symm).of_le ?_⟩
  · rintro _ ⟨X, hX⟩
    exact (e.isFiniteLengthObject_functor_obj_iff X).mpr hX
  · rintro _ ⟨Y, hY⟩
    exact (e.symm.isFiniteLengthObject_functor_obj_iff Y).mpr hY

/-- In a locally Noetherian abelian category, `IsNoetherianObject X ↔ IsFGObject X`. -/
theorem IsLocallyNoetherianAbelian.isNoetherianObject_iff_isFGObject
    [IsLocallyNoetherianAbelian A] (X : A) : IsNoetherianObject X ↔ IsFGObject X := by
  refine ⟨fun _ ↦ inferInstance, fun hX ↦ ?_⟩
  have htop : IsNoetherianObject ((⊤ : Subobject X) : A) :=
    hX.top_mem_of_isLUB (Subobject.nonempty_setOf_isNoetherianObject X)
      (Subobject.directedOn_setOf_isNoetherianObject X)
      (IsLocallyNoetherianAbelian.isLUB_isNoetherianObject X)
  have : IsIso (⊤ : Subobject X).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  exact (isNoetherianObject_iff_of_iso (asIso (⊤ : Subobject X).arrow)).mp htop

/-- In a locally finite abelian category, `IsFiniteLengthObject X ↔ IsFGObject X`. -/
theorem IsLocallyFiniteAbelian.isFiniteLengthObject_iff_isFGObject
    [IsLocallyFiniteAbelian A] (X : A) : IsFiniteLengthObject X ↔ IsFGObject X := by
  refine ⟨fun _ ↦ inferInstance, fun hX ↦ ?_⟩
  have htop : IsFiniteLengthObject ((⊤ : Subobject X) : A) :=
    hX.top_mem_of_isLUB (Subobject.nonempty_setOf_isFiniteLengthObject X)
      (Subobject.directedOn_setOf_isFiniteLengthObject X)
      (IsLocallyFiniteAbelian.isLUB_isFiniteLengthObject X)
  have : IsIso (⊤ : Subobject X).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  exact (isFiniteLengthObject_iff_of_iso (asIso (⊤ : Subobject X).arrow)).mp htop

/-- In a locally finite abelian category, `IsFiniteLengthObject X ↔ IsNoetherianObject X`. -/
theorem IsLocallyFiniteAbelian.isFiniteLengthObject_iff_isNoetherianObject
    [IsLocallyFiniteAbelian A] (X : A) : IsFiniteLengthObject X ↔ IsNoetherianObject X := by
  rw [IsLocallyFiniteAbelian.isFiniteLengthObject_iff_isFGObject,
    IsLocallyNoetherianAbelian.isNoetherianObject_iff_isFGObject]

end ImplicationsAndCharacterizations

section GrothendieckLocallyFinite

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [IsGrothendieckAbelian.{w} B]

/-- Every locally finite `w`-Grothendieck abelian category is locally Noetherian. -/
instance IsLocallyFiniteCat.isLocallyNoetherianCat [IsLocallyFiniteCat.{w} A] :
    IsLocallyNoetherianCat.{w} A where
  isSeparating_isNoetherianObject :=
    (IsLocallyFiniteCat.isSeparating_isFiniteLengthObject.{w}).of_le fun M hM ↦
      (isNoetherianObject.is_iff M).mp hM.isNoetherianObject

/-- For `w`-Grothendieck `A`, `IsLocallyNoetherianCat.{w} A ↔ IsLocallyNoetherianAbelian A`. -/
@[simp, grind =]
theorem isLocallyNoetherianCat_iff_isLocallyNoetherianAbelian :
    IsLocallyNoetherianCat.{w} A ↔ IsLocallyNoetherianAbelian A := by
  rw [isLocallyNoetherianCat_iff, isLocallyNoetherianAbelian_iff_isSeparating]

/-- Symmetric form of `isLocallyNoetherianCat_iff_isLocallyNoetherianAbelian`. -/
theorem isLocallyNoetherianAbelian_iff_isLocallyNoetherianCat :
    IsLocallyNoetherianAbelian A ↔ IsLocallyNoetherianCat.{w} A :=
  isLocallyNoetherianCat_iff_isLocallyNoetherianAbelian.symm

/-- Every `IsLocallyNoetherianCat.{w} A` satisfies `IsLocallyNoetherianAbelian A`. -/
instance IsLocallyNoetherianCat.isLocallyNoetherianAbelian [IsLocallyNoetherianCat.{w} A] :
    IsLocallyNoetherianAbelian A :=
  isLocallyNoetherianCat_iff_isLocallyNoetherianAbelian.mp inferInstance

/-- For `w`-Grothendieck abelian `A`, `IsLocallyFiniteCat.{w} A ↔ IsLocallyFiniteAbelian A`. -/
@[simp, grind =]
theorem isLocallyFiniteCat_iff_isLocallyFiniteAbelian :
    IsLocallyFiniteCat.{w} A ↔ IsLocallyFiniteAbelian A := by
  rw [isLocallyFiniteCat_iff, isLocallyFiniteAbelian_iff_isSeparating]

/-- Symmetric form of `isLocallyFiniteCat_iff_isLocallyFiniteAbelian`. -/
theorem isLocallyFiniteAbelian_iff_isLocallyFiniteCat :
    IsLocallyFiniteAbelian A ↔ IsLocallyFiniteCat.{w} A :=
  isLocallyFiniteCat_iff_isLocallyFiniteAbelian.symm

/-- Every `IsLocallyFiniteCat.{w} A` satisfies `IsLocallyFiniteAbelian A`. -/
instance IsLocallyFiniteCat.isLocallyFiniteAbelian [IsLocallyFiniteCat.{w} A] :
    IsLocallyFiniteAbelian A :=
  isLocallyFiniteCat_iff_isLocallyFiniteAbelian.mp inferInstance

/-- If `P ≤ isFiniteLengthObject` separates `A`, then `A` is `w`-locally finite. -/
theorem IsLocallyFiniteCat.of_isSeparating {P : ObjectProperty A}
    (hP_le : P ≤ isFiniteLengthObject (C := A)) (hP_sep : P.IsSeparating) :
    IsLocallyFiniteCat.{w} A := ⟨hP_sep.of_le hP_le⟩

/-- If an indexed family of finite-length objects separates `A`, then `A` is `w`-locally finite. -/
theorem IsLocallyFiniteCat.of_isSeparating_family {I : Type*} {G : I → A}
    (hG : ∀ i, IsFiniteLengthObject (G i)) (hsep : (ObjectProperty.ofObj G).IsSeparating) :
    IsLocallyFiniteCat.{w} A :=
  IsLocallyFiniteCat.of_isSeparating ((ObjectProperty.ofObj_le_iff G _).mpr hG) hsep

/-- Equivalence invariance of `IsLocallyFiniteCat.{w}` between `w`-Grothendieck categories. -/
theorem Equivalence.isLocallyFiniteCat_iff (e : A ≌ B) :
    IsLocallyFiniteCat.{w} A ↔ IsLocallyFiniteCat.{w} B := by
  rw [isLocallyFiniteCat_iff_isLocallyFiniteAbelian, isLocallyFiniteCat_iff_isLocallyFiniteAbelian]
  exact e.isLocallyFiniteAbelian_iff

end GrothendieckLocallyFinite

section SerreSubobjectPoset

variable {A : Type u} [Category.{v} A]

instance Subobject.instSmallSubtypeOfWellPowered [LocallySmall.{w} A] [WellPowered.{w} A]
    (P : ObjectProperty A) (X : A) : Small.{w} {S : Subobject X // P (S : A)} :=
  small_of_injective Subtype.val_injective

theorem Subobject.small_subtype_of_essentiallySmall [Abelian A] [LocallySmall.{w} A]
    (P : ObjectProperty A) [P.IsClosedUnderQuotients]
    [EssentiallySmall.{w} P.FullSubcategory] (X : A) :
    Small.{w} {S : Subobject X // P (S : A)} := by
  let D : Type w := SmallModel.{w} P.FullSubcategory
  let j : D ⥤ A := (equivSmallModel.{w} P.FullSubcategory).inverse ⋙ P.ι
  have _ (d : D) : Small.{w} (j.obj d ⟶ X) := LocallySmall.hom_small _ _
  refine small_of_surjective
    (f := fun p : Σ d : D, Shrink.{w} (j.obj d ⟶ X) ↦
      ⟨imageSubobject ((equivShrink _).symm p.2),
        P.prop_of_epi (factorThruImageSubobject _)
            ((equivSmallModel.{w} _).inverse.obj p.1).property⟩)
    fun ⟨S, hS⟩ ↦ ?_
  let Q : P.FullSubcategory := ⟨(S : A), hS⟩
  let d : D := (equivSmallModel.{w} P.FullSubcategory).functor.obj Q
  let e : j.obj d ≅ (S : A) := P.ι.mapIso ((equivSmallModel.{w} _).unitIso.app Q).symm
  refine ⟨⟨d, equivShrink _ (e.hom ≫ S.arrow)⟩, Subtype.ext ?_⟩
  dsimp
  rw [Equiv.symm_apply_apply, imageSubobject_comp_eq_of_epi, imageSubobject_mono]
  exact Subobject.mk_arrow S

/-- `SerreSubobject.{w} P X` is the `w`-small poset of subobjects `S : Subobject X` satisfying
`P (S : A)`. -/
@[pp_with_univ]
def SerreSubobject (P : ObjectProperty A) (X : A) [Small.{w} {S : Subobject X // P (S : A)}] :
    Type w :=
  Shrink.{w} {S : Subobject X // P (S : A)}

namespace SerreSubobject

section Core

variable {P : ObjectProperty A} {X : A} [Small.{w} {S : Subobject X // P (S : A)}]

/-- Underlying subobject in `Subobject X` of `S : SerreSubobject.{w} P X`. -/
noncomputable def toSubobject (S : SerreSubobject.{w} P X) : Subobject X :=
  ((equivShrink.{w} {S : Subobject X // P (S : A)}).symm S).val

/-- Underlying object in `A` of `S : SerreSubobject.{w} P X`. -/
noncomputable abbrev obj (S : SerreSubobject.{w} P X) : A := (S.toSubobject : A)

theorem prop_obj (S : SerreSubobject.{w} P X) : P (S.toSubobject : A) :=
  ((equivShrink.{w} {S : Subobject X // P (S : A)}).symm S).property

/-- Construct `SerreSubobject.{w} P X` from `S : Subobject X` satisfying `P (S : A)`. -/
noncomputable def mk (S : Subobject X) (hS : P (S : A)) : SerreSubobject.{w} P X :=
  equivShrink.{w} {S : Subobject X // P (S : A)} ⟨S, hS⟩

@[simp, grind =]
theorem toSubobject_mk (S : Subobject X) (hS : P (S : A)) :
    (mk.{w} S hS).toSubobject = S := by simp [toSubobject, mk]

@[ext]
theorem ext {S₁ S₂ : SerreSubobject.{w} P X} (h : S₁.toSubobject = S₂.toSubobject) : S₁ = S₂ :=
  (equivShrink.{w} {S : Subobject X // P (S : A)}).symm.injective (Subtype.ext h)

/-- Inclusion partial order on `SerreSubobject.{w} P X`. -/
noncomputable instance instPartialOrder : PartialOrder (SerreSubobject.{w} P X) :=
  PartialOrder.lift toSubobject fun _ _ ↦ ext

@[simp, grind =]
theorem le_iff {S₁ S₂ : SerreSubobject.{w} P X} :
    S₁ ≤ S₂ ↔ S₁.toSubobject ≤ S₂.toSubobject := Iff.rfl

end Core

theorem monotone_toSubobject (P : ObjectProperty A) (X : A)
    [Small.{w} {S : Subobject X // P (S : A)}] :
    Monotone (toSubobject.{w} (P := P) (X := X)) := fun _ _ h ↦ le_iff.mp h

section IsSerreClass

variable {P : ObjectProperty A} {X : A} [Small.{w} {S : Subobject X // P (S : A)}]
  [Abelian A] [P.IsSerreClass]

theorem prop_sup (S₁ S₂ : SerreSubobject.{w} P X) :
    P ((S₁.toSubobject ⊔ S₂.toSubobject : Subobject X) : A) :=
  P.prop_of_epi (coprod.desc (Subobject.ofLE _ _ le_sup_left) (Subobject.ofLE _ _ le_sup_right))
    (P.prop_coprod _ _ S₁.prop_obj S₂.prop_obj)

/-- Binary suprema on `SerreSubobject.{w} P X` when `P` is a Serre class. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (SerreSubobject.{w} P X) where
  sup S₁ S₂ := mk.{w} (S₁.toSubobject ⊔ S₂.toSubobject) (prop_sup S₁ S₂)
  le_sup_left _ _ := by simp
  le_sup_right _ _ := by simp
  sup_le _ _ _ h₁ h₂ := by simpa using sup_le h₁ h₂

@[simp, grind =]
theorem toSubobject_sup (S₁ S₂ : SerreSubobject.{w} P X) :
    (S₁ ⊔ S₂).toSubobject = S₁.toSubobject ⊔ S₂.toSubobject := toSubobject_mk _ _

/-- Bottom element `⊥` of `SerreSubobject.{w} P X`. -/
noncomputable instance instOrderBot : OrderBot (SerreSubobject.{w} P X) where
  bot := mk.{w} (⊥ : Subobject X)
    (P.prop_of_isZero (IsZero.of_iso (isZero_zero A) Subobject.botCoeIsoZero))
  bot_le _ := by simp

@[simp, grind =]
theorem toSubobject_bot : (⊥ : SerreSubobject.{w} P X).toSubobject = ⊥ := toSubobject_mk _ _

instance instNonempty : Nonempty (SerreSubobject.{w} P X) := ⟨⊥⟩

instance instIsFiltered : IsFiltered (SerreSubobject.{w} P X) := inferInstance

end IsSerreClass

theorem range_toSubobject (P : ObjectProperty A) (X : A)
    [Small.{w} {S : Subobject X // P (S : A)}] :
    Set.range (toSubobject.{w} (P := P) (X := X)) = {S : Subobject X | P (S : A)} := by
  ext S
  exact ⟨fun ⟨T, hT⟩ ↦ hT ▸ T.prop_obj, fun hS ↦ ⟨mk.{w} S hS, toSubobject_mk S hS⟩⟩

/-- Canonical diagram `SerreSubobject.{w} P X ⥤ A`. -/
@[simps!]
noncomputable def diagram (P : ObjectProperty A) (X : A)
    [Small.{w} {S : Subobject X // P (S : A)}] : SerreSubobject.{w} P X ⥤ A :=
  Subobject.directedDiagram (toSubobject.{w} (P := P) (X := X)) (monotone_toSubobject.{w} P X)

/-- Canonical cocone with point `X` over `SerreSubobject.diagram.{w} P X`. -/
@[simps!]
noncomputable def cocone (P : ObjectProperty A) (X : A)
    [Small.{w} {S : Subobject X // P (S : A)}] : Cocone (diagram.{w} P X) :=
  Subobject.directedCocone (toSubobject.{w} (P := P) (X := X)) (monotone_toSubobject.{w} P X)

end SerreSubobject

end SerreSubobjectPoset

section FiniteLengthSubobjectGrothendieck

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- `FiniteLengthSubobject.{w} X` is the `w`-small filtered poset of finite-length subobjects of `X`
in a `w`-Grothendieck abelian category. -/
@[pp_with_univ]
abbrev FiniteLengthSubobject (X : A) : Type w :=
  SerreSubobject.{w} (isFiniteLengthObject (C := A)) X

namespace FiniteLengthSubobject

/-- Underlying subobject of `S : FiniteLengthSubobject.{w} X`. -/
noncomputable abbrev toSubobject {X : A} (S : FiniteLengthSubobject.{w} X) : Subobject X :=
  SerreSubobject.toSubobject.{w} S

/-- Every `S : FiniteLengthSubobject.{w} X` has finite length in `A`. -/
instance isFiniteLengthObject {X : A} (S : FiniteLengthSubobject.{w} X) :
    IsFiniteLengthObject (S.toSubobject : A) := S.prop_obj

/-- Canonical diagram `FiniteLengthSubobject.{w} X ⥤ A`. -/
noncomputable abbrev diagram (X : A) : FiniteLengthSubobject.{w} X ⥤ A :=
  SerreSubobject.diagram.{w} (CategoryTheory.isFiniteLengthObject (C := A)) X

/-- Canonical cocone with point `X` over `FiniteLengthSubobject.diagram.{w} X`. -/
noncomputable abbrev cocone (X : A) : Cocone (diagram.{w} X) :=
  SerreSubobject.cocone.{w} (CategoryTheory.isFiniteLengthObject (C := A)) X

/-- In a locally finite Grothendieck category, `⨆ S : FiniteLengthSubobject.{w} X, S = ⊤`. -/
theorem iSup_toSubobject_eq_top [IsLocallyFiniteCat.{w} A] (X : A) :
    (⨆ S : FiniteLengthSubobject.{w} X, S.toSubobject) = ⊤ := by
  refine Subobject.eq_top_of_isSeparating_imageSubobject_le
    (IsLocallyFiniteCat.isSeparating_isFiniteLengthObject.{w} (A := A)) _ fun M hM f ↦ ?_
  have hfl : IsFiniteLengthObject (imageSubobject f : A) :=
    (CategoryTheory.isFiniteLengthObject (C := A)).prop_of_epi (factorThruImageSubobject f) hM
  exact (SerreSubobject.toSubobject_mk.{w} (imageSubobject f) hfl).symm.le.trans
    (le_iSup (toSubobject.{w} (X := X)) (SerreSubobject.mk.{w} (imageSubobject f) hfl))

/-- In a locally finite Grothendieck category, `X` is the filtered colimit of its finite-length
subobjects. -/
noncomputable def isColimitCocone [IsLocallyFiniteCat.{w} A] (X : A) :
    IsColimit (cocone.{w} X) := by
  let F := Subobject.monoOverFunctor (toSubobject.{w} (X := X))
    (SerreSubobject.monotone_toSubobject.{w} _ X)
  let cOver : Cocone (F ⋙ MonoOver.forget X) :=
    { pt := Over.mk (𝟙 X)
      ι := { app S := Over.homMk S.toSubobject.arrow (Category.comp_id _)
             naturality _ _ h := by
               ext; have hw := MonoOver.w (F.map h); dsimp [F] at hw ⊢; rwa [Category.comp_id] } }
  have : Mono cOver.pt.hom := inferInstanceAs (Mono (𝟙 X))
  have hsup : Subobject.mk cOver.pt.hom =
      ⨆ S : FiniteLengthSubobject.{w} X, Subobject.mk (F.obj S).obj.hom := by
    change Subobject.mk (𝟙 X) = _
    rw [(Subobject.isIso_iff_mk_eq_top (𝟙 X)).mp inferInstance, ← iSup_toSubobject_eq_top.{w} X]
    exact iSup_congr fun _ ↦ (Subobject.mk_arrow _).symm
  refine IsColimit.ofIsoColimit
    (IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup F cOver hsup)
    (Cocone.ext (Iso.refl X) fun _ ↦ Category.comp_id _)

end FiniteLengthSubobject

end FiniteLengthSubobjectGrothendieck

end LocallyNoetherianAndLocallyFinite

end CategoryTheory

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- `ModuleCat.{u} R` satisfies `IsLocallyNoetherianAbelian` iff `R` is left Noetherian. -/
@[simp, grind =]
theorem isLocallyNoetherianAbelian_iff :
    IsLocallyNoetherianAbelian (ModuleCat.{u} R) ↔ IsNoetherianRing R := by
  rw [← isLocallyNoetherianCat_iff_isLocallyNoetherianAbelian.{u}, isLocallyNoetherianCat_iff]

/-- Over a left Noetherian ring `R`, `ModuleCat.{u} R` is locally Noetherian. -/
instance instIsLocallyNoetherianAbelianOfIsNoetherianRing [IsNoetherianRing R] :
    IsLocallyNoetherianAbelian (ModuleCat.{u} R) :=
  (isLocallyNoetherianAbelian_iff R).mpr inferInstance

/-- `ModuleCat.{u} R` is `u`-locally finite iff `R` is left Artinian (via Hopkins–Levitzki). -/
@[grind =]
theorem isLocallyFiniteCat_iff :
    IsLocallyFiniteCat.{u} (ModuleCat.{u} R) ↔ IsArtinianRing R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : IsLocallyFiniteAbelian (ModuleCat.{u} R) := h.isLocallyFiniteAbelian
    have hfl : IsFiniteLengthObject (ModuleCat.of R R) :=
      (IsLocallyFiniteAbelian.isFiniteLengthObject_iff_isFGObject (ModuleCat.of R R)).mpr
        inferInstance
    exact (isArtinianRing_iff_isFiniteLength R).mpr ((ModuleCat.isFiniteLengthObject_iff _).mp hfl)
  · refine IsLocallyFiniteCat.of_isSeparating
      (P := ObjectProperty.singleton (ModuleCat.of R R)) ?_ (isSeparator_self R)
    rw [ObjectProperty.singleton_le_iff, mem_isFiniteLengthObject_iff,
      ModuleCat.isFiniteLengthObject_iff]
    exact (isArtinianRing_iff_isFiniteLength R).mp inferInstance

/-- `ModuleCat.{u} R` satisfies `IsLocallyFiniteAbelian` iff `R` is left Artinian. -/
@[simp, grind =]
theorem isLocallyFiniteAbelian_iff :
    IsLocallyFiniteAbelian (ModuleCat.{u} R) ↔ IsArtinianRing R := by
  rw [← isLocallyFiniteCat_iff_isLocallyFiniteAbelian.{u}, isLocallyFiniteCat_iff]

/-- Over a left Artinian ring `R`, `ModuleCat.{u} R` is `u`-locally finite. -/
instance instIsLocallyFiniteCatOfIsArtinianRing [IsArtinianRing R] :
    IsLocallyFiniteCat.{u} (ModuleCat.{u} R) :=
  (isLocallyFiniteCat_iff R).mpr inferInstance

/-- Over a left Artinian ring `R`, `ModuleCat.{u} R` satisfies `IsLocallyFiniteAbelian`. -/
instance instIsLocallyFiniteAbelianOfIsArtinianRing [IsArtinianRing R] :
    IsLocallyFiniteAbelian (ModuleCat.{u} R) :=
  (isLocallyFiniteAbelian_iff R).mpr inferInstance

end ModuleCat
