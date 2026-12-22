module

public import PaperLib.CategoryTheory.Abelian.NoetherianObject
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Locally Noetherian Grothendieck Categories and Stenström's Theorem

This module formalizes the subobject-lattice form of Grothendieck's AB5 exactness axiom,
locally Noetherian Grothendieck abelian categories (`CategoryTheory.IsLocallyNoetherianCat`),
filtered colimit presentations of arbitrary objects by their Noetherian subobjects, Stenström's
characterization of Noetherian objects as finitely presentable objects, and the characterization
of locally Noetherian module categories together with the infinite-product counterexample
`ModuleCat (ℕ → ℤ)`.

## Main declarations

- `CategoryTheory.IsGrothendieckAbelian.iSup_monoOver_inf_eq`,
  `CategoryTheory.Subobject.monoOverFunctor`,
  `CategoryTheory.IsGrothendieckAbelian.biSup_inf_eq_of_antitone`: AB5 commutativity of filtered
  suprema of subobjects with binary intersections and antitone linear-order specialization.
- `CategoryTheory.IsLocallyNoetherianCat`, `CategoryTheory.isLocallyNoetherianCat_iff`,
  `CategoryTheory.IsLocallyNoetherianCat.exists_noetherian_comp_ne`,
  `CategoryTheory.isLocallyNoetherianCat_iff_exists_noetherian_comp_ne`: locally Noetherian
  Grothendieck abelian categories and their morphism-separation characterization.
- `CategoryTheory.IsLocallyNoetherianCat.of_isSeparating`,
  `CategoryTheory.IsLocallyNoetherianCat.of_isSeparating_family`,
  `CategoryTheory.Equivalence.isLocallyNoetherianCat_iff`,
  `CategoryTheory.IsLocallyNoetherianCat.isSeparating_noetherianSubobject`,
  `CategoryTheory.isLocallyNoetherianCat_iff_exists_small_separating_family`: equivalence invariance
  and small Noetherian separating families via Noetherian subobjects of a separator.
- `CategoryTheory.Subobject.eq_top_of_isSeparating_imageSubobject_le`,
  `CategoryTheory.NoetherianSubobject`, `CategoryTheory.NoetherianSubobject.diagram`,
  `CategoryTheory.NoetherianSubobject.cocone`,
  `CategoryTheory.NoetherianSubobject.iSup_toSubobject_eq_top`,
  `CategoryTheory.NoetherianSubobject.isColimitCocone`,
  `CategoryTheory.IsLocallyNoetherianCat.isNoetherianObject_of_isFinitelyPresentable`: filtered
  colimit presentation of every object by its small poset of Noetherian subobjects.
- `CategoryTheory.IsGrothendieckAbelian.exists_comp_map_eq_zero_of_isColimit`,
  `CategoryTheory.IsGrothendieckAbelian.exists_comp_map_eq_of_isColimit`,
  `CategoryTheory.IsLocallyNoetherianCat.exists_hom_of_isColimit`,
  `CategoryTheory.IsLocallyNoetherianCat.isNoetherianObject_iff_isFinitelyPresentable`: filtered
  injectivity, filtered surjectivity, and Stenström's equivalence between Noetherian and finitely
  presentable objects.
- `ModuleCat.homRingEquiv`, `ModuleCat.coyonedaObjSelfIsoForget`,
  `ModuleCat.isFinitelyPresentable_self`, `ModuleCat.isSeparator_self`,
  `ModuleCat.isLocallyNoetherianCat_iff`, `ModuleCat.isLocallyNoetherianCat_int`,
  `ModuleCat.prefixZeroIdeal`, `ModuleCat.prefixZeroIdeal_lt_succ`,
  `ModuleCat.not_isNoetherianRing_nat_arrow_int`,
  `ModuleCat.not_isLocallyNoetherianCat_nat_arrow_int`: corepresentability of the forgetful functor
  on `ModuleCat R`, locally Noetherian module categories, and the non-locally-Noetherian
  Grothendieck abelian category `ModuleCat (ℕ → ℤ)`.
-/

@[expose] public section

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

/-! ### AB5 commutativity of filtered suprema of subobjects with binary intersections -/

section AB5Subobject

/-- Any monotone map `u : J → Subobject Y` from a preordered type `J` lifts canonically to a
functor `J ⥤ MonoOver Y` sending `j` to `MonoOver.mk (u j).arrow`. -/
@[simps]
noncomputable def Subobject.monoOverFunctor {C : Type*} [Category* C] {Y : C} {J : Type*}
    [Preorder J] (u : J → Subobject Y) (hu : Monotone u) : J ⥤ MonoOver Y where
  obj j := MonoOver.mk (u j).arrow
  map h := MonoOver.homMk (Subobject.ofLE _ _ (hu (leOfHom h)))
  map_id _ := by subsingleton
  map_comp _ _ := by subsingleton

namespace IsGrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- **AB5 subobject distributivity**: in a `w`-Grothendieck abelian category `A`, for any `w`-small
filtered category `J`, functor `F : J ⥤ MonoOver Y`, and subobject `T : Subobject Y`, the filtered
supremum of `[F(j)]` commutes with binary intersection with `T`. -/
theorem iSup_monoOver_inf_eq (Y : A) {J : Type w} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ MonoOver Y) (T : Subobject Y) :
    (⨆ j : J, Subobject.mk (F.obj j).obj.hom) ⊓ T =
      ⨆ j : J, (Subobject.mk (F.obj j).obj.hom ⊓ T) := by
  let U : Subobject Y := ⨆ j : J, Subobject.mk (F.obj j).obj.hom
  let S : Subobject Y := ⨆ j : J, (Subobject.mk (F.obj j).obj.hom ⊓ T)
  refine le_antisymm ?_
    (iSup_le fun j ↦ inf_le_inf_right T (le_iSup (fun i ↦ Subobject.mk (F.obj i).obj.hom) j))
  have : IsConnected J := IsFiltered.isConnected J
  have hle : ∀ j : J, Subobject.mk (F.obj j).obj.hom ≤ U :=
    fun j ↦ le_iSup (fun i ↦ Subobject.mk (F.obj i).obj.hom) j
  let cU : Cocone (F ⋙ MonoOver.forget Y) :=
    { pt := Over.mk U.arrow
      ι :=
        { app j := Over.homMk (Subobject.ofMkLE (F.obj j).obj.hom U (hle j))
          naturality j j' φ := by
            ext
            simp only [Functor.comp_obj, Functor.comp_map, MonoOver.forget_obj_left,
              Functor.const_obj_obj, Over.mk_left, Over.comp_left, Over.homMk_left,
              Functor.const_obj_map, Category.comp_id, ← cancel_mono U.arrow, Category.assoc,
              Subobject.ofMkLE_arrow]
            exact MonoOver.w (F.map φ) } }
  have : Mono cU.pt.hom := inferInstanceAs (Mono U.arrow)
  let hcU : IsColimit ((Over.forget Y).mapCocone cU) :=
    isColimitMapCoconeOfSubobjectMkEqISup F cU (Subobject.mk_arrow U)
  let z : ((U ⊓ T : Subobject Y) : A) ⟶ (U : A) := Subobject.ofLE (U ⊓ T) U inf_le_left
  let hcPB := hcU.pullbackOfHasExactColimitsOfShape z
  have hfac : ∀ j : J,
      S.Factors ((pullback.snd ((Over.forget Y).mapCocone cU).ι
        ((Functor.const J).map z)).app j ≫ (U ⊓ T).arrow) := by
    intro j
    have hcond : (pullback.fst ((Over.forget Y).mapCocone cU).ι
          ((Functor.const J).map z)).app j ≫ Subobject.ofMkLE (F.obj j).obj.hom U (hle j) =
        (pullback.snd ((Over.forget Y).mapCocone cU).ι ((Functor.const J).map z)).app j ≫ z := by
      simpa [cU] using congr_app (pullback.condition (f := ((Over.forget Y).mapCocone cU).ι)
        (g := (Functor.const J).map z)) j
    have hcomm : (pullback.snd ((Over.forget Y).mapCocone cU).ι
        ((Functor.const J).map z)).app j ≫ (U ⊓ T).arrow =
        (pullback.fst ((Over.forget Y).mapCocone cU).ι
          ((Functor.const J).map z)).app j ≫ (F.obj j).obj.hom := by
      calc
        (pullback.snd ((Over.forget Y).mapCocone cU).ι ((Functor.const J).map z)).app j ≫
            (U ⊓ T).arrow
            = ((pullback.snd ((Over.forget Y).mapCocone cU).ι ((Functor.const J).map z)).app j ≫
                z) ≫ U.arrow := by
              rw [Category.assoc, Subobject.ofLE_arrow]
        _ = ((pullback.fst ((Over.forget Y).mapCocone cU).ι ((Functor.const J).map z)).app j ≫
              Subobject.ofMkLE (F.obj j).obj.hom U (hle j)) ≫ U.arrow := by
              rw [← hcond]
        _ = (pullback.fst ((Over.forget Y).mapCocone cU).ι ((Functor.const J).map z)).app j ≫
              (F.obj j).obj.hom := by
              rw [Category.assoc, Subobject.ofMkLE_arrow]
    refine Subobject.factors_of_le _ (le_iSup (fun i ↦ Subobject.mk (F.obj i).obj.hom ⊓ T) j) ?_
    rw [Subobject.inf_factors]
    refine ⟨?_, Subobject.factors_of_le _ inf_le_right (Subobject.factors_comp_arrow _)⟩
    rw [hcomm, ← Subobject.mk_le_iff_factors]
    exact Subobject.mk_le_mk_of_comm _ rfl
  let cS : Cocone (pullback (((Over.forget Y).mapCocone cU).ι) ((Functor.const J).map z)) :=
    { pt := (S : A)
      ι :=
        { app j := S.factorThru _ (hfac j)
          naturality j j' φ := by
            rw [← cancel_mono S.arrow]
            dsimp
            rw [Category.assoc, Category.comp_id, Subobject.factorThru_arrow,
              Subobject.factorThru_arrow]
            have hnat := (pullback.snd (((Over.forget Y).mapCocone cU).ι)
              ((Functor.const J).map z)).naturality φ
            dsimp at hnat
            rw [Category.comp_id] at hnat
            simpa only [Category.assoc] using hnat =≫ (U ⊓ T).arrow } }
  refine Subobject.le_of_comm (hcPB.desc cS) ?_
  refine hcPB.hom_ext fun j ↦ ?_
  rw [hcPB.fac_assoc cS j]
  exact S.factorThru_arrow _ (hfac j)

/-- Specialization of AB5 subobject distributivity to an antitone map `u : L → Subobject Y` from a
`w`-small linear order `L` over an arbitrary subset `E : Set L` (including `E = ∅`). -/
theorem biSup_inf_eq_of_antitone (Y : A) {L : Type w} [LinearOrder L] (E : Set L)
    {u : L → Subobject Y} (hu : Antitone u) (T : Subobject Y) :
    (⨆ x ∈ E, u x) ⊓ T = ⨆ x ∈ E, (u x ⊓ T) := by
  by_cases hE : E.Nonempty
  · let J := OrderDual E
    have : Nonempty E := hE.to_subtype
    have : Nonempty J := OrderDual.toDual.surjective.nonempty
    have hmono : Monotone (fun j : J ↦ u (OrderDual.ofDual j).val) :=
      fun _ _ h ↦ hu h
    have hF := iSup_monoOver_inf_eq (A := A) Y (Subobject.monoOverFunctor _ hmono) T
    have hobj : ∀ j : J,
        Subobject.mk ((Subobject.monoOverFunctor _ hmono).obj j).obj.hom =
          u (OrderDual.ofDual j).val :=
      fun _ ↦ Subobject.mk_arrow _
    simp_rw [hobj] at hF
    calc
      (⨆ x ∈ E, u x) ⊓ T = (⨆ j : J, u (OrderDual.ofDual j).val) ⊓ T := by
        rw [← iSup_subtype'', ← OrderDual.ofDual.iSup_comp (g := fun i : E ↦ u i.val)]
      _ = ⨆ j : J, (u (OrderDual.ofDual j).val ⊓ T) := hF
      _ = ⨆ x ∈ E, (u x ⊓ T) := by
        rw [OrderDual.ofDual.iSup_comp (g := fun i : E ↦ u i.val ⊓ T), ← iSup_subtype'']
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp

end IsGrothendieckAbelian

end AB5Subobject

/-! ### Locally Noetherian Grothendieck abelian categories and separating families -/

section LocallyNoetherian

/-- A `w`-Grothendieck abelian category `A` is **locally Noetherian** if its class of Noetherian
objects `isNoetherianObject (C := A)` is separating. -/
@[mk_iff, pp_with_univ]
class IsLocallyNoetherianCat (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] : Prop where
  /-- The class of Noetherian objects of `A` separates morphisms in `A`. -/
  isSeparating_isNoetherianObject : (isNoetherianObject (C := A)).IsSeparating

section DefsAndCharacterizations

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- In a locally Noetherian Grothendieck abelian category, any pair of distinct parallel morphisms
`f₁ ≠ f₂ : X ⟶ Y` is separated by precomposing with a morphism from a Noetherian object. -/
theorem IsLocallyNoetherianCat.exists_noetherian_comp_ne [IsLocallyNoetherianCat.{w} A]
    {X Y : A} {f₁ f₂ : X ⟶ Y} (hne : f₁ ≠ f₂) :
    ∃ (M : A) (_ : IsNoetherianObject M) (g : M ⟶ X), g ≫ f₁ ≠ g ≫ f₂ := by
  by_contra! h
  exact hne <| IsLocallyNoetherianCat.isSeparating_isNoetherianObject.{w} f₁ f₂ fun M hM g ↦
    h M ((isNoetherianObject.is_iff M).mpr hM) g

/-- Morphism-separation characterization of `IsLocallyNoetherianCat.{w} A`. -/
theorem isLocallyNoetherianCat_iff_exists_noetherian_comp_ne :
    IsLocallyNoetherianCat.{w} A ↔
      ∀ ⦃X Y : A⦄ (f₁ f₂ : X ⟶ Y), f₁ ≠ f₂ →
        ∃ (M : A) (_ : IsNoetherianObject M) (g : M ⟶ X), g ≫ f₁ ≠ g ≫ f₂ := by
  refine ⟨fun _ _ _ _ _ hne ↦ IsLocallyNoetherianCat.exists_noetherian_comp_ne.{w} hne,
    fun h ↦ ⟨fun X Y f₁ f₂ hfg ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨M, hM, g, hg⟩ := h f₁ f₂ hne
  exact hg (hfg M ((isNoetherianObject.is_iff M).mp hM) g)

/-- If `P : ObjectProperty A` consists of Noetherian objects and separates `A`, then `A` is locally
Noetherian. -/
theorem IsLocallyNoetherianCat.of_isSeparating {P : ObjectProperty A}
    (hP_le : P ≤ isNoetherianObject (C := A)) (hP_sep : P.IsSeparating) :
    IsLocallyNoetherianCat.{w} A :=
  ⟨hP_sep.of_le hP_le⟩

/-- If an indexed family `G : I → A` of Noetherian objects separates `A`, then `A` is locally
Noetherian. -/
theorem IsLocallyNoetherianCat.of_isSeparating_family {I : Type*} {G : I → A}
    (hG : ∀ i, IsNoetherianObject (G i)) (hsep : (ObjectProperty.ofObj G).IsSeparating) :
    IsLocallyNoetherianCat.{w} A :=
  IsLocallyNoetherianCat.of_isSeparating
    ((ObjectProperty.ofObj_le_iff G _).mpr fun i ↦ (isNoetherianObject.is_iff (G i)).mp (hG i))
    hsep

/-- Equivalence invariance of `IsLocallyNoetherianCat.{w}` between `w`-Grothendieck abelian
categories. -/
theorem Equivalence.isLocallyNoetherianCat_iff {B : Type u'} [Category.{v'} B] [Abelian B]
    [IsGrothendieckAbelian.{w} B] (e : A ≌ B) :
    IsLocallyNoetherianCat.{w} A ↔ IsLocallyNoetherianCat.{w} B := by
  rw [CategoryTheory.isLocallyNoetherianCat_iff, CategoryTheory.isLocallyNoetherianCat_iff]
  refine ⟨fun hA ↦ (hA.of_equivalence e).of_le ?_,
    fun hB ↦ (hB.of_equivalence e.symm).of_le ?_⟩
  · rintro _ ⟨X, hX⟩
    rw [← isNoetherianObject.is_iff] at hX ⊢
    exact (e.isNoetherianObject_functor_obj_iff X).mpr hX
  · rintro _ ⟨Y, hY⟩
    rw [← isNoetherianObject.is_iff] at hY ⊢
    exact (e.symm.isNoetherianObject_functor_obj_iff Y).mpr hY

end DefsAndCharacterizations

/-! ### Small poset of Noetherian subobjects and filtered colimit presentation -/

/-- In any balanced category `C` with images, if `P` separates `C` and `T : Subobject X` contains
`imageSubobject f` for every `M` satisfying `P M` and every `f : M ⟶ X`, then `T = ⊤`. -/
theorem Subobject.eq_top_of_isSeparating_imageSubobject_le {C : Type*} [Category* C] [Balanced C]
    [HasImages C] {P : ObjectProperty C} (hP : P.IsSeparating) {X : C} (T : Subobject X)
    (hT : ∀ ⦃M : C⦄, P M → ∀ f : M ⟶ X, imageSubobject f ≤ T) : T = ⊤ := by
  rw [← Subobject.isIso_arrow_iff_eq_top]
  have : Epi T.arrow := ⟨fun {Z} g₁ g₂ hg ↦ hP g₁ g₂ fun M hM f ↦ by
    have him : (imageSubobject f).Factors f := by
      simpa only [Category.id_comp] using imageSubobject_factors_comp_self f (𝟙 M)
    have hfac : T.Factors f := Subobject.factors_of_le f (hT hM f) him
    rw [← T.factorThru_arrow f hfac, Category.assoc, hg, Category.assoc]⟩
  exact isIso_of_mono_of_epi T.arrow

section NoetherianSubobjectPoset

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- For an object `X` in a `w`-Grothendieck abelian category `A`, `NoetherianSubobject.{w} X` is
the `w`-small poset of Noetherian subobjects of `X`. -/
@[pp_with_univ]
def NoetherianSubobject (X : A) : Type w :=
  Shrink.{w} {S : Subobject X // IsNoetherianObject (S : A)}

namespace NoetherianSubobject

/-- The underlying subobject in `Subobject X` of `S : NoetherianSubobject.{w} X`. -/
noncomputable def toSubobject {X : A} (S : NoetherianSubobject.{w} X) : Subobject X :=
  ((equivShrink.{w} {S : Subobject X // IsNoetherianObject (S : A)}).symm S).val

/-- The underlying object in `A` of `S : NoetherianSubobject.{w} X`. -/
noncomputable abbrev obj {X : A} (S : NoetherianSubobject.{w} X) : A :=
  (S.toSubobject : A)

/-- Every element of `NoetherianSubobject.{w} X` has a Noetherian underlying object in `A`. -/
instance isNoetherianObject {X : A} (S : NoetherianSubobject.{w} X) :
    IsNoetherianObject (S.toSubobject : A) :=
  ((equivShrink.{w} {S : Subobject X // IsNoetherianObject (S : A)}).symm S).property

/-- Construct an element of `NoetherianSubobject.{w} X` from a Noetherian subobject
`S : Subobject X`. -/
noncomputable def mk {X : A} (S : Subobject X) [hS : IsNoetherianObject (S : A)] :
    NoetherianSubobject.{w} X :=
  equivShrink.{w} {S : Subobject X // IsNoetherianObject (S : A)} ⟨S, hS⟩

/-- Recovering the underlying `Subobject X` from `NoetherianSubobject.mk S`. -/
@[simp, grind =]
theorem toSubobject_mk {X : A} (S : Subobject X) [IsNoetherianObject (S : A)] :
    (mk.{w} S).toSubobject = S := by
  simp [toSubobject, mk]

/-- Two elements of `NoetherianSubobject.{w} X` are equal if their underlying subobjects agree. -/
@[ext]
theorem ext {X : A} {S₁ S₂ : NoetherianSubobject.{w} X}
    (h : S₁.toSubobject = S₂.toSubobject) : S₁ = S₂ :=
  (equivShrink.{w} {S : Subobject X // IsNoetherianObject (S : A)}).symm.injective (Subtype.ext h)

/-- Inclusion order on `NoetherianSubobject.{w} X` induced from `Subobject X`. -/
noncomputable instance instPartialOrder (X : A) : PartialOrder (NoetherianSubobject.{w} X) :=
  PartialOrder.lift toSubobject fun _ _ ↦ ext

/-- The order on `NoetherianSubobject.{w} X` agrees with subobject inclusion in `Subobject X`. -/
@[simp, grind =]
theorem le_iff {X : A} {S₁ S₂ : NoetherianSubobject.{w} X} :
    S₁ ≤ S₂ ↔ S₁.toSubobject ≤ S₂.toSubobject :=
  Iff.rfl

/-- Forgetting to `Subobject X` is monotone on `NoetherianSubobject.{w} X`. -/
theorem monotone_toSubobject (X : A) :
    Monotone (toSubobject.{w} (X := X)) :=
  fun _ _ h ↦ le_iff.mp h

/-- Binary suprema of Noetherian subobjects in `NoetherianSubobject.{w} X`. -/
noncomputable instance instSemilatticeSup (X : A) : SemilatticeSup (NoetherianSubobject.{w} X) where
  sup S₁ S₂ :=
    @mk.{w} A _ _ _ X (S₁.toSubobject ⊔ S₂.toSubobject)
      (Subobject.isNoetherianObject_sup S₁.toSubobject S₂.toSubobject)
  le_sup_left S₁ S₂ := by
    have : IsNoetherianObject ((S₁.toSubobject ⊔ S₂.toSubobject : Subobject X) : A) :=
      Subobject.isNoetherianObject_sup S₁.toSubobject S₂.toSubobject
    simp
  le_sup_right S₁ S₂ := by
    have : IsNoetherianObject ((S₁.toSubobject ⊔ S₂.toSubobject : Subobject X) : A) :=
      Subobject.isNoetherianObject_sup S₁.toSubobject S₂.toSubobject
    simp
  sup_le S₁ S₂ S₃ h₁ h₂ := by
    have : IsNoetherianObject ((S₁.toSubobject ⊔ S₂.toSubobject : Subobject X) : A) :=
      Subobject.isNoetherianObject_sup S₁.toSubobject S₂.toSubobject
    simpa using sup_le h₁ h₂

/-- `NoetherianSubobject.toSubobject` preserves binary suprema. -/
@[simp, grind =]
theorem toSubobject_sup {X : A} (S₁ S₂ : NoetherianSubobject.{w} X) :
    (S₁ ⊔ S₂).toSubobject = S₁.toSubobject ⊔ S₂.toSubobject := by
  have : IsNoetherianObject ((S₁.toSubobject ⊔ S₂.toSubobject : Subobject X) : A) :=
    Subobject.isNoetherianObject_sup S₁.toSubobject S₂.toSubobject
  exact toSubobject_mk _

/-- The zero subobject `⊥` as the bottom element of `NoetherianSubobject.{w} X`. -/
noncomputable instance instOrderBot (X : A) : OrderBot (NoetherianSubobject.{w} X) where
  bot := mk.{w} (⊥ : Subobject X)
  bot_le S := by simp

/-- The underlying subobject of `⊥ : NoetherianSubobject.{w} X` is `⊥ : Subobject X`. -/
@[simp, grind =]
theorem toSubobject_bot (X : A) : (⊥ : NoetherianSubobject.{w} X).toSubobject = ⊥ :=
  toSubobject_mk _

/-- `NoetherianSubobject.{w} X` is nonempty, witnessed by `⊥`. -/
instance instNonempty (X : A) : Nonempty (NoetherianSubobject.{w} X) :=
  ⟨⊥⟩

/-- `NoetherianSubobject.{w} X` is a small filtered category under subobject inclusion. -/
instance instIsFiltered (X : A) : IsFiltered (NoetherianSubobject.{w} X) :=
  inferInstance

/-- The canonical diagram `NoetherianSubobject.{w} X ⥤ A` sending each Noetherian subobject to its
underlying object in `A`. -/
@[simps!]
noncomputable def diagram (X : A) : NoetherianSubobject.{w} X ⥤ A :=
  Subobject.monoOverFunctor (toSubobject.{w} (X := X)) (monotone_toSubobject.{w} X) ⋙
    MonoOver.forget X ⋙ Over.forget X

/-- The canonical cocone with point `X` over `NoetherianSubobject.diagram.{w} X` given by the
subobject monomorphisms `S.toSubobject.arrow : S ⟶ X`. -/
@[simps]
noncomputable def cocone (X : A) : Cocone (diagram.{w} X) where
  pt := X
  ι :=
    { app S := S.toSubobject.arrow
      naturality S₁ S₂ h := by
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact MonoOver.w
          ((Subobject.monoOverFunctor (toSubobject.{w} (X := X))
            (monotone_toSubobject.{w} X)).map h) }

/-- In a locally Noetherian Grothendieck abelian category, the supremum of all Noetherian
subobjects of `X` equals `⊤ : Subobject X`. -/
@[simp]
theorem iSup_toSubobject_eq_top [IsLocallyNoetherianCat.{w} A] (X : A) :
    (⨆ S : NoetherianSubobject.{w} X, S.toSubobject) = ⊤ := by
  refine Subobject.eq_top_of_isSeparating_imageSubobject_le
    (IsLocallyNoetherianCat.isSeparating_isNoetherianObject.{w} (A := A)) _ fun M hM f ↦ ?_
  have : IsNoetherianObject M := (CategoryTheory.isNoetherianObject.is_iff M).mpr hM
  have : IsNoetherianObject (imageSubobject f : A) :=
    isNoetherianObject_of_epi (factorThruImageSubobject f)
  simpa using le_iSup (toSubobject.{w} (X := X)) (mk.{w} (imageSubobject f))

/-- In a locally Noetherian Grothendieck abelian category, every object `X` is the filtered colimit
of its small poset of Noetherian subobjects. -/
noncomputable def isColimitCocone [IsLocallyNoetherianCat.{w} A] (X : A) :
    IsColimit (cocone.{w} X) := by
  let F := Subobject.monoOverFunctor (toSubobject.{w} (X := X)) (monotone_toSubobject.{w} X)
  let cOver : Cocone (F ⋙ MonoOver.forget X) :=
    { pt := Over.mk (𝟙 X)
      ι :=
        { app S := Over.homMk S.toSubobject.arrow (Category.comp_id _)
          naturality S₁ S₂ h := by
            ext
            have hw := MonoOver.w (F.map h)
            dsimp [F] at hw ⊢
            rw [Category.comp_id]
            exact hw } }
  have : Mono cOver.pt.hom := inferInstanceAs (Mono (𝟙 X))
  have hsup : Subobject.mk cOver.pt.hom = ⨆ S : NoetherianSubobject.{w} X,
      Subobject.mk (F.obj S).obj.hom := by
    change Subobject.mk (𝟙 X) = _
    rw [(Subobject.isIso_iff_mk_eq_top (𝟙 X)).mp inferInstance, ← iSup_toSubobject_eq_top.{w} X]
    exact iSup_congr fun S ↦ (Subobject.mk_arrow _).symm
  refine IsColimit.ofIsoColimit
    (IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup F cOver hsup)
    (Cocone.ext (Iso.refl X) fun S ↦ ?_)
  dsimp [cOver, cocone]
  exact Category.comp_id _

end NoetherianSubobject

/-- If `G_A : A` is any separator of a locally Noetherian `w`-Grothendieck abelian category `A`,
then the `w`-small family of Noetherian subobjects of `G_A` separates `A`. -/
theorem IsLocallyNoetherianCat.isSeparating_noetherianSubobject [IsLocallyNoetherianCat.{w} A]
    {G_A : A} (hG : IsSeparator G_A) :
    (ObjectProperty.ofObj (NoetherianSubobject.obj.{w} (X := G_A))).IsSeparating := by
  intro X Y f₁ f₂ h
  refine hG.def f₁ f₂ fun g ↦ ?_
  refine IsLocallyNoetherianCat.isSeparating_isNoetherianObject.{w} (g ≫ f₁) (g ≫ f₂)
    fun M hM u ↦ ?_
  have : IsNoetherianObject M := (isNoetherianObject.is_iff M).mpr hM
  have : IsNoetherianObject (imageSubobject u : A) :=
    isNoetherianObject_of_epi (factorThruImageSubobject u)
  let S : NoetherianSubobject.{w} G_A := NoetherianSubobject.mk.{w} (imageSubobject u)
  have hS : S.toSubobject = imageSubobject u := NoetherianSubobject.toSubobject_mk _
  let q : M ⟶ S.obj := factorThruImageSubobject u ≫ Subobject.ofLE _ _ hS.symm.le
  have hq : q ≫ S.toSubobject.arrow = u := by
    simp [q]
  have hSu := h S.obj (ObjectProperty.ofObj_apply _ S) (S.toSubobject.arrow ≫ g)
  calc
    u ≫ g ≫ f₁ = q ≫ (S.toSubobject.arrow ≫ g) ≫ f₁ := by
      simp only [← hq, Category.assoc]
    _ = q ≫ (S.toSubobject.arrow ≫ g) ≫ f₂ := by rw [hSu]
    _ = u ≫ g ≫ f₂ := by
      simp only [← hq, Category.assoc]

/-- A `w`-Grothendieck abelian category `A` is locally Noetherian if and only if it admits a
`w`-small separating family of Noetherian objects. -/
theorem isLocallyNoetherianCat_iff_exists_small_separating_family :
    IsLocallyNoetherianCat.{w} A ↔
      ∃ (I : Type w) (G : I → A),
        (∀ i, IsNoetherianObject (G i)) ∧ (ObjectProperty.ofObj G).IsSeparating := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _, hG, hsep⟩ ↦ IsLocallyNoetherianCat.of_isSeparating_family hG hsep⟩
  exact ⟨NoetherianSubobject.{w} (separator A), NoetherianSubobject.obj.{w} (X := separator A),
    fun S ↦ S.isNoetherianObject,
    IsLocallyNoetherianCat.isSeparating_noetherianSubobject (isSeparator_separator A)⟩

/-- In a locally Noetherian `w`-Grothendieck abelian category, every `w`-finitely presentable
object is Noetherian. -/
theorem IsLocallyNoetherianCat.isNoetherianObject_of_isFinitelyPresentable
    [IsLocallyNoetherianCat.{w} A] (X : A) [IsFinitelyPresentable.{w} X] :
    IsNoetherianObject X := by
  obtain ⟨S, s, hs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (NoetherianSubobject.isColimitCocone.{w} X) (𝟙 X)
  dsimp [NoetherianSubobject.cocone] at hs
  have : Mono s := mono_of_mono_fac hs
  have : IsNoetherianObject ((NoetherianSubobject.diagram.{w} X).obj S) :=
    S.isNoetherianObject
  exact isNoetherianObject_of_mono s

end NoetherianSubobjectPoset

/-! ### Stenström's theorem: equivalence of Noetherian and finitely presentable objects -/

section Stenstrom

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- **Filtered injectivity (vanishing form)**: in a `w`-Grothendieck abelian category `A`, if
`c` is a colimit cocone over a `w`-small filtered diagram `Y : J ⥤ A` and `X` is Noetherian, then
any `y : X ⟶ Y.obj j₀` with `y ≫ c.ι.app j₀ = 0` is annihilated by some transition map
`Y.map φ` (`φ : j₀ ⟶ j`). -/
theorem IsGrothendieckAbelian.exists_comp_map_eq_zero_of_isColimit {J : Type w} [SmallCategory J]
    [IsFiltered J] {Y : J ⥤ A} {c : Cocone Y} (hc : IsColimit c) {X : A} [IsNoetherianObject X]
    {j₀ : J} (y : X ⟶ Y.obj j₀) (hy : y ≫ c.ι.app j₀ = 0) :
    ∃ (j : J) (φ : j₀ ⟶ j), y ≫ Y.map φ = 0 := by
  open IsGrothendieckAbelian.IsPresentable.injectivity₀ in
  have : Nonempty (Under j₀) := ⟨Under.mk (𝟙 j₀)⟩
  have : Epi (f y) := epi_f hc hy
  have : Mono (f y) := IsGrothendieckAbelian.mono_of_isColimit_monoOver (F y)
    (colimit.isColimit (kernel (g y))) (f y) (fun j ↦ by simpa using! hf y j)
  have htop : ⨆ j : Under j₀, Subobject.mk ((F y).obj j).obj.hom = ⊤ := by
    rw [← IsGrothendieckAbelian.subobjectMk_of_isColimit_eq_iSup (F y)
      (colimit.isColimit (kernel (g y))) (f y) (fun j ↦ by simpa using! hf y j)]
    exact (Subobject.epi_iff_mk_eq_top (f y)).mp inferInstance
  have hdir : Directed (· ≤ ·) (fun j : Under j₀ ↦ Subobject.mk ((F y).obj j).obj.hom) := by
    intro j₁ j₂
    refine ⟨IsFiltered.max j₁ j₂, ?_, ?_⟩
    · exact MonoOver.subobjectMk_le_mk_of_hom ((F y).map (IsFiltered.leftToMax j₁ j₂))
    · exact MonoOver.subobjectMk_le_mk_of_hom ((F y).map (IsFiltered.rightToMax j₁ j₂))
  have : WellFoundedGT (Subobject X) := (isNoetherianObject.is_iff X).mp inferInstance
  obtain ⟨j, hj⟩ := hdir.exists_eq_top_of_iSup_eq_top htop
  have : IsIso ((kernel.ι (g y)).app j) :=
    (Subobject.isIso_iff_mk_eq_top ((kernel.ι (g y)).app j)).mpr hj
  refine ⟨j.right, j.hom, ?_⟩
  have hcond := congr_app (kernel.condition (g y)) j
  dsimp at hcond
  rwa [← cancel_epi ((kernel.ι (g y)).app j), comp_zero]

/-- **Filtered injectivity (equality form)**: in a `w`-Grothendieck abelian category `A`, if `X` is
Noetherian and `y₁, y₂ : X ⟶ Y.obj j₀` become equal in the filtered colimit `c.pt`, then they
become equal along some transition map `φ : j₀ ⟶ j`. -/
theorem IsGrothendieckAbelian.exists_comp_map_eq_of_isColimit {J : Type w} [SmallCategory J]
    [IsFiltered J] {Y : J ⥤ A} {c : Cocone Y} (hc : IsColimit c) {X : A} [IsNoetherianObject X]
    {j₀ : J} (y₁ y₂ : X ⟶ Y.obj j₀) (hy : y₁ ≫ c.ι.app j₀ = y₂ ≫ c.ι.app j₀) :
    ∃ (j : J) (φ : j₀ ⟶ j), y₁ ≫ Y.map φ = y₂ ≫ Y.map φ := by
  obtain ⟨j, φ, hφ⟩ := IsGrothendieckAbelian.exists_comp_map_eq_zero_of_isColimit hc (y₁ - y₂)
    (by rw [Preadditive.sub_comp, sub_eq_zero, hy])
  exact ⟨j, φ, sub_eq_zero.mp (by rwa [Preadditive.sub_comp] at hφ)⟩

/-- **Filtered surjectivity**: in a locally Noetherian `w`-Grothendieck abelian category `A`, every
morphism `z : X ⟶ c.pt` from a Noetherian object `X` into a `w`-small filtered colimit factors
through some stage `Y.obj j`. -/
theorem IsLocallyNoetherianCat.exists_hom_of_isColimit [IsLocallyNoetherianCat.{w} A] {J : Type w}
    [SmallCategory J] [IsFiltered J] {Y : J ⥤ A} {c : Cocone Y} (hc : IsColimit c) {X : A}
    [IsNoetherianObject X] (z : X ⟶ c.pt) :
    ∃ (j : J) (x : X ⟶ Y.obj j), x ≫ c.ι.app j = z := by
  have : IsConnected J := IsFiltered.isConnected J
  let P : J ⥤ A := pullback c.ι ((Functor.const J).map z)
  let π₁ : P ⟶ Y := pullback.fst c.ι ((Functor.const J).map z)
  let π₂ : P ⟶ (Functor.const J).obj X := pullback.snd c.ι ((Functor.const J).map z)
  let hcP : IsColimit (Cocone.mk X π₂) := hc.pullbackOfHasExactColimitsOfShape z
  let idx := Σ j : J, NoetherianSubobject.{w} (P.obj j)
  have : Nonempty J := IsFiltered.nonempty
  have : Nonempty idx := ⟨⟨Classical.arbitrary J, ⊥⟩⟩
  let img : idx → Subobject X := fun p ↦ imageSubobject (p.2.toSubobject.arrow ≫ π₂.app p.1)
  have hdir : Directed (· ≤ ·) img := by
    intro ⟨j₁, S₁⟩ ⟨j₂, S₂⟩
    let j₃ : J := IsFiltered.max j₁ j₂
    let φ₁ : j₁ ⟶ j₃ := IsFiltered.leftToMax j₁ j₂
    let φ₂ : j₂ ⟶ j₃ := IsFiltered.rightToMax j₁ j₂
    have : IsNoetherianObject (S₁.toSubobject : A) := S₁.isNoetherianObject
    have : IsNoetherianObject (S₂.toSubobject : A) := S₂.isNoetherianObject
    let T₁ : Subobject (P.obj j₃) := imageSubobject (S₁.toSubobject.arrow ≫ P.map φ₁)
    let T₂ : Subobject (P.obj j₃) := imageSubobject (S₂.toSubobject.arrow ≫ P.map φ₂)
    have : IsNoetherianObject (T₁ : A) :=
      isNoetherianObject_of_epi (factorThruImageSubobject _)
    have : IsNoetherianObject (T₂ : A) :=
      isNoetherianObject_of_epi (factorThruImageSubobject _)
    have : IsNoetherianObject ((T₁ ⊔ T₂ : Subobject (P.obj j₃)) : A) :=
      Subobject.isNoetherianObject_sup T₁ T₂
    refine ⟨⟨j₃, NoetherianSubobject.mk.{w} (T₁ ⊔ T₂)⟩, ?_, ?_⟩
    · change imageSubobject (S₁.toSubobject.arrow ≫ π₂.app j₁) ≤
        imageSubobject ((NoetherianSubobject.mk.{w} (T₁ ⊔ T₂)).toSubobject.arrow ≫ π₂.app j₃)
      rw [NoetherianSubobject.toSubobject_mk]
      have hπ₁ : S₁.toSubobject.arrow ≫ π₂.app j₁ =
          (factorThruImageSubobject (S₁.toSubobject.arrow ≫ P.map φ₁) ≫
            Subobject.ofLE T₁ (T₁ ⊔ T₂) le_sup_left) ≫
            (T₁ ⊔ T₂).arrow ≫ π₂.app j₃ := by
        have hnat := π₂.naturality φ₁
        dsimp at hnat
        rw [Category.comp_id] at hnat
        rw [Category.assoc, Subobject.ofLE_arrow_assoc, imageSubobject_arrow_comp_assoc,
          Category.assoc, hnat]
      rw [hπ₁]
      exact imageSubobject_comp_le _ _
    · change imageSubobject (S₂.toSubobject.arrow ≫ π₂.app j₂) ≤
        imageSubobject ((NoetherianSubobject.mk.{w} (T₁ ⊔ T₂)).toSubobject.arrow ≫ π₂.app j₃)
      rw [NoetherianSubobject.toSubobject_mk]
      have hπ₂ : S₂.toSubobject.arrow ≫ π₂.app j₂ =
          (factorThruImageSubobject (S₂.toSubobject.arrow ≫ P.map φ₂) ≫
            Subobject.ofLE T₂ (T₁ ⊔ T₂) le_sup_right) ≫
            (T₁ ⊔ T₂).arrow ≫ π₂.app j₃ := by
        have hnat := π₂.naturality φ₂
        dsimp at hnat
        rw [Category.comp_id] at hnat
        rw [Category.assoc, Subobject.ofLE_arrow_assoc, imageSubobject_arrow_comp_assoc,
          Category.assoc, hnat]
      rw [hπ₂]
      exact imageSubobject_comp_le _ _
  have hub : ∀ U : Subobject X, (∀ p : idx, img p ≤ U) → U = ⊤ := by
    intro U hU
    rw [← Subobject.isIso_arrow_iff_eq_top]
    have : Epi U.arrow := ⟨fun {Z} g₁ g₂ hg ↦ hcP.hom_ext fun j ↦ by
      refine (IsLocallyNoetherianCat.isSeparating_isNoetherianObject.{w} (A := A)) _ _
        fun G hG h ↦ ?_
      have : IsNoetherianObject G := (isNoetherianObject.is_iff G).mpr hG
      have : IsNoetherianObject (imageSubobject h : A) :=
        isNoetherianObject_of_epi (factorThruImageSubobject h)
      have hle : imageSubobject ((imageSubobject h).arrow ≫ π₂.app j) ≤ U := by
        have hp : imageSubobject
            ((NoetherianSubobject.mk.{w} (imageSubobject h)).toSubobject.arrow ≫ π₂.app j) ≤ U :=
          hU ⟨j, NoetherianSubobject.mk.{w} (imageSubobject h)⟩
        rwa [NoetherianSubobject.toSubobject_mk] at hp
      have hcomp : h ≫ π₂.app j =
          factorThruImageSubobject h ≫ (imageSubobject h).arrow ≫ π₂.app j := by
        rw [imageSubobject_arrow_comp_assoc]
      have him : (imageSubobject ((imageSubobject h).arrow ≫ π₂.app j)).Factors (h ≫ π₂.app j) := by
        rw [hcomp]
        exact imageSubobject_factors_comp_self _ _
      have hfac : U.Factors (h ≫ π₂.app j) := Subobject.factors_of_le _ hle him
      dsimp
      rw [← Category.assoc, ← U.factorThru_arrow _ hfac, Category.assoc, hg,
        ← Category.assoc, U.factorThru_arrow, Category.assoc]⟩
    exact isIso_of_mono_of_epi U.arrow
  have : WellFoundedGT (Subobject X) := (isNoetherianObject.is_iff X).mp inferInstance
  obtain ⟨⟨j₀, S₀⟩, htop⟩ := hdir.exists_eq_top_of_unique_upperBound hub
  let p : (S₀.toSubobject : A) ⟶ X := S₀.toSubobject.arrow ≫ π₂.app j₀
  have : IsIso (imageSubobject p).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr htop
  have hp_epi : Epi p := by
    rw [← imageSubobject_arrow_comp p]
    exact epi_comp _ _
  have : IsNoetherianObject (S₀.toSubobject : A) := S₀.isNoetherianObject
  have : IsNoetherianObject (kernel p) := isNoetherianObject_of_mono (kernel.ι p)
  have hker_zero : (kernel.ι p ≫ S₀.toSubobject.arrow ≫ π₁.app j₀) ≫ c.ι.app j₀ = 0 := by
    have hcond := congr_app (pullback.condition (f := c.ι) (g := (Functor.const J).map z)) j₀
    dsimp [P, π₁, π₂] at hcond ⊢
    rw [Category.assoc, Category.assoc, hcond, ← Category.assoc (S₀.toSubobject.arrow),
      ← Category.assoc (kernel.ι p)]
    change (kernel.ι p ≫ p) ≫ z = 0
    rw [kernel.condition, zero_comp]
  obtain ⟨j₁, φ, hφ⟩ := IsGrothendieckAbelian.exists_comp_map_eq_zero_of_isColimit hc
    (kernel.ι p ≫ S₀.toSubobject.arrow ≫ π₁.app j₀) hker_zero
  have hφ' : kernel.ι p ≫ (S₀.toSubobject.arrow ≫ π₁.app j₀ ≫ Y.map φ) = 0 := by
    simpa only [Category.assoc] using hφ
  refine ⟨j₁, Abelian.epiDesc p (S₀.toSubobject.arrow ≫ π₁.app j₀ ≫ Y.map φ) hφ', ?_⟩
  rw [← cancel_epi p, Abelian.comp_epiDesc_assoc, Category.assoc, Category.assoc, c.w φ]
  have hcond := congr_app (pullback.condition (f := c.ι) (g := (Functor.const J).map z)) j₀
  dsimp [P, π₁, π₂] at hcond
  rw [hcond, ← Category.assoc]

/-- **Stenström's theorem**: in a locally Noetherian `w`-Grothendieck abelian category `A`, an
object `X : A` is Noetherian if and only if `X` is `w`-finitely presentable. -/
theorem IsLocallyNoetherianCat.isNoetherianObject_iff_isFinitelyPresentable
    [IsLocallyNoetherianCat.{w} A] (X : A) :
    IsNoetherianObject X ↔ IsFinitelyPresentable.{w} X := by
  refine ⟨fun _ ↦ ?_, fun _ ↦
    IsLocallyNoetherianCat.isNoetherianObject_of_isFinitelyPresentable.{w} X⟩
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ ↦ ⟨fun {Y} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  refine Types.FilteredColimit.isColimitOf' _ _ (fun z ↦ ?_) (fun j y₁ y₂ hy ↦ ?_)
  · obtain ⟨j, x, hx⟩ := IsLocallyNoetherianCat.exists_hom_of_isColimit hc z
    exact ⟨j, x, hx.symm⟩
  · exact IsGrothendieckAbelian.exists_comp_map_eq_of_isColimit hc y₁ y₂ hy

end Stenstrom

end LocallyNoetherian

end CategoryTheory

/-! ### Locally Noetherian module categories and infinite-product counterexample -/

namespace ModuleCat

section Ring

variable (R : Type u) [Ring R]

/-- Evaluation at `1 : R` identifies morphisms `ModuleCat.of R R ⟶ M` with elements of `M`. -/
def homRingEquiv (M : ModuleCat.{u} R) : (ModuleCat.of R R ⟶ M) ≃ M :=
  ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R ℕ M).toEquiv

/-- Forward evaluation of `homRingEquiv R M` evaluates `f` at `1 : R`. -/
@[simp, grind =]
theorem homRingEquiv_apply (M : ModuleCat.{u} R) (f : ModuleCat.of R R ⟶ M) :
    homRingEquiv R M f = f 1 :=
  rfl

/-- Inverse evaluation of `homRingEquiv R M` sends `m : M` to `LinearMap.toSpanSingleton R M m`. -/
@[simp, grind =]
theorem homRingEquiv_symm_apply (M : ModuleCat.{u} R) (m : M) :
    (homRingEquiv R M).symm m = ModuleCat.ofHom (LinearMap.toSpanSingleton R M m) := by
  ext
  simp [homRingEquiv, ModuleCat.homEquiv]

/-- Evaluation at `1 : R` defines a natural isomorphism
`coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R)`. -/
def coyonedaObjSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun M ↦ (homRingEquiv R M).toIso) fun {_ _} _ ↦ by
    ext
    rfl

/-- Forward component of `coyonedaObjSelfIsoForget R` at `M` evaluates `f` at `1 : R`. -/
@[simp, grind =]
theorem coyonedaObjSelfIsoForget_hom_app (M : ModuleCat.{u} R) (f : ModuleCat.of R R ⟶ M) :
    (coyonedaObjSelfIsoForget R).hom.app M f = f 1 :=
  rfl

/-- Inverse component of `coyonedaObjSelfIsoForget R` at `M` sends `m` to
`LinearMap.toSpanSingleton R M m`. -/
@[simp, grind =]
theorem coyonedaObjSelfIsoForget_inv_app (M : ModuleCat.{u} R) (m : M) :
    (coyonedaObjSelfIsoForget R).inv.app M m =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R M m) := by
  simp [coyonedaObjSelfIsoForget]

/-- The regular module `ModuleCat.of R R` is finitely presentable in `ModuleCat.{u} R`. -/
instance isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso (coyonedaObjSelfIsoForget R).symm⟩

/-- The regular module `ModuleCat.of R R` is a separator in `ModuleCat.{u} R`. -/
theorem isSeparator_self : IsSeparator (ModuleCat.of R R) := by
  rw [isSeparator_iff_faithful_coyoneda_obj]
  exact Functor.Faithful.of_iso (coyonedaObjSelfIsoForget R).symm

/-- The Grothendieck abelian category `ModuleCat.{u} R` is locally Noetherian if and only if `R`
is a left Noetherian ring. -/
@[simp, grind =]
theorem isLocallyNoetherianCat_iff :
    IsLocallyNoetherianCat.{u} (ModuleCat.{u} R) ↔ IsNoetherianRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hNoethObj : IsNoetherianObject (ModuleCat.of R R) :=
      IsLocallyNoetherianCat.isNoetherianObject_of_isFinitelyPresentable.{u} (ModuleCat.of R R)
    rwa [ModuleCat.isNoetherianObject_iff, ← isNoetherianRing_iff] at hNoethObj
  · refine IsLocallyNoetherianCat.of_isSeparating
      (P := ObjectProperty.singleton (ModuleCat.of R R)) ?_ (isSeparator_self R)
    rw [ObjectProperty.singleton_le_iff, ← isNoetherianObject.is_iff]
    exact ModuleCat.isNoetherianObject_self

/-- Over a left Noetherian ring `R`, `ModuleCat.{u} R` is locally Noetherian. -/
instance instIsLocallyNoetherianCatOfIsNoetherianRing [IsNoetherianRing R] :
    IsLocallyNoetherianCat.{u} (ModuleCat.{u} R) :=
  (isLocallyNoetherianCat_iff R).mpr inferInstance

end Ring

section Counterexample

/-- The category `ModuleCat.{0} ℤ` of abelian groups is locally Noetherian. -/
theorem isLocallyNoetherianCat_int : IsLocallyNoetherianCat.{0} (ModuleCat.{0} ℤ) :=
  inferInstance

/-- The prefix-vanishing ideal `{f : ℕ → ℤ | ∀ k ≥ n, f k = 0}` in the infinite product ring
`ℕ → ℤ`. -/
def prefixZeroIdeal (n : ℕ) : Ideal (ℕ → ℤ) where
  carrier := {f | ∀ k ≥ n, f k = 0}
  add_mem' {f g} hf hg k hk := by simp [hf k hk, hg k hk]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf k hk := by simp [hf k hk]

/-- Membership characterization for `prefixZeroIdeal n`. -/
@[grind =]
theorem mem_prefixZeroIdeal_iff {n : ℕ} {f : ℕ → ℤ} :
    f ∈ prefixZeroIdeal n ↔ ∀ k ≥ n, f k = 0 :=
  Iff.rfl

/-- The prefix-vanishing ideals form a strictly ascending chain
`prefixZeroIdeal n < prefixZeroIdeal (n + 1)` in `Ideal (ℕ → ℤ)`. -/
theorem prefixZeroIdeal_lt_succ (n : ℕ) : prefixZeroIdeal n < prefixZeroIdeal (n + 1) := by
  classical
  refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (Nat.le_of_succ_le hk)) fun heq ↦ ?_
  have hmem : Pi.single n (1 : ℤ) ∈ prefixZeroIdeal (n + 1) := fun k hk ↦
    Pi.single_eq_of_ne (Nat.ne_of_gt hk) 1
  rw [← heq] at hmem
  have hzero : (Pi.single n (1 : ℤ) : ℕ → ℤ) n = 0 := hmem n le_rfl
  rw [Pi.single_eq_same] at hzero
  exact one_ne_zero hzero

/-- The infinite product ring `ℕ → ℤ` is not left Noetherian. -/
theorem not_isNoetherianRing_nat_arrow_int : ¬ IsNoetherianRing (ℕ → ℤ) := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  intro hwf
  exact not_strictMono_of_wellFoundedGT prefixZeroIdeal
    (strictMono_nat_of_lt_succ prefixZeroIdeal_lt_succ)

/-- Concrete non-example: `ModuleCat.{0} (ℕ → ℤ)` is a Grothendieck abelian category that is not
locally Noetherian. -/
theorem not_isLocallyNoetherianCat_nat_arrow_int :
    ¬ IsLocallyNoetherianCat.{0} (ModuleCat.{0} (ℕ → ℤ)) := by
  rw [isLocallyNoetherianCat_iff]
  exact not_isNoetherianRing_nat_arrow_int

end Counterexample

end ModuleCat
