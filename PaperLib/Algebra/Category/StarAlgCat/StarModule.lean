module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.TransferInstance
public import TauCeti.Algebra.Category.StarModuleCat.Basic

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Involutive Modules: Preadditivity, Biproducts, and Small Limits

Star-structure instances on `PUnit` and `Shrink`, together with isomorphism/monomorphism criteria,
preadditivity, zero object, binary biproducts, and small limits (preserved and reflected by
`forget` and `forget₂ _ (ModuleCat R)`) for `TauCeti.StarModuleCat R`.

## Main declarations

- `PUnit.instStarRing`, `PUnit.instStarModule`, `Shrink.instStar`, `Shrink.equivShrink_symm_star`,
  `Shrink.instStarAddMonoid`, `Shrink.instStarRing`, `Shrink.instStarModule`.
- `TauCeti.StarModuleCat.isIso_iff_bijective`, `TauCeti.StarModuleCat.instPreadditive`,
  `TauCeti.StarModuleCat.isZero_of_subsingleton`, `TauCeti.StarModuleCat.instHasZeroObject`,
  `TauCeti.StarModuleCat.mono_iff_injective`, `TauCeti.StarModuleCat.sectionsStarModule`,
  `TauCeti.StarModuleCat.limitCone`, `TauCeti.StarModuleCat.limitConeIsLimit`,
  `TauCeti.StarModuleCat.instHasLimitsOfSize`, `TauCeti.StarModuleCat.instHasLimits`,
  `TauCeti.StarModuleCat.instHasBinaryBiproducts`.
-/

public section
open CategoryTheory Limits
universe t v w u

namespace PUnit
/-- Trivial `StarRing` structure on `PUnit`. -/
instance instStarRing : StarRing PUnit.{u + 1} :=
  { star _ := unit, star_involutive _ := rfl, star_mul _ _ := rfl, star_add _ _ := rfl }

/-- Trivial `StarModule` structure on `PUnit` for any type `R` with `Star` and `SMul`. -/
instance instStarModule {R : Type*} [Star R] [SMul R PUnit.{u + 1}] :
    StarModule R PUnit.{u + 1} := ⟨fun _ _ ↦ rfl⟩
end PUnit

noncomputable section
namespace Shrink
/-- `Star` instance on `Shrink.{v} α` transferred along `(equivShrink α).symm`. -/
instance instStar {α : Type u} [Small.{v} α] [Star α] : Star (Shrink.{v} α) :=
  (equivShrink α).symm.star

/-- `(equivShrink α).symm` commutes with `star` on `Shrink.{v} α`. -/
@[simp] theorem equivShrink_symm_star {α : Type u} [Small.{v} α] [Star α] (x : Shrink.{v} α) :
    (equivShrink α).symm (star x) = star ((equivShrink α).symm x) :=
  (equivShrink α).symm_apply_apply _

/-- `StarAddMonoid` instance on `Shrink.{v} α` transferred from a `StarAddMonoid α`. -/
instance instStarAddMonoid {α : Type u} [Small.{v} α] [AddMonoid α] [StarAddMonoid α] :
    StarAddMonoid (Shrink.{v} α) := (equivShrink α).symm.starAddMonoid

/-- `StarRing` instance on `Shrink.{v} α` transferred from a `StarRing` semiring `α`. -/
instance instStarRing {α : Type u} [Small.{v} α] [Semiring α] [StarRing α] :
    StarRing (Shrink.{v} α) := (equivShrink α).symm.starRing

/-- `StarModule R` instance on `Shrink.{v} α` transferred along `(equivShrink α).symm`. -/
instance instStarModule (R : Type*) {α : Type u} [Small.{v} α] [Star R] [SMul R α]
    [Star α] [StarModule R α] : StarModule R (Shrink.{v} α) := (equivShrink α).symm.starModule R
end Shrink

namespace TauCeti.StarModuleCat
section Basic
variable {R : Type u} [Ring R] [StarRing R]
/-- Over a `⋆`-ring `R`, `forget (StarModuleCat R)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget (StarModuleCat.{w} R)).ReflectsIsomorphisms where
  reflects {_ _} f _ := by
    let e : _ ≃ₗ[R] _ := { f.hom, (asIso ((forget (StarModuleCat.{w} R)).map f)).toEquiv with }
    have hIso : IsIso (isoMk e f.map_star').hom := inferInstance
    rwa [hom_ext (isoMk_hom_hom e f.map_star')] at hIso

/-- Over a `⋆`-ring `R`, `forget₂ (StarModuleCat R) (ModuleCat R)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂ :
    (forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_comp _ (forget (ModuleCat.{w} R))

/-- Over a `⋆`-ring `R`, `f` in `StarModuleCat R` is an isomorphism iff `f` is bijective. -/
theorem isIso_iff_bijective {V W : StarModuleCat.{w} R} (f : V ⟶ W) :
    IsIso f ↔ Function.Bijective f :=
  ConcreteCategory.isIso_iff_bijective f

/-- Zero morphism in `StarModuleCat R` over a `⋆`-ring `R`. -/
instance instZeroHom (V W : StarModuleCat.{w} R) : Zero (V ⟶ W) := ⟨ofHom 0 (fun _ ↦ by simp)⟩

/-- Pointwise addition of morphisms in `StarModuleCat R` over a `⋆`-ring `R`. -/
instance instAddHom (V W : StarModuleCat.{w} R) : Add (V ⟶ W) :=
  ⟨fun f g ↦ ofHom (f.hom + g.hom) (fun _ ↦ by simp)⟩

/-- Pointwise negation of morphisms in `StarModuleCat R` over a `⋆`-ring `R`. -/
instance instNegHom (V W : StarModuleCat.{w} R) : Neg (V ⟶ W) :=
  ⟨fun f ↦ ofHom (-f.hom) (fun _ ↦ by simp)⟩

/-- Pointwise subtraction of morphisms in `StarModuleCat R` over a `⋆`-ring `R`. -/
instance instSubHom (V W : StarModuleCat.{w} R) : Sub (V ⟶ W) :=
  ⟨fun f g ↦ ofHom (f.hom - g.hom) (fun _ ↦ by simp [star_sub])⟩

/-- The underlying linear map of the zero morphism in `StarModuleCat R` is `0`. -/
@[simp, grind =] theorem hom_zero (V W : StarModuleCat.{w} R) : (0 : V ⟶ W).hom = 0 := rfl

/-- The underlying linear map of a sum of morphisms in `StarModuleCat R` is the pointwise sum. -/
@[simp, grind =] theorem hom_add {V W : StarModuleCat.{w} R} (f g : V ⟶ W) :
    (f + g).hom = f.hom + g.hom := rfl

/-- The underlying linear map of a negated morphism in `StarModuleCat R` is its negation. -/
@[simp, grind =] theorem hom_neg {V W : StarModuleCat.{w} R} (f : V ⟶ W) : (-f).hom = -f.hom := rfl

/-- The underlying linear map of a difference of morphisms in `StarModuleCat R` is the
pointwise difference. -/
@[simp, grind =] theorem hom_sub {V W : StarModuleCat.{w} R} (f g : V ⟶ W) :
    (f - g).hom = f.hom - g.hom := rfl

/-- `AddCommGroup` structure on hom-sets in `StarModuleCat R` over a `⋆`-ring `R`. -/
instance instAddCommGroupHom (V W : StarModuleCat.{w} R) : AddCommGroup (V ⟶ W) :=
  let _ : SMul ℕ (V ⟶ W) := ⟨fun n f ↦ ofHom (n • f.hom) (fun _ ↦ by simp)⟩
  let _ : SMul ℤ (V ⟶ W) := ⟨fun n f ↦ ofHom (n • f.hom) (fun _ ↦ by simp)⟩
  Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ hom_ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `StarModuleCat R` is preadditive over any `⋆`-ring `R`. -/
instance instPreadditive : Preadditive (StarModuleCat.{w} R) :=
  { homGroup := instAddCommGroupHom
    add_comp := fun _ _ _ f g h ↦ hom_ext (LinearMap.comp_add f.hom g.hom h.hom)
    comp_add := fun _ _ _ f g h ↦ hom_ext (LinearMap.add_comp f.hom h.hom g.hom) }

/-- `forget₂ (StarModuleCat R) (ModuleCat R)` is an additive functor over any `⋆`-ring `R`. -/
instance instAdditiveForget₂ : (forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)).Additive where

/-- Over a `⋆`-ring `R`, every subsingleton object in `StarModuleCat R` is a zero object. -/
theorem isZero_of_subsingleton (V : StarModuleCat.{w} R) [Subsingleton V] : IsZero V :=
  ⟨fun _ ↦ ⟨⟨0⟩, fun _ ↦ hom_ext <| LinearMap.ext fun v ↦ by simp [Subsingleton.elim v 0]⟩,
    fun _ ↦ ⟨⟨0⟩, fun _ ↦ hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- `StarModuleCat R` has a zero object (`of R PUnit`) over any `⋆`-ring `R`. -/
instance instHasZeroObject : HasZeroObject (StarModuleCat.{w} R) :=
  ⟨⟨of R PUnit.{w + 1}, isZero_of_subsingleton (of R PUnit.{w + 1})⟩⟩

/-- Over a `⋆`-ring `R`, `f` in `StarModuleCat R` is monic iff `f.hom` is injective. -/
theorem mono_iff_injective {V W : StarModuleCat.{w} R} (f : V ⟶ W) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf ↦ ⟨fun _ _ heq ↦
    hom_ext <| LinearMap.ext fun x ↦ hf <| DFunLike.congr_fun (congrArg Hom.hom heq) x⟩⟩
  let K : Submodule R V := LinearMap.ker f.hom
  let _ : StarAddMonoid K :=
    { star z := ⟨star z.val, LinearMap.mem_ker.mpr <|
        (f.map_star' z.val).trans <|
          (congrArg star (LinearMap.mem_ker.mp z.property)).trans (star_zero _)⟩
      star_involutive z := Subtype.ext (star_star z.val)
      star_add z₁ z₂ := Subtype.ext (star_add z₁.val z₂.val) }
  let _ : StarModule R K := ⟨fun r z ↦ Subtype.ext (star_smul r z.val)⟩
  let ι : of R K ⟶ V := ofHom K.subtype (fun _ ↦ rfl)
  have hι : ι = 0 := (cancel_mono f).mp <| (hom_ext <|
    LinearMap.ext fun (z : K) ↦ LinearMap.mem_ker.mp z.property).trans (zero_comp (f := f)).symm
  exact sub_eq_zero.mp <| DFunLike.congr_fun (congrArg Hom.hom hι)
    ⟨x - y, LinearMap.mem_ker.mpr (by rw [map_sub, hxy, sub_self])⟩
end Basic
section Limits
variable {R : Type u} [Ring R] {J : Type v} [Category.{t} J]
private theorem reflectsLimit_forget_moduleCat (G : J ⥤ ModuleCat.{w} R) :
    ReflectsLimit G (forget (ModuleCat.{w} R)) where
  reflects {_} hc := ⟨by
    have : Small.{w} (Functor.sections (G ⋙ forget (ModuleCat.{w} R))) :=
      (Types.hasLimit_iff_small_sections _).mp ⟨_, hc⟩
    have : PreservesLimit G (forget (ModuleCat.{w} R)) :=
      preservesLimit_of_preserves_limit_cone (ModuleCat.HasLimits.limitConeIsLimit G)
        (Types.Small.limitConeIsLimit.{v, w} (G ⋙ forget (ModuleCat.{w} R)))
    have := reflectsLimit_of_reflectsIsomorphisms G (forget (ModuleCat.{w} R))
    exact isLimitOfReflects (forget (ModuleCat.{w} R)) hc⟩
variable [StarRing R] (F : J ⥤ StarModuleCat.{w} R)
/-- Compatible sections of `F : J ⥤ StarModuleCat R` as an `R`-submodule of `∀ j, F.obj j`. -/
abbrev sectionsSubmodule : Submodule R (∀ j, F.obj j) :=
  ModuleCat.sectionsSubmodule (F ⋙ forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R))

/-- Definitional unfolding of `sectionsSubmodule F` as `ModuleCat.sectionsSubmodule`. -/
theorem sectionsSubmodule_def : sectionsSubmodule F =
    ModuleCat.sectionsSubmodule (F ⋙ forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)) := rfl

/-- Coordinatewise `StarAddMonoid` structure on `sectionsSubmodule F` over a `⋆`-ring `R`. -/
instance instStarAddMonoidSections : StarAddMonoid (sectionsSubmodule F) where
  star s := ⟨star s.val, fun {_ _} u ↦ ((F.map u).map_star' _).trans (congrArg star (s.property u))⟩
  star_involutive s := Subtype.ext (star_star s.val)
  star_add s₁ s₂ := Subtype.ext (star_add s₁.val s₂.val)

/-- Coordinatewise `StarModule R` structure on `sectionsSubmodule F` over a `⋆`-ring `R`. -/
instance instStarModuleSections : StarModule R (sectionsSubmodule F) :=
  ⟨fun r s ↦ Subtype.ext <| funext fun j ↦ star_smul r (s.val j)⟩
section SmallSections
variable [Small.{w} (Functor.sections (F ⋙ forget (StarModuleCat.{w} R)))]
/-- `w`-smallness of `sectionsSubmodule F` from `w`-smallness of `(F ⋙ forget _).sections`. -/
instance instSmallSectionsSubmodule : Small.{w} (sectionsSubmodule F) :=
  ‹Small.{w} (Functor.sections (F ⋙ forget (StarModuleCat.{w} R)))›

/-- Bundled `StarModuleCat R` object of universe-shrunk compatible sections of `F`. -/
abbrev sectionsStarModule : StarModuleCat.{w} R := of R (Shrink.{w} (sectionsSubmodule F))

/-- Definitional unfolding of `sectionsStarModule F`. -/
theorem sectionsStarModule_def :
    sectionsStarModule F = of R (Shrink.{w} (sectionsSubmodule F)) := rfl

/-- Explicit limit cone for `F : J ⥤ StarModuleCat R` with apex `sectionsStarModule F`. -/
@[expose] def limitCone : Cone F where
  pt := sectionsStarModule F
  π :=
    { app j := ofHom (((LinearMap.proj j).comp (sectionsSubmodule F).subtype).comp
          (Shrink.linearEquiv R (sectionsSubmodule F)).toLinearMap) (fun x ↦ by
        change ((equivShrink (sectionsSubmodule F)).symm (star x)).val j =
          star (((equivShrink (sectionsSubmodule F)).symm x).val j)
        rw [Shrink.equivShrink_symm_star]
        rfl)
      naturality _ _ u := hom_ext <| LinearMap.ext fun x ↦
        (((equivShrink (sectionsSubmodule F)).symm x).property u).symm }

/-- Cone-point formula for `TauCeti.StarModuleCat.limitCone F`. -/
theorem limitCone_def : (limitCone F).pt = sectionsStarModule F := rfl

/-- Evaluation of the `j`-th projection of `limitCone F` at `x`. -/
@[simp] theorem limitCone_π_apply (j : J) (x : Shrink.{w} (sectionsSubmodule F)) :
    dsimp% (limitCone F).π.app j x = ((equivShrink (sectionsSubmodule F)).symm x).val j := rfl

private def liftToSections (s : Cone F) : s.pt →ₗ[R] sectionsSubmodule F :=
  { toFun v := ⟨fun j ↦ s.π.app j v, fun {_ _} u ↦ DFunLike.congr_fun (congrArg Hom.hom (s.w u)) v⟩
    map_add' x y := Subtype.ext <| funext fun j ↦ map_add (s.π.app j).hom x y
    map_smul' r x := Subtype.ext <| funext fun j ↦ map_smul (s.π.app j).hom r x }

/-- Witness that `limitCone F` is a limit cone in `StarModuleCat R`. -/
def limitConeIsLimit : IsLimit (limitCone F) where
  lift s := ofHom (W := sectionsStarModule F)
    ((Shrink.linearEquiv R (sectionsSubmodule F)).symm.toLinearMap.comp (liftToSections F s))
    (fun v ↦ by
      apply (equivShrink (sectionsSubmodule F)).symm.injective
      rw [Shrink.equivShrink_symm_star]
      exact ((Equiv.symm_apply_apply _ _).trans <|
        Subtype.ext <| funext fun j ↦ (s.π.app j).map_star' v).trans
        (congrArg star (Equiv.symm_apply_apply _ _)).symm)
  fac s j := hom_ext <| LinearMap.ext fun v ↦ congrArg (fun (u : sectionsSubmodule F) ↦ u.val j)
    (Equiv.symm_apply_apply (equivShrink (sectionsSubmodule F)) (liftToSections F s v))
  uniq s m hm := hom_ext <| LinearMap.ext fun v ↦
    (equivShrink (sectionsSubmodule F)).symm.injective <|
      (Subtype.ext <| funext fun j ↦ DFunLike.congr_fun (congrArg Hom.hom (hm j)) v).trans
        (Equiv.symm_apply_apply (equivShrink (sectionsSubmodule F)) (liftToSections F s v)).symm

/-- Existence of the limit of `F : J ⥤ StarModuleCat R` when `(F ⋙ forget _).sections` is small. -/
instance instHasLimit : HasLimit F := HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩

/-- `forget (StarModuleCat R)` preserves the limit of `F` for small `(F ⋙ forget _).sections`. -/
instance instPreservesLimitForget : PreservesLimit F (forget (StarModuleCat.{w} R)) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) <|
    Nonempty.some <| (Types.isLimit_iff_bijective_sectionOfCone _).mpr
      ⟨fun _ _ hxy ↦ (equivShrink (sectionsSubmodule F)).symm.injective <|
          Subtype.ext <| funext fun j ↦ congrFun (congrArg Subtype.val hxy) j,
        fun s ↦ ⟨equivShrink (sectionsSubmodule F) ⟨s.val, s.property⟩,
          Subtype.ext <| funext fun j ↦
          congrArg (fun (u : sectionsSubmodule F) ↦ u.val j)
            (Equiv.symm_apply_apply (equivShrink (sectionsSubmodule F)) ⟨s.val, s.property⟩)⟩⟩

/-- `forget₂ (StarModuleCat R) (ModuleCat R)` preserves the limit of `F`. -/
instance instPreservesLimitForget₂ :
    PreservesLimit F (forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)) := by
  have : ReflectsLimit (F ⋙ forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R))
      (forget (ModuleCat.{w} R)) := reflectsLimit_forget_moduleCat _
  have : PreservesLimit F
      (forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R) ⋙ forget (ModuleCat.{w} R)) := by
    rw [HasForget₂.forget_comp]
    infer_instance
  exact preservesLimit_of_reflects_of_preserves
    (forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)) (forget (ModuleCat.{w} R))
end SmallSections
/-- `StarModuleCat.{w} R` has limits of every `w`-small shape `J` over any `⋆`-ring `R`. -/
instance instHasLimitsOfShape [Small.{w} J] : HasLimitsOfShape J (StarModuleCat.{w} R) where

/-- `StarModuleCat.{w} R` has limits of size `{t, v}` whenever `UnivLE.{v, w}`. -/
instance instHasLimitsOfSize [UnivLE.{v, w}] : HasLimitsOfSize.{t, v} (StarModuleCat.{w} R) :=
  ⟨fun _ ↦ inferInstance⟩

/-- `StarModuleCat.{w} R` has all small limits over any `⋆`-ring `R`. -/
instance instHasLimits : HasLimits (StarModuleCat.{w} R) := instHasLimitsOfSize.{w, w, w, u}

/-- `StarModuleCat.{w} R` has binary biproducts over any `⋆`-ring `R`. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (StarModuleCat.{w} R) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- `forget (StarModuleCat.{w} R)` preserves limits of size `{t, v}` when `UnivLE.{v, w}`. -/
instance instPreservesLimitsOfSizeForget [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget (StarModuleCat.{w} R)) where
  preservesLimitsOfShape := { preservesLimit := inferInstance }

/-- `forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)` preserves limits of size `{t, v}`. -/
instance instPreservesLimitsOfSizeForget₂ [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)) where
  preservesLimitsOfShape := { preservesLimit := inferInstance }

/-- `forget (StarModuleCat.{w} R)` reflects limits of arbitrary diagrams `F`. -/
instance instReflectsLimitForget : ReflectsLimit F (forget (StarModuleCat.{w} R)) where
  reflects {_} hc := ⟨by
    have : Small.{w} (Functor.sections (F ⋙ forget (StarModuleCat.{w} R))) :=
      (Types.hasLimit_iff_small_sections (F ⋙ forget (StarModuleCat.{w} R))).mp ⟨_, hc⟩
    have := reflectsLimit_of_reflectsIsomorphisms F (forget (StarModuleCat.{w} R))
    exact isLimitOfReflects (forget (StarModuleCat.{w} R)) hc⟩

/-- `forget (StarModuleCat.{w} R)` reflects limits of every shape `J`. -/
instance instReflectsLimitsOfShapeForget :
    ReflectsLimitsOfShape J (forget (StarModuleCat.{w} R)) where

/-- `forget (StarModuleCat.{w} R)` reflects limits of every size `{t, v}`. -/
instance instReflectsLimitsOfSizeForget :
    ReflectsLimitsOfSize.{t, v} (forget (StarModuleCat.{w} R)) where

/-- `forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)` reflects limits of size `{t, v}`. -/
instance instReflectsLimitsOfSizeForget₂ [UnivLE.{v, w}] :
    ReflectsLimitsOfSize.{t, v} (forget₂ (StarModuleCat.{w} R) (ModuleCat.{w} R)) :=
  reflectsLimits_of_reflectsIsomorphisms
end Limits
end TauCeti.StarModuleCat
end
