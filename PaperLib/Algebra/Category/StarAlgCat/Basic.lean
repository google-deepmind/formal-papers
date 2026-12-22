module

public import PaperLib.Algebra.Category.StarAlgCat.StarModule
public import Mathlib.Algebra.Category.AlgCat.Limits
public import Mathlib.Algebra.Star.Subalgebra

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# The Category of Unital Star-Algebras: Objects, Morphisms, and Small Limits

Definition of the concrete category `StarAlgCat R` of associative unital `R`-`⋆`-algebras over a
commutative `⋆`-ring `R`, equivalences between categorical isomorphisms and `StarAlgEquiv`,
forgetful functors to `AlgCat R`, `TauCeti.StarModuleCat R`, and `RingCat`, isomorphism and
monomorphism characterizations, and small limits via `StarAlgCat.sectionsStarSubalgebra`.

## Main declarations

- `StarAlgCat`, `StarAlgCat.of`, `StarAlgCat.Hom`, `StarAlgCat.ofHom`,
  `StarAlgEquiv.toStarAlgCatIso`, `CategoryTheory.Iso.toStarAlgEquiv`,
  `StarAlgCat.instHasForgetToAlgCat`, `StarAlgCat.instHasForgetToStarModuleCat`,
  `StarAlgCat.instHasForgetToRingCat`, `StarAlgCat.isIso_iff_bijective`,
  `StarAlgCat.mono_iff_injective`.
- `StarAlgCat.sectionsStarSubalgebra`, `StarAlgCat.limitCone`, `StarAlgCat.limitConeIsLimit`,
  `StarAlgCat.instHasLimitsOfSize`, `StarAlgCat.instHasLimits`,
  `StarAlgCat.instPreservesLimitsOfSizeForget`, `StarAlgCat.instReflectsLimitsOfSizeForget`.
-/

public section
open CategoryTheory Limits
universe t v w u

/-- Bundled category of associative unital `R`-`⋆`-algebras over a commutative `⋆`-ring `R`. -/
structure StarAlgCat (R : Type u) [CommRing R] [StarRing R] where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- Ring structure on `carrier`. -/
  [instRing : Ring carrier]
  /-- Unital `R`-algebra structure on `carrier`. -/
  [instAlgebra : Algebra R carrier]
  /-- Ring anti-involution on `carrier`. -/
  [instStarRing : StarRing carrier]
  /-- Compatibility `(r • a)⋆ = r⋆ • a⋆` on `carrier`. -/
  [instStarModule : StarModule R carrier]
attribute [instance] StarAlgCat.instRing StarAlgCat.instAlgebra
  StarAlgCat.instStarRing StarAlgCat.instStarModule

namespace StarAlgCat
section Basic
variable (R : Type u) [CommRing R] [StarRing R]
/-- Coercion from an object of `StarAlgCat R` to its underlying type. -/
instance instCoeSort : CoeSort (StarAlgCat.{v} R) (Type v) := ⟨StarAlgCat.carrier⟩
attribute [coe] StarAlgCat.carrier
/-- Bundle `[Ring A] [Algebra R A] [StarRing A] [StarModule R A]` as an object of `StarAlgCat R`. -/
abbrev of (A : Type v) [Ring A] [Algebra R A] [StarRing A] [StarModule R A] :
    StarAlgCat.{v} R := ⟨A⟩

/-- Carrier-projection identity `(of R A : Type v) = A`. -/
theorem of_def (A : Type v) [Ring A] [Algebra R A] [StarRing A] [StarModule R A] :
    (of R A : Type v) = A := rfl
variable {R}
/-- Bundled unital `⋆`-algebra morphisms in `StarAlgCat R`. -/
@[ext] structure Hom (A B : StarAlgCat.{v} R) where
  /-- Construct a morphism from a `StarAlgHom`. -/
  mk ::
  /-- The underlying `StarAlgHom`. -/
  hom' : A →⋆ₐ[R] B

/-- Category structure on `StarAlgCat R` via identity and composition of `StarAlgHom`s. -/
instance instCategory : Category (StarAlgCat.{v} R) :=
  { Hom := Hom, id A := ⟨StarAlgHom.id R A⟩, comp f g := ⟨g.hom'.comp f.hom'⟩ }

/-- Concrete category structure on `StarAlgCat R` with `StarAlgHom` morphisms. -/
instance instConcreteCategory : ConcreteCategory (StarAlgCat.{v} R) (· →⋆ₐ[R] ·) :=
  { hom := Hom.hom', ofHom := Hom.mk }

/-- Extract the underlying `StarAlgHom` from a morphism in `StarAlgCat R`. -/
abbrev Hom.hom {A B : StarAlgCat.{v} R} (f : Hom A B) : A →⋆ₐ[R] B :=
  ConcreteCategory.hom (C := StarAlgCat.{v} R) f

/-- Definitional unfolding of `Hom.hom` as the structure field `Hom.hom'`. -/
theorem Hom.hom_def {A B : StarAlgCat.{v} R} (f : Hom A B) : f.hom = f.hom' := rfl

/-- Package a `StarAlgHom` as a morphism in `StarAlgCat R`. -/
abbrev ofHom {A B : Type v} [Ring A] [Algebra R A] [StarRing A] [StarModule R A]
    [Ring B] [Algebra R B] [StarRing B] [StarModule R B] (f : A →⋆ₐ[R] B) :
    of R A ⟶ of R B := ConcreteCategory.ofHom (C := StarAlgCat.{v} R) f

/-- Two morphisms in `StarAlgCat R` are equal if their underlying `StarAlgHom`s agree. -/
@[ext] theorem hom_ext {A B : StarAlgCat.{v} R} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- The underlying `StarAlgHom` of the identity morphism in `StarAlgCat R` is `StarAlgHom.id`. -/
@[simp, grind =] theorem hom_id (A : StarAlgCat.{v} R) :
    (𝟙 A : A ⟶ A).hom = StarAlgHom.id R A := rfl

/-- The underlying `StarAlgHom` of a composite in `StarAlgCat R` is the composite `StarAlgHom`. -/
@[simp, grind =] theorem hom_comp {A B C : StarAlgCat.{v} R} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extracting `hom` from `ofHom f` recovers `f`. -/
@[simp, grind =] theorem hom_ofHom {A B : Type v} [Ring A] [Algebra R A] [StarRing A]
    [StarModule R A] [Ring B] [Algebra R B] [StarRing B] [StarModule R B] (f : A →⋆ₐ[R] B) :
    (ofHom f).hom = f := rfl

/-- Re-packaging `f.hom` via `ofHom` recovers `f`. -/
@[simp, grind =] theorem ofHom_hom {A B : StarAlgCat.{v} R} (f : A ⟶ B) : ofHom f.hom = f := rfl

/-- Packaging `StarAlgHom.id R A` via `ofHom` yields `𝟙 (of R A)`. -/
@[simp, grind =] theorem ofHom_id (A : Type v) [Ring A] [Algebra R A] [StarRing A]
    [StarModule R A] : ofHom (StarAlgHom.id R A) = 𝟙 (of R A) := rfl

/-- Packaging a composition of `StarAlgHom`s via `ofHom` yields categorical composition. -/
@[simp, grind =] theorem ofHom_comp {A B C : Type v} [Ring A] [Algebra R A] [StarRing A]
    [StarModule R A] [Ring B] [Algebra R B] [StarRing B] [StarModule R B]
    [Ring C] [Algebra R C] [StarRing C] [StarModule R C]
    (f : A →⋆ₐ[R] B) (g : B →⋆ₐ[R] C) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Default object `of R PUnit` in `StarAlgCat R`. -/
instance instInhabited : Inhabited (StarAlgCat.{v} R) := ⟨of R PUnit.{v + 1}⟩
end Basic
end StarAlgCat

section StarAlgIso
variable {R : Type u} [CommRing R] [StarRing R]
section OfCarrier
variable {A B : Type v} [Ring A] [Algebra R A] [StarRing A] [StarModule R A]
  [Ring B] [Algebra R B] [StarRing B] [StarModule R B]
/-- Build an isomorphism in `StarAlgCat R` from a `StarAlgEquiv`. -/
@[expose] def StarAlgEquiv.toStarAlgCatIso (e : A ≃⋆ₐ[R] B) :
    StarAlgCat.of R A ≅ StarAlgCat.of R B where
  hom := StarAlgCat.ofHom e.toStarAlgHom
  inv := StarAlgCat.ofHom e.symm.toStarAlgHom
  hom_inv_id := StarAlgCat.hom_ext <| StarAlgHom.ext e.symm_apply_apply
  inv_hom_id := StarAlgCat.hom_ext <| StarAlgHom.ext e.apply_symm_apply

/-- Forward morphism of `e.toStarAlgCatIso` is `ofHom e.toStarAlgHom`. -/
@[simp] theorem StarAlgEquiv.toStarAlgCatIso_hom (e : A ≃⋆ₐ[R] B) :
    e.toStarAlgCatIso.hom = StarAlgCat.ofHom e.toStarAlgHom := rfl

/-- Inverse morphism of `e.toStarAlgCatIso` is `ofHom e.symm.toStarAlgHom`. -/
@[simp] theorem StarAlgEquiv.toStarAlgCatIso_inv (e : A ≃⋆ₐ[R] B) :
    e.toStarAlgCatIso.inv = StarAlgCat.ofHom e.symm.toStarAlgHom := rfl
end OfCarrier
/-- Build a `StarAlgEquiv` from an isomorphism in `StarAlgCat R`. -/
@[expose] def CategoryTheory.Iso.toStarAlgEquiv {A B : StarAlgCat.{v} R} (i : A ≅ B) :
    A ≃⋆ₐ[R] B :=
  StarAlgEquiv.ofStarAlgHom i.hom.hom i.inv.hom
    (congrArg StarAlgCat.Hom.hom i.hom_inv_id) (congrArg StarAlgCat.Hom.hom i.inv_hom_id)

/-- Evaluation of `i.toStarAlgEquiv` at `a` equals `i.hom a`. -/
@[simp] theorem CategoryTheory.Iso.toStarAlgEquiv_apply {A B : StarAlgCat.{v} R} (i : A ≅ B)
    (a : A) : i.toStarAlgEquiv a = i.hom a := rfl

/-- Evaluation of `i.toStarAlgEquiv.symm` at `b` equals `i.inv b`. -/
@[simp] theorem CategoryTheory.Iso.toStarAlgEquiv_symm_apply {A B : StarAlgCat.{v} R}
    (i : A ≅ B) (b : B) : i.toStarAlgEquiv.symm b = i.inv b := rfl

/-- Converting a `StarAlgEquiv` to a categorical isomorphism and back recovers it. -/
@[simp] theorem toStarAlgEquiv_toStarAlgCatIso {A B : Type v} [Ring A] [Algebra R A] [StarRing A]
    [StarModule R A] [Ring B] [Algebra R B] [StarRing B] [StarModule R B] (e : A ≃⋆ₐ[R] B) :
    e.toStarAlgCatIso.toStarAlgEquiv = e := StarAlgEquiv.ext fun _ ↦ rfl

/-- Converting a categorical isomorphism in `StarAlgCat R` to a `StarAlgEquiv` and back recovers
it. -/
@[simp] theorem toStarAlgCatIso_toStarAlgEquiv {A B : StarAlgCat.{v} R} (i : A ≅ B) :
    StarAlgEquiv.toStarAlgCatIso i.toStarAlgEquiv = i :=
  CategoryTheory.Iso.ext <| StarAlgCat.hom_ext <| StarAlgHom.ext fun _ ↦ rfl
end StarAlgIso

namespace StarAlgCat
section Forget
variable {R : Type u} [CommRing R] [StarRing R]
/-- Forgetful functor `StarAlgCat R ⥤ AlgCat R` discarding the `⋆`-involution. -/
instance instHasForgetToAlgCat : HasForget₂ (StarAlgCat.{v} R) (AlgCat.{v} R) where
  forget₂ := { obj A := AlgCat.of R A, map f := AlgCat.ofHom f.hom.toAlgHom }

/-- Object action of `forget₂ (StarAlgCat R) (AlgCat R)`. -/
@[simp] theorem forget₂_algCat_obj (A : StarAlgCat.{v} R) :
    (forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R)).obj A = AlgCat.of R A := rfl

/-- Morphism action of `forget₂ (StarAlgCat R) (AlgCat R)`. -/
@[simp] theorem forget₂_algCat_map {A B : StarAlgCat.{v} R} (f : A ⟶ B) :
    (forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R)).map f = AlgCat.ofHom f.hom.toAlgHom := rfl

/-- Forgetful functor `StarAlgCat R ⥤ TauCeti.StarModuleCat R` forgetting multiplication. -/
instance instHasForgetToStarModuleCat :
    HasForget₂ (StarAlgCat.{v} R) (TauCeti.StarModuleCat.{v} R) where
  forget₂ :=
    { obj A := TauCeti.StarModuleCat.of R A
      map f := TauCeti.StarModuleCat.ofHom f.hom.toAlgHom.toLinearMap (map_star f.hom) }

/-- Object action of `forget₂ (StarAlgCat R) (TauCeti.StarModuleCat R)`. -/
@[simp] theorem forget₂_starModuleCat_obj (A : StarAlgCat.{v} R) :
    (forget₂ (StarAlgCat.{v} R) (TauCeti.StarModuleCat.{v} R)).obj A =
      TauCeti.StarModuleCat.of R A := rfl

/-- Underlying linear map of `(forget₂ (StarAlgCat R) (TauCeti.StarModuleCat R)).map f`. -/
@[simp] theorem forget₂_starModuleCat_map {A B : StarAlgCat.{v} R} (f : A ⟶ B) :
    ((forget₂ (StarAlgCat.{v} R) (TauCeti.StarModuleCat.{v} R)).map f).hom =
      f.hom.toAlgHom.toLinearMap := rfl

/-- Forgetful functor `StarAlgCat R ⥤ RingCat` retaining the underlying unital ring. -/
instance instHasForgetToRingCat : HasForget₂ (StarAlgCat.{v} R) RingCat.{v} where
  forget₂ := { obj A := RingCat.of A, map f := RingCat.ofHom f.hom.toAlgHom.toRingHom }

/-- Object action of `forget₂ (StarAlgCat R) RingCat`. -/
@[simp] theorem forget₂_ringCat_obj (A : StarAlgCat.{v} R) :
    (forget₂ (StarAlgCat.{v} R) RingCat.{v}).obj A = RingCat.of A := rfl

/-- Morphism action of `forget₂ (StarAlgCat R) RingCat`. -/
@[simp] theorem forget₂_ringCat_map {A B : StarAlgCat.{v} R} (f : A ⟶ B) :
    (forget₂ (StarAlgCat.{v} R) RingCat.{v}).map f = RingCat.ofHom f.hom.toAlgHom.toRingHom := rfl

/-- `forget (StarAlgCat R)` reflects isomorphisms over any commutative `⋆`-ring `R`. -/
instance instReflectsIsomorphismsForget :
    (forget (StarAlgCat.{v} R)).ReflectsIsomorphisms where
  reflects {A B} f _ :=
    ({ f.hom, (asIso ((forget (StarAlgCat.{v} R)).map f)).toEquiv with
      map_smul' := map_smul f.hom } : A ≃⋆ₐ[R] B).toStarAlgCatIso.isIso_hom

/-- `forget₂ (StarAlgCat R) (AlgCat R)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForgetToAlgCat :
    (forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R)).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_comp _ (forget (AlgCat.{v} R))

/-- `forget₂ (StarAlgCat R) (TauCeti.StarModuleCat R)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForgetToStarModuleCat :
    (forget₂ (StarAlgCat.{v} R) (TauCeti.StarModuleCat.{v} R)).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_comp _ (forget (TauCeti.StarModuleCat.{v} R))

/-- `forget₂ (StarAlgCat R) RingCat` reflects isomorphisms. -/
instance instReflectsIsomorphismsForgetToRingCat :
    (forget₂ (StarAlgCat.{v} R) RingCat.{v}).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_comp _ (forget RingCat.{v})

/-- Over a commutative `⋆`-ring `R`, `f` in `StarAlgCat R` is an isomorphism iff bijective. -/
theorem isIso_iff_bijective {A B : StarAlgCat.{v} R} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f :=
  ConcreteCategory.isIso_iff_bijective f

/-- Over a commutative `⋆`-ring `R`, `f` in `StarAlgCat R` is monic iff `f.hom` is injective. -/
theorem mono_iff_injective {A B : StarAlgCat.{v} R} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf ↦ ⟨fun _ _ heq ↦
    hom_ext <| StarAlgHom.ext fun x ↦ hf <| DFunLike.congr_fun (congrArg Hom.hom heq) x⟩⟩
  let E : StarSubalgebra R (A × A) :=
    { carrier := {p : A × A | f.hom p.1 = f.hom p.2}
      mul_mem' {p q} hp hq := by simpa [map_mul] using congrArg₂ (· * ·) hp hq
      one_mem' := rfl
      add_mem' {p q} hp hq := by simpa [map_add] using congrArg₂ (· + ·) hp hq
      zero_mem' := rfl
      algebraMap_mem' _ := rfl
      star_mem' {p} hp := by simpa [map_star] using congrArg star hp }
  let p₁ : of R E ⟶ A := ofHom ((StarAlgHom.fst R A A).comp E.subtype)
  let p₂ : of R E ⟶ A := ofHom ((StarAlgHom.snd R A A).comp E.subtype)
  have hp : p₁ = p₂ := (cancel_mono f).mp (hom_ext <| StarAlgHom.ext fun z ↦ z.property)
  exact DFunLike.congr_fun (congrArg Hom.hom hp) ⟨(x, y), hxy⟩
end Forget

noncomputable section Limits
variable {R : Type u} [CommRing R] {J : Type v} [Category.{t} J]
private theorem reflectsLimit_forget_algCat (G : J ⥤ AlgCat.{w} R) :
    ReflectsLimit G (forget (AlgCat.{w} R)) where
  reflects {_} hc := ⟨by
    have : Small.{w} (Functor.sections (G ⋙ forget (AlgCat.{w} R))) :=
      (Types.hasLimit_iff_small_sections _).mp ⟨_, hc⟩
    have : HasLimit G := HasLimit.mk
      ⟨AlgCat.HasLimits.limitCone G, AlgCat.HasLimits.limitConeIsLimit G⟩
    have : PreservesLimit G (forget (AlgCat.{w} R)) :=
      preservesLimit_of_preserves_limit_cone (AlgCat.HasLimits.limitConeIsLimit G)
        (Types.Small.limitConeIsLimit.{v, w} (G ⋙ forget (AlgCat.{w} R)))
    have := reflectsLimit_of_reflectsIsomorphisms G (forget (AlgCat.{w} R))
    exact isLimitOfReflects (forget (AlgCat.{w} R)) hc⟩
variable [StarRing R] (F : J ⥤ StarAlgCat.{w} R)
/-- Compatible sections of `F : J ⥤ StarAlgCat R` as a `StarSubalgebra` of `∀ j, F.obj j`. -/
@[expose] def sectionsStarSubalgebra : StarSubalgebra R (∀ j, F.obj j) :=
  { AlgCat.sectionsSubalgebra (F ⋙ forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)) with
    star_mem' {s} hs := fun {j j'} u ↦ by
      change (F.map u).hom (star (s j)) = star (s j')
      rw [map_star]
      exact congrArg star (hs u) }

/-- Underlying `Subalgebra` of `sectionsStarSubalgebra F` is `AlgCat.sectionsSubalgebra`. -/
theorem sectionsStarSubalgebra_def : (sectionsStarSubalgebra F).toSubalgebra =
    AlgCat.sectionsSubalgebra (F ⋙ forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)) := rfl

/-- Membership criterion for `sectionsStarSubalgebra F`: compatibility along all diagram arrows. -/
@[grind =] theorem mem_sectionsStarSubalgebra_iff (s : ∀ j, F.obj j) :
    s ∈ sectionsStarSubalgebra F ↔ ∀ {j j' : J} (u : j ⟶ j'), (F.map u).hom (s j) = s j' := Iff.rfl
section SmallSections
variable [Small.{w} (Functor.sections (F ⋙ forget (StarAlgCat.{w} R)))]
/-- `w`-smallness of `sectionsStarSubalgebra F` from `(F ⋙ forget _).sections`. -/
instance instSmallSectionsStarSubalgebra : Small.{w} (sectionsStarSubalgebra F) :=
  ‹Small.{w} (Functor.sections (F ⋙ forget (StarAlgCat.{w} R)))›

/-- Explicit limit cone for `F : J ⥤ StarAlgCat R` on `Shrink (sectionsStarSubalgebra F)`. -/
@[expose] def limitCone : Cone F where
  pt := of R (Shrink.{w} (sectionsStarSubalgebra F))
  π :=
    { app j := ofHom
        { toAlgHom := ((Pi.evalAlgHom R (fun k ↦ F.obj k) j).comp
            (sectionsStarSubalgebra F).toSubalgebra.val).comp
            (Shrink.algEquiv R (sectionsStarSubalgebra F)).toAlgHom
          map_star' x := by
            change ((equivShrink (sectionsStarSubalgebra F)).symm (star x)).val j =
              star (((equivShrink (sectionsStarSubalgebra F)).symm x).val j)
            rw [Shrink.equivShrink_symm_star]
            rfl }
      naturality _ _ u := hom_ext <| StarAlgHom.ext fun x ↦
        (((equivShrink (sectionsStarSubalgebra F)).symm x).property u).symm }

/-- Cone-point formula for `StarAlgCat.limitCone F`. -/
theorem limitCone_def : (limitCone F).pt = of R (Shrink.{w} (sectionsStarSubalgebra F)) := rfl

/-- Evaluation of the `j`-th projection of `limitCone F` at `x`. -/
@[simp] theorem limitCone_π_apply (j : J) (x : Shrink.{w} (sectionsStarSubalgebra F)) :
    dsimp% (limitCone F).π.app j x = ((equivShrink (sectionsStarSubalgebra F)).symm x).val j := rfl

private def liftToSections (s : Cone F) : s.pt →ₐ[R] sectionsStarSubalgebra F where
  toFun a := ⟨fun j ↦ s.π.app j a, fun {_ _} u ↦ DFunLike.congr_fun (congrArg Hom.hom (s.w u)) a⟩
  map_one' := Subtype.ext <| funext fun j ↦ map_one (s.π.app j).hom
  map_mul' x y := Subtype.ext <| funext fun j ↦ map_mul (s.π.app j).hom x y
  map_zero' := Subtype.ext <| funext fun j ↦ map_zero (s.π.app j).hom
  map_add' x y := Subtype.ext <| funext fun j ↦ map_add (s.π.app j).hom x y
  commutes' r := Subtype.ext <| funext fun j ↦ (s.π.app j).hom.commutes r

/-- Witness that `limitCone F` is a limit cone in `StarAlgCat R`. -/
def limitConeIsLimit : IsLimit (limitCone F) where
  lift s := ofHom
    { toAlgHom := (Shrink.algEquiv R (sectionsStarSubalgebra F)).symm.toAlgHom.comp
        (liftToSections F s)
      map_star' a := by
        apply (equivShrink (sectionsStarSubalgebra F)).symm.injective
        rw [Shrink.equivShrink_symm_star]
        exact ((Equiv.symm_apply_apply _ _).trans <|
          Subtype.ext <| funext fun j ↦ map_star (s.π.app j).hom a).trans
          (congrArg star (Equiv.symm_apply_apply _ _)).symm }
  fac s j := hom_ext <| StarAlgHom.ext fun a ↦
    congrArg (fun (u : sectionsStarSubalgebra F) ↦ u.val j)
      (Equiv.symm_apply_apply (equivShrink (sectionsStarSubalgebra F)) (liftToSections F s a))
  uniq s m hm := hom_ext <| StarAlgHom.ext fun a ↦
    (equivShrink (sectionsStarSubalgebra F)).symm.injective <|
      (Subtype.ext <| funext fun j ↦ DFunLike.congr_fun (congrArg Hom.hom (hm j)) a).trans
        (Equiv.symm_apply_apply (equivShrink (sectionsStarSubalgebra F))
          (liftToSections F s a)).symm

/-- Existence of the limit of `F : J ⥤ StarAlgCat R` when `(F ⋙ forget _).sections` is small. -/
instance instHasLimit : HasLimit F := HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩

/-- `forget (StarAlgCat R)` preserves the limit of `F` when `(F ⋙ forget _).sections` is small. -/
instance instPreservesLimitForget : PreservesLimit F (forget (StarAlgCat.{w} R)) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) <|
    Nonempty.some <| (Types.isLimit_iff_bijective_sectionOfCone _).mpr
      ⟨fun _ _ hxy ↦ (equivShrink (sectionsStarSubalgebra F)).symm.injective <|
          Subtype.ext <| funext fun j ↦ congrFun (congrArg Subtype.val hxy) j,
        fun s ↦ ⟨equivShrink
            (sectionsStarSubalgebra F) ⟨s.val, s.property⟩, Subtype.ext <| funext fun j ↦
          congrArg (fun (u : sectionsStarSubalgebra F) ↦ u.val j)
            (Equiv.symm_apply_apply (equivShrink (sectionsStarSubalgebra F)) ⟨s.val, s.property⟩)⟩⟩

/-- `forget₂ (StarAlgCat R) (AlgCat R)` preserves the limit of `F`. -/
instance instPreservesLimitForgetToAlgCat :
    PreservesLimit F (forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)) := by
  have : ReflectsLimit (F ⋙ forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R))
      (forget (AlgCat.{w} R)) := reflectsLimit_forget_algCat _
  have : PreservesLimit F
      (forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R) ⋙ forget (AlgCat.{w} R)) := by
    rw [HasForget₂.forget_comp]
    infer_instance
  exact preservesLimit_of_reflects_of_preserves
    (forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)) (forget (AlgCat.{w} R))

/-- `forget₂ (StarAlgCat R) (TauCeti.StarModuleCat R)` preserves the limit of `F`. -/
instance instPreservesLimitForgetToStarModuleCat :
    PreservesLimit F (forget₂ (StarAlgCat.{w} R) (TauCeti.StarModuleCat.{w} R)) := by
  have : PreservesLimit F
      (forget₂ (StarAlgCat.{w} R) (TauCeti.StarModuleCat.{w} R) ⋙
        forget (TauCeti.StarModuleCat.{w} R)) := by
    rw [HasForget₂.forget_comp]
    infer_instance
  exact preservesLimit_of_reflects_of_preserves
    (forget₂ (StarAlgCat.{w} R) (TauCeti.StarModuleCat.{w} R))
    (forget (TauCeti.StarModuleCat.{w} R))
end SmallSections
/-- `StarAlgCat.{w} R` has limits of every `w`-small shape `J` over a commutative `⋆`-ring `R`. -/
instance instHasLimitsOfShape [Small.{w} J] : HasLimitsOfShape J (StarAlgCat.{w} R) where

/-- `StarAlgCat.{w} R` has limits of size `{t, v}` whenever `UnivLE.{v, w}`. -/
instance instHasLimitsOfSize [UnivLE.{v, w}] : HasLimitsOfSize.{t, v} (StarAlgCat.{w} R) :=
  ⟨fun _ ↦ inferInstance⟩

/-- `StarAlgCat.{w} R` has all small limits over any commutative `⋆`-ring `R`. -/
instance instHasLimits : HasLimits (StarAlgCat.{w} R) := instHasLimitsOfSize.{w, w, w, u}

/-- `forget (StarAlgCat.{w} R)` preserves limits of size `{t, v}` when `UnivLE.{v, w}`. -/
instance instPreservesLimitsOfSizeForget [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget (StarAlgCat.{w} R)) where
  preservesLimitsOfShape := { preservesLimit := inferInstance }

/-- `forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)` preserves limits of size `{t, v}`. -/
instance instPreservesLimitsOfSizeForgetToAlgCat [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)) where
  preservesLimitsOfShape := { preservesLimit := inferInstance }

/-- `forget₂ (StarAlgCat.{w} R) (TauCeti.StarModuleCat.{w} R)` preserves limits of size `{t, v}`. -/
instance instPreservesLimitsOfSizeForgetToStarModuleCat [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget₂ (StarAlgCat.{w} R) (TauCeti.StarModuleCat.{w} R)) where
  preservesLimitsOfShape := { preservesLimit := inferInstance }

/-- `forget (StarAlgCat.{w} R)` reflects limits of arbitrary diagrams `F`. -/
instance instReflectsLimitForget : ReflectsLimit F (forget (StarAlgCat.{w} R)) where
  reflects {_} hc := ⟨by
    have : Small.{w} (Functor.sections (F ⋙ forget (StarAlgCat.{w} R))) :=
      (Types.hasLimit_iff_small_sections (F ⋙ forget (StarAlgCat.{w} R))).mp ⟨_, hc⟩
    have := reflectsLimit_of_reflectsIsomorphisms F (forget (StarAlgCat.{w} R))
    exact isLimitOfReflects (forget (StarAlgCat.{w} R)) hc⟩

/-- `forget (StarAlgCat.{w} R)` reflects limits of every shape `J`. -/
instance instReflectsLimitsOfShapeForget :
    ReflectsLimitsOfShape J (forget (StarAlgCat.{w} R)) where

/-- `forget (StarAlgCat.{w} R)` reflects limits of every size `{t, v}`. -/
instance instReflectsLimitsOfSizeForget :
    ReflectsLimitsOfSize.{t, v} (forget (StarAlgCat.{w} R)) where

/-- `forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)` reflects limits of size `{t, v}`. -/
instance instReflectsLimitsOfSizeForgetToAlgCat [UnivLE.{v, w}] :
    ReflectsLimitsOfSize.{t, v} (forget₂ (StarAlgCat.{w} R) (AlgCat.{w} R)) :=
  reflectsLimits_of_reflectsIsomorphisms

/-- `forget₂ (StarAlgCat.{w} R) (TauCeti.StarModuleCat.{w} R)` reflects limits of size `{t, v}`. -/
instance instReflectsLimitsOfSizeForgetToStarModuleCat [UnivLE.{v, w}] :
    ReflectsLimitsOfSize.{t, v} (forget₂ (StarAlgCat.{w} R) (TauCeti.StarModuleCat.{w} R)) :=
  reflectsLimits_of_reflectsIsomorphisms
end Limits
end StarAlgCat
