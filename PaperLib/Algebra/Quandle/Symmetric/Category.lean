module

public import PaperLib.Algebra.Quandle.Symmetric.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Concrete Categories, Algebraic Equalizers, and Fiber Products of Symmetric Racks and Quandles

Defines algebraic equalizers (`Quandle.SymRack.Equalizer`) and algebraic fiber products
(`Quandle.SymRack.FiberProd`) of symmetric racks and symmetric quandles together with the bundled
concrete categories `Quandle.SymRackCat` and `Quandle.SymQuandleCat`, categorical isomorphism
bridges with `Quandle.SymRackEquiv`, the fully faithful forgetful functor
`forget₂ Quandle.SymQuandleCat Quandle.SymRackCat`, reflection of isomorphisms, and
characterizations of categorical isomorphisms and monomorphisms.

## Main declarations

- `Quandle.SymRack.Equalizer`, `Quandle.SymRack.Equalizer.ι`, `Quandle.SymRack.Equalizer.condition`,
  `Quandle.SymRack.Equalizer.lift`, `Quandle.SymRack.Equalizer.lift_ι`,
  `Quandle.SymRack.Equalizer.hom_ext`, `Quandle.SymRack.Equalizer.ι_injective`: algebraic
  equalizers of symmetric racks and symmetric quandles.
- `Quandle.SymRack.FiberProd`, `Quandle.SymRack.FiberProd.fst`, `Quandle.SymRack.FiberProd.snd`,
  `Quandle.SymRack.FiberProd.condition`, `Quandle.SymRack.FiberProd.hom`,
  `Quandle.SymRack.FiberProd.lift`, `Quandle.SymRack.FiberProd.lift_fst`,
  `Quandle.SymRack.FiberProd.lift_snd`, `Quandle.SymRack.FiberProd.hom_ext`: algebraic fiber
  products of symmetric racks and symmetric quandles.
- `Quandle.SymRackCat`, `Quandle.SymQuandleCat`, `Quandle.SymRackEquiv.toSymRackCatIso`,
  `CategoryTheory.Iso.toSymRackEquiv`, `Quandle.SymRackEquiv.toSymQuandleCatIso`,
  `CategoryTheory.Iso.toSymQuandleEquiv`, `Quandle.SymRackCat.isIso_iff_bijective`,
  `Quandle.SymRackCat.mono_iff_injective`, `Quandle.SymQuandleCat.instHasForget₂SymRackCat`,
  `Quandle.SymQuandleCat.fullyFaithfulForget₂`, `Quandle.SymQuandleCat.isIso_iff_bijective`,
  `Quandle.SymQuandleCat.mono_iff_injective`: concrete categories, categorical isomorphism
  bridges, forgetful functor, and isomorphism/monomorphism characterizations.

## References

* Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh, *Generalized (co)homology of symmetric
  quandles over homogeneous Beck modules*, arXiv:2401.14143 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

universe v

open CategoryTheory
open scoped Quandles

/-! ### Algebraic Equalizers and Fiber Products in Symmetric Racks and Quandles -/

namespace Quandle

namespace SymRack

/-- Algebraic equalizer `{x : R₁ // f x = g x}` of two symmetric rack homomorphisms
`f g : SymRackHom R₁ R₂`. -/
@[ext]
structure Equalizer {R₁ R₂ : Type*} [SymmetricRack R₁] [SymmetricRack R₂]
    (f g : SymRackHom R₁ R₂) where
  /-- Underlying element in `R₁`. -/
  val : R₁
  /-- Equalizer equation `f val = g val`. -/
  prop : f val = g val

namespace Equalizer
section Basic
variable {R₁ R₂ : Type*} [SymmetricRack R₁] [SymmetricRack R₂] {f g : SymRackHom R₁ R₂}
/-- Extracting `.val` after `Equalizer.mk` recovers `x`. -/
@[simp] theorem val_mk (x : R₁) (hx : f x = g x) : (mk x hx : Equalizer f g).val = x := rfl

/-- Rewrapping `x.val` with `x.prop` recovers `x`. -/
@[simp] theorem mk_val (x : Equalizer f g) : mk x.val x.prop = x := rfl

variable (f g) in
/-- Canonical equivalence between `SymRack.Equalizer f g` and `{x : R₁ // f x = g x}`. -/
def equiv : Equalizer f g ≃ {x : R₁ // f x = g x} :=
  ⟨fun x ↦ ⟨x.val, x.prop⟩, fun x ↦ ⟨x.val, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `SymRack.Equalizer.equiv f g`. -/
@[simp, grind =] theorem equiv_apply (x : Equalizer f g) : equiv f g x = ⟨x.val, x.prop⟩ := rfl

/-- Evaluation of `(SymRack.Equalizer.equiv f g).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : {x : R₁ // f x = g x}) :
    (equiv f g).symm x = ⟨x.val, x.property⟩ := rfl

variable (f g) in
/-- Symmetric rack structure on `SymRack.Equalizer f g` inherited from `R₁`. -/
instance instSymmetricRack : SymmetricRack (Equalizer f g) where
  act x y := ⟨x.val ◃ y.val, by rw [f.map_act, g.map_act, x.prop, y.prop]⟩
  self_distrib := Equalizer.ext Shelf.self_distrib
  invAct x y := ⟨x.val ◃⁻¹ y.val, by rw [f.map_invAct, g.map_invAct, x.prop, y.prop]⟩
  left_inv x y := Equalizer.ext (Rack.left_inv x.val y.val)
  right_inv x y := Equalizer.ext (Rack.right_inv x.val y.val)
  symm x := ⟨SymmetricRack.symm x.val, by rw [f.map_symm, g.map_symm, x.prop]⟩
  symm_symm' x := Equalizer.ext (SymmetricRack.symm_symm x.val)
  symm_act' x y := Equalizer.ext (SymmetricRack.symm_act x.val y.val)
  symm_act_eq_invAct' x y := Equalizer.ext (SymmetricRack.symm_act_eq_invAct x.val y.val)

/-- Underlying element of `x ◃ y` in `SymRack.Equalizer f g`. -/
@[simp, grind =] theorem val_act (x y : Equalizer f g) : (x ◃ y).val = x.val ◃ y.val := rfl

/-- Underlying element of `x ◃⁻¹ y` in `SymRack.Equalizer f g`. -/
@[simp, grind =] theorem val_invAct (x y : Equalizer f g) :
    (x ◃⁻¹ y).val = x.val ◃⁻¹ y.val := rfl

/-- Underlying element of `SymmetricRack.symm x` in `SymRack.Equalizer f g`. -/
@[simp, grind =] theorem val_symm (x : Equalizer f g) :
    (SymmetricRack.symm x).val = SymmetricRack.symm x.val := rfl

variable (f g) in
/-- Canonical inclusion `SymRack.Equalizer f g → R₁` as a symmetric rack homomorphism. -/
def ι : SymRackHom (Equalizer f g) R₁ :=
  { toFun := Equalizer.val, map_act' := rfl, map_symm' _ := rfl }

/-- Definitional unfolding of `SymRack.Equalizer.ι`. -/
theorem ι_def : ⇑(ι f g) = Equalizer.val := rfl

/-- Evaluation of `SymRack.Equalizer.ι f g`. -/
@[simp, grind =] theorem ι_apply (x : Equalizer f g) : ι f g x = x.val := rfl

variable (f g) in
/-- `SymRack.Equalizer.ι f g` is injective. -/
theorem ι_injective : Function.Injective (ι f g) := fun _ _ h ↦ Equalizer.ext h

variable (f g) in
/-- Equalizer equation `f.comp (ι f g) = g.comp (ι f g)`. -/
theorem condition : f.comp (ι f g) = g.comp (ι f g) := SymRackHom.ext fun x ↦ x.prop

/-- Universal factorization of `k : SymRackHom T R₁` with `f.comp k = g.comp k` into
`SymRack.Equalizer f g`. -/
def lift {T : Type*} [SymmetricRack T] (k : SymRackHom T R₁) (hk : f.comp k = g.comp k) :
    SymRackHom T (Equalizer f g) where
  toFun t := ⟨k t, DFunLike.congr_fun hk t⟩
  map_act' := Equalizer.ext (k.map_act _ _)
  map_symm' x := Equalizer.ext (k.map_symm x)

/-- Evaluation of `SymRack.Equalizer.lift k hk` at `t : T`. -/
@[simp, grind =] theorem lift_apply {T : Type*} [SymmetricRack T] (k : SymRackHom T R₁)
    (hk : f.comp k = g.comp k) (t : T) : lift k hk t = ⟨k t, DFunLike.congr_fun hk t⟩ := rfl

/-- Composition of `SymRack.Equalizer.ι f g` with `SymRack.Equalizer.lift k hk` recovers `k`. -/
@[simp] theorem lift_ι {T : Type*} [SymmetricRack T] (k : SymRackHom T R₁)
    (hk : f.comp k = g.comp k) : (ι f g).comp (lift k hk) = k := SymRackHom.ext fun _ ↦ rfl

/-- Uniqueness of morphisms into `SymRack.Equalizer f g` via postcomposition with `ι f g`. -/
theorem hom_ext {T : Type*} [SymmetricRack T] {h₁ h₂ : SymRackHom T (Equalizer f g)}
    (h : (ι f g).comp h₁ = (ι f g).comp h₂) : h₁ = h₂ :=
  SymRackHom.ext fun t ↦ Equalizer.ext (DFunLike.congr_fun h t)
end Basic
/-- Symmetric quandle structure on `SymRack.Equalizer f g` when `R₁` is a symmetric quandle. -/
instance instSymmetricQuandle {R₁ R₂ : Type*} [SymmetricQuandle R₁] [SymmetricRack R₂]
    (f g : SymRackHom R₁ R₂) : SymmetricQuandle (Equalizer f g) where
  toSymmetricRack := instSymmetricRack f g
  fix := Equalizer.ext _root_.Quandle.fix
end Equalizer

/-- Algebraic fiber product `{p : R₁ × R₂ // f p.1 = g p.2}` of symmetric rack homomorphisms
`f : SymRackHom R₁ R₃` and `g : SymRackHom R₂ R₃`. -/
@[ext]
structure FiberProd {R₁ R₂ R₃ : Type*} [SymmetricRack R₁] [SymmetricRack R₂] [SymmetricRack R₃]
    (f : SymRackHom R₁ R₃) (g : SymRackHom R₂ R₃) where
  /-- Underlying pair in `R₁ × R₂`. -/
  val : R₁ × R₂
  /-- Compatibility equation `f val.1 = g val.2` in `R₃`. -/
  prop : f val.1 = g val.2

namespace FiberProd
section Basic
variable {R₁ R₂ R₃ : Type*} [SymmetricRack R₁] [SymmetricRack R₂] [SymmetricRack R₃]
  {f : SymRackHom R₁ R₃} {g : SymRackHom R₂ R₃}
/-- Extracting `.val` after `FiberProd.mk` recovers `p`. -/
@[simp] theorem val_mk (p : R₁ × R₂) (hp : f p.1 = g p.2) :
    (mk p hp : FiberProd f g).val = p := rfl

/-- Rewrapping `p.val` with `p.prop` recovers `p`. -/
@[simp] theorem mk_val (p : FiberProd f g) : mk p.val p.prop = p := rfl

variable (f g) in
/-- Canonical equivalence between `SymRack.FiberProd f g` and `{p : R₁ × R₂ // f p.1 = g p.2}`. -/
def equiv : FiberProd f g ≃ {p : R₁ × R₂ // f p.1 = g p.2} :=
  ⟨fun p ↦ ⟨p.val, p.prop⟩, fun p ↦ ⟨p.val, p.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `SymRack.FiberProd.equiv f g`. -/
@[simp, grind =] theorem equiv_apply (p : FiberProd f g) : equiv f g p = ⟨p.val, p.prop⟩ := rfl

/-- Evaluation of `(SymRack.FiberProd.equiv f g).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (p : {p : R₁ × R₂ // f p.1 = g p.2}) :
    (equiv f g).symm p = ⟨p.val, p.property⟩ := rfl

variable (f g) in
/-- Symmetric rack structure on `SymRack.FiberProd f g` inherited from `R₁ × R₂`. -/
instance instSymmetricRack : SymmetricRack (FiberProd f g) where
  act p q := ⟨p.val ◃ q.val, by
    simp only [Shelf.fst_act, Shelf.snd_act, f.map_act, g.map_act, p.prop, q.prop]⟩
  self_distrib := FiberProd.ext Shelf.self_distrib
  invAct p q := ⟨p.val ◃⁻¹ q.val, by
    simp only [Rack.fst_invAct, Rack.snd_invAct, f.map_invAct, g.map_invAct, p.prop, q.prop]⟩
  left_inv p q := FiberProd.ext (Rack.left_inv p.val q.val)
  right_inv p q := FiberProd.ext (Rack.right_inv p.val q.val)
  symm p := ⟨SymmetricRack.symm p.val, by
    simp only [SymmetricRack.fst_symm, SymmetricRack.snd_symm, f.map_symm, g.map_symm, p.prop]⟩
  symm_symm' p := FiberProd.ext (SymmetricRack.symm_symm p.val)
  symm_act' p q := FiberProd.ext (SymmetricRack.symm_act p.val q.val)
  symm_act_eq_invAct' p q := FiberProd.ext (SymmetricRack.symm_act_eq_invAct p.val q.val)

/-- Underlying pair of `p ◃ q` in `SymRack.FiberProd f g`. -/
@[simp, grind =] theorem val_act (p q : FiberProd f g) : (p ◃ q).val = p.val ◃ q.val := rfl

/-- Underlying pair of `p ◃⁻¹ q` in `SymRack.FiberProd f g`. -/
@[simp, grind =] theorem val_invAct (p q : FiberProd f g) :
    (p ◃⁻¹ q).val = p.val ◃⁻¹ q.val := rfl

/-- Underlying pair of `SymmetricRack.symm p` in `SymRack.FiberProd f g`. -/
@[simp, grind =] theorem val_symm (p : FiberProd f g) :
    (SymmetricRack.symm p).val = SymmetricRack.symm p.val := rfl

variable (f g) in
/-- First projection `SymRack.FiberProd f g → R₁` as a symmetric rack homomorphism. -/
def fst : SymRackHom (FiberProd f g) R₁ :=
  { toFun p := p.val.1, map_act' := rfl, map_symm' _ := rfl }

/-- Definitional unfolding of `SymRack.FiberProd.fst`. -/
theorem fst_def : ⇑(fst f g) = fun p ↦ p.val.1 := rfl

/-- Evaluation of `SymRack.FiberProd.fst f g`. -/
@[simp, grind =] theorem fst_apply (p : FiberProd f g) : fst f g p = p.val.1 := rfl

variable (f g) in
/-- Second projection `SymRack.FiberProd f g → R₂` as a symmetric rack homomorphism. -/
def snd : SymRackHom (FiberProd f g) R₂ :=
  { toFun p := p.val.2, map_act' := rfl, map_symm' _ := rfl }

/-- Definitional unfolding of `SymRack.FiberProd.snd`. -/
theorem snd_def : ⇑(snd f g) = fun p ↦ p.val.2 := rfl

/-- Evaluation of `SymRack.FiberProd.snd f g`. -/
@[simp, grind =] theorem snd_apply (p : FiberProd f g) : snd f g p = p.val.2 := rfl

variable (f g) in
/-- Pullback commutation law `f.comp (fst f g) = g.comp (snd f g)`. -/
theorem condition : f.comp (fst f g) = g.comp (snd f g) := SymRackHom.ext fun p ↦ p.prop

variable (f g) in
/-- Canonical structural morphism `SymRack.FiberProd f g → R₃` over the base `R₃`. -/
def hom : SymRackHom (FiberProd f g) R₃ := f.comp (fst f g)

/-- Definitional unfolding of `SymRack.FiberProd.hom`. -/
theorem hom_def : hom f g = f.comp (fst f g) := rfl

/-- Evaluation of `SymRack.FiberProd.hom f g`. -/
@[simp, grind =] theorem hom_apply (p : FiberProd f g) : hom f g p = f p.val.1 := rfl

/-- Alternative factorization `hom f g = g.comp (snd f g)`. -/
theorem hom_eq_snd : hom f g = g.comp (snd f g) := condition f g

/-- Universal factorization of a compatible pair `(h₁, h₂)` into `SymRack.FiberProd f g`. -/
def lift {T : Type*} [SymmetricRack T] (h₁ : SymRackHom T R₁) (h₂ : SymRackHom T R₂)
    (w : f.comp h₁ = g.comp h₂) : SymRackHom T (FiberProd f g) where
  toFun t := ⟨(h₁ t, h₂ t), DFunLike.congr_fun w t⟩
  map_act' := FiberProd.ext (Prod.ext (h₁.map_act _ _) (h₂.map_act _ _))
  map_symm' t := FiberProd.ext (Prod.ext (h₁.map_symm t) (h₂.map_symm t))

/-- Evaluation of `SymRack.FiberProd.lift h₁ h₂ w` at `t : T`. -/
@[simp, grind =] theorem lift_apply {T : Type*} [SymmetricRack T] (h₁ : SymRackHom T R₁)
    (h₂ : SymRackHom T R₂) (w : f.comp h₁ = g.comp h₂) (t : T) :
    lift h₁ h₂ w t = ⟨(h₁ t, h₂ t), DFunLike.congr_fun w t⟩ := rfl

/-- First projection of `SymRack.FiberProd.lift h₁ h₂ w` recovers `h₁`. -/
@[simp] theorem lift_fst {T : Type*} [SymmetricRack T] (h₁ : SymRackHom T R₁)
    (h₂ : SymRackHom T R₂) (w : f.comp h₁ = g.comp h₂) :
    (fst f g).comp (lift h₁ h₂ w) = h₁ := SymRackHom.ext fun _ ↦ rfl

/-- Second projection of `SymRack.FiberProd.lift h₁ h₂ w` recovers `h₂`. -/
@[simp] theorem lift_snd {T : Type*} [SymmetricRack T] (h₁ : SymRackHom T R₁)
    (h₂ : SymRackHom T R₂) (w : f.comp h₁ = g.comp h₂) :
    (snd f g).comp (lift h₁ h₂ w) = h₂ := SymRackHom.ext fun _ ↦ rfl

/-- Uniqueness of morphisms into `SymRack.FiberProd f g` via `fst` and `snd`. -/
theorem hom_ext {T : Type*} [SymmetricRack T] {k₁ k₂ : SymRackHom T (FiberProd f g)}
    (hfst : (fst f g).comp k₁ = (fst f g).comp k₂)
    (hsnd : (snd f g).comp k₁ = (snd f g).comp k₂) : k₁ = k₂ :=
  SymRackHom.ext fun t ↦ FiberProd.ext (Prod.ext
    (DFunLike.congr_fun hfst t) (DFunLike.congr_fun hsnd t))
end Basic
/-- Symmetric quandle structure on `SymRack.FiberProd f g` when `R₁` and `R₂` are symmetric
quandles. -/
instance instSymmetricQuandle {R₁ R₂ R₃ : Type*} [SymmetricQuandle R₁] [SymmetricQuandle R₂]
    [SymmetricRack R₃] (f : SymRackHom R₁ R₃) (g : SymRackHom R₂ R₃) :
    SymmetricQuandle (FiberProd f g) where
  toSymmetricRack := instSymmetricRack f g
  fix := FiberProd.ext _root_.Quandle.fix
end FiberProd

end SymRack

/-! ### Categories `Quandle.SymRackCat` and `Quandle.SymQuandleCat` and Forgetful Functors -/

/-- Bundled category of symmetric racks and symmetric rack homomorphisms. -/
structure SymRackCat : Type (v + 1) where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- Symmetric rack structure on `carrier`. -/
  [instSymmetricRack : SymmetricRack carrier]

attribute [instance] SymRackCat.instSymmetricRack

namespace SymRackCat
section Basic
/-- Coercion from an object of `Quandle.SymRackCat` to its underlying type. -/
instance instCoeSort : CoeSort SymRackCat.{v} (Type v) := ⟨SymRackCat.carrier⟩
attribute [coe] SymRackCat.carrier
/-- Bundle a type `R` equipped with `[SymmetricRack R]` as an object of `Quandle.SymRackCat`. -/
abbrev of (R : Type v) [SymmetricRack R] : SymRackCat.{v} := ⟨R⟩

/-- Carrier-projection identity `(of R : Type v) = R`. -/
theorem of_def (R : Type v) [SymmetricRack R] : (of R : Type v) = R := rfl

/-- Bundled symmetric rack morphisms in `Quandle.SymRackCat`. -/
@[ext] structure Hom (A B : SymRackCat.{v}) where
  /-- Construct a morphism from a `SymRackHom`. -/
  mk ::
  /-- The underlying `SymRackHom`. -/
  hom' : SymRackHom A B

/-- Category structure on `Quandle.SymRackCat` via identity and composition of `SymRackHom`s. -/
instance instCategory : Category SymRackCat.{v} where
  Hom := Hom
  id A := ⟨SymRackHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `Quandle.SymRackCat` with `SymRackHom` morphisms. -/
instance instConcreteCategory : ConcreteCategory SymRackCat.{v} (fun A B ↦ SymRackHom A B) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `SymRackHom` from a morphism in `Quandle.SymRackCat`. -/
abbrev Hom.hom {A B : SymRackCat.{v}} (f : Hom A B) : SymRackHom A B :=
  ConcreteCategory.hom (C := SymRackCat.{v}) f

/-- Definitional unfolding of `Hom.hom` as the structure field `Hom.hom'`. -/
theorem Hom.hom_def {A B : SymRackCat.{v}} (f : Hom A B) : f.hom = f.hom' := rfl

/-- Package a `SymRackHom` as a morphism in `Quandle.SymRackCat`. -/
abbrev ofHom {A B : Type v} [SymmetricRack A] [SymmetricRack B] (f : SymRackHom A B) :
    of A ⟶ of B := ConcreteCategory.ofHom (C := SymRackCat.{v}) f

/-- Two morphisms in `Quandle.SymRackCat` are equal if their underlying `SymRackHom`s agree. -/
@[ext] theorem hom_ext {A B : SymRackCat.{v}} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- The underlying `SymRackHom` of the identity morphism in `Quandle.SymRackCat` is
`SymRackHom.id`. -/
@[simp, grind =] theorem hom_id (A : SymRackCat.{v}) :
    (𝟙 A : A ⟶ A).hom = SymRackHom.id A := rfl

/-- The underlying `SymRackHom` of a composite in `Quandle.SymRackCat` is the composite
`SymRackHom`. -/
@[simp, grind =] theorem hom_comp {A B C : SymRackCat.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extracting `hom` from `ofHom f` recovers `f`. -/
@[simp, grind =] theorem hom_ofHom {A B : Type v} [SymmetricRack A] [SymmetricRack B]
    (f : SymRackHom A B) : (ofHom f).hom = f := rfl

/-- Re-packaging `f.hom` via `ofHom` recovers `f`. -/
@[simp, grind =] theorem ofHom_hom {A B : SymRackCat.{v}} (f : A ⟶ B) : ofHom f.hom = f := rfl

/-- Packaging `SymRackHom.id A` via `ofHom` yields `𝟙 (of A)`. -/
@[simp, grind =] theorem ofHom_id (A : Type v) [SymmetricRack A] :
    ofHom (SymRackHom.id A) = 𝟙 (of A) := rfl

/-- Packaging a composition of `SymRackHom`s via `ofHom` yields categorical composition. -/
@[simp, grind =] theorem ofHom_comp {A B C : Type v} [SymmetricRack A] [SymmetricRack B]
    [SymmetricRack C] (f : SymRackHom A B) (g : SymRackHom B C) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Default object `of PUnit` in `Quandle.SymRackCat`. -/
instance instInhabited : Inhabited SymRackCat.{v} := ⟨of PUnit.{v + 1}⟩
end Basic
end SymRackCat

section SymRackIsoOfCarrier
variable {A B : Type v} [SymmetricRack A] [SymmetricRack B]
/-- Build an isomorphism in `Quandle.SymRackCat` from a `Quandle.SymRackEquiv`. -/
def SymRackEquiv.toSymRackCatIso (e : SymRackEquiv A B) :
    SymRackCat.of A ≅ SymRackCat.of B where
  hom := SymRackCat.ofHom e.toSymRackHom
  inv := SymRackCat.ofHom e.symm.toSymRackHom
  hom_inv_id := SymRackCat.hom_ext <| SymRackHom.ext e.symm_apply_apply
  inv_hom_id := SymRackCat.hom_ext <| SymRackHom.ext e.apply_symm_apply

/-- Forward morphism of `e.toSymRackCatIso` is `SymRackCat.ofHom e.toSymRackHom`. -/
@[simp] theorem SymRackEquiv.toSymRackCatIso_hom (e : SymRackEquiv A B) :
    e.toSymRackCatIso.hom = SymRackCat.ofHom e.toSymRackHom := rfl

/-- Inverse morphism of `e.toSymRackCatIso` is `SymRackCat.ofHom e.symm.toSymRackHom`. -/
@[simp] theorem SymRackEquiv.toSymRackCatIso_inv (e : SymRackEquiv A B) :
    e.toSymRackCatIso.inv = SymRackCat.ofHom e.symm.toSymRackHom := rfl
end SymRackIsoOfCarrier

end Quandle

namespace CategoryTheory.Iso
/-- Build a `Quandle.SymRackEquiv` from an isomorphism in `Quandle.SymRackCat`. -/
def toSymRackEquiv {A B : Quandle.SymRackCat.{v}} (i : A ≅ B) :
    Quandle.SymRackEquiv A B where
  toFun := i.hom.hom
  invFun := i.inv.hom
  left_inv := DFunLike.congr_fun (congrArg Quandle.SymRackCat.Hom.hom i.hom_inv_id)
  right_inv := DFunLike.congr_fun (congrArg Quandle.SymRackCat.Hom.hom i.inv_hom_id)
  map_act' := i.hom.hom.map_act _ _
  map_symm' := i.hom.hom.map_symm

/-- Evaluation of `i.toSymRackEquiv` at `a` equals `i.hom a`. -/
@[simp] theorem toSymRackEquiv_apply {A B : Quandle.SymRackCat.{v}} (i : A ≅ B)
    (a : A) : i.toSymRackEquiv a = i.hom a := rfl

/-- Evaluation of `i.toSymRackEquiv.symm` at `b` equals `i.inv b`. -/
@[simp] theorem toSymRackEquiv_symm_apply {A B : Quandle.SymRackCat.{v}} (i : A ≅ B)
    (b : B) : i.toSymRackEquiv.symm b = i.inv b := rfl
end CategoryTheory.Iso

namespace Quandle

/-- Converting a `SymRackEquiv` to a `SymRackCat` isomorphism and back recovers it. -/
@[simp] theorem toSymRackEquiv_toSymRackCatIso {A B : Type v} [SymmetricRack A] [SymmetricRack B]
    (e : SymRackEquiv A B) : e.toSymRackCatIso.toSymRackEquiv = e :=
  SymRackEquiv.ext fun _ ↦ rfl

/-- Converting a `SymRackCat` isomorphism to a `SymRackEquiv` and back recovers it. -/
@[simp] theorem toSymRackCatIso_toSymRackEquiv {A B : SymRackCat.{v}} (i : A ≅ B) :
    i.toSymRackEquiv.toSymRackCatIso = i :=
  CategoryTheory.Iso.ext <| SymRackCat.hom_ext <| SymRackHom.ext fun _ ↦ rfl

namespace SymRackCat
section Forget
/-- `forget SymRackCat` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget SymRackCat.{v}).ReflectsIsomorphisms where
  reflects f _ :=
    (SymRackEquiv.ofBijective f.hom
      ((CategoryTheory.isIso_iff_bijective ((forget SymRackCat.{v}).map f)).mp inferInstance)
      ).toSymRackCatIso.isIso_hom

/-- A morphism in `Quandle.SymRackCat` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {A B : SymRackCat.{v}} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f :=
  ConcreteCategory.isIso_iff_bijective f

/-- A morphism in `Quandle.SymRackCat` is a monomorphism iff `f.hom` is injective. -/
theorem mono_iff_injective {A B : SymRackCat.{v}} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf ↦ ConcreteCategory.mono_of_injective f hf⟩
  let p₁ : of (SymRack.FiberProd f.hom f.hom) ⟶ A := ofHom (SymRack.FiberProd.fst f.hom f.hom)
  let p₂ : of (SymRack.FiberProd f.hom f.hom) ⟶ A := ofHom (SymRack.FiberProd.snd f.hom f.hom)
  have hp : p₁ = p₂ := (cancel_mono f).mp (hom_ext (SymRack.FiberProd.condition f.hom f.hom))
  simpa [p₁, p₂] using DFunLike.congr_fun (congrArg Hom.hom hp) ⟨(x, y), hxy⟩
end Forget
end SymRackCat

/-- Bundled category of symmetric quandles and symmetric rack homomorphisms. -/
structure SymQuandleCat : Type (v + 1) where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- Symmetric quandle structure on `carrier`. -/
  [instSymmetricQuandle : SymmetricQuandle carrier]

attribute [instance] SymQuandleCat.instSymmetricQuandle

namespace SymQuandleCat
section Basic
/-- Coercion from an object of `Quandle.SymQuandleCat` to its underlying type. -/
instance instCoeSort : CoeSort SymQuandleCat.{v} (Type v) := ⟨SymQuandleCat.carrier⟩
attribute [coe] SymQuandleCat.carrier
/-- Bundle a type `Q` equipped with `[SymmetricQuandle Q]` as an object of
`Quandle.SymQuandleCat`. -/
abbrev of (Q : Type v) [SymmetricQuandle Q] : SymQuandleCat.{v} := ⟨Q⟩

/-- Carrier-projection identity `(of Q : Type v) = Q`. -/
theorem of_def (Q : Type v) [SymmetricQuandle Q] : (of Q : Type v) = Q := rfl

/-- Bundled symmetric rack morphisms in `Quandle.SymQuandleCat`. -/
@[ext] structure Hom (A B : SymQuandleCat.{v}) where
  /-- Construct a morphism from a `SymRackHom`. -/
  mk ::
  /-- The underlying `SymRackHom`. -/
  hom' : SymRackHom A B

/-- Category structure on `Quandle.SymQuandleCat` via identity and composition of `SymRackHom`s. -/
instance instCategory : Category SymQuandleCat.{v} where
  Hom := Hom
  id A := ⟨SymRackHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `Quandle.SymQuandleCat` with `SymRackHom` morphisms. -/
instance instConcreteCategory :
    ConcreteCategory SymQuandleCat.{v} (fun A B ↦ SymRackHom A B) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `SymRackHom` from a morphism in `Quandle.SymQuandleCat`. -/
abbrev Hom.hom {A B : SymQuandleCat.{v}} (f : Hom A B) : SymRackHom A B :=
  ConcreteCategory.hom (C := SymQuandleCat.{v}) f

/-- Definitional unfolding of `Hom.hom` as the structure field `Hom.hom'`. -/
theorem Hom.hom_def {A B : SymQuandleCat.{v}} (f : Hom A B) : f.hom = f.hom' := rfl

/-- Package a `SymRackHom` as a morphism in `Quandle.SymQuandleCat`. -/
abbrev ofHom {A B : Type v} [SymmetricQuandle A] [SymmetricQuandle B] (f : SymRackHom A B) :
    of A ⟶ of B := ConcreteCategory.ofHom (C := SymQuandleCat.{v}) f

/-- Two morphisms in `Quandle.SymQuandleCat` are equal if their underlying `SymRackHom`s agree. -/
@[ext] theorem hom_ext {A B : SymQuandleCat.{v}} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- The underlying `SymRackHom` of the identity morphism in `Quandle.SymQuandleCat` is
`SymRackHom.id`. -/
@[simp, grind =] theorem hom_id (A : SymQuandleCat.{v}) :
    (𝟙 A : A ⟶ A).hom = SymRackHom.id A := rfl

/-- The underlying `SymRackHom` of a composite in `Quandle.SymQuandleCat` is the composite
`SymRackHom`. -/
@[simp, grind =] theorem hom_comp {A B C : SymQuandleCat.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extracting `hom` from `ofHom f` recovers `f`. -/
@[simp, grind =] theorem hom_ofHom {A B : Type v} [SymmetricQuandle A] [SymmetricQuandle B]
    (f : SymRackHom A B) : (ofHom f).hom = f := rfl

/-- Re-packaging `f.hom` via `ofHom` recovers `f`. -/
@[simp, grind =] theorem ofHom_hom {A B : SymQuandleCat.{v}} (f : A ⟶ B) : ofHom f.hom = f := rfl

/-- Packaging `SymRackHom.id A` via `ofHom` yields `𝟙 (of A)`. -/
@[simp, grind =] theorem ofHom_id (A : Type v) [SymmetricQuandle A] :
    ofHom (SymRackHom.id A) = 𝟙 (of A) := rfl

/-- Packaging a composition of `SymRackHom`s via `ofHom` yields categorical composition. -/
@[simp, grind =] theorem ofHom_comp {A B C : Type v} [SymmetricQuandle A] [SymmetricQuandle B]
    [SymmetricQuandle C] (f : SymRackHom A B) (g : SymRackHom B C) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Default object `of PUnit` in `Quandle.SymQuandleCat`. -/
instance instInhabited : Inhabited SymQuandleCat.{v} := ⟨of PUnit.{v + 1}⟩
end Basic
end SymQuandleCat

section SymQuandleIsoOfCarrier
variable {A B : Type v} [SymmetricQuandle A] [SymmetricQuandle B]
/-- Build an isomorphism in `Quandle.SymQuandleCat` from a `Quandle.SymRackEquiv`. -/
def SymRackEquiv.toSymQuandleCatIso (e : SymRackEquiv A B) :
    SymQuandleCat.of A ≅ SymQuandleCat.of B where
  hom := SymQuandleCat.ofHom e.toSymRackHom
  inv := SymQuandleCat.ofHom e.symm.toSymRackHom
  hom_inv_id := SymQuandleCat.hom_ext <| SymRackHom.ext e.symm_apply_apply
  inv_hom_id := SymQuandleCat.hom_ext <| SymRackHom.ext e.apply_symm_apply

/-- Forward morphism of `e.toSymQuandleCatIso` is `SymQuandleCat.ofHom e.toSymRackHom`. -/
@[simp] theorem SymRackEquiv.toSymQuandleCatIso_hom (e : SymRackEquiv A B) :
    e.toSymQuandleCatIso.hom = SymQuandleCat.ofHom e.toSymRackHom := rfl

/-- Inverse morphism of `e.toSymQuandleCatIso` is `SymQuandleCat.ofHom e.symm.toSymRackHom`. -/
@[simp] theorem SymRackEquiv.toSymQuandleCatIso_inv (e : SymRackEquiv A B) :
    e.toSymQuandleCatIso.inv = SymQuandleCat.ofHom e.symm.toSymRackHom := rfl
end SymQuandleIsoOfCarrier

end Quandle

namespace CategoryTheory.Iso
/-- Build a `Quandle.SymRackEquiv` from an isomorphism in `Quandle.SymQuandleCat`. -/
def toSymQuandleEquiv {A B : Quandle.SymQuandleCat.{v}} (i : A ≅ B) :
    Quandle.SymRackEquiv A B where
  toFun := i.hom.hom
  invFun := i.inv.hom
  left_inv := DFunLike.congr_fun (congrArg Quandle.SymQuandleCat.Hom.hom i.hom_inv_id)
  right_inv := DFunLike.congr_fun (congrArg Quandle.SymQuandleCat.Hom.hom i.inv_hom_id)
  map_act' := i.hom.hom.map_act _ _
  map_symm' := i.hom.hom.map_symm

/-- Evaluation of `i.toSymQuandleEquiv` at `a` equals `i.hom a`. -/
@[simp] theorem toSymQuandleEquiv_apply {A B : Quandle.SymQuandleCat.{v}} (i : A ≅ B)
    (a : A) : i.toSymQuandleEquiv a = i.hom a := rfl

/-- Evaluation of `i.toSymQuandleEquiv.symm` at `b` equals `i.inv b`. -/
@[simp] theorem toSymQuandleEquiv_symm_apply {A B : Quandle.SymQuandleCat.{v}}
    (i : A ≅ B) (b : B) : i.toSymQuandleEquiv.symm b = i.inv b := rfl
end CategoryTheory.Iso

namespace Quandle

/-- Converting a `SymRackEquiv` to a `SymQuandleCat` isomorphism and back recovers it. -/
@[simp] theorem toSymQuandleEquiv_toSymQuandleCatIso {A B : Type v} [SymmetricQuandle A]
    [SymmetricQuandle B] (e : SymRackEquiv A B) :
    e.toSymQuandleCatIso.toSymQuandleEquiv = e :=
  SymRackEquiv.ext fun _ ↦ rfl

/-- Converting a `SymQuandleCat` isomorphism to a `SymRackEquiv` and back recovers it. -/
@[simp] theorem toSymQuandleCatIso_toSymQuandleEquiv {A B : SymQuandleCat.{v}} (i : A ≅ B) :
    i.toSymQuandleEquiv.toSymQuandleCatIso = i :=
  CategoryTheory.Iso.ext <| SymQuandleCat.hom_ext <| SymRackHom.ext fun _ ↦ rfl

namespace SymQuandleCat
section Forget
/-- Forgetful functor `SymQuandleCat ⥤ SymRackCat` discarding idempotence. -/
instance instHasForget₂SymRackCat : HasForget₂ SymQuandleCat.{v} SymRackCat.{v} where
  forget₂ := { obj Q := SymRackCat.of Q, map f := SymRackCat.ofHom f.hom }

/-- Object action of `forget₂ SymQuandleCat SymRackCat`. -/
@[simp] theorem forget₂_symRackCat_obj (Q : SymQuandleCat.{v}) :
    (forget₂ SymQuandleCat.{v} SymRackCat.{v}).obj Q = SymRackCat.of Q := rfl

/-- Morphism action of `forget₂ SymQuandleCat SymRackCat`. -/
@[simp] theorem forget₂_symRackCat_map {P Q : SymQuandleCat.{v}} (f : P ⟶ Q) :
    (forget₂ SymQuandleCat.{v} SymRackCat.{v}).map f = SymRackCat.ofHom f.hom := rfl

/-- `forget₂ SymQuandleCat SymRackCat` is fully faithful. -/
def fullyFaithfulForget₂ : (forget₂ SymQuandleCat.{v} SymRackCat.{v}).FullyFaithful where
  preimage f := ofHom f.hom

/-- `forget₂ SymQuandleCat SymRackCat` is full. -/
instance instFullForget₂ : (forget₂ SymQuandleCat.{v} SymRackCat.{v}).Full :=
  fullyFaithfulForget₂.full

/-- `forget SymQuandleCat` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget SymQuandleCat.{v}).ReflectsIsomorphisms where
  reflects f _ :=
    (SymRackEquiv.ofBijective f.hom
      ((CategoryTheory.isIso_iff_bijective ((forget SymQuandleCat.{v}).map f)).mp inferInstance)
      ).toSymQuandleCatIso.isIso_hom

/-- `forget₂ SymQuandleCat SymRackCat` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂ :
    (forget₂ SymQuandleCat.{v} SymRackCat.{v}).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_comp _ (forget SymRackCat.{v})

/-- A morphism in `Quandle.SymQuandleCat` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {A B : SymQuandleCat.{v}} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f :=
  ConcreteCategory.isIso_iff_bijective f

/-- A morphism in `Quandle.SymQuandleCat` is a monomorphism iff `f.hom` is injective. -/
theorem mono_iff_injective {A B : SymQuandleCat.{v}} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf ↦ ConcreteCategory.mono_of_injective f hf⟩
  let p₁ : of (SymRack.FiberProd f.hom f.hom) ⟶ A := ofHom (SymRack.FiberProd.fst f.hom f.hom)
  let p₂ : of (SymRack.FiberProd f.hom f.hom) ⟶ A := ofHom (SymRack.FiberProd.snd f.hom f.hom)
  have hp : p₁ = p₂ := (cancel_mono f).mp (hom_ext (SymRack.FiberProd.condition f.hom f.hom))
  simpa [p₁, p₂] using DFunLike.congr_fun (congrArg Hom.hom hp) ⟨(x, y), hxy⟩
end Forget
end SymQuandleCat

end Quandle

end
