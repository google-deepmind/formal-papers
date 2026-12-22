module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Left Leibniz Algebras, Morphisms, and Universal Lie-zation

This module introduces Loday's left Leibniz rings and left Leibniz algebras over arbitrary
commutative rings, their bridges with Lie rings and Lie algebras, bundled homomorphisms and
equivalences, the two-sided Leibniz kernel ideal, and the universal Lie algebra quotient
(Lie-zation).

## Main declarations

- `LeftLeibnizRing`, `LeftLeibnizAlgebra`: left Leibniz rings and `R`-bilinear left Leibniz
  algebras, with bridges `LeftLeibnizRing.toLieRingOfLieSelf`, `LieRing.toLeftLeibnizRing`, and
  `LieAlgebra.toLeftLeibnizAlgebra`.
- `LeibnizHom`, `LeibnizEquiv`: bundled `R`-linear homomorphisms and equivalences of left Leibniz
  algebras, with `LeibnizHom.toLieHom` and `LieHom.toLeibnizHom`.
- `LeftLeibnizAlgebra.bracketBil`, `LeftLeibnizAlgebra.leibnizKernel`,
  `LeftLeibnizAlgebra.Liezation`, `LeftLeibnizAlgebra.mkLiezation`,
  `LeftLeibnizAlgebra.liftLiezation`, `LeftLeibnizAlgebra.liezationHomEquiv`: bilinear bracket,
  two-sided Leibniz kernel ideal, and universal Lie-zation quotient.

## References

* Qinxiu Sun, Shan Chen, *Representations and cohomologies of differential 3-Lie algebras with
  any weight*, arXiv:2204.03171 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w₁

/-! ### Left Leibniz rings, algebras, and Lie bridges -/

/-- A left Leibniz ring is an additive commutative group equipped with a bi-additive bracket
satisfying the left Leibniz derivation identity `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`. -/
class LeftLeibnizRing (L : Type*) extends AddCommGroup L, Bracket L L where
  /-- A left Leibniz ring bracket is additive in its first argument. -/
  protected add_lie : ∀ x y z : L, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  /-- A left Leibniz ring bracket is additive in its second argument. -/
  protected lie_add : ∀ x y z : L, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  /-- Left multiplication by any element is a derivation of the bracket. -/
  protected leibniz_lie : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆

/-- A left Leibniz algebra over a commutative ring `R` is a left Leibniz ring carrying an
`R`-module structure for which the bracket is `R`-bilinear. -/
@[ext]
class LeftLeibnizAlgebra (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    extends Module R L where
  /-- Compatibility of the left Leibniz bracket with scalar multiplication on the left. -/
  protected smul_lie : ∀ (r : R) (x y : L), ⁅r • x, y⁆ = r • ⁅x, y⁆
  /-- Compatibility of the left Leibniz bracket with scalar multiplication on the right. -/
  protected lie_smul : ∀ (r : R) (x y : L), ⁅x, r • y⁆ = r • ⁅x, y⁆

attribute [simp] LeftLeibnizRing.add_lie LeftLeibnizRing.lie_add
attribute [simp] LeftLeibnizAlgebra.smul_lie LeftLeibnizAlgebra.lie_smul

namespace LeftLeibnizRing

variable {L : Type*} [LeftLeibnizRing L]

/-- Every left Leibniz ring forms a Lie bracket tower over itself, enabling `leibniz_lie`. -/
instance (priority := 100) instIsLieTower : IsLieTower L L L where
  leibniz_lie := LeftLeibnizRing.leibniz_lie

/-- The left Leibniz bracket with `0` on the left vanishes. -/
@[simp] theorem zero_lie (x : L) : ⁅(0 : L), x⁆ = 0 :=
  add_left_cancel (by rw [← LeftLeibnizRing.add_lie, zero_add, add_zero])

/-- The left Leibniz bracket with `0` on the right vanishes. -/
@[simp] theorem lie_zero (x : L) : ⁅x, (0 : L)⁆ = 0 :=
  add_left_cancel (by rw [← LeftLeibnizRing.lie_add, zero_add, add_zero])

/-- Negation pulls out of the left argument of a left Leibniz bracket. -/
@[simp] theorem neg_lie (x y : L) : ⁅-x, y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← LeftLeibnizRing.add_lie, neg_add_cancel, zero_lie]

/-- Negation pulls out of the right argument of a left Leibniz bracket. -/
@[simp] theorem lie_neg (x y : L) : ⁅x, -y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← LeftLeibnizRing.lie_add, neg_add_cancel, lie_zero]

/-- Subtraction distributes over the left argument of a left Leibniz bracket. -/
@[simp] theorem sub_lie (x y z : L) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  rw [sub_eq_add_neg, LeftLeibnizRing.add_lie, neg_lie, ← sub_eq_add_neg]

/-- Subtraction distributes over the right argument of a left Leibniz bracket. -/
@[simp] theorem lie_sub (x y z : L) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  rw [sub_eq_add_neg, LeftLeibnizRing.lie_add, lie_neg, ← sub_eq_add_neg]

/-- Natural-number scalar multiplication pulls out of the left argument of a bracket. -/
@[simp] theorem nsmul_lie (n : ℕ) (x y : L) : ⁅n • x, y⁆ = n • ⁅x, y⁆ :=
  AddMonoidHom.map_nsmul
    ⟨⟨fun a ↦ ⁅a, y⁆, zero_lie y⟩, fun a b ↦ LeftLeibnizRing.add_lie a b y⟩ n x

/-- Natural-number scalar multiplication pulls out of the right argument of a bracket. -/
@[simp] theorem lie_nsmul (n : ℕ) (x y : L) : ⁅x, n • y⁆ = n • ⁅x, y⁆ :=
  AddMonoidHom.map_nsmul
    ⟨⟨fun b ↦ ⁅x, b⁆, lie_zero x⟩, fun a b ↦ LeftLeibnizRing.lie_add x a b⟩ n y

/-- Integer scalar multiplication pulls out of the left argument of a bracket. -/
theorem zsmul_lie (a : ℤ) (x y : L) : ⁅a • x, y⁆ = a • ⁅x, y⁆ :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ ⁅b, y⁆, zero_lie y⟩, fun b c ↦ LeftLeibnizRing.add_lie b c y⟩ a x

/-- Integer scalar multiplication pulls out of the right argument of a bracket. -/
theorem lie_zsmul (a : ℤ) (x y : L) : ⁅x, a • y⁆ = a • ⁅x, y⁆ :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ ⁅x, b⁆, lie_zero x⟩, fun b c ↦ LeftLeibnizRing.lie_add x b c⟩ a y

/-- Every left Leibniz ring is canonically a left Leibniz algebra over `ℤ`. -/
instance instLeftLeibnizAlgebraInt : LeftLeibnizAlgebra ℤ L where
  smul_lie := zsmul_lie
  lie_smul := lie_zsmul

/-- Diagonal brackets annihilate every element from the left in a left Leibniz ring. -/
@[simp] theorem lie_self_lie (x z : L) : ⁅⁅x, x⁆, z⁆ = 0 :=
  add_right_cancel (b := ⁅x, ⁅x, z⁆⁆) (by rw [zero_add, ← leibniz_lie x x z])

/-- A left Leibniz ring in which all diagonal brackets vanish is a Lie ring. -/
@[instance_reducible]
def toLieRingOfLieSelf (h : ∀ x : L, ⁅x, x⁆ = 0) : LieRing L where
  add_lie := LeftLeibnizRing.add_lie
  lie_add := LeftLeibnizRing.lie_add
  lie_self := h
  leibniz_lie := LeftLeibnizRing.leibniz_lie

end LeftLeibnizRing

namespace LieRing

/-- Every Lie ring is a left Leibniz ring with definitionally identical additive group and bracket
operations. -/
instance (priority := 100) toLeftLeibnizRing {L : Type*} [LieRing L] :
    LeftLeibnizRing L where
  toAddCommGroup := LieRing.toAddCommGroup
  toBracket := LieRing.toBracket
  add_lie := LieRing.add_lie
  lie_add := LieRing.lie_add
  leibniz_lie := LieRing.leibniz_lie

end LieRing

namespace LieAlgebra

/-- Every Lie algebra over `R` is a left Leibniz algebra over `R` with definitionally identical
`R`-module structure. -/
instance (priority := 100) toLeftLeibnizAlgebra {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] : LeftLeibnizAlgebra R L where
  toModule := LieAlgebra.toModule
  smul_lie := _root_.smul_lie
  lie_smul := LieAlgebra.lie_smul

end LieAlgebra

/-! ### Bundled homomorphisms and equivalences of left Leibniz algebras -/

/-- An `R`-linear homomorphism of left Leibniz algebras preserving the bracket operation. -/
structure LeibnizHom (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂] extends L₁ →ₗ[R] L₂ where
  /-- Compatibility of the underlying map with left Leibniz brackets. -/
  map_lie' : ∀ x y : L₁, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆

namespace LeibnizHom

section Basic

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
variable [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]

attribute [coe] LeibnizHom.toLinearMap

/-- Coercion from a left Leibniz algebra homomorphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (LeibnizHom R L₁ L₂) (L₁ →ₗ[R] L₂) := ⟨LeibnizHom.toLinearMap⟩

/-- `FunLike` instance on `LeibnizHom`. -/
instance instFunLike : FunLike (LeibnizHom R L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LeibnizHom`. -/
instance instLinearMapClass : LinearMapClass (LeibnizHom R L₁ L₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- The underlying function `f.toFun` of a `LeibnizHom` agrees with its coercion `⇑f`. -/
@[simp] theorem toFun_eq_coe (f : LeibnizHom R L₁ L₂) : f.toFun = ⇑f := rfl

/-- Coercing `f : LeibnizHom R L₁ L₂` via its underlying `R`-linear map gives the same function. -/
@[simp, norm_cast] theorem coe_toLinearMap (f : LeibnizHom R L₁ L₂) :
    ⇑(f : L₁ →ₗ[R] L₂) = f := rfl

/-- Applying a constructed `LeibnizHom` evaluates its underlying linear map. -/
@[simp] theorem mk_apply (f : L₁ →ₗ[R] L₂) (h) (x : L₁) :
    (⟨f, h⟩ : LeibnizHom R L₁ L₂) x = f x := rfl

/-- The underlying `R`-linear map of a constructed `LeibnizHom` is the given linear map. -/
@[simp] theorem toLinearMap_mk (f : L₁ →ₗ[R] L₂) (h) :
    ((⟨f, h⟩ : LeibnizHom R L₁ L₂) : L₁ →ₗ[R] L₂) = f := rfl

/-- A left Leibniz algebra homomorphism preserves brackets. -/
@[simp] theorem map_lie (f : LeibnizHom R L₁ L₂) (x y : L₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie' x y

/-- Two left Leibniz algebra homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : LeibnizHom R L₁ L₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The identity left Leibniz algebra homomorphism on `L₁`. -/
def id : LeibnizHom R L₁ L₁ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩

/-- The identity `LeibnizHom` coerces to the identity function. -/
@[simp, norm_cast] theorem coe_id : ⇑(id : LeibnizHom R L₁ L₁) = _root_.id := rfl

/-- Applying the identity `LeibnizHom` leaves every element unchanged. -/
theorem id_apply (x : L₁) : (id : LeibnizHom R L₁ L₁) x = x := rfl

/-- The underlying `R`-linear map of `LeibnizHom.id` is `LinearMap.id`. -/
@[simp] theorem toLinearMap_id :
    ((id : LeibnizHom R L₁ L₁) : L₁ →ₗ[R] L₁) = LinearMap.id := rfl

/-- The zero homomorphism between left Leibniz algebras. -/
instance instZero : Zero (LeibnizHom R L₁ L₂) :=
  ⟨{ toLinearMap := 0, map_lie' := fun _ _ ↦ by simp }⟩

/-- Applying the zero `LeibnizHom` yields `0`. -/
@[simp] theorem zero_apply (x : L₁) : (0 : LeibnizHom R L₁ L₂) x = 0 := rfl

/-- `LeibnizHom R L₁ L₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (LeibnizHom R L₁ L₂) := ⟨0⟩

/-- Composition of left Leibniz algebra homomorphisms. -/
def comp (f : LeibnizHom R L₂ L₃) (g : LeibnizHom R L₁ L₂) : LeibnizHom R L₁ L₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_lie' _ _ := by simp

/-- The composition of two `LeibnizHom`s coerces to the composition of their underlying maps. -/
@[simp, norm_cast] theorem coe_comp (f : LeibnizHom R L₂ L₃) (g : LeibnizHom R L₁ L₂) :
    ⇑(f.comp g) = f ∘ g := rfl

/-- Applying `f.comp g` to `x` equals `f (g x)`. -/
theorem comp_apply (f : LeibnizHom R L₂ L₃) (g : LeibnizHom R L₁ L₂) (x : L₁) :
    f.comp g x = f (g x) := rfl

/-- The underlying `R`-linear map of `f.comp g` is the linear-map composition of `f` and `g`. -/
@[simp] theorem toLinearMap_comp (f : LeibnizHom R L₂ L₃) (g : LeibnizHom R L₁ L₂) :
    (f.comp g : L₁ →ₗ[R] L₃) = (f : L₂ →ₗ[R] L₃).comp (g : L₁ →ₗ[R] L₂) := rfl

/-- Right-composing a `LeibnizHom` with `LeibnizHom.id` leaves it unchanged. -/
@[simp] theorem comp_id (f : LeibnizHom R L₁ L₂) : f.comp id = f := rfl

/-- Left-composing a `LeibnizHom` with `LeibnizHom.id` leaves it unchanged. -/
@[simp] theorem id_comp (f : LeibnizHom R L₁ L₂) : id.comp f = f := rfl

/-- Associativity of composition of left Leibniz algebra homomorphisms. -/
theorem comp_assoc {L₄ : Type*} [LeftLeibnizRing L₄] [LeftLeibnizAlgebra R L₄]
    (f : LeibnizHom R L₃ L₄) (g : LeibnizHom R L₂ L₃) (h : LeibnizHom R L₁ L₂) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

end Basic

section LieBridge

variable {R L₁ L₂ : Type*} [CommRing R]
variable [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]

/-- Reinterprets a Leibniz algebra homomorphism between Lie algebras as a `LieHom`. -/
def toLieHom (f : LeibnizHom R L₁ L₂) : L₁ →ₗ⁅R⁆ L₂ where
  toLinearMap := f.toLinearMap
  map_lie' := fun {x y} ↦ f.map_lie x y

/-- Applying `f.toLieHom` agrees pointwise with `f`. -/
@[simp] theorem toLieHom_apply (f : LeibnizHom R L₁ L₂) (x : L₁) : f.toLieHom x = f x := rfl

end LieBridge

end LeibnizHom

namespace LieHom

/-- Reinterprets a Lie algebra homomorphism `f : L₁ →ₗ⁅R⁆ L₂` as a `LeibnizHom`. -/
def toLeibnizHom {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) : LeibnizHom R L₁ L₂ where
  toLinearMap := f.toLinearMap
  map_lie' x y := f.map_lie x y

/-- Applying `f.toLeibnizHom` agrees pointwise with `f`. -/
@[simp] theorem toLeibnizHom_apply {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (x : L₁) : f.toLeibnizHom x = f x := rfl

end LieHom

/-- An `R`-linear equivalence of left Leibniz algebras preserving the bracket operation. -/
structure LeibnizEquiv (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂] extends L₁ ≃ₗ[R] L₂ where
  /-- Compatibility of the underlying equivalence with left Leibniz brackets. -/
  map_lie' : ∀ x y : L₁, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆

namespace LeibnizEquiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
variable [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]

/-- Reinterprets a `LeibnizEquiv` as a `LeibnizHom`. -/
def toLeibnizHom (e : LeibnizEquiv R L₁ L₂) : LeibnizHom R L₁ L₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_lie' := e.map_lie'

attribute [coe] LeibnizEquiv.toLinearEquiv

/-- Coercion from a left Leibniz algebra equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (LeibnizEquiv R L₁ L₂) (L₁ ≃ₗ[R] L₂) :=
  ⟨LeibnizEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `LeibnizEquiv`. -/
instance instEquivLike : EquivLike (LeibnizEquiv R L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `LeibnizEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (LeibnizEquiv R L₁ L₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- The underlying function `e.toFun` of a `LeibnizEquiv` agrees with its coercion `⇑e`. -/
@[simp] theorem toFun_eq_coe (e : LeibnizEquiv R L₁ L₂) : e.toFun = ⇑e := rfl

/-- Coercing `e : LeibnizEquiv R L₁ L₂` via its underlying `LinearEquiv` gives the same map. -/
@[simp, norm_cast] theorem coe_toLinearEquiv (e : LeibnizEquiv R L₁ L₂) :
    ⇑(e : L₁ ≃ₗ[R] L₂) = e := rfl

/-- Coercing `e.toLeibnizHom` to a function agrees with `⇑e`. -/
@[simp] theorem coe_toLeibnizHom (e : LeibnizEquiv R L₁ L₂) : ⇑e.toLeibnizHom = e := rfl

/-- Applying `e.toLeibnizHom` to `x` equals `e x`. -/
theorem toLeibnizHom_apply (e : LeibnizEquiv R L₁ L₂) (x : L₁) :
    e.toLeibnizHom x = e x := rfl

/-- Applying a constructed `LeibnizEquiv` evaluates its underlying linear equivalence. -/
@[simp] theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (h) (x : L₁) :
    (⟨e, h⟩ : LeibnizEquiv R L₁ L₂) x = e x := rfl

/-- A left Leibniz algebra equivalence preserves brackets. -/
@[simp] theorem map_lie (e : LeibnizEquiv R L₁ L₂) (x y : L₁) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.map_lie' x y

/-- Two left Leibniz algebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : LeibnizEquiv R L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity left Leibniz algebra equivalence on `L₁`. -/
def refl : LeibnizEquiv R L₁ L₁ := ⟨LinearEquiv.refl R L₁, fun _ _ ↦ rfl⟩

/-- Applying the identity equivalence `LeibnizEquiv.refl` leaves every element unchanged. -/
@[simp] theorem refl_apply (x : L₁) : (refl : LeibnizEquiv R L₁ L₁) x = x := rfl

/-- `LeibnizEquiv R L₁ L₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (LeibnizEquiv R L₁ L₁) := ⟨refl⟩

/-- Inverse of a left Leibniz algebra equivalence. -/
@[symm]
def symm (e : LeibnizEquiv R L₁ L₂) : LeibnizEquiv R L₂ L₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_lie' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm ⁅x, y⁆) = ⁅x, y⁆ := e.toLinearEquiv.apply_symm_apply ⁅x, y⁆
    change e (e.toLinearEquiv.symm ⁅x, y⁆) = e ⁅e.toLinearEquiv.symm x, e.toLinearEquiv.symm y⁆
    rw [hxy, map_lie, hx, hy]

/-- Left-inverse cancellation `e.symm (e x) = x` for a `LeibnizEquiv`. -/
@[simp] theorem symm_apply_apply (e : LeibnizEquiv R L₁ L₂) (x : L₁) :
    LeibnizEquiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm x) = x` for a `LeibnizEquiv`. -/
@[simp] theorem apply_symm_apply (e : LeibnizEquiv R L₁ L₂) (x : L₂) :
    e (LeibnizEquiv.symm e x) = x := e.toLinearEquiv.apply_symm_apply x

/-- The underlying `LinearEquiv` of `e.symm` is the inverse of the underlying `LinearEquiv`. -/
@[simp] theorem toLinearEquiv_symm (e : LeibnizEquiv R L₁ L₂) :
    (LeibnizEquiv.symm e : L₂ ≃ₗ[R] L₁) = (e : L₁ ≃ₗ[R] L₂).symm := rfl

/-- Taking the inverse of a `LeibnizEquiv` twice recovers the original equivalence. -/
@[simp] theorem symm_symm (e : LeibnizEquiv R L₁ L₂) :
    LeibnizEquiv.symm (LeibnizEquiv.symm e) = e := rfl

/-- The inverse of `LeibnizEquiv.refl` is `LeibnizEquiv.refl`. -/
@[simp] theorem symm_refl :
    LeibnizEquiv.symm (refl : LeibnizEquiv R L₁ L₁) = (refl : LeibnizEquiv R L₁ L₁) := rfl

/-- Composition of left Leibniz algebra equivalences. -/
@[trans]
def trans (e₁ : LeibnizEquiv R L₁ L₂) (e₂ : LeibnizEquiv R L₂ L₃) : LeibnizEquiv R L₁ L₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_lie' _ _ := by simp

/-- Applying `e₁.trans e₂` to `x` equals `e₂ (e₁ x)`. -/
@[simp] theorem trans_apply (e₁ : LeibnizEquiv R L₁ L₂) (e₂ : LeibnizEquiv R L₂ L₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Composing `LeibnizEquiv.refl` on the left with `e` yields `e`. -/
@[simp] theorem refl_trans (e : LeibnizEquiv R L₁ L₂) : refl.trans e = e := rfl

/-- Composing `e` on the right with `LeibnizEquiv.refl` yields `e`. -/
@[simp] theorem trans_refl (e : LeibnizEquiv R L₁ L₂) : e.trans refl = e := rfl

/-- Composing a `LeibnizEquiv` with its inverse yields `LeibnizEquiv.refl`. -/
@[simp] theorem self_trans_symm (e : LeibnizEquiv R L₁ L₂) :
    e.trans (LeibnizEquiv.symm e) = refl := ext e.symm_apply_apply

/-- Composing the inverse of a `LeibnizEquiv` with itself yields `LeibnizEquiv.refl`. -/
@[simp] theorem symm_trans_self (e : LeibnizEquiv R L₁ L₂) :
    (LeibnizEquiv.symm e).trans e = refl := ext e.apply_symm_apply

end LeibnizEquiv

/-! ### Leibniz kernel and universal Lie-zation -/

namespace LeftLeibnizAlgebra

section KernelAndLiezation

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The bracket of a left Leibniz algebra bundled as an `R`-bilinear map `L →ₗ[R] L →ₗ[R] L`. -/
def bracketBil : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) LeftLeibnizRing.add_lie LeftLeibnizAlgebra.smul_lie
    LeftLeibnizRing.lie_add LeftLeibnizAlgebra.lie_smul

/-- Evaluating `bracketBil R L` on `x` and `y` yields the bracket `⁅x, y⁆`. -/
@[simp] theorem bracketBil_apply (x y : L) : bracketBil R L x y = ⁅x, y⁆ := rfl

/-- The Leibniz kernel `Leib(L)` of a left Leibniz `R`-algebra `L`, defined as the `R`-submodule
spanned by all diagonal brackets `⁅x, x⁆`. -/
def leibnizKernel : Submodule R L := Submodule.span R (Set.range fun x : L ↦ ⁅x, x⁆)

/-- Definitional span expression for `leibnizKernel R L`. -/
theorem leibnizKernel_def :
    leibnizKernel R L = Submodule.span R (Set.range fun x : L ↦ ⁅x, x⁆) := rfl

variable {R L}

/-- Every diagonal bracket `⁅x, x⁆` belongs to `leibnizKernel R L`. -/
theorem lie_self_mem_leibnizKernel (x : L) : ⁅x, x⁆ ∈ leibnizKernel R L :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Every symmetrized bracket `⁅x, y⁆ + ⁅y, x⁆` belongs to `leibnizKernel R L`. -/
theorem lie_add_swap_mem_leibnizKernel (x y : L) : ⁅x, y⁆ + ⁅y, x⁆ ∈ leibnizKernel R L := by
  have hxy : ⁅x + y, x + y⁆ - ⁅x, x⁆ - ⁅y, y⁆ = ⁅x, y⁆ + ⁅y, x⁆ := by
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add]; abel
  rw [← hxy]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (lie_self_mem_leibnizKernel (x + y)) (lie_self_mem_leibnizKernel x))
    (lie_self_mem_leibnizKernel y)

/-- The Leibniz kernel annihilates `L` from the left: `⁅u, z⁆ = 0` for all `u ∈ leibnizKernel R L`
and `z ∈ L`. -/
theorem lie_eq_zero_of_mem_leibnizKernel {u : L} (hu : u ∈ leibnizKernel R L) (z : L) :
    ⁅u, z⁆ = 0 := by
  induction hu using Submodule.span_induction with
  | mem _ ha => rcases ha with ⟨x, rfl⟩; exact LeftLeibnizRing.lie_self_lie x z
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

/-- The Leibniz kernel is stable under left multiplication by `L`, hence is a two-sided ideal of
`L`. -/
theorem lie_mem_leibnizKernel_right (z : L) {u : L} (hu : u ∈ leibnizKernel R L) :
    ⁅z, u⁆ ∈ leibnizKernel R L := by
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    rcases ha with ⟨x, rfl⟩; rw [leibniz_lie z x x]; exact lie_add_swap_mem_leibnizKernel ⁅z, x⁆ x
  | zero => simp
  | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha

/-- The Leibniz kernel is trivial if and only if all diagonal brackets vanish. -/
theorem leibnizKernel_eq_bot_iff : leibnizKernel R L = ⊥ ↔ ∀ x : L, ⁅x, x⁆ = 0 := by
  rw [leibnizKernel_def, Submodule.span_eq_bot, Set.forall_mem_range]

variable (R) in
/-- The Leibniz kernel of any Lie algebra vanishes. -/
@[simp] theorem leibnizKernel_eq_bot_of_lieAlgebra (H : Type*) [LieRing H] [LieAlgebra R H] :
    leibnizKernel R H = ⊥ :=
  leibnizKernel_eq_bot_iff.mpr lie_self

variable (R L)

/-- The universal Lie-zation quotient `L ⧸ leibnizKernel R L` of a left Leibniz `R`-algebra `L`. -/
abbrev Liezation : Type v := L ⧸ leibnizKernel R L

/-- Induced `R`-bilinear bracket on `Liezation R L`. -/
def liezationBracketBil : Liezation R L →ₗ[R] Liezation R L →ₗ[R] Liezation R L :=
  Submodule.liftQ (leibnizKernel R L)
    { toFun := fun x ↦
        Submodule.liftQ (leibnizKernel R L)
          ((Submodule.mkQ (leibnizKernel R L)).comp (bracketBil R L x))
          (fun _ hu ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero, bracketBil_apply]
            exact lie_mem_leibnizKernel_right x hu)
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
    (fun _ hu ↦ by
      rw [LinearMap.mem_ker]
      exact Submodule.linearMap_qext _ <| LinearMap.ext fun z ↦ by
        simp [lie_eq_zero_of_mem_leibnizKernel hu z])

/-- Bracket operation on `Liezation R L`. -/
instance instBracketLiezation : Bracket (Liezation R L) (Liezation R L) where
  bracket x y := liezationBracketBil R L x y

/-- `Submodule.Quotient.mk` sends brackets in `L` to brackets in `Liezation R L`. -/
@[simp] theorem mk_liezation_bracket (x y : L) :
    (Submodule.Quotient.mk ⁅x, y⁆ : Liezation R L) =
      ⁅(Submodule.Quotient.mk x : Liezation R L), Submodule.Quotient.mk y⁆ := rfl

/-- `LieRing` instance on the universal Lie-zation `Liezation R L`. -/
instance instLieRingLiezation : LieRing (Liezation R L) where
  add_lie x y z := LinearMap.map_add₂ (liezationBracketBil R L) x y z
  lie_add x y z := map_add (liezationBracketBil R L x) y z
  lie_self x := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    rw [← mk_liezation_bracket, Submodule.Quotient.mk_eq_zero]
    exact lie_self_mem_leibnizKernel a
  leibniz_lie x y z := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction z using Submodule.Quotient.induction_on with | _ c =>
    simp only [← mk_liezation_bracket, ← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (leibniz_lie a b c)

/-- `LieAlgebra R` instance on the universal Lie-zation `Liezation R L`. -/
instance instLieAlgebraLiezation : LieAlgebra R (Liezation R L) where
  lie_smul r x y := map_smul (liezationBracketBil R L x) r y

/-- The canonical quotient homomorphism `L → Liezation R L` of left Leibniz `R`-algebras. -/
def mkLiezation : LeibnizHom R L (Liezation R L) where
  toLinearMap := Submodule.mkQ (leibnizKernel R L)
  map_lie' _ _ := rfl

/-- The underlying `R`-linear map of `mkLiezation R L` is `Submodule.mkQ (leibnizKernel R L)`. -/
theorem mkLiezation_def :
    (mkLiezation R L : L →ₗ[R] Liezation R L) = Submodule.mkQ (leibnizKernel R L) := rfl

/-- Applying `mkLiezation R L` sends `x : L` to its quotient coset in `Liezation R L`. -/
theorem mkLiezation_apply (x : L) :
    mkLiezation R L x = (Submodule.Quotient.mk x : Liezation R L) := rfl

/-- The canonical projection `mkLiezation R L` onto `Liezation R L` is surjective. -/
theorem mkLiezation_surjective : Function.Surjective (mkLiezation R L) :=
  Submodule.Quotient.mk_surjective (leibnizKernel R L)

variable {R L}

/-- An element vanishes under `mkLiezation R L` if and only if it lies in `leibnizKernel R L`. -/
@[simp] theorem mkLiezation_eq_zero_iff {x : L} :
    mkLiezation R L x = 0 ↔ x ∈ leibnizKernel R L :=
  Submodule.Quotient.mk_eq_zero (leibnizKernel R L)

/-- Every left Leibniz homomorphism from `L` into a Lie `R`-algebra `H` vanishes on
`leibnizKernel R L`. -/
theorem leibnizKernel_le_ker {H : Type w} [LieRing H] [LieAlgebra R H] (φ : LeibnizHom R L H) :
    leibnizKernel R L ≤ LinearMap.ker φ.toLinearMap := by
  rw [leibnizKernel_def, Submodule.span_le]; rintro _ ⟨x, rfl⟩; simp

/-- Universal lift of a left Leibniz algebra homomorphism `φ : L → H` into a Lie `R`-algebra `H`
to a Lie algebra homomorphism `Liezation R L →ₗ⁅R⁆ H`. -/
def liftLiezation {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : LeibnizHom R L H) : Liezation R L →ₗ⁅R⁆ H where
  toLinearMap := Submodule.liftQ (leibnizKernel R L) φ.toLinearMap (leibnizKernel_le_ker φ)
  map_lie' := fun {x y} ↦ by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    exact φ.map_lie a b

/-- Evaluating `liftLiezation φ` on `mkLiezation R L x` recovers `φ x`. -/
@[simp] theorem liftLiezation_mkLiezation {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : LeibnizHom R L H) (x : L) : liftLiezation φ (mkLiezation R L x) = φ x := rfl

/-- Composing `liftLiezation φ` with `mkLiezation R L` recovers `φ`. -/
@[simp] theorem liftLiezation_comp_mkLiezation {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : LeibnizHom R L H) : (liftLiezation φ).toLeibnizHom.comp (mkLiezation R L) = φ := by
  ext x; rfl

/-- Uniqueness of the Lie algebra homomorphism factoring a Leibniz homomorphism through
`mkLiezation R L`. -/
theorem liftLiezation_unique {H : Type w} [LieRing H] [LieAlgebra R H]
    {φ : LeibnizHom R L H} {ψ : Liezation R L →ₗ⁅R⁆ H}
    (h : ∀ x : L, ψ (mkLiezation R L x) = φ x) : ψ = liftLiezation φ := by
  ext q; induction q using Submodule.Quotient.induction_on with | _ x => exact h x

variable (R L) in
/-- Universal property of `Liezation R L`: Lie `R`-algebra morphisms `Liezation R L →ₗ⁅R⁆ H`
correspond bijectively to left Leibniz `R`-algebra morphisms `LeibnizHom R L H` via composition
with `mkLiezation R L`. -/
def liezationHomEquiv (H : Type w) [LieRing H] [LieAlgebra R H] :
    (Liezation R L →ₗ⁅R⁆ H) ≃ LeibnizHom R L H where
  toFun ψ := ψ.toLeibnizHom.comp (mkLiezation R L)
  invFun := liftLiezation
  left_inv ψ := (liftLiezation_unique (ψ := ψ) fun _ ↦ rfl).symm
  right_inv := liftLiezation_comp_mkLiezation

/-- Evaluating `liezationHomEquiv R L H ψ` at `x` yields `ψ (mkLiezation R L x)`. -/
@[simp] theorem liezationHomEquiv_apply {H : Type w} [LieRing H] [LieAlgebra R H]
    (ψ : Liezation R L →ₗ⁅R⁆ H) (x : L) : liezationHomEquiv R L H ψ x = ψ (mkLiezation R L x) := rfl

/-- The inverse of `liezationHomEquiv R L H` maps `φ` to `liftLiezation φ`. -/
@[simp] theorem liezationHomEquiv_symm_apply {H : Type w} [LieRing H] [LieAlgebra R H]
    (φ : LeibnizHom R L H) : (liezationHomEquiv R L H).symm φ = liftLiezation φ := rfl

end KernelAndLiezation

end LeftLeibnizAlgebra
