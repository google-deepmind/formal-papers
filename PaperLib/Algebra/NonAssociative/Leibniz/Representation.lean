module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Morphisms, Irreducibility, and Duals of Leibniz Bimodules

This module develops morphisms and equivalences of Leibniz bimodules over a left Leibniz
`R`-algebra `L`, sub-bimodules including the symmetrized kernel sub-bimodule `symKerSubbimodule`,
irreducible Leibniz bimodules together with the Loday–Pirashvili–Barnes symmetry/antisymmetry
dichotomy, and Tang–Sheng dual Leibniz bimodules on `Module.Dual R M`.

## Main declarations

- `LeibnizBimodule.Hom`, `LeibnizBimodule.Equiv`: `R`-linear morphisms and equivalences of
  Leibniz bimodules with `id`, `comp`, `refl`, `symm`, and `trans`.
- `LeibnizBimodule.Subbimodule`, `LeibnizBimodule.symKerSubbimodule`: sub-bimodules, lattice
  bounds `⊥`/`⊤`, `Hom.ker`/`Hom.range`, and promotion of `symKerSubmodule`.
- `LeibnizBimodule.IsIrreducible`,
  `LeibnizBimodule.isSymmetric_or_isAntisymmetric_of_subbimodule_eq_bot_or_top`,
  `LeibnizBimodule.IsIrreducible.isSymmetric_or_isAntisymmetric`: irreducibility, the
  Loday–Pirashvili–Barnes dichotomy, and nontrivial irreducible witnesses.
- `LeibnizBimodule.dualLeftStar`, `LeibnizBimodule.dualRightStar`, `LeibnizBimodule.dual`,
  `LeibnizBimodule.exists_naiveDual_not_leibniz`: dual star operators, Tang–Sheng dual
  bimodule on `Module.Dual R M`, and 2D non-Lie naive-dual counterexample.

## Literature references

- J.-L. Loday and T. Pirashvili, *Universal enveloping algebras of Leibniz algebras and
  (co)homology*, Math. Ann. 296 (1993), 139–158.
- D. W. Barnes, *Some theorems on Leibniz algebras*, Comm. Algebra 39 (2011), 2463–2472;
  *Schunck classes of soluble Leibniz algebras*, Comm. Algebra 41 (2013), 4046–4065.
- R. Tang and Y. Sheng, *Leibniz bialgebras, relative Rota–Baxter operators, and the classical
  Leibniz Yang–Baxter equation*, J. Noncommut. Geom. 16 (2022), 1179–1211.

## References

* A. Nourou Issa, *A note on representations of Lie-Yamaguti algebras induced by left Leibniz
  algebras*, arXiv:2501.16163 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂ w₃

namespace LeibnizBimodule

/-! ### Morphisms and equivalences of Leibniz bimodules -/

/-- An `R`-linear morphism of Leibniz bimodules over `L` intertwining both actions. -/
structure Hom {R : Type u} {L : Type v} {M₁ : Type w₁} {M₂ : Type w₂} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (B₁ : LeibnizBimodule R L M₁) (B₂ : LeibnizBimodule R L M₂) extends M₁ →ₗ[R] M₂ where
  /-- Compatibility of the underlying linear map with the left `L`-action. -/
  map_lact' : ∀ (x : L) (m : M₁), toFun (B₁.lact x m) = B₂.lact x (toFun m)
  /-- Compatibility of the underlying linear map with the right `L`-action. -/
  map_ract' : ∀ (m : M₁) (x : L), toFun (B₁.ract m x) = B₂.ract (toFun m) x

namespace Hom
section Basic
variable {R : Type u} {L : Type v} {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
variable [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
variable [AddCommGroup M₃] [Module R M₃]
variable {B₁ : LeibnizBimodule R L M₁} {B₂ : LeibnizBimodule R L M₂}
variable {B₃ : LeibnizBimodule R L M₃}

attribute [coe] Hom.toLinearMap
/-- Coercion from a Leibniz bimodule morphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (Hom B₁ B₂) (M₁ →ₗ[R] M₂) := ⟨Hom.toLinearMap⟩

/-- `FunLike` instance on `LeibnizBimodule.Hom`. -/
instance instFunLike : FunLike (Hom B₁ B₂) M₁ M₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LeibnizBimodule.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom B₁ B₂) R M₁ M₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- The underlying function `f.toFun` of a `Hom` agrees with `⇑f`. -/
theorem toFun_eq_coe (f : Hom B₁ B₂) : f.toFun = ⇑f := by rfl

/-- Coercing `f : Hom B₁ B₂` via its underlying `R`-linear map gives `⇑f`. -/
@[simp, norm_cast] theorem coe_toLinearMap (f : Hom B₁ B₂) : ⇑(f : M₁ →ₗ[R] M₂) = f := by rfl

/-- Applying a constructed `Hom` evaluates its underlying linear map. -/
@[simp] theorem mk_apply (f : M₁ →ₗ[R] M₂) (hl hr) (m : M₁) :
    (⟨f, hl, hr⟩ : Hom B₁ B₂) m = f m := by rfl

/-- The underlying `R`-linear map of a constructed `Hom` is the given linear map. -/
@[simp] theorem toLinearMap_mk (f : M₁ →ₗ[R] M₂) (hl hr) :
    ((⟨f, hl, hr⟩ : Hom B₁ B₂) : M₁ →ₗ[R] M₂) = f := by rfl

/-- A Leibniz bimodule morphism preserves the left `L`-action. -/
@[simp] theorem map_lact (f : Hom B₁ B₂) (x : L) (m : M₁) :
    f (B₁.lact x m) = B₂.lact x (f m) := f.map_lact' x m

/-- A Leibniz bimodule morphism preserves the right `L`-action. -/
@[simp] theorem map_ract (f : Hom B₁ B₂) (m : M₁) (x : L) :
    f (B₁.ract m x) = B₂.ract (f m) x := f.map_ract' m x

/-- Two Leibniz bimodule morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : Hom B₁ B₂} (h : ∀ m, f m = g m) : f = g := DFunLike.ext f g h

/-- The identity morphism on a Leibniz bimodule `B₁`. -/
def id : Hom B₁ B₁ := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The identity `Hom` coerces to the identity function. -/
@[simp, norm_cast] theorem coe_id : ⇑(id : Hom B₁ B₁) = _root_.id := by rfl

/-- Applying the identity `Hom` leaves every element unchanged. -/
theorem id_apply (m : M₁) : (id : Hom B₁ B₁) m = m := by rfl

/-- The underlying `R`-linear map of `Hom.id` is `LinearMap.id`. -/
@[simp] theorem toLinearMap_id : ((id : Hom B₁ B₁) : M₁ →ₗ[R] M₁) = LinearMap.id := by rfl

/-- The zero morphism between Leibniz bimodules. -/
instance instZero : Zero (Hom B₁ B₂) :=
  ⟨{ toLinearMap := 0, map_lact' := fun _ _ ↦ by simp, map_ract' := fun _ _ ↦ by simp }⟩

/-- Applying the zero `Hom` yields `0`. -/
@[simp] theorem zero_apply (m : M₁) : (0 : Hom B₁ B₂) m = 0 := by rfl

/-- `LeibnizBimodule.Hom B₁ B₂` is inhabited by the zero morphism. -/
instance instInhabited : Inhabited (Hom B₁ B₂) := ⟨0⟩

/-- Composition of Leibniz bimodule morphisms. -/
def comp (f : Hom B₂ B₃) (g : Hom B₁ B₂) : Hom B₁ B₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_lact' _ _ := by simp
  map_ract' _ _ := by simp

/-- The composition of two `Hom`s coerces to the composition of their underlying maps. -/
@[simp, norm_cast] theorem coe_comp (f : Hom B₂ B₃) (g : Hom B₁ B₂) :
    ⇑(f.comp g) = f ∘ g := by rfl

/-- Applying `f.comp g` to `m` equals `f (g m)`. -/
theorem comp_apply (f : Hom B₂ B₃) (g : Hom B₁ B₂) (m : M₁) : f.comp g m = f (g m) := by rfl

/-- The underlying `R`-linear map of `f.comp g` is the linear-map composition. -/
@[simp] theorem toLinearMap_comp (f : Hom B₂ B₃) (g : Hom B₁ B₂) :
    (f.comp g : M₁ →ₗ[R] M₃) = (f : M₂ →ₗ[R] M₃).comp (g : M₁ →ₗ[R] M₂) := by rfl

/-- Right-composing a `Hom` with `Hom.id` leaves it unchanged. -/
@[simp] theorem comp_id (f : Hom B₁ B₂) : f.comp id = f := by rfl

/-- Left-composing a `Hom` with `Hom.id` leaves it unchanged. -/
@[simp] theorem id_comp (f : Hom B₁ B₂) : id.comp f = f := by rfl

/-- Associativity of composition of Leibniz bimodule morphisms. -/
theorem comp_assoc {M₄ : Type*} [AddCommGroup M₄] [Module R M₄] {B₄ : LeibnizBimodule R L M₄}
    (f : Hom B₃ B₄) (g : Hom B₂ B₃) (h : Hom B₁ B₂) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl
end Basic
end Hom

/-- An `R`-linear equivalence of Leibniz bimodules over `L` intertwining both actions. -/
structure Equiv {R : Type u} {L : Type v} {M₁ : Type w₁} {M₂ : Type w₂} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (B₁ : LeibnizBimodule R L M₁) (B₂ : LeibnizBimodule R L M₂) extends M₁ ≃ₗ[R] M₂ where
  /-- Compatibility of the underlying linear equivalence with the left `L`-action. -/
  map_lact' : ∀ (x : L) (m : M₁), toFun (B₁.lact x m) = B₂.lact x (toFun m)
  /-- Compatibility of the underlying linear equivalence with the right `L`-action. -/
  map_ract' : ∀ (m : M₁) (x : L), toFun (B₁.ract m x) = B₂.ract (toFun m) x

namespace Equiv
section Basic
variable {R : Type u} {L : Type v} {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
variable [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
variable [AddCommGroup M₃] [Module R M₃]
variable {B₁ : LeibnizBimodule R L M₁} {B₂ : LeibnizBimodule R L M₂}
variable {B₃ : LeibnizBimodule R L M₃}

/-- Reinterprets a `LeibnizBimodule.Equiv` as a `LeibnizBimodule.Hom`. -/
def toHom (e : Equiv B₁ B₂) : Hom B₁ B₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_lact' := e.map_lact'
  map_ract' := e.map_ract'

attribute [coe] Equiv.toLinearEquiv
/-- Coercion from a Leibniz bimodule equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (Equiv B₁ B₂) (M₁ ≃ₗ[R] M₂) := ⟨Equiv.toLinearEquiv⟩

/-- `EquivLike` instance on `LeibnizBimodule.Equiv`. -/
instance instEquivLike : EquivLike (Equiv B₁ B₂) M₁ M₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `LeibnizBimodule.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv B₁ B₂) R M₁ M₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- The underlying function `e.toFun` of an `Equiv` agrees with `⇑e`. -/
theorem toFun_eq_coe (e : Equiv B₁ B₂) : e.toFun = ⇑e := by rfl

/-- Coercing `e : Equiv B₁ B₂` via its underlying `LinearEquiv` gives `⇑e`. -/
@[simp, norm_cast] theorem coe_toLinearEquiv (e : Equiv B₁ B₂) :
    ⇑(e : M₁ ≃ₗ[R] M₂) = e := by rfl

/-- Coercing `e.toHom` to a function agrees with `⇑e`. -/
@[simp] theorem coe_toHom (e : Equiv B₁ B₂) : ⇑e.toHom = e := by rfl

/-- Applying `e.toHom` to `m` equals `e m`. -/
theorem toHom_apply (e : Equiv B₁ B₂) (m : M₁) : e.toHom m = e m := by rfl

/-- Applying a constructed `Equiv` evaluates its underlying linear equivalence. -/
@[simp] theorem mk_apply (e : M₁ ≃ₗ[R] M₂) (hl hr) (m : M₁) :
    (⟨e, hl, hr⟩ : Equiv B₁ B₂) m = e m := by rfl

/-- A Leibniz bimodule equivalence preserves the left `L`-action. -/
@[simp] theorem map_lact (e : Equiv B₁ B₂) (x : L) (m : M₁) :
    e (B₁.lact x m) = B₂.lact x (e m) := e.map_lact' x m

/-- A Leibniz bimodule equivalence preserves the right `L`-action. -/
@[simp] theorem map_ract (e : Equiv B₁ B₂) (m : M₁) (x : L) :
    e (B₁.ract m x) = B₂.ract (e m) x := e.map_ract' m x

/-- Two Leibniz bimodule equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Equiv B₁ B₂} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity Leibniz bimodule equivalence on `B₁`. -/
def refl : Equiv B₁ B₁ := ⟨LinearEquiv.refl R M₁, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Applying `Equiv.refl` leaves every element unchanged. -/
@[simp] theorem refl_apply (m : M₁) : (refl : Equiv B₁ B₁) m = m := by rfl

/-- `LeibnizBimodule.Equiv B₁ B₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (Equiv B₁ B₁) := ⟨refl⟩

/-- Inverse of a Leibniz bimodule equivalence. -/
@[symm]
def symm (e : Equiv B₁ B₂) : Equiv B₂ B₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_lact' x m := e.toLinearEquiv.injective <| by
    change (e : M₁ ≃ₗ[R] M₂) ((e : M₁ ≃ₗ[R] M₂).symm (B₂.lact x m)) =
      e (B₁.lact x ((e : M₁ ≃ₗ[R] M₂).symm m))
    rw [LinearEquiv.apply_symm_apply, map_lact, ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]
  map_ract' m x := e.toLinearEquiv.injective <| by
    change (e : M₁ ≃ₗ[R] M₂) ((e : M₁ ≃ₗ[R] M₂).symm (B₂.ract m x)) =
      e (B₁.ract ((e : M₁ ≃ₗ[R] M₂).symm m) x)
    rw [LinearEquiv.apply_symm_apply, map_ract, ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]

/-- Left-inverse cancellation `e.symm (e m) = m` for an `Equiv`. -/
@[simp] theorem symm_apply_apply (e : Equiv B₁ B₂) (m : M₁) :
    Equiv.symm e (e m) = m := e.toLinearEquiv.symm_apply_apply m

/-- Right-inverse cancellation `e (e.symm m) = m` for an `Equiv`. -/
@[simp] theorem apply_symm_apply (e : Equiv B₁ B₂) (m : M₂) :
    e (Equiv.symm e m) = m := e.toLinearEquiv.apply_symm_apply m

/-- The underlying `LinearEquiv` of `e.symm` is `(e : M₁ ≃ₗ[R] M₂).symm`. -/
@[simp] theorem toLinearEquiv_symm (e : Equiv B₁ B₂) :
    (Equiv.symm e : M₂ ≃ₗ[R] M₁) = (e : M₁ ≃ₗ[R] M₂).symm := by rfl

/-- Taking the inverse of an `Equiv` twice recovers `e`. -/
@[simp] theorem symm_symm (e : Equiv B₁ B₂) : Equiv.symm (Equiv.symm e) = e := by rfl

/-- The inverse of `Equiv.refl` is `Equiv.refl`. -/
@[simp] theorem symm_refl :
    Equiv.symm (refl : Equiv B₁ B₁) = (refl : Equiv B₁ B₁) := by rfl

/-- Composition of Leibniz bimodule equivalences. -/
@[trans]
def trans (e₁ : Equiv B₁ B₂) (e₂ : Equiv B₂ B₃) : Equiv B₁ B₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_lact' _ _ := by simp
  map_ract' _ _ := by simp

/-- Applying `e₁.trans e₂` to `m` equals `e₂ (e₁ m)`. -/
@[simp] theorem trans_apply (e₁ : Equiv B₁ B₂) (e₂ : Equiv B₂ B₃) (m : M₁) :
    (e₁.trans e₂) m = e₂ (e₁ m) := by rfl

/-- Composing `Equiv.refl` on the left with `e` yields `e`. -/
@[simp] theorem refl_trans (e : Equiv B₁ B₂) : refl.trans e = e := by rfl

/-- Composing `e` on the right with `Equiv.refl` yields `e`. -/
@[simp] theorem trans_refl (e : Equiv B₁ B₂) : e.trans refl = e := by rfl

/-- Composing an `Equiv` with its inverse yields `Equiv.refl`. -/
@[simp] theorem self_trans_symm (e : Equiv B₁ B₂) :
    e.trans (Equiv.symm e) = refl := ext e.symm_apply_apply

/-- Composing the inverse of an `Equiv` with itself yields `Equiv.refl`. -/
@[simp] theorem symm_trans_self (e : Equiv B₁ B₂) :
    (Equiv.symm e).trans e = refl := ext e.apply_symm_apply
end Basic
end Equiv

/-! ### Sub-bimodules and the symmetrized kernel sub-bimodule -/

/-- A sub-bimodule of a Leibniz bimodule `B` is an `R`-submodule of `M` stable under both
`L`-actions. -/
structure Subbimodule {R : Type u} {L : Type v} {M : Type w} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]
    (B : LeibnizBimodule R L M) extends Submodule R M where
  /-- Stability of the underlying submodule under the left `L`-action. -/
  lact_mem' : ∀ {x : L} {m : M}, m ∈ carrier → B.lact x m ∈ carrier
  /-- Stability of the underlying submodule under the right `L`-action. -/
  ract_mem' : ∀ {m : M} {x : L}, m ∈ carrier → B.ract m x ∈ carrier

namespace Subbimodule
section Basic
variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]
variable {B : LeibnizBimodule R L M}

attribute [coe] Subbimodule.toSubmodule
/-- Coercion from a `B.Subbimodule` to its underlying `Submodule R M`. -/
instance instCoeToSubmodule : CoeOut B.Subbimodule (Submodule R M) := ⟨Subbimodule.toSubmodule⟩

/-- `SetLike` instance on `B.Subbimodule`. -/
instance instSetLike : SetLike B.Subbimodule M where
  coe W := W.carrier
  coe_injective W₁ W₂ h := by cases W₁; cases W₂; congr; exact SetLike.coe_injective h

/-- `PartialOrder` instance on `B.Subbimodule`. -/
instance instPartialOrder : PartialOrder B.Subbimodule := .ofSetLike B.Subbimodule

/-- Two sub-bimodules of `B` are equal if they have the same elements. -/
@[ext] theorem ext {W₁ W₂ : B.Subbimodule} (h : ∀ m, m ∈ W₁ ↔ m ∈ W₂) : W₁ = W₂ :=
  SetLike.ext h

/-- Coercion `Subbimodule.toSubmodule : B.Subbimodule → Submodule R M` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : B.Subbimodule → Submodule R M) := fun W₁ W₂ h ↦ by
  cases W₁; cases W₂; congr

/-- Equality of sub-bimodules is equivalent to equality of their underlying `R`-submodules. -/
@[simp] theorem toSubmodule_inj {W₁ W₂ : B.Subbimodule} :
    (W₁ : Submodule R M) = (W₂ : Submodule R M) ↔ W₁ = W₂ := toSubmodule_injective.eq_iff

/-- Membership in `(W : Submodule R M)` coincides with membership in `W`. -/
@[simp] theorem mem_toSubmodule {W : B.Subbimodule} {m : M} :
    m ∈ (W : Submodule R M) ↔ m ∈ W := by rfl

/-- A sub-bimodule is closed under the left `L`-action. -/
theorem lact_mem (W : B.Subbimodule) {x : L} {m : M} (hm : m ∈ W) : B.lact x m ∈ W :=
  W.lact_mem' hm

/-- A sub-bimodule is closed under the right `L`-action. -/
theorem ract_mem (W : B.Subbimodule) {m : M} {x : L} (hm : m ∈ W) : B.ract m x ∈ W :=
  W.ract_mem' hm

/-- Every sub-bimodule contains `0`. -/
protected theorem zero_mem (W : B.Subbimodule) : (0 : M) ∈ W := W.toSubmodule.zero_mem

/-- Every sub-bimodule is closed under addition. -/
protected theorem add_mem {W : B.Subbimodule} {m₁ m₂ : M} (h₁ : m₁ ∈ W) (h₂ : m₂ ∈ W) :
    m₁ + m₂ ∈ W := W.toSubmodule.add_mem h₁ h₂

/-- Every sub-bimodule is closed under `R`-scalar multiplication. -/
protected theorem smul_mem (W : B.Subbimodule) (r : R) {m : M} (hm : m ∈ W) : r • m ∈ W :=
  W.toSubmodule.smul_mem r hm

/-- The zero sub-bimodule `⊥ : B.Subbimodule`. -/
instance instBot : Bot B.Subbimodule where
  bot :=
    { toSubmodule := ⊥
      lact_mem' := fun {x m} hm ↦ by
        rw [(Submodule.mem_bot R).mp hm, map_zero]; exact (⊥ : Submodule R M).zero_mem
      ract_mem' := fun {m x} hm ↦ by
        rw [(Submodule.mem_bot R).mp hm, map_zero, LinearMap.zero_apply]
        exact (⊥ : Submodule R M).zero_mem }

/-- The full sub-bimodule `⊤ : B.Subbimodule`. -/
instance instTop : Top B.Subbimodule where
  top := ⟨⊤, fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top⟩

/-- `B.Subbimodule` is inhabited by `⊥`. -/
instance instInhabited : Inhabited B.Subbimodule := ⟨⊥⟩

/-- Only `0` belongs to `⊥ : B.Subbimodule`. -/
@[simp] theorem mem_bot {m : M} :
    m ∈ (⊥ : B.Subbimodule) ↔ m = 0 := by exact Submodule.mem_bot R

/-- Every element belongs to `⊤ : B.Subbimodule`. -/
@[simp] theorem mem_top (m : M) : m ∈ (⊤ : B.Subbimodule) := by exact Submodule.mem_top

/-- The underlying submodule of `⊥ : B.Subbimodule` is `⊥`. -/
@[simp] theorem toSubmodule_bot : ((⊥ : B.Subbimodule) : Submodule R M) = ⊥ := by rfl

/-- The underlying submodule of `⊤ : B.Subbimodule` is `⊤`. -/
@[simp] theorem toSubmodule_top : ((⊤ : B.Subbimodule) : Submodule R M) = ⊤ := by rfl

/-- Over a nontrivial module `M`, the zero and full sub-bimodules are distinct. -/
theorem bot_ne_top [Nontrivial M] : (⊥ : B.Subbimodule) ≠ ⊤ := by
  intro h; obtain ⟨m, hm⟩ := exists_ne (0 : M); exact hm (mem_bot.mp (h ▸ mem_top m))
end Basic
end Subbimodule

namespace Hom
section KernelAndRange
variable {R : Type u} {L : Type v} {M₁ : Type w₁} {M₂ : Type w₂} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
variable {B₁ : LeibnizBimodule R L M₁} {B₂ : LeibnizBimodule R L M₂}

/-- The kernel sub-bimodule of a Leibniz bimodule morphism `f : Hom B₁ B₂`. -/
def ker (f : Hom B₁ B₂) : B₁.Subbimodule where
  toSubmodule := LinearMap.ker f.toLinearMap
  lact_mem' {x m} hm := by
    have hfm : f m = 0 := LinearMap.mem_ker.mp hm
    change f (B₁.lact x m) = 0; rw [map_lact, hfm, map_zero]
  ract_mem' {m x} hm := by
    have hfm : f m = 0 := LinearMap.mem_ker.mp hm
    change f (B₁.ract m x) = 0; rw [map_ract, hfm, map_zero, LinearMap.zero_apply]

/-- Membership in `f.ker` is equivalent to `f m = 0`. -/
@[simp] theorem mem_ker (f : Hom B₁ B₂) {m : M₁} : m ∈ f.ker ↔ f m = 0 := by rfl

/-- The underlying submodule of `f.ker` is `LinearMap.ker (f : M₁ →ₗ[R] M₂)`. -/
@[simp] theorem toSubmodule_ker (f : Hom B₁ B₂) :
    (f.ker : Submodule R M₁) = LinearMap.ker (f : M₁ →ₗ[R] M₂) := by rfl

/-- The range sub-bimodule of a Leibniz bimodule morphism `f : Hom B₁ B₂`. -/
def range (f : Hom B₁ B₂) : B₂.Subbimodule where
  toSubmodule := LinearMap.range f.toLinearMap
  lact_mem' {x n} hn := by
    rcases hn with ⟨m, hm⟩
    exact ⟨B₁.lact x m, by change f (B₁.lact x m) = B₂.lact x n; rw [map_lact]; exact congrArg _ hm⟩
  ract_mem' {n x} hn := by
    rcases hn with ⟨m, hm⟩
    refine ⟨B₁.ract m x, ?_⟩
    change f (B₁.ract m x) = B₂.ract n x
    rw [map_ract, coe_toLinearMap] at *; exact congrArg (fun t ↦ B₂.ract t x) hm

/-- Membership in `f.range` is equivalent to lying in the image of `f`. -/
@[simp] theorem mem_range (f : Hom B₁ B₂) {n : M₂} : n ∈ f.range ↔ ∃ m, f m = n := by rfl

/-- The underlying submodule of `f.range` is `LinearMap.range (f : M₁ →ₗ[R] M₂)`. -/
@[simp] theorem toSubmodule_range (f : Hom B₁ B₂) :
    (f.range : Submodule R M₂) = LinearMap.range (f : M₁ →ₗ[R] M₂) := by rfl
end KernelAndRange
end Hom

section SymKerSubbimodule
variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- The symmetrized kernel `B.symKerSubmodule` promoted to a `B.Subbimodule`. -/
def symKerSubbimodule (B : LeibnizBimodule R L M) : B.Subbimodule where
  toSubmodule := B.symKerSubmodule
  lact_mem' {x m} hm := B.lact_mem_symKerSubmodule x hm
  ract_mem' {m x} hm := by
    change B.ract m x ∈ B.symKerSubmodule
    rw [B.ract_eq_zero_of_mem_symKerSubmodule hm x]; exact Submodule.zero_mem _

/-- The underlying `R`-submodule of `B.symKerSubbimodule` is `B.symKerSubmodule`. -/
@[simp] theorem toSubmodule_symKerSubbimodule (B : LeibnizBimodule R L M) :
    (B.symKerSubbimodule : Submodule R M) = B.symKerSubmodule := by rfl

/-- Membership in `B.symKerSubbimodule` coincides with membership in `B.symKerSubmodule`. -/
@[simp] theorem mem_symKerSubbimodule_iff (B : LeibnizBimodule R L M) {m : M} :
    m ∈ B.symKerSubbimodule ↔ m ∈ B.symKerSubmodule := by rfl

/-- Every symmetrized action element `B.lact x m + B.ract m x` lies in `B.symKerSubbimodule`. -/
theorem lact_add_ract_mem_symKerSubbimodule (B : LeibnizBimodule R L M) (x : L) (m : M) :
    B.lact x m + B.ract m x ∈ B.symKerSubbimodule := B.lact_add_ract_mem_symKerSubmodule x m

/-- `B.symKerSubbimodule = ⊥` if and only if `B` is symmetric. -/
theorem symKerSubbimodule_eq_bot_iff (B : LeibnizBimodule R L M) :
    B.symKerSubbimodule = ⊥ ↔ B.IsSymmetric := by
  rw [← Subbimodule.toSubmodule_inj, toSubmodule_symKerSubbimodule,
    Subbimodule.toSubmodule_bot, symKerSubmodule_eq_bot_iff]
end SymKerSubbimodule

/-! ### Irreducible Leibniz bimodules and the Loday–Pirashvili–Barnes dichotomy -/

section Irreducible
variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

/-- A Leibniz bimodule `B` on `M` is *irreducible* if `M` is nontrivial and its only
sub-bimodules are `⊥` and `⊤`. -/
def IsIrreducible (B : LeibnizBimodule R L M) : Prop :=
  Nontrivial M ∧ ∀ W : B.Subbimodule, W = ⊥ ∨ W = ⊤

/-- Definitional unfolding of `LeibnizBimodule.IsIrreducible`. -/
theorem isIrreducible_def (B : LeibnizBimodule R L M) :
    B.IsIrreducible = (Nontrivial M ∧ ∀ W : B.Subbimodule, W = ⊥ ∨ W = ⊤) := by rfl

/-- Characterization of irreducible Leibniz bimodules. -/
theorem isIrreducible_iff (B : LeibnizBimodule R L M) :
    B.IsIrreducible ↔ Nontrivial M ∧ ∀ W : B.Subbimodule, W = ⊥ ∨ W = ⊤ := Iff.rfl

/-- No Leibniz bimodule on a subsingleton carrier is irreducible. -/
theorem not_isIrreducible_of_subsingleton [Subsingleton M] (B : LeibnizBimodule R L M) :
    ¬ B.IsIrreducible := fun h ↦
  let _ : Nontrivial M := h.1; false_of_nontrivial_of_subsingleton M

namespace IsIrreducible
/-- The underlying module of an irreducible Leibniz bimodule is nontrivial. -/
theorem nontrivial {B : LeibnizBimodule R L M} (hB : B.IsIrreducible) : Nontrivial M := hB.1

/-- Every sub-bimodule of an irreducible Leibniz bimodule is either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top {B : LeibnizBimodule R L M} (hB : B.IsIrreducible)
    (W : B.Subbimodule) : W = ⊥ ∨ W = ⊤ := hB.2 W
end IsIrreducible

/-- **Loday–Pirashvili–Barnes dichotomy (sub-bimodule form)**: if every sub-bimodule of `B` is
either `⊥` or `⊤`, then `B` is either symmetric or antisymmetric. -/
theorem isSymmetric_or_isAntisymmetric_of_subbimodule_eq_bot_or_top {B : LeibnizBimodule R L M}
    (h : ∀ W : B.Subbimodule, W = ⊥ ∨ W = ⊤) : B.IsSymmetric ∨ B.IsAntisymmetric := by
  rcases h B.symKerSubbimodule with hbot | htop
  · exact Or.inl (B.symKerSubbimodule_eq_bot_iff.mp hbot)
  · right; rw [isAntisymmetric_iff]; intro x m
    have hm : m ∈ B.symKerSubmodule := by
      rw [← mem_symKerSubbimodule_iff, htop]; exact Subbimodule.mem_top m
    exact B.ract_eq_zero_of_mem_symKerSubmodule hm x

/-- **Loday–Pirashvili–Barnes dichotomy**: every irreducible Leibniz bimodule is either symmetric
or antisymmetric. -/
theorem IsIrreducible.isSymmetric_or_isAntisymmetric {B : LeibnizBimodule R L M}
    (hB : B.IsIrreducible) : B.IsSymmetric ∨ B.IsAntisymmetric :=
  isSymmetric_or_isAntisymmetric_of_subbimodule_eq_bot_or_top hB.eq_bot_or_eq_top

private lemma isIrreducible_of_equiv {B₁ : LeibnizBimodule R L M} {B₂ : LeibnizBimodule R L N}
    (e : Equiv B₁ B₂) (h₁ : B₁.IsIrreducible) : B₂.IsIrreducible := by
  have _ : Nontrivial M := h₁.nontrivial
  refine ⟨e.symm.toEquiv.nontrivial, fun W ↦ ?_⟩
  let W₁ : B₁.Subbimodule :=
    { toSubmodule := (W : Submodule R N).comap e.toHom.toLinearMap
      lact_mem' := fun {x m} hm ↦ by
        change e.toHom.toLinearMap (B₁.lact x m) ∈ (W : Submodule R N)
        rw [Hom.coe_toLinearMap, Equiv.toHom_apply, e.map_lact]
        exact W.lact_mem (by simpa [Hom.coe_toLinearMap, Equiv.toHom_apply] using hm)
      ract_mem' := fun {m x} hm ↦ by
        change e.toHom.toLinearMap (B₁.ract m x) ∈ (W : Submodule R N)
        rw [Hom.coe_toLinearMap, Equiv.toHom_apply, e.map_ract]
        exact W.ract_mem (by simpa [Hom.coe_toLinearMap, Equiv.toHom_apply] using hm) }
  have hmem (m : M) : m ∈ W₁ ↔ e m ∈ W := by
    change e.toHom.toLinearMap m ∈ (W : Submodule R N) ↔ e m ∈ W
    rw [Hom.coe_toLinearMap, Equiv.toHom_apply, Subbimodule.mem_toSubmodule]
  rcases h₁.eq_bot_or_eq_top W₁ with hbot | htop
  · left; ext n; obtain ⟨m, rfl⟩ := EquivLike.surjective e n
    rw [Subbimodule.mem_bot, ← hmem m, hbot, Subbimodule.mem_bot]
    exact ⟨fun h0 ↦ by rw [h0, map_zero], fun he ↦ EquivLike.injective e (by rw [he, map_zero])⟩
  · right; ext n; obtain ⟨m, rfl⟩ := EquivLike.surjective e n
    exact iff_of_true ((hmem m).mp (htop ▸ Subbimodule.mem_top m)) (Subbimodule.mem_top _)

/-- Leibniz bimodule equivalences preserve and reflect irreducibility. -/
theorem Equiv.isIrreducible_iff {B₁ : LeibnizBimodule R L M} {B₂ : LeibnizBimodule R L N}
    (e : Equiv B₁ B₂) : B₁.IsIrreducible ↔ B₂.IsIrreducible :=
  ⟨isIrreducible_of_equiv e, isIrreducible_of_equiv e.symm⟩

/-- Every nonzero morphism out of an irreducible Leibniz bimodule is injective. -/
theorem Hom.injective_of_isIrreducible {B₁ : LeibnizBimodule R L M} {B₂ : LeibnizBimodule R L N}
    (h₁ : B₁.IsIrreducible) {f : Hom B₁ B₂} (hf : f ≠ 0) : Function.Injective f := by
  rw [← Hom.coe_toLinearMap, ← LinearMap.ker_eq_bot]
  rcases h₁.eq_bot_or_eq_top f.ker with hbot | htop
  · exact (congrArg Subbimodule.toSubmodule hbot).trans Subbimodule.toSubmodule_bot
  · exfalso; apply hf; ext m; have hm : m ∈ f.ker := htop ▸ Subbimodule.mem_top m; exact hm

/-- Every nonzero morphism into an irreducible Leibniz bimodule is surjective. -/
theorem Hom.surjective_of_isIrreducible {B₁ : LeibnizBimodule R L M} {B₂ : LeibnizBimodule R L N}
    (h₂ : B₂.IsIrreducible) {f : Hom B₁ B₂} (hf : f ≠ 0) : Function.Surjective f := by
  rw [← Hom.coe_toLinearMap, ← LinearMap.range_eq_top]
  rcases h₂.eq_bot_or_eq_top f.range with hbot | htop
  · exfalso; apply hf; ext m; have hm : f m ∈ f.range := ⟨m, rfl⟩; rwa [hbot] at hm
  · exact (congrArg Subbimodule.toSubmodule htop).trans Subbimodule.toSubmodule_top

/-- Every nonzero morphism between irreducible Leibniz bimodules is bijective. -/
theorem Hom.bijective_of_isIrreducible {B₁ : LeibnizBimodule R L M} {B₂ : LeibnizBimodule R L N}
    (h₁ : B₁.IsIrreducible) (h₂ : B₂.IsIrreducible) {f : Hom B₁ B₂} (hf : f ≠ 0) :
    Function.Bijective f :=
  ⟨f.injective_of_isIrreducible h₁ hf, f.surjective_of_isIrreducible h₂ hf⟩

end Irreducible

private lemma isIrreducible_of_submodule_simple {R L M : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M] [Nontrivial M]
    (hM : ∀ W : Submodule R M, W = ⊥ ∨ W = ⊤) (B : LeibnizBimodule R L M) :
    B.IsIrreducible := by
  refine ⟨inferInstance, fun W ↦ ?_⟩
  rcases hM (W : Submodule R M) with h | h
  · exact Or.inl (Subbimodule.toSubmodule_injective h)
  · exact Or.inr (Subbimodule.toSubmodule_injective h)

private lemma field_submodule_bot_or_top {K : Type u} [Field K] (W : Submodule K K) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : ∃ a ∈ W, a ≠ 0
  · obtain ⟨a, haW, ha0⟩ := h; right; rw [eq_top_iff]; intro x _
    have h1 : (1 : K) ∈ W := by simpa [smul_eq_mul, inv_mul_cancel₀ ha0] using W.smul_mem a⁻¹ haW
    simpa [smul_eq_mul] using W.smul_mem x h1
  · left; push Not at h; exact eq_bot_iff.mpr fun x hx ↦ h x hx

/-- Over any field `K`, the trivial 1-dimensional Leibniz bimodule on `K` is irreducible. -/
theorem isIrreducible_trivial_of_field (K : Type u) (L : Type v) [Field K]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra K L] : (trivial K L K).IsIrreducible :=
  isIrreducible_of_submodule_simple field_submodule_bot_or_top _

/-! ### Tang–Sheng dual Leibniz bimodule and failure of the naive dual -/

section Dual
variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- The dual star operator `l* : L →ₗ[R] Module.End R (Module.Dual R M)` associated to `B.lact`,
sending `x` to `-(B.lact x).dualMap`. -/
def dualLeftStar (B : LeibnizBimodule R L M) : L →ₗ[R] Module.End R (Module.Dual R M) :=
  -(Module.Dual.transpose.comp B.lact)

/-- Definitional formula for `LeibnizBimodule.dualLeftStar`. -/
theorem dualLeftStar_def (B : LeibnizBimodule R L M) :
    B.dualLeftStar = -(Module.Dual.transpose.comp B.lact) := by rfl

/-- Evaluation formula `B.dualLeftStar x ξ m = -ξ (B.lact x m)`. -/
@[simp] theorem dualLeftStar_apply (B : LeibnizBimodule R L M)
    (x : L) (ξ : Module.Dual R M) (m : M) : B.dualLeftStar x ξ m = -ξ (B.lact x m) := by rfl

/-- The dual star operator `r* : L →ₗ[R] Module.End R (Module.Dual R M)` associated to `B.ract`,
sending `x` to `-(B.ract.flip x).dualMap`. -/
def dualRightStar (B : LeibnizBimodule R L M) : L →ₗ[R] Module.End R (Module.Dual R M) :=
  -(Module.Dual.transpose.comp B.ract.flip)

/-- Definitional formula for `LeibnizBimodule.dualRightStar`. -/
theorem dualRightStar_def (B : LeibnizBimodule R L M) :
    B.dualRightStar = -(Module.Dual.transpose.comp B.ract.flip) := by rfl

/-- Evaluation formula `B.dualRightStar x ξ m = -ξ (B.ract m x)`. -/
@[simp] theorem dualRightStar_apply (B : LeibnizBimodule R L M)
    (x : L) (ξ : Module.Dual R M) (m : M) : B.dualRightStar x ξ m = -ξ (B.ract m x) := by rfl

/-- The Tang–Sheng dual Leibniz bimodule on `Module.Dual R M` associated to `B`, with left action
`B.dualLeftStar` and right action `(-B.dualLeftStar - B.dualRightStar).flip`. -/
def dual (B : LeibnizBimodule R L M) : LeibnizBimodule R L (Module.Dual R M) where
  lact := B.dualLeftStar
  ract := (-B.dualLeftStar - B.dualRightStar).flip
  lact_lact x y ξ := by
    ext m; have hl := congrArg ξ (B.lact_lact x y m); rw [map_add] at hl
    simp only [dualLeftStar_apply, LinearMap.add_apply, neg_neg]; rw [hl]; abel
  lact_ract x y ξ := by
    ext m
    have hl := congrArg ξ (B.lact_lact x y m); rw [map_add] at hl
    have hr := congrArg ξ (B.lact_ract x y m); rw [map_add] at hr
    change -((-B.dualLeftStar y - B.dualRightStar y) ξ (B.lact x m)) =
      (-B.dualLeftStar y - B.dualRightStar y) (B.dualLeftStar x ξ) m +
        (-B.dualLeftStar ⁅x, y⁆ - B.dualRightStar ⁅x, y⁆) ξ m
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, dualLeftStar_apply, dualRightStar_apply,
      sub_neg_eq_add, neg_add_rev, neg_neg]
    rw [hl, hr]; abel
  ract_lie x y ξ := by
    ext m
    have hl := congrArg ξ (B.lact_lact x y m); rw [map_add] at hl
    have hr := congrArg ξ (B.lact_ract x y m); rw [map_add] at hr
    have hsym : ξ (B.ract (B.lact y m) x) + ξ (B.ract (B.ract m y) x) = 0 := by
      rw [← map_add, ← LinearMap.map_add₂, B.ract_lact_add_ract y x m, map_zero]
    change (-B.dualLeftStar ⁅x, y⁆ - B.dualRightStar ⁅x, y⁆) ξ m =
      (-B.dualLeftStar y - B.dualRightStar y) ((-B.dualLeftStar x - B.dualRightStar x) ξ) m +
        B.dualLeftStar x ((-B.dualLeftStar y - B.dualRightStar y) ξ) m
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, dualLeftStar_apply, dualRightStar_apply,
      sub_neg_eq_add, neg_neg]
    rw [hl, hr, ← add_zero (ξ (B.lact ⁅x, y⁆ m) + ξ (B.ract m ⁅x, y⁆)), ← hsym]; abel

/-- The left action of `B.dual` equals `B.dualLeftStar`. -/
theorem dual_lact (B : LeibnizBimodule R L M) : B.dual.lact = B.dualLeftStar := by rfl

/-- Evaluation formula `B.dual.lact x ξ m = -ξ (B.lact x m)` for the dual left action. -/
@[simp] theorem dual_lact_apply (B : LeibnizBimodule R L M)
    (x : L) (ξ : Module.Dual R M) (m : M) : B.dual.lact x ξ m = -ξ (B.lact x m) := by rfl

/-- Evaluation formula `B.dual.ract ξ x m = ξ (B.lact x m) + ξ (B.ract m x)`. -/
@[simp] theorem dual_ract_apply (B : LeibnizBimodule R L M)
    (ξ : Module.Dual R M) (x : L) (m : M) :
    B.dual.ract ξ x m = ξ (B.lact x m) + ξ (B.ract m x) := by
  change (-B.dualLeftStar x - B.dualRightStar x) ξ m = _
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, dualLeftStar_apply, dualRightStar_apply,
    neg_neg, sub_neg_eq_add]

/-- The flipped right action of `B.dual` equals `-B.dualLeftStar - B.dualRightStar`. -/
theorem dual_ract_flip_eq (B : LeibnizBimodule R L M) :
    B.dual.ract.flip = -B.dualLeftStar - B.dualRightStar := by rfl

/-- The dual of a symmetric Leibniz bimodule is antisymmetric. -/
theorem isAntisymmetric_dual_of_isSymmetric {B : LeibnizBimodule R L M} (h : B.IsSymmetric) :
    B.dual.IsAntisymmetric := by
  rw [isAntisymmetric_iff]; intro x ξ; ext m
  rw [dual_ract_apply, ← map_add, h x m, map_zero, LinearMap.zero_apply]

/-- The dual of an antisymmetric Leibniz bimodule is symmetric. -/
theorem isSymmetric_dual_of_isAntisymmetric {B : LeibnizBimodule R L M} (h : B.IsAntisymmetric) :
    B.dual.IsSymmetric := by
  rw [isSymmetric_iff]; intro x ξ; ext m; simp [h x m]
end Dual

/-! ### Concrete irreducible and naive-dual witnesses -/

section Witnesses
private def TwoDimLeibniz (R : Type u) : Type u := R × R

private instance instAddCommGroupTwoDimLeibniz {R : Type u} [AddCommGroup R] :
    AddCommGroup (TwoDimLeibniz R) := inferInstanceAs (AddCommGroup (R × R))

private instance instModuleTwoDimLeibniz {R : Type u} [CommRing R] :
    Module R (TwoDimLeibniz R) := inferInstanceAs (Module R (R × R))

private instance instBracketTwoDimLeibniz {R : Type u} [CommRing R] :
    Bracket (TwoDimLeibniz R) (TwoDimLeibniz R) where
  bracket x y := ((0 : R), x.1 * (y.1 + y.2))

private instance instLeftLeibnizRingTwoDimLeibniz {R : Type u} [CommRing R] :
    LeftLeibnizRing (TwoDimLeibniz R) where
  add_lie x y z := Prod.ext (add_zero 0).symm (add_mul x.1 y.1 (z.1 + z.2))
  lie_add x y z := Prod.ext (add_zero 0).symm <| by
    change x.1 * (y.1 + z.1 + (y.2 + z.2)) = x.1 * (y.1 + y.2) + x.1 * (z.1 + z.2); ring
  leibniz_lie x y z := Prod.ext (add_zero 0).symm <| by
    change x.1 * (0 + y.1 * (z.1 + z.2)) = 0 * (z.1 + z.2) + y.1 * (0 + x.1 * (z.1 + z.2)); ring

private instance instLeftLeibnizAlgebraTwoDimLeibniz {R : Type u} [CommRing R] :
    LeftLeibnizAlgebra R (TwoDimLeibniz R) where
  smul_lie r x y := Prod.ext (smul_zero r).symm <| by
    change (r * x.1) * (y.1 + y.2) = r * (x.1 * (y.1 + y.2)); ring
  lie_smul r x y := Prod.ext (smul_zero r).symm <| by
    change x.1 * (r * y.1 + r * y.2) = r * (x.1 * (y.1 + y.2)); ring

private def twoDimFst (R : Type u) [CommRing R] : TwoDimLeibniz R →ₗ[R] R := LinearMap.fst R R R

private def twoDimSnd (R : Type u) [CommRing R] : TwoDimLeibniz R →ₗ[R] R := LinearMap.snd R R R

private def symCharBimodule (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    LeibnizBimodule R (TwoDimLeibniz R) M where
  lact := (LinearMap.lsmul R M).comp (twoDimFst R)
  ract := (-(LinearMap.lsmul R M).comp (twoDimFst R)).flip
  lact_lact x y m := by
    change x.1 • (y.1 • m) = (0 : R) • m + y.1 • (x.1 • m); rw [zero_smul, zero_add, smul_comm]
  lact_ract x y m := by
    change x.1 • (-(y.1 • m)) = -(y.1 • (x.1 • m)) + -((0 : R) • m)
    rw [zero_smul, neg_zero, add_zero, smul_neg, smul_comm]
  ract_lie x y m := by
    change -((0 : R) • m) = -(y.1 • (-(x.1 • m))) + x.1 • (-(y.1 • m))
    rw [zero_smul, neg_zero, smul_neg, neg_neg, smul_neg, smul_comm, add_neg_cancel]

private def antiCharBimodule (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    LeibnizBimodule R (TwoDimLeibniz R) M where
  lact := (LinearMap.lsmul R M).comp (twoDimFst R)
  ract := 0
  lact_lact x y m := by
    change x.1 • (y.1 • m) = (0 : R) • m + y.1 • (x.1 • m); rw [zero_smul, zero_add, smul_comm]
  lact_ract _ _ _ := by simp
  ract_lie _ _ _ := by simp

private lemma quotient_isSimple_of_isMaximal {R : Type u} [CommRing R] {I : Ideal R}
    (hI : I.IsMaximal) (W : Submodule R (R ⧸ I)) : W = ⊥ ∨ W = ⊤ := by
  let J : Ideal R := W.comap (Submodule.mkQ I)
  have hIJ : I ≤ J := fun r hr ↦ by
    change Submodule.mkQ I r ∈ W
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr hr]; exact W.zero_mem
  by_cases hJ : J = ⊤
  · right; rw [eq_top_iff]; intro q _
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
    have hr : r ∈ J := hJ ▸ Submodule.mem_top (R := R) (M := R); exact hr
  · left; have heq : I = J := hI.eq_of_le hJ hIJ
    rw [eq_bot_iff]; intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
    exact (Submodule.Quotient.mk_eq_zero I).mpr (heq ▸ (hq : r ∈ J))

private lemma symCharBimodule_not_anti {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial M] : ¬ (symCharBimodule R M).IsAntisymmetric := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M); intro h
  have h0 : (symCharBimodule R M).ract m ((1 : R), 0) = 0 := h ((1 : R), 0) m
  change -((1 : R) • m) = 0 at h0; rw [one_smul, neg_eq_zero] at h0; exact hm h0

private lemma antiCharBimodule_not_sym {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial M] : ¬ (antiCharBimodule R M).IsSymmetric := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M); intro h
  have h0 : (antiCharBimodule R M).lact ((1 : R), 0) m +
      (antiCharBimodule R M).ract m ((1 : R), 0) = 0 := h ((1 : R), 0) m
  change (1 : R) • m + 0 = 0 at h0; rw [add_zero, one_smul] at h0; exact hm h0

/-- Over any field `K`, there exists a nontrivial irreducible symmetric Leibniz bimodule that is
not antisymmetric. -/
theorem exists_irreducible_isSymmetric_of_field (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra K L)
      (M : Type u) (_ : AddCommGroup M) (_ : Module K M)
      (B : LeibnizBimodule K L M),
      B.IsIrreducible ∧ B.IsSymmetric ∧ ¬ B.IsAntisymmetric :=
  ⟨TwoDimLeibniz K, inferInstance, inferInstance, K, inferInstance, inferInstance,
    symCharBimodule K K, isIrreducible_of_submodule_simple field_submodule_bot_or_top _,
    fun x m ↦ add_neg_cancel (x.1 • m), symCharBimodule_not_anti⟩

/-- Over any field `K`, there exists a nontrivial irreducible antisymmetric Leibniz bimodule that
is not symmetric. -/
theorem exists_irreducible_isAntisymmetric_of_field (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra K L)
      (M : Type u) (_ : AddCommGroup M) (_ : Module K M)
      (B : LeibnizBimodule K L M),
      B.IsIrreducible ∧ B.IsAntisymmetric ∧ ¬ B.IsSymmetric :=
  ⟨TwoDimLeibniz K, inferInstance, inferInstance, K, inferInstance, inferInstance,
    antiCharBimodule K K, isIrreducible_of_submodule_simple field_submodule_bot_or_top _,
    fun _ _ ↦ rfl, antiCharBimodule_not_sym⟩

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial irreducible symmetric
Leibniz bimodule that is not antisymmetric. -/
theorem exists_irreducible_isSymmetric (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra R L)
      (M : Type u) (_ : AddCommGroup M) (_ : Module R M)
      (B : LeibnizBimodule R L M),
      B.IsIrreducible ∧ B.IsSymmetric ∧ ¬ B.IsAntisymmetric := by
  obtain ⟨I, hI, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  have _ : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI.ne_top
  exact ⟨TwoDimLeibniz R, inferInstance, inferInstance, R ⧸ I, inferInstance, inferInstance,
    symCharBimodule R (R ⧸ I), isIrreducible_of_submodule_simple
      (quotient_isSimple_of_isMaximal hI) _, fun x m ↦ add_neg_cancel (x.1 • m),
    symCharBimodule_not_anti⟩

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial irreducible antisymmetric
Leibniz bimodule that is not symmetric. -/
theorem exists_irreducible_isAntisymmetric (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra R L)
      (M : Type u) (_ : AddCommGroup M) (_ : Module R M)
      (B : LeibnizBimodule R L M),
      B.IsIrreducible ∧ B.IsAntisymmetric ∧ ¬ B.IsSymmetric := by
  obtain ⟨I, hI, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  have _ : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI.ne_top
  exact ⟨TwoDimLeibniz R, inferInstance, inferInstance, R ⧸ I, inferInstance, inferInstance,
    antiCharBimodule R (R ⧸ I), isIrreducible_of_submodule_simple
      (quotient_isSimple_of_isMaximal hI) _, fun _ _ ↦ rfl, antiCharBimodule_not_sym⟩

/-- Over any nontrivial commutative ring `R`, the naive dual `(B.dualLeftStar, B.dualRightStar)`
of the adjoint representation of the 2-dimensional non-Lie left Leibniz algebra
(`e₁·e₁ = e₂`, `e₁·e₂ = e₂`, `e₂·_ = 0`) violates `ract_lie` and therefore does not define a
`LeibnizBimodule` on `Module.Dual R M`. -/
theorem exists_naiveDual_not_leibniz (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra R L)
      (M : Type u) (_ : AddCommGroup M) (_ : Module R M)
      (B : LeibnizBimodule R L M),
      (¬ ∀ (x y : L) (ξ : Module.Dual R M),
          B.dualRightStar.flip ξ ⁅x, y⁆ =
            B.dualRightStar.flip (B.dualRightStar.flip ξ x) y +
              B.dualLeftStar x (B.dualRightStar.flip ξ y)) ∧
      (¬ ∃ B' : LeibnizBimodule R L (Module.Dual R M),
          B'.lact = B.dualLeftStar ∧ B'.ract = B.dualRightStar.flip) := by
  let B := adjoint R (TwoDimLeibniz R)
  have hfail : ¬ ∀ (x y : TwoDimLeibniz R) (ξ : Module.Dual R (TwoDimLeibniz R)),
      B.dualRightStar.flip ξ ⁅x, y⁆ = B.dualRightStar.flip (B.dualRightStar.flip ξ x) y +
        B.dualLeftStar x (B.dualRightStar.flip ξ y) := by
    intro h; let e₁ : TwoDimLeibniz R := ((1 : R), (0 : R))
    have h0 := DFunLike.congr_fun (h e₁ e₁ (twoDimSnd R)) e₁
    simp only [B, LinearMap.flip_apply, LinearMap.add_apply, dualRightStar_apply,
      dualLeftStar_apply, adjoint_ract_apply, adjoint_lact_apply] at h0
    have hlhs : twoDimSnd R ⁅e₁, ⁅e₁, e₁⁆⁆ = 1 := by change (1 : R) * (0 + 1 * (1 + 0)) = 1; ring
    have hrhs : twoDimSnd R ⁅⁅e₁, e₁⁆, e₁⁆ = 0 := by change (0 : R) * (1 + 0) = 0; ring
    rw [hlhs, hrhs] at h0; simp only [neg_zero, add_zero, neg_eq_zero] at h0
    exact one_ne_zero h0
  exact ⟨TwoDimLeibniz R, inferInstance, inferInstance, TwoDimLeibniz R, inferInstance,
    inferInstance, B, hfail,
    fun ⟨B', hl, hr⟩ ↦ hfail fun x y ξ ↦ by simpa [hl, hr] using B'.ract_lie x y ξ⟩
end Witnesses

end LeibnizBimodule
