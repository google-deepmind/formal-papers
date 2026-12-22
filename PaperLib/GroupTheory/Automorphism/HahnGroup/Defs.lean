module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Data.DFinsupp.Defs
public import Mathlib.RingTheory.HahnSeries.Addition

/-!
# Hahn Products, Hahn Groups, and Valuation-Preserving Automorphisms

This module provides the foundational definitions and API for:
1. Multiplicative `Group` structures on `OrderMonoidIso α α` (`α ≃*o α`) and
   `OrderAddMonoidIso α α` (`α ≃+o α`) under composition (`mul f₁ f₂ := f₂.trans f₁`),
   together with canonical embeddings into `MulAut α`, `Multiplicative (AddAut α)`, and `α ≃o α`,
   plus the isomorphism
   `PaperLib.AddAut.unitsEndMulEquiv : (AddMonoid.End A)ˣ ≃* Multiplicative (AddAut A)`.
2. Dependent Hahn products `PaperLib.HahnProduct Γ A` over a partially ordered index set `Γ` with
   components `A γ`, consisting of dependent functions `f : ∀ γ, A γ` with partially well-ordered
   (`Set.IsPWO`) support, modeled as a `Subtype` with a `DFunLike` API, pointwise group structure,
   singleton embeddings `PaperLib.HahnProduct.single`, and identification with `HahnSeries` in the
   constant coefficient case (`PaperLib.HahnProduct.hahnSeriesAddEquiv`).
3. The canonical valuation `PaperLib.HahnProduct.val : PaperLib.HahnProduct Γ A → WithTop Γ` and
   nonzero valuation `PaperLib.HahnProduct.valUntop` when `Γ` is linearly ordered.
4. The Hahn sum subgroup `PaperLib.HahnProduct.hahnSumSubgroup Γ A` of finitely supported elements
   (isomorphic to `Π₀ γ, A γ` via `PaperLib.HahnProduct.hahnSumEquivDFinsupp`), Hahn groups
   `PaperLib.HahnProduct.IsHahnGroup G` (`PaperLib.HahnProduct.hahnSumSubgroup Γ A ≤ G`),
   valuation-preserving equivalences `PaperLib.HahnProduct.IsValPresEquiv`, the subgroup
   `PaperLib.HahnProduct.valAutSubgroup G` of valuation-preserving automorphisms, and the induced
   rank-automorphism homomorphism `PaperLib.HahnProduct.valAutRankHom`.
5. Concrete separating witnesses showing
   `PaperLib.HahnProduct.hahnSumSubgroup ℕ (fun _ ↦ ℤ) < ⊤`, nontriviality of
   `PaperLib.HahnProduct.valAutSubgroup`, and
   `PaperLib.HahnProduct.addSubgroup ℤ (fun _ ↦ ℤ) < ⊤`.

## Main declarations

- `PaperLib.OrderMonoidIso.instGroup`, `PaperLib.OrderMonoidIso.one_def`,
  `PaperLib.OrderMonoidIso.mul_def`, `PaperLib.OrderMonoidIso.inv_def`,
  `PaperLib.OrderMonoidIso.coe_one`, `PaperLib.OrderMonoidIso.coe_mul`,
  `PaperLib.OrderMonoidIso.coe_inv`, `PaperLib.OrderMonoidIso.one_apply`,
  `PaperLib.OrderMonoidIso.mul_apply`, `PaperLib.OrderMonoidIso.inv_apply`,
  `PaperLib.OrderMonoidIso.inv_apply_self`, `PaperLib.OrderMonoidIso.apply_inv_self`,
  `PaperLib.OrderMonoidIso.toMulEquivHom`, `PaperLib.OrderMonoidIso.toMulEquivHom_injective`,
  `PaperLib.OrderMonoidIso.toOrderIsoHom`, `PaperLib.OrderMonoidIso.toOrderIsoHom_injective`.
- `PaperLib.OrderAddMonoidIso.instGroup`, `PaperLib.OrderAddMonoidIso.one_def`,
  `PaperLib.OrderAddMonoidIso.mul_def`, `PaperLib.OrderAddMonoidIso.inv_def`,
  `PaperLib.OrderAddMonoidIso.coe_one`, `PaperLib.OrderAddMonoidIso.coe_mul`,
  `PaperLib.OrderAddMonoidIso.coe_inv`, `PaperLib.OrderAddMonoidIso.one_apply`,
  `PaperLib.OrderAddMonoidIso.mul_apply`, `PaperLib.OrderAddMonoidIso.inv_apply`,
  `PaperLib.OrderAddMonoidIso.inv_apply_self`, `PaperLib.OrderAddMonoidIso.apply_inv_self`,
  `PaperLib.OrderAddMonoidIso.toAddAutHom`, `PaperLib.OrderAddMonoidIso.toAddAutHom_injective`,
  `PaperLib.OrderAddMonoidIso.toOrderIsoHom`, `PaperLib.OrderAddMonoidIso.toOrderIsoHom_injective`.
- `PaperLib.AddAut.unitsEndMulEquiv`.
- `PaperLib.HahnProduct`, `PaperLib.HahnProduct.mk`, `PaperLib.HahnProduct.support`,
  `PaperLib.HahnProduct.single`, `PaperLib.HahnProduct.singleAddHom`,
  `PaperLib.HahnProduct.toPiHom`, `PaperLib.HahnProduct.addSubgroup`,
  `PaperLib.HahnProduct.addSubgroupEquiv`, `PaperLib.HahnProduct.hahnSeriesAddEquiv`.
- `PaperLib.HahnProduct.val`, `PaperLib.HahnProduct.valUntop`.
- `PaperLib.HahnProduct.hahnSumSubgroup`, `PaperLib.HahnProduct.hahnSumEquivDFinsupp`,
  `PaperLib.HahnProduct.IsHahnGroup`, `PaperLib.HahnProduct.IsHahnGroup.val_surjective`.
- `PaperLib.HahnProduct.IsValPresEquiv`, `PaperLib.HahnProduct.IsValPresEquiv.rankIso`,
  `PaperLib.HahnProduct.isValPresEquiv_rank_unique`,
  `PaperLib.HahnProduct.isValPresEquiv_iff_val_le_iff`, `PaperLib.HahnProduct.valAutSubgroup`,
  `PaperLib.HahnProduct.mem_valAutSubgroup_iff_val_le_iff`, `PaperLib.HahnProduct.valAutRankHom`,
  `PaperLib.HahnProduct.hahnSumSubgroup_lt_top_nat_int`,
  `PaperLib.HahnProduct.exists_ne_one_valAutRankHom_eq_one`,
  `PaperLib.HahnProduct.addSubgroup_lt_top_int_int`.

## References

- S. Kuhlmann, *Ordered Exponential Fields*, Fields Institute Monographs 12, AMS, 2000.
* Salma Kuhlmann, Michele Serra, *Automorphisms of valued Hahn groups*, arXiv:2302.06290 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped HahnSeries

/-! ### 1. Group structures on `OrderMonoidIso` and `OrderAddMonoidIso` -/

namespace OrderMonoidIso

section Group

variable {α : Type*} [Preorder α] [Mul α]

/-- Multiplicative group structure on self-isomorphisms of a preordered magma under
composition (`f₁ * f₂ := f₂.trans f₁`). -/
scoped instance instGroup : Group (α ≃*o α) where
  one := .refl α
  mul f₁ f₂ := f₂.trans f₁
  inv := .symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := _root_.OrderMonoidIso.ext f.symm_apply_apply

/-- Definitional characterization of `1 : α ≃*o α` as `OrderMonoidIso.refl α`. -/
theorem one_def : (1 : α ≃*o α) = .refl α := rfl

/-- Definitional characterization of `f₁ * f₂` on `α ≃*o α` as `f₂.trans f₁`. -/
theorem mul_def (f₁ f₂ : α ≃*o α) : f₁ * f₂ = f₂.trans f₁ := rfl

/-- Definitional characterization of `f⁻¹` on `α ≃*o α` as `f.symm`. -/
theorem inv_def (f : α ≃*o α) : f⁻¹ = f.symm := rfl

@[scoped simp]
theorem coe_one : ((1 : α ≃*o α) : α → α) = id := rfl

@[scoped simp]
theorem coe_mul (f₁ f₂ : α ≃*o α) : ((f₁ * f₂ : α ≃*o α) : α → α) = f₁ ∘ f₂ := rfl

@[scoped simp]
theorem coe_inv (f : α ≃*o α) : ((f⁻¹ : α ≃*o α) : α → α) = f.symm := rfl

/-- Evaluation of `1 : α ≃*o α` is the identity. -/
theorem one_apply (x : α) : (1 : α ≃*o α) x = x := rfl

/-- Evaluation of `f₁ * f₂` on `α ≃*o α` is `f₁ (f₂ x)`. -/
theorem mul_apply (f₁ f₂ : α ≃*o α) (x : α) : (f₁ * f₂) x = f₁ (f₂ x) := rfl

/-- Evaluation of `f⁻¹` on `α ≃*o α` is `f.symm x`. -/
theorem inv_apply (f : α ≃*o α) (x : α) : f⁻¹ x = f.symm x := rfl

/-- Applying `f⁻¹` after `f` returns the original element. -/
theorem inv_apply_self (f : α ≃*o α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

/-- Applying `f` after `f⁻¹` returns the original element. -/
theorem apply_inv_self (f : α ≃*o α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

/-- Canonical group homomorphism from `α ≃*o α` to `MulAut α`. -/
@[expose] def toMulEquivHom : (α ≃*o α) →* MulAut α where
  toFun f := f.toMulEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem toMulEquivHom_apply (f : α ≃*o α) : toMulEquivHom f = (f : MulAut α) := rfl

/-- `OrderMonoidIso.toMulEquivHom` is injective. -/
theorem toMulEquivHom_injective : Function.Injective (toMulEquivHom (α := α)) :=
  _root_.OrderMonoidIso.toMulEquiv_injective

/-- Canonical group homomorphism from `α ≃*o α` to `α ≃o α`. -/
@[expose] def toOrderIsoHom : (α ≃*o α) →* (α ≃o α) where
  toFun f := f.toOrderIso
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem toOrderIsoHom_apply (f : α ≃*o α) : toOrderIsoHom f = f.toOrderIso := rfl

/-- `OrderMonoidIso.toOrderIsoHom` is injective. -/
theorem toOrderIsoHom_injective : Function.Injective (toOrderIsoHom (α := α)) :=
  _root_.OrderMonoidIso.toOrderIso_injective

end Group

end OrderMonoidIso

namespace OrderAddMonoidIso

section Group

variable {α : Type*} [Preorder α] [Add α]

/-- Multiplicative group structure on self-isomorphisms of a preordered additive magma under
composition (`f₁ * f₂ := f₂.trans f₁`). -/
scoped instance instGroup : Group (α ≃+o α) where
  one := .refl α
  mul f₁ f₂ := f₂.trans f₁
  inv := .symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := _root_.OrderAddMonoidIso.ext f.symm_apply_apply

/-- Definitional characterization of `1 : α ≃+o α` as `OrderAddMonoidIso.refl α`. -/
theorem one_def : (1 : α ≃+o α) = .refl α := rfl

/-- Definitional characterization of `f₁ * f₂` on `α ≃+o α` as `f₂.trans f₁`. -/
theorem mul_def (f₁ f₂ : α ≃+o α) : f₁ * f₂ = f₂.trans f₁ := rfl

/-- Definitional characterization of `f⁻¹` on `α ≃+o α` as `f.symm`. -/
theorem inv_def (f : α ≃+o α) : f⁻¹ = f.symm := rfl

@[scoped simp]
theorem coe_one : ((1 : α ≃+o α) : α → α) = id := rfl

@[scoped simp]
theorem coe_mul (f₁ f₂ : α ≃+o α) : ((f₁ * f₂ : α ≃+o α) : α → α) = f₁ ∘ f₂ := rfl

@[scoped simp]
theorem coe_inv (f : α ≃+o α) : ((f⁻¹ : α ≃+o α) : α → α) = f.symm := rfl

/-- Evaluation of `1 : α ≃+o α` is the identity. -/
theorem one_apply (x : α) : (1 : α ≃+o α) x = x := rfl

/-- Evaluation of `f₁ * f₂` on `α ≃+o α` is `f₁ (f₂ x)`. -/
theorem mul_apply (f₁ f₂ : α ≃+o α) (x : α) : (f₁ * f₂) x = f₁ (f₂ x) := rfl

/-- Evaluation of `f⁻¹` on `α ≃+o α` is `f.symm x`. -/
theorem inv_apply (f : α ≃+o α) (x : α) : f⁻¹ x = f.symm x := rfl

/-- Applying `f⁻¹` after `f` returns the original element. -/
theorem inv_apply_self (f : α ≃+o α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

/-- Applying `f` after `f⁻¹` returns the original element. -/
theorem apply_inv_self (f : α ≃+o α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

/-- Canonical group homomorphism from `α ≃+o α` to `Multiplicative (AddAut α)`. -/
@[expose] def toAddAutHom : (α ≃+o α) →* Multiplicative (AddAut α) where
  toFun f := Multiplicative.ofAdd f.toAddEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem toAddAutHom_apply (f : α ≃+o α) :
    toAddAutHom f = Multiplicative.ofAdd (f : AddAut α) := rfl

/-- `OrderAddMonoidIso.toAddAutHom` is injective. -/
theorem toAddAutHom_injective : Function.Injective (toAddAutHom (α := α)) :=
  Multiplicative.ofAdd.injective.comp _root_.OrderAddMonoidIso.toAddEquiv_injective

/-- Canonical group homomorphism from `α ≃+o α` to `α ≃o α`. -/
@[expose] def toOrderIsoHom : (α ≃+o α) →* (α ≃o α) where
  toFun f := f.toOrderIso
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem toOrderIsoHom_apply (f : α ≃+o α) : toOrderIsoHom f = f.toOrderIso := rfl

/-- `OrderAddMonoidIso.toOrderIsoHom` is injective. -/
theorem toOrderIsoHom_injective : Function.Injective (toOrderIsoHom (α := α)) :=
  _root_.OrderAddMonoidIso.toOrderIso_injective

end Group

end OrderAddMonoidIso

namespace AddAut

/-- The group of units of `AddMonoid.End A` is multiplicatively isomorphic to
`Multiplicative (AddAut A)`. -/
@[expose] def unitsEndMulEquiv {A : Type*} [AddMonoid A] :
    (AddMonoid.End A)ˣ ≃* Multiplicative (AddAut A) where
  toFun u := Multiplicative.ofAdd
    { toFun := u.val
      invFun := u.inv
      left_inv := DFunLike.congr_fun u.inv_val
      right_inv := DFunLike.congr_fun u.val_inv
      map_add' := u.val.map_add }
  invFun e :=
    { val := e.toAdd.toAddMonoidHom
      inv := e.toAdd.symm.toAddMonoidHom
      val_inv := AddMonoidHom.ext e.toAdd.apply_symm_apply
      inv_val := AddMonoidHom.ext e.toAdd.symm_apply_apply }
  left_inv _ := Units.ext <| AddMonoidHom.ext fun _ ↦ rfl
  right_inv _ := Multiplicative.toAdd.injective <| AddEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := rfl

@[simp]
theorem unitsEndMulEquiv_apply {A : Type*} [AddMonoid A]
    (u : (AddMonoid.End A)ˣ) (a : A) :
    (unitsEndMulEquiv u).toAdd a = u.val a := rfl

@[simp]
theorem unitsEndMulEquiv_symm_apply {A : Type*} [AddMonoid A]
    (e : Multiplicative (AddAut A)) (a : A) :
    (unitsEndMulEquiv.symm e).val a = e.toAdd a := rfl

end AddAut

/-! ### 2. Hahn products -/

/-- The dependent Hahn product `HahnProduct Γ A` over a partially ordered index type `Γ` with
fibers `A γ`, consisting of dependent functions `f : ∀ γ, A γ` whose support `{γ | f γ ≠ 0}` is
partially well-ordered (`Set.IsPWO`). -/
@[expose] def HahnProduct (Γ : Type*) (A : Γ → Type*) [PartialOrder Γ] [∀ γ, Zero (A γ)] :
    Type _ :=
  { f : ∀ γ, A γ // Set.IsPWO { γ | f γ ≠ 0 } }

namespace HahnProduct

section Core

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, Zero (A γ)]

/-- `DFunLike` instance viewing a `HahnProduct Γ A` as a dependent function `∀ γ, A γ`. -/
instance instDFunLike : DFunLike (HahnProduct Γ A) Γ A where
  coe x := x.val
  coe_injective _ _ h := Subtype.ext h

/-- Two Hahn products are equal if they agree at every index `γ : Γ`. -/
@[ext]
theorem ext {x y : HahnProduct Γ A} (h : ∀ γ, x γ = y γ) : x = y :=
  DFunLike.ext x y h

/-- Inequality of Hahn products corresponds to differing at some index. -/
theorem ne_iff {x y : HahnProduct Γ A} : x ≠ y ↔ ∃ γ, x γ ≠ y γ :=
  DFunLike.ne_iff

/-- Construct a `HahnProduct` from a dependent function and a proof that its support is
partially well-ordered. -/
@[expose] def mk (f : ∀ γ, A γ) (hf : Set.IsPWO { γ | f γ ≠ 0 }) : HahnProduct Γ A :=
  ⟨f, hf⟩

@[simp]
theorem mk_apply (f : ∀ γ, A γ) (hf : Set.IsPWO { γ | f γ ≠ 0 }) (γ : Γ) :
    mk f hf γ = f γ := rfl

/-- The underlying dependent function of `HahnProduct.mk f hf` is `f`. -/
theorem coe_mk (f : ∀ γ, A γ) (hf : Set.IsPWO { γ | f γ ≠ 0 }) :
    ⇑(mk f hf) = f := rfl

/-- Coercion from `HahnProduct Γ A` to `∀ γ, A γ` is injective. -/
theorem coe_injective : Function.Injective (DFunLike.coe : HahnProduct Γ A → ∀ γ, A γ) :=
  DFunLike.coe_injective

/-- Equality of Hahn products is equivalent to equality of their underlying functions. -/
theorem coe_inj {x y : HahnProduct Γ A} : (x : ∀ γ, A γ) = y ↔ x = y :=
  coe_injective.eq_iff

/-- The support of a Hahn product `x : HahnProduct Γ A` is the set `{γ : Γ | x γ ≠ 0}`. -/
@[expose] def support (x : HahnProduct Γ A) : Set Γ :=
  { γ | x γ ≠ 0 }

/-- Definitional characterization of `HahnProduct.support` as `{γ | x γ ≠ 0}`. -/
theorem support_def (x : HahnProduct Γ A) : x.support = { γ | x γ ≠ 0 } := rfl

@[simp]
theorem mem_support (x : HahnProduct Γ A) (γ : Γ) : γ ∈ x.support ↔ x γ ≠ 0 :=
  Iff.rfl

@[simp]
theorem isPWO_support (x : HahnProduct Γ A) : x.support.IsPWO :=
  x.property

@[simp]
theorem isWF_support (x : HahnProduct Γ A) : x.support.IsWF :=
  x.isPWO_support.isWF

/-- Zero element of `HahnProduct Γ A`, with empty support. -/
instance instZero : Zero (HahnProduct Γ A) where
  zero := mk 0 (by simp)

/-- Default element `0` of `HahnProduct Γ A`. -/
instance instInhabited : Inhabited (HahnProduct Γ A) :=
  ⟨0⟩

/-- `HahnProduct Γ A` is a subsingleton if every fiber `A γ` is a subsingleton. -/
instance instSubsingleton [∀ γ, Subsingleton (A γ)] : Subsingleton (HahnProduct Γ A) :=
  ⟨fun _ _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩

/-- Underlying function of `0 : HahnProduct Γ A`. -/
theorem coe_zero : ⇑(0 : HahnProduct Γ A) = 0 := rfl

@[simp]
theorem zero_apply (γ : Γ) : (0 : HahnProduct Γ A) γ = 0 := rfl

/-- A Hahn product vanishes if and only if its underlying function is zero. -/
@[simp]
theorem coe_eq_zero_iff {x : HahnProduct Γ A} : (x : ∀ γ, A γ) = 0 ↔ x = 0 :=
  coe_injective.eq_iff' coe_zero

/-- If `x γ ≠ 0` at some index `γ`, then `x ≠ 0`. -/
theorem ne_zero_of_apply_ne_zero {x : HahnProduct Γ A} {γ : Γ} (h : x γ ≠ 0) : x ≠ 0 :=
  fun hx ↦ h (hx ▸ zero_apply γ)

@[simp]
theorem support_zero : (0 : HahnProduct Γ A).support = ∅ :=
  Set.ext fun γ ↦ by simp

@[simp]
theorem support_eq_empty_iff {x : HahnProduct Γ A} : x.support = ∅ ↔ x = 0 :=
  ⟨fun h ↦ ext fun γ ↦ by_contra fun hne ↦
    (Set.ext_iff.mp h γ).mp ((mem_support x γ).2 hne), fun h ↦ h ▸ support_zero⟩

@[simp]
theorem support_nonempty_iff {x : HahnProduct Γ A} : x.support.Nonempty ↔ x ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, Ne, support_eq_empty_iff]

/-- `single γ a` is the Hahn product taking value `a` at `γ` and `0` elsewhere. -/
@[expose] noncomputable def single (γ : Γ) : ZeroHom (A γ) (HahnProduct Γ A) where
  toFun a := mk (by classical exact Pi.single γ a)
    ((Set.isPWO_singleton γ).mono fun γ' hγ' ↦ by
      classical
      by_contra hne
      exact hγ' (Pi.single_eq_of_ne (M := A) hne a))
  map_zero' := by
    ext γ'
    classical
    simp

@[simp]
theorem single_apply_same (γ : Γ) (a : A γ) : single γ a γ = a := by
  classical
  exact Pi.single_eq_same (M := A) γ a

@[simp]
theorem single_apply_of_ne {γ γ' : Γ} (h : γ' ≠ γ) (a : A γ) : single γ a γ' = 0 := by
  classical
  exact Pi.single_eq_of_ne (M := A) h a

/-- Pointwise evaluation of `HahnProduct.single`. -/
theorem single_apply [DecidableEq Γ] (γ γ' : Γ) (a : A γ) :
    single γ a γ' = if h : γ = γ' then Eq.recOn h a else 0 := by
  rcases eq_or_ne γ γ' with rfl | hne
  · simp
  · simp [hne, hne.symm]

/-- `single γ 0` equals `0`. -/
theorem single_zero (γ : Γ) : single γ (0 : A γ) = 0 :=
  (single γ).map_zero

/-- `single γ` is injective. -/
theorem single_injective (γ : Γ) : Function.Injective (single γ : A γ → HahnProduct Γ A) :=
  fun a b hab ↦ by
    have h := DFunLike.congr_fun hab γ
    simpa only [single_apply_same] using h

/-- If `a ≠ 0`, then `single γ a ≠ 0`. -/
theorem single_ne_zero {γ : Γ} {a : A γ} (ha : a ≠ 0) : single γ a ≠ 0 :=
  fun h ↦ ha (single_injective γ (h.trans (single_zero γ).symm))

@[simp]
theorem single_eq_zero_iff {γ : Γ} {a : A γ} : single γ a = 0 ↔ a = 0 :=
  ⟨fun h ↦ single_injective γ (h.trans (single_zero γ).symm), fun h ↦ h ▸ single_zero γ⟩

@[simp]
theorem single_inj {γ : Γ} {a b : A γ} : single γ a = single γ b ↔ a = b :=
  (single_injective γ).eq_iff

@[simp]
theorem support_single_of_ne {γ : Γ} {a : A γ} (ha : a ≠ 0) :
    (single γ a).support = {γ} := by
  ext γ'
  rcases eq_or_ne γ' γ with rfl | hne
  · simp [ha]
  · simp [hne]

/-- The support of `single γ a` is contained in `{γ}`. -/
theorem support_single_subset {γ : Γ} {a : A γ} : (single γ a).support ⊆ {γ} := by
  intro γ' hγ'
  by_contra hne
  exact (mem_support _ _).mp hγ' (single_apply_of_ne hne a)

/-- `HahnProduct Γ A` is nontrivial whenever at least one component `A γ` is nontrivial. -/
theorem nontrivial_of_exists (h : ∃ γ, Nontrivial (A γ)) : Nontrivial (HahnProduct Γ A) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨a, b, hab⟩ := exists_pair_ne (A γ)
  exact ⟨⟨single γ a, single γ b, fun heq ↦ hab (single_injective γ heq)⟩⟩

/-- `HahnProduct Γ A` is nontrivial when `Γ` is nonempty and every fiber is nontrivial. -/
instance instNontrivial [Nonempty Γ] [∀ γ, Nontrivial (A γ)] : Nontrivial (HahnProduct Γ A) :=
  nontrivial_of_exists ⟨Classical.arbitrary Γ, inferInstance⟩

end Core

section AddZeroClass

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddZeroClass (A γ)]

/-- Pointwise addition on `HahnProduct Γ A`. -/
instance instAdd : Add (HahnProduct Γ A) where
  add x y := mk (⇑x + ⇑y) ((x.isPWO_support.union y.isPWO_support).mono fun γ hγ ↦ by
    by_contra h
    rw [Set.mem_union, mem_support, mem_support, not_or, not_not, not_not] at h
    exact hγ (by rw [Pi.add_apply, h.1, h.2, add_zero]))

/-- Underlying function of `x + y`. -/
theorem coe_add (x y : HahnProduct Γ A) : ⇑(x + y) = ⇑x + ⇑y := rfl

@[simp]
theorem add_apply (x y : HahnProduct Γ A) (γ : Γ) : (x + y) γ = x γ + y γ := rfl

/-- `AddZeroClass` structure on `HahnProduct Γ A`. -/
instance instAddZeroClass : AddZeroClass (HahnProduct Γ A) :=
  coe_injective.addZeroClass _ coe_zero coe_add

/-- The support of `x + y` is contained in `x.support ∪ y.support`. -/
theorem support_add_subset (x y : HahnProduct Γ A) :
    (x + y).support ⊆ x.support ∪ y.support := by
  intro γ hγ
  by_contra h
  rw [Set.mem_union, mem_support, mem_support, not_or, not_not, not_not] at h
  exact (mem_support _ _).mp hγ (by rw [add_apply, h.1, h.2, add_zero])

/-- `single γ` preserves addition. -/
@[simp]
theorem single_add (γ : Γ) (a b : A γ) : single γ (a + b) = single γ a + single γ b := by
  ext γ'
  rcases eq_or_ne γ' γ with rfl | hne <;> simp [*]

/-- `HahnProduct.single γ` as an `AddMonoidHom`. -/
@[expose, simps]
noncomputable def singleAddHom (γ : Γ) : A γ →+ HahnProduct Γ A where
  toFun := single γ
  map_zero' := single_zero γ
  map_add' := single_add γ

/-- The canonical injective embedding of `HahnProduct Γ A` into `∀ γ, A γ`. -/
@[expose] def toPiHom : HahnProduct Γ A →+ ∀ γ, A γ where
  toFun := DFunLike.coe
  map_zero' := coe_zero
  map_add' := coe_add

@[simp]
theorem toPiHom_apply (x : HahnProduct Γ A) : toPiHom x = x := rfl

/-- `HahnProduct.toPiHom` is injective. -/
theorem toPiHom_injective : Function.Injective (toPiHom (Γ := Γ) (A := A)) :=
  coe_injective

end AddZeroClass

section AddMonoid

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddMonoid (A γ)]

/-- Pointwise `ℕ`-scalar multiplication on `HahnProduct Γ A`. -/
instance instNatSMul : SMul ℕ (HahnProduct Γ A) where
  smul n x := mk (n • ⇑x) (x.isPWO_support.mono fun γ hγ ↦ by
    by_contra h
    rw [mem_support, not_not] at h
    exact hγ (by rw [Pi.smul_apply, h, smul_zero]))

/-- Underlying function of `n • x`. -/
theorem coe_nsmul (n : ℕ) (x : HahnProduct Γ A) : ⇑(n • x) = n • ⇑x := rfl

@[simp]
theorem nsmul_apply (n : ℕ) (x : HahnProduct Γ A) (γ : Γ) : (n • x) γ = n • x γ := rfl

/-- `AddMonoid` structure on `HahnProduct Γ A`. -/
instance instAddMonoid : AddMonoid (HahnProduct Γ A) :=
  fast_instance% coe_injective.addMonoid _ coe_zero coe_add fun _ _ ↦ coe_nsmul _ _

/-- Canonical additive monoid isomorphism between `HahnSeries Γ R` and the constant-fiber
Hahn product `HahnProduct Γ (fun _ ↦ R)`. -/
@[expose] def hahnSeriesAddEquiv {R : Type*} [AddMonoid R] :
    R⟦Γ⟧ ≃+ HahnProduct Γ (fun _ ↦ R) where
  toFun x := mk x.coeff x.isPWO_support
  invFun x := ⟨x, x.isPWO_support⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem hahnSeriesAddEquiv_apply {R : Type*} [AddMonoid R] (x : R⟦Γ⟧) (γ : Γ) :
    hahnSeriesAddEquiv x γ = x.coeff γ := rfl

@[simp]
theorem hahnSeriesAddEquiv_symm_coeff {R : Type*} [AddMonoid R]
    (x : HahnProduct Γ (fun _ ↦ R)) (γ : Γ) :
    (hahnSeriesAddEquiv.symm x).coeff γ = x γ := rfl

/-- `single γ` preserves `ℕ`-scalar multiplication. -/
theorem single_nsmul (γ : Γ) (n : ℕ) (a : A γ) : single γ (n • a) = n • single γ a := by
  rw [← singleAddHom_apply, map_nsmul, singleAddHom_apply]

end AddMonoid

section AddCommMonoid

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddCommMonoid (A γ)]

/-- `AddCommMonoid` structure on `HahnProduct Γ A`. -/
instance instAddCommMonoid : AddCommMonoid (HahnProduct Γ A) :=
  fast_instance% coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ ↦ coe_nsmul _ _

end AddCommMonoid

section AddGroup

section Instances

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddGroup (A γ)]

/-- Pointwise negation on `HahnProduct Γ A`. -/
instance instNeg : Neg (HahnProduct Γ A) where
  neg x := mk (-⇑x) (by
    have hsupp : { γ | (-⇑x) γ ≠ 0 } = x.support := Set.ext fun _ ↦ neg_ne_zero
    exact hsupp.symm ▸ x.isPWO_support)

/-- Pointwise subtraction on `HahnProduct Γ A`. -/
instance instSub : Sub (HahnProduct Γ A) where
  sub x y := mk (⇑x - ⇑y) ((x.isPWO_support.union y.isPWO_support).mono fun γ hγ ↦ by
    by_contra h
    rw [Set.mem_union, mem_support, mem_support, not_or, not_not, not_not] at h
    exact hγ (by rw [Pi.sub_apply, h.1, h.2, sub_zero]))

/-- Pointwise `ℤ`-scalar multiplication on `HahnProduct Γ A`. -/
instance instIntSMul : SMul ℤ (HahnProduct Γ A) where
  smul n x := mk (n • ⇑x) (x.isPWO_support.mono fun γ hγ ↦ by
    by_contra h
    rw [mem_support, not_not] at h
    exact hγ (by rw [Pi.smul_apply, h, smul_zero]))

/-- Underlying function of `-x`. -/
theorem coe_neg (x : HahnProduct Γ A) : ⇑(-x) = -⇑x := rfl

@[simp]
theorem neg_apply (x : HahnProduct Γ A) (γ : Γ) : (-x) γ = -x γ := rfl

/-- Underlying function of `x - y`. -/
theorem coe_sub (x y : HahnProduct Γ A) : ⇑(x - y) = ⇑x - ⇑y := rfl

@[simp]
theorem sub_apply (x y : HahnProduct Γ A) (γ : Γ) : (x - y) γ = x γ - y γ := rfl

/-- Underlying function of `n • x` for `n : ℤ`. -/
theorem coe_zsmul (n : ℤ) (x : HahnProduct Γ A) : ⇑(n • x) = n • ⇑x := rfl

@[simp]
theorem zsmul_apply (n : ℤ) (x : HahnProduct Γ A) (γ : Γ) : (n • x) γ = n • x γ := rfl

/-- `AddGroup` structure on `HahnProduct Γ A`. -/
instance instAddGroup : AddGroup (HahnProduct Γ A) :=
  fast_instance% coe_injective.addGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ coe_nsmul _ _) fun _ _ ↦ coe_zsmul _ _

@[simp]
theorem support_neg (x : HahnProduct Γ A) : (-x).support = x.support :=
  Set.ext fun _ ↦ neg_ne_zero

/-- The support of `x - y` is contained in `x.support ∪ y.support`. -/
theorem support_sub_subset (x y : HahnProduct Γ A) :
    (x - y).support ⊆ x.support ∪ y.support := by
  intro γ hγ
  by_contra h
  rw [Set.mem_union, mem_support, mem_support, not_or, not_not, not_not] at h
  exact (mem_support _ _).mp hγ (by rw [sub_apply, h.1, h.2, sub_zero])

@[simp]
theorem single_neg (γ : Γ) (a : A γ) : single γ (-a) = -single γ a :=
  (singleAddHom γ).map_neg a

@[simp]
theorem single_sub (γ : Γ) (a b : A γ) : single γ (a - b) = single γ a - single γ b :=
  (singleAddHom γ).map_sub a b

end Instances

/-- `HahnProduct Γ A` viewed as an additive subgroup of the full Cartesian product `∀ γ, A γ`. -/
@[expose] def addSubgroup (Γ : Type*) (A : Γ → Type*) [PartialOrder Γ] [∀ γ, AddGroup (A γ)] :
    AddSubgroup (∀ γ, A γ) where
  carrier := { f | Set.IsPWO { γ | f γ ≠ 0 } }
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).mono fun γ hγ ↦ by
    by_contra h
    have h1 : f γ = 0 := not_not.mp fun hf0 ↦ h (Set.mem_union_left _ hf0)
    have h2 : g γ = 0 := not_not.mp fun hg0 ↦ h (Set.mem_union_right _ hg0)
    exact hγ (by rw [Pi.add_apply, h1, h2, add_zero])
  neg_mem' {f} hf := by
    have hsupp : { γ | (-f) γ ≠ 0 } = { γ | f γ ≠ 0 } := Set.ext fun _ ↦ neg_ne_zero
    change Set.IsPWO { γ | (-f) γ ≠ 0 }
    rw [hsupp]
    exact hf

section AddSubgroupEquiv

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddGroup (A γ)]

@[simp, grind =]
theorem mem_addSubgroup_iff {f : ∀ γ, A γ} :
    f ∈ addSubgroup Γ A ↔ Set.IsPWO { γ | f γ ≠ 0 } := Iff.rfl

/-- Canonical additive isomorphism between `addSubgroup Γ A` and `HahnProduct Γ A`. -/
@[expose] def addSubgroupEquiv : addSubgroup Γ A ≃+ HahnProduct Γ A where
  toFun f := mk f.val f.property
  invFun x := ⟨x, x.isPWO_support⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem addSubgroupEquiv_apply (f : addSubgroup Γ A) (γ : Γ) :
    addSubgroupEquiv f γ = (f : ∀ γ, A γ) γ := rfl

@[simp]
theorem addSubgroupEquiv_symm_apply (x : HahnProduct Γ A) (γ : Γ) :
    (addSubgroupEquiv.symm x : ∀ γ, A γ) γ = x γ := rfl

/-- The image of `HahnProduct.toPiHom` lies inside `HahnProduct.addSubgroup Γ A`. -/
theorem toPiHom_mem_addSubgroup (x : HahnProduct Γ A) :
    (toPiHom x : ∀ γ, A γ) ∈ addSubgroup Γ A :=
  x.isPWO_support

/-- `single γ` preserves `ℤ`-scalar multiplication. -/
theorem single_zsmul (γ : Γ) (z : ℤ) (a : A γ) : single γ (z • a) = z • single γ a := by
  rw [← singleAddHom_apply, map_zsmul, singleAddHom_apply]

end AddSubgroupEquiv

end AddGroup

section AddCommGroup

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddCommGroup (A γ)]

/-- `AddCommGroup` structure on `HahnProduct Γ A`. -/
instance instAddCommGroup : AddCommGroup (HahnProduct Γ A) where
  add_comm _ _ := ext fun _ ↦ add_comm _ _

end AddCommGroup

/-! ### 3. Canonical valuation -/

section ValuationZero

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, Zero (A γ)]

/-- The canonical valuation `val x` on `HahnProduct Γ A`, sending `0` to `⊤` and any nonzero
element `x` to the minimum of its well-ordered support in `Γ`. -/
@[expose] noncomputable def val (x : HahnProduct Γ A) : WithTop Γ :=
  by classical exact if h : x = 0 then ⊤ else ↑(x.isWF_support.min (support_nonempty_iff.2 h))

/-- Definitional characterization of `HahnProduct.val`. -/
theorem val_def (x : HahnProduct Γ A) :
    x.val = by
      classical
      exact if h : x = 0 then ⊤ else ↑(x.isWF_support.min (support_nonempty_iff.2 h)) := rfl

@[simp]
theorem val_zero : (0 : HahnProduct Γ A).val = ⊤ := by
  classical
  exact dite_eq_left rfl

/-- Formula for `x.val` when `x ≠ 0`. -/
theorem val_of_ne_zero {x : HahnProduct Γ A} (hx : x ≠ 0) :
    x.val = ↑(x.isWF_support.min (support_nonempty_iff.2 hx)) := by
  classical
  exact dite_eq_right hx

@[simp]
theorem val_eq_top_iff {x : HahnProduct Γ A} : x.val = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [val_of_ne_zero hx, hx]

@[simp]
theorem val_lt_top_iff {x : HahnProduct Γ A} : x.val < ⊤ ↔ x ≠ 0 := by
  simp [lt_top_iff_ne_top]

/-- `x.val ≠ ⊤` if and only if `x ≠ 0`. -/
theorem val_ne_top_iff {x : HahnProduct Γ A} : x.val ≠ ⊤ ↔ x ≠ 0 :=
  val_eq_top_iff.not

/-- If `γ ∈ x.support` is a lower bound of `x.support`, then `x.val = γ`. -/
theorem val_eq_of_le {x : HahnProduct Γ A} {γ : Γ} (hγ : γ ∈ x.support)
    (hle : ∀ γ' ∈ x.support, γ ≤ γ') : x.val = γ := by
  rw [val_of_ne_zero (support_nonempty_iff.mp ⟨γ, hγ⟩), x.isWF_support.min_eq_of_le hγ hle]

/-- Every coefficient strictly below `x.val` is zero. -/
theorem apply_eq_zero_of_lt_val {x : HahnProduct Γ A} {γ : Γ}
    (hγ : (γ : WithTop Γ) < x.val) : x γ = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_apply γ
  · by_contra hne
    rw [val_of_ne_zero hx, WithTop.coe_lt_coe] at hγ
    exact x.isWF_support.not_lt_min (support_nonempty_iff.2 hx) ((mem_support x γ).2 hne) hγ

/-- If `x γ ≠ 0`, then `x.val ≤ γ`. -/
theorem val_le_of_apply_ne_zero {x : HahnProduct Γ A} {γ : Γ} (hγ : x γ ≠ 0) :
    x.val ≤ γ := by
  rw [val_of_ne_zero (ne_zero_of_apply_ne_zero hγ), WithTop.coe_le_coe]
  exact x.isWF_support.min_le _ ((mem_support x γ).2 hγ)

/-- `α ≤ x.val` if and only if `x` vanishes below `α`. -/
theorem le_val_iff_forall {x : HahnProduct Γ A} {α : WithTop Γ} :
    α ≤ x.val ↔ ∀ γ : Γ, (γ : WithTop Γ) < α → x γ = 0 where
  mp hα γ hγ := apply_eq_zero_of_lt_val (hγ.trans_le hα)
  mpr H := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · by_contra! hlt
      exact (mem_support x _).mp (x.isWF_support.min_mem (support_nonempty_iff.2 hx))
        (H _ (val_of_ne_zero hx ▸ hlt))

/-- `x.val < α` if and only if `x γ ≠ 0` for some `γ < α`. -/
theorem val_lt_iff_exists {x : HahnProduct Γ A} {α : WithTop Γ} :
    x.val < α ↔ ∃ γ : Γ, (γ : WithTop Γ) < α ∧ x γ ≠ 0 := by
  rw [← not_le, le_val_iff_forall]
  push Not
  rfl

@[simp]
theorem val_single {γ : Γ} {a : A γ} (ha : a ≠ 0) : (single γ a).val = γ :=
  val_eq_of_le (by simp [ha]) fun γ' hγ' ↦ (Set.eq_of_mem_singleton (support_single_subset hγ')).ge

/-- The valuation of `single γ a` is always at least `γ`. -/
theorem val_single_le (γ : Γ) (a : A γ) : (γ : WithTop Γ) ≤ (single γ a).val := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [val_single ha]

/-- For a nonzero element `x : HahnProduct Γ A`, `valUntop x hx : Γ` is the minimum of its
support. -/
@[expose] noncomputable def valUntop (x : HahnProduct Γ A) (hx : x ≠ 0) : Γ :=
  x.isWF_support.min (support_nonempty_iff.2 hx)

/-- Definitional characterization of `HahnProduct.valUntop`. -/
theorem valUntop_def (x : HahnProduct Γ A) (hx : x ≠ 0) :
    x.valUntop hx = x.isWF_support.min (support_nonempty_iff.2 hx) := rfl

/-- Coercing `x.valUntop hx` to `WithTop Γ` recovers `x.val`. -/
theorem coe_valUntop {x : HahnProduct Γ A} (hx : x ≠ 0) :
    (x.valUntop hx : WithTop Γ) = x.val :=
  (val_of_ne_zero hx).symm

/-- The coefficient of a nonzero Hahn product at `x.valUntop hx` is nonzero. -/
theorem apply_valUntop_ne_zero {x : HahnProduct Γ A} (hx : x ≠ 0) :
    x (x.valUntop hx) ≠ 0 :=
  (mem_support x _).mp (x.isWF_support.min_mem (support_nonempty_iff.2 hx))

/-- Every coefficient strictly below `x.valUntop hx` is zero. -/
theorem apply_eq_zero_of_lt_valUntop {x : HahnProduct Γ A} (hx : x ≠ 0) {γ : Γ}
    (hγ : γ < x.valUntop hx) : x γ = 0 :=
  apply_eq_zero_of_lt_val (by rwa [← coe_valUntop hx, WithTop.coe_lt_coe])

/-- If `x γ ≠ 0`, then `x.valUntop hx ≤ γ`. -/
theorem valUntop_le_of_apply_ne_zero {x : HahnProduct Γ A} (hx : x ≠ 0) {γ : Γ} (hγ : x γ ≠ 0) :
    x.valUntop hx ≤ γ :=
  WithTop.coe_le_coe.mp ((coe_valUntop hx).symm ▸ val_le_of_apply_ne_zero hγ)

/-- `valUntop` of a nonzero singleton `single γ a` equals `γ`. -/
theorem valUntop_single {γ : Γ} {a : A γ} (ha : a ≠ 0) :
    (single γ a).valUntop (single_ne_zero ha) = γ :=
  WithTop.coe_inj.mp ((coe_valUntop (single_ne_zero ha)).trans (val_single ha))

end ValuationZero

section ValuationAdd

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddZeroClass (A γ)]

/-- Ultrametric inequality for addition: `min x.val y.val ≤ (x + y).val`. -/
theorem min_val_le_val_add (x y : HahnProduct Γ A) : min x.val y.val ≤ (x + y).val := by
  rw [le_val_iff_forall]
  intro γ hγ
  simp only [lt_min_iff] at hγ
  rw [add_apply, apply_eq_zero_of_lt_val hγ.1, apply_eq_zero_of_lt_val hγ.2, add_zero]

/-- If `x.val < y.val`, then `(x + y).val = x.val`. -/
theorem val_add_eq_left {x y : HahnProduct Γ A} (hxy : x.val < y.val) :
    (x + y).val = x.val := by
  have hx : x ≠ 0 := val_lt_top_iff.mp (hxy.trans_le le_top)
  let γ := x.valUntop hx
  have hy0 : y γ = 0 := apply_eq_zero_of_lt_val (by rw [coe_valUntop hx]; exact hxy)
  have hxyγ : (x + y) γ ≠ 0 := by
    rw [add_apply, hy0, add_zero]
    exact apply_valUntop_ne_zero hx
  exact le_antisymm ((val_le_of_apply_ne_zero hxyγ).trans_eq (coe_valUntop hx))
    ((min_eq_left_of_lt hxy).symm ▸ min_val_le_val_add x y)

/-- If `y.val < x.val`, then `(x + y).val = y.val`. -/
theorem val_add_eq_right {x y : HahnProduct Γ A} (hyx : y.val < x.val) :
    (x + y).val = y.val := by
  have hy : y ≠ 0 := val_lt_top_iff.mp (hyx.trans_le le_top)
  let γ := y.valUntop hy
  have hx0 : x γ = 0 := apply_eq_zero_of_lt_val (by rw [coe_valUntop hy]; exact hyx)
  have hxyγ : (x + y) γ ≠ 0 := by
    rw [add_apply, hx0, zero_add]
    exact apply_valUntop_ne_zero hy
  exact le_antisymm ((val_le_of_apply_ne_zero hxyγ).trans_eq (coe_valUntop hy))
    ((min_eq_right_of_lt hyx).symm ▸ min_val_le_val_add x y)

/-- Strict-triangle equality for valuation: if `x.val ≠ y.val`, then
`(x + y).val = min x.val y.val`. -/
theorem val_add_eq_min_of_ne {x y : HahnProduct Γ A} (hxy : x.val ≠ y.val) :
    (x + y).val = min x.val y.val := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [val_add_eq_left hlt, min_eq_left_of_lt hlt]
  · rw [val_add_eq_right hgt, min_eq_right_of_lt hgt]

end ValuationAdd

section ValuationGroup

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddGroup (A γ)]

@[simp]
theorem val_neg (x : HahnProduct Γ A) : (-x).val = x.val := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    apply le_antisymm
    · rw [← coe_valUntop hx]
      exact val_le_of_apply_ne_zero (by
        rw [neg_apply, neg_ne_zero]
        exact apply_valUntop_ne_zero hx)
    · rw [← coe_valUntop hnx]
      exact val_le_of_apply_ne_zero (by
        have h := apply_valUntop_ne_zero hnx
        rwa [neg_apply, neg_ne_zero] at h)

/-- Ultrametric inequality for subtraction: `min x.val y.val ≤ (x - y).val`. -/
theorem min_val_le_val_sub (x y : HahnProduct Γ A) : min x.val y.val ≤ (x - y).val := by
  rw [sub_eq_add_neg, ← val_neg y]
  exact min_val_le_val_add x (-y)

end ValuationGroup

/-! ### 4. Hahn sums and Hahn groups -/

/-- The Hahn sum `hahnSumSubgroup Γ A` is the additive subgroup of `HahnProduct Γ A` consisting
of elements with finite support. -/
@[expose] def hahnSumSubgroup (Γ : Type*) (A : Γ → Type*) [PartialOrder Γ] [∀ γ, AddGroup (A γ)] :
    AddSubgroup (HahnProduct Γ A) where
  carrier := { x | x.support.Finite }
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset (support_add_subset x y)
  neg_mem' {x} hx := by simpa only [Set.mem_ofPred_eq, support_neg] using hx

section HahnSum

variable {Γ : Type*} {A : Γ → Type*} [PartialOrder Γ] [∀ γ, AddGroup (A γ)]

@[simp, grind =]
theorem mem_hahnSumSubgroup_iff {x : HahnProduct Γ A} :
    x ∈ hahnSumSubgroup Γ A ↔ x.support.Finite := Iff.rfl

/-- Every singleton `single γ a` belongs to `hahnSumSubgroup Γ A`. -/
theorem single_mem_hahnSumSubgroup (γ : Γ) (a : A γ) :
    single γ a ∈ hahnSumSubgroup Γ A :=
  (Set.finite_singleton γ).subset support_single_subset

/-- Additive isomorphism between the Hahn sum `hahnSumSubgroup Γ A` and `Π₀ γ, A γ`. -/
@[expose] noncomputable def hahnSumEquivDFinsupp : hahnSumSubgroup Γ A ≃+ Π₀ γ, A γ where
  toFun x :=
    { toFun := x.val
      support' := Trunc.mk ⟨x.property.toFinset.val, fun γ ↦ by
        by_cases h : (x : HahnProduct Γ A) γ = 0
        · exact Or.inr h
        · exact Or.inl (Finset.mem_val.mpr (x.property.mem_toFinset.2 ((mem_support _ _).2 h)))⟩ }
  invFun f := ⟨mk f f.finite_support.isPWO, f.finite_support⟩
  left_inv x := Subtype.ext (ext fun _ ↦ rfl)
  right_inv f := DFinsupp.ext fun _ ↦ rfl
  map_add' _ _ := DFinsupp.ext fun _ ↦ rfl

@[simp]
theorem hahnSumEquivDFinsupp_apply (x : hahnSumSubgroup Γ A) (γ : Γ) :
    hahnSumEquivDFinsupp x γ = (x : HahnProduct Γ A) γ := rfl

@[simp]
theorem hahnSumEquivDFinsupp_symm_apply (f : Π₀ γ, A γ) (γ : Γ) :
    ((hahnSumEquivDFinsupp (Γ := Γ) (A := A)).symm f : HahnProduct Γ A) γ = f γ := rfl

/-- An additive subgroup `G ≤ HahnProduct Γ A` is a *Hahn group* if it contains the Hahn sum
`hahnSumSubgroup Γ A`. -/
@[expose] def IsHahnGroup (G : AddSubgroup (HahnProduct Γ A)) : Prop :=
  hahnSumSubgroup Γ A ≤ G

@[simp, grind =]
theorem isHahnGroup_iff {G : AddSubgroup (HahnProduct Γ A)} :
    IsHahnGroup G ↔ hahnSumSubgroup Γ A ≤ G := Iff.rfl

/-- The Hahn sum `hahnSumSubgroup Γ A` is a Hahn group. -/
theorem isHahnGroup_hahnSumSubgroup : IsHahnGroup (hahnSumSubgroup Γ A) := le_rfl

/-- The full Hahn product `⊤ : AddSubgroup (HahnProduct Γ A)` is a Hahn group. -/
theorem isHahnGroup_top : IsHahnGroup (⊤ : AddSubgroup (HahnProduct Γ A)) := le_top

/-- Any Hahn group contains all singleton elements `single γ a`. -/
theorem IsHahnGroup.single_mem {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (γ : Γ) (a : A γ) : single γ a ∈ G :=
  hG (single_mem_hahnSumSubgroup γ a)

end HahnSum

section HahnGroupValuation

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddGroup (A γ)]

/-- On a Hahn group with nontrivial components, the canonical valuation `val` is surjective onto
`WithTop Γ`. -/
theorem IsHahnGroup.val_surjective [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    Function.Surjective (fun g : G ↦ (g : HahnProduct Γ A).val) := by
  intro α
  induction α using WithTop.recTopCoe with
  | top => exact ⟨0, by simp⟩
  | coe γ =>
    obtain ⟨a, ha⟩ := exists_ne (0 : A γ)
    exact ⟨⟨single γ a, hG.single_mem γ a⟩, by simp [val_single ha]⟩

/-- Every `γ : Γ` is attained as the valuation of a nonzero element in any Hahn group with
nontrivial components. -/
theorem IsHahnGroup.exists_val_eq [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) (γ : Γ) :
    ∃ g : G, (g : HahnProduct Γ A).val = γ :=
  hG.val_surjective γ

end HahnGroupValuation

/-! ### 5. Valuation-preserving equivalences and automorphisms -/

section ValPres

variable {Γ₁ Γ₂ Γ₃ : Type*} [LinearOrder Γ₁] [LinearOrder Γ₂] [LinearOrder Γ₃]
variable {A₁ : Γ₁ → Type*} {A₂ : Γ₂ → Type*} {A₃ : Γ₃ → Type*}
variable [∀ γ, AddGroup (A₁ γ)] [∀ γ, AddGroup (A₂ γ)] [∀ γ, AddGroup (A₃ γ)]
variable {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)} {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)}
variable {G₃ : AddSubgroup (HahnProduct Γ₃ A₃)}

/-- An additive isomorphism `ρ : G₁ ≃+ G₂` between subgroups of Hahn products is
*valuation-preserving* if there exists an order isomorphism `ρΓ : Γ₁ ≃o Γ₂` intertwining their
canonical valuations. -/
@[expose] def IsValPresEquiv (ρ : G₁ ≃+ G₂) : Prop :=
  ∃ ρΓ : Γ₁ ≃o Γ₂, ∀ g : G₁,
    WithTop.map ρΓ (g : HahnProduct Γ₁ A₁).val = ((ρ g : G₂) : HahnProduct Γ₂ A₂).val

/-- Unfolding characterization of `HahnProduct.IsValPresEquiv`. -/
theorem isValPresEquiv_iff (ρ : G₁ ≃+ G₂) :
    IsValPresEquiv ρ ↔
      ∃ ρΓ : Γ₁ ≃o Γ₂, ∀ g : G₁,
        WithTop.map ρΓ (g : HahnProduct Γ₁ A₁).val = ((ρ g : G₂) : HahnProduct Γ₂ A₂).val :=
  Iff.rfl

/-- The identity isomorphism is valuation-preserving. -/
theorem IsValPresEquiv.refl (G : AddSubgroup (HahnProduct Γ₁ A₁)) :
    IsValPresEquiv (AddEquiv.refl G) :=
  ⟨OrderIso.refl Γ₁, fun g ↦ by simp⟩

/-- The inverse of a valuation-preserving isomorphism is valuation-preserving. -/
theorem IsValPresEquiv.symm {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) :
    IsValPresEquiv ρ.symm := by
  obtain ⟨ρΓ, h⟩ := hρ
  refine ⟨ρΓ.symm, fun g ↦ ?_⟩
  have hg := congr_arg (WithTop.map ρΓ.symm) (h (ρ.symm g))
  have hcomp : (ρΓ.symm ∘ ρΓ) = id := funext ρΓ.symm_apply_apply
  rw [WithTop.map_map, hcomp, WithTop.map_id, id_eq, ρ.apply_symm_apply] at hg
  exact hg.symm

/-- The composition of two valuation-preserving isomorphisms is valuation-preserving. -/
theorem IsValPresEquiv.trans {ρ₁ : G₁ ≃+ G₂} {ρ₂ : G₂ ≃+ G₃}
    (h₁ : IsValPresEquiv ρ₁) (h₂ : IsValPresEquiv ρ₂) :
    IsValPresEquiv (ρ₁.trans ρ₂) := by
  obtain ⟨ρΓ₁, hρ₁⟩ := h₁
  obtain ⟨ρΓ₂, hρ₂⟩ := h₂
  refine ⟨ρΓ₁.trans ρΓ₂, fun g ↦ ?_⟩
  change WithTop.map (ρΓ₂ ∘ ρΓ₁) (g : HahnProduct Γ₁ A₁).val =
    ((ρ₂ (ρ₁ g) : G₃) : HahnProduct Γ₃ A₃).val
  rw [← WithTop.map_map, hρ₁ g, hρ₂ (ρ₁ g)]

/-- The rank order isomorphism witnessing a valuation-preserving isomorphism `ρ` out of a Hahn
group with nontrivial components is unique. -/
theorem isValPresEquiv_rank_unique [∀ γ, Nontrivial (A₁ γ)] (hG₁ : IsHahnGroup G₁)
    {ρ : G₁ ≃+ G₂} {ρΓ₁ ρΓ₂ : Γ₁ ≃o Γ₂}
    (h₁ : ∀ g : G₁,
      WithTop.map ρΓ₁ (g : HahnProduct Γ₁ A₁).val = ((ρ g : G₂) : HahnProduct Γ₂ A₂).val)
    (h₂ : ∀ g : G₁,
      WithTop.map ρΓ₂ (g : HahnProduct Γ₁ A₁).val = ((ρ g : G₂) : HahnProduct Γ₂ A₂).val) :
    ρΓ₁ = ρΓ₂ := by
  ext γ
  obtain ⟨g, hg⟩ := hG₁.exists_val_eq γ
  have heq : (ρΓ₁ γ : WithTop Γ₂) = (ρΓ₂ γ : WithTop Γ₂) := by
    calc (ρΓ₁ γ : WithTop Γ₂) = WithTop.map ρΓ₁ (g : HahnProduct Γ₁ A₁).val := by
          rw [hg, WithTop.map_coe]
      _ = ((ρ g : G₂) : HahnProduct Γ₂ A₂).val := h₁ g
      _ = WithTop.map ρΓ₂ (g : HahnProduct Γ₁ A₁).val := (h₂ g).symm
      _ = (ρΓ₂ γ : WithTop Γ₂) := by rw [hg, WithTop.map_coe]
  exact WithTop.coe_inj.mp heq

/-- An order isomorphism `Γ₁ ≃o Γ₂` witnessing `IsValPresEquiv ρ`. -/
noncomputable def IsValPresEquiv.rankIso {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) : Γ₁ ≃o Γ₂ :=
  Classical.choose hρ

/-- Specification of `IsValPresEquiv.rankIso`: it intertwines valuations along `ρ`. -/
theorem IsValPresEquiv.rankIso_spec {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) (g : G₁) :
    WithTop.map hρ.rankIso (g : HahnProduct Γ₁ A₁).val = ((ρ g : G₂) : HahnProduct Γ₂ A₂).val :=
  Classical.choose_spec hρ g

/-- Uniqueness of `IsValPresEquiv.rankIso` when `G₁` is a Hahn group with nontrivial
components. -/
theorem IsValPresEquiv.rankIso_eq [∀ γ, Nontrivial (A₁ γ)] (hG₁ : IsHahnGroup G₁)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) {τ : Γ₁ ≃o Γ₂}
    (hτ : ∀ g : G₁,
      WithTop.map τ (g : HahnProduct Γ₁ A₁).val = ((ρ g : G₂) : HahnProduct Γ₂ A₂).val) :
    hρ.rankIso = τ :=
  isValPresEquiv_rank_unique hG₁ hρ.rankIso_spec hτ

/-- The rank isomorphism induced by the identity is `OrderIso.refl`. -/
theorem IsValPresEquiv.rankIso_refl [∀ γ, Nontrivial (A₁ γ)] (hG₁ : IsHahnGroup G₁) :
    (IsValPresEquiv.refl G₁).rankIso = OrderIso.refl Γ₁ :=
  (IsValPresEquiv.refl G₁).rankIso_eq hG₁ fun g ↦ by simp

/-- The rank isomorphism induced by `ρ.symm` is `hρ.rankIso.symm`. -/
theorem IsValPresEquiv.rankIso_symm
    [∀ γ, Nontrivial (A₂ γ)] (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) :
    hρ.symm.rankIso = hρ.rankIso.symm := by
  refine hρ.symm.rankIso_eq hG₂ fun g ↦ ?_
  have hg := congr_arg (WithTop.map hρ.rankIso.symm) (hρ.rankIso_spec (ρ.symm g))
  have hcomp : (hρ.rankIso.symm ∘ hρ.rankIso) = id := funext hρ.rankIso.symm_apply_apply
  rw [WithTop.map_map, hcomp, WithTop.map_id, id_eq, ρ.apply_symm_apply] at hg
  exact hg.symm

/-- The rank isomorphism induced by `ρ₁.trans ρ₂` is `h₁.rankIso.trans h₂.rankIso`. -/
theorem IsValPresEquiv.rankIso_trans [∀ γ, Nontrivial (A₁ γ)] (hG₁ : IsHahnGroup G₁)
    {ρ₁ : G₁ ≃+ G₂} {ρ₂ : G₂ ≃+ G₃}
    (h₁ : IsValPresEquiv ρ₁) (h₂ : IsValPresEquiv ρ₂) :
    (h₁.trans h₂).rankIso = h₁.rankIso.trans h₂.rankIso := by
  refine (h₁.trans h₂).rankIso_eq hG₁ fun g ↦ ?_
  change WithTop.map (h₂.rankIso ∘ h₁.rankIso) (g : HahnProduct Γ₁ A₁).val =
    ((ρ₂ (ρ₁ g) : G₃) : HahnProduct Γ₃ A₃).val
  rw [← WithTop.map_map, h₁.rankIso_spec g, h₂.rankIso_spec (ρ₁ g)]

private noncomputable def rankMapOfValLE
    [∀ γ, Nontrivial (A₁ γ)] (hG₁ : IsHahnGroup G₁) (ρ : G₁ ≃+ G₂) : Γ₁ → Γ₂ :=
  fun γ ↦
    let g := Classical.choose (hG₁.exists_val_eq γ)
    have hg : (g : HahnProduct Γ₁ A₁).val = γ := Classical.choose_spec (hG₁.exists_val_eq γ)
    have hne : g ≠ 0 := by
      intro h0
      rw [h0, ZeroMemClass.coe_zero] at hg
      exact WithTop.top_ne_coe (val_zero.symm.trans hg)
    have hρne : ((ρ g : G₂) : HahnProduct Γ₂ A₂) ≠ 0 := by
      intro h0
      exact hne ((EmbeddingLike.map_eq_zero_iff (f := ρ)).mp (ZeroMemClass.coe_eq_zero.mp h0))
    ((ρ g : G₂) : HahnProduct Γ₂ A₂).valUntop hρne

private theorem coe_rankMapOfValLE_eq
    [∀ γ, Nontrivial (A₁ γ)] (hG₁ : IsHahnGroup G₁) (ρ : G₁ ≃+ G₂)
    (hmono : ∀ x y : G₁,
      (x : HahnProduct Γ₁ A₁).val ≤ (y : HahnProduct Γ₁ A₁).val ↔
        ((ρ x : G₂) : HahnProduct Γ₂ A₂).val ≤ ((ρ y : G₂) : HahnProduct Γ₂ A₂).val)
    {x : G₁} {γ : Γ₁} (hx : (x : HahnProduct Γ₁ A₁).val = γ) :
    ((rankMapOfValLE hG₁ ρ γ : Γ₂) : WithTop Γ₂) = ((ρ x : G₂) : HahnProduct Γ₂ A₂).val := by
  dsimp only [rankMapOfValLE]
  let g := Classical.choose (hG₁.exists_val_eq γ)
  have hg : (g : HahnProduct Γ₁ A₁).val = γ := Classical.choose_spec (hG₁.exists_val_eq γ)
  have hgx : (g : HahnProduct Γ₁ A₁).val = (x : HahnProduct Γ₁ A₁).val := hg.trans hx.symm
  have hle₁ : ((ρ g : G₂) : HahnProduct Γ₂ A₂).val ≤ ((ρ x : G₂) : HahnProduct Γ₂ A₂).val :=
    (hmono g x).mp hgx.le
  have hle₂ : ((ρ x : G₂) : HahnProduct Γ₂ A₂).val ≤ ((ρ g : G₂) : HahnProduct Γ₂ A₂).val :=
    (hmono x g).mp hgx.symm.le
  exact (coe_valUntop _).trans (le_antisymm hle₁ hle₂)

/-- An additive isomorphism `ρ : G₁ ≃+ G₂` between Hahn groups with nontrivial components is
valuation-preserving if and only if it preserves and reflects the valuation preorder
`x.1.val ≤ y.1.val`. -/
theorem isValPresEquiv_iff_val_le_iff
    [∀ γ, Nontrivial (A₁ γ)] [∀ γ, Nontrivial (A₂ γ)]
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂) (ρ : G₁ ≃+ G₂) :
    IsValPresEquiv ρ ↔
      ∀ x y : G₁,
        (x : HahnProduct Γ₁ A₁).val ≤ (y : HahnProduct Γ₁ A₁).val ↔
          ((ρ x : G₂) : HahnProduct Γ₂ A₂).val ≤ ((ρ y : G₂) : HahnProduct Γ₂ A₂).val := by
  constructor
  · rintro ⟨ρΓ, hρ⟩ x y
    rw [← hρ x, ← hρ y]
    exact (WithTop.map_le_map_iff ρΓ fun {_ _} ↦ ρΓ.map_rel_iff).symm
  · intro hmono
    have hmono' : ∀ x y : G₂,
        (x : HahnProduct Γ₂ A₂).val ≤ (y : HahnProduct Γ₂ A₂).val ↔
          ((ρ.symm x : G₁) : HahnProduct Γ₁ A₁).val ≤
            ((ρ.symm y : G₁) : HahnProduct Γ₁ A₁).val := by
      intro x y
      have h := hmono (ρ.symm x) (ρ.symm y)
      simpa only [ρ.apply_symm_apply] using h.symm
    let f := rankMapOfValLE hG₁ ρ
    let g := rankMapOfValLE hG₂ ρ.symm
    have hmap_f : ∀ x : G₁,
        WithTop.map f (x : HahnProduct Γ₁ A₁).val = ((ρ x : G₂) : HahnProduct Γ₂ A₂).val := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hx' : (x : HahnProduct Γ₁ A₁) ≠ 0 := mt ZeroMemClass.coe_eq_zero.mp hx
        let γ := (x : HahnProduct Γ₁ A₁).valUntop hx'
        have hγ : (x : HahnProduct Γ₁ A₁).val = γ := (coe_valUntop hx').symm
        rw [hγ, WithTop.map_coe]
        exact coe_rankMapOfValLE_eq hG₁ ρ hmono hγ
    have hmap_g : ∀ y : G₂,
        WithTop.map g (y : HahnProduct Γ₂ A₂).val =
          ((ρ.symm y : G₁) : HahnProduct Γ₁ A₁).val := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · have hy' : (y : HahnProduct Γ₂ A₂) ≠ 0 := mt ZeroMemClass.coe_eq_zero.mp hy
        let γ := (y : HahnProduct Γ₂ A₂).valUntop hy'
        have hγ : (y : HahnProduct Γ₂ A₂).val = γ := (coe_valUntop hy').symm
        rw [hγ, WithTop.map_coe]
        exact coe_rankMapOfValLE_eq hG₂ ρ.symm hmono' hγ
    refine ⟨{
      toFun := f
      invFun := g
      left_inv := fun γ ↦ by
        obtain ⟨x, hx⟩ := hG₁.exists_val_eq γ
        have h1 : (g (f γ) : WithTop Γ₁) = (γ : WithTop Γ₁) := by
          calc (g (f γ) : WithTop Γ₁) =
                WithTop.map g (WithTop.map f (x : HahnProduct Γ₁ A₁).val) := by
                  rw [hx, WithTop.map_coe, WithTop.map_coe]
            _ = WithTop.map g ((ρ x : G₂) : HahnProduct Γ₂ A₂).val := by rw [hmap_f x]
            _ = ((ρ.symm (ρ x) : G₁) : HahnProduct Γ₁ A₁).val := hmap_g (ρ x)
            _ = γ := by rw [ρ.symm_apply_apply, hx]
        exact WithTop.coe_inj.mp h1
      right_inv := fun γ ↦ by
        obtain ⟨y, hy⟩ := hG₂.exists_val_eq γ
        have h1 : (f (g γ) : WithTop Γ₂) = (γ : WithTop Γ₂) := by
          calc (f (g γ) : WithTop Γ₂) =
                WithTop.map f (WithTop.map g (y : HahnProduct Γ₂ A₂).val) := by
                  rw [hy, WithTop.map_coe, WithTop.map_coe]
            _ = WithTop.map f ((ρ.symm y : G₁) : HahnProduct Γ₁ A₁).val := by rw [hmap_g y]
            _ = ((ρ (ρ.symm y) : G₂) : HahnProduct Γ₂ A₂).val := hmap_f (ρ.symm y)
            _ = γ := by rw [ρ.apply_symm_apply, hy]
        exact WithTop.coe_inj.mp h1
      map_rel_iff' := fun {a b} ↦ by
        change f a ≤ f b ↔ a ≤ b
        obtain ⟨xa, hxa⟩ := hG₁.exists_val_eq a
        obtain ⟨xb, hxb⟩ := hG₁.exists_val_eq b
        have hfa : (f a : WithTop Γ₂) = ((ρ xa : G₂) : HahnProduct Γ₂ A₂).val := by
          rw [← WithTop.map_coe f a, ← hxa, hmap_f xa]
        have hfb : (f b : WithTop Γ₂) = ((ρ xb : G₂) : HahnProduct Γ₂ A₂).val := by
          rw [← WithTop.map_coe f b, ← hxb, hmap_f xb]
        rw [← WithTop.coe_le_coe, hfa, hfb, ← hmono xa xb, hxa, hxb, WithTop.coe_le_coe]
    }, hmap_f⟩

end ValPres

section ValAut

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddGroup (A γ)]

/-- The subgroup `valAutSubgroup G` of `Multiplicative (AddAut G)` consisting of
valuation-preserving automorphisms of `G`. -/
@[expose] def valAutSubgroup (G : AddSubgroup (HahnProduct Γ A)) :
    Subgroup (Multiplicative (AddAut G)) where
  carrier := { σ | IsValPresEquiv σ.toAdd }
  one_mem' := IsValPresEquiv.refl G
  mul_mem' {_ _} h₁ h₂ := IsValPresEquiv.trans h₂ h₁
  inv_mem' {_} h := IsValPresEquiv.symm h

@[simp, grind =]
theorem mem_valAutSubgroup_iff {G : AddSubgroup (HahnProduct Γ A)}
    {σ : Multiplicative (AddAut G)} :
    σ ∈ valAutSubgroup G ↔ IsValPresEquiv σ.toAdd := Iff.rfl

/-- Characterization of `σ ∈ valAutSubgroup G` on a Hahn group with nontrivial components via
preservation of the valuation preorder `x.1.val ≤ y.1.val`. -/
theorem mem_valAutSubgroup_iff_val_le_iff [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (σ : Multiplicative (AddAut G)) :
    σ ∈ valAutSubgroup G ↔
      ∀ x y : G,
        (x : HahnProduct Γ A).val ≤ (y : HahnProduct Γ A).val ↔
          ((σ x : G) : HahnProduct Γ A).val ≤ ((σ y : G) : HahnProduct Γ A).val :=
  isValPresEquiv_iff_val_le_iff hG hG σ.toAdd

/-- For a Hahn group `G` with nontrivial components, the canonical homomorphism
`valAutSubgroup G →* (Γ ≃o Γ)` sending a valuation-preserving automorphism to the induced order
automorphism of `Γ`. -/
noncomputable def valAutRankHom [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    valAutSubgroup G →* (Γ ≃o Γ) where
  toFun σ := σ.property.rankIso
  map_one' := by
    refine IsValPresEquiv.rankIso_eq hG _ fun g ↦ ?_
    change WithTop.map (OrderIso.refl Γ) (g : HahnProduct Γ A).val = (g : HahnProduct Γ A).val
    simp
  map_mul' σ₁ σ₂ := by
    refine IsValPresEquiv.rankIso_eq hG _ fun g ↦ ?_
    change WithTop.map ((σ₂.property.rankIso).trans (σ₁.property.rankIso))
      (g : HahnProduct Γ A).val =
      ((σ₁.val.toAdd (σ₂.val.toAdd g) : G) : HahnProduct Γ A).val
    change WithTop.map (σ₁.property.rankIso ∘ σ₂.property.rankIso) (g : HahnProduct Γ A).val = _
    rw [← WithTop.map_map, σ₂.property.rankIso_spec g, σ₁.property.rankIso_spec (σ₂.val.toAdd g)]

/-- `valAutRankHom hG σ` intertwines the canonical valuation with the action of `σ`. -/
theorem valAutRankHom_spec [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (σ : valAutSubgroup G) (g : G) :
    WithTop.map (valAutRankHom hG σ) (g : HahnProduct Γ A).val =
      ((σ.val g : G) : HahnProduct Γ A).val :=
  σ.property.rankIso_spec g

/-- Uniqueness of the induced rank automorphism `valAutRankHom hG σ`. -/
theorem valAutRankHom_eq [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (σ : valAutSubgroup G) {τ : Γ ≃o Γ}
    (hτ : ∀ g : G,
      WithTop.map τ (g : HahnProduct Γ A).val = ((σ.val g : G) : HahnProduct Γ A).val) :
    valAutRankHom hG σ = τ :=
  σ.property.rankIso_eq hG hτ

/-- Value of `valAutRankHom hG σ` at `γ : Γ` evaluated on any nonzero singleton at `γ`. -/
theorem valAutRankHom_single [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (σ : valAutSubgroup G) {γ : Γ} {a : A γ} (ha : a ≠ 0) :
    (valAutRankHom hG σ γ : WithTop Γ) =
      ((σ.val ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A).val := by
  have h := valAutRankHom_spec hG σ ⟨single γ a, hG.single_mem γ a⟩
  simpa only [val_single ha, WithTop.map_coe] using h

end ValAut

/-! ### 6. Concrete separating witnesses -/

section Witnesses

/-- Constant-`1` series in `HahnProduct ℕ (fun _ ↦ ℤ)`, which has infinite support and hence lies
outside `hahnSumSubgroup ℕ (fun _ ↦ ℤ)`. -/
private def natIntConstOne : HahnProduct ℕ (fun _ ↦ ℤ) :=
  mk (fun _ ↦ 1) (Set.IsPWO.of_linearOrder _)

/-- `natIntConstOne` does not belong to `hahnSumSubgroup ℕ (fun _ ↦ ℤ)`. -/
private theorem natIntConstOne_notMem_hahnSumSubgroup :
    natIntConstOne ∉ hahnSumSubgroup ℕ (fun _ ↦ ℤ) := by
  rw [mem_hahnSumSubgroup_iff]
  have hsupp : natIntConstOne.support = Set.univ := Set.ext fun _ ↦ by simp [natIntConstOne]
  rw [hsupp]
  exact Set.infinite_univ

/-- The Hahn sum `hahnSumSubgroup ℕ (fun _ ↦ ℤ)` is strictly contained in the full Hahn product. -/
theorem hahnSumSubgroup_lt_top_nat_int :
    hahnSumSubgroup ℕ (fun _ ↦ ℤ) < ⊤ := by
  refine lt_of_le_of_ne le_top ?_
  intro h
  have hmem : natIntConstOne ∈ hahnSumSubgroup ℕ (fun _ ↦ ℤ) := by
    rw [h]
    exact trivial
  exact natIntConstOne_notMem_hahnSumSubgroup hmem

/-- Sign-inversion automorphism on `⊤ : AddSubgroup (HahnProduct ℕ (fun _ ↦ ℤ))`. -/
private def negValAutMem :
    Multiplicative (AddAut (⊤ : AddSubgroup (HahnProduct ℕ (fun _ ↦ ℤ)))) :=
  Multiplicative.ofAdd
    { toFun := fun x ↦ -x
      invFun := fun x ↦ -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add }

/-- There exists a nontrivial element of `valAutSubgroup ⊤` inducing `1` on `ℕ`. -/
theorem exists_ne_one_valAutRankHom_eq_one :
    ∃ σ : valAutSubgroup (⊤ : AddSubgroup (HahnProduct ℕ (fun _ ↦ ℤ))),
      (σ : Multiplicative (AddAut (⊤ : AddSubgroup (HahnProduct ℕ (fun _ ↦ ℤ))))) ≠ 1 ∧
        valAutRankHom isHahnGroup_top σ = 1 := by
  refine ⟨⟨negValAutMem, ⟨OrderIso.refl ℕ, fun g ↦ by simp [negValAutMem]⟩⟩, ?_, ?_⟩
  · intro h
    have h1 := DFunLike.congr_fun (congr_arg Multiplicative.toAdd h) ⟨natIntConstOne, trivial⟩
    have h2 : ((-natIntConstOne : HahnProduct ℕ (fun _ ↦ ℤ)) 0) = natIntConstOne 0 := by
      simpa [negValAutMem] using congr_arg
        (fun g : (⊤ : AddSubgroup (HahnProduct ℕ (fun _ ↦ ℤ))) ↦ (g : HahnProduct ℕ (fun _ ↦ ℤ)) 0)
        h1
    change -(1 : ℤ) = (1 : ℤ) at h2
    omega
  · refine valAutRankHom_eq isHahnGroup_top _ fun g ↦ ?_
    simp [negValAutMem]

/-- `Set.univ : Set ℤ` is not partially well-ordered because `fun n : ℕ ↦ -(n : ℤ)` is strictly
decreasing. -/
private theorem not_isPWO_univ_int : ¬ (Set.univ : Set ℤ).IsPWO := by
  intro h
  have hwf : (Set.univ : Set ℤ).IsWF := h.isWF
  rw [Set.isWF_iff_no_descending_seq] at hwf
  exact hwf (fun n ↦ -(n : ℤ)) (fun m n hmn ↦ by dsimp only; omega) fun _ ↦ Set.mem_univ _

/-- `addSubgroup ℤ (fun _ ↦ ℤ)` is strictly smaller than `⊤ : AddSubgroup (ℤ → ℤ)`. -/
theorem addSubgroup_lt_top_int_int :
    addSubgroup ℤ (fun _ ↦ ℤ) < ⊤ := by
  refine lt_of_le_of_ne le_top ?_
  intro h
  have hmem : (fun _ : ℤ ↦ (1 : ℤ)) ∈ addSubgroup ℤ (fun _ ↦ ℤ) := by
    rw [h]
    exact trivial
  rw [mem_addSubgroup_iff, show { γ : ℤ | (fun _ : ℤ ↦ (1 : ℤ)) γ ≠ 0 } = Set.univ from
    Set.ext fun _ ↦ by simp] at hmem
  exact not_isPWO_univ_int hmem

end Witnesses

end HahnProduct

end PaperLib
