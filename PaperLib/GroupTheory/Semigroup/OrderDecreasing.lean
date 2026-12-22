/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.OrderTransformation

/-!
# Order-Decreasing, Order-Reversing, and Catalan Transformation Semigroups

This module develops the order-decreasing transformation monoid `Semigroup.orderDecreasing X`,
the Catalan monoid `Semigroup.catalanMonoid X` (order-decreasing and order-preserving
transformations), and the order-reversing set `Semigroup.orderReversing X` on preordered,
partially ordered, and finite linearly ordered types `X`. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

- `Semigroup.orderDecreasing`, `Semigroup.orderDecreasingFun`,
  `Semigroup.orderDecreasingMulOppositeEquiv`, `OrderIso.orderDecreasingMulEquiv`:
  order-decreasing transformation monoids in diagram and composition order, their opposite
  equivalence, and transport along order isomorphisms.
- `Semigroup.orderReversing`: the set of order-reversing (antitone) transformations in
  `(Function.End X)ᵐᵒᵖ`.
- `Semigroup.catalanMonoid`, `Semigroup.catalanMonoidFun`,
  `Semigroup.catalanToOrderDecreasing`, `Semigroup.catalanToOrderPreserving`,
  `Semigroup.catalanMonoidMulOppositeEquiv`, `OrderIso.catalanMonoidMulEquiv`: Catalan monoids,
  canonical inclusions, opposite equivalence, and transport along order isomorphisms.

## Main results

- `Semigroup.mul_mem_orderReversing_of_mem_orderPreserving`,
  `Semigroup.mul_mem_orderReversing_of_mem_orderReversing`,
  `Semigroup.mul_mem_orderPreserving_of_mem_orderReversing`: composition laws between
  order-preserving and order-reversing transformations.
- `Semigroup.orderDecreasing_isIdempotentElem_iff`,
  `Semigroup.catalanMonoid_isIdempotentElem_iff`,
  `Semigroup.isUnit_orderDecreasing_iff_eq_one`,
  `Semigroup.isUnit_catalanMonoid_iff_eq_one`,
  `Semigroup.eq_one_of_mem_orderDecreasing_of_bijective`,
  `Semigroup.orderDecreasing_apply_bot`: idempotent, unit, bijection, and bottom-fixing
  characterizations.
- `Semigroup.closure_idempotents_orderDecreasing_eq_top` (Umar's theorem) and
  `Semigroup.closure_idempotents_catalanMonoid_eq_top` (Higgins's theorem): idempotent generation
  of $D_n$ and $C_n$ on finite chains `Fin n`.
- `Semigroup.isRegular_orderDecreasing_fin2`,
  `Semigroup.not_isRegular_orderDecreasing_fin3`,
  `Semigroup.not_isRegular_catalanMonoid_fin3`,
  `Semigroup.exists_orderReversing_mul_notMem_fin2`,
  `Semigroup.closure_idempotents_orderDecreasing_int_ne_top`: regularity and sharpness witnesses.

## References

- O. Ganyushkin and V. Mazorchuk, *Classical Finite Transformation Semigroups: An Introduction*,
  Springer-Verlag London, 2008, `doi:10.1007/978-1-84800-281-4`, `ISBN 978-1-84800-280-7`.
- P. M. Higgins, *Techniques of Semigroup Theory*, Oxford University Press, 1992,
  `doi:10.1093/oso/9780198535775.001.0001`, `ISBN 978-0-19-853577-5`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`, `ISBN 0-19-851194-9`.
- A. Solomon, *Catalan monoids, monoids of local endomorphisms, and their presentations*,
  Semigroup Forum **53** (1996), 351–368, `doi:10.1007/bf02574150`.
- A. Umar, *On the semigroups of order-decreasing finite full transformations*, Proc. Roy. Soc.
  Edinburgh Sect. A **120** (1992), 129–142, `doi:10.1017/s0308210500015031`.
* Halima H. Assiri, Jehan A. Al-bar, *On the Dominions of Certain Semigroups of
  Transformations*, arXiv:2606.28477 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

/-! ### 1. Order-Decreasing, Order-Reversing, and Catalan Carriers -/

section CarriersAndAPI

/-- The monoid $D(X)$ of order-decreasing transformations on a preordered type `X`, realized as
a submonoid of `(Function.End X)ᵐᵒᵖ` so that multiplication follows diagram order:
`((α * β).unop) x = β.unop (α.unop x)`. -/
@[expose] def orderDecreasing (X : Type*) [Preorder X] : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | ∀ x : X, α.unop x ≤ x}
  one_mem' _ := le_rfl
  mul_mem' {_ _} hα hβ x := (hβ _).trans (hα x)

/-- Definitional unfolding of `Semigroup.orderDecreasing`. -/
lemma orderDecreasing_def (X : Type*) [Preorder X] :
    (orderDecreasing X : Set (Function.End X)ᵐᵒᵖ) =
      {α : (Function.End X)ᵐᵒᵖ | ∀ x : X, α.unop x ≤ x} :=
  rfl

/-- Membership characterization for `Semigroup.orderDecreasing`. -/
@[simp, grind =] theorem mem_orderDecreasing_iff {X : Type*} [Preorder X]
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ orderDecreasing X ↔ ∀ x : X, α.unop x ≤ x :=
  Iff.rfl

/-- Extensionality for `Semigroup.orderDecreasing X` via pointwise evaluation. -/
theorem orderDecreasing_ext {X : Type*} [Preorder X] {α β : orderDecreasing X}
    (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- The monoid of order-decreasing transformations on `X` in function-composition order. -/
@[expose] def orderDecreasingFun (X : Type*) [Preorder X] : Submonoid (Function.End X) where
  carrier := {f : Function.End X | ∀ x : X, f x ≤ x}
  one_mem' _ := le_rfl
  mul_mem' {_ _} hf hg x := (hf _).trans (hg x)

/-- Definitional unfolding of `Semigroup.orderDecreasingFun`. -/
lemma orderDecreasingFun_def (X : Type*) [Preorder X] :
    (orderDecreasingFun X : Set (Function.End X)) = {f : Function.End X | ∀ x : X, f x ≤ x} :=
  rfl

/-- Membership characterization for `Semigroup.orderDecreasingFun`. -/
@[simp, grind =] theorem mem_orderDecreasingFun_iff {X : Type*} [Preorder X] {f : Function.End X} :
    f ∈ orderDecreasingFun X ↔ ∀ x : X, f x ≤ x :=
  Iff.rfl

/-- Extensionality for `Semigroup.orderDecreasingFun X` via pointwise evaluation. -/
theorem orderDecreasingFun_ext {X : Type*} [Preorder X] {f g : orderDecreasingFun X}
    (h : ∀ x : X, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

/-- Canonical multiplicative equivalence `(orderDecreasing X)ᵐᵒᵖ ≃* orderDecreasingFun X`. -/
@[expose] def orderDecreasingMulOppositeEquiv (X : Type*) [Preorder X] :
    (orderDecreasing X)ᵐᵒᵖ ≃* orderDecreasingFun X where
  toFun α := ⟨α.unop.val.unop, α.unop.property⟩
  invFun f := MulOpposite.op ⟨MulOpposite.op f.val, f.property⟩
  left_inv _ := MulOpposite.unop_injective (Subtype.ext (MulOpposite.op_unop _))
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Underlying function of `Semigroup.orderDecreasingMulOppositeEquiv`. -/
@[simp, grind =] theorem orderDecreasingMulOppositeEquiv_apply {X : Type*} [Preorder X]
    (α : (orderDecreasing X)ᵐᵒᵖ) :
    (orderDecreasingMulOppositeEquiv X α).val = α.unop.val.unop :=
  rfl

/-- Inverse evaluation of `Semigroup.orderDecreasingMulOppositeEquiv`. -/
@[simp, grind =] theorem orderDecreasingMulOppositeEquiv_symm_apply {X : Type*} [Preorder X]
    (f : orderDecreasingFun X) :
    (orderDecreasingMulOppositeEquiv X).symm f =
        MulOpposite.op ⟨MulOpposite.op f.val, f.property⟩ :=
  rfl

/-- The set $OR(X)$ of order-reversing (antitone) transformations in `(Function.End X)ᵐᵒᵖ`. -/
@[expose] def orderReversing (X : Type*) [Preorder X] : Set (Function.End X)ᵐᵒᵖ :=
  {α : (Function.End X)ᵐᵒᵖ | Antitone α.unop}

/-- Definitional unfolding of `Semigroup.orderReversing`. -/
lemma orderReversing_def (X : Type*) [Preorder X] :
    orderReversing X = {α : (Function.End X)ᵐᵒᵖ | Antitone α.unop} :=
  rfl

/-- Membership characterization for `Semigroup.orderReversing`. -/
@[simp, grind =] theorem mem_orderReversing_iff {X : Type*} [Preorder X]
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ orderReversing X ↔ Antitone α.unop :=
  Iff.rfl

/-- Composing an order-preserving transformation with an order-reversing one gives an
order-reversing transformation. -/
theorem mul_mem_orderReversing_of_mem_orderPreserving {X : Type*} [Preorder X]
    {α β : (Function.End X)ᵐᵒᵖ} (hα : α ∈ orderPreserving X) (hβ : β ∈ orderReversing X) :
    α * β ∈ orderReversing X :=
  hβ.comp_monotone hα

/-- Composing an order-reversing transformation with an order-preserving one gives an
order-reversing transformation. -/
theorem mul_mem_orderReversing_of_mem_orderReversing {X : Type*} [Preorder X]
    {α β : (Function.End X)ᵐᵒᵖ} (hα : α ∈ orderReversing X) (hβ : β ∈ orderPreserving X) :
    α * β ∈ orderReversing X :=
  hβ.comp_antitone hα

/-- Composing two order-reversing transformations gives an order-preserving transformation. -/
theorem mul_mem_orderPreserving_of_mem_orderReversing {X : Type*} [Preorder X]
    {α β : (Function.End X)ᵐᵒᵖ} (hα : α ∈ orderReversing X) (hβ : β ∈ orderReversing X) :
    α * β ∈ orderPreserving X :=
  hβ.comp hα

/-- The Catalan monoid $C(X) = D(X) \cap O(X)$ of transformations on `X` that are both
order-decreasing and order-preserving, realized as a submonoid of `(Function.End X)ᵐᵒᵖ`. -/
@[expose] def catalanMonoid (X : Type*) [Preorder X] : Submonoid (Function.End X)ᵐᵒᵖ :=
  orderDecreasing X ⊓ orderPreserving X

/-- Definitional unfolding of `Semigroup.catalanMonoid`. -/
lemma catalanMonoid_def (X : Type*) [Preorder X] :
    catalanMonoid X = orderDecreasing X ⊓ orderPreserving X :=
  rfl

/-- Membership characterization for `Semigroup.catalanMonoid`. -/
@[simp, grind =] theorem mem_catalanMonoid_iff {X : Type*} [Preorder X]
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ catalanMonoid X ↔ (∀ x : X, α.unop x ≤ x) ∧ Monotone α.unop :=
  Iff.rfl

/-- Extensionality for `Semigroup.catalanMonoid X` via pointwise evaluation. -/
theorem catalanMonoid_ext {X : Type*} [Preorder X] {α β : catalanMonoid X}
    (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- Embedding of `Semigroup.catalanMonoid X` into `Semigroup.orderDecreasing X`. -/
@[expose] def catalanToOrderDecreasing (X : Type*) [Preorder X] :
    catalanMonoid X →* orderDecreasing X where
  toFun α := ⟨α.val, α.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Embedding of `Semigroup.catalanMonoid X` into `Semigroup.orderPreserving X`. -/
@[expose] def catalanToOrderPreserving (X : Type*) [Preorder X] :
    catalanMonoid X →* orderPreserving X where
  toFun α := ⟨α.val, α.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Pointwise evaluation of `Semigroup.catalanToOrderDecreasing`. -/
@[simp, grind =] theorem catalanToOrderDecreasing_apply {X : Type*} [Preorder X]
    (α : catalanMonoid X) : (catalanToOrderDecreasing X α).val = α.val :=
  rfl

/-- Pointwise evaluation of `Semigroup.catalanToOrderPreserving`. -/
@[simp, grind =] theorem catalanToOrderPreserving_apply {X : Type*} [Preorder X]
    (α : catalanMonoid X) : (catalanToOrderPreserving X α).val = α.val :=
  rfl

/-- The Catalan monoid on `X` in function-composition order. -/
@[expose] def catalanMonoidFun (X : Type*) [Preorder X] : Submonoid (Function.End X) :=
  orderDecreasingFun X ⊓ orderPreservingFun X

/-- Definitional unfolding of `Semigroup.catalanMonoidFun`. -/
lemma catalanMonoidFun_def (X : Type*) [Preorder X] :
    catalanMonoidFun X = orderDecreasingFun X ⊓ orderPreservingFun X :=
  rfl

/-- Membership characterization for `Semigroup.catalanMonoidFun`. -/
@[simp, grind =] theorem mem_catalanMonoidFun_iff {X : Type*} [Preorder X] {f : Function.End X} :
    f ∈ catalanMonoidFun X ↔ (∀ x : X, f x ≤ x) ∧ Monotone f :=
  Iff.rfl

/-- Canonical multiplicative equivalence `(catalanMonoid X)ᵐᵒᵖ ≃* catalanMonoidFun X`. -/
@[expose] def catalanMonoidMulOppositeEquiv (X : Type*) [Preorder X] :
    (catalanMonoid X)ᵐᵒᵖ ≃* catalanMonoidFun X where
  toFun α := ⟨α.unop.val.unop, α.unop.property⟩
  invFun f := MulOpposite.op ⟨MulOpposite.op f.val, f.property⟩
  left_inv _ := MulOpposite.unop_injective (Subtype.ext (MulOpposite.op_unop _))
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Underlying function of `Semigroup.catalanMonoidMulOppositeEquiv`. -/
@[simp, grind =] theorem catalanMonoidMulOppositeEquiv_apply {X : Type*} [Preorder X]
    (α : (catalanMonoid X)ᵐᵒᵖ) :
    (catalanMonoidMulOppositeEquiv X α).val = α.unop.val.unop :=
  rfl

/-- Inverse evaluation of `Semigroup.catalanMonoidMulOppositeEquiv`. -/
@[simp, grind =] theorem catalanMonoidMulOppositeEquiv_symm_apply {X : Type*} [Preorder X]
    (f : catalanMonoidFun X) :
    (catalanMonoidMulOppositeEquiv X).symm f = MulOpposite.op ⟨MulOpposite.op f.val, f.property⟩ :=
  rfl

/-- When `X` is finite, `Semigroup.orderDecreasing X` is finite. -/
instance instFiniteOrderDecreasing {X : Type*} [Preorder X] [Finite X] :
    Finite (orderDecreasing X) :=
  Finite.of_injective (fun (α : orderDecreasing X) (x : X) ↦ α.val.unop x)
    fun _ _ h ↦ orderDecreasing_ext (congrFun h)

/-- When `X` is finite, `Semigroup.orderDecreasingFun X` is finite. -/
instance instFiniteOrderDecreasingFun {X : Type*} [Preorder X] [Finite X] :
    Finite (orderDecreasingFun X) :=
  Finite.of_injective (fun (f : orderDecreasingFun X) (x : X) ↦ f.val x)
    fun _ _ h ↦ orderDecreasingFun_ext (congrFun h)

/-- When `X` is finite, `Semigroup.catalanMonoid X` is finite. -/
instance instFiniteCatalanMonoid {X : Type*} [Preorder X] [Finite X] :
    Finite (catalanMonoid X) :=
  Finite.of_injective (fun (α : catalanMonoid X) (x : X) ↦ α.val.unop x)
    fun _ _ h ↦ catalanMonoid_ext (congrFun h)

/-- Computable `Fintype` instance on `Semigroup.orderDecreasing X`. -/
instance instFintypeOrderDecreasing {X : Type*} [Preorder X] [Fintype X]
    [DecidableRel ((· ≤ ·) : X → X → Prop)] [DecidableEq X] :
    Fintype (orderDecreasing X) :=
  Fintype.ofEquiv {f : X → X // ∀ x : X, f x ≤ x}
    { toFun := fun f ↦ ⟨MulOpposite.op f.val, f.property⟩
      invFun := fun α ↦ ⟨α.val.unop, α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ orderDecreasing_ext fun _ ↦ rfl }

/-- Computable `Fintype` instance on `Semigroup.catalanMonoid X`. -/
instance instFintypeCatalanMonoid {X : Type*} [Preorder X] [Fintype X]
    [DecidableRel ((· ≤ ·) : X → X → Prop)] [DecidableEq X] :
    Fintype (catalanMonoid X) :=
  Fintype.ofEquiv {f : X → X // (∀ x : X, f x ≤ x) ∧ Monotone f}
    { toFun := fun f ↦ ⟨MulOpposite.op f.val, f.property⟩
      invFun := fun α ↦ ⟨α.val.unop, α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ catalanMonoid_ext fun _ ↦ rfl }

end CarriersAndAPI

end Semigroup

namespace OrderIso

section OrderDecreasingTransport

open Semigroup

/-- Transport of order-decreasing transformation monoids along an order isomorphism
`e : X ≃o Y`. -/
@[expose] def orderDecreasingMulEquiv {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) :
    orderDecreasing X ≃* orderDecreasing Y where
  toFun α :=
    ⟨MulOpposite.op (fun y : Y ↦ e (α.val.unop (e.symm y)) : Function.End Y), fun y ↦ by
      have h := e.monotone (α.property (e.symm y))
      rwa [OrderIso.apply_symm_apply] at h⟩
  invFun β :=
    ⟨MulOpposite.op (fun x : X ↦ e.symm (β.val.unop (e x)) : Function.End X), fun x ↦ by
      have h := e.symm.monotone (β.property (e x))
      rwa [OrderIso.symm_apply_apply] at h⟩
  left_inv α := orderDecreasing_ext fun x ↦ by
    change e.symm (e (α.val.unop (e.symm (e x)))) = α.val.unop x
    simp only [symm_apply_apply]
  right_inv β := orderDecreasing_ext fun y ↦ by
    change e (e.symm (β.val.unop (e (e.symm y)))) = β.val.unop y
    simp only [apply_symm_apply]
  map_mul' α β := orderDecreasing_ext fun y ↦ by
    change e (β.val.unop (α.val.unop (e.symm y))) =
      e (β.val.unop (e.symm (e (α.val.unop (e.symm y)))))
    rw [symm_apply_apply]

/-- Pointwise evaluation of `OrderIso.orderDecreasingMulEquiv`. -/
@[simp, grind =] theorem orderDecreasingMulEquiv_apply {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) (α : orderDecreasing X) (y : Y) :
    (e.orderDecreasingMulEquiv α).val.unop y = e (α.val.unop (e.symm y)) :=
  rfl

/-- Inverse evaluation of `OrderIso.orderDecreasingMulEquiv`. -/
@[simp, grind =] theorem orderDecreasingMulEquiv_symm_apply {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) (β : orderDecreasing Y) (x : X) :
    (e.orderDecreasingMulEquiv.symm β).val.unop x = e.symm (β.val.unop (e x)) :=
  rfl

/-- Transport of Catalan monoids along an order isomorphism `e : X ≃o Y`. -/
@[expose] def catalanMonoidMulEquiv {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) :
    catalanMonoid X ≃* catalanMonoid Y where
  toFun α :=
    ⟨MulOpposite.op (fun y : Y ↦ e (α.val.unop (e.symm y)) : Function.End Y),
      ⟨fun y ↦ by
          have h := e.monotone (α.property.1 (e.symm y))
          rwa [OrderIso.apply_symm_apply] at h,
        e.monotone.comp (α.property.2.comp e.symm.monotone)⟩⟩
  invFun β :=
    ⟨MulOpposite.op (fun x : X ↦ e.symm (β.val.unop (e x)) : Function.End X),
      ⟨fun x ↦ by
          have h := e.symm.monotone (β.property.1 (e x))
          rwa [OrderIso.symm_apply_apply] at h,
        e.symm.monotone.comp (β.property.2.comp e.monotone)⟩⟩
  left_inv α := catalanMonoid_ext fun x ↦ by
    change e.symm (e (α.val.unop (e.symm (e x)))) = α.val.unop x
    simp only [symm_apply_apply]
  right_inv β := catalanMonoid_ext fun y ↦ by
    change e (e.symm (β.val.unop (e (e.symm y)))) = β.val.unop y
    simp only [apply_symm_apply]
  map_mul' α β := catalanMonoid_ext fun y ↦ by
    change e (β.val.unop (α.val.unop (e.symm y))) =
      e (β.val.unop (e.symm (e (α.val.unop (e.symm y)))))
    rw [symm_apply_apply]

/-- Pointwise evaluation of `OrderIso.catalanMonoidMulEquiv`. -/
@[simp, grind =] theorem catalanMonoidMulEquiv_apply {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) (α : catalanMonoid X) (y : Y) :
    (e.catalanMonoidMulEquiv α).val.unop y = e (α.val.unop (e.symm y)) :=
  rfl

/-- Inverse evaluation of `OrderIso.catalanMonoidMulEquiv`. -/
@[simp, grind =] theorem catalanMonoidMulEquiv_symm_apply {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) (β : catalanMonoid Y) (x : X) :
    (e.catalanMonoidMulEquiv.symm β).val.unop x = e.symm (β.val.unop (e x)) :=
  rfl

end OrderDecreasingTransport

end OrderIso

namespace Semigroup

/-! ### 2. Idempotents, Units, and Bottom-Fixing Properties -/

section BasicProperties

/-- Pointwise characterization of idempotents in `Semigroup.orderDecreasing X`. -/
theorem orderDecreasing_isIdempotentElem_iff_apply {X : Type*} [Preorder X]
    {α : orderDecreasing X} :
    IsIdempotentElem α ↔ ∀ x : X, α.val.unop (α.val.unop x) = α.val.unop x :=
  ⟨fun h x ↦ congrArg (fun γ : orderDecreasing X ↦ γ.val.unop x) h.eq,
    fun h ↦ orderDecreasing_ext h⟩

/-- Range-fixed characterization of idempotents in `Semigroup.orderDecreasing X`. -/
theorem orderDecreasing_isIdempotentElem_iff {X : Type*} [Preorder X]
    {α : orderDecreasing X} :
    IsIdempotentElem α ↔ ∀ y ∈ Set.range α.val.unop, α.val.unop y = y := by
  rw [orderDecreasing_isIdempotentElem_iff_apply]
  exact ⟨fun h _ ⟨x, hx⟩ ↦ hx ▸ h x, fun h x ↦ h (α.val.unop x) ⟨x, rfl⟩⟩

/-- Pointwise characterization of idempotents in `Semigroup.catalanMonoid X`. -/
theorem catalanMonoid_isIdempotentElem_iff_apply {X : Type*} [Preorder X]
    {α : catalanMonoid X} :
    IsIdempotentElem α ↔ ∀ x : X, α.val.unop (α.val.unop x) = α.val.unop x :=
  ⟨fun h x ↦ congrArg (fun γ : catalanMonoid X ↦ γ.val.unop x) h.eq,
    fun h ↦ catalanMonoid_ext h⟩

/-- Range-fixed characterization of idempotents in `Semigroup.catalanMonoid X`. -/
theorem catalanMonoid_isIdempotentElem_iff {X : Type*} [Preorder X]
    {α : catalanMonoid X} :
    IsIdempotentElem α ↔ ∀ y ∈ Set.range α.val.unop, α.val.unop y = y := by
  rw [catalanMonoid_isIdempotentElem_iff_apply]
  exact ⟨fun h _ ⟨x, hx⟩ ↦ hx ▸ h x, fun h x ↦ h (α.val.unop x) ⟨x, rfl⟩⟩

/-- Over any partial order `X`, the only unit of `Semigroup.orderDecreasing X` is `1`. -/
theorem isUnit_orderDecreasing_iff_eq_one {X : Type*} [PartialOrder X]
    {α : orderDecreasing X} : IsUnit α ↔ α = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ orderDecreasing_ext fun x ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  have h1 : (↑u⁻¹ : orderDecreasing X).val.unop (α.val.unop x) = x := by
    rw [← hu]
    exact congrArg (fun γ : orderDecreasing X ↦ γ.val.unop x) u.mul_inv
  have hle : x ≤ α.val.unop x := by
    calc x = (↑u⁻¹ : orderDecreasing X).val.unop (α.val.unop x) := h1.symm
      _ ≤ α.val.unop x := (↑u⁻¹ : orderDecreasing X).property (α.val.unop x)
  exact le_antisymm (α.property x) hle

/-- Over any partial order `X`, the only unit of `Semigroup.catalanMonoid X` is `1`. -/
theorem isUnit_catalanMonoid_iff_eq_one {X : Type*} [PartialOrder X]
    {α : catalanMonoid X} : IsUnit α ↔ α = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  have h1 : IsUnit (catalanToOrderDecreasing X α) := h.map (catalanToOrderDecreasing X)
  rw [isUnit_orderDecreasing_iff_eq_one] at h1
  exact catalanMonoid_ext fun x ↦
    congrArg (fun γ : orderDecreasing X ↦ γ.val.unop x) h1

/-- On a finite partial order `X`, the only bijection in `orderDecreasing X` is `1`. -/
theorem eq_one_of_mem_orderDecreasing_of_bijective {X : Type*} [PartialOrder X] [Finite X]
    {α : (Function.End X)ᵐᵒᵖ} (hα : α ∈ orderDecreasing X)
    (hbij : Function.Bijective α.unop) : α = 1 := by
  classical
  cases nonempty_fintype X
  let e : Equiv.Perm X := Equiv.ofBijective α.unop hbij
  have hle : ∀ x : X, ∀ n : ℕ, (e ^ n) x ≤ x := by
    intro x n
    induction n generalizing x with
    | zero => exact le_rfl
    | succ n ih => exact (ih (e x)).trans (hα x)
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_of_finite e
  rw [isPeriodicPt_mul_iff_pow_eq_one] at hk
  have h_inv : e.symm = e ^ (k - 1) := by
    have hk1 : e * e ^ (k - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hkpos, hk]
    exact (eq_inv_of_mul_eq_one_right hk1).symm
  refine MulOpposite.unop_injective (funext fun x ↦ ?_)
  have hge : x ≤ α.unop x := by
    calc x = e.symm (e x) := (e.symm_apply_apply x).symm
      _ = (e ^ (k - 1)) (e x) := congrArg (fun p : Equiv.Perm X ↦ p (e x)) h_inv
      _ ≤ e x := hle (e x) (k - 1)
  exact le_antisymm (hα x) hge

/-- In `Semigroup.orderDecreasing X` over an `[OrderBot X]`, every element fixes `⊥`. -/
theorem orderDecreasing_apply_bot {X : Type*} [PartialOrder X] [OrderBot X]
    (α : orderDecreasing X) : α.val.unop ⊥ = ⊥ :=
  le_antisymm (α.property ⊥) bot_le

end BasicProperties

/-! ### 3. Idempotent Generation of `D_n` and `C_n` on `Fin n` -/

section IdempotentGeneration

private def mkEnd {X : Type*} (f : X → X) : (Function.End X)ᵐᵒᵖ :=
  MulOpposite.op f

private lemma unop_mkEnd {X : Type*} (f : X → X) (x : X) :
    (mkEnd f).unop x = f x :=
  rfl

private def strictlyMoved {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦ f x < x)

private lemma eq_self_of_max_strictlyMoved_lt {n : ℕ} {f : Fin n → Fin n}
    (hf : ∀ x : Fin n, f x ≤ x) (hS : (strictlyMoved f).Nonempty) {x : Fin n}
    (hx : (strictlyMoved f).max' hS < x) : f x = x := by
  by_contra hne
  have hx_mem : x ∈ strictlyMoved f :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_ne (hf x) hne⟩
  exact hx.not_ge (Finset.le_max' _ x hx_mem)

private def elemDecreasingIdem {n : ℕ} (k : Fin n) (v : Fin n) (hv : v ≤ k) :
    orderDecreasing (Fin n) :=
  ⟨mkEnd (fun x : Fin n ↦ if x = k then v else x), fun x ↦ by
    simp only [unop_mkEnd]
    by_cases hx : x = k
    · subst hx; simp only [↓reduceIte]; exact hv
    · simp only [hx, ↓reduceIte, le_rfl]⟩

private lemma elemDecreasingIdem_isIdempotentElem {n : ℕ} (k v : Fin n) (hv : v < k) :
    IsIdempotentElem (elemDecreasingIdem k v hv.le) := by
  rw [orderDecreasing_isIdempotentElem_iff_apply]
  intro x
  by_cases hx : x = k
  · subst hx
    simp only [elemDecreasingIdem, unop_mkEnd, ↓reduceIte, hv.ne]
  · simp only [elemDecreasingIdem, unop_mkEnd, hx, ↓reduceIte]

private lemma orderDecreasing_mem_closure_aux :
    ∀ (m n : ℕ) (α : orderDecreasing (Fin n)),
      (strictlyMoved α.val.unop).card = m →
      α ∈ Subsemigroup.closure {e : orderDecreasing (Fin n) | IsIdempotentElem e}
  | 0, n, α, hm => by
    have hempty : strictlyMoved α.val.unop = ∅ := Finset.card_eq_zero.mp hm
    have h1 : α = 1 := orderDecreasing_ext fun x ↦ by
      have hx : x ∉ strictlyMoved α.val.unop := hempty ▸ Finset.notMem_empty x
      simp only [strictlyMoved, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact le_antisymm (α.property x) hx
    rw [h1]
    exact Subsemigroup.subset_closure rfl
  | m + 1, n, α, hm => by
    -- Step 1: pick the largest strictly moved point `k` of `α`.
    have hS : (strictlyMoved α.val.unop).Nonempty := Finset.card_pos.mp (hm ▸ Nat.succ_pos m)
    let k : Fin n := (strictlyMoved α.val.unop).max' hS
    have hk_mem : k ∈ strictlyMoved α.val.unop := Finset.max'_mem _ hS
    have hk_lt : α.val.unop k < k := (Finset.mem_filter.mp hk_mem).2
    -- Step 2: fix `k` to form `α'` with one fewer strictly moved point.
    let α' : orderDecreasing (Fin n) :=
      ⟨mkEnd (fun x : Fin n ↦ if x = k then k else α.val.unop x), fun x ↦ by
        simp only [unop_mkEnd]
        by_cases hx : x = k
        · subst hx; simp only [↓reduceIte, le_rfl]
        · simp only [hx, ↓reduceIte]; exact α.property x⟩
    have hS'_eq : strictlyMoved α'.val.unop = (strictlyMoved α.val.unop).erase k := by
      ext x
      simp only [strictlyMoved, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = k
      · subst hx
        simp only [α', unop_mkEnd, ↓reduceIte, lt_self_iff_false, false_and, ne_eq,
          not_true_eq_false]
      · simp only [α', unop_mkEnd, hx, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    have hcard' : (strictlyMoved α'.val.unop).card = m := by
      rw [hS'_eq, Finset.card_erase_of_mem hk_mem, hm]; omega
    have hα'_mem := orderDecreasing_mem_closure_aux m n α' hcard'
    -- Step 3: factor `α = α' * ε` using the elementary idempotent `ε` sending `k ↦ α(k)`.
    let ε := elemDecreasingIdem k (α.val.unop k) hk_lt.le
    have hε_mem : ε ∈ Subsemigroup.closure {e : orderDecreasing (Fin n) | IsIdempotentElem e} :=
      Subsemigroup.subset_closure (elemDecreasingIdem_isIdempotentElem k (α.val.unop k) hk_lt)
    have hfac : α' * ε = α := orderDecreasing_ext fun x ↦ by
      change (if (if x = k then k else α.val.unop x) = k then α.val.unop k
        else if x = k then k else α.val.unop x) = α.val.unop x
      by_cases hx : x = k
      · subst hx; simp only [↓reduceIte]
      · have hne : α.val.unop x ≠ k := by
          rcases lt_trichotomy x k with hxk | rfl | hkx
          · exact ((α.property x).trans_lt hxk).ne
          · exact (hx rfl).elim
          · rw [eq_self_of_max_strictlyMoved_lt α.property hS hkx]; exact hkx.ne'
        simp only [hx, ↓reduceIte, hne]
    rw [← hfac]
    exact Subsemigroup.mul_mem _ hα'_mem hε_mem

/-- **Umar's theorem**: the order-decreasing transformation monoid `orderDecreasing (Fin n)`
is generated by its idempotents. -/
theorem closure_idempotents_orderDecreasing_eq_top (n : ℕ) :
    Subsemigroup.closure {e : orderDecreasing (Fin n) | IsIdempotentElem e} = ⊤ := by
  rw [Subsemigroup.eq_top_iff']
  intro α
  exact orderDecreasing_mem_closure_aux _ n α rfl

private def elemCatalanIdem {n : ℕ} (m : ℕ) (hm : m + 1 < n) : catalanMonoid (Fin n) :=
  ⟨mkEnd (fun z : Fin n ↦ if z.val = m + 1 then ⟨m, Nat.lt_of_succ_lt hm⟩ else z),
    ⟨fun z ↦ by
        simp only [unop_mkEnd]
        by_cases hz : z.val = m + 1
        · simp only [hz, ↓reduceIte, Fin.le_def]; omega
        · simp only [hz, ↓reduceIte, le_rfl],
      fun x y hxy ↦ by
        simp only [unop_mkEnd]
        by_cases hx : x.val = m + 1 <;> by_cases hy : y.val = m + 1
        · simp only [hx, hy, ↓reduceIte, le_rfl]
        · simp only [hx, hy, ↓reduceIte]
          have hlt : m < y.val := by have : x.val ≤ y.val := hxy; omega
          exact Fin.le_def.mpr (by simp only; omega)
        · simp only [hx, hy, ↓reduceIte]
          have hle : x.val ≤ m := by
            have : x.val ≤ y.val := hxy
            omega
          exact Fin.le_def.mpr (by simp only; omega)
        · simp only [hx, hy, ↓reduceIte]; exact hxy⟩⟩

private lemma elemCatalanIdem_isIdempotentElem {n : ℕ} (m : ℕ) (hm : m + 1 < n) :
    IsIdempotentElem (elemCatalanIdem m hm) := by
  rw [catalanMonoid_isIdempotentElem_iff_apply]
  intro z
  by_cases hz : z.val = m + 1
  · simp only [elemCatalanIdem, unop_mkEnd, hz, ↓reduceIte]
    have hne : m ≠ m + 1 := by omega
    simp only [hne, ↓reduceIte]
  · simp only [elemCatalanIdem, unop_mkEnd, hz, ↓reduceIte]

private lemma catalanMonoid_step {n : ℕ} (α : catalanMonoid (Fin n))
    (hS : (strictlyMoved α.val.unop).Nonempty) :
    ∃ β ε : catalanMonoid (Fin n),
      IsIdempotentElem ε ∧
      (∑ x : Fin n, (x.val - (β.val.unop x).val)) + 1 = ∑ x : Fin n, (x.val - (α.val.unop x).val) ∧
      β * ε = α := by
  -- Step 1: pick the largest strictly moved point `k` and raise `α(k)` by `1`.
  let k : Fin n := (strictlyMoved α.val.unop).max' hS
  have hk_lt : α.val.unop k < k := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
  have hk_lt_val : (α.val.unop k).val < k.val := hk_lt
  let m : ℕ := (α.val.unop k).val
  have hm_succ : m + 1 < n := lt_of_le_of_lt hk_lt_val k.isLt
  let βval : Fin n → Fin n := fun x ↦ if x = k then ⟨m + 1, hm_succ⟩ else α.val.unop x
  have hβ_dec : ∀ x : Fin n, βval x ≤ x := fun x ↦ by
    by_cases hx : x = k
    · subst hx; simp only [βval, ↓reduceIte]; exact Fin.le_def.mpr hk_lt_val
    · simp only [βval, hx, ↓reduceIte]; exact α.property.1 x
  have hβ_mono : Monotone βval := fun x y hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · by_cases hx : x = k <;> by_cases hy : y = k
      · subst hx hy; exact le_rfl
      · subst hx
        simp only [βval, ↓reduceIte, hy]
        rw [eq_self_of_max_strictlyMoved_lt α.property.1 hS hlt]
        exact Fin.le_def.mpr (by simp only; omega)
      · subst hy
        simp only [βval, hx, ↓reduceIte]
        have hαxy : (α.val.unop x).val ≤ m := α.property.2 hxy
        exact Fin.le_def.mpr (by simp only; omega)
      · simp only [βval, hx, hy, ↓reduceIte]; exact α.property.2 hxy
  let β : catalanMonoid (Fin n) := ⟨mkEnd βval, ⟨hβ_dec, hβ_mono⟩⟩
  -- Step 2: show total displacement drops by exactly `1`.
  have hsum_step : (∑ x : Fin n, (x.val - (β.val.unop x).val)) + 1 =
      ∑ x : Fin n, (x.val - (α.val.unop x).val) := by
    have hk_term : (k.val - (β.val.unop k).val) + 1 = k.val - (α.val.unop k).val := by
      simp only [β, unop_mkEnd, βval, ↓reduceIte]; omega
    have hsplitβ := Finset.add_sum_erase Finset.univ (fun x : Fin n ↦ x.val - (β.val.unop x).val)
      (Finset.mem_univ k)
    have hsplitα := Finset.add_sum_erase Finset.univ (fun x : Fin n ↦ x.val - (α.val.unop x).val)
      (Finset.mem_univ k)
    have hrest : ∑ x ∈ Finset.univ.erase k, (x.val - (β.val.unop x).val) =
        ∑ x ∈ Finset.univ.erase k, (x.val - (α.val.unop x).val) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hne : x ≠ k := (Finset.mem_erase.mp hx).1
        simp only [β, unop_mkEnd, βval, hne, ↓reduceIte]
    rw [← hsplitβ, ← hsplitα, hrest]
    omega
  -- Step 3: factor `α = β * ε` via the elementary Catalan idempotent `ε` sending `m + 1 ↦ m`.
  refine ⟨β, elemCatalanIdem m hm_succ, elemCatalanIdem_isIdempotentElem m hm_succ, hsum_step,
    catalanMonoid_ext fun x ↦ ?_⟩
  change (if (βval x).val = m + 1 then ⟨m, Nat.lt_of_succ_lt hm_succ⟩ else βval x) = α.val.unop x
  rcases lt_trichotomy x k with hxk | rfl | hkx
  · have hne : x ≠ k := hxk.ne
    have hle : (α.val.unop x).val ≤ m := α.property.2 hxk.le
    have hnm : (βval x).val ≠ m + 1 := by simp only [βval, hne, ↓reduceIte]; omega
    simp only [βval, hne, ↓reduceIte] at hnm ⊢
    simp only [hnm, ↓reduceIte]
  · simp only [βval, ↓reduceIte]; rfl
  · have hne : x ≠ k := hkx.ne'
    have hfix : α.val.unop x = x := eq_self_of_max_strictlyMoved_lt α.property.1 hS hkx
    have hnm : (βval x).val ≠ m + 1 := by
      simp only [βval, hne, ↓reduceIte, hfix]
      have : k.val < x.val := hkx
      omega
    simp only [βval, hne, ↓reduceIte] at hnm ⊢
    simp only [hnm, ↓reduceIte]

private lemma catalanMonoid_mem_closure_aux :
    ∀ (d n : ℕ) (α : catalanMonoid (Fin n)),
      (∑ x : Fin n, (x.val - (α.val.unop x).val)) = d →
      α ∈ Subsemigroup.closure {e : catalanMonoid (Fin n) | IsIdempotentElem e}
  | 0, n, α, hd => by
    have hsum0 : ∀ x ∈ (Finset.univ : Finset (Fin n)), x.val - (α.val.unop x).val = 0 :=
      Finset.sum_eq_zero_iff.mp hd
    have h1 : α = 1 := catalanMonoid_ext fun x ↦ by
      have h0 : x.val - (α.val.unop x).val = 0 := hsum0 x (Finset.mem_univ x)
      have hle : (α.val.unop x).val ≤ x.val := α.property.1 x
      exact Fin.ext (show (α.val.unop x).val = x.val by omega)
    rw [h1]
    exact Subsemigroup.subset_closure rfl
  | d + 1, n, α, hd => by
    have hS : (strictlyMoved α.val.unop).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ x : Fin n, (x.val - (α.val.unop x).val) = 0 := Finset.sum_eq_zero fun x _ ↦ by
        have hx : x ∉ strictlyMoved α.val.unop := hempty ▸ Finset.notMem_empty x
        simp only [strictlyMoved, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        have hx' : x.val ≤ (α.val.unop x).val := hx
        omega
      omega
    obtain ⟨β, ε, hε, hsum_step, hfac⟩ := catalanMonoid_step α hS
    have hβ_mem := catalanMonoid_mem_closure_aux d n β (by omega)
    rw [← hfac]
    exact Subsemigroup.mul_mem _ hβ_mem (Subsemigroup.subset_closure hε)

/-- **Higgins's theorem**: the Catalan monoid `catalanMonoid (Fin n)` is generated by its
idempotents. -/
theorem closure_idempotents_catalanMonoid_eq_top (n : ℕ) :
    Subsemigroup.closure {e : catalanMonoid (Fin n) | IsIdempotentElem e} = ⊤ := by
  rw [Subsemigroup.eq_top_iff']
  intro α
  exact catalanMonoid_mem_closure_aux _ n α rfl

end IdempotentGeneration

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

private lemma eq_zero_or_eq_one_fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private def fin3NonRegularCatalan : catalanMonoid (Fin 3) :=
  ⟨mkEnd (fun i : Fin 3 ↦ if i = 2 then 1 else 0),
    ⟨fun x ↦ by simp only [unop_mkEnd]; revert x; decide,
     fun a b h ↦ by simp only [unop_mkEnd]; revert a b h; decide⟩⟩

private lemma fin3NonRegular_not_mul_eq (β : orderDecreasing (Fin 3)) :
    catalanToOrderDecreasing (Fin 3) fin3NonRegularCatalan * β *
      catalanToOrderDecreasing (Fin 3) fin3NonRegularCatalan ≠
      catalanToOrderDecreasing (Fin 3) fin3NonRegularCatalan := by
  intro hβ
  have h2 : (if β.val.unop 1 = 2 then (1 : Fin 3) else 0) = 1 :=
    congrArg (fun γ : orderDecreasing (Fin 3) ↦ γ.val.unop 2) hβ
  have hne2 : β.val.unop 1 ≠ 2 := fun h ↦ by
    have hle : (β.val.unop 1).val ≤ 1 := β.property 1
    rw [h] at hle
    exact absurd hle (by decide)
  simp only [hne2, ↓reduceIte] at h2
  exact absurd h2 (by decide)

/-- `Semigroup.orderDecreasing (Fin 2)` is nontrivial and von Neumann regular. -/
theorem isRegular_orderDecreasing_fin2 : IsRegular (orderDecreasing (Fin 2)) := by
  intro α
  refine ⟨α, orderDecreasing_ext fun x ↦ ?_⟩
  rcases eq_zero_or_eq_one_fin2 x with rfl | rfl
  · have h0 : α.val.unop 0 = 0 := orderDecreasing_apply_bot α
    change α.val.unop (α.val.unop (α.val.unop 0)) = α.val.unop 0
    simp only [h0]
  · change α.val.unop (α.val.unop (α.val.unop 1)) = α.val.unop 1
    rcases eq_zero_or_eq_one_fin2 (α.val.unop 1) with h1 | h1
    · have h0 : α.val.unop 0 = 0 := orderDecreasing_apply_bot α
      simp only [h1, h0]
    · simp only [h1]

/-- Sharpness of `n ≤ 2`: `Semigroup.orderDecreasing (Fin 3)` is nontrivial and not von Neumann
regular. -/
theorem not_isRegular_orderDecreasing_fin3 :
    Nontrivial (orderDecreasing (Fin 3)) ∧ ¬ IsRegular (orderDecreasing (Fin 3)) := by
  let α : orderDecreasing (Fin 3) := catalanToOrderDecreasing (Fin 3) fin3NonRegularCatalan
  have hne : α ≠ 1 := fun h ↦ by
    have h2 : α.val.unop 2 = (1 : orderDecreasing (Fin 3)).val.unop 2 :=
      congrArg (fun γ : orderDecreasing (Fin 3) ↦ γ.val.unop 2) h
    simp only [α, catalanToOrderDecreasing, fin3NonRegularCatalan] at h2
    revert h2; decide
  refine ⟨⟨⟨α, 1, hne⟩⟩, fun hreg ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hreg α
  exact fin3NonRegular_not_mul_eq β hβ.eq

/-- `Semigroup.catalanMonoid (Fin 3)` is nontrivial and not von Neumann regular. -/
theorem not_isRegular_catalanMonoid_fin3 :
    Nontrivial (catalanMonoid (Fin 3)) ∧ ¬ IsRegular (catalanMonoid (Fin 3)) := by
  have hne : fin3NonRegularCatalan ≠ 1 := fun h ↦ by
    have h2 : fin3NonRegularCatalan.val.unop 2 = (1 : catalanMonoid (Fin 3)).val.unop 2 :=
      congrArg (fun γ : catalanMonoid (Fin 3) ↦ γ.val.unop 2) h
    simp only [fin3NonRegularCatalan, unop_mkEnd] at h2
    revert h2; decide
  refine ⟨⟨⟨fin3NonRegularCatalan, 1, hne⟩⟩, fun hreg ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hreg fin3NonRegularCatalan
  refine fin3NonRegular_not_mul_eq (catalanToOrderDecreasing (Fin 3) β) ?_
  simpa only [map_mul] using congrArg (catalanToOrderDecreasing (Fin 3)) hβ.eq

/-- `Semigroup.orderReversing (Fin 2)` is not closed under multiplication. -/
theorem exists_orderReversing_mul_notMem_fin2 :
    ∃ α β : (Function.End (Fin 2))ᵐᵒᵖ,
      α ∈ orderReversing (Fin 2) ∧ β ∈ orderReversing (Fin 2) ∧ α * β ∉ orderReversing (Fin 2) :=
  let σ : (Function.End (Fin 2))ᵐᵒᵖ := mkEnd (fun i : Fin 2 ↦ 1 - i)
  have hσ : σ ∈ orderReversing (Fin 2) := fun a b h ↦ by
    simp only [σ, unop_mkEnd]; revert a b h; decide
  ⟨σ, σ, hσ, hσ, fun hmul ↦ by
    have h01 : (σ * σ).unop 1 ≤ (σ * σ).unop 0 := hmul (by decide : (0 : Fin 2) ≤ 1)
    revert h01; decide⟩

/-- Sharpness of `[Finite X]` for idempotent generation: `Semigroup.orderDecreasing ℤ` is not
generated by its idempotents. -/
theorem closure_idempotents_orderDecreasing_int_ne_top :
    Subsemigroup.closure {e : orderDecreasing ℤ | IsIdempotentElem e} ≠ ⊤ := by
  let pred : orderDecreasing ℤ :=
    ⟨mkEnd (· - 1), fun n ↦ Int.sub_le_self n zero_le_one⟩
  let nonInjOrOne : Subsemigroup (orderDecreasing ℤ) :=
    { carrier := {α : orderDecreasing ℤ | α = 1 ∨ ¬ Function.Injective α.val.unop}
      mul_mem' := by
        rintro α β (rfl | hα) hβ
        · rwa [one_mul]
        · right
          intro hinj
          apply hα
          intro x y hxy
          exact hinj (congrArg β.val.unop hxy) }
  have hle : Subsemigroup.closure {e : orderDecreasing ℤ | IsIdempotentElem e} ≤ nonInjOrOne := by
    refine Subsemigroup.closure_le.mpr fun e he ↦ ?_
    by_cases h1 : e = 1
    · exact Or.inl h1
    · right
      intro hinj
      apply h1
      refine orderDecreasing_ext fun x ↦ ?_
      exact hinj (orderDecreasing_isIdempotentElem_iff_apply.mp he x)
  intro htop
  have hmem : pred ∈ nonInjOrOne := hle (htop ▸ Subsemigroup.mem_top pred)
  rcases hmem with h1 | hnot
  · have h0 : (0 : ℤ) - 1 = 0 := congrArg (fun γ : orderDecreasing ℤ ↦ γ.val.unop 0) h1
    omega
  · exact hnot (fun x y hxy ↦ by change x - 1 = y - 1 at hxy; omega)

end Witnesses

end Semigroup
