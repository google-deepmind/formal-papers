module

public import PaperLib.GroupTheory.Semigroup.Regular
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import PaperLib.Order.Hom.LexicographicFiber

/-!
# Order-Preserving Transformation Monoids

This module develops the semigroup-theoretic and order-theoretic structure of the monoid
`Semigroup.orderPreserving X` of order-preserving (monotone) self-maps on a preordered type `X`,
realized in diagram order as a submonoid of `(Function.End X)ᵐᵒᵖ`, alongside its
function-composition opposite `Semigroup.orderPreservingFun X`:

1. **Carriers, evaluations, and transport (`[Preorder X]`)**:
   `Semigroup.orderPreserving X`, `Semigroup.orderPreservingFun X`, the opposite monoid equivalence
   `Semigroup.orderPreservingMulOppositeEquiv X`, bundled monotone evaluation
   `Semigroup.orderPreservingEval`, the bijection `Semigroup.orderPreservingEquivOrderHom X` onto
   `X →o X`, transport `OrderIso.orderPreservingMulEquiv e` along order isomorphisms, idempotent
   characterization (`Semigroup.orderPreserving_isIdempotentElem_iff`), unit characterization
   (`Semigroup.isUnit_orderPreserving_iff`), fiber convexity over partial orders
   (`Semigroup.orderPreserving_ordConnected_preimage_singleton`), and `Finite`/`Fintype` instances.
2. **Von Neumann regularity on finite chains (`[LinearOrder X] [Finite X]`)**:
   `Semigroup.isRegular_orderPreserving`, `Semigroup.isRegularSubsemigroup_orderPreserving`, and
   `Semigroup.isRegular_orderPreservingFun`, constructed by taking a monotone section on the
   finite image and clamping off-range points to the next range element (or the maximum of the
   range).
3. **Green's relations, combinatoriality, and rank characterization
   (`[LinearOrder X] [Finite X]`)**:
   inheritance of $\mathcal{L}$ and $\mathcal{R}$ from `(Function.End X)ᵐᵒᵖ`
   (`Semigroup.orderPreserving_greenL_iff_range_eq`, `Semigroup.orderPreserving_greenR_iff_ker_eq`,
   and their preorders), uniqueness from range and kernel
   (`Semigroup.orderPreserving_eq_of_range_eq_of_ker_eq`), fiber-cardinality rigidity
   (`Semigroup.orderPreserving_eq_iff_forall_natCard_fiber_eq`), combinatoriality /
   $\mathcal{H}$-triviality (`Semigroup.isCombinatorial_orderPreserving`,
   `Semigroup.isCombinatorial_orderPreservingFun`), triviality of units
   (`Semigroup.isUnit_orderPreserving_iff_eq_one`), rank characterization of $\mathcal{D}$ and
   $\mathcal{J}$ (`Semigroup.orderPreserving_greenD_iff_ncard_range_eq`,
   `Semigroup.orderPreserving_greenD_iff_greenJ`, and the `[Fintype X]` specialization
   `Semigroup.orderPreserving_greenD_iff_card_image_eq`), and dual characterizations for
   `orderPreservingFun X`.
4. **`[Nontrivial]` and hypothesis-sharpness witnesses**:
   explicit witnesses on `Fin 3` and `Fin 2` establishing nontriviality, non-commutativity, failure
   of unique inverses, idempotent vs. non-idempotent elements in the rank-$2$ $\mathcal{D}$-class,
   and two-way separation of $\mathcal{L}$ and $\mathcal{R}$; plus counterexamples on
   `Fin 2 ⊕ Unit`, `Unit ⊕ Unit`, $\mathbb{Q}$, and $\mathbb{Z}$ showing that neither
   `[LinearOrder X]` nor `[Finite X]` can be dropped in regularity or combinatoriality.

## Main declarations

- `Semigroup.orderPreserving`, `Semigroup.orderPreservingFun`,
  `Semigroup.orderPreservingMulOppositeEquiv`, `Semigroup.orderPreservingEval`,
  `Semigroup.orderPreservingEquivOrderHom`, `OrderIso.orderPreservingMulEquiv`: carriers,
  evaluations, and order-isomorphism transport.
- `Semigroup.orderPreserving_isIdempotentElem_iff`, `Semigroup.isUnit_orderPreserving_iff`,
  `Semigroup.orderPreserving_ordConnected_preimage_singleton`: general preorder/poset properties.
- `Semigroup.isRegular_orderPreserving`, `Semigroup.isRegularSubsemigroup_orderPreserving`,
  `Semigroup.isRegular_orderPreservingFun`: von Neumann regularity on finite chains.
- `Semigroup.orderPreserving_greenLLE_iff_range_subset`,
  `Semigroup.orderPreserving_greenL_iff_range_eq`, `Semigroup.orderPreserving_greenRLE_iff_ker_le`,
  `Semigroup.orderPreserving_greenR_iff_ker_eq`, `Semigroup.orderPreserving_greenH_iff`,
  `Semigroup.orderPreserving_eq_of_range_eq_of_ker_eq`,
  `Semigroup.orderPreserving_eq_iff_forall_natCard_fiber_eq`,
  `Semigroup.isCombinatorial_orderPreserving`, `Semigroup.isCombinatorial_orderPreservingFun`,
  `Semigroup.orderPreserving_greenD_iff_ncard_range_eq`,
  `Semigroup.orderPreserving_greenD_iff_greenJ`,
  `Semigroup.orderPreserving_greenD_iff_card_image_eq`: Green's relations and combinatoriality.
- `Semigroup.nontrivial_orderPreserving_fin3`,
  `Semigroup.not_hasUniqueInverses_orderPreserving_fin3`,
  `Semigroup.exists_isIdempotentElem_and_not_isIdempotentElem_greenDClass_fin3`,
  `Semigroup.exists_greenR_and_not_greenL_orderPreserving_fin2`,
  `Semigroup.exists_greenL_and_not_greenR_orderPreserving_fin3`,
  `Semigroup.not_isRegular_orderPreserving_fin2SumUnit`,
  `Semigroup.not_isCombinatorial_orderPreserving_unitSumUnit`,
  `Semigroup.not_isRegular_orderPreserving_rat`,
  `Semigroup.not_isCombinatorial_orderPreserving_int`: concrete and sharpness witnesses.

## References

* Peter M. Higgins, *Balanced weightings and permutation matchings applied to the monoid of
  order-preserving mappings*, arXiv:2610.01912 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Order-Preserving Transformation Monoids and Basic API -/

section CarriersAndBasicAPI

/-- The monoid $O(X)$ of order-preserving (monotone) transformations on a preordered type $X$,
realized as a submonoid of `(Function.End X)ᵐᵒᵖ` so that multiplication follows diagram order:
$(\alpha \beta)(x) = \beta(\alpha(x))$. -/
def orderPreserving (X : Type*) [Preorder X] : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | Monotone α.unop}
  one_mem' := monotone_id
  mul_mem' {_ _} hα hβ := hβ.comp hα

/-- Definitional unfolding of `Semigroup.orderPreserving`. -/
lemma orderPreserving_def (X : Type*) [Preorder X] :
    (orderPreserving X : Set (Function.End X)ᵐᵒᵖ) = {α : (Function.End X)ᵐᵒᵖ | Monotone α.unop} :=
  rfl

/-- Membership characterization for `Semigroup.orderPreserving`. -/
@[simp, grind =] theorem mem_orderPreserving_iff {X : Type*} [Preorder X]
    {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ orderPreserving X ↔ Monotone α.unop :=
  Iff.rfl

/-- The monoid of order-preserving transformations on $X$ in function-composition order, realized
as a submonoid of `Function.End X`. -/
def orderPreservingFun (X : Type*) [Preorder X] : Submonoid (Function.End X) where
  carrier := {f : Function.End X | Monotone f}
  one_mem' := monotone_id
  mul_mem' {_ _} hf hg := hf.comp hg

/-- Definitional unfolding of `Semigroup.orderPreservingFun`. -/
lemma orderPreservingFun_def (X : Type*) [Preorder X] :
    (orderPreservingFun X : Set (Function.End X)) = {f : Function.End X | Monotone f} :=
  rfl

/-- Membership characterization for `Semigroup.orderPreservingFun`. -/
@[simp, grind =] theorem mem_orderPreservingFun_iff {X : Type*} [Preorder X]
    {f : Function.End X} :
    f ∈ orderPreservingFun X ↔ Monotone f :=
  Iff.rfl

/-- Canonical multiplicative equivalence `(orderPreserving X)ᵐᵒᵖ ≃* orderPreservingFun X` between
the opposite of diagram-order monotone transformations and composition-order monotone
transformations. -/
def orderPreservingMulOppositeEquiv (X : Type*) [Preorder X] :
    (orderPreserving X)ᵐᵒᵖ ≃* orderPreservingFun X where
  toFun α := ⟨α.unop.val.unop, α.unop.property⟩
  invFun f := MulOpposite.op ⟨MulOpposite.op f.val, f.property⟩
  left_inv _ := MulOpposite.unop_injective (Subtype.ext (MulOpposite.op_unop _))
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Semigroup.orderPreservingMulOppositeEquiv`. -/
lemma orderPreservingMulOppositeEquiv_def (X : Type*) [Preorder X]
    (α : (orderPreserving X)ᵐᵒᵖ) :
    orderPreservingMulOppositeEquiv X α = ⟨α.unop.val.unop, α.unop.property⟩ :=
  rfl

/-- Underlying function of `Semigroup.orderPreservingMulOppositeEquiv`. -/
@[simp, grind =] theorem orderPreservingMulOppositeEquiv_apply {X : Type*} [Preorder X]
    (α : (orderPreserving X)ᵐᵒᵖ) :
    (orderPreservingMulOppositeEquiv X α).val = α.unop.val.unop :=
  rfl

/-- Inverse evaluation of `Semigroup.orderPreservingMulOppositeEquiv`. -/
@[simp, grind =] theorem orderPreservingMulOppositeEquiv_symm_apply {X : Type*} [Preorder X]
    (f : orderPreservingFun X) :
    (orderPreservingMulOppositeEquiv X).symm f =
        MulOpposite.op ⟨MulOpposite.op f.val, f.property⟩ :=
  rfl

/-- Extensionality for `Semigroup.orderPreservingFun` via pointwise evaluation. -/
theorem orderPreservingFun_ext {X : Type*} [Preorder X] {f g : orderPreservingFun X}
    (h : ∀ x : X, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

/-- Bundled monotone evaluation of an element `α : orderPreserving X` as an `OrderHom` `X →o X`.
-/
def orderPreservingEval {X : Type*} [Preorder X] (α : orderPreserving X) : X →o X :=
  ⟨α.val.unop, α.property⟩

/-- Definitional unfolding of `Semigroup.orderPreservingEval`. -/
lemma orderPreservingEval_def {X : Type*} [Preorder X] (α : orderPreserving X) :
    orderPreservingEval α = ⟨α.val.unop, α.property⟩ :=
  rfl

/-- Pointwise evaluation of `Semigroup.orderPreservingEval`. -/
@[simp, grind =] theorem orderPreservingEval_apply {X : Type*} [Preorder X]
    (α : orderPreserving X) (x : X) :
    orderPreservingEval α x = α.val.unop x :=
  rfl

/-- `Semigroup.orderPreservingEval` sends `1` to `OrderHom.id`. -/
@[simp, grind =] theorem orderPreservingEval_one {X : Type*} [Preorder X] :
    orderPreservingEval (1 : orderPreserving X) = OrderHom.id :=
  rfl

/-- `Semigroup.orderPreservingEval` reverses composition into diagram-order composition. -/
@[simp, grind =] theorem orderPreservingEval_mul {X : Type*} [Preorder X]
    (α β : orderPreserving X) :
    orderPreservingEval (α * β) = (orderPreservingEval β).comp (orderPreservingEval α) :=
  rfl

/-- Every element of `Semigroup.orderPreserving X` acts monotonically on `X`. -/
theorem orderPreservingEval_monotone {X : Type*} [Preorder X] (α : orderPreserving X) :
    Monotone (orderPreservingEval α) :=
  α.property

/-- Extensionality for `Semigroup.orderPreserving X` via pointwise evaluation. -/
theorem orderPreserving_ext {X : Type*} [Preorder X] {α β : orderPreserving X}
    (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- `Semigroup.orderPreservingEval` is injective. -/
theorem orderPreservingEval_injective {X : Type*} [Preorder X] :
    Function.Injective (orderPreservingEval (X := X)) := fun _ _ h ↦
  orderPreserving_ext (DFunLike.congr_fun h)

/-- Equivalence identifying `Semigroup.orderPreserving X` with `X →o X`. -/
def orderPreservingEquivOrderHom (X : Type*) [Preorder X] :
    orderPreserving X ≃ (X →o X) where
  toFun := orderPreservingEval
  invFun f := ⟨MulOpposite.op (f : X → X), f.monotone⟩
  left_inv _ := Subtype.ext (MulOpposite.op_unop _)
  right_inv _ := rfl

/-- Definitional unfolding of `Semigroup.orderPreservingEquivOrderHom`. -/
lemma orderPreservingEquivOrderHom_def (X : Type*) [Preorder X] (α : orderPreserving X) :
    orderPreservingEquivOrderHom X α = orderPreservingEval α :=
  rfl

/-- Pointwise evaluation of `Semigroup.orderPreservingEquivOrderHom`. -/
@[simp, grind =] theorem orderPreservingEquivOrderHom_apply {X : Type*} [Preorder X]
    (α : orderPreserving X) (x : X) :
    orderPreservingEquivOrderHom X α x = α.val.unop x :=
  rfl

/-- `Semigroup.orderPreservingEquivOrderHom` sends `1` to `OrderHom.id`. -/
@[simp, grind =] theorem orderPreservingEquivOrderHom_one {X : Type*} [Preorder X] :
    orderPreservingEquivOrderHom X 1 = OrderHom.id :=
  rfl

/-- `Semigroup.orderPreservingEquivOrderHom` sends products to reversed `OrderHom.comp`. -/
@[simp, grind =] theorem orderPreservingEquivOrderHom_mul {X : Type*} [Preorder X]
    (α β : orderPreserving X) :
    orderPreservingEquivOrderHom X (α * β) =
      (orderPreservingEquivOrderHom X β).comp (orderPreservingEquivOrderHom X α) :=
  rfl

/-- Pointwise evaluation of `(Semigroup.orderPreservingEquivOrderHom X).symm`. -/
@[simp, grind =] theorem orderPreservingEquivOrderHom_symm_apply {X : Type*} [Preorder X]
    (f : X →o X) (x : X) :
    ((orderPreservingEquivOrderHom X).symm f).val.unop x = f x :=
  rfl

/-- Inverse of `OrderHom.id` under `Semigroup.orderPreservingEquivOrderHom` is `1`. -/
@[simp, grind =] theorem orderPreservingEquivOrderHom_symm_id (X : Type*) [Preorder X] :
    (orderPreservingEquivOrderHom X).symm OrderHom.id = 1 :=
  rfl

/-- Inverse of a composition under `Semigroup.orderPreservingEquivOrderHom` reverses factors. -/
@[simp, grind =] theorem orderPreservingEquivOrderHom_symm_comp {X : Type*} [Preorder X]
    (f g : X →o X) :
    (orderPreservingEquivOrderHom X).symm (g.comp f) =
      (orderPreservingEquivOrderHom X).symm f * (orderPreservingEquivOrderHom X).symm g :=
  rfl

end CarriersAndBasicAPI

end Semigroup

namespace OrderIso

section OrderPreservingTransport

open Semigroup

/-- Transport of order-preserving transformation monoids along an order isomorphism `e : X ≃o Y`,
conjugating `α` to `y ↦ e (α (e.symm y))`. -/
def orderPreservingMulEquiv {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) :
    orderPreserving X ≃* orderPreserving Y where
  toFun α :=
    ⟨MulOpposite.op (fun y ↦ e (α.val.unop (e.symm y))), e.monotone.comp
        (α.property.comp e.symm.monotone)⟩
  invFun β :=
    ⟨MulOpposite.op (fun x ↦ e.symm (β.val.unop (e x))), e.symm.monotone.comp
        (β.property.comp e.monotone)⟩
  left_inv α := orderPreserving_ext fun x ↦ by
    change e.symm (e (α.val.unop (e.symm (e x)))) = α.val.unop x
    simp only [symm_apply_apply]
  right_inv β := orderPreserving_ext fun y ↦ by
    change e (e.symm (β.val.unop (e (e.symm y)))) = β.val.unop y
    simp only [apply_symm_apply]
  map_mul' α β := orderPreserving_ext fun y ↦ by
    change e (β.val.unop (α.val.unop (e.symm y))) =
        e (β.val.unop (e.symm (e (α.val.unop (e.symm y)))))
    rw [symm_apply_apply]

/-- Definitional unfolding of `OrderIso.orderPreservingMulEquiv`. -/
lemma orderPreservingMulEquiv_def {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y)
    (α : orderPreserving X) :
    e.orderPreservingMulEquiv α =
      ⟨MulOpposite.op (fun y ↦ e (α.val.unop (e.symm y))),
        e.monotone.comp (α.property.comp e.symm.monotone)⟩ :=
  rfl

/-- Pointwise evaluation of `OrderIso.orderPreservingMulEquiv`. -/
@[simp, grind =] theorem orderPreservingMulEquiv_apply {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) (α : orderPreserving X) (y : Y) :
    (e.orderPreservingMulEquiv α).val.unop y = e (α.val.unop (e.symm y)) :=
  rfl

/-- Pointwise evaluation of `(OrderIso.orderPreservingMulEquiv e).symm`. -/
@[simp, grind =] theorem orderPreservingMulEquiv_symm_apply {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) (β : orderPreserving Y) (x : X) :
    (e.orderPreservingMulEquiv.symm β).val.unop x = e.symm (β.val.unop (e x)) :=
  rfl

/-- `OrderIso.orderPreservingMulEquiv` on `OrderIso.refl X` is the identity isomorphism. -/
@[simp, grind =] theorem orderPreservingMulEquiv_refl (X : Type*) [Preorder X] :
    (OrderIso.refl X).orderPreservingMulEquiv = MulEquiv.refl (orderPreserving X) :=
  MulEquiv.ext fun _ ↦ orderPreserving_ext fun _ ↦ rfl

/-- `OrderIso.orderPreservingMulEquiv` respects `OrderIso.trans`. -/
theorem orderPreservingMulEquiv_trans {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z]
    (e₁ : X ≃o Y) (e₂ : Y ≃o Z) :
    (e₁.trans e₂).orderPreservingMulEquiv =
      e₁.orderPreservingMulEquiv.trans e₂.orderPreservingMulEquiv :=
  MulEquiv.ext fun _ ↦ orderPreserving_ext fun _ ↦ rfl

/-- The inverse of `e.orderPreservingMulEquiv` is `e.symm.orderPreservingMulEquiv`. -/
theorem orderPreservingMulEquiv_symm {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) :
    e.orderPreservingMulEquiv.symm = e.symm.orderPreservingMulEquiv :=
  MulEquiv.ext fun _ ↦ orderPreserving_ext fun _ ↦ rfl

end OrderPreservingTransport

end OrderIso

namespace Semigroup

section PreorderProperties

/-- Pointwise characterization of idempotents in `Semigroup.orderPreserving X`:
$\alpha^2 = \alpha \iff \forall x \in X,\, \alpha(\alpha(x)) = \alpha(x)$. -/
theorem orderPreserving_isIdempotentElem_iff_apply {X : Type*} [Preorder X]
    {α : orderPreserving X} :
    IsIdempotentElem α ↔ ∀ x : X, α.val.unop (α.val.unop x) = α.val.unop x := by
  refine ⟨fun h x ↦ congrArg (fun γ : orderPreserving X ↦ γ.val.unop x) h.eq,
    fun h ↦ orderPreserving_ext h⟩

/-- Range-fixed characterization of idempotents in `Semigroup.orderPreserving X`:
$\alpha^2 = \alpha \iff \forall y \in \mathrm{range}(\alpha),\, \alpha(y) = y$. -/
theorem orderPreserving_isIdempotentElem_iff {X : Type*} [Preorder X]
    {α : orderPreserving X} :
    IsIdempotentElem α ↔ ∀ y ∈ Set.range α.val.unop, α.val.unop y = y := by
  rw [orderPreserving_isIdempotentElem_iff_apply]
  exact ⟨fun h _ ⟨x, hx⟩ ↦ hx ▸ h x, fun h x ↦ h (α.val.unop x) ⟨x, rfl⟩⟩

/-- Units of `Semigroup.orderPreserving X` are precisely the order automorphisms of $X$. -/
theorem isUnit_orderPreserving_iff {X : Type*} [Preorder X] {α : orderPreserving X} :
    IsUnit α ↔ ∃ e : X ≃o X, ∀ x : X, α.val.unop x = e x := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hleft : ∀ x : X,
        (↑u⁻¹ : orderPreserving X).val.unop ((u : orderPreserving X).val.unop x) = x :=
      fun x ↦ congrArg (fun γ : orderPreserving X ↦ γ.val.unop x) u.mul_inv
    have hright : ∀ x : X,
        (u : orderPreserving X).val.unop ((↑u⁻¹ : orderPreserving X).val.unop x) = x :=
      fun x ↦ congrArg (fun γ : orderPreserving X ↦ γ.val.unop x) u.inv_mul
    refine ⟨⟨⟨α.val.unop, (↑u⁻¹ : orderPreserving X).val.unop,
        fun x ↦ by rw [← hu]; exact hleft x, fun x ↦ by rw [← hu]; exact hright x⟩,
      fun {x y} ↦ ⟨fun h ↦ by
        have h' := (↑u⁻¹ : orderPreserving X).property h
        have h'' : (↑u⁻¹ : orderPreserving X).val.unop (α.val.unop x) ≤
            (↑u⁻¹ : orderPreserving X).val.unop (α.val.unop y) := h'
        rw [← hu, hleft x, hleft y] at h''
        exact h'', fun h ↦ α.property h⟩⟩, fun _ ↦ rfl⟩
  · refine ⟨{ val := α
              inv := ⟨MulOpposite.op (e.symm : X → X), e.symm.monotone⟩
              val_inv := orderPreserving_ext fun x ↦ by
                change e.symm (α.val.unop x) = x
                rw [he, e.symm_apply_apply]
              inv_val := orderPreserving_ext fun x ↦ by
                change α.val.unop (e.symm x) = x
                rw [he, e.apply_symm_apply] }, rfl⟩

/-- Every fiber `(orderPreservingEval α) ⁻¹' {y}` over a partial order `X` is order-connected. -/
theorem orderPreserving_ordConnected_preimage_singleton {X : Type*} [PartialOrder X]
    (α : orderPreserving X) (y : X) :
    Set.OrdConnected ((orderPreservingEval α) ⁻¹' ({y} : Set X)) :=
  OrderHom.ordConnected_preimage_singleton (orderPreservingEval α) y

/-- Every point fiber `{x : X | α.1.unop x = y}` over a partial order `X` is order-connected. -/
theorem orderPreserving_ordConnected_setOf_apply_eq {X : Type*} [PartialOrder X]
    (α : orderPreserving X) (y : X) :
    Set.OrdConnected {x : X | α.val.unop x = y} :=
  orderPreserving_ordConnected_preimage_singleton α y

/-- When `X` is finite, `Semigroup.orderPreserving X` is finite. -/
instance instFiniteOrderPreserving {X : Type*} [Preorder X] [Finite X] :
    Finite (orderPreserving X) :=
  Finite.of_injective (fun (α : orderPreserving X) (x : X) ↦ α.val.unop x)
    fun _ _ h ↦ orderPreserving_ext (congrFun h)

/-- When `X` is finite, `Semigroup.orderPreservingFun X` is finite. -/
instance instFiniteOrderPreservingFun {X : Type*} [Preorder X] [Finite X] :
    Finite (orderPreservingFun X) :=
  Finite.of_injective (fun (f : orderPreservingFun X) (x : X) ↦ f.val x)
    fun _ _ h ↦ orderPreservingFun_ext (congrFun h)

/-- Computable `Fintype` instance on `Semigroup.orderPreserving X` when `[Fintype X]` and
decidable `≤` are available. -/
instance instFintypeOrderPreserving {X : Type*} [Preorder X] [Fintype X]
    [DecidableRel ((· ≤ ·) : X → X → Prop)] [DecidableEq X] :
    Fintype (orderPreserving X) :=
  Fintype.ofEquiv {f : X → X // Monotone f}
    { toFun := fun f ↦ ⟨MulOpposite.op f.val, f.property⟩
      invFun := fun α ↦ ⟨α.val.unop, α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ orderPreserving_ext fun _ ↦ rfl }

end PreorderProperties

/-! ### 2. Von Neumann Regularity on Finite Linear Orders -/

section Regularity

/-- On any finite linear order `X`, the monoid `Semigroup.orderPreserving X` is von Neumann
regular. -/
theorem isRegular_orderPreserving (X : Type*) [LinearOrder X] [Finite X] :
    IsRegular (orderPreserving X) := by
  classical
  intro α
  by_cases hne : IsEmpty X
  · exact ⟨α, orderPreserving_ext fun x ↦ (IsEmpty.false x).elim⟩
  have hX : Nonempty X := not_isEmpty_iff.mp hne
  cases nonempty_fintype X
  let f : X → X := α.val.unop
  let R : Finset X := Finset.image f Finset.univ
  have hR : R.Nonempty := ⟨f (Classical.arbitrary X), Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let s : X → X := fun y ↦
    if hy : y ∈ R then Classical.choose (Finset.mem_image.mp hy) else Classical.arbitrary X
  have hs_spec : ∀ {y : X}, y ∈ R → f (s y) = y := fun {y} hy ↦ by
    simp only [s, hy, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.mem_image.mp hy)).2
  have hs_mono : ∀ {y₁ y₂ : X}, y₁ ∈ R → y₂ ∈ R → y₁ ≤ y₂ → s y₁ ≤ s y₂ :=
    fun {y₁ y₂} hy₁ hy₂ hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · by_contra! hgt
        have hle' : f (s y₂) ≤ f (s y₁) := α.property hgt.le
        rw [hs_spec hy₁, hs_spec hy₂] at hle'
        exact not_le_of_gt hlt hle'
  let U : X → Finset X := fun y ↦ R.filter (fun z ↦ y ≤ z)
  let g : X → X := fun y ↦
    if hU : (U y).Nonempty then s ((U y).min' hU) else s (R.max' hR)
  have hg_mono : Monotone g := fun y₁ y₂ hy ↦ by
    have hsub : U y₂ ⊆ U y₁ := fun z hz ↦ by
      simp only [U, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hy.trans hz.2⟩
    by_cases h₁ : (U y₁).Nonempty <;> by_cases h₂ : (U y₂).Nonempty
    · simp only [g, h₁, h₂, ↓reduceDIte]
      have hmem₁ : (U y₁).min' h₁ ∈ R := (Finset.mem_filter.mp (Finset.min'_mem _ h₁)).1
      have hmem₂ : (U y₂).min' h₂ ∈ R := (Finset.mem_filter.mp (Finset.min'_mem _ h₂)).1
      exact hs_mono hmem₁ hmem₂ (Finset.min'_le _ _ (hsub (Finset.min'_mem _ h₂)))
    · simp only [g, h₁, h₂, ↓reduceDIte]
      have hmem₁ : (U y₁).min' h₁ ∈ R := (Finset.mem_filter.mp (Finset.min'_mem _ h₁)).1
      exact hs_mono hmem₁ (Finset.max'_mem R hR) (Finset.le_max' R _ hmem₁)
    · exact (h₁ (h₂.mono hsub)).elim
    · simp only [g, h₁, h₂, ↓reduceDIte, le_rfl]
  refine ⟨⟨MulOpposite.op g, hg_mono⟩, orderPreserving_ext fun x ↦ ?_⟩
  change f (g (f x)) = f x
  have hfxR : f x ∈ R := Finset.mem_image_of_mem f (Finset.mem_univ x)
  have hU : (U (f x)).Nonempty := ⟨f x, Finset.mem_filter.mpr ⟨hfxR, le_rfl⟩⟩
  have hmin_eq : (U (f x)).min' hU = f x := by
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hfxR, le_rfl⟩)) ?_
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hU)).2
  simp only [g, hU, ↓reduceDIte, hmin_eq]
  exact hs_spec hfxR

/-- On any finite linear order `X`, `(Semigroup.orderPreserving X).toSubsemigroup` is a regular
subsemigroup of `(Function.End X)ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_orderPreserving (X : Type*) [LinearOrder X] [Finite X] :
    IsRegularSubsemigroup (orderPreserving X).toSubsemigroup := by
  rw [isRegularSubsemigroup_iff]
  intro a ha
  obtain ⟨x, hx⟩ := isRegular_orderPreserving X ⟨a, ha⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- On any finite linear order `X`, `Semigroup.orderPreservingFun X` is von Neumann regular. -/
theorem isRegular_orderPreservingFun (X : Type*) [LinearOrder X] [Finite X] :
    IsRegular (orderPreservingFun X) :=
  (orderPreservingMulOppositeEquiv X).isRegular_iff.mp
    (isRegular_mulOpposite_iff.mpr (isRegular_orderPreserving X))

end Regularity

/-! ### 3. Green's Relations, Idempotents, Combinatoriality, and Rank -/

section GreenRelationsAndCombinatoriality

private def orderPreservingSubsemigroupEquiv (X : Type*) [Preorder X] :
    orderPreserving X ≃* (orderPreserving X).toSubsemigroup where
  toFun α := ⟨α.val, α.property⟩
  invFun α := ⟨α.val, α.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

section LinearFinite

variable {X : Type*} [LinearOrder X] [Finite X]

/-- In `Semigroup.orderPreserving X` on a finite linear order, `GreenLLE α β` holds iff
`Set.range α.1.unop ⊆ Set.range β.1.unop`. -/
theorem orderPreserving_greenLLE_iff_range_subset {α β : orderPreserving X} :
    GreenLLE α β ↔ Set.range α.val.unop ⊆ Set.range β.val.unop := by
  rw [← (orderPreservingSubsemigroupEquiv X).greenLLE_iff,
    (isRegularSubsemigroup_orderPreserving X).greenLLE_iff]
  change GreenLLE α.val β.val ↔ _
  rw [← MulOpposite.op_unop α.val, ← MulOpposite.op_unop β.val, endOp_greenLLE_iff_range_subset,
    MulOpposite.unop_op, MulOpposite.unop_op]

/-- In `Semigroup.orderPreserving X` on a finite linear order, `GreenL α β` holds iff
`Set.range α.1.unop = Set.range β.1.unop`. -/
theorem orderPreserving_greenL_iff_range_eq {α β : orderPreserving X} :
    GreenL α β ↔ Set.range α.val.unop = Set.range β.val.unop := by
  rw [← (orderPreservingSubsemigroupEquiv X).greenL_iff,
    (isRegularSubsemigroup_orderPreserving X).greenL_iff]
  change GreenL α.val β.val ↔ _
  rw [← MulOpposite.op_unop α.val, ← MulOpposite.op_unop β.val, endOp_greenL_iff_range_eq,
    MulOpposite.unop_op, MulOpposite.unop_op]

/-- In `Semigroup.orderPreserving X` on a finite linear order, `GreenRLE α β` holds iff
`Setoid.ker β.1.unop ≤ Setoid.ker α.1.unop`. -/
theorem orderPreserving_greenRLE_iff_ker_le {α β : orderPreserving X} :
    GreenRLE α β ↔ Setoid.ker β.val.unop ≤ Setoid.ker α.val.unop := by
  rw [← (orderPreservingSubsemigroupEquiv X).greenRLE_iff,
    (isRegularSubsemigroup_orderPreserving X).greenRLE_iff]
  change GreenRLE α.val β.val ↔ _
  rw [← MulOpposite.op_unop α.val, ← MulOpposite.op_unop β.val, endOp_greenRLE_iff_ker_le,
    MulOpposite.unop_op, MulOpposite.unop_op]

/-- In `Semigroup.orderPreserving X` on a finite linear order, `GreenRLE α β` holds iff
`toKernelPartitionOrder α.1.unop ≤ toKernelPartitionOrder β.1.unop`. -/
theorem orderPreserving_greenRLE_iff_toKernelPartitionOrder_le {α β : orderPreserving X} :
    GreenRLE α β ↔
      toKernelPartitionOrder α.val.unop ≤ toKernelPartitionOrder β.val.unop :=
  orderPreserving_greenRLE_iff_ker_le

/-- In `Semigroup.orderPreserving X` on a finite linear order, `GreenR α β` holds iff
`Setoid.ker α.1.unop = Setoid.ker β.1.unop`. -/
theorem orderPreserving_greenR_iff_ker_eq {α β : orderPreserving X} :
    GreenR α β ↔ Setoid.ker α.val.unop = Setoid.ker β.val.unop := by
  rw [← (orderPreservingSubsemigroupEquiv X).greenR_iff,
    (isRegularSubsemigroup_orderPreserving X).greenR_iff]
  change GreenR α.val β.val ↔ _
  rw [← MulOpposite.op_unop α.val, ← MulOpposite.op_unop β.val, endOp_greenR_iff_ker_eq,
    MulOpposite.unop_op, MulOpposite.unop_op]

/-- In `Semigroup.orderPreserving X` on a finite linear order, `GreenH α β` holds iff `α` and `β`
have equal ranges and equal kernels. -/
theorem orderPreserving_greenH_iff {α β : orderPreserving X} :
    GreenH α β ↔ Set.range α.val.unop = Set.range β.val.unop ∧
      Setoid.ker α.val.unop = Setoid.ker β.val.unop := by
  rw [greenH_iff, orderPreserving_greenL_iff_range_eq, orderPreserving_greenR_iff_ker_eq]

/-- On a finite linear order `X`, an order-preserving transformation is uniquely determined by its
range and its kernel equivalence relation. -/
theorem orderPreserving_eq_of_range_eq_of_ker_eq {α β : orderPreserving X}
    (hr : Set.range α.val.unop = Set.range β.val.unop)
    (hk : Setoid.ker α.val.unop = Setoid.ker β.val.unop) : α = β := by
  classical
  have hker : ∀ x₁ x₂ : X, α.val.unop x₁ = α.val.unop x₂ ↔ β.val.unop x₁ = β.val.unop x₂ :=
    fun x₁ x₂ ↦ by
      change Setoid.ker α.val.unop x₁ x₂ ↔ Setoid.ker β.val.unop x₁ x₂
      rw [hk]
  have hle_iff : ∀ x₁ x₂ : X, α.val.unop x₁ ≤ α.val.unop x₂ ↔ β.val.unop x₁ ≤ β.val.unop x₂ :=
    fun x₁ x₂ ↦ by
      rcases le_total x₁ x₂ with h | h
      · exact iff_of_true (α.property h) (β.property h)
      · exact ⟨fun hα ↦ (hker x₁ x₂).mp (le_antisymm hα (α.property h)) ▸ le_rfl,
          fun hβ ↦ (hker x₁ x₂).mpr (le_antisymm hβ (β.property h)) ▸ le_rfl⟩
  let toB : Set.range α.val.unop → Set.range α.val.unop := fun y ↦
    ⟨β.val.unop (Classical.choose y.property),
      (Set.ext_iff.mp hr (β.val.unop
          (Classical.choose y.property))).mpr ⟨Classical.choose y.property, rfl⟩⟩
  let toA : Set.range α.val.unop → Set.range α.val.unop := fun z ↦
    have hz : z.val ∈ Set.range β.val.unop := hr ▸ z.property
    ⟨α.val.unop (Classical.choose hz), ⟨Classical.choose hz, rfl⟩⟩
  let e : Set.range α.val.unop ≃o Set.range α.val.unop :=
    { toFun := toB
      invFun := toA
      left_inv := fun y ↦ Subtype.ext <| by
        have hz : (toB y).val ∈ Set.range β.val.unop := hr ▸ (toB y).property
        have hβ : β.val.unop (Classical.choose hz) = β.val.unop (Classical.choose y.property) :=
          Classical.choose_spec hz
        exact ((hker _ _).mpr hβ).trans (Classical.choose_spec y.property)
      right_inv := fun z ↦ Subtype.ext <| by
        have hz : z.val ∈ Set.range β.val.unop := hr ▸ z.property
        have hy : (toA z).val ∈ Set.range α.val.unop := (toA z).property
        have hα : α.val.unop (Classical.choose hy) = α.val.unop (Classical.choose hz) :=
          Classical.choose_spec hy
        exact ((hker _ _).mp hα).trans (Classical.choose_spec hz)
      map_rel_iff' := fun {y₁ y₂} ↦ by
        change β.val.unop (Classical.choose y₁.property) ≤
            β.val.unop (Classical.choose y₂.property) ↔ y₁.val ≤ y₂.val
        have h₁ : α.val.unop (Classical.choose y₁.property) = y₁.val :=
            Classical.choose_spec y₁.property
        have h₂ : α.val.unop (Classical.choose y₂.property) = y₂.val :=
            Classical.choose_spec y₂.property
        conv_rhs => rw [← h₁, ← h₂]
        exact (hle_iff (Classical.choose y₁.property) (Classical.choose y₂.property)).symm }
  have hsub : Subsingleton (Set.range α.val.unop ≃o Set.range α.val.unop) :=
    OrderIso.subsingleton_of_wellFoundedLT
  have he : e = OrderIso.refl _ := hsub.elim e (OrderIso.refl _)
  refine orderPreserving_ext fun x ↦ ?_
  have hmem : α.val.unop x ∈ Set.range α.val.unop := ⟨x, rfl⟩
  have hx := congrArg Subtype.val (DFunLike.congr_fun he ⟨α.val.unop x, hmem⟩)
  change β.val.unop (Classical.choose hmem) = α.val.unop x at hx
  have hkerx : β.val.unop (Classical.choose hmem) = β.val.unop x :=
    (hker (Classical.choose hmem) x).mp (Classical.choose_spec hmem)
  exact (hkerx.symm.trans hx).symm

/-- On a finite linear order `X`, two elements of `Semigroup.orderPreserving X` are equal iff all
of their fibers have equal `Nat.card`. -/
theorem orderPreserving_eq_iff_forall_natCard_fiber_eq {α β : orderPreserving X} :
    α = β ↔ ∀ y : X,
      Nat.card ((orderPreservingEval α).fiber y) = Nat.card ((orderPreservingEval β).fiber y) := by
  rw [← (orderPreservingEquivOrderHom X).apply_eq_iff_eq]
  exact OrderHom.eq_iff_forall_natCard_fiber_eq

/-- In `Semigroup.orderPreserving X` on a finite linear order, `GreenH α β ↔ α = β`. -/
theorem orderPreserving_greenH_iff_eq {α β : orderPreserving X} :
    GreenH α β ↔ α = β :=
  ⟨fun h ↦ let ⟨hr, hk⟩ := orderPreserving_greenH_iff.mp h
    orderPreserving_eq_of_range_eq_of_ker_eq hr hk, fun h ↦ h ▸ GreenH.refl α⟩

/-- On a finite linear order `X`, the only unit of `Semigroup.orderPreserving X` is `1`. -/
theorem isUnit_orderPreserving_iff_eq_one {α : orderPreserving X} : IsUnit α ↔ α = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  obtain ⟨e, he⟩ := isUnit_orderPreserving_iff.mp h
  have hsub : Subsingleton (X ≃o X) := OrderIso.subsingleton_of_wellFoundedLT
  have he1 : e = OrderIso.refl X := hsub.elim e (OrderIso.refl X)
  exact orderPreserving_ext fun x ↦ (he x).trans (congrArg (fun φ : X ≃o X ↦ φ x) he1)

omit [LinearOrder X] [Finite X] in
private lemma ncard_range_eq_ncard_range_of_ker_eq {f g : X → X}
    (hk : Setoid.ker f = Setoid.ker g) :
    (Set.range f).ncard = (Set.range g).ncard := by
  classical
  let φ : Quotient (Setoid.ker f) → Set.range f :=
    Quotient.lift (fun x ↦ ⟨f x, x, rfl⟩) fun _ _ h ↦ Subtype.ext h
  have hφ : Function.Bijective φ :=
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ hxy ↦
        Quotient.sound (congrArg Subtype.val hxy)) h,
      fun ⟨_, x, rfl⟩ ↦ ⟨Quotient.mk _ x, rfl⟩⟩
  let ψ : Quotient (Setoid.ker g) → Set.range g :=
    Quotient.lift (fun x ↦ ⟨g x, x, rfl⟩) fun _ _ h ↦ Subtype.ext h
  have hψ : Function.Bijective ψ :=
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ hxy ↦
        Quotient.sound (congrArg Subtype.val hxy)) h,
      fun ⟨_, x, rfl⟩ ↦ ⟨Quotient.mk _ x, rfl⟩⟩
  have he₁ : Nat.card (Quotient (Setoid.ker f)) = Nat.card (Set.range f) :=
    Nat.card_congr (Equiv.ofBijective φ hφ)
  have he₂ : Nat.card (Quotient (Setoid.ker g)) = Nat.card (Set.range g) :=
    Nat.card_congr (Equiv.ofBijective ψ hψ)
  simpa only [Nat.card_coe_set_eq] using he₁.symm.trans (hk ▸ he₂)

/-- On a finite linear order `X`, two order-preserving transformations are $\mathcal{D}$-related
iff their ranges have the same cardinality (`Set.ncard`). -/
theorem orderPreserving_greenD_iff_ncard_range_eq {α β : orderPreserving X} :
    GreenD α β ↔ (Set.range α.val.unop).ncard = (Set.range β.val.unop).ncard := by
  refine ⟨fun ⟨γ, hL, hR⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · rw [orderPreserving_greenL_iff_range_eq.mp hL]
    exact ncard_range_eq_ncard_range_of_ker_eq (orderPreserving_greenR_iff_ker_eq.mp hR)
  · have hnat : Nat.card (Set.range α.val.unop) = Nat.card (Set.range β.val.unop) := by
      simpa only [Nat.card_coe_set_eq] using hcard
    obtain ⟨e⟩ := OrderIso.nonempty_iff_natCard_eq.mpr hnat.symm
    let g : X → X := fun x ↦ (e ⟨β.val.unop x, x, rfl⟩).val
    have hg_mono : Monotone g := fun _ _ hx ↦ e.monotone (β.property hx)
    let γ : orderPreserving X := ⟨MulOpposite.op g, hg_mono⟩
    refine ⟨γ, orderPreserving_greenL_iff_range_eq.mpr ?_,
      orderPreserving_greenR_iff_ker_eq.mpr ?_⟩
    · ext y
      refine ⟨fun hy ↦ ?_, fun ⟨_, hx⟩ ↦ hx ▸ (e ⟨β.val.unop _, _, rfl⟩).property⟩
      obtain ⟨w, hw⟩ := (e.symm ⟨y, hy⟩).property
      refine ⟨w, ?_⟩
      change (e ⟨β.val.unop w, w, rfl⟩).val = y
      have hsub : (⟨β.val.unop w, w, rfl⟩ : Set.range β.val.unop) = e.symm ⟨y, hy⟩ :=
        Subtype.ext hw
      rw [hsub]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    · ext x₁ x₂
      change (e ⟨β.val.unop x₁, x₁, rfl⟩).val = (e ⟨β.val.unop x₂, x₂, rfl⟩).val ↔
        β.val.unop x₁ = β.val.unop x₂
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact congrArg Subtype.val (e.injective (Subtype.ext h))
      · have hsub : (⟨β.val.unop x₁, x₁, rfl⟩ : Set.range β.val.unop) = ⟨β.val.unop x₂, x₂, rfl⟩ :=
          Subtype.ext h
        exact congrArg (fun z : Set.range β.val.unop ↦ (e z).val) hsub

/-- On a finite linear order `X`, Green's $\mathcal{D}$ and $\mathcal{J}$ relations coincide in
`Semigroup.orderPreserving X`. -/
theorem orderPreserving_greenD_iff_greenJ {α β : orderPreserving X} :
    GreenD α β ↔ GreenJ α β :=
  (isStable_of_finite (S := orderPreserving X)).greenD_iff_greenJ

/-- On a finite linear order `X`, two order-preserving transformations are $\mathcal{J}$-related
iff their ranges have the same cardinality (`Set.ncard`). -/
theorem orderPreserving_greenJ_iff_ncard_range_eq {α β : orderPreserving X} :
    GreenJ α β ↔ (Set.range α.val.unop).ncard = (Set.range β.val.unop).ncard :=
  orderPreserving_greenD_iff_greenJ.symm.trans orderPreserving_greenD_iff_ncard_range_eq

/-- Membership in the $\mathcal{D}$-class `greenDClass β` of `Semigroup.orderPreserving X` is
characterized by equal range cardinality. -/
theorem mem_greenDClass_orderPreserving_iff {α β : orderPreserving X} :
    α ∈ greenDClass β ↔ (Set.range α.val.unop).ncard = (Set.range β.val.unop).ncard :=
  (mem_greenDClass_iff).trans orderPreserving_greenD_iff_ncard_range_eq

/-- Every $\mathcal{D}$-class in `Semigroup.orderPreserving X` coincides with its
$\mathcal{J}$-class. -/
theorem greenDClass_orderPreserving_eq_greenJClass (β : orderPreserving X) :
    greenDClass β = greenJClass β :=
  Set.ext fun _ ↦ orderPreserving_greenD_iff_greenJ

/-- In `Semigroup.orderPreservingFun X` on a finite linear order, `GreenL f g` holds iff
`Setoid.ker f.1 = Setoid.ker g.1`. -/
theorem orderPreservingFun_greenL_iff_ker_eq {f g : orderPreservingFun X} :
    GreenL f g ↔ Setoid.ker f.val = Setoid.ker g.val := by
  rw [← (orderPreservingMulOppositeEquiv X).symm.greenL_iff]
  exact (greenL_op_iff_greenR (a := ⟨MulOpposite.op f.val, f.property⟩)
    (b := ⟨MulOpposite.op g.val, g.property⟩)).trans orderPreserving_greenR_iff_ker_eq

/-- In `Semigroup.orderPreservingFun X` on a finite linear order, `GreenR f g` holds iff
`Set.range f.1 = Set.range g.1`. -/
theorem orderPreservingFun_greenR_iff_range_eq {f g : orderPreservingFun X} :
    GreenR f g ↔ Set.range f.val = Set.range g.val := by
  rw [← (orderPreservingMulOppositeEquiv X).symm.greenR_iff]
  exact (greenR_op_iff_greenL (a := ⟨MulOpposite.op f.val, f.property⟩)
    (b := ⟨MulOpposite.op g.val, g.property⟩)).trans orderPreserving_greenL_iff_range_eq

/-- In `Semigroup.orderPreservingFun X` on a finite linear order, `GreenD f g` holds iff
`(Set.range f.1).ncard = (Set.range g.1).ncard`. -/
theorem orderPreservingFun_greenD_iff_ncard_range_eq {f g : orderPreservingFun X} :
    GreenD f g ↔ (Set.range f.val).ncard = (Set.range g.val).ncard := by
  rw [← (orderPreservingMulOppositeEquiv X).symm.greenD_iff]
  exact (greenD_op_iff (a := ⟨MulOpposite.op f.val, f.property⟩)
    (b := ⟨MulOpposite.op g.val, g.property⟩)).trans orderPreserving_greenD_iff_ncard_range_eq

end LinearFinite

/-- On any finite linear order `X`, `Semigroup.orderPreserving X` is combinatorial
($\mathcal{H}$-trivial). -/
theorem isCombinatorial_orderPreserving (X : Type*) [LinearOrder X] [Finite X] :
    IsCombinatorial (orderPreserving X) :=
  fun _ _ h ↦ orderPreserving_greenH_iff_eq.mp h

/-- On any finite linear order `X`, `Semigroup.orderPreservingFun X` is combinatorial
($\mathcal{H}$-trivial). -/
theorem isCombinatorial_orderPreservingFun (X : Type*) [LinearOrder X] [Finite X] :
    IsCombinatorial (orderPreservingFun X) := by
  intro f g hH
  have hHop : GreenH ((orderPreservingMulOppositeEquiv X).symm f)
      ((orderPreservingMulOppositeEquiv X).symm g) :=
    (orderPreservingMulOppositeEquiv X).symm.greenH_iff.mpr hH
  let a : orderPreserving X := ⟨MulOpposite.op f.val, f.property⟩
  let b : orderPreserving X := ⟨MulOpposite.op g.val, g.property⟩
  have hH' : GreenH a b := greenH_op_iff.mp hHop
  have hab : a = b := isCombinatorial_orderPreserving X hH'
  exact orderPreservingFun_ext fun x ↦ congrArg (fun γ : orderPreserving X ↦ γ.val.unop x) hab

private lemma ncard_range_eq_card_image {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → X) : (Set.range f).ncard = (Finset.image f Finset.univ).card := by
  rw [← Set.ncard_coe_finset (Finset.image f Finset.univ), Finset.coe_image,
    Finset.coe_univ, Set.image_univ]

section FintypeSpecialization

variable {X : Type*} [LinearOrder X] [Fintype X] [DecidableEq X]

/-- `[Fintype X]` specialization of `Semigroup.orderPreserving_greenD_iff_ncard_range_eq`:
`GreenD α β` holds iff `(Finset.image α.1.unop Finset.univ).card =
(Finset.image β.1.unop Finset.univ).card`. -/
theorem orderPreserving_greenD_iff_card_image_eq {α β : orderPreserving X} :
    GreenD α β ↔
      (Finset.image α.val.unop Finset.univ).card = (Finset.image β.val.unop Finset.univ).card := by
  rw [orderPreserving_greenD_iff_ncard_range_eq, ncard_range_eq_card_image (α.val.unop : X → X),
    ncard_range_eq_card_image (β.val.unop : X → X)]

/-- `[Fintype X]` specialization of `Semigroup.orderPreserving_greenJ_iff_ncard_range_eq`:
`GreenJ α β` holds iff `(Finset.image α.1.unop Finset.univ).card =
(Finset.image β.1.unop Finset.univ).card`. -/
theorem orderPreserving_greenJ_iff_card_image_eq {α β : orderPreserving X} :
    GreenJ α β ↔
      (Finset.image α.val.unop Finset.univ).card = (Finset.image β.val.unop Finset.univ).card :=
  orderPreserving_greenD_iff_greenJ.symm.trans orderPreserving_greenD_iff_card_image_eq

end FintypeSpecialization

end GreenRelationsAndCombinatoriality

/-! ### 4. Concrete `[Nontrivial]` and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Constant map `0` in `Semigroup.orderPreserving (Fin 2)`. -/
def fin2OrderConst0 : orderPreserving (Fin 2) :=
  ⟨MulOpposite.op (fun _ : Fin 2 ↦ (0 : Fin 2)), fun _ _ _ ↦ le_rfl⟩

/-- Constant map `1` in `Semigroup.orderPreserving (Fin 2)`. -/
def fin2OrderConst1 : orderPreserving (Fin 2) :=
  ⟨MulOpposite.op (fun _ : Fin 2 ↦ (1 : Fin 2)), fun _ _ _ ↦ le_rfl⟩

/-- Rank-$2$ idempotent `0 ↦ 0, 1 ↦ 1, 2 ↦ 1` in `Semigroup.orderPreserving (Fin 3)`. -/
def fin3OrderIdem01 : orderPreserving (Fin 3) :=
  ⟨MulOpposite.op (fun i : Fin 3 ↦ min i 1), fun _ _ h ↦ min_le_min_right 1 h⟩

/-- Rank-$2$ idempotent `0 ↦ 0, 1 ↦ 0, 2 ↦ 2` in `Semigroup.orderPreserving (Fin 3)`. -/
def fin3OrderIdem02 : orderPreserving (Fin 3) :=
  ⟨MulOpposite.op (fun i : Fin 3 ↦ if i = 2 then 2 else 0), fun a b h ↦ by
    revert a b h; decide⟩

/-- Rank-$2$ idempotent `0 ↦ 0, 1 ↦ 2, 2 ↦ 2` in `Semigroup.orderPreserving (Fin 3)`. -/
def fin3OrderIdem12 : orderPreserving (Fin 3) :=
  ⟨MulOpposite.op (fun i : Fin 3 ↦ if i = 0 then 0 else 2), fun a b h ↦ by
    revert a b h; decide⟩

/-- Rank-$2$ non-idempotent `0 ↦ 0, 1 ↦ 0, 2 ↦ 1` in `Semigroup.orderPreserving (Fin 3)`. -/
def fin3OrderNonIdem01 : orderPreserving (Fin 3) :=
  ⟨MulOpposite.op (fun i : Fin 3 ↦ if i = 2 then 1 else 0), fun a b h ↦ by
    revert a b h; decide⟩

/-- `Semigroup.orderPreserving (Fin 3)` is nontrivial. -/
theorem nontrivial_orderPreserving_fin3 : Nontrivial (orderPreserving (Fin 3)) := by
  refine ⟨⟨fin3OrderIdem01, fin3OrderIdem02, fun h ↦ ?_⟩⟩
  have h1 : fin3OrderIdem01.val.unop 1 = fin3OrderIdem02.val.unop 1 :=
    congrArg (fun γ : orderPreserving (Fin 3) ↦ γ.val.unop 1) h
  revert h1; decide

/-- `Semigroup.orderPreserving (Fin 3)` is non-commutative (`fin3OrderIdem01` and
`fin3OrderIdem02` are idempotents that fail to commute). -/
theorem exists_mul_ne_mul_orderPreserving_fin3 :
    ∃ a b : orderPreserving (Fin 3), a * b ≠ b * a := by
  refine ⟨fin3OrderIdem01, fin3OrderIdem02, fun h ↦ ?_⟩
  have h2 : (fin3OrderIdem01 * fin3OrderIdem02).val.unop 2 =
      (fin3OrderIdem02 * fin3OrderIdem01).val.unop 2 :=
    congrArg (fun γ : orderPreserving (Fin 3) ↦ γ.val.unop 2) h
  revert h2; decide

/-- `Semigroup.orderPreserving (Fin 3)` does not have unique inverses (in fact, `fin3OrderIdem01`
admits distinct semigroup inverses `fin3OrderIdem01` and `fin3OrderIdem12`). -/
theorem not_hasUniqueInverses_orderPreserving_fin3 :
    ¬ HasUniqueInverses (orderPreserving (Fin 3)) := by
  intro hU
  have h1 : IsSemigroupInverse fin3OrderIdem01 fin3OrderIdem01 :=
    isSemigroupInverse_iff.mpr ⟨orderPreserving_ext fun x ↦ by
        change min (min (min x 1) 1) 1 = min x 1; revert x; decide,
      orderPreserving_ext fun x ↦ by
        change min (min (min x 1) 1) 1 = min x 1; revert x; decide⟩
  have h2 : IsSemigroupInverse fin3OrderIdem01 fin3OrderIdem12 :=
    isSemigroupInverse_iff.mpr ⟨orderPreserving_ext fun x ↦ by
        change min (if min x 1 = 0 then 0 else 2) 1 = min x 1; revert x; decide,
      orderPreserving_ext fun x ↦ by
        change (if min (if x = 0 then 0 else 2) 1 = 0 then 0 else 2) = if x = 0 then 0 else 2
        revert x; decide⟩
  have heq := (hU fin3OrderIdem01).unique h1 h2
  have hval : fin3OrderIdem01.val.unop 1 = fin3OrderIdem12.val.unop 1 :=
    congrArg (fun γ : orderPreserving (Fin 3) ↦ γ.val.unop 1) heq
  revert hval; decide

/-- In the rank-$2$ $\mathcal{D}$-class `greenDClass fin3OrderIdem01` of
`Semigroup.orderPreserving (Fin 3)`, `fin3OrderIdem01` is idempotent while `fin3OrderNonIdem01`
is non-idempotent. -/
theorem exists_isIdempotentElem_and_not_isIdempotentElem_greenDClass_fin3 :
    ∃ e a : orderPreserving (Fin 3),
      e ∈ greenDClass fin3OrderIdem01 ∧ a ∈ greenDClass fin3OrderIdem01 ∧
        IsIdempotentElem e ∧ ¬ IsIdempotentElem a := by
  refine ⟨fin3OrderIdem01, fin3OrderNonIdem01, GreenD.refl _, ?_, ?_, ?_⟩
  · rw [mem_greenDClass_orderPreserving_iff,
      ncard_range_eq_card_image (fin3OrderNonIdem01.val.unop : Fin 3 → Fin 3),
      ncard_range_eq_card_image (fin3OrderIdem01.val.unop : Fin 3 → Fin 3)]
    decide
  · exact orderPreserving_ext fun x ↦ by
      change min (min x 1) 1 = min x 1; revert x; decide
  · intro hidem
    have h2 : fin3OrderNonIdem01.val.unop (fin3OrderNonIdem01.val.unop 2) =
        fin3OrderNonIdem01.val.unop 2 :=
      orderPreserving_isIdempotentElem_iff_apply.mp hidem 2
    revert h2; decide

/-- In `Semigroup.orderPreserving (Fin 2)`, the constant maps `0` and `1` are
$\mathcal{R}$-related while failing $\mathcal{L}$. -/
theorem exists_greenR_and_not_greenL_orderPreserving_fin2 :
    ∃ a b : orderPreserving (Fin 2), GreenR a b ∧ ¬ GreenL a b := by
  refine ⟨fin2OrderConst0, fin2OrderConst1, ?_, ?_⟩
  · rw [orderPreserving_greenR_iff_ker_eq]
    ext x y
    exact iff_of_true rfl rfl
  · rw [orderPreserving_greenL_iff_range_eq]
    intro h
    have h0 : (0 : Fin 2) ∈ Set.range fin2OrderConst1.val.unop := h ▸ ⟨0, rfl⟩
    obtain ⟨_, hx⟩ := h0
    have h10 : (1 : Fin 2) = 0 := hx
    revert h10; decide

/-- In `Semigroup.orderPreserving (Fin 3)`, `fin3OrderIdem01` and `fin3OrderNonIdem01` are
$\mathcal{L}$-related while failing $\mathcal{R}$. -/
theorem exists_greenL_and_not_greenR_orderPreserving_fin3 :
    ∃ a b : orderPreserving (Fin 3), GreenL a b ∧ ¬ GreenR a b := by
  refine ⟨fin3OrderIdem01, fin3OrderNonIdem01, ?_, ?_⟩
  · rw [orderPreserving_greenL_iff_range_eq]
    ext y
    change (∃ x : Fin 3, min x 1 = y) ↔ (∃ x : Fin 3, (if x = 2 then (1 : Fin 3) else 0) = y)
    fin_cases y
    · exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
    · exact ⟨fun _ ↦ ⟨2, rfl⟩, fun _ ↦ ⟨1, rfl⟩⟩
    · exact ⟨fun ⟨x, hx⟩ ↦ by revert x hx; decide, fun ⟨x, hx⟩ ↦ by revert x hx; decide⟩
  · rw [orderPreserving_greenR_iff_ker_eq]
    intro h
    have h01 : fin3OrderNonIdem01.val.unop 0 = fin3OrderNonIdem01.val.unop 1 := by decide
    have heq : fin3OrderIdem01.val.unop 0 = fin3OrderIdem01.val.unop 1 :=
      (Setoid.ext_iff.mp h 0 1).mpr h01
    revert heq; decide

/-- Sharpness of `[LinearOrder X]` for regularity: on the $3$-element finite poset `Fin 2 ⊕ Unit`,
`Semigroup.orderPreserving (Fin 2 ⊕ Unit)` is not von Neumann regular. -/
theorem not_isRegular_orderPreserving_fin2SumUnit :
    ¬ IsRegular (orderPreserving (Fin 2 ⊕ Unit)) := by
  let f : Fin 2 ⊕ Unit → Fin 2 ⊕ Unit := fun
    | Sum.inl _ => Sum.inl 0
    | Sum.inr _ => Sum.inl 1
  have hf_mono : Monotone f := by
    rintro (a | ⟨⟩) (b | ⟨⟩) hab
    · exact Sum.inl_le_inl_iff.mpr le_rfl
    · exact (Sum.not_inl_le_inr hab).elim
    · exact (Sum.not_inr_le_inl hab).elim
    · exact Sum.inl_le_inl_iff.mpr le_rfl
  let α : orderPreserving (Fin 2 ⊕ Unit) := ⟨MulOpposite.op f, hf_mono⟩
  intro hreg
  obtain ⟨β, hβ⟩ := hreg α
  have h0 : f (β.val.unop (Sum.inl 0)) = Sum.inl 0 :=
    congrArg (fun γ : orderPreserving (Fin 2 ⊕ Unit) ↦ γ.val.unop (Sum.inl 0)) hβ.eq
  have h1 : f (β.val.unop (Sum.inl 1)) = Sum.inl 1 :=
    congrArg (fun γ : orderPreserving (Fin 2 ⊕ Unit) ↦ γ.val.unop (Sum.inr ())) hβ.eq
  have h_le : β.val.unop (Sum.inl 0) ≤ β.val.unop (Sum.inl 1) :=
    β.property (Sum.inl_le_inl_iff.mpr (by decide))
  cases hβ0 : β.val.unop (Sum.inl 0) with
  | inl a =>
    cases hβ1 : β.val.unop (Sum.inl 1) with
    | inl b =>
      rw [hβ1] at h1
      simp only [f] at h1
      exact absurd (Sum.inl.inj h1) (by decide)
    | inr u =>
      rw [hβ0, hβ1] at h_le
      exact Sum.not_inl_le_inr h_le
  | inr u =>
    rw [hβ0] at h0
    simp only [f] at h0
    exact absurd (Sum.inl.inj h0) (by decide)

/-- Sharpness of `[LinearOrder X]` for combinatoriality: on the $2$-element discrete poset
`Unit ⊕ Unit`, `Semigroup.orderPreserving (Unit ⊕ Unit)` is not combinatorial. -/
theorem not_isCombinatorial_orderPreserving_unitSumUnit :
    ¬ IsCombinatorial (orderPreserving (Unit ⊕ Unit)) := by
  let swap : Unit ⊕ Unit → Unit ⊕ Unit := fun
    | Sum.inl u => Sum.inr u
    | Sum.inr u => Sum.inl u
  have hswap_mono : Monotone swap := by
    rintro (a | a) (b | b) hab
    · exact Sum.inr_le_inr_iff.mpr le_rfl
    · exact (Sum.not_inl_le_inr hab).elim
    · exact (Sum.not_inr_le_inl hab).elim
    · exact Sum.inl_le_inl_iff.mpr le_rfl
  let σ : orderPreserving (Unit ⊕ Unit) := ⟨MulOpposite.op swap, hswap_mono⟩
  have hσ2 : σ * σ = 1 := orderPreserving_ext fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have hH : GreenH σ 1 :=
    ⟨⟨⟨σ, by rw [← WithOne.coe_mul, WithOne.coe_inj, mul_one]⟩,
        ⟨σ, by rw [← WithOne.coe_mul, WithOne.coe_inj, hσ2]⟩⟩,
      ⟨⟨σ, by rw [← WithOne.coe_mul, WithOne.coe_inj, one_mul]⟩,
        ⟨σ, by rw [← WithOne.coe_mul, WithOne.coe_inj, hσ2]⟩⟩⟩
  intro hC
  have heq := congrArg (fun γ : orderPreserving (Unit ⊕ Unit) ↦ γ.val.unop (Sum.inl ())) (hC hH)
  exact Sum.inr_ne_inl heq

/-- Sharpness of `[Finite X]` for regularity: on the infinite linear order $\mathbb{Q}$,
`Semigroup.orderPreserving ℚ` is not von Neumann regular. -/
theorem not_isRegular_orderPreserving_rat : ¬ IsRegular (orderPreserving ℚ) := by
  classical
  have hsq_ne_two : ∀ q : ℚ, q ^ 2 ≠ 2 := by
    intro q hq
    have hnum : (q.num) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
      have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 2 := by
        simpa only [Rat.num_div_den] using hq
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hq'' : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
        field_simp [hden0] at hq'
        linarith
      exact_mod_cast hq''
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have h := congrArg Int.natAbs hnum
      simpa only [Int.natAbs_pow, Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl,
        Int.natAbs_natCast] using h
    have hdvd : 2 ∣ q.num.natAbs :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 2, hnat⟩
    obtain ⟨k, hk⟩ := hdvd
    have hden_dvd : 2 ∣ q.den ^ 2 := ⟨k ^ 2, by nlinarith⟩
    have hdvd_den : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hden_dvd
    have h2 : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
    rw [hcop] at h2
    omega
  let f : ℚ → ℚ := fun q ↦ if q ≤ 0 ∨ q ^ 2 < 2 then q else q + 1
  have hf_mono : Monotone f := fun x y hxy ↦ by
    by_cases hy : y ≤ 0 ∨ y ^ 2 < 2
    · have hx : x ≤ 0 ∨ x ^ 2 < 2 := by
        rcases hy with hy0 | hy2
        · exact Or.inl (hxy.trans hy0)
        · rcases le_or_gt x 0 with hx0 | hx0
          · exact Or.inl hx0
          · exact Or.inr (lt_of_le_of_lt (pow_le_pow_left₀ hx0.le hxy 2) hy2)
      simpa only [f, hx, hy, ↓reduceIte] using hxy
    · have hy_pos : 0 < y := not_le.mp (fun h ↦ hy (Or.inl h))
      by_cases hx : x ≤ 0 ∨ x ^ 2 < 2
      · simp only [f, hx, hy, ↓reduceIte]
        linarith
      · simp only [f, hx, hy, ↓reduceIte]
        linarith
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_cases hx : x ≤ 0 ∨ x ^ 2 < 2 <;> by_cases hy : y ≤ 0 ∨ y ^ 2 < 2
    · simpa only [f, hx, hy, ↓reduceIte] using hxy
    · exfalso
      have hy_pos : 0 < y := not_le.mp (fun h ↦ hy (Or.inl h))
      have hy2 : 2 ≤ y ^ 2 := not_lt.mp (fun h ↦ hy (Or.inr h))
      simp only [f, hx, hy, ↓reduceIte] at hxy
      rcases hx with hx0 | hx2
      · linarith
      · nlinarith
    · exfalso
      have hx_pos : 0 < x := not_le.mp (fun h ↦ hx (Or.inl h))
      have hx2 : 2 ≤ x ^ 2 := not_lt.mp (fun h ↦ hx (Or.inr h))
      simp only [f, hx, hy, ↓reduceIte] at hxy
      rcases hy with hy0 | hy2
      · linarith
      · nlinarith
    · simp only [f, hx, hy, ↓reduceIte] at hxy
      linarith
  let α : orderPreserving ℚ := ⟨MulOpposite.op f, hf_mono⟩
  intro hreg
  obtain ⟨β, hβ⟩ := hreg α
  have hgf : ∀ q : ℚ, β.val.unop (f q) = q := fun q ↦
    hf_inj (congrArg (fun γ : orderPreserving ℚ ↦ γ.val.unop q) hβ.eq)
  let r : ℚ := β.val.unop (3 / 2 : ℚ)
  by_cases hr : r ≤ 0 ∨ r ^ 2 < 2
  · have hq_exists : ∃ q : ℚ, r < q ∧ (q ≤ 0 ∨ q ^ 2 < 2) ∧ q < 3 / 2 := by
      rcases le_or_gt r 0 with hr0 | hr0
      · exact ⟨1, by linarith, Or.inr (by norm_num), by norm_num⟩
      · have hr2 : r ^ 2 < 2 := hr.resolve_left (not_le.mpr hr0)
        refine ⟨r + (2 - r ^ 2) / 5, by linarith, Or.inr ?_, ?_⟩
        · have hr32 : r < 3 / 2 := by nlinarith
          nlinarith
        · have hr32 : r < 3 / 2 := by nlinarith
          nlinarith
    obtain ⟨q, hrq, hq_branch, hq32⟩ := hq_exists
    have hfq : f q = q := by simp only [f, hq_branch, ↓reduceIte]
    have hle : β.val.unop (f q) ≤ β.val.unop (3 / 2) := β.property (hfq.symm ▸ hq32.le)
    rw [hgf q] at hle
    exact not_lt_of_ge hle hrq
  · have hr_pos : 0 < r := not_le.mp (fun h ↦ hr (Or.inl h))
    have hr2 : 2 < r ^ 2 := lt_of_le_of_ne (not_lt.mp (fun h ↦ hr (Or.inr h))) (hsq_ne_two r).symm
    let q : ℚ := (r + 2 / r) / 2
    have hq_pos : 0 < q := by positivity
    have hqr : q < r := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hdiff : r - q = (r ^ 2 - 2) / (2 * r) := by dsimp only [q]; field_simp; ring
      have hpos : 0 < (r ^ 2 - 2) / (2 * r) := div_pos (sub_pos.mpr hr2) (by positivity)
      linarith
    have hq2 : 2 < q ^ 2 := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hdiff : q ^ 2 - 2 = ((r ^ 2 - 2) / (2 * r)) ^ 2 := by
        dsimp only [q]; field_simp; ring
      have hpos : 0 < ((r ^ 2 - 2) / (2 * r)) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero (sub_pos.mpr hr2).ne' (by positivity))
      linarith
    have hq_branch : ¬ (q ≤ 0 ∨ q ^ 2 < 2) := by
      rintro (hq0 | hq2') <;> linarith
    have hfq : f q = q + 1 := by simp only [f, hq_branch, ↓reduceIte]
    have hq1 : 1 < q := by nlinarith
    have h32 : (3 / 2 : ℚ) ≤ f q := by rw [hfq]; linarith
    have hle : β.val.unop (3 / 2) ≤ β.val.unop (f q) := β.property h32
    rw [hgf q] at hle
    exact not_lt_of_ge hle hqr

/-- Sharpness of `[Finite X]` for combinatoriality: on the infinite linear order $\mathbb{Z}$,
`Semigroup.orderPreserving ℤ` is not combinatorial. -/
theorem not_isCombinatorial_orderPreserving_int : ¬ IsCombinatorial (orderPreserving ℤ) := by
  let succ : orderPreserving ℤ := ⟨MulOpposite.op (· + 1), fun _ _ h ↦ Int.add_le_add_right h 1⟩
  let pred : orderPreserving ℤ := ⟨MulOpposite.op (· - 1), fun _ _ h ↦ Int.sub_le_sub_right h 1⟩
  have h1 : succ * pred = 1 := orderPreserving_ext fun n ↦ by
    change (n + 1) - 1 = n; omega
  have h2 : pred * succ = 1 := orderPreserving_ext fun n ↦ by
    change (n - 1) + 1 = n; omega
  have hH : GreenH succ 1 :=
    ⟨⟨⟨succ, by rw [← WithOne.coe_mul, WithOne.coe_inj, mul_one]⟩,
        ⟨pred, by rw [← WithOne.coe_mul, WithOne.coe_inj, h2]⟩⟩,
      ⟨⟨succ, by rw [← WithOne.coe_mul, WithOne.coe_inj, one_mul]⟩,
        ⟨pred, by rw [← WithOne.coe_mul, WithOne.coe_inj, h1]⟩⟩⟩
  intro hC
  have heq : (0 : ℤ) + 1 = 0 :=
    congrArg (fun γ : orderPreserving ℤ ↦ γ.val.unop 0) (hC hH)
  omega

end Witnesses

end Semigroup
