module

public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.SetTheory.Ordinal.Arithmetic

import PaperLib.Order.Hom.SumLex
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Order Types of Linear Orders and Their Arithmetic

This module constructs `PaperLib.Order.LinearOrderType.{u}`, the quotient of bundled linear orders
in `Type u` modulo order isomorphism `Nonempty (α ≃o β)`, and develops its representative carrier,
lexicographic sum and product arithmetic, order-reversal involution, cardinality, universe lifts,
canonical embedding of `Ordinal`, order-embeddability preorder, `OrderIso`-invariant descent and
lift combinators, and sharpness counterexamples:

1. **Quotient construction and representative carrier** (`PaperLib.Order.LinearOrderType`,
   `PaperLib.Order.LinearOrderType.mk`, `PaperLib.Order.LinearOrderType.mk_eq`,
   `PaperLib.OrderIso.linearOrderType_mk_eq`, `PaperLib.Order.LinearOrderType.ind`,
   `PaperLib.Order.LinearOrderType.ind₂`, `PaperLib.Order.LinearOrderType.ind₃`,
   `PaperLib.Order.LinearOrderType.ToType`,
   `PaperLib.Order.LinearOrderType.instLinearOrderToType`,
   `PaperLib.Order.LinearOrderType.mk_toType`,
   `PaperLib.Order.LinearOrderType.toTypeOrderIso`): isomorphism classes of chains in `Type u`
   with a representative chain `σ.ToType : Type u` satisfying `mk σ.ToType = σ`.
2. **Lexicographic sum and product algebra** (`PaperLib.Order.LinearOrderType.instZero`,
   `PaperLib.Order.LinearOrderType.instOne`, `PaperLib.Order.LinearOrderType.instAdd`,
   `PaperLib.Order.LinearOrderType.instAddMonoid`, `PaperLib.Order.LinearOrderType.instMul`,
   `PaperLib.Order.LinearOrderType.instMonoid`,
   `PaperLib.Order.LinearOrderType.instMulZeroClass`, `PaperLib.Order.LinearOrderType.add_mul`):
   `AddMonoid` structure from `α ⊕ₗ β`, `Monoid` and `MulZeroClass` structures from `α ×ₗ β`
   (replacing each point of `α` by a copy of `β`), and right distributivity
   `(σ₁ + σ₂) * τ = σ₁ * τ + σ₂ * τ`.
3. **Order reversal, cardinality, universe lift, and ordinals**
   (`PaperLib.Order.LinearOrderType.dual`, `PaperLib.Order.LinearOrderType.card`,
   `PaperLib.Order.LinearOrderType.lift`, `PaperLib.Ordinal.toLinearOrderType`,
   `PaperLib.Ordinal.toLinearOrderType_add`, `PaperLib.Ordinal.toLinearOrderType_mul`):
   order-dual involution `mk α ↦ mk αᵒᵈ` (antidistributive over `+` and multiplicative over `*`),
   underlying cardinal `mk α ↦ #α`, universe lift via `ULift`, and the injective map
   `Ordinal.{u} ↪ PaperLib.Order.LinearOrderType.{u}` sending well-order types to their linear
   order types (additive and anti-multiplicative).
4. **Embeddability preorder and congruent descent/lift combinators**
   (`PaperLib.Order.LinearOrderType.instPreorder`, `PaperLib.Order.LinearOrderType.mk_le_mk_iff`,
   `PaperLib.Order.LinearOrderType.add_le_add`, `PaperLib.Order.LinearOrderType.mul_le_mul`,
   `PaperLib.Order.LinearOrderType.desc`, `PaperLib.Order.LinearOrderType.map`,
   `PaperLib.Order.LinearOrderType.map₂`): preorder `σ ≤ τ ↔ Nonempty (σ.ToType ↪o τ.ToType)`,
   monotonicity of `+`, `*`, and `card`, and unique `OrderIso`-invariant descent/unary/binary lift
   combinators.
5. **Non-commutativity, non-left-distributivity, and non-antisymmetry witnesses**
   (`PaperLib.Order.LinearOrderType.one_add_mk_nat`,
   `PaperLib.Order.LinearOrderType.mk_nat_add_one_ne_mk_nat`,
   `PaperLib.Order.LinearOrderType.mk_nat_add_one_ne_one_add_mk_nat`,
   `PaperLib.Order.LinearOrderType.mk_nat_mul_one_add_one_ne`,
   `PaperLib.Order.LinearOrderType.mk_rat_le_and_ge_and_ne`): concrete witnesses showing
   `1 + ω = ω ≠ ω + 1`, `ω * (1 + 1) ≠ ω * 1 + ω * 1`, and mutual embeddability without
   isomorphism between `ℚ` and `ℚ ⊕ₗ PUnit`.

## Main declarations

- `PaperLib.Order.LinearOrderType`, `PaperLib.Order.LinearOrderType.mk`,
  `PaperLib.Order.LinearOrderType.mk_eq`, `PaperLib.OrderIso.linearOrderType_mk_eq`
- `PaperLib.Order.LinearOrderType.ind`, `PaperLib.Order.LinearOrderType.ind₂`,
  `PaperLib.Order.LinearOrderType.ind₃`, `PaperLib.Order.LinearOrderType.ext_fun`,
  `PaperLib.Order.LinearOrderType.ext_fun₂`
- `PaperLib.Order.LinearOrderType.ToType`,
  `PaperLib.Order.LinearOrderType.instLinearOrderToType`,
  `PaperLib.Order.LinearOrderType.mk_toType`, `PaperLib.Order.LinearOrderType.toTypeOrderIso`
- `PaperLib.Order.LinearOrderType.instZero`, `PaperLib.Order.LinearOrderType.instOne`,
  `PaperLib.Order.LinearOrderType.instAdd`, `PaperLib.Order.LinearOrderType.instAddMonoid`,
  `PaperLib.Order.LinearOrderType.instMul`, `PaperLib.Order.LinearOrderType.instMonoid`,
  `PaperLib.Order.LinearOrderType.instMulZeroClass`, `PaperLib.Order.LinearOrderType.add_mul`
- `PaperLib.Order.LinearOrderType.dual`, `PaperLib.Order.LinearOrderType.card`,
  `PaperLib.Order.LinearOrderType.lift`, `PaperLib.Ordinal.toLinearOrderType`,
  `PaperLib.Ordinal.toLinearOrderType_add`, `PaperLib.Ordinal.toLinearOrderType_mul`
- `PaperLib.Order.LinearOrderType.instPreorder`, `PaperLib.Order.LinearOrderType.mk_le_mk_iff`,
  `PaperLib.Order.LinearOrderType.add_le_add`, `PaperLib.Order.LinearOrderType.mul_le_mul`
- `PaperLib.Order.LinearOrderType.desc`, `PaperLib.Order.LinearOrderType.eq_desc_iff`,
  `PaperLib.Order.LinearOrderType.map`, `PaperLib.Order.LinearOrderType.eq_map_iff`,
  `PaperLib.Order.LinearOrderType.map₂`, `PaperLib.Order.LinearOrderType.eq_map₂_iff`
- `PaperLib.Order.LinearOrderType.one_add_mk_nat`,
  `PaperLib.Order.LinearOrderType.mk_nat_add_one_ne_mk_nat`,
  `PaperLib.Order.LinearOrderType.mk_nat_add_one_ne_one_add_mk_nat`,
  `PaperLib.Order.LinearOrderType.mk_nat_mul_one_add_one_ne`,
  `PaperLib.Order.LinearOrderType.mk_rat_le_and_ge_and_ne`

## References

- J. G. Rosenstein, *Linear Orderings*, Academic Press, 1982, ISBN 978-0-12-597680-0.
- E. Harzheim, *Ordered Sets*, Springer, 2005, doi:10.1007/b104891.
- W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, 1958.
- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. 65 (1908), 435–505,
  doi:10.1007/bf01451165.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer Monographs in Mathematics, Springer-Verlag,
  Berlin, 2003, doi:10.1007/3-540-44761-x.
* Jennifer Brown, Ricardo Suárez, *The countable condensation on linear orders*,
  arXiv:2509.14614 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Cardinal Ordinal

universe u v w

namespace PaperLib.Order

/-! ### 1. Quotient of bundled linear orders -/

/-- Bundled structure registering a `LinearOrder` on a type in `Type u`, analogous to `WellOrder`
in `Mathlib.SetTheory.Ordinal.Basic`. `PaperLib.Order.LinearOrderType.{u}` is defined as its
quotient modulo order isomorphism. -/
structure BundledLinearOrder : Type (u + 1) where
  /-- Underlying carrier type of the bundled linear order. -/
  carrier : Type u
  /-- `LinearOrder` instance on `carrier`. -/
  [str : LinearOrder carrier]

attribute [instance] BundledLinearOrder.str

/-- Setoid on `PaperLib.Order.BundledLinearOrder.{u}` identifying two bundled linear orders when
there exists an order isomorphism `A.carrier ≃o B.carrier`. -/
instance BundledLinearOrder.isEquivalent : Setoid BundledLinearOrder.{u} where
  r A B := Nonempty (A.carrier ≃o B.carrier)
  iseqv := ⟨fun _ ↦ ⟨OrderIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- `PaperLib.Order.LinearOrderType.{u}` is the type of isomorphism classes of linear orders in
`Type u`, defined as the quotient of bundled linear orders in `Type u` modulo existence of an order
isomorphism `α ≃o β`. -/
@[expose, pp_with_univ]
def LinearOrderType : Type (u + 1) :=
  Quotient BundledLinearOrder.isEquivalent.{u}

namespace LinearOrderType

/-- The order type of a linear order `α : Type u` in `PaperLib.Order.LinearOrderType.{u}`. -/
@[expose, pp_with_univ]
def mk (α : Type u) [LinearOrder α] : LinearOrderType.{u} :=
  ⟦{ carrier := α }⟧

/-- Two linear orders in `Type u` have equal `LinearOrderType` if and only if they are
order-isomorphic. -/
@[simp, grind =]
theorem mk_eq {α β : Type u} [LinearOrder α] [LinearOrder β] :
    mk α = mk β ↔ Nonempty (α ≃o β) :=
  Quotient.eq

end LinearOrderType

end PaperLib.Order

namespace PaperLib.OrderIso

/-- An order isomorphism `e : α ≃o β` between linear orders in `Type u` witnesses equality of
their linear order types. -/
theorem linearOrderType_mk_eq {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) : PaperLib.Order.LinearOrderType.mk α = PaperLib.Order.LinearOrderType.mk β :=
  PaperLib.Order.LinearOrderType.mk_eq.mpr ⟨e⟩

end PaperLib.OrderIso

namespace PaperLib.Order.LinearOrderType

/-- Quotient induction principle for `PaperLib.Order.LinearOrderType`. -/
@[elab_as_elim]
theorem ind {motive : LinearOrderType.{u} → Prop}
    (mk : ∀ (α : Type u) [LinearOrder α], motive (mk α)) (σ : LinearOrderType.{u}) : motive σ :=
  Quotient.ind (fun A ↦ @mk A.carrier A.str) σ

/-- Two-variable quotient induction principle for `PaperLib.Order.LinearOrderType`. -/
@[elab_as_elim]
theorem ind₂ {motive : LinearOrderType.{u} → LinearOrderType.{v} → Prop}
    (mk : ∀ (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β], motive (mk α) (mk β))
    (σ : LinearOrderType.{u}) (τ : LinearOrderType.{v}) : motive σ τ :=
  Quotient.ind₂ (fun A B ↦ @mk A.carrier B.carrier A.str B.str) σ τ

/-- Three-variable quotient induction principle for `PaperLib.Order.LinearOrderType`. -/
@[elab_as_elim]
theorem ind₃
    {motive : LinearOrderType.{u} → LinearOrderType.{v} → LinearOrderType.{w} → Prop}
    (mk : ∀ (α : Type u) (β : Type v) (γ : Type w)
      [LinearOrder α] [LinearOrder β] [LinearOrder γ], motive (mk α) (mk β) (mk γ))
    (σ : LinearOrderType.{u}) (τ : LinearOrderType.{v}) (υ : LinearOrderType.{w}) :
    motive σ τ υ :=
  Quotient.inductionOn₃ σ τ υ fun A B C ↦ @mk A.carrier B.carrier C.carrier A.str B.str C.str

/-! ### 2. `OrderIso`-invariant descent and unary/binary lift combinators -/

/-- Function extensionality out of `PaperLib.Order.LinearOrderType.{u}` along `mk`. -/
theorem ext_fun {X : Sort v} {g₁ g₂ : LinearOrderType.{u} → X}
    (h : ∀ (α : Type u) [LinearOrder α], g₁ (mk α) = g₂ (mk α)) : g₁ = g₂ :=
  funext (ind h)

/-- Binary function extensionality out of `PaperLib.Order.LinearOrderType.{u}` along `mk`. -/
theorem ext_fun₂ {X : Sort w} {g₁ g₂ : LinearOrderType.{u} → LinearOrderType.{v} → X}
    (h : ∀ (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β],
      g₁ (mk α) (mk β) = g₂ (mk α) (mk β)) : g₁ = g₂ :=
  funext fun σ ↦ funext fun τ ↦ ind₂ h σ τ

/-- Universal quotient descent from bundled linear orders in `Type u` to an arbitrary target `X`
for any `OrderIso`-invariant assignment `F`. -/
@[expose]
def desc {X : Sort v} (F : ∀ (α : Type u) [LinearOrder α], X)
    (hF : ∀ {α β : Type u} [LinearOrder α] [LinearOrder β], (α ≃o β) → F α = F β) :
    LinearOrderType.{u} → X :=
  Quotient.lift (fun A ↦ @F A.carrier A.str) fun _ _ ⟨e⟩ ↦ hF e

/-- Applying `LinearOrderType.desc F hF` to `mk α` yields `F α`. -/
@[simp, grind =]
theorem desc_mk {X : Sort v} (F : ∀ (α : Type u) [LinearOrder α], X)
    (hF : ∀ {α β : Type u} [LinearOrder α] [LinearOrder β], (α ≃o β) → F α = F β)
    (α : Type u) [LinearOrder α] :
    desc F hF (mk α) = F α :=
  rfl

/-- Uniqueness of quotient descent `LinearOrderType.desc`: `g = desc F hF` iff `g (mk α) = F α`
for every linear order `α : Type u`. -/
theorem eq_desc_iff {X : Sort v} {g : LinearOrderType.{u} → X}
    (F : ∀ (α : Type u) [LinearOrder α], X)
    (hF : ∀ {α β : Type u} [LinearOrder α] [LinearOrder β], (α ≃o β) → F α = F β) :
    g = desc F hF ↔ ∀ (α : Type u) [LinearOrder α], g (mk α) = F α :=
  ⟨fun hg α _ ↦ hg ▸ desc_mk F hF α, fun h ↦ ext_fun h⟩

/-- Lift an `OrderIso`-congruent unary operation on linear orders in `Type u` to a self-map of
`PaperLib.Order.LinearOrderType.{u}`. -/
@[expose]
def map (F : ∀ (α : Type u) [LinearOrder α], Type u)
    [instF : ∀ (α : Type u) [LinearOrder α], LinearOrder (F α)]
    (hF : ∀ {α β : Type u} [LinearOrder α] [LinearOrder β], (α ≃o β) → Nonempty (F α ≃o F β)) :
    LinearOrderType.{u} → LinearOrderType.{u} :=
  Quotient.map (fun A ↦ { carrier := F A.carrier, str := instF A.carrier }) fun _ _ ⟨e⟩ ↦ hF e

/-- Applying `LinearOrderType.map F hF` to `mk α` yields `mk (F α)`. -/
@[simp, grind =]
theorem map_mk (F : ∀ (α : Type u) [LinearOrder α], Type u)
    [∀ (α : Type u) [LinearOrder α], LinearOrder (F α)]
    (hF : ∀ {α β : Type u} [LinearOrder α] [LinearOrder β], (α ≃o β) → Nonempty (F α ≃o F β))
    (α : Type u) [LinearOrder α] :
    map F hF (mk α) = mk (F α) :=
  rfl

/-- Uniqueness of `LinearOrderType.map`: a self-map `g` equals `map F hF` iff `g (mk α) = mk (F α)`
for every linear order `α : Type u`. -/
theorem eq_map_iff {g : LinearOrderType.{u} → LinearOrderType.{u}}
    (F : ∀ (α : Type u) [LinearOrder α], Type u)
    [∀ (α : Type u) [LinearOrder α], LinearOrder (F α)]
    (hF : ∀ {α β : Type u} [LinearOrder α] [LinearOrder β], (α ≃o β) → Nonempty (F α ≃o F β)) :
    g = map F hF ↔ ∀ (α : Type u) [LinearOrder α], g (mk α) = mk (F α) :=
  ⟨fun hg α _ ↦ hg ▸ map_mk F hF α, fun h ↦ ext_fun h⟩

/-- Lift an `OrderIso`-congruent binary operation on linear orders in `Type u` to a binary
operation on `PaperLib.Order.LinearOrderType.{u}`. -/
@[expose]
def map₂ (F : ∀ (α β : Type u) [LinearOrder α] [LinearOrder β], Type u)
    [instF : ∀ (α β : Type u) [LinearOrder α] [LinearOrder β], LinearOrder (F α β)]
    (hF : ∀ {α₁ α₂ β₁ β₂ : Type u} [LinearOrder α₁] [LinearOrder α₂]
      [LinearOrder β₁] [LinearOrder β₂],
      (α₁ ≃o α₂) → (β₁ ≃o β₂) → Nonempty (F α₁ β₁ ≃o F α₂ β₂)) :
    LinearOrderType.{u} → LinearOrderType.{u} → LinearOrderType.{u} :=
  Quotient.map₂
    (fun A B ↦ { carrier := F A.carrier B.carrier, str := instF A.carrier B.carrier })
    fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ hF e₁ e₂

/-- Applying `LinearOrderType.map₂ F hF` to `mk α` and `mk β` yields `mk (F α β)`. -/
@[simp, grind =]
theorem map₂_mk (F : ∀ (α β : Type u) [LinearOrder α] [LinearOrder β], Type u)
    [∀ (α β : Type u) [LinearOrder α] [LinearOrder β], LinearOrder (F α β)]
    (hF : ∀ {α₁ α₂ β₁ β₂ : Type u} [LinearOrder α₁] [LinearOrder α₂]
      [LinearOrder β₁] [LinearOrder β₂],
      (α₁ ≃o α₂) → (β₁ ≃o β₂) → Nonempty (F α₁ β₁ ≃o F α₂ β₂))
    (α β : Type u) [LinearOrder α] [LinearOrder β] :
    map₂ F hF (mk α) (mk β) = mk (F α β) :=
  rfl

/-- Uniqueness of `LinearOrderType.map₂`: a binary operation `g` equals `map₂ F hF` iff
`g (mk α) (mk β) = mk (F α β)` for all linear orders `α, β : Type u`. -/
theorem eq_map₂_iff {g : LinearOrderType.{u} → LinearOrderType.{u} → LinearOrderType.{u}}
    (F : ∀ (α β : Type u) [LinearOrder α] [LinearOrder β], Type u)
    [∀ (α β : Type u) [LinearOrder α] [LinearOrder β], LinearOrder (F α β)]
    (hF : ∀ {α₁ α₂ β₁ β₂ : Type u} [LinearOrder α₁] [LinearOrder α₂]
      [LinearOrder β₁] [LinearOrder β₂],
      (α₁ ≃o α₂) → (β₁ ≃o β₂) → Nonempty (F α₁ β₁ ≃o F α₂ β₂)) :
    g = map₂ F hF ↔
      ∀ (α β : Type u) [LinearOrder α] [LinearOrder β], g (mk α) (mk β) = mk (F α β) :=
  ⟨fun hg α β _ _ ↦ hg ▸ map₂_mk F hF α β, fun h ↦ ext_fun₂ h⟩

/-! ### 3. Representative carrier `ToType` and basic constants `0`, `1` -/

/-- A chosen representative type in `Type u` for the linear order type `σ`. -/
def ToType (σ : LinearOrderType.{u}) : Type u :=
  (Quotient.out σ).carrier

/-- The canonical `LinearOrder` structure on the representative carrier `σ.ToType`. -/
@[no_expose]
noncomputable instance instLinearOrderToType (σ : LinearOrderType.{u}) : LinearOrder σ.ToType :=
  (Quotient.out σ).str

/-- The linear order type of the representative carrier `σ.ToType` is `σ`. -/
@[simp]
theorem mk_toType (σ : LinearOrderType.{u}) : mk σ.ToType = σ :=
  Quotient.out_eq σ

/-- Noncomputable order isomorphism between `(mk α).ToType` and `α`. -/
@[expose]
noncomputable def toTypeOrderIso (α : Type u) [LinearOrder α] : (mk α).ToType ≃o α :=
  Classical.choice (mk_eq.mp (mk_toType (mk α)))

/-- Evaluation of `LinearOrderType.map F hF σ` on the representative carrier `σ.ToType`. -/
theorem map_eq_mk_toType (F : ∀ (α : Type u) [LinearOrder α], Type u)
    [∀ (α : Type u) [LinearOrder α], LinearOrder (F α)]
    (hF : ∀ {α β : Type u} [LinearOrder α] [LinearOrder β], (α ≃o β) → Nonempty (F α ≃o F β))
    (σ : LinearOrderType.{u}) :
    map F hF σ = mk (F σ.ToType) := by
  conv_lhs => rw [← mk_toType σ]
  rfl

/-- Evaluation of `LinearOrderType.map₂ F hF σ τ` on the representative carriers `σ.ToType` and
`τ.ToType`. -/
theorem map₂_eq_mk_toType (F : ∀ (α β : Type u) [LinearOrder α] [LinearOrder β], Type u)
    [∀ (α β : Type u) [LinearOrder α] [LinearOrder β], LinearOrder (F α β)]
    (hF : ∀ {α₁ α₂ β₁ β₂ : Type u} [LinearOrder α₁] [LinearOrder α₂]
      [LinearOrder β₁] [LinearOrder β₂],
      (α₁ ≃o α₂) → (β₁ ≃o β₂) → Nonempty (F α₁ β₁ ≃o F α₂ β₂))
    (σ τ : LinearOrderType.{u}) :
    map₂ F hF σ τ = mk (F σ.ToType τ.ToType) := by
  conv_lhs => rw [← mk_toType σ, ← mk_toType τ]
  rfl

/-- The empty linear order type `0 := mk PEmpty.{u + 1}`. -/
instance instZero : Zero LinearOrderType.{u} := ⟨mk PEmpty.{u + 1}⟩

/-- Definitional expansion of `0 : LinearOrderType.{u}` as `mk PEmpty.{u + 1}`. -/
theorem zero_def : (0 : LinearOrderType.{u}) = mk PEmpty.{u + 1} := rfl

/-- `PaperLib.Order.LinearOrderType.{u}` is inhabited by the empty order type `0`. -/
instance instInhabited : Inhabited LinearOrderType.{u} := ⟨0⟩

/-- The singleton linear order type `1 := mk PUnit.{u + 1}`. -/
instance instOne : One LinearOrderType.{u} := ⟨mk PUnit.{u + 1}⟩

/-- Definitional expansion of `1 : LinearOrderType.{u}` as `mk PUnit.{u + 1}`. -/
theorem one_def : (1 : LinearOrderType.{u}) = mk PUnit.{u + 1} := rfl

/-- Any empty linear order has linear order type `0`. -/
theorem mk_eq_zero_of_isEmpty (α : Type u) [LinearOrder α] [IsEmpty α] : mk α = 0 :=
  PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.ofIsEmpty α PEmpty.{u + 1})

/-- The linear order type of `PEmpty` is `0`. -/
@[simp, grind =]
theorem mk_pempty : mk PEmpty.{u + 1} = 0 := rfl

/-- `mk α = 0` holds if and only if `α` is empty. -/
@[simp, grind =]
theorem mk_eq_zero_iff {α : Type u} [LinearOrder α] : mk α = 0 ↔ IsEmpty α :=
  ⟨fun h ↦ (Classical.choice (mk_eq.mp h)).toEquiv.isEmpty, fun _ ↦ mk_eq_zero_of_isEmpty α⟩

/-- Any singleton linear order has linear order type `1`. -/
theorem mk_eq_one_of_unique (α : Type u) [LinearOrder α] [Unique α] : mk α = 1 :=
  PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.ofUnique α PUnit.{u + 1})

/-- The linear order type of `PUnit` is `1`. -/
@[simp, grind =]
theorem mk_punit : mk PUnit.{u + 1} = 1 := rfl

/-- `mk α = 1` holds if and only if `α` has a unique element. -/
@[simp, grind =]
theorem mk_eq_one_iff {α : Type u} [LinearOrder α] : mk α = 1 ↔ Nonempty (Unique α) :=
  ⟨fun h ↦ ⟨(Classical.choice (mk_eq.mp h)).toEquiv.unique⟩, fun ⟨_⟩ ↦ mk_eq_one_of_unique α⟩

/-- The empty and singleton linear order types are distinct. -/
theorem zero_ne_one : (0 : LinearOrderType.{u}) ≠ 1 := by
  intro h
  rw [zero_def, mk_eq_one_iff] at h
  obtain ⟨hU⟩ := h
  exact isEmptyElim hU.default

/-- `PaperLib.Order.LinearOrderType.{u}` has at least two distinct elements (`0` and `1`). -/
@[expose]
instance instNontrivial : Nontrivial LinearOrderType.{u} := ⟨⟨0, 1, zero_ne_one⟩⟩

/-- The representative carrier `σ.ToType` is empty if and only if `σ = 0`. -/
theorem isEmpty_toType_iff {σ : LinearOrderType.{u}} : IsEmpty σ.ToType ↔ σ = 0 := by
  rw [← mk_eq_zero_iff, mk_toType]

/-- The representative carrier of `0 : LinearOrderType.{u}` is empty. -/
@[expose]
instance instIsEmptyToTypeZero : IsEmpty (0 : LinearOrderType.{u}).ToType :=
  isEmpty_toType_iff.mpr rfl

/-- The representative carrier `σ.ToType` is nonempty if and only if `σ ≠ 0`. -/
theorem nonempty_toType_iff {σ : LinearOrderType.{u}} : Nonempty σ.ToType ↔ σ ≠ 0 := by
  rw [← not_isEmpty_iff, isEmpty_toType_iff]

/-- The representative carrier of `1 : LinearOrderType.{u}` has a unique element. -/
noncomputable instance instUniqueToTypeOne : Unique (1 : LinearOrderType.{u}).ToType :=
  (toTypeOrderIso PUnit.{u + 1}).toEquiv.unique

/-- The representative carrier `σ.ToType` is a subsingleton if and only if `σ = 0` or `σ = 1`. -/
theorem subsingleton_toType_iff {σ : LinearOrderType.{u}} :
    Subsingleton σ.ToType ↔ σ = 0 ∨ σ = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty σ.ToType with hE | hNE
    · exact Or.inl (isEmpty_toType_iff.mp hE)
    · obtain ⟨x⟩ := hNE
      have : Unique σ.ToType := uniqueOfSubsingleton x
      exact Or.inr (by rw [← mk_toType σ, mk_eq_one_of_unique])
  · rintro (rfl | rfl) <;> infer_instance

/-- `σ.ToType` is order-isomorphic to `PUnit` if and only if `σ = 1`. -/
theorem nonempty_toType_orderIso_punit_iff {σ : LinearOrderType.{u}} :
    Nonempty (σ.ToType ≃o PUnit.{v + 1}) ↔ σ = 1 := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ?_⟩
  · have : Unique σ.ToType := e.toEquiv.unique
    rw [← mk_toType σ, mk_eq_one_of_unique]
  · subst h
    exact ⟨OrderIso.ofUnique _ _⟩

/-! ### 4. Lexicographic sum and product algebra -/

/-- Lexicographic sum of linear order types: `mk α + mk β = mk (α ⊕ₗ β)`. -/
instance instAdd : Add LinearOrderType.{u} where
  add := Quotient.map₂ (fun A B ↦ { carrier := A.carrier ⊕ₗ B.carrier })
    fun _ _ ⟨ea⟩ _ _ ⟨eb⟩ ↦ ⟨ea.sumLexCongr eb⟩

/-- The sum of `mk α` and `mk β` is the linear order type of the lexicographic sum `α ⊕ₗ β`. -/
@[simp, grind =]
theorem mk_add_mk (α β : Type u) [LinearOrder α] [LinearOrder β] :
    mk α + mk β = mk (α ⊕ₗ β) :=
  rfl

/-- Representative-carrier formula for lexicographic addition:
`σ + τ = mk (σ.ToType ⊕ₗ τ.ToType)`. -/
theorem add_eq_mk_toType (σ τ : LinearOrderType.{u}) :
    σ + τ = mk (σ.ToType ⊕ₗ τ.ToType) := by
  conv_lhs => rw [← mk_toType σ, ← mk_toType τ]
  rfl

/-- `PaperLib.Order.LinearOrderType.{u}` forms an additive monoid under lexicographic sum `⊕ₗ` with
identity `0 = mk PEmpty`. -/
instance instAddMonoid : AddMonoid LinearOrderType.{u} where
  add_assoc := ind₃ fun α β γ _ _ _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.sumLexAssoc α β γ)
  zero_add := ind fun α _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.emptySumLex (α := α) (β := PEmpty.{u + 1}))
  add_zero := ind fun α _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.sumLexEmpty (α := α) (β := PEmpty.{u + 1}))
  nsmul := nsmulRec

/-- Lexicographic product of linear order types: `mk α * mk β = mk (α ×ₗ β)`, obtained by
replacing each point of `α` with an ordered copy of `β`. -/
instance instMul : Mul LinearOrderType.{u} where
  mul := Quotient.map₂ (fun A B ↦ { carrier := A.carrier ×ₗ B.carrier })
    fun _ _ ⟨ea⟩ _ _ ⟨eb⟩ ↦ ⟨Prod.Lex.prodLexCongr ea eb⟩

/-- The product of `mk α` and `mk β` is the linear order type of the lexicographic product
`α ×ₗ β`. -/
@[simp, grind =]
theorem mk_mul_mk (α β : Type u) [LinearOrder α] [LinearOrder β] :
    mk α * mk β = mk (α ×ₗ β) :=
  rfl

/-- Representative-carrier formula for lexicographic multiplication:
`σ * τ = mk (σ.ToType ×ₗ τ.ToType)`. -/
theorem mul_eq_mk_toType (σ τ : LinearOrderType.{u}) :
    σ * τ = mk (σ.ToType ×ₗ τ.ToType) := by
  conv_lhs => rw [← mk_toType σ, ← mk_toType τ]
  rfl

/-- `PaperLib.Order.LinearOrderType.{u}` forms a multiplicative monoid under lexicographic product
`×ₗ` with identity `1 = mk PUnit`. -/
instance instMonoid : Monoid LinearOrderType.{u} where
  mul_assoc := ind₃ fun α β γ _ _ _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (Prod.Lex.prodLexAssoc α β γ)
  one_mul := ind fun α _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (Prod.Lex.uniqueProd PUnit.{u + 1} α)
  mul_one := ind fun α _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (Prod.Lex.prodUnique α PUnit.{u + 1})
  npow := npowRec

/-- Left annihilation of lexicographic product by `0`: `0 * σ = 0`. -/
protected theorem zero_mul (σ : LinearOrderType.{u}) : 0 * σ = 0 :=
  ind (fun α _ ↦ by
    have : IsEmpty (PEmpty.{u + 1} ×ₗ α) := ofLex.isEmpty
    exact mk_eq_zero_of_isEmpty (PEmpty.{u + 1} ×ₗ α)) σ

/-- Right annihilation of lexicographic product by `0`: `σ * 0 = 0`. -/
protected theorem mul_zero (σ : LinearOrderType.{u}) : σ * 0 = 0 :=
  ind (fun α _ ↦ by
    have : IsEmpty (α ×ₗ PEmpty.{u + 1}) := ofLex.isEmpty
    exact mk_eq_zero_of_isEmpty (α ×ₗ PEmpty.{u + 1})) σ

/-- `0` is a two-sided absorbing element for lexicographic multiplication on
`PaperLib.Order.LinearOrderType.{u}`. -/
instance instMulZeroClass : MulZeroClass LinearOrderType.{u} where
  zero_mul := LinearOrderType.zero_mul
  mul_zero := LinearOrderType.mul_zero

/-- `PaperLib.Order.LinearOrderType.{u}` is a monoid with zero under lexicographic product. -/
instance instMonoidWithZero : MonoidWithZero LinearOrderType.{u} where
  zero_mul := LinearOrderType.zero_mul
  mul_zero := LinearOrderType.mul_zero

/-- Right distributivity of lexicographic product over lexicographic sum:
`(σ₁ + σ₂) * τ = σ₁ * τ + σ₂ * τ`, reflecting `(α₁ ⊕ₗ α₂) ×ₗ β ≃o (α₁ ×ₗ β) ⊕ₗ (α₂ ×ₗ β)`. -/
theorem add_mul (σ₁ σ₂ τ : LinearOrderType.{u}) :
    (σ₁ + σ₂) * τ = σ₁ * τ + σ₂ * τ :=
  ind₃ (fun α₁ α₂ β _ _ _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (Prod.Lex.sumLexProdLexDistrib α₁ α₂ β)) σ₁ σ₂ τ

/-- `RightDistribClass` instance for lexicographic multiplication over lexicographic addition. -/
@[expose]
instance instRightDistribClass : RightDistribClass LinearOrderType.{u} := ⟨add_mul⟩

/-! ### 5. Order reversal `dual`, cardinality `card`, universe `lift`, and `Ordinal` embedding -/

/-- Order-reversal involution on `PaperLib.Order.LinearOrderType.{u}`, sending `mk α ↦ mk αᵒᵈ`. -/
@[expose]
def dual : LinearOrderType.{u} ≃ LinearOrderType.{u} where
  toFun := Quotient.map (fun A ↦ { carrier := A.carrierᵒᵈ }) fun _ _ ⟨e⟩ ↦ ⟨e.dual⟩
  invFun := Quotient.map (fun A ↦ { carrier := A.carrierᵒᵈ }) fun _ _ ⟨e⟩ ↦ ⟨e.dual⟩
  left_inv := ind fun α _ ↦ PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.dualDual α).symm
  right_inv := ind fun α _ ↦ PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.dualDual α).symm

/-- Order reversal sends `mk α` to `mk αᵒᵈ`. -/
@[simp, grind =]
theorem dual_mk (α : Type u) [LinearOrder α] : dual (mk α) = mk αᵒᵈ := rfl

/-- Representative-carrier formula for order reversal: `dual σ = mk σ.ToTypeᵒᵈ`. -/
theorem dual_eq_mk_toType (σ : LinearOrderType.{u}) : dual σ = mk σ.ToTypeᵒᵈ := by
  conv_lhs => rw [← mk_toType σ]
  rfl

/-- `LinearOrderType.dual` is self-inverse as an equivalence (`dual.symm = dual`). -/
@[simp, grind =]
theorem dual_symm_eq_dual : (dual : LinearOrderType.{u} ≃ LinearOrderType.{u}).symm = dual := rfl

/-- Applying `LinearOrderType.dual` twice returns the original linear order type. -/
@[simp, grind =]
theorem dual_dual (σ : LinearOrderType.{u}) : dual (dual σ) = σ :=
  dual.apply_symm_apply σ

/-- The empty order type `0` is self-dual. -/
@[simp, grind =]
theorem dual_zero : dual (0 : LinearOrderType.{u}) = 0 := by
  have : IsEmpty PEmpty.{u + 1}ᵒᵈ := OrderDual.ofDual.isEmpty
  exact mk_eq_zero_of_isEmpty PEmpty.{u + 1}ᵒᵈ

/-- The singleton order type `1` is self-dual. -/
@[simp, grind =]
theorem dual_one : dual (1 : LinearOrderType.{u}) = 1 :=
  mk_eq_one_of_unique PUnit.{u + 1}ᵒᵈ

/-- Order reversal is antidistributive over lexicographic sum:
`dual (σ + τ) = dual τ + dual σ`. -/
@[simp, grind =]
theorem dual_add (σ τ : LinearOrderType.{u}) : dual (σ + τ) = dual τ + dual σ :=
  ind₂ (fun α β _ _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (OrderIso.sumLexDualAntidistrib α β)) σ τ

private def prodLexDualOrderIso (α β : Type*) [Preorder α] [Preorder β] :
    (α ×ₗ β)ᵒᵈ ≃o αᵒᵈ ×ₗ βᵒᵈ where
  toFun x := toLex (OrderDual.toDual (ofLex (OrderDual.ofDual x)).1,
    OrderDual.toDual (ofLex (OrderDual.ofDual x)).2)
  invFun y := OrderDual.toDual (toLex (OrderDual.ofDual (ofLex y).1,
    OrderDual.ofDual (ofLex y).2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change toLex (OrderDual.toDual (ofLex (OrderDual.ofDual x)).1,
        OrderDual.toDual (ofLex (OrderDual.ofDual x)).2) ≤
      toLex (OrderDual.toDual (ofLex (OrderDual.ofDual y)).1,
        OrderDual.toDual (ofLex (OrderDual.ofDual y)).2) ↔
      OrderDual.ofDual y ≤ OrderDual.ofDual x
    rw [Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]
    simp only [OrderDual.toDual_lt_toDual, OrderDual.toDual_le_toDual, OrderDual.toDual_inj,
      eq_comm]

/-- Order reversal is multiplicative over lexicographic product:
`dual (σ * τ) = dual σ * dual τ`. -/
@[simp, grind =]
theorem dual_mul (σ τ : LinearOrderType.{u}) : dual (σ * τ) = dual σ * dual τ :=
  ind₂ (fun α β _ _ ↦ PaperLib.OrderIso.linearOrderType_mk_eq (prodLexDualOrderIso α β)) σ τ

/-- The underlying cardinal of a linear order type `σ`, sending `mk α ↦ #α`. -/
@[expose]
def card : LinearOrderType.{u} → Cardinal.{u} :=
  Quotient.lift (fun A ↦ #A.carrier) fun _ _ ⟨e⟩ ↦ Cardinal.mk_congr e.toEquiv

/-- The cardinal of `mk α` is `#α`. -/
@[simp, grind =]
theorem card_mk (α : Type u) [LinearOrder α] : (mk α).card = #α := rfl

/-- The cardinal of the representative carrier `σ.ToType` equals `σ.card`. -/
@[simp, grind =]
theorem card_toType (σ : LinearOrderType.{u}) : #σ.ToType = σ.card := by
  rw [← card_mk σ.ToType, mk_toType]

/-- The cardinal of `0` is `0`. -/
@[simp, grind =]
theorem card_zero : (0 : LinearOrderType.{u}).card = 0 :=
  Cardinal.mk_eq_zero PEmpty.{u + 1}

/-- The cardinal of `1` is `1`. -/
@[simp, grind =]
theorem card_one : (1 : LinearOrderType.{u}).card = 1 :=
  Cardinal.mk_eq_one PUnit.{u + 1}

/-- `LinearOrderType.card` preserves addition: `(σ + τ).card = σ.card + τ.card`. -/
@[simp, grind =]
theorem card_add (σ τ : LinearOrderType.{u}) : (σ + τ).card = σ.card + τ.card :=
  ind₂ (fun α β _ _ ↦ (Cardinal.mk_congr (ofLex (α := α ⊕ β))).trans (Cardinal.add_def α β).symm)
    σ τ

/-- `LinearOrderType.card` preserves multiplication: `(σ * τ).card = σ.card * τ.card`. -/
@[simp, grind =]
theorem card_mul (σ τ : LinearOrderType.{u}) : (σ * τ).card = σ.card * τ.card :=
  ind₂ (fun α β _ _ ↦ (Cardinal.mk_congr (ofLex (α := α × β))).trans (Cardinal.mul_def α β).symm)
    σ τ

/-- `LinearOrderType.card` is invariant under `LinearOrderType.dual`. -/
@[simp, grind =]
theorem card_dual (σ : LinearOrderType.{u}) : (dual σ).card = σ.card :=
  ind (fun α _ ↦ Cardinal.mk_congr (OrderDual.ofDual (α := α))) σ

/-- A linear order type has cardinal `0` if and only if it is `0`. -/
@[simp, grind =]
theorem card_eq_zero_iff {σ : LinearOrderType.{u}} : σ.card = 0 ↔ σ = 0 := by
  induction σ using ind with | mk α =>
  rw [card_mk, Cardinal.mk_eq_zero_iff, mk_eq_zero_iff]

/-- Universe lift of linear order types from `Type v` to `Type (max v u)`, sending
`mk α ↦ mk (ULift.{u} α)`. Write `lift.{v} σ` to lift `σ : LinearOrderType.{u}` to
`LinearOrderType.{max u v}`. -/
@[expose, pp_with_univ]
def lift (σ : LinearOrderType.{v}) : LinearOrderType.{max v u} :=
  Quotient.liftOn σ (fun A ↦ mk (ULift.{u} A.carrier)) fun _ _ ⟨e⟩ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq (ULift.orderIso.trans (e.trans ULift.orderIso.symm))

/-- Lifting `mk α` to universe `max u v` produces `mk (ULift.{v} α)`. -/
@[simp]
theorem lift_mk (α : Type u) [LinearOrder α] :
    lift.{v} (mk α) = mk (ULift.{v} α) :=
  rfl

/-- Universe lift on `PaperLib.Order.LinearOrderType` is injective. -/
@[simp]
theorem lift_inj {σ τ : LinearOrderType.{u}} :
    lift.{v} σ = lift.{v} τ ↔ σ = τ := by
  induction σ, τ using ind₂ with | mk α β =>
  simp only [lift_mk, mk_eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨ULift.orderIso.symm.trans (e.trans ULift.orderIso)⟩,
    fun ⟨e⟩ ↦ ⟨ULift.orderIso.trans (e.trans ULift.orderIso.symm)⟩⟩

/-- Lifting a linear order type to its own universe is the identity. -/
@[simp]
theorem lift_id (σ : LinearOrderType.{u}) : lift.{u, u} σ = σ :=
  ind (fun α _ ↦ PaperLib.OrderIso.linearOrderType_mk_eq (ULift.orderIso (α := α))) σ

/-- Lifting a linear order type by `0` is the identity. -/
@[simp]
theorem lift_uzero (σ : LinearOrderType.{u}) : lift.{0} σ = σ :=
  ind (fun α _ ↦ PaperLib.OrderIso.linearOrderType_mk_eq (ULift.orderIso (α := α))) σ

/-- Lifting to `max u v` agrees with lifting to `v`. -/
theorem lift_umax : lift.{max u v, u} = lift.{v, u} :=
  funext <| ind fun α _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq ((ULift.orderIso (α := α)).trans ULift.orderIso.symm)

/-- Iterated universe lifts compose into a single lift to `max v w`. -/
@[simp]
theorem lift_lift (σ : LinearOrderType.{u}) :
    lift.{w} (lift.{v} σ) = lift.{max v w} σ :=
  ind (fun α _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq
      ((ULift.orderIso (α := ULift.{v} α)).trans
        ((ULift.orderIso (α := α)).trans ULift.orderIso.symm))) σ

/-- Universe lift preserves `0`. -/
@[simp]
theorem lift_zero : lift.{v} (0 : LinearOrderType.{u}) = 0 :=
  mk_eq_zero_of_isEmpty (ULift.{v} PEmpty.{u + 1})

/-- Universe lift preserves `1`. -/
@[simp]
theorem lift_one : lift.{v} (1 : LinearOrderType.{u}) = 1 :=
  mk_eq_one_of_unique (ULift.{v} PUnit.{u + 1})

/-- Universe lift distributes over lexicographic sum `+`. -/
@[simp]
theorem lift_add (σ τ : LinearOrderType.{u}) :
    lift.{v} (σ + τ) = lift.{v} σ + lift.{v} τ :=
  ind₂ (fun α β _ _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq
      ((ULift.orderIso (α := α ⊕ₗ β)).trans
        ((ULift.orderIso (α := α)).symm.sumLexCongr
          (ULift.orderIso (α := β)).symm))) σ τ

/-- Universe lift distributes over lexicographic product `*`. -/
@[simp]
theorem lift_mul (σ τ : LinearOrderType.{u}) :
    lift.{v} (σ * τ) = lift.{v} σ * lift.{v} τ :=
  ind₂ (fun α β _ _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq
      ((ULift.orderIso (α := α ×ₗ β)).trans
        (Prod.Lex.prodLexCongr (ULift.orderIso (α := α)).symm
          (ULift.orderIso (α := β)).symm))) σ τ

/-- Universe lift commutes with `LinearOrderType.dual`. -/
@[simp]
theorem lift_dual (σ : LinearOrderType.{u}) :
    lift.{v} (dual σ) = dual (lift.{v} σ) :=
  ind (fun α _ ↦
    PaperLib.OrderIso.linearOrderType_mk_eq
      ((ULift.orderIso (α := αᵒᵈ)).trans
        (ULift.orderIso (α := α)).dual.symm)) σ

/-- `LinearOrderType.card` commutes with universe lift. -/
@[simp]
theorem card_lift (σ : LinearOrderType.{u}) :
    (lift.{v} σ).card = Cardinal.lift.{v} σ.card :=
  ind (fun _ _ ↦ rfl) σ

end PaperLib.Order.LinearOrderType

/-! ### 6. Canonical embedding of `Ordinal` into `PaperLib.Order.LinearOrderType` -/

namespace PaperLib.Ordinal

open _root_.Ordinal

/-- Canonical injective map embedding `Ordinal.{u}` into `PaperLib.Order.LinearOrderType.{u}` by
forgetting well-foundedness (`o ↦ mk o.ToType`). -/
@[expose]
noncomputable def toLinearOrderType : _root_.Ordinal.{u} ↪ PaperLib.Order.LinearOrderType.{u} where
  toFun o := PaperLib.Order.LinearOrderType.mk o.ToType
  inj' o₁ o₂ h := by
    obtain ⟨e⟩ := PaperLib.Order.LinearOrderType.mk_eq.mp h
    simpa only [_root_.Ordinal.type_toType] using e.ordinalType_congr

/-- Definitional expansion of `PaperLib.Ordinal.toLinearOrderType` at `o`. -/
theorem toLinearOrderType_def (o : _root_.Ordinal.{u}) :
    toLinearOrderType o = PaperLib.Order.LinearOrderType.mk o.ToType :=
  rfl

/-- `PaperLib.Ordinal.toLinearOrderType` is injective: two well-orders are order-isomorphic as
linear orders if and only if they represent the same ordinal. -/
theorem toLinearOrderType_injective :
    Function.Injective toLinearOrderType.{u} :=
  toLinearOrderType.injective

/-- On the ordinal `typeLT α` of a well-ordered chain `α`, `PaperLib.Ordinal.toLinearOrderType`
recovers `PaperLib.Order.LinearOrderType.mk α`. -/
@[simp]
theorem toLinearOrderType_typeLT (α : Type u) [LinearOrder α] [WellFoundedLT α] :
    toLinearOrderType (typeLT α) = PaperLib.Order.LinearOrderType.mk α := by
  rw [toLinearOrderType_def, PaperLib.Order.LinearOrderType.mk_eq]
  obtain ⟨e⟩ := _root_.Ordinal.type_eq.mp (_root_.Ordinal.type_toType (typeLT α))
  exact ⟨OrderIso.ofRelIsoLT e⟩

/-- `PaperLib.Ordinal.toLinearOrderType` maps `0` to `0`. -/
@[simp, grind =]
theorem toLinearOrderType_zero : toLinearOrderType (0 : _root_.Ordinal.{u}) = 0 := by
  rw [toLinearOrderType_def, PaperLib.Order.LinearOrderType.mk_eq_zero_iff]
  infer_instance

/-- `PaperLib.Ordinal.toLinearOrderType` maps `1` to `1`. -/
@[simp, grind =]
theorem toLinearOrderType_one : toLinearOrderType (1 : _root_.Ordinal.{u}) = 1 := by
  rw [toLinearOrderType_def, PaperLib.Order.LinearOrderType.mk_eq_one_iff]
  exact ⟨inferInstance⟩

/-- `PaperLib.Ordinal.toLinearOrderType` preserves ordinal addition `+`. -/
@[simp, grind =]
theorem toLinearOrderType_add (o₁ o₂ : _root_.Ordinal.{u}) :
    toLinearOrderType (o₁ + o₂) = toLinearOrderType o₁ + toLinearOrderType o₂ := by
  conv_lhs =>
    rw [← _root_.Ordinal.type_toType o₁, ← _root_.Ordinal.type_toType o₂,
      ← _root_.Ordinal.type_lt_sum_lex]
  rw [toLinearOrderType_typeLT, toLinearOrderType_def, toLinearOrderType_def,
    PaperLib.Order.LinearOrderType.mk_add_mk]

/-- `PaperLib.Ordinal.toLinearOrderType` is anti-homomorphic over ordinal multiplication:
`toLinearOrderType (o₁ * o₂) = toLinearOrderType o₂ * toLinearOrderType o₁`. -/
@[simp, grind =]
theorem toLinearOrderType_mul (o₁ o₂ : _root_.Ordinal.{u}) :
    toLinearOrderType (o₁ * o₂) = toLinearOrderType o₂ * toLinearOrderType o₁ := by
  conv_lhs =>
    rw [← _root_.Ordinal.type_toType o₁, ← _root_.Ordinal.type_toType o₂,
      ← _root_.Ordinal.type_lt_prod_lex]
  rw [toLinearOrderType_typeLT, toLinearOrderType_def, toLinearOrderType_def,
    PaperLib.Order.LinearOrderType.mk_mul_mk]

/-- `PaperLib.Ordinal.toLinearOrderType` commutes with universe lift. -/
@[simp]
theorem lift_toLinearOrderType (o : _root_.Ordinal.{u}) :
    toLinearOrderType (_root_.Ordinal.lift.{v} o) =
      PaperLib.Order.LinearOrderType.lift.{v} (toLinearOrderType o) := by
  conv_lhs => rw [← _root_.Ordinal.type_toType o, ← _root_.Ordinal.type_lt_ulift]
  rw [toLinearOrderType_typeLT, toLinearOrderType_def, PaperLib.Order.LinearOrderType.lift_mk]

/-- The linear order type of an ordinal `o` has underlying cardinal `o.card`. -/
@[simp, grind =]
theorem card_toLinearOrderType (o : _root_.Ordinal.{u}) :
    (toLinearOrderType o).card = o.card := by
  rw [toLinearOrderType_def, PaperLib.Order.LinearOrderType.card_mk, Cardinal.mk_toType]

end PaperLib.Ordinal

namespace PaperLib.Order.LinearOrderType

/-! ### 7. Order-embeddability preorder and monotonicity -/

/-- Preorder on `PaperLib.Order.LinearOrderType.{u}` given by order embeddability:
`σ ≤ τ ↔ Nonempty (σ.ToType ↪o τ.ToType)`. -/
instance instPreorder : Preorder LinearOrderType.{u} where
  le σ τ := Nonempty (σ.ToType ↪o τ.ToType)
  le_refl _ := ⟨RelEmbedding.refl (· ≤ ·)⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩

/-- Definitional expansion of `σ ≤ τ` on `PaperLib.Order.LinearOrderType.{u}`. -/
theorem le_def {σ τ : LinearOrderType.{u}} :
    σ ≤ τ ↔ Nonempty (σ.ToType ↪o τ.ToType) :=
  Iff.rfl

/-- `mk α ≤ mk β` holds in `PaperLib.Order.LinearOrderType.{u}` if and only if there exists an
order embedding `α ↪o β`. -/
@[simp, grind =]
theorem mk_le_mk_iff {α β : Type u} [LinearOrder α] [LinearOrder β] :
    mk α ≤ mk β ↔ Nonempty (α ↪o β) := by
  let eα := toTypeOrderIso α
  let eβ := toTypeOrderIso β
  exact ⟨fun ⟨f⟩ ↦ ⟨eα.symm.toOrderEmbedding.trans (f.trans eβ.toOrderEmbedding)⟩,
    fun ⟨g⟩ ↦ ⟨eα.toOrderEmbedding.trans (g.trans eβ.symm.toOrderEmbedding)⟩⟩

/-- The empty order type `0` embeds into every linear order type `σ`. -/
@[simp]
theorem zero_le (σ : LinearOrderType.{u}) : 0 ≤ σ :=
  ind (fun _ _ ↦ mk_le_mk_iff.mpr ⟨OrderEmbedding.ofIsEmpty⟩) σ

/-- Order embeddability `σ ≤ τ` implies cardinal inequality `σ.card ≤ τ.card`. -/
@[gcongr]
theorem card_le_of_le {σ τ : LinearOrderType.{u}} (h : σ ≤ τ) : σ.card ≤ τ.card := by
  obtain ⟨f⟩ := h
  rw [← card_toType σ, ← card_toType τ]
  exact Cardinal.mk_le_of_injective f.injective

/-- Lexicographic sum is monotone in both arguments with respect to embeddability `≤`. -/
@[gcongr]
theorem add_le_add {σ₁ σ₂ τ₁ τ₂ : LinearOrderType.{u}} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁ + τ₁ ≤ σ₂ + τ₂ := by
  induction σ₁, σ₂ using ind₂ with | mk α₁ α₂ =>
  induction τ₁, τ₂ using ind₂ with | mk β₁ β₂ =>
  obtain ⟨f⟩ := mk_le_mk_iff.mp hσ
  obtain ⟨g⟩ := mk_le_mk_iff.mp hτ
  rw [mk_add_mk, mk_add_mk, mk_le_mk_iff]
  exact ⟨OrderEmbedding.sumLexMap f g⟩

/-- Left addition by a linear order type is monotone with respect to embeddability. -/
@[expose]
instance instAddLeftMono : AddLeftMono LinearOrderType.{u} where
  elim _ _ _ h := add_le_add le_rfl h

/-- Right addition by a linear order type is monotone with respect to embeddability. -/
@[expose]
instance instAddRightMono : AddRightMono LinearOrderType.{u} where
  elim _ _ _ h := add_le_add h le_rfl

private def prodLexOrderEmbedding {α₁ α₂ β₁ β₂ : Type*}
    [Preorder α₁] [Preorder α₂] [Preorder β₁] [Preorder β₂]
    (f : α₁ ↪o α₂) (g : β₁ ↪o β₂) : (α₁ ×ₗ β₁) ↪o (α₂ ×ₗ β₂) where
  toFun x := toLex (Prod.map f g (ofLex x))
  inj' := toLex.injective.comp ((f.injective.prodMap g.injective).comp ofLex.injective)
  map_rel_iff' {x y} := by
    change toLex (f (ofLex x).1, g (ofLex x).2) ≤ toLex (f (ofLex y).1, g (ofLex y).2) ↔ x ≤ y
    rw [Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff, f.lt_iff_lt, f.injective.eq_iff, g.le_iff_le]

/-- Lexicographic product is monotone in both arguments with respect to embeddability `≤`. -/
@[gcongr]
theorem mul_le_mul {σ₁ σ₂ τ₁ τ₂ : LinearOrderType.{u}} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁ * τ₁ ≤ σ₂ * τ₂ := by
  induction σ₁, σ₂ using ind₂ with | mk α₁ α₂ =>
  induction τ₁, τ₂ using ind₂ with | mk β₁ β₂ =>
  obtain ⟨f⟩ := mk_le_mk_iff.mp hσ
  obtain ⟨g⟩ := mk_le_mk_iff.mp hτ
  rw [mk_mul_mk, mk_mul_mk, mk_le_mk_iff]
  exact ⟨prodLexOrderEmbedding f g⟩

/-- Left multiplication by a linear order type is monotone with respect to embeddability. -/
@[expose]
instance instMulLeftMono : MulLeftMono LinearOrderType.{u} where
  elim _ _ _ h := mul_le_mul le_rfl h

/-- Right multiplication by a linear order type is monotone with respect to embeddability. -/
@[expose]
instance instMulRightMono : MulRightMono LinearOrderType.{u} where
  elim _ _ _ h := mul_le_mul h le_rfl

/-- `LinearOrderType.dual` preserves and reflects the embeddability preorder `≤`. -/
@[simp, grind =]
theorem dual_le_dual_iff {σ τ : LinearOrderType.{u}} : dual σ ≤ dual τ ↔ σ ≤ τ := by
  induction σ, τ using ind₂ with | mk α β =>
  simp only [dual_mk, mk_le_mk_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨(OrderIso.dualDual α).toOrderEmbedding.trans
      (f.dual.trans (OrderIso.dualDual β).symm.toOrderEmbedding)⟩,
    fun ⟨f⟩ ↦ ⟨f.dual⟩⟩

/-- Universe lift preserves and reflects the embeddability preorder `≤`. -/
@[simp]
theorem lift_le {σ τ : LinearOrderType.{u}} : lift.{v} σ ≤ lift.{v} τ ↔ σ ≤ τ := by
  induction σ, τ using ind₂ with | mk α β =>
  simp only [lift_mk, mk_le_mk_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨ULift.orderIso.symm.toOrderEmbedding.trans
      (f.trans ULift.orderIso.toOrderEmbedding)⟩,
    fun ⟨f⟩ ↦ ⟨ULift.orderIso.toOrderEmbedding.trans
      (f.trans ULift.orderIso.symm.toOrderEmbedding)⟩⟩

end PaperLib.Order.LinearOrderType

namespace PaperLib.Ordinal

open _root_.Ordinal

/-- `PaperLib.Ordinal.toLinearOrderType` is an order embedding: a well-order embeds into another
well-order as a linear order if and only if the corresponding ordinals satisfy `o₁ ≤ o₂`. -/
@[simp, grind =]
theorem toLinearOrderType_le_iff {o₁ o₂ : _root_.Ordinal.{u}} :
    toLinearOrderType o₁ ≤ toLinearOrderType o₂ ↔ o₁ ≤ o₂ := by
  rw [toLinearOrderType_def, toLinearOrderType_def, PaperLib.Order.LinearOrderType.mk_le_mk_iff]
  conv_rhs => rw [← _root_.Ordinal.type_toType o₁, ← _root_.Ordinal.type_toType o₂]
  rw [_root_.Ordinal.type_le_iff']
  exact ⟨fun ⟨f⟩ ↦ ⟨⟨f.toEmbedding, f.lt_iff_lt⟩⟩,
    fun ⟨f⟩ ↦ ⟨OrderEmbedding.ofStrictMono f fun _ _ h ↦ f.map_rel_iff.mpr h⟩⟩

end PaperLib.Ordinal

namespace PaperLib.Order.LinearOrderType

/-! ### 8. Non-commutativity, non-left-distributivity, and non-antisymmetry witnesses -/

private def punitSumLexNatEquivNat : (PUnit ⊕ₗ ℕ) ≃ ℕ where
  toFun s := (ofLex s).elim (fun _ ↦ 0) (fun n ↦ n + 1)
  invFun
    | 0 => toLex (Sum.inl PUnit.unit)
    | n + 1 => toLex (Sum.inr n)
  left_inv s := by
    induction s using Lex.rec with | h s =>
    rcases s with ⟨⟩ | n <;> rfl
  right_inv
    | 0 => rfl
    | _ + 1 => rfl

private theorem strictMono_punitSumLexNatEquivNat : StrictMono punitSumLexNatEquivNat := by
  intro x y hxy
  induction x using Lex.rec with | h sx =>
  induction y using Lex.rec with | h sy =>
  rcases sx with ⟨⟩ | m <;> rcases sy with ⟨⟩ | n
  · exact (lt_irrefl _ hxy).elim
  · exact Nat.succ_pos n
  · exact (Sum.Lex.not_inr_lt_inl hxy).elim
  · exact Nat.add_lt_add_right (Sum.Lex.inr_lt_inr_iff.mp hxy) 1

private def punitSumLexNatOrderIsoNat : (PUnit ⊕ₗ ℕ) ≃o ℕ where
  toEquiv := punitSumLexNatEquivNat
  map_rel_iff' := strictMono_punitSumLexNatEquivNat.le_iff_le

/-- Prepending a single point to `ℕ` leaves its linear order type unchanged:
`1 + mk ℕ = mk ℕ` (`1 + ω = ω`). -/
@[simp]
theorem one_add_mk_nat : 1 + mk ℕ = mk ℕ := by
  rw [one_def, mk_add_mk]
  exact PaperLib.OrderIso.linearOrderType_mk_eq punitSumLexNatOrderIsoNat

/-- Lexicographic addition is non-commutative: `mk ℕ + 1 ≠ 1 + mk ℕ` (`ω + 1 ≠ 1 + ω`), since
`ℕ ⊕ₗ PUnit` has a maximum element while `PUnit ⊕ₗ ℕ` has no maximum element. -/
theorem mk_nat_add_one_ne_one_add_mk_nat : mk ℕ + 1 ≠ 1 + mk ℕ := by
  rw [one_def, mk_add_mk, mk_add_mk, ne_eq, mk_eq]
  rintro ⟨e⟩
  exact not_isMax (e ⊤) (e.isMax_apply.mpr isMax_top)

/-- Appending a top element to `ℕ` changes its linear order type:
`mk ℕ + 1 ≠ mk ℕ` (`ω + 1 ≠ ω`). -/
theorem mk_nat_add_one_ne_mk_nat : mk ℕ + 1 ≠ mk ℕ := by
  conv_rhs => rw [← one_add_mk_nat]
  exact mk_nat_add_one_ne_one_add_mk_nat

private def natProdTwoEquivNat : (ℕ ×ₗ (PUnit ⊕ₗ PUnit)) ≃ ℕ where
  toFun x := 2 * (ofLex x).1 + (ofLex (ofLex x).2).elim (fun _ ↦ 0) (fun _ ↦ 1)
  invFun k := toLex (k / 2,
    if k % 2 = 0 then toLex (Sum.inl PUnit.unit) else toLex (Sum.inr PUnit.unit))
  left_inv x := by
    induction x using Lex.rec with | h p =>
    rcases p with ⟨n, s⟩
    induction s using Lex.rec with | h s =>
    rcases s with ⟨⟩ | ⟨⟩
    · simp
    · have h1 : (2 * n + 1) / 2 = n := by omega
      simp [h1]
  right_inv k := by
    by_cases h : k % 2 = 0 <;> simp [h] <;> omega

private theorem strictMono_natProdTwoEquivNat : StrictMono natProdTwoEquivNat := by
  intro x y hxy
  induction x using Lex.rec with | h px =>
  induction y using Lex.rec with | h py =>
  rcases px with ⟨m, sx⟩
  rcases py with ⟨n, sy⟩
  induction sx using Lex.rec with | h sx =>
  induction sy using Lex.rec with | h sy =>
  rw [Prod.Lex.toLex_lt_toLex] at hxy
  rcases sx with ⟨⟩ | ⟨⟩ <;> rcases sy with ⟨⟩ | ⟨⟩ <;>
    simp only [natProdTwoEquivNat, Equiv.coe_fn_mk, ofLex_toLex, Sum.elim_inl, Sum.elim_inr,
      Sum.Lex.inl_lt_inr, Sum.Lex.not_inr_lt_inl, lt_self_iff_false, and_false, and_true,
      or_false] at hxy ⊢ <;>
    omega

private def natProdTwoOrderIsoNat : (ℕ ×ₗ (PUnit ⊕ₗ PUnit)) ≃o ℕ where
  toEquiv := natProdTwoEquivNat
  map_rel_iff' := strictMono_natProdTwoEquivNat.le_iff_le

/-- Replacing each natural number by a two-element chain yields `ℕ` up to order isomorphism:
`mk ℕ * (1 + 1) = mk ℕ`. -/
theorem mk_nat_mul_one_add_one_eq_mk_nat : mk ℕ * (1 + 1) = mk ℕ := by
  rw [one_def, mk_add_mk, mk_mul_mk]
  exact PaperLib.OrderIso.linearOrderType_mk_eq natProdTwoOrderIsoNat

/-- Left distributivity fails for lexicographic multiplication over lexicographic addition:
`mk ℕ * (1 + 1) ≠ mk ℕ * 1 + mk ℕ * 1` (`ω · 2 = ω ≠ ω + ω`). -/
theorem mk_nat_mul_one_add_one_ne : mk ℕ * (1 + 1) ≠ mk ℕ * 1 + mk ℕ * 1 := by
  rw [mk_nat_mul_one_add_one_eq_mk_nat, mul_one, mk_add_mk, ne_eq, mk_eq]
  rintro ⟨e⟩
  let m : ℕ := e.symm (toLex (Sum.inr 0))
  have hinj : Function.Injective (fun k : ℕ ↦ (⟨e.symm (toLex (Sum.inl k)),
      e.symm.strictMono (Sum.Lex.inl_lt_inr k 0)⟩ : Fin m)) :=
    fun k₁ k₂ h ↦ Sum.inl_injective (toLex.injective (e.symm.injective (Fin.mk.inj h)))
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Dushnik–Miller / Cantor witness for non-antisymmetry of embeddability `≤` on
`PaperLib.Order.LinearOrderType`: `ℚ` and `ℚ ⊕ₗ PUnit` embed into each other
(`mk ℚ ≤ mk (ℚ ⊕ₗ PUnit)` and `mk (ℚ ⊕ₗ PUnit) ≤ mk ℚ`), yet `mk ℚ ≠ mk (ℚ ⊕ₗ PUnit)` because
`ℚ ⊕ₗ PUnit` has a top element while `ℚ` has none. -/
theorem mk_rat_le_and_ge_and_ne :
    mk ℚ ≤ mk (ℚ ⊕ₗ PUnit) ∧ mk (ℚ ⊕ₗ PUnit) ≤ mk ℚ ∧ mk ℚ ≠ mk (ℚ ⊕ₗ PUnit) := by
  refine ⟨mk_le_mk_iff.mpr ⟨OrderEmbedding.sumLexInl ℚ PUnit⟩, ?_, ?_⟩
  · have : Countable (ℚ ⊕ₗ PUnit) := toLex.surjective.countable
    exact mk_le_mk_iff.mpr
      (_root_.Order.embedding_from_countable_to_dense (α := ℚ ⊕ₗ PUnit) (β := ℚ))
  · rw [ne_eq, mk_eq]
    rintro ⟨e⟩
    exact not_isMax (e.symm ⊤) (e.symm.isMax_apply.mpr isMax_top)

end PaperLib.Order.LinearOrderType
