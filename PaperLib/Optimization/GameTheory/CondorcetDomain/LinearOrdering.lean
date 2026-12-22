module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.RelClasses

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Strict Linear Orderings for Condorcet Domains

This module defines unbundled strict linear orderings (`PaperLib.CondorcetDomain.LinearOrdering α`)
over an arbitrary alternative type `α` and builds their basic operations and enumeration API under
standard Lean axioms:

1. **Core order structure (`LinearOrdering`)**: bundles `lt : α → α → Prop` with
   `IsStrictTotalOrder α lt`, together with `ofLinearOrder` / `toLinearOrder`, `irrefl`, `trans`,
   `trichotomous`, `asymm`, `ne_of_lt`, `not_lt_of_gt`, `lt_or_gt_of_ne`, and
   `lt_iff_not_lt_of_ne`.
2. **Operations on orderings**: `reverse`, `map`, `mapEquiv`, `restrict`, `erase`,
   `extendBottom`, and `extendTop`, with characterization and cancellation lemmas.
3. **Finite enumerations**: `ofEquiv`, `equivFinEquiv`, `Finite`/`Fintype` instances, and the
   factorial cardinality formula `card_linearOrdering`.

## Main definitions

- `PaperLib.CondorcetDomain.LinearOrdering`,
  `PaperLib.CondorcetDomain.LinearOrdering.ofLinearOrder`,
  `PaperLib.CondorcetDomain.LinearOrdering.toLinearOrder`
- `PaperLib.CondorcetDomain.LinearOrdering.reverse`, `PaperLib.CondorcetDomain.LinearOrdering.map`,
  `PaperLib.CondorcetDomain.LinearOrdering.mapEquiv`,
  `PaperLib.CondorcetDomain.LinearOrdering.restrict`,
  `PaperLib.CondorcetDomain.LinearOrdering.erase`,
  `PaperLib.CondorcetDomain.LinearOrdering.extendBottom`,
  `PaperLib.CondorcetDomain.LinearOrdering.extendTop`
- `PaperLib.CondorcetDomain.LinearOrdering.ofEquiv`,
  `PaperLib.CondorcetDomain.LinearOrdering.equivFinEquiv`

## Main results

- `PaperLib.CondorcetDomain.LinearOrdering.ext_lt`
- `PaperLib.CondorcetDomain.LinearOrdering.card_linearOrdering`

## References

- P. C. Fishburn, *Acyclic sets of linear orders*, Social Choice and Welfare 14 (1996), 113–124,
  DOI: 10.1007/s003550050055.
- Á. Galambos and V. Reiner, *Acyclic sets of linear orders via the Bruhat orders*,
  Social Choice and Welfare 30 (2008), 245–282, DOI: 10.1007/s00355-007-0228-1.
* Dominic Keehan, Arkadii Slinko, *A composition of Condorcet domains*, arXiv:2412.09852 (2024)
  (source licensed under CC BY 4.0).
-/

universe u v

public section

namespace PaperLib.CondorcetDomain

/-- A strict linear ordering on `α`, bundling an `LT α` carrier with `IsStrictTotalOrder`. -/
structure LinearOrdering (α : Type u) where
  /-- The underlying strict comparison carrier `LT α`. -/
  toLT : LT α
  /-- Proof that `toLT.lt` is irreflexive, transitive, and trichotomous. -/
  isStrictTotalOrder : IsStrictTotalOrder α toLT.lt

namespace LinearOrdering

section Basic

variable {α : Type u} {β : Type v} {γ : Type*}

/-- The strict comparison relation `w.lt x y` of a `LinearOrdering`. -/
@[expose]
def lt (w : LinearOrdering α) (x y : α) : Prop := w.toLT.lt x y

instance instIsStrictTotalOrder (w : LinearOrdering α) : IsStrictTotalOrder α w.lt :=
  w.isStrictTotalOrder

/-- Extensionality for `LinearOrdering` via pointwise equivalence of `lt`. -/
@[ext]
theorem ext_lt {w₁ w₂ : LinearOrdering α} (h : ∀ x y, w₁.lt x y ↔ w₂.lt x y) : w₁ = w₂ := by
  rcases w₁ with ⟨⟨l₁⟩, _⟩
  rcases w₂ with ⟨⟨l₂⟩, _⟩
  congr 1; congr 1
  funext x y
  exact propext (h x y)

/-- Irreflexivity of `w.lt`. -/
theorem irrefl (w : LinearOrdering α) (x : α) : ¬w.lt x x := irrefl_of w.lt x

/-- Transitivity of `w.lt`. -/
theorem trans (w : LinearOrdering α) {x y z : α} : w.lt x y → w.lt y z → w.lt x z := trans_of w.lt

/-- Trichotomy of `w.lt`. -/
theorem trichotomous (w : LinearOrdering α) (x y : α) : w.lt x y ∨ x = y ∨ w.lt y x :=
  trichotomous_of w.lt x y

/-- Asymmetry of `w.lt`. -/
theorem asymm (w : LinearOrdering α) {x y : α} : w.lt x y → ¬w.lt y x := asymm_of w.lt

/-- Distinctness from strict comparison. -/
theorem ne_of_lt (w : LinearOrdering α) {x y : α} (h : w.lt x y) : x ≠ y := by
  rintro rfl; exact w.irrefl x h

/-- Negation of reversed comparison from `w.lt x y`. -/
theorem not_lt_of_gt (w : LinearOrdering α) {x y : α} (h : w.lt x y) : ¬w.lt y x := w.asymm h

/-- Any two distinct elements are strictly comparable. -/
theorem lt_or_gt_of_ne (w : LinearOrdering α) {x y : α} (h : x ≠ y) : w.lt x y ∨ w.lt y x :=
  (w.trichotomous x y).imp_right fun o ↦ o.resolve_left h

/-- For distinct elements, `w.lt x y` holds if and only if `¬w.lt y x`. -/
theorem lt_iff_not_lt_of_ne (w : LinearOrdering α) {x y : α} (h : x ≠ y) :
    w.lt x y ↔ ¬w.lt y x :=
  ⟨w.asymm, fun hnyx ↦ (w.lt_or_gt_of_ne h).resolve_right hnyx⟩

/-- Construct a `LinearOrdering` from a `LinearOrder` typeclass instance. -/
def ofLinearOrder (α : Type u) [LinearOrder α] : LinearOrdering α where
  toLT := ⟨(· < ·)⟩
  isStrictTotalOrder := inferInstance

/-- Characterization of `lt` for `ofLinearOrder`. -/
@[simp]
theorem ofLinearOrder_lt [LinearOrder α] (x y : α) : (ofLinearOrder α).lt x y ↔ x < y := Iff.rfl

/-- View a `LinearOrdering α` as a `LinearOrder α` using classical decidability. -/
@[instance_reducible]
noncomputable def toLinearOrder (w : LinearOrdering α) : LinearOrder α :=
  @linearOrderOfSTO α w.lt w.isStrictTotalOrder (Classical.decRel w.lt)

/-- Characterization of `<` for `w.toLinearOrder`. -/
@[simp]
theorem toLinearOrder_lt (w : LinearOrdering α) (x y : α) :
    @LT.lt α w.toLinearOrder.toLT x y ↔ w.lt x y := Iff.rfl

/-- The reverse (dual) linear ordering. -/
def reverse (w : LinearOrdering α) : LinearOrdering α where
  toLT := ⟨fun x y ↦ w.lt y x⟩
  isStrictTotalOrder :=
    { irrefl := w.irrefl
      trans := fun _ _ _ h₁ h₂ ↦ w.trans h₂ h₁
      trichotomous := fun x y h₁ h₂ ↦ by
        rcases w.trichotomous y x with hyx | rfl | hxy
        · exact absurd hyx h₁
        · rfl
        · exact absurd hxy h₂ }

/-- Characterization of `lt` for `w.reverse`. -/
@[simp]
theorem reverse_lt (w : LinearOrdering α) (x y : α) : w.reverse.lt x y ↔ w.lt y x := Iff.rfl

/-- Double reversal returns the original ordering. -/
@[simp]
theorem reverse_reverse (w : LinearOrdering α) : w.reverse.reverse = w := by ext x y; simp

/-- Reversal of linear orderings is injective. -/
theorem reverse_injective : Function.Injective (reverse : LinearOrdering α → LinearOrdering α) :=
  fun _ _ h ↦ by simpa using congrArg reverse h

/-- Injectivity equivalence for `reverse`. -/
@[simp]
theorem reverse_inj {w₁ w₂ : LinearOrdering α} : w₁.reverse = w₂.reverse ↔ w₁ = w₂ :=
  reverse_injective.eq_iff

/-- Transport a `LinearOrdering` along an equivalence `e : α ≃ β`. -/
def map (e : α ≃ β) (w : LinearOrdering α) : LinearOrdering β where
  toLT := ⟨fun x y ↦ w.lt (e.symm x) (e.symm y)⟩
  isStrictTotalOrder := InvImage.isStrictTotalOrder (r := w.lt) e.symm.injective

/-- Characterization of `lt` for `w.map e`. -/
@[simp]
theorem map_lt (e : α ≃ β) (w : LinearOrdering α) (x y : β) :
    (w.map e).lt x y ↔ w.lt (e.symm x) (e.symm y) := Iff.rfl

/-- Mapping along `Equiv.refl` leaves a linear ordering unchanged. -/
@[simp]
theorem map_refl (w : LinearOrdering α) : w.map (Equiv.refl α) = w := by ext x y; simp

/-- Composition law for `LinearOrdering.map`. -/
theorem map_trans (e₁ : α ≃ β) (e₂ : β ≃ γ) (w : LinearOrdering α) :
    (w.map e₁).map e₂ = w.map (e₁.trans e₂) := by ext x y; simp

/-- Mapping commutes with reversal. -/
theorem map_reverse (e : α ≃ β) (w : LinearOrdering α) :
    (w.map e).reverse = w.reverse.map e := by ext x y; simp

/-- Equivalence between `LinearOrdering α` and `LinearOrdering β` induced by `e : α ≃ β`. -/
def mapEquiv (e : α ≃ β) : LinearOrdering α ≃ LinearOrdering β where
  toFun := map e; invFun := map e.symm
  left_inv w := by ext x y; simp
  right_inv w := by ext x y; simp

/-- `LinearOrdering.map e` is injective. -/
theorem map_injective (e : α ≃ β) : Function.Injective (map e) := (mapEquiv e).injective

/-- Forward application of `mapEquiv`. -/
@[simp]
theorem mapEquiv_apply (e : α ≃ β) (w : LinearOrdering α) : mapEquiv e w = w.map e := by
  unfold mapEquiv; rfl

/-- Inverse application of `mapEquiv`. -/
@[simp]
theorem mapEquiv_symm_apply (e : α ≃ β) (w : LinearOrdering β) :
    (mapEquiv e).symm w = w.map e.symm := by
  unfold mapEquiv; rfl

/-- Restriction of a linear ordering to a subset `S : Set α`. -/
def restrict (S : Set α) (w : LinearOrdering α) : LinearOrdering S where
  toLT := ⟨fun x y ↦ w.lt x.val y.val⟩
  isStrictTotalOrder := InvImage.isStrictTotalOrder (r := w.lt) Subtype.val_injective

/-- Characterization of `lt` for `w.restrict S`. -/
@[simp]
theorem restrict_lt (S : Set α) (w : LinearOrdering α) (x y : S) :
    (w.restrict S).lt x y ↔ w.lt x.val y.val := Iff.rfl

/-- Restriction commutes with reversal. -/
theorem restrict_reverse (S : Set α) (w : LinearOrdering α) :
    (w.restrict S).reverse = w.reverse.restrict S := by ext x y; simp

/-- Deletion of a single alternative `a : α` from a linear ordering. -/
def erase (a : α) (w : LinearOrdering α) : LinearOrdering {x : α // x ≠ a} :=
  w.restrict {x | x ≠ a}

/-- Characterization of `lt` for `w.erase a`. -/
@[simp]
theorem erase_lt (a : α) (w : LinearOrdering α) (x y : {x : α // x ≠ a}) :
    (w.erase a).lt x y ↔ w.lt x.val y.val := Iff.rfl

/-- Deletion commutes with reversal. -/
theorem erase_reverse (a : α) (w : LinearOrdering α) :
    (w.erase a).reverse = w.reverse.erase a := by ext x y; simp

/-- Insert `a : α` strictly after all `x ≠ a` in an ordering on `{x : α // x ≠ a}`. -/
def extendBottom (a : α) (u : LinearOrdering {x : α // x ≠ a}) : LinearOrdering α where
  toLT := ⟨fun x y ↦ ∃ hx : x ≠ a, (∃ hy : y ≠ a, u.lt ⟨x, hx⟩ ⟨y, hy⟩) ∨ y = a⟩
  isStrictTotalOrder :=
    { irrefl := fun x ⟨hx, h⟩ ↦ h.elim (fun ⟨_, hlt⟩ ↦ u.irrefl ⟨x, hx⟩ hlt) hx
      trans := by
        rintro x y z ⟨hx, ⟨hy, hxy⟩ | rfl⟩ ⟨hy', ⟨hz, hyz⟩ | rfl⟩
        · exact ⟨hx, Or.inl ⟨hz, u.trans hxy hyz⟩⟩
        · exact ⟨hx, Or.inr rfl⟩
        · exact False.elim (hy' rfl)
        · exact False.elim (hy' rfl)
      trichotomous := by
        intro x y hxy hyx
        by_cases hx : x = a <;> by_cases hy : y = a
        · exact hx.trans hy.symm
        · exact False.elim (hyx ⟨hy, Or.inr hx⟩)
        · exact False.elim (hxy ⟨hx, Or.inr hy⟩)
        · rcases u.trichotomous ⟨x, hx⟩ ⟨y, hy⟩ with h | heq | h
          · exact absurd ⟨hx, Or.inl ⟨hy, h⟩⟩ hxy
          · exact congrArg Subtype.val heq
          · exact absurd ⟨hy, Or.inl ⟨hx, h⟩⟩ hyx }

/-- Full characterization of `lt` for `extendBottom`. -/
theorem extendBottom_lt_iff (a : α) (u : LinearOrdering {x : α // x ≠ a}) (x y : α) :
    (extendBottom a u).lt x y ↔ ∃ hx : x ≠ a, (∃ hy : y ≠ a, u.lt ⟨x, hx⟩ ⟨y, hy⟩) ∨ y = a :=
  Iff.rfl

/-- Any element `x ≠ a` precedes `a` in `extendBottom a u`. -/
@[simp]
theorem extendBottom_lt_self {a x : α} (u : LinearOrdering {x : α // x ≠ a}) (hx : x ≠ a) :
    (extendBottom a u).lt x a :=
  (extendBottom_lt_iff a u x a).mpr ⟨hx, Or.inr rfl⟩

/-- The appended bottom element `a` never precedes any element in `extendBottom a u`. -/
@[simp]
theorem not_extendBottom_lt_self (a : α) (u : LinearOrdering {x : α // x ≠ a}) (y : α) :
    ¬(extendBottom a u).lt a y := by
  rw [extendBottom_lt_iff]; rintro ⟨ha, _⟩; exact ha rfl

/-- On elements distinct from `a`, `extendBottom a u` agrees with `u`. -/
@[simp]
theorem extendBottom_lt_of_ne {a x y : α} (u : LinearOrdering {x : α // x ≠ a})
    (hx : x ≠ a) (hy : y ≠ a) : (extendBottom a u).lt x y ↔ u.lt ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [extendBottom_lt_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, h'⟩ ↦ h') (fun h' ↦ False.elim (hy h')),
    fun h ↦ ⟨hx, Or.inl ⟨hy, h⟩⟩⟩

/-- Erasing `a` from `extendBottom a u` recovers `u`. -/
@[simp]
theorem erase_extendBottom (a : α) (u : LinearOrdering {x : α // x ≠ a}) :
    (extendBottom a u).erase a = u := by ext ⟨x, hx⟩ ⟨y, hy⟩; simp [hx, hy]

/-- `extendBottom a` is injective. -/
theorem extendBottom_injective (a : α) :
    Function.Injective (extendBottom a : LinearOrdering {x : α // x ≠ a} → LinearOrdering α) :=
  fun _ _ h ↦ by simpa using congrArg (erase a) h

/-- Insert `a : α` strictly before all `x ≠ a` in an ordering on `{x : α // x ≠ a}`. -/
def extendTop (a : α) (u : LinearOrdering {x : α // x ≠ a}) : LinearOrdering α :=
  (extendBottom a u.reverse).reverse

/-- Reversing `extendBottom` yields `extendTop` of the reverse. -/
@[simp]
theorem reverse_extendBottom (a : α) (u : LinearOrdering {x : α // x ≠ a}) :
    (extendBottom a u).reverse = extendTop a u.reverse := by
  ext x y
  rw [extendTop, reverse_lt, reverse_lt, reverse_reverse]

/-- Reversing `extendTop` yields `extendBottom` of the reverse. -/
@[simp]
theorem reverse_extendTop (a : α) (u : LinearOrdering {x : α // x ≠ a}) :
    (extendTop a u).reverse = extendBottom a u.reverse := by
  ext x y
  rw [extendTop, reverse_lt, reverse_lt]

/-- Full characterization of `lt` for `extendTop`. -/
theorem extendTop_lt_iff (a : α) (u : LinearOrdering {x : α // x ≠ a}) (x y : α) :
    (extendTop a u).lt x y ↔ ∃ hy : y ≠ a, (∃ hx : x ≠ a, u.lt ⟨x, hx⟩ ⟨y, hy⟩) ∨ x = a := by
  rw [extendTop, reverse_lt, extendBottom_lt_iff]; simp

/-- The prepended top element `a` precedes any `y ≠ a` in `extendTop a u`. -/
@[simp]
theorem extendTop_self_lt {a y : α} (u : LinearOrdering {x : α // x ≠ a}) (hy : y ≠ a) :
    (extendTop a u).lt a y := by
  rw [extendTop, reverse_lt]; exact extendBottom_lt_self u.reverse hy

/-- No element precedes `a` in `extendTop a u`. -/
@[simp]
theorem not_extendTop_lt_self (a : α) (u : LinearOrdering {x : α // x ≠ a}) (x : α) :
    ¬(extendTop a u).lt x a := by
  rw [extendTop, reverse_lt]; exact not_extendBottom_lt_self a u.reverse x

/-- On elements distinct from `a`, `extendTop a u` agrees with `u`. -/
@[simp]
theorem extendTop_lt_of_ne {a x y : α} (u : LinearOrdering {x : α // x ≠ a})
    (hx : x ≠ a) (hy : y ≠ a) : (extendTop a u).lt x y ↔ u.lt ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [extendTop, reverse_lt, extendBottom_lt_of_ne u.reverse hy hx, reverse_lt]

/-- Erasing `a` from `extendTop a u` recovers `u`. -/
@[simp]
theorem erase_extendTop (a : α) (u : LinearOrdering {x : α // x ≠ a}) :
    (extendTop a u).erase a = u := by ext ⟨x, hx⟩ ⟨y, hy⟩; simp [hx, hy]

/-- `extendTop a` is injective. -/
theorem extendTop_injective (a : α) :
    Function.Injective (extendTop a : LinearOrdering {x : α // x ≠ a} → LinearOrdering α) :=
  fun _ _ h ↦ by simpa using congrArg (erase a) h

/-- Construct a `LinearOrdering α` from an enumeration `e : Fin n ≃ α`. -/
def ofEquiv {n : ℕ} (e : Fin n ≃ α) : LinearOrdering α where
  toLT := ⟨fun x y ↦ e.symm x < e.symm y⟩
  isStrictTotalOrder := InvImage.isStrictTotalOrder (r := ((· < ·) : Fin n → Fin n → Prop))
    e.symm.injective

/-- Characterization of `lt` for `ofEquiv e`. -/
@[simp]
theorem ofEquiv_lt {n : ℕ} (e : Fin n ≃ α) (x y : α) :
    (ofEquiv e).lt x y ↔ e.symm x < e.symm y := Iff.rfl

/-- Characterization of `lt` for `ofEquiv e` on enumerated elements. -/
theorem ofEquiv_lt_apply {n : ℕ} (e : Fin n ≃ α) (i j : Fin n) :
    (ofEquiv e).lt (e i) (e j) ↔ i < j := by simp

private theorem fin_filter_lt_card {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.val := by
  symm; rw [← Finset.card_range i.val]
  refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans i.isLt⟩)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)

/-- `ofEquiv` is injective on `Fin n ≃ α`. -/
theorem ofEquiv_injective {n : ℕ} :
    Function.Injective (ofEquiv : (Fin n ≃ α) → LinearOrdering α) := by
  intro e₁ e₂ h
  let g : Fin n ≃ Fin n := e₁.trans e₂.symm
  have hg : ∀ i j : Fin n, i < j ↔ g i < g j := fun i j ↦ by
    have hlt : (ofEquiv e₁).lt (e₁ i) (e₁ j) ↔ (ofEquiv e₂).lt (e₁ i) (e₁ j) := by rw [h]
    simpa [g] using hlt
  have hrefl : g = Equiv.refl (Fin n) := by
    ext1 i
    have hmap : Finset.univ.filter (· < g i) = (Finset.univ.filter (· < i)).map g.toEmbedding := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun hk ↦ ⟨g.symm k, (hg _ _).mpr (by simpa using hk), by simp⟩,
        fun ⟨j, hj, hjk⟩ ↦ hjk ▸ (hg j i).mp hj⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, fin_filter_lt_card (g i), fin_filter_lt_card i] at hcard
    exact Fin.ext hcard
  ext i; simpa [g] using congrArg (fun f : Fin n ≃ Fin n ↦ e₂ (f i)) hrefl

/-- Injectivity equivalence for `ofEquiv`. -/
@[simp]
theorem ofEquiv_inj {n : ℕ} {e₁ e₂ : Fin n ≃ α} : ofEquiv e₁ = ofEquiv e₂ ↔ e₁ = e₂ :=
  ofEquiv_injective.eq_iff

/-- Equivalence between `LinearOrdering α` and `Fin n ≃ α` when `Fintype.card α = n`. -/
noncomputable def equivFinEquiv {n : ℕ} [Fintype α] (h : Fintype.card α = n) :
    LinearOrdering α ≃ (Fin n ≃ α) where
  toFun w := (@Fintype.orderIsoFinOfCardEq α w.toLinearOrder _ n h).toEquiv
  invFun := ofEquiv
  left_inv w := by
    ext x y; let inst := w.toLinearOrder
    let iso := @Fintype.orderIsoFinOfCardEq α inst _ n h
    change iso.toEquiv.symm x < iso.toEquiv.symm y ↔ w.lt x y; simp [toLinearOrder_lt]
  right_inv e := by
    apply ofEquiv_injective; ext x y; let w := ofEquiv e; let inst := w.toLinearOrder
    let iso := @Fintype.orderIsoFinOfCardEq α inst _ n h
    change iso.toEquiv.symm x < iso.toEquiv.symm y ↔ (ofEquiv e).lt x y; simp [w, toLinearOrder_lt]

/-- Evaluation of `(equivFinEquiv h).symm`. -/
@[simp]
theorem equivFinEquiv_symm_apply {n : ℕ} [Fintype α] (h : Fintype.card α = n) (e : Fin n ≃ α) :
    (equivFinEquiv h).symm e = ofEquiv e := by
  unfold equivFinEquiv; rfl

noncomputable instance [Finite α] : Finite (LinearOrdering α) :=
  Finite.of_injective (fun w ↦ w.lt) fun _ _ h ↦
    ext_lt fun x y ↦ iff_of_eq (congrFun (congrFun h x) y)

noncomputable instance [Fintype α] : Fintype (LinearOrdering α) :=
  Fintype.ofFinite (LinearOrdering α)

/-- On a finite type `α`, there are `(Fintype.card α)!` strict linear orderings. -/
theorem card_linearOrdering [Fintype α] :
    Fintype.card (LinearOrdering α) = (Fintype.card α).factorial := by
  classical
  rw [Fintype.card_congr (equivFinEquiv (n := Fintype.card α) rfl),
    Fintype.card_equiv (Fintype.equivFin α).symm]
  simp

end Basic

end LinearOrdering

end PaperLib.CondorcetDomain

end
