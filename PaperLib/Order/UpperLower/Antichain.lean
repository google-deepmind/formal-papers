module

public import Mathlib.Order.UpperLower.Closure
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Lattice of Antichains, Well-Founded Generator Duality, and Maximal Antichains

This module develops the bundled carrier `Order.Antichain α` of antichains of an ordered type `α`,
its downward domination order, its unconditional join-semilattice structure on arbitrary partially
ordered sets, its completely distributive lattice structure and generator dualities with lower and
upper sets under ascending and descending chain conditions, and the hull-cover characterization and
Zorn extension theorem for inclusion-maximal antichains:

1. **Bundled antichains and downward domination** —
   `Order.Antichain α` packages subsets `s: Set α` satisfying `IsAntichain (· ≤ ·) s` with a
   `SetLike` interface, `Order.Antichain.singleton`, order-dual equivalence `Order.Antichain.dual`,
   and functorial transport `Order.Antichain.map` / `Order.Antichain.mapOrderIso`. On any preorder,
   `A ≤ B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b` defines a preorder with least element `⊥ = ∅` satisfying
   `A ≤ B ↔ (A: Set α) ⊆ lowerClosure B ↔ lowerClosure (A: Set α) ≤ lowerClosure (B: Set α)`.
2. **Unconditional poset, lower-closure embedding, join-semilattice, and infimum failure
** — On an arbitrary partially ordered set
   (with no finiteness or chain condition), downward domination is antisymmetric,
   `{x: α | Maximal (· ∈ lowerClosure (A: Set α)) x} = A`, `A ↦ lowerClosure (A: Set α)` forms
   an order embedding `Order.Antichain.lowerClosureEmbedding: Order.Antichain α ↪o LowerSet α`, and
   `A ⊔ B:= {x: α | Maximal (· ∈ (A: Set α) ∪ B) x}` makes `Order.Antichain α` a bounded-below
   join-semilattice satisfying `lowerClosure (A ⊔ B: Set α) = lowerClosure A ⊔ lowerClosure B`.
   Without `[WellFoundedGT α]`, binary infima can fail: on the nontrivial poset
   `Order.Antichain.NatBelowTwo:= ℕ ⊕ₗ Order.Antichain.DiscreteTwo`, the two top singletons admit
   no greatest lower bound (`Order.Antichain.not_exists_isGLB_natBelowTwo`).
3. **Well-founded generator dualities** —
   `LowerSet.maximalAntichain` and `UpperSet.minimalAntichain` extract maximal and minimal
   antichains. Under `[WellFoundedGT α]`, every lower set is the lower closure of a unique
   antichain, yielding `Order.Antichain.lowerClosureOrderIso: Order.Antichain α ≃o LowerSet α` and
   `Order.Antichain.upperSetComplOrderIso: Order.Antichain α ≃o UpperSet α` and equipping
   `Order.Antichain α` with a diamond-free `CompletelyDistribLattice` structure. Dually,
   `[WellFoundedLT α]` yields `UpperSet.minimalAntichainEquiv` and
   `Order.Antichain.dualUpperClosureOrderIso: (Order.Antichain αᵒᵈ)ᵒᵈ ≃o UpperSet α`. On finite
   posets, `Nat.card (Order.Antichain α) = Nat.card (LowerSet α) = Nat.card (UpperSet α)` (`= 6` on
   `Bool × Bool`).
4. **Maximal antichain hull covers and Zorn** — On
   any preorder, `IsMaxAntichain (· ≤ ·) s` holds iff `s` is an antichain with
   `(upperClosure s: Set α) ∪ lowerClosure s = univ`, and every antichain extends to a maximal
   antichain (`IsAntichain.exists_subset_isMaxAntichain`). On any poset, antichains are order-convex
   (`Order.Antichain.ordConnected`) with `(upperClosure s: Set α) ∩ lowerClosure s = s`
   (`IsAntichain.upperClosure_inter_lowerClosure`), witnessed on `Bool × Bool`.

## Main declarations

- `Order.Antichain`, `Order.Antichain.singleton`, `Order.Antichain.dual`, `Order.Antichain.map`,
  `Order.Antichain.mapOrderIso`
- `Order.Antichain.le_iff`, `Order.Antichain.le_iff_subset_lowerClosure`,
  `Order.Antichain.lowerClosure_le_lowerClosure_iff`
- `Order.Antichain.maximal_mem_lowerClosure`, `Order.Antichain.lowerClosureEmbedding`,
  `Order.Antichain.exists_le_maximal_union`, `Order.Antichain.lowerClosure_sup`
- `Order.Antichain.DiscreteTwo`, `Order.Antichain.NatBelowTwo`,
  `Order.Antichain.not_exists_isGLB_natBelowTwo`
- `LowerSet.maximalAntichain`, `UpperSet.minimalAntichain`,
  `LowerSet.lowerClosure_maximalAntichain`, `LowerSet.maximalAntichain_lowerClosure`,
  `LowerSet.existsUnique_antichain_lowerClosure_eq`
- `Order.Antichain.lowerClosureOrderIso`, `Order.Antichain.upperSetComplOrderIso`
- `UpperSet.upperClosure_minimalAntichain`, `UpperSet.minimalAntichain_upperClosure`,
  `UpperSet.existsUnique_antichain_upperClosure_eq`, `UpperSet.minimalAntichainEquiv`,
  `Order.Antichain.dualUpperClosureOrderIso`
- `Order.Antichain.natCard_eq_natCard_lowerSet`, `Order.Antichain.natCard_eq_natCard_upperSet`,
  `Order.Antichain.natCard_bool_prod_bool`
- `isMaxAntichain_iff_upperClosure_union_lowerClosure`,
  `isMaxAntichain_iff_compl_upperClosure_le_lowerClosure`,
  `IsAntichain.exists_subset_isMaxAntichain`, `Order.Antichain.ordConnected`,
  `IsAntichain.upperClosure_inter_lowerClosure`, `IsMaxAntichain.boolProdOffDiag`,
  `IsAntichain.not_isMaxAntichain_singleton_true_false`

## References

* Xiang-dong Hou, *Some Algebraic Questions about the Reed-Muller Code*, arXiv:2209.00169 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open OrderDual Set

namespace Order

/-- Bundled antichain of a type `α` equipped with a binary relation `≤`: a subset `carrier : Set α`
whose distinct elements are pairwise incomparable under `≤`. -/
structure Antichain (α : Type*) [LE α] where
  /-- The underlying subset of elements belonging to the antichain. -/
  carrier : Set α
  /-- Distinct elements of `carrier` are unrelated by `≤`. -/
  isAntichain' : IsAntichain (· ≤ ·) carrier

namespace Antichain

section LE

variable {α β γ : Type*} [LE α] [LE β] [LE γ]

/-- Coercion from bundled antichains `Order.Antichain α` to subsets `Set α`. -/
instance instSetLike : SetLike (Antichain α) α where
  coe := Antichain.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Extensionality for bundled antichains via membership. -/
@[ext] theorem ext {A B : Antichain α} (h : ∀ a, a ∈ A ↔ a ∈ B) : A = B := SetLike.ext h

/-- The carrier field of a bundled antichain coincides with its set coercion. -/
@[simp] lemma carrier_eq_coe (A : Antichain α) : A.carrier = (A : Set α) := rfl

/-- Coercion of a constructed bundled antichain recovers its underlying set. -/
@[simp, norm_cast]
lemma coe_mk (s : Set α) (hs : IsAntichain (· ≤ ·) s) : ((⟨s, hs⟩ : Antichain α) : Set α) = s := rfl

/-- Membership in a constructed bundled antichain agrees with membership in its underlying set. -/
@[simp, grind =] lemma mem_mk {s : Set α} (hs : IsAntichain (· ≤ ·) s) {a : α} :
    a ∈ (⟨s, hs⟩ : Antichain α) ↔ a ∈ s := Iff.rfl

/-- Every bundled `Order.Antichain α` satisfies `IsAntichain (· ≤ ·)` on its underlying set. -/
protected theorem isAntichain (A : Antichain α) : IsAntichain (· ≤ ·) (A : Set α) := A.isAntichain'

/-- Comparable elements of a bundled antichain are equal. -/
protected theorem eq {A : Antichain α} {a b : α} (ha : a ∈ A) (hb : b ∈ A) (h : a ≤ b) : a = b :=
  A.isAntichain.eq ha hb h

/-- The singleton antichain `{a}` associated with an element `a : α`. -/
def singleton (a : α) : Antichain α := ⟨{a}, IsAntichain.singleton⟩

/-- Definitional unfolding of `Order.Antichain.singleton`. -/
lemma singleton_def (a : α) : singleton a = ⟨{a}, IsAntichain.singleton⟩ := rfl

/-- The underlying set of `Order.Antichain.singleton a` is `{a}`. -/
@[simp, norm_cast, grind =] lemma coe_singleton (a : α) : (singleton a : Set α) = {a} := rfl

/-- Membership criterion for `Order.Antichain.singleton`. -/
@[simp, grind =] lemma mem_singleton_iff {a b : α} : a ∈ singleton b ↔ a = b := Iff.rfl

/-- The singleton constructor `Order.Antichain.singleton` is injective. -/
theorem singleton_injective : Function.Injective (singleton : α → Antichain α) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg SetLike.coe h)

/-- Two singleton antichains are equal if and only if their elements are equal. -/
@[simp] lemma singleton_inj {a b : α} : singleton a = singleton b ↔ a = b :=
  singleton_injective.eq_iff

/-- Canonical equivalence between antichains of `α` and antichains of the order dual `αᵒᵈ`,
preserving the underlying subset via `OrderDual.ofDual` and `OrderDual.toDual`. -/
def dual : Antichain α ≃ Antichain αᵒᵈ where
  toFun A := ⟨ofDual ⁻¹' (A : Set α), A.isAntichain.to_dual⟩
  invFun A := ⟨toDual ⁻¹' (A : Set αᵒᵈ), A.isAntichain.to_dual⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Order.Antichain.dual`. -/
lemma dual_def : (dual : Antichain α ≃ Antichain αᵒᵈ) =
    ⟨fun A ↦ ⟨ofDual ⁻¹' (A : Set α), A.isAntichain.to_dual⟩,
     fun A ↦ ⟨toDual ⁻¹' (A : Set αᵒᵈ), A.isAntichain.to_dual⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Underlying set of `Order.Antichain.dual A`. -/
@[simp, norm_cast, grind =]
lemma coe_dual (A : Antichain α) : (dual A : Set αᵒᵈ) = ofDual ⁻¹' (A : Set α) := rfl

/-- Underlying set of `Order.Antichain.dual.symm A`. -/
@[simp, norm_cast, grind =]
lemma coe_dual_symm (A : Antichain αᵒᵈ) : (dual.symm A : Set α) = toDual ⁻¹' (A : Set αᵒᵈ) := rfl

/-- Membership criterion for `Order.Antichain.dual A`. -/
@[simp, grind =] lemma mem_dual_iff {A : Antichain α} {x : αᵒᵈ} : x ∈ dual A ↔ ofDual x ∈ A :=
  Iff.rfl

/-- Membership criterion for `Order.Antichain.dual.symm A`. -/
@[simp, grind =] lemma mem_dual_symm_iff {A : Antichain αᵒᵈ} {x : α} :
    x ∈ dual.symm A ↔ toDual x ∈ A := Iff.rfl

/-- Action of `Order.Antichain.dual` on a singleton antichain. -/
@[simp] lemma dual_singleton (a : α) : dual (singleton a) = singleton (toDual a) := rfl

/-- Action of `Order.Antichain.dual.symm` on a singleton antichain. -/
@[simp] lemma dual_symm_singleton (a : αᵒᵈ) : dual.symm (singleton a) = singleton (ofDual a) := rfl

/-- An order isomorphism `e : α ≃o β` between types equipped with `≤` induces an equivalence
`Order.Antichain α ≃ Order.Antichain β` by direct image and preimage. -/
def map (e : α ≃o β) : Antichain α ≃ Antichain β where
  toFun A := ⟨e '' (A : Set α), A.isAntichain.image_iso e⟩
  invFun B := ⟨e ⁻¹' (B : Set β), B.isAntichain.preimage_iso e⟩
  left_inv A := SetLike.coe_injective (e.preimage_image A)
  right_inv B := SetLike.coe_injective (e.image_preimage B)

/-- Definitional unfolding of `Order.Antichain.map`. -/
lemma map_def (e : α ≃o β) : map e =
    ⟨fun A ↦ ⟨e '' (A : Set α), A.isAntichain.image_iso e⟩,
     fun B ↦ ⟨e ⁻¹' (B : Set β), B.isAntichain.preimage_iso e⟩,
     fun A ↦ SetLike.coe_injective (e.preimage_image A),
     fun B ↦ SetLike.coe_injective (e.image_preimage B)⟩ := rfl

/-- Underlying set of `Order.Antichain.map e A`. -/
@[simp, norm_cast, grind =]
lemma coe_map (e : α ≃o β) (A : Antichain α) : (map e A : Set β) = e '' (A : Set α) := rfl

/-- Underlying set of `(Order.Antichain.map e).symm B`. -/
@[simp, norm_cast, grind =]
lemma coe_map_symm (e : α ≃o β) (B : Antichain β) : (map e).symm B = e ⁻¹' (B : Set β) := rfl

/-- Membership criterion for `Order.Antichain.map e A`. -/
@[simp, grind =] lemma mem_map_iff {e : α ≃o β} {A : Antichain α} {b : β} :
    b ∈ map e A ↔ e.symm b ∈ A :=
  ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ (e.symm_apply_apply a).symm ▸ ha,
    fun hb ↦ ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩

/-- Membership criterion for `(Order.Antichain.map e).symm B`. -/
@[grind =] lemma mem_map_symm_iff {e : α ≃o β} {B : Antichain β} {a : α} :
    a ∈ (map e).symm B ↔ e a ∈ B := Iff.rfl

/-- The inverse of `Order.Antichain.map e` equals `Order.Antichain.map e.symm`. -/
@[simp] lemma map_symm (e : α ≃o β) : (map e).symm = map e.symm := by
  ext B a; simp [mem_map_symm_iff]

/-- Functoriality of `Order.Antichain.map` on the identity order isomorphism. -/
@[simp] lemma map_refl : map (OrderIso.refl α) = Equiv.refl (Antichain α) := by ext A a; simp

/-- Functoriality of `Order.Antichain.map` on compositions of order isomorphisms. -/
@[simp] lemma map_trans (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    map (e₁.trans e₂) = (map e₁).trans (map e₂) := by ext A c; simp

/-- Action of `Order.Antichain.map e` on a singleton antichain. -/
@[simp] lemma map_singleton (e : α ≃o β) (a : α) : map e (singleton a) = singleton (e a) := by
  ext b; simp [OrderIso.symm_apply_eq]

end LE

section Preorder

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- The downward domination preorder on `Order.Antichain α`: `A ≤ B` holds when every element of `A`
is bounded above by at least one element of `B`. -/
instance instPreorder : Preorder (Antichain α) where
  le A B := ∀ a ∈ A, ∃ b ∈ B, a ≤ b
  le_refl A a ha := ⟨a, ha, le_rfl⟩
  le_trans A B C hAB hBC a ha := by
    obtain ⟨b, hb, hab⟩ := hAB a ha
    obtain ⟨c, hc, hbc⟩ := hBC b hb
    exact ⟨c, hc, hab.trans hbc⟩

/-- Characterization of the downward domination relation `A ≤ B` on `Order.Antichain α`. -/
@[grind =] theorem le_iff {A B : Antichain α} : A ≤ B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

/-- Subset inclusion implies downward domination on antichains. -/
theorem le_of_subset {A B : Antichain α} (h : (A : Set α) ⊆ B) : A ≤ B :=
  fun a ha ↦ ⟨a, h ha, le_rfl⟩

/-- The empty antichain `∅` is the least element of `Order.Antichain α` under domination. -/
instance instOrderBot : OrderBot (Antichain α) where
  bot := ⟨∅, IsAntichain.empty⟩
  bot_le _ _ ha := False.elim ha

/-- `Order.Antichain α` is inhabited by the empty antichain `⊥`. -/
instance instInhabited : Inhabited (Antichain α) := ⟨⊥⟩

/-- Definitional unfolding of the bottom element `⊥ : Order.Antichain α`. -/
lemma bot_def : (⊥ : Antichain α) = ⟨∅, IsAntichain.empty⟩ := rfl

/-- The underlying set of `⊥ : Order.Antichain α` is empty. -/
@[simp, norm_cast, grind =] lemma coe_bot : ((⊥ : Antichain α) : Set α) = ∅ := rfl

/-- No element belongs to `⊥ : Order.Antichain α`. -/
@[simp] lemma notMem_bot {a : α} : a ∉ (⊥ : Antichain α) := id

/-- An antichain's underlying set is empty if and only if it equals `⊥`. -/
@[simp] lemma coe_eq_empty {A : Antichain α} : (A : Set α) = ∅ ↔ A = ⊥ := by
  rw [← coe_bot, SetLike.coe_set_eq]

/-- An antichain's underlying set is nonempty if and only if it is not `⊥`. -/
@[simp] lemma coe_nonempty {A : Antichain α} : (A : Set α).Nonempty ↔ A ≠ ⊥ :=
  Set.ne_empty_iff_nonempty.symm.trans coe_eq_empty.not

/-- Every singleton antichain is nonzero (`≠ ⊥`). -/
@[simp] lemma singleton_ne_bot (a : α) : singleton a ≠ ⊥ :=
  coe_nonempty.mp (Set.singleton_nonempty a)

/-- `Order.Antichain.dual` maps `⊥` to `⊥`. -/
@[simp] lemma dual_bot : dual (⊥ : Antichain α) = ⊥ := rfl

/-- `Order.Antichain.dual.symm` maps `⊥` to `⊥`. -/
@[simp] lemma dual_symm_bot : dual.symm (⊥ : Antichain αᵒᵈ) = ⊥ := rfl

/-- `Order.Antichain.map e` maps `⊥` to `⊥`. -/
@[simp] lemma map_bot (e : α ≃o β) : map e (⊥ : Antichain α) = ⊥ := by ext b; simp

/-- Downward domination `A ≤ B` holds if and only if `(A : Set α) ⊆ lowerClosure B`. -/
theorem le_iff_subset_lowerClosure {A B : Antichain α} :
    A ≤ B ↔ (A : Set α) ⊆ lowerClosure (B : Set α) := by simp [le_iff, Set.subset_def]

/-- Lower closure preserves and reflects the downward domination preorder on antichains. -/
theorem lowerClosure_le_lowerClosure_iff {A B : Antichain α} :
    lowerClosure (A : Set α) ≤ lowerClosure (B : Set α) ↔ A ≤ B := by
  rw [lowerClosure_le, le_iff_subset_lowerClosure]

/-- Domination criterion for a singleton antichain `singleton a ≤ B`. -/
@[simp, grind =] lemma singleton_le_iff {a : α} {B : Antichain α} :
    singleton a ≤ B ↔ ∃ b ∈ B, a ≤ b := by simp [le_iff]

/-- Domination between singleton antichains reduces to the underlying order. -/
@[grind =] lemma singleton_le_singleton_iff {a b : α} :
    singleton a ≤ singleton b ↔ a ≤ b := by simp

/-- Order isomorphism `Order.Antichain α ≃o Order.Antichain β` induced by `e : α ≃o β`. -/
def mapOrderIso (e : α ≃o β) : Antichain α ≃o Antichain β where
  toEquiv := map e
  map_rel_iff' {A B} := by
    constructor
    · intro h a ha
      obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := h (e a) ⟨a, ha, rfl⟩
      exact ⟨b, hb, e.map_rel_iff.mp hab⟩
    · rintro h _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := h a ha
      exact ⟨e b, ⟨b, hb, rfl⟩, e.map_rel_iff.mpr hab⟩

/-- Definitional unfolding of `Order.Antichain.mapOrderIso`. -/
lemma mapOrderIso_def (e : α ≃o β) : (mapOrderIso e).toEquiv = map e := rfl

/-- Evaluation of `Order.Antichain.mapOrderIso e` agrees with `Order.Antichain.map e`. -/
@[simp] lemma mapOrderIso_apply (e : α ≃o β) (A : Antichain α) : mapOrderIso e A = map e A := rfl

/-- Evaluation of `(Order.Antichain.mapOrderIso e).symm` agrees with `(map e).symm`. -/
@[simp] lemma mapOrderIso_symm_apply (e : α ≃o β) (B : Antichain β) :
    (mapOrderIso e).symm B = (map e).symm B := rfl

/-- The inverse of `Order.Antichain.mapOrderIso e` is `mapOrderIso e.symm`. -/
@[simp] lemma mapOrderIso_symm (e : α ≃o β) : (mapOrderIso e).symm = mapOrderIso e.symm := by
  ext B a; simp

/-- Functoriality of `Order.Antichain.mapOrderIso` on the identity order isomorphism. -/
@[simp] lemma mapOrderIso_refl : mapOrderIso (OrderIso.refl α) = OrderIso.refl (Antichain α) := by
  ext A a; simp

/-- Functoriality of `Order.Antichain.mapOrderIso` on compositions of order isomorphisms. -/
@[simp] lemma mapOrderIso_trans (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    mapOrderIso (e₁.trans e₂) = (mapOrderIso e₁).trans (mapOrderIso e₂) := by ext A c; simp

end Preorder

section PartialOrder

variable {α : Type*} [PartialOrder α]

/-- On any partially ordered set `α` (with no finiteness or chain condition), downward domination on
`Order.Antichain α` is antisymmetric and therefore forms a partial order. -/
instance instPartialOrder : PartialOrder (Antichain α) where
  le_antisymm A B hAB hBA := SetLike.coe_injective <| Set.Subset.antisymm
    (fun a ha ↦ by
      obtain ⟨b, hb, hab⟩ := hAB a ha
      obtain ⟨a', ha', hba'⟩ := hBA b hb
      obtain rfl : a = a' := A.eq ha ha' (hab.trans hba')
      exact le_antisymm hab hba' ▸ hb)
    (fun b hb ↦ by
      obtain ⟨a, ha, hba⟩ := hBA b hb
      obtain ⟨b', hb', hab'⟩ := hAB a ha
      obtain rfl : b = b' := B.eq hb hb' (hba.trans hab')
      exact le_antisymm hba hab' ▸ ha)

/-- Every bundled antichain `A : Order.Antichain α` in a partially ordered set is order-convex. -/
protected theorem ordConnected (A : Antichain α) : (A : Set α).OrdConnected :=
  A.isAntichain.ordConnected

/-- For any antichain `A : Order.Antichain α` in a partially ordered set, the maximal elements of
`lowerClosure (A : Set α)` recover `A` identically. -/
theorem maximal_mem_lowerClosure (A : Antichain α) :
    {x : α | Maximal (· ∈ lowerClosure (A : Set α)) x} = (A : Set α) :=
  Set.ext fun _ ↦ A.isAntichain.maximal_mem_lowerClosure_iff_mem

/-- Maximal elements of the lower closure of an antichain `A` recover `A`. -/
@[simp] lemma setOf_maximal_exists_le (A : Antichain α) :
    {x : α | Maximal (fun y ↦ ∃ a ∈ A, y ≤ a) x} = (A : Set α) :=
  maximal_mem_lowerClosure A

/-- For any antichain `A : Order.Antichain α` in a partially ordered set, the minimal elements of
`upperClosure (A : Set α)` recover `A` identically. -/
theorem minimal_mem_upperClosure (A : Antichain α) :
    {x : α | Minimal (· ∈ upperClosure (A : Set α)) x} = (A : Set α) :=
  Set.ext fun _ ↦ A.isAntichain.minimal_mem_upperClosure_iff_mem

/-- Minimal elements of the upper closure of an antichain `A` recover `A`. -/
@[simp] lemma setOf_minimal_exists_ge (A : Antichain α) :
    {x : α | Minimal (fun y ↦ ∃ a ∈ A, a ≤ y) x} = (A : Set α) :=
  minimal_mem_upperClosure A

/-- Lower closure is injective on bundled antichains in any partially ordered set. -/
theorem lowerClosure_injective :
    Function.Injective (fun A : Antichain α ↦ lowerClosure (A : Set α)) := by
  intro A B (h : lowerClosure (A : Set α) = lowerClosure (B : Set α))
  apply SetLike.coe_injective
  rw [← maximal_mem_lowerClosure A, ← maximal_mem_lowerClosure B, h]

/-- Order embedding of `Order.Antichain α` into `LowerSet α` sending an antichain `A` to its lower
closure `lowerClosure (A : Set α)`. -/
def lowerClosureEmbedding : Antichain α ↪o LowerSet α where
  toFun A := lowerClosure (A : Set α)
  inj' := lowerClosure_injective
  map_rel_iff' := lowerClosure_le_lowerClosure_iff

/-- Definitional unfolding of `Order.Antichain.lowerClosureEmbedding`. -/
lemma lowerClosureEmbedding_def : (lowerClosureEmbedding : Antichain α ↪o LowerSet α) =
    ⟨⟨fun A ↦ lowerClosure (A : Set α), lowerClosure_injective⟩,
      lowerClosure_le_lowerClosure_iff⟩ := rfl

/-- Evaluation of `Order.Antichain.lowerClosureEmbedding` at `A`. -/
@[simp, grind =] lemma lowerClosureEmbedding_apply (A : Antichain α) :
    lowerClosureEmbedding A = lowerClosure (A : Set α) := rfl

/-- Two antichains have equal lower closures if and only if they are equal. -/
@[simp] lemma lowerClosure_eq_lowerClosure_iff {A B : Antichain α} :
    lowerClosure (A : Set α) = lowerClosure (B : Set α) ↔ A = B :=
  lowerClosure_injective.eq_iff

/-- Strict order on lower closures of antichains agrees with strict domination on antichains. -/
@[simp] lemma lowerClosure_lt_lowerClosure_iff {A B : Antichain α} :
    lowerClosure (A : Set α) < lowerClosure (B : Set α) ↔ A < B :=
  lowerClosureEmbedding.lt_iff_lt

/-- The lower closure of an antichain is `⊥` if and only if the antichain is `⊥`. -/
lemma lowerClosure_eq_bot_iff {A : Antichain α} : lowerClosure (A : Set α) = ⊥ ↔ A = ⊥ := by
  rw [← lowerClosure_empty, ← coe_bot, lowerClosure_eq_lowerClosure_iff]

/-- Explicit binary supremum on `Order.Antichain α` in an arbitrary partially ordered set:
`A ⊔ B` consists of the maximal elements of `(A : Set α) ∪ B`. -/
instance instMax : Max (Antichain α) where
  max A B := ⟨{x : α | Maximal (· ∈ (A : Set α) ∪ B) x}, setOfPred_maximal_antichain _⟩

/-- Definitional unfolding of the binary join `A ⊔ B` on `Order.Antichain α`. -/
lemma sup_def (A B : Antichain α) :
    A ⊔ B = ⟨{x : α | Maximal (· ∈ (A : Set α) ∪ B) x}, setOfPred_maximal_antichain _⟩ := rfl

/-- Underlying set of the binary join `A ⊔ B` on `Order.Antichain α`. -/
@[norm_cast, grind =] lemma coe_sup (A B : Antichain α) :
    ((A ⊔ B : Antichain α) : Set α) = {x : α | Maximal (· ∈ (A : Set α) ∪ B) x} := rfl

/-- Membership criterion for the binary join `A ⊔ B` on `Order.Antichain α`. -/
@[simp, grind =] lemma mem_sup_iff {A B : Antichain α} {x : α} :
    x ∈ A ⊔ B ↔ Maximal (· ∈ (A : Set α) ∪ B) x := Iff.rfl

/-- Two-step chain bound for the union of two antichains in an arbitrary poset: no three-element
strict chain `x < y < z` can lie in `(A : Set α) ∪ B`, so every `x ∈ (A : Set α) ∪ B` is bounded
above by a maximal element of `(A : Set α) ∪ B`. -/
theorem exists_le_maximal_union {A B : Antichain α} {x : α} (hx : x ∈ (A : Set α) ∪ B) :
    ∃ m, x ≤ m ∧ Maximal (· ∈ (A : Set α) ∪ B) m := by
  by_cases hxmax : Maximal (· ∈ (A : Set α) ∪ B) x
  · exact ⟨x, le_rfl, hxmax⟩
  · obtain ⟨y, hxy, hy⟩ := exists_gt_of_not_maximal hx hxmax
    refine ⟨y, hxy.le, ⟨hy, fun z hz hyz ↦ ?_⟩⟩
    by_contra hzy
    have hyz_lt : y < z := lt_of_le_not_ge hyz hzy
    have hxz_lt : x < z := hxy.trans hyz_lt
    rcases hx with hxA | hxB <;> rcases hy with hyA | hyB <;> rcases hz with hzA | hzB
    · exact A.isAntichain.not_lt hxA hyA hxy
    · exact A.isAntichain.not_lt hxA hyA hxy
    · exact A.isAntichain.not_lt hxA hzA hxz_lt
    · exact B.isAntichain.not_lt hyB hzB hyz_lt
    · exact A.isAntichain.not_lt hyA hzA hyz_lt
    · exact B.isAntichain.not_lt hxB hzB hxz_lt
    all_goals exact B.isAntichain.not_lt hxB hyB hxy

/-- For any two antichains `A, B` in an arbitrary partially ordered set, the lower closure of
`A ⊔ B` equals `lowerClosure A ⊔ lowerClosure B`. -/
@[simp] theorem lowerClosure_sup (A B : Antichain α) :
    lowerClosure ((A ⊔ B : Antichain α) : Set α) =
      lowerClosure (A : Set α) ⊔ lowerClosure (B : Set α) := by
  rw [← lowerClosure_union]
  refine le_antisymm (lowerClosure_mono (setOfPred_maximal_subset _)) (lowerClosure_le.mpr ?_)
  intro x hx
  obtain ⟨m, hxm, hm⟩ := exists_le_maximal_union hx
  exact ⟨m, hm, hxm⟩

/-- `Order.Antichain α` is unconditionally a join-semilattice for every poset `α`. -/
instance instSemilatticeSup : SemilatticeSup (Antichain α) :=
  lowerClosure_injective.semilatticeSup _
    lowerClosure_le_lowerClosure_iff lowerClosure_lt_lowerClosure_iff lowerClosure_sup

/-- `Order.Antichain.lowerClosureEmbedding` preserves the least element `⊥`. -/
theorem lowerClosureEmbedding_bot : lowerClosureEmbedding (⊥ : Antichain α) = ⊥ :=
  lowerClosure_empty

/-- `Order.Antichain.lowerClosureEmbedding` preserves binary joins `⊔`. -/
theorem lowerClosureEmbedding_sup (A B : Antichain α) :
    lowerClosureEmbedding (A ⊔ B) = lowerClosureEmbedding A ⊔ lowerClosureEmbedding B :=
  lowerClosure_sup A B

/-- If `a ≤ b`, then the join of `singleton a` and `singleton b` is `singleton b`. -/
lemma singleton_sup_singleton_of_le {a b : α} (hab : a ≤ b) :
    singleton a ⊔ singleton b = singleton b :=
  sup_eq_right.mpr (singleton_le_singleton_iff.mpr hab)

end PartialOrder

section NoBinaryInfCounterexample

/-- Two-element type `{t0, t1}` carrying the discrete partial order `x ≤ y ↔ x = y`, used as the
incomparable pair of upper bounds in `Order.Antichain.NatBelowTwo`. -/
inductive DiscreteTwo : Type
  | /-- First incomparable element. -/ t0 : DiscreteTwo
  | /-- Second incomparable element. -/ t1 : DiscreteTwo
  deriving DecidableEq

namespace DiscreteTwo

/-- `Order.Antichain.DiscreteTwo` has two distinct elements. -/
instance instNontrivial : Nontrivial DiscreteTwo := ⟨⟨.t0, .t1, by decide⟩⟩

/-- Explicit two-element `Fintype` structure on `Order.Antichain.DiscreteTwo`. -/
instance instFintype : Fintype DiscreteTwo where
  elems := {.t0, .t1}
  complete x := by cases x <;> simp

/-- Discrete partial order `x ≤ y ↔ x = y` on `Order.Antichain.DiscreteTwo`. -/
instance instPartialOrder : PartialOrder DiscreteTwo where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ _ := h₁

/-- The order on `Order.Antichain.DiscreteTwo` is equality. -/
@[simp, grind =] lemma le_iff {x y : DiscreteTwo} : x ≤ y ↔ x = y := Iff.rfl

end DiscreteTwo

/-- Concrete partially ordered set `ℕ ⊕ₗ DiscreteTwo` placing the ascending chain `ℕ` strictly
below two incomparable elements `t0` and `t1`. -/
abbrev NatBelowTwo : Type := ℕ ⊕ₗ DiscreteTwo

/-- `Order.Antichain.NatBelowTwo` is nontrivial. -/
instance instNontrivialNatBelowTwo : Nontrivial NatBelowTwo :=
  ⟨⟨toLex (.inr .t0), toLex (.inr .t1), by decide⟩⟩

private lemma singleton_inl_mem_lowerBounds_natBelowTwo (n : ℕ) :
    singleton (toLex (Sum.inl n) : NatBelowTwo) ∈
      lowerBounds ({singleton (toLex (.inr .t0)), singleton (toLex (.inr .t1))} :
        Set (Antichain NatBelowTwo)) := by
  rintro A (rfl | rfl) <;> simp

/-- Sharpness of the ascending chain condition for binary infima of antichains: in
`Order.Antichain NatBelowTwo`, the singleton antichains `{t0}` and `{t1}` admit no greatest lower
bound because their common lower bounds are `⊥` and `{n}` (`n : ℕ`), which have no maximum. -/
theorem not_exists_isGLB_natBelowTwo :
    ¬ ∃ C : Antichain NatBelowTwo,
        IsGLB ({singleton (toLex (.inr .t0)), singleton (toLex (.inr .t1))} :
          Set (Antichain NatBelowTwo)) C := by
  rintro ⟨C, hC⟩
  have hC_nat : ∀ x ∈ C, ∃ n : ℕ, x = toLex (Sum.inl n) := by
    intro x hx
    obtain ⟨_, rfl, h0⟩ := hC.1 (Or.inl rfl) x hx
    obtain ⟨_, rfl, h1⟩ := hC.1 (Or.inr rfl) x hx
    rcases hx_sum : ofLex x with n | t
    · exact ⟨n, by rw [← hx_sum]; rfl⟩
    · have hx_eq : x = toLex (Sum.inr t) := by rw [← hx_sum]; rfl
      rw [hx_eq] at h0 h1
      exact DiscreteTwo.noConfusion
        ((Sum.Lex.inr_le_inr_iff.mp h0).symm.trans (Sum.Lex.inr_le_inr_iff.mp h1))
  rcases (C : Set NatBelowTwo).eq_empty_or_nonempty with hCe | ⟨x, hx⟩
  · obtain ⟨y, hy, -⟩ := hC.2 (singleton_inl_mem_lowerBounds_natBelowTwo 0) _ rfl
    exact (hCe ▸ hy : y ∈ (∅ : Set NatBelowTwo))
  · obtain ⟨n, rfl⟩ := hC_nat x hx
    obtain ⟨y, hy, hny⟩ := hC.2 (singleton_inl_mem_lowerBounds_natBelowTwo (n + 1)) _ rfl
    obtain ⟨m, rfl⟩ := hC_nat y hy
    have hnm : n + 1 ≤ m := Sum.Lex.inl_le_inl_iff.mp hny
    have hxy_eq : (toLex (Sum.inl n) : NatBelowTwo) = toLex (Sum.inl m) :=
      C.eq hx hy (Sum.Lex.inl_le_inl_iff.mpr (Nat.le_of_succ_le hnm))
    have hnm_eq : n = m := Sum.inl.inj (congrArg ofLex hxy_eq)
    omega

end NoBinaryInfCounterexample

end Antichain

end Order

/-! ### Maximal and Minimal Antichains of Lower and Upper Sets -/

namespace LowerSet

section PartialOrder

variable {α : Type*} [PartialOrder α]

/-- The bundled antichain of maximal elements of a lower set `I : LowerSet α`. -/
def maximalAntichain (I : LowerSet α) : Order.Antichain α :=
  ⟨{x : α | Maximal (· ∈ I) x}, setOfPred_maximal_antichain _⟩

/-- Definitional unfolding of `LowerSet.maximalAntichain`. -/
lemma maximalAntichain_def (I : LowerSet α) :
    I.maximalAntichain = ⟨{x : α | Maximal (· ∈ I) x}, setOfPred_maximal_antichain _⟩ := rfl

/-- Underlying set of `LowerSet.maximalAntichain I`. -/
@[norm_cast, grind =] lemma coe_maximalAntichain (I : LowerSet α) :
    (I.maximalAntichain : Set α) = {x : α | Maximal (· ∈ I) x} := rfl

/-- Membership criterion for `LowerSet.maximalAntichain I`. -/
@[simp, grind =] lemma mem_maximalAntichain_iff {I : LowerSet α} {x : α} :
    x ∈ I.maximalAntichain ↔ Maximal (· ∈ I) x := Iff.rfl

/-- The lower closure of `I.maximalAntichain` is contained in `I`. -/
lemma lowerClosure_maximalAntichain_le (I : LowerSet α) :
    lowerClosure (I.maximalAntichain : Set α) ≤ I :=
  lowerClosure_le.mpr (setOfPred_maximal_subset _)

/-- The maximal antichain of the empty lower set `⊥` is `⊥`. -/
@[simp] lemma maximalAntichain_bot : (⊥ : LowerSet α).maximalAntichain = ⊥ := by ext x; simp

/-- In any partially ordered set, the maximal antichain of `lowerClosure (A : Set α)` for an
antichain `A : Order.Antichain α` equals `A`. -/
@[simp] theorem maximalAntichain_lowerClosure (A : Order.Antichain α) :
    (lowerClosure (A : Set α)).maximalAntichain = A :=
  SetLike.coe_injective A.maximal_mem_lowerClosure

/-- The maximal antichain of a principal lower set `LowerSet.Iic a` is `singleton a`. -/
@[simp] lemma maximalAntichain_Iic (a : α) :
    (LowerSet.Iic a).maximalAntichain = Order.Antichain.singleton a := by
  rw [← lowerClosure_singleton, ← Order.Antichain.coe_singleton, maximalAntichain_lowerClosure]

end PartialOrder

section WellFoundedGT

variable {α : Type*} [PartialOrder α] [WellFoundedGT α]

/-- Under the ascending chain condition (`[WellFoundedGT α]`), every lower set `I : LowerSet α`
equals the lower closure of its maximal antichain `I.maximalAntichain`. -/
@[simp] theorem lowerClosure_maximalAntichain (I : LowerSet α) :
    lowerClosure (I.maximalAntichain : Set α) = I := by
  refine le_antisymm I.lowerClosure_maximalAntichain_le fun x hx ↦ ?_
  obtain ⟨m, hxm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ I) x hx
  exact ⟨m, hm, hxm⟩

/-- Under `[WellFoundedGT α]`, `LowerSet.maximalAntichain` is monotone with respect to inclusion on
`LowerSet α` and downward domination on `Order.Antichain α`. -/
theorem maximalAntichain_mono : Monotone (maximalAntichain : LowerSet α → Order.Antichain α) := by
  intro I J hIJ
  rwa [← Order.Antichain.lowerClosure_le_lowerClosure_iff, lowerClosure_maximalAntichain,
    lowerClosure_maximalAntichain]

/-- Under `[WellFoundedGT α]`, every lower set `I : LowerSet α` is the lower closure of a unique
antichain `A : Order.Antichain α`, namely `I.maximalAntichain`. -/
theorem existsUnique_antichain_lowerClosure_eq (I : LowerSet α) :
    ∃! A : Order.Antichain α, lowerClosure (A : Set α) = I :=
  ⟨I.maximalAntichain, I.lowerClosure_maximalAntichain,
    fun _ hA ↦ hA ▸ (maximalAntichain_lowerClosure _).symm⟩

end WellFoundedGT

end LowerSet

namespace UpperSet

section PartialOrder

variable {α : Type*} [PartialOrder α]

/-- The bundled antichain of minimal elements of an upper set `U : UpperSet α`. -/
def minimalAntichain (U : UpperSet α) : Order.Antichain α :=
  ⟨{x : α | Minimal (· ∈ U) x}, setOfPred_minimal_antichain _⟩

/-- Definitional unfolding of `UpperSet.minimalAntichain`. -/
lemma minimalAntichain_def (U : UpperSet α) :
    U.minimalAntichain = ⟨{x : α | Minimal (· ∈ U) x}, setOfPred_minimal_antichain _⟩ := rfl

/-- Underlying set of `UpperSet.minimalAntichain U`. -/
@[norm_cast, grind =] lemma coe_minimalAntichain (U : UpperSet α) :
    (U.minimalAntichain : Set α) = {x : α | Minimal (· ∈ U) x} := rfl

/-- Membership criterion for `UpperSet.minimalAntichain U`. -/
@[simp, grind =] lemma mem_minimalAntichain_iff {U : UpperSet α} {x : α} :
    x ∈ U.minimalAntichain ↔ Minimal (· ∈ U) x := Iff.rfl

/-- `U` contains the upper closure of `U.minimalAntichain` (under reverse inclusion). -/
lemma le_upperClosure_minimalAntichain (U : UpperSet α) :
    U ≤ upperClosure (U.minimalAntichain : Set α) :=
  le_upperClosure.mpr (setOfPred_minimal_subset _)

/-- The minimal antichain of the empty upper set `⊤` is `⊥`. -/
@[simp] lemma minimalAntichain_top : (⊤ : UpperSet α).minimalAntichain = ⊥ := by ext x; simp

/-- In any partially ordered set, the minimal antichain of `upperClosure (A : Set α)` for an
antichain `A : Order.Antichain α` equals `A`. -/
@[simp] theorem minimalAntichain_upperClosure (A : Order.Antichain α) :
    (upperClosure (A : Set α)).minimalAntichain = A :=
  SetLike.coe_injective A.minimal_mem_upperClosure

/-- The minimal antichain of a principal upper set `UpperSet.Ici a` is `singleton a`. -/
@[simp] lemma minimalAntichain_Ici (a : α) :
    (UpperSet.Ici a).minimalAntichain = Order.Antichain.singleton a := by
  rw [← upperClosure_singleton, ← Order.Antichain.coe_singleton, minimalAntichain_upperClosure]

end PartialOrder

section WellFoundedLT

variable {α : Type*} [PartialOrder α] [WellFoundedLT α]

/-- Under the descending chain condition (`[WellFoundedLT α]`), every upper set `U : UpperSet α`
equals the upper closure of its minimal antichain `U.minimalAntichain`. -/
@[simp] theorem upperClosure_minimalAntichain (U : UpperSet α) :
    upperClosure (U.minimalAntichain : Set α) = U := by
  refine le_antisymm (fun x hx ↦ ?_) U.le_upperClosure_minimalAntichain
  obtain ⟨m, hmx, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) x hx
  exact ⟨m, hm, hmx⟩

/-- Under `[WellFoundedLT α]`, every upper set `U : UpperSet α` is the upper closure of a unique
antichain `A : Order.Antichain α`, namely `U.minimalAntichain`. -/
theorem existsUnique_antichain_upperClosure_eq (U : UpperSet α) :
    ∃! A : Order.Antichain α, upperClosure (A : Set α) = U :=
  ⟨U.minimalAntichain, U.upperClosure_minimalAntichain,
    fun _ hA ↦ hA ▸ (minimalAntichain_upperClosure _).symm⟩

/-- Canonical bijection between `UpperSet α` and `Order.Antichain α` under `[WellFoundedLT α]`,
sending `U ↦ U.minimalAntichain` with inverse `A ↦ upperClosure (A : Set α)`. -/
def minimalAntichainEquiv : UpperSet α ≃ Order.Antichain α where
  toFun := minimalAntichain
  invFun A := upperClosure (A : Set α)
  left_inv := upperClosure_minimalAntichain
  right_inv := minimalAntichain_upperClosure

/-- Definitional unfolding of `UpperSet.minimalAntichainEquiv`. -/
lemma minimalAntichainEquiv_def : (minimalAntichainEquiv : UpperSet α ≃ Order.Antichain α) =
    ⟨minimalAntichain, fun A ↦ upperClosure (A : Set α),
      upperClosure_minimalAntichain, minimalAntichain_upperClosure⟩ := rfl

/-- Evaluation of `UpperSet.minimalAntichainEquiv` at `U`. -/
@[simp, grind =] lemma minimalAntichainEquiv_apply (U : UpperSet α) :
    minimalAntichainEquiv U = U.minimalAntichain := rfl

/-- Evaluation of `UpperSet.minimalAntichainEquiv.symm` at `A`. -/
@[simp, grind =] lemma minimalAntichainEquiv_symm_apply (A : Order.Antichain α) :
    minimalAntichainEquiv.symm A = upperClosure (A : Set α) := rfl

end WellFoundedLT

end UpperSet

/-! ### Complete Distributive Lattice and Duality Isomorphisms on Antichains -/

namespace Order.Antichain

section WellFoundedGT

variable {α : Type*} [PartialOrder α] [WellFoundedGT α]

/-- Under `[WellFoundedGT α]`, lower closure defines an order isomorphism
`Order.Antichain α ≃o LowerSet α` with inverse `LowerSet.maximalAntichain`. -/
def lowerClosureOrderIso : Antichain α ≃o LowerSet α where
  toFun A := lowerClosure (A : Set α)
  invFun := LowerSet.maximalAntichain
  left_inv := LowerSet.maximalAntichain_lowerClosure
  right_inv := LowerSet.lowerClosure_maximalAntichain
  map_rel_iff' := lowerClosure_le_lowerClosure_iff

/-- Definitional unfolding of `Order.Antichain.lowerClosureOrderIso`. -/
lemma lowerClosureOrderIso_def : (lowerClosureOrderIso : Antichain α ≃o LowerSet α) =
    ⟨⟨fun A ↦ lowerClosure (A : Set α), LowerSet.maximalAntichain,
      LowerSet.maximalAntichain_lowerClosure, LowerSet.lowerClosure_maximalAntichain⟩,
      lowerClosure_le_lowerClosure_iff⟩ := rfl

/-- Evaluation of `Order.Antichain.lowerClosureOrderIso` at `A`. -/
@[simp, grind =] lemma lowerClosureOrderIso_apply (A : Antichain α) :
    lowerClosureOrderIso A = lowerClosure (A : Set α) := rfl

/-- Evaluation of `Order.Antichain.lowerClosureOrderIso.symm` at `I`. -/
@[simp, grind =] lemma lowerClosureOrderIso_symm_apply (I : LowerSet α) :
    (lowerClosureOrderIso (α := α)).symm I = I.maximalAntichain := rfl

/-- Under `[WellFoundedGT α]`, composing `lowerClosureOrderIso` with complementation yields an
order isomorphism `Order.Antichain α ≃o UpperSet α` sending `A ↦ (lowerClosure (A : Set α)).compl`
with inverse `U ↦ U.compl.maximalAntichain`. -/
def upperSetComplOrderIso : Antichain α ≃o UpperSet α :=
  lowerClosureOrderIso.trans upperSetIsoLowerSet.symm

/-- Definitional unfolding of `Order.Antichain.upperSetComplOrderIso`. -/
lemma upperSetComplOrderIso_def : (upperSetComplOrderIso : Antichain α ≃o UpperSet α) =
    lowerClosureOrderIso.trans upperSetIsoLowerSet.symm := rfl

/-- Evaluation of `Order.Antichain.upperSetComplOrderIso` at `A`. -/
@[simp, grind =] lemma upperSetComplOrderIso_apply (A : Antichain α) :
    upperSetComplOrderIso A = (lowerClosure (A : Set α)).compl := rfl

/-- Evaluation of `Order.Antichain.upperSetComplOrderIso.symm` at `U`. -/
@[simp, grind =] lemma upperSetComplOrderIso_symm_apply (U : UpperSet α) :
    (upperSetComplOrderIso (α := α)).symm U = U.compl.maximalAntichain := rfl

/-- Greatest element of `Order.Antichain α` under `[WellFoundedGT α]`, given by the antichain of
globally maximal elements `(⊤ : LowerSet α).maximalAntichain`. -/
instance instTop : Top (Antichain α) where
  top := lowerClosureOrderIso.symm ⊤

/-- The lower closure of `⊤ : Order.Antichain α` is `⊤ : LowerSet α`. -/
@[simp] lemma lowerClosure_top : lowerClosure ((⊤ : Antichain α) : Set α) = ⊤ :=
  LowerSet.lowerClosure_maximalAntichain ⊤

/-- Underlying set of `⊤ : Order.Antichain α` is `{x | IsMax x}`. -/
@[norm_cast, grind =] lemma coe_top : ((⊤ : Antichain α) : Set α) = {x : α | IsMax x} := by
  rw [← maximal_mem_lowerClosure (⊤ : Antichain α), lowerClosure_top]; ext x; simp

/-- Membership in `⊤ : Order.Antichain α` characterizes maximal elements of `α`. -/
@[simp, grind =] lemma mem_top_iff {x : α} : x ∈ (⊤ : Antichain α) ↔ IsMax x := by
  rw [← SetLike.mem_coe, coe_top, Set.mem_ofPred_eq]

/-- Binary infimum on `Order.Antichain α` under `[WellFoundedGT α]`:
`A ⊓ B = (lowerClosure A ⊓ lowerClosure B).maximalAntichain`. -/
instance instMin : Min (Antichain α) where
  min A B := lowerClosureOrderIso.symm (lowerClosure (A : Set α) ⊓ lowerClosure (B : Set α))

/-- Lower closure preserves binary meets on `Order.Antichain α` under `[WellFoundedGT α]`. -/
@[simp] lemma lowerClosure_inf (A B : Antichain α) :
    lowerClosure ((A ⊓ B : Antichain α) : Set α) =
      lowerClosure (A : Set α) ⊓ lowerClosure (B : Set α) :=
  LowerSet.lowerClosure_maximalAntichain _

/-- Underlying set of the binary meet `A ⊓ B` on `Order.Antichain α`. -/
@[norm_cast, grind =] lemma coe_inf (A B : Antichain α) :
    ((A ⊓ B : Antichain α) : Set α) =
      {x : α | Maximal (· ∈ (lowerClosure (A : Set α) : Set α) ∩ lowerClosure (B : Set α)) x} := by
  rw [← maximal_mem_lowerClosure (A ⊓ B), lowerClosure_inf]; rfl

/-- Arbitrary supremum on `Order.Antichain α` under `[WellFoundedGT α]`:
`sSup S = (⨆ A ∈ S, lowerClosure A).maximalAntichain`. -/
instance instSupSet : SupSet (Antichain α) where
  sSup S := lowerClosureOrderIso.symm (⨆ A ∈ S, lowerClosure (A : Set α))

/-- Lower closure preserves arbitrary suprema on `Order.Antichain α` under `[WellFoundedGT α]`. -/
@[simp] lemma lowerClosure_sSup (S : Set (Antichain α)) :
    lowerClosure ((sSup S : Antichain α) : Set α) = ⨆ A ∈ S, lowerClosure (A : Set α) :=
  LowerSet.lowerClosure_maximalAntichain _

/-- Underlying set of the arbitrary supremum `sSup S` on `Order.Antichain α`. -/
@[norm_cast, grind =] lemma coe_sSup (S : Set (Antichain α)) :
    ((sSup S : Antichain α) : Set α) =
      {x : α | Maximal (· ∈ ⋃ A ∈ S, (lowerClosure (A : Set α) : Set α)) x} := by
  rw [← maximal_mem_lowerClosure (sSup S), lowerClosure_sSup]
  simp only [← SetLike.mem_coe, LowerSet.coe_iSup₂]

/-- Arbitrary infimum on `Order.Antichain α` under `[WellFoundedGT α]`:
`sInf S = (⨅ A ∈ S, lowerClosure A).maximalAntichain`. -/
instance instInfSet : InfSet (Antichain α) where
  sInf S := lowerClosureOrderIso.symm (⨅ A ∈ S, lowerClosure (A : Set α))

/-- Lower closure preserves arbitrary infima on `Order.Antichain α` under `[WellFoundedGT α]`. -/
@[simp] lemma lowerClosure_sInf (S : Set (Antichain α)) :
    lowerClosure ((sInf S : Antichain α) : Set α) = ⨅ A ∈ S, lowerClosure (A : Set α) :=
  LowerSet.lowerClosure_maximalAntichain _

/-- Underlying set of the arbitrary infimum `sInf S` on `Order.Antichain α`. -/
@[norm_cast, grind =] lemma coe_sInf (S : Set (Antichain α)) :
    ((sInf S : Antichain α) : Set α) =
      {x : α | Maximal (· ∈ ⋂ A ∈ S, (lowerClosure (A : Set α) : Set α)) x} := by
  rw [← maximal_mem_lowerClosure (sInf S), lowerClosure_sInf]
  simp only [← SetLike.mem_coe, LowerSet.coe_iInf₂]

/-- Under `[WellFoundedGT α]`, `Order.Antichain α` is a complete lattice pulled back from
`LowerSet α` along `Order.Antichain.lowerClosure_injective`, extending `instPartialOrder`,
`instSemilatticeSup`, and `instOrderBot` with zero instance diamonds. -/
instance instCompleteLattice : CompleteLattice (Antichain α) :=
  lowerClosure_injective.completeLattice _
    lowerClosure_le_lowerClosure_iff lowerClosure_lt_lowerClosure_iff
    lowerClosure_sup lowerClosure_inf lowerClosure_sSup lowerClosure_sInf
    lowerClosure_top lowerClosure_empty

/-- Under `[WellFoundedGT α]`, `Order.Antichain α` is a completely distributive lattice. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (Antichain α) :=
  .ofMinimalAxioms <|
    lowerClosure_injective.completelyDistribLatticeMinimalAxioms .of _
      lowerClosure_sSup lowerClosure_sInf

/-- Lower closure preserves indexed suprema on `Order.Antichain α` under `[WellFoundedGT α]`. -/
@[simp] lemma lowerClosure_iSup {ι : Sort*} (f : ι → Antichain α) :
    lowerClosure ((⨆ i, f i : Antichain α) : Set α) = ⨆ i, lowerClosure (f i : Set α) := by
  rw [iSup, lowerClosure_sSup, iSup_range]

/-- Lower closure preserves indexed infima on `Order.Antichain α` under `[WellFoundedGT α]`. -/
@[simp] lemma lowerClosure_iInf {ι : Sort*} (f : ι → Antichain α) :
    lowerClosure ((⨅ i, f i : Antichain α) : Set α) = ⨅ i, lowerClosure (f i : Set α) := by
  rw [iInf, lowerClosure_sInf, iInf_range]

end WellFoundedGT

section WellFoundedLT

variable {α : Type*} [PartialOrder α] [WellFoundedLT α]

/-- Under `[WellFoundedLT α]`, the dual of downward domination on `Order.Antichain αᵒᵈ` (namely
upward domination: every element of the second antichain lies above some element of the first) is
order-isomorphic to `UpperSet α` ordered by reverse inclusion, sending `toDual A` to
`upperClosure (dual.symm A : Set α)` with inverse `U ↦ toDual (dual U.minimalAntichain)`. -/
def dualUpperClosureOrderIso : (Antichain αᵒᵈ)ᵒᵈ ≃o UpperSet α where
  toEquiv :=
    { toFun := fun A ↦ upperClosure (dual.symm (ofDual A) : Set α)
      invFun := fun U ↦ toDual (dual U.minimalAntichain)
      left_inv := fun A ↦ ofDual.injective <| dual.symm.injective <|
        UpperSet.minimalAntichain_upperClosure (dual.symm (ofDual A))
      right_inv := UpperSet.upperClosure_minimalAntichain }
  map_rel_iff' {A B} := by
    change upperClosure (dual.symm (ofDual A) : Set α) ≤
        upperClosure (dual.symm (ofDual B) : Set α) ↔ ofDual B ≤ ofDual A
    rw [le_upperClosure]
    constructor
    · intro h x hx
      obtain ⟨a, ha, hax⟩ := h hx
      exact ⟨toDual a, ha, hax⟩
    · intro h a ha
      obtain ⟨b, hb, hab⟩ := h (toDual a) ha
      exact ⟨ofDual b, hb, hab⟩

/-- Evaluation of `Order.Antichain.dualUpperClosureOrderIso` at `A`. -/
@[simp, grind =] lemma dualUpperClosureOrderIso_apply (A : (Antichain αᵒᵈ)ᵒᵈ) :
    dualUpperClosureOrderIso A = upperClosure (dual.symm (ofDual A) : Set α) := rfl

/-- Action of `Order.Antichain.dualUpperClosureOrderIso` on `toDual (dual A)`. -/
@[grind =] lemma dualUpperClosureOrderIso_toDual_dual (A : Antichain α) :
    dualUpperClosureOrderIso (toDual (dual A)) = upperClosure (A : Set α) := rfl

/-- Evaluation of `Order.Antichain.dualUpperClosureOrderIso.symm` at `U`. -/
@[simp, grind =] lemma dualUpperClosureOrderIso_symm_apply (U : UpperSet α) :
    (dualUpperClosureOrderIso (α := α)).symm U = toDual (dual U.minimalAntichain) := rfl

end WellFoundedLT

section FiniteCard

variable (α : Type*) [PartialOrder α] [Finite α]

/-- On any finite partially ordered set `α`, the number of antichains equals the number of lower
sets (`Nat.card (Order.Antichain α) = Nat.card (LowerSet α)`). -/
theorem natCard_eq_natCard_lowerSet : Nat.card (Antichain α) = Nat.card (LowerSet α) :=
  Nat.card_congr (lowerClosureOrderIso (α := α)).toEquiv

/-- On any finite partially ordered set `α`, the number of antichains equals the number of upper
sets (`Nat.card (Order.Antichain α) = Nat.card (UpperSet α)`). -/
theorem natCard_eq_natCard_upperSet : Nat.card (Antichain α) = Nat.card (UpperSet α) :=
  Nat.card_congr (upperSetComplOrderIso (α := α)).toEquiv

private noncomputable def boolProdLowerSetFinsetEquiv :
    LowerSet (Bool × Bool) ≃ {S : Finset (Bool × Bool) // ∀ x ∈ S, ∀ y, y ≤ x → y ∈ S} where
  toFun I := ⟨(I : Set (Bool × Bool)).toFinite.toFinset, fun x hx y hyx ↦ by
    rw [Set.Finite.mem_toFinset] at hx ⊢; exact I.lower hyx hx⟩
  invFun S := ⟨(S.val : Set (Bool × Bool)), fun x y hyx hx ↦ S.property x hx y hyx⟩
  left_inv I := by ext x; simp
  right_inv S := by ext x; simp

/-- Concrete evaluation on the four-element diamond poset `Bool × Bool`: there are exactly `6`
antichains (`∅`, four singletons, and `{(true, false), (false, true)}`). -/
theorem natCard_bool_prod_bool : Nat.card (Antichain (Bool × Bool)) = 6 := by
  rw [natCard_eq_natCard_lowerSet (Bool × Bool), Nat.card_congr boolProdLowerSetFinsetEquiv,
    Nat.card_eq_fintype_card]
  decide

end FiniteCard

end Order.Antichain

/-! ### Inclusion-Maximal Antichains, Hull Covers, Zorn Extension, and Order-Convexity -/

section MaximalAntichains

section Zorn

variable {α : Type*} {r : α → α → Prop}

/-- **Zorn Extension for Antichains**: for any binary relation `r` on `α`, every `r`-antichain
`s : Set α` is contained in at least one inclusion-maximal `r`-antichain `m : Set α`. -/
theorem IsAntichain.exists_subset_isMaxAntichain {s : Set α} (hs : IsAntichain r s) :
    ∃ m : Set α, s ⊆ m ∧ IsMaxAntichain r m := by
  have hchain : ∀ c ⊆ {t : Set α | IsAntichain r t}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {t : Set α | IsAntichain r t}, ∀ z ∈ c, z ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, fun x ⟨tx, htx, hxt⟩ y ⟨ty, hty, hyt⟩ hne ↦ ?_,
      fun z hz ↦ Set.subset_sUnion_of_mem hz⟩
    rcases hch.total htx hty with hxy | hyx
    · exact hc hty (hxy hxt) hyt hne
    · exact hc htx hxt (hyx hyt) hne
  obtain ⟨m, hsm, hmax⟩ := zorn_subset_nonempty {t : Set α | IsAntichain r t} hchain s hs
  exact ⟨m, hsm, maximal_isAntichain_iff.mp hmax⟩

end Zorn

section Preorder

variable {α : Type*} [Preorder α] {s : Set α}

/-- **Maximal Antichain Hull Cover Characterization**: in any preorder `α`, a subset `s : Set α` is
an inclusion-maximal antichain if and only if `s` is an antichain whose upper and lower closures
cover `α` (`(upperClosure s : Set α) ∪ lowerClosure s = Set.univ`). -/
theorem isMaxAntichain_iff_upperClosure_union_lowerClosure :
    IsMaxAntichain (· ≤ ·) s ↔
      IsAntichain (· ≤ ·) s ∧ (upperClosure s : Set α) ∪ (lowerClosure s : Set α) = Set.univ := by
  refine ⟨fun ⟨hs, hmax⟩ ↦ ⟨hs, Set.eq_univ_of_forall fun x ↦ ?_⟩, fun ⟨hs, hcov⟩ ↦ ⟨hs, ?_⟩⟩
  · by_cases hxs : x ∈ s
    · exact Or.inl (subset_upperClosure hxs)
    · by_contra hx
      simp only [Set.mem_union, SetLike.mem_coe, mem_upperClosure, mem_lowerClosure,
        not_or, not_exists, not_and] at hx
      have hins : IsAntichain (· ≤ ·) (insert x s) :=
        hs.insert (fun b hb _ hbx ↦ hx.1 b hb hbx) (fun b hb _ hxb ↦ hx.2 b hb hxb)
      exact hxs (hmax hins (Set.subset_insert x s) ▸ Set.mem_insert x s)
  · intro t ht hst
    refine hst.antisymm fun x hxt ↦ ?_
    rcases (hcov ▸ Set.mem_univ x : x ∈ (upperClosure s : Set α) ∪ lowerClosure s) with
      ⟨a, has, hax⟩ | ⟨a, has, hxa⟩
    · exact ht.eq (hst has) hxt hax ▸ has
    · exact ht.eq hxt (hst has) hxa ▸ has

/-- Complement form of the maximal antichain hull-cover criterion: in any preorder `α`, a subset
`s : Set α` is an inclusion-maximal antichain if and only if `s` is an antichain and
`(upperClosure s).compl ≤ lowerClosure s`. -/
theorem isMaxAntichain_iff_compl_upperClosure_le_lowerClosure :
    IsMaxAntichain (· ≤ ·) s ↔
      IsAntichain (· ≤ ·) s ∧ (upperClosure s).compl ≤ lowerClosure s := by
  rw [isMaxAntichain_iff_upperClosure_union_lowerClosure, ← LowerSet.coe_subset_coe,
    UpperSet.coe_compl, compl_subset_iff_union]

end Preorder

section PartialOrder

variable {α : Type*} [PartialOrder α] {s : Set α}

/-- In any partially ordered set, the upper and lower closures of an antichain `s` intersect
precisely in `s`. -/
theorem IsAntichain.upperClosure_inter_lowerClosure (hs : IsAntichain (· ≤ ·) s) :
    (upperClosure s : Set α) ∩ (lowerClosure s : Set α) = s :=
  hs.ordConnected.upperClosure_inter_lowerClosure

/-- If `s` is an inclusion-maximal antichain in a partially ordered set, then `upperClosure s` and
`lowerClosure s` cover `α` and intersect in `s`. -/
theorem IsMaxAntichain.upperClosure_union_and_inter (hs : IsMaxAntichain (· ≤ ·) s) :
    (upperClosure s : Set α) ∪ (lowerClosure s : Set α) = Set.univ ∧
      (upperClosure s : Set α) ∩ (lowerClosure s : Set α) = s :=
  ⟨(isMaxAntichain_iff_upperClosure_union_lowerClosure.mp hs).2,
    hs.isAntichain.upperClosure_inter_lowerClosure⟩

end PartialOrder

section Witnesses

/-- Positive non-vacuity witness on the nontrivial poset `Bool × Bool`: the two-element off-diagonal
`{(true, false), (false, true)}` is an inclusion-maximal antichain. -/
theorem IsMaxAntichain.boolProdOffDiag :
    IsMaxAntichain (· ≤ ·) ({(true, false), (false, true)} : Set (Bool × Bool)) := by
  rw [isMaxAntichain_iff_upperClosure_union_lowerClosure]
  refine ⟨?_, Set.eq_univ_of_forall ?_⟩
  · rintro ⟨a₁, b₁⟩ (h₁ | h₁) ⟨a₂, b₂⟩ (h₂ | h₂) hne hle <;>
      cases h₁ <;> cases h₂ <;> cases hle <;> contradiction
  · rintro ⟨false | true, false | true⟩
    · exact Or.inr ⟨(true, false), Or.inl rfl, by decide⟩
    · exact Or.inl ⟨(false, true), Or.inr rfl, le_rfl⟩
    · exact Or.inl ⟨(true, false), Or.inl rfl, le_rfl⟩
    · exact Or.inl ⟨(true, false), Or.inl rfl, by decide⟩

/-- Negative non-tautology witness on `Bool × Bool`: the singleton `{(true, false)}` is an
antichain that is not inclusion-maximal (since `(false, true)` is incomparable with
`(true, false)`). -/
theorem IsAntichain.not_isMaxAntichain_singleton_true_false :
    IsAntichain (· ≤ ·) ({(true, false)} : Set (Bool × Bool)) ∧
      ¬ IsMaxAntichain (· ≤ ·) ({(true, false)} : Set (Bool × Bool)) := by
  refine ⟨IsAntichain.singleton, fun hmax ↦ ?_⟩
  have hcov := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp hmax).2
  rcases (hcov ▸ Set.mem_univ _ :
      ((false, true) : Bool × Bool) ∈
        (upperClosure ({(true, false)} : Set (Bool × Bool)) : Set (Bool × Bool)) ∪
          lowerClosure ({(true, false)} : Set (Bool × Bool))) with
    ⟨x, hx, hle⟩ | ⟨x, hx, hle⟩ <;>
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact absurd hle (by decide)

end Witnesses

end MaximalAntichains
