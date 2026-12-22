module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Preorder.Finite

/-!
# Forest Posets, Dual Forest Posets, and Rooted-Tree Decompositions

This module develops the order-theoretic structure, closure properties, and canonical rooted-cone
decompositions of forest posets and dual forest posets:
1. **Forest posets and dual forest posets**: `Order.IsForestPoset` (any two elements below a common
   element are comparable) and `Order.IsDualForestPoset` (any two elements above a common element
   are comparable), opposite-order duality (`Order.isForestPoset_orderDual_iff`,
   `Order.isDualForestPoset_orderDual_iff`), principal-chain characterizations on preorders
   (`Order.isForestPoset_iff_forall_isChain_Iic`, `Order.isDualForestPoset_iff_forall_isChain_Ici`),
   and finite unique-cover characterizations (`Order.isForestPoset_iff_covBy_unique`,
   `Order.isDualForestPoset_iff_covBy_unique`).
2. **Invariance and closure properties**: triviality on `Subsingleton`
   (`Order.IsForestPoset.of_subsingleton`, `Order.IsDualForestPoset.of_subsingleton`) and
   `LinearOrder` (`Order.IsForestPoset.of_linearOrder`, `Order.IsDualForestPoset.of_linearOrder`),
   pullback along order embeddings and invariance under order isomorphisms
   (`OrderEmbedding.isForestPoset`, `OrderEmbedding.isDualForestPoset`,
   `OrderIso.isForestPoset_iff`, `OrderIso.isDualForestPoset_iff`), inheritance by subtypes
   (`Order.IsForestPoset.subtype`, `Order.IsDualForestPoset.subtype`), equivalences for binary and
   indexed disjoint unions (`Order.isForestPoset_sum_iff`, `Order.isDualForestPoset_sum_iff`,
   `Order.isForestPoset_sigma_iff`, `Order.isDualForestPoset_sigma_iff`), and closure under ordinal
   sums with linear orders (`Order.IsForestPoset.lexSum_of_linearOrder`,
   `Order.IsDualForestPoset.lexSum_of_linearOrder`).
3. **Canonical rooted-tree component decompositions**: on finite partial orders, unique minimal
   and maximal roots (`Order.IsForestPoset.existsUnique_isMin_le`, `Order.IsForestPoset.minRoot`,
   `Order.IsDualForestPoset.existsUnique_isMax_ge`, `Order.IsDualForestPoset.maxRoot`) and canonical
   order isomorphisms decomposing a finite forest poset into the principal upper cones of its
   minimal elements (`Order.IsForestPoset.orderIsoSigmaIsMin`) and a finite dual forest poset into
   the principal lower cones of its maximal elements (`Order.IsDualForestPoset.orderIsoSigmaIsMax`),
   together with explicit `[Nontrivial]` separation witnesses.

## Main declarations

- `Order.IsForestPoset`, `Order.IsDualForestPoset`: downward-branching and upward-branching
  comparability predicates on a type equipped with `≤`.
- `Order.isForestPoset_iff_forall_isChain_Iic`, `Order.isDualForestPoset_iff_forall_isChain_Ici`:
  equivalences on preorders with every principal lower (resp. upper) interval being a chain.
- `Order.isForestPoset_iff_covBy_unique`, `Order.isDualForestPoset_iff_covBy_unique`: equivalences
  on finite partial orders with every element covering (resp. being covered by) at most one element.
- `Order.IsForestPoset.minRoot`, `Order.IsForestPoset.orderIsoSigmaIsMin`: minimal-root map and
  canonical rooted-cone decomposition $P \simeq_o \bigsqcup_{r \in \min(P)} P_{\ge r}$.
- `Order.IsDualForestPoset.maxRoot`, `Order.IsDualForestPoset.orderIsoSigmaIsMax`: maximal-root map
  and canonical rooted-cone decomposition $P \simeq_o \bigsqcup_{u \in \max(P)} P_{\le u}$.

## References

* Tommaso Flaminio, Lluis Godo, Paula Menchón, Ricardo O. Rodriguez, *Algebras and relational
  frames for G\"{o}del modal logic and some of its extensions*, arXiv:2110.02528 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section LE

variable {P Q : Type*} [LE P] [LE Q]

/-- A type `P` equipped with `≤` is a forest poset if any two elements `x, x' : P` bounded above
by a common element `y : P` (`x ≤ y` and `x' ≤ y`) are comparable (`x ≤ x'` or `x' ≤ x`). -/
def IsForestPoset (P : Type*) [LE P] : Prop :=
  ∀ ⦃x x' y : P⦄, x ≤ y → x' ≤ y → x ≤ x' ∨ x' ≤ x

/-- Definitional equality expanding `Order.IsForestPoset`. -/
theorem isForestPoset_def (P : Type*) [LE P] :
    IsForestPoset P = ∀ ⦃x x' y : P⦄, x ≤ y → x' ≤ y → x ≤ x' ∨ x' ≤ x :=
  rfl

/-- Characterization of `Order.IsForestPoset`: any two elements sharing an upper bound are
comparable. -/
@[simp low, grind =]
theorem isForestPoset_iff :
    IsForestPoset P ↔ ∀ ⦃x x' y : P⦄, x ≤ y → x' ≤ y → x ≤ x' ∨ x' ≤ x :=
  Iff.rfl

/-- A type `P` equipped with `≤` is a dual forest poset if any two elements `y, y' : P` bounded
below by a common element `x : P` (`x ≤ y` and `x ≤ y'`) are comparable (`y ≤ y'` or `y' ≤ y`). -/
def IsDualForestPoset (P : Type*) [LE P] : Prop :=
  ∀ ⦃x y y' : P⦄, x ≤ y → x ≤ y' → y ≤ y' ∨ y' ≤ y

/-- Definitional equality expanding `Order.IsDualForestPoset`. -/
theorem isDualForestPoset_def (P : Type*) [LE P] :
    IsDualForestPoset P = ∀ ⦃x y y' : P⦄, x ≤ y → x ≤ y' → y ≤ y' ∨ y' ≤ y :=
  rfl

/-- Characterization of `Order.IsDualForestPoset`: any two elements sharing a lower bound are
comparable. -/
@[simp low, grind =]
theorem isDualForestPoset_iff :
    IsDualForestPoset P ↔ ∀ ⦃x y y' : P⦄, x ≤ y → x ≤ y' → y ≤ y' ∨ y' ≤ y :=
  Iff.rfl

/-- The opposite relation `Pᵒᵈ` is a forest poset if and only if `P` is a dual forest poset. -/
@[simp]
theorem isForestPoset_orderDual_iff :
    IsForestPoset Pᵒᵈ ↔ IsDualForestPoset P :=
  ⟨fun h _ _ _ hxy hxy' ↦ (h hxy hxy').symm, fun h _ _ _ hxy hx'y ↦ (h hxy hx'y).symm⟩

/-- The opposite relation `Pᵒᵈ` is a dual forest poset if and only if `P` is a forest poset. -/
@[simp]
theorem isDualForestPoset_orderDual_iff :
    IsDualForestPoset Pᵒᵈ ↔ IsForestPoset P :=
  ⟨fun h _ _ _ hxy hx'y ↦ (h hxy hx'y).symm, fun h _ _ _ hxy hxy' ↦ (h hxy hxy').symm⟩

/-- If `P` is a forest poset, then `Pᵒᵈ` is a dual forest poset. -/
theorem IsForestPoset.orderDual (hP : IsForestPoset P) : IsDualForestPoset Pᵒᵈ :=
  isDualForestPoset_orderDual_iff.mpr hP

/-- If `P` is a dual forest poset, then `Pᵒᵈ` is a forest poset. -/
theorem IsDualForestPoset.orderDual (hP : IsDualForestPoset P) : IsForestPoset Pᵒᵈ :=
  isForestPoset_orderDual_iff.mpr hP

/-- Every subsingleton type equipped with `≤` is a forest poset. -/
theorem IsForestPoset.of_subsingleton (P : Type*) [LE P] [Subsingleton P] :
    IsForestPoset P :=
  fun _ x' y hxy _ ↦ Or.inl (Subsingleton.elim y x' ▸ hxy)

/-- Every subsingleton type equipped with `≤` is a dual forest poset. -/
theorem IsDualForestPoset.of_subsingleton (P : Type*) [LE P] [Subsingleton P] :
    IsDualForestPoset P :=
  fun x _ y' hxy _ ↦ Or.inr (Subsingleton.elim x y' ▸ hxy)

/-- `IsForestPoset` pulls back along any order embedding `P ↪o Q`. -/
theorem _root_.OrderEmbedding.isForestPoset (f : P ↪o Q) (hQ : IsForestPoset Q) :
    IsForestPoset P :=
  fun _ _ _ hxy hx'y ↦
    (hQ (f.map_rel_iff.mpr hxy) (f.map_rel_iff.mpr hx'y)).imp f.map_rel_iff.mp f.map_rel_iff.mp

/-- `IsDualForestPoset` pulls back along any order embedding `P ↪o Q`. -/
theorem _root_.OrderEmbedding.isDualForestPoset (f : P ↪o Q) (hQ : IsDualForestPoset Q) :
    IsDualForestPoset P :=
  fun _ _ _ hxy hxy' ↦
    (hQ (f.map_rel_iff.mpr hxy) (f.map_rel_iff.mpr hxy')).imp f.map_rel_iff.mp f.map_rel_iff.mp

/-- Forest posets are invariant under order isomorphism. -/
theorem _root_.OrderIso.isForestPoset_iff (e : P ≃o Q) :
    IsForestPoset P ↔ IsForestPoset Q :=
  ⟨e.symm.toOrderEmbedding.isForestPoset, e.toOrderEmbedding.isForestPoset⟩

/-- Dual forest posets are invariant under order isomorphism. -/
theorem _root_.OrderIso.isDualForestPoset_iff (e : P ≃o Q) :
    IsDualForestPoset P ↔ IsDualForestPoset Q :=
  ⟨e.symm.toOrderEmbedding.isDualForestPoset, e.toOrderEmbedding.isDualForestPoset⟩

/-- Any subtype `{x : P // p x}` of a forest poset `P` is a forest poset. -/
theorem IsForestPoset.subtype (hP : IsForestPoset P) (p : P → Prop) :
    IsForestPoset {x : P // p x} :=
  fun _ _ _ hxy hx'y ↦ hP hxy hx'y

/-- Any subtype `{x : P // p x}` of a dual forest poset `P` is a dual forest poset. -/
theorem IsDualForestPoset.subtype (hP : IsDualForestPoset P) (p : P → Prop) :
    IsDualForestPoset {x : P // p x} :=
  fun _ _ _ hxy hxy' ↦ hP hxy hxy'

/-- The disjoint sum `P ⊕ Q` of two forest posets is a forest poset. -/
theorem IsForestPoset.sum (hP : IsForestPoset P) (hQ : IsForestPoset Q) :
    IsForestPoset (P ⊕ Q) := by
  rintro (x₁ | x₂) (x₁' | x₂') (y₁ | y₂) hxy hx'y
  · exact (hP (Sum.inl_le_inl_iff.mp hxy) (Sum.inl_le_inl_iff.mp hx'y)).imp
      Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inr_le_inl hx'y).elim
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact (Sum.not_inl_le_inr hx'y).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact (hQ (Sum.inr_le_inr_iff.mp hxy) (Sum.inr_le_inr_iff.mp hx'y)).imp
      Sum.inr_le_inr_iff.mpr Sum.inr_le_inr_iff.mpr

/-- The disjoint sum `P ⊕ Q` of two dual forest posets is a dual forest poset. -/
theorem IsDualForestPoset.sum (hP : IsDualForestPoset P) (hQ : IsDualForestPoset Q) :
    IsDualForestPoset (P ⊕ Q) := by
  rintro (x₁ | x₂) (y₁ | y₂) (y₁' | y₂') hxy hxy'
  · exact (hP (Sum.inl_le_inl_iff.mp hxy) (Sum.inl_le_inl_iff.mp hxy')).imp
      Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr
  · exact (Sum.not_inl_le_inr hxy').elim
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact (Sum.not_inr_le_inl hxy').elim
  · exact (hQ (Sum.inr_le_inr_iff.mp hxy) (Sum.inr_le_inr_iff.mp hxy')).imp
      Sum.inr_le_inr_iff.mpr Sum.inr_le_inr_iff.mpr

/-- The disjoint sum `P ⊕ Q` is a forest poset if and only if both `P` and `Q` are forest
posets. -/
@[simp, grind =]
theorem isForestPoset_sum_iff :
    IsForestPoset (P ⊕ Q) ↔ IsForestPoset P ∧ IsForestPoset Q :=
  ⟨fun h ↦
    ⟨fun _ _ _ hxy hx'y ↦ by
      simpa only [Sum.inl_le_inl_iff] using
        h (Sum.inl_le_inl_iff.mpr hxy) (Sum.inl_le_inl_iff.mpr hx'y),
     fun _ _ _ hxy hx'y ↦ by
      simpa only [Sum.inr_le_inr_iff] using
        h (Sum.inr_le_inr_iff.mpr hxy) (Sum.inr_le_inr_iff.mpr hx'y)⟩,
   fun ⟨hP, hQ⟩ ↦ hP.sum hQ⟩

/-- The disjoint sum `P ⊕ Q` is a dual forest poset if and only if both `P` and `Q` are dual
forest posets. -/
@[simp, grind =]
theorem isDualForestPoset_sum_iff :
    IsDualForestPoset (P ⊕ Q) ↔ IsDualForestPoset P ∧ IsDualForestPoset Q :=
  ⟨fun h ↦
    ⟨fun _ _ _ hxy hxy' ↦ by
      simpa only [Sum.inl_le_inl_iff] using
        h (Sum.inl_le_inl_iff.mpr hxy) (Sum.inl_le_inl_iff.mpr hxy'),
     fun _ _ _ hxy hxy' ↦ by
      simpa only [Sum.inr_le_inr_iff] using
        h (Sum.inr_le_inr_iff.mpr hxy) (Sum.inr_le_inr_iff.mpr hxy')⟩,
   fun ⟨hP, hQ⟩ ↦ hP.sum hQ⟩

end LE

section Sigma

variable {ι : Type*} {P : ι → Type*} [∀ i, LE (P i)]

/-- Any indexed disjoint union `Σ i, P i` of forest posets is a forest poset. -/
theorem IsForestPoset.sigma (hP : ∀ i, IsForestPoset (P i)) :
    IsForestPoset (Σ i, P i) := by
  rintro ⟨i, x⟩ ⟨j, x'⟩ ⟨k, y⟩ ⟨_, _, _, hxy⟩ h2
  rcases h2 with ⟨_, _, _, hx'y⟩
  exact (hP i hxy hx'y).imp Sigma.mk_le_mk_iff.mpr Sigma.mk_le_mk_iff.mpr

/-- Any indexed disjoint union `Σ i, P i` of dual forest posets is a dual forest poset. -/
theorem IsDualForestPoset.sigma (hP : ∀ i, IsDualForestPoset (P i)) :
    IsDualForestPoset (Σ i, P i) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, y'⟩ ⟨_, _, _, hxy⟩ h2
  rcases h2 with ⟨_, _, _, hxy'⟩
  exact (hP i hxy hxy').imp Sigma.mk_le_mk_iff.mpr Sigma.mk_le_mk_iff.mpr

/-- An indexed disjoint union `Σ i, P i` is a forest poset if and only if each fiber `P i` is a
forest poset. -/
@[simp]
theorem isForestPoset_sigma_iff :
    IsForestPoset (Σ i, P i) ↔ ∀ i, IsForestPoset (P i) :=
  ⟨fun h i _ _ _ hxy hx'y ↦ by
    simpa only [Sigma.mk_le_mk_iff] using
      h (Sigma.mk_le_mk_iff (α := P).mpr hxy) (Sigma.mk_le_mk_iff (α := P).mpr hx'y),
   IsForestPoset.sigma⟩

/-- An indexed disjoint union `Σ i, P i` is a dual forest poset if and only if each fiber `P i` is
a dual forest poset. -/
@[simp]
theorem isDualForestPoset_sigma_iff :
    IsDualForestPoset (Σ i, P i) ↔ ∀ i, IsDualForestPoset (P i) :=
  ⟨fun h i _ _ _ hxy hxy' ↦ by
    simpa only [Sigma.mk_le_mk_iff] using
      h (Sigma.mk_le_mk_iff (α := P).mpr hxy) (Sigma.mk_le_mk_iff (α := P).mpr hxy'),
   IsDualForestPoset.sigma⟩

end Sigma

section LinearAndLexSum

/-- Every linearly ordered type is a forest poset. -/
theorem IsForestPoset.of_linearOrder (P : Type*) [LinearOrder P] :
    IsForestPoset P :=
  fun x x' _ _ _ ↦ le_total x x'

/-- Every linearly ordered type is a dual forest poset. -/
theorem IsDualForestPoset.of_linearOrder (P : Type*) [LinearOrder P] :
    IsDualForestPoset P :=
  fun _ y y' _ _ ↦ le_total y y'

/-- If `P` is a linear order and `Q` is a forest poset, then the ordinal sum `P ⊕ₗ Q` is a forest
poset. -/
theorem IsForestPoset.lexSum_of_linearOrder (P : Type*) [LinearOrder P] {Q : Type*} [LE Q]
    (hQ : IsForestPoset Q) :
    IsForestPoset (P ⊕ₗ Q) := by
  intro x x' y hxy hx'y
  obtain ⟨p₁ | q₁, rfl⟩ := toLex.surjective x
  · obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective x'
    · exact (le_total p₁ p₂).imp Sum.Lex.inl Sum.Lex.inl
    · exact Or.inl (Sum.Lex.sep p₁ q₂)
  · obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective x'
    · exact Or.inr (Sum.Lex.sep p₂ q₁)
    · obtain ⟨py | qy, rfl⟩ := toLex.surjective y
      · exact (Sum.lex_inr_inl hxy).elim
      · exact (hQ (Sum.Lex.inr_le_inr_iff.mp hxy) (Sum.Lex.inr_le_inr_iff.mp hx'y)).imp
          Sum.Lex.inr Sum.Lex.inr

/-- If `P` is a dual forest poset and `Q` is a linear order, then the ordinal sum `P ⊕ₗ Q` is a
dual forest poset. -/
theorem IsDualForestPoset.lexSum_of_linearOrder {P : Type*} [LE P] (hP : IsDualForestPoset P)
    (Q : Type*) [LinearOrder Q] :
    IsDualForestPoset (P ⊕ₗ Q) := by
  intro x y y' hxy hxy'
  obtain ⟨p₁ | q₁, rfl⟩ := toLex.surjective y
  · obtain ⟨px | qx, rfl⟩ := toLex.surjective x
    · obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective y'
      · exact (hP (Sum.Lex.inl_le_inl_iff.mp hxy) (Sum.Lex.inl_le_inl_iff.mp hxy')).imp
          Sum.Lex.inl Sum.Lex.inl
      · exact Or.inl (Sum.Lex.sep p₁ q₂)
    · exact (Sum.lex_inr_inl hxy).elim
  · obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective y'
    · exact Or.inr (Sum.Lex.sep p₂ q₁)
    · exact (le_total q₁ q₂).imp Sum.Lex.inr Sum.Lex.inr

end LinearAndLexSum

section Preorder

variable {P : Type*} [Preorder P]

/-- In a forest preorder `P`, every principal lower set `Set.Iic y` is a chain. -/
theorem IsForestPoset.isChain_Iic (hP : IsForestPoset P) (y : P) :
    IsChain (· ≤ ·) (Set.Iic y) :=
  fun _ hx _ hx' _ ↦ hP hx hx'

/-- A preorder `P` is a forest poset if and only if every principal lower set `Set.Iic y` is a
chain. -/
theorem isForestPoset_iff_forall_isChain_Iic :
    IsForestPoset P ↔ ∀ y : P, IsChain (· ≤ ·) (Set.Iic y) := by
  refine ⟨fun hP y ↦ hP.isChain_Iic y, fun h x x' y hxy hx'y ↦ ?_⟩
  by_cases hxx' : x = x'
  · exact Or.inl hxx'.le
  · exact h y hxy hx'y hxx'

/-- In a dual forest preorder `P`, every principal upper set `Set.Ici x` is a chain. -/
theorem IsDualForestPoset.isChain_Ici (hP : IsDualForestPoset P) (x : P) :
    IsChain (· ≤ ·) (Set.Ici x) :=
  fun _ hy _ hy' _ ↦ hP hy hy'

/-- A preorder `P` is a dual forest poset if and only if every principal upper set `Set.Ici x` is
a chain. -/
theorem isDualForestPoset_iff_forall_isChain_Ici :
    IsDualForestPoset P ↔ ∀ x : P, IsChain (· ≤ ·) (Set.Ici x) := by
  refine ⟨fun hP x ↦ hP.isChain_Ici x, fun h x y y' hxy hxy' ↦ ?_⟩
  by_cases hyy' : y = y'
  · exact Or.inl hyy'.le
  · exact h x hxy hxy' hyy'

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- In a forest partial order `P`, every element covers at most one element: `b ⋖ a` and `c ⋖ a`
imply `b = c`. -/
theorem IsForestPoset.covBy_unique (hP : IsForestPoset P) {a b c : P}
    (hba : b ⋖ a) (hca : c ⋖ a) :
    b = c := by
  rcases hP hba.le hca.le with hbc | hcb
  · exact hbc.eq_of_not_lt fun hlt ↦ hba.2 hlt hca.lt
  · exact (hcb.eq_of_not_lt fun hlt ↦ hca.2 hlt hba.lt).symm

/-- In a dual forest partial order `P`, every element is covered by at most one element: `a ⋖ b`
and `a ⋖ c` imply `b = c`. -/
theorem IsDualForestPoset.covBy_unique (hP : IsDualForestPoset P) {a b c : P}
    (hab : a ⋖ b) (hac : a ⋖ c) :
    b = c :=
  OrderDual.toDual.injective <|
    hP.orderDual.covBy_unique (toDual_covBy_toDual_iff.mpr hab) (toDual_covBy_toDual_iff.mpr hac)

end PartialOrder

private lemma sigma_subtype_le_iff {α R : Type*} [LE α] (pred : R → α → Prop)
    (r₁ r₂ : R) (x₁ x₂ : α) (hx₁ : pred r₁ x₁) (hx₂ : pred r₂ x₂)
    (heq : x₁ ≤ x₂ → r₁ = r₂) :
    (⟨r₁, ⟨x₁, hx₁⟩⟩ : Σ r : R, {x : α // pred r x}) ≤ ⟨r₂, ⟨x₂, hx₂⟩⟩ ↔ x₁ ≤ x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, _, _, hle⟩
    exact hle
  · obtain rfl := heq h
    exact Sigma.mk_le_mk_iff.mpr h

section FinitePartialOrder

variable {P : Type*} [PartialOrder P] [Finite P]

/-- If every element in a finite partial order `P` covers at most one element, then `P` is a
forest poset. -/
theorem isForestPoset_of_covBy_unique (hcov : ∀ ⦃a b c : P⦄, b ⋖ a → c ⋖ a → b = c) :
    IsForestPoset P := by
  intro x x' y
  induction y using WellFoundedLT.induction generalizing x x' with
  | ind y ih =>
    intro hxy hx'y
    rcases eq_or_lt_of_le hxy with rfl | hxylt
    · exact Or.inr hx'y
    · rcases eq_or_lt_of_le hx'y with rfl | hx'ylt
      · exact Or.inl hxy
      · obtain ⟨b, hxb, hby⟩ := exists_le_covBy_of_lt hxylt
        obtain ⟨c, hx'c, hcy⟩ := exists_le_covBy_of_lt hx'ylt
        obtain rfl : b = c := hcov hby hcy
        exact ih b hby.lt hxb hx'c

/-- A finite partial order `P` is a forest poset if and only if each element covers at most one
element. -/
theorem isForestPoset_iff_covBy_unique :
    IsForestPoset P ↔ ∀ ⦃a b c : P⦄, b ⋖ a → c ⋖ a → b = c :=
  ⟨fun hP _ _ _ ↦ hP.covBy_unique, isForestPoset_of_covBy_unique⟩

/-- If every element in a finite partial order `P` is covered by at most one element, then `P` is
a dual forest poset. -/
theorem isDualForestPoset_of_covBy_unique (hcov : ∀ ⦃a b c : P⦄, a ⋖ b → a ⋖ c → b = c) :
    IsDualForestPoset P := by
  rw [← isForestPoset_orderDual_iff]
  exact isForestPoset_of_covBy_unique fun _ _ _ hba hca ↦
    congrArg OrderDual.toDual <|
      hcov (toDual_covBy_toDual_iff.mp hba) (toDual_covBy_toDual_iff.mp hca)

/-- A finite partial order `P` is a dual forest poset if and only if each element is covered by at
most one element. -/
theorem isDualForestPoset_iff_covBy_unique :
    IsDualForestPoset P ↔ ∀ ⦃a b c : P⦄, a ⋖ b → a ⋖ c → b = c :=
  ⟨fun hP _ _ _ ↦ hP.covBy_unique, isDualForestPoset_of_covBy_unique⟩

/-- In a finite forest poset `P`, every element `x : P` lies above a unique minimal element
`r : P`. -/
theorem IsForestPoset.existsUnique_isMin_le (hP : IsForestPoset P) (x : P) :
    ∃! r : P, IsMin r ∧ r ≤ x := by
  obtain ⟨r, hr_le, hr_min⟩ :=
    (Set.toFinite {q : P | q ≤ x}).exists_minimal ⟨x, le_rfl⟩
  have hr_isMin : IsMin r := fun z hz ↦ hr_min (hz.trans hr_le) hz
  refine ⟨r, ⟨hr_isMin, hr_le⟩, fun r' ⟨hr'_min, hr'_le⟩ ↦ ?_⟩
  rcases hP hr'_le hr_le with hle | hle
  · exact le_antisymm hle (hr_isMin hle)
  · exact le_antisymm (hr'_min hle) hle

/-- In a finite forest poset `P`, `IsForestPoset.minRoot` maps each `x : P` to the unique minimal
element `r` satisfying `r ≤ x`. -/
noncomputable def IsForestPoset.minRoot (hP : IsForestPoset P) (x : P) :
    {r : P // IsMin r} :=
  ⟨(hP.existsUnique_isMin_le x).choose, (hP.existsUnique_isMin_le x).choose_spec.1.1⟩

/-- Definitional equality expanding `Order.IsForestPoset.minRoot`. -/
theorem IsForestPoset.minRoot_def (hP : IsForestPoset P) (x : P) :
    hP.minRoot x =
      ⟨(hP.existsUnique_isMin_le x).choose, (hP.existsUnique_isMin_le x).choose_spec.1.1⟩ :=
  rfl

/-- For every `x : P` in a finite forest poset, the minimal root `hP.minRoot x` lies below `x`. -/
theorem IsForestPoset.minRoot_le (hP : IsForestPoset P) (x : P) :
    (hP.minRoot x : P) ≤ x :=
  (hP.existsUnique_isMin_le x).choose_spec.1.2

/-- If `r : P` is minimal and `r ≤ x` in a finite forest poset `P`, then the minimal root of `x`
equals `r`. -/
theorem IsForestPoset.minRoot_eq_of_isMin_of_le (hP : IsForestPoset P) {x r : P}
    (hr : IsMin r) (hrx : r ≤ x) :
    (hP.minRoot x : P) = r :=
  ((hP.existsUnique_isMin_le x).choose_spec.2 r ⟨hr, hrx⟩).symm

/-- At any minimal element `r : P`, `IsForestPoset.minRoot` equals `⟨r, hr⟩`. -/
@[simp, grind =]
theorem IsForestPoset.minRoot_of_isMin (hP : IsForestPoset P) {r : P} (hr : IsMin r) :
    hP.minRoot r = ⟨r, hr⟩ :=
  Subtype.ext (hP.minRoot_eq_of_isMin_of_le hr le_rfl)

/-- `IsForestPoset.minRoot` is idempotent on any finite forest poset. -/
@[simp, grind =]
theorem IsForestPoset.minRoot_idem (hP : IsForestPoset P) (x : P) :
    hP.minRoot (hP.minRoot x) = hP.minRoot x :=
  hP.minRoot_of_isMin (hP.minRoot x).property

/-- Comparable elements `x ≤ y` in a finite forest poset have the same minimal root. -/
theorem IsForestPoset.minRoot_eq_of_le (hP : IsForestPoset P) {x y : P} (hxy : x ≤ y) :
    hP.minRoot x = hP.minRoot y :=
  Subtype.ext (hP.minRoot_eq_of_isMin_of_le (hP.minRoot x).property
    ((hP.minRoot_le x).trans hxy)).symm

/-- Canonical order isomorphism decomposing a finite forest poset `P` into the disjoint union of
the principal upper cones of its minimal elements:
$P \simeq_o \Sigma_{r : \{r : P \mid \mathrm{IsMin}\, r\}} \{x : P \mid r \le x\}$. -/
noncomputable def IsForestPoset.orderIsoSigmaIsMin (hP : IsForestPoset P) :
    P ≃o Σ r : {r : P // IsMin r}, {x : P // (r : P) ≤ x} where
  toFun x := ⟨hP.minRoot x, ⟨x, hP.minRoot_le x⟩⟩
  invFun s := s.2
  left_inv _ := rfl
  right_inv := fun ⟨r, ⟨x, hrx⟩⟩ ↦ by
    have heq : hP.minRoot x = r := Subtype.ext (hP.minRoot_eq_of_isMin_of_le r.property hrx)
    cases heq
    rfl
  map_rel_iff' := by
    intro x y
    exact sigma_subtype_le_iff (fun (r : {r : P // IsMin r}) z ↦ (r : P) ≤ z)
      (hP.minRoot x) (hP.minRoot y) x y
      (hP.minRoot_le x) (hP.minRoot_le y) hP.minRoot_eq_of_le

/-- The first component of `hP.orderIsoSigmaIsMin x` is the minimal root `hP.minRoot x`. -/
@[simp, grind =]
theorem IsForestPoset.orderIsoSigmaIsMin_apply_fst (hP : IsForestPoset P) (x : P) :
    (hP.orderIsoSigmaIsMin x).1 = hP.minRoot x :=
  rfl

/-- The underlying element of the second component of `hP.orderIsoSigmaIsMin x` is `x`. -/
@[simp, grind =]
theorem IsForestPoset.orderIsoSigmaIsMin_apply_snd (hP : IsForestPoset P) (x : P) :
    ((hP.orderIsoSigmaIsMin x).2 : P) = x :=
  rfl

/-- Applying the inverse of `hP.orderIsoSigmaIsMin` extracts the underlying cone element. -/
@[simp, grind =]
theorem IsForestPoset.orderIsoSigmaIsMin_symm_apply (hP : IsForestPoset P)
    (s : Σ r : {r : P // IsMin r}, {x : P // (r : P) ≤ x}) :
    hP.orderIsoSigmaIsMin.symm s = s.2 :=
  rfl

/-- In a finite dual forest poset `P`, every element `x : P` lies below a unique maximal element
`u : P`. -/
theorem IsDualForestPoset.existsUnique_isMax_ge (hP : IsDualForestPoset P) (x : P) :
    ∃! u : P, IsMax u ∧ x ≤ u := by
  obtain ⟨u, hx_le, hu_max⟩ :=
    (Set.toFinite {q : P | x ≤ q}).exists_maximal ⟨x, le_rfl⟩
  have hu_isMax : IsMax u := fun z hz ↦ hu_max (hx_le.trans hz) hz
  refine ⟨u, ⟨hu_isMax, hx_le⟩, fun u' ⟨hu'_max, hx_le'⟩ ↦ ?_⟩
  rcases hP hx_le' hx_le with hle | hle
  · exact le_antisymm hle (hu'_max hle)
  · exact le_antisymm (hu_isMax hle) hle

/-- In a finite dual forest poset `P`, `IsDualForestPoset.maxRoot` maps each `x : P` to the unique
maximal element `u` satisfying `x ≤ u`. -/
noncomputable def IsDualForestPoset.maxRoot (hP : IsDualForestPoset P) (x : P) :
    {u : P // IsMax u} :=
  ⟨(hP.existsUnique_isMax_ge x).choose, (hP.existsUnique_isMax_ge x).choose_spec.1.1⟩

/-- Definitional equality expanding `Order.IsDualForestPoset.maxRoot`. -/
theorem IsDualForestPoset.maxRoot_def (hP : IsDualForestPoset P) (x : P) :
    hP.maxRoot x =
      ⟨(hP.existsUnique_isMax_ge x).choose, (hP.existsUnique_isMax_ge x).choose_spec.1.1⟩ :=
  rfl

/-- For every `x : P` in a finite dual forest poset, `x` lies below its maximal root
`hP.maxRoot x`. -/
theorem IsDualForestPoset.le_maxRoot (hP : IsDualForestPoset P) (x : P) :
    x ≤ (hP.maxRoot x : P) :=
  (hP.existsUnique_isMax_ge x).choose_spec.1.2

/-- If `u : P` is maximal and `x ≤ u` in a finite dual forest poset `P`, then the maximal root of
`x` equals `u`. -/
theorem IsDualForestPoset.maxRoot_eq_of_isMax_of_ge (hP : IsDualForestPoset P) {x u : P}
    (hu : IsMax u) (hxu : x ≤ u) :
    (hP.maxRoot x : P) = u :=
  ((hP.existsUnique_isMax_ge x).choose_spec.2 u ⟨hu, hxu⟩).symm

/-- At any maximal element `u : P`, `IsDualForestPoset.maxRoot` equals `⟨u, hu⟩`. -/
@[simp, grind =]
theorem IsDualForestPoset.maxRoot_of_isMax (hP : IsDualForestPoset P) {u : P} (hu : IsMax u) :
    hP.maxRoot u = ⟨u, hu⟩ :=
  Subtype.ext (hP.maxRoot_eq_of_isMax_of_ge hu le_rfl)

/-- `IsDualForestPoset.maxRoot` is idempotent on any finite dual forest poset. -/
@[simp, grind =]
theorem IsDualForestPoset.maxRoot_idem (hP : IsDualForestPoset P) (x : P) :
    hP.maxRoot (hP.maxRoot x) = hP.maxRoot x :=
  hP.maxRoot_of_isMax (hP.maxRoot x).property

/-- Comparable elements `x ≤ y` in a finite dual forest poset have the same maximal root. -/
theorem IsDualForestPoset.maxRoot_eq_of_le (hP : IsDualForestPoset P) {x y : P} (hxy : x ≤ y) :
    hP.maxRoot x = hP.maxRoot y :=
  Subtype.ext (hP.maxRoot_eq_of_isMax_of_ge (hP.maxRoot y).property (hxy.trans (hP.le_maxRoot y)))

/-- Canonical order isomorphism decomposing a finite dual forest poset `P` into the disjoint union
of the principal lower cones of its maximal elements:
$P \simeq_o \Sigma_{u : \{u : P \mid \mathrm{IsMax}\, u\}} \{x : P \mid x \le u\}$. -/
noncomputable def IsDualForestPoset.orderIsoSigmaIsMax (hP : IsDualForestPoset P) :
    P ≃o Σ u : {u : P // IsMax u}, {x : P // x ≤ (u : P)} where
  toFun x := ⟨hP.maxRoot x, ⟨x, hP.le_maxRoot x⟩⟩
  invFun s := s.2
  left_inv _ := rfl
  right_inv := fun ⟨u, ⟨x, hxu⟩⟩ ↦ by
    have heq : hP.maxRoot x = u := Subtype.ext (hP.maxRoot_eq_of_isMax_of_ge u.property hxu)
    cases heq
    rfl
  map_rel_iff' := by
    intro x y
    exact sigma_subtype_le_iff (fun (u : {u : P // IsMax u}) z ↦ z ≤ (u : P))
      (hP.maxRoot x) (hP.maxRoot y) x y
      (hP.le_maxRoot x) (hP.le_maxRoot y) hP.maxRoot_eq_of_le

/-- The first component of `hP.orderIsoSigmaIsMax x` is the maximal root `hP.maxRoot x`. -/
@[simp, grind =]
theorem IsDualForestPoset.orderIsoSigmaIsMax_apply_fst (hP : IsDualForestPoset P) (x : P) :
    (hP.orderIsoSigmaIsMax x).1 = hP.maxRoot x :=
  rfl

/-- The underlying element of the second component of `hP.orderIsoSigmaIsMax x` is `x`. -/
@[simp, grind =]
theorem IsDualForestPoset.orderIsoSigmaIsMax_apply_snd (hP : IsDualForestPoset P) (x : P) :
    ((hP.orderIsoSigmaIsMax x).2 : P) = x :=
  rfl

/-- Applying the inverse of `hP.orderIsoSigmaIsMax` extracts the underlying cone element. -/
@[simp, grind =]
theorem IsDualForestPoset.orderIsoSigmaIsMax_symm_apply (hP : IsDualForestPoset P)
    (s : Σ u : {u : P // IsMax u}, {x : P // x ≤ (u : P)}) :
    hP.orderIsoSigmaIsMax.symm s = s.2 :=
  rfl

end FinitePartialOrder

section SeparationWitnesses

/-- The branching poset `Bool ⊕ₗ (Bool ⊕ Bool)` is a forest poset. -/
theorem isForestPoset_bool_lexSum_sum :
    IsForestPoset (Bool ⊕ₗ (Bool ⊕ Bool)) :=
  ((IsForestPoset.of_linearOrder Bool).sum
    (IsForestPoset.of_linearOrder Bool)).lexSum_of_linearOrder Bool

/-- The branching poset `Bool ⊕ₗ (Bool ⊕ Bool)` is not a dual forest poset: the two incomparable
leaves `toLex (inr (inl false))` and `toLex (inr (inr false))` share the lower bound
`toLex (inl false)`. -/
theorem not_isDualForestPoset_bool_lexSum_sum :
    ¬ IsDualForestPoset (Bool ⊕ₗ (Bool ⊕ Bool)) := by
  intro h
  have h₁ : toLex (Sum.inl false : Bool ⊕ (Bool ⊕ Bool)) ≤ toLex (Sum.inr (Sum.inl false)) :=
    Sum.Lex.sep _ _
  have h₂ : toLex (Sum.inl false : Bool ⊕ (Bool ⊕ Bool)) ≤ toLex (Sum.inr (Sum.inr false)) :=
    Sum.Lex.sep _ _
  rcases h h₁ h₂ with hle | hle
  · exact Sum.not_inl_le_inr (Sum.Lex.inr_le_inr_iff.mp hle)
  · exact Sum.not_inr_le_inl (Sum.Lex.inr_le_inr_iff.mp hle)

/-- The downward-branching poset `(Bool ⊕ Bool) ⊕ₗ Bool` is a dual forest poset. -/
theorem isDualForestPoset_sum_lexSum_bool :
    IsDualForestPoset ((Bool ⊕ Bool) ⊕ₗ Bool) :=
  ((IsDualForestPoset.of_linearOrder Bool).sum
    (IsDualForestPoset.of_linearOrder Bool)).lexSum_of_linearOrder Bool

/-- The downward-branching poset `(Bool ⊕ Bool) ⊕ₗ Bool` is not a forest poset: the two
incomparable roots `toLex (inl (inl false))` and `toLex (inl (inr false))` share the upper bound
`toLex (inr false)`. -/
theorem not_isForestPoset_sum_lexSum_bool :
    ¬ IsForestPoset ((Bool ⊕ Bool) ⊕ₗ Bool) := by
  intro h
  have h₁ : toLex (Sum.inl (Sum.inl false) : (Bool ⊕ Bool) ⊕ Bool) ≤ toLex (Sum.inr false) :=
    Sum.Lex.sep _ _
  have h₂ : toLex (Sum.inl (Sum.inr false) : (Bool ⊕ Bool) ⊕ Bool) ≤ toLex (Sum.inr false) :=
    Sum.Lex.sep _ _
  rcases h h₁ h₂ with hle | hle
  · exact Sum.not_inl_le_inr (Sum.Lex.inl_le_inl_iff.mp hle)
  · exact Sum.not_inr_le_inl (Sum.Lex.inl_le_inl_iff.mp hle)

/-- The diamond poset `Bool × Bool` is not a forest poset: `(false, true)` and `(true, false)`
are incomparable elements sharing the upper bound `(true, true)`. -/
theorem not_isForestPoset_bool_prod_bool :
    ¬ IsForestPoset (Bool × Bool) := by
  intro h
  have h₁ : ((false, true) : Bool × Bool) ≤ (true, true) := by decide
  have h₂ : ((true, false) : Bool × Bool) ≤ (true, true) := by decide
  rcases h h₁ h₂ with hle | hle
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)

/-- The diamond poset `Bool × Bool` is not a dual forest poset: `(false, true)` and `(true, false)`
are incomparable elements sharing the lower bound `(false, false)`. -/
theorem not_isDualForestPoset_bool_prod_bool :
    ¬ IsDualForestPoset (Bool × Bool) := by
  intro h
  have h₁ : ((false, false) : Bool × Bool) ≤ (false, true) := by decide
  have h₂ : ((false, false) : Bool × Bool) ≤ (true, false) := by decide
  rcases h h₁ h₂ with hle | hle
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)

/-- Non-vacuity and non-duality witness: there exists a nontrivial finite partial order that is a
forest poset and not a dual forest poset. -/
theorem exists_isForestPoset_and_not_isDualForestPoset_nontrivial :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nontrivial P),
      IsForestPoset P ∧ ¬ IsDualForestPoset P :=
  ⟨Bool ⊕ₗ (Bool ⊕ Bool), inferInstance, Finite.of_equiv (Bool ⊕ (Bool ⊕ Bool)) toLex,
    ⟨toLex (Sum.inl false), toLex (Sum.inl true), fun h ↦
      Bool.false_ne_true (Sum.inl.inj (toLex.injective h))⟩,
    isForestPoset_bool_lexSum_sum, not_isDualForestPoset_bool_lexSum_sum⟩

/-- Non-vacuity and non-duality witness: there exists a nontrivial finite partial order that is a
dual forest poset and not a forest poset. -/
theorem exists_isDualForestPoset_and_not_isForestPoset_nontrivial :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nontrivial P),
      IsDualForestPoset P ∧ ¬ IsForestPoset P :=
  ⟨(Bool ⊕ Bool) ⊕ₗ Bool, inferInstance, Finite.of_equiv ((Bool ⊕ Bool) ⊕ Bool) toLex,
    ⟨toLex (Sum.inr false), toLex (Sum.inr true), fun h ↦
      Bool.false_ne_true (Sum.inr.inj (toLex.injective h))⟩,
    isDualForestPoset_sum_lexSum_bool, not_isForestPoset_sum_lexSum_bool⟩

/-- Non-tautology witness: there exists a nontrivial finite partial order (`Bool × Bool`) that is
neither a forest poset nor a dual forest poset. -/
theorem exists_not_isForestPoset_and_not_isDualForestPoset_nontrivial :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nontrivial P),
      ¬ IsForestPoset P ∧ ¬ IsDualForestPoset P :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance,
    not_isForestPoset_bool_prod_bool, not_isDualForestPoset_bool_prod_bool⟩

end SeparationWitnesses

end Order
