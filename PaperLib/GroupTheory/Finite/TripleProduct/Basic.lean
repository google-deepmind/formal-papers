module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Triple Product Property for Subsets and Subgroups of a Group

This module develops the foundational theory of right quotient sets and the triple product property
(TPP) for nonempty subsets and subgroups of an arbitrary group `G` (`open scoped Pointwise`),
proved under standard Lean axioms:

1. **Right quotient sets**: the right quotient set `PaperLib.Set.rightQuotient X Y = X * Y⁻¹` and
   self-quotient `PaperLib.Set.quotientSet X = X * X⁻¹`, together with membership
   characterizations, inversion symmetry, unit inclusions
   `X ∪ X⁻¹ ⊆ PaperLib.Set.quotientSet X` when `1 ∈ X`, and idempotence
   `PaperLib.Set.quotientSet (S : Set G) = S` on subgroup carriers.
2. **Subset and basic triple product properties**: `PaperLib.Set.IsTripleProduct S T U` and the
   normalized variant `PaperLib.Set.IsBasicTripleProduct S T U` (`S ∩ T ∩ U = {1}`), pairwise
   subsingleton intersections, and exact pairwise `{1}` intersections for basic triples.
3. **Hedtke–Murthy quotient-set criterion**: characterization of
   `PaperLib.Set.IsTripleProduct S T U` on nonempty subsets by
   `quotientSet S ∩ (quotientSet T * quotientSet U) = {1}` and
   `quotientSet T ∩ quotientSet U = {1}`.
4. **Symmetry, translation, transport, and subgroup restriction**: full `Equiv.Perm (Fin 3)`
   permutation invariance, two-sided translation invariance
   `(S, T, U) ↦ ({d} * S * {a}, {d} * T * {b}, {d} * U * {c})` with `Nat.card` preservation,
   right-translation normalization to basic TPP triples, transport along injective group
   homomorphisms and `MulEquiv`s, and restrictions to subgroups.
5. **Subgroup triple product property**: `PaperLib.Subgroup.IsTripleProduct S T U`
   (`s * t * u = 1 → s = 1 ∧ t = 1 ∧ u = 1`), carrier-intersection criterion
   `(S : Set G) ∩ (T * U) = {1} ∧ (T : Set G) ∩ U = {1}`, pairwise subgroup disjointness,
   permutation and homomorphism invariance, `subgroupOf` and `⊓` restrictions, and trivial /
   obstruction checks.

## Main definitions

- `PaperLib.Set.rightQuotient`, `PaperLib.Set.quotientSet`: right quotient and self-quotient sets
  of subsets of a group.
- `PaperLib.Set.IsTripleProduct`, `PaperLib.Set.IsBasicTripleProduct`: the triple product property
  and basic triple product property for subsets of a group.
- `PaperLib.Subgroup.IsTripleProduct`: the subgroup triple product property.

## Main results

- `PaperLib.Set.one_mem_quotientSet`, `PaperLib.Set.inv_quotientSet`,
  `PaperLib.Set.union_inv_subset_quotientSet_of_one_mem`, `PaperLib.Subgroup.coe_quotientSet`:
  basic properties of self-quotient sets.
- `PaperLib.Set.IsTripleProduct.subsingleton_inter_left_mid`,
  `PaperLib.Set.IsTripleProduct.subsingleton_inter_mid_right`,
  `PaperLib.Set.IsTripleProduct.subsingleton_inter_left_right`,
  `PaperLib.Set.IsTripleProduct.subsingleton_inter_all`,
  `PaperLib.Set.isBasicTripleProduct_iff_one_mem`: intersection and normalization properties.
- `PaperLib.Set.isTripleProduct_iff_quotientSet_inter`,
  `PaperLib.Subgroup.isTripleProduct_iff_coe_inter`: Hedtke–Murthy quotient-set criterion.
- `PaperLib.Set.IsTripleProduct.perm`, `PaperLib.Set.IsBasicTripleProduct.perm`,
  `PaperLib.Subgroup.IsTripleProduct.perm`: full `Equiv.Perm (Fin 3)` invariance.
- `PaperLib.Set.IsTripleProduct.translate`, `PaperLib.Set.natCard_mul_singleton`,
  `PaperLib.Set.natCard_singleton_mul_mul_singleton`, `PaperLib.Set.IsTripleProduct.toBasic`:
  two-sided translation invariance, cardinality preservation, and reduction to basic TPP triples.
- `PaperLib.Set.IsTripleProduct.image_of_injective`,
  `PaperLib.MulEquiv.isTripleProduct_image_iff`,
  `PaperLib.MulEquiv.isBasicTripleProduct_image_iff`,
  `PaperLib.Subgroup.IsTripleProduct.map_of_injective`,
  `PaperLib.MulEquiv.subgroupIsTripleProduct_map_iff`: transport under injective homomorphisms and
  group isomorphisms.
- `PaperLib.Set.IsTripleProduct.preimage_subtypeVal`,
  `PaperLib.Set.IsBasicTripleProduct.preimage_subtypeVal`,
  `PaperLib.Set.IsBasicTripleProduct.inter_subgroup`,
  `PaperLib.Subgroup.IsTripleProduct.subgroupOf`,
  `PaperLib.Subgroup.IsTripleProduct.inf_subgroup`: subgroup restrictions.
- `PaperLib.Subgroup.isTripleProduct_top_bot_bot`,
  `PaperLib.Subgroup.isTripleProduct_bot_top_bot`,
  `PaperLib.Subgroup.isTripleProduct_bot_bot_top`,
  `PaperLib.Subgroup.not_isTripleProduct_top_top_bot`: trivial and obstruction subgroup witnesses.

## References

- H. Cohn and C. Umans, *A group-theoretic approach to fast matrix multiplication*,
  44th Annual IEEE Symposium on Foundations of Computer Science (2003),
  `doi:10.1109/SFCS.2003.1238217`.
- P. M. Neumann, *A note on the triple product property for subsets of finite groups*,
  LMS J. Comput. Math. 14 (2011), `doi:10.1112/S1461157010000288`.
- I. Hedtke and S. Murthy, *Search and test algorithms for triple product property triples*,
  Groups Complex. Cryptol. 4 (2012), `doi:10.1515/gcc-2012-0006`.
* Sandeep R. Murthy, *A note on the triple product property for finite groups with abelian
  normal subgroups of prime index*, arXiv:2512.16730 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Right Quotient Sets -/

namespace Set

section QuotientSet

variable {G : Type*} [Group G]

/-- The *right quotient set* `X * Y⁻¹ = {x * y⁻¹ | x ∈ X, y ∈ Y}` of two subsets `X` and `Y` of
a group `G`. -/
@[expose]
def rightQuotient (X Y : Set G) : Set G :=
  X * Y⁻¹

/-- Explicit pointwise-product unfolding of `PaperLib.Set.rightQuotient`. -/
theorem rightQuotient_def (X Y : Set G) : rightQuotient X Y = X * Y⁻¹ :=
  rfl

/-- An element `g : G` belongs to `PaperLib.Set.rightQuotient X Y` if and only if `g = x * y⁻¹`
for some `x ∈ X` and `y ∈ Y`. -/
@[grind =]
theorem mem_rightQuotient_iff {X Y : Set G} {g : G} :
    g ∈ rightQuotient X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y⁻¹ = g := by
  rw [rightQuotient_def, _root_.Set.mem_mul]
  refine ⟨fun ⟨x, hx, b, hb, hxb⟩ ↦
    ⟨x, hx, b⁻¹, _root_.Set.mem_inv.mp hb, by simpa using hxb⟩, ?_⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hx, y⁻¹, _root_.Set.inv_mem_inv.mpr hy, rfl⟩

/-- The *quotient set* `X * X⁻¹ = {x * y⁻¹ | x ∈ X, y ∈ X}` of a subset `X` of a group `G`. -/
@[expose]
def quotientSet (X : Set G) : Set G :=
  rightQuotient X X

/-- Explicit pointwise-product unfolding of `PaperLib.Set.quotientSet`. -/
theorem quotientSet_def (X : Set G) : quotientSet X = X * X⁻¹ :=
  rfl

/-- An element `g : G` belongs to `PaperLib.Set.quotientSet X` if and only if `g = x * y⁻¹` for
some `x, y ∈ X`. -/
@[grind =]
theorem mem_quotientSet_iff {X : Set G} {g : G} :
    g ∈ quotientSet X ↔ ∃ x ∈ X, ∃ y ∈ X, x * y⁻¹ = g :=
  mem_rightQuotient_iff

/-- The quotient set of any nonempty subset of a group contains the identity element `1`. -/
theorem one_mem_quotientSet {X : Set G} (hX : X.Nonempty) : (1 : G) ∈ quotientSet X := by
  rcases hX with ⟨x, hx⟩
  exact mem_quotientSet_iff.mpr ⟨x, hx, x, hx, mul_inv_cancel x⟩

/-- Every quotient set is symmetric under pointwise inversion:
`(PaperLib.Set.quotientSet X)⁻¹ = PaperLib.Set.quotientSet X`. -/
@[simp, grind =]
theorem inv_quotientSet (X : Set G) : (quotientSet X)⁻¹ = quotientSet X := by
  rw [quotientSet_def, mul_inv_rev, inv_inv]

/-- Any subset containing `1` is contained in its own quotient set. -/
theorem subset_quotientSet_of_one_mem {X : Set G} (h1 : (1 : G) ∈ X) :
    X ⊆ quotientSet X := fun x hx ↦
  mem_quotientSet_iff.mpr ⟨x, hx, 1, h1, by simp⟩

/-- The pointwise inverse of any subset containing `1` is contained in its quotient set. -/
theorem inv_subset_quotientSet_of_one_mem {X : Set G} (h1 : (1 : G) ∈ X) :
    X⁻¹ ⊆ quotientSet X := by
  simpa [inv_quotientSet] using _root_.Set.inv_subset_inv.mpr (subset_quotientSet_of_one_mem h1)

/-- For any subset `X` containing `1`, both `X` and `X⁻¹` lie in `PaperLib.Set.quotientSet X`. -/
theorem union_inv_subset_quotientSet_of_one_mem {X : Set G} (h1 : (1 : G) ∈ X) :
    X ∪ X⁻¹ ⊆ quotientSet X :=
  _root_.Set.union_subset (subset_quotientSet_of_one_mem h1) (inv_subset_quotientSet_of_one_mem h1)

end QuotientSet

end Set

namespace Subgroup

section QuotientSet

variable {G : Type*} [Group G]

/-- The quotient set of a subgroup carrier equals the subgroup carrier itself. -/
@[simp]
theorem coe_quotientSet (S : Subgroup G) :
    Set.quotientSet (S : Set G) = (S : Set G) := by
  refine _root_.Set.Subset.antisymm (fun g hg ↦ ?_)
    (Set.subset_quotientSet_of_one_mem S.one_mem)
  rcases Set.mem_quotientSet_iff.mp hg with ⟨x, hx, y, hy, rfl⟩
  exact S.mul_mem hx (S.inv_mem hy)

end QuotientSet

end Subgroup

/-! ### 2. Subset and Basic Triple Product Properties -/

namespace Set

section TripleProduct

variable {G : Type*} [Group G]

/-- Three subsets `S, T, U` of a group `G` satisfy the *triple product property* (TPP) if each is
nonempty and `s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1` forces `s = s'`, `t = t'`, and `u = u'` for
all `s, s' ∈ S`, `t, t' ∈ T`, and `u, u' ∈ U`. -/
@[expose]
def IsTripleProduct (S T U : Set G) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧ U.Nonempty ∧
    ∀ ⦃s : G⦄, s ∈ S → ∀ ⦃s' : G⦄, s' ∈ S →
    ∀ ⦃t : G⦄, t ∈ T → ∀ ⦃t' : G⦄, t' ∈ T →
    ∀ ⦃u : G⦄, u ∈ U → ∀ ⦃u' : G⦄, u' ∈ U →
      s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 → s = s' ∧ t = t' ∧ u = u'

/-- Definitional unfolding of `PaperLib.Set.IsTripleProduct`. -/
theorem isTripleProduct_def (S T U : Set G) :
    IsTripleProduct S T U =
      (S.Nonempty ∧ T.Nonempty ∧ U.Nonempty ∧
        ∀ ⦃s : G⦄, s ∈ S → ∀ ⦃s' : G⦄, s' ∈ S →
        ∀ ⦃t : G⦄, t ∈ T → ∀ ⦃t' : G⦄, t' ∈ T →
        ∀ ⦃u : G⦄, u ∈ U → ∀ ⦃u' : G⦄, u' ∈ U →
          s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 → s = s' ∧ t = t' ∧ u = u') :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsTripleProduct`. -/
@[grind =]
theorem isTripleProduct_iff {S T U : Set G} :
    IsTripleProduct S T U ↔
      S.Nonempty ∧ T.Nonempty ∧ U.Nonempty ∧
        ∀ ⦃s : G⦄, s ∈ S → ∀ ⦃s' : G⦄, s' ∈ S →
        ∀ ⦃t : G⦄, t ∈ T → ∀ ⦃t' : G⦄, t' ∈ T →
        ∀ ⦃u : G⦄, u ∈ U → ∀ ⦃u' : G⦄, u' ∈ U →
          s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 → s = s' ∧ t = t' ∧ u = u' :=
  Iff.rfl

/-- The first subset of a TPP triple is nonempty. -/
theorem IsTripleProduct.nonempty_left {S T U : Set G} (h : IsTripleProduct S T U) :
    S.Nonempty :=
  h.1

/-- The middle subset of a TPP triple is nonempty. -/
theorem IsTripleProduct.nonempty_mid {S T U : Set G} (h : IsTripleProduct S T U) :
    T.Nonempty :=
  h.2.1

/-- The third subset of a TPP triple is nonempty. -/
theorem IsTripleProduct.nonempty_right {S T U : Set G} (h : IsTripleProduct S T U) :
    U.Nonempty :=
  h.2.2.1

/-- Elimination rule for the triple product equation `s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1`. -/
theorem IsTripleProduct.eq_of_mul_eq_one {S T U : Set G} (h : IsTripleProduct S T U)
    {s s' t t' u u' : G} (hs : s ∈ S) (hs' : s' ∈ S) (ht : t ∈ T) (ht' : t' ∈ T)
    (hu : u ∈ U) (hu' : u' ∈ U)
    (hmul : s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1) :
    s = s' ∧ t = t' ∧ u = u' :=
  h.2.2.2 hs hs' ht ht' hu hu' hmul

/-- For elements of a TPP triple `(S, T, U)`, the product `s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹)`
equals `1` if and only if `s = s'`, `t = t'`, and `u = u'`. -/
theorem IsTripleProduct.mul_eq_one_iff {S T U : Set G} (h : IsTripleProduct S T U)
    {s s' t t' u u' : G} (hs : s ∈ S) (hs' : s' ∈ S) (ht : t ∈ T) (ht' : t' ∈ T)
    (hu : u ∈ U) (hu' : u' ∈ U) :
    s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 ↔ s = s' ∧ t = t' ∧ u = u' := by
  refine ⟨h.eq_of_mul_eq_one hs hs' ht ht' hu hu', ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  simp

/-- In any TPP triple `(S, T, U)`, the pairwise intersection `S ∩ T` has at most one element. -/
theorem IsTripleProduct.subsingleton_inter_left_mid {S T U : Set G}
    (h : IsTripleProduct S T U) : (S ∩ T).Subsingleton := by
  intro x hx y hy
  rcases h.nonempty_right with ⟨u, hu⟩
  have hmul : y * x⁻¹ * (x * y⁻¹) * (u * u⁻¹) = 1 := by simp
  exact (h.eq_of_mul_eq_one hx.1 hy.1 hy.2 hx.2 hu hu hmul).1

/-- In any TPP triple `(S, T, U)`, the pairwise intersection `T ∩ U` has at most one element. -/
theorem IsTripleProduct.subsingleton_inter_mid_right {S T U : Set G}
    (h : IsTripleProduct S T U) : (T ∩ U).Subsingleton := by
  intro x hx y hy
  rcases h.nonempty_left with ⟨s, hs⟩
  have hmul : s * s⁻¹ * (y * x⁻¹) * (x * y⁻¹) = 1 := by simp
  exact (h.eq_of_mul_eq_one hs hs hx.1 hy.1 hy.2 hx.2 hmul).2.1

/-- In any TPP triple `(S, T, U)`, the pairwise intersection `S ∩ U` has at most one element. -/
theorem IsTripleProduct.subsingleton_inter_left_right {S T U : Set G}
    (h : IsTripleProduct S T U) : (S ∩ U).Subsingleton := by
  intro x hx y hy
  rcases h.nonempty_mid with ⟨t, ht⟩
  have hmul : y * x⁻¹ * (t * t⁻¹) * (x * y⁻¹) = 1 := by simp
  exact (h.eq_of_mul_eq_one hx.1 hy.1 ht ht hy.2 hx.2 hmul).1

/-- In any TPP triple `(S, T, U)`, the triple intersection `S ∩ T ∩ U` has at most one element. -/
theorem IsTripleProduct.subsingleton_inter_all {S T U : Set G}
    (h : IsTripleProduct S T U) : (S ∩ T ∩ U).Subsingleton :=
  h.subsingleton_inter_left_mid.anti _root_.Set.inter_subset_left

/-- A TPP triple `(S, T, U)` of subsets of `G` is *basic* if `S ∩ T ∩ U = {1}`. -/
@[expose]
def IsBasicTripleProduct (S T U : Set G) : Prop :=
  IsTripleProduct S T U ∧ S ∩ T ∩ U = {1}

/-- Definitional unfolding of `PaperLib.Set.IsBasicTripleProduct`. -/
theorem isBasicTripleProduct_def (S T U : Set G) :
    IsBasicTripleProduct S T U = (IsTripleProduct S T U ∧ S ∩ T ∩ U = {1}) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsBasicTripleProduct`. -/
@[grind =]
theorem isBasicTripleProduct_iff {S T U : Set G} :
    IsBasicTripleProduct S T U ↔ IsTripleProduct S T U ∧ S ∩ T ∩ U = {1} :=
  Iff.rfl

/-- Every basic TPP triple is a TPP triple. -/
theorem IsBasicTripleProduct.isTripleProduct {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    IsTripleProduct S T U :=
  h.1

/-- For a basic TPP triple `(S, T, U)`, the common intersection `S ∩ T ∩ U` equals `{1}`. -/
theorem IsBasicTripleProduct.inter_eq_singleton_one {S T U : Set G}
    (h : IsBasicTripleProduct S T U) : S ∩ T ∩ U = {1} :=
  h.2

/-- The identity element belongs to the first subset of a basic TPP triple. -/
theorem IsBasicTripleProduct.one_mem_left {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    (1 : G) ∈ S := by
  have hmem : (1 : G) ∈ S ∩ T ∩ U := h.inter_eq_singleton_one ▸ _root_.Set.mem_singleton 1
  exact hmem.1.1

/-- The identity element belongs to the middle subset of a basic TPP triple. -/
theorem IsBasicTripleProduct.one_mem_mid {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    (1 : G) ∈ T := by
  have hmem : (1 : G) ∈ S ∩ T ∩ U := h.inter_eq_singleton_one ▸ _root_.Set.mem_singleton 1
  exact hmem.1.2

/-- The identity element belongs to the third subset of a basic TPP triple. -/
theorem IsBasicTripleProduct.one_mem_right {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    (1 : G) ∈ U := by
  have hmem : (1 : G) ∈ S ∩ T ∩ U := h.inter_eq_singleton_one ▸ _root_.Set.mem_singleton 1
  exact hmem.2

/-- In a basic TPP triple `(S, T, U)`, the intersection `S ∩ T` equals `{1}`. -/
theorem IsBasicTripleProduct.inter_left_mid_eq_singleton_one {S T U : Set G}
    (h : IsBasicTripleProduct S T U) : S ∩ T = {1} :=
  h.isTripleProduct.subsingleton_inter_left_mid.eq_singleton_of_mem
    ⟨h.one_mem_left, h.one_mem_mid⟩

/-- In a basic TPP triple `(S, T, U)`, the intersection `T ∩ U` equals `{1}`. -/
theorem IsBasicTripleProduct.inter_mid_right_eq_singleton_one {S T U : Set G}
    (h : IsBasicTripleProduct S T U) : T ∩ U = {1} :=
  h.isTripleProduct.subsingleton_inter_mid_right.eq_singleton_of_mem
    ⟨h.one_mem_mid, h.one_mem_right⟩

/-- In a basic TPP triple `(S, T, U)`, the intersection `S ∩ U` equals `{1}`. -/
theorem IsBasicTripleProduct.inter_left_right_eq_singleton_one {S T U : Set G}
    (h : IsBasicTripleProduct S T U) : S ∩ U = {1} :=
  h.isTripleProduct.subsingleton_inter_left_right.eq_singleton_of_mem
    ⟨h.one_mem_left, h.one_mem_right⟩

/-- A triple `(S, T, U)` is a basic TPP triple if and only if it is a TPP triple and
`1 ∈ S ∩ T ∩ U`. -/
theorem isBasicTripleProduct_iff_one_mem {S T U : Set G} :
    IsBasicTripleProduct S T U ↔ IsTripleProduct S T U ∧ (1 : G) ∈ S ∩ T ∩ U := by
  refine ⟨fun h ↦ ⟨h.isTripleProduct, ⟨⟨h.one_mem_left, h.one_mem_mid⟩, h.one_mem_right⟩⟩, ?_⟩
  rintro ⟨htpp, h1⟩
  exact ⟨htpp, htpp.subsingleton_inter_all.eq_singleton_of_mem h1⟩

end TripleProduct

/-! ### 3. Hedtke–Murthy Quotient-Set Criterion -/

section QuotientCriterion

variable {G : Type*} [Group G]

/-- **Hedtke–Murthy quotient-set criterion**: three nonempty subsets `S, T, U` of a group `G`
satisfy the triple product property if and only if
`PaperLib.Set.quotientSet S ∩ (PaperLib.Set.quotientSet T * PaperLib.Set.quotientSet U) = {1}`
and `PaperLib.Set.quotientSet T ∩ PaperLib.Set.quotientSet U = {1}`. -/
theorem isTripleProduct_iff_quotientSet_inter {S T U : Set G}
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty) :
    IsTripleProduct S T U ↔
      quotientSet S ∩ (quotientSet T * quotientSet U) = {1} ∧
      quotientSet T ∩ quotientSet U = {1} := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hSTU, hTU⟩ ↦ ?_⟩
  · refine _root_.Set.Subset.antisymm (fun g ⟨hgS, hgTU⟩ ↦ ?_) ?_
    · rcases mem_quotientSet_iff.mp hgS with ⟨s, hs, s', hs', rfl⟩
      rcases _root_.Set.mem_mul.mp hgTU with ⟨qT, hqT, qU, hqU, hq⟩
      rcases mem_quotientSet_iff.mp hqT with ⟨t', ht', t, ht, rfl⟩
      rcases mem_quotientSet_iff.mp hqU with ⟨u', hu', u, hu, rfl⟩
      have hmul : s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 := by
        rw [mul_assoc (s' * s⁻¹), hq]
        simp
      have hs_eq : s = s' := (h.eq_of_mul_eq_one hs hs' ht ht' hu hu' hmul).1
      simp [hs_eq]
    · refine _root_.Set.singleton_subset_iff.mpr ⟨one_mem_quotientSet hS, ?_⟩
      simpa using _root_.Set.mul_mem_mul (one_mem_quotientSet hT) (one_mem_quotientSet hU)
  · refine _root_.Set.Subset.antisymm (fun g ⟨hgT, hgU⟩ ↦ ?_) ?_
    · rcases hS with ⟨s, hs⟩
      rcases mem_quotientSet_iff.mp hgT with ⟨t', ht', t, ht, rfl⟩
      rcases mem_quotientSet_iff.mp hgU with ⟨u, hu, u', hu', hgu⟩
      have hmul : s * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 := by
        have hu_inv : u' * u⁻¹ = (t' * t⁻¹)⁻¹ := by
          rw [← hgu, mul_inv_rev, inv_inv]
        simp [hu_inv]
      have ht_eq : t = t' := (h.eq_of_mul_eq_one hs hs ht ht' hu hu' hmul).2.1
      simp [ht_eq]
    · exact _root_.Set.singleton_subset_iff.mpr ⟨one_mem_quotientSet hT, one_mem_quotientSet hU⟩
  · refine ⟨hS, hT, hU, fun s hs s' hs' t ht t' ht' u hu u' hu' hmul ↦ ?_⟩
    have h_eq1 : (t' * t⁻¹) * (u' * u⁻¹) = s * s'⁻¹ := by
      have h1 : (s' * s⁻¹) * ((t' * t⁻¹) * (u' * u⁻¹)) = 1 := by
        rwa [← mul_assoc]
      calc (t' * t⁻¹) * (u' * u⁻¹)
          = (s' * s⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right h1
        _ = s * s'⁻¹ := by rw [mul_inv_rev, inv_inv]
    have hs_mem : s * s'⁻¹ ∈ quotientSet S ∩ (quotientSet T * quotientSet U) := by
      refine ⟨mem_quotientSet_iff.mpr ⟨s, hs, s', hs', rfl⟩, ?_⟩
      rw [← h_eq1]
      exact _root_.Set.mul_mem_mul (mem_quotientSet_iff.mpr ⟨t', ht', t, ht, rfl⟩)
        (mem_quotientSet_iff.mpr ⟨u', hu', u, hu, rfl⟩)
    rw [hSTU, _root_.Set.mem_singleton_iff] at hs_mem
    have hs_eq : s = s' := mul_inv_eq_one.mp hs_mem
    have h_tu : (t' * t⁻¹) * (u' * u⁻¹) = 1 := h_eq1.trans hs_mem
    have h_eq2 : t' * t⁻¹ = u * u'⁻¹ := by
      calc t' * t⁻¹
          = (u' * u⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h_tu
        _ = u * u'⁻¹ := by rw [mul_inv_rev, inv_inv]
    have ht_mem : t' * t⁻¹ ∈ quotientSet T ∩ quotientSet U := by
      refine ⟨mem_quotientSet_iff.mpr ⟨t', ht', t, ht, rfl⟩, ?_⟩
      rw [h_eq2]
      exact mem_quotientSet_iff.mpr ⟨u, hu, u', hu', rfl⟩
    rw [hTU, _root_.Set.mem_singleton_iff] at ht_mem
    have ht_eq : t = t' := (mul_inv_eq_one.mp ht_mem).symm
    have hu_eq : u = u' := mul_inv_eq_one.mp (h_eq2.symm.trans ht_mem)
    exact ⟨hs_eq, ht_eq, hu_eq⟩

end QuotientCriterion

/-! ### 4. Permutation, Translation, Homomorphism, and Restriction Properties -/

section Invariance

variable {G : Type*} [Group G]

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Cyclic rotation `(S, T, U) ↦ (T, U, S)` preserves `PaperLib.Set.IsTripleProduct`. -/
theorem IsTripleProduct.rotate {S T U : Set G} (h : IsTripleProduct S T U) :
    IsTripleProduct T U S := by
  refine ⟨h.nonempty_mid, h.nonempty_right, h.nonempty_left,
    fun t ht t' ht' u hu u' hu' s hs s' hs' hmul ↦ ?_⟩
  have hrot : s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 := by
    have hinv : (t' * t⁻¹) * (u' * u⁻¹) = (s' * s⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rw [mul_assoc (s' * s⁻¹), hinv, mul_inv_cancel]
  rcases h.eq_of_mul_eq_one hs hs' ht ht' hu hu' hrot with ⟨hs_eq, ht_eq, hu_eq⟩
  exact ⟨ht_eq, hu_eq, hs_eq⟩

/-- Swapping the middle and third subsets `(S, T, U) ↦ (S, U, T)` preserves
`PaperLib.Set.IsTripleProduct`. -/
theorem IsTripleProduct.swap_mid_right {S T U : Set G} (h : IsTripleProduct S T U) :
    IsTripleProduct S U T := by
  refine ⟨h.nonempty_left, h.nonempty_right, h.nonempty_mid,
    fun s hs s' hs' u hu u' hu' t ht t' ht' hmul ↦ ?_⟩
  have hinv : t * t'⁻¹ * (u * u'⁻¹) * (s * s'⁻¹) = 1 := by
    have h1 := congr_arg Inv.inv hmul
    simpa [mul_inv_rev, mul_assoc] using h1
  rcases h.rotate.eq_of_mul_eq_one ht' ht hu' hu hs' hs hinv with ⟨ht_eq, hu_eq, hs_eq⟩
  exact ⟨hs_eq.symm, hu_eq.symm, ht_eq.symm⟩

/-- Swapping the first and middle subsets `(S, T, U) ↦ (T, S, U)` preserves
`PaperLib.Set.IsTripleProduct`. -/
theorem IsTripleProduct.swap_left_mid {S T U : Set G} (h : IsTripleProduct S T U) :
    IsTripleProduct T S U :=
  h.rotate.swap_mid_right

/-- Swapping the first and third subsets `(S, T, U) ↦ (U, T, S)` preserves
`PaperLib.Set.IsTripleProduct`. -/
theorem IsTripleProduct.swap_left_right {S T U : Set G} (h : IsTripleProduct S T U) :
    IsTripleProduct U T S :=
  h.swap_mid_right.rotate

/-- Full `Equiv.Perm (Fin 3)` permutation invariance of `PaperLib.Set.IsTripleProduct`. -/
theorem IsTripleProduct.perm {F : Fin 3 → Set G} (h : IsTripleProduct (F 0) (F 1) (F 2))
    (π : Equiv.Perm (Fin 3)) : IsTripleProduct (F (π 0)) (F (π 1)) (F (π 2)) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  rcases fin_three_cases (π 0) with h0 | h0 | h0 <;>
    rcases fin_three_cases (π 1) with h1 | h1 | h1 <;>
    rcases fin_three_cases (π 2) with h2 | h2 | h2 <;>
    (rw [h0, h1] at h01; rw [h0, h2] at h02; rw [h1, h2] at h12; rw [h0, h1, h2])
  · exact absurd rfl h01
  · exact absurd rfl h01
  · exact absurd rfl h01
  · exact absurd rfl h02
  · exact absurd rfl h12
  · exact h
  · exact absurd rfl h02
  · exact h.swap_mid_right
  · exact absurd rfl h12
  · exact absurd rfl h12
  · exact absurd rfl h02
  · exact h.swap_left_mid
  · exact absurd rfl h01
  · exact absurd rfl h01
  · exact absurd rfl h01
  · exact h.rotate
  · exact absurd rfl h02
  · exact absurd rfl h12
  · exact absurd rfl h12
  · exact h.rotate.rotate
  · exact absurd rfl h02
  · exact h.swap_left_right
  · exact absurd rfl h12
  · exact absurd rfl h02
  · exact absurd rfl h01
  · exact absurd rfl h01
  · exact absurd rfl h01

/-- Cyclic rotation `(S, T, U) ↦ (T, U, S)` preserves `PaperLib.Set.IsBasicTripleProduct`. -/
theorem IsBasicTripleProduct.rotate {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    IsBasicTripleProduct T U S :=
  isBasicTripleProduct_iff_one_mem.mpr
    ⟨h.isTripleProduct.rotate, ⟨⟨h.one_mem_mid, h.one_mem_right⟩, h.one_mem_left⟩⟩

/-- Swapping the middle and third subsets `(S, T, U) ↦ (S, U, T)` preserves
`PaperLib.Set.IsBasicTripleProduct`. -/
theorem IsBasicTripleProduct.swap_mid_right {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    IsBasicTripleProduct S U T :=
  isBasicTripleProduct_iff_one_mem.mpr
    ⟨h.isTripleProduct.swap_mid_right, ⟨⟨h.one_mem_left, h.one_mem_right⟩, h.one_mem_mid⟩⟩

/-- Swapping the first and middle subsets `(S, T, U) ↦ (T, S, U)` preserves
`PaperLib.Set.IsBasicTripleProduct`. -/
theorem IsBasicTripleProduct.swap_left_mid {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    IsBasicTripleProduct T S U :=
  h.rotate.swap_mid_right

/-- Swapping the first and third subsets `(S, T, U) ↦ (U, T, S)` preserves
`PaperLib.Set.IsBasicTripleProduct`. -/
theorem IsBasicTripleProduct.swap_left_right {S T U : Set G} (h : IsBasicTripleProduct S T U) :
    IsBasicTripleProduct U T S :=
  h.swap_mid_right.rotate

/-- Full `Equiv.Perm (Fin 3)` permutation invariance of `PaperLib.Set.IsBasicTripleProduct`. -/
theorem IsBasicTripleProduct.perm {F : Fin 3 → Set G} (h : IsBasicTripleProduct (F 0) (F 1) (F 2))
    (π : Equiv.Perm (Fin 3)) : IsBasicTripleProduct (F (π 0)) (F (π 1)) (F (π 2)) := by
  have hone : ∀ i : Fin 3, (1 : G) ∈ F i := by
    intro i
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact h.one_mem_left
    · exact h.one_mem_mid
    · exact h.one_mem_right
  exact isBasicTripleProduct_iff_one_mem.mpr
    ⟨h.isTripleProduct.perm π, ⟨⟨hone (π 0), hone (π 1)⟩, hone (π 2)⟩⟩

private lemma mem_singleton_mul_mul_singleton_iff {S : Set G} {d a x : G} :
    x ∈ {d} * S * {a} ↔ ∃ s ∈ S, d * s * a = x := by
  simp only [_root_.Set.singleton_mul, _root_.Set.mul_singleton, _root_.Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨d * s, ⟨s, hs, rfl⟩, rfl⟩

/-- Two-sided translation invariance: if `(S, T, U)` is a TPP triple in `G`, then
`({d} * S * {a}, {d} * T * {b}, {d} * U * {c})` is also a TPP triple for all `a, b, c, d : G`. -/
theorem IsTripleProduct.translate {S T U : Set G} (h : IsTripleProduct S T U) (a b c d : G) :
    IsTripleProduct ({d} * S * {a}) ({d} * T * {b}) ({d} * U * {c}) := by
  refine ⟨((_root_.Set.singleton_nonempty d).mul h.nonempty_left).mul
      (_root_.Set.singleton_nonempty a),
    ((_root_.Set.singleton_nonempty d).mul h.nonempty_mid).mul (_root_.Set.singleton_nonempty b),
    ((_root_.Set.singleton_nonempty d).mul h.nonempty_right).mul
      (_root_.Set.singleton_nonempty c), ?_⟩
  intro x hx x' hx' y hy y' hy' z hz z' hz' hmul
  rcases mem_singleton_mul_mul_singleton_iff.mp hx with ⟨s, hs, rfl⟩
  rcases mem_singleton_mul_mul_singleton_iff.mp hx' with ⟨s', hs', rfl⟩
  rcases mem_singleton_mul_mul_singleton_iff.mp hy with ⟨t, ht, rfl⟩
  rcases mem_singleton_mul_mul_singleton_iff.mp hy' with ⟨t', ht', rfl⟩
  rcases mem_singleton_mul_mul_singleton_iff.mp hz with ⟨u, hu, rfl⟩
  rcases mem_singleton_mul_mul_singleton_iff.mp hz' with ⟨u', hu', rfl⟩
  have hconj :
      (d * s' * a) * (d * s * a)⁻¹ * ((d * t' * b) * (d * t * b)⁻¹) *
          ((d * u' * c) * (d * u * c)⁻¹) =
        d * (s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹)) * d⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  rw [hconj] at hmul
  have hcore : s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 := by
    have hd : d * (s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹)) = d := mul_inv_eq_one.mp hmul
    exact mul_left_cancel (hd.trans (mul_one d).symm)
  rcases h.eq_of_mul_eq_one hs hs' ht ht' hu hu' hcore with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- Right translation by a singleton preserves `Nat.card`. -/
theorem natCard_mul_singleton (S : Set G) (a : G) :
    Nat.card (S * {a} : Set G) = Nat.card S := by
  have hinv : ∀ y : (S * {a} : Set G), y.val * a⁻¹ ∈ S := by
    intro y
    rcases _root_.Set.mem_mul.mp y.property with ⟨s, hs, b, hb, hsb⟩
    rw [_root_.Set.mem_singleton_iff.mp hb] at hsb
    simpa [← hsb] using hs
  exact (Nat.card_congr ⟨fun x ↦ ⟨x.val * a,
    _root_.Set.mul_mem_mul x.property (_root_.Set.mem_singleton a)⟩,
    fun y ↦ ⟨y.val * a⁻¹, hinv y⟩, fun x ↦ Subtype.ext (mul_inv_cancel_right x.val a),
    fun y ↦ Subtype.ext (inv_mul_cancel_right y.val a)⟩).symm

/-- Two-sided translation by singletons `{d} * S * {a}` preserves `Nat.card`. -/
theorem natCard_singleton_mul_mul_singleton (S : Set G) (d a : G) :
    Nat.card ({d} * S * {a} : Set G) = Nat.card S := by
  rw [natCard_mul_singleton]
  have hinv : ∀ y : ({d} * S : Set G), d⁻¹ * y.val ∈ S := by
    intro y
    rcases _root_.Set.mem_mul.mp y.property with ⟨c, hc, s, hs, hcs⟩
    rw [_root_.Set.mem_singleton_iff.mp hc] at hcs
    simpa [← hcs] using hs
  exact (Nat.card_congr ⟨fun x ↦ ⟨d * x.val,
    _root_.Set.mul_mem_mul (_root_.Set.mem_singleton d) x.property⟩,
    fun y ↦ ⟨d⁻¹ * y.val, hinv y⟩, fun x ↦ Subtype.ext (inv_mul_cancel_left d x.val),
    fun y ↦ Subtype.ext (mul_inv_cancel_left d y.val)⟩).symm

/-- Right-translating a TPP triple `(S, T, U)` by inverses of chosen elements `s ∈ S`, `t ∈ T`,
`u ∈ U` produces a basic TPP triple `(S * {s⁻¹}, T * {t⁻¹}, U * {u⁻¹})`. -/
theorem IsTripleProduct.toBasic {S T U : Set G} (h : IsTripleProduct S T U)
    {s t u : G} (hs : s ∈ S) (ht : t ∈ T) (hu : u ∈ U) :
    IsBasicTripleProduct (S * {s⁻¹}) (T * {t⁻¹}) (U * {u⁻¹}) := by
  have htpp : IsTripleProduct (S * {s⁻¹}) (T * {t⁻¹}) (U * {u⁻¹}) := by
    simpa using h.translate s⁻¹ t⁻¹ u⁻¹ 1
  refine isBasicTripleProduct_iff_one_mem.mpr ⟨htpp, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · simpa using _root_.Set.mul_mem_mul hs (_root_.Set.mem_singleton s⁻¹)
  · simpa using _root_.Set.mul_mem_mul ht (_root_.Set.mem_singleton t⁻¹)
  · simpa using _root_.Set.mul_mem_mul hu (_root_.Set.mem_singleton u⁻¹)

/-- Injective group homomorphisms preserve `PaperLib.Set.IsTripleProduct` under direct images. -/
theorem IsTripleProduct.image_of_injective {S T U : Set G} {G' : Type*} [Group G']
    {f : G →* G'} (hf : Function.Injective f) (h : IsTripleProduct S T U) :
    IsTripleProduct (f '' S) (f '' T) (f '' U) := by
  refine ⟨h.nonempty_left.image f, h.nonempty_mid.image f, h.nonempty_right.image f, ?_⟩
  rintro x ⟨s, hs, rfl⟩ x' ⟨s', hs', rfl⟩ y ⟨t, ht, rfl⟩ y' ⟨t', ht', rfl⟩
    z ⟨u, hu, rfl⟩ z' ⟨u', hu', rfl⟩ hmul
  have hcore : s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 := by
    apply hf
    simpa [map_mul, map_inv] using hmul
  rcases h.eq_of_mul_eq_one hs hs' ht ht' hu hu' hcore with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

end Invariance

end Set

namespace MulEquiv

section Invariance

variable {G : Type*} [Group G]

/-- Group isomorphisms preserve and reflect `PaperLib.Set.IsTripleProduct` under direct
images. -/
theorem isTripleProduct_image_iff {G' : Type*} [Group G']
    (e : G ≃* G') {S T U : Set G} :
    Set.IsTripleProduct (e '' S) (e '' T) (e '' U) ↔ Set.IsTripleProduct S T U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_of_injective (f := (e : G →* G')) e.injective⟩
  simpa [_root_.Set.image_image] using
    h.image_of_injective (f := (e.symm : G' →* G)) e.symm.injective

/-- Group isomorphisms preserve and reflect `PaperLib.Set.IsBasicTripleProduct` under direct
images. -/
theorem isBasicTripleProduct_image_iff {G' : Type*} [Group G']
    (e : G ≃* G') {S T U : Set G} :
    Set.IsBasicTripleProduct (e '' S) (e '' T) (e '' U) ↔ Set.IsBasicTripleProduct S T U := by
  rw [Set.isBasicTripleProduct_iff_one_mem, Set.isBasicTripleProduct_iff_one_mem,
    isTripleProduct_image_iff e]
  have mem_one_iff : ∀ X : Set G, (1 : G') ∈ e '' X ↔ (1 : G) ∈ X := by
    intro X
    refine ⟨?_, fun hX ↦ ⟨1, hX, map_one e⟩⟩
    rintro ⟨x, hx, hx1⟩
    have hx_eq : x = 1 := e.injective (hx1.trans (map_one e).symm)
    exact hx_eq ▸ hx
  simp only [_root_.Set.mem_inter_iff, mem_one_iff]

end Invariance

end MulEquiv

namespace Set

section Restriction

variable {G : Type*} [Group G]

/-- Pulling back a TPP triple `(S, T, U)` along the subgroup inclusion `(Subtype.val : H → G)`
yields a TPP triple in `H` whenever `S ∩ H`, `T ∩ H`, and `U ∩ H` are nonempty. -/
theorem IsTripleProduct.preimage_subtypeVal {S T U : Set G} {H : Subgroup G}
    (h : IsTripleProduct S T U) (hSH : (S ∩ H).Nonempty) (hTH : (T ∩ H).Nonempty)
    (hUH : (U ∩ H).Nonempty) :
    IsTripleProduct ((Subtype.val : H → G) ⁻¹' S) ((Subtype.val : H → G) ⁻¹' T)
      ((Subtype.val : H → G) ⁻¹' U) := by
  rcases hSH with ⟨s₀, hs₀S, hs₀H⟩
  rcases hTH with ⟨t₀, ht₀T, ht₀H⟩
  rcases hUH with ⟨u₀, hu₀U, hu₀H⟩
  refine ⟨⟨⟨s₀, hs₀H⟩, hs₀S⟩, ⟨⟨t₀, ht₀H⟩, ht₀T⟩, ⟨⟨u₀, hu₀H⟩, hu₀U⟩,
    fun s hs s' hs' t ht t' ht' u hu u' hu' hmul ↦ ?_⟩
  have hval : s'.val * s.val⁻¹ * (t'.val * t.val⁻¹) * (u'.val * u.val⁻¹) = 1 :=
    congr_arg Subtype.val hmul
  rcases h.eq_of_mul_eq_one hs hs' ht ht' hu hu' hval with ⟨hs_eq, ht_eq, hu_eq⟩
  exact ⟨Subtype.ext hs_eq, Subtype.ext ht_eq, Subtype.ext hu_eq⟩

/-- Pulling back a basic TPP triple `(S, T, U)` along `(Subtype.val : H → G)` yields a basic TPP
triple in any subgroup `H ≤ G`. -/
theorem IsBasicTripleProduct.preimage_subtypeVal {S T U : Set G}
    (h : IsBasicTripleProduct S T U) (H : Subgroup G) :
    IsBasicTripleProduct ((Subtype.val : H → G) ⁻¹' S) ((Subtype.val : H → G) ⁻¹' T)
      ((Subtype.val : H → G) ⁻¹' U) :=
  isBasicTripleProduct_iff_one_mem.mpr
    ⟨h.isTripleProduct.preimage_subtypeVal ⟨1, h.one_mem_left, H.one_mem⟩
        ⟨1, h.one_mem_mid, H.one_mem⟩ ⟨1, h.one_mem_right, H.one_mem⟩,
      ⟨⟨h.one_mem_left, h.one_mem_mid⟩, h.one_mem_right⟩⟩

/-- Intersecting each member of a basic TPP triple `(S, T, U)` with a subgroup `H ≤ G` yields a
basic TPP triple `(S ∩ H, T ∩ H, U ∩ H)` in `G`. -/
theorem IsBasicTripleProduct.inter_subgroup {S T U : Set G}
    (h : IsBasicTripleProduct S T U) (H : Subgroup G) :
    IsBasicTripleProduct (S ∩ H) (T ∩ H) (U ∩ H) := by
  refine isBasicTripleProduct_iff_one_mem.mpr
    ⟨⟨⟨1, h.one_mem_left, H.one_mem⟩, ⟨1, h.one_mem_mid, H.one_mem⟩,
      ⟨1, h.one_mem_right, H.one_mem⟩,
      fun s hs s' hs' t ht t' ht' u hu u' hu' hmul ↦
        h.isTripleProduct.eq_of_mul_eq_one hs.1 hs'.1 ht.1 ht'.1 hu.1 hu'.1 hmul⟩,
      ⟨⟨⟨h.one_mem_left, H.one_mem⟩, ⟨h.one_mem_mid, H.one_mem⟩⟩,
        ⟨h.one_mem_right, H.one_mem⟩⟩⟩

end Restriction

end Set

/-! ### 5. Subgroup Triple Product Property -/

namespace Subgroup

section SubgroupTPP

variable {G : Type*} [Group G]

/-- Three subgroups `S, T, U ≤ G` satisfy the *subgroup triple product property* if their
underlying subsets form a TPP triple in `G`. -/
@[expose]
def IsTripleProduct (S T U : Subgroup G) : Prop :=
  Set.IsTripleProduct (S : Set G) (T : Set G) (U : Set G)

/-- Definitional unfolding of `PaperLib.Subgroup.IsTripleProduct` in terms of
`PaperLib.Set.IsTripleProduct`. -/
theorem isTripleProduct_def (S T U : Subgroup G) :
    IsTripleProduct S T U = Set.IsTripleProduct (S : Set G) (T : Set G) (U : Set G) :=
  rfl

/-- Subgroups `S, T, U ≤ G` satisfy the triple product property if and only if `s * t * u = 1`
implies `s = 1`, `t = 1`, and `u = 1` for all `s ∈ S`, `t ∈ T`, and `u ∈ U`. -/
@[grind =]
theorem isTripleProduct_iff {S T U : Subgroup G} :
    IsTripleProduct S T U ↔
      ∀ ⦃s : G⦄, s ∈ S → ∀ ⦃t : G⦄, t ∈ T → ∀ ⦃u : G⦄, u ∈ U →
        s * t * u = 1 → s = 1 ∧ t = 1 ∧ u = 1 := by
  rw [isTripleProduct_def]
  refine ⟨fun h s hs t ht u hu hstu ↦ ?_, fun h ↦ ?_⟩
  · have hmul : s * (1 : G)⁻¹ * (t * (1 : G)⁻¹) * (u * (1 : G)⁻¹) = 1 := by simpa using hstu
    rcases h.eq_of_mul_eq_one S.one_mem hs T.one_mem ht U.one_mem hu hmul with ⟨hs1, ht1, hu1⟩
    exact ⟨hs1.symm, ht1.symm, hu1.symm⟩
  · refine ⟨⟨1, S.one_mem⟩, ⟨1, T.one_mem⟩, ⟨1, U.one_mem⟩,
      fun s hs s' hs' t ht t' ht' u hu u' hu' hmul ↦ ?_⟩
    rcases h (S.mul_mem hs' (S.inv_mem hs)) (T.mul_mem ht' (T.inv_mem ht))
      (U.mul_mem hu' (U.inv_mem hu)) hmul with ⟨hs_eq, ht_eq, hu_eq⟩
    exact ⟨(mul_inv_eq_one.mp hs_eq).symm, (mul_inv_eq_one.mp ht_eq).symm,
      (mul_inv_eq_one.mp hu_eq).symm⟩

/-- Every subgroup TPP triple is automatically a basic subset TPP triple. -/
theorem IsTripleProduct.isBasicTripleProduct {S T U : Subgroup G}
    (h : IsTripleProduct S T U) :
    Set.IsBasicTripleProduct (S : Set G) (T : Set G) (U : Set G) :=
  Set.isBasicTripleProduct_iff_one_mem.mpr ⟨h, ⟨⟨S.one_mem, T.one_mem⟩, U.one_mem⟩⟩

/-- Subgroups `S, T, U ≤ G` satisfy the triple product property if and only if
`(S : Set G) ∩ (T * U) = {1}` and `(T : Set G) ∩ U = {1}`. -/
theorem isTripleProduct_iff_coe_inter {S T U : Subgroup G} :
    IsTripleProduct S T U ↔
      (S : Set G) ∩ ((T : Set G) * (U : Set G)) = {1} ∧
        (T : Set G) ∩ (U : Set G) = {1} := by
  rw [isTripleProduct_def,
    Set.isTripleProduct_iff_quotientSet_inter ⟨1, S.one_mem⟩ ⟨1, T.one_mem⟩ ⟨1, U.one_mem⟩]
  simp only [coe_quotientSet]

/-- In a subgroup TPP triple `(S, T, U)`, the subgroups `S` and `T` are disjoint (`S ⊓ T = ⊥`). -/
theorem IsTripleProduct.disjoint_left_mid {S T U : Subgroup G}
    (h : IsTripleProduct S T U) : Disjoint S T := by
  rw [disjoint_iff, ← SetLike.coe_set_eq, _root_.Subgroup.coe_inf, _root_.Subgroup.coe_bot]
  exact h.isBasicTripleProduct.inter_left_mid_eq_singleton_one

/-- In a subgroup TPP triple `(S, T, U)`, the subgroups `T` and `U` are disjoint (`T ⊓ U = ⊥`). -/
theorem IsTripleProduct.disjoint_mid_right {S T U : Subgroup G}
    (h : IsTripleProduct S T U) : Disjoint T U := by
  rw [disjoint_iff, ← SetLike.coe_set_eq, _root_.Subgroup.coe_inf, _root_.Subgroup.coe_bot]
  exact h.isBasicTripleProduct.inter_mid_right_eq_singleton_one

/-- In a subgroup TPP triple `(S, T, U)`, the subgroups `S` and `U` are disjoint (`S ⊓ U = ⊥`). -/
theorem IsTripleProduct.disjoint_left_right {S T U : Subgroup G}
    (h : IsTripleProduct S T U) : Disjoint S U := by
  rw [disjoint_iff, ← SetLike.coe_set_eq, _root_.Subgroup.coe_inf, _root_.Subgroup.coe_bot]
  exact h.isBasicTripleProduct.inter_left_right_eq_singleton_one

/-- Cyclic rotation `(S, T, U) ↦ (T, U, S)` preserves `PaperLib.Subgroup.IsTripleProduct`. -/
theorem IsTripleProduct.rotate {S T U : Subgroup G} (h : IsTripleProduct S T U) :
    IsTripleProduct T U S :=
  Set.IsTripleProduct.rotate h

/-- Swapping the middle and third subgroups `(S, T, U) ↦ (S, U, T)` preserves
`PaperLib.Subgroup.IsTripleProduct`. -/
theorem IsTripleProduct.swap_mid_right {S T U : Subgroup G}
    (h : IsTripleProduct S T U) : IsTripleProduct S U T :=
  Set.IsTripleProduct.swap_mid_right h

/-- Swapping the first and middle subgroups `(S, T, U) ↦ (T, S, U)` preserves
`PaperLib.Subgroup.IsTripleProduct`. -/
theorem IsTripleProduct.swap_left_mid {S T U : Subgroup G}
    (h : IsTripleProduct S T U) : IsTripleProduct T S U :=
  Set.IsTripleProduct.swap_left_mid h

/-- Swapping the first and third subgroups `(S, T, U) ↦ (U, T, S)` preserves
`PaperLib.Subgroup.IsTripleProduct`. -/
theorem IsTripleProduct.swap_left_right {S T U : Subgroup G}
    (h : IsTripleProduct S T U) : IsTripleProduct U T S :=
  Set.IsTripleProduct.swap_left_right h

/-- Full `Equiv.Perm (Fin 3)` permutation invariance of `PaperLib.Subgroup.IsTripleProduct`. -/
theorem IsTripleProduct.perm {F : Fin 3 → Subgroup G}
    (h : IsTripleProduct (F 0) (F 1) (F 2)) (π : Equiv.Perm (Fin 3)) :
    IsTripleProduct (F (π 0)) (F (π 1)) (F (π 2)) :=
  Set.IsTripleProduct.perm (F := fun i ↦ (F i : Set G)) h π

/-- Injective group homomorphisms preserve `PaperLib.Subgroup.IsTripleProduct` under
`Subgroup.map`. -/
theorem IsTripleProduct.map_of_injective {S T U : Subgroup G} {G' : Type*} [Group G']
    {f : G →* G'} (hf : Function.Injective f) (h : IsTripleProduct S T U) :
    IsTripleProduct (S.map f) (T.map f) (U.map f) := by
  rw [isTripleProduct_def, _root_.Subgroup.coe_map, _root_.Subgroup.coe_map,
    _root_.Subgroup.coe_map]
  exact Set.IsTripleProduct.image_of_injective hf h

end SubgroupTPP

end Subgroup

namespace MulEquiv

section SubgroupTPP

variable {G : Type*} [Group G]

/-- Group isomorphisms preserve and reflect `PaperLib.Subgroup.IsTripleProduct` under
`Subgroup.map`. -/
theorem subgroupIsTripleProduct_map_iff {G' : Type*} [Group G']
    (e : G ≃* G') {S T U : Subgroup G} :
    Subgroup.IsTripleProduct (S.map (e : G →* G')) (T.map (e : G →* G'))
        (U.map (e : G →* G')) ↔
      Subgroup.IsTripleProduct S T U := by
  rw [Subgroup.isTripleProduct_def, Subgroup.isTripleProduct_def, _root_.Subgroup.coe_map,
    _root_.Subgroup.coe_map, _root_.Subgroup.coe_map]
  exact isTripleProduct_image_iff e

end SubgroupTPP

end MulEquiv

namespace Subgroup

section SubgroupRestrictionAndTrivial

variable {G : Type*} [Group G]

/-- Restricting a subgroup TPP triple `(S, T, U)` to any subgroup `H ≤ G` via `subgroupOf` yields a
subgroup TPP triple in `H`. -/
theorem IsTripleProduct.subgroupOf {S T U : Subgroup G}
    (h : IsTripleProduct S T U) (H : Subgroup G) :
    IsTripleProduct (S.subgroupOf H) (T.subgroupOf H) (U.subgroupOf H) :=
  (h.isBasicTripleProduct.preimage_subtypeVal H).isTripleProduct

/-- Intersecting each subgroup of a TPP triple `(S, T, U)` with `H ≤ G` yields a subgroup TPP
triple `(S ⊓ H, T ⊓ H, U ⊓ H)` in `G`. -/
theorem IsTripleProduct.inf_subgroup {S T U : Subgroup G}
    (h : IsTripleProduct S T U) (H : Subgroup G) :
    IsTripleProduct (S ⊓ H) (T ⊓ H) (U ⊓ H) :=
  (h.isBasicTripleProduct.inter_subgroup H).isTripleProduct

/-- Every group `G` realizes the trivial subgroup TPP triple `(⊤, ⊥, ⊥)`. -/
theorem isTripleProduct_top_bot_bot : IsTripleProduct (⊤ : Subgroup G) ⊥ ⊥ := by
  rw [isTripleProduct_iff_coe_inter]
  simp

/-- Every group `G` realizes the trivial subgroup TPP triple `(⊥, ⊤, ⊥)`. -/
theorem isTripleProduct_bot_top_bot : IsTripleProduct (⊥ : Subgroup G) ⊤ ⊥ :=
  isTripleProduct_top_bot_bot.swap_left_mid

/-- Every group `G` realizes the trivial subgroup TPP triple `(⊥, ⊥, ⊤)`. -/
theorem isTripleProduct_bot_bot_top : IsTripleProduct (⊥ : Subgroup G) ⊥ ⊤ :=
  isTripleProduct_top_bot_bot.swap_left_right

/-- In any nontrivial group `G`, `(⊤, ⊤, ⊥)` is not a subgroup TPP triple. -/
theorem not_isTripleProduct_top_top_bot [Nontrivial G] :
    ¬ IsTripleProduct (⊤ : Subgroup G) ⊤ ⊥ := fun h ↦
  bot_ne_top (disjoint_self.mp h.disjoint_left_mid).symm

end SubgroupRestrictionAndTrivial

end Subgroup

end PaperLib
