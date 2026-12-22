module

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.ZMod

import Mathlib.Algebra.Module.Pi

/-!
# Maximal Sum-Free Sets, Aperiodicity, and Disjoint-Sumset Coset Confinement

This module develops the theory of inclusion-maximal product-free and sum-free subsets, translation
aperiodicity, the aperiodic maximal sum-free invariant `t(G)`, non-abelian sumset pigeonhole
covering, and Reiher's Kneser disjoint-sumset coset-confinement theorem across magmas, groups, and
`ZMod n`-modules:

1. **Maximal product-free and maximal sum-free sets (`Set.IsMaximalMulFree`,
   `Set.IsMaximalSumFree`)**: Over any multiplicative or additive magma, we define maximal
   product-free and maximal sum-free subsets via `Maximal`, characterize them by single-element
   insertions (`Set.isMaximalMulFree_iff_forall_insert`, `Set.isMaximalSumFree_iff_forall_insert`),
   prove finite extension (`Set.exists_isMaximalMulFree_superset`,
   `Set.exists_isMaximalSumFree_superset`), establish nonemptiness and identity avoidance in
   nontrivial groups (`Set.IsMaximalMulFree.nonempty`, `Set.IsMaximalSumFree.nonempty`), prove the
   abelian covering characterization `G \ A ⊆ {x | 2 • x ∈ A} ∪ (A + A) ∪ (A - A)`
   (`Set.isMaximalMulFree_iff_subset_union`, `Set.isMaximalSumFree_iff_subset_union`), transport
   maximality across `MulEquiv` / `AddEquiv`, and prove that complements of index-two subgroups are
   maximal product-free / maximal sum-free in arbitrary groups
   (`Subgroup.isMaximalMulFree_compl_of_index_two`,
   `AddSubgroup.isMaximalSumFree_compl_of_index_two`).
2. **Aperiodic subsets and the invariant `t(G)` (`Set.IsMulAperiodic`, `Set.IsAddAperiodic`,
   `mulAperiodicMaxFreeCard`, `aperiodicMaxSumFreeCard`)**: Over any group `G`, we define
   translation aperiodicity by triviality of `MulAction.stabilizer G A` /
   `AddAction.stabilizer G A`, bridge to `Finset.mulStabilizer` / `Finset.addStabilizer`,
   `Nat.card`, quotient reduction, and `AddSubgroup.toZModSubmodule`, and define the extremal
   invariant `mulAperiodicMaxFreeCard G` / `aperiodicMaxSumFreeCard G` together with its supremum,
   attainment, triviality, zero-characterization, and isomorphism-invariance properties.
3. **Sumset pigeonhole and Kneser disjoint-sumset coset confinement**: Over any finite (not
   necessarily commutative) group `G`, `#A + #B > |G|` forces `A * B = G`
   (`Finset.mul_eq_univ_of_card_add_card_gt`, `Set.mul_eq_univ_of_ncard_add_ncard_gt`). Over any
   finite commutative group `G`, if `A * B` is disjoint from a nonempty set `C` and
   `2 * |G| < 2 * |A| + 2 * |B| + |C|`, Kneser's theorem produces a subgroup `K ≤ G` satisfying
   `|A * K| + |B * K| = |G|` that confines `C` to a single coset of `K`
   (`Finset.exists_subgroup_card_mul_eq_card_and_subset_coset`,
   `Set.exists_subgroup_ncard_mul_eq_and_subset_smul`).
4. **Concrete witnesses and binary periodicity**: We exhibit positive and negative witnesses on
   `ZMod 2`, `ZMod 3`, `ZMod 5`, and `Fin 2 → ZMod 2`, proving
   `aperiodicMaxSumFreeCard (ZMod 2) = 1`, `aperiodicMaxSumFreeCard (ZMod 3) = 1`, and
   `aperiodicMaxSumFreeCard (Fin 2 → ZMod 2) = 0` (every maximal sum-free subset of `(ℤ/2ℤ)²` is
   periodic).

## Main declarations

- `Set.IsMaximalMulFree`, `Set.IsMaximalSumFree`, `Set.isMaximalMulFree_iff_forall_insert`,
  `Set.isMaximalSumFree_iff_forall_insert`, `Set.exists_isMaximalMulFree_superset`,
  `Set.exists_isMaximalSumFree_superset`, `Set.IsMaximalMulFree.nonempty`,
  `Set.IsMaximalSumFree.nonempty`, `Set.isMaximalMulFree_iff_of_nonempty`,
  `Set.isMaximalSumFree_iff_of_nonempty`, `Set.isMaximalMulFree_iff_subset_union`,
  `Set.isMaximalSumFree_iff_subset_union`: maximal product-free and maximal sum-free sets and their
  insertion, extension, nonemptiness, and covering characterizations.
- `MulEquiv.isMaximalMulFree_image_iff`, `AddEquiv.isMaximalSumFree_image_iff`,
  `MulEquiv.isMaximalMulFree_preimage_iff`, `AddEquiv.isMaximalSumFree_preimage_iff`,
  `Subgroup.isMaximalMulFree_compl_of_index_two`,
  `AddSubgroup.isMaximalSumFree_compl_of_index_two`: isomorphism transport and index-two coset
  maximality.
- `Set.IsMulAperiodic`, `Set.IsAddAperiodic`, `Set.isMulAperiodic_iff_forall_ne_one`,
  `Set.isAddAperiodic_iff_forall_ne_zero`, `Set.isMulAperiodic_iff_natCard_stabilizer_eq_one`,
  `Set.isAddAperiodic_iff_natCard_stabilizer_eq_one`,
  `Set.isAddAperiodic_iff_toZModSubmodule_stabilizer_eq_bot`,
  `Finset.isMulAperiodic_coe_iff_mulStabilizer_eq_singleton`,
  `Finset.isAddAperiodic_coe_iff_addStabilizer_eq_singleton`,
  `Finset.isMulAperiodic_coe_iff_card_mulStabilizer_eq_one`,
  `Finset.isAddAperiodic_coe_iff_card_addStabilizer_eq_one`,
  `MulEquiv.isMulAperiodic_image_iff`, `AddEquiv.isAddAperiodic_image_iff`: translation
  aperiodicity, finite stabilizer criteria, `ZMod`-submodule period bridge, and isomorphism
  transport.
- `mulAperiodicMaxFreeCard`, `aperiodicMaxSumFreeCard`, `le_mulAperiodicMaxFreeCard`,
  `le_aperiodicMaxSumFreeCard`, `mulAperiodicMaxFreeCard_le`, `aperiodicMaxSumFreeCard_le`,
  `aperiodicMaxSumFreeCard_of_subsingleton`, `aperiodicMaxSumFreeCard_eq_zero_iff`,
  `exists_ncard_eq_aperiodicMaxSumFreeCard`, `MulEquiv.mulAperiodicMaxFreeCard_eq`,
  `AddEquiv.aperiodicMaxSumFreeCard_eq`: the aperiodic maximal product/sum-free invariant `t(G)`.
- `Finset.mem_mul_of_card_add_card_gt`, `Finset.mem_add_of_card_add_card_gt`,
  `Finset.mul_eq_univ_of_card_add_card_gt`, `Finset.add_eq_univ_of_card_add_card_gt`,
  `Set.mul_eq_univ_of_ncard_add_ncard_gt`, `Set.add_eq_univ_of_ncard_add_ncard_gt`,
  `Finset.exists_subgroup_card_mul_eq_card_and_subset_coset`,
  `Finset.exists_addSubgroup_card_add_eq_card_and_subset_coset`,
  `Set.exists_subgroup_ncard_mul_eq_and_subset_smul`,
  `Set.exists_addSubgroup_ncard_add_eq_and_subset_vadd`: sumset pigeonhole covering and Reiher's
  Kneser disjoint-sumset coset-confinement theorem.
- `ZMod.isMaximalSumFree_singleton_one_three`, `ZMod.not_isMaximalSumFree_singleton_zero_three`,
  `ZMod.aperiodicMaxSumFreeCard_two`, `ZMod.aperiodicMaxSumFreeCard_three`,
  `Set.not_isAddAperiodic_of_isMaximalSumFree_fin_two_zmod_two`,
  `aperiodicMaxSumFreeCard_fin_two_zmod_two`: concrete witnesses and exact evaluations.

## References

* Christian Reiher, Sofia Zotova, *Large sum-free sets in finite vector spaces I*,
  arXiv:2408.11232 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

/-! ### 1. Maximal product-free and maximal sum-free subsets -/

namespace Set

section Magma

variable {M : Type*} [Mul M]

/-- A subset `A` of a multiplicative magma `M` is *maximal product-free* (`Set.IsMaximalMulFree`)
if it is inclusion-maximal among product-free subsets of `M`. -/
@[to_additive IsMaximalSumFree
/-- A subset `A` of an additive magma `M` is *maximal sum-free* (`Set.IsMaximalSumFree`) if it is
inclusion-maximal among sum-free subsets of `M`. -/]
def IsMaximalMulFree (A : Set M) : Prop :=
  Maximal Set.IsMulFree A

/-- Definitional equality for `Set.IsMaximalMulFree`. -/
@[to_additive isMaximalSumFree_def /-- Definitional equality for `Set.IsMaximalSumFree`. -/]
theorem isMaximalMulFree_def (A : Set M) :
    IsMaximalMulFree A = Maximal Set.IsMulFree A := rfl

/-- Logical characterization of `Set.IsMaximalMulFree` via `Maximal`. -/
@[to_additive (attr := simp, grind =) isMaximalSumFree_iff_maximal
/-- Logical characterization of `Set.IsMaximalSumFree` via `Maximal`. -/]
theorem isMaximalMulFree_iff_maximal {A : Set M} :
    IsMaximalMulFree A ↔ Maximal Set.IsMulFree A := Iff.rfl

/-- Every maximal product-free subset is product-free. -/
@[to_additive IsMaximalSumFree.isSumFree /-- Every maximal sum-free subset is sum-free. -/]
theorem IsMaximalMulFree.isMulFree {A : Set M} (hA : A.IsMaximalMulFree) : A.IsMulFree :=
  hA.prop

/-- If `A` is maximal product-free and `B` is a product-free superset of `A`, then `A = B`. -/
@[to_additive
/-- If `A` is maximal sum-free and `B` is a sum-free superset of `A`, then `A = B`. -/]
theorem IsMaximalMulFree.eq_of_subset {A B : Set M} (hA : A.IsMaximalMulFree)
    (hB : B.IsMulFree) (hAB : A ⊆ B) : A = B :=
  hAB.antisymm (hA.le_of_ge hB hAB)

/-- No strict superset of a maximal product-free subset is product-free. -/
@[to_additive IsMaximalSumFree.not_isSumFree_of_ssubset
/-- No strict superset of a maximal sum-free subset is sum-free. -/]
theorem IsMaximalMulFree.not_isMulFree_of_ssubset {A B : Set M} (hA : A.IsMaximalMulFree)
    (hAB : A ⊂ B) : ¬ B.IsMulFree :=
  hA.not_prop_of_ssuperset hAB

/-- Single-element insertion characterization: `A` is maximal product-free if and only if `A` is
product-free and `insert x A` fails to be product-free for every `x ∉ A`. -/
@[to_additive isMaximalSumFree_iff_forall_insert
/-- Single-element insertion characterization: `A` is maximal sum-free if and only if `A` is
sum-free and `insert x A` fails to be sum-free for every `x ∉ A`. -/]
theorem isMaximalMulFree_iff_forall_insert {A : Set M} :
    A.IsMaximalMulFree ↔ A.IsMulFree ∧ ∀ x ∉ A, ¬ Set.IsMulFree (insert x A) :=
  Set.maximal_iff_forall_insert fun _ _ ht hst ↦ ht.mono hst

/-- In a finite multiplicative magma, every product-free subset `B` is contained in a maximal
product-free subset `A`. -/
@[to_additive exists_isMaximalSumFree_superset
/-- In a finite additive magma, every sum-free subset `B` is contained in a maximal sum-free
subset `A`. -/]
theorem exists_isMaximalMulFree_superset [Finite M] {B : Set M} (hB : B.IsMulFree) :
    ∃ A : Set M, B ⊆ A ∧ A.IsMaximalMulFree :=
  _root_.Finite.exists_le_maximal hB

/-- Finite decidability of `Set.IsMaximalMulFree` on the coercion of a `Finset` in a finite magma
with decidable equality. -/
@[to_additive instDecidableCoeFinsetIsMaximalSumFree
/-- Finite decidability of `Set.IsMaximalSumFree` on the coercion of a `Finset` in a finite
additive magma with decidable equality. -/]
instance instDecidableCoeFinsetIsMaximalMulFree [Fintype M] [DecidableEq M] (A : Finset M) :
    Decidable (IsMaximalMulFree (A : Set M)) :=
  decidable_of_iff
    (IsMulFree (A : Set M) ∧ ∀ x : M, x ∉ A → ¬ IsMulFree ((insert x A : Finset M) : Set M))
    (by simp only [isMaximalMulFree_iff_forall_insert, Finset.mem_coe, Finset.coe_insert])

end Magma

/-- Every finite multiplicative magma admits at least one maximal product-free subset. -/
@[to_additive exists_isMaximalSumFree
/-- Every finite additive magma admits at least one maximal sum-free subset. -/]
theorem exists_isMaximalMulFree (M : Type*) [Mul M] [Finite M] :
    ∃ A : Set M, A.IsMaximalMulFree :=
  let ⟨A, _, hA⟩ := exists_isMaximalMulFree_superset (B := (∅ : Set M)) isMulFree_empty
  ⟨A, hA⟩

section MulOneSubsingleton

variable {M : Type*} [MulOneClass M] [Subsingleton M]

/-- In a subsingleton unital magma, the empty set is maximal product-free. -/
@[to_additive isMaximalSumFree_empty_of_subsingleton
/-- In a subsingleton additive magma with zero, the empty set is maximal sum-free. -/]
theorem isMaximalMulFree_empty_of_subsingleton : (∅ : Set M).IsMaximalMulFree := by
  rw [isMaximalMulFree_iff_forall_insert]
  refine ⟨isMulFree_empty, fun x _ hx ↦ ?_⟩
  have hx1 : x = 1 := Subsingleton.elim x 1
  rw [hx1, insert_empty_eq, isMulFree_singleton_iff] at hx
  exact hx (mul_one 1)

end MulOneSubsingleton

section GroupNontrivial

variable {G : Type*} [Group G] [Nontrivial G]

/-- In any nontrivial group, the empty set is not maximal product-free. -/
@[to_additive not_isMaximalSumFree_empty
/-- In any nontrivial additive group, the empty set is not maximal sum-free. -/]
theorem not_isMaximalMulFree_empty : ¬ (∅ : Set G).IsMaximalMulFree := by
  intro hmax
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hsingle : ({x} : Set G).IsMulFree := by
    rw [isMulFree_singleton_iff]
    exact fun h ↦ hx (mul_eq_left.mp h)
  have heq : (∅ : Set G) = {x} := hmax.eq_of_subset hsingle (empty_subset _)
  exact (singleton_nonempty x).ne_empty heq.symm

/-- Every maximal product-free subset of a nontrivial group is nonempty. -/
@[to_additive
/-- Every maximal sum-free subset of a nontrivial additive group is nonempty. -/]
theorem IsMaximalMulFree.nonempty {A : Set G} (hA : A.IsMaximalMulFree) : A.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact not_isMaximalMulFree_empty hA

/-- Every maximal product-free subset of a nontrivial group avoids the identity element `1`. -/
@[to_additive
/-- Every maximal sum-free subset of a nontrivial additive group avoids `0`. -/]
theorem IsMaximalMulFree.one_notMem {A : Set G} (hA : A.IsMaximalMulFree) : (1 : G) ∉ A :=
  hA.isMulFree.one_notMem hA.nonempty

end GroupNontrivial

section CommGroupCovering

variable {G : Type*} [CommGroup G]

/-- Covering characterization for a nonempty candidate subset `A` of a commutative group `G`
(without requiring `[Nontrivial G]`): `A` is maximal product-free if and only if `A` is
product-free and every `x ∉ A` satisfies `x * x ∈ A`, `x ∈ A * A`, or `x ∈ A / A`. -/
@[to_additive isMaximalSumFree_iff_of_nonempty
/-- Covering characterization for a nonempty candidate subset `A` of an additive commutative group
`G` (without requiring `[Nontrivial G]`): `A` is maximal sum-free if and only if `A` is sum-free
and every `x ∉ A` satisfies `x + x ∈ A`, `x ∈ A + A`, or `x ∈ A - A`. -/]
theorem isMaximalMulFree_iff_of_nonempty {A : Set G} (hA : A.Nonempty) :
    A.IsMaximalMulFree ↔
      A.IsMulFree ∧ ∀ x ∉ A, x * x ∈ A ∨ x ∈ A * A ∨ x ∈ A / A := by
  rw [isMaximalMulFree_iff_forall_insert]
  refine and_congr_right fun hfree ↦ forall₂_congr fun x _ ↦ ?_
  rw [not_isMulFree_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rcases mem_insert_iff.mp hu with hux | huA
    · rcases mem_insert_iff.mp hv with hvx | hvA
      · rw [hux, hvx] at huv
        rcases mem_insert_iff.mp huv with hx1 | hxxA
        · obtain ⟨a₀, ha₀⟩ := hA
          have h1 : x = 1 := mul_eq_left.mp hx1
          exact Or.inr (Or.inr (mem_div.mpr ⟨a₀, ha₀, a₀, ha₀, (div_self' a₀).trans h1.symm⟩))
        · exact Or.inl hxxA
      · rw [hux] at huv
        rcases mem_insert_iff.mp huv with hxv | hxvA
        · exact False.elim (hfree.one_notMem hA (mul_eq_left.mp hxv ▸ hvA))
        · exact Or.inr (Or.inr (mem_div.mpr ⟨x * v, hxvA, v, hvA, mul_div_cancel_right x v⟩))
    · rcases mem_insert_iff.mp hv with hvx | hvA
      · rw [hvx] at huv
        rcases mem_insert_iff.mp huv with hux | huxA
        · exact False.elim (hfree.one_notMem hA (mul_eq_right.mp hux ▸ huA))
        · exact Or.inr (Or.inr (mem_div.mpr ⟨u * x, huxA, u, huA, mul_div_cancel_left u x⟩))
      · rcases mem_insert_iff.mp huv with huvx | huvA
        · exact Or.inr (Or.inl (huvx ▸ mul_mem_mul huA hvA))
        · exact False.elim (hfree huA hvA huvA)
  · rintro (hxx | hxAA | hxdiv)
    · exact ⟨x, mem_insert x A, x, mem_insert x A, mem_insert_of_mem x hxx⟩
    · obtain ⟨a, ha, b, hb, habx⟩ := mem_mul.mp hxAA
      exact ⟨a, mem_insert_of_mem x ha, b, mem_insert_of_mem x hb, habx ▸ mem_insert x A⟩
    · obtain ⟨b, hb, a, ha, hbax⟩ := mem_div.mp hxdiv
      have hba : x * a = b := by rw [← hbax, div_mul_cancel]
      exact ⟨x, mem_insert x A, a, mem_insert_of_mem x ha, hba ▸ mem_insert_of_mem x hb⟩

/-- Covering characterization of maximal product-free sets in a nontrivial commutative group `G`:
`A` is maximal product-free if and only if `A` is product-free, nonempty, and every `x ∉ A`
satisfies `x * x ∈ A`, `x ∈ A * A`, or `x ∈ A / A`. -/
@[to_additive isMaximalSumFree_iff_subset_union
/-- Covering characterization of maximal sum-free sets in a nontrivial additive commutative group
`G`: `A` is maximal sum-free if and only if `A` is sum-free, nonempty, and every `x ∉ A` satisfies
`x + x ∈ A`, `x ∈ A + A`, or `x ∈ A - A`. -/]
theorem isMaximalMulFree_iff_subset_union [Nontrivial G] {A : Set G} :
    A.IsMaximalMulFree ↔
      A.IsMulFree ∧ A.Nonempty ∧ ∀ x ∉ A, x * x ∈ A ∨ x ∈ A * A ∨ x ∈ A / A := by
  constructor
  · intro hmax
    have hne : A.Nonempty := hmax.nonempty
    obtain ⟨hfree, hcov⟩ := (isMaximalMulFree_iff_of_nonempty hne).mp hmax
    exact ⟨hfree, hne, hcov⟩
  · rintro ⟨hfree, hne, hcov⟩
    exact (isMaximalMulFree_iff_of_nonempty hne).mpr ⟨hfree, hcov⟩

end CommGroupCovering

end Set

namespace MulEquiv

section Magma

variable {M N : Type*} [Mul M] [Mul N]

/-- The image of a subset under a multiplicative equivalence is maximal product-free if and only if
the subset itself is maximal product-free. -/
@[to_additive isMaximalSumFree_image_iff
/-- The image of a subset under an additive equivalence is maximal sum-free if and only if the
subset itself is maximal sum-free. -/]
theorem isMaximalMulFree_image_iff (e : M ≃* N) {A : Set M} :
    Set.IsMaximalMulFree (e '' A) ↔ Set.IsMaximalMulFree A := by
  simp only [Set.isMaximalMulFree_iff_forall_insert, e.isMulFree_image_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hxA
    have hx_img : e x ∉ e '' A := by
      rintro ⟨a, haA, hax⟩
      exact hxA (e.injective hax ▸ haA)
    have hins : insert (e x) (e '' A) = e '' insert x A := (Set.image_insert_eq).symm
    have hnot := h (e x) hx_img
    rwa [hins, e.isMulFree_image_iff] at hnot
  · intro h y hy
    have hxA : e.symm y ∉ A := fun hxA ↦ hy ⟨e.symm y, hxA, e.apply_symm_apply y⟩
    have hins : insert y (e '' A) = e '' insert (e.symm y) A := by
      rw [Set.image_insert_eq, e.apply_symm_apply]
    rw [hins, e.isMulFree_image_iff]
    exact h (e.symm y) hxA

/-- The preimage of a subset under a multiplicative equivalence is maximal product-free if and only
if the subset itself is maximal product-free. -/
@[to_additive isMaximalSumFree_preimage_iff
/-- The preimage of a subset under an additive equivalence is maximal sum-free if and only if the
subset itself is maximal sum-free. -/]
theorem isMaximalMulFree_preimage_iff (e : M ≃* N) {A : Set N} :
    Set.IsMaximalMulFree (e ⁻¹' A) ↔ Set.IsMaximalMulFree A := by
  have hpre : e ⁻¹' A = e.symm '' A := by
    ext x
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hxy⟩ ↦ by subst hxy; simpa using hy⟩
  rw [hpre, e.symm.isMaximalMulFree_image_iff]

end Magma

end MulEquiv

namespace Subgroup

section IndexTwo

variable {G : Type*} [Group G] {H : Subgroup G}

/-- In an arbitrary group `G`, the complement `(H : Set G)ᶜ` of an index-two subgroup `H ≤ G` is
product-free. -/
@[to_additive isSumFree_compl_of_index_two
/-- In an arbitrary additive group `G`, the complement `(H : Set G)ᶜ` of an index-two additive
subgroup `H ≤ G` is sum-free. -/]
theorem isMulFree_compl_of_index_two (hH : H.index = 2) :
    Set.IsMulFree ((H : Set G)ᶜ) := by
  intro a ha b hb hab
  simp only [Set.mem_compl_iff, SetLike.mem_coe] at ha hb hab
  exact hab ((H.mul_mem_iff_of_index_two hH).mpr (iff_of_false ha hb))

/-- In an arbitrary group `G` (not necessarily finite or commutative), the complement
`(H : Set G)ᶜ` of an index-two subgroup `H ≤ G` is maximal product-free. -/
@[to_additive isMaximalSumFree_compl_of_index_two
/-- In an arbitrary additive group `G` (not necessarily finite or commutative), the complement
`(H : Set G)ᶜ` of an index-two additive subgroup `H ≤ G` is maximal sum-free. -/]
theorem isMaximalMulFree_compl_of_index_two (hH : H.index = 2) :
    Set.IsMaximalMulFree ((H : Set G)ᶜ) := by
  rw [Set.isMaximalMulFree_iff_forall_insert]
  refine ⟨isMulFree_compl_of_index_two hH, fun x hx hfree ↦ ?_⟩
  have hxH : x ∈ H := Set.notMem_compl_iff.mp hx
  obtain ⟨a, ha_xor⟩ := H.index_eq_two_iff.mp hH
  have ha_notMem : a ∉ H := by
    have h1 := ha_xor 1
    rw [one_mul] at h1
    exact (xor_iff_not_iff'.mp h1).mpr H.one_mem
  have hxa_notMem : x * a ∉ H := fun hxa ↦ ha_notMem ((H.mul_mem_cancel_left hxH).mp hxa)
  exact hfree (Set.mem_insert x _) (Set.mem_insert_of_mem x ha_notMem)
    (Set.mem_insert_of_mem x hxa_notMem)

end IndexTwo

end Subgroup

/-! ### 2. Aperiodic subsets and the aperiodic maximal sum-free invariant `t(G)` -/

namespace Set

section GroupAperiodic

variable {G : Type*} [Group G]

/-- A subset `A` of a group `G` is *multiplicatively aperiodic* (`Set.IsMulAperiodic`) if its
left-translation stabilizer `MulAction.stabilizer G A` is trivial (`⊥`). -/
@[to_additive
/-- A subset `A` of an additive group `G` is *additively aperiodic* (`Set.IsAddAperiodic`) if its
translation stabilizer `AddAction.stabilizer G A` is trivial (`⊥`), i.e., `v +ᵥ A = A` implies
`v = 0`. -/]
def IsMulAperiodic (A : Set G) : Prop :=
  MulAction.stabilizer G A = ⊥

/-- Definitional equality for `Set.IsMulAperiodic`. -/
@[to_additive /-- Definitional equality for `Set.IsAddAperiodic`. -/]
theorem isMulAperiodic_def (A : Set G) :
    IsMulAperiodic A = (MulAction.stabilizer G A = ⊥) := rfl

/-- Logical characterization of `Set.IsMulAperiodic` via `MulAction.stabilizer`. -/
@[to_additive (attr := simp, grind =)
/-- Logical characterization of `Set.IsAddAperiodic` via `AddAction.stabilizer`. -/]
theorem isMulAperiodic_iff {A : Set G} :
    IsMulAperiodic A ↔ MulAction.stabilizer G A = ⊥ := Iff.rfl

/-- A subset `A ⊆ G` is multiplicatively aperiodic if and only if `g • A ≠ A` for every `g ≠ 1`. -/
@[to_additive
/-- A subset `A ⊆ G` is additively aperiodic if and only if `v +ᵥ A ≠ A` for every `v ≠ 0`. -/]
theorem isMulAperiodic_iff_forall_ne_one {A : Set G} :
    A.IsMulAperiodic ↔ ∀ g : G, g ≠ 1 → g • A ≠ A := by
  rw [isMulAperiodic_iff, Subgroup.eq_bot_iff_forall]
  refine ⟨fun h g hg hsmul ↦ hg (h g (MulAction.mem_stabilizer_iff.mpr hsmul)),
    fun h g hg ↦ by_contra fun hne ↦ h g hne (MulAction.mem_stabilizer_iff.mp hg)⟩

/-- If `A ⊆ G` is multiplicatively aperiodic and `g • A = A`, then `g = 1`. -/
@[to_additive
/-- If `A ⊆ G` is additively aperiodic and `v +ᵥ A = A`, then `v = 0`. -/]
theorem IsMulAperiodic.eq_one_of_smul_eq {A : Set G} (hA : A.IsMulAperiodic) {g : G}
    (hg : g • A = A) : g = 1 := by
  by_contra hne
  exact (isMulAperiodic_iff_forall_ne_one.mp hA) g hne hg

/-- A subset `A ⊆ G` is multiplicatively aperiodic if and only if the subgroup
`MulAction.stabilizer G A` has `Nat.card` equal to `1`. -/
@[to_additive isAddAperiodic_iff_natCard_stabilizer_eq_one
/-- A subset `A ⊆ G` is additively aperiodic if and only if the additive subgroup
`AddAction.stabilizer G A` has `Nat.card` equal to `1`. -/]
theorem isMulAperiodic_iff_natCard_stabilizer_eq_one {A : Set G} :
    A.IsMulAperiodic ↔ Nat.card (MulAction.stabilizer G A) = 1 := by
  rw [isMulAperiodic_iff, Subgroup.card_eq_one]

/-- The complement `Aᶜ` of a subset `A ⊆ G` is multiplicatively aperiodic if and only if `A` is
multiplicatively aperiodic. -/
@[to_additive
/-- The complement `Aᶜ` of a subset `A ⊆ G` is additively aperiodic if and only if `A` is
additively aperiodic. -/]
theorem isMulAperiodic_compl_iff {A : Set G} :
    Aᶜ.IsMulAperiodic ↔ A.IsMulAperiodic := by
  have hstab : MulAction.stabilizer G Aᶜ = MulAction.stabilizer G A := by
    ext g
    simp only [MulAction.mem_stabilizer_set, mem_compl_iff, not_iff_not]
  rw [isMulAperiodic_iff, isMulAperiodic_iff, hstab]

/-- Every singleton `{x}` in a group `G` is multiplicatively aperiodic. -/
@[to_additive
/-- Every singleton `{x}` in an additive group `G` is additively aperiodic. -/]
theorem isMulAperiodic_singleton (x : G) : ({x} : Set G).IsMulAperiodic := by
  rw [isMulAperiodic_iff_forall_ne_one]
  intro g hg hsmul
  rw [smul_set_singleton, singleton_eq_singleton_iff, smul_eq_mul, mul_eq_right] at hsmul
  exact hg hsmul

/-- In a nontrivial group `G`, the empty subset is not multiplicatively aperiodic. -/
@[to_additive
/-- In a nontrivial additive group `G`, the empty subset is not additively aperiodic. -/]
theorem not_isMulAperiodic_empty [Nontrivial G] : ¬ (∅ : Set G).IsMulAperiodic := by
  rw [isMulAperiodic_iff, MulAction.stabilizer_empty]
  exact top_ne_bot

/-- In a nontrivial group `G`, the full group `Set.univ` is not multiplicatively aperiodic. -/
@[to_additive
/-- In a nontrivial additive group `G`, the full group `Set.univ` is not additively aperiodic. -/]
theorem not_isMulAperiodic_univ [Nontrivial G] : ¬ (Set.univ : Set G).IsMulAperiodic := by
  rw [isMulAperiodic_iff, MulAction.stabilizer_univ]
  exact top_ne_bot

/-- Finite decidability of `Set.IsMulAperiodic` on the coercion of a `Finset` in a finite group
with decidable equality. -/
@[to_additive
/-- Finite decidability of `Set.IsAddAperiodic` on the coercion of a `Finset` in a finite additive
group with decidable equality. -/]
instance instDecidableCoeFinsetIsMulAperiodic [Fintype G] [DecidableEq G] (s : Finset G) :
    Decidable (IsMulAperiodic (s : Set G)) :=
  decidable_of_iff (∀ g : G, g ≠ 1 → g • s ≠ s) <| by
    rw [isMulAperiodic_iff_forall_ne_one]
    refine forall₂_congr fun g _ ↦ ?_
    rw [← Finset.coe_smul_finset]
    exact Finset.coe_inj.not.symm

end GroupAperiodic

section CommGroupAperiodic

/-- In a commutative group `G`, the image of any subset `A ⊆ G` in the quotient by its stabilizer
`G ⧸ MulAction.stabilizer G A` is multiplicatively aperiodic. -/
@[to_additive
/-- In an additive commutative group `G`, the image of any subset `A ⊆ G` in the quotient by its
stabilizer `G ⧸ AddAction.stabilizer G A` is additively aperiodic. -/]
theorem isMulAperiodic_image_quotient {G : Type*} [CommGroup G] (A : Set G) :
    IsMulAperiodic (((↑) : G → G ⧸ MulAction.stabilizer G A) '' A) :=
  MulAction.stabilizer_image_coe_quotient A

/-- Over any `ZMod n`-module `V`, a subset `A ⊆ V` is additively aperiodic if and only if the
`ZMod n`-submodule `AddSubgroup.toZModSubmodule n (AddAction.stabilizer V A)` is trivial (`⊥`). -/
theorem isAddAperiodic_iff_toZModSubmodule_stabilizer_eq_bot (n : ℕ) {V : Type*}
    [AddCommGroup V] [Module (ZMod n) V] {A : Set V} :
    A.IsAddAperiodic ↔ AddSubgroup.toZModSubmodule n (AddAction.stabilizer V A) = ⊥ := by
  rw [isAddAperiodic_iff, ← (AddSubgroup.toZModSubmodule n).map_bot, OrderIso.apply_eq_iff_eq]

end CommGroupAperiodic

end Set

namespace Subgroup

/-- For any subgroup `H ≤ G`, the complement `(H : Set G)ᶜ` is multiplicatively aperiodic if and
only if `H = ⊥`. -/
@[to_additive
/-- For any additive subgroup `H ≤ G`, the complement `(H : Set G)ᶜ` is additively aperiodic if and
only if `H = ⊥`. -/]
theorem isMulAperiodic_compl_iff {G : Type*} [Group G] (H : Subgroup G) :
    Set.IsMulAperiodic ((H : Set G)ᶜ) ↔ H = ⊥ := by
  rw [Set.isMulAperiodic_compl_iff, Set.isMulAperiodic_iff, MulAction.stabilizer_subgroup]

end Subgroup

namespace Finset

section AperiodicBridges

variable {G : Type*} [Group G]

/-- A finite subset `s : Finset G` is multiplicatively aperiodic as a `Set G` if and only if
`Nat.card (MulAction.stabilizer G (s : Set G)) = 1`. -/
@[to_additive isAddAperiodic_coe_iff_natCard_stabilizer_eq_one
/-- A finite subset `s : Finset G` is additively aperiodic as a `Set G` if and only if
`Nat.card (AddAction.stabilizer G (s : Set G)) = 1`. -/]
theorem isMulAperiodic_coe_iff_natCard_stabilizer_eq_one (s : Finset G) :
    Set.IsMulAperiodic (s : Set G) ↔ Nat.card (MulAction.stabilizer G (s : Set G)) = 1 :=
  Set.isMulAperiodic_iff_natCard_stabilizer_eq_one

variable [DecidableEq G] {s : Finset G}

/-- A nonempty finite subset `s : Finset G` is multiplicatively aperiodic if and only if its
computable stabilizer `s.mulStabilizer` equals `{1}`. -/
@[to_additive
/-- A nonempty finite subset `s : Finset G` is additively aperiodic if and only if its computable
stabilizer `s.addStabilizer` equals `{0}`. -/]
theorem isMulAperiodic_coe_iff_mulStabilizer_eq_singleton (hs : s.Nonempty) :
    Set.IsMulAperiodic (s : Set G) ↔ s.mulStabilizer = {1} := by
  rw [Set.isMulAperiodic_iff, MulAction.stabilizer_coe_finset, Finset.ext_iff,
    Subgroup.eq_bot_iff_forall]
  refine ⟨fun h g ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [mem_mulStabilizer_iff_mem_stabilizer hs, mem_singleton]
    exact ⟨h g, fun hg1 ↦ hg1 ▸ (MulAction.stabilizer G s).one_mem⟩
  · exact mem_singleton.mp ((h g).mp ((mem_mulStabilizer_iff_mem_stabilizer hs).mpr hg))

/-- A nonempty finite subset `s : Finset G` is multiplicatively aperiodic if and only if
`#s.mulStabilizer = 1`. -/
@[to_additive isAddAperiodic_coe_iff_card_addStabilizer_eq_one
/-- A nonempty finite subset `s : Finset G` is additively aperiodic if and only if
`#s.addStabilizer = 1`. -/]
theorem isMulAperiodic_coe_iff_card_mulStabilizer_eq_one (hs : s.Nonempty) :
    Set.IsMulAperiodic (s : Set G) ↔ #s.mulStabilizer = 1 := by
  rw [isMulAperiodic_coe_iff_natCard_stabilizer_eq_one, MulAction.stabilizer_coe_finset,
    card_mulStabilizer_eq_natCard hs]

end AperiodicBridges

end Finset

namespace MulEquiv

section Aperiodic

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- The image of a subset under a multiplicative isomorphism is multiplicatively aperiodic if and
only if the subset itself is multiplicatively aperiodic. -/
@[to_additive
/-- The image of a subset under an additive isomorphism is additively aperiodic if and only if the
subset itself is additively aperiodic. -/]
theorem isMulAperiodic_image_iff (e : G₁ ≃* G₂) {A : Set G₁} :
    Set.IsMulAperiodic (e '' A) ↔ Set.IsMulAperiodic A := by
  simp only [Set.isMulAperiodic_iff_forall_ne_one]
  have hsmul : ∀ g : G₁, e '' (g • A) = e g • (e '' A) := fun g ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, (map_mul e g a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨g * a, ⟨a, ha, rfl⟩, map_mul e g a⟩
  constructor
  · intro h g hg hA
    have heg : e g ≠ 1 := fun h1 ↦ hg (e.injective (h1.trans (map_one e).symm))
    exact h (e g) heg (by rw [← hsmul, hA])
  · intro h y hy himg
    have hsymm : e.symm y ≠ 1 := fun h1 ↦ hy (by
      have := congrArg e h1
      rwa [e.apply_symm_apply, map_one] at this)
    apply h (e.symm y) hsymm
    apply Set.image_injective.mpr e.injective
    rw [hsmul, e.apply_symm_apply, himg]

/-- The preimage of a subset under a multiplicative isomorphism is multiplicatively aperiodic if
and only if the subset itself is multiplicatively aperiodic. -/
@[to_additive
/-- The preimage of a subset under an additive isomorphism is additively aperiodic if and only if
the subset itself is additively aperiodic. -/]
theorem isMulAperiodic_preimage_iff (e : G₁ ≃* G₂) {A : Set G₂} :
    Set.IsMulAperiodic (e ⁻¹' A) ↔ Set.IsMulAperiodic A := by
  have hpre : e ⁻¹' A = e.symm '' A := by
    ext x
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hxy⟩ ↦ by subst hxy; simpa using hy⟩
  rw [hpre, e.symm.isMulAperiodic_image_iff]

end Aperiodic

end MulEquiv

section AperiodicInvariant

/-- The maximum cardinality `t(G)` of a multiplicatively aperiodic maximal product-free subset of
a group `G`, equal to `0` when no such subset exists (`sSup ∅ = 0`). -/
@[to_additive aperiodicMaxSumFreeCard
/-- The maximum cardinality `t(G)` of an additively aperiodic maximal sum-free subset of an
additive group `G`, equal to `0` when no such subset exists (`sSup ∅ = 0`). -/]
noncomputable def mulAperiodicMaxFreeCard (G : Type*) [Group G] : ℕ :=
  sSup (Set.ncard '' {A : Set G | A.IsMaximalMulFree ∧ A.IsMulAperiodic})

/-- Definitional unfolding of `mulAperiodicMaxFreeCard`. -/
@[to_additive aperiodicMaxSumFreeCard_def
/-- Definitional unfolding of `aperiodicMaxSumFreeCard`. -/]
theorem mulAperiodicMaxFreeCard_def (G : Type*) [Group G] :
    mulAperiodicMaxFreeCard G =
      sSup (Set.ncard '' {A : Set G | A.IsMaximalMulFree ∧ A.IsMulAperiodic}) := rfl

@[to_additive]
private lemma bddAbove_ncard_isMaximalMulFree {G : Type*} [Group G] [Finite G] :
    BddAbove (Set.ncard '' {A : Set G | A.IsMaximalMulFree ∧ A.IsMulAperiodic}) := by
  refine ⟨Nat.card G, ?_⟩
  rintro _ ⟨A, -, rfl⟩
  exact (Set.ncard_le_ncard (Set.subset_univ A)).trans_eq (Set.ncard_univ G)

/-- Every multiplicatively aperiodic maximal product-free subset `A` of a finite group `G` has
cardinality at most `mulAperiodicMaxFreeCard G`. -/
@[to_additive le_aperiodicMaxSumFreeCard
/-- Every additively aperiodic maximal sum-free subset `A` of a finite additive group `G` has
cardinality at most `aperiodicMaxSumFreeCard G`. -/]
theorem le_mulAperiodicMaxFreeCard {G : Type*} [Group G] [Finite G] {A : Set G}
    (hmax : A.IsMaximalMulFree) (haper : A.IsMulAperiodic) :
    A.ncard ≤ mulAperiodicMaxFreeCard G :=
  le_csSup bddAbove_ncard_isMaximalMulFree ⟨A, ⟨hmax, haper⟩, rfl⟩

/-- If every multiplicatively aperiodic maximal product-free subset of a group `G` has `Set.ncard`
at most `m`, then `mulAperiodicMaxFreeCard G ≤ m`. -/
@[to_additive aperiodicMaxSumFreeCard_le
/-- If every additively aperiodic maximal sum-free subset of an additive group `G` has `Set.ncard`
at most `m`, then `aperiodicMaxSumFreeCard G ≤ m`. -/]
theorem mulAperiodicMaxFreeCard_le {G : Type*} [Group G] {m : ℕ}
    (h : ∀ A : Set G, A.IsMaximalMulFree → A.IsMulAperiodic → A.ncard ≤ m) :
    mulAperiodicMaxFreeCard G ≤ m := by
  rw [mulAperiodicMaxFreeCard_def]
  by_cases hne : (Set.ncard '' {A : Set G | A.IsMaximalMulFree ∧ A.IsMulAperiodic}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨A, ⟨hmax, haper⟩, rfl⟩
    exact h A hmax haper
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le m

/-- In any finite group `G`, `2 * mulAperiodicMaxFreeCard G ≤ Nat.card G`. -/
@[to_additive two_mul_aperiodicMaxSumFreeCard_le_card
/-- In any finite additive group `G`, `2 * aperiodicMaxSumFreeCard G ≤ Nat.card G`. -/]
theorem two_mul_mulAperiodicMaxFreeCard_le_card (G : Type*) [Group G] [Finite G] :
    2 * mulAperiodicMaxFreeCard G ≤ Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hle : mulAperiodicMaxFreeCard G ≤ Fintype.card G / 2 := by
    refine mulAperiodicMaxFreeCard_le fun A hmax _ ↦ ?_
    have hfin : Set.IsMulFree ((A.toFinset : Finset G) : Set G) := by
      simpa only [Set.coe_toFinset] using hmax.isMulFree
    have hcard := Finset.two_mul_card_le_card_of_isMulFree hfin
    rw [Set.ncard_eq_toFinset_card' A]
    omega
  rw [Nat.card_eq_fintype_card]
  omega

/-- Over a subsingleton group `G`, `mulAperiodicMaxFreeCard G = 0`. -/
@[to_additive aperiodicMaxSumFreeCard_of_subsingleton
/-- Over a subsingleton additive group `G`, `aperiodicMaxSumFreeCard G = 0`. -/]
theorem mulAperiodicMaxFreeCard_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    mulAperiodicMaxFreeCard G = 0 := by
  have hle := two_mul_mulAperiodicMaxFreeCard_le_card G
  have hcard : Nat.card G = 1 := Nat.card_unique
  omega

/-- Over a nontrivial finite group `G`, `mulAperiodicMaxFreeCard G = 0` if and only if no maximal
product-free subset of `G` is multiplicatively aperiodic. -/
@[to_additive aperiodicMaxSumFreeCard_eq_zero_iff
/-- Over a nontrivial finite additive group `G`, `aperiodicMaxSumFreeCard G = 0` if and only if no
maximal sum-free subset of `G` is additively aperiodic. -/]
theorem mulAperiodicMaxFreeCard_eq_zero_iff {G : Type*} [Group G] [Nontrivial G] [Finite G] :
    mulAperiodicMaxFreeCard G = 0 ↔
      ∀ A : Set G, A.IsMaximalMulFree → ¬ A.IsMulAperiodic := by
  constructor
  · intro h0 A hmax haper
    have hle : A.ncard ≤ 0 := h0 ▸ le_mulAperiodicMaxFreeCard hmax haper
    have hempty : A = ∅ := (Set.ncard_eq_zero (s := A)).mp (Nat.eq_zero_of_le_zero hle)
    exact hmax.nonempty.ne_empty hempty
  · intro hnone
    exact Nat.eq_zero_of_le_zero
      (mulAperiodicMaxFreeCard_le fun A hmax haper ↦ (hnone A hmax haper).elim)

/-- If a finite group `G` admits a multiplicatively aperiodic maximal product-free subset, then
there exists one attaining `A.ncard = mulAperiodicMaxFreeCard G`. -/
@[to_additive exists_ncard_eq_aperiodicMaxSumFreeCard
/-- If a finite additive group `G` admits an additively aperiodic maximal sum-free subset, then
there exists one attaining `A.ncard = aperiodicMaxSumFreeCard G`. -/]
theorem exists_ncard_eq_mulAperiodicMaxFreeCard {G : Type*} [Group G] [Finite G]
    (h : ∃ A : Set G, A.IsMaximalMulFree ∧ A.IsMulAperiodic) :
    ∃ A : Set G, A.IsMaximalMulFree ∧ A.IsMulAperiodic ∧
      A.ncard = mulAperiodicMaxFreeCard G := by
  obtain ⟨A₀, hA₀⟩ := h
  set S : Set ℕ := Set.ncard '' {A : Set G | A.IsMaximalMulFree ∧ A.IsMulAperiodic}
  have hS_ne : S.Nonempty := ⟨A₀.ncard, A₀, hA₀, rfl⟩
  have hS_fin : S.Finite := Set.toFinite S
  obtain ⟨A, ⟨hmax, haper⟩, hcard⟩ := hS_ne.csSup_mem hS_fin
  exact ⟨A, hmax, haper, hcard⟩

end AperiodicInvariant

namespace MulEquiv

/-- Isomorphic groups have equal aperiodic maximal product-free invariants. -/
@[to_additive aperiodicMaxSumFreeCard_eq
/-- Isomorphic additive groups have equal aperiodic maximal sum-free invariants. -/]
theorem mulAperiodicMaxFreeCard_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    mulAperiodicMaxFreeCard G₁ = mulAperiodicMaxFreeCard G₂ := by
  simp only [mulAperiodicMaxFreeCard_def]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, ⟨hmax, haper⟩, rfl⟩
    refine ⟨e '' A, ⟨e.isMaximalMulFree_image_iff.mpr hmax,
      e.isMulAperiodic_image_iff.mpr haper⟩, ?_⟩
    exact Set.ncard_image_of_injective A e.injective
  · rintro ⟨B, ⟨hmax, haper⟩, rfl⟩
    refine ⟨e.symm '' B, ⟨e.symm.isMaximalMulFree_image_iff.mpr hmax,
      e.symm.isMulAperiodic_image_iff.mpr haper⟩, ?_⟩
    exact Set.ncard_image_of_injective B e.symm.injective

end MulEquiv

/-! ### 3. Sumset pigeonhole covering and Kneser disjoint-sumset coset confinement -/

namespace Finset

section Pigeonhole

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-- Non-abelian sumset pigeonhole: if `#A + #B > Fintype.card G` in a finite group `G`, then every
element `g : G` belongs to `A * B`. -/
@[to_additive
/-- Non-abelian sumset pigeonhole: if `#A + #B > Fintype.card G` in a finite additive group `G`,
then every element `g : G` belongs to `A + B`. -/]
theorem mem_mul_of_card_add_card_gt (h : Fintype.card G < #A + #B) (g : G) :
    g ∈ A * B := by
  let T : Finset G := g • B⁻¹
  have hT_card : #T = #B := by rw [card_smul_finset, card_inv]
  have hinter : (A ∩ T).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A T := disjoint_iff_inter_eq_empty.mpr hempty
    have hle : #(A ∪ T) ≤ Fintype.card G := card_le_univ (A ∪ T)
    rw [card_union_of_disjoint hdisj, hT_card] at hle
    omega
  obtain ⟨a, ha⟩ := hinter
  obtain ⟨haA, haT⟩ := mem_inter.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp haT
  obtain ⟨b, hb, rfl⟩ := mem_inv.mp hy
  exact mem_mul.mpr ⟨g • b⁻¹, haA, b, hb, by simp only [smul_eq_mul, inv_mul_cancel_right]⟩

/-- Non-abelian sumset pigeonhole covering: if `#A + #B > Fintype.card G` in a finite group `G`,
then `A * B = Finset.univ`. -/
@[to_additive
/-- Non-abelian sumset pigeonhole covering: if `#A + #B > Fintype.card G` in a finite additive
group `G`, then `A + B = Finset.univ`. -/]
theorem mul_eq_univ_of_card_add_card_gt (h : Fintype.card G < #A + #B) :
    A * B = Finset.univ :=
  eq_univ_iff_forall.mpr (mem_mul_of_card_add_card_gt h)

end Pigeonhole

section KneserConfinement

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

@[to_additive]
private lemma mul_univ_eq_univ_of_nonempty {S : Finset G} (hS : S.Nonempty) :
    S * (Finset.univ : Finset G) = Finset.univ := by
  obtain ⟨s₀, hs₀⟩ := hS
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  exact mem_mul.mpr ⟨s₀, hs₀, s₀⁻¹ * x, mem_univ _, mul_inv_cancel_left s₀ x⟩

/-- **Reiher's Kneser disjoint-sumset coset-confinement lemma (`Finset` form)**: let `A, B, C` be
finite subsets of a finite commutative group `G` such that `Disjoint (A * B) C`,
`2 * Fintype.card G < 2 * #A + 2 * #B + #C`, and `C.Nonempty`. Then there exist a subgroup
`H ≤ G` and its finset carrier `K` such that `#(A * K) + #(B * K) = Fintype.card G` and `C` is
contained in a single coset `g • K` of `K`. -/
@[to_additive
/-- **Reiher's Kneser disjoint-sumset coset-confinement lemma (`Finset` additive form)**: let
`A, B, C` be finite subsets of a finite additive commutative group `G` such that
`Disjoint (A + B) C`, `2 * Fintype.card G < 2 * #A + 2 * #B + #C`, and `C.Nonempty`. Then there
exist an additive subgroup `H ≤ G` and its finset carrier `K` such that
`#(A + K) + #(B + K) = Fintype.card G` and `C` is contained in a single coset `g +ᵥ K` of `K`. -/]
theorem exists_subgroup_card_mul_eq_card_and_subset_coset {A B C : Finset G}
    (hdisj : Disjoint (A * B) C) (hcard : 2 * Fintype.card G < 2 * #A + 2 * #B + #C)
    (hC : C.Nonempty) :
    ∃ (H : Subgroup G) (K : Finset G),
      (∀ g, g ∈ K ↔ g ∈ H) ∧ #(A * K) + #(B * K) = Fintype.card G ∧ ∃ g : G, C ⊆ g • K := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · classical
      have hAB : (A * B).Nonempty := hA.mul hB
      let H : Subgroup G := MulAction.stabilizer G (A * B)
      let K : Finset G := (A * B).mulStabilizer
      have hmem : ∀ g, g ∈ K ↔ g ∈ H := fun _ ↦ mem_mulStabilizer_iff_mem_stabilizer hAB
      have h1K : (1 : G) ∈ K := one_mem_mulStabilizer hAB
      have hK_pos : 0 < #K := card_mulStabilizer_pos hAB
      have hdisj_CK : Disjoint (A * B) (C * K) := by
        refine disjoint_left.mpr fun z hzAB hzCK ↦ ?_
        obtain ⟨c, hcC, k, hkK, rfl⟩ := mem_mul.mp hzCK
        have hk_inv : k⁻¹ ∈ K := inv_mem_mulStabilizer hAB hkK
        have hc_in : c ∈ (A * B) * K :=
          mem_mul.mpr ⟨c * k, hzAB, k⁻¹, hk_inv, mul_inv_cancel_right c k⟩
        rw [mul_mulStabilizer_eq_self hAB] at hc_in
        exact disjoint_left.mp hdisj hc_in hcC
      have hAB_CK_le : #(A * B) + #(C * K) ≤ Fintype.card G := by
        rw [← card_union_of_disjoint hdisj_CK]
        exact card_le_univ _
      have hkneser : #(A * K) + #(B * K) ≤ #(A * B) + #K := card_mul_stabilizer_add_le hA hB
      have h3106 : #(A * K) + #(B * K) + #(C * K) ≤ Fintype.card G + #K := by omega
      obtain ⟨c₀, hc₀⟩ := hC
      have hc₀K_sub : c₀ • K ⊆ C * K := fun z hz ↦ by
        obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
        exact mul_mem_mul hc₀ hk
      have hK_le_CK : #K ≤ #(C * K) := by
        calc #K = #(c₀ • K) := (card_smul_finset c₀ K).symm
          _ ≤ #(C * K) := card_le_card hc₀K_sub
      have h3109 : #(A * K) + #(B * K) ≤ Fintype.card G := by omega
      have hA_le : #A ≤ #(A * K) :=
        card_le_card fun a ha ↦ mem_mul.mpr ⟨a, ha, 1, h1K, mul_one a⟩
      have hB_le : #B ≤ #(B * K) :=
        card_le_card fun b hb ↦ mem_mul.mpr ⟨b, hb, 1, h1K, mul_one b⟩
      have hC_le : #C ≤ #(C * K) :=
        card_le_card fun c hc ↦ mem_mul.mpr ⟨c, hc, 1, h1K, mul_one c⟩
      have hgt : Fintype.card G < #(A * K) + #(B * K) + #K := by omega
      let π := QuotientGroup.mk' H
      have hAK_div : #(A * K) = #(A.image π) * #K :=
        card_mul_subgroup_eq_card_image_mul_card H hmem A
      have hBK_div : #(B * K) = #(B.image π) * #K :=
        card_mul_subgroup_eq_card_image_mul_card H hmem B
      have hunivK : (Finset.univ : Finset G) * K = Finset.univ :=
        eq_univ_iff_forall.mpr fun x ↦ mem_mul.mpr ⟨x, mem_univ x, 1, h1K, mul_one x⟩
      have hG_div : Fintype.card G = #((Finset.univ : Finset G).image π) * #K := by
        have h := card_mul_subgroup_eq_card_image_mul_card H hmem (Finset.univ : Finset G)
        rwa [hunivK, card_univ] at h
      have hq_le : #(A.image π) + #(B.image π) ≤ #((Finset.univ : Finset G).image π) := by
        have h1 : (#(A.image π) + #(B.image π)) * #K ≤
            #((Finset.univ : Finset G).image π) * #K := by
          rw [add_mul, ← hAK_div, ← hBK_div, ← hG_div]
          exact h3109
        exact Nat.le_of_mul_le_mul_right h1 hK_pos
      have hq_lt : #((Finset.univ : Finset G).image π) <
          #(A.image π) + #(B.image π) + 1 := by
        have h1 : #((Finset.univ : Finset G).image π) * #K <
            (#(A.image π) + #(B.image π) + 1) * #K := by
          rw [add_mul, add_mul, one_mul, ← hAK_div, ← hBK_div, ← hG_div]
          exact hgt
        exact (Nat.mul_lt_mul_right hK_pos).mp h1
      have hq_eq : #(A.image π) + #(B.image π) = #((Finset.univ : Finset G).image π) := by omega
      have hsum_eq : #(A * K) + #(B * K) = Fintype.card G := by
        rw [hAK_div, hBK_div, hG_div, ← add_mul, hq_eq]
      have hCK_le_K : #(C * K) ≤ #K := by omega
      have hc₀K_eq : c₀ • K = C * K :=
        eq_of_subset_of_card_le hc₀K_sub (hCK_le_K.trans_eq (card_smul_finset c₀ K).symm)
      refine ⟨H, K, hmem, hsum_eq, c₀, ?_⟩
      rw [hc₀K_eq]
      exact fun c hc ↦ mem_mul.mpr ⟨c, hc, 1, h1K, mul_one c⟩
    · rw [not_nonempty_iff_eq_empty] at hB
      subst hB
      refine ⟨⊤, Finset.univ, fun _ ↦ by simp, ?_, 1, by simp⟩
      rw [mul_univ_eq_univ_of_nonempty hA, empty_mul, card_empty, add_zero, card_univ]
  · rw [not_nonempty_iff_eq_empty] at hA
    subst hA
    by_cases hB : B.Nonempty
    · refine ⟨⊤, Finset.univ, fun _ ↦ by simp, ?_, 1, by simp⟩
      rw [empty_mul, mul_univ_eq_univ_of_nonempty hB, card_empty, zero_add, card_univ]
    · rw [not_nonempty_iff_eq_empty] at hB
      subst hB
      have hC_le : #C ≤ Fintype.card G := card_le_univ C
      simp only [card_empty, mul_zero, zero_add] at hcard
      omega

end KneserConfinement

end Finset

namespace Set

section PigeonholeAndConfinement

/-- Non-abelian sumset pigeonhole covering (`Set` / `Nat.card` form): if
`Nat.card G < A.ncard + B.ncard` in a finite group `G`, then `A * B = Set.univ`. -/
@[to_additive
/-- Non-abelian sumset pigeonhole covering (`Set` / `Nat.card` additive form): if
`Nat.card G < A.ncard + B.ncard` in a finite additive group `G`, then `A + B = Set.univ`. -/]
theorem mul_eq_univ_of_ncard_add_ncard_gt {G : Type*} [Group G] [Finite G] {A B : Set G}
    (h : Nat.card G < A.ncard + B.ncard) :
    A * B = Set.univ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card' A, Set.ncard_eq_toFinset_card' B] at h
  have hfin := Finset.mul_eq_univ_of_card_add_card_gt h
  have hcoe := congrArg (fun s : Finset G ↦ (s : Set G)) hfin
  simpa only [Finset.coe_mul, Set.coe_toFinset, Finset.coe_univ] using hcoe

/-- **Reiher's Kneser disjoint-sumset coset-confinement lemma (`Set` / `Nat.card` form)**: let
`A, B, C` be subsets of a finite commutative group `G` such that `Disjoint (A * B) C`,
`2 * Nat.card G < 2 * A.ncard + 2 * B.ncard + C.ncard`, and `C.Nonempty`. Then there exists a
subgroup `K ≤ G` such that `(A * (K : Set G)).ncard + (B * (K : Set G)).ncard = Nat.card G` and
`C` is contained in a single coset `g • (K : Set G)` of `K`. -/
@[to_additive
/-- **Reiher's Kneser disjoint-sumset coset-confinement lemma (`Set` / `Nat.card` additive form)**:
let `A, B, C` be subsets of a finite additive commutative group `G` such that `Disjoint (A + B) C`,
`2 * Nat.card G < 2 * A.ncard + 2 * B.ncard + C.ncard`, and `C.Nonempty`. Then there exists an
additive subgroup `K ≤ G` such that
`(A + (K : Set G)).ncard + (B + (K : Set G)).ncard = Nat.card G` and `C` is contained in a single
coset `g +ᵥ (K : Set G)` of `K`. -/]
theorem exists_subgroup_ncard_mul_eq_and_subset_smul {G : Type*} [CommGroup G] [Finite G]
    {A B C : Set G} (hdisj : Disjoint (A * B) C)
    (hcard : 2 * Nat.card G < 2 * A.ncard + 2 * B.ncard + C.ncard) (hC : C.Nonempty) :
    ∃ K : Subgroup G,
      (A * (K : Set G)).ncard + (B * (K : Set G)).ncard = Nat.card G ∧
        ∃ g : G, C ⊆ g • (K : Set G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hdisj_fin : Disjoint (A.toFinset * B.toFinset) C.toFinset := by
    rw [← Finset.disjoint_coe, Finset.coe_mul, Set.coe_toFinset, Set.coe_toFinset,
      Set.coe_toFinset]
    exact hdisj
  have hcard_fin : 2 * Fintype.card G < 2 * #A.toFinset + 2 * #B.toFinset + #C.toFinset := by
    rwa [← Nat.card_eq_fintype_card, ← Set.ncard_eq_toFinset_card' A,
      ← Set.ncard_eq_toFinset_card' B, ← Set.ncard_eq_toFinset_card' C]
  have hC_fin : C.toFinset.Nonempty := Set.toFinset_nonempty.mpr hC
  obtain ⟨H, Kf, hKf, hsum, g, hg⟩ :=
    Finset.exists_subgroup_card_mul_eq_card_and_subset_coset hdisj_fin hcard_fin hC_fin
  have hKf_coe : (Kf : Set G) = (H : Set G) := Set.ext hKf
  refine ⟨H, ?_, g, ?_⟩
  · have hAK : A * (H : Set G) = ((A.toFinset * Kf : Finset G) : Set G) := by
      rw [Finset.coe_mul, Set.coe_toFinset, hKf_coe]
    have hBK : B * (H : Set G) = ((B.toFinset * Kf : Finset G) : Set G) := by
      rw [Finset.coe_mul, Set.coe_toFinset, hKf_coe]
    rw [hAK, hBK, Set.ncard_coe_finset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    exact hsum
  · have hsub := Finset.coe_subset.mpr hg
    rwa [Set.coe_toFinset, Finset.coe_smul_finset, hKf_coe] at hsub

end PigeonholeAndConfinement

end Set

/-! ### 4. Concrete witnesses and binary periodicity on `Fin 2 → ZMod 2` -/

namespace Set

/-- In any `ZMod 2`-module `V`, every pair `{a, b}` of nonzero vectors is sum-free. -/
theorem isSumFree_pair_of_module_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.IsSumFree ({a, b} : Set V) := by
  have htwo : ∀ v : V, v + v = 0 := fun v ↦ by
    have h := two_smul (ZMod 2) v
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul] at h
    exact h.symm
  intro x hx y hy hxy
  rcases mem_insert_iff.mp hx with hxa | hxb
  · rcases mem_insert_iff.mp hy with hya | hyb
    · rw [hxa, hya, htwo a] at hxy
      rcases mem_insert_iff.mp hxy with h0 | h0
      · exact ha h0.symm
      · exact hb (mem_singleton_iff.mp h0).symm
    · rw [hxa, mem_singleton_iff.mp hyb] at hxy
      rcases mem_insert_iff.mp hxy with hsum | hsum
      · exact hb (add_eq_left.mp hsum)
      · exact ha (add_eq_right.mp (mem_singleton_iff.mp hsum))
  · rcases mem_insert_iff.mp hy with hya | hyb
    · rw [mem_singleton_iff.mp hxb, hya] at hxy
      rcases mem_insert_iff.mp hxy with hsum | hsum
      · exact hb (add_eq_right.mp hsum)
      · exact ha (add_eq_left.mp (mem_singleton_iff.mp hsum))
    · rw [mem_singleton_iff.mp hxb, mem_singleton_iff.mp hyb, htwo b] at hxy
      rcases mem_insert_iff.mp hxy with h0 | h0
      · exact ha h0.symm
      · exact hb (mem_singleton_iff.mp h0).symm

/-- **Davydov–Tombak binary periodicity on `(ℤ/2ℤ)²`**: every maximal sum-free subset of
`Fin 2 → ZMod 2` is periodic (`¬ A.IsAddAperiodic`). -/
theorem not_isAddAperiodic_of_isMaximalSumFree_fin_two_zmod_two
    {A : Set (Fin 2 → ZMod 2)} (hmax : A.IsMaximalSumFree) :
    ¬ A.IsAddAperiodic := by
  classical
  let V := Fin 2 → ZMod 2
  have hcardV : Fintype.card V = 4 := by decide
  have hne : A.Nonempty := hmax.nonempty
  have h0 : (0 : V) ∉ A := hmax.zero_notMem
  have hfin_sf : Set.IsSumFree ((A.toFinset : Finset V) : Set V) := by
    simpa only [Set.coe_toFinset] using hmax.isSumFree
  have hle : 2 * #A.toFinset ≤ Fintype.card V :=
    Finset.two_mul_card_le_card_of_isSumFree hfin_sf
  have hpos : 0 < #A.toFinset := Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hne)
  have hne_one : #A.toFinset ≠ 1 := by
    intro h1
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    have ha_set : A = {a} := by
      have h := congrArg (fun s : Finset V ↦ (s : Set V)) ha_eq
      simpa only [Set.coe_toFinset, Finset.coe_singleton] using h
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha_set ▸ Set.mem_singleton a)
    have hex : ∃ b : V, b ≠ 0 ∧ b ≠ a := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {0, a} := fun b _ ↦ by
        by_cases hb0 : b = 0
        · exact Finset.mem_insert.mpr (Or.inl hb0)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hall b hb0)))
      have hcard_le : Fintype.card V ≤ #({0, a} : Finset V) := Finset.card_le_card hsub
      have hpair : #({0, a} : Finset V) ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨b, hb0, hba⟩ := hex
    have hpair_sf : Set.IsSumFree ({a, b} : Set V) :=
      isSumFree_pair_of_module_zmod_two ha0 hb0
    have hsub : A ⊆ ({a, b} : Set V) := by
      rw [ha_set]
      exact Set.singleton_subset_iff.mpr (Set.mem_insert a {b})
    have heq := hmax.eq_of_subset hpair_sf hsub
    have hb_in : b ∈ ({a} : Set V) := ha_set ▸ heq.symm ▸ Set.mem_insert_of_mem a rfl
    exact hba (Set.mem_singleton_iff.mp hb_in)
  have htwo_mul : 2 * #A.toFinset = Fintype.card V := by omega
  obtain ⟨H, hH_idx, hA_compl⟩ :=
    (Finset.isSumFree_and_two_mul_card_eq_card_iff (A := A.toFinset)).mp ⟨hfin_sf, htwo_mul⟩
  rw [Set.coe_toFinset] at hA_compl
  rw [hA_compl, AddSubgroup.isAddAperiodic_compl_iff]
  intro hbot
  have hidx := H.card_mul_index
  have hbot_card : Nat.card (⊥ : AddSubgroup V) = 1 := AddSubgroup.card_eq_one.mpr rfl
  have hcardV_nat : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; exact hcardV
  rw [hH_idx, hbot, hbot_card, hcardV_nat] at hidx
  omega

end Set

namespace ZMod

/-- Positive nontrivial witness on `ZMod 2`: `{(1 : ZMod 2)}` is maximal sum-free. -/
theorem isMaximalSumFree_singleton_one_two :
    Nontrivial (ZMod 2) ∧ Set.IsMaximalSumFree ({(1 : ZMod 2)} : Set (ZMod 2)) := by
  refine ⟨inferInstance, ?_⟩
  rw [← Finset.coe_singleton]
  decide

/-- Positive nontrivial witness on `ZMod 3`: `{(1 : ZMod 3)}` is maximal sum-free. -/
theorem isMaximalSumFree_singleton_one_three :
    Nontrivial (ZMod 3) ∧ Set.IsMaximalSumFree ({(1 : ZMod 3)} : Set (ZMod 3)) := by
  refine ⟨inferInstance, ?_⟩
  rw [← Finset.coe_singleton]
  decide

/-- Positive nontrivial witness on `ZMod 3`: `{(1 : ZMod 3)}` is additively aperiodic. -/
theorem isAddAperiodic_singleton_one_three :
    Nontrivial (ZMod 3) ∧ Set.IsAddAperiodic ({(1 : ZMod 3)} : Set (ZMod 3)) :=
  ⟨inferInstance, Set.isAddAperiodic_singleton 1⟩

/-- Negative nontrivial witness on `ZMod 3`: `{(0 : ZMod 3)}` is not maximal sum-free. -/
theorem not_isMaximalSumFree_singleton_zero_three :
    Nontrivial (ZMod 3) ∧ ¬ Set.IsMaximalSumFree ({(0 : ZMod 3)} : Set (ZMod 3)) := by
  refine ⟨inferInstance, fun hmax ↦ ?_⟩
  exact hmax.zero_notMem (Set.mem_singleton 0)

/-- Non-tautology witness on `ZMod 5`: `{(1 : ZMod 5)}` is nonempty and sum-free yet not maximal
sum-free (since `{1, 4}` is sum-free in `ZMod 5`). -/
theorem isSumFree_and_not_isMaximalSumFree_singleton_one_five :
    Nontrivial (ZMod 5) ∧ Set.IsSumFree ({(1 : ZMod 5)} : Set (ZMod 5)) ∧
      ¬ Set.IsMaximalSumFree ({(1 : ZMod 5)} : Set (ZMod 5)) := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, ?_, ?_⟩
  · rw [← Finset.coe_singleton]
    decide
  · rw [← Finset.coe_singleton]
    decide

/-- Exact evaluation `t(ℤ/2ℤ) = 1`: `aperiodicMaxSumFreeCard (ZMod 2) = 1`. -/
theorem aperiodicMaxSumFreeCard_two : aperiodicMaxSumFreeCard (ZMod 2) = 1 := by
  have hle : 2 * aperiodicMaxSumFreeCard (ZMod 2) ≤ 2 := by
    simpa using two_mul_aperiodicMaxSumFreeCard_le_card (ZMod 2)
  have hge : 1 ≤ aperiodicMaxSumFreeCard (ZMod 2) := by
    have h := le_aperiodicMaxSumFreeCard isMaximalSumFree_singleton_one_two.2
      (Set.isAddAperiodic_singleton (1 : ZMod 2))
    rwa [Set.ncard_singleton] at h
  omega

/-- Exact evaluation `t(ℤ/3ℤ) = 1`: `aperiodicMaxSumFreeCard (ZMod 3) = 1`. -/
theorem aperiodicMaxSumFreeCard_three : aperiodicMaxSumFreeCard (ZMod 3) = 1 := by
  have hle : 2 * aperiodicMaxSumFreeCard (ZMod 3) ≤ 3 := by
    simpa using two_mul_aperiodicMaxSumFreeCard_le_card (ZMod 3)
  have hge : 1 ≤ aperiodicMaxSumFreeCard (ZMod 3) := by
    have h := le_aperiodicMaxSumFreeCard isMaximalSumFree_singleton_one_three.2
      (Set.isAddAperiodic_singleton (1 : ZMod 3))
    rwa [Set.ncard_singleton] at h
  omega

end ZMod

/-- Exact evaluation `t((ℤ/2ℤ)²) = 0` (Davydov–Tombak): every maximal sum-free subset of
`Fin 2 → ZMod 2` is periodic, so `aperiodicMaxSumFreeCard (Fin 2 → ZMod 2) = 0`. -/
theorem aperiodicMaxSumFreeCard_fin_two_zmod_two :
    aperiodicMaxSumFreeCard (Fin 2 → ZMod 2) = 0 :=
  aperiodicMaxSumFreeCard_eq_zero_iff.mpr fun _ ↦
    Set.not_isAddAperiodic_of_isMaximalSumFree_fin_two_zmod_two
