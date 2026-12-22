/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multivariate $k$-Submodular Functions and $k$-Subpartitions

This module develops the classical combinatorial optimization theory of $k$-subpartitions and
multivariate $k$-submodular functions under standard Lean axioms (Huber and Kolmogorov, 2012;
Ward and Živný, 2016; Ohsaka and Yoshida, 2015):

* **Canonical $k$-subpartition carrier (`Optimization.KSubpartition`)**: componentwise partial order
  with bottom `⊥` and meet `⊓`, support `KSubpartition.supp`, conflict-free join
  `KSubpartition.sqcup`, element/coordinate erasure (`KSubpartition.eraseElem`,
  `KSubpartition.eraseAt`), coordinate assignment `KSubpartition.assign`, disjoint coordinate union
  `KSubpartition.unionAt`, relative complement `KSubpartition.complIn`, option-labeling equivalence
  `KSubpartition.equivOptionFun`, finite principal down-sets `KSubpartition.belowFinset`, the
  $k = 1$ order isomorphism `KSubpartition.finOneOrderIso`, and the indexed graph
  `KSubpartition.indexedGraph`.
* **Coordinate marginal gains and Ward–Živný characterization**: `Optimization.kMarginalGain`,
  `Optimization.IsKSubmodular`, `Optimization.IsKSupermodular`, `Optimization.IsOrthantSubmodular`,
  `Optimization.IsOrthantSupermodular`, `Optimization.IsPairwiseMonotone`,
  `Optimization.IsPairwiseAntitone`, monotonicity characterization
  `Optimization.monotone_iff_kMarginalGain_nonneg`, the Ward–Živný equivalence
  `Optimization.isKSubmodular_iff_isOrthantSubmodular_and_isPairwiseMonotone` and its dual
  `Optimization.isKSupermodular_iff_isOrthantSupermodular_and_isPairwiseAntitone` over any
  partially ordered abelian group, and `Fin 2` separation witnesses showing independence of the two
  Ward–Živný axioms.
* **Multi-coordinate exchange bounds, $k = 1$ reduction, and polymatroid lifts**: single-coordinate
  orthant telescoping `Optimization.IsOrthantSubmodular.sub_le_sum_kMarginalGain_coord`,
  multi-coordinate exchange bounds `Optimization.IsKSubmodular.sub_le_sum_kMarginalGain_of_le` and
  `Optimization.IsKSubmodular.sub_le_sum_kMarginalGain_sdiff_of_le`, $k = 1$ submodularity
  equivalences `Optimization.isKSubmodular_fin_one_iff` and
  `Optimization.isSubmodular_iff_isKSubmodular_comp_finOneOrderIso`, and the indexed-graph
  polymatroid lift `Optimization.isKSubmodular_comp_indexedGraph`.

## Main declarations

- `Optimization.KSubpartition`, `Optimization.KSubpartition.supp`,
  `Optimization.KSubpartition.sqcup`, `Optimization.KSubpartition.eraseElem`,
  `Optimization.KSubpartition.eraseAt`, `Optimization.KSubpartition.assign`,
  `Optimization.KSubpartition.unionAt`, `Optimization.KSubpartition.complIn`,
  `Optimization.KSubpartition.equivOptionFun`, `Optimization.KSubpartition.belowFinset`,
  `Optimization.KSubpartition.finOneOrderIso`, `Optimization.KSubpartition.indexedGraph`.
- `Optimization.kMarginalGain`, `Optimization.IsKSubmodular`, `Optimization.IsKSupermodular`,
  `Optimization.IsOrthantSubmodular`, `Optimization.IsOrthantSupermodular`,
  `Optimization.IsPairwiseMonotone`, `Optimization.IsPairwiseAntitone`.
- `Optimization.monotone_iff_kMarginalGain_nonneg`, `Optimization.Monotone.isPairwiseMonotone`,
  `Optimization.isKSubmodular_iff_isOrthantSubmodular_and_isPairwiseMonotone`,
  `Optimization.isKSupermodular_iff_isOrthantSupermodular_and_isPairwiseAntitone`.
- `Optimization.IsOrthantSubmodular.sub_le_sum_kMarginalGain_coord`,
  `Optimization.IsKSubmodular.sub_le_sum_kMarginalGain_of_le`,
  `Optimization.IsKSubmodular.sub_le_sum_kMarginalGain_sdiff_of_le`,
  `Optimization.isKSubmodular_fin_one_iff`,
  `Optimization.isSubmodular_iff_isKSubmodular_comp_finOneOrderIso`,
  `Optimization.isKSubmodular_comp_indexedGraph`.
- `Optimization.exists_isOrthantSubmodular_not_isKSubmodular_fin_two`,
  `Optimization.exists_monotone_not_isKSubmodular_fin_two`.

## References

* Zheyuan Lai, Michael C. H. Choi, *Information-theoretic coordinate subset and partition
  selection of multivariate Markov chains via submodular optimization*, arXiv:2503.23340 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open Function

/-! ### 1. Canonical $k$-subpartition carrier `KSubpartition k E` -/

/-- A **$k$-subpartition** of `E` is a `k`-tuple of pairwise-disjoint finite subsets of `E`. -/
@[ext]
structure KSubpartition (k : ℕ) (E : Type*) where
  /-- The `k` pairwise-disjoint finite component subsets. -/
  parts : Fin k → Finset E
  /-- Distinct coordinates are disjoint finite subsets. -/
  pairwise_disjoint : Pairwise (Disjoint on parts)

namespace KSubpartition

section BasicOrder
variable {k : ℕ} {E : Type*}

/-- Decidable equality on `KSubpartition k E` induced by its component tuple. -/
instance instDecidableEq [DecidableEq E] : DecidableEq (KSubpartition k E) :=
  fun S T ↦ decidable_of_iff (S.parts = T.parts) KSubpartition.ext_iff.symm

/-- The empty `k`-subpartition assigning `∅` to every coordinate. -/
instance instEmptyCollection : EmptyCollection (KSubpartition k E) :=
  ⟨⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.disjoint_empty_left _⟩⟩

/-- Default inhabitant `∅` of `KSubpartition k E`. -/
instance instInhabited : Inhabited (KSubpartition k E) := ⟨∅⟩

/-- Componentwise inclusion partial order `S ≤ T ↔ ∀ i, S.parts i ⊆ T.parts i`. -/
instance instPartialOrder : PartialOrder (KSubpartition k E) where
  le S T := ∀ i, S.parts i ⊆ T.parts i
  le_refl S i := Finset.Subset.refl (S.parts i)
  le_trans _ _ _ hST hTU i := (hST i).trans (hTU i)
  le_antisymm _ _ hST hTS :=
    KSubpartition.ext (funext fun i ↦ Finset.Subset.antisymm (hST i) (hTS i))

/-- Decidable componentwise order on `KSubpartition k E`. -/
instance instDecidableLE [DecidableEq E] : DecidableLE (KSubpartition k E) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Bottom element `⊥ = ∅` of `KSubpartition k E`. -/
instance instOrderBot : OrderBot (KSubpartition k E) where
  bot := ∅
  bot_le _ _ := Finset.empty_subset _

/-- Componentwise meet `(S ⊓ T).parts i = S.parts i ∩ T.parts i`. -/
instance instSemilatticeInf [DecidableEq E] : SemilatticeInf (KSubpartition k E) where
  inf S T := ⟨fun i ↦ S.parts i ∩ T.parts i, fun _ _ hij ↦
    (S.pairwise_disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left⟩
  inf_le_left _ _ _ := Finset.inter_subset_left
  inf_le_right _ _ _ := Finset.inter_subset_right
  le_inf _ _ _ h1 h2 i := Finset.subset_inter (h1 i) (h2 i)

/-- Componentwise characterization of `S ≤ T`. -/
theorem le_def {S T : KSubpartition k E} : S ≤ T ↔ ∀ i, S.parts i ⊆ T.parts i := Iff.rfl

@[simp, grind =] theorem empty_eq_bot : (∅ : KSubpartition k E) = ⊥ := rfl

@[simp, grind =] theorem bot_parts (i : Fin k) : (⊥ : KSubpartition k E).parts i = ∅ := rfl

@[simp, grind =] theorem inf_parts [DecidableEq E] (S T : KSubpartition k E) (i : Fin k) :
    (S ⊓ T).parts i = S.parts i ∩ T.parts i := rfl

/-- Distinct component subsets of a `k`-subpartition are disjoint. -/
theorem disjoint_parts_of_ne (S : KSubpartition k E) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (S.parts i) (S.parts j) := S.pairwise_disjoint hij

/-- An element in `S.parts i` cannot belong to `S.parts j` for `j ≠ i`. -/
theorem notMem_parts_of_mem_of_ne {S : KSubpartition k E} {i j : Fin k} {e : E}
    (hij : i ≠ j) (he : e ∈ S.parts i) : e ∉ S.parts j :=
  Finset.disjoint_left.mp (S.disjoint_parts_of_ne hij) he

/-- At most one coordinate of `S` can contain a given element `e`. -/
theorem eq_of_mem_parts {S : KSubpartition k E} {i j : Fin k} {e : E}
    (hi : e ∈ S.parts i) (hj : e ∈ S.parts j) : i = j := by
  by_contra hij; exact S.notMem_parts_of_mem_of_ne hij hi hj
end BasicOrder

section Operations
variable {k : ℕ} {E : Type*} [DecidableEq E]

/-- The **support** `⋃ᵢ S.parts i` of a `k`-subpartition `S`. -/
def supp (S : KSubpartition k E) : Finset E := Finset.univ.biUnion S.parts

theorem supp_def (S : KSubpartition k E) : S.supp = Finset.univ.biUnion S.parts := rfl

/-- Membership characterization for `KSubpartition.supp`. -/
@[simp, grind =] theorem mem_supp_iff {S : KSubpartition k E} {e : E} :
    e ∈ S.supp ↔ ∃ i, e ∈ S.parts i := by simp [supp]

@[simp, grind =] theorem supp_bot : (⊥ : KSubpartition k E).supp = ∅ := by ext e; simp

/-- Every coordinate subset `S.parts i` is contained in `S.supp`. -/
theorem subset_supp (S : KSubpartition k E) (i : Fin k) : S.parts i ⊆ S.supp :=
  fun _ he ↦ mem_supp_iff.mpr ⟨i, he⟩

/-- Support is monotone with respect to `≤`. -/
theorem supp_mono {S T : KSubpartition k E} (hST : S ≤ T) : S.supp ⊆ T.supp :=
  fun _ he ↦ let ⟨i, hi⟩ := mem_supp_iff.mp he; mem_supp_iff.mpr ⟨i, hST i hi⟩

/-- `S.supp.card` equals `∑ i, (S.parts i).card` by pairwise disjointness of the parts. -/
theorem card_supp (S : KSubpartition k E) : S.supp.card = ∑ i : Fin k, (S.parts i).card :=
  Finset.card_biUnion fun _ _ _ _ hij ↦ S.disjoint_parts_of_ne hij

/-- If `S ≤ T` and `T.supp.card ≤ S.supp.card`, then `S = T`. -/
theorem eq_of_le_of_card_supp_le {S T : KSubpartition k E} (hST : S ≤ T)
    (hcard : T.supp.card ≤ S.supp.card) : S = T := by
  rw [card_supp, card_supp] at hcard
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin k)), (S.parts i).card = (T.parts i).card :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Finset.card_le_card (hST i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ ↦ Finset.card_le_card (hST i)) hcard)
  exact KSubpartition.ext (funext fun i ↦
    Finset.eq_of_subset_of_card_le (hST i) (heq i (Finset.mem_univ i)).ge)

/-- If `S ≤ V` and `e ∈ V.parts i \ S.parts i`, then `e ∉ S.supp`. -/
theorem notMem_supp_of_le_of_mem_sdiff {S V : KSubpartition k E} (hSV : S ≤ V) {i : Fin k}
    {e : E} (he : e ∈ V.parts i \ S.parts i) : e ∉ S.supp := by
  rw [Finset.mem_sdiff] at he; rw [mem_supp_iff]; rintro ⟨j, hj⟩
  exact if hji : j = i then he.2 (hji ▸ hj) else
    V.notMem_parts_of_mem_of_ne (Ne.symm hji) he.1 (hSV j hj)

/-- The **conflict-free join** `S.sqcup T` on `KSubpartition k E`, discarding elements assigned to
distinct coordinates by `S` and `T`. -/
def sqcup (S T : KSubpartition k E) : KSubpartition k E where
  parts i := (S.parts i ∪ T.parts i) \
    (Finset.univ.erase i).biUnion (fun j ↦ S.parts j ∪ T.parts j)
  pairwise_disjoint i j hij := by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro e hi hj_mem
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hi; rw [Finset.mem_sdiff] at hj_mem
    exact hi.2 ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, hj_mem.1⟩

theorem sqcup_parts (S T : KSubpartition k E) (i : Fin k) :
    (S.sqcup T).parts i = (S.parts i ∪ T.parts i) \
      (Finset.univ.erase i).biUnion (fun j ↦ S.parts j ∪ T.parts j) := rfl

theorem mem_sqcup_parts_iff {S T : KSubpartition k E} {i : Fin k} {e : E} :
    e ∈ (S.sqcup T).parts i ↔
      (e ∈ S.parts i ∨ e ∈ T.parts i) ∧ ∀ j, j ≠ i → e ∉ S.parts j ∧ e ∉ T.parts j := by
  simp [sqcup_parts, not_or]

/-- `KSubpartition.sqcup` is commutative. -/
theorem sqcup_comm (S T : KSubpartition k E) : S.sqcup T = T.sqcup S := by
  ext i e; simp [mem_sqcup_parts_iff, or_comm, and_comm]

@[simp, grind =] theorem sqcup_self (S : KSubpartition k E) : S.sqcup S = S := by
  ext i e; simp only [mem_sqcup_parts_iff, or_self, and_self]
  exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, fun j hji ↦ S.notMem_parts_of_mem_of_ne hji.symm hi⟩⟩

@[simp, grind =] theorem bot_sqcup (S : KSubpartition k E) :
    (⊥ : KSubpartition k E).sqcup S = S := by
  ext i e; simp only [mem_sqcup_parts_iff, bot_parts, Finset.notMem_empty, false_or,
    not_false_eq_true, true_and]
  exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, fun j hji ↦ S.notMem_parts_of_mem_of_ne hji.symm hi⟩⟩

@[simp, grind =] theorem sqcup_bot (S : KSubpartition k E) : S.sqcup ⊥ = S := by
  rw [sqcup_comm, bot_sqcup]

/-- Without cross-coordinate conflicts, `(S.sqcup T).parts i = S.parts i ∪ T.parts i`. -/
theorem sqcup_parts_of_disjoint {S T : KSubpartition k E}
    (hdisj : ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (S.parts i) (T.parts j)) (i : Fin k) :
    (S.sqcup T).parts i = S.parts i ∪ T.parts i := by
  ext e; rw [mem_sqcup_parts_iff, Finset.mem_union]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hji ↦ ?_⟩⟩
  rcases h with hS | hT
  · exact ⟨S.notMem_parts_of_mem_of_ne hji.symm hS, Finset.disjoint_left.mp (hdisj hji.symm) hS⟩
  · exact ⟨Finset.disjoint_right.mp (hdisj hji) hT, T.notMem_parts_of_mem_of_ne hji.symm hT⟩

/-- When `S, T ≤ V`, `(S.sqcup T).parts i = S.parts i ∪ T.parts i`. -/
theorem sqcup_parts_of_le {S T V : KSubpartition k E} (hS : S ≤ V) (hT : T ≤ V) (i : Fin k) :
    (S.sqcup T).parts i = S.parts i ∪ T.parts i :=
  sqcup_parts_of_disjoint (fun _ _ hij ↦ (V.disjoint_parts_of_ne hij).mono (hS _) (hT _)) i

/-- When `S, T ≤ V`, `S.sqcup T ≤ V`. -/
theorem sqcup_le_of_le {S T V : KSubpartition k E} (hS : S ≤ V) (hT : T ≤ V) :
    S.sqcup T ≤ V := fun i ↦ by
  rw [sqcup_parts_of_le hS hT i]; exact Finset.union_subset (hS i) (hT i)

/-- Support of `S.sqcup T` is contained in `S.supp ∪ T.supp`. -/
theorem supp_sqcup_subset (S T : KSubpartition k E) : (S.sqcup T).supp ⊆ S.supp ∪ T.supp := by
  intro e he; rcases mem_supp_iff.mp he with ⟨i, hi⟩
  exact (mem_sqcup_parts_iff.mp hi).1.elim
    (fun hS ↦ Finset.mem_union_left _ (S.subset_supp i hS))
    (fun hT ↦ Finset.mem_union_right _ (T.subset_supp i hT))

/-- Erase an element `e` from every coordinate of `S`. -/
def eraseElem (S : KSubpartition k E) (e : E) : KSubpartition k E where
  parts i := (S.parts i).erase e
  pairwise_disjoint _ _ hij :=
    (S.disjoint_parts_of_ne hij).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)

@[simp, grind =] theorem eraseElem_parts (S : KSubpartition k E) (e : E) (i : Fin k) :
    (S.eraseElem e).parts i = (S.parts i).erase e := rfl

/-- Erasing `e` from every coordinate produces a smaller `k`-subpartition. -/
theorem eraseElem_le (S : KSubpartition k E) (e : E) : S.eraseElem e ≤ S :=
  fun _ ↦ Finset.erase_subset _ _

@[simp, grind =] theorem supp_eraseElem (S : KSubpartition k E) (e : E) :
    (S.eraseElem e).supp = S.supp.erase e := by ext x; simp

/-- Erase `e` strictly from the `i`-th coordinate of `S`. -/
def eraseAt (S : KSubpartition k E) (i : Fin k) (e : E) : KSubpartition k E where
  parts j := if j = i then (S.parts j).erase e else S.parts j
  pairwise_disjoint _ _ hj := by
    refine (S.disjoint_parts_of_ne hj).mono ?_ ?_ <;>
      (dsimp only; split_ifs <;> [exact Finset.erase_subset _ _; exact Finset.Subset.refl _])

theorem eraseAt_parts (S : KSubpartition k E) (i : Fin k) (e : E) (j : Fin k) :
    (S.eraseAt i e).parts j = if j = i then (S.parts j).erase e else S.parts j := rfl

@[simp, grind =] theorem eraseAt_parts_self (S : KSubpartition k E) (i : Fin k) (e : E) :
    (S.eraseAt i e).parts i = (S.parts i).erase e := by simp [eraseAt]

@[simp, grind =] theorem eraseAt_parts_ne (S : KSubpartition k E) {i j : Fin k} (e : E)
    (hj : j ≠ i) : (S.eraseAt i e).parts j = S.parts j := by simp [eraseAt, hj]

/-- Erasing `e` at coordinate `i` produces a smaller `k`-subpartition. -/
theorem eraseAt_le (S : KSubpartition k E) (i : Fin k) (e : E) : S.eraseAt i e ≤ S := fun j ↦ by
  rw [eraseAt_parts]; split_ifs <;> [exact Finset.erase_subset _ _; exact Finset.Subset.refl _]

/-- If `e ∈ S.parts i`, then `e ∉ (S.eraseAt i e).supp`. -/
theorem notMem_supp_eraseAt_of_mem {S : KSubpartition k E} {i : Fin k} {e : E}
    (he : e ∈ S.parts i) : e ∉ (S.eraseAt i e).supp := by
  rw [mem_supp_iff]; rintro ⟨j, hj⟩
  by_cases hji : j = i
  · rw [hji, eraseAt_parts_self] at hj; exact Finset.notMem_erase e _ hj
  · rw [eraseAt_parts_ne _ _ hji] at hj
    exact S.notMem_parts_of_mem_of_ne (Ne.symm hji) he hj

/-- **Coordinate assignment** `S.assign i e`, inserting `e` into `S.parts i` and erasing `e` from
`S.parts j` for all `j ≠ i`. -/
def assign (S : KSubpartition k E) (i : Fin k) (e : E) : KSubpartition k E where
  parts j := if j = i then insert e (S.parts j) else (S.parts j).erase e
  pairwise_disjoint _ _ hj := by
    change Disjoint _ _; dsimp only; split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hj
    · exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase e _,
        (S.disjoint_parts_of_ne hj).mono_right (Finset.erase_subset _ _)⟩
    · exact Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase e _,
        (S.disjoint_parts_of_ne hj).mono_left (Finset.erase_subset _ _)⟩
    · exact (S.disjoint_parts_of_ne hj).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)

theorem assign_parts (S : KSubpartition k E) (i : Fin k) (e : E) (j : Fin k) :
    (S.assign i e).parts j = if j = i then insert e (S.parts j) else (S.parts j).erase e := rfl

@[simp, grind =] theorem assign_parts_self (S : KSubpartition k E) (i : Fin k) (e : E) :
    (S.assign i e).parts i = insert e (S.parts i) := by simp [assign]

@[simp, grind =] theorem assign_parts_ne (S : KSubpartition k E) {i j : Fin k} (e : E)
    (hj : j ≠ i) : (S.assign i e).parts j = (S.parts j).erase e := by simp [assign, hj]

/-- When `e ∉ S.supp`, `S.assign i e` inserts `e` into `S.parts i` and leaves other parts intact. -/
theorem assign_parts_of_notMem_supp {S : KSubpartition k E} (i : Fin k) {e : E}
    (he : e ∉ S.supp) (j : Fin k) :
    (S.assign i e).parts j = if j = i then insert e (S.parts j) else S.parts j := by
  by_cases hj : j = i <;>
    simp [hj, Finset.erase_eq_of_notMem (fun h ↦ he (S.subset_supp j h))]

@[simp, grind =] theorem assign_eq_of_mem {S : KSubpartition k E} {i : Fin k} {e : E}
    (he : e ∈ S.parts i) : S.assign i e = S := by
  ext j x; by_cases hj : j = i
  · rw [hj, assign_parts_self, Finset.insert_eq_of_mem he]
  · simp [hj, Finset.erase_eq_of_notMem (S.notMem_parts_of_mem_of_ne (Ne.symm hj) he)]

/-- Re-assigning `e` to coordinate `i` after `S.eraseAt i e` recovers `S` when `e ∈ S.parts i`. -/
theorem assign_eraseAt_of_mem {S : KSubpartition k E} {i : Fin k} {e : E} (he : e ∈ S.parts i) :
    (S.eraseAt i e).assign i e = S := by
  ext j x; by_cases hj : j = i
  · rw [hj, assign_parts_self, eraseAt_parts_self, Finset.insert_erase he]
  · simp [hj, Finset.erase_eq_of_notMem (S.notMem_parts_of_mem_of_ne (Ne.symm hj) he)]

/-- When `e ∉ S.supp`, `S ≤ S.assign i e`. -/
theorem le_assign_of_notMem_supp {S : KSubpartition k E} (i : Fin k) {e : E}
    (he : e ∉ S.supp) : S ≤ S.assign i e := fun j ↦ by
  rw [assign_parts_of_notMem_supp i he j]
  split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.Subset.refl _]

/-- If `S ≤ V` and `e ∈ V.parts i`, then `S.assign i e ≤ V`. -/
theorem assign_le_of_le_of_mem {S V : KSubpartition k E} (hSV : S ≤ V) {i : Fin k} {e : E}
    (he : e ∈ V.parts i) : S.assign i e ≤ V := fun j ↦ by
  by_cases hj : j = i
  · rw [hj, assign_parts_self]; exact Finset.insert_subset he (hSV i)
  · rw [assign_parts_ne _ _ hj]; exact (Finset.erase_subset _ _).trans (hSV j)

@[simp, grind =] theorem supp_assign (S : KSubpartition k E) (i : Fin k) (e : E) :
    (S.assign i e).supp = insert e S.supp := by
  ext x; simp only [mem_supp_iff, Finset.mem_insert]
  by_cases hxe : x = e
  · subst hxe; simp only [true_or, iff_true]; exact ⟨i, by simp⟩
  · simp only [hxe, false_or]
    exact exists_congr fun j ↦ by by_cases hji : j = i <;> [rw [hji]; skip] <;> simp [hji, hxe]

/-- Support cardinality increases by `1` when assigning `e ∉ S.supp` to coordinate `i`. -/
theorem card_supp_assign_of_notMem_supp {S : KSubpartition k E} (i : Fin k) {e : E}
    (he : e ∉ S.supp) : (S.assign i e).supp.card = S.supp.card + 1 := by
  rw [supp_assign, Finset.card_insert_of_notMem he]

/-- Adjoin a finite subset `A` disjoint from `S.supp` to coordinate `j` of `S`. -/
def unionAt (S : KSubpartition k E) (j : Fin k) (A : Finset E) (hA : Disjoint A S.supp) :
    KSubpartition k E where
  parts l := if l = j then S.parts l ∪ A else S.parts l
  pairwise_disjoint l₁ l₂ hl := by
    change Disjoint _ _; dsimp only; split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hl
    · exact Finset.disjoint_union_left.mpr
        ⟨S.disjoint_parts_of_ne hl, hA.mono_right (S.subset_supp l₂)⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨S.disjoint_parts_of_ne hl, hA.symm.mono_left (S.subset_supp l₁)⟩
    · exact S.disjoint_parts_of_ne hl

theorem unionAt_parts (S : KSubpartition k E) (j : Fin k) (A : Finset E) (hA : Disjoint A S.supp)
    (l : Fin k) :
    (S.unionAt j A hA).parts l = if l = j then S.parts l ∪ A else S.parts l := rfl

@[simp, grind =] theorem unionAt_parts_self (S : KSubpartition k E) (j : Fin k) (A : Finset E)
    (hA : Disjoint A S.supp) : (S.unionAt j A hA).parts j = S.parts j ∪ A := by simp [unionAt]

@[simp, grind =] theorem unionAt_parts_ne (S : KSubpartition k E) {j l : Fin k} (A : Finset E)
    (hA : Disjoint A S.supp) (hl : l ≠ j) : (S.unionAt j A hA).parts l = S.parts l := by
  simp [unionAt, hl]

@[simp, grind =] theorem unionAt_empty (S : KSubpartition k E) (j : Fin k) :
    S.unionAt j ∅ (Finset.disjoint_empty_left _) = S := by
  ext l e; by_cases hl : l = j <;> simp [hl]

/-- Adjoining a disjoint subset `A` at coordinate `j` enlarges `S`. -/
theorem le_unionAt (S : KSubpartition k E) (j : Fin k) (A : Finset E) (hA : Disjoint A S.supp) :
    S ≤ S.unionAt j A hA := fun l ↦ by
  by_cases hl : l = j
  · rw [hl, unionAt_parts_self]; exact Finset.subset_union_left
  · rw [unionAt_parts_ne _ _ _ hl]

/-- If `S ≤ V` and `A ⊆ V.parts j` is disjoint from `S.supp`, then `S.unionAt j A hA ≤ V`. -/
theorem unionAt_le_of_le {S V : KSubpartition k E} (hSV : S ≤ V) {j : Fin k} {A : Finset E}
    (hA : Disjoint A S.supp) (hAV : A ⊆ V.parts j) : S.unionAt j A hA ≤ V := fun l ↦ by
  by_cases hl : l = j
  · rw [hl, unionAt_parts_self]; exact Finset.union_subset (hSV j) hAV
  · rw [unionAt_parts_ne _ _ _ hl]; exact hSV l

@[simp, grind =] theorem supp_unionAt (S : KSubpartition k E) (j : Fin k) (A : Finset E)
    (hA : Disjoint A S.supp) : (S.unionAt j A hA).supp = S.supp ∪ A := by
  ext e; simp only [mem_supp_iff, Finset.mem_union]
  constructor
  · rintro ⟨l, hl⟩; by_cases hlj : l = j
    · rw [hlj, unionAt_parts_self] at hl
      exact (Finset.mem_union.mp hl).imp (fun hS ↦ ⟨j, hS⟩) id
    · rw [unionAt_parts_ne _ _ _ hlj] at hl; exact Or.inl ⟨l, hl⟩
  · rintro (⟨l, hl⟩ | hAm)
    · by_cases hlj : l = j <;> [exact ⟨j, by simp [hlj ▸ hl]⟩; exact ⟨l, by simp [hlj, hl]⟩]
    · exact ⟨j, by simp [hAm]⟩

/-- Inserting a single new element in `unionAt` agrees with `assign` on `unionAt`. -/
theorem unionAt_insert (S : KSubpartition k E) (j : Fin k) {e : E} {A : Finset E}
    (heA : e ∉ A) (hins : Disjoint (insert e A) S.supp) :
    S.unionAt j (insert e A) hins =
      (S.unionAt j A
        (Finset.disjoint_of_subset_left (Finset.subset_insert e A) hins)).assign j e := by
  have heS : e ∉ S.supp := (Finset.disjoint_insert_left.mp hins).1
  have hAS : Disjoint A S.supp := (Finset.disjoint_insert_left.mp hins).2
  have he_not : e ∉ (S.unionAt j A hAS).supp := by simp [heS, heA]
  ext l x; rw [assign_parts_of_notMem_supp j he_not l]
  by_cases hlj : l = j <;> [rw [hlj]; skip] <;> simp [hlj, Finset.union_insert]

/-- **Relative complement** `V.complIn S` with `(V.complIn S).parts i = V.parts i \ S.parts i`. -/
def complIn (V S : KSubpartition k E) : KSubpartition k E where
  parts i := V.parts i \ S.parts i
  pairwise_disjoint _ _ hij :=
    (V.disjoint_parts_of_ne hij).mono Finset.sdiff_subset Finset.sdiff_subset

@[simp, grind =] theorem complIn_parts (V S : KSubpartition k E) (i : Fin k) :
    (V.complIn S).parts i = V.parts i \ S.parts i := rfl

/-- The relative complement `V.complIn S` lies below `V`. -/
theorem complIn_le (V S : KSubpartition k E) : V.complIn S ≤ V := fun _ ↦ Finset.sdiff_subset

@[simp, grind =] theorem complIn_bot (V : KSubpartition k E) : V.complIn ⊥ = V := by ext i e; simp

@[simp, grind =] theorem complIn_self (V : KSubpartition k E) : V.complIn V = ⊥ := by ext i e; simp

/-- Double relative complement inside `V` recovers `S` whenever `S ≤ V`. -/
theorem complIn_complIn_of_le {V S : KSubpartition k E} (hSV : S ≤ V) :
    V.complIn (V.complIn S) = S := by ext i e; simp [sdiff_sdiff_eq_self (hSV i)]

/-- `V.complIn` is antitone with respect to `≤`. -/
theorem complIn_anti (V : KSubpartition k E) : Antitone V.complIn :=
  fun _ _ hST i ↦ Finset.sdiff_subset_sdiff Finset.Subset.rfl (hST i)
end Operations

section FiniteEnumeration
variable {k : ℕ} {E : Type*}

private lemma find?_finRange_eq_some_iff [DecidableEq E] {S : KSubpartition k E} {e : E}
    {i : Fin k} :
    (List.finRange k).find? (fun j ↦ decide (e ∈ S.parts j)) = some i ↔ e ∈ S.parts i := by
  refine ⟨fun h ↦ by simpa using List.find?_some h, fun hi ↦ ?_⟩
  cases h : (List.finRange k).find? (fun j ↦ decide (e ∈ S.parts j)) with
  | none => have hno := List.find?_eq_none.mp h i (List.mem_finRange i); simp [hi] at hno
  | some j => rw [S.eq_of_mem_parts hi (by simpa using List.find?_some h)]

/-- Canonical bijection between `KSubpartition k E` and `E → Option (Fin k)` on finite `E`. -/
def equivOptionFun [Fintype E] [DecidableEq E] : KSubpartition k E ≃ (E → Option (Fin k)) :=
  let inv : (E → Option (Fin k)) → KSubpartition k E := fun f ↦
    ⟨fun i ↦ Finset.univ.filter (fun e ↦ f e = some i), fun i j hij ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro e hi hj_mem
      rw [Finset.mem_filter] at hi hj_mem
      exact hij (Option.some.inj (hi.2.symm.trans hj_mem.2))⟩
  { toFun S e := (List.finRange k).find? (fun i ↦ decide (e ∈ S.parts i))
    invFun := inv
    left_inv S := by ext i e; simp [inv, find?_finRange_eq_some_iff]
    right_inv f := by
      funext e
      change (List.finRange k).find? (fun i ↦ decide (e ∈ (inv f).parts i)) = f e
      cases hf : f e with
      | none =>
        rw [Option.eq_none_iff_forall_ne_some]; intro i hi
        have hmem := find?_finRange_eq_some_iff.mp hi; simp [inv, hf] at hmem
      | some i => exact find?_finRange_eq_some_iff.mpr (by simp [inv, hf])
  }

theorem equivOptionFun_apply [Fintype E] [DecidableEq E] (S : KSubpartition k E) (e : E) :
    equivOptionFun S e = (List.finRange k).find? (fun i ↦ decide (e ∈ S.parts i)) := rfl

@[simp, grind =] theorem equivOptionFun_symm_parts [Fintype E] [DecidableEq E]
    (f : E → Option (Fin k)) (i : Fin k) :
    (equivOptionFun.symm f).parts i = Finset.univ.filter (fun e ↦ f e = some i) := rfl

@[simp, grind =] theorem equivOptionFun_apply_eq_some_iff [Fintype E] [DecidableEq E]
    {S : KSubpartition k E} {e : E} {i : Fin k} :
    equivOptionFun S e = some i ↔ e ∈ S.parts i := find?_finRange_eq_some_iff

@[simp, grind =] theorem equivOptionFun_apply_eq_none_iff [Fintype E] [DecidableEq E]
    {S : KSubpartition k E} {e : E} : equivOptionFun S e = none ↔ e ∉ S.supp := by
  rw [Option.eq_none_iff_forall_ne_some, mem_supp_iff, not_exists]; simp

/-- Finite enumeration of `KSubpartition k E` when `[Fintype E] [DecidableEq E]`. -/
instance instFintype [Fintype E] [DecidableEq E] : Fintype (KSubpartition k E) :=
  Fintype.ofEquiv (E → Option (Fin k)) KSubpartition.equivOptionFun.symm

/-- On a finite ground set `E`, there are `(k + 1) ^ |E|` `k`-subpartitions. -/
theorem card_eq [Fintype E] [DecidableEq E] :
    Fintype.card (KSubpartition k E) = (k + 1) ^ Fintype.card E := by
  rw [Fintype.card_congr equivOptionFun, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    add_comm]

/-- The finite principal down-set `{S : KSubpartition k E | S ≤ V}` without `[Fintype E]`. -/
def belowFinset (V : KSubpartition k E) : Finset (KSubpartition k E) :=
  (Fintype.piFinset fun i ↦ (V.parts i).powerset).attach.map
    ⟨fun p ↦ ⟨p.val, fun i j hij ↦ (V.disjoint_parts_of_ne hij).mono
      (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp p.property i))
      (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp p.property j))⟩,
     fun _ _ h ↦ Subtype.ext (congrArg KSubpartition.parts h)⟩

@[simp, grind =] theorem mem_belowFinset_iff {V S : KSubpartition k E} :
    S ∈ V.belowFinset ↔ S ≤ V := by
  simp only [belowFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Fintype.mem_piFinset, Finset.mem_powerset]
  exact ⟨fun ⟨_, hp, hS⟩ ↦ hS ▸ hp, fun hSV ↦ ⟨S.parts, hSV, rfl⟩⟩

/-- The cardinality of `V.belowFinset` is `∏ i, 2 ^ (V.parts i).card`. -/
theorem card_belowFinset (V : KSubpartition k E) :
    V.belowFinset.card = ∏ i : Fin k, 2 ^ (V.parts i).card := by
  simp [belowFinset, Fintype.card_piFinset]

/-- Order isomorphism between `1`-subpartitions of `E` and `Finset E`. -/
def finOneOrderIso : KSubpartition 1 E ≃o Finset E where
  toFun S := S.parts 0
  invFun A := ⟨fun _ ↦ A, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  left_inv S := by ext i e; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h i ↦ by rw [Subsingleton.elim i 0]; exact h, fun h ↦ h 0⟩

theorem finOneOrderIso_apply (S : KSubpartition 1 E) : finOneOrderIso S = S.parts 0 := rfl

@[simp, grind =] theorem finOneOrderIso_symm_parts (A : Finset E) (i : Fin 1) :
    (finOneOrderIso.symm A).parts i = A := rfl

@[simp, grind =] theorem finOneOrderIso_bot : finOneOrderIso (⊥ : KSubpartition 1 E) = ∅ := rfl

@[simp, grind =] theorem finOneOrderIso_symm_empty : finOneOrderIso.symm (∅ : Finset E) = ⊥ := by
  ext i e; simp

@[simp, grind =] theorem finOneOrderIso_inf [DecidableEq E] (S T : KSubpartition 1 E) :
    finOneOrderIso (S ⊓ T) = finOneOrderIso S ∩ finOneOrderIso T := rfl

@[simp, grind =] theorem finOneOrderIso_sqcup [DecidableEq E] (S T : KSubpartition 1 E) :
    finOneOrderIso (S.sqcup T) = finOneOrderIso S ∪ finOneOrderIso T := by
  ext e; simp only [finOneOrderIso_apply, mem_sqcup_parts_iff, Finset.mem_union,
    and_iff_left_iff_imp]
  exact fun _ j hj ↦ absurd (Subsingleton.elim j 0) hj

@[grind =] theorem finOneOrderIso_symm_inter [DecidableEq E] (A B : Finset E) :
    finOneOrderIso.symm (A ∩ B) = finOneOrderIso.symm A ⊓ finOneOrderIso.symm B := by
  ext i e; simp

@[simp, grind =] theorem finOneOrderIso_symm_union [DecidableEq E] (A B : Finset E) :
    finOneOrderIso.symm (A ∪ B) = (finOneOrderIso.symm A).sqcup (finOneOrderIso.symm B) := by
  apply finOneOrderIso.injective; simp

@[simp, grind =] theorem finOneOrderIso_symm_assign [DecidableEq E] (A : Finset E) (i : Fin 1)
    (e : E) : (finOneOrderIso.symm A).assign i e = finOneOrderIso.symm (insert e A) := by
  ext j x; rw [Subsingleton.elim j i, assign_parts_self, finOneOrderIso_symm_parts,
    finOneOrderIso_symm_parts]

@[simp, grind =] theorem supp_eq_finOneOrderIso [DecidableEq E] (S : KSubpartition 1 E) :
    S.supp = finOneOrderIso S := by ext e; simp [finOneOrderIso_apply, Fin.exists_fin_one]

/-- The support of `finOneOrderIso.symm A` is `A`. -/
@[grind =] theorem supp_finOneOrderIso_symm [DecidableEq E] (A : Finset E) :
    (finOneOrderIso.symm A).supp = A := by simp

/-- The **indexed graph** `{(e, i) : E × Fin k | e ∈ S.parts i}` of a `k`-subpartition `S`. -/
def indexedGraph [DecidableEq E] (S : KSubpartition k E) : Finset (E × Fin k) :=
  Finset.univ.biUnion fun i ↦ (S.parts i).image (fun e ↦ (e, i))

theorem indexedGraph_def [DecidableEq E] (S : KSubpartition k E) :
    S.indexedGraph = Finset.univ.biUnion fun i ↦ (S.parts i).image (fun e ↦ (e, i)) := rfl

@[simp, grind =] theorem mem_indexedGraph_iff [DecidableEq E] {S : KSubpartition k E}
    {p : E × Fin k} : p ∈ S.indexedGraph ↔ p.1 ∈ S.parts p.2 := by
  rcases p with ⟨e, i⟩; simp [indexedGraph]

/-- The indexed graph of `⊥` is empty. -/
@[simp, grind =] theorem indexedGraph_bot [DecidableEq E] :
    (⊥ : KSubpartition k E).indexedGraph = ∅ := by ext p; simp

/-- Cardinality of `S.indexedGraph` equals the support cardinality `S.supp.card`. -/
theorem card_indexedGraph [DecidableEq E] (S : KSubpartition k E) :
    S.indexedGraph.card = S.supp.card := by
  rw [indexedGraph_def, card_supp, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
      (Prod.mk.inj h).1
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
    rintro ⟨_, _⟩ hi hj; simp only [Finset.mem_image] at hi hj
    rcases hi with ⟨_, _, h1⟩; rcases hj with ⟨_, _, h2⟩
    exact hij ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm)

/-- `KSubpartition.indexedGraph` is monotone with respect to `≤`. -/
theorem indexedGraph_mono [DecidableEq E] {S T : KSubpartition k E} (hST : S ≤ T) :
    S.indexedGraph ⊆ T.indexedGraph :=
  fun _ hp ↦ mem_indexedGraph_iff.mpr (hST _ (mem_indexedGraph_iff.mp hp))

@[simp, grind =] theorem indexedGraph_inf [DecidableEq E] (S T : KSubpartition k E) :
    (S ⊓ T).indexedGraph = S.indexedGraph ∩ T.indexedGraph := by ext p; simp

/-- `indexedGraph` maps conflict-free joins into set unions. -/
theorem indexedGraph_sqcup_subset [DecidableEq E] (S T : KSubpartition k E) :
    (S.sqcup T).indexedGraph ⊆ S.indexedGraph ∪ T.indexedGraph := by
  intro p hp; rw [mem_indexedGraph_iff, mem_sqcup_parts_iff] at hp
  rw [Finset.mem_union, mem_indexedGraph_iff, mem_indexedGraph_iff]; exact hp.1
end FiniteEnumeration

end KSubpartition

/-! ### 2. Coordinate marginal gains and multivariate submodularity predicates -/

section KSubmodularDefs
variable {k : ℕ} {E K : Type*} [DecidableEq E]

/-- Coordinate marginal gain `Δ_{e, i} f(S) = f (S.assign i e) - f S`. -/
def kMarginalGain [Sub K] (f : KSubpartition k E → K) (i : Fin k) (e : E)
    (S : KSubpartition k E) : K := f (S.assign i e) - f S

theorem kMarginalGain_def [Sub K] (f : KSubpartition k E → K) (i : Fin k) (e : E)
    (S : KSubpartition k E) : kMarginalGain f i e S = f (S.assign i e) - f S := rfl

@[simp, grind =] theorem kMarginalGain_of_mem [AddCommGroup K] (f : KSubpartition k E → K)
    {i : Fin k} {e : E} {S : KSubpartition k E} (he : e ∈ S.parts i) :
    kMarginalGain f i e S = 0 := by rw [kMarginalGain_def, S.assign_eq_of_mem he, sub_self]

@[simp] theorem kMarginalGain_add [AddCommGroup K] (f g : KSubpartition k E → K) (i : Fin k)
    (e : E) (S : KSubpartition k E) :
    kMarginalGain (fun T ↦ f T + g T) i e S = kMarginalGain f i e S + kMarginalGain g i e S :=
  add_sub_add_comm _ _ _ _

@[simp] theorem kMarginalGain_neg [AddCommGroup K] (f : KSubpartition k E → K) (i : Fin k)
    (e : E) (S : KSubpartition k E) :
    kMarginalGain (fun T ↦ -f T) i e S = -kMarginalGain f i e S := by
  rw [kMarginalGain_def, kMarginalGain_def]; abel

@[simp] theorem kMarginalGain_sub [AddCommGroup K] (f g : KSubpartition k E → K) (i : Fin k)
    (e : E) (S : KSubpartition k E) :
    kMarginalGain (fun T ↦ f T - g T) i e S = kMarginalGain f i e S - kMarginalGain g i e S :=
  sub_sub_sub_comm _ _ _ _

@[simp] theorem kMarginalGain_smul {R : Type*} [AddCommGroup K] [DistribSMul R K] (c : R)
    (f : KSubpartition k E → K) (i : Fin k) (e : E) (S : KSubpartition k E) :
    kMarginalGain (fun T ↦ c • f T) i e S = c • kMarginalGain f i e S := (smul_sub c _ _).symm

@[simp] theorem kMarginalGain_const [AddCommGroup K] (c : K) (i : Fin k) (e : E)
    (S : KSubpartition k E) : kMarginalGain (fun _ : KSubpartition k E ↦ c) i e S = 0 :=
  sub_self c

/-- For a coordinate modular functional `T ↦ ∑ j, ∑ x ∈ T.parts j, w j x`, the marginal gain of
assigning `e ∉ S.supp` to coordinate `i` equals `w i e`. -/
@[simp] theorem kMarginalGain_coordSum_of_notMem_supp [AddCommGroup K] (w : Fin k → E → K)
    (i : Fin k) {e : E} {S : KSubpartition k E} (he : e ∉ S.supp) :
    kMarginalGain (fun T : KSubpartition k E ↦ ∑ j : Fin k, ∑ x ∈ T.parts j, w j x) i e S =
      w i e := by
  rw [kMarginalGain_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [S.assign_parts_self, Finset.sum_insert fun h ↦ he (S.subset_supp i h), add_sub_cancel_right]
  · intro j _ hji; rw [S.assign_parts_of_notMem_supp i he j]; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A function `f : KSubpartition k E → K` is **$k$-submodular** if
`f (S ⊓ T) + f (S.sqcup T) ≤ f S + f T` for all `S` and `T`. -/
def IsKSubmodular [Add K] [LE K] (f : KSubpartition k E → K) : Prop :=
  ∀ S T, f (S ⊓ T) + f (S.sqcup T) ≤ f S + f T

theorem isKSubmodular_def [Add K] [LE K] (f : KSubpartition k E → K) :
    IsKSubmodular f ↔ ∀ S T, f (S ⊓ T) + f (S.sqcup T) ≤ f S + f T := Iff.rfl

protected theorem IsKSubmodular.apply [Add K] [LE K] {f : KSubpartition k E → K}
    (hf : IsKSubmodular f) (S T : KSubpartition k E) :
    f (S ⊓ T) + f (S.sqcup T) ≤ f S + f T := hf S T

/-- Every constant function on `KSubpartition k E` is `k`-submodular. -/
theorem isKSubmodular_const [Add K] [Preorder K] (c : K) :
    IsKSubmodular (fun _ : KSubpartition k E ↦ c) := fun _ _ ↦ le_rfl

/-- Pointwise sum of `k`-submodular functions is `k`-submodular. -/
theorem IsKSubmodular.add [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {f g : KSubpartition k E → K} (hf : IsKSubmodular f) (hg : IsKSubmodular g) :
    IsKSubmodular (fun S ↦ f S + g S) := fun S T ↦ by
  calc
    (f (S ⊓ T) + g (S ⊓ T)) + (f (S.sqcup T) + g (S.sqcup T)) =
        (f (S ⊓ T) + f (S.sqcup T)) + (g (S ⊓ T) + g (S.sqcup T)) := by ac_rfl
    _ ≤ (f S + f T) + (g S + g T) := add_le_add (hf S T) (hg S T)
    _ = (f S + g S) + (f T + g T) := by ac_rfl

/-- Nonnegative scalar multiples of `k`-submodular functions are `k`-submodular. -/
theorem IsKSubmodular.smul {R : Type*} [Zero R] [Preorder R] [AddCommMonoid K] [Preorder K]
    [DistribSMul R K] [PosSMulMono R K] {f : KSubpartition k E → K} (hf : IsKSubmodular f)
    {c : R} (hc : 0 ≤ c) : IsKSubmodular (fun S ↦ c • f S) := fun S T ↦ by
  rw [← smul_add, ← smul_add]; exact smul_le_smul_of_nonneg_left (hf S T) hc

/-- A function `f : KSubpartition k E → K` is **$k$-supermodular** if `-f` is `k`-submodular. -/
def IsKSupermodular [Neg K] [Add K] [LE K] (f : KSubpartition k E → K) : Prop :=
  IsKSubmodular (fun S ↦ -f S)

theorem isKSupermodular_def [Neg K] [Add K] [LE K] (f : KSubpartition k E → K) :
    IsKSupermodular f ↔ IsKSubmodular (fun S ↦ -f S) := Iff.rfl

/-- A function `f : KSubpartition k E → K` is **orthant submodular** if coordinate marginal gains
diminish along `S ≤ T` for elements `e ∉ T.supp`. -/
def IsOrthantSubmodular [Sub K] [LE K] (f : KSubpartition k E → K) : Prop :=
  ∀ ⦃S T : KSubpartition k E⦄, S ≤ T → ∀ (i : Fin k) ⦃e : E⦄, e ∉ T.supp →
    kMarginalGain f i e T ≤ kMarginalGain f i e S

theorem isOrthantSubmodular_def [Sub K] [LE K] (f : KSubpartition k E → K) :
    IsOrthantSubmodular f ↔ ∀ ⦃S T : KSubpartition k E⦄, S ≤ T → ∀ (i : Fin k) ⦃e : E⦄,
      e ∉ T.supp → kMarginalGain f i e T ≤ kMarginalGain f i e S := Iff.rfl

/-- A function `f : KSubpartition k E → K` is **orthant supermodular** if coordinate marginal gains
increase along `S ≤ T` for elements `e ∉ T.supp`. -/
def IsOrthantSupermodular [Sub K] [LE K] (f : KSubpartition k E → K) : Prop :=
  ∀ ⦃S T : KSubpartition k E⦄, S ≤ T → ∀ (i : Fin k) ⦃e : E⦄, e ∉ T.supp →
    kMarginalGain f i e S ≤ kMarginalGain f i e T

theorem isOrthantSupermodular_def [Sub K] [LE K] (f : KSubpartition k E → K) :
    IsOrthantSupermodular f ↔ ∀ ⦃S T : KSubpartition k E⦄, S ≤ T → ∀ (i : Fin k) ⦃e : E⦄,
      e ∉ T.supp → kMarginalGain f i e S ≤ kMarginalGain f i e T := Iff.rfl

/-- A function `f : KSubpartition k E → K` is **pairwise monotone** if the sum of marginal gains of
adding any `e ∉ S.supp` to two distinct coordinates `i ≠ j` is nonnegative. -/
def IsPairwiseMonotone [Zero K] [Add K] [Sub K] [LE K] (f : KSubpartition k E → K) : Prop :=
  ∀ (S : KSubpartition k E) ⦃i j : Fin k⦄, i ≠ j → ∀ ⦃e : E⦄, e ∉ S.supp →
    0 ≤ kMarginalGain f i e S + kMarginalGain f j e S

theorem isPairwiseMonotone_def [Zero K] [Add K] [Sub K] [LE K]
    (f : KSubpartition k E → K) :
    IsPairwiseMonotone f ↔ ∀ (S : KSubpartition k E) ⦃i j : Fin k⦄, i ≠ j → ∀ ⦃e : E⦄,
      e ∉ S.supp → 0 ≤ kMarginalGain f i e S + kMarginalGain f j e S := Iff.rfl

/-- A function `f : KSubpartition k E → K` is **pairwise antitone** if the sum of marginal gains of
adding any `e ∉ S.supp` to two distinct coordinates `i ≠ j` is nonpositive. -/
def IsPairwiseAntitone [Zero K] [Add K] [Sub K] [LE K] (f : KSubpartition k E → K) : Prop :=
  ∀ (S : KSubpartition k E) ⦃i j : Fin k⦄, i ≠ j → ∀ ⦃e : E⦄, e ∉ S.supp →
    kMarginalGain f i e S + kMarginalGain f j e S ≤ 0

theorem isPairwiseAntitone_def [Zero K] [Add K] [Sub K] [LE K]
    (f : KSubpartition k E → K) :
    IsPairwiseAntitone f ↔ ∀ (S : KSubpartition k E) ⦃i j : Fin k⦄, i ≠ j → ∀ ⦃e : E⦄,
      e ∉ S.supp → kMarginalGain f i e S + kMarginalGain f j e S ≤ 0 := Iff.rfl
end KSubmodularDefs

/-! ### 3. Monotonicity and the Ward–Živný characterization -/

section WardZivny
variable {k : ℕ} {E K : Type*} [DecidableEq E] [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K]

/-- Monotone functions on `KSubpartition k E` have nonnegative marginal gains outside `S.supp`. -/
theorem Monotone.kMarginalGain_nonneg {f : KSubpartition k E → K} (hf : Monotone f)
    {S : KSubpartition k E} (i : Fin k) {e : E} (he : e ∉ S.supp) :
    0 ≤ kMarginalGain f i e S := sub_nonneg.mpr (hf (S.le_assign_of_notMem_supp i he))

/-- A function `f : KSubpartition k E → K` into a partially ordered abelian group is monotone if
and only if all coordinate marginal gains outside `S.supp` are nonnegative. -/
theorem monotone_iff_kMarginalGain_nonneg {f : KSubpartition k E → K} :
    Monotone f ↔
      ∀ (S : KSubpartition k E) (i : Fin k) (e : E), e ∉ S.supp → 0 ≤ kMarginalGain f i e S := by
  refine ⟨fun hf S i e he ↦ Monotone.kMarginalGain_nonneg hf i he, fun h S T hST ↦ ?_⟩
  have haux : ∀ n : ℕ, ∀ A : KSubpartition k E, A ≤ T → (T.supp \ A.supp).card = n →
      f A ≤ f T := fun n ↦ by
    induction n with
    | zero =>
      intro A hAT hcard
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
      rw [KSubpartition.eq_of_le_of_card_supp_le hAT (Finset.card_le_card hsub)]
    | succ m ih =>
      intro A hAT hcard
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (T.supp \ A.supp).card)
      rw [Finset.mem_sdiff] at he; rcases KSubpartition.mem_supp_iff.mp he.1 with ⟨i, hi⟩
      have hsdiff : T.supp \ (A.assign i e).supp = (T.supp \ A.supp).erase e := by
        ext x; simp only [KSubpartition.supp_assign, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_erase]; tauto
      have hcard' : (T.supp \ (A.assign i e).supp).card = m := by
        rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr he), hcard, Nat.add_sub_cancel]
      exact (sub_nonneg.mp (h A i e he.2)).trans
        (ih (A.assign i e) (A.assign_le_of_le_of_mem hAT hi) hcard')
  exact haux (T.supp \ S.supp).card S hST rfl

/-- Every monotone function `f : KSubpartition k E → K` into a partially ordered abelian group is
pairwise monotone. -/
theorem Monotone.isPairwiseMonotone {f : KSubpartition k E → K} (hf : Monotone f) :
    IsPairwiseMonotone f :=
  fun _ _ _ _ _ he ↦
    add_nonneg (Monotone.kMarginalGain_nonneg hf _ he) (Monotone.kMarginalGain_nonneg hf _ he)

/-- Every `k`-submodular function into a partially ordered abelian group is orthant submodular. -/
theorem IsKSubmodular.isOrthantSubmodular {f : KSubpartition k E → K} (hf : IsKSubmodular f) :
    IsOrthantSubmodular f := by
  intro S T hST i e heT
  have heS : e ∉ S.supp := fun h ↦ heT (KSubpartition.supp_mono hST h)
  have hinf : S.assign i e ⊓ T = S := by
    apply KSubpartition.ext; funext j
    rw [KSubpartition.inf_parts, S.assign_parts_of_notMem_supp i heS j]
    split_ifs with hji
    · rw [hji, Finset.insert_inter_of_notMem (fun h ↦ heT (T.subset_supp i h)),
        Finset.inter_eq_left.mpr (hST i)]
    · exact Finset.inter_eq_left.mpr (hST j)
  have hjoin : (S.assign i e).sqcup T = T.assign i e := by
    have h1 : S.assign i e ≤ T.assign i e := fun j ↦ by
      rw [S.assign_parts_of_notMem_supp i heS j, T.assign_parts_of_notMem_supp i heT j]
      split_ifs <;> [exact Finset.insert_subset_insert e (hST j); exact hST j]
    apply KSubpartition.ext; funext j
    rw [KSubpartition.sqcup_parts_of_le h1 (T.le_assign_of_notMem_supp i heT) j,
      S.assign_parts_of_notMem_supp i heS j, T.assign_parts_of_notMem_supp i heT j]
    split_ifs <;> [rw [Finset.insert_union, Finset.union_eq_right.mpr (hST j)];
      exact Finset.union_eq_right.mpr (hST j)]
  have hsub := hf.apply (S.assign i e) T; rw [hinf, hjoin] at hsub
  calc
    kMarginalGain f i e T = (f S + f (T.assign i e)) - (f S + f T) := by
      rw [kMarginalGain_def]; abel
    _ ≤ (f (S.assign i e) + f T) - (f S + f T) := sub_le_sub_right hsub _
    _ = kMarginalGain f i e S := by rw [kMarginalGain_def]; abel

/-- Every `k`-submodular function into a partially ordered abelian group is pairwise monotone. -/
theorem IsKSubmodular.isPairwiseMonotone {f : KSubpartition k E → K} (hf : IsKSubmodular f) :
    IsPairwiseMonotone f := by
  intro S i j hij e heS
  have he_not : ∀ l, e ∉ S.parts l := fun l h ↦ heS (S.subset_supp l h)
  have hinf : S.assign i e ⊓ S.assign j e = S := by
    apply KSubpartition.ext; funext l
    rw [KSubpartition.inf_parts, S.assign_parts_of_notMem_supp i heS l,
      S.assign_parts_of_notMem_supp j heS l]
    split_ifs with hli hlj hlj
    · exact absurd (hli.symm.trans hlj) hij
    · rw [Finset.insert_inter_of_notMem (he_not l), Finset.inter_self]
    · rw [Finset.inter_comm, Finset.insert_inter_of_notMem (he_not l), Finset.inter_self]
    · exact Finset.inter_self _
  have hjoin : (S.assign i e).sqcup (S.assign j e) = S := by
    ext l x; by_cases hxe : x = e
    · subst hxe; simp only [he_not l, iff_false, KSubpartition.mem_sqcup_parts_iff]
      rintro ⟨_, hno⟩
      by_cases hli : l = i
      · exact (hno j (hli ▸ hij.symm)).2 (by simp)
      · exact (hno i (Ne.symm hli)).1 (by simp)
    · have hsame : ∀ a m, x ∈ (S.assign a e).parts m ↔ x ∈ S.parts m := fun a m ↦ by
        rw [S.assign_parts_of_notMem_supp a heS m]; split_ifs <;> simp [hxe]
      conv_rhs => rw [← S.sqcup_self]
      simp only [KSubpartition.mem_sqcup_parts_iff, hsame]
  have hsub := hf.apply (S.assign i e) (S.assign j e); rw [hinf, hjoin] at hsub
  calc
    (0 : K) = (f S + f S) - (f S + f S) := (sub_self _).symm
    _ ≤ (f (S.assign i e) + f (S.assign j e)) - (f S + f S) := sub_le_sub_right hsub _
    _ = kMarginalGain f i e S + kMarginalGain f j e S := by
      rw [kMarginalGain_def, kMarginalGain_def]; abel

private def conflictSet (X Y : KSubpartition k E) : Finset E :=
  X.supp.filter fun e ↦ ∃ i j : Fin k, i ≠ j ∧ e ∈ X.parts i ∧ e ∈ Y.parts j

private lemma conflictSet_eq_empty_imp_disjoint {X Y : KSubpartition k E}
    (hc : conflictSet X Y = ∅) ⦃i j : Fin k⦄ (hij : i ≠ j) :
    Disjoint (X.parts i) (Y.parts j) := by
  rw [Finset.disjoint_left]; intro e hi hj
  have hmem : e ∈ conflictSet X Y :=
    Finset.mem_filter.mpr ⟨X.subset_supp i hi, i, j, hij, hi, hj⟩
  rw [hc] at hmem; exact Finset.notMem_empty e hmem

private lemma kSubmodular_of_conflictSet_empty {f : KSubpartition k E → K}
    (hort : IsOrthantSubmodular f) :
    ∀ r : ℕ, ∀ X Y : KSubpartition k E, conflictSet X Y = ∅ →
      (∑ l : Fin k, (X.parts l \ Y.parts l).card) = r →
      f (X ⊓ Y) + f (X.sqcup Y) ≤ f X + f Y := fun r ↦ by
  induction r with
  | zero =>
    intro X Y hc hr
    have hsub : X ≤ Y := fun l ↦ Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hr) l (Finset.mem_univ l)))
    have hjoin : X.sqcup Y = Y := KSubpartition.ext (funext fun l ↦ by
      rw [KSubpartition.sqcup_parts_of_disjoint (conflictSet_eq_empty_imp_disjoint hc) l,
        Finset.union_eq_right.mpr (hsub l)])
    rw [inf_of_le_left hsub, hjoin, add_comm]
  | succ m ih =>
    intro X Y hc hr
    obtain ⟨l, _, hlpos⟩ : ∃ l ∈ (Finset.univ : Finset (Fin k)),
        0 < (X.parts l \ Y.parts l).card := by
      by_contra hall; push Not at hall
      have h0 := Finset.sum_eq_zero fun l hl ↦ Nat.eq_zero_of_le_zero (hall l hl); omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hlpos; rw [Finset.mem_sdiff] at he
    let X' := X.eraseAt l e
    have hc' : conflictSet X' Y = ∅ := by
      rw [← Finset.subset_empty]; intro x hx; rw [conflictSet, Finset.mem_filter] at hx
      rcases hx.2 with ⟨i, j, hij, hxi, hxj⟩
      have hxiX := X.eraseAt_le l e i hxi
      have hmem : x ∈ conflictSet X Y :=
        Finset.mem_filter.mpr ⟨X.subset_supp i hxiX, i, j, hij, hxiX, hxj⟩
      rwa [hc] at hmem
    have hr' : ∑ a : Fin k, (X'.parts a \ Y.parts a).card = m := by
      have hcard_l : (X'.parts l \ Y.parts l).card + 1 = (X.parts l \ Y.parts l).card := by
        have hset : X'.parts l \ Y.parts l = (X.parts l \ Y.parts l).erase e := by
          ext x; simp only [X', KSubpartition.eraseAt_parts_self, Finset.mem_sdiff,
            Finset.mem_erase]; tauto
        rw [hset]; exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr he)
      have heq_rest : ∑ a ∈ Finset.univ.erase l, (X'.parts a \ Y.parts a).card =
          ∑ a ∈ Finset.univ.erase l, (X.parts a \ Y.parts a).card :=
        Finset.sum_congr rfl fun a ha ↦ by rw [X.eraseAt_parts_ne e (Finset.ne_of_mem_erase ha)]
      have hsum : (∑ a : Fin k, (X'.parts a \ Y.parts a).card) + 1 =
          ∑ a : Fin k, (X.parts a \ Y.parts a).card := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ l)]; omega
      omega
    have hinf_eq : X' ⊓ Y = X ⊓ Y := by
      ext a x; by_cases hal : a = l
      · rw [hal]; simp only [X', KSubpartition.inf_parts, KSubpartition.eraseAt_parts_self,
          Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨fun hxe ↦ he.2 (hxe ▸ h.2), h.1⟩, h.2⟩⟩
      · simp [X', hal]
    have heX' : e ∉ X'.supp := X.notMem_supp_eraseAt_of_mem he.1
    have heY : e ∉ Y.supp := by
      rw [KSubpartition.mem_supp_iff]; rintro ⟨j, hj⟩
      exact if hjl : j = l then he.2 (hjl ▸ hj) else
        Finset.disjoint_left.mp (conflictSet_eq_empty_imp_disjoint hc (Ne.symm hjl)) he.1 hj
    have heXY' : e ∉ (X'.sqcup Y).supp := fun h ↦
      (Finset.mem_union.mp (KSubpartition.supp_sqcup_subset X' Y h)).elim heX' heY
    have hle_join : X' ≤ X'.sqcup Y := fun a ↦ by
      rw [KSubpartition.sqcup_parts_of_disjoint (conflictSet_eq_empty_imp_disjoint hc') a]
      exact Finset.subset_union_left
    have hjoin_assign : (X'.sqcup Y).assign l e = X.sqcup Y := by
      apply KSubpartition.ext; funext a
      rw [(X'.sqcup Y).assign_parts_of_notMem_supp l heXY' a,
        KSubpartition.sqcup_parts_of_disjoint (conflictSet_eq_empty_imp_disjoint hc') a,
        KSubpartition.sqcup_parts_of_disjoint (conflictSet_eq_empty_imp_disjoint hc) a]
      split_ifs with hal
      · rw [hal, X.eraseAt_parts_self, ← Finset.insert_union, Finset.insert_erase he.1]
      · rw [X.eraseAt_parts_ne e hal]
    have hort_step := hort hle_join l heXY'
    rw [kMarginalGain_def, kMarginalGain_def, hjoin_assign, X.assign_eraseAt_of_mem he.1]
      at hort_step
    have hih := ih X' Y hc' hr'; rw [hinf_eq] at hih
    calc
      f (X ⊓ Y) + f (X.sqcup Y) =
          (f (X.sqcup Y) - f (X'.sqcup Y)) + (f (X ⊓ Y) + f (X'.sqcup Y)) := by abel
      _ ≤ (f X - f X') + (f X' + f Y) := add_le_add hort_step hih
      _ = f X + f Y := by abel

/-- Converse of the Ward–Živný characterization: over any partially ordered abelian group, every
orthant-submodular and pairwise-monotone function on `KSubpartition k E` is `k`-submodular. -/
theorem isKSubmodular_of_isOrthantSubmodular_of_isPairwiseMonotone {f : KSubpartition k E → K}
    (hort : IsOrthantSubmodular f) (hpm : IsPairwiseMonotone f) : IsKSubmodular f := by
  have hmain : ∀ n : ℕ, ∀ X Y : KSubpartition k E, (conflictSet X Y).card = n →
      f (X ⊓ Y) + f (X.sqcup Y) ≤ f X + f Y := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X Y hcard
      by_cases hn0 : n = 0
      · subst hn0
        exact kSubmodular_of_conflictSet_empty hort _ X Y (Finset.card_eq_zero.mp hcard) rfl
      · obtain ⟨e, hec⟩ := Finset.card_pos.mp (by omega : 0 < (conflictSet X Y).card)
        rcases (Finset.mem_filter.mp hec).2 with ⟨i, j, hij, heXi, heYj⟩
        let X' := X.eraseAt i e
        have heX' : e ∉ X'.supp := X.notMem_supp_eraseAt_of_mem heXi
        have hc_sub : conflictSet X' Y ⊆ (conflictSet X Y).erase e := by
          intro x hx; rw [conflictSet, Finset.mem_filter] at hx
          rcases hx.2 with ⟨a, b, hab, hxa, hxb⟩
          have hxaX := X.eraseAt_le i e a hxa
          exact Finset.mem_erase.mpr ⟨fun h ↦ heX' (h ▸ hx.1),
            Finset.mem_filter.mpr ⟨X.subset_supp a hxaX, a, b, hab, hxaX, hxb⟩⟩
        have hlt : (conflictSet X' Y).card < n :=
          (Finset.card_le_card hc_sub).trans_lt ((Finset.card_erase_lt_of_mem hec).trans_eq hcard)
        have hih := ih _ hlt X' Y rfl
        have hinf_eq : X' ⊓ Y = X ⊓ Y := by
          ext l x; by_cases hli : l = i
          · rw [hli]; have heYi := Y.notMem_parts_of_mem_of_ne hij.symm heYj
            simp only [X', KSubpartition.inf_parts, KSubpartition.eraseAt_parts_self,
              Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨fun hxe ↦ heYi (hxe ▸ h.2), h.1⟩, h.2⟩⟩
          · simp [X', hli]
        have heXY_not : e ∉ (X.sqcup Y).supp := by
          rw [KSubpartition.mem_supp_iff]; rintro ⟨l, hl⟩
          rw [KSubpartition.mem_sqcup_parts_iff] at hl
          exact if hli : l = i then (hl.2 j (hli ▸ hij.symm)).2 heYj
            else (hl.2 i (Ne.symm hli)).1 heXi
        have hjoin_eq : X'.sqcup Y = (X.sqcup Y).assign j e := by
          ext l x
          rw [(X.sqcup Y).assign_parts_of_notMem_supp j heXY_not l,
            KSubpartition.mem_sqcup_parts_iff]
          by_cases hxe : x = e
          · subst hxe
            have heX'a : ∀ a, x ∉ X'.parts a := fun a ha ↦ heX' (X'.subset_supp a ha)
            split_ifs with hlj
            · simp only [Finset.mem_insert_self, iff_true]
              exact ⟨Or.inr (hlj ▸ heYj), fun m hmj ↦
                ⟨heX'a m, Y.notMem_parts_of_mem_of_ne (hlj ▸ hmj).symm heYj⟩⟩
            · have he_not_l : x ∉ (X.sqcup Y).parts l :=
                fun h ↦ heXY_not ((X.sqcup Y).subset_supp l h)
              simp only [he_not_l, iff_false]; rintro ⟨_, hall⟩; exact (hall j (Ne.symm hlj)).2 heYj
          · have hx_same : ∀ a, x ∈ X'.parts a ↔ x ∈ X.parts a := fun a ↦ by
              by_cases hai : a = i <;> [rw [hai]; skip] <;> simp [X', hai, hxe]
            split_ifs with hlj <;>
              simp [Finset.mem_insert, hxe, hx_same, KSubpartition.mem_sqcup_parts_iff]
        rw [hinf_eq, hjoin_eq] at hih
        let W' : KSubpartition k E :=
          { parts := fun l ↦ X'.parts l ∪ (Y.parts l \ X.supp)
            pairwise_disjoint := fun l₁ l₂ hl12 ↦ by
              change Disjoint _ _
              have hX'sub : ∀ a, X'.parts a ⊆ X.supp :=
                fun a ↦ (X.eraseAt_le i e a).trans (X.subset_supp a)
              refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
                ⟨X'.disjoint_parts_of_ne hl12, disjoint_sdiff_self_right.mono_left (hX'sub l₁)⟩,
                Finset.disjoint_union_right.mpr
                ⟨disjoint_sdiff_self_left.mono_right (hX'sub l₂),
                  (Y.disjoint_parts_of_ne hl12).mono Finset.sdiff_subset Finset.sdiff_subset⟩⟩ }
        have hX'W : X' ≤ W' := fun _ ↦ Finset.subset_union_left
        have hmemX' : ∀ l, ∀ x ∈ X.parts l, x ≠ e → x ∈ X'.parts l := fun l x hxX hxe ↦ by
          by_cases hli : l = i
          · rw [hli, X.eraseAt_parts_self]; exact Finset.mem_erase.mpr ⟨hxe, hli ▸ hxX⟩
          · rwa [X.eraseAt_parts_ne e hli]
        have hXYW : X.sqcup Y ≤ W' := fun l x hx ↦ by
          have hxe : x ≠ e := fun h ↦ heXY_not (h ▸ (X.sqcup Y).subset_supp l hx)
          rw [KSubpartition.mem_sqcup_parts_iff] at hx
          rcases hx.1 with hxX | hxY
          · exact Finset.mem_union_left _ (hmemX' l x hxX hxe)
          · by_cases hxXl : x ∈ X.parts l
            · exact Finset.mem_union_left _ (hmemX' l x hxXl hxe)
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxY, ?_⟩)
              rw [KSubpartition.mem_supp_iff]; rintro ⟨m, hxm⟩
              exact if hml : m = l then hxXl (hml ▸ hxm) else (hx.2 m hml).1 hxm
        have heW' : e ∉ W'.supp := by
          rw [KSubpartition.mem_supp_iff]; rintro ⟨l, hl⟩
          exact (Finset.mem_union.mp hl).elim (fun h1 ↦ heX' (X'.subset_supp l h1))
            (fun h2 ↦ (Finset.mem_sdiff.mp h2).2 (X.subset_supp i heXi))
        have ho1 : kMarginalGain f i e W' ≤ f X - f X' :=
          (hort hX'W i heW').trans_eq (by rw [kMarginalGain_def, X.assign_eraseAt_of_mem heXi])
        have ho2 : kMarginalGain f j e W' ≤ f ((X.sqcup Y).assign j e) - f (X.sqcup Y) :=
          (hort hXYW j heW').trans_eq (kMarginalGain_def _ _ _ _)
        have hgain_nonneg : 0 ≤ (f X - f X') + (f ((X.sqcup Y).assign j e) - f (X.sqcup Y)) :=
          (hpm W' hij heW').trans (add_le_add ho1 ho2)
        calc
          f (X ⊓ Y) + f (X.sqcup Y) =
              (f (X ⊓ Y) + f ((X.sqcup Y).assign j e)) -
                ((f X - f X') + (f ((X.sqcup Y).assign j e) - f (X.sqcup Y))) +
                (f X - f X') := by abel
          _ ≤ (f X' + f Y) - 0 + (f X - f X') :=
            add_le_add (sub_le_sub hih hgain_nonneg) le_rfl
          _ = f X + f Y := by abel
  exact fun X Y ↦ hmain (conflictSet X Y).card X Y rfl

/-- **Ward–Živný Characterization** (Ward and Živný, 2016): over any partially ordered abelian
group, a function on `k`-subpartitions is `k`-submodular if and only if it is both orthant
submodular and pairwise monotone. -/
theorem isKSubmodular_iff_isOrthantSubmodular_and_isPairwiseMonotone
    {f : KSubpartition k E → K} :
    IsKSubmodular f ↔ IsOrthantSubmodular f ∧ IsPairwiseMonotone f :=
  ⟨fun hf ↦ ⟨hf.isOrthantSubmodular, hf.isPairwiseMonotone⟩,
   fun ⟨hort, hpm⟩ ↦ isKSubmodular_of_isOrthantSubmodular_of_isPairwiseMonotone hort hpm⟩

/-- Dual **Ward–Živný Characterization**: over any partially ordered abelian group, a function on
`k`-subpartitions is `k`-supermodular if and only if it is both orthant supermodular and pairwise
antitone. -/
theorem isKSupermodular_iff_isOrthantSupermodular_and_isPairwiseAntitone
    {f : KSubpartition k E → K} :
    IsKSupermodular f ↔ IsOrthantSupermodular f ∧ IsPairwiseAntitone f := by
  rw [isKSupermodular_def, isKSubmodular_iff_isOrthantSubmodular_and_isPairwiseMonotone]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    refine ⟨fun S T hST i e heT ↦ ?_, fun S i j hij e heS ↦ ?_⟩
  · have h := h1 hST i heT; rwa [kMarginalGain_neg, kMarginalGain_neg, neg_le_neg_iff] at h
  · have h := h2 S hij heS; rwa [kMarginalGain_neg, kMarginalGain_neg, ← neg_add, neg_nonneg] at h
  · rw [kMarginalGain_neg, kMarginalGain_neg, neg_le_neg_iff]; exact h1 hST i heT
  · rw [kMarginalGain_neg, kMarginalGain_neg, ← neg_add, neg_nonneg]; exact h2 S hij heS

end WardZivny

/-! ### 4. Coordinate exchange, $k = 1$ equivalence, and indexed-graph polymatroid lifts -/

section Exchange
variable {k : ℕ} {E K : Type*} [DecidableEq E] [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K]

/-- **Single-coordinate orthant telescoping**: if `f` is orthant submodular into a partially
ordered abelian group and `A` is disjoint from `S.supp`, then
`f (S.unionAt j A hA) - f S ≤ ∑ e ∈ A, kMarginalGain f j e S`. -/
theorem IsOrthantSubmodular.sub_le_sum_kMarginalGain_coord {f : KSubpartition k E → K}
    (hf : IsOrthantSubmodular f) (S : KSubpartition k E) (j : Fin k) (A : Finset E)
    (hA : Disjoint A S.supp) :
    f (S.unionAt j A hA) - f S ≤ ∑ e ∈ A, kMarginalGain f j e S := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A' heA ih =>
    have hA' := Finset.disjoint_of_subset_left (Finset.subset_insert e A') hA
    have he_not : e ∉ (S.unionAt j A' hA').supp := by
      simp [(Finset.disjoint_insert_left.mp hA).1, heA]
    have hstep := hf (S.le_unionAt j A' hA') j he_not
    rw [kMarginalGain_def, ← S.unionAt_insert j heA hA] at hstep
    simpa only [sub_add_sub_cancel, Finset.sum_insert heA] using add_le_add hstep (ih hA')

/-- **Multi-coordinate $k$-submodular exchange bound**: if `g` is monotone and `k`-submodular into
a partially ordered abelian group and `S, T ≤ V`, then setting
`U_j = (V.parts j \ S.parts j) ∩ T.parts j`,
`g T - g S ≤ ∑ j, ∑ e ∈ U_j, kMarginalGain g j e S`. -/
theorem IsKSubmodular.sub_le_sum_kMarginalGain_of_le {g : KSubpartition k E → K}
    (hg : IsKSubmodular g) (hmono : Monotone g) {S T V : KSubpartition k E}
    (hSV : S ≤ V) (hTV : T ≤ V) :
    g T - g S ≤ ∑ j : Fin k, ∑ e ∈ (V.parts j \ S.parts j) ∩ T.parts j,
      kMarginalGain g j e S := by
  let U : Fin k → Finset E := fun j ↦ (V.parts j \ S.parts j) ∩ T.parts j
  have hU_disj : ∀ j, Disjoint (U j) S.supp := fun j ↦
    Finset.disjoint_left.mpr fun _ heU ↦
      KSubpartition.notMem_supp_of_le_of_mem_sdiff hSV (Finset.inter_subset_left heU)
  have hU_sub : ∀ j, U j ⊆ V.parts j :=
    fun _ ↦ Finset.inter_subset_left.trans Finset.sdiff_subset
  have hpart_le : ∀ (r : ℕ) (l : Fin k),
      (if l.val < r then S.parts l ∪ U l else S.parts l) ⊆ V.parts l := fun r l ↦ by
    split_ifs <;> [exact Finset.union_subset (hSV l) (hU_sub l); exact hSV l]
  let W : ℕ → KSubpartition k E := fun r ↦
    ⟨fun l ↦ if l.val < r then S.parts l ∪ U l else S.parts l,
     fun l₁ l₂ hl12 ↦ (V.disjoint_parts_of_ne hl12).mono (hpart_le r l₁) (hpart_le r l₂)⟩
  have hW_zero : W 0 = S := by ext l e; simp [W]
  have huncross : ∀ r : ℕ, (hr : r ≤ k) →
      g (W r) - g S ≤ ∑ j ∈ Finset.univ.filter (fun l : Fin k ↦ l.val < r),
        (g (S.unionAt j (U j) (hU_disj j)) - g S) := fun r ↦ by
    induction r with
    | zero => intro _; simp [hW_zero]
    | succ r ih =>
      intro hr
      let j₀ : Fin k := ⟨r, hr⟩
      let Sj := S.unionAt j₀ (U j₀) (hU_disj j₀)
      have hSjV : Sj ≤ V := S.unionAt_le_of_le hSV (hU_disj j₀) (hU_sub j₀)
      have hinf_eq : W r ⊓ Sj = S := by
        apply KSubpartition.ext; funext l; rw [KSubpartition.inf_parts]
        by_cases hlj : l = j₀
        · rw [hlj]; simp only [W, j₀, Nat.lt_irrefl, ↓reduceIte, Sj,
            KSubpartition.unionAt_parts_self]
          exact Finset.inter_eq_left.mpr Finset.subset_union_left
        · rw [KSubpartition.unionAt_parts_ne _ _ _ hlj]; dsimp only [W]; split_ifs
          · exact Finset.inter_eq_right.mpr Finset.subset_union_left
          · exact Finset.inter_self _
      have hjoin_eq : (W r).sqcup Sj = W (r + 1) := by
        apply KSubpartition.ext; funext l; rw [KSubpartition.sqcup_parts_of_le (hpart_le r) hSjV l]
        by_cases hlj : l = j₀
        · rw [hlj]; simp only [W, j₀, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Sj,
            KSubpartition.unionAt_parts_self]
          exact Finset.union_eq_right.mpr Finset.subset_union_left
        · have hiff : l.val < r + 1 ↔ l.val < r :=
            ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun hv ↦ hlj (Fin.ext hv)),
             Nat.lt_succ_of_lt⟩
          rw [KSubpartition.unionAt_parts_ne _ _ _ hlj]; dsimp only [W]
          rw [if_congr hiff rfl rfl]; split_ifs
          · exact Finset.union_eq_left.mpr Finset.subset_union_left
          · exact Finset.union_self _
      have hsub := hg.apply (W r) Sj; rw [hinf_eq, hjoin_eq] at hsub
      have hstep : g (W (r + 1)) - g (W r) ≤ g Sj - g S := by
        calc
          g (W (r + 1)) - g (W r) = (g S + g (W (r + 1))) - (g S + g (W r)) := by abel
          _ ≤ (g (W r) + g Sj) - (g S + g (W r)) := sub_le_sub_right hsub _
          _ = g Sj - g S := by abel
      have hfilter : Finset.univ.filter (fun l : Fin k ↦ l.val < r + 1) =
          insert j₀ (Finset.univ.filter (fun l : Fin k ↦ l.val < r)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]; omega
      rw [hfilter, Finset.sum_insert (by simp [j₀])]
      simpa only [sub_add_sub_cancel] using add_le_add hstep (ih (Nat.le_of_succ_le hr))
  have hTW : T ≤ W k := fun l x hxT ↦ by
    simp only [W, l.isLt, ↓reduceIte, Finset.mem_union]
    exact (em (x ∈ S.parts l)).imp id fun hxS ↦
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hTV l hxT, hxS⟩, hxT⟩
  have hfilter_all : Finset.univ.filter (fun l : Fin k ↦ l.val < k) = Finset.univ := by ext l; simp
  have h1 : g T - g S ≤ ∑ j : Fin k, (g (S.unionAt j (U j) (hU_disj j)) - g S) :=
    (sub_le_sub_right (hmono hTW) (g S)).trans (by simpa only [hfilter_all] using huncross k le_rfl)
  exact h1.trans (Finset.sum_le_sum fun j _ ↦
    hg.isOrthantSubmodular.sub_le_sum_kMarginalGain_coord S j (U j) (hU_disj j))

/-- Variant of `IsKSubmodular.sub_le_sum_kMarginalGain_of_le` over `T.parts j \ S.parts j`. -/
theorem IsKSubmodular.sub_le_sum_kMarginalGain_sdiff_of_le {g : KSubpartition k E → K}
    (hg : IsKSubmodular g) (hmono : Monotone g) {S T V : KSubpartition k E}
    (hSV : S ≤ V) (hTV : T ≤ V) :
    g T - g S ≤ ∑ j : Fin k, ∑ e ∈ T.parts j \ S.parts j, kMarginalGain g j e S := by
  have heq : ∀ j : Fin k, (V.parts j \ S.parts j) ∩ T.parts j = T.parts j \ S.parts j := fun j ↦ by
    ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hTV j h.1, h.2⟩, h.1⟩⟩
  simpa only [heq] using hg.sub_le_sum_kMarginalGain_of_le hmono hSV hTV
end Exchange

section FinOneAndIndexedGraph
variable {k : ℕ} {E K : Type*} [DecidableEq E]

/-- At `k = 1`, `kMarginalGain (g ∘ finOneOrderIso)` coincides with `marginalReturn g`. -/
@[simp, grind =] theorem kMarginalGain_comp_finOneOrderIso [Sub K] (g : Finset E → K) (i : Fin 1)
    (e : E) (A : Finset E) :
    kMarginalGain (g ∘ KSubpartition.finOneOrderIso) i e (KSubpartition.finOneOrderIso.symm A) =
      marginalReturn g e A := by
  simp [kMarginalGain_def, marginalReturn_def]

/-- At `k = 1`, `IsKSubmodular f` is equivalent to `TauCeti.IsSubmodular` via `finOneOrderIso`. -/
theorem isKSubmodular_fin_one_iff [AddCommSemigroup K] [LE K] {f : KSubpartition 1 E → K} :
    IsKSubmodular f ↔ TauCeti.IsSubmodular (f ∘ KSubpartition.finOneOrderIso.symm) := by
  rw [isKSubmodular_def, TauCeti.isSubmodular_def]; constructor
  · intro hf A B
    have h := hf (KSubpartition.finOneOrderIso.symm A) (KSubpartition.finOneOrderIso.symm B)
    rwa [← KSubpartition.finOneOrderIso_symm_inter, ← KSubpartition.finOneOrderIso_symm_union,
      add_comm] at h
  · intro hf S T
    have h := hf (KSubpartition.finOneOrderIso S) (KSubpartition.finOneOrderIso T)
    change f (KSubpartition.finOneOrderIso.symm (KSubpartition.finOneOrderIso S ∪
        KSubpartition.finOneOrderIso T)) +
      f (KSubpartition.finOneOrderIso.symm (KSubpartition.finOneOrderIso S ∩
        KSubpartition.finOneOrderIso T)) ≤
      f (KSubpartition.finOneOrderIso.symm (KSubpartition.finOneOrderIso S)) +
      f (KSubpartition.finOneOrderIso.symm (KSubpartition.finOneOrderIso T)) at h
    simp only [KSubpartition.finOneOrderIso_symm_union, KSubpartition.finOneOrderIso_symm_inter,
      OrderIso.symm_apply_apply] at h; rwa [add_comm]

/-- Lifting `g : Finset E → K` along `KSubpartition.finOneOrderIso` preserves submodularity. -/
theorem isSubmodular_iff_isKSubmodular_comp_finOneOrderIso [AddCommSemigroup K] [LE K]
    {g : Finset E → K} :
    TauCeti.IsSubmodular g ↔ IsKSubmodular (g ∘ KSubpartition.finOneOrderIso) := by
  rw [isKSubmodular_fin_one_iff]
  have hcomp : (g ∘ KSubpartition.finOneOrderIso) ∘ KSubpartition.finOneOrderIso.symm = g := by
    ext A; simp
  rw [hcomp]

/-- **Indexed-graph polymatroid lift** (Ohsaka and Yoshida, 2015): if `h : Finset (E × Fin k) → K`
is monotone and submodular into a preordered commutative monoid with monotone addition, then
`S ↦ h S.indexedGraph` is monotone and `k`-submodular on `KSubpartition k E`. -/
theorem isKSubmodular_comp_indexedGraph [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {h : Finset (E × Fin k) → K} (hmono : Monotone h) (hsub : TauCeti.IsSubmodular h) :
    Monotone (fun S : KSubpartition k E ↦ h S.indexedGraph) ∧
      IsKSubmodular (fun S : KSubpartition k E ↦ h S.indexedGraph) := by
  refine ⟨fun _ _ hST ↦ hmono (KSubpartition.indexedGraph_mono hST), fun S T ↦ ?_⟩
  calc
    h (S ⊓ T).indexedGraph + h (S.sqcup T).indexedGraph
      ≤ h (S.indexedGraph ∩ T.indexedGraph) + h (S.indexedGraph ∪ T.indexedGraph) := by
        rw [KSubpartition.indexedGraph_inf]
        exact add_le_add le_rfl (hmono (KSubpartition.indexedGraph_sqcup_subset S T))
    _ = h (S.indexedGraph ⊔ T.indexedGraph) + h (S.indexedGraph ⊓ T.indexedGraph) := add_comm _ _
    _ ≤ h S.indexedGraph + h T.indexedGraph := hsub.apply S.indexedGraph T.indexedGraph

/-- If `h ∅ = 0` and `h` is monotone, then `0 ≤ h S.indexedGraph` for every `S`. -/
theorem nonneg_comp_indexedGraph [Zero K] [Preorder K] {h : Finset (E × Fin k) → K}
    (h0 : h ∅ = 0) (hmono : Monotone h) (S : KSubpartition k E) : 0 ≤ h S.indexedGraph :=
  h0 ▸ hmono (Finset.empty_subset _)
end FinOneAndIndexedGraph

/-! ### 5. Separation benchmarks on `KSubpartition 2 (Fin 2)` -/

section SeparationWitnesses

private def negCardSuppFinTwo (S : KSubpartition 2 (Fin 2)) : ℝ := -(S.supp.card : ℝ)

private lemma isOrthantSubmodular_negCardSuppFinTwo : IsOrthantSubmodular negCardSuppFinTwo := by
  intro S T hST i e heT
  have heS : e ∉ S.supp := fun h ↦ heT (KSubpartition.supp_mono hST h)
  simp only [kMarginalGain_def, negCardSuppFinTwo, S.card_supp_assign_of_notMem_supp i heS,
    T.card_supp_assign_of_notMem_supp i heT, Nat.cast_add, Nat.cast_one]; linarith

private lemma not_isPairwiseMonotone_negCardSuppFinTwo : ¬IsPairwiseMonotone negCardSuppFinTwo := by
  intro hpm
  have h := hpm ⊥ (i := 0) (j := 1) (by decide) (e := 0) (by simp)
  simp only [kMarginalGain_def, negCardSuppFinTwo, KSubpartition.supp_assign,
    KSubpartition.supp_bot] at h; norm_num at h

private lemma not_isKSubmodular_negCardSuppFinTwo : ¬IsKSubmodular negCardSuppFinTwo :=
  fun hk ↦ not_isPairwiseMonotone_negCardSuppFinTwo hk.isPairwiseMonotone

/-- Witness on `Fin 2` of an orthant-submodular function that fails pairwise monotonicity and is
therefore not `2`-submodular. -/
theorem exists_isOrthantSubmodular_not_isKSubmodular_fin_two :
    ∃ f : KSubpartition 2 (Fin 2) → ℝ, IsOrthantSubmodular f ∧ ¬IsKSubmodular f :=
  ⟨negCardSuppFinTwo, isOrthantSubmodular_negCardSuppFinTwo, not_isKSubmodular_negCardSuppFinTwo⟩

private def sumCardSqFinTwo (S : KSubpartition 2 (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ((S.parts i).card : ℝ) ^ 2

private lemma monotone_sumCardSqFinTwo : Monotone sumCardSqFinTwo := fun S T hST ↦
  Finset.sum_le_sum fun i _ ↦ by
    have hle : ((S.parts i).card : ℝ) ≤ ((T.parts i).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hST i))
    have hnn : (0 : ℝ) ≤ ((S.parts i).card : ℝ) := Nat.cast_nonneg (S.parts i).card
    nlinarith

private lemma not_isOrthantSubmodular_sumCardSqFinTwo : ¬IsOrthantSubmodular sumCardSqFinTwo := by
  intro hort
  let T : KSubpartition 2 (Fin 2) := (⊥ : KSubpartition 2 (Fin 2)).assign 0 0
  have h := hort (bot_le : (⊥ : KSubpartition 2 (Fin 2)) ≤ T) 0 (e := 1) (by simp [T])
  simp only [kMarginalGain_def, sumCardSqFinTwo, Fin.sum_univ_two, T] at h; norm_num at h

private lemma not_isKSubmodular_sumCardSqFinTwo : ¬IsKSubmodular sumCardSqFinTwo :=
  fun hk ↦ not_isOrthantSubmodular_sumCardSqFinTwo hk.isOrthantSubmodular

/-- Witness on `Fin 2` of a monotone (hence pairwise monotone) function that fails orthant
submodularity and is therefore not `2`-submodular. -/
theorem exists_monotone_not_isKSubmodular_fin_two :
    ∃ f : KSubpartition 2 (Fin 2) → ℝ, Monotone f ∧ IsPairwiseMonotone f ∧ ¬IsKSubmodular f :=
  ⟨sumCardSqFinTwo, monotone_sumCardSqFinTwo, Monotone.isPairwiseMonotone monotone_sumCardSqFinTwo,
    not_isKSubmodular_sumCardSqFinTwo⟩

end SeparationWitnesses

end Optimization
