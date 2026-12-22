module

public import PaperLib.Order.Partition.Noncrossing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import TauCeti.Order.Partition.Pairing

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Finset.Basic

/-!
# Noncrossing Partition Nesting Trees and Tree Volumes

Block nesting forest of a noncrossing partition, subclasses $\mathcal{NC}_2^1$,
$\mathcal{NC}_2^{1,i}$, $\mathcal{NC}_{2,o}^{1,i}$, reduced partition $\tilde{P}$, singleton
erasure/insertion, subtree partitions, tree volume $V_\gamma(P)$, $bm$-CLT recurrence $g_n$, and
$bm$-Poisson limit moment $m_s(\lambda)$.

## Main declarations

- `PaperLib.Finpartition.singletonParts`, `PaperLib.Finpartition.numSingletons`,
  `PaperLib.Finpartition.nonSingletonParts`, `PaperLib.Finpartition.blockMin`,
  `PaperLib.Finpartition.blockMax`, `PaperLib.Finpartition.orderedBlocks`,
  `PaperLib.Finpartition.strictMono_blockMin_orderedBlocks`.
- `PaperLib.Finpartition.BlockNestingLT`, `PaperLib.Finpartition.BlockNestingLE`,
  `PaperLib.Finpartition.IsDirectPredecessor`, `PaperLib.Finpartition.directSuccessors`,
  `PaperLib.Finpartition.directPredecessor`,
  `PaperLib.Finpartition.IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT`,
  `PaperLib.Finpartition.IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT`,
  `PaperLib.Finpartition.IsNoncrossing.blockNestingLE_or_blockNestingLE_of_blockNestingLT`,
  `PaperLib.Finpartition.IsNoncrossing.existsUnique_isDirectPredecessor_of_isInnerBlock`,
  `PaperLib.Finpartition.IsNoncrossing.existsUnique_isOuterBlock_blockNestingLE`.
- `PaperLib.Finpartition.IsPairOrSingleton`, `PaperLib.Finpartition.IsNoncrossingPairOrSingleton`,
  `PaperLib.Finpartition.IsInnerSingletonNC`, `PaperLib.Finpartition.IsOuterPairInnerSingletonNC`,
  `PaperLib.Finpartition.noncrossingPartitions`,
  `PaperLib.Finpartition.noncrossingPairPartitions`,
  `PaperLib.Finpartition.innerSingletonNCPartitions`,
  `PaperLib.Finpartition.outerPairInnerSingletonNCPartitions`,
  `PaperLib.Finpartition.reducedSupport`, `PaperLib.Finpartition.reducedPartition`,
  `PaperLib.Finpartition.eraseSingleton`, `PaperLib.Finpartition.insertSingleton`.
- `PaperLib.Finpartition.subtreeParts`, `PaperLib.Finpartition.strictSubtreeParts`,
  `PaperLib.Finpartition.subtreePartition`, `PaperLib.Finpartition.strictSubtreePartition`,
  `PaperLib.Finpartition.treeVolumeFactor`, `PaperLib.Finpartition.treeVolume`,
  `PaperLib.Finpartition.treeVolume_eq_one_of_card_parts_le_one`,
  `PaperLib.Finpartition.treeVolume_eq_prod_outerBlocks`,
  `PaperLib.Finpartition.treeVolume_eq_mul_strictSubtreePartition`,
  `PaperLib.Finpartition.treeVolume_eq_mul_prod_directSuccessors`,
  `PaperLib.Finpartition.bmCentralLimitMoment`, `PaperLib.Finpartition.bmPoissonLimitMoment`,
  `PaperLib.Finpartition.sum_noncrossingPairPartitions_treeVolume_eq_bmCentralLimitMoment`.

## References

* Lahcen Oussi, Janusz Wysoczański, *Analogues of Poisson type limit theorems in discrete
  bm-Fock spaces*, arXiv:2210.12559 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Finpartition

open _root_.Finpartition

section BlockStatistics
variable {α : Type*} [DecidableEq α] {s : Finset α}
/-- Singleton blocks of `P`. -/
def singletonParts (P : Finpartition s) : Finset (Finset α) := P.parts.filter fun B ↦ B.card = 1

theorem singletonParts_def (P : Finpartition s) :
    singletonParts P = P.parts.filter fun B ↦ B.card = 1 := by rfl

@[simp, grind =] theorem mem_singletonParts_iff (P : Finpartition s) (B : Finset α) :
    B ∈ singletonParts P ↔ B ∈ P.parts ∧ B.card = 1 := by exact Finset.mem_filter

/-- Number of singleton blocks of `P`. -/
def numSingletons (P : Finpartition s) : ℕ := (singletonParts P).card

theorem numSingletons_def (P : Finpartition s) :
    numSingletons P = (singletonParts P).card := by rfl

@[grind =] theorem numSingletons_eq_zero_iff (P : Finpartition s) :
    numSingletons P = 0 ↔ ∀ B ∈ P.parts, B.card ≠ 1 := by
  simp only [numSingletons_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_singletonParts_iff, not_and]

/-- Non-singleton blocks (cardinality `> 1`) of `P`. -/
def nonSingletonParts (P : Finpartition s) : Finset (Finset α) := P.parts.filter fun B ↦ 1 < B.card

theorem nonSingletonParts_def (P : Finpartition s) :
    nonSingletonParts P = P.parts.filter fun B ↦ 1 < B.card := by rfl

@[simp, grind =] theorem mem_nonSingletonParts_iff (P : Finpartition s) (B : Finset α) :
    B ∈ nonSingletonParts P ↔ B ∈ P.parts ∧ 1 < B.card := by exact Finset.mem_filter

/-- Singleton and non-singleton blocks of `P` are disjoint. -/
theorem disjoint_singletonParts_nonSingletonParts (P : Finpartition s) :
    Disjoint (singletonParts P) (nonSingletonParts P) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
  rw [mem_singletonParts_iff] at h1; rw [mem_nonSingletonParts_iff] at h2; omega

/-- Every block of `P` is either a singleton or a non-singleton block. -/
theorem singletonParts_union_nonSingletonParts (P : Finpartition s) :
    singletonParts P ∪ nonSingletonParts P = P.parts := by
  ext B; simp only [Finset.mem_union, mem_singletonParts_iff, mem_nonSingletonParts_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hB ↦ ?_⟩
  have := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
  by_cases h1 : B.card = 1 <;> [exact Or.inl ⟨hB, h1⟩; exact Or.inr ⟨hB, by omega⟩]

private def ofSubsetParts (P : Finpartition s) (F : Finset (Finset α)) (hF : F ⊆ P.parts) :
    Finpartition (F.biUnion id) :=
  ⟨F, P.supIndep.subset hF, by ext x; simp, fun h ↦ P.bot_notMem (hF h)⟩
end BlockStatistics

section BlockExtrema
variable {α : Type*} [LinearOrder α] {s : Finset α}
/-- Minimum element of `B ∈ P.parts`. -/
def blockMin (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) : α :=
  B.min' (P.nonempty_of_mem_parts hB)

theorem blockMin_def (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    blockMin P hB = B.min' (P.nonempty_of_mem_parts hB) := by rfl

/-- `blockMin P hB ∈ B`. -/
theorem blockMin_mem (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) : blockMin P hB ∈ B :=
  B.min'_mem (P.nonempty_of_mem_parts hB)

/-- `blockMin P hB ≤ x` for `x ∈ B`. -/
theorem blockMin_le (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) {x : α} (hx : x ∈ B) :
    blockMin P hB ≤ x := B.min'_le x hx

/-- Maximum element of `B ∈ P.parts`. -/
def blockMax (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) : α :=
  B.max' (P.nonempty_of_mem_parts hB)

theorem blockMax_def (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    blockMax P hB = B.max' (P.nonempty_of_mem_parts hB) := by rfl

/-- `blockMax P hB ∈ B`. -/
theorem blockMax_mem (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) : blockMax P hB ∈ B :=
  B.max'_mem (P.nonempty_of_mem_parts hB)

/-- `x ≤ blockMax P hB` for `x ∈ B`. -/
theorem le_blockMax (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) {x : α} (hx : x ∈ B) :
    x ≤ blockMax P hB := B.le_max' x hx

/-- For every `B ∈ P.parts`, `blockMin P hB ≤ blockMax P hB`. -/
theorem blockMin_le_blockMax (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    blockMin P hB ≤ blockMax P hB := blockMin_le P hB (blockMax_mem P hB)

@[simp] theorem blockMin_lt_blockMax_iff (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    blockMin P hB < blockMax P hB ↔ 1 < B.card := by
  refine ⟨fun hlt ↦ Finset.one_lt_card.mpr ⟨_, blockMin_mem P hB, _, blockMax_mem P hB, hlt.ne⟩,
    fun hgt ↦ lt_of_le_of_ne (blockMin_le_blockMax P hB) fun heq ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  exact hxy ((le_antisymm ((le_blockMax P hB hx).trans_eq heq.symm) (blockMin_le P hB hx)).trans
    (le_antisymm ((le_blockMax P hB hy).trans_eq heq.symm) (blockMin_le P hB hy)).symm)

/-- Distinct blocks of `P` have distinct minima. -/
theorem blockMin_injective (P : Finpartition s) :
    Function.Injective (fun B : P.parts ↦ blockMin P B.property) := fun B₁ B₂ h ↦ by
  dsimp only at h
  exact Subtype.ext (P.eq_of_mem_parts B₁.property B₂.property (blockMin_mem P B₁.property)
      (h ▸ blockMin_mem P B₂.property))

/-- Distinct blocks of `P` have distinct maxima. -/
theorem blockMax_injective (P : Finpartition s) :
    Function.Injective (fun B : P.parts ↦ blockMax P B.property) := fun B₁ B₂ h ↦ by
  dsimp only at h
  exact Subtype.ext (P.eq_of_mem_parts B₁.property B₂.property (blockMax_mem P B₁.property)
      (h ▸ blockMax_mem P B₂.property))

private def blockMinSet (P : Finpartition s) : Finset α :=
  P.parts.attach.image fun B ↦ blockMin P B.property

private lemma card_blockMinSet (P : Finpartition s) : (blockMinSet P).card = P.parts.card := by
  rw [blockMinSet, Finset.card_image_of_injective _ (blockMin_injective P), Finset.card_attach]

private lemma mem_blockMinSet_subset (P : Finpartition s) : blockMinSet P ⊆ s := fun _ hx ↦ by
  rcases Finset.mem_image.mp hx with ⟨B, -, rfl⟩; exact P.le B.property (blockMin_mem P B.property)

private lemma blockMin_part_of_mem_blockMinSet (P : Finpartition s) {x : α}
    (hx : x ∈ blockMinSet P) :
    blockMin P (P.part_mem.mpr (mem_blockMinSet_subset P hx)) = x := by
  rcases Finset.mem_image.mp hx with ⟨B, -, rfl⟩
  have h : ∀ {A C} (hA : A ∈ P.parts) (hC : C ∈ P.parts), A = C → blockMin P hA = blockMin P hC :=
    fun _ _ h ↦ by subst h; rfl
  exact h _ B.property (P.part_eq_of_mem B.property (blockMin_mem P B.property))

/-- Canonical equivalence ordering `P.parts` by strictly increasing `blockMin`. -/
def orderedBlocks (P : Finpartition s) : Fin P.parts.card ≃ P.parts where
  toFun i := let x := ((blockMinSet P).orderIsoOfFin (card_blockMinSet P)) i
    ⟨P.part x.val, P.part_mem.mpr (mem_blockMinSet_subset P x.property)⟩
  invFun B := ((blockMinSet P).orderIsoOfFin (card_blockMinSet P)).symm
    ⟨blockMin P B.property, Finset.mem_image.mpr ⟨B, Finset.mem_attach _ _, rfl⟩⟩
  left_inv i := by
    dsimp only; set e := (blockMinSet P).orderIsoOfFin (card_blockMinSet P)
    convert e.symm_apply_apply i using 2
    exact Subtype.ext (blockMin_part_of_mem_blockMinSet P (e i).property)
  right_inv B := by
    dsimp only; set e := (blockMinSet P).orderIsoOfFin (card_blockMinSet P)
    simp only [e.apply_symm_apply]; exact Subtype.ext (P.part_eq_of_mem B.property
        (blockMin_mem P B.property))

@[simp] theorem part_blockMin_orderedBlocks (P : Finpartition s) (i : Fin P.parts.card) :
    P.part (blockMin P (orderedBlocks P i).property) = (orderedBlocks P i).val :=
  P.part_eq_of_mem (orderedBlocks P i).property (blockMin_mem P (orderedBlocks P i).property)

/-- Blocks enumerated by `PaperLib.Finpartition.orderedBlocks` have strictly increasing minima. -/
theorem strictMono_blockMin_orderedBlocks (P : Finpartition s) :
    StrictMono fun i : Fin P.parts.card ↦ blockMin P (orderedBlocks P i).property :=
        fun i j hij ↦ by
  set e := (blockMinSet P).orderIsoOfFin (card_blockMinSet P)
  change blockMin P (P.part_mem.mpr (mem_blockMinSet_subset P (e i).property)) <
    blockMin P (P.part_mem.mpr (mem_blockMinSet_subset P (e j).property))
  rw [blockMin_part_of_mem_blockMinSet P (e i).property, blockMin_part_of_mem_blockMinSet P
      (e j).property]
  exact e.strictMono hij
end BlockExtrema

section BlockNesting
variable {α : Type*} [LinearOrder α] {s : Finset α}
/-- Strict nesting order on blocks of `P`: `min B₁ < min B₂` and `max B₂ < max B₁`. -/
def BlockNestingLT (P : Finpartition s) (B₁ B₂ : Finset α) : Prop :=
  ∃ (h₁ : B₁ ∈ P.parts) (h₂ : B₂ ∈ P.parts),
    blockMin P h₁ < blockMin P h₂ ∧ blockMax P h₂ < blockMax P h₁

theorem blockNestingLT_def (P : Finpartition s) (B₁ B₂ : Finset α) : BlockNestingLT P B₁ B₂ =
    (∃ (h₁ : B₁ ∈ P.parts) (h₂ : B₂ ∈ P.parts),
      blockMin P h₁ < blockMin P h₂ ∧ blockMax P h₂ < blockMax P h₁) := by rfl

@[grind =] theorem blockNestingLT_iff (P : Finpartition s) (B₁ B₂ : Finset α) :
    BlockNestingLT P B₁ B₂ ↔ ∃ (h₁ : B₁ ∈ P.parts) (h₂ : B₂ ∈ P.parts),
      blockMin P h₁ < blockMin P h₂ ∧ blockMax P h₂ < blockMax P h₁ := by rfl

/-- Decidability of `PaperLib.Finpartition.BlockNestingLT`. -/
instance instDecidableRelBlockNestingLT (P : Finpartition s) : DecidableRel (BlockNestingLT P) :=
  fun B₁ B₂ ↦ decidable_of_iff _ (blockNestingLT_iff P B₁ B₂).symm

/-- Any block strictly enclosing another block has cardinality `> 1`. -/
theorem BlockNestingLT.one_lt_card_fst {P : Finpartition s} {B₁ B₂ : Finset α}
    (h : BlockNestingLT P B₁ B₂) : 1 < B₁.card := (blockMin_lt_blockMax_iff P h.1).mp <|
  h.2.2.1.trans ((blockMin_le_blockMax P h.2.1).trans_lt h.2.2.2)

private lemma BlockNestingLT.bounds {P : Finpartition s} {B₁ B₂ : Finset α}
    (h : BlockNestingLT P B₁ B₂) {x : α} (hx : x ∈ B₂) :
    blockMin P h.1 < x ∧ x < blockMax P h.1 :=
  ⟨h.2.2.1.trans_le (blockMin_le P h.2.1 hx), (le_blockMax P h.2.1 hx).trans_lt h.2.2.2⟩

/-- `PaperLib.Finpartition.BlockNestingLT` is irreflexive. -/
theorem blockNestingLT_irrefl (P : Finpartition s) (B : Finset α) : ¬ BlockNestingLT P B B :=
  fun h ↦ lt_irrefl _ h.2.2.1

/-- `PaperLib.Finpartition.BlockNestingLT` is asymmetric. -/
theorem BlockNestingLT.asymm {P : Finpartition s} {B₁ B₂ : Finset α}
    (h : BlockNestingLT P B₁ B₂) : ¬ BlockNestingLT P B₂ B₁ := fun h' ↦ lt_asymm h.2.2.1 h'.2.2.1

/-- `PaperLib.Finpartition.BlockNestingLT` is transitive. -/
theorem BlockNestingLT.trans {P : Finpartition s} {B₁ B₂ B₃ : Finset α}
    (h₁₂ : BlockNestingLT P B₁ B₂) (h₂₃ : BlockNestingLT P B₂ B₃) : BlockNestingLT P B₁ B₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1, h₂₃.2.2.2.trans h₁₂.2.2.2⟩

/-- Reflexive nesting partial order on blocks of `P`. -/
def BlockNestingLE (P : Finpartition s) (B₁ B₂ : Finset α) : Prop :=
  (B₁ ∈ P.parts ∧ B₁ = B₂) ∨ BlockNestingLT P B₁ B₂

theorem blockNestingLE_def (P : Finpartition s) (B₁ B₂ : Finset α) :
    BlockNestingLE P B₁ B₂ = ((B₁ ∈ P.parts ∧ B₁ = B₂) ∨ BlockNestingLT P B₁ B₂) := by rfl

@[simp, grind =] theorem blockNestingLE_iff (P : Finpartition s) (B₁ B₂ : Finset α) :
    BlockNestingLE P B₁ B₂ ↔ (B₁ ∈ P.parts ∧ B₁ = B₂) ∨ BlockNestingLT P B₁ B₂ := by rfl

/-- Decidability of `PaperLib.Finpartition.BlockNestingLE`. -/
instance instDecidableRelBlockNestingLE (P : Finpartition s) : DecidableRel (BlockNestingLE P) :=
  fun B₁ B₂ ↦ decidable_of_iff _ (blockNestingLE_iff P B₁ B₂).symm

/-- `PaperLib.Finpartition.BlockNestingLE` is reflexive on `P.parts`. -/
theorem blockNestingLE_refl (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    BlockNestingLE P B B := Or.inl ⟨hB, rfl⟩

/-- `PaperLib.Finpartition.BlockNestingLE` is antisymmetric. -/
theorem BlockNestingLE.antisymm {P : Finpartition s} {B₁ B₂ : Finset α}
    (h₁₂ : BlockNestingLE P B₁ B₂) (h₂₁ : BlockNestingLE P B₂ B₁) : B₁ = B₂ := by
  rcases h₁₂ with ⟨-, rfl⟩ | h1 <;> [rfl; rcases h₂₁ with ⟨-, rfl⟩ | h2 <;>
    [rfl; exact (h1.asymm h2).elim]]

/-- `PaperLib.Finpartition.BlockNestingLE` is transitive. -/
theorem BlockNestingLE.trans {P : Finpartition s} {B₁ B₂ B₃ : Finset α}
    (h₁₂ : BlockNestingLE P B₁ B₂) (h₂₃ : BlockNestingLE P B₂ B₃) : BlockNestingLE P B₁ B₃ := by
  rcases h₁₂ with ⟨-, rfl⟩ | h1 <;> [exact h₂₃; rcases h₂₃ with ⟨-, rfl⟩ | h2 <;>
    [exact Or.inr h1; exact Or.inr (h1.trans h2)]]

private lemma BlockNestingLE.snd_mem {P : Finpartition s} {B₁ B₂ : Finset α}
    (h : BlockNestingLE P B₁ B₂) : B₂ ∈ P.parts := h.elim (fun ⟨h1, heq⟩ ↦ heq ▸ h1) fun h ↦ h.2.1

/-- In a noncrossing partition `P`, `B` is inner iff some block strictly encloses `B`. -/
theorem IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT {P : Finpartition s}
    (hP : P.IsNoncrossing) (B : Finset α) : P.IsInnerBlock B ↔ ∃ A, BlockNestingLT P A B := by
  rw [hP.isInnerBlock_iff_forall]
  exact ⟨fun ⟨hB, A, hA, _, i, hiA, k, hkA, hf⟩ ↦ ⟨A, hA, hB,
      (blockMin_le P hA hiA).trans_lt (hf _ (blockMin_mem P hB)).1,
      (hf _ (blockMax_mem P hB)).2.trans_le (le_blockMax P hA hkA)⟩,
    fun ⟨A, hAB⟩ ↦ ⟨hAB.2.1, A, hAB.1, fun h ↦ blockNestingLT_irrefl P A (h ▸ hAB),
      _, blockMin_mem P hAB.1, _, blockMax_mem P hAB.1, fun _ hjB ↦ hAB.bounds hjB⟩⟩

/-- In a noncrossing partition `P`, `B` is outer iff `B ∈ P.parts` and no block encloses `B`. -/
theorem IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT {P : Finpartition s}
    (hP : P.IsNoncrossing) (B : Finset α) :
    P.IsOuterBlock B ↔ B ∈ P.parts ∧ ∀ A, ¬ BlockNestingLT P A B := by
  rw [isOuterBlock_iff, IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT hP, not_exists]

/-- `B₁` is a direct predecessor of `B₂` in the nesting order of `P`. -/
def IsDirectPredecessor (P : Finpartition s) (B₁ B₂ : Finset α) : Prop :=
  BlockNestingLT P B₁ B₂ ∧ ∀ B, BlockNestingLT P B₁ B → BlockNestingLT P B B₂ → False

theorem isDirectPredecessor_def (P : Finpartition s) (B₁ B₂ : Finset α) :
    IsDirectPredecessor P B₁ B₂ =
      (BlockNestingLT P B₁ B₂ ∧ ∀ B, BlockNestingLT P B₁ B → BlockNestingLT P B B₂ → False) := by
  rfl

@[grind =] theorem isDirectPredecessor_iff (P : Finpartition s) (B₁ B₂ : Finset α) :
    IsDirectPredecessor P B₁ B₂ ↔
      BlockNestingLT P B₁ B₂ ∧ ∀ B, BlockNestingLT P B₁ B → BlockNestingLT P B B₂ → False := by rfl

/-- Decidability of `PaperLib.Finpartition.IsDirectPredecessor`. -/
instance instDecidableRelIsDirectPredecessor (P : Finpartition s) :
    DecidableRel (IsDirectPredecessor P) := fun B₁ B₂ ↦ decidable_of_iff (BlockNestingLT P B₁ B₂ ∧
    ∀ B ∈ P.parts, BlockNestingLT P B₁ B → ¬ BlockNestingLT P B B₂) <| by
  rw [isDirectPredecessor_iff]; exact and_congr_right fun _ ↦
    ⟨fun h B h1 h2 ↦ h B h1.2.1 h1 h2, fun h B _ ↦ h B⟩

/-- Direct successors of `B` in the nesting forest of `P`. -/
def directSuccessors (P : Finpartition s) (B : Finset α) : Finset (Finset α) :=
  P.parts.filter (IsDirectPredecessor P B)

theorem directSuccessors_def (P : Finpartition s) (B : Finset α) :
    directSuccessors P B = P.parts.filter (IsDirectPredecessor P B) := by rfl

@[simp, grind =] theorem mem_directSuccessors_iff (P : Finpartition s) (B C : Finset α) :
    C ∈ directSuccessors P B ↔ IsDirectPredecessor P B C := by
  rw [directSuccessors_def, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨h.1.2.1, h⟩⟩

/-- Strict ancestors of any block in a noncrossing partition are linearly ordered. -/
theorem IsNoncrossing.blockNestingLE_or_blockNestingLE_of_blockNestingLT {P : Finpartition s}
    (hP : P.IsNoncrossing) {A B C : Finset α}
    (hAC : BlockNestingLT P A C) (hBC : BlockNestingLT P B C) :
    BlockNestingLE P A B ∨ BlockNestingLE P B A := by
  by_cases hAB : A = B; · exact Or.inl (Or.inl ⟨hAC.1, hAB⟩)
  have hstep {X Y : Finset α} (hXC : BlockNestingLT P X C) (hYC : BlockNestingLT P Y C)
      (hXY : X ≠ Y) (hlt : blockMin P hXC.1 < blockMin P hYC.1) : BlockNestingLT P X Y := by
    have hne : ∀ {x y}, x ∈ X → y ∈ Y → x ≠ y := fun hx hy h ↦
      Finset.disjoint_left.mp (P.disjoint hXC.1 hYC.1 hXY) hx (h ▸ hy)
    refine ⟨hXC.1, hYC.1, hlt, lt_of_le_of_ne (by_contra fun hcr ↦ hXY ?_)
      (hne (blockMax_mem P hXC.1) (blockMax_mem P hYC.1)).symm⟩
    exact isNoncrossing_iff.mp hP X hXC.1 Y hYC.1 _ (blockMin_mem P hXC.1) _ (blockMin_mem P hYC.1)
      _ (blockMax_mem P hXC.1) _ (blockMax_mem P hYC.1) hlt
      (hYC.2.2.1.trans ((blockMin_le_blockMax P hXC.2.1).trans_lt hXC.2.2.2)) (lt_of_not_ge hcr)
  rcases lt_or_gt_of_ne (show blockMin P hAC.1 ≠ blockMin P hBC.1 from fun h ↦
    Finset.disjoint_left.mp (P.disjoint hAC.1 hBC.1 hAB) (blockMin_mem P hAC.1)
      (h ▸ blockMin_mem P hBC.1)) with hlt | hlt
  · exact Or.inl (Or.inr (hstep hAC hBC hAB hlt))
  · exact Or.inr (Or.inr (hstep hBC hAC (Ne.symm hAB) hlt))

/-- Every inner block of a noncrossing partition has a unique direct predecessor. -/
theorem IsNoncrossing.existsUnique_isDirectPredecessor_of_isInnerBlock {P : Finpartition s}
    (hP : P.IsNoncrossing) {B : Finset α} (hB : P.IsInnerBlock B) :
    ∃! A, IsDirectPredecessor P A B := by
  obtain ⟨A₀, hA₀B⟩ := (IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT hP B).mp hB
  obtain ⟨A, -, hmax⟩ := (P.parts.filter fun A ↦ BlockNestingLT P A B).attach.exists_max_image
    (fun X ↦ blockMin P (Finset.mem_filter.mp X.property).1)
    (Finset.attach_nonempty_iff.mpr ⟨A₀, Finset.mem_filter.mpr ⟨hA₀B.1, hA₀B⟩⟩)
  have hAB : BlockNestingLT P A.val B := (Finset.mem_filter.mp A.property).2
  have hle : ∀ C, BlockNestingLT P C B → BlockNestingLE P C A.val := fun C hCB ↦ by
    rcases IsNoncrossing.blockNestingLE_or_blockNestingLE_of_blockNestingLT hP hCB hAB with
      hCA | (⟨-, h⟩ | hlt)
    · exact hCA
    · exact h ▸ blockNestingLE_refl P hAB.1
    · exact absurd hlt.2.2.1 (not_lt_of_ge
        (hmax ⟨C, Finset.mem_filter.mpr ⟨hCB.1, hCB⟩⟩ (Finset.mem_attach _ _)))
  refine ⟨A.val, ⟨hAB, fun C hAC hCB ↦ ?_⟩, fun A' hA' ↦ by_contra fun hne ↦ ?_⟩
  · rcases hle C hCB with ⟨-, h⟩ | hlt <;> [exact blockNestingLT_irrefl P C (h ▸ hAC);
      exact blockNestingLT_irrefl P C (hlt.trans hAC)]
  · rcases hle A' hA'.1 with ⟨-, h⟩ | hlt <;> [exact hne h; exact hA'.2 A.val hlt hAB]

/-- Unique direct predecessor of an inner block `B` in `P`. -/
noncomputable def directPredecessor (P : Finpartition s) (hP : P.IsNoncrossing) {B : Finset α}
    (hB : P.IsInnerBlock B) : Finset α :=
  (IsNoncrossing.existsUnique_isDirectPredecessor_of_isInnerBlock hP hB).choose

/-- `directPredecessor P hP hB` is a direct predecessor of `B`. -/
theorem isDirectPredecessor_directPredecessor (P : Finpartition s) (hP : P.IsNoncrossing)
    {B : Finset α} (hB : P.IsInnerBlock B) :
    IsDirectPredecessor P (directPredecessor P hP hB) B :=
  (IsNoncrossing.existsUnique_isDirectPredecessor_of_isInnerBlock hP hB).choose_spec.1

@[simp] theorem directPredecessor_eq_iff (P : Finpartition s) (hP : P.IsNoncrossing)
    {B A : Finset α} (hB : P.IsInnerBlock B) :
    directPredecessor P hP hB = A ↔ IsDirectPredecessor P A B :=
  ⟨fun h ↦ h ▸ isDirectPredecessor_directPredecessor P hP hB,
    fun h ↦ ((IsNoncrossing.existsUnique_isDirectPredecessor_of_isInnerBlock hP hB).choose_spec.2
      A h).symm⟩

/-- Every block of a noncrossing partition lies weakly inside a unique outer block. -/
theorem IsNoncrossing.existsUnique_isOuterBlock_blockNestingLE {P : Finpartition s}
    (hP : P.IsNoncrossing) {B : Finset α} (hB : B ∈ P.parts) :
    ∃! A, P.IsOuterBlock A ∧ BlockNestingLE P A B := by
  obtain ⟨A, -, hmin⟩ := (P.parts.filter fun A ↦ BlockNestingLE P A B).attach.exists_min_image
    (fun X ↦ blockMin P (Finset.mem_filter.mp X.property).1)
    (Finset.attach_nonempty_iff.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, blockNestingLE_refl P hB⟩⟩)
  have hAB : BlockNestingLE P A.val B := (Finset.mem_filter.mp A.property).2
  have hAo : P.IsOuterBlock A.val :=
    (IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hP _).mpr
      ⟨(Finset.mem_filter.mp A.property).1, fun C hCA ↦ not_lt_of_ge (hmin ⟨C, Finset.mem_filter.mpr
        ⟨hCA.1, BlockNestingLE.trans (Or.inr hCA) hAB⟩⟩ (Finset.mem_attach _ _)) hCA.2.2.1⟩
  refine ⟨A.val, ⟨hAo, hAB⟩, fun A' ⟨hA'o, hA'B⟩ ↦ ?_⟩
  have hnoA := ((IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hP _).mp hAo).2
  have hnoA' := ((IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hP _).mp hA'o).2
  rcases hAB with ⟨-, h1⟩ | h1
  · rcases hA'B with ⟨-, h2⟩ | h2
    · exact h2.trans h1.symm
    · rw [← h1] at h2; exact absurd h2 (hnoA A')
  · rcases hA'B with ⟨-, rfl⟩ | h2; · exact absurd h1 (hnoA' A.val)
    rcases IsNoncrossing.blockNestingLE_or_blockNestingLE_of_blockNestingLT hP h2 h1 with
      (⟨-, h⟩ | hlt) | (⟨-, h⟩ | hlt) <;> [exact h; exact absurd hlt (hnoA A'); exact h.symm;
        exact absurd hlt (hnoA' A.val)]
end BlockNesting

section PairOrSingleton
variable {α : Type*} [DecidableEq α] {s : Finset α}
/-- Every block of `P` has cardinality `1` or `2`. -/
def IsPairOrSingleton (P : Finpartition s) : Prop := ∀ B ∈ P.parts, B.card = 1 ∨ B.card = 2

theorem isPairOrSingleton_def (P : Finpartition s) :
    IsPairOrSingleton P = (∀ B ∈ P.parts, B.card = 1 ∨ B.card = 2) := by rfl

@[grind =] theorem isPairOrSingleton_iff (P : Finpartition s) :
    IsPairOrSingleton P ↔ ∀ B ∈ P.parts, B.card = 1 ∨ B.card = 2 := by rfl

/-- Decidability of `PaperLib.Finpartition.IsPairOrSingleton`. -/
instance instDecidablePredIsPairOrSingleton : DecidablePred (IsPairOrSingleton (s := s)) :=
  fun P ↦ decidable_of_iff _ (isPairOrSingleton_iff P).symm

/-- Support of the reduced partition $\tilde{P}$ (union of non-singleton blocks). -/
def reducedSupport (P : Finpartition s) : Finset α := (nonSingletonParts P).biUnion id

theorem reducedSupport_def (P : Finpartition s) :
    reducedSupport P = (nonSingletonParts P).biUnion id := by rfl

@[grind =] theorem mem_reducedSupport_iff (P : Finpartition s) (x : α) :
    x ∈ reducedSupport P ↔ ∃ B ∈ P.parts, 1 < B.card ∧ x ∈ B := by
  simp only [reducedSupport_def, Finset.mem_biUnion, mem_nonSingletonParts_iff, id_eq]; tauto

/-- Reduced partition $\tilde{P}$ obtained from `P` by removing all singleton blocks. -/
def reducedPartition (P : Finpartition s) : Finpartition (reducedSupport P) :=
  ofSubsetParts P (nonSingletonParts P) (Finset.filter_subset _ _)

@[simp, grind =] theorem reducedPartition_parts (P : Finpartition s) :
    (reducedPartition P).parts = nonSingletonParts P := by rfl

/-- For `IsPairOrSingleton P`,
`2 * (reducedPartition P).parts.card + numSingletons P = s.card`. -/
theorem IsPairOrSingleton.two_mul_card_reducedPartition_parts {P : Finpartition s}
    (hP : IsPairOrSingleton P) :
    2 * (reducedPartition P).parts.card + numSingletons P = s.card := by
  have hc : ∀ B ∈ nonSingletonParts P, B.card = 2 := fun B hB ↦ by
    rw [mem_nonSingletonParts_iff] at hB
    rcases (isPairOrSingleton_iff P).mp hP B hB.1 with h1 | h2 <;> [omega; exact h2]
  rw [← P.sum_card_parts, ← singletonParts_union_nonSingletonParts P,
    Finset.sum_union (disjoint_singletonParts_nonSingletonParts P),
    Finset.sum_const_nat (fun B hB ↦ ((mem_singletonParts_iff P B).mp hB).2),
    Finset.sum_const_nat hc, mul_one, mul_comm _ 2, reducedPartition_parts, numSingletons_def,
    add_comm]

/-- Erasing a point `x` from `P` by restricting to `s.erase x`. -/
def eraseSingleton (P : Finpartition s) (x : α) : Finpartition (s.erase x) :=
  P.restrict (s.erase_subset x)

theorem eraseSingleton_def (P : Finpartition s) (x : α) :
    eraseSingleton P x = P.restrict (s.erase_subset x) := by rfl

/-- Erasing `{x} ∈ P.parts` removes `{x}` from `P.parts`. -/
theorem parts_eraseSingleton {P : Finpartition s} {x : α} (hx : {x} ∈ P.parts) :
    (eraseSingleton P x).parts = P.parts.erase {x} := P.parts_restrict_erase_of_singleton_mem hx

/-- Erasing `{x} ∈ P.parts` leaves `reducedPartition.parts` unchanged. -/
theorem reducedPartition_parts_eraseSingleton {P : Finpartition s} {x : α} (hx : {x} ∈ P.parts) :
    (reducedPartition (eraseSingleton P x)).parts = (reducedPartition P).parts := by
  ext B; simp only [reducedPartition_parts, mem_nonSingletonParts_iff, parts_eraseSingleton hx,
    Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hB⟩, hgt⟩ ↦ ⟨hB, hgt⟩, fun ⟨hB, hgt⟩ ↦ ⟨⟨by rintro rfl; simp at hgt, hB⟩, hgt⟩⟩

/-- Erasing `{x} ∈ P.parts` decreases `numSingletons` by `1`. -/
theorem numSingletons_eraseSingleton {P : Finpartition s} {x : α} (hx : {x} ∈ P.parts) :
    numSingletons (eraseSingleton P x) + 1 = numSingletons P := by
  have hsp : singletonParts (eraseSingleton P x) = (singletonParts P).erase {x} := by
    ext B; simp only [mem_singletonParts_iff, parts_eraseSingleton hx, Finset.mem_erase]; tauto
  rw [numSingletons_def, numSingletons_def, hsp,
    Finset.card_erase_add_one ((mem_singletonParts_iff P {x}).mpr ⟨hx, Finset.card_singleton x⟩)]

/-- Inserting a singleton block `{x}` (`x ∈ s`) into a partition of `s.erase x`. -/
def insertSingleton {x : α} (P : Finpartition (s.erase x)) (hx : x ∈ s) : Finpartition s :=
  P.extend (Finset.singleton_nonempty x).ne_empty
    (Finset.disjoint_singleton_right.mpr (s.notMem_erase x))
    (by rw [Finset.union_singleton, Finset.insert_erase hx])

theorem insertSingleton_def {x : α} (P : Finpartition (s.erase x)) (hx : x ∈ s) :
    insertSingleton P hx = P.extend (Finset.singleton_nonempty x).ne_empty
      (Finset.disjoint_singleton_right.mpr (s.notMem_erase x))
      (by rw [Finset.union_singleton, Finset.insert_erase hx]) := by rfl

@[simp, grind =] theorem parts_insertSingleton {x : α} (P : Finpartition (s.erase x))
    (hx : x ∈ s) : (insertSingleton P hx).parts = insert {x} P.parts := P.extend_parts _ _ _

@[simp] theorem eraseSingleton_insertSingleton {x : α} (P : Finpartition (s.erase x))
    (hx : x ∈ s) : eraseSingleton (insertSingleton P hx) x = P := P.restrict_extend _ _ _

/-- `insertSingleton` is a left inverse to `eraseSingleton` when `{x} ∈ P.parts`. -/
theorem insertSingleton_eraseSingleton {P : Finpartition s} {x : α} (hx : {x} ∈ P.parts) :
    insertSingleton (eraseSingleton P x) (P.le hx (Finset.mem_singleton_self x)) = P := by
  ext B; rw [parts_insertSingleton, parts_eraseSingleton hx, Finset.insert_erase hx]
end PairOrSingleton

section OrderedSubclasses
variable {α : Type*} [LinearOrder α] {s : Finset α}
/-- Noncrossing partition with pair or singleton blocks ($\mathcal{NC}_2^1(s)$). -/
def IsNoncrossingPairOrSingleton (P : Finpartition s) : Prop :=
  P.IsNoncrossing ∧ IsPairOrSingleton P

theorem isNoncrossingPairOrSingleton_def (P : Finpartition s) :
    IsNoncrossingPairOrSingleton P = (P.IsNoncrossing ∧ IsPairOrSingleton P) := by rfl

@[simp, grind =] theorem isNoncrossingPairOrSingleton_iff (P : Finpartition s) :
    IsNoncrossingPairOrSingleton P ↔ P.IsNoncrossing ∧ IsPairOrSingleton P := by rfl

/-- Decidability of `PaperLib.Finpartition.IsNoncrossingPairOrSingleton`. -/
instance instDecidablePredIsNoncrossingPairOrSingleton :
    DecidablePred (IsNoncrossingPairOrSingleton (s := s)) :=
  fun P ↦ decidable_of_iff _ (isNoncrossingPairOrSingleton_iff P).symm

/-- Noncrossing pair-or-singleton partition with no outer singletons ($\mathcal{NC}_2^{1,i}(s)$). -/
def IsInnerSingletonNC (P : Finpartition s) : Prop :=
  IsNoncrossingPairOrSingleton P ∧ ∀ B ∈ P.parts, B.card = 1 → P.IsInnerBlock B

theorem isInnerSingletonNC_def (P : Finpartition s) : IsInnerSingletonNC P =
    (IsNoncrossingPairOrSingleton P ∧ ∀ B ∈ P.parts, B.card = 1 → P.IsInnerBlock B) := by rfl

@[grind =] theorem isInnerSingletonNC_iff (P : Finpartition s) : IsInnerSingletonNC P ↔
    IsNoncrossingPairOrSingleton P ∧ ∀ B ∈ P.parts, B.card = 1 → P.IsInnerBlock B := by rfl

/-- Decidability of `PaperLib.Finpartition.IsInnerSingletonNC`. -/
instance instDecidablePredIsInnerSingletonNC : DecidablePred (IsInnerSingletonNC (s := s)) :=
  fun P ↦ decidable_of_iff _ (isInnerSingletonNC_iff P).symm

/-- Every partition in $\mathcal{NC}_2^{1,i}(s)$ is noncrossing. -/
theorem IsInnerSingletonNC.isNoncrossing {P : Finpartition s} (hP : IsInnerSingletonNC P) :
    P.IsNoncrossing :=
  ((isNoncrossingPairOrSingleton_iff P).mp ((isInnerSingletonNC_iff P).mp hP).1).1

/-- Noncrossing pair-or-singleton partition with outer pairs and inner singletons. -/
def IsOuterPairInnerSingletonNC (P : Finpartition s) : Prop :=
  IsInnerSingletonNC P ∧ ∀ B ∈ P.parts, B.card = 2 → P.IsOuterBlock B

theorem isOuterPairInnerSingletonNC_def (P : Finpartition s) : IsOuterPairInnerSingletonNC P =
    (IsInnerSingletonNC P ∧ ∀ B ∈ P.parts, B.card = 2 → P.IsOuterBlock B) := by rfl

@[grind =] theorem isOuterPairInnerSingletonNC_iff (P : Finpartition s) :
    IsOuterPairInnerSingletonNC P ↔
      IsInnerSingletonNC P ∧ ∀ B ∈ P.parts, B.card = 2 → P.IsOuterBlock B := by rfl

/-- Decidability of `PaperLib.Finpartition.IsOuterPairInnerSingletonNC`. -/
instance instDecidablePredIsOuterPairInnerSingletonNC :
    DecidablePred (IsOuterPairInnerSingletonNC (s := s)) :=
  fun P ↦ decidable_of_iff _ (isOuterPairInnerSingletonNC_iff P).symm

/-- Finset $\mathcal{NC}(s)$ of all noncrossing partitions of `s`. -/
noncomputable def noncrossingPartitions (s : Finset α) : Finset (Finpartition s) :=
  Finset.univ.filter IsNoncrossing

theorem noncrossingPartitions_def (s : Finset α) :
    noncrossingPartitions s = Finset.univ.filter IsNoncrossing := by rfl

@[simp, grind =] theorem mem_noncrossingPartitions_iff {P : Finpartition s} :
    P ∈ noncrossingPartitions s ↔ P.IsNoncrossing := by simp [noncrossingPartitions_def]

/-- Finset $\mathcal{NC}_2(s)$ of all noncrossing pair partitions of `s`. -/
noncomputable def noncrossingPairPartitions (s : Finset α) : Finset (Finpartition s) :=
  Finset.univ.filter fun P ↦ P.IsNoncrossing ∧ P.IsPairing

theorem noncrossingPairPartitions_def (s : Finset α) :
    noncrossingPairPartitions s = Finset.univ.filter fun P ↦ P.IsNoncrossing ∧ P.IsPairing := by rfl

@[simp, grind =] theorem mem_noncrossingPairPartitions_iff {P : Finpartition s} :
    P ∈ noncrossingPairPartitions s ↔ P.IsNoncrossing ∧ P.IsPairing := by
  simp [noncrossingPairPartitions_def]

/-- Finset $\mathcal{NC}_2^{1,i}(s)$ of inner-singleton noncrossing pair-or-singleton partitions. -/
noncomputable def innerSingletonNCPartitions (s : Finset α) : Finset (Finpartition s) :=
  Finset.univ.filter IsInnerSingletonNC

theorem innerSingletonNCPartitions_def (s : Finset α) :
    innerSingletonNCPartitions s = Finset.univ.filter IsInnerSingletonNC := by rfl

@[simp, grind =] theorem mem_innerSingletonNCPartitions_iff {P : Finpartition s} :
    P ∈ innerSingletonNCPartitions s ↔ IsInnerSingletonNC P := by
  simp [innerSingletonNCPartitions_def]

/-- Finset $\mathcal{NC}_{2,o}^{1,i}(s)$ of outer-pair inner-singleton noncrossing partitions. -/
noncomputable def outerPairInnerSingletonNCPartitions (s : Finset α) : Finset (Finpartition s) :=
  Finset.univ.filter IsOuterPairInnerSingletonNC

theorem outerPairInnerSingletonNCPartitions_def (s : Finset α) :
    outerPairInnerSingletonNCPartitions s = Finset.univ.filter IsOuterPairInnerSingletonNC := by rfl

@[simp, grind =] theorem mem_outerPairInnerSingletonNCPartitions_iff {P : Finpartition s} :
    P ∈ outerPairInnerSingletonNCPartitions s ↔ IsOuterPairInnerSingletonNC P := by
  simp [outerPairInnerSingletonNCPartitions_def]

@[simp] theorem reducedPartition_isNoncrossing_iff (P : Finpartition s) :
    (reducedPartition P).IsNoncrossing ↔ P.IsNoncrossing :=
  ⟨fun hred ↦ isNoncrossing_iff.mpr fun B hB C hC a ha b hb c hc d hd hab hbc hcd ↦
      isNoncrossing_iff.mp hred B ((mem_nonSingletonParts_iff P B).mpr
          ⟨hB, Finset.one_lt_card.mpr ⟨a, ha, c, hc, (hab.trans hbc).ne⟩⟩)
        C ((mem_nonSingletonParts_iff P C).mpr
          ⟨hC, Finset.one_lt_card.mpr ⟨b, hb, d, hd, (hbc.trans hcd).ne⟩⟩)
        a ha b hb c hc d hd hab hbc hcd,
    fun hP ↦ isNoncrossing_iff.mpr fun B hB C hC a ha b hb c hc d hd hab hbc hcd ↦
      isNoncrossing_iff.mp hP B ((mem_nonSingletonParts_iff P B).mp hB).1
        C ((mem_nonSingletonParts_iff P C).mp hC).1 a ha b hb c hc d hd hab hbc hcd⟩

/-- For `IsNoncrossingPairOrSingleton P`, `reducedPartition P` is a pairing. -/
theorem IsNoncrossingPairOrSingleton.reducedPartition_isPairing {P : Finpartition s}
    (hP : IsNoncrossingPairOrSingleton P) : (reducedPartition P).IsPairing :=
  isPairing_iff.mpr fun B hB ↦ by
    rw [reducedPartition_parts, mem_nonSingletonParts_iff] at hB
    rcases ((isNoncrossingPairOrSingleton_iff P).mp hP).2 B hB.1 with h1 | h2 <;> [omega; exact h2]

/-- Strict nesting in `reducedPartition P` holds iff it holds in `P` and `1 < B.card`. -/
theorem blockNestingLT_reducedPartition_iff (P : Finpartition s) (A B : Finset α) :
    BlockNestingLT (reducedPartition P) A B ↔ BlockNestingLT P A B ∧ 1 < B.card :=
  ⟨fun ⟨hA, hB, hmin, hmax⟩ ↦
      ⟨⟨((mem_nonSingletonParts_iff P A).mp hA).1, ((mem_nonSingletonParts_iff P B).mp hB).1,
        hmin, hmax⟩, ((mem_nonSingletonParts_iff P B).mp hB).2⟩,
    fun ⟨hAB, hBgt⟩ ↦ ⟨(mem_nonSingletonParts_iff P A).mpr ⟨hAB.1, hAB.one_lt_card_fst⟩,
      (mem_nonSingletonParts_iff P B).mpr ⟨hAB.2.1, hBgt⟩, hAB.2.2.1, hAB.2.2.2⟩⟩

/-- Inner blocks of `reducedPartition P` are the non-singleton inner blocks of `P`. -/
theorem IsNoncrossing.isInnerBlock_reducedPartition_iff {P : Finpartition s}
    (hP : P.IsNoncrossing) (B : Finset α) :
    (reducedPartition P).IsInnerBlock B ↔ P.IsInnerBlock B ∧ 1 < B.card := by
  rw [IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT
      ((reducedPartition_isNoncrossing_iff P).mpr hP),
    IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT hP]
  simp only [blockNestingLT_reducedPartition_iff, exists_and_right]

/-- Outer blocks of `reducedPartition P` are the non-singleton outer blocks of `P`. -/
theorem IsNoncrossing.isOuterBlock_reducedPartition_iff {P : Finpartition s}
    (hP : P.IsNoncrossing) (B : Finset α) :
    (reducedPartition P).IsOuterBlock B ↔ P.IsOuterBlock B ∧ 1 < B.card := by
  simp only [isOuterBlock_iff, reducedPartition_parts, mem_nonSingletonParts_iff,
    IsNoncrossing.isInnerBlock_reducedPartition_iff hP]; tauto

/-- In `P ∈ NC₂^{1,i}(s)`, the direct predecessor of any inner block has cardinality `2`. -/
theorem IsInnerSingletonNC.directPredecessor_card_eq_two {P : Finpartition s}
    (hP : IsInnerSingletonNC P) {B : Finset α} (hB : P.IsInnerBlock B) :
    (directPredecessor P hP.isNoncrossing hB).card = 2 := by
  have hdp := isDirectPredecessor_directPredecessor P hP.isNoncrossing hB
  have hgt := hdp.1.one_lt_card_fst
  rcases ((isNoncrossingPairOrSingleton_iff P).mp ((isInnerSingletonNC_iff P).mp hP).1).2
    _ hdp.1.1 with h1 | h2 <;> [omega; exact h2]

/-- In `P ∈ NC₂^{1,i}(s)`, each inner block's direct predecessor lies in `reducedPartition P`. -/
theorem IsInnerSingletonNC.directPredecessor_mem_reducedPartition {P : Finpartition s}
    (hP : IsInnerSingletonNC P) {B : Finset α} (hB : P.IsInnerBlock B) :
    directPredecessor P hP.isNoncrossing hB ∈ (reducedPartition P).parts :=
  (mem_nonSingletonParts_iff P _).mpr
    ⟨(isDirectPredecessor_directPredecessor P hP.isNoncrossing hB).1.1,
      by rw [hP.directPredecessor_card_eq_two hB]; omega⟩

/-- Strict nesting in `eraseSingleton P x` when `{x} ∈ P.parts`. -/
theorem blockNestingLT_eraseSingleton_iff {P : Finpartition s} {x : α} (hx : {x} ∈ P.parts)
    (A B : Finset α) :
    BlockNestingLT (eraseSingleton P x) A B ↔ BlockNestingLT P A B ∧ B ≠ {x} := by
  refine ⟨fun ⟨hA, hB, hmin, hmax⟩ ↦ ?_, fun ⟨hAB, hBne⟩ ↦ ?_⟩
  · rw [parts_eraseSingleton hx, Finset.mem_erase] at hA hB; exact ⟨⟨hA.2, hB.2, hmin, hmax⟩, hB.1⟩
  · have hAne : A ≠ {x} := by rintro rfl; have hgt := hAB.one_lt_card_fst; simp at hgt
    exact ⟨(parts_eraseSingleton hx).symm ▸ Finset.mem_erase.mpr ⟨hAne, hAB.1⟩,
      (parts_eraseSingleton hx).symm ▸ Finset.mem_erase.mpr ⟨hBne, hAB.2.1⟩, hAB.2.2.1, hAB.2.2.2⟩

/-- Erasing a singleton block preserves `IsInnerSingletonNC`. -/
theorem IsInnerSingletonNC.eraseSingleton {P : Finpartition s} (hP : IsInnerSingletonNC P)
    {x : α} (hx : {x} ∈ P.parts) : IsInnerSingletonNC (eraseSingleton P x) := by
  rw [isInnerSingletonNC_iff, isNoncrossingPairOrSingleton_iff] at hP ⊢
  have hnc : (PaperLib.Finpartition.eraseSingleton P x).IsNoncrossing :=
    hP.1.1.restrict (s.erase_subset x)
  refine ⟨⟨hnc, fun B hB ↦ hP.1.2 B (Finset.mem_of_mem_erase (parts_eraseSingleton hx ▸ hB))⟩,
    fun B hB h1 ↦ ?_⟩
  rw [parts_eraseSingleton hx, Finset.mem_erase] at hB
  obtain ⟨A, hAB⟩ :=
    (IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT hP.1.1 B).mp (hP.2 B hB.2 h1)
  exact (IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT hnc B).mpr
    ⟨A, (blockNestingLT_eraseSingleton_iff hx A B).mpr ⟨hAB, hB.1⟩⟩

/-- Erasing a singleton block preserves `IsOuterPairInnerSingletonNC`. -/
theorem IsOuterPairInnerSingletonNC.eraseSingleton {P : Finpartition s}
    (hP : IsOuterPairInnerSingletonNC P) {x : α} (hx : {x} ∈ P.parts) :
    IsOuterPairInnerSingletonNC (eraseSingleton P x) := by
  rw [isOuterPairInnerSingletonNC_iff] at hP ⊢
  have hnc : (PaperLib.Finpartition.eraseSingleton P x).IsNoncrossing :=
    hP.1.isNoncrossing.restrict (s.erase_subset x)
  refine ⟨hP.1.eraseSingleton hx, fun B hB h2 ↦
    (IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hnc B).mpr ⟨hB, fun A hAB ↦ ?_⟩⟩
  rw [parts_eraseSingleton hx, Finset.mem_erase] at hB
  exact ((IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hP.1.isNoncrossing B).mp
      (hP.2 B hB.2 h2)).2 A
    ((blockNestingLT_eraseSingleton_iff hx A B).mp hAB).1

/-- Inserting `{x}` strictly enclosed by a block of `P` preserves `IsInnerSingletonNC`. -/
theorem IsInnerSingletonNC.insertSingleton {x : α} {P : Finpartition (s.erase x)}
    (hP : IsInnerSingletonNC P) (hx : x ∈ s)
    (henc : ∃ (A : Finset α) (hA : A ∈ P.parts), blockMin P hA < x ∧ x < blockMax P hA) :
    IsInnerSingletonNC (insertSingleton P hx) := by
  rw [isInnerSingletonNC_iff, isNoncrossingPairOrSingleton_iff] at hP ⊢
  have hnc : (PaperLib.Finpartition.insertSingleton P hx).IsNoncrossing :=
    hP.1.1.extend_singleton _ _ _
  refine ⟨⟨hnc, fun B hB ↦ by
      rcases Finset.mem_insert.mp (parts_insertSingleton P hx ▸ hB) with rfl | hB
      · exact Or.inl (Finset.card_singleton x)
      · exact hP.1.2 B hB⟩,
    fun B hB h1 ↦ (IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT hnc B).mpr ?_⟩
  rcases Finset.mem_insert.mp (parts_insertSingleton P hx ▸ hB) with rfl | hB
  · obtain ⟨A, hA, hmin, hmax⟩ := henc
    exact ⟨A, (parts_insertSingleton P hx).symm ▸ Finset.mem_insert_of_mem hA, by simp,
      by simpa only [blockMin_def, Finset.min'_singleton] using hmin,
      by simpa only [blockMax_def, Finset.max'_singleton] using hmax⟩
  · obtain ⟨A, hAB⟩ :=
      (IsNoncrossing.isInnerBlock_iff_exists_blockNestingLT hP.1.1 B).mp (hP.2 B hB h1)
    exact ⟨A, (parts_insertSingleton P hx).symm ▸ Finset.mem_insert_of_mem hAB.1,
      (parts_insertSingleton P hx).symm ▸ Finset.mem_insert_of_mem hB, hAB.2.2.1, hAB.2.2.2⟩

/-- Inserting `{x}` strictly enclosed by a block of `P` preserves `IsOuterPairInnerSingletonNC`. -/
theorem IsOuterPairInnerSingletonNC.insertSingleton {x : α} {P : Finpartition (s.erase x)}
    (hP : IsOuterPairInnerSingletonNC P) (hx : x ∈ s)
    (henc : ∃ (A : Finset α) (hA : A ∈ P.parts), blockMin P hA < x ∧ x < blockMax P hA) :
    IsOuterPairInnerSingletonNC (insertSingleton P hx) := by
  rw [isOuterPairInnerSingletonNC_iff] at hP ⊢; have hinner := hP.1.insertSingleton hx henc
  refine ⟨hinner, fun B hB h2 ↦
    (IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hinner.isNoncrossing B).mpr
      ⟨hB, fun A hAB ↦ ?_⟩⟩
  have hBp : B ∈ P.parts := (Finset.mem_insert.mp (parts_insertSingleton P hx ▸ hB)).resolve_left
    (by rintro rfl; simp at h2)
  have hAp : A ∈ P.parts := (Finset.mem_insert.mp (parts_insertSingleton P hx ▸ hAB.1)).resolve_left
    (by rintro rfl; have hgt := hAB.one_lt_card_fst; simp at hgt)
  exact ((IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hP.1.isNoncrossing B).mp
      (hP.2 B hBp h2)).2 A
    ⟨hAp, hBp, hAB.2.2.1, hAB.2.2.2⟩
end OrderedSubclasses

section SubtreesAndTreeVolume
variable {α : Type*} [LinearOrder α] {s t : Finset α}
/-- Blocks of `P` lying weakly inside `B` in the nesting order. -/
def subtreeParts (P : Finpartition s) (B : Finset α) : Finset (Finset α) :=
  P.parts.filter (BlockNestingLE P B)

theorem subtreeParts_def (P : Finpartition s) (B : Finset α) :
    subtreeParts P B = P.parts.filter (BlockNestingLE P B) := by rfl

@[simp, grind =] theorem mem_subtreeParts_iff (P : Finpartition s) (B C : Finset α) :
    C ∈ subtreeParts P B ↔ BlockNestingLE P B C := by
  rw [subtreeParts_def, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨h.snd_mem, h⟩⟩

/-- Blocks of `P` lying strictly inside `B` in the nesting order. -/
def strictSubtreeParts (P : Finpartition s) (B : Finset α) : Finset (Finset α) :=
  P.parts.filter (BlockNestingLT P B)

theorem strictSubtreeParts_def (P : Finpartition s) (B : Finset α) :
    strictSubtreeParts P B = P.parts.filter (BlockNestingLT P B) := by rfl

@[simp, grind =] theorem mem_strictSubtreeParts_iff (P : Finpartition s) (B C : Finset α) :
    C ∈ strictSubtreeParts P B ↔ BlockNestingLT P B C := by
  rw [strictSubtreeParts_def, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Support of `subtreePartition P B`. -/
def subtreeSupport (P : Finpartition s) (B : Finset α) : Finset α :=
  (subtreeParts P B).biUnion id

theorem subtreeSupport_def (P : Finpartition s) (B : Finset α) :
    subtreeSupport P B = (subtreeParts P B).biUnion id := by rfl

@[grind =] theorem mem_subtreeSupport_iff (P : Finpartition s) (B : Finset α) (x : α) :
    x ∈ subtreeSupport P B ↔ ∃ C, BlockNestingLE P B C ∧ x ∈ C := by
  simp only [subtreeSupport_def, Finset.mem_biUnion, mem_subtreeParts_iff, id_eq]

/-- Support of `strictSubtreePartition P B`. -/
def strictSubtreeSupport (P : Finpartition s) (B : Finset α) : Finset α :=
  (strictSubtreeParts P B).biUnion id

theorem strictSubtreeSupport_def (P : Finpartition s) (B : Finset α) :
    strictSubtreeSupport P B = (strictSubtreeParts P B).biUnion id := by rfl

@[grind =] theorem mem_strictSubtreeSupport_iff (P : Finpartition s) (B : Finset α) (x : α) :
    x ∈ strictSubtreeSupport P B ↔ ∃ C, BlockNestingLT P B C ∧ x ∈ C := by
  simp only [strictSubtreeSupport_def, Finset.mem_biUnion, mem_strictSubtreeParts_iff, id_eq]

/-- Sub-partition of `P` consisting of `B` and all blocks strictly enclosed by `B`. -/
def subtreePartition (P : Finpartition s) (B : Finset α) : Finpartition (subtreeSupport P B) :=
  ofSubsetParts P (subtreeParts P B) (Finset.filter_subset _ _)

@[simp, grind =] theorem subtreePartition_parts (P : Finpartition s) (B : Finset α) :
    (subtreePartition P B).parts = subtreeParts P B := by rfl

/-- Sub-partition of `P` consisting of all blocks strictly enclosed by `B`. -/
def strictSubtreePartition (P : Finpartition s) (B : Finset α) :
    Finpartition (strictSubtreeSupport P B) :=
  ofSubsetParts P (strictSubtreeParts P B) (Finset.filter_subset _ _)

@[simp, grind =] theorem strictSubtreePartition_parts (P : Finpartition s) (B : Finset α) :
    (strictSubtreePartition P B).parts = strictSubtreeParts P B := by rfl

private lemma subtreeParts_eq_of_downClosed {P : Finpartition s} {Q : Finpartition t}
    (hQP : Q.parts ⊆ P.parts) (hcl : ∀ C ∈ Q.parts, ∀ D, BlockNestingLT P C D → D ∈ Q.parts)
    {C : Finset α} (hC : C ∈ Q.parts) : subtreeParts Q C = subtreeParts P C := by
  ext D; simp only [mem_subtreeParts_iff, blockNestingLE_iff, blockNestingLT_iff, blockMin_def,
    blockMax_def]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hQP h1, h2⟩)
      fun ⟨h1, h2, h3, h4⟩ ↦ Or.inr ⟨hQP h1, hQP h2, h3, h4⟩,
    fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ Or.inl ⟨hC, h2⟩)
      fun ⟨h1, h2, h3, h4⟩ ↦ Or.inr ⟨hC, hcl C hC D ⟨h1, h2, h3, h4⟩, h3, h4⟩⟩

/-- Single-node factor in the recursive tree volume: `1` for `k ≤ 1` and `γ k` for `1 < k`. -/
def treeVolumeFactor (γ : ℕ → ℝ) (k : ℕ) : ℝ := if k ≤ 1 then 1 else γ k

theorem treeVolumeFactor_def (γ : ℕ → ℝ) (k : ℕ) :
    treeVolumeFactor γ k = if k ≤ 1 then 1 else γ k := by rfl

@[simp, grind =] theorem treeVolumeFactor_zero (γ : ℕ → ℝ) : treeVolumeFactor γ 0 = 1 := by
  simp [treeVolumeFactor_def]

@[simp, grind =] theorem treeVolumeFactor_one (γ : ℕ → ℝ) : treeVolumeFactor γ 1 = 1 := by
  simp [treeVolumeFactor_def]

/-- For `1 < k`, `treeVolumeFactor γ k = γ k`. -/
theorem treeVolumeFactor_of_one_lt (γ : ℕ → ℝ) {k : ℕ} (hk : 1 < k) :
    treeVolumeFactor γ k = γ k := by simp [treeVolumeFactor_def, Nat.not_le.mpr hk]

/-- Tree volume $V_\gamma(P) = \prod_{B \in P} \mathrm{treeVolumeFactor}\ \gamma\ |T_P(B)|$. -/
def treeVolume (γ : ℕ → ℝ) (P : Finpartition s) : ℝ :=
  ∏ B ∈ P.parts, treeVolumeFactor γ (subtreeParts P B).card

theorem treeVolume_def (γ : ℕ → ℝ) (P : Finpartition s) :
    treeVolume γ P = ∏ B ∈ P.parts, treeVolumeFactor γ (subtreeParts P B).card := by rfl

/-- Two partitions with identical `parts` have equal tree volumes. -/
theorem treeVolume_eq_of_parts_eq (γ : ℕ → ℝ) {P : Finpartition s} {Q : Finpartition t}
    (hparts : P.parts = Q.parts) : treeVolume γ P = treeVolume γ Q := by
  rw [treeVolume_def, treeVolume_def, hparts]
  exact Finset.prod_congr rfl fun B _ ↦ congrArg (fun S : Finset (Finset α) ↦
    treeVolumeFactor γ S.card) (Finset.ext fun C ↦ by
      simp only [mem_subtreeParts_iff, blockNestingLE_iff, blockNestingLT_iff, blockMin_def,
        blockMax_def, hparts])

/-- Base case: any partition with at most one block has tree volume `1`. -/
theorem treeVolume_eq_one_of_card_parts_le_one (γ : ℕ → ℝ) {P : Finpartition s}
    (hcard : P.parts.card ≤ 1) : treeVolume γ P = 1 := by
  rw [treeVolume_def]; exact Finset.prod_eq_one fun B _ ↦ by
    have hle : (subtreeParts P B).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
    simp [treeVolumeFactor_def, hle]

/-- Forest multiplicativity: tree volume equals the product over outer-block subtrees. -/
theorem treeVolume_eq_prod_outerBlocks (γ : ℕ → ℝ) {P : Finpartition s} (hP : P.IsNoncrossing) :
    treeVolume γ P = ∏ B ∈ P.outerBlocks, treeVolume γ (subtreePartition P B) := by
  have hunion : P.outerBlocks.biUnion (subtreeParts P) = P.parts := by
    ext C; simp only [Finset.mem_biUnion, mem_outerBlocks_iff, mem_subtreeParts_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.snd_mem, fun hC ↦
      let ⟨A, hA, _⟩ := IsNoncrossing.existsUnique_isOuterBlock_blockNestingLE hP hC
      ⟨A, hA.1, hA.2⟩⟩
  have hdisj : Set.PairwiseDisjoint (P.outerBlocks : Set (Finset α)) (subtreeParts P) :=
    fun B₁ hB₁ B₂ hB₂ hne ↦ Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ hne <| by
      obtain ⟨_, _, hu⟩ := IsNoncrossing.existsUnique_isOuterBlock_blockNestingLE hP
        (Finset.filter_subset _ _ hC₁)
      exact (hu B₁ ⟨(P.mem_outerBlocks_iff B₁).mp hB₁, (mem_subtreeParts_iff P B₁ C).mp hC₁⟩).trans
        (hu B₂ ⟨(P.mem_outerBlocks_iff B₂).mp hB₂, (mem_subtreeParts_iff P B₂ C).mp hC₂⟩).symm
  rw [treeVolume_def, ← hunion, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun B _ ↦ ?_; rw [treeVolume_def, subtreePartition_parts]
  exact Finset.prod_congr rfl fun C hC ↦ by
    rw [subtreeParts_eq_of_downClosed (Q := subtreePartition P B) (Finset.filter_subset _ _)
      (fun _ hX _ hXD ↦ (mem_subtreeParts_iff P B _).mpr
        (((mem_subtreeParts_iff P B _).mp hX).trans (Or.inr hXD))) hC]

/-- Single-outer-block recursion in terms of `strictSubtreePartition`. -/
theorem treeVolume_eq_mul_strictSubtreePartition (γ : ℕ → ℝ) {P : Finpartition s} {B : Finset α}
    (hP : P.IsNoncrossing) (houter : P.outerBlocks = {B}) :
    treeVolume γ P =
      treeVolumeFactor γ P.parts.card * treeVolume γ (strictSubtreePartition P B) := by
  have hBmem : B ∈ P.parts := P.outerBlocks_subset_parts (houter ▸ Finset.mem_singleton_self B)
  have hsub : subtreeParts P B = P.parts := by
    ext C; rw [mem_subtreeParts_iff]; refine ⟨BlockNestingLE.snd_mem, fun hC ↦ ?_⟩
    obtain ⟨A, ⟨hAo, hAC⟩, _⟩ := IsNoncrossing.existsUnique_isOuterBlock_blockNestingLE hP hC
    exact (Finset.mem_singleton.mp (houter ▸ (P.mem_outerBlocks_iff A).mpr hAo)) ▸ hAC
  have hstrict : strictSubtreeParts P B = P.parts.erase B := by
    ext C; rw [mem_strictSubtreeParts_iff, Finset.mem_erase, ← hsub, mem_subtreeParts_iff,
      blockNestingLE_iff]
    refine ⟨fun h ↦ ⟨fun heq ↦ blockNestingLT_irrefl P _ (heq ▸ h), Or.inr h⟩, fun ⟨hne, h⟩ ↦ ?_⟩
    rcases h with ⟨-, rfl⟩ | hlt <;> [exact (hne rfl).elim; exact hlt]
  rw [treeVolume_def, ← Finset.mul_prod_erase P.parts _ hBmem, hsub, ← hstrict,
    treeVolume_def, strictSubtreePartition_parts]
  exact congrArg _ (Finset.prod_congr rfl fun C hC ↦ by
    rw [subtreeParts_eq_of_downClosed (Q := strictSubtreePartition P B) (Finset.filter_subset _ _)
      (fun _ hX _ hXD ↦ (mem_strictSubtreeParts_iff P B _).mpr
        (((mem_strictSubtreeParts_iff P B _).mp hX).trans hXD)) hC])

/-- Single-outer-block recursion in terms of `directSuccessors`. -/
theorem treeVolume_eq_mul_prod_directSuccessors (γ : ℕ → ℝ) {P : Finpartition s} {B : Finset α}
    (hP : P.IsNoncrossing) (houter : P.outerBlocks = {B}) :
    treeVolume γ P = treeVolumeFactor γ P.parts.card *
      ∏ C ∈ directSuccessors P B, treeVolume γ (subtreePartition P C) := by
  have hstrict_nc : (strictSubtreePartition P B).IsNoncrossing :=
    isNoncrossing_iff.mpr fun X hX Y hY a ha b hb c hc d hd h1 h2 h3 ↦
      isNoncrossing_iff.mp hP X (Finset.filter_subset _ _ hX) Y (Finset.filter_subset _ _ hY)
        a ha b hb c hc d hd h1 h2 h3
  have houter_strict : (strictSubtreePartition P B).outerBlocks = directSuccessors P B := by
    ext C; rw [mem_outerBlocks_iff,
      IsNoncrossing.isOuterBlock_iff_forall_not_blockNestingLT hstrict_nc,
      mem_directSuccessors_iff, isDirectPredecessor_iff, strictSubtreePartition_parts,
      mem_strictSubtreeParts_iff]
    refine and_congr_right fun hBC ↦ ⟨fun h A hBA hAC ↦ h A
      ⟨(mem_strictSubtreeParts_iff P B A).mpr hBA, (mem_strictSubtreeParts_iff P B C).mpr hBC,
        hAC.2.2.1, hAC.2.2.2⟩, fun h A hAC ↦ ?_⟩
    have hBA := (mem_strictSubtreeParts_iff P B A).mp hAC.1
    exact h A hBA ⟨hBA.2.1, hBC.2.1, hAC.2.2.1, hAC.2.2.2⟩
  rw [treeVolume_eq_mul_strictSubtreePartition γ hP houter,
    treeVolume_eq_prod_outerBlocks γ hstrict_nc, houter_strict]
  refine congrArg _ (Finset.prod_congr rfl fun C hC ↦ treeVolume_eq_of_parts_eq γ ?_)
  rw [subtreePartition_parts, subtreePartition_parts]
  exact subtreeParts_eq_of_downClosed (Q := strictSubtreePartition P B) (Finset.filter_subset _ _)
    (fun _ hX _ hXD ↦ (mem_strictSubtreeParts_iff P B _).mpr
      (((mem_strictSubtreeParts_iff P B _).mp hX).trans hXD))
    ((mem_strictSubtreeParts_iff P B C).mpr ((mem_directSuccessors_iff P B C).mp hC).1)

/-- $bm$-CLT moment sequence $g_n$: $g_0 = 1$,
$g_{n+1} = \sum_{k=0}^n \mathrm{treeVolumeFactor}\ \gamma\ (k + 1) \cdot g_k \cdot g_{n - k}$. -/
def bmCentralLimitMoment (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1),
      treeVolumeFactor γ (k.val +
          1) * bmCentralLimitMoment γ k.val * bmCentralLimitMoment γ (n - k.val)

@[simp, grind =] theorem bmCentralLimitMoment_zero (γ : ℕ → ℝ) : bmCentralLimitMoment γ 0 = 1 := by
  rw [bmCentralLimitMoment]

/-- Recurrence relation for `PaperLib.Finpartition.bmCentralLimitMoment`. -/
theorem bmCentralLimitMoment_succ (γ : ℕ → ℝ) (n : ℕ) :
    bmCentralLimitMoment γ (n + 1) = ∑ k ∈ Finset.range (n + 1),
      treeVolumeFactor γ (k + 1) * bmCentralLimitMoment γ k * bmCentralLimitMoment γ (n - k) := by
  rw [bmCentralLimitMoment]; exact Fin.sum_univ_eq_sum_range (fun k ↦
    treeVolumeFactor γ (k + 1) * bmCentralLimitMoment γ k * bmCentralLimitMoment γ (n - k)) (n + 1)

private def gluePair {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hmin : ∀ y ∈ s, a ≤ y)
    (P₁ : Finpartition {y ∈ s | a < y ∧ y < b}) (P₂ : Finpartition {y ∈ s | b < y}) :
    Finpartition s where
  parts := insert {a, b} (P₁.parts ∪ P₂.parts)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun X hX Y hY hXY ↦ by
    have hd1 : Disjoint ({a, b} : Finset α) {y ∈ s | a < y ∧ y < b} :=
      Finset.disjoint_left.mpr fun _ _ _ ↦ by grind
    have hd2 : Disjoint ({a, b} : Finset α) {y ∈ s | b < y} :=
      Finset.disjoint_left.mpr fun _ _ _ ↦ by grind
    have hd12 : Disjoint {y ∈ s | a < y ∧ y < b} {y ∈ s | b < y} :=
      Finset.disjoint_left.mpr fun _ _ _ ↦ by grind
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hX hY
    rcases hX with rfl | hX | hX <;> rcases hY with rfl | hY | hY <;> first
      | exact (hXY rfl).elim | exact hd1.mono_right (P₁.le hY) | exact hd2.mono_right (P₂.le hY)
      | exact (hd1.mono_right (P₁.le hX)).symm | exact P₁.disjoint hX hY hXY
      | exact hd12.mono (P₁.le hX) (P₂.le hY) | exact (hd2.mono_right (P₂.le hX)).symm
      | exact (hd12.mono (P₁.le hY) (P₂.le hX)).symm | exact P₂.disjoint hX hY hXY
  sup_parts := by
    rw [Finset.sup_insert, Finset.sup_union, id_eq, P₁.sup_parts, P₂.sup_parts]
    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
    refine ⟨by rintro ((rfl | rfl) | ⟨hy, -⟩ | ⟨hy, -⟩) <;> assumption, fun hy ↦ ?_⟩
    rcases (hmin y hy).eq_or_lt with rfl | hay; · exact Or.inl (Or.inl rfl)
    rcases lt_trichotomy y b with hyb | rfl | hby <;> [exact Or.inr (Or.inl ⟨hy, hay, hyb⟩);
      exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr ⟨hy, hby⟩)]
  bot_notMem := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.bot_eq_empty, not_or]
    exact ⟨(Finset.insert_nonempty a {b}).ne_empty.symm, P₁.bot_notMem, P₂.bot_notMem⟩

private lemma treeVolume_gluePair (γ : ℕ → ℝ) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a < b) (hmin : ∀ y ∈ s, a ≤ y)
    (P₁ : Finpartition {y ∈ s | a < y ∧ y < b}) (P₂ : Finpartition {y ∈ s | b < y}) :
    treeVolume γ (gluePair ha hb hab hmin P₁ P₂) =
      treeVolumeFactor γ (P₁.parts.card + 1) * treeVolume γ P₁ * treeVolume γ P₂ := by
  set P := gluePair ha hb hab hmin P₁ P₂
  have h1b {Z} (hZ : Z ∈ P₁.parts) {z} (hz : z ∈ Z) := (Finset.mem_filter.mp (P₁.le hZ hz)).2
  have h2b {Z} (hZ : Z ∈ P₂.parts) {z} (hz : z ∈ Z) := (Finset.mem_filter.mp (P₂.le hZ hz)).2
  have hnot_ab : ({a, b} : Finset α) ∉ P₁.parts ∪ P₂.parts := fun h ↦
    (Finset.mem_union.mp h).elim (fun h ↦ lt_irrefl a (h1b h (Finset.mem_insert_self a {b})).1)
      fun h ↦ lt_asymm hab (h2b h (Finset.mem_insert_self a {b}))
  have hdisj12 : Disjoint P₁.parts P₂.parts := Finset.disjoint_left.mpr fun Z h1 h2 ↦
    lt_asymm (h1b h1 (blockMin_mem P₁ h1)).2 (h2b h2 (blockMin_mem P₁ h1))
  have hab_m : ({a, b} : Finset α) ∈ P.parts := Finset.mem_insert_self _ _
  have hmin_ab : blockMin P hab_m = a :=
    (Finset.min'_eq_iff _ _ _).mpr ⟨Finset.mem_insert_self _ _, fun _ _ ↦ by grind⟩
  have hmax_ab : blockMax P hab_m = b := (Finset.max'_eq_iff _ _ _).mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun _ _ ↦ by grind⟩
  have hsub_ab : subtreeParts P {a, b} = insert {a, b} P₁.parts := by
    ext C; rw [mem_subtreeParts_iff, blockNestingLE_iff, Finset.mem_insert]
    refine ⟨by rintro (⟨-, rfl⟩ | hlt) <;> [exact Or.inl rfl; skip]
               have hCm := hlt.2.1; simp only [P, gluePair, Finset.mem_insert,
                 Finset.mem_union] at hCm; rcases hCm with rfl | hC | hC
               · exact Or.inl rfl
               · exact Or.inr hC
               · have := (hlt.bounds (blockMin_mem P₂ hC)).2; rw [hmax_ab] at this
                 exact absurd (h2b hC (blockMin_mem P₂ hC)) (lt_asymm this),
      by rintro (rfl | hC) <;> [exact Or.inl ⟨hab_m, rfl⟩; exact Or.inr
           ⟨hab_m, Finset.mem_insert_of_mem (Finset.mem_union_left _ hC),
             hmin_ab.symm ▸ (h1b hC (blockMin_mem P₁ hC)).1,
             hmax_ab.symm ▸ (h1b hC (blockMax_mem P₁ hC)).2⟩]⟩
  have hsub_1 (C : Finset α) (hC : C ∈ P₁.parts) : subtreeParts P C = subtreeParts P₁ C :=
    (subtreeParts_eq_of_downClosed (P := P) (Q := P₁)
      (fun _ hX ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)) (fun X hX D hXD ↦ by
        have hDm := hXD.2.1; simp only [P, gluePair, Finset.mem_insert, Finset.mem_union] at hDm
        rcases hDm with rfl | hD | hD
        · exact absurd (h1b hX (blockMin_mem P₁ hX)).1
            (lt_asymm (hXD.bounds (Finset.mem_insert_self a {b})).1)
        · exact hD
        · exact absurd ((h1b hX (blockMax_mem P₁ hX)).2.trans (h2b hD (blockMin_mem P₂ hD)))
            (lt_asymm (hXD.bounds (blockMin_mem P₂ hD)).2)) hC).symm
  have hsub_2 (C : Finset α) (hC : C ∈ P₂.parts) : subtreeParts P C = subtreeParts P₂ C :=
    (subtreeParts_eq_of_downClosed (P := P) (Q := P₂)
      (fun _ hX ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)) (fun X hX D hXD ↦ by
        have hDm := hXD.2.1; simp only [P, gluePair, Finset.mem_insert, Finset.mem_union] at hDm
        rcases hDm with rfl | hD | hD
        · exact absurd (hab.trans (h2b hX (blockMin_mem P₂ hX)))
            (lt_asymm (hXD.bounds (Finset.mem_insert_self a {b})).1)
        · exact absurd ((h1b hD (blockMin_mem P₁ hD)).2.trans (h2b hX (blockMin_mem P₂ hX)))
            (lt_asymm (hXD.bounds (blockMin_mem P₁ hD)).1)
        · exact hD) hC).symm
  rw [treeVolume_def]
  change ∏ C ∈ insert {a, b} (P₁.parts ∪ P₂.parts), treeVolumeFactor γ (subtreeParts P C).card = _
  rw [Finset.prod_insert hnot_ab, Finset.prod_union hdisj12, hsub_ab,
    Finset.card_insert_of_notMem (fun h ↦ hnot_ab (Finset.mem_union_left _ h)), mul_assoc,
    treeVolume_def, treeVolume_def]
  exact congrArg _ (congrArg₂ (· * ·) (Finset.prod_congr rfl fun C hC ↦ by rw [hsub_1 C hC])
    (Finset.prod_congr rfl fun C hC ↦ by rw [hsub_2 C hC]))

private lemma sum_noncrossingPairPartitions_treeVolume_step (γ : ℕ → ℝ) (hs : s.Nonempty) :
    ∑ P ∈ noncrossingPairPartitions s, treeVolume γ P =
      ∑ b ∈ s.filter (s.min' hs < ·),
        treeVolumeFactor γ ({y ∈ s | s.min' hs < y ∧ y < b}.card / 2 + 1) *
          (∑ P₁ ∈ noncrossingPairPartitions {y ∈ s | s.min' hs < y ∧ y < b}, treeVolume γ P₁) *
          (∑ P₂ ∈ noncrossingPairPartitions {y ∈ s | b < y}, treeVolume γ P₂) := by
  set a := s.min' hs; have ha : a ∈ s := s.min'_mem hs; have hmin : ∀ y ∈ s, a ≤ y := s.min'_le
  let partner (P : Finpartition s) : α := if h : (P.part a).Nonempty then (P.part a).max' h else a
  have hpartner_mem : ∀ P ∈ noncrossingPairPartitions s, partner P ∈ s.filter (a < ·) := by
    intro P hP; rw [mem_noncrossingPairPartitions_iff] at hP
    have hne := P.part_nonempty.mpr ha
    have ha_min : (P.part a).min' hne = a := le_antisymm (Finset.min'_le _ a (P.mem_part ha))
      (Finset.le_min' _ _ _ fun y hy ↦ hmin y (P.part_subset a hy))
    have hlt := (blockMin_lt_blockMax_iff P (P.part_mem.mpr ha)).mpr
      (by rw [isPairing_iff_part.mp hP.2 a ha]; omega)
    rw [blockMin_def, blockMax_def, ha_min] at hlt
    simpa only [partner, hne, ↓reduceDIte, Finset.mem_filter] using
      ⟨P.part_subset a (Finset.max'_mem _ hne), hlt⟩
  rw [← Finset.sum_fiberwise_of_maps_to hpartner_mem]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_s : b ∈ s := (Finset.mem_filter.mp hb).1; have hab : a < b := (Finset.mem_filter.mp hb).2
  set s₁ := {y ∈ s | a < y ∧ y < b}; set s₂ := {y ∈ s | b < y}
  have hs₁ : s₁ ⊆ s := Finset.filter_subset _ s; have hs₂ : s₂ ⊆ s := Finset.filter_subset _ s
  have hsplit {P : Finpartition s} (hnc : P.IsNoncrossing) (hpm : {a, b} ∈ P.parts) {C : Finset α}
      (hC : C ∈ P.parts) : C = {a, b} ∨ C ⊆ s₁ ∨ C ⊆ s₂ := by
    by_cases hCab : C = {a, b}; · exact Or.inl hCab
    have hdisj := Finset.disjoint_left.mp (P.disjoint hC hpm hCab)
    have haC : a ∉ C := fun h ↦ hdisj h (Finset.mem_insert_self _ _)
    have hbC : b ∉ C := fun h ↦ hdisj h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hmC : a < blockMin P hC := lt_of_le_of_ne (hmin _ (P.le hC (blockMin_mem P hC)))
      fun h ↦ haC (h ▸ blockMin_mem P hC)
    rcases lt_or_gt_of_ne (show blockMin P hC ≠ b from fun h ↦ hbC (h ▸ blockMin_mem P hC)) with
      hlt | hgt
    · refine Or.inr (Or.inl fun y hy ↦ Finset.mem_filter.mpr ⟨P.le hC hy,
        hmC.trans_le (blockMin_le P hC hy), lt_of_le_of_ne (by_contra fun hby ↦ hCab ?_)
          fun h ↦ hbC (h ▸ hy)⟩)
      exact (isNoncrossing_iff.mp hnc {a, b} hpm C hC a (Finset.mem_insert_self _ _)
        _ (blockMin_mem P hC) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        y hy hmC hlt (lt_of_not_ge hby)).symm
    · exact Or.inr (Or.inr fun y hy ↦
        Finset.mem_filter.mpr ⟨P.le hC hy, hgt.trans_le (blockMin_le P hC hy)⟩)
  have hpr {t : Finset α} (hts : t ⊆ s) {P : Finpartition s}
      (hspl : ∀ C ∈ P.parts, C ⊆ t ∨ Disjoint C t) :
      (P.restrict hts).parts = P.parts.filter (· ⊆ t) := by
    ext C; simp only [_root_.Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
      Finset.mem_filter, Finset.bot_eq_empty]
    refine ⟨?_, fun ⟨hC, hsub⟩ ↦ ⟨P.ne_bot hC, C, hC, Finset.inter_eq_left.mpr hsub⟩⟩
    rintro ⟨hCne, D, hD, rfl⟩; rcases hspl D hD with hsub | hd
    · rw [Finset.inter_eq_left.mpr hsub]; exact ⟨hD, hsub⟩
    · exact (hCne (Finset.disjoint_iff_inter_eq_empty.mp hd)).elim
  have hd1 : Disjoint ({a, b} : Finset α) s₁ := Finset.disjoint_left.mpr fun _ _ _ ↦ by grind
  have hd2 : Disjoint ({a, b} : Finset α) s₂ := Finset.disjoint_left.mpr fun _ _ _ ↦ by grind
  have hd12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun _ _ _ ↦ by grind
  have hpr1 {P : Finpartition s} (hnc : P.IsNoncrossing) (hpm : {a, b} ∈ P.parts) :=
    hpr hs₁ (P := P) fun C hC ↦ (hsplit hnc hpm hC).elim (fun h ↦ Or.inr (h ▸ hd1))
      fun h ↦ h.imp id hd12.symm.mono_left
  have hpr2 {P : Finpartition s} (hnc : P.IsNoncrossing) (hpm : {a, b} ∈ P.parts) :=
    hpr hs₂ (P := P) fun C hC ↦ (hsplit hnc hpm hC).elim (fun h ↦ Or.inr (h ▸ hd2))
      fun h ↦ (h.imp hd12.mono_left id).symm
  have hpm_of {P : Finpartition s} (hP : P ∈ (noncrossingPairPartitions s).filter (partner · = b)) :
      {a, b} ∈ P.parts := by
    rw [Finset.mem_filter, mem_noncrossingPairPartitions_iff] at hP
    have hne := P.part_nonempty.mpr ha
    have hmax_eq : (P.part a).max' hne = b := by simpa only [partner, hne, ↓reduceDIte] using hP.2
    have hpa : P.part a = {a, b} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset
      (P.mem_part ha) (Finset.singleton_subset_iff.mpr (hmax_eq ▸ Finset.max'_mem _ hne)))
      (by rw [isPairing_iff_part.mp hP.1.2 a ha, Finset.card_pair hab.ne])).symm
    exact hpa ▸ P.part_mem.mpr ha
  have hglue_res {P : Finpartition s} (hnc : P.IsNoncrossing) (hpm : {a, b} ∈ P.parts) :
      gluePair ha hb_s hab hmin (P.restrict hs₁) (P.restrict hs₂) = P := by
    ext C; simp only [gluePair, Finset.mem_insert, Finset.mem_union,
      hpr1 hnc hpm, hpr2 hnc hpm, Finset.mem_filter]
    exact ⟨by rintro (rfl | ⟨hC, -⟩ | ⟨hC, -⟩) <;> assumption,
      fun hC ↦ (hsplit hnc hpm hC).imp id (Or.imp (⟨hC, ·⟩) (⟨hC, ·⟩))⟩
  have hmaps : ∀ P ∈ (noncrossingPairPartitions s).filter (partner · = b),
      (P.restrict hs₁, P.restrict hs₂) ∈
        noncrossingPairPartitions s₁ ×ˢ noncrossingPairPartitions s₂ := fun P hP ↦ by
    have hpm := hpm_of hP; rw [Finset.mem_filter, mem_noncrossingPairPartitions_iff] at hP
    simp only [Finset.mem_product, mem_noncrossingPairPartitions_iff]
    exact ⟨⟨hP.1.1.restrict hs₁, isPairing_iff.mpr fun B hB ↦
        isPairing_iff.mp hP.1.2 B (Finset.filter_subset _ _ (hpr1 hP.1.1 hpm ▸ hB))⟩,
      ⟨hP.1.1.restrict hs₂, isPairing_iff.mpr fun B hB ↦
        isPairing_iff.mp hP.1.2 B (Finset.filter_subset _ _ (hpr2 hP.1.1 hpm ▸ hB))⟩⟩
  rw [show treeVolumeFactor γ (s₁.card / 2 + 1) *
      (∑ P₁ ∈ noncrossingPairPartitions s₁, treeVolume γ P₁) *
      (∑ P₂ ∈ noncrossingPairPartitions s₂, treeVolume γ P₂) =
    ∑ x ∈ noncrossingPairPartitions s₁ ×ˢ noncrossingPairPartitions s₂,
      treeVolumeFactor γ (s₁.card / 2 + 1) * treeVolume γ x.1 * treeVolume γ x.2 by
    rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]]
  refine Finset.sum_bij (fun P _ ↦ (P.restrict hs₁, P.restrict hs₂)) hmaps ?_ ?_ ?_
  · intro P hP Q hQ hEq
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp only at h1 h2
    rw [← hglue_res (mem_noncrossingPairPartitions_iff.mp (Finset.mem_filter.mp hP).1).1
        (hpm_of hP),
      ← hglue_res (mem_noncrossingPairPartitions_iff.mp (Finset.mem_filter.mp hQ).1).1
        (hpm_of hQ), h1, h2]
  · intro ⟨P₁, P₂⟩ hmem; rw [Finset.mem_product, mem_noncrossingPairPartitions_iff,
      mem_noncrossingPairPartitions_iff] at hmem
    set G := gluePair ha hb_s hab hmin P₁ P₂
    have hGpm : {a, b} ∈ G.parts := Finset.mem_insert_self _ _
    have hGnc : G.IsNoncrossing := isNoncrossing_iff.mpr fun B hB C hC x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂
        h1 h2 h3 ↦ by
      simp only [G, gluePair, Finset.mem_insert, Finset.mem_union] at hB hC
      have h1b {Z} (hZ : Z ∈ P₁.parts) {z} (hz : z ∈ Z) := (Finset.mem_filter.mp (P₁.le hZ hz)).2
      have h2b {Z} (hZ : Z ∈ P₂.parts) {z} (hz : z ∈ Z) := (Finset.mem_filter.mp (P₂.le hZ hz)).2
      rcases hB with rfl | hB | hB <;> rcases hC with rfl | hC | hC
      · rfl
      · have := h1b hC hy₂; grind
      · have := h2b hC hy₁; grind
      · have := h1b hB hx₁; have := h1b hB hx₂; grind
      · exact isNoncrossing_iff.mp hmem.1.1 B hB C hC x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ h1 h2 h3
      · have := h1b hB hx₂; have := h2b hC hy₁; grind
      · have := h2b hB hx₁; grind
      · have := h1b hC hy₁; have := h2b hB hx₁; grind
      · exact isNoncrossing_iff.mp hmem.2.1 B hB C hC x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ h1 h2 h3
    have hGpair : G.IsPairing := isPairing_iff.mpr fun B hB ↦ by
      simp only [G, gluePair, Finset.mem_insert, Finset.mem_union] at hB
      rcases hB with rfl | hB | hB <;> [exact Finset.card_pair hab.ne;
        exact isPairing_iff.mp hmem.1.2 B hB; exact isPairing_iff.mp hmem.2.2 B hB]
    refine ⟨G, Finset.mem_filter.mpr ⟨mem_noncrossingPairPartitions_iff.mpr ⟨hGnc, hGpair⟩, ?_⟩,
      Prod.ext ?_ ?_⟩
    · have hpart : G.part a = {a, b} := G.part_eq_of_mem hGpm (Finset.mem_insert_self _ _)
      have hne := G.part_nonempty.mpr ha
      simp only [partner, hne, ↓reduceDIte]; exact (Finset.max'_eq_iff _ _ _).mpr
        ⟨hpart.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          fun _ hy ↦ by rw [hpart] at hy; grind⟩
    · ext C; rw [hpr1 hGnc hGpm, Finset.mem_filter]
      simp only [G, gluePair, Finset.mem_insert, Finset.mem_union]
      refine ⟨?_, fun hC ↦ ⟨Or.inr (Or.inl hC), P₁.le hC⟩⟩; rintro ⟨rfl | hC | hC, hsub⟩
      · exact (Finset.disjoint_left.mp hd1 (Finset.mem_insert_self a {b})
          (hsub (Finset.mem_insert_self a {b}))).elim
      · exact hC
      · exact (Finset.disjoint_left.mp hd12 (hsub (blockMin_mem P₂ hC))
          (P₂.le hC (blockMin_mem P₂ hC))).elim
    · ext C; rw [hpr2 hGnc hGpm, Finset.mem_filter]
      simp only [G, gluePair, Finset.mem_insert, Finset.mem_union]
      refine ⟨?_, fun hC ↦ ⟨Or.inr (Or.inr hC), P₂.le hC⟩⟩; rintro ⟨rfl | hC | hC, hsub⟩
      · exact (Finset.disjoint_left.mp hd2 (Finset.mem_insert_self a {b})
          (hsub (Finset.mem_insert_self a {b}))).elim
      · exact (Finset.disjoint_left.mp hd12 (P₁.le hC (blockMin_mem P₁ hC))
          (hsub (blockMin_mem P₁ hC))).elim
      · exact hC
  · intro P hP
    have hP₁_pair := (mem_noncrossingPairPartitions_iff.mp (Finset.mem_product.mp (hmaps P hP)).1).2
    conv_lhs => rw [← hglue_res (mem_noncrossingPairPartitions_iff.mp
      (Finset.mem_filter.mp hP).1).1 (hpm_of hP)]
    rw [treeVolume_gluePair γ ha hb_s hab hmin, hP₁_pair.card_eq_two_mul,
      Nat.mul_div_cancel_left _ two_pos]

private lemma noncrossingPairPartitions_eq_empty_of_odd_card {s : Finset α} (hs : Odd s.card) :
    noncrossingPairPartitions s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hP ↦
  Nat.not_even_iff_odd.mpr hs ((mem_noncrossingPairPartitions_iff.mp hP).2.even_card)

/-- All-$n$ $bm$-CLT identity: for every `n : ℕ` and `s : Finset α` with `s.card = 2 * n`,
`∑ P ∈ noncrossingPairPartitions s, treeVolume γ P = bmCentralLimitMoment γ n`. -/
theorem sum_noncrossingPairPartitions_treeVolume_eq_bmCentralLimitMoment
    (γ : ℕ → ℝ) {n : ℕ} {s : Finset α} (hs : s.card = 2 * n) :
    ∑ P ∈ noncrossingPairPartitions s, treeVolume γ P = bmCentralLimitMoment γ n := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases n with _ | m
  · obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    have hbot : noncrossingPairPartitions (∅ : Finset α) = {⊥} := by
      ext P; rw [mem_noncrossingPairPartitions_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ _root_.Finpartition.ext (by simp [_root_.Finpartition.parts_eq_empty_iff]),
        fun h ↦ h ▸ ⟨isNoncrossing_bot, isPairing_iff.mpr fun B hB ↦ by simp at hB⟩⟩
    rw [hbot, Finset.sum_singleton, treeVolume_eq_one_of_card_parts_le_one γ (by simp),
      bmCentralLimitMoment_zero]
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  let f (i : ℕ) : ℝ := if Even i then bmCentralLimitMoment γ (i / 2) else 0
  have heval {t : Finset α} (ht : t.card < 2 * m + 1) :
      ∑ P ∈ noncrossingPairPartitions t, treeVolume γ P = f t.card := by
    by_cases he : Even t.card
    · obtain ⟨j, hj⟩ := he; have hj' : t.card = 2 * j := by omega
      rw [ih j (by omega) hj']
      simp only [f, hj', show Even (2 * j) from ⟨j, by omega⟩, ↓reduceIte,
        Nat.mul_div_cancel_left _ two_pos]
    · rw [noncrossingPairPartitions_eq_empty_of_odd_card (Nat.not_even_iff_odd.mp he),
        Finset.sum_empty]; simp only [f, he, ↓reduceIte]
  set w := s.filter (s.min' hsne < ·) with hw_def
  have hw : w.card = 2 * m + 1 := by
    rw [hw_def, Finset.filter_lt_eq_erase_of_forall_le s.min'_le,
      Finset.card_erase_of_mem (s.min'_mem hsne), hs]
    omega
  have hlt {x : α} (hx : x ∈ w) {p : α → Prop} [DecidablePred p] (hp : ¬ p x) :
      (w.filter p).card < 2 * m + 1 :=
    hw ▸ Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, hx, hp⟩)
  have hcomb := Finset.sum_card_filter_lt_card_filter_gt w
    fun i j ↦ treeVolumeFactor γ (i / 2 + 1) * f i * f j
  rw [hw, Nat.add_sub_cancel, Finset.sum_range_two_mul_add_one] at hcomb
  rw [sum_noncrossingPairPartitions_treeVolume_step γ hsne, bmCentralLimitMoment_succ]
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (hcomb.trans ?_)
  · have hmx := (Finset.mem_filter.mp hx).2
    have hu : {y ∈ s | x < y} = w.filter (x < ·) := by
      rw [hw_def, Finset.filter_filter]
      exact Finset.filter_congr fun y _ ↦ ⟨fun h ↦ ⟨hmx.trans h, h⟩, And.right⟩
    have hv : {y ∈ s | s.min' hsne < y ∧ y < x} = w.filter (· < x) := by
      rw [hw_def, Finset.filter_filter]
    rw [hu, hv, heval (hlt hx (p := (· < x)) (lt_irrefl x)),
      heval (hlt hx (p := (x < ·)) (lt_irrefl x))]
  · have hodd : ∑ j ∈ Finset.range m,
        treeVolumeFactor γ ((2 * j + 1) / 2 + 1) * f (2 * j + 1) * f (2 * m - (2 * j + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [f, Nat.not_even_two_mul_add_one, ↓reduceIte, mul_zero, zero_mul]
    rw [hodd, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm := Finset.mem_range_succ_iff.mp hj
    rw [show 2 * m - 2 * j = 2 * (m - j) by omega]; simp [f]

/-- $bm$-Poisson limit moment $m_s(\lambda) = \sum_{P \in \mathcal{NC}_2^{1,i}(s)}
\lambda^{s(P)} V_\gamma(\tilde{P})$. -/
noncomputable def bmPoissonLimitMoment (s : Finset α) (γ : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑ P ∈ innerSingletonNCPartitions s, lam ^ numSingletons P * treeVolume γ (reducedPartition P)

theorem bmPoissonLimitMoment_def (s : Finset α) (γ : ℕ → ℝ) (lam : ℝ) :
    bmPoissonLimitMoment s γ lam =
      ∑ P ∈ innerSingletonNCPartitions s,
        lam ^ numSingletons P * treeVolume γ (reducedPartition P) := by rfl

/-- At $\lambda = 0$, `bmPoissonLimitMoment` equals the sum of tree volumes over `NC₂(s)`. -/
theorem bmPoissonLimitMoment_zero_eq_sum_noncrossingPairPartitions (s : Finset α) (γ : ℕ → ℝ) :
    bmPoissonLimitMoment s γ 0 = ∑ P ∈ noncrossingPairPartitions s, treeVolume γ P := by
  rw [bmPoissonLimitMoment_def]
  have hsub : noncrossingPairPartitions s ⊆ innerSingletonNCPartitions s := fun P hP ↦ by
    rw [mem_noncrossingPairPartitions_iff] at hP
    exact mem_innerSingletonNCPartitions_iff.mpr
      ⟨⟨hP.1, fun B hB ↦ Or.inr (isPairing_iff.mp hP.2 B hB)⟩,
        fun B hB h1 ↦ by have h2 := isPairing_iff.mp hP.2 B hB; omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun P hP ↦ ?_; rw [mem_noncrossingPairPartitions_iff] at hP
    have hns : numSingletons P = 0 := (numSingletons_eq_zero_iff P).mpr fun B hB ↦ by
      have h2 := isPairing_iff.mp hP.2 B hB; omega
    have hparts : (reducedPartition P).parts = P.parts := by
      ext B; rw [reducedPartition_parts, mem_nonSingletonParts_iff]
      exact ⟨And.left, fun hB ↦ ⟨hB, by have h2 := isPairing_iff.mp hP.2 B hB; omega⟩⟩
    rw [hns, pow_zero, one_mul, treeVolume_eq_of_parts_eq γ hparts]
  · intro P hPin hPnot
    rw [mem_innerSingletonNCPartitions_iff, isInnerSingletonNC_iff,
      isNoncrossingPairOrSingleton_iff] at hPin; rw [mem_noncrossingPairPartitions_iff] at hPnot
    have hns_ne : numSingletons P ≠ 0 := fun h0 ↦ hPnot ⟨hPin.1.1, isPairing_iff.mpr fun B hB ↦
      (hPin.1.2 B hB).resolve_left ((numSingletons_eq_zero_iff P).mp h0 B hB)⟩
    rw [zero_pow hns_ne, zero_mul]

/-- At $\lambda = 0$, `bmPoissonLimitMoment` vanishes on every set of odd cardinality. -/
theorem bmPoissonLimitMoment_zero_of_odd_card (γ : ℕ → ℝ) {s : Finset α} (hs : Odd s.card) :
    bmPoissonLimitMoment s γ 0 = 0 := by
  rw [bmPoissonLimitMoment_zero_eq_sum_noncrossingPairPartitions,
    noncrossingPairPartitions_eq_empty_of_odd_card hs, Finset.sum_empty]
end SubtreesAndTreeVolume

section Witnesses
private def twoBlock {α : Type*} [DecidableEq α] {s : Finset α}
    (A B : Finset α) (hAB : Disjoint A B) (hu : A ∪ B = s) (hA : A ≠ ∅) (hB : B ≠ ∅) :
    Finpartition s where
  parts := {A, B}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun x hx y hy hxy ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (hxy rfl).elim | exact hAB | exact hAB.symm
  sup_parts := by simpa [Finset.sup_insert, Finset.sup_singleton] using hu
  bot_notMem := by simp [Finset.bot_eq_empty, hA.symm, hB.symm]

/-- Positive and negative witnesses on `Fin 3` and `Fin 4`. -/
theorem exists_witnesses_fin3_fin4 (γ : ℕ → ℝ) :
    (∃ (P : Finpartition (Finset.univ : Finset (Fin 3))) (A B : Finset (Fin 3)),
        IsOuterPairInnerSingletonNC P ∧ BlockNestingLT P A B ∧ IsDirectPredecessor P A B ∧
        ¬ BlockNestingLT P B A ∧ (reducedPartition P).parts = {A} ∧ numSingletons P = 1) ∧
      (∃ P : Finpartition (Finset.univ : Finset (Fin 3)), ¬ IsPairOrSingleton P) ∧
      (∃ P : Finpartition (Finset.univ : Finset (Fin 3)),
        IsNoncrossingPairOrSingleton P ∧ ¬ IsInnerSingletonNC P) ∧
      (∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
        IsInnerSingletonNC P ∧ ¬ IsOuterPairInnerSingletonNC P ∧
        (reducedPartition P).parts = P.parts ∧ treeVolume γ P = γ 2) ∧
      (∃ R : Finpartition (Finset.univ : Finset (Fin 4)),
        IsOuterPairInnerSingletonNC R ∧ treeVolume γ R = 1) ∧
      (∃ Q : Finpartition (Finset.univ : Finset (Fin 4)),
        IsPairOrSingleton Q ∧ ¬ IsNoncrossingPairOrSingleton Q) := by
  let p3 : Finpartition (Finset.univ : Finset (Fin 3)) :=
    twoBlock {0, 2} {1} (by decide) (by decide) (by decide) (by decide)
  let p4 : Finpartition (Finset.univ : Finset (Fin 4)) :=
    twoBlock {0, 3} {1, 2} (by decide) (by decide) (by decide) (by decide)
  let r4 : Finpartition (Finset.univ : Finset (Fin 4)) :=
    twoBlock {0, 1} {2, 3} (by decide) (by decide) (by decide) (by decide)
  let q4 : Finpartition (Finset.univ : Finset (Fin 4)) :=
    twoBlock {0, 2} {1, 3} (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨p3, {0, 2}, {1}, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨⊤, fun h ↦ ?_⟩, ⟨⊥, by decide, by decide⟩,
    ⟨p4, by decide, by decide, by decide, ?_⟩,
    ⟨r4, by decide, ?_⟩,
    ⟨q4, by decide, by decide⟩⟩
  · have hm : (Finset.univ : Finset (Fin 3)) ∈
        (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).parts := by
      rw [_root_.Finpartition.parts_top Finset.univ_nonempty.ne_empty]
      exact Finset.mem_singleton_self _
    rcases h _ hm with h1 | h1 <;> simp at h1
  · have hp : p4.parts = {{0, 3}, {1, 2}} := rfl
    have hs1 : subtreeParts p4 {0, 3} = {{0, 3}, {1, 2}} := by decide
    have hs2 : subtreeParts p4 {1, 2} = {{1, 2}} := by decide
    rw [treeVolume_def, hp, Finset.prod_pair (by decide), hs1, hs2, Finset.card_pair (by decide),
      Finset.card_singleton, treeVolumeFactor_one, mul_one,
      treeVolumeFactor_of_one_lt γ (by decide)]
  · have hr : r4.parts = {{0, 1}, {2, 3}} := rfl
    have hs1 : subtreeParts r4 {0, 1} = {{0, 1}} := by decide
    have hs2 : subtreeParts r4 {2, 3} = {{2, 3}} := by decide
    rw [treeVolume_def, hr, Finset.prod_pair (by decide), hs1, hs2, Finset.card_singleton,
      Finset.card_singleton, treeVolumeFactor_one, mul_one]
end Witnesses

end PaperLib.Finpartition
