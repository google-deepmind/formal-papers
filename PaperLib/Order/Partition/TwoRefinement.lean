module

public import PaperLib.Order.Partition.Mobius
public import Mathlib.Order.Cover
public import TauCeti.Order.Partition.Pairing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covers, 2-Refinements, Pairings, and Möbius Ratios for Finite Partitions

Covering relations (`CovBy`) in `Finpartition s` bridged to `Finpartition.mergeParts`, the
2-refinement relation `IsTwoRefinement`, canonical block sets (`splitParts`, `unchangedPartsRight`,
`mergedParts`, `unchangedPartsLeft`), canonical finsets (`twoRefinements`,
`twoRefinementsWithSplit`, `twoCoarsenings`, `twoCoarseningsWithMerged`, `coversAt`,
`twoBlockPartitions`), bundled bijections (`twoRefinementsWithSplitEquiv`,
`coversAtEquivTwoBlockPartitions`, `twoCoarseningsWithMergedEquiv`), Möbius ratio identities,
`disjUnionCompl` compatibility, and nontrivial witnesses on `Fin 3` and `Fin 4`.
-/

@[expose] public section

open Finset

namespace Finpartition

/-! ### 1. Covering relations (`CovBy`) and two-block merging -/

section Covers
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The blocks of `F` contained in `I ∪ J` for `I, J ∈ F.parts` are exactly `{I, J}`. -/
theorem subparts_mergeParts_union (F : Finpartition s) {I J : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) : F.subparts (I ∪ J) = {I, J} := by
  ext K; simp only [mem_subparts_iff, mem_insert, mem_singleton]
  refine ⟨fun ⟨hKF, hsub⟩ ↦ ?_, by rintro (rfl | rfl) <;>
    exact ⟨by assumption, by first | exact subset_union_left | exact subset_union_right⟩⟩
  obtain ⟨x, hx⟩ := F.nonempty_of_mem_parts hKF
  exact (mem_union.mp (hsub hx)).elim (fun h ↦ Or.inl (F.eq_of_mem_parts hKF hI hx h))
    (fun h ↦ Or.inr (F.eq_of_mem_parts hKF hJ hx h))

/-- For distinct `I, J ∈ F.parts`, the subpart count of `I ∪ J` in `F` is `2`. -/
theorem subpartCount_mergeParts_union (F : Finpartition s) {I J : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hIJ : I ≠ J) : F.subpartCount (I ∪ J) = 2 := by
  rw [subpartCount_def, subparts_mergeParts_union F hI hJ, card_pair hIJ]

private lemma mem_parts_of_mem_mergeParts_ne {F : Finpartition s} {I J K : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hK : K ∈ (F.mergeParts hI hJ).parts)
    (hne : K ≠ I ∪ J) : K ∈ F.parts := by
  rw [parts_mergeParts, mem_insert] at hK
  exact mem_of_mem_erase (mem_of_mem_erase (hK.resolve_left hne))

/-- Every unmerged block `K ≠ I ∪ J` of `F.mergeParts hI hJ` has `F.subparts K = {K}`. -/
theorem subparts_mergeParts_other (F : Finpartition s) {I J K : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hK : K ∈ (F.mergeParts hI hJ).parts)
    (hne : K ≠ I ∪ J) : F.subparts K = {K} :=
  F.subparts_of_mem_parts (mem_parts_of_mem_mergeParts_ne hI hJ hK hne)

/-- Every unmerged block `K ≠ I ∪ J` of `F.mergeParts hI hJ` has `F.subpartCount K = 1`. -/
theorem subpartCount_mergeParts_other (F : Finpartition s) {I J K : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hK : K ∈ (F.mergeParts hI hJ).parts)
    (hne : K ≠ I ∪ J) : F.subpartCount K = 1 :=
  F.subpartCount_of_mem_parts (mem_parts_of_mem_mergeParts_ne hI hJ hK hne)

private lemma covBy_of_le_card_parts {F G : Finpartition s}
    (hFG : F ≤ G) (hcard : #F.parts = #G.parts + 1) : F ⋖ G := by
  refine ⟨lt_of_le_of_ne hFG fun heq ↦ by subst heq; omega, fun _ hFH hHG ↦ ?_⟩
  have := card_parts_lt_of_lt hFH; have := card_parts_lt_of_lt hHG; omega

/-- Merging two distinct parts `I ≠ J` of `F` produces a partition covering `F`. -/
theorem covBy_of_mergeParts (F : Finpartition s) {I J : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hIJ : I ≠ J) : F ⋖ F.mergeParts hI hJ :=
  covBy_of_le_card_parts (F.le_mergeParts hI hJ) (F.card_parts_mergeParts_add_one hI hJ hIJ).symm

/-- `G` covers `F` in `Finpartition s` iff `G` is obtained from `F` by merging two distinct
blocks `I ≠ J` of `F`. -/
theorem covBy_iff_exists_mergeParts {F G : Finpartition s} :
    F ⋖ G ↔ ∃ (I : Finset α) (hI : I ∈ F.parts) (J : Finset α) (hJ : J ∈ F.parts),
      I ≠ J ∧ G = F.mergeParts hI hJ := by
  refine ⟨fun hcov ↦ ?_, fun ⟨_, hI, _, hJ, hIJ, hG⟩ ↦ hG ▸ covBy_of_mergeParts F hI hJ hIJ⟩
  have hlt := card_parts_lt_of_lt hcov.lt
  have hsum : ∑ B ∈ G.parts, (F.subpartCount B - 1) ≠ 0 := by
    rw [sum_subpartCount_sub_one_eq hcov.le]; omega
  obtain ⟨B, hBG, hBne⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have hgt : 1 < #(F.subparts B) := by rw [← subpartCount_def]; omega
  obtain ⟨I, hIsub, J, hJsub, hIJ⟩ := one_lt_card.mp hgt
  obtain ⟨hIF, hIB⟩ := mem_subparts_iff.mp hIsub; obtain ⟨hJF, hJB⟩ := mem_subparts_iff.mp hJsub
  have hltM := F.lt_mergeParts hIF hJF hIJ
  have hMG : F.mergeParts hIF hJF ≤ G := fun _ hKM ↦ by
    rw [parts_mergeParts, mem_insert] at hKM
    exact hKM.elim (fun h ↦ ⟨B, hBG, h ▸ union_subset hIB hJB⟩)
      (fun h ↦ hcov.le (mem_of_mem_erase (mem_of_mem_erase h)))
  exact (hcov.eq_or_eq hltM.le hMG).elim (fun h ↦ absurd h.symm hltM.ne)
    fun h ↦ ⟨I, hIF, J, hJF, hIJ, h.symm⟩

/-- `G` covers `F` in `Finpartition s` iff `F ≤ G` and `#F.parts = #G.parts + 1`. -/
theorem covBy_iff_card_parts {F G : Finpartition s} :
    F ⋖ G ↔ F ≤ G ∧ #F.parts = #G.parts + 1 := by
  refine ⟨fun hcov ↦ ?_, fun ⟨hFG, hcard⟩ ↦ covBy_of_le_card_parts hFG hcard⟩
  obtain ⟨_, hI, _, hJ, hIJ, rfl⟩ := covBy_iff_exists_mergeParts.mp hcov
  exact ⟨F.le_mergeParts hI hJ, (F.card_parts_mergeParts_add_one hI hJ hIJ).symm⟩

/-- `G` covers `F` in `Finpartition s` iff `F ≤ G`, a unique block of `G` has `subpartCount = 2`,
and every block of `G` has `subpartCount` equal to `1` or `2`. -/
theorem covBy_iff_subpartCount {F G : Finpartition s} :
    F ⋖ G ↔ F ≤ G ∧ (∃! B, B ∈ G.parts ∧ F.subpartCount B = 2) ∧
      ∀ B ∈ G.parts, F.subpartCount B = 1 ∨ F.subpartCount B = 2 := by
  constructor
  · intro hcov; obtain ⟨I, hI, J, hJ, hIJ, rfl⟩ := covBy_iff_exists_mergeParts.mp hcov
    refine ⟨F.le_mergeParts hI hJ, ⟨I ∪ J, ⟨by rw [parts_mergeParts]; exact mem_insert_self _ _,
      subpartCount_mergeParts_union F hI hJ hIJ⟩, fun B ⟨hBM, hB2⟩ ↦ by
        by_contra hne; have := subpartCount_mergeParts_other F hI hJ hBM hne; omega⟩,
      fun B hB ↦ if hBIJ : B = I ∪ J then Or.inr (hBIJ ▸ subpartCount_mergeParts_union F hI hJ hIJ)
        else Or.inl (subpartCount_mergeParts_other F hI hJ hB hBIJ)⟩
  · rintro ⟨hFG, ⟨B₀, ⟨hB₀G, hB₀2⟩, huniq⟩, hall⟩
    rw [covBy_iff_card_parts]; refine ⟨hFG, ?_⟩
    have hsum : ∑ B ∈ G.parts, (F.subpartCount B - 1) = 1 :=
      (sum_eq_single_of_mem B₀ hB₀G fun B hBG hne ↦
        (hall B hBG).elim (fun _ ↦ by omega) fun h2 ↦ absurd (huniq B ⟨hBG, h2⟩) hne).trans
        (by omega)
    have := card_mono hFG; rw [sum_subpartCount_sub_one_eq hFG] at hsum; omega

end Covers

/-! ### 2. 2-Refinements, canonical block sets, and structural identities -/

section TwoRefinement
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- `F` is a *2-refinement* of `G` (equivalently, `G` is *2-coarser* than `F`) if `F ≤ G` and
every block of `G` is a union of at most `2` blocks of `F`. -/
def IsTwoRefinement (F G : Finpartition s) : Prop := F ≤ G ∧ ∀ B ∈ G.parts, F.subpartCount B ≤ 2

theorem isTwoRefinement_def {F G : Finpartition s} :
    F.IsTwoRefinement G ↔ F ≤ G ∧ ∀ B ∈ G.parts, F.subpartCount B ≤ 2 := Iff.rfl

theorem isTwoRefinement_iff {F G : Finpartition s} :
    F.IsTwoRefinement G ↔ F ≤ G ∧ ∀ B ∈ G.parts, F.subpartCount B ≤ 2 := Iff.rfl

instance instDecidableRelIsTwoRefinement : DecidableRel (IsTwoRefinement (s := s)) :=
  fun _ _ ↦ decidable_of_iff _ isTwoRefinement_iff.symm

theorem IsTwoRefinement.le {F G : Finpartition s} (h : F.IsTwoRefinement G) : F ≤ G := h.1

theorem IsTwoRefinement.subpartCount_le {F G : Finpartition s} (h : F.IsTwoRefinement G)
    {B : Finset α} (hB : B ∈ G.parts) : F.subpartCount B ≤ 2 := h.2 B hB

theorem IsTwoRefinement.refl (F : Finpartition s) : F.IsTwoRefinement F :=
  ⟨le_rfl, fun B hB ↦ by rw [F.subpartCount_of_mem_parts hB]; omega⟩

theorem IsTwoRefinement.subpartCount_eq_one_or_two {F G : Finpartition s}
    (h : F.IsTwoRefinement G) {B : Finset α} (hB : B ∈ G.parts) :
    F.subpartCount B = 1 ∨ F.subpartCount B = 2 := by
  have := subpartCount_pos_of_le h.le hB; have := h.subpartCount_le hB; omega

theorem isTwoRefinement_of_covBy {F G : Finpartition s} (h : F ⋖ G) : F.IsTwoRefinement G := by
  obtain ⟨hFG, -, hall⟩ := covBy_iff_subpartCount.mp h
  exact ⟨hFG, fun B hB ↦ (hall B hB).elim (fun _ ↦ by omega) (fun _ ↦ by omega)⟩

theorem isTwoRefinement_mergeParts (F : Finpartition s) {I J : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) : F.IsTwoRefinement (F.mergeParts hI hJ) :=
  (eq_or_ne I J).elim (fun h ↦ by subst h; rw [mergeParts_self]; exact IsTwoRefinement.refl F)
    fun h ↦ isTwoRefinement_of_covBy (covBy_of_mergeParts F hI hJ h)

theorem IsTwoRefinement.of_le_left {F H G : Finpartition s} (h : F.IsTwoRefinement G)
    (hFH : F ≤ H) (hHG : H ≤ G) : F.IsTwoRefinement H :=
  ⟨hFH, fun _ hC ↦ let ⟨_, hBG, hCB⟩ := hHG hC
    (card_le_card fun _ hA ↦ mem_subparts_iff.mpr
      ⟨(mem_subparts_iff.mp hA).1, (mem_subparts_iff.mp hA).2.trans hCB⟩).trans
      (h.subpartCount_le hBG)⟩

theorem IsTwoRefinement.of_le_right {F H G : Finpartition s} (h : F.IsTwoRefinement G)
    (hFH : F ≤ H) (hHG : H ≤ G) : H.IsTwoRefinement G :=
  ⟨hHG, fun _ hBG ↦ (card_mono (restrictPart_mono hFH hHG hBG)).trans (h.subpartCount_le hBG)⟩

/-- `splitParts F G` ($S(F, G)$): blocks of `G` split into `2` blocks of `F`. -/
def splitParts (F G : Finpartition s) : Finset (Finset α) :=
  G.parts.filter (fun B ↦ F.subpartCount B = 2)

theorem splitParts_def (F G : Finpartition s) :
    F.splitParts G = G.parts.filter (fun B ↦ F.subpartCount B = 2) := rfl

@[simp, grind =] theorem mem_splitParts_iff {F G : Finpartition s} {B : Finset α} :
    B ∈ F.splitParts G ↔ B ∈ G.parts ∧ F.subpartCount B = 2 := mem_filter

theorem splitParts_subset_parts (F G : Finpartition s) : F.splitParts G ⊆ G.parts :=
  filter_subset _ _

@[simp] theorem splitParts_self (F : Finpartition s) : F.splitParts F = ∅ := by
  ext B; simp only [mem_splitParts_iff, notMem_empty, iff_false, not_and]
  intro hB; rw [F.subpartCount_of_mem_parts hB]; omega

/-- `unchangedPartsRight F G` ($S^c(F, G)$): blocks of `G` containing only `1` block of `F`. -/
def unchangedPartsRight (F G : Finpartition s) : Finset (Finset α) :=
  G.parts.filter (fun B ↦ F.subpartCount B = 1)

theorem unchangedPartsRight_def (F G : Finpartition s) :
    F.unchangedPartsRight G = G.parts.filter (fun B ↦ F.subpartCount B = 1) := rfl

@[simp, grind =] theorem mem_unchangedPartsRight_iff {F G : Finpartition s} {B : Finset α} :
    B ∈ F.unchangedPartsRight G ↔ B ∈ G.parts ∧ F.subpartCount B = 1 := mem_filter

theorem unchangedPartsRight_subset_parts (F G : Finpartition s) :
    F.unchangedPartsRight G ⊆ G.parts := filter_subset _ _

@[simp] theorem unchangedPartsRight_self (F : Finpartition s) :
    F.unchangedPartsRight F = F.parts :=
  filter_true_of_mem fun _ hB ↦ F.subpartCount_of_mem_parts hB

/-- `mergedParts F G` ($W(F, G)$): blocks of `F` that are not blocks of `G`. -/
def mergedParts (F G : Finpartition s) : Finset (Finset α) := F.parts.filter (fun A ↦ A ∉ G.parts)

theorem mergedParts_def (F G : Finpartition s) :
    F.mergedParts G = F.parts.filter (fun A ↦ A ∉ G.parts) := rfl

@[simp, grind =] theorem mem_mergedParts_iff {F G : Finpartition s} {A : Finset α} :
    A ∈ F.mergedParts G ↔ A ∈ F.parts ∧ A ∉ G.parts := mem_filter

theorem mergedParts_subset_parts (F G : Finpartition s) : F.mergedParts G ⊆ F.parts :=
  filter_subset _ _

@[simp] theorem mergedParts_self (F : Finpartition s) : F.mergedParts F = ∅ := by ext A; simp

/-- `unchangedPartsLeft F G` ($W^c(F, G)$): blocks of `F` that remain blocks of `G`. -/
def unchangedPartsLeft (F G : Finpartition s) : Finset (Finset α) :=
  F.parts.filter (fun A ↦ A ∈ G.parts)

theorem unchangedPartsLeft_def (F G : Finpartition s) :
    F.unchangedPartsLeft G = F.parts.filter (fun A ↦ A ∈ G.parts) := rfl

@[simp, grind =] theorem mem_unchangedPartsLeft_iff {F G : Finpartition s} {A : Finset α} :
    A ∈ F.unchangedPartsLeft G ↔ A ∈ F.parts ∧ A ∈ G.parts := mem_filter

theorem unchangedPartsLeft_subset_parts (F G : Finpartition s) :
    F.unchangedPartsLeft G ⊆ F.parts := filter_subset _ _

@[simp] theorem unchangedPartsLeft_self (F : Finpartition s) :
    F.unchangedPartsLeft F = F.parts := filter_true_of_mem fun _ hA ↦ hA

/-- For any refinement `F ≤ G`, the unchanged blocks coincide: `S^c(F, G) = W^c(F, G)`. -/
theorem unchangedPartsRight_eq_unchangedPartsLeft {F G : Finpartition s} (hFG : F ≤ G) :
    F.unchangedPartsRight G = F.unchangedPartsLeft G := by
  ext B; simp only [mem_unchangedPartsRight_iff, mem_unchangedPartsLeft_iff]
  refine ⟨fun ⟨hBG, h1⟩ ↦ ?_, fun ⟨hBF, hBG⟩ ↦ ⟨hBG, F.subpartCount_of_mem_parts hBF⟩⟩
  have hmem : B ∈ F.subparts B := by
    rw [subparts_eq_singleton_of_subpartCount_eq_one hFG hBG h1]; exact mem_singleton_self B
  exact ⟨(mem_subparts_iff.mp hmem).1, hBG⟩

theorem disjoint_splitParts_unchangedPartsRight (F G : Finpartition s) :
    Disjoint (F.splitParts G) (F.unchangedPartsRight G) := disjoint_left.mpr fun _ h₁ h₂ ↦ by
  have := (mem_splitParts_iff.mp h₁).2; have := (mem_unchangedPartsRight_iff.mp h₂).2; omega

theorem splitParts_union_unchangedPartsRight {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    F.splitParts G ∪ F.unchangedPartsRight G = G.parts := by
  ext B; simp only [mem_union, mem_splitParts_iff, mem_unchangedPartsRight_iff]
  exact ⟨fun hb ↦ hb.elim And.left And.left, fun hBG ↦ (h.subpartCount_eq_one_or_two hBG).elim
    (fun h1 ↦ Or.inr ⟨hBG, h1⟩) (fun h2 ↦ Or.inl ⟨hBG, h2⟩)⟩

theorem disjoint_mergedParts_unchangedPartsLeft (F G : Finpartition s) :
    Disjoint (F.mergedParts G) (F.unchangedPartsLeft G) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_mergedParts_iff.mp h₁).2 (mem_unchangedPartsLeft_iff.mp h₂).2

theorem mergedParts_union_unchangedPartsLeft (F G : Finpartition s) :
    F.mergedParts G ∪ F.unchangedPartsLeft G = F.parts := by
  ext A; simp only [mem_union, mem_mergedParts_iff, mem_unchangedPartsLeft_iff]
  exact ⟨fun ha ↦ ha.elim And.left And.left,
    fun hAF ↦ if hAG : A ∈ G.parts then Or.inr ⟨hAF, hAG⟩ else Or.inl ⟨hAF, hAG⟩⟩

/-- For a 2-refinement `F` of `G`, `W(F, G)` equals `(F.splitParts G).biUnion F.subparts`. -/
theorem mergedParts_eq_biUnion_splitParts {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    F.mergedParts G = (F.splitParts G).biUnion F.subparts := by
  ext A; simp only [mem_mergedParts_iff, mem_biUnion, mem_splitParts_iff, mem_subparts_iff]
  refine ⟨fun ⟨hAF, hnotG⟩ ↦ ?_, fun ⟨B, ⟨hBG, hB2⟩, hAF, hAB⟩ ↦ ⟨hAF, fun hAG ↦ ?_⟩⟩
  · obtain ⟨B, hBG, hAB⟩ := h.le hAF
    refine ⟨B, ⟨hBG, (h.subpartCount_eq_one_or_two hBG).resolve_left fun h1 ↦ ?_⟩, hAF, hAB⟩
    exact hnotG (mem_singleton.mp ((subparts_eq_singleton_of_subpartCount_eq_one h.le hBG h1) ▸
      mem_subparts_iff.mpr ⟨hAF, hAB⟩) ▸ hBG)
  · obtain ⟨x, hx⟩ := F.nonempty_of_mem_parts hAF
    have h1 := F.subpartCount_of_mem_parts hAF
    rw [G.eq_of_mem_parts hAG hBG hx (hAB hx)] at h1; omega

/-- For a 2-refinement `F` of `G`, `#(F.mergedParts G) = 2 * #(F.splitParts G)`. -/
theorem card_mergedParts {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    #(F.mergedParts G) = 2 * #(F.splitParts G) := by
  rw [mergedParts_eq_biUnion_splitParts h,
    card_biUnion ((pairwiseDisjoint_subparts F G).subset (splitParts_subset_parts F G)),
    sum_congr rfl fun B hB ↦ (by rw [← subpartCount_def]; exact (mem_splitParts_iff.mp hB).2 :
      #(F.subparts B) = 2), sum_const, smul_eq_mul, mul_comm]

theorem even_card_mergedParts {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    Even #(F.mergedParts G) := ⟨#(F.splitParts G), by rw [card_mergedParts h]; omega⟩

/-- For a 2-refinement `F` of `G`, `#F.parts = #G.parts + #(F.splitParts G)`. -/
theorem card_parts_eq_add_card_splitParts {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    #F.parts = #G.parts + #(F.splitParts G) := by
  have hF : #F.parts = #(F.mergedParts G) + #(F.unchangedPartsLeft G) := by
    rw [← mergedParts_union_unchangedPartsLeft F G,
      card_union_of_disjoint (disjoint_mergedParts_unchangedPartsLeft F G)]
  have hG : #G.parts = #(F.splitParts G) + #(F.unchangedPartsRight G) := by
    rw [← splitParts_union_unchangedPartsRight h,
      card_union_of_disjoint (disjoint_splitParts_unchangedPartsRight F G)]
  rw [unchangedPartsRight_eq_unchangedPartsLeft h.le] at hG; have := card_mergedParts h; omega

theorem card_sub_card_eq_card_splitParts {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    #F.parts - #G.parts = #(F.splitParts G) := by have := card_parts_eq_add_card_splitParts h; omega

/-- Every block `B ∈ F.splitParts G` has at least `2` elements. -/
theorem two_le_card_of_mem_splitParts {F G : Finpartition s} {B : Finset α}
    (hB : B ∈ F.splitParts G) : 2 ≤ #B := by
  have hc : #(F.subparts B) = 2 := by rw [← subpartCount_def]; exact (mem_splitParts_iff.mp hB).2
  obtain ⟨A₁, A₂, hne, hpair⟩ := card_eq_two.mp hc
  obtain ⟨hA₁F, hA₁B⟩ := mem_subparts_iff.mp (hpair ▸ mem_insert_self A₁ {A₂})
  obtain ⟨hA₂F, hA₂B⟩ := mem_subparts_iff.mp (hpair ▸ mem_insert_of_mem (mem_singleton_self A₂))
  obtain ⟨x₁, hx₁⟩ := F.nonempty_of_mem_parts hA₁F; obtain ⟨x₂, hx₂⟩ := F.nonempty_of_mem_parts hA₂F
  have hxne : x₁ ≠ x₂ := fun h ↦ hne (F.eq_of_mem_parts hA₁F hA₂F hx₁ (h ▸ hx₂))
  simpa only [card_pair hxne] using card_le_card
    (insert_subset (hA₁B hx₁) (singleton_subset_iff.mpr (hA₂B hx₂)) : ({x₁, x₂} : Finset α) ⊆ B)

theorem splitParts_eq_empty_iff {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    F.splitParts G = ∅ ↔ F = G := by
  refine ⟨fun hempty ↦ ?_, fun heq ↦ heq ▸ splitParts_self F⟩
  have hcard := card_parts_eq_add_card_splitParts h; rw [hempty, card_empty, add_zero] at hcard
  exact eq_of_le_of_not_lt h.le fun hlt ↦ (card_parts_lt_of_lt hlt).ne hcard.symm

theorem mergedParts_eq_empty_iff {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    F.mergedParts G = ∅ ↔ F = G := by
  rw [← card_eq_zero, card_mergedParts h, mul_eq_zero]
  simp [card_eq_zero, splitParts_eq_empty_iff h]

/-- `G` covers `F` iff `F` is a 2-refinement of `G` with exactly `1` split block. -/
theorem covBy_iff_isTwoRefinement_card_splitParts {F G : Finpartition s} :
    F ⋖ G ↔ F.IsTwoRefinement G ∧ #(F.splitParts G) = 1 :=
  ⟨fun hcov ↦ let h2 := isTwoRefinement_of_covBy hcov
    ⟨h2, by have := (covBy_iff_card_parts.mp hcov).2
            have := card_parts_eq_add_card_splitParts h2; omega⟩,
   fun ⟨h2, h1⟩ ↦ covBy_iff_card_parts.mpr
    ⟨h2.le, by rw [card_parts_eq_add_card_splitParts h2, h1]⟩⟩

theorem splitParts_mergeParts (F : Finpartition s) {I J : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hIJ : I ≠ J) :
    F.splitParts (F.mergeParts hI hJ) = {I ∪ J} := by
  ext B; simp only [mem_splitParts_iff, mem_singleton]
  exact ⟨fun ⟨hBM, h2⟩ ↦ by
      by_contra hne; have := subpartCount_mergeParts_other F hI hJ hBM hne; omega,
    by rintro rfl; exact ⟨by rw [parts_mergeParts]; exact mem_insert_self _ _,
      subpartCount_mergeParts_union F hI hJ hIJ⟩⟩

theorem mergedParts_mergeParts (F : Finpartition s) {I J : Finset α}
    (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hIJ : I ≠ J) :
    F.mergedParts (F.mergeParts hI hJ) = {I, J} := by
  rw [mergedParts_eq_biUnion_splitParts (isTwoRefinement_mergeParts F hI hJ),
    splitParts_mergeParts F hI hJ hIJ, singleton_biUnion, subparts_mergeParts_union F hI hJ]

/-- The finset of all 2-refinements `F` of `G` (including `G` itself). -/
def twoRefinements (G : Finpartition s) : Finset (Finpartition s) :=
  univ.filter (fun F ↦ F.IsTwoRefinement G)

theorem twoRefinements_def (G : Finpartition s) :
    G.twoRefinements = univ.filter (fun F ↦ F.IsTwoRefinement G) := rfl

@[simp, grind =] theorem mem_twoRefinements_iff {F G : Finpartition s} :
    F ∈ G.twoRefinements ↔ F.IsTwoRefinement G := by simp [twoRefinements_def]

/-- The finset of all 2-refinements `F` of `G` with `F.splitParts G = S`. -/
def twoRefinementsWithSplit (G : Finpartition s) (S : Finset (Finset α)) :
    Finset (Finpartition s) := G.twoRefinements.filter (fun F ↦ F.splitParts G = S)

theorem twoRefinementsWithSplit_def (G : Finpartition s) (S : Finset (Finset α)) :
    G.twoRefinementsWithSplit S = G.twoRefinements.filter (fun F ↦ F.splitParts G = S) := rfl

@[simp, grind =] theorem mem_twoRefinementsWithSplit_iff {F G : Finpartition s}
    {S : Finset (Finset α)} :
    F ∈ G.twoRefinementsWithSplit S ↔ F.IsTwoRefinement G ∧ F.splitParts G = S := by
  rw [twoRefinementsWithSplit_def, mem_filter, mem_twoRefinements_iff]

theorem twoRefinementsWithSplit_eq_empty_of_not_subset (G : Finpartition s)
    {S : Finset (Finset α)} (hS : ¬ S ⊆ G.parts) : G.twoRefinementsWithSplit S = ∅ := by
  ext F; simp only [mem_twoRefinementsWithSplit_iff, notMem_empty, iff_false, not_and]
  exact fun _ heq ↦ hS (heq ▸ splitParts_subset_parts F G)

@[simp] theorem twoRefinementsWithSplit_empty (G : Finpartition s) :
    G.twoRefinementsWithSplit ∅ = {G} := by
  ext F; simp only [mem_twoRefinementsWithSplit_iff, mem_singleton]
  exact ⟨fun ⟨h2, he⟩ ↦ (splitParts_eq_empty_iff h2).mp he,
    by rintro rfl; exact ⟨IsTwoRefinement.refl _, splitParts_self _⟩⟩

theorem pairwiseDisjoint_twoRefinementsWithSplit (G : Finpartition s) :
    (G.parts.powerset : Set (Finset (Finset α))).PairwiseDisjoint G.twoRefinementsWithSplit :=
  fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_twoRefinementsWithSplit_iff.mp h₁).2.symm.trans
      (mem_twoRefinementsWithSplit_iff.mp h₂).2)

theorem biUnion_twoRefinementsWithSplit (G : Finpartition s) :
    G.parts.powerset.biUnion G.twoRefinementsWithSplit = G.twoRefinements := by
  ext F
  simp only [mem_biUnion, mem_powerset, mem_twoRefinementsWithSplit_iff, mem_twoRefinements_iff]
  exact ⟨fun ⟨_, _, h2, _⟩ ↦ h2, fun h2 ↦ ⟨F.splitParts G, splitParts_subset_parts F G, h2, rfl⟩⟩

/-- The finset of all partitions `G` that are 2-coarser than `F` (including `F` itself). -/
def twoCoarsenings (F : Finpartition s) : Finset (Finpartition s) :=
  univ.filter (fun G ↦ F.IsTwoRefinement G)

theorem twoCoarsenings_def (F : Finpartition s) :
    F.twoCoarsenings = univ.filter (fun G ↦ F.IsTwoRefinement G) := rfl

@[simp, grind =] theorem mem_twoCoarsenings_iff {F G : Finpartition s} :
    G ∈ F.twoCoarsenings ↔ F.IsTwoRefinement G := by simp [twoCoarsenings_def]

/-- The finset of all 2-coarsenings `G` of `F` with `F.mergedParts G = W`. -/
def twoCoarseningsWithMerged (F : Finpartition s) (W : Finset (Finset α)) :
    Finset (Finpartition s) := F.twoCoarsenings.filter (fun G ↦ F.mergedParts G = W)

theorem twoCoarseningsWithMerged_def (F : Finpartition s) (W : Finset (Finset α)) :
    F.twoCoarseningsWithMerged W = F.twoCoarsenings.filter (fun G ↦ F.mergedParts G = W) := rfl

@[simp, grind =] theorem mem_twoCoarseningsWithMerged_iff {F G : Finpartition s}
    {W : Finset (Finset α)} :
    G ∈ F.twoCoarseningsWithMerged W ↔ F.IsTwoRefinement G ∧ F.mergedParts G = W := by
  rw [twoCoarseningsWithMerged_def, mem_filter, mem_twoCoarsenings_iff]

theorem twoCoarseningsWithMerged_eq_empty_of_not_subset (F : Finpartition s)
    {W : Finset (Finset α)} (hW : ¬ W ⊆ F.parts) : F.twoCoarseningsWithMerged W = ∅ := by
  ext G; simp only [mem_twoCoarseningsWithMerged_iff, notMem_empty, iff_false, not_and]
  exact fun _ heq ↦ hW (heq ▸ mergedParts_subset_parts F G)

@[simp] theorem twoCoarseningsWithMerged_empty (F : Finpartition s) :
    F.twoCoarseningsWithMerged ∅ = {F} := by
  ext G; simp only [mem_twoCoarseningsWithMerged_iff, mem_singleton]
  exact ⟨fun ⟨h2, he⟩ ↦ ((mergedParts_eq_empty_iff h2).mp he).symm,
    by rintro rfl; exact ⟨IsTwoRefinement.refl _, mergedParts_self _⟩⟩

theorem pairwiseDisjoint_twoCoarseningsWithMerged (F : Finpartition s) :
    (F.parts.powerset : Set (Finset (Finset α))).PairwiseDisjoint F.twoCoarseningsWithMerged :=
  fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_twoCoarseningsWithMerged_iff.mp h₁).2.symm.trans
      (mem_twoCoarseningsWithMerged_iff.mp h₂).2)

theorem biUnion_twoCoarseningsWithMerged (F : Finpartition s) :
    F.parts.powerset.biUnion F.twoCoarseningsWithMerged = F.twoCoarsenings := by
  ext G
  simp only [mem_biUnion, mem_powerset, mem_twoCoarseningsWithMerged_iff, mem_twoCoarsenings_iff]
  exact ⟨fun ⟨_, _, h2, _⟩ ↦ h2, fun h2 ↦ ⟨F.mergedParts G, mergedParts_subset_parts F G, h2, rfl⟩⟩

/-- The finset of partitions `F` covered by `G` obtained by splitting the single block `B`. -/
def coversAt (G : Finpartition s) (B : Finset α) : Finset (Finpartition s) :=
  G.twoRefinementsWithSplit {B}

theorem coversAt_def (G : Finpartition s) (B : Finset α) :
    G.coversAt B = G.twoRefinementsWithSplit {B} := rfl

@[simp, grind =] theorem mem_coversAt_iff {F G : Finpartition s} {B : Finset α} :
    F ∈ G.coversAt B ↔ F.IsTwoRefinement G ∧ F.splitParts G = {B} := mem_twoRefinementsWithSplit_iff

theorem mem_coversAt_iff_covBy {F G : Finpartition s} {B : Finset α} :
    F ∈ G.coversAt B ↔ F ⋖ G ∧ F.splitParts G = {B} := by
  rw [mem_coversAt_iff]
  exact ⟨fun ⟨h2, hsp⟩ ↦ ⟨covBy_iff_isTwoRefinement_card_splitParts.mpr ⟨h2, by simp [hsp]⟩, hsp⟩,
    fun ⟨hcov, hsp⟩ ↦ ⟨isTwoRefinement_of_covBy hcov, hsp⟩⟩

/-- The finset of 2-block partitions of a finite set `B`. -/
def twoBlockPartitions (B : Finset α) : Finset (Finpartition B) :=
  univ.filter (fun P ↦ #P.parts = 2)

theorem twoBlockPartitions_def (B : Finset α) :
    twoBlockPartitions B = univ.filter (fun P ↦ #P.parts = 2) := rfl

@[simp, grind =] theorem mem_twoBlockPartitions_iff {B : Finset α} {P : Finpartition B} :
    P ∈ twoBlockPartitions B ↔ #P.parts = 2 := by simp [twoBlockPartitions_def]

theorem twoBlockPartitions_eq_empty_of_card_le_one {B : Finset α} (hB : #B ≤ 1) :
    twoBlockPartitions B = ∅ := by
  ext P; simp only [mem_twoBlockPartitions_iff, notMem_empty, iff_false]
  have : #P.parts ≤ #B := (card_mono bot_le).trans_eq (card_bot B); omega

end TwoRefinement

/-! ### 3. Bijections: Splittings ↔ 2-Refinements & Pairings ↔ 2-Coarsenings -/

section Bijections
variable {α : Type*} [DecidableEq α] {s : Finset α}

section SplittingBijection
variable (G : Finpartition s)

/-- Construct a 2-refinement of `G` by replacing each block `B ∈ S ∩ G.parts` by a chosen
2-block partition `P B` of `B` and leaving all blocks outside `S` intact. -/
def twoRefinementOfSplittings (S : Finset (Finset α))
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) : Finpartition s :=
  G.bind fun B _ ↦ if hBS : B ∈ S then (P ⟨B, hBS⟩).val else ⊤

theorem twoRefinementOfSplittings_def (S : Finset (Finset α))
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) : G.twoRefinementOfSplittings S P =
      G.bind fun B _ ↦ if hBS : B ∈ S then (P ⟨B, hBS⟩).val else ⊤ := rfl

theorem twoRefinementOfSplittings_le (S : Finset (Finset α))
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) :
    G.twoRefinementOfSplittings S P ≤ G := G.bind_le _

theorem restrictPart_twoRefinementOfSplittings (S : Finset (Finset α))
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) {B : Finset α} (hB : B ∈ G.parts) :
    (G.twoRefinementOfSplittings S P).restrictPart (G.twoRefinementOfSplittings_le S P) hB =
      if hBS : B ∈ S then (P ⟨B, hBS⟩).val else ⊤ := by
  rw [restrictPart_eq_restrict, twoRefinementOfSplittings_def, restrict_bind hB]

theorem subparts_twoRefinementOfSplittings_of_mem {S : Finset (Finset α)}
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) {B : Finset α}
    (hBG : B ∈ G.parts) (hBS : B ∈ S) :
    (G.twoRefinementOfSplittings S P).subparts B = (P ⟨B, hBS⟩).val.parts := by
  simpa only [parts_restrictPart, hBS, ↓reduceDIte] using
    congrArg Finpartition.parts (restrictPart_twoRefinementOfSplittings G S P hBG)

theorem subparts_twoRefinementOfSplittings_of_notMem {S : Finset (Finset α)}
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) {B : Finset α}
    (hBG : B ∈ G.parts) (hBS : B ∉ S) :
    (G.twoRefinementOfSplittings S P).subparts B = {B} := by
  simpa only [parts_restrictPart, hBS, ↓reduceDIte, parts_top (G.ne_empty hBG)] using
    congrArg Finpartition.parts (restrictPart_twoRefinementOfSplittings G S P hBG)

theorem isTwoRefinement_twoRefinementOfSplittings (S : Finset (Finset α))
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) :
    (G.twoRefinementOfSplittings S P).IsTwoRefinement G := by
  refine ⟨G.twoRefinementOfSplittings_le S P, fun B hBG ↦ ?_⟩
  by_cases hBS : B ∈ S
  · rw [subpartCount_def, subparts_twoRefinementOfSplittings_of_mem G P hBG hBS,
      (P ⟨B, hBS⟩).property]
  · rw [subpartCount_def, subparts_twoRefinementOfSplittings_of_notMem G P hBG hBS, card_singleton]
    omega

theorem splitParts_twoRefinementOfSplittings {S : Finset (Finset α)} (hS : S ⊆ G.parts)
    (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) :
    (G.twoRefinementOfSplittings S P).splitParts G = S := by
  ext B; rw [mem_splitParts_iff]
  refine ⟨fun ⟨hBG, h2⟩ ↦ ?_, fun hBS ↦ ⟨hS hBS, by
    rw [subpartCount_def, subparts_twoRefinementOfSplittings_of_mem G P (hS hBS) hBS,
      (P ⟨B, hBS⟩).property]⟩⟩
  by_contra hBS
  rw [subpartCount_def, subparts_twoRefinementOfSplittings_of_notMem G P hBG hBS,
    card_singleton] at h2; omega

theorem mem_twoRefinementsWithSplit_twoRefinementOfSplittings {S : Finset (Finset α)}
    (hS : S ⊆ G.parts) (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) :
    G.twoRefinementOfSplittings S P ∈ G.twoRefinementsWithSplit S :=
  mem_twoRefinementsWithSplit_iff.mpr
    ⟨isTwoRefinement_twoRefinementOfSplittings G S P, splitParts_twoRefinementOfSplittings G hS P⟩

/-- Bundled equivalence between 2-refinements `F` of `G` with split-block set `S ⊆ G.parts` and
families of 2-block partitions `P B` (`B ∈ S`). -/
def twoRefinementsWithSplitEquiv {S : Finset (Finset α)} (hS : S ⊆ G.parts) :
    {F // F ∈ G.twoRefinementsWithSplit S} ≃ ∀ B : S, {P : Finpartition B.val // #P.parts = 2} where
  toFun F B := have hF := mem_twoRefinementsWithSplit_iff.mp F.property
    ⟨F.val.restrictPart hF.1.le (hS B.property), by
      rw [card_parts_restrictPart]
      exact (mem_splitParts_iff.mp (by rw [hF.2]; exact B.property : B.val ∈ F.val.splitParts G)).2⟩
  invFun P := ⟨G.twoRefinementOfSplittings S P,
    mem_twoRefinementsWithSplit_twoRefinementOfSplittings G hS P⟩
  left_inv F := Subtype.ext <| by
    have hF := mem_twoRefinementsWithSplit_iff.mp F.property
    dsimp only; rw [twoRefinementOfSplittings_def]; conv_rhs => rw [← bind_restrict hF.1.le]
    congr 1; funext B hBG
    by_cases hBS : B ∈ S
    · simp only [hBS, ↓reduceDIte, restrictPart_eq_restrict]
    · simp only [hBS, ↓reduceDIte]; rw [← restrictPart_eq_restrict F.val hF.1.le hBG]; ext C
      have h1 : F.val.subpartCount B = 1 :=
        (hF.1.subpartCount_eq_one_or_two hBG).resolve_right fun h2 ↦
          (hF.2.symm ▸ hBS : B ∉ F.val.splitParts G) (mem_splitParts_iff.mpr ⟨hBG, h2⟩)
      rw [parts_restrictPart, subparts_eq_singleton_of_subpartCount_eq_one hF.1.le hBG h1,
        parts_top (G.ne_empty hBG)]
  right_inv P := funext fun B ↦ Subtype.ext <| by
    simpa only [B.property, ↓reduceDIte] using restrictPart_twoRefinementOfSplittings G S P
        (hS B.property)

@[simp, grind =] theorem twoRefinementsWithSplitEquiv_apply {S : Finset (Finset α)}
    (hS : S ⊆ G.parts) (F : {F // F ∈ G.twoRefinementsWithSplit S}) (B : S) :
    (G.twoRefinementsWithSplitEquiv hS F B).val =
      F.val.restrictPart (mem_twoRefinementsWithSplit_iff.mp F.property).1.le (hS B.property) := rfl

@[simp, grind =] theorem twoRefinementsWithSplitEquiv_symm_apply {S : Finset (Finset α)}
    (hS : S ⊆ G.parts) (P : ∀ B : S, {Q : Finpartition B.val // #Q.parts = 2}) :
    ((G.twoRefinementsWithSplitEquiv hS).symm P).val = G.twoRefinementOfSplittings S P := rfl

/-- The number of 2-refinements of `G` splitting precisely `S ⊆ G.parts` equals
`∏ B ∈ S, #(twoBlockPartitions B)`. -/
theorem card_twoRefinementsWithSplit {S : Finset (Finset α)} (hS : S ⊆ G.parts) :
    #(G.twoRefinementsWithSplit S) = ∏ B ∈ S, #(twoBlockPartitions B) := by
  rw [← Fintype.card_coe, Fintype.card_congr (G.twoRefinementsWithSplitEquiv hS),
    Fintype.card_pi, ← prod_coe_sort S]
  exact prod_congr rfl fun B _ ↦ by rw [Fintype.card_subtype, ← twoBlockPartitions_def]

/-- Bundled equivalence between covers of `G` at `B ∈ G.parts` and 2-block partitions of `B`. -/
def coversAtEquivTwoBlockPartitions {B : Finset α} (hB : B ∈ G.parts) :
    {F // F ∈ G.coversAt B} ≃ {P : Finpartition B // #P.parts = 2} :=
  (G.twoRefinementsWithSplitEquiv (singleton_subset_iff.mpr hB)).trans
    { toFun := fun f ↦ f ⟨B, mem_singleton_self B⟩
      invFun := fun P C ↦ ⟨P.val.copy
          (mem_singleton.mp C.property).symm, by rw [copy_parts]; exact P.property⟩
      left_inv := fun f ↦ funext fun ⟨C, hC⟩ ↦ by
        obtain rfl : C = B := mem_singleton.mp hC; exact Subtype.ext (by ext; simp)
      right_inv := fun P ↦ Subtype.ext (by ext; simp) }

@[simp, grind =] theorem coversAtEquivTwoBlockPartitions_apply {B : Finset α} (hB : B ∈ G.parts)
    (F : {F // F ∈ G.coversAt B}) : (G.coversAtEquivTwoBlockPartitions hB F).val =
      F.val.restrictPart (mem_coversAt_iff.mp F.property).1.le hB := rfl

theorem card_coversAt {B : Finset α} (hB : B ∈ G.parts) :
    #(G.coversAt B) = #(twoBlockPartitions B) := by
  rw [coversAt_def, card_twoRefinementsWithSplit G (singleton_subset_iff.mpr hB), prod_singleton]
end SplittingBijection

section SplitOneBlock
variable (F G : Finpartition s) (h : F.IsTwoRefinement G) {B : Finset α} (hB : B ∈ F.splitParts G)
/-- Intermediate partition in `[F, G]` splitting only `B ∈ F.splitParts G` into `F.subparts B`. -/
def splitOneBlock : Finpartition s :=
  ((G.coversAtEquivTwoBlockPartitions (splitParts_subset_parts F G hB)).symm
    ⟨F.restrictPart h.le (splitParts_subset_parts F G hB), by
      rw [card_parts_restrictPart]; exact (mem_splitParts_iff.mp hB).2⟩).val

theorem splitOneBlock_def : F.splitOneBlock G h hB =
    ((G.coversAtEquivTwoBlockPartitions (splitParts_subset_parts F G hB)).symm
      ⟨F.restrictPart h.le (splitParts_subset_parts F G hB), by
        rw [card_parts_restrictPart]; exact (mem_splitParts_iff.mp hB).2⟩).val := rfl

theorem mem_coversAt_splitOneBlock : F.splitOneBlock G h hB ∈ G.coversAt B :=
  ((G.coversAtEquivTwoBlockPartitions (splitParts_subset_parts F G hB)).symm _).property

theorem subparts_splitOneBlock_self : (F.splitOneBlock G h hB).subparts B = F.subparts B := by
  rw [splitOneBlock_def]
  have h1 := (G.coversAtEquivTwoBlockPartitions (splitParts_subset_parts F G hB)).apply_symm_apply
    ⟨F.restrictPart h.le (splitParts_subset_parts F G hB), by
      rw [card_parts_restrictPart]; exact (mem_splitParts_iff.mp hB).2⟩
  simpa only [coversAtEquivTwoBlockPartitions_apply, parts_restrictPart] using
    congrArg (fun x ↦ x.val.parts) h1

theorem splitOneBlock_le : F.splitOneBlock G h hB ≤ G :=
  (mem_coversAt_iff.mp (mem_coversAt_splitOneBlock F G h hB)).1.le

theorem le_splitOneBlock : F ≤ F.splitOneBlock G h hB := by
  obtain ⟨h2, hsp⟩ := mem_coversAt_iff.mp (mem_coversAt_splitOneBlock F G h hB)
  intro A hAF; obtain ⟨C, hCG, hAC⟩ := h.le hAF
  by_cases hCB : C = B
  · subst hCB; exact ⟨A, (mem_subparts_iff.mp (by
      rw [subparts_splitOneBlock_self F G h hB]; exact mem_subparts_iff.mpr ⟨hAF, hAC⟩)).1,
      Subset.rfl⟩
  · have h1 : (F.splitOneBlock G h hB).subpartCount C = 1 :=
      (h2.subpartCount_eq_one_or_two hCG).resolve_right fun hc2 ↦
        hCB (mem_singleton.mp (hsp ▸ mem_splitParts_iff.mpr ⟨hCG, hc2⟩))
    exact ⟨C, (mem_subparts_iff.mp ((subparts_eq_singleton_of_subpartCount_eq_one h2.le hCG h1) ▸
      mem_singleton_self C)).1, hAC⟩
end SplitOneBlock

/-- For any `Q : Finpartition F.parts` and `p ∈ Q.parts`, `F.subparts (p.biUnion id) = p`. -/
theorem subparts_biUnion_of_mem_parts_coarsening (F : Finpartition s)
    (Q : Finpartition F.parts) {p : Finset (Finset α)} (hp : p ∈ Q.parts) :
    F.subparts (p.biUnion id) = p := by
  ext A; simp only [mem_subparts_iff]
  refine ⟨fun ⟨hAF, hsub⟩ ↦ ?_, fun hAp ↦ ⟨Q.le hp hAp, subset_biUnion_of_mem id hAp⟩⟩
  obtain ⟨x, hx⟩ := F.nonempty_of_mem_parts hAF
  obtain ⟨B, hBp, hxB⟩ := mem_biUnion.mp (hsub hx)
  exact (F.eq_of_mem_parts hAF (Q.le hp hBp) hx hxB) ▸ hBp

section PairingBijection
variable (F : Finpartition s) {W : Finset (Finset α)} (hW : W ⊆ F.parts)

/-- Coarsen `F` by merging blocks in `W ⊆ F.parts` according to a partition `M` of `W`. -/
def twoCoarseningOfPairing (M : Finpartition W) : Finpartition s :=
  F.coarsenPartitionParts (disjUnionCompl hW M (⊥ : Finpartition (F.parts \ W)))

theorem twoCoarseningOfPairing_def (M : Finpartition W) : F.twoCoarseningOfPairing hW M =
    F.coarsenPartitionParts (disjUnionCompl hW M (⊥ : Finpartition (F.parts \ W))) := rfl

theorem parts_twoCoarseningOfPairing (M : Finpartition W) :
    (F.twoCoarseningOfPairing hW M).parts =
      M.parts.image (fun p ↦ p.biUnion id) ∪ (F.parts \ W) := by
  rw [twoCoarseningOfPairing_def, parts_coarsenPartitionParts, parts_disjUnionCompl, image_union]
  congr 1; ext B; simp only [mem_image, mem_bot_iff]
  exact ⟨by rintro ⟨p, ⟨A, hA, rfl⟩, rfl⟩; simpa using hA, fun hB ↦ ⟨{B}, ⟨B, hB, rfl⟩, by simp⟩⟩

theorem le_twoCoarseningOfPairing (M : Finpartition W) : F ≤ F.twoCoarseningOfPairing hW M :=
  F.le_coarsenPartitionParts _

theorem subparts_twoCoarseningOfPairing {W : Finset (Finset α)} (hW : W ⊆ F.parts)
    (M : Finpartition W) {p : Finset (Finset α)} (hp : p ∈ M.parts) :
    F.subparts (p.biUnion id) = p :=
  subparts_biUnion_of_mem_parts_coarsening F (disjUnionCompl hW M ⊥)
    (by rw [parts_disjUnionCompl]; exact mem_union_left _ hp)

theorem isTwoRefinement_twoCoarseningOfPairing {M : Finpartition W} (hM : M.IsPairing) :
    F.IsTwoRefinement (F.twoCoarseningOfPairing hW M) := by
  refine ⟨F.le_twoCoarseningOfPairing hW M, fun B hB ↦ ?_⟩
  rw [parts_twoCoarseningOfPairing, mem_union] at hB
  rcases hB with hB | hB
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hB
    rw [subpartCount_def, subparts_twoCoarseningOfPairing F hW M hp, isPairing_iff.mp hM p hp]
  · rw [F.subpartCount_of_mem_parts (sdiff_subset hB)]; omega

theorem splitParts_twoCoarseningOfPairing {M : Finpartition W} (hM : M.IsPairing) :
    F.splitParts (F.twoCoarseningOfPairing hW M) = M.parts.image (fun p ↦ p.biUnion id) := by
  ext B; rw [mem_splitParts_iff, parts_twoCoarseningOfPairing, mem_union]
  refine ⟨fun ⟨hB, h2⟩ ↦ hB.resolve_right fun hBsdiff ↦ by
      have := F.subpartCount_of_mem_parts (sdiff_subset hBsdiff); omega,
    fun hB ↦ ⟨Or.inl hB, by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hB
      rw [subpartCount_def, subparts_twoCoarseningOfPairing F hW M hp, isPairing_iff.mp hM p hp]⟩⟩

theorem mergedParts_twoCoarseningOfPairing {M : Finpartition W} (hM : M.IsPairing) :
    F.mergedParts (F.twoCoarseningOfPairing hW M) = W := by
  rw [mergedParts_eq_biUnion_splitParts (isTwoRefinement_twoCoarseningOfPairing F hW hM),
    splitParts_twoCoarseningOfPairing F hW hM]
  ext A; simp only [mem_biUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hA⟩
    rw [subparts_twoCoarseningOfPairing F hW M hp] at hA; exact M.le hp hA
  · intro hAW; obtain ⟨p, hp, hAp⟩ := M.exists_mem hAW
    exact ⟨p.biUnion id, ⟨p, hp, rfl⟩, by rwa [subparts_twoCoarseningOfPairing F hW M hp]⟩
end PairingBijection

/-- For a 2-refinement `F` of `G` with `F.mergedParts G = W`, the induced pairing of `W` whose
blocks are the pairs `F.subparts B` (`B ∈ F.splitParts G`). -/
def inducedPairing {F G : Finpartition s} {W : Finset (Finset α)}
    (hFG : F.IsTwoRefinement G) (hW : F.mergedParts G = W) : Finpartition W where
  parts := (F.splitParts G).image F.subparts
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]; intro _ hp₁ _ hp₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp (mem_coe.mp hp₁)
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp (mem_coe.mp hp₂)
    exact (pairwiseDisjoint_subparts F G) (splitParts_subset_parts F G hB₁)
      (splitParts_subset_parts F G hB₂) fun heq ↦ hne (congrArg F.subparts heq)
  sup_parts := by
    rw [sup_eq_biUnion, ← hW, mergedParts_eq_biUnion_splitParts hFG]
    ext A; simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨B, hB, rfl⟩, hA⟩ ↦ ⟨B, hB, hA⟩,
      fun ⟨B, hB, hA⟩ ↦ ⟨F.subparts B, ⟨B, hB, rfl⟩, hA⟩⟩
  bot_notMem h := by
    obtain ⟨B, hB, hBeq⟩ := mem_image.mp h
    have h2 : #(F.subparts B) = 2 := by rw [← subpartCount_def]; exact (mem_splitParts_iff.mp hB).2
    rw [hBeq] at h2; simp at h2

@[simp, grind =] theorem parts_inducedPairing {F G : Finpartition s} {W : Finset (Finset α)}
    (hFG : F.IsTwoRefinement G) (hW : F.mergedParts G = W) :
    (inducedPairing hFG hW).parts = (F.splitParts G).image F.subparts := rfl

theorem isPairing_inducedPairing {F G : Finpartition s} {W : Finset (Finset α)}
    (hFG : F.IsTwoRefinement G) (hW : F.mergedParts G = W) : (inducedPairing hFG hW).IsPairing := by
  rw [isPairing_iff]; intro p hp
  obtain ⟨B, hB, rfl⟩ := mem_image.mp (parts_inducedPairing hFG hW ▸ hp)
  rw [← subpartCount_def]; exact (mem_splitParts_iff.mp hB).2

theorem inducedPairing_twoCoarseningOfPairing (F : Finpartition s) {W : Finset (Finset α)}
    (hW : W ⊆ F.parts) {M : Finpartition W} (hM : M.IsPairing) :
    inducedPairing (isTwoRefinement_twoCoarseningOfPairing F hW hM)
      (mergedParts_twoCoarseningOfPairing F hW hM) = M := by
  ext p; rw [parts_inducedPairing, splitParts_twoCoarseningOfPairing F hW hM, image_image]
  have hc : M.parts.image (F.subparts ∘ fun q ↦ q.biUnion id) = M.parts.image id :=
    image_congr fun q hq ↦ subparts_twoCoarseningOfPairing F hW M hq
  rw [hc, image_id]

theorem twoCoarseningOfPairing_inducedPairing {F G : Finpartition s} {W : Finset (Finset α)}
    (hWsub : W ⊆ F.parts) (hFG : F.IsTwoRefinement G) (hW : F.mergedParts G = W) :
    F.twoCoarseningOfPairing hWsub (inducedPairing hFG hW) = G := by
  ext B; rw [parts_twoCoarseningOfPairing, parts_inducedPairing, image_image]
  have h1 : (F.splitParts G).image ((fun p ↦ p.biUnion id) ∘ F.subparts) = F.splitParts G := by
    have hc : (F.splitParts G).image ((fun p ↦ p.biUnion id) ∘ F.subparts) =
        (F.splitParts G).image id :=
      image_congr fun C hC ↦ biUnion_subparts_of_le hFG.le (splitParts_subset_parts F G hC)
    rw [hc, image_id]
  have h2 : F.parts \ W = F.unchangedPartsRight G := by
    rw [unchangedPartsRight_eq_unchangedPartsLeft hFG.le, ← hW]
    ext A; simp only [mem_sdiff, mem_mergedParts_iff, mem_unchangedPartsLeft_iff]; tauto
  rw [h1, h2, splitParts_union_unchangedPartsRight hFG]

/-- Bundled equivalence between 2-coarsenings `G` of `F` with merged-block set `W ⊆ F.parts` and
pairings `M : Finpartition W` (`M.IsPairing`). -/
def twoCoarseningsWithMergedEquiv (F : Finpartition s) {W : Finset (Finset α)}
    (hW : W ⊆ F.parts) :
    {G // G ∈ F.twoCoarseningsWithMerged W} ≃ {M : Finpartition W // M.IsPairing} where
  toFun G := let hG := mem_twoCoarseningsWithMerged_iff.mp G.property
    ⟨inducedPairing hG.1 hG.2, isPairing_inducedPairing hG.1 hG.2⟩
  invFun M := ⟨F.twoCoarseningOfPairing hW M.val, mem_twoCoarseningsWithMerged_iff.mpr
    ⟨isTwoRefinement_twoCoarseningOfPairing F hW M.property,
      mergedParts_twoCoarseningOfPairing F hW M.property⟩⟩
  left_inv G := Subtype.ext <| twoCoarseningOfPairing_inducedPairing hW
    (mem_twoCoarseningsWithMerged_iff.mp G.property).1
        (mem_twoCoarseningsWithMerged_iff.mp G.property).2
  right_inv M := Subtype.ext <| inducedPairing_twoCoarseningOfPairing F hW M.property

@[simp, grind =] theorem twoCoarseningsWithMergedEquiv_apply (F : Finpartition s)
    {W : Finset (Finset α)} (hW : W ⊆ F.parts) (G : {G // G ∈ F.twoCoarseningsWithMerged W}) :
    (F.twoCoarseningsWithMergedEquiv hW G).val =
      inducedPairing (mem_twoCoarseningsWithMerged_iff.mp G.property).1
        (mem_twoCoarseningsWithMerged_iff.mp G.property).2 := rfl

@[simp, grind =] theorem twoCoarseningsWithMergedEquiv_symm_apply (F : Finpartition s)
    {W : Finset (Finset α)} (hW : W ⊆ F.parts) (M : {M : Finpartition W // M.IsPairing}) :
    ((F.twoCoarseningsWithMergedEquiv hW).symm M).val = F.twoCoarseningOfPairing hW M.val := rfl

end Bijections

/-! ### 4. Möbius function and ratio identities for covers and 2-refinements -/

section MobiusRatios
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- For a 2-refinement `F` of `G`, `μ_𝕜(F, G) = (-1)^(|S(F, G)|)`. -/
theorem mu_of_isTwoRefinement {𝕜 : Type*} [CommRing 𝕜] {F G : Finpartition s}
    (h : F.IsTwoRefinement G) : IncidenceAlgebra.mu 𝕜 F G = (-1 : 𝕜) ^ #(F.splitParts G) := by
  rw [IncidenceAlgebra.mu_finpartition F G h.le, card_sub_card_eq_card_splitParts h,
    prod_eq_one fun B hB ↦ (h.subpartCount_eq_one_or_two hB).elim (by simp [·]) (by simp [·]),
    mul_one]

/-- For a covering relation `F ⋖ G`, `μ_𝕜(F, G) = -1`. -/
theorem mu_of_covBy {𝕜 : Type*} [CommRing 𝕜] {F G : Finpartition s} (h : F ⋖ G) :
    IncidenceAlgebra.mu 𝕜 F G = -1 := by
  obtain ⟨h2, h1⟩ := covBy_iff_isTwoRefinement_card_splitParts.mp h
  rw [mu_of_isTwoRefinement h2, h1, pow_one]

/-- General commutative-ring Möbius ratio identity in product form for a 2-refinement `F` of `G`. -/
theorem mu_bot_mul_prod_factorial_eq_ring {𝕜 : Type*} [CommRing 𝕜] {F G : Finpartition s}
    (h : F.IsTwoRefinement G) :
    IncidenceAlgebra.mu 𝕜 ⊥ F * (∏ B ∈ F.splitParts G, ((#B - 1).factorial : 𝕜)) =
      (-1 : 𝕜) ^ #(F.splitParts G) * IncidenceAlgebra.mu 𝕜 ⊥ G *
        ∏ B ∈ F.splitParts G, (∏ A ∈ F.subparts B, ((#A - 1).factorial : 𝕜)) := by
  rw [IncidenceAlgebra.mu_bot_finpartition F, IncidenceAlgebra.mu_bot_finpartition G]
  have hFcard : #F.parts ≤ #s := (card_mono bot_le).trans_eq (card_bot s)
  have hadd := card_parts_eq_add_card_splitParts h
  have hexp : #s - #G.parts = (#s - #F.parts) + #(F.splitParts G) := by omega
  have hsq : (-1 : 𝕜) ^ #(F.splitParts G) * (-1 : 𝕜) ^ #(F.splitParts G) = 1 := by
    rw [← mul_pow]; simp
  have hsign : (-1 : 𝕜) ^ (#s - #F.parts) =
      (-1 : 𝕜) ^ #(F.splitParts G) * (-1 : 𝕜) ^ (#s - #G.parts) := by
    rw [hexp, pow_add]; calc
      (-1 : 𝕜) ^ (#s - #F.parts) = (-1 : 𝕜) ^ (#s - #F.parts) * 1 := (mul_one _).symm
      _ = (-1 : 𝕜) ^ (#s - #F.parts) *
          ((-1 : 𝕜) ^ #(F.splitParts G) * (-1 : 𝕜) ^ #(F.splitParts G)) := by rw [hsq]
      _ = (-1 : 𝕜) ^ #(F.splitParts G) *
          ((-1 : 𝕜) ^ (#s - #F.parts) * (-1 : 𝕜) ^ #(F.splitParts G)) := by ring
  have hprodF : (∏ A ∈ F.parts, ((#A - 1).factorial : 𝕜)) =
      (∏ B ∈ F.splitParts G, ∏ A ∈ F.subparts B, ((#A - 1).factorial : 𝕜)) *
        (∏ A ∈ F.unchangedPartsLeft G, ((#A - 1).factorial : 𝕜)) := by
    rw [← mergedParts_union_unchangedPartsLeft F G,
      prod_union (disjoint_mergedParts_unchangedPartsLeft F G),
      mergedParts_eq_biUnion_splitParts h,
      prod_biUnion ((pairwiseDisjoint_subparts F G).subset (splitParts_subset_parts F G))]
  have hprodG : (∏ B ∈ G.parts, ((#B - 1).factorial : 𝕜)) =
      (∏ B ∈ F.splitParts G, ((#B - 1).factorial : 𝕜)) *
        (∏ B ∈ F.unchangedPartsLeft G, ((#B - 1).factorial : 𝕜)) := by
    rw [← splitParts_union_unchangedPartsRight h,
      prod_union (disjoint_splitParts_unchangedPartsRight F G),
      unchangedPartsRight_eq_unchangedPartsLeft h.le]
  rw [hsign, hprodF, hprodG]; ring

/-- Integer Möbius ratio identity for a 2-refinement `F` of `G` (denominator-free form). -/
theorem mu_bot_mul_prod_factorial_eq {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    IncidenceAlgebra.mu ℤ ⊥ F * (∏ B ∈ F.splitParts G, ((#B - 1).factorial : ℤ)) =
      (-1 : ℤ) ^ #(F.splitParts G) * IncidenceAlgebra.mu ℤ ⊥ G *
        ∏ B ∈ F.splitParts G, (∏ A ∈ F.subparts B, ((#A - 1).factorial : ℤ)) :=
  mu_bot_mul_prod_factorial_eq_ring h

/-- Single-block cover Möbius product identity in any commutative ring `𝕜`. -/
theorem mu_bot_mul_factorial_mergeParts {𝕜 : Type*} [CommRing 𝕜] (F : Finpartition s)
    {I J : Finset α} (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hIJ : I ≠ J) :
    IncidenceAlgebra.mu 𝕜 ⊥ F * ((#(I ∪ J) - 1).factorial : 𝕜) =
      -IncidenceAlgebra.mu 𝕜 ⊥ (F.mergeParts hI hJ) *
        (((#I - 1).factorial : 𝕜) * ((#J - 1).factorial : 𝕜)) := by
  have h := mu_bot_mul_prod_factorial_eq_ring (𝕜 := 𝕜) (isTwoRefinement_mergeParts F hI hJ)
  rw [splitParts_mergeParts F hI hJ hIJ, card_singleton, pow_one, prod_singleton,
    prod_singleton, subparts_mergeParts_union F hI hJ, prod_pair hIJ] at h
  simpa [neg_mul] using h

/-- In any ring of characteristic zero, `μ_𝕜(⊥, G) ≠ 0` for every partition `G : Finpartition s`. -/
theorem mu_bot_finpartition_ne_zero_of_charZero {𝕜 : Type*} [Ring 𝕜] [CharZero 𝕜]
    (G : Finpartition s) : IncidenceAlgebra.mu 𝕜 ⊥ G ≠ 0 := by
  rw [← IncidenceAlgebra.intCast_mu]
  exact Int.cast_ne_zero.mpr (IncidenceAlgebra.mu_bot_finpartition_ne_zero G)

/-- Möbius ratio identity for a 2-refinement `F` of `G` in any field of characteristic zero. -/
theorem mu_bot_div_mu_bot_of_isTwoRefinement {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    IncidenceAlgebra.mu 𝕜 ⊥ F / IncidenceAlgebra.mu 𝕜 ⊥ G =
      (-1 : 𝕜) ^ #(F.splitParts G) *
        ∏ B ∈ F.splitParts G,
          (∏ A ∈ F.subparts B, ((#A - 1).factorial : 𝕜)) / ((#B - 1).factorial : 𝕜) := by
  have hGne := mu_bot_finpartition_ne_zero_of_charZero (𝕜 := 𝕜) G
  have hBne : (∏ B ∈ F.splitParts G, ((#B - 1).factorial : 𝕜)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [prod_div_distrib, mul_div_assoc', div_eq_div_iff hGne hBne,
    mu_bot_mul_prod_factorial_eq_ring h]; ring

/-- Single-block cover Möbius ratio identity in any field of characteristic zero. -/
theorem mu_bot_div_mu_bot_mergeParts {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (F : Finpartition s)
    {I J : Finset α} (hI : I ∈ F.parts) (hJ : J ∈ F.parts) (hIJ : I ≠ J) :
    IncidenceAlgebra.mu 𝕜 ⊥ F / IncidenceAlgebra.mu 𝕜 ⊥ (F.mergeParts hI hJ) =
      -((((#I - 1).factorial : 𝕜) * ((#J - 1).factorial : 𝕜)) /
        ((#(I ∪ J) - 1).factorial : 𝕜)) := by
  have hGne := mu_bot_finpartition_ne_zero_of_charZero (𝕜 := 𝕜) (F.mergeParts hI hJ)
  have hfac : ((#(I ∪ J) - 1).factorial : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← neg_div, div_eq_div_iff hGne hfac, mu_bot_mul_factorial_mergeParts F hI hJ hIJ]; ring

/-- Factorization of `μ(⊥, F) / μ(⊥, G)` into the product of single-block cover ratios. -/
theorem mu_bot_div_mu_bot_eq_prod_splitOneBlock {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {F G : Finpartition s} (h : F.IsTwoRefinement G) :
    IncidenceAlgebra.mu 𝕜 ⊥ F / IncidenceAlgebra.mu 𝕜 ⊥ G =
      ∏ B ∈ (F.splitParts G).attach,
        (IncidenceAlgebra.mu 𝕜 ⊥ (F.splitOneBlock G h B.property) / IncidenceAlgebra.mu 𝕜 ⊥ G) := by
  have hfac (B : F.splitParts G) :
      IncidenceAlgebra.mu 𝕜 ⊥ (F.splitOneBlock G h B.property) / IncidenceAlgebra.mu 𝕜 ⊥ G =
        (-1 : 𝕜) * ((∏ A ∈ F.subparts B.val, ((#A - 1).factorial : 𝕜)) /
          ((#B.val - 1).factorial : 𝕜)) := by
    obtain ⟨h2, hsp⟩ := mem_coversAt_iff.mp (mem_coversAt_splitOneBlock F G h B.property)
    rw [mu_bot_div_mu_bot_of_isTwoRefinement h2, hsp, card_singleton, pow_one, prod_singleton,
      subparts_splitOneBlock_self F G h B.property]
  rw [prod_congr rfl fun B _ ↦ hfac B, prod_mul_distrib, prod_const, card_attach,
    mu_bot_div_mu_bot_of_isTwoRefinement h]
  exact congrArg _ (prod_attach (F.splitParts G) fun B ↦
    (∏ A ∈ F.subparts B, ((#A - 1).factorial : 𝕜)) / ((#B - 1).factorial : 𝕜)).symm

end MobiusRatios

/-! ### 5. Compatibility with `disjUnionCompl` -/

section DisjUnionCompl
variable {α : Type*} [DecidableEq α] {s u : Finset α}

theorem subparts_disjUnionCompl_left (hu : u ⊆ s) (P : Finpartition u)
    (Q : Finpartition (s \ u)) {B : Finset α} (hBu : B ⊆ u) :
    (disjUnionCompl hu P Q).subparts B = P.subparts B := by
  ext C; simp only [mem_subparts_iff, parts_disjUnionCompl, mem_union]
  refine ⟨fun ⟨hPQ, hCB⟩ ↦ ⟨hPQ.resolve_right fun hCQ ↦ ?_, hCB⟩, fun ⟨h, h'⟩ ↦ ⟨Or.inl h, h'⟩⟩
  obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hCQ
  exact (mem_sdiff.mp (Q.le hCQ hx)).2 (hBu (hCB hx))

theorem subparts_disjUnionCompl_right (hu : u ⊆ s) (P : Finpartition u)
    (Q : Finpartition (s \ u)) {B : Finset α} (hBu : B ⊆ s \ u) :
    (disjUnionCompl hu P Q).subparts B = Q.subparts B := by
  ext C; simp only [mem_subparts_iff, parts_disjUnionCompl, mem_union]
  refine ⟨fun ⟨hPQ, hCB⟩ ↦ ⟨hPQ.resolve_left fun hCP ↦ ?_, hCB⟩, fun ⟨h, h'⟩ ↦ ⟨Or.inr h, h'⟩⟩
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hCP
  exact (mem_sdiff.mp (hBu (hCB hx))).2 (P.le hCP hx)

theorem subpartCount_disjUnionCompl_left (hu : u ⊆ s) (P : Finpartition u)
    (Q : Finpartition (s \ u)) {B : Finset α} (hBu : B ⊆ u) :
    (disjUnionCompl hu P Q).subpartCount B = P.subpartCount B := by
  rw [subpartCount_def, subparts_disjUnionCompl_left hu P Q hBu, subpartCount_def]

theorem subpartCount_disjUnionCompl_right (hu : u ⊆ s) (P : Finpartition u)
    (Q : Finpartition (s \ u)) {B : Finset α} (hBu : B ⊆ s \ u) :
    (disjUnionCompl hu P Q).subpartCount B = Q.subpartCount B := by
  rw [subpartCount_def, subparts_disjUnionCompl_right hu P Q hBu, subpartCount_def]

private lemma filter_subpartCount_disjUnionCompl (hu : u ⊆ s) (k : ℕ)
    (P₁ P₂ : Finpartition u) (Q₁ Q₂ : Finpartition (s \ u)) :
    (disjUnionCompl hu P₂ Q₂).parts.filter (fun B ↦ (disjUnionCompl hu P₁ Q₁).subpartCount B = k) =
      P₂.parts.filter (fun B ↦ P₁.subpartCount B = k) ∪
        Q₂.parts.filter (fun B ↦ Q₁.subpartCount B = k) := by
  ext B; simp only [mem_filter, mem_union, parts_disjUnionCompl]
  exact ⟨fun ⟨hPQ, hk⟩ ↦ hPQ.elim
    (fun h ↦ Or.inl ⟨h, by rwa [subpartCount_disjUnionCompl_left hu P₁ Q₁ (P₂.le h)] at hk⟩)
    (fun h ↦ Or.inr ⟨h, by rwa [subpartCount_disjUnionCompl_right hu P₁ Q₁ (Q₂.le h)] at hk⟩),
   fun h ↦ h.elim
    (fun ⟨hB, hk⟩ ↦ ⟨Or.inl hB, by rwa [subpartCount_disjUnionCompl_left hu P₁ Q₁ (P₂.le hB)]⟩)
    (fun ⟨hB, hk⟩ ↦ ⟨Or.inr hB, by rwa [subpartCount_disjUnionCompl_right hu P₁ Q₁ (Q₂.le hB)]⟩)⟩

/-- `disjUnionCompl` preserves and reflects `IsTwoRefinement` componentwise. -/
theorem isTwoRefinement_disjUnionCompl (hu : u ⊆ s)
    {P₁ P₂ : Finpartition u} {Q₁ Q₂ : Finpartition (s \ u)} :
    (disjUnionCompl hu P₁ Q₁).IsTwoRefinement (disjUnionCompl hu P₂ Q₂) ↔
      P₁.IsTwoRefinement P₂ ∧ Q₁.IsTwoRefinement Q₂ := by
  rw [isTwoRefinement_iff, isTwoRefinement_iff, isTwoRefinement_iff,
    disjUnionCompl_le_disjUnionCompl_iff hu]
  refine ⟨fun ⟨⟨hP, hQ⟩, hle⟩ ↦ ⟨⟨hP, fun B hB ↦ ?_⟩, ⟨hQ, fun B hB ↦ ?_⟩⟩,
    fun ⟨⟨hP, hPl⟩, ⟨hQ, hQl⟩⟩ ↦ ⟨⟨hP, hQ⟩, fun B hB ↦ ?_⟩⟩
  · rw [← subpartCount_disjUnionCompl_left hu P₁ Q₁ (P₂.le hB)]
    exact hle B (by rw [parts_disjUnionCompl]; exact mem_union_left _ hB)
  · rw [← subpartCount_disjUnionCompl_right hu P₁ Q₁ (Q₂.le hB)]
    exact hle B (by rw [parts_disjUnionCompl]; exact mem_union_right _ hB)
  · rw [parts_disjUnionCompl, mem_union] at hB
    exact hB.elim (fun h ↦ (subpartCount_disjUnionCompl_left hu P₁ Q₁ (P₂.le h)).symm ▸ hPl B h)
      (fun h ↦ (subpartCount_disjUnionCompl_right hu P₁ Q₁ (Q₂.le h)).symm ▸ hQl B h)

theorem splitParts_disjUnionCompl (hu : u ⊆ s) (P₁ P₂ : Finpartition u)
    (Q₁ Q₂ : Finpartition (s \ u)) :
    (disjUnionCompl hu P₁ Q₁).splitParts (disjUnionCompl hu P₂ Q₂) =
      P₁.splitParts P₂ ∪ Q₁.splitParts Q₂ := filter_subpartCount_disjUnionCompl hu 2 P₁ P₂ Q₁ Q₂

theorem splitParts_disjUnionCompl_same_left (hu : u ⊆ s) (P : Finpartition u)
    (Q₁ Q₂ : Finpartition (s \ u)) :
    (disjUnionCompl hu P Q₁).splitParts (disjUnionCompl hu P Q₂) = Q₁.splitParts Q₂ := by
  rw [splitParts_disjUnionCompl, splitParts_self, empty_union]

theorem unchangedPartsRight_disjUnionCompl (hu : u ⊆ s) (P₁ P₂ : Finpartition u)
    (Q₁ Q₂ : Finpartition (s \ u)) :
    (disjUnionCompl hu P₁ Q₁).unchangedPartsRight (disjUnionCompl hu P₂ Q₂) =
      P₁.unchangedPartsRight P₂ ∪ Q₁.unchangedPartsRight Q₂ :=
  filter_subpartCount_disjUnionCompl hu 1 P₁ P₂ Q₁ Q₂

/-- Removing `P₂.parts` from the unchanged blocks of a `disjUnionCompl` recovers the unchanged
blocks on the complement `s \ u`. -/
theorem sdiff_unchangedPartsRight_disjUnionCompl (hu : u ⊆ s) (P₁ P₂ : Finpartition u)
    (Q₁ Q₂ : Finpartition (s \ u)) :
    (disjUnionCompl hu P₁ Q₁).unchangedPartsRight (disjUnionCompl hu P₂ Q₂) \ P₂.parts =
      Q₁.unchangedPartsRight Q₂ := by
  rw [unchangedPartsRight_disjUnionCompl]; ext B; simp only [mem_sdiff, mem_union]
  exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_left fun hP ↦ hnot (unchangedPartsRight_subset_parts P₁ P₂ hP),
    fun hQ ↦ ⟨Or.inr hQ, fun hP ↦ disjoint_left.mp (disjoint_parts_compl P₂ Q₂) hP
      (unchangedPartsRight_subset_parts Q₁ Q₂ hQ)⟩⟩

theorem mergedParts_disjUnionCompl (hu : u ⊆ s) (P₁ P₂ : Finpartition u)
    (Q₁ Q₂ : Finpartition (s \ u)) :
    (disjUnionCompl hu P₁ Q₁).mergedParts (disjUnionCompl hu P₂ Q₂) =
      P₁.mergedParts P₂ ∪ Q₁.mergedParts Q₂ := by
  ext A; simp only [mem_mergedParts_iff, mem_union, parts_disjUnionCompl, not_or]
  exact ⟨fun ⟨hA, hnotP, hnotQ⟩ ↦ hA.elim (fun h ↦ Or.inl ⟨h, hnotP⟩) (fun h ↦ Or.inr ⟨h, hnotQ⟩),
    fun h ↦ h.elim (fun ⟨hA, hnotP⟩ ↦ ⟨Or.inl hA, hnotP, fun hAQ ↦
      disjoint_left.mp (disjoint_parts_compl P₁ Q₂) hA hAQ⟩)
      (fun ⟨hA, hnotQ⟩ ↦ ⟨Or.inr hA, fun hAP ↦
        disjoint_left.mp (disjoint_parts_compl P₂ Q₁) hAP hA, hnotQ⟩)⟩

theorem unchangedPartsLeft_disjUnionCompl (hu : u ⊆ s) (P₁ P₂ : Finpartition u)
    (Q₁ Q₂ : Finpartition (s \ u)) :
    (disjUnionCompl hu P₁ Q₁).unchangedPartsLeft (disjUnionCompl hu P₂ Q₂) =
      P₁.unchangedPartsLeft P₂ ∪ Q₁.unchangedPartsLeft Q₂ := by
  ext A; simp only [mem_unchangedPartsLeft_iff, mem_union, parts_disjUnionCompl]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim
    (fun hAP₁ ↦ Or.inl ⟨hAP₁, h2.resolve_right fun hAQ₂ ↦
      disjoint_left.mp (disjoint_parts_compl P₁ Q₂) hAP₁ hAQ₂⟩)
    (fun hAQ₁ ↦ Or.inr ⟨hAQ₁, h2.resolve_left fun hAP₂ ↦
      disjoint_left.mp (disjoint_parts_compl P₂ Q₁) hAP₂ hAQ₁⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inl h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩)⟩

/-- General base-`c` multiplicativity of `c ^ (#s - #G.parts) * μ_𝕜(⊥, F)` under
`disjUnionCompl`. -/
theorem pow_sub_card_mul_mu_bot_disjUnionCompl {𝕜 : Type*} [CommRing 𝕜] (c : 𝕜)
    (hu : u ⊆ s) (P₁ P₂ : Finpartition u) (Q₁ Q₂ : Finpartition (s \ u)) :
    c ^ (#s - #(disjUnionCompl hu P₂ Q₂).parts) *
        IncidenceAlgebra.mu 𝕜 ⊥ (disjUnionCompl hu P₁ Q₁) =
      (c ^ (#u - #P₂.parts) * IncidenceAlgebra.mu 𝕜 ⊥ P₁) *
        (c ^ (#(s \ u) - #Q₂.parts) * IncidenceAlgebra.mu 𝕜 ⊥ Q₁) := by
  have : #P₂.parts ≤ #u := (card_mono bot_le).trans_eq (card_bot u)
  have : #Q₂.parts ≤ #(s \ u) := (card_mono bot_le).trans_eq (card_bot (s \ u))
  have := card_sdiff_add_card_eq_card hu
  have hexp : #s - #(disjUnionCompl hu P₂ Q₂).parts =
      (#u - #P₂.parts) + (#(s \ u) - #Q₂.parts) := by
    rw [card_parts_disjUnionCompl hu P₂ Q₂]; omega
  rw [hexp, pow_add, ← disjUnionCompl_bot_bot hu, IncidenceAlgebra.mu_disjUnionCompl]; ring

/-- Multiplicativity of `2 ^ (#s - #G.parts) * μ_𝕜(⊥, F)` under `disjUnionCompl`. -/
theorem two_pow_sub_card_mul_mu_bot_disjUnionCompl {𝕜 : Type*} [CommRing 𝕜]
    (hu : u ⊆ s) (P₁ P₂ : Finpartition u) (Q₁ Q₂ : Finpartition (s \ u)) :
    (2 : 𝕜) ^ (#s - #(disjUnionCompl hu P₂ Q₂).parts) *
        IncidenceAlgebra.mu 𝕜 ⊥ (disjUnionCompl hu P₁ Q₁) =
      ((2 : 𝕜) ^ (#u - #P₂.parts) * IncidenceAlgebra.mu 𝕜 ⊥ P₁) *
        ((2 : 𝕜) ^ (#(s \ u) - #Q₂.parts) * IncidenceAlgebra.mu 𝕜 ⊥ Q₁) :=
  pow_sub_card_mul_mu_bot_disjUnionCompl 2 hu P₁ P₂ Q₁ Q₂

end DisjUnionCompl

/-! ### 6. Nontrivial witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

private def pair01Fin3 : Finpartition (univ : Finset (Fin 3)) :=
  (⊥ : Finpartition (univ : Finset (Fin 3))).mergeParts
    (mem_bot_iff.mpr ⟨0, mem_univ 0, rfl⟩) (mem_bot_iff.mpr ⟨1, mem_univ 1, rfl⟩)

private lemma card_parts_pair01Fin3 : #pair01Fin3.parts = 2 := by
  have h := (⊥ : Finpartition (univ : Finset (Fin 3))).card_parts_mergeParts_add_one
    (mem_bot_iff.mpr ⟨0, mem_univ 0, rfl⟩) (mem_bot_iff.mpr ⟨1, mem_univ 1, rfl⟩) (by decide)
  change #pair01Fin3.parts + 1 = #(⊥ : Finpartition (univ : Finset (Fin 3))).parts at h
  rw [card_bot, card_univ, Fintype.card_fin] at h; omega

/-- Positive `CovBy` and `IsTwoRefinement` witness on `Fin 3`. -/
theorem exists_covBy_fin_three :
    ∃ G : Finpartition (univ : Finset (Fin 3)),
      (⊥ : Finpartition (univ : Finset (Fin 3))) ⋖ G ∧
        (⊥ : Finpartition (univ : Finset (Fin 3))).IsTwoRefinement G ∧
        #((⊥ : Finpartition (univ : Finset (Fin 3))).splitParts G) = 1 := by
  have h0 : ({0} : Finset (Fin 3)) ∈ (⊥ : Finpartition (univ : Finset (Fin 3))).parts :=
    mem_bot_iff.mpr ⟨0, mem_univ 0, rfl⟩
  have h1 : ({1} : Finset (Fin 3)) ∈ (⊥ : Finpartition (univ : Finset (Fin 3))).parts :=
    mem_bot_iff.mpr ⟨1, mem_univ 1, rfl⟩
  exact ⟨pair01Fin3, covBy_of_mergeParts _ h0 h1 (by decide), isTwoRefinement_mergeParts _ h0 h1,
    by rw [pair01Fin3, splitParts_mergeParts _ h0 h1 (by decide), card_singleton]⟩

/-- Negative `IsTwoRefinement` witness on `Fin 3`: `⊥` is not a 2-refinement of `⊤`. -/
theorem not_isTwoRefinement_bot_top_fin_three :
    ¬ (⊥ : Finpartition (univ : Finset (Fin 3))).IsTwoRefinement ⊤ := fun h ↦ by
  have huniv : (univ : Finset (Fin 3)) ∈ (⊤ : Finpartition (univ : Finset (Fin 3))).parts := by
    rw [parts_top (univ_nonempty (α := Fin 3)).ne_empty]; exact mem_singleton_self _
  have hle := h.subpartCount_le huniv; rw [subpartCount_bot Subset.rfl] at hle; norm_num at hle

/-- Nontrivial witness on `Fin 4`: `⊥` is a 2-refinement of `{{0, 1}, {2, 3}}` with `2` split
blocks and `4` merged blocks, showing `IsTwoRefinement` is strictly weaker than `CovBy`. -/
theorem exists_isTwoRefinement_not_covBy_fin_four :
    ∃ G : Finpartition (univ : Finset (Fin 4)),
      (⊥ : Finpartition (univ : Finset (Fin 4))).IsTwoRefinement G ∧
        ¬ (⊥ : Finpartition (univ : Finset (Fin 4))) ⋖ G ∧
        #((⊥ : Finpartition (univ : Finset (Fin 4))).splitParts G) = 2 ∧
        #((⊥ : Finpartition (univ : Finset (Fin 4))).mergedParts G) = 4 := by
  let u : Finset (Fin 4) := {0, 1}; have hu : u ⊆ univ := subset_univ u
  have hu_ne : u ≠ ∅ := by decide
  have hc_ne : (univ \ u : Finset (Fin 4)) ≠ ∅ := by decide
  let G : Finpartition (univ : Finset (Fin 4)) := disjUnionCompl hu ⊤ ⊤
  have hbot : (⊥ : Finpartition (univ : Finset (Fin 4))) = disjUnionCompl hu ⊥ ⊥ :=
    (disjUnionCompl_bot_bot hu).symm
  have hP : (⊥ : Finpartition u).IsTwoRefinement ⊤ := ⟨bot_le, fun B hB ↦ by
    rw [parts_top hu_ne, mem_singleton] at hB; subst hB
    rw [subpartCount_bot Subset.rfl]; exact (by decide : #u ≤ 2)⟩
  have hQ : (⊥ : Finpartition (univ \ u)).IsTwoRefinement ⊤ := ⟨bot_le, fun B hB ↦ by
    rw [parts_top hc_ne, mem_singleton] at hB; subst hB
    rw [subpartCount_bot Subset.rfl]; exact (by decide : #(univ \ u : Finset (Fin 4)) ≤ 2)⟩
  have h2 : (⊥ : Finpartition (univ : Finset (Fin 4))).IsTwoRefinement G := by
    rw [hbot]; exact (isTwoRefinement_disjUnionCompl hu).mpr ⟨hP, hQ⟩
  have hspP : (⊥ : Finpartition u).splitParts ⊤ = {u} := by
    ext B; simp only [mem_splitParts_iff, parts_top hu_ne, mem_singleton]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, by rw [subpartCount_bot Subset.rfl]; decide⟩⟩
  have hspQ : (⊥ : Finpartition (univ \ u)).splitParts ⊤ = {univ \ u} := by
    ext B; simp only [mem_splitParts_iff, parts_top hc_ne, mem_singleton]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, by rw [subpartCount_bot Subset.rfl]; decide⟩⟩
  have hsp : #((⊥ : Finpartition (univ : Finset (Fin 4))).splitParts G) = 2 := by
    rw [hbot, splitParts_disjUnionCompl, hspP, hspQ, union_singleton,
      card_insert_of_notMem (by decide), card_singleton]
  exact ⟨G, h2, fun hc ↦ by have := (covBy_iff_isTwoRefinement_card_splitParts.mp hc).2; omega,
    hsp, by rw [card_mergedParts h2, hsp]⟩

/-- Concrete witness of `twoRefinementsWithSplitEquiv` on `Fin 3`. -/
theorem exists_twoRefinementsWithSplitEquiv_fin_three :
    ∃ F : {F // F ∈ (⊤ : Finpartition (univ : Finset (Fin 3))).twoRefinementsWithSplit {univ}},
      let hS : ({univ} : Finset (Finset (Fin 3))) ⊆
          (⊤ : Finpartition (univ : Finset (Fin 3))).parts := by
        rw [parts_top (univ_nonempty (α := Fin 3)).ne_empty]
      #(((⊤ : Finpartition (univ : Finset (Fin 3))).twoRefinementsWithSplitEquiv hS F
        ⟨univ, mem_singleton_self _⟩).val.parts) = 2 := by
  have huniv : (univ : Finset (Fin 3)) ≠ ∅ := (univ_nonempty (α := Fin 3)).ne_empty
  have hmem : pair01Fin3 ∈
      (⊤ : Finpartition (univ : Finset (Fin 3))).twoRefinementsWithSplit {univ} := by
    rw [mem_twoRefinementsWithSplit_iff]
    refine ⟨⟨le_top, fun B hB ↦ ?_⟩, ?_⟩
    · rw [parts_top huniv, mem_singleton] at hB; subst hB
      rw [subpartCount_self, card_parts_pair01Fin3]
    · ext B; simp only [mem_splitParts_iff, parts_top huniv, mem_singleton]
      exact ⟨And.left, by rintro rfl; exact ⟨rfl, by rw [subpartCount_self, card_parts_pair01Fin3]⟩⟩
  exact ⟨⟨pair01Fin3, hmem⟩, by
    simpa [twoRefinementsWithSplitEquiv_apply, parts_restrictPart] using card_parts_pair01Fin3⟩

/-- Concrete witness of `twoCoarseningsWithMergedEquiv` on `Fin 4`. -/
theorem exists_twoCoarseningsWithMergedEquiv_fin_four :
    ∃ G : {G // G ∈ (⊥ : Finpartition (univ : Finset (Fin 4))).twoCoarseningsWithMerged
        (⊥ : Finpartition (univ : Finset (Fin 4))).parts},
      let M := (⊥ : Finpartition (univ : Finset (Fin 4))).twoCoarseningsWithMergedEquiv
        Subset.rfl G
      M.val.IsPairing ∧ #M.val.parts = 2 := by
  obtain ⟨G, h2, -, _, hm⟩ := exists_isTwoRefinement_not_covBy_fin_four
  have hW : (⊥ : Finpartition (univ : Finset (Fin 4))).mergedParts G =
      (⊥ : Finpartition (univ : Finset (Fin 4))).parts :=
    eq_of_subset_of_card_le (mergedParts_subset_parts _ _)
      (by rw [card_bot, card_univ, Fintype.card_fin, hm])
  have hGmem : G ∈ (⊥ : Finpartition (univ : Finset (Fin 4))).twoCoarseningsWithMerged
      (⊥ : Finpartition (univ : Finset (Fin 4))).parts :=
    mem_twoCoarseningsWithMerged_iff.mpr ⟨h2, hW⟩
  refine ⟨⟨G, hGmem⟩, ((⊥ : Finpartition (univ : Finset (Fin 4))).twoCoarseningsWithMergedEquiv
    Subset.rfl ⟨G, hGmem⟩).property, ?_⟩
  have hcard := ((⊥ : Finpartition (univ : Finset (Fin 4))).twoCoarseningsWithMergedEquiv
    Subset.rfl ⟨G, hGmem⟩).property.card_eq_two_mul
  rw [card_bot, card_univ, Fintype.card_fin] at hcard; omega

/-- Concrete Möbius ratio witness on `Fin 3`: for `F = {{0, 1}, {2}} ⋖ ⊤`,
`μ(⊥, F) = -1`, `μ(⊥, ⊤) = 2`, and `μ_ℚ(⊥, F) / μ_ℚ(⊥, ⊤) = -1 / 2`. -/
theorem mu_bot_ratio_witness_fin_three :
    ∃ F : Finpartition (univ : Finset (Fin 3)),
      F ⋖ ⊤ ∧ IncidenceAlgebra.mu ℤ ⊥ F = -1 ∧
        IncidenceAlgebra.mu ℤ ⊥ (⊤ : Finpartition (univ : Finset (Fin 3))) = 2 ∧
        IncidenceAlgebra.mu ℚ (⊥ : Finpartition (univ : Finset (Fin 3))) F /
          IncidenceAlgebra.mu ℚ (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤ = -1 / 2 := by
  have hcov : pair01Fin3 ⋖ ⊤ := covBy_iff_card_parts.mpr ⟨le_top, by
    rw [card_parts_pair01Fin3, parts_top (univ_nonempty (α := Fin 3)).ne_empty, card_singleton]⟩
  have hF01 : ({0, 1} : Finset (Fin 3)) ∈ pair01Fin3.parts := by
    rw [pair01Fin3, parts_mergeParts]
    have hpair : ({0} : Finset (Fin 3)) ⊔ {1} = {0, 1} := by decide
    rw [hpair]; exact mem_insert_self _ _
  have hF2 : ({2} : Finset (Fin 3)) ∈ pair01Fin3.parts := by
    rw [pair01Fin3, parts_mergeParts, mem_insert]
    exact Or.inr (mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide,
      mem_bot_iff.mpr ⟨2, mem_univ 2, rfl⟩⟩⟩)
  have hFparts : pair01Fin3.parts = {{0, 1}, {2}} :=
    (eq_of_subset_of_card_le (insert_subset hF01 (singleton_subset_iff.mpr hF2))
      (by rw [card_parts_pair01Fin3, card_pair (by decide)])).symm
  have hmuF : IncidenceAlgebra.mu ℤ ⊥ pair01Fin3 = -1 := by
    rw [IncidenceAlgebra.mu_bot_finpartition pair01Fin3, card_parts_pair01Fin3, hFparts,
      prod_pair (by decide)]; norm_num [Nat.factorial]
  have hmuT := IncidenceAlgebra.mu_bot_top_fin_three
  have hmuFQ :
      IncidenceAlgebra.mu ℚ (⊥ : Finpartition (univ : Finset (Fin 3))) pair01Fin3 = -1 := by
    rw [← IncidenceAlgebra.intCast_mu, hmuF]; norm_num
  have hmuTQ : IncidenceAlgebra.mu ℚ (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤ = 2 := by
    rw [← IncidenceAlgebra.intCast_mu, hmuT]; norm_num
  exact ⟨pair01Fin3, hcov, hmuF, hmuT, by rw [hmuFQ, hmuTQ]⟩

end Witnesses

end Finpartition
