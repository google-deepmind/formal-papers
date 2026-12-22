module

public import PaperLib.Combinatorics.TypeBStirling.SignedPartition

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Inductive Extension and Restriction of Signed Partitions

This module defines the two canonical inductive operations extending a signed partition of
`Finset.signedIcc n` to `Finset.signedIcc (n + 1)` — adjoining the singleton pair
$\{\{n + 1\}, \{-(n + 1)\}\}$ (`Finpartition.extendSignedPair`) or inserting $n + 1$ into a
chosen block $C$ and $-(n + 1)$ into $-C$ (`Finpartition.extendSignedBlock`) — and proves the
filtered inductive cardinality decomposition `Finpartition.card_isSigned_succ_filter`.

## Main declarations

- `Finpartition.extendSignedPair`, `Finpartition.parts_extendSignedPair`,
  `Finpartition.isSigned_extendSignedPair`, `Finpartition.restrict_extendSignedPair`,
  `Finpartition.pairedBlockCount_extendSignedPair`, `Finpartition.posZeroBlock_extendSignedPair`:
  adjoining the opposite singleton pair $\{\{n + 1\}, \{-(n + 1)\}\}$ to a signed partition.
- `Finpartition.extendSignedBlock`,
  `Finpartition.isSigned_extendSignedBlock`, `Finpartition.restrict_extendSignedBlock`,
  `Finpartition.pairedBlockCount_extendSignedBlock`,
  `Finpartition.posZeroBlock_extendSignedBlock_part_zero`,
  `Finpartition.posZeroBlock_extendSignedBlock_of_ne`: inserting $n + 1$ and $-(n + 1)$ into a
  pair of blocks $\{C, -C\}$ of a signed partition.
- `Finpartition.isSigned_restrict_signedIcc`: closure of signed partitions under restriction from
  `Finset.signedIcc (n + 1)` to `Finset.signedIcc n`.
- `Finpartition.card_isSigned_succ_filter`: filtered cardinality splitting of signed partitions
  of `Finset.signedIcc (n + 1)` into singleton-pair extensions and block insertions.

## References

* Hasan Arslan, Nazmiye Alemdar, Mariam Zaarour, Hüseyin Altındiş, *On Bell numbers of type
  $D$*, arXiv:2504.16522 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finpartition

private lemma succ_notMem_signedIcc (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) ∉ Finset.signedIcc n := by
  simp only [Finset.mem_signedIcc, Nat.cast_add, Nat.cast_one]
  omega

private lemma neg_succ_notMem_signedIcc (n : ℕ) :
    -((n + 1 : ℕ) : ℤ) ∉ Finset.signedIcc n := by
  simp only [Finset.mem_signedIcc, Nat.cast_add, Nat.cast_one]
  omega

/-- Extend a partition $Q$ of `Finset.signedIcc n` to `Finset.signedIcc (n + 1)` by adjoining the
singleton pair $\{\{n + 1\}, \{-(n + 1)\}\}$. -/
def extendSignedPair {n : ℕ} (Q : Finpartition (Finset.signedIcc n)) :
    Finpartition (Finset.signedIcc (n + 1)) :=
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  Finpartition.ofExistsUnique (insert {m} (insert {-m} Q.parts))
    (fun p hp ↦ by
      simp only [Finset.mem_insert] at hp
      rcases hp with rfl | rfl | hpQ
      · intro x hx
        rw [Finset.mem_singleton.mp hx, Finset.signedIcc_succ]
        exact Finset.mem_insert_self _ _
      · intro x hx
        rw [Finset.mem_singleton.mp hx, Finset.signedIcc_succ]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact (Q.subset hpQ).trans (Finset.signedIcc_subset_succ n))
    (fun a ha ↦ by
      rw [Finset.signedIcc_succ] at ha
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | rfl | ha_sub
      · refine ⟨{m}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self m⟩, ?_⟩
        rintro t ⟨ht, hmt⟩
        simp only [Finset.mem_insert] at ht
        rcases ht with rfl | rfl | htQ
        · rfl
        · exfalso
          have hm_eq : m = -m := Finset.mem_singleton.mp hmt
          omega
        · exact absurd (Q.subset htQ hmt) (succ_notMem_signedIcc n)
      · refine ⟨{-m}, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.mem_singleton_self (-m)⟩, ?_⟩
        rintro t ⟨ht, hmt⟩
        simp only [Finset.mem_insert] at ht
        rcases ht with rfl | rfl | htQ
        · exfalso
          have hm_eq : -m = m := Finset.mem_singleton.mp hmt
          omega
        · rfl
        · exact absurd (Q.subset htQ hmt) (neg_succ_notMem_signedIcc n)
      · obtain ⟨t, ⟨htQ, hat⟩, huniq⟩ := Q.existsUnique_mem ha_sub
        refine ⟨t, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htQ), hat⟩, ?_⟩
        rintro u ⟨hu, hau⟩
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | rfl | huQ
        · rw [Finset.mem_singleton.mp hau] at ha_sub
          exact absurd ha_sub (succ_notMem_signedIcc n)
        · rw [Finset.mem_singleton.mp hau] at ha_sub
          exact absurd ha_sub (neg_succ_notMem_signedIcc n)
        · exact huniq u ⟨huQ, hau⟩)
    (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨(Finset.singleton_nonempty _).ne_empty.symm,
        (Finset.singleton_nonempty _).ne_empty.symm, Q.empty_notMem_parts⟩)

/-- Parts characterization of `Finpartition.extendSignedPair`. -/
theorem parts_extendSignedPair {n : ℕ} (Q : Finpartition (Finset.signedIcc n)) :
    (extendSignedPair Q).parts =
      insert {((n + 1 : ℕ) : ℤ)} (insert {-((n + 1 : ℕ) : ℤ)} Q.parts) := by
  rfl

/-- `Finpartition.extendSignedPair` preserves the signed-partition property. -/
theorem isSigned_extendSignedPair {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) : (extendSignedPair Q).IsSigned := by
  rw [isSigned_iff]
  refine ⟨Finset.zero_mem_signedIcc (n + 1), ?_, ?_⟩
  · intro B hB
    rw [parts_extendSignedPair] at hB ⊢
    simp only [Finset.mem_insert] at hB ⊢
    rcases hB with rfl | rfl | hBQ
    · exact Or.inr (Or.inl (Finset.negMap_singleton _))
    · left
      simp
    · exact Or.inr (Or.inr (hQ.negMap_mem_parts hBQ))
  · intro B hB hneg
    rw [parts_extendSignedPair] at hB
    simp only [Finset.mem_insert] at hB
    rcases hB with rfl | rfl | hBQ
    · exfalso
      rw [Finset.negMap_singleton, Finset.singleton_inj] at hneg
      omega
    · exfalso
      rw [Finset.negMap_singleton, neg_neg, Finset.singleton_inj] at hneg
      omega
    · exact hQ.zero_mem_of_negMap_eq hBQ hneg

/-- In `extendSignedPair Q`, the block containing $n + 1$ is disjoint from
`Finset.signedIcc n`. -/
theorem part_succ_inter_extendSignedPair {n : ℕ} (Q : Finpartition (Finset.signedIcc n)) :
    (extendSignedPair Q).part ((n + 1 : ℕ) : ℤ) ∩ Finset.signedIcc n = ∅ := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  have hm_mem : {m} ∈ (extendSignedPair Q).parts := by
    rw [parts_extendSignedPair]
    exact Finset.mem_insert_self _ _
  have hpart : (extendSignedPair Q).part m = {m} :=
    ((extendSignedPair Q).eq_of_mem_parts
      ((extendSignedPair Q).part_mem.mpr (by simp [m]; omega)) hm_mem
      ((extendSignedPair Q).mem_part_self.mpr (by simp [m]; omega))
      (Finset.mem_singleton_self m))
  rw [hpart]
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact succ_notMem_signedIcc n

/-- Restricting `extendSignedPair Q` back to `Finset.signedIcc n` recovers $Q$. -/
theorem restrict_extendSignedPair {n : ℕ} (Q : Finpartition (Finset.signedIcc n)) :
    (extendSignedPair Q).restrict (Finset.signedIcc_subset_succ n) = Q := by
  ext B
  rw [Finpartition.parts_restrict, parts_extendSignedPair]
  simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨hne, ⟨A, hA, rfl⟩⟩
    rcases hA with rfl | rfl | hAQ
    · exfalso
      apply hne
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact succ_notMem_signedIcc n
    · exfalso
      apply hne
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact neg_succ_notMem_signedIcc n
    · rwa [Finset.inter_eq_left.mpr (Q.subset hAQ)]
  · intro hBQ
    exact ⟨Q.ne_empty hBQ, B, Or.inr (Or.inr hBQ), Finset.inter_eq_left.mpr (Q.subset hBQ)⟩

/-- Adjoining the singleton pair $\{\{n + 1\}, \{-(n + 1)\}\}$ increases `pairedBlockCount` by
$1$. -/
theorem pairedBlockCount_extendSignedPair {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) : (extendSignedPair Q).pairedBlockCount = Q.pairedBlockCount + 1 := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  have hm_not : {m} ∉ insert {-m} Q.parts := by
    simp only [Finset.mem_insert, Finset.singleton_inj, not_or]
    refine ⟨by omega, fun h ↦ succ_notMem_signedIcc n (Q.subset h (Finset.mem_singleton_self m))⟩
  have hnm_not : {-m} ∉ Q.parts :=
    fun h ↦ neg_succ_notMem_signedIcc n (Q.subset h (Finset.mem_singleton_self (-m)))
  have hcard : #(extendSignedPair Q).parts = #Q.parts + 2 := by
    rw [parts_extendSignedPair, Finset.card_insert_of_notMem hm_not,
      Finset.card_insert_of_notMem hnm_not]
  rw [(isSigned_extendSignedPair hQ).pairedBlockCount_eq_iff, hcard,
    hQ.card_parts_eq_two_mul_pairedBlockCount_add_one]
  omega

/-- `Finpartition.extendSignedPair` preserves `posZeroBlock`. -/
theorem posZeroBlock_extendSignedPair {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) : (extendSignedPair Q).posZeroBlock = Q.posZeroBlock := by
  have hpart0 : (extendSignedPair Q).part 0 = Q.part 0 := by
    refine (extendSignedPair Q).eq_of_mem_parts (isSigned_extendSignedPair hQ).part_zero_mem ?_
      ((extendSignedPair Q).mem_part_self.mpr (Finset.zero_mem_signedIcc (n + 1)))
      (Q.mem_part_self.mpr hQ.zero_mem)
    rw [parts_extendSignedPair]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hQ.part_zero_mem)
  rw [posZeroBlock_def, hpart0, posZeroBlock_def]

private def insertSigned (n : ℕ) (C B : Finset ℤ) : Finset ℤ :=
  (if B = C then ({((n + 1 : ℕ) : ℤ)} : Finset ℤ) else ∅) ∪
    (if B = C.negMap then ({-((n + 1 : ℕ) : ℤ)} : Finset ℤ) else ∅) ∪ B

private lemma insertSigned_inter_signedIcc {n : ℕ} (C : Finset ℤ) {B : Finset ℤ}
    (hB : B ⊆ Finset.signedIcc n) :
    insertSigned n C B ∩ Finset.signedIcc n = B := by
  ext x
  simp only [insertSigned, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨(h1 | h2) | hxB, hxs⟩
    · split_ifs at h1 with hBC
      · exact absurd (Finset.mem_singleton.mp h1 ▸ hxs) (succ_notMem_signedIcc n)
      · exact absurd h1 (Finset.notMem_empty x)
    · split_ifs at h2 with hBC
      · exact absurd (Finset.mem_singleton.mp h2 ▸ hxs) (neg_succ_notMem_signedIcc n)
      · exact absurd h2 (Finset.notMem_empty x)
    · exact hxB
  · intro hxB
    exact ⟨Or.inr hxB, hB hxB⟩

private lemma injOn_insertSigned {n : ℕ} (Q : Finpartition (Finset.signedIcc n)) (C : Finset ℤ) :
    Set.InjOn (insertSigned n C) Q.parts := by
  intro B₁ hB₁ B₂ hB₂ heq
  have h := congrArg (· ∩ Finset.signedIcc n) heq
  rwa [insertSigned_inter_signedIcc C (Q.subset hB₁),
    insertSigned_inter_signedIcc C (Q.subset hB₂)] at h

private lemma negMap_insertSigned (n : ℕ) (C B : Finset ℤ) :
    (insertSigned n C B).negMap = insertSigned n C B.negMap := by
  have h1 : (B.negMap = C) ↔ (B = C.negMap) := by
    rw [← Finset.negMap_inj (A := B.negMap), Finset.negMap_negMap]
  ext x
  simp only [insertSigned, Finset.mem_negMap, Finset.mem_union, Finset.negMap_inj, h1]
  have hm1 : (-x ∈ (if B = C then ({((n + 1 : ℕ) : ℤ)} : Finset ℤ) else ∅)) ↔
      (x ∈ (if B = C then ({-((n + 1 : ℕ) : ℤ)} : Finset ℤ) else ∅)) := by
    split_ifs <;> simp [neg_eq_iff_eq_neg]
  have hm2 : (-x ∈ (if B = C.negMap then ({-((n + 1 : ℕ) : ℤ)} : Finset ℤ) else ∅)) ↔
      (x ∈ (if B = C.negMap then ({((n + 1 : ℕ) : ℤ)} : Finset ℤ) else ∅)) := by
    split_ifs <;> simp [neg_eq_iff_eq_neg]
  rw [hm1, hm2]
  tauto

/-- Extend a signed partition $Q$ of `Finset.signedIcc n` to `Finset.signedIcc (n + 1)` by
inserting $n + 1$ into a chosen block $C \in Q.\mathrm{parts}$ and $-(n + 1)$ into $-C$. -/
def extendSignedBlock {n : ℕ} (Q : Finpartition (Finset.signedIcc n)) (hQ : Q.IsSigned)
    (C : Finset ℤ) (hC : C ∈ Q.parts) : Finpartition (Finset.signedIcc (n + 1)) :=
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  Finpartition.ofExistsUnique (Q.parts.image (insertSigned n C))
    (fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨B, hBQ, rfl⟩
      intro x hx
      rw [Finset.signedIcc_succ]
      simp only [insertSigned, Finset.mem_union] at hx
      rcases hx with (h1 | h2) | hxB
      · split_ifs at h1
        · rw [Finset.mem_singleton.mp h1]
          exact Finset.mem_insert_self _ _
        · exact absurd h1 (Finset.notMem_empty x)
      · split_ifs at h2
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact absurd h2 (Finset.notMem_empty x)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Q.subset hBQ hxB)))
    (fun a ha ↦ by
      rw [Finset.signedIcc_succ] at ha
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | rfl | ha_sub
      · refine ⟨insertSigned n C C, ⟨Finset.mem_image_of_mem _ hC, ?_⟩, ?_⟩
        · simp [insertSigned]
        · rintro t ⟨ht, hmt⟩
          rcases Finset.mem_image.mp ht with ⟨B, hBQ, rfl⟩
          simp only [insertSigned, Finset.mem_union] at hmt
          rcases hmt with (h1 | h2) | hmB
          · split_ifs at h1 with hBC
            · rw [hBC]
            · exact absurd h1 (Finset.notMem_empty m)
          · split_ifs at h2
            · exfalso
              have hm_eq : m = -m := Finset.mem_singleton.mp h2
              omega
            · exact absurd h2 (Finset.notMem_empty m)
          · exact absurd (Q.subset hBQ hmB) (succ_notMem_signedIcc n)
      · refine ⟨insertSigned n C C.negMap,
          ⟨Finset.mem_image_of_mem _ (hQ.negMap_mem_parts hC), ?_⟩, ?_⟩
        · simp [insertSigned]
        · rintro t ⟨ht, hmt⟩
          rcases Finset.mem_image.mp ht with ⟨B, hBQ, rfl⟩
          simp only [insertSigned, Finset.mem_union] at hmt
          rcases hmt with (h1 | h2) | hmB
          · split_ifs at h1
            · exfalso
              have hm_eq : -m = m := Finset.mem_singleton.mp h1
              omega
            · exact absurd h1 (Finset.notMem_empty (-m))
          · split_ifs at h2 with hBC
            · rw [hBC]
            · exact absurd h2 (Finset.notMem_empty (-m))
          · exact absurd (Q.subset hBQ hmB) (neg_succ_notMem_signedIcc n)
      · obtain ⟨B, ⟨hBQ, haB⟩, huniq⟩ := Q.existsUnique_mem ha_sub
        refine ⟨insertSigned n C B,
          ⟨Finset.mem_image_of_mem _ hBQ, Finset.mem_union_right _ haB⟩, ?_⟩
        rintro t ⟨ht, hat⟩
        rcases Finset.mem_image.mp ht with ⟨B', hB'Q, rfl⟩
        have haB' : a ∈ B' := by
          have h := insertSigned_inter_signedIcc C (Q.subset hB'Q)
          rw [← h]
          exact Finset.mem_inter.mpr ⟨hat, ha_sub⟩
        rw [huniq B' ⟨hB'Q, haB'⟩])
    (by
      intro hempty
      rcases Finset.mem_image.mp hempty with ⟨B, hBQ, hB_eq⟩
      obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hBQ
      have hx_in : x ∈ insertSigned n C B := Finset.mem_union_right _ hx
      rw [hB_eq] at hx_in
      exact Finset.notMem_empty x hx_in)

private lemma parts_extendSignedBlock {n : ℕ}
    (Q : Finpartition (Finset.signedIcc n)) (hQ : Q.IsSigned) (C : Finset ℤ) (hC : C ∈ Q.parts) :
    (extendSignedBlock Q hQ C hC).parts = Q.parts.image (insertSigned n C) := by
  rfl

/-- `Finpartition.extendSignedBlock` preserves the signed-partition property. -/
theorem isSigned_extendSignedBlock {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) {C : Finset ℤ} (hC : C ∈ Q.parts) :
    (extendSignedBlock Q hQ C hC).IsSigned := by
  rw [isSigned_iff]
  refine ⟨Finset.zero_mem_signedIcc (n + 1), ?_, ?_⟩
  · intro t ht
    rw [parts_extendSignedBlock] at ht
    rcases Finset.mem_image.mp ht with ⟨B, hBQ, rfl⟩
    rw [negMap_insertSigned, parts_extendSignedBlock]
    exact Finset.mem_image_of_mem _ (hQ.negMap_mem_parts hBQ)
  · intro t ht hneg
    rw [parts_extendSignedBlock] at ht
    rcases Finset.mem_image.mp ht with ⟨B, hBQ, rfl⟩
    rw [negMap_insertSigned] at hneg
    have hBneg : B.negMap = B := injOn_insertSigned Q C (hQ.negMap_mem_parts hBQ) hBQ hneg
    exact Finset.mem_union_right _ (hQ.zero_mem_of_negMap_eq hBQ hBneg)

/-- In `extendSignedBlock Q hQ C hC`, intersecting the block of $n + 1$ with
`Finset.signedIcc n` recovers $C$. -/
theorem part_succ_inter_extendSignedBlock {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) {C : Finset ℤ} (hC : C ∈ Q.parts) :
    (extendSignedBlock Q hQ C hC).part ((n + 1 : ℕ) : ℤ) ∩ Finset.signedIcc n = C := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  have hm_mem : m ∈ insertSigned n C C := by simp [insertSigned, m]
  have hpart : (extendSignedBlock Q hQ C hC).part m = insertSigned n C C :=
    (extendSignedBlock Q hQ C hC).eq_of_mem_parts
      ((extendSignedBlock Q hQ C hC).part_mem.mpr (by simp [m]; omega))
      (Finset.mem_image_of_mem _ hC)
      ((extendSignedBlock Q hQ C hC).mem_part_self.mpr (by simp [m]; omega)) hm_mem
  rw [hpart, insertSigned_inter_signedIcc C (Q.subset hC)]

/-- Restricting `extendSignedBlock Q hQ C hC` back to `Finset.signedIcc n` recovers $Q$. -/
theorem restrict_extendSignedBlock {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) {C : Finset ℤ} (hC : C ∈ Q.parts) :
    (extendSignedBlock Q hQ C hC).restrict (Finset.signedIcc_subset_succ n) = Q := by
  ext B
  rw [Finpartition.parts_restrict, parts_extendSignedBlock]
  simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ⟨A, hAQ, rfl⟩, rfl⟩⟩
    rwa [insertSigned_inter_signedIcc C (Q.subset hAQ)]
  · intro hBQ
    exact ⟨Q.ne_empty hBQ, insertSigned n C B, ⟨B, hBQ, rfl⟩,
      insertSigned_inter_signedIcc C (Q.subset hBQ)⟩

/-- `Finpartition.extendSignedBlock` preserves `pairedBlockCount`. -/
theorem pairedBlockCount_extendSignedBlock {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) {C : Finset ℤ} (hC : C ∈ Q.parts) :
    (extendSignedBlock Q hQ C hC).pairedBlockCount = Q.pairedBlockCount := by
  have hcard : #(extendSignedBlock Q hQ C hC).parts = #Q.parts := by
    rw [parts_extendSignedBlock]
    exact Finset.card_image_of_injOn (injOn_insertSigned Q C)
  rw [(isSigned_extendSignedBlock hQ hC).pairedBlockCount_eq_iff, hcard,
    hQ.card_parts_eq_two_mul_pairedBlockCount_add_one]

/-- Inserting $n + 1$ into the zero-block `Q.part 0` adjoins $n + 1$ to `Q.posZeroBlock`. -/
theorem posZeroBlock_extendSignedBlock_part_zero {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) :
    (extendSignedBlock Q hQ (Q.part 0) hQ.part_zero_mem).posZeroBlock =
      insert ((n + 1 : ℕ) : ℤ) Q.posZeroBlock := by
  let P := extendSignedBlock Q hQ (Q.part 0) hQ.part_zero_mem
  have h0_in : (0 : ℤ) ∈ insertSigned n (Q.part 0) (Q.part 0) :=
    Finset.mem_union_right _ (Q.mem_part_self.mpr hQ.zero_mem)
  have hpart0 : P.part 0 = insertSigned n (Q.part 0) (Q.part 0) :=
    P.eq_of_mem_parts (isSigned_extendSignedBlock hQ hQ.part_zero_mem).part_zero_mem
      (Finset.mem_image_of_mem _ hQ.part_zero_mem)
      (P.mem_part_self.mpr (Finset.zero_mem_signedIcc (n + 1))) h0_in
  change P.posZeroBlock = insert ((n + 1 : ℕ) : ℤ) Q.posZeroBlock
  ext x
  simp only [mem_posZeroBlock, hpart0, insertSigned, hQ.negMap_part_zero, ↓reduceIte,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨(rfl | rfl) | hxQ, hpos⟩
    · exact Or.inl rfl
    · omega
    · exact Or.inr ⟨hxQ, hpos⟩
  · rintro (rfl | ⟨hxQ, hpos⟩)
    · exact ⟨Or.inl (Or.inl rfl), by omega⟩
    · exact ⟨Or.inr hxQ, hpos⟩

/-- Inserting $n + 1$ into a non-zero block $C \ne Q.\mathrm{part}\ 0$ leaves `posZeroBlock`
unchanged. -/
theorem posZeroBlock_extendSignedBlock_of_ne {n : ℕ} {Q : Finpartition (Finset.signedIcc n)}
    (hQ : Q.IsSigned) {C : Finset ℤ} (hC : C ∈ Q.parts) (hne : C ≠ Q.part 0) :
    (extendSignedBlock Q hQ C hC).posZeroBlock = Q.posZeroBlock := by
  let P := extendSignedBlock Q hQ C hC
  have hne_neg : Q.part 0 ≠ C.negMap := by
    intro h
    apply hne
    simpa [hQ.negMap_part_zero] using congrArg Finset.negMap h.symm
  have h0_eq : insertSigned n C (Q.part 0) = Q.part 0 := by
    simp [insertSigned, hne.symm, hne_neg]
  have h0_in : (0 : ℤ) ∈ insertSigned n C (Q.part 0) := by
    rw [h0_eq]
    exact Q.mem_part_self.mpr hQ.zero_mem
  have hpart0 : P.part 0 = Q.part 0 := by
    rw [← h0_eq]
    exact P.eq_of_mem_parts (isSigned_extendSignedBlock hQ hC).part_zero_mem
      (Finset.mem_image_of_mem _ hQ.part_zero_mem)
      (P.mem_part_self.mpr (Finset.zero_mem_signedIcc (n + 1))) h0_in
  change P.posZeroBlock = Q.posZeroBlock
  rw [posZeroBlock_def, hpart0, posZeroBlock_def]

/-- Restricting a signed partition of `Finset.signedIcc (n + 1)` to `Finset.signedIcc n` yields
a signed partition. -/
theorem isSigned_restrict_signedIcc {n : ℕ}
    {P : Finpartition (Finset.signedIcc (n + 1))} (hP : P.IsSigned) :
    (P.restrict (Finset.signedIcc_subset_succ n)).IsSigned := by
  let Q := P.restrict (Finset.signedIcc_subset_succ n)
  rw [isSigned_iff]
  refine ⟨Finset.zero_mem_signedIcc n, ?_, ?_⟩
  · intro D hD
    rw [Finpartition.parts_restrict] at hD ⊢
    simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image] at hD ⊢
    rcases hD with ⟨hDne, A, hAP, rfl⟩
    have hneg_inter : (A ∩ Finset.signedIcc n).negMap = A.negMap ∩ Finset.signedIcc n := by
      ext x
      simp only [Finset.mem_negMap, Finset.mem_inter]
      rw [← Finset.mem_negMap (B := Finset.signedIcc n), Finset.negMap_signedIcc]
    refine ⟨?_, A.negMap, hP.negMap_mem_parts hAP, hneg_inter.symm⟩
    intro hempty
    exact hDne (Finset.negMap_inj.mp (by rw [hempty, Finset.negMap_empty]))
  · intro D hD hDneg
    obtain ⟨x, hxD⟩ := Q.nonempty_of_mem_parts hD
    rw [Finpartition.parts_restrict] at hD
    simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image] at hD
    rcases hD with ⟨_, A, hAP, rfl⟩
    have hnxD : -x ∈ A ∩ Finset.signedIcc n := by
      rw [← hDneg]
      exact Finset.neg_mem_negMap.mpr hxD
    have hAeq : A.negMap = A :=
      P.eq_of_mem_parts (hP.negMap_mem_parts hAP) hAP
        (Finset.neg_mem_negMap.mpr (Finset.mem_inter.mp hxD).1) (Finset.mem_inter.mp hnxD).1
    exact Finset.mem_inter.mpr ⟨hP.zero_mem_of_negMap_eq hAP hAeq, Finset.zero_mem_signedIcc n⟩

private lemma eq_extendSignedPair_of_inter_empty {n : ℕ}
    {P : Finpartition (Finset.signedIcc (n + 1))} (hP : P.IsSigned)
    (hempty : P.part ((n + 1 : ℕ) : ℤ) ∩ Finset.signedIcc n = ∅) :
    P = extendSignedPair (P.restrict (Finset.signedIcc_subset_succ n)) := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  have hm_in_s : m ∈ Finset.signedIcc (n + 1) := by simp [m]; omega
  have hpm_mem : P.part m ∈ P.parts := P.part_mem.mpr hm_in_s
  have hpm_eq : P.part m = {m} := by
    ext x
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; exact P.mem_part_self.mpr hm_in_s⟩
    have hxs := P.subset hpm_mem hx
    rw [Finset.signedIcc_succ] at hxs
    simp only [Finset.mem_insert] at hxs
    rcases hxs with rfl | rfl | hx_sub
    · rfl
    · exfalso
      have hneg_eq : (P.part m).negMap = P.part m :=
        P.eq_of_mem_parts (hP.negMap_mem_parts hpm_mem) hpm_mem
          (Finset.neg_mem_negMap.mpr (P.mem_part_self.mpr hm_in_s)) hx
      have h0 : (0 : ℤ) ∈ P.part m ∩ Finset.signedIcc n :=
        Finset.mem_inter.mpr ⟨hP.zero_mem_of_negMap_eq hpm_mem hneg_eq,
          Finset.zero_mem_signedIcc n⟩
      rw [hempty] at h0
      exact Finset.notMem_empty 0 h0
    · exfalso
      have h_in : x ∈ P.part m ∩ Finset.signedIcc n := Finset.mem_inter.mpr ⟨hx, hx_sub⟩
      rw [hempty] at h_in
      exact Finset.notMem_empty x h_in
  have hm_parts : {m} ∈ P.parts := hpm_eq ▸ hpm_mem
  have hnm_parts : {-m} ∈ P.parts := by
    rw [← Finset.negMap_singleton]
    exact hP.negMap_mem_parts hm_parts
  ext A
  rw [parts_extendSignedPair]
  simp only [Finset.mem_insert]
  constructor
  · intro hAP
    by_cases h1 : A = {m}
    · exact Or.inl h1
    · by_cases h2 : A = {-m}
      · exact Or.inr (Or.inl h2)
      · right; right
        have hAsub : A ⊆ Finset.signedIcc n := by
          intro x hxA
          have hxs := P.subset hAP hxA
          rw [Finset.signedIcc_succ] at hxs
          simp only [Finset.mem_insert] at hxs
          rcases hxs with rfl | rfl | hx_sub
          · exact absurd (P.eq_of_mem_parts hAP hm_parts hxA (Finset.mem_singleton_self m)) h1
          · exact absurd (P.eq_of_mem_parts hAP hnm_parts hxA (Finset.mem_singleton_self (-m))) h2
          · exact hx_sub
        rw [Finpartition.parts_restrict]
        simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image]
        exact ⟨P.ne_empty hAP, A, hAP, Finset.inter_eq_left.mpr hAsub⟩
  · rintro (rfl | rfl | hAQ)
    · exact hm_parts
    · exact hnm_parts
    · rw [Finpartition.parts_restrict] at hAQ
      simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image] at hAQ
      rcases hAQ with ⟨hAne, B, hBP, rfl⟩
      have hBm : B ≠ {m} := by
        rintro rfl
        apply hAne
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact succ_notMem_signedIcc n
      have hBnm : B ≠ {-m} := by
        rintro rfl
        apply hAne
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact neg_succ_notMem_signedIcc n
      have hBsub : B ⊆ Finset.signedIcc n := by
        intro x hxB
        have hxs := P.subset hBP hxB
        rw [Finset.signedIcc_succ] at hxs
        simp only [Finset.mem_insert] at hxs
        rcases hxs with rfl | rfl | hx_sub
        · exact absurd (P.eq_of_mem_parts hBP hm_parts hxB (Finset.mem_singleton_self m)) hBm
        · exact absurd (P.eq_of_mem_parts hBP hnm_parts hxB (Finset.mem_singleton_self (-m))) hBnm
        · exact hx_sub
      rwa [Finset.inter_eq_left.mpr hBsub]

private lemma mem_restrict_of_inter_nonempty {n : ℕ}
    {P : Finpartition (Finset.signedIcc (n + 1))} {A : Finset ℤ} (hAP : A ∈ P.parts)
    (hne : (A ∩ Finset.signedIcc n).Nonempty) :
    A ∩ Finset.signedIcc n ∈ (P.restrict (Finset.signedIcc_subset_succ n)).parts := by
  rw [Finpartition.parts_restrict]
  simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image]
  exact ⟨hne.ne_empty, A, hAP, rfl⟩

private lemma eq_extendSignedBlock_of_inter_nonempty {n : ℕ}
    {P : Finpartition (Finset.signedIcc (n + 1))} (hP : P.IsSigned)
    (hne : (P.part ((n + 1 : ℕ) : ℤ) ∩ Finset.signedIcc n).Nonempty) :
    let Q := P.restrict (Finset.signedIcc_subset_succ n)
    let C := P.part ((n + 1 : ℕ) : ℤ) ∩ Finset.signedIcc n
    P = extendSignedBlock Q (isSigned_restrict_signedIcc hP) C
      (mem_restrict_of_inter_nonempty (P.part_mem.mpr (by simp; omega)) hne) := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  let Q := P.restrict (Finset.signedIcc_subset_succ n)
  let C := P.part m ∩ Finset.signedIcc n
  have hm_in_s : m ∈ Finset.signedIcc (n + 1) := by simp [m]; omega
  have hpm_mem : P.part m ∈ P.parts := P.part_mem.mpr hm_in_s
  have hA_nonempty : ∀ A ∈ P.parts, (A ∩ Finset.signedIcc n).Nonempty := by
    intro A hAP
    by_contra hA_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hA_emp
    obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
    have hxs := P.subset hAP hxA
    rw [Finset.signedIcc_succ] at hxs
    simp only [Finset.mem_insert] at hxs
    rcases hxs with rfl | rfl | hx_sub
    · have heq := P.eq_of_mem_parts hAP hpm_mem hxA (P.mem_part_self.mpr hm_in_s)
      exact hne.ne_empty (heq ▸ hA_emp)
    · have hm_neg : m ∈ A.negMap := by simpa [m] using hxA
      have heq := P.eq_of_mem_parts (hP.negMap_mem_parts hAP) hpm_mem hm_neg
        (P.mem_part_self.mpr hm_in_s)
      have hC_emp : C = ∅ := by
        change P.part m ∩ Finset.signedIcc n = ∅
        rw [← heq]
        ext y
        simp only [Finset.mem_inter, Finset.mem_negMap, Finset.notMem_empty, iff_false, not_and]
        intro hyA hys
        have hny_s : -y ∈ Finset.signedIcc n := by
          rw [← Finset.mem_negMap, Finset.negMap_signedIcc]
          exact hys
        have hmem : -y ∈ A ∩ Finset.signedIcc n := Finset.mem_inter.mpr ⟨hyA, hny_s⟩
        rw [hA_emp] at hmem
        exact Finset.notMem_empty (-y) hmem
      exact hne.ne_empty hC_emp
    · have hmem : x ∈ A ∩ Finset.signedIcc n := Finset.mem_inter.mpr ⟨hxA, hx_sub⟩
      rw [hA_emp] at hmem
      exact Finset.notMem_empty x hmem
  have hA_eq : ∀ A ∈ P.parts, insertSigned n C (A ∩ Finset.signedIcc n) = A := by
    intro A hAP
    have hm_iff : m ∈ A ↔ A ∩ Finset.signedIcc n = C := by
      constructor
      · intro hmA
        rw [P.eq_of_mem_parts hAP hpm_mem hmA (P.mem_part_self.mpr hm_in_s)]
      · intro hBC
        obtain ⟨y, hyC⟩ := hne
        have hyPm : y ∈ P.part m := (Finset.mem_inter.mp hyC).1
        have hyC' : y ∈ C := by simpa [C, m] using hyC
        rw [← hBC] at hyC'
        have hyA : y ∈ A := (Finset.mem_inter.mp hyC').1
        rw [P.eq_of_mem_parts hAP hpm_mem hyA hyPm]
        exact P.mem_part_self.mpr hm_in_s
    have hnm_iff : -m ∈ A ↔ A ∩ Finset.signedIcc n = C.negMap := by
      have hneg_inter : (A.negMap ∩ Finset.signedIcc n) = (A ∩ Finset.signedIcc n).negMap := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_negMap]
        rw [← Finset.mem_negMap (B := Finset.signedIcc n), Finset.negMap_signedIcc]
      constructor
      · intro hnmA
        have hm_neg : m ∈ A.negMap := by simpa [m] using hnmA
        have heq := P.eq_of_mem_parts (hP.negMap_mem_parts hAP) hpm_mem hm_neg
          (P.mem_part_self.mpr hm_in_s)
        have h1 : (A ∩ Finset.signedIcc n).negMap = C := by
          rw [← hneg_inter, heq]
        simpa using congrArg Finset.negMap h1
      · intro hBC
        have h1 : A.negMap ∩ Finset.signedIcc n = C := by
          rw [hneg_inter, hBC, Finset.negMap_negMap]
        obtain ⟨y, hyC⟩ := hne
        have hyPm : y ∈ P.part m := (Finset.mem_inter.mp hyC).1
        have hyC' : y ∈ C := by simpa [C, m] using hyC
        rw [← h1] at hyC'
        have hyA : y ∈ A.negMap := (Finset.mem_inter.mp hyC').1
        have heq := P.eq_of_mem_parts (hP.negMap_mem_parts hAP) hpm_mem hyA hyPm
        have hm_neg : m ∈ A.negMap := heq ▸ P.mem_part_self.mpr hm_in_s
        simpa [m] using hm_neg
    ext x
    simp only [insertSigned, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((h1 | h2) | ⟨hxA, _⟩)
      · split_ifs at h1 with hBC
        · rw [Finset.mem_singleton.mp h1]
          exact hm_iff.mpr hBC
        · exact absurd h1 (Finset.notMem_empty x)
      · split_ifs at h2 with hBC
        · rw [Finset.mem_singleton.mp h2]
          exact hnm_iff.mpr hBC
        · exact absurd h2 (Finset.notMem_empty x)
      · exact hxA
    · intro hxA
      have hxs := P.subset hAP hxA
      rw [Finset.signedIcc_succ] at hxs
      simp only [Finset.mem_insert] at hxs
      rcases hxs with rfl | rfl | hx_sub
      · left; left
        simp [hm_iff.mp hxA]
      · left; right
        simp [hnm_iff.mp hxA]
      · exact Or.inr ⟨hxA, hx_sub⟩
  ext A
  rw [parts_extendSignedBlock]
  simp only [Finset.mem_image]
  constructor
  · intro hAP
    exact ⟨A ∩ Finset.signedIcc n, mem_restrict_of_inter_nonempty hAP (hA_nonempty A hAP),
      hA_eq A hAP⟩
  · rintro ⟨B, hBQ, rfl⟩
    rw [Finpartition.parts_restrict] at hBQ
    simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image] at hBQ
    rcases hBQ with ⟨_, A', hA'P, rfl⟩
    rw [hA_eq A' hA'P]
    exact hA'P

/-- Filtered inductive cardinality decomposition of signed partitions of `Finset.signedIcc (n + 1)`
along the singleton-pair branch (`extendSignedPair`) and the block-insertion branch
(`extendSignedBlock`). -/
theorem card_isSigned_succ_filter (n : ℕ)
    (Pred : Finpartition (Finset.signedIcc (n + 1)) → Prop) [DecidablePred Pred] :
    #{P : Finpartition (Finset.signedIcc (n + 1)) | P.IsSigned ∧ Pred P} =
      #{Q : Finpartition (Finset.signedIcc n) | Q.IsSigned ∧ Pred (extendSignedPair Q)} +
        ∑ Q ∈ ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _).attach,
          #{C ∈ Q.val.parts.attach |
            Pred (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2 C.val C.property)}
              := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  let S₁ : Finset (Finpartition (Finset.signedIcc (n + 1))) :=
    {P : Finpartition (Finset.signedIcc (n + 1)) |
      (P.IsSigned ∧ Pred P) ∧ P.part m ∩ Finset.signedIcc n = ∅}
  let S₂ : Finset (Finpartition (Finset.signedIcc (n + 1))) :=
    {P : Finpartition (Finset.signedIcc (n + 1)) |
      (P.IsSigned ∧ Pred P) ∧ ¬ (P.part m ∩ Finset.signedIcc n = ∅)}
  have hsplit : #{P : Finpartition (Finset.signedIcc (n + 1)) | P.IsSigned ∧ Pred P} =
      #S₁ + #S₂ := by
    let S₀ : Finset (Finpartition (Finset.signedIcc (n + 1))) :=
      {P : Finpartition (Finset.signedIcc (n + 1)) | P.IsSigned ∧ Pred P}
    have h1 : S₁ = S₀.filter fun P ↦ P.part m ∩ Finset.signedIcc n = ∅ := by
      ext P; simp [S₀, S₁]
    have h2 : S₂ = S₀.filter fun P ↦ ¬ (P.part m ∩ Finset.signedIcc n = ∅) := by
      ext P; simp [S₀, S₂]
    rw [h1, h2]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hcard₁ : #S₁ =
      #{Q : Finpartition (Finset.signedIcc n) | Q.IsSigned ∧ Pred (extendSignedPair Q)} := by
    refine Finset.card_bij (fun P _ ↦ P.restrict (Finset.signedIcc_subset_succ n)) ?_ ?_ ?_
    · intro P hP
      rcases Finset.mem_filter.mp hP with ⟨_, ⟨hPsig, hPpred⟩, hemp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSigned_restrict_signedIcc hPsig, ?_⟩
      rwa [← eq_extendSignedPair_of_inter_empty hPsig hemp]
    · intro P₁ hP₁ P₂ hP₂ heq
      rcases Finset.mem_filter.mp hP₁ with ⟨_, ⟨hP₁sig, _⟩, hemp₁⟩
      rcases Finset.mem_filter.mp hP₂ with ⟨_, ⟨hP₂sig, _⟩, hemp₂⟩
      rw [eq_extendSignedPair_of_inter_empty hP₁sig hemp₁,
        eq_extendSignedPair_of_inter_empty hP₂sig hemp₂, heq]
    · intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨_, hQsig, hQpred⟩
      refine ⟨extendSignedPair Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨isSigned_extendSignedPair hQsig, hQpred⟩, part_succ_inter_extendSignedPair Q⟩,
        restrict_extendSignedPair Q⟩
  have hcard₂ : #S₂ =
      ∑ Q ∈ ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _).attach,
        #{C ∈ Q.val.parts.attach |
          Pred (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2 C.val C.property)} := by
    have hsig :
        #(Finset.sigma
            ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _).attach
            fun Q ↦ {C ∈ Q.val.parts.attach |
              Pred (extendSignedBlock Q.val
                (Finset.mem_filter.mp Q.property).2 C.val C.property)}) =
          ∑ Q ∈ ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _).attach,
            #{C ∈ Q.val.parts.attach |
              Pred (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2 C.val C.property)}
                := by
      rw [Finset.card_eq_sum_ones, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun Q _ ↦ (Finset.card_eq_sum_ones _).symm
    rw [← hsig]
    symm
    refine Finset.card_bij
      (fun x _ ↦
        extendSignedBlock x.1.val
        (Finset.mem_filter.mp x.1.property).2 x.2.val x.2.property) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hxC⟩
      have hpred := (Finset.mem_filter.mp hxC).2
      have hCne : (x.2.val).Nonempty := x.1.val.nonempty_of_mem_parts x.2.property
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨isSigned_extendSignedBlock (Finset.mem_filter.mp x.1.property).2 x.2.property, hpred⟩, ?_⟩
      rw [part_succ_inter_extendSignedBlock]
      exact hCne.ne_empty
    · intro x₁ _ x₂ _ heq
      have hQeq : x₁.1.val = x₂.1.val := by
        have h := congrArg (fun P ↦ P.restrict (Finset.signedIcc_subset_succ n)) heq
        simpa only [restrict_extendSignedBlock] using h
      have hCeq : x₁.2.val = x₂.2.val := by
        have h := congrArg (fun P ↦ P.part ((n + 1 : ℕ) : ℤ) ∩ Finset.signedIcc n) heq
        simpa only [part_succ_inter_extendSignedBlock] using h
      rcases x₁ with ⟨⟨Q₁, hQ₁⟩, ⟨C₁, hC₁⟩⟩
      rcases x₂ with ⟨⟨Q₂, hQ₂⟩, ⟨C₂, hC₂⟩⟩
      simp only at hQeq hCeq
      subst hQeq hCeq
      rfl
    · intro P hP
      rcases Finset.mem_filter.mp hP with ⟨_, ⟨hPsig, hPpred⟩, hne_emp⟩
      have hne : (P.part m ∩ Finset.signedIcc n).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp hne_emp
      let Q := P.restrict (Finset.signedIcc_subset_succ n)
      have hQmem : Q ∈ ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSigned_restrict_signedIcc hPsig⟩
      let C := P.part m ∩ Finset.signedIcc n
      have hCmem : C ∈ Q.parts :=
        mem_restrict_of_inter_nonempty (P.part_mem.mpr (by simp [m]; omega)) hne
      have hPeq : P = extendSignedBlock Q (Finset.mem_filter.mp hQmem).2 C hCmem :=
        eq_extendSignedBlock_of_inter_nonempty hPsig hne
      refine ⟨⟨⟨Q, hQmem⟩, ⟨C, hCmem⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPeq ▸ hPpred⟩⟩, hPeq.symm⟩
  rw [hsplit, hcard₁, hcard₂]

end Finpartition
