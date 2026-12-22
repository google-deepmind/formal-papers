module

public import PaperLib.Combinatorics.TypeBStirling.Basic
public import PaperLib.Combinatorics.TypeBStirling.SignedPartition
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.TypeBStirling.SignedExtension
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Enumeration of Signed Set Partitions and Zaslavsky's Identity

This module establishes the bijective enumeration of signed finite set partitions on the
symmetric integer intervals $\{-n, \dots, n\} \subseteq \mathbb{Z}$ by type B Stirling numbers
of the second kind $S_B(n, k)$, stratifies them by their positive zero-block
`Finpartition.posZeroBlock`, and deduces Zaslavsky's binomial identity expressing $S_B(n, k)$
in terms of classical Stirling numbers of the second kind $S(i, k)$.

## Main declarations

- `Finpartition.card_isSigned_pairedBlockCount_eq`, `Finpartition.card_isSigned_card_parts_eq`:
  enumeration of signed partitions of `Finset.signedIcc n` with $k$ opposite block pairs
  (equivalently $2k + 1$ total blocks) by $S_B(n, k)$.
- `Finpartition.card_isSigned_posZeroBlock_eq`, `Finpartition.card_isSigned_posZeroBlock_empty`:
  enumeration of signed partitions with prescribed positive zero-block $I \subseteq \{1, \dots, n\}$
  by $2^{n - |I| - k} S(n - |I|, k)$.
- `Finpartition.card_isSigned_posZeroBlock_card_one`,
  `Finpartition.card_isSigned_posZeroBlock_card_one_total`: count of signed partitions whose
  zero-block contains a unique positive element.
- `Nat.stirlingSecondB_eq_sum_range_choose_stirlingSecond`,
  `Nat.stirlingSecondB_eq_sum_Icc_choose_stirlingSecond`: Zaslavsky's binomial expansion of
  $S_B(n, k)$ in terms of classical Stirling numbers of the second kind.

## References

* Hasan Arslan, Nazmiye Alemdar, Mariam Zaarour, Hüseyin Altındiş, *On Bell numbers of type
  $D$*, arXiv:2504.16522 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finpartition

private lemma finpartition_signedIcc_zero_eq_top (P : Finpartition (Finset.signedIcc 0)) :
    P = ⊤ := by
  have hsub : P.parts ⊆ {{0}} := by
    intro B hB
    have hB_sub : B ⊆ {0} := Finset.signedIcc_zero ▸ P.subset hB
    rcases Finset.subset_singleton_iff.mp hB_sub with rfl | rfl
    · exact absurd rfl (P.ne_empty hB)
    · exact Finset.mem_singleton_self {0}
  have htop : (⊤ : Finpartition (Finset.signedIcc 0)).parts = {{0}} := by
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hB
      exact Finset.mem_singleton.mp
        (Finset.signedIcc_zero ▸ Finpartition.parts_top_subset (Finset.signedIcc 0) hB)
    · rintro rfl
      obtain ⟨C, hC⟩ := (⊤ : Finpartition (Finset.signedIcc 0)).parts_nonempty
        (by simp [Finset.signedIcc_zero])
      have hC_eq : C = {0} := Finset.mem_singleton.mp
        (Finset.signedIcc_zero ▸ Finpartition.parts_top_subset (Finset.signedIcc 0) hC)
      rwa [hC_eq] at hC
  ext B
  rw [htop]
  refine ⟨fun hB ↦ hsub hB, fun hB ↦ ?_⟩
  rw [Finset.mem_singleton.mp hB]
  have hpart0 := P.part_mem.mpr (Finset.zero_mem_signedIcc 0)
  rwa [Finset.mem_singleton.mp (hsub hpart0)] at hpart0

private lemma isSigned_top_signedIcc_zero :
    (⊤ : Finpartition (Finset.signedIcc 0)).IsSigned := by
  have hparts : (⊤ : Finpartition (Finset.signedIcc 0)).parts = {{0}} := by
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hB
      have hsub := Finpartition.parts_top_subset (Finset.signedIcc 0) hB
      rw [Finset.signedIcc_zero] at hsub
      exact Finset.mem_singleton.mp hsub
    · rintro rfl
      obtain ⟨C, hC⟩ := (⊤ : Finpartition (Finset.signedIcc 0)).parts_nonempty
        (by simp [Finset.signedIcc_zero])
      have hsub := Finpartition.parts_top_subset (Finset.signedIcc 0) hC
      rw [Finset.signedIcc_zero] at hsub
      rwa [Finset.mem_singleton.mp hsub] at hC
  rw [isSigned_iff]
  refine ⟨Finset.zero_mem_signedIcc 0, ?_, ?_⟩
  · intro B hB
    rw [hparts, Finset.mem_singleton] at hB ⊢
    rw [hB, Finset.negMap_singleton, neg_zero]
  · intro B hB _
    rw [hparts, Finset.mem_singleton] at hB
    rw [hB]
    exact Finset.mem_singleton_self 0

/-- The number of signed partitions of `Finset.signedIcc n` with $k$ paired non-zero block pairs
equals the type B Stirling number of the second kind $S_B(n, k)$. -/
theorem card_isSigned_pairedBlockCount_eq (n k : ℕ) :
    #{P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ P.pairedBlockCount = k} =
      Nat.stirlingSecondB n k := by
  induction n generalizing k with
  | zero =>
    have hcnt0 : (⊤ : Finpartition (Finset.signedIcc 0)).pairedBlockCount = 0 := by
      rw [isSigned_top_signedIcc_zero.pairedBlockCount_eq_iff]
      have hsub := Finpartition.parts_top_subset (Finset.signedIcc 0)
      have hne := (⊤ : Finpartition (Finset.signedIcc 0)).parts_nonempty
        (by simp [Finset.signedIcc_zero])
      have hle : #(⊤ : Finpartition (Finset.signedIcc 0)).parts ≤ 1 := by
        simpa using Finset.card_le_card hsub
      have hpos : 0 < #(⊤ : Finpartition (Finset.signedIcc 0)).parts := Finset.card_pos.mpr hne
      omega
    cases k with
    | zero =>
      rw [Nat.stirlingSecondB_zero_zero, Finset.card_eq_one]
      refine ⟨⊤, ?_⟩
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        exact finpartition_signedIcc_zero_eq_top P
      · rintro rfl
        exact ⟨isSigned_top_signedIcc_zero, hcnt0⟩
    | succ k =>
      rw [Nat.stirlingSecondB_zero_succ, Finset.card_eq_zero]
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, hk⟩
      rw [finpartition_signedIcc_zero_eq_top P, hcnt0] at hk
      exact Nat.succ_ne_zero k hk.symm
  | succ n ih =>
    rw [card_isSigned_succ_filter]
    cases k with
    | zero =>
      have hpair : #{Q : Finpartition (Finset.signedIcc n) |
          Q.IsSigned ∧ (extendSignedPair Q).pairedBlockCount = 0} = 0 := by
        rw [Finset.card_eq_zero]
        ext Q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hQ
        rw [pairedBlockCount_extendSignedPair hQ]
        omega
      have hsum :
          ∑ Q ∈ ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _).attach,
            #{C ∈ Q.val.parts.attach |
              (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                C.val C.property).pairedBlockCount = 0} =
            #{Q : Finpartition (Finset.signedIcc n) | Q.IsSigned ∧ Q.pairedBlockCount = 0} := by
        have hterm : ∀ Q : ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _),
            #{C ∈ Q.val.parts.attach |
              (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                C.val C.property).pairedBlockCount = 0} =
              if Q.val.pairedBlockCount = 0 then 1 else 0 := by
          intro Q
          have hQsig := (Finset.mem_filter.mp Q.property).2
          simp_rw [pairedBlockCount_extendSignedBlock hQsig, Finset.filter_const]
          split_ifs with hk0
          · rw [Finset.card_attach, hQsig.card_parts_eq_two_mul_pairedBlockCount_add_one, hk0]
          · simp
        simp_rw [hterm]
        rw [Finset.sum_attach
          ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _)
          (fun Q ↦ if Q.pairedBlockCount = 0 then 1 else 0),
          ← Finset.card_filter, Finset.filter_filter]
      rw [hpair, zero_add, hsum, ih 0, Nat.stirlingSecondB_succ_zero,
        Nat.stirlingSecondB_zero_right]
    | succ k =>
      have hpair : #{Q : Finpartition (Finset.signedIcc n) |
          Q.IsSigned ∧ (extendSignedPair Q).pairedBlockCount = k + 1} =
          Nat.stirlingSecondB n k := by
        rw [← ih k]
        refine congrArg Finset.card (Finset.filter_congr fun Q _ ↦ ?_)
        exact and_congr_right fun hQ ↦ by rw [pairedBlockCount_extendSignedPair hQ]; omega
      have hsum :
          ∑ Q ∈ ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _).attach,
            #{C ∈ Q.val.parts.attach |
              (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                C.val C.property).pairedBlockCount = k + 1} =
            (2 * (k + 1) + 1) * Nat.stirlingSecondB n (k + 1) := by
        have hterm : ∀ Q : ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _),
            #{C ∈ Q.val.parts.attach |
              (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                C.val C.property).pairedBlockCount = k + 1} =
              if Q.val.pairedBlockCount = k + 1 then 2 * (k + 1) + 1 else 0 := by
          intro Q
          have hQsig := (Finset.mem_filter.mp Q.property).2
          simp_rw [pairedBlockCount_extendSignedBlock hQsig, Finset.filter_const]
          split_ifs with hk1
          · rw [Finset.card_attach, hQsig.card_parts_eq_two_mul_pairedBlockCount_add_one, hk1]
          · simp
        simp_rw [hterm]
        rw [Finset.sum_attach
          ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _)
          (fun Q ↦ if Q.pairedBlockCount = k + 1 then 2 * (k + 1) + 1 else 0),
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_comm, Finset.filter_filter, ih (k + 1)]
      rw [hpair, hsum, Nat.stirlingSecondB_succ_succ]

/-- The number of signed partitions of `Finset.signedIcc n` with $2k + 1$ total blocks equals
$S_B(n, k)$. -/
theorem card_isSigned_card_parts_eq (n k : ℕ) :
    #{P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ #P.parts = 2 * k + 1} =
      Nat.stirlingSecondB n k := by
  rw [← card_isSigned_pairedBlockCount_eq n k]
  refine congrArg Finset.card (Finset.filter_congr fun P _ ↦ ?_)
  exact and_congr_right fun hP ↦ hP.pairedBlockCount_eq_iff.symm

private lemma two_pow_stirlingSecond_step (N k : ℕ) :
    2 ^ (N - k) * N.stirlingSecond k +
        2 * (k + 1) * (2 ^ (N - (k + 1)) * N.stirlingSecond (k + 1)) =
      2 ^ (N - k) * (N + 1).stirlingSecond (k + 1) := by
  rw [Nat.stirlingSecond_succ_succ]
  by_cases hlt : N < k + 1
  · rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
    simp [add_comm]
  · have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
      have hsub : N - k = (N - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    rw [mul_add, hpow]
    ring

/-- For any subset $I \subseteq \{1, \dots, n\}$, the number of signed partitions of
`Finset.signedIcc n` with positive zero-block $I$ and $k$ paired non-zero block pairs equals
$2^{n - |I| - k} S(n - |I|, k)$. -/
theorem card_isSigned_posZeroBlock_eq {n : ℕ} {I : Finset ℤ} (hI : I ⊆ Finset.Icc 1 (n : ℤ))
    (k : ℕ) :
    #{P : Finpartition (Finset.signedIcc n) |
        P.IsSigned ∧ P.posZeroBlock = I ∧ P.pairedBlockCount = k} =
      2 ^ (n - #I - k) * (n - #I).stirlingSecond k := by
  induction n generalizing I k with
  | zero =>
    have hI_emp : I = ∅ := Finset.subset_empty.mp (by simpa using hI)
    subst hI_emp
    simp only [Finset.card_empty, Nat.sub_zero]
    have hpos0 : (⊤ : Finpartition (Finset.signedIcc 0)).posZeroBlock = ∅ :=
      Finset.subset_empty.mp (by simpa using posZeroBlock_subset_Icc 0 ⊤)
    have hfilter :
        #{P : Finpartition (Finset.signedIcc 0) |
          P.IsSigned ∧ P.posZeroBlock = ∅ ∧ P.pairedBlockCount = k} =
        #{P : Finpartition (Finset.signedIcc 0) | P.IsSigned ∧ P.pairedBlockCount = k} := by
      refine congrArg Finset.card (Finset.filter_congr fun P _ ↦ ?_)
      simp [finpartition_signedIcc_zero_eq_top P, hpos0]
    rw [hfilter, card_isSigned_pairedBlockCount_eq]
    cases k <;> simp
  | succ n ih =>
    let m : ℤ := ((n + 1 : ℕ) : ℤ)
    rw [card_isSigned_succ_filter]
    by_cases hmI : m ∈ I
    · let I' := I.erase m
      have hI'_sub : I' ⊆ Finset.Icc 1 (n : ℤ) := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxm, hxI⟩
        have hx_le := Finset.mem_Icc.mp (hI hxI)
        exact Finset.mem_Icc.mpr ⟨hx_le.1, by omega⟩
      have hcard_I : #I' + 1 = #I := Finset.card_erase_add_one hmI
      have hsub_eq : n + 1 - #I = n - #I' := by omega
      have hpair : #{Q : Finpartition (Finset.signedIcc n) |
          Q.IsSigned ∧ (extendSignedPair Q).posZeroBlock = I ∧
            (extendSignedPair Q).pairedBlockCount = k} = 0 := by
        rw [Finset.card_eq_zero]
        ext Q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hQ hpos _
        rw [posZeroBlock_extendSignedPair hQ] at hpos
        have hm_le := (Finset.mem_Icc.mp (posZeroBlock_subset_Icc n Q (hpos ▸ hmI))).2
        omega
      have hsum :
          ∑ Q ∈ ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _).attach,
            #{C ∈ Q.val.parts.attach |
              (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                C.val C.property).posZeroBlock = I ∧
                (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                  C.val C.property).pairedBlockCount = k} =
            #{Q : Finpartition (Finset.signedIcc n) |
              Q.IsSigned ∧ Q.posZeroBlock = I' ∧ Q.pairedBlockCount = k} := by
        have hterm : ∀ Q : ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _),
            #{C ∈ Q.val.parts.attach |
              (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                C.val C.property).posZeroBlock = I ∧
                (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                  C.val C.property).pairedBlockCount = k} =
              if Q.val.posZeroBlock = I' ∧ Q.val.pairedBlockCount = k then 1 else 0 := by
          intro Q
          have hQsig := (Finset.mem_filter.mp Q.property).2
          have hm_not_Q : m ∉ Q.val.posZeroBlock := fun h ↦ by
            have := (Finset.mem_Icc.mp (posZeroBlock_subset_Icc n Q.val h)).2
            omega
          by_cases hcond : Q.val.posZeroBlock = I' ∧ Q.val.pairedBlockCount = k
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Finset.card_eq_one]
            refine ⟨⟨Q.val.part 0, hQsig.part_zero_mem⟩, ?_⟩
            ext ⟨C, hC⟩
            simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton,
              Subtype.mk.injEq, pairedBlockCount_extendSignedBlock hQsig]
            constructor
            · rintro ⟨hposC, _⟩
              by_contra hCne
              rw [posZeroBlock_extendSignedBlock_of_ne hQsig hC hCne] at hposC
              exact hm_not_Q (hposC ▸ hmI)
            · rintro rfl
              rw [posZeroBlock_extendSignedBlock_part_zero hQsig, hcond.1,
                Finset.insert_erase hmI]
              exact ⟨rfl, hcond.2⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, Finset.card_eq_zero]
            ext ⟨C, hC⟩
            simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.notMem_empty,
              iff_false, pairedBlockCount_extendSignedBlock hQsig]
            rintro ⟨hposC, hkC⟩
            apply hcond
            by_cases hC0 : C = Q.val.part 0
            · subst hC0
              rw [posZeroBlock_extendSignedBlock_part_zero hQsig] at hposC
              have hQpos : Q.val.posZeroBlock = I' := by
                rw [← Finset.erase_insert hm_not_Q, hposC]
              exact ⟨hQpos, hkC⟩
            · rw [posZeroBlock_extendSignedBlock_of_ne hQsig hC hC0] at hposC
              exact absurd (hposC ▸ hmI) hm_not_Q
        simp_rw [hterm]
        rw [Finset.sum_attach
          ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _)
          (fun Q ↦ if Q.posZeroBlock = I' ∧ Q.pairedBlockCount = k then 1 else 0),
          ← Finset.card_filter, Finset.filter_filter]
      rw [hpair, zero_add, hsum, ih hI'_sub k, hsub_eq]
    · have hI_sub : I ⊆ Finset.Icc 1 (n : ℤ) := by
        intro x hxI
        have hx_le := Finset.mem_Icc.mp (hI hxI)
        have hxm : x ≠ m := fun h ↦ hmI (h ▸ hxI)
        exact Finset.mem_Icc.mpr ⟨hx_le.1, by omega⟩
      have hcard_le : #I ≤ n := by
        have hle := Finset.card_le_card hI_sub
        rw [Int.card_Icc] at hle
        omega
      have hsub_succ : n + 1 - #I = (n - #I) + 1 := by omega
      have hterm : ∀ Q : ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _),
          #{C ∈ Q.val.parts.attach |
            (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
              C.val C.property).posZeroBlock = I ∧
              (extendSignedBlock Q.val (Finset.mem_filter.mp Q.property).2
                C.val C.property).pairedBlockCount = k} =
            if Q.val.posZeroBlock = I ∧ Q.val.pairedBlockCount = k then 2 * k else 0 := by
        intro Q
        have hQsig := (Finset.mem_filter.mp Q.property).2
        by_cases hcond : Q.val.posZeroBlock = I ∧ Q.val.pairedBlockCount = k
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          have hfilt :
              #{C ∈ Q.val.parts.attach |
                (extendSignedBlock Q.val hQsig C.val C.property).posZeroBlock = I ∧
                  (extendSignedBlock Q.val hQsig C.val C.property).pairedBlockCount = k} =
              #(Q.val.parts.erase (Q.val.part 0)) := by
            refine Finset.card_bij (fun C _ ↦ C.val) ?_ ?_ ?_
            · intro C hC
              rcases Finset.mem_filter.mp hC with ⟨_, hposC, _⟩
              refine Finset.mem_erase.mpr ⟨?_, C.property⟩
              intro hC0
              have hm_in : m ∈ (extendSignedBlock Q.val hQsig C.val C.property).posZeroBlock := by
                rcases C with ⟨C, hCmem⟩
                simp only at hC0
                subst hC0
                rw [posZeroBlock_extendSignedBlock_part_zero hQsig]
                exact Finset.mem_insert_self _ _
              exact hmI (hposC ▸ hm_in)
            · intro C₁ _ C₂ _ heq
              exact Subtype.ext heq
            · intro B hB
              rcases Finset.mem_erase.mp hB with ⟨hBne, hBmem⟩
              refine ⟨⟨B, hBmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
              rw [posZeroBlock_extendSignedBlock_of_ne hQsig hBmem hBne,
                pairedBlockCount_extendSignedBlock hQsig]
              exact hcond
          rw [hfilt]
          have hadd := Finset.card_erase_add_one hQsig.part_zero_mem
          have htot := hQsig.card_parts_eq_two_mul_pairedBlockCount_add_one
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, Finset.card_eq_zero]
          ext ⟨C, hC⟩
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.notMem_empty,
            iff_false, pairedBlockCount_extendSignedBlock hQsig]
          rintro ⟨hposC, hkC⟩
          apply hcond
          by_cases hC0 : C = Q.val.part 0
          · subst hC0
            rw [posZeroBlock_extendSignedBlock_part_zero hQsig] at hposC
            exact absurd (hposC ▸ Finset.mem_insert_self m Q.val.posZeroBlock) hmI
          · rw [posZeroBlock_extendSignedBlock_of_ne hQsig hC hC0] at hposC
            exact ⟨hposC, hkC⟩
      simp_rw [hterm]
      rw [Finset.sum_attach
        ({Q : Finpartition (Finset.signedIcc n) | Q.IsSigned} : Finset _)
        (fun Q ↦ if Q.posZeroBlock = I ∧ Q.pairedBlockCount = k then 2 * k else 0),
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_comm, Finset.filter_filter, ih hI_sub k]
      cases k with
      | zero =>
        have hpair0 : #{Q : Finpartition (Finset.signedIcc n) |
            Q.IsSigned ∧ (extendSignedPair Q).posZeroBlock = I ∧
              (extendSignedPair Q).pairedBlockCount = 0} = 0 := by
          rw [Finset.card_eq_zero]
          ext Q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro hQ _
          rw [pairedBlockCount_extendSignedPair hQ]
          omega
        rw [hpair0, hsub_succ, Nat.stirlingSecond_succ_zero]
        simp
      | succ k =>
        have hpair_succ : #{Q : Finpartition (Finset.signedIcc n) |
            Q.IsSigned ∧ (extendSignedPair Q).posZeroBlock = I ∧
              (extendSignedPair Q).pairedBlockCount = k + 1} =
            2 ^ (n - #I - k) * (n - #I).stirlingSecond k := by
          rw [← ih hI_sub k]
          refine congrArg Finset.card (Finset.filter_congr fun Q _ ↦ ?_)
          exact and_congr_right fun hQ ↦ by
            simp [posZeroBlock_extendSignedPair hQ, pairedBlockCount_extendSignedPair hQ]
        rw [hpair_succ, hsub_succ, Nat.succ_sub_succ_eq_sub, two_pow_stirlingSecond_step]

/-- The number of signed partitions of `Finset.signedIcc n` whose zero-block is the singleton
$\{0\}$ (equivalently `P.posZeroBlock = ∅`) and with $k$ paired non-zero block pairs equals
$2^{n - k} S(n, k)$. -/
theorem card_isSigned_posZeroBlock_empty (n k : ℕ) :
    #{P : Finpartition (Finset.signedIcc n) |
        P.IsSigned ∧ P.posZeroBlock = ∅ ∧ P.pairedBlockCount = k} =
      2 ^ (n - k) * n.stirlingSecond k := by
  simpa using card_isSigned_posZeroBlock_eq (n := n) (Finset.empty_subset _) k

/-- The number of signed partitions of `Finset.signedIcc n` whose zero-block contains exactly
one positive element and with $k$ paired non-zero block pairs equals
$n \cdot 2^{n - 1 - k} S(n - 1, k)$. -/
theorem card_isSigned_posZeroBlock_card_one (n k : ℕ) :
    #{P : Finpartition (Finset.signedIcc n) |
        P.IsSigned ∧ #P.posZeroBlock = 1 ∧ P.pairedBlockCount = k} =
      n * 2 ^ (n - 1 - k) * (n - 1).stirlingSecond k := by
  let U := Finset.Icc (1 : ℤ) (n : ℤ)
  have hU_card : #U = n := by rw [Int.card_Icc]; omega
  let S₀ : Finset (Finpartition (Finset.signedIcc n)) :=
    {P : Finpartition (Finset.signedIcc n) |
      P.IsSigned ∧ #P.posZeroBlock = 1 ∧ P.pairedBlockCount = k}
  have hfiber :
      #S₀ = ∑ I ∈ U.powersetCard 1, #{P ∈ S₀ | P.posZeroBlock = I} := by
    refine Finset.card_eq_sum_card_fiberwise (s := S₀) (f := Finpartition.posZeroBlock)
      fun P hP ↦ Finset.mem_powersetCard.mpr ?_
    exact ⟨posZeroBlock_subset_Icc n P, (Finset.mem_filter.mp hP).2.2.1⟩
  have hcongr : ∀ I ∈ U.powersetCard 1,
      #{P ∈ S₀ | P.posZeroBlock = I} = 2 ^ (n - 1 - k) * (n - 1).stirlingSecond k := by
    intro I hI
    rcases Finset.mem_powersetCard.mp hI with ⟨hIsub, hIcard⟩
    have hset :
        #{P ∈ S₀ | P.posZeroBlock = I} =
          #{P : Finpartition (Finset.signedIcc n) |
            P.IsSigned ∧ P.posZeroBlock = I ∧ P.pairedBlockCount = k} := by
      refine congrArg Finset.card ?_
      ext P
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hPs, _, hPk⟩, rfl⟩
        exact ⟨hPs, rfl, hPk⟩
      · rintro ⟨hPs, rfl, hPk⟩
        exact ⟨⟨hPs, hIcard, hPk⟩, rfl⟩
    rw [hset, card_isSigned_posZeroBlock_eq hIsub k, hIcard]
  change #S₀ = _
  rw [hfiber, Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, hU_card, Nat.choose_one_right]
  ring

/-- The total number of signed partitions of `Finset.signedIcc n` whose zero-block contains
exactly one positive element equals $n \sum_{k=0}^{n-1} 2^{n - 1 - k} S(n - 1, k)$. -/
theorem card_isSigned_posZeroBlock_card_one_total (n : ℕ) :
    #{P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ #P.posZeroBlock = 1} =
      n * ∑ k ∈ Finset.range n, 2 ^ (n - 1 - k) * (n - 1).stirlingSecond k := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Finset.card_eq_zero]
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro _ h1
    have hsub := Finset.card_le_card (posZeroBlock_subset_Icc 0 P)
    simp only [Int.card_Icc] at hsub
    omega
  | succ n =>
    let S₀ : Finset (Finpartition (Finset.signedIcc (n + 1))) :=
      {P : Finpartition (Finset.signedIcc (n + 1)) | P.IsSigned ∧ #P.posZeroBlock = 1}
    have hfiber :
        #S₀ = ∑ k ∈ Finset.range (n + 1), #{P ∈ S₀ | P.pairedBlockCount = k} := by
      refine Finset.card_eq_sum_card_fiberwise (s := S₀) (f := Finpartition.pairedBlockCount)
        fun P hP ↦ Finset.mem_range.mpr ?_
      rcases (Finset.mem_filter.mp hP).2 with ⟨hPsig, hcard1⟩
      have hpos_ne : P.posZeroBlock.Nonempty := Finset.card_pos.mp (by omega)
      rcases hpos_ne with ⟨x, hx⟩
      rcases mem_posZeroBlock.mp hx with ⟨hx0, hxpos⟩
      have hnx0 : -x ∈ P.part 0 := hPsig.neg_mem_part_zero_iff.mpr hx0
      have h00 : (0 : ℤ) ∈ P.part 0 := P.mem_part_self.mpr hPsig.zero_mem
      have h3 : 3 ≤ #(P.part 0) := by
        have hsub : ({0, x, -x} : Finset ℤ) ⊆ P.part 0 := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        have hcard3 : #({0, x, -x} : Finset ℤ) = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        exact hcard3 ▸ Finset.card_le_card hsub
      have hsum : ∑ B ∈ P.parts, #B = #(Finset.signedIcc (n + 1)) := by
        simpa [P.biUnion_parts] using
          (Finset.card_biUnion (s := P.parts) (t := id)
            (fun A hA B hB hne ↦ P.disjoint hA hB hne)).symm
      have hsplit : #P.parts - 1 + 3 ≤ ∑ B ∈ P.parts, #B := by
        rw [← Finset.add_sum_erase _ _ hPsig.part_zero_mem]
        have hrest : #(P.parts.erase (P.part 0)) ≤ ∑ B ∈ P.parts.erase (P.part 0), #B := by
          calc
            #(P.parts.erase (P.part 0)) = ∑ _B ∈ P.parts.erase (P.part 0), 1 := by simp
            _ ≤ ∑ B ∈ P.parts.erase (P.part 0), #B :=
              Finset.sum_le_sum fun B hB ↦
                Finset.card_pos.mpr (P.nonempty_of_mem_parts (Finset.erase_subset _ _ hB))
        have heq := Finset.card_erase_add_one hPsig.part_zero_mem
        omega
      rw [hsum, Finset.card_signedIcc, hPsig.card_parts_eq_two_mul_pairedBlockCount_add_one]
        at hsplit
      omega
    have hcongr : ∀ k ∈ Finset.range (n + 1),
        #{P ∈ S₀ | P.pairedBlockCount = k} = (n + 1) * 2 ^ (n - k) * n.stirlingSecond k := by
      intro k _
      have hset :
          #{P ∈ S₀ | P.pairedBlockCount = k} =
            #{P : Finpartition (Finset.signedIcc (n + 1)) |
              P.IsSigned ∧ #P.posZeroBlock = 1 ∧ P.pairedBlockCount = k} := by
        refine congrArg Finset.card ?_
        ext P
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hset, card_isSigned_posZeroBlock_card_one (n + 1) k]
      simp
    change #S₀ = _
    rw [hfiber, Finset.sum_congr rfl hcongr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_assoc]

end Finpartition

namespace Nat

/-- Zaslavsky's binomial expansion of the type B Stirling numbers of the second kind over
`Finset.range (n + 1)`:
$S_B(n, k) = \sum_{i=0}^{n} 2^{i - k} \binom{n}{i} S(i, k)$. -/
theorem stirlingSecondB_eq_sum_range_choose_stirlingSecond (n k : ℕ) :
    Nat.stirlingSecondB n k =
      ∑ i ∈ Finset.range (n + 1), 2 ^ (i - k) * n.choose i * i.stirlingSecond k := by
  rw [← Finpartition.card_isSigned_pairedBlockCount_eq]
  let U := Finset.Icc (1 : ℤ) (n : ℤ)
  have hU_card : #U = n := by
    rw [Int.card_Icc]
    omega
  let S₀ : Finset (Finpartition (Finset.signedIcc n)) :=
    {P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ P.pairedBlockCount = k}
  have hfiber :
      #S₀ = ∑ I ∈ U.powerset, #{P ∈ S₀ | P.posZeroBlock = I} := by
    refine Finset.card_eq_sum_card_fiberwise (s := S₀) (f := Finpartition.posZeroBlock)
      fun P _ ↦ Finset.mem_powerset.mpr ?_
    exact Finpartition.posZeroBlock_subset_Icc n P
  have hcongr : ∀ I ∈ U.powerset,
      #{P ∈ S₀ | P.posZeroBlock = I} = 2 ^ (n - #I - k) * (n - #I).stirlingSecond k := by
    intro I hI
    rw [← Finpartition.card_isSigned_posZeroBlock_eq (Finset.mem_powerset.mp hI) k]
    refine congrArg Finset.card ?_
    ext P
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  change #S₀ = _
  rw [hfiber, Finset.sum_congr rfl hcongr]
  have hpart :
      ∑ I ∈ U.powerset, 2 ^ (n - #I - k) * (n - #I).stirlingSecond k =
        ∑ j ∈ Finset.range (n + 1),
          ∑ I ∈ U.powersetCard j, 2 ^ (n - #I - k) * (n - #I).stirlingSecond k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := U.powerset) (t := Finset.range (n + 1))
      (g := Finset.card) (f := fun I ↦ 2 ^ (n - #I - k) * (n - #I).stirlingSecond k)]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext I
      simp [Finset.mem_powersetCard]
    · intro I hI
      exact Finset.mem_range.mpr (by have := Finset.card_le_card (Finset.mem_powerset.mp hI); omega)
  have hinner : ∀ j ∈ Finset.range (n + 1),
      ∑ I ∈ U.powersetCard j, 2 ^ (n - #I - k) * (n - #I).stirlingSecond k =
        2 ^ (n - j - k) * n.choose (n - j) * (n - j).stirlingSecond k := by
    intro j hj
    have hconst : ∀ I ∈ U.powersetCard j,
        2 ^ (n - #I - k) * (n - #I).stirlingSecond k =
          2 ^ (n - j - k) * (n - j).stirlingSecond k := by
      intro I hI
      rw [(Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      hU_card, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    ring
  rw [hpart, Finset.sum_congr rfl hinner]
  exact Finset.sum_range_reflect
    (fun i ↦ 2 ^ (i - k) * n.choose i * i.stirlingSecond k) (n + 1)

/-- Zaslavsky's binomial expansion of the type B Stirling numbers of the second kind over
`Finset.Icc k n`:
$S_B(n, k) = \sum_{i=k}^{n} 2^{i - k} \binom{n}{i} S(i, k)$. -/
theorem stirlingSecondB_eq_sum_Icc_choose_stirlingSecond (n k : ℕ) :
    Nat.stirlingSecondB n k =
      ∑ i ∈ Finset.Icc k n, 2 ^ (i - k) * n.choose i * i.stirlingSecond k := by
  by_cases hkn : k ≤ n
  · rw [stirlingSecondB_eq_sum_range_choose_stirlingSecond]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
    · intro i hi hnot
      have hik : i < k := by
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Finset.mem_Icc, not_and_or] at hnot
        omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hik, mul_zero]
  · have hlt : n < k := by omega
    rw [Nat.stirlingSecondB_eq_zero_of_lt hlt, Finset.Icc_eq_empty hkn, Finset.sum_empty]

end Nat
