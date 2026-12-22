module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.GroupTheory.Perm.Option
import TauCeti.Order.Partition.Finpartition

/-!
# Twelvefold Way: Surjections, Set Partitions, Bell Numbers, and Permutation Orbits

This module connects Stirling numbers of both kinds and Bell numbers to the enumeration of finite
set partitions, surjective maps between finite types, and permutations stratified by orbit count.

## Main declarations

- `Finpartition.card_filter_card_parts_eq`, `Finpartition.card_finpartition_eq_sum_stirlingSecond`,
  `Finpartition.card_finpartition`, `Nat.bell_eq_sum_stirlingSecond`: $k$-block and total counts of
  `Finpartition s`.
- `Finset.card_filter_surjective`, `Fintype.card_surjective`, `Nat.card_surjective`,
  `Nat.factorial_mul_stirlingSecond_eq_alternating_sum`: surjection enumeration and alternating sum.
- `Equiv.Perm.natCard_orbitCount_eq`, `Equiv.Perm.card_filter_orbitCount_eq`,
  `Equiv.Perm.sum_X_pow_orbitCount`, `Equiv.Perm.finsum_X_pow_orbitCount`: orbit-count enumeration
  of finite permutations and rising Pochhammer generating polynomial.
- `Finpartition.card_surjective_finpartition_orbitCount_fin_three`: non-vacuity witness on `Fin 3`.

## References

* Ken Joffaniel M. Gonzales, Roberto B. Corcino, Richell O. Celeste, *Rook theoretic proofs of
  some identities related to Spivey's Bell number formula*, arXiv:1410.0742 (2014) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset
open Polynomial

/-! ### Finite set partitions, Stirling numbers of the second kind, and Bell numbers -/

namespace Finpartition
section SetPartitions
variable {α : Type*} [DecidableEq α]

@[simps]
private def adjoinElem {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) (C : Finset α)
    (hC : C ∈ Q.parts) : Finpartition (insert a s) where
  parts := insert (insert a C) (Q.parts.erase C)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨Q.disjoint.subset (Finset.coe_subset.2 (Finset.erase_subset C Q.parts)), fun D hD _ ↦
      ?_⟩
    obtain ⟨hDC, hDQ⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hD)
    exact Finset.disjoint_insert_left.2 ⟨fun ha' ↦ ha (Q.le hDQ ha'), Q.disjoint hC hDQ hDC.symm⟩
  sup_parts := calc
    (insert (insert a C) (Q.parts.erase C)).sup id
        = insert a C ⊔ (Q.parts.erase C).sup id := Finset.sup_insert
    _ = insert a (C ⊔ (Q.parts.erase C).sup id) := Finset.insert_union a C _
    _ = insert a ((insert C (Q.parts.erase C)).sup id) := by rw [Finset.sup_insert]; rfl
    _ = insert a s := by rw [Finset.insert_erase hC, Q.sup_parts]
  bot_notMem := by
    rw [Finset.mem_insert]; rintro (h | h)
    exacts [(Finset.insert_nonempty a C).ne_empty h.symm, Q.bot_notMem (Finset.mem_of_mem_erase h)]

private lemma card_parts_adjoinElem {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) : #(adjoinElem ha Q C hC).parts = #Q.parts := by
  have hnotMem : insert a C ∉ Q.parts.erase C := fun h ↦
    ha (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a C))
  rw [adjoinElem_parts, Finset.card_insert_of_notMem hnotMem, Finset.card_erase_add_one hC]

private lemma part_adjoinElem_self {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) : (adjoinElem ha Q C hC).part a = insert a C :=
  part_eq_of_mem _ (by rw [adjoinElem_parts]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self a C)

private lemma restrict_adjoinElem {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    (adjoinElem ha Q C hC).restrict (Finset.subset_insert a s) = Q := by
  ext B; rw [parts_restrict, adjoinElem_parts, Finset.image_insert]
  have hC_inter : insert a C ⊓ s = C := Finset.ext fun x ↦ by
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxs⟩ ↦ hx.resolve_left (fun hxa ↦ ha (hxa ▸ hxs)),
      fun hxC ↦ ⟨Or.inr hxC, Q.le hC hxC⟩⟩
  have herase_img : (Q.parts.erase C).image (· ⊓ s) = Q.parts.erase C :=
    (Finset.image_congr fun D hD ↦
      Finset.inter_eq_left.2 (Q.le (Finset.mem_of_mem_erase hD))).trans Finset.image_id
  rw [hC_inter, herase_img, Finset.insert_erase hC, Finset.erase_eq_of_notMem Q.bot_notMem]

private lemma parts_restrict_subset_insert {s : Finset α} {a : α}
    (P : Finpartition (insert a s)) (hPne : P.part a ≠ {a}) :
    (P.restrict (Finset.subset_insert a s)).parts =
      insert (P.part a ∩ s) (P.parts.erase (P.part a)) := by
  have ha_part : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s)
  have hPa_mem : P.part a ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self a s)
  have hC_ne : P.part a ∩ s ≠ ∅ := fun hC0 ↦ hPne <| Finset.ext fun x ↦ by
    simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ (Finset.mem_insert.1 (P.part_subset a hx)).resolve_right fun hxs ↦
      Finset.notMem_empty x (hC0 ▸ Finset.mem_inter.2 ⟨hx, hxs⟩), fun hxa ↦ hxa ▸ ha_part⟩
  have hsubD : ∀ {D : Finset α}, D ∈ P.parts → D ≠ P.part a → D ⊆ s := fun hD hDne x hx ↦
    (Finset.mem_insert.1 (P.le hD hx)).resolve_left fun hxa ↦
      hDne (P.eq_of_mem_parts hD hPa_mem (hxa ▸ hx) ha_part)
  ext B
  simp only [parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty,
    Finset.mem_insert]
  refine ⟨fun ⟨_, D, hD, hDB⟩ ↦ ?_, fun hB ↦ ?_⟩
  · subst hDB; rcases eq_or_ne D (P.part a) with rfl | hDne
    · exact Or.inl rfl
    · change D ∩ s = P.part a ∩ s ∨ D ∩ s ≠ P.part a ∧ D ∩ s ∈ P.parts
      rw [Finset.inter_eq_left.2 (hsubD hD hDne)]; exact Or.inr ⟨hDne, hD⟩
  · rcases hB with rfl | ⟨hBne, hB⟩
    exacts [⟨hC_ne, P.part a, hPa_mem, rfl⟩,
      ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hsubD hB hBne)⟩]

private lemma card_filter_part_eq_insert {s t : Finset α} {a : α} (ha : a ∉ s) (ht : t ⊆ s)
    (p : ℕ → Prop) [DecidablePred p] :
    #{P : Finpartition (insert a s) | p #P.parts ∧ P.part a = insert a t} =
      #{Q : Finpartition (s \ t) | p (#Q.parts + 1)} := by
  symm
  have hdisj : Disjoint (s \ t) (insert a t) :=
    Finset.disjoint_insert_right.2 ⟨fun h ↦ ha (Finset.sdiff_subset h), Finset.sdiff_disjoint⟩
  have hsup : (s \ t) ⊔ insert a t = insert a s := by
    rw [Finset.union_insert, Finset.sdiff_union_of_subset ht]
  have hsub : s \ t ≤ insert a s := Finset.sdiff_subset.trans (Finset.subset_insert a s)
  let extT : Finpartition (s \ t) → Finpartition (insert a s) := fun Q ↦
    Q.extend (Finset.insert_nonempty a t).ne_empty hdisj hsup
  refine Finset.card_bij (fun Q _ ↦ extT Q) (fun Q hQ ↦ ?_)
    (fun Q₁ _ Q₂ _ hEq ↦ (restrict_extend Q₁ _ hdisj hsup).symm.trans
      ((congrArg (fun P ↦ P.restrict hsub) hEq).trans (restrict_extend Q₂ _ hdisj hsup)))
    fun P hP ↦ ?_
  · have hcard : #(extT Q).parts = #Q.parts + 1 := card_extend Q (insert a t) (insert a s)
    have hpart : (extT Q).part a = insert a t :=
      part_eq_of_mem _ (by rw [extend_parts]; exact Finset.mem_insert_self _ _)
        (Finset.mem_insert_self a t)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hcard, hpart, and_true] using hQ
  · obtain ⟨hpP, hPa⟩ := (Finset.mem_filter.1 hP).2
    have hPa_mem : insert a t ∈ P.parts := hPa ▸ P.part_mem.2 (Finset.mem_insert_self a s)
    have hDst : ∀ {D : Finset α}, D ∈ P.parts → D ≠ insert a t → D ⊆ s \ t := fun hD hDne x hxD ↦ by
      have hxnot : x ∉ insert a t := Finset.disjoint_left.1 (P.disjoint hD hPa_mem hDne) hxD
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_insert.1 (P.le hD hxD)).resolve_left
        (fun h ↦ hxnot (h ▸ Finset.mem_insert_self a t)),
        fun h ↦ hxnot (Finset.mem_insert_of_mem h)⟩
    have hQparts : (P.restrict hsub).parts = P.parts.erase (insert a t) := Finset.ext fun B ↦ by
      simp only [parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty]
      refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hDst hB hBne)⟩⟩
      rintro ⟨hBne, D, hD, rfl⟩; rcases eq_or_ne D (insert a t) with rfl | hDne
      · refine absurd (Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_) hBne
        rcases Finset.mem_insert.1 (Finset.mem_inter.1 hx).1 with rfl | hxt
        exacts [ha (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).1,
          (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).2 hxt]
      · change D ∩ (s \ t) ≠ insert a t ∧ D ∩ (s \ t) ∈ P.parts
        rw [Finset.inter_eq_left.2 (hDst hD hDne)]; exact ⟨hDne, hD⟩
    refine ⟨P.restrict hsub, ?_,
      Finpartition.ext (by simp only [extT, extend_parts, hQparts, Finset.insert_erase hPa_mem])⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQparts,
      Finset.card_erase_add_one hPa_mem, hpP]

/-- The number of finite set partitions of `s` into `k` nonempty blocks equals the Stirling number
of the second kind `(#s).stirlingSecond k`. -/
theorem card_filter_card_parts_eq (s : Finset α) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k} = (#s).stirlingSecond k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    cases k with
    | zero =>
      rw [(by ext P; simp : ({P : Finpartition (∅ : Finset α) | #P.parts = 0} : Finset _) =
          Finset.univ), Finset.card_univ, Fintype.card_unique, Finset.card_empty,
        Nat.stirlingSecond_zero]
    | succ k =>
      rw [(by ext P; simp [parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)] :
          ({P : Finpartition (∅ : Finset α) | #P.parts = k + 1} : Finset _) = ∅),
        Finset.card_empty, Finset.card_empty, Nat.stirlingSecond_zero_succ]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun P _ ↦ (P.parts_nonempty (Finset.insert_nonempty a s).ne_empty).ne_empty ∘
        Finset.card_eq_zero.1
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      set F : Finset (Finpartition (insert a s)) := {P | #P.parts = k + 1}
      rw [← Finset.card_filter_add_card_filter_not (s := F) (fun P ↦ P.part a = {a})]
      have hsing : #{P ∈ F | P.part a = {a}} = (#s).stirlingSecond k := by
        have hf : F.filter (fun P ↦ P.part a = {a}) =
            ({P : Finpartition (insert a s) | #P.parts = k + 1 ∧ P.part a = insert a ∅} :
              Finset _) := by ext P; simp [F]
        rw [hf, card_filter_part_eq_insert ha (Finset.empty_subset s) (· = k + 1),
          Finset.sdiff_empty]
        simpa using ih k
      have hnonsing : #{P ∈ F | ¬P.part a = {a}} = (k + 1) * (#s).stirlingSecond (k + 1) := by
        let S₀ : Finset (Finpartition s) := {Q | #Q.parts = k + 1}
        have hsigma_card : #(S₀.sigma fun Q ↦ Q.parts) = (k + 1) * (#s).stirlingSecond (k + 1) := by
          rw [Finset.card_sigma, Finset.sum_congr rfl fun Q hQ ↦ (Finset.mem_filter.1 hQ).2,
            Finset.sum_const, smul_eq_mul, ih (k + 1), mul_comm]
        rw [← hsigma_card]; symm
        refine Finset.card_bij (fun p hp ↦ adjoinElem ha p.1 p.2 (Finset.mem_sigma.1 hp).2) ?_ ?_ ?_
        · intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.1 hp
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(card_parts_adjoinElem ha p.1 p.2 hp2).trans (Finset.mem_filter.1 hp1).2, ?_⟩
          rw [part_adjoinElem_self ha p.1 p.2 hp2]
          obtain ⟨x, hxC⟩ := p.1.nonempty_of_mem_parts hp2
          exact fun heq ↦ ha (Finset.mem_singleton.1 (heq ▸ Finset.mem_insert_of_mem hxC) ▸
            p.1.le hp2 hxC)
        · intro p₁ hp₁ p₂ hp₂ hEq
          obtain ⟨_, hc₁⟩ := Finset.mem_sigma.1 hp₁; obtain ⟨_, hc₂⟩ := Finset.mem_sigma.1 hp₂
          have hQ : p₁.1 = p₂.1 := (restrict_adjoinElem ha p₁.1 p₁.2 hc₁).symm.trans
            ((congrArg (fun P ↦ P.restrict (Finset.subset_insert a s)) hEq).trans
              (restrict_adjoinElem ha p₂.1 p₂.2 hc₂))
          have hC : p₁.2 = p₂.2 := by
            have hp_part := congrArg (fun P ↦ (P.part a).erase a) hEq
            have ha₁ : a ∉ p₁.2 := fun h ↦ ha (p₁.1.le hc₁ h)
            have ha₂ : a ∉ p₂.2 := fun h ↦ ha (p₂.1.le hc₂ h)
            simpa [part_adjoinElem_self, Finset.erase_insert ha₁, Finset.erase_insert ha₂]
              using hp_part
          exact Sigma.ext hQ (heq_of_eq hC)
        · intro P hP
          have hPcard : #P.parts = k + 1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hP).1).2
          have hPne : P.part a ≠ {a} := (Finset.mem_filter.1 hP).2
          let Q := P.restrict (Finset.subset_insert a s); let C := P.part a ∩ s
          have ha_part : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s)
          have hPa_mem : P.part a ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self a s)
          have hC_ins : insert a C = P.part a := Finset.ext fun x ↦ by
            simp only [C, Finset.mem_insert, Finset.mem_inter]
            exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [ha_part, hx],
              fun hx ↦ (Finset.mem_insert.1 (P.part_subset a hx)).imp id fun hxs ↦ ⟨hx, hxs⟩⟩
          have hQ_parts : Q.parts = insert C (P.parts.erase (P.part a)) :=
            parts_restrict_subset_insert P hPne
          have hC_mem : C ∈ Q.parts := hQ_parts ▸ Finset.mem_insert_self C _
          have hC_notMem : C ∉ P.parts.erase (P.part a) := fun hCm ↦ by
            obtain ⟨hC_ne_Pa, hC_in_P⟩ := Finset.mem_erase.1 hCm
            obtain ⟨x, hxC⟩ := Q.nonempty_of_mem_parts hC_mem
            exact hC_ne_Pa (P.eq_of_mem_parts hC_in_P hPa_mem hxC (Finset.inter_subset_left hxC))
          have hQcard : #Q.parts = k + 1 := by
            rw [hQ_parts, Finset.card_insert_of_notMem hC_notMem,
              Finset.card_erase_add_one hPa_mem, hPcard]
          exact ⟨⟨Q, C⟩, Finset.mem_sigma.2 ⟨by simp [S₀, hQcard], hC_mem⟩, Finpartition.ext <| by
            rw [adjoinElem_parts, hC_ins, hQ_parts, Finset.erase_insert hC_notMem,
              Finset.insert_erase hPa_mem]⟩
      rw [hsing, hnonsing, add_comm]

/-- The total number of finite set partitions of `s` equals the row sum
$\sum_{k=0}^{|s|} \genfrac{\{}{\}}{0pt}{}{|s|}{k}$ of Stirling numbers of the second kind. -/
theorem card_finpartition_eq_sum_stirlingSecond (s : Finset α) :
    Fintype.card (Finpartition s) = ∑ k ∈ Finset.range (#s + 1), (#s).stirlingSecond k := by
  rw [← Finset.card_univ]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)), #P.parts ∈ Finset.range (#s + 1) :=
    fun P _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k _ ↦ card_filter_card_parts_eq s k

private lemma card_finpartition_aux :
    ∀ (n : ℕ) (s : Finset α), #s = n → Fintype.card (Finpartition s) = n.bell := by
  intro n; refine Nat.strong_induction_on n fun n ih s hs ↦ ?_
  cases n with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hs
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    rw [Fintype.card_unique, Nat.bell_zero]
  | succ n =>
    obtain ⟨a, ha_mem⟩ := Finset.card_pos.1 (by omega : 0 < #s)
    set s' := s.erase a with hs'_def
    have ha : a ∉ s' := Finset.notMem_erase a s
    have hs' : #s' = n := by have h := Finset.card_erase_add_one ha_mem; rw [← hs'_def] at h; omega
    rw [← Finset.insert_erase ha_mem, ← hs'_def, ← Finset.card_univ]
    have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (insert a s'))),
        P.part a \ {a} ∈ s'.powerset := fun P _ ↦ Finset.mem_powerset.2 fun x hx ↦
      (Finset.mem_insert.1 (P.part_subset a (Finset.mem_sdiff.1 hx).1)).resolve_left
        (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hx).2)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ t ∈ s'.powerset,
        #{P : Finpartition (insert a s') | P.part a \ {a} = t} = (n - #t).bell := by
      intro t ht; rw [Finset.mem_powerset] at ht
      have hat : a ∉ t := fun h ↦ ha (ht h)
      have heq_f : Finset.univ.filter (fun P : Finpartition (insert a s') ↦ P.part a \ {a} = t) =
          Finset.univ.filter (fun P : Finpartition (insert a s') ↦
            True ∧ P.part a = insert a t) := Finset.ext fun P ↦ by
        have haP : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s')
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [← h]; ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun hx ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hx, hxa⟩,
            by rintro (rfl | ⟨hx, _⟩); exacts [haP, hx]⟩
        · rw [h]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa,
            fun hxt ↦ ⟨Or.inr hxt, fun hxa ↦ hat (hxa ▸ hxt)⟩⟩
      have hcard_st : #(s' \ t) = n - #t := by rw [Finset.card_sdiff_of_subset ht, hs']
      rw [heq_f, card_filter_part_eq_insert ha ht (fun _ ↦ True),
        Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_univ,
        ih (n - #t) (by omega) (s' \ t) hcard_st]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_powerset_apply_card (f := fun i ↦ (n - i).bell),
      hs', Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp

/-- The number of finite set partitions of `s` equals the Bell number `(#s).bell`. -/
theorem card_finpartition (s : Finset α) : Fintype.card (Finpartition s) = (#s).bell :=
  card_finpartition_aux (#s) s rfl

end SetPartitions
end Finpartition

/-- The $n$-th Bell number equals the row sum $\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}$ of
Stirling numbers of the second kind. -/
theorem Nat.bell_eq_sum_stirlingSecond (n : ℕ) :
    n.bell = ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k := by
  have h1 := Finpartition.card_finpartition (Finset.univ : Finset (Fin n))
  have h2 := Finpartition.card_finpartition_eq_sum_stirlingSecond (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2; exact h1.symm.trans h2

/-! ### Surjection enumeration and alternating binomial sum formula -/

section Surjections

@[simps]
private def fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Surjective f) : Finpartition (Finset.univ : Finset α) where
  parts := Finset.univ.image fun b : β ↦ Finset.univ.filter (fun x ↦ f x = b)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun C₁ hC₁ C₂ hC₂ hne ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      hne (by rw [((Finset.mem_filter.1 hx₁).2).symm.trans (Finset.mem_filter.1 hx₂).2])
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ,
      Finset.mem_filter, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨f x, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨b, -, hemp⟩; obtain ⟨x, rfl⟩ := hf b
    exact Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ x, (rfl : f x = f x)⟩) hemp

private noncomputable def surjectiveEquivSigmaFinpartition {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] :
    (Σ P : {P : Finpartition (Finset.univ : Finset α) // #P.parts = Fintype.card β},
      (P.val.parts ≃ β)) ≃ {f : α → β // Function.Surjective f} := by
  refine Equiv.ofBijective (fun p ↦
    ⟨fun x ↦ p.2 ⟨p.1.val.part x, p.1.val.part_mem.2 (Finset.mem_univ x)⟩, fun b ↦ ?_⟩) ⟨?_, ?_⟩
  · let C := p.2.symm b; obtain ⟨x, hx⟩ := p.1.val.nonempty_of_mem_parts C.property
    refine ⟨x, ?_⟩; dsimp only
    have hpart : (⟨p.1.val.part x, p.1.val.part_mem.2 (Finset.mem_univ x)⟩ : p.1.val.parts) = C :=
      Subtype.ext (p.1.val.part_eq_of_mem C.property hx)
    rw [hpart, Equiv.apply_symm_apply]
  · rintro ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ hEq
    have hfeq := congrFun (congrArg Subtype.val hEq)
    have hP : p₁ = p₂ := Subtype.ext <| Finpartition.ext_of_part fun a _ ↦ Finset.ext fun y ↦ by
      rw [p₁.val.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ a),
        p₂.val.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ a)]
      exact ⟨fun hp ↦ congrArg Subtype.val <| e₂.injective <|
          (hfeq y).symm.trans ((congrArg e₁ (Subtype.ext hp)).trans (hfeq a)),
        fun hp ↦ congrArg Subtype.val <| e₁.injective <|
          (hfeq y).trans ((congrArg e₂ (Subtype.ext hp)).trans (hfeq a).symm)⟩
    subst hP; refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun C ↦ ?_))
    obtain ⟨x, hx⟩ := p₁.val.nonempty_of_mem_parts C.property
    have hC : (⟨p₁.val.part x, p₁.val.part_mem.2 (Finset.mem_univ x)⟩ : p₁.val.parts) = C :=
      Subtype.ext (p₁.val.part_eq_of_mem C.property hx)
    simpa [hC] using hfeq x
  · rintro ⟨f, hf⟩
    let P := fiberFinpartition f hf
    let fib : β → Finset α := fun b ↦ Finset.univ.filter (fun x ↦ f x = b)
    have hinj : Function.Injective fib := fun b₁ b₂ h ↦ by
      obtain ⟨x, rfl⟩ := hf b₁
      have hx : x ∈ fib b₂ := h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩
      exact (Finset.mem_filter.1 hx).2
    have hPcard : #P.parts = Fintype.card β := by
      rw [fiberFinpartition_parts, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    let g : β → P.parts := fun b ↦
      ⟨fib b, by rw [fiberFinpartition_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    have hg_bij : Function.Bijective g := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨C, hC⟩ ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (fiberFinpartition_parts f hf ▸ hC)
        exact ⟨b, rfl⟩⟩
    refine ⟨⟨⟨P, hPcard⟩, (Equiv.ofBijective g hg_bij).symm⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = g (f x) :=
      Subtype.ext (P.part_eq_of_mem (g (f x)).property (Finset.mem_filter.2 ⟨Finset.mem_univ x,
        rfl⟩))
    dsimp only; rw [hpart]; exact (Equiv.ofBijective g hg_bij).symm_apply_apply (f x)

/-- The number of surjective functions `f : α → β` between finite types equals
`(Fintype.card β).factorial * (Fintype.card α).stirlingSecond (Fintype.card β)`. -/
theorem Finset.card_filter_surjective {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] : #{f : α → β | Function.Surjective f} =
      (Fintype.card β).factorial * (Fintype.card α).stirlingSecond (Fintype.card β) := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr surjectiveEquivSigmaFinpartition,
    Fintype.card_sigma]
  have hfib : ∀ P : {P : Finpartition (Finset.univ : Finset α) // #P.parts = Fintype.card β},
      Fintype.card (P.val.parts ≃ β) = (Fintype.card β).factorial := fun P ↦ by
    have hcard : Fintype.card P.val.parts = Fintype.card β :=
      (Fintype.card_coe P.val.parts).trans P.property
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), hcard]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype,
    Finpartition.card_filter_card_parts_eq, Finset.card_univ, mul_comm]

/-- The cardinality of the subtype of surjective maps `f : α → β` between finite types equals
`(Fintype.card β).factorial * (Fintype.card α).stirlingSecond (Fintype.card β)`. -/
theorem Fintype.card_surjective {α β : Type*} [Fintype α] [Fintype β]
    [Fintype {f : α → β // Function.Surjective f}] :
    Fintype.card {f : α → β // Function.Surjective f} =
      (Fintype.card β).factorial * (Fintype.card α).stirlingSecond (Fintype.card β) := by
  classical
  have hinst : ‹Fintype {f : α → β // Function.Surjective f}› = Subtype.fintype _ :=
    Subsingleton.elim _ _
  rw [hinst, Fintype.card_subtype, Finset.card_filter_surjective]

/-- For finite types `α` and `β`, `Nat.card` of the subtype of surjective maps `f : α → β` equals
`(Nat.card β).factorial * (Nat.card α).stirlingSecond (Nat.card β)`. -/
theorem Nat.card_surjective {α β : Type*} [Finite α] [Finite β] :
    Nat.card {f : α → β // Function.Surjective f} =
      (Nat.card β).factorial * (Nat.card α).stirlingSecond (Nat.card β) := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  simp only [Nat.card_eq_fintype_card, Fintype.card_surjective]

end Surjections

namespace Nat

private lemma alternating_sum_choose_mul_choose {k r : ℕ} (hrk : r ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose r : ℤ) =
      if r = k then 1 else 0 := by
  rw [(by omega : k + 1 = r + (k - r + 1)), Finset.sum_range_add]
  have hlow : ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose r : ℤ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj), Nat.cast_zero, mul_zero]
  rw [hlow, zero_add]
  have hrewrite :
      ∑ i ∈ Finset.range (k - r + 1),
          (-1 : ℤ) ^ (k - (r + i)) * (k.choose (r + i) : ℤ) * ((r + i).choose r : ℤ) =
        (k.choose r : ℤ) * ∑ i ∈ Finset.range (k - r + 1),
          (1 : ℤ) ^ i * (-1 : ℤ) ^ (k - r - i) * ((k - r).choose i : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcm : k.choose (r + i) * (r + i).choose r = k.choose r * (k - r).choose i := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right r i) (n := k)
    rw [(by omega : k - (r + i) = k - r - i), mul_assoc, ← Nat.cast_mul, hcm, Nat.cast_mul,
      one_pow, one_mul]; ring
  rw [hrewrite, ← add_pow (1 : ℤ) (-1 : ℤ) (k - r)]
  rcases eq_or_ne r k with rfl | hrne
  · simp
  · simp [hrne, zero_pow (by omega : k - r ≠ 0)]

/-- Alternating binomial sum formula
$k! \genfrac{\{}{\}}{0pt}{}{n}{k} = \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} j^n$ for all
$n, k \in \mathbb{N}$. -/
theorem factorial_mul_stirlingSecond_eq_alternating_sum (n k : ℕ) :
    ((k.factorial * Nat.stirlingSecond n k : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n := by
  have hj_pow : ∀ j ∈ Finset.range (k + 1), (j : ℤ) ^ n =
      ∑ r ∈ Finset.range (k + 1),
        ((r.factorial * Nat.stirlingSecond n r : ℕ) : ℤ) * (j.choose r : ℤ) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hbase : (j : ℤ) ^ n = ∑ r ∈ Finset.range (n + 1),
        ((r.factorial * Nat.stirlingSecond n r : ℕ) : ℤ) * (j.choose r : ℤ) := by
      have hp := congrArg (Nat.cast (R := ℤ)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j n)
      simp only [Nat.cast_pow, Nat.cast_sum, Nat.descFactorial_eq_factorial_mul_choose] at hp
      exact hp.trans (Finset.sum_congr rfl fun r _ ↦ by push_cast; ring)
    rw [hbase]; rcases le_total n k with hnk | hkn
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hrn ↦ ?_
      have hnr : n < r := by simp only [Finset.mem_range, not_lt] at hrn; omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hnr]
    · symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hrk ↦ ?_
      have hjr : j < r := by simp only [Finset.mem_range, not_lt] at hrk; omega
      simp [Nat.choose_eq_zero_of_lt hjr]
  symm; calc
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n
        = ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) *
            ∑ r ∈ Finset.range (k + 1),
              ((r.factorial * Nat.stirlingSecond n r : ℕ) : ℤ) * (j.choose r : ℤ) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hj_pow j hj]
    _ = ∑ r ∈ Finset.range (k + 1), ((r.factorial * Nat.stirlingSecond n r : ℕ) : ℤ) *
          ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose r : ℤ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ r ∈ Finset.range (k + 1),
          ((r.factorial * Nat.stirlingSecond n r : ℕ) : ℤ) * (if r = k then 1 else 0) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [alternating_sum_choose_mul_choose (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))]
    _ = ((k.factorial * Nat.stirlingSecond n k : ℕ) : ℤ) := by simp [Finset.sum_ite_eq']

end Nat

/-! ### Cycle enumeration of finite permutations and rising Pochhammer generating polynomial -/

namespace Equiv.Perm

private lemma orbitCount_optionCongr {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    TauCeti.orbitCount σ.optionCongr = TauCeti.orbitCount σ + 1 :=
  (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Option.some) (p := none)
    (Option.some_injective α) (fun _ ↦ Option.some_ne_none _)
    (fun _ hy ↦ by obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hy; exact ⟨x, rfl⟩)
    (fun _ ↦ rfl)).symm

private lemma orbitCount_decomposeOption_symm_none {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    TauCeti.orbitCount (Equiv.Perm.decomposeOption.symm (none, σ)) =
      TauCeti.orbitCount σ + 1 := by
  rw [Equiv.Perm.decomposeOption_symm_apply]; dsimp only
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, orbitCount_optionCongr]

private lemma orbitCount_decomposeOption_symm_some {α : Type*} [Finite α] [DecidableEq α]
    (y : α) (σ : Equiv.Perm α) :
    TauCeti.orbitCount (Equiv.Perm.decomposeOption.symm (some y, σ)) = TauCeti.orbitCount σ := by
  rw [Equiv.Perm.decomposeOption_symm_apply]; dsimp only
  have hmul : TauCeti.orbitCount (Equiv.swap none (some y) * σ.optionCongr) =
      TauCeti.orbitCount (σ.optionCongr * Equiv.swap (some y) none) := by
    rw [TauCeti.orbitCount_mul_comm, Equiv.swap_comm]
  have hstep := TauCeti.orbitCount_mul_swap_add_one (τ := σ.optionCongr) (p := none)
    (a := some y) rfl (Option.some_ne_none y)
  have hopt := orbitCount_optionCongr σ; omega

private lemma card_filter_orbitCount_fin :
    ∀ (n k : ℕ), #{σ : Equiv.Perm (Fin n) | TauCeti.orbitCount σ = k} = n.stirlingFirst k
  | 0, 0 => by
    rw [(by ext σ; simp [Subsingleton.elim σ 1] :
        ({σ : Equiv.Perm (Fin 0) | TauCeti.orbitCount σ = 0} : Finset _) = Finset.univ),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero,
      Nat.stirlingFirst_zero]
  | 0, k + 1 => by
    rw [(by ext σ; simp [Subsingleton.elim σ 1] :
        ({σ : Equiv.Perm (Fin 0) | TauCeti.orbitCount σ = k + 1} : Finset _) = ∅),
      Finset.card_empty, Nat.stirlingFirst_zero_succ]
  | n + 1, k => by
    let ePerm : Option (Fin n) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
      Equiv.Perm.decomposeOption.symm.trans (Equiv.permCongr finSuccEquivLast.symm)
    have hnone_orb (σ₀ : Equiv.Perm (Fin n)) : TauCeti.orbitCount (ePerm (none, σ₀)) =
        TauCeti.orbitCount σ₀ + 1 := by
      simp only [ePerm, Equiv.trans_apply, Equiv.orbitCount_permCongr,
        orbitCount_decomposeOption_symm_none]
    have hsome_orb (y : Fin n) (σ₀ : Equiv.Perm (Fin n)) : TauCeti.orbitCount (ePerm (some y, σ₀)) =
        TauCeti.orbitCount σ₀ := by
      simp only [ePerm, Equiv.trans_apply, Equiv.orbitCount_permCongr,
        orbitCount_decomposeOption_symm_some]
    have hequiv : {σ₀ : Equiv.Perm (Fin n) // TauCeti.orbitCount σ₀ + 1 = k} ⊕
          (Fin n × {σ₀ : Equiv.Perm (Fin n) // TauCeti.orbitCount σ₀ = k}) ≃
        {σ : Equiv.Perm (Fin (n + 1)) // TauCeti.orbitCount σ = k} := by
      refine Equiv.ofBijective (Sum.elim (fun ⟨σ₀, h⟩ ↦ ⟨ePerm (none, σ₀), by rw [hnone_orb, h]⟩)
        (fun ⟨y, ⟨σ₀, h⟩⟩ ↦ ⟨ePerm (some y, σ₀), by rw [hsome_orb, h]⟩)) ⟨?_, ?_⟩
      · rintro (⟨σ₁, _⟩ | ⟨y₁, ⟨σ₁, _⟩⟩) (⟨σ₂, _⟩ | ⟨y₂, ⟨σ₂, _⟩⟩) hEq <;>
          have hp := ePerm.injective (congrArg Subtype.val hEq)
        · exact congrArg Sum.inl (Subtype.ext (Prod.mk.inj hp).2)
        · exact absurd (Prod.mk.inj hp).1 (Option.some_ne_none y₂).symm
        · exact absurd (Prod.mk.inj hp).1 (Option.some_ne_none y₁)
        · exact congrArg Sum.inr (Prod.ext (Option.some.inj (Prod.mk.inj hp).1)
            (Subtype.ext (Prod.mk.inj hp).2))
      · rintro ⟨σ, hσ⟩; rcases h : ePerm.symm σ with ⟨_ | y, σ₀⟩
        · have heq : ePerm (none, σ₀) = σ := by rw [← h, ePerm.apply_symm_apply]
          exact ⟨Sum.inl ⟨σ₀, by rwa [← hnone_orb, heq]⟩, Subtype.ext heq⟩
        · have heq : ePerm (some y, σ₀) = σ := by rw [← h, ePerm.apply_symm_apply]
          exact ⟨Sum.inr ⟨y, ⟨σ₀, by rwa [← hsome_orb y, heq]⟩⟩, Subtype.ext heq⟩
    rw [← Fintype.card_subtype, ← Fintype.card_congr hequiv, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_subtype, Fintype.card_subtype,
      card_filter_orbitCount_fin n k]
    cases k with
    | zero =>
      rw [(by ext σ₀; simp : Finset.univ.filter
          (fun σ₀ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ₀ + 1 = 0) = ∅),
        Finset.card_empty, zero_add]
      cases n <;> simp [Nat.stirlingFirst_succ_zero]
    | succ k' =>
      rw [(by ext σ₀; simp : Finset.univ.filter
          (fun σ₀ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ₀ + 1 = k' + 1) =
        Finset.univ.filter (fun σ₀ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ₀ = k')),
        card_filter_orbitCount_fin n k', Nat.stirlingFirst_succ_succ, add_comm]

/-- For a finite type `α`, the number of permutations `σ : Equiv.Perm α` with `k` orbits (disjoint
cycles including fixed points) equals the unsigned Stirling number of the first kind
`(Fintype.card α).stirlingFirst k`. -/
theorem card_filter_orbitCount_eq {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    #{σ : Equiv.Perm α | TauCeti.orbitCount σ = k} = (Fintype.card α).stirlingFirst k := by
  obtain ⟨e⟩ := Fintype.truncEquivFin α
  rw [← card_filter_orbitCount_fin (Fintype.card α) k]
  refine Finset.card_bij (fun σ _ ↦ e.permCongr σ)
    (fun σ hσ ↦ by simpa [Equiv.orbitCount_permCongr] using hσ)
    (fun _ _ _ _ h ↦ (Equiv.permCongr e).injective h) fun τ hτ ↦
      ⟨(Equiv.permCongr e).symm τ, ?_, (Equiv.permCongr e).apply_symm_apply τ⟩
  have horb : TauCeti.orbitCount ((Equiv.permCongr e).symm τ) = TauCeti.orbitCount τ := by simp
  simpa [horb] using hτ

/-- For any finite type `α`, `Nat.card` of the subtype of permutations `σ : Equiv.Perm α` with `k`
orbits equals `(Nat.card α).stirlingFirst k`. -/
theorem natCard_orbitCount_eq {α : Type*} [Finite α] (k : ℕ) :
    Nat.card {σ : Equiv.Perm α // TauCeti.orbitCount σ = k} = (Nat.card α).stirlingFirst k := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_orbitCount_eq]

/-- Over any semiring `S`, the cycle-counting generating polynomial
$\sum_{\sigma \in \mathfrak{S}(\alpha)} X^{c(\sigma)}$ in `S[X]` equals the rising Pochhammer
polynomial `ascPochhammer S (Fintype.card α)`. -/
theorem sum_X_pow_orbitCount {α : Type*} [Fintype α] [Fintype (Equiv.Perm α)]
    (S : Type*) [Semiring S] :
    ∑ σ : Equiv.Perm α, (Polynomial.X : S[X]) ^ TauCeti.orbitCount σ =
      ascPochhammer S (Fintype.card α) := by
  classical
  have hinst : ‹Fintype (Equiv.Perm α)› = Equiv.instFintype := Subsingleton.elim _ _; rw [hinst]
  have hmaps : ∀ σ ∈ (@Finset.univ (Equiv.Perm α) Equiv.instFintype),
      TauCeti.orbitCount σ ∈ Finset.range (Fintype.card α + 1) := fun σ _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← Nat.card_eq_fintype_card]; exact σ.orbitCount_le_card
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ascPochhammer_eq_sum_stirlingFirst]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let u := @Finset.univ (Equiv.Perm α) Equiv.instFintype
  have hconst : ∑ σ ∈ u with TauCeti.orbitCount σ = k, (X : S[X]) ^ TauCeti.orbitCount σ =
      ∑ σ ∈ u with TauCeti.orbitCount σ = k, (X : S[X]) ^ k :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.1 hσ).2]
  rw [hconst, Finset.sum_const, card_filter_orbitCount_eq, ← Nat.cast_smul_eq_nsmul S]

/-- Over any semiring `S` and finite type `α`, the cycle-counting `finsum`
$\sum_{\sigma \in \mathfrak{S}(\alpha)} X^{c(\sigma)}$ in `S[X]` equals
`ascPochhammer S (Nat.card α)`. -/
theorem finsum_X_pow_orbitCount {α : Type*} [Finite α] (S : Type*) [Semiring S] :
    ∑ᶠ σ : Equiv.Perm α, (Polynomial.X : S[X]) ^ TauCeti.orbitCount σ =
      ascPochhammer S (Nat.card α) := by
  classical
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, sum_X_pow_orbitCount]

end Equiv.Perm

/-! ### Non-vacuity witnesses on nontrivial finite types -/

/-- Concrete non-vacuity witness on the nontrivial finite types `Fin 3` and `Fin 2`: verifies the
nontrivial surjection count (`6`) alongside a non-surjective map, the `2`-block partition count
(`3`) and total Bell partition count (`5`) on `Fin 3`, and the permutation orbit-count distribution
(`2, 3, 1` for `k = 1, 2, 3`) of `Equiv.Perm (Fin 3)`. -/
theorem Finpartition.card_surjective_finpartition_orbitCount_fin_three :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 2) ∧
      #{f : Fin 3 → Fin 2 | Function.Surjective f} = 6 ∧
      (∃ f : Fin 3 → Fin 2, ¬ Function.Surjective f) ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 2} = 3 ∧
      Fintype.card (Finpartition (Finset.univ : Finset (Fin 3))) = 5 ∧
      #{σ : Equiv.Perm (Fin 3) | TauCeti.orbitCount σ = 1} = 2 ∧
      #{σ : Equiv.Perm (Fin 3) | TauCeti.orbitCount σ = 2} = 3 ∧
      #{σ : Equiv.Perm (Fin 3) | TauCeti.orbitCount σ = 3} = 1 := by
  refine ⟨inferInstance, inferInstance, ?_, ⟨fun _ ↦ 0, fun h ↦ by obtain ⟨x, hx⟩ := h 1; cases hx⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_filter_surjective, Fintype.card_fin, Fintype.card_fin]; decide
  · rw [Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]; decide
  · rw [Finpartition.card_finpartition, Finset.card_univ, Fintype.card_fin,
      Nat.bell_eq_sum_stirlingSecond]; decide
  all_goals rw [Equiv.Perm.card_filter_orbitCount_eq, Fintype.card_fin]; decide
