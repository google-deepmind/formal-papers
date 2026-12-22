/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.RichardsonDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sommers–Hesselink Subgroups and Polarization Inclusion

This module formalizes the Sommers kernel $K(\mathcal{O})$ and Hesselink polarization stabilizer
$\mathcal{A}_P$ in types $B_n$ and $C_n$ (repaired per Errata 3a–3b, `def:nilp-sommers-hesselink`),
together with the inclusion $K(\mathcal{O}) \subseteq \mathcal{A}_P$
(`thm:nilp-sommers-in-hesselink`(1)).

## Main declarations

- `Nat.Partition.sommersKernelC`, `Nat.Partition.sommersKernelB`
- `Nat.Partition.hesselinkSubmoduleC`, `Nat.Partition.hesselinkSubmoduleB`
- `Nat.Partition.sommersKernelC_le_hesselinkSubmoduleC`,
  `Nat.Partition.sommersKernelB_le_hesselinkSubmoduleB`
-/

public section

namespace Nat.Partition

private lemma getD_eq_getElem'' {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_eq_zero_of_le' {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti' {n : ℕ} (μ : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    (μ.parts.sort (· ≥ ·)).getD j 0 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 := by
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [getD_eq_getElem'' hi, getD_eq_getElem'' hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsort.pairwise) i j hi hj hlt
  · rw [getD_eq_zero_of_le' (not_lt.mp hj)]; exact Nat.zero_le _

private lemma mem_parts_of_getD_pos' {n : ℕ} (μ : n.Partition) {i : ℕ}
    (h : 0 < (μ.parts.sort (· ≥ ·)).getD i 0) : (μ.parts.sort (· ≥ ·)).getD i 0 ∈ μ.parts := by
  set l := μ.parts.sort (· ≥ ·)
  have hi : i < l.length := by by_contra hge; rw [getD_eq_zero_of_le' (not_lt.mp hge)] at h; omega
  rw [getD_eq_getElem'' hi]; exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)

private lemma list_card_filter_getD_eq_count' (l : List ℕ) (v : ℕ) :
    ((Finset.range l.length).filter fun i ↦ l.getD i 0 = v).card = l.count v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.count_cons, Finset.range_add_one', Finset.filter_insert]
    have hshift : ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ (a :: t).getD i 0 = v) =
        ((Finset.range t.length).filter (fun i ↦ t.getD i 0 = v)).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨k, hk, hkx⟩, h⟩ ↦ ⟨k, ⟨hk, by rw [← hkx] at h; simpa using h⟩, hkx⟩,
        fun ⟨k, ⟨hk, h⟩, hkx⟩ ↦ ⟨⟨k, hk, hkx⟩, by rw [← hkx]; simpa using h⟩⟩
    rw [hshift, List.getD_cons_zero]
    by_cases hav : a = v
    · rw [ite_eq_left hav, beq_iff_eq.mpr hav, Finset.card_insert_of_notMem (by simp),
        Finset.card_map, ih]; simp
    · rw [ite_eq_right hav, beq_eq_false_iff_ne.mpr hav, Finset.card_map, ih]; simp

private lemma count_eq_card_filter_getD' {n : ℕ} (μ : n.Partition) {a M : ℕ}
    (ha : 0 < a) (hM : (μ.parts.sort (· ≥ ·)).length ≤ M) :
    ((Finset.range M).filter fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = a).card =
      μ.parts.count a := by
  set l := μ.parts.sort (· ≥ ·)
  have hEq : (Finset.range M).filter (fun i ↦ l.getD i 0 = a) =
      (Finset.range l.length).filter (fun i ↦ l.getD i 0 = a) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hget⟩ ↦ ⟨?_, hget⟩, fun ⟨hi, hget⟩ ↦ ⟨lt_of_lt_of_le hi hM, hget⟩⟩
    by_contra hge; rw [getD_eq_zero_of_le' (not_lt.mp hge)] at hget; omega
  rw [hEq, list_card_filter_getD_eq_count']
  simpa only [l, Multiset.coe_count] using
    congrArg (Multiset.count a) (Multiset.sort_eq μ.parts (· ≥ ·))

private lemma card_filter_even_of_pairs'' (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hpair : ∀ j < m, P (2 * j) ↔ P (2 * j + 1)) :
    Even ((Finset.range (2 * m)).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih fun j hj ↦ hpair j (Nat.lt_succ_of_lt hj)
    rw [show Finset.range (2 * (m + 1)) =
        insert (2 * m + 1) (insert (2 * m) (Finset.range (2 * m))) by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.range_add_one,
          Finset.range_add_one],
      Finset.filter_insert, Finset.filter_insert]
    have hnot1 : 2 * m ∉ (Finset.range (2 * m)).filter P := by simp
    have hnot2 : 2 * m + 1 ∉ insert (2 * m) ((Finset.range (2 * m)).filter P) := by simp
    by_cases h0 : P (2 * m)
    · rw [ite_eq_left h0, ite_eq_left ((hpair m (Nat.lt_succ_self m)).mp h0),
        Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1]
      obtain ⟨k, hk⟩ := hih; exact ⟨k + 1, by omega⟩
    · rw [ite_eq_right h0, ite_eq_right (mt (hpair m (Nat.lt_succ_self m)).mpr h0)]; exact hih

/-! ### Sommers Kernel and Hesselink Polarization Stabilizer -/

section SommersHesselink

/-- Sorted odd-multiplicity even parts for Sommers' type-$C_n$ interval partition, with `0`
prepended when `|S_odd|` is odd (`def:nilp-sommers-hesselink`(1)). -/
@[expose] noncomputable def sommersSortedOddC {n : ℕ} (μ : (2 * n).Partition) : List ℕ :=
  let s := μ.evenPartsOddMult.sort (· ≤ ·)
  if s.length % 2 = 1 then 0 :: s else s

theorem sommersSortedOddC_def {n : ℕ} (μ : (2 * n).Partition) :
    sommersSortedOddC μ =
      let s := μ.evenPartsOddMult.sort (· ≤ ·); if s.length % 2 = 1 then 0 :: s else s := rfl

/-- Sorted odd-multiplicity odd parts for Sommers' type-$B_n$ interval partition
(`def:nilp-sommers-hesselink`(1)). -/
@[expose] noncomputable def sommersSortedOddB {n : ℕ} (ν : (2 * n + 1).Partition) : List ℕ :=
  ν.oddPartsOddMult.sort (· ≤ ·)

theorem sommersSortedOddB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    sommersSortedOddB ν = ν.oddPartsOddMult.sort (· ≤ ·) := rfl

/-- `1`-indexed boundary endpoint `i_j` in Sommers' type-$C_n$ interval partition. -/
@[expose] noncomputable def sommersIdxC {n : ℕ} (μ : (2 * n).Partition) (j : ℕ) : ℕ :=
  if j = 0 then 0 else (sommersSortedOddC μ).getD (j - 1) 0

theorem sommersIdxC_def {n : ℕ} (μ : (2 * n).Partition) (j : ℕ) :
    sommersIdxC μ j = if j = 0 then 0 else (sommersSortedOddC μ).getD (j - 1) 0 := rfl

@[simp] theorem sommersIdxC_zero {n : ℕ} (μ : (2 * n).Partition) : sommersIdxC μ 0 = 0 := rfl

/-- `1`-indexed boundary endpoint `i_j` in Sommers' type-$B_n$ interval partition. -/
@[expose] noncomputable def sommersIdxB {n : ℕ} (ν : (2 * n + 1).Partition) (j : ℕ) : ℕ :=
  if j = 0 then 0 else (sommersSortedOddB ν).getD (j - 1) 0

theorem sommersIdxB_def {n : ℕ} (ν : (2 * n + 1).Partition) (j : ℕ) :
    sommersIdxB ν j = if j = 0 then 0 else (sommersSortedOddB ν).getD (j - 1) 0 := rfl

@[simp] theorem sommersIdxB_zero {n : ℕ} (ν : (2 * n + 1).Partition) : sommersIdxB ν 0 = 0 := rfl

/-- Boundary functional `δ_j` in Sommers' type-$C_n$ kernel (`def:nilp-sommers-hesselink`(2),
repaired per Erratum 3a). -/
@[expose] noncomputable def sommersDeltaC {n : ℕ} (μ : (2 * n).Partition)
    (f : μ.CalAC) (j : ℕ) : ZMod 2 := by
  classical exact if j = 0 ∨ (sommersSortedOddC μ).length < j then 0
    else if sommersIdxC μ j = 0 then ∑ i : μ.distinctEvenParts, f i
    else if hmem : sommersIdxC μ j ∈ μ.distinctEvenParts then f ⟨sommersIdxC μ j, hmem⟩ else 0

theorem sommersDeltaC_def {n : ℕ} (μ : (2 * n).Partition) (f : μ.CalAC) (j : ℕ) :
    sommersDeltaC μ f j = by
      classical exact if j = 0 ∨ (sommersSortedOddC μ).length < j then 0
        else if sommersIdxC μ j = 0 then ∑ i : μ.distinctEvenParts, f i
        else if hmem : sommersIdxC μ j ∈ μ.distinctEvenParts then f ⟨sommersIdxC μ j, hmem⟩
        else 0 := rfl

/-- Boundary functional `δ_j` in Sommers' type-$B_n$ kernel (`def:nilp-sommers-hesselink`(2)). -/
@[expose] noncomputable def sommersDeltaB {n : ℕ} (ν : (2 * n + 1).Partition)
    (f : ν.distinctOddParts → ZMod 2) (j : ℕ) : ZMod 2 := by
  classical exact if j = 0 ∨ (sommersSortedOddB ν).length < j then 0
    else if hmem : sommersIdxB ν j ∈ ν.distinctOddParts then f ⟨sommersIdxB ν j, hmem⟩ else 0

theorem sommersDeltaB_def {n : ℕ} (ν : (2 * n + 1).Partition)
    (f : ν.distinctOddParts → ZMod 2) (j : ℕ) :
    sommersDeltaB ν f j = by
      classical exact if j = 0 ∨ (sommersSortedOddB ν).length < j then 0
        else if hmem : sommersIdxB ν j ∈ ν.distinctOddParts then f ⟨sommersIdxB ν j, hmem⟩
        else 0 := rfl

/-- Interior interval sum `t_m` in Sommers' type-$C_n$ kernel (`def:nilp-sommers-hesselink`(2)). -/
@[expose] noncomputable def sommersTSumC {n : ℕ} (μ : (2 * n).Partition)
    (f : μ.CalAC) (m : ℕ) : ZMod 2 := by
  classical exact ∑ i : μ.distinctEvenParts, if i.val ∈ μ.evenPartsEvenMult ∧
      (if m < (sommersSortedOddC μ).length then sommersIdxC μ m < i.val ∧
          i.val < sommersIdxC μ (m + 1)
      else sommersIdxC μ (sommersSortedOddC μ).length < i.val) then f i else 0

theorem sommersTSumC_def {n : ℕ} (μ : (2 * n).Partition) (f : μ.CalAC) (m : ℕ) :
    sommersTSumC μ f m = by
      classical exact ∑ i : μ.distinctEvenParts, if i.val ∈ μ.evenPartsEvenMult ∧
          (if m < (sommersSortedOddC μ).length then
            sommersIdxC μ m < i.val ∧ i.val < sommersIdxC μ (m + 1)
          else sommersIdxC μ (sommersSortedOddC μ).length < i.val) then f i else 0 := rfl

/-- Interior interval sum `t_m` in Sommers' type-$B_n$ kernel (`def:nilp-sommers-hesselink`(2)). -/
@[expose] noncomputable def sommersTSumB {n : ℕ} (ν : (2 * n + 1).Partition)
    (f : ν.distinctOddParts → ZMod 2) (m : ℕ) : ZMod 2 := by
  classical exact ∑ i : ν.distinctOddParts, if i.val ∈ ν.oddPartsEvenMult ∧
      (if m < (sommersSortedOddB ν).length then sommersIdxB ν m < i.val ∧
          i.val < sommersIdxB ν (m + 1)
      else sommersIdxB ν (sommersSortedOddB ν).length < i.val) then f i else 0

theorem sommersTSumB_def {n : ℕ} (ν : (2 * n + 1).Partition)
    (f : ν.distinctOddParts → ZMod 2) (m : ℕ) :
    sommersTSumB ν f m = by
      classical exact ∑ i : ν.distinctOddParts, if i.val ∈ ν.oddPartsEvenMult ∧
          (if m < (sommersSortedOddB ν).length then
            sommersIdxB ν m < i.val ∧ i.val < sommersIdxB ν (m + 1)
          else sommersIdxB ν (sommersSortedOddB ν).length < i.val) then f i else 0 := rfl

theorem sommersDeltaC_add {n : ℕ} (μ : (2 * n).Partition) (f g : μ.CalAC) (j : ℕ) :
    sommersDeltaC μ (f + g) j = sommersDeltaC μ f j + sommersDeltaC μ g j := by
  classical simp only [sommersDeltaC]; split_ifs
  · simp
  · exact Finset.sum_add_distrib (f := (f : μ.distinctEvenParts → ZMod 2))
      (g := (g : μ.distinctEvenParts → ZMod 2))
  · rfl
  · simp

theorem sommersDeltaC_smul {n : ℕ} (μ : (2 * n).Partition) (c : ZMod 2) (f : μ.CalAC)
    (j : ℕ) : sommersDeltaC μ (c • f) j = c * sommersDeltaC μ f j := by
  classical simp only [sommersDeltaC]; split_ifs
  · simp
  · exact (Finset.mul_sum Finset.univ (f := (f : μ.distinctEvenParts → ZMod 2)) c).symm
  · rfl
  · simp

private lemma sommersDeltaC_zero {n : ℕ} (μ : (2 * n).Partition) (j : ℕ) :
    sommersDeltaC μ 0 j = 0 := by
  classical simp only [sommersDeltaC]; split_ifs <;>
    first | rfl | exact Finset.sum_eq_zero fun _ _ ↦ rfl

private lemma sommersTSumC_add {n : ℕ} (μ : (2 * n).Partition) (f g : μ.CalAC) (m : ℕ) :
    sommersTSumC μ (f + g) m = sommersTSumC μ f m + sommersTSumC μ g m := by
  classical simp only [sommersTSumC, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> rfl

private lemma sommersTSumC_smul {n : ℕ} (μ : (2 * n).Partition) (c : ZMod 2) (f : μ.CalAC)
    (m : ℕ) : sommersTSumC μ (c • f) m = c * sommersTSumC μ f m := by
  classical simp only [sommersTSumC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> rfl

private lemma sommersTSumC_zero {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) :
    sommersTSumC μ 0 m = 0 := by
  classical simp only [sommersTSumC]; refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs <;> rfl

theorem sommersDeltaB_add {n : ℕ} (ν : (2 * n + 1).Partition)
    (f g : ν.distinctOddParts → ZMod 2) (j : ℕ) :
    sommersDeltaB ν (f + g) j = sommersDeltaB ν f j + sommersDeltaB ν g j := by
  classical simp only [sommersDeltaB]; split_ifs <;> simp

theorem sommersDeltaB_smul {n : ℕ} (ν : (2 * n + 1).Partition) (c : ZMod 2)
    (f : ν.distinctOddParts → ZMod 2) (j : ℕ) :
    sommersDeltaB ν (c • f) j = c * sommersDeltaB ν f j := by
  classical simp only [sommersDeltaB]; split_ifs <;> simp [smul_eq_mul]

private lemma sommersDeltaB_zero {n : ℕ} (ν : (2 * n + 1).Partition) (j : ℕ) :
    sommersDeltaB ν 0 j = 0 := by
  classical simp only [sommersDeltaB]; split_ifs <;> simp

private lemma sommersTSumB_add {n : ℕ} (ν : (2 * n + 1).Partition)
    (f g : ν.distinctOddParts → ZMod 2) (m : ℕ) :
    sommersTSumB ν (f + g) m = sommersTSumB ν f m + sommersTSumB ν g m := by
  classical simp only [sommersTSumB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

private lemma sommersTSumB_smul {n : ℕ} (ν : (2 * n + 1).Partition) (c : ZMod 2)
    (f : ν.distinctOddParts → ZMod 2) (m : ℕ) :
    sommersTSumB ν (c • f) m = c * sommersTSumB ν f m := by
  classical simp only [sommersTSumB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [smul_eq_mul]

private lemma sommersTSumB_zero {n : ℕ} (ν : (2 * n + 1).Partition) (m : ℕ) :
    sommersTSumB ν 0 m = 0 := by
  classical simp only [sommersTSumB]; refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs <;> rfl

/-- The Sommers kernel `K(O_μ) ⊆ CalAC μ` for a type-$C_n$ partition `μ`
(`def:nilp-sommers-hesselink`(2), repaired per Erratum 3a: `δ_ℓ` is unrestricted on `π_1(O)` and
`δ_1 = ∑_{b ∈ B(μ)} f b` when `i_1 = 0` is adjoined). -/
@[expose] noncomputable def sommersKernelC {n : ℕ} (μ : (2 * n).Partition) :
    Submodule (ZMod 2) μ.CalAC where
  carrier := { f |
    (∀ (a : ℕ) (ha : a ∈ μ.distinctEvenParts),
      a ∈ μ.evenPartsEvenMult →
      ∀ m < (sommersSortedOddC μ).length + 1, Even m →
        (if m < (sommersSortedOddC μ).length then
          sommersIdxC μ m < a ∧ a < sommersIdxC μ (m + 1)
        else sommersIdxC μ (sommersSortedOddC μ).length < a) → f ⟨a, ha⟩ = 0) ∧
    (∀ m < (sommersSortedOddC μ).length, Odd m →
      sommersDeltaC μ f (m + 1) + sommersTSumC μ f m + sommersDeltaC μ f m = 0) }
  add_mem' {f g} hf hg := by
    refine ⟨fun a ha hae m hm hme hinter ↦ ?_, fun m hm hmo ↦ ?_⟩
    · change f ⟨a, ha⟩ + g ⟨a, ha⟩ = 0
      rw [hf.1 a ha hae m hm hme hinter, hg.1 a ha hae m hm hme hinter, add_zero]
    · rw [sommersDeltaC_add, sommersTSumC_add, sommersDeltaC_add]
      have h1 := hf.2 m hm hmo; have h2 := hg.2 m hm hmo
      calc sommersDeltaC μ f (m + 1) + sommersDeltaC μ g (m + 1) +
            (sommersTSumC μ f m + sommersTSumC μ g m) +
            (sommersDeltaC μ f m + sommersDeltaC μ g m)
          = (sommersDeltaC μ f (m + 1) + sommersTSumC μ f m + sommersDeltaC μ f m) +
            (sommersDeltaC μ g (m + 1) + sommersTSumC μ g m + sommersDeltaC μ g m) := by ring
        _ = 0 := by rw [h1, h2, add_zero]
  zero_mem' := ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun m _ _ ↦ by
    rw [sommersDeltaC_zero, sommersTSumC_zero, sommersDeltaC_zero, add_zero, add_zero]⟩
  smul_mem' c {f} hf := by
    refine ⟨fun a ha hae m hm hme hinter ↦ ?_, fun m hm hmo ↦ ?_⟩
    · change c * f ⟨a, ha⟩ = 0
      rw [hf.1 a ha hae m hm hme hinter, mul_zero]
    · rw [sommersDeltaC_smul, sommersTSumC_smul, sommersDeltaC_smul]
      have h1 := hf.2 m hm hmo
      calc c * sommersDeltaC μ f (m + 1) + c * sommersTSumC μ f m + c * sommersDeltaC μ f m
          = c * (sommersDeltaC μ f (m + 1) + sommersTSumC μ f m + sommersDeltaC μ f m) := by ring
        _ = 0 := by rw [h1, mul_zero]

theorem mem_sommersKernelC_iff {n : ℕ} (μ : (2 * n).Partition) (f : μ.CalAC) :
    f ∈ μ.sommersKernelC ↔
      (∀ (a : ℕ) (ha : a ∈ μ.distinctEvenParts),
        a ∈ μ.evenPartsEvenMult →
        ∀ m < (sommersSortedOddC μ).length + 1, Even m →
          (if m < (sommersSortedOddC μ).length then
            sommersIdxC μ m < a ∧ a < sommersIdxC μ (m + 1)
          else sommersIdxC μ (sommersSortedOddC μ).length < a) → f ⟨a, ha⟩ = 0) ∧
      (∀ m < (sommersSortedOddC μ).length, Odd m →
        sommersDeltaC μ f (m + 1) + sommersTSumC μ f m + sommersDeltaC μ f m = 0) := Iff.rfl

/-- The Sommers kernel `K(O_ν) ⊆ calABSubmodule ν` for a type-$B_n$ partition `ν`
(`def:nilp-sommers-hesselink`(2)). -/
@[expose] noncomputable def sommersKernelB {n : ℕ} (ν : (2 * n + 1).Partition) :
    Submodule (ZMod 2) ν.calABSubmodule where
  carrier := { f |
    (∀ (a : ℕ) (ha : a ∈ ν.distinctOddParts),
      a ∈ ν.oddPartsEvenMult →
      ∀ m < (sommersSortedOddB ν).length + 1, Even m →
        (if m < (sommersSortedOddB ν).length then
          sommersIdxB ν m < a ∧ a < sommersIdxB ν (m + 1)
        else sommersIdxB ν (sommersSortedOddB ν).length < a) → f.val ⟨a, ha⟩ = 0) ∧
    (∀ m < (sommersSortedOddB ν).length + 1, Odd m →
      sommersDeltaB ν f.val (m + 1) + sommersTSumB ν f.val m + sommersDeltaB ν f.val m = 0) }
  add_mem' {f g} hf hg := by
    refine ⟨fun a ha hae m hm hme hinter ↦ ?_, fun m hm hmo ↦ ?_⟩
    · change f.val ⟨a, ha⟩ + g.val ⟨a, ha⟩ = 0
      rw [hf.1 a ha hae m hm hme hinter, hg.1 a ha hae m hm hme hinter, add_zero]
    · change sommersDeltaB ν (f.val + g.val) (m + 1) + sommersTSumB ν (f.val + g.val) m +
        sommersDeltaB ν (f.val + g.val) m = 0
      rw [sommersDeltaB_add, sommersTSumB_add, sommersDeltaB_add]
      have h1 := hf.2 m hm hmo
      have h2 := hg.2 m hm hmo
      calc sommersDeltaB ν f.val (m + 1) + sommersDeltaB ν g.val (m + 1) +
            (sommersTSumB ν f.val m + sommersTSumB ν g.val m) +
            (sommersDeltaB ν f.val m + sommersDeltaB ν g.val m)
          = (sommersDeltaB ν f.val (m + 1) + sommersTSumB ν f.val m + sommersDeltaB ν f.val m) +
            (sommersDeltaB ν g.val (m + 1) + sommersTSumB ν g.val m +
                sommersDeltaB ν g.val m) := by ring
        _ = 0 := by rw [h1, h2, add_zero]
  zero_mem' := ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun m _ _ ↦ by
    change sommersDeltaB ν 0 (m + 1) + sommersTSumB ν 0 m + sommersDeltaB ν 0 m = 0
    rw [sommersDeltaB_zero, sommersTSumB_zero, sommersDeltaB_zero, add_zero, add_zero]⟩
  smul_mem' c {f} hf := by
    refine ⟨fun a ha hae m hm hme hinter ↦ ?_, fun m hm hmo ↦ ?_⟩
    · change c * f.val ⟨a, ha⟩ = 0
      rw [hf.1 a ha hae m hm hme hinter, mul_zero]
    · change sommersDeltaB ν (c • f.val) (m + 1) + sommersTSumB ν (c • f.val) m +
        sommersDeltaB ν (c • f.val) m = 0
      rw [sommersDeltaB_smul, sommersTSumB_smul, sommersDeltaB_smul]
      have h1 := hf.2 m hm hmo
      calc c * sommersDeltaB ν f.val (m + 1) + c * sommersTSumB ν f.val m +
          c * sommersDeltaB ν f.val m
          = c * (sommersDeltaB ν f.val (m + 1) + sommersTSumB ν f.val m +
              sommersDeltaB ν f.val m) := by ring
        _ = 0 := by rw [h1, mul_zero]

theorem mem_sommersKernelB_iff {n : ℕ} (ν : (2 * n + 1).Partition) (f : ν.calABSubmodule) :
    f ∈ ν.sommersKernelB ↔
      (∀ (a : ℕ) (ha : a ∈ ν.distinctOddParts),
        a ∈ ν.oddPartsEvenMult →
        ∀ m < (sommersSortedOddB ν).length + 1, Even m →
          (if m < (sommersSortedOddB ν).length then
            sommersIdxB ν m < a ∧ a < sommersIdxB ν (m + 1)
          else sommersIdxB ν (sommersSortedOddB ν).length < a) → f.val ⟨a, ha⟩ = 0) ∧
      (∀ m < (sommersSortedOddB ν).length + 1, Odd m →
        sommersDeltaB ν f.val (m + 1) + sommersTSumB ν f.val m + sommersDeltaB ν f.val m = 0) :=
            Iff.rfl

/-- Hesselink polarization stabilizer `A_P ⊆ CalAC (μ'.cCollapse (even_two_mul n))`
(`def:nilp-sommers-hesselink`(3), repaired per Erratum 3b: excludes `x_{d_j}` when `d_j = d_{j+1}`
and equates `x_{d_j}, x_{d_{j+1}}` when `d_j > d_{j+1}`). -/
@[expose] noncomputable def hesselinkSubmoduleC {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ) :
    Submodule (ZMod 2) (μ'.cCollapse (even_two_mul n)).CalAC where
  carrier := { f | ∀ j ∈ collapseIdxC μ' k,
    let d1 := ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j) 0
    let d2 := ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j + 1) 0
    if h1 : d1 ∈ (μ'.cCollapse (even_two_mul n)).distinctEvenParts then
      if h2 : d2 ∈ (μ'.cCollapse (even_two_mul n)).distinctEvenParts then
        if d1 = d2 then f ⟨d1, h1⟩ = 0 else f ⟨d1, h1⟩ = f ⟨d2, h2⟩
      else True
    else True }
  add_mem' {f g} hf hg := by
    intro j hj; have hf' := hf j hj; have hg' := hg j hj; dsimp only at hf' hg' ⊢
    by_cases h1 : ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j) 0 ∈
        (μ'.cCollapse (even_two_mul n)).distinctEvenParts
    · rw [dite_eq_left h1] at hf' hg' ⊢
      by_cases h2 : ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ∈
          (μ'.cCollapse (even_two_mul n)).distinctEvenParts
      · rw [dite_eq_left h2] at hf' hg' ⊢
        by_cases heq : ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j) 0 =
            ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j + 1) 0
        · rw [ite_eq_left heq] at hf' hg' ⊢
          change f ⟨_, h1⟩ + g ⟨_, h1⟩ = 0; rw [hf', hg', add_zero]
        · rw [ite_eq_right heq] at hf' hg' ⊢
          change f ⟨_, h1⟩ + g ⟨_, h1⟩ = f ⟨_, h2⟩ + g ⟨_, h2⟩; rw [hf', hg']
      · rw [dite_eq_right h2]; trivial
    · rw [dite_eq_right h1]; trivial
  zero_mem' := fun _ _ ↦ by dsimp only; split_ifs <;> rfl
  smul_mem' c {f} hf := by
    intro j hj; have hf' := hf j hj; dsimp only at hf' ⊢
    by_cases h1 : ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j) 0 ∈
        (μ'.cCollapse (even_two_mul n)).distinctEvenParts
    · rw [dite_eq_left h1] at hf' ⊢
      by_cases h2 : ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ∈
          (μ'.cCollapse (even_two_mul n)).distinctEvenParts
      · rw [dite_eq_left h2] at hf' ⊢
        by_cases heq : ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j) 0 =
            ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j + 1) 0
        · rw [ite_eq_left heq] at hf' ⊢
          change c * f ⟨_, h1⟩ = 0; rw [hf', mul_zero]
        · rw [ite_eq_right heq] at hf' ⊢
          change c * f ⟨_, h1⟩ = c * f ⟨_, h2⟩; rw [hf']
      · rw [dite_eq_right h2]; trivial
    · rw [dite_eq_right h1]; trivial

theorem mem_hesselinkSubmoduleC_iff {n : ℕ} (μ' : (2 * n).Partition) (k : ℕ)
    (f : (μ'.cCollapse (even_two_mul n)).CalAC) :
    f ∈ hesselinkSubmoduleC μ' k ↔ ∀ j ∈ collapseIdxC μ' k,
      let d1 := ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j) 0
      let d2 := ((μ'.cCollapse (even_two_mul n)).parts.sort (· ≥ ·)).getD (2 * j + 1) 0
      if h1 : d1 ∈ (μ'.cCollapse (even_two_mul n)).distinctEvenParts then
        if h2 : d2 ∈ (μ'.cCollapse (even_two_mul n)).distinctEvenParts then
          if d1 = d2 then f ⟨d1, h1⟩ = 0 else f ⟨d1, h1⟩ = f ⟨d2, h2⟩
        else True
      else True := Iff.rfl

/-- Hesselink polarization stabilizer `A_{{}^L P} ⊆ calABSubmodule (ν'.bCollapse)`
(`def:nilp-sommers-hesselink`(3), repaired per Erratum 3b). -/
@[expose] noncomputable def hesselinkSubmoduleB {n : ℕ} (ν' : (2 * n + 1).Partition) (k : ℕ) :
    Submodule (ZMod 2) ν'.bCollapse.calABSubmodule where
  carrier := { f | ∀ j ∈ collapseIdxB ν' k,
    let d1 := (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0
    let d2 := (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 2) 0
    if h1 : d1 ∈ ν'.bCollapse.distinctOddParts then
      if h2 : d2 ∈ ν'.bCollapse.distinctOddParts then
        if d1 = d2 then f.val ⟨d1, h1⟩ = 0 else f.val ⟨d1, h1⟩ = f.val ⟨d2, h2⟩
      else True
    else True }
  add_mem' {f g} hf hg := by
    intro j hj; have hf' := hf j hj; have hg' := hg j hj; dsimp only at hf' hg' ⊢
    by_cases h1 : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ∈
        ν'.bCollapse.distinctOddParts
    · rw [dite_eq_left h1] at hf' hg' ⊢
      by_cases h2 : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ∈
          ν'.bCollapse.distinctOddParts
      · rw [dite_eq_left h2] at hf' hg' ⊢
        by_cases heq : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 =
            (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 2) 0
        · rw [ite_eq_left heq] at hf' hg' ⊢
          change f.val ⟨_, h1⟩ + g.val ⟨_, h1⟩ = 0; rw [hf', hg', add_zero]
        · rw [ite_eq_right heq] at hf' hg' ⊢
          change f.val ⟨_, h1⟩ + g.val ⟨_, h1⟩ = f.val ⟨_, h2⟩ + g.val ⟨_, h2⟩; rw [hf', hg']
      · rw [dite_eq_right h2]; trivial
    · rw [dite_eq_right h1]; trivial
  zero_mem' := fun _ _ ↦ by dsimp only; split_ifs <;> rfl
  smul_mem' c {f} hf := by
    intro j hj; have hf' := hf j hj; dsimp only at hf' ⊢
    by_cases h1 : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ∈
        ν'.bCollapse.distinctOddParts
    · rw [dite_eq_left h1] at hf' ⊢
      by_cases h2 : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ∈
          ν'.bCollapse.distinctOddParts
      · rw [dite_eq_left h2] at hf' ⊢
        by_cases heq : (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 =
            (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 2) 0
        · rw [ite_eq_left heq] at hf' ⊢
          change c * f.val ⟨_, h1⟩ = 0; rw [hf', mul_zero]
        · rw [ite_eq_right heq] at hf' ⊢
          change c * f.val ⟨_, h1⟩ = c * f.val ⟨_, h2⟩; rw [hf']
      · rw [dite_eq_right h2]; trivial
    · rw [dite_eq_right h1]; trivial

theorem mem_hesselinkSubmoduleB_iff {n : ℕ} (ν' : (2 * n + 1).Partition) (k : ℕ)
    (f : ν'.bCollapse.calABSubmodule) :
    f ∈ hesselinkSubmoduleB ν' k ↔ ∀ j ∈ collapseIdxB ν' k,
      let d1 := (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 1) 0
      let d2 := (ν'.bCollapse.parts.sort (· ≥ ·)).getD (2 * j + 2) 0
      if h1 : d1 ∈ ν'.bCollapse.distinctOddParts then
        if h2 : d2 ∈ ν'.bCollapse.distinctOddParts then
          if d1 = d2 then f.val ⟨d1, h1⟩ = 0 else f.val ⟨d1, h1⟩ = f.val ⟨d2, h2⟩
        else True
      else True := Iff.rfl

private lemma finset_card_filter_eq_length_filter_sort (S : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (S.filter P).card = ((S.sort (· ≤ ·)).filter (fun x ↦ decide (P x))).length := by
  have hnodup : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have h1 : ((S.sort (· ≤ ·)).filter (fun x ↦ decide (P x))).Nodup := hnodup.filter _
  rw [← List.toFinset_card_of_nodup h1]
  congr 1; ext x
  simp

private lemma sommersSortedOddC_length_even {n : ℕ} (μ : (2 * n).Partition) :
    (sommersSortedOddC μ).length % 2 = 0 := by
  dsimp only [sommersSortedOddC]
  set s := μ.evenPartsOddMult.sort (· ≤ ·)
  by_cases h : s.length % 2 = 1
  · rw [ite_eq_left h, List.length_cons]; omega
  · rw [ite_eq_right h]; omega

private lemma sommersSortedOddB_length_odd {n : ℕ} (ν : (2 * n + 1).Partition)
    (hν : ν.IsEvenPartEvenMult) : (sommersSortedOddB ν).length % 2 = 1 := by
  classical
  simp only [sommersSortedOddB, Finset.length_sort]
  set l := ν.parts.sort (· ≥ ·)
  have hodd_len : l.length % 2 = 1 := length_sort_parts_odd_of_isEvenPartEvenMult ν hν
  have hsum : l.length = ∑ a ∈ l.toFinset, l.count a := by
    clear hodd_len; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, List.toFinset_cons]
      by_cases ha : a ∈ t.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        have h1 := (Finset.add_sum_erase t.toFinset (fun x ↦ (a :: t).count x) ha).symm
        have h2 := (Finset.add_sum_erase t.toFinset (fun x ↦ t.count x) ha).symm
        have hrest : ∑ x ∈ t.toFinset.erase a, (a :: t).count x =
            ∑ x ∈ t.toFinset.erase a, t.count x := Finset.sum_congr rfl fun x hx ↦ by
          rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))]
        rw [h1, List.count_cons_self, hrest, ih, h2]; omega
      · rw [Finset.sum_insert ha, List.count_cons_self,
          List.count_eq_zero.mpr (by simpa using ha)]
        have hrest : ∑ x ∈ t.toFinset, (a :: t).count x = ∑ x ∈ t.toFinset, t.count x :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hne : a ≠ x := fun hax ↦ ha (hax ▸ hx)
            rw [List.count_cons_of_ne hne]
        rw [hrest, ih]; omega
  have hcnt : ∀ x, l.count x = ν.parts.count x := fun x ↦ by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  have hsub : ν.oddPartsOddMult ⊆ l.toFinset := fun a ha ↦
    List.mem_toFinset.mpr ((Multiset.mem_sort (· ≥ ·)).mpr ((mem_oddPartsOddMult ν).mp ha).1)
  have hcard : (∑ a ∈ l.toFinset, l.count a % 2) = ν.oddPartsOddMult.card := by
    rw [← Finset.sum_sdiff hsub]
    have h1 : (∑ a ∈ ν.oddPartsOddMult, l.count a % 2) = ν.oddPartsOddMult.card := by
      rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hcnt]; exact Nat.odd_iff.mp ((mem_oddPartsOddMult ν).mp ha).2.2
    have h2 : (∑ a ∈ l.toFinset \ ν.oddPartsOddMult, l.count a % 2) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [Finset.mem_sdiff] at ha
      have hmem : a ∈ ν.parts := (Multiset.mem_sort (· ≥ ·)).mp (List.mem_toFinset.mp ha.1)
      rcases Nat.even_or_odd a with hev | hodd
      · rw [hcnt]; exact Nat.even_iff.mp (hν a hev)
      · rw [hcnt]; by_contra hne
        exact ha.2 ((mem_oddPartsOddMult ν).mpr ⟨hmem, hodd, Nat.odd_iff.mpr (by omega)⟩)
    rw [h1, h2, zero_add]
  have hmod : l.length % 2 = (∑ a ∈ l.toFinset, l.count a % 2) % 2 := by
    rw [hsum, Finset.sum_nat_mod]
  rw [hcard] at hmod; omega

private lemma mem_sommersSortedOddC_iff {n : ℕ} {μ : (2 * n).Partition} {a : ℕ} (ha : 0 < a) :
    a ∈ sommersSortedOddC μ ↔ a ∈ μ.evenPartsOddMult := by
  simp only [sommersSortedOddC]
  split_ifs <;> simp [Finset.mem_sort, ha.ne']

private lemma mem_sommersSortedOddB_iff {n : ℕ} {ν : (2 * n + 1).Partition} {a : ℕ} :
    a ∈ sommersSortedOddB ν ↔ a ∈ ν.oddPartsOddMult := by
  simp [sommersSortedOddB, Finset.mem_sort]

private lemma sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·))) i j hi hj hij)
      (fun heq ↦ (List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·))) i j hi hj hij heq)

private lemma sommersSortedOddC_pairwise_lt {n : ℕ} (μ : (2 * n).Partition) :
    (sommersSortedOddC μ).Pairwise (· < ·) := by
  have hs_sort := sort_pairwise_lt μ.evenPartsOddMult
  have hs_pos : ∀ x ∈ μ.evenPartsOddMult.sort (· ≤ ·), 0 < x := fun x hx ↦
    μ.parts_pos ((mem_evenPartsOddMult μ).mp ((Finset.mem_sort (· ≤ ·)).mp hx)).1
  simp only [sommersSortedOddC]
  split_ifs
  · exact List.pairwise_cons.mpr ⟨hs_pos, hs_sort⟩
  · exact hs_sort

private lemma sommersSortedOddB_pairwise_lt {n : ℕ} (ν : (2 * n + 1).Partition) :
    (sommersSortedOddB ν).Pairwise (· < ·) :=
  sort_pairwise_lt ν.oddPartsOddMult

private lemma list_prefix_lt_iff {xs : List ℕ} (hxs : xs.Pairwise (· < ·)) (v : ℕ) :
    ∀ (i : ℕ) (hi : i < xs.length),
      xs[i] < v ↔ i < (xs.filter (fun x ↦ decide (x < v))).length := by
  intro i hi
  have hlt_all : ∀ (j : ℕ) (hj : j < i), xs[j]'(lt_trans hj hi) < xs[i] := fun j hj ↦
    (List.pairwise_iff_getElem.mp hxs) j i (lt_trans hj hi) hi hj
  have hge_all : ∀ (j : ℕ), i ≤ j → (hj : j < xs.length) → xs[i] ≤ xs[j] := fun j hij hj ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hxs) i j hi hj hlt)
  constructor
  · intro hiv
    have hfilt : (List.take (i + 1) xs).filter (fun x ↦ decide (x < v)) =
        List.take (i + 1) xs := by
      rw [List.filter_eq_self]; intro y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hji : j ≤ i := by have := List.length_take_le (i + 1) xs; simp at hj; omega
      simp only [List.getElem_take, decide_eq_true_eq]
      rcases eq_or_lt_of_le hji with rfl | hlt
      · exact hiv
      · exact lt_trans (hlt_all j hlt) hiv
    have hsub := ((List.take_sublist (i + 1) xs).filter (fun x ↦ decide (x < v))).length_le
    rw [hfilt, List.length_take] at hsub; omega
  · intro him; by_contra hiv
    have hsub : xs.filter (fun x ↦ decide (x < v)) =
        (List.take i xs).filter (fun x ↦ decide (x < v)) := by
      conv_lhs => rw [← List.take_append_drop i xs]
      rw [List.filter_append]
      have hdrop : (List.drop i xs).filter (fun x ↦ decide (x < v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
        simp only [List.getElem_drop, decide_eq_true_eq]
        have hit : i + t < xs.length := by simp at ht; omega
        have := hge_all (i + t) (by omega) hit; omega
      rw [hdrop, List.append_nil]
    have hlen_le : (xs.filter (fun x ↦ decide (x < v))).length ≤ i := by
      rw [hsub]
      exact le_trans (List.length_filter_le _ _) (List.length_take_le i xs)
    omega

private lemma sommersIdxC_eq_interval {n : ℕ} (μ : (2 * n).Partition) {v : ℕ} (hv : 0 < v)
    (hv_notin : v ∉ μ.evenPartsOddMult) :
    let m := (sommersSortedOddC μ).length - (μ.evenPartsOddMult.filter (v < ·)).card
    m < (sommersSortedOddC μ).length + 1 ∧
    (if m < (sommersSortedOddC μ).length then
      sommersIdxC μ m < v ∧ v < sommersIdxC μ (m + 1)
    else sommersIdxC μ (sommersSortedOddC μ).length < v) := by
  classical
  have hgt_cnt : (μ.evenPartsOddMult.filter (v < ·)).card =
      ((sommersSortedOddC μ).filter (fun x ↦ decide (v < x))).length := by
    rw [finset_card_filter_eq_length_filter_sort]
    dsimp only [sommersSortedOddC]
    split_ifs <;> simp
  set xs := sommersSortedOddC μ
  have hxs_sort : xs.Pairwise (· < ·) := sommersSortedOddC_pairwise_lt μ
  have hlt_cnt : (xs.filter (fun x ↦ decide (x < v))).length +
      (xs.filter (fun x ↦ decide (v < x))).length = xs.length := by
    have h1 : xs.filter (fun x ↦ decide (x < v)) = xs.filter (fun x ↦ !decide (v < x)) :=
      List.filter_congr fun x hx ↦ by
        have hne : x ≠ v := fun hxv ↦ hv_notin ((mem_sommersSortedOddC_iff hv).mp (hxv ▸ hx))
        by_cases hlt : v < x
        · simp [hlt, show ¬ x < v by omega]
        · simp [hlt, show x < v by omega]
    rw [h1]; clear h1 hxs_sort hgt_cnt
    induction xs with
    | nil => simp
    | cons a t ih => simp only [List.filter_cons]; cases decide (v < a) <;> simp <;> omega
  set m := xs.length - (μ.evenPartsOddMult.filter (v < ·)).card
  have hm_eq : m = (xs.filter (fun x ↦ decide (x < v))).length := by omega
  refine ⟨by omega, ?_⟩
  have hprefix : ∀ (i : ℕ) (hi : i < xs.length), xs[i] < v ↔ i < m := fun i hi ↦ by
    rw [hm_eq]; exact list_prefix_lt_iff hxs_sort v i hi
  split_ifs with hm
  · constructor
    · by_cases hm0 : m = 0
      · rw [hm0, sommersIdxC, ite_eq_left rfl]; exact hv
      · simp only [sommersIdxC, ite_eq_right hm0]
        rw [getD_eq_getElem'' (show m - 1 < xs.length by omega)]
        exact (hprefix (m - 1) (by omega)).mpr (by omega)
    · simp only [sommersIdxC, ite_eq_right (by omega : ¬ m + 1 = 0), add_tsub_cancel_right]
      rw [getD_eq_getElem'' hm]
      have hnot := mt (hprefix m hm).mp (by omega)
      have hne : xs[m] ≠ v := fun heq ↦ hv_notin ((mem_sommersSortedOddC_iff hv).mp
        (heq ▸ List.getElem_mem hm))
      omega
  · by_cases hlen0 : xs.length = 0
    · change (if xs.length = 0 then 0 else xs.getD (xs.length - 1) 0) < v
      rw [ite_eq_left hlen0]; exact hv
    · change (if xs.length = 0 then 0 else xs.getD (xs.length - 1) 0) < v
      rw [ite_eq_right hlen0, getD_eq_getElem'' (show xs.length - 1 < xs.length by omega)]
      exact (hprefix (xs.length - 1) (by omega)).mpr (by omega)

private lemma sommersIdxB_eq_interval {n : ℕ} (ν : (2 * n + 1).Partition) {v : ℕ} (hv : 0 < v)
    (hv_notin : v ∉ ν.oddPartsOddMult) :
    let m := (sommersSortedOddB ν).length - (ν.oddPartsOddMult.filter (v < ·)).card
    m < (sommersSortedOddB ν).length + 1 ∧
    (if m < (sommersSortedOddB ν).length then
      sommersIdxB ν m < v ∧ v < sommersIdxB ν (m + 1)
    else sommersIdxB ν (sommersSortedOddB ν).length < v) := by
  classical
  have hgt_cnt : (ν.oddPartsOddMult.filter (v < ·)).card =
      ((sommersSortedOddB ν).filter (fun x ↦ decide (v < x))).length :=
    finset_card_filter_eq_length_filter_sort _ _
  set xs := sommersSortedOddB ν
  have hxs_sort : xs.Pairwise (· < ·) := sommersSortedOddB_pairwise_lt ν
  have hlt_cnt : (xs.filter (fun x ↦ decide (x < v))).length +
      (xs.filter (fun x ↦ decide (v < x))).length = xs.length := by
    have h1 : xs.filter (fun x ↦ decide (x < v)) = xs.filter (fun x ↦ !decide (v < x)) :=
      List.filter_congr fun x hx ↦ by
        have hne : x ≠ v := fun hxv ↦ hv_notin (hxv ▸ mem_sommersSortedOddB_iff.mp hx)
        by_cases hlt : v < x
        · simp [hlt, show ¬ x < v by omega]
        · simp [hlt, show x < v by omega]
    rw [h1]; clear h1 hxs_sort hgt_cnt
    induction xs with
    | nil => simp
    | cons a t ih => simp only [List.filter_cons]; cases decide (v < a) <;> simp <;> omega
  set m := xs.length - (ν.oddPartsOddMult.filter (v < ·)).card
  have hm_eq : m = (xs.filter (fun x ↦ decide (x < v))).length := by omega
  refine ⟨by omega, ?_⟩
  have hprefix : ∀ (i : ℕ) (hi : i < xs.length), xs[i] < v ↔ i < m := fun i hi ↦ by
    rw [hm_eq]; exact list_prefix_lt_iff hxs_sort v i hi
  split_ifs with hm
  · constructor
    · by_cases hm0 : m = 0
      · rw [hm0, sommersIdxB, ite_eq_left rfl]; exact hv
      · simp only [sommersIdxB, ite_eq_right hm0]
        rw [getD_eq_getElem'' (show m - 1 < xs.length by omega)]
        exact (hprefix (m - 1) (by omega)).mpr (by omega)
    · simp only [sommersIdxB, ite_eq_right (by omega : ¬ m + 1 = 0), add_tsub_cancel_right]
      rw [getD_eq_getElem'' hm]
      have hnot := mt (hprefix m hm).mp (by omega)
      have hne : xs[m] ≠ v := fun heq ↦
        hv_notin (mem_sommersSortedOddB_iff.mp (heq ▸ List.getElem_mem hm))
      omega
  · by_cases hlen0 : xs.length = 0
    · change (if xs.length = 0 then 0 else xs.getD (xs.length - 1) 0) < v
      rw [ite_eq_left hlen0]; exact hv
    · change (if xs.length = 0 then 0 else xs.getD (xs.length - 1) 0) < v
      rw [ite_eq_right hlen0, getD_eq_getElem'' (show xs.length - 1 < xs.length by omega)]
      exact (hprefix (xs.length - 1) (by omega)).mpr (by omega)

private lemma list_filter_gt_length_of_getElem {xs : List ℕ} (hxs : xs.Pairwise (· < ·))
    {idx : ℕ} (hidx : idx < xs.length) :
    (xs.filter (fun x ↦ decide (xs[idx] < x))).length = xs.length - 1 - idx := by
  set val := xs[idx]
  have htake : (List.take (idx + 1) xs).filter (fun x ↦ decide (val < x)) = [] := by
    rw [List.filter_eq_nil_iff]; intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj_le : j ≤ idx := by have := List.length_take_le (idx + 1) xs; simp at hj; omega
    simp only [List.getElem_take, decide_eq_true_eq]
    rcases eq_or_lt_of_le hj_le with rfl | hlt
    · exact lt_irrefl _
    · have := (List.pairwise_iff_getElem.mp hxs) j idx (by omega) hidx hlt; omega
  have hdrop : (List.drop (idx + 1) xs).filter (fun x ↦ decide (val < x)) =
      List.drop (idx + 1) xs := by
    rw [List.filter_eq_self]; intro y hy
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
    simp only [List.getElem_drop, decide_eq_true_eq]
    have hit : idx + 1 + t < xs.length := by simp at ht; omega
    exact (List.pairwise_iff_getElem.mp hxs) idx (idx + 1 + t) hidx hit (by omega)
  change (xs.filter (fun x ↦ decide (val < x))).length = xs.length - 1 - idx
  have h1 : (xs.filter (fun x ↦ decide (val < x))).length =
      ((List.take (idx + 1) xs ++ List.drop (idx + 1) xs).filter
        (fun x ↦ decide (val < x))).length := by
    rw [List.take_append_drop]
  rw [h1, List.filter_append, htake, List.nil_append, hdrop, List.length_drop]
  omega

private lemma sommersIdxC_of_mem_odd {n : ℕ} (μ : (2 * n).Partition) {v : ℕ}
    (hv : v ∈ μ.evenPartsOddMult) :
    let m := (sommersSortedOddC μ).length - (μ.evenPartsOddMult.filter (v < ·)).card - 1
    m < (sommersSortedOddC μ).length ∧ sommersIdxC μ (m + 1) = v := by
  classical
  have hv_pos : 0 < v := μ.parts_pos ((mem_evenPartsOddMult μ).mp hv).1
  have hxs_sort : (sommersSortedOddC μ).Pairwise (· < ·) := sommersSortedOddC_pairwise_lt μ
  obtain ⟨idx, hidx, hv_eq⟩ := List.getElem_of_mem ((mem_sommersSortedOddC_iff hv_pos).mpr hv)
  have hgt : (μ.evenPartsOddMult.filter (v < ·)).card =
      (sommersSortedOddC μ).length - 1 - idx := by
    rw [finset_card_filter_eq_length_filter_sort]
    have hxs_filt : ((μ.evenPartsOddMult.sort (· ≤ ·)).filter (fun x ↦ decide (v < x))).length =
        ((sommersSortedOddC μ).filter (fun x ↦ decide (v < x))).length := by
      dsimp only [sommersSortedOddC]; split_ifs <;> simp
    rw [hxs_filt, ← hv_eq]
    exact list_filter_gt_length_of_getElem hxs_sort hidx
  dsimp only
  have hm_eq : (sommersSortedOddC μ).length - (μ.evenPartsOddMult.filter (v < ·)).card - 1 = idx :=
    by omega
  rw [hm_eq]
  refine ⟨hidx, ?_⟩
  simp only [sommersIdxC, ite_eq_right (by omega : ¬ idx + 1 = 0), add_tsub_cancel_right]
  rw [getD_eq_getElem'' hidx, hv_eq]

private lemma sommersIdxB_of_mem_odd {n : ℕ} (ν : (2 * n + 1).Partition) {v : ℕ}
    (hv : v ∈ ν.oddPartsOddMult) :
    let m := (sommersSortedOddB ν).length - (ν.oddPartsOddMult.filter (v < ·)).card - 1
    m < (sommersSortedOddB ν).length ∧ sommersIdxB ν (m + 1) = v := by
  classical
  have hxs_sort : (sommersSortedOddB ν).Pairwise (· < ·) := sommersSortedOddB_pairwise_lt ν
  obtain ⟨idx, hidx, hv_eq⟩ := List.getElem_of_mem (mem_sommersSortedOddB_iff.mpr hv)
  have hgt : (ν.oddPartsOddMult.filter (v < ·)).card =
      (sommersSortedOddB ν).length - 1 - idx := by
    rw [finset_card_filter_eq_length_filter_sort]
    change ((sommersSortedOddB ν).filter (fun x ↦ decide (v < x))).length = _
    rw [← hv_eq]
    exact list_filter_gt_length_of_getElem hxs_sort hidx
  dsimp only
  have hm_eq : (sommersSortedOddB ν).length - (ν.oddPartsOddMult.filter (v < ·)).card - 1 = idx :=
    by omega
  rw [hm_eq]
  refine ⟨hidx, ?_⟩
  simp only [sommersIdxB, ite_eq_right (by omega : ¬ idx + 1 = 0), add_tsub_cancel_right]
  rw [getD_eq_getElem'' hidx, hv_eq]

/-- **Sommers–Hesselink inclusion in type $C_n$ (`thm:nilp-sommers-in-hesselink`(1))**:
for every type-$C_n$ pre-collapse polarization partition `μ'` at dividing index `2 * k`,
`K(O_{(μ')_C}) ≤ A_P`. -/
theorem sommersKernelC_le_hesselinkSubmoduleC {n : ℕ} {μ' : (2 * n).Partition} {k : ℕ}
    (hpol : μ'.IsPolarizationC k) :
    (μ'.cCollapse (even_two_mul n)).sommersKernelC ≤ hesselinkSubmoduleC μ' k := by
  classical
  set l := μ'.parts.sort (· ≥ ·)
  set μ := μ'.cCollapse (even_two_mul n)
  intro f hf
  rw [mem_hesselinkSubmoduleC_iff]
  rw [mem_sommersKernelC_iff] at hf
  intro j hj
  rw [mem_collapseIdxC] at hj
  dsimp only
  set d1 := (μ.parts.sort (· ≥ ·)).getD (2 * j) 0
  set d2 := (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0
  have hd1 : d1 = l.getD (2 * j) 0 - 1 := by
    change (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 = _
    rw [cCollapse_of_isPolarizationC_getD hpol (2 * j),
      show 2 * (2 * j / 2) = 2 * j by omega,
      ite_eq_left ⟨by omega, hj.2⟩, ite_eq_left (by omega : (2 * j) % 2 = 0)]
  have hd2 : d2 = l.getD (2 * j + 1) 0 + 1 := by
    change (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 = _
    rw [cCollapse_of_isPolarizationC_getD hpol (2 * j + 1),
      show 2 * ((2 * j + 1) / 2) = 2 * j by omega,
      ite_eq_left ⟨by omega, hj.2⟩, ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
  have hodd0 : l.getD (2 * j) 0 % 2 = 1 := hpol.1 (2 * j) (by omega)
  have hodd1 : l.getD (2 * j + 1) 0 % 2 = 1 := hpol.1 (2 * j + 1) (by omega)
  have hj_lt : l.getD (2 * j + 1) 0 < l.getD (2 * j) 0 := hj.2
  have hd2_le_d1 : d2 ≤ d1 := by omega
  have hd2_pos : 0 < d2 := by omega
  have hd1_pos : 0 < d1 := by omega
  have hd1_ev : Even d1 := Nat.even_iff.mpr (by omega)
  have hd2_ev : Even d2 := Nat.even_iff.mpr (by omega)
  have hd1_mem : d1 ∈ μ.distinctEvenParts :=
    (mem_distinctEvenParts μ).mpr ⟨mem_parts_of_getD_pos' μ hd1_pos, hd1_ev⟩
  have hd2_mem : d2 ∈ μ.distinctEvenParts :=
    (mem_distinctEvenParts μ).mpr ⟨mem_parts_of_getD_pos' μ hd2_pos, hd2_ev⟩
  rw [dite_eq_left hd1_mem, dite_eq_left hd2_mem]
  have hanti_l : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' μ' hab
  have hanti_μ : ∀ {a b}, a ≤ b →
      (μ.parts.sort (· ≥ ·)).getD b 0 ≤ (μ.parts.sort (· ≥ ·)).getD a 0 :=
    fun hab ↦ getD_sort_anti' μ hab
  have hlt_prev : ∀ i < 2 * j, d1 < (μ.parts.sort (· ≥ ·)).getD i 0 := by
    intro i hi
    have hle_p : l.getD (2 * j) 0 ≤ l.getD i 0 := hanti_l (by omega)
    have hgi := cCollapse_of_isPolarizationC_getD hpol i
    change (μ.parts.sort (· ≥ ·)).getD i 0 =
      if i < 2 * k ∧ l.getD (2 * (i / 2) + 1) 0 < l.getD (2 * (i / 2)) 0 then
        if i % 2 = 0 then l.getD i 0 - 1 else l.getD i 0 + 1
      else l.getD i 0 at hgi
    rw [hgi]
    by_cases hci : i < 2 * k ∧ l.getD (2 * (i / 2) + 1) 0 < l.getD (2 * (i / 2)) 0
    · rw [ite_eq_left hci]
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · have heq_i : 2 * (i / 2) = i := by omega
        have h1 : l.getD (2 * j) 0 ≤ l.getD (i + 1) 0 := hanti_l (by omega)
        have h2 : l.getD (i + 1) 0 < l.getD i 0 := by rw [heq_i] at hci; exact hci.2
        rw [ite_eq_left hi0]; omega
      · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]; omega
    · rw [ite_eq_right hci]; omega
  have hgt_next : ∀ i, 2 * j + 1 < i → (μ.parts.sort (· ≥ ·)).getD i 0 < d2 := by
    intro i hi
    have hle_n : l.getD i 0 ≤ l.getD (2 * j + 1) 0 := hanti_l (by omega)
    have hgi := cCollapse_of_isPolarizationC_getD hpol i
    change (μ.parts.sort (· ≥ ·)).getD i 0 =
      if i < 2 * k ∧ l.getD (2 * (i / 2) + 1) 0 < l.getD (2 * (i / 2)) 0 then
        if i % 2 = 0 then l.getD i 0 - 1 else l.getD i 0 + 1
      else l.getD i 0 at hgi
    rw [hgi]
    by_cases hci : i < 2 * k ∧ l.getD (2 * (i / 2) + 1) 0 < l.getD (2 * (i / 2)) 0
    · rw [ite_eq_left hci]
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · rw [ite_eq_left hi0]; omega
      · have heq_i : 2 * (i / 2) = i - 1 := by omega
        have h1 : l.getD (i - 1) 0 ≤ l.getD (2 * j + 1) 0 := hanti_l (by omega)
        have hodd_n : l.getD i 0 % 2 = 1 := hpol.1 i hci.1
        have h2 : l.getD i 0 < l.getD (i - 1) 0 := by
          have := hci.2; rw [heq_i, show i - 1 + 1 = i by omega] at this; exact this
        rw [ite_eq_right (by omega : ¬ i % 2 = 0)]; omega
    · rw [ite_eq_right hci]; omega
  have hgt_d1_even : Even (μ.evenPartsOddMult.filter (d1 < ·)).card := by
    have hsum_mod : (μ.evenPartsOddMult.filter (d1 < ·)).card % 2 =
        ((Finset.range (2 * j)).filter fun i ↦
          Even ((μ.parts.sort (· ≥ ·)).getD i 0)).card % 2 := by
      have hcard_i : ((Finset.range (2 * j)).filter fun i ↦
          Even ((μ.parts.sort (· ≥ ·)).getD i 0)).card =
          ∑ x ∈ (μ.evenPartsOddMult.filter (d1 < ·)) ∪ (μ.evenPartsEvenMult.filter (d1 < ·)),
            μ.parts.count x := by
        set S := (Finset.range (2 * j)).filter fun i ↦ Even ((μ.parts.sort (· ≥ ·)).getD i 0)
        rw [Finset.card_eq_sum_card_fiberwise (f := fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0)
          (t := S.image fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0)
          (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
        have him : S.image (fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0) =
            (μ.evenPartsOddMult.filter (d1 < ·)) ∪ (μ.evenPartsEvenMult.filter (d1 < ·)) := by
          ext x
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
            mem_evenPartsOddMult, mem_evenPartsEvenMult]
          constructor
          · rintro ⟨i, ⟨hi, hxi⟩, rfl⟩
            have hgt := hlt_prev i hi
            have hmem : (μ.parts.sort (· ≥ ·)).getD i 0 ∈ μ.parts :=
              mem_parts_of_getD_pos' μ (by omega)
            rcases Nat.even_or_odd
                (μ.parts.count ((μ.parts.sort (· ≥ ·)).getD i 0)) with hev | hodd
            · exact Or.inr ⟨⟨hmem, hxi, hev⟩, hgt⟩
            · exact Or.inl ⟨⟨hmem, hxi, hodd⟩, hgt⟩
          · rintro (⟨⟨hmem, hxev, _⟩, hgt⟩ | ⟨⟨hmem, hxev, _⟩, hgt⟩)
            · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
              have hi_get : (μ.parts.sort (· ≥ ·)).getD i 0 = x := by
                rw [getD_eq_getElem'' hi, heq]
              have hij : i < 2 * j := by
                by_contra hge
                have := hanti_μ (not_lt.mp hge)
                change (μ.parts.sort (· ≥ ·)).getD i 0 ≤ d1 at this; omega
              exact ⟨i, ⟨hij, by rw [hi_get]; exact hxev⟩, hi_get⟩
            · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
              have hi_get : (μ.parts.sort (· ≥ ·)).getD i 0 = x := by
                rw [getD_eq_getElem'' hi, heq]
              have hij : i < 2 * j := by
                by_contra hge
                have := hanti_μ (not_lt.mp hge)
                change (μ.parts.sort (· ≥ ·)).getD i 0 ≤ d1 at this; omega
              exact ⟨i, ⟨hij, by rw [hi_get]; exact hxev⟩, hi_get⟩
        rw [him]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hgt_d1 : d1 < x := by
          rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).2
        have hx_pos : 0 < x := lt_trans hd1_pos hgt_d1
        have hx_ev : Even x := by
          rcases Finset.mem_union.mp hx with h | h
          · exact (mem_evenPartsOddMult μ).mp (Finset.mem_filter.mp h).1 |>.2.1
          · exact (mem_evenPartsEvenMult μ).mp (Finset.mem_filter.mp h).1 |>.2.1
        rw [← count_eq_card_filter_getD' μ hx_pos
          (le_max_left (μ.parts.sort (· ≥ ·)).length (2 * j))]
        congr 1; ext i; simp only [S, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hi, _⟩, rfl⟩; exact ⟨lt_of_lt_of_le hi (le_max_right _ _), rfl⟩
        · rintro ⟨_, heq⟩
          have hij : i < 2 * j := by
            by_contra hge
            have := hanti_μ (not_lt.mp hge)
            change (μ.parts.sort (· ≥ ·)).getD i 0 ≤ d1 at this; omega
          exact ⟨⟨hij, heq ▸ hx_ev⟩, heq⟩
      have hdisj : Disjoint (μ.evenPartsOddMult.filter (d1 < ·))
          (μ.evenPartsEvenMult.filter (d1 < ·)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h1 := (mem_evenPartsOddMult μ).mp (Finset.mem_filter.mp hx1).1 |>.2.2
        have h2 := (mem_evenPartsEvenMult μ).mp (Finset.mem_filter.mp hx2).1 |>.2.2
        exact (Nat.not_even_iff_odd.mpr h1) h2
      have hs1 : (∑ x ∈ μ.evenPartsOddMult.filter (d1 < ·), μ.parts.count x % 2) =
          (μ.evenPartsOddMult.filter (d1 < ·)).card := by
        rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact Nat.odd_iff.mp ((mem_evenPartsOddMult μ).mp (Finset.mem_filter.mp hx).1).2.2
      have hs2 : (∑ x ∈ μ.evenPartsEvenMult.filter (d1 < ·), μ.parts.count x % 2) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        exact Nat.even_iff.mp ((mem_evenPartsEvenMult μ).mp (Finset.mem_filter.mp hx).1).2.2
      have hm1 := Finset.sum_nat_mod (μ.evenPartsOddMult.filter (d1 < ·)) 2 (μ.parts.count ·)
      have hm2 := Finset.sum_nat_mod (μ.evenPartsEvenMult.filter (d1 < ·)) 2 (μ.parts.count ·)
      rw [hcard_i, Finset.sum_union hdisj, Nat.add_mod, hm1, hm2, hs1, hs2]; omega
    have hev_i : Even ((Finset.range (2 * j)).filter fun i ↦
        Even ((μ.parts.sort (· ≥ ·)).getD i 0)).card := by
      apply card_filter_even_of_pairs'' j
      intro t _
      change Even ((μ.parts.sort (· ≥ ·)).getD (2 * t) 0) ↔
        Even ((μ.parts.sort (· ≥ ·)).getD (2 * t + 1) 0)
      have hsp := (isRichardsonTypeC_cCollapse_of_isPolarizationC hpol).isSpecialTypeC
      have hp := ((isSpecialTypeC_iff_pairedParity μ).mp hsp).2.2 t
      simp only [Nat.even_iff]; rw [hp]
    obtain ⟨r, hr⟩ := hev_i
    rw [Nat.even_iff, hsum_mod]; omega
  split_ifs with heq
  · have hcnt2 : μ.parts.count d1 = 2 := by
      have hlen_ge : 2 * j + 2 ≤ (μ.parts.sort (· ≥ ·)).length := by
        by_contra hlt
        have := getD_eq_zero_of_le' (by omega : (μ.parts.sort (· ≥ ·)).length ≤ 2 * j + 1)
        change d2 = 0 at this; omega
      rw [← count_eq_card_filter_getD' μ hd1_pos le_rfl]
      have hEq : ((Finset.range (μ.parts.sort (· ≥ ·)).length).filter fun i ↦
          (μ.parts.sort (· ≥ ·)).getD i 0 = d1) = {2 * j, 2 * j + 1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          by_cases h1 : i < 2 * j
          · have := hlt_prev i h1; omega
          · by_cases h2 : 2 * j + 1 < i
            · have := hgt_next i h2; omega
            · omega
        · rintro (rfl | rfl)
          · exact ⟨by omega, rfl⟩
          · exact ⟨by omega, heq.symm⟩
      rw [hEq, Finset.card_pair (by omega)]
    have hd1_even_mult : d1 ∈ μ.evenPartsEvenMult :=
      (mem_evenPartsEvenMult μ).mpr ⟨(mem_distinctEvenParts μ).mp hd1_mem |>.1, hd1_ev,
        by rw [hcnt2]; exact ⟨1, rfl⟩⟩
    have hd1_not_odd : d1 ∉ μ.evenPartsOddMult := fun hm ↦ by
      have := ((mem_evenPartsOddMult μ).mp hm).2.2
      rw [hcnt2] at this; exact absurd this (by decide)
    have hinter := sommersIdxC_eq_interval μ hd1_pos hd1_not_odd
    have hm_even :
        Even ((sommersSortedOddC μ).length - (μ.evenPartsOddMult.filter (d1 < ·)).card) := by
      have hlen_ev := sommersSortedOddC_length_even μ
      have hgt_ev := Nat.even_iff.mp hgt_d1_even
      have hle : (μ.evenPartsOddMult.filter (d1 < ·)).card ≤ (sommersSortedOddC μ).length := by
        calc (μ.evenPartsOddMult.filter (d1 < ·)).card
            ≤ μ.evenPartsOddMult.card := Finset.card_filter_le _ _
          _ = (μ.evenPartsOddMult.sort (· ≤ ·)).length := (Finset.length_sort _).symm
          _ ≤ (sommersSortedOddC μ).length := by
            simp only [sommersSortedOddC]; split_ifs <;> simp
      exact Nat.even_iff.mpr (by omega)
    exact hf.1 d1 hd1_mem hd1_even_mult _ hinter.1 hm_even hinter.2
  · have hlt_d2_d1 : d2 < d1 := lt_of_le_of_ne hd2_le_d1 (Ne.symm heq)
    have hcnt1_d1 : μ.parts.count d1 = 1 := by
      have hlen_ge : 2 * j + 1 ≤ (μ.parts.sort (· ≥ ·)).length := by
        by_contra hlt
        have := getD_eq_zero_of_le' (by omega : (μ.parts.sort (· ≥ ·)).length ≤ 2 * j)
        change d1 = 0 at this; omega
      rw [← count_eq_card_filter_getD' μ hd1_pos le_rfl]
      have hEq : ((Finset.range (μ.parts.sort (· ≥ ·)).length).filter fun i ↦
          (μ.parts.sort (· ≥ ·)).getD i 0 = d1) = {2 * j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          by_cases h1 : i < 2 * j
          · have := hlt_prev i h1; omega
          · by_cases h2 : i = 2 * j
            · exact h2
            · have := hanti_μ (show 2 * j + 1 ≤ i by omega)
              change (μ.parts.sort (· ≥ ·)).getD i 0 ≤ d2 at this; omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hEq, Finset.card_singleton]
    have hcnt1_d2 : μ.parts.count d2 = 1 := by
      have hlen_ge : 2 * j + 2 ≤ (μ.parts.sort (· ≥ ·)).length := by
        by_contra hlt
        have := getD_eq_zero_of_le' (by omega : (μ.parts.sort (· ≥ ·)).length ≤ 2 * j + 1)
        change d2 = 0 at this; omega
      rw [← count_eq_card_filter_getD' μ hd2_pos le_rfl]
      have hEq : ((Finset.range (μ.parts.sort (· ≥ ·)).length).filter fun i ↦
          (μ.parts.sort (· ≥ ·)).getD i 0 = d2) = {2 * j + 1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          by_cases h1 : i ≤ 2 * j
          · have := hanti_μ h1; change d1 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 at this; omega
          · by_cases h2 : 2 * j + 1 < i
            · have := hgt_next i h2; omega
            · omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hEq, Finset.card_singleton]
    have hd1_odd_mult : d1 ∈ μ.evenPartsOddMult :=
      (mem_evenPartsOddMult μ).mpr ⟨(mem_distinctEvenParts μ).mp hd1_mem |>.1, hd1_ev,
        by rw [hcnt1_d1]; exact ⟨0, rfl⟩⟩
    have hd2_odd_mult : d2 ∈ μ.evenPartsOddMult :=
      (mem_evenPartsOddMult μ).mpr ⟨(mem_distinctEvenParts μ).mp hd2_mem |>.1, hd2_ev,
        by rw [hcnt1_d2]; exact ⟨0, rfl⟩⟩
    have hnone_between : ∀ x ∈ μ.parts, ¬ (d2 < x ∧ x < d1) := by
      intro x hx ⟨hx1, hx2⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hx)
      have hi_get : (μ.parts.sort (· ≥ ·)).getD i 0 = (μ.parts.sort (· ≥ ·))[i] :=
        getD_eq_getElem'' hi
      by_cases hij : i ≤ 2 * j
      · have := hanti_μ hij; rw [hi_get] at this; change d1 ≤ _ at this; omega
      · have := hanti_μ (show 2 * j + 1 ≤ i by omega)
        rw [hi_get] at this; change _ ≤ d2 at this; omega
    have hfilt_eq : μ.evenPartsOddMult.filter (d2 < ·) =
        insert d1 (μ.evenPartsOddMult.filter (d1 < ·)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        by_cases hx1 : d1 < x
        · exact Or.inr ⟨hx, hx1⟩
        · by_cases hxe : x = d1
          · exact Or.inl hxe
          · exfalso; exact hnone_between x ((mem_evenPartsOddMult μ).mp hx).1 ⟨hlt, by omega⟩
      · rintro (rfl | ⟨hx, hx1⟩)
        · exact ⟨hd1_odd_mult, hlt_d2_d1⟩
        · exact ⟨hx, lt_trans hlt_d2_d1 hx1⟩
    have hd1_not_filt : d1 ∉ μ.evenPartsOddMult.filter (d1 < ·) := by simp
    set xs := sommersSortedOddC μ
    set c1 := (μ.evenPartsOddMult.filter (d1 < ·)).card
    have hc2 : (μ.evenPartsOddMult.filter (d2 < ·)).card = c1 + 1 := by
      rw [hfilt_eq, Finset.card_insert_of_notMem hd1_not_filt]
    have hc_le : c1 + 1 ≤ xs.length := by
      calc c1 + 1 = (μ.evenPartsOddMult.filter (d2 < ·)).card := hc2.symm
        _ ≤ μ.evenPartsOddMult.card := Finset.card_filter_le _ _
        _ = (μ.evenPartsOddMult.sort (· ≤ ·)).length := (Finset.length_sort _).symm
        _ ≤ xs.length := by simp only [xs, sommersSortedOddC]; split_ifs <;> simp
    have hidx1 := sommersIdxC_of_mem_odd μ hd1_odd_mult
    have hidx2 := sommersIdxC_of_mem_odd μ hd2_odd_mult
    set m := xs.length - (c1 + 1)
    have hm_lt : m < xs.length := by omega
    have hm_odd : Odd m := by
      have hlen_ev : xs.length % 2 = 0 := sommersSortedOddC_length_even μ
      have hgt_ev : c1 % 2 = 0 := Nat.even_iff.mp hgt_d1_even
      exact Nat.odd_iff.mpr (by change (xs.length - (c1 + 1)) % 2 = 1; omega)
    have hidx_m1 : sommersIdxC μ m = d2 := by
      have hm_pos : 0 < m := by obtain ⟨r, hr⟩ := hm_odd; omega
      have h2' := hidx2.2
      rw [hc2, show (sommersSortedOddC μ).length - (c1 + 1) - 1 + 1 = m by
        change xs.length - (c1 + 1) - 1 + 1 = m; omega] at h2'
      exact h2'
    have hidx_m2 : sommersIdxC μ (m + 1) = d1 := by
      have h1' := hidx1.2
      have heq_idx : (sommersSortedOddC μ).length - (μ.evenPartsOddMult.filter (d1 < ·)).card - 1 +
          1 = m + 1 := by
        change xs.length - c1 - 1 + 1 = m + 1; omega
      rwa [heq_idx] at h1'
    have hsom : sommersDeltaC μ f (m + 1) + sommersTSumC μ f m + sommersDeltaC μ f m = 0 :=
      hf.2 m hm_lt hm_odd
    have hdelta1 : sommersDeltaC μ f (m + 1) = f ⟨d1, hd1_mem⟩ := by
      simp only [sommersDeltaC, hidx_m2]
      rw [ite_eq_right (by change ¬ (m + 1 = 0 ∨ xs.length < m + 1); omega),
        ite_eq_right hd1_pos.ne', dite_eq_left hd1_mem]
    have hdelta2 : sommersDeltaC μ f m = f ⟨d2, hd2_mem⟩ := by
      have hm_pos : 0 < m := by obtain ⟨r, hr⟩ := hm_odd; omega
      simp only [sommersDeltaC, hidx_m1]
      rw [ite_eq_right (by change ¬ (m = 0 ∨ xs.length < m); omega),
        ite_eq_right hd2_pos.ne', dite_eq_left hd2_mem]
    have htsum : sommersTSumC μ f m = 0 := by
      simp only [sommersTSumC]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right (fun hc ↦ ?_)]
      rw [ite_eq_left hm_lt, hidx_m1, hidx_m2] at hc
      exact hnone_between i.val ((mem_distinctEvenParts μ).mp i.property).1 hc.2
    rw [hdelta1, htsum, hdelta2, add_zero] at hsom
    have h2 : f ⟨d1, hd1_mem⟩ + f ⟨d2, hd2_mem⟩ = 0 := hsom
    have hchar : ∀ z : ZMod 2, z + z = 0 := by decide
    calc f ⟨d1, hd1_mem⟩ = f ⟨d1, hd1_mem⟩ + (f ⟨d1, hd1_mem⟩ + f ⟨d2, hd2_mem⟩) := by
          rw [h2, add_zero]
      _ = (f ⟨d1, hd1_mem⟩ + f ⟨d1, hd1_mem⟩) + f ⟨d2, hd2_mem⟩ := by ring
      _ = f ⟨d2, hd2_mem⟩ := by rw [hchar, zero_add]

/-- **Sommers–Hesselink inclusion in type $B_n$ (`thm:nilp-sommers-in-hesselink`(1))**:
for every type-$B_n$ pre-collapse polarization partition `ν'` at dividing index `2 * k + 1`,
`K(O_{(ν')_B}) ≤ A_{{}^L P}`. -/
theorem sommersKernelB_le_hesselinkSubmoduleB {n : ℕ} {ν' : (2 * n + 1).Partition} {k : ℕ}
    (hpol : ν'.IsPolarizationB k) :
    ν'.bCollapse.sommersKernelB ≤ hesselinkSubmoduleB ν' k := by
  classical
  set l := ν'.parts.sort (· ≥ ·)
  set ν := ν'.bCollapse
  intro f hf
  rw [mem_hesselinkSubmoduleB_iff]
  rw [mem_sommersKernelB_iff] at hf
  intro j hj
  rw [mem_collapseIdxB] at hj
  dsimp only
  set d1 := (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0
  set d2 := (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0
  have hd1 : d1 = l.getD (2 * j + 1) 0 - 1 := by
    change (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 = _
    rw [bCollapse_of_isPolarizationB_getD hpol (2 * j + 1),
      show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
      show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega,
      ite_eq_left ⟨by omega, hj.2⟩, ite_eq_left (by omega : (2 * j + 1) % 2 = 1)]
  have hd2 : d2 = l.getD (2 * j + 2) 0 + 1 := by
    change (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 = _
    rw [bCollapse_of_isPolarizationB_getD hpol (2 * j + 2),
      show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
      show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega,
      ite_eq_left ⟨by omega, hj.2⟩, ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
  have hev1 : l.getD (2 * j + 1) 0 % 2 = 0 := hpol.2 (2 * j + 1) (by omega)
  have hev2 : l.getD (2 * j + 2) 0 % 2 = 0 := hpol.2 (2 * j + 2) (by omega)
  have hj_lt : l.getD (2 * j + 2) 0 < l.getD (2 * j + 1) 0 := hj.2
  have hd2_le_d1 : d2 ≤ d1 := by omega
  have hd2_pos : 0 < d2 := by omega
  have hd1_pos : 0 < d1 := by omega
  have hd1_odd : Odd d1 := Nat.odd_iff.mpr (by omega)
  have hd2_odd : Odd d2 := Nat.odd_iff.mpr (by omega)
  have hd1_mem : d1 ∈ ν.distinctOddParts :=
    (mem_distinctOddParts ν).mpr ⟨mem_parts_of_getD_pos' ν hd1_pos, hd1_odd⟩
  have hd2_mem : d2 ∈ ν.distinctOddParts :=
    (mem_distinctOddParts ν).mpr ⟨mem_parts_of_getD_pos' ν hd2_pos, hd2_odd⟩
  rw [dite_eq_left hd1_mem, dite_eq_left hd2_mem]
  have hanti_l : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' ν' hab
  have hanti_ν : ∀ {a b}, a ≤ b →
      (ν.parts.sort (· ≥ ·)).getD b 0 ≤ (ν.parts.sort (· ≥ ·)).getD a 0 :=
    fun hab ↦ getD_sort_anti' ν hab
  have hlt_prev : ∀ i < 2 * j + 1, d1 < (ν.parts.sort (· ≥ ·)).getD i 0 := by
    intro i hi
    have hle_p : l.getD (2 * j + 1) 0 ≤ l.getD i 0 := hanti_l (by omega)
    have hgi := bCollapse_of_isPolarizationB_getD hpol i
    change (ν.parts.sort (· ≥ ·)).getD i 0 =
      if 2 * k + 1 ≤ i ∧ l.getD (2 * ((i - 1) / 2) + 2) 0 < l.getD (2 * ((i - 1) / 2) + 1) 0 then
        if i % 2 = 1 then l.getD i 0 - 1 else l.getD i 0 + 1
      else l.getD i 0 at hgi
    rw [hgi]
    by_cases hci : 2 * k + 1 ≤ i ∧
        l.getD (2 * ((i - 1) / 2) + 2) 0 < l.getD (2 * ((i - 1) / 2) + 1) 0
    · rw [ite_eq_left hci]
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · rw [ite_eq_right (by omega : ¬ i % 2 = 1)]; omega
      · have heq_i1 : 2 * ((i - 1) / 2) + 1 = i := by omega
        have heq_i2 : 2 * ((i - 1) / 2) + 2 = i + 1 := by omega
        have h1 : l.getD (2 * j + 1) 0 ≤ l.getD (i + 1) 0 := hanti_l (by omega)
        have h2 : l.getD (i + 1) 0 < l.getD i 0 := by
          have := hci.2; rw [heq_i1, heq_i2] at this; exact this
        rw [ite_eq_left hi1]; omega
    · rw [ite_eq_right hci]; omega
  have hgt_next : ∀ i, 2 * j + 2 < i → (ν.parts.sort (· ≥ ·)).getD i 0 < d2 := by
    intro i hi
    have hle_n : l.getD i 0 ≤ l.getD (2 * j + 2) 0 := hanti_l (by omega)
    have hgi := bCollapse_of_isPolarizationB_getD hpol i
    change (ν.parts.sort (· ≥ ·)).getD i 0 =
      if 2 * k + 1 ≤ i ∧ l.getD (2 * ((i - 1) / 2) + 2) 0 < l.getD (2 * ((i - 1) / 2) + 1) 0 then
        if i % 2 = 1 then l.getD i 0 - 1 else l.getD i 0 + 1
      else l.getD i 0 at hgi
    rw [hgi]
    by_cases hci : 2 * k + 1 ≤ i ∧
        l.getD (2 * ((i - 1) / 2) + 2) 0 < l.getD (2 * ((i - 1) / 2) + 1) 0
    · rw [ite_eq_left hci]
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · have heq_i1 : 2 * ((i - 1) / 2) + 1 = i - 1 := by omega
        have heq_i2 : 2 * ((i - 1) / 2) + 2 = i := by omega
        have h1 : l.getD (i - 1) 0 ≤ l.getD (2 * j + 2) 0 := hanti_l (by omega)
        have hev_n : l.getD i 0 % 2 = 0 := hpol.2 i (by omega)
        have h2 : l.getD i 0 < l.getD (i - 1) 0 := by
          have := hci.2; rw [heq_i1, heq_i2] at this; exact this
        rw [ite_eq_right (by omega : ¬ i % 2 = 1)]; omega
      · rw [ite_eq_left hi1]; omega
    · rw [ite_eq_right hci]; omega
  have hgt_d1_odd : Odd (ν.oddPartsOddMult.filter (d1 < ·)).card := by
    have hsum_mod : (ν.oddPartsOddMult.filter (d1 < ·)).card % 2 =
        ((Finset.range (2 * j + 1)).filter fun i ↦
          Odd ((ν.parts.sort (· ≥ ·)).getD i 0)).card % 2 := by
      have hcard_i : ((Finset.range (2 * j + 1)).filter fun i ↦
          Odd ((ν.parts.sort (· ≥ ·)).getD i 0)).card =
          ∑ x ∈ (ν.oddPartsOddMult.filter (d1 < ·)) ∪ (ν.oddPartsEvenMult.filter (d1 < ·)),
            ν.parts.count x := by
        set S := (Finset.range (2 * j + 1)).filter fun i ↦ Odd ((ν.parts.sort (· ≥ ·)).getD i 0)
        rw [Finset.card_eq_sum_card_fiberwise (f := fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0)
          (t := S.image fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0)
          (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
        have him : S.image (fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0) =
            (ν.oddPartsOddMult.filter (d1 < ·)) ∪ (ν.oddPartsEvenMult.filter (d1 < ·)) := by
          ext x
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
            mem_oddPartsOddMult, mem_oddPartsEvenMult]
          constructor
          · rintro ⟨i, ⟨hi, hxi⟩, rfl⟩
            have hgt := hlt_prev i hi
            have hmem : (ν.parts.sort (· ≥ ·)).getD i 0 ∈ ν.parts :=
              mem_parts_of_getD_pos' ν (by omega)
            rcases Nat.even_or_odd
                (ν.parts.count ((ν.parts.sort (· ≥ ·)).getD i 0)) with hev | hodd
            · exact Or.inr ⟨⟨hmem, hxi, hev⟩, hgt⟩
            · exact Or.inl ⟨⟨hmem, hxi, hodd⟩, hgt⟩
          · rintro (⟨⟨hmem, hxodd, _⟩, hgt⟩ | ⟨⟨hmem, hxodd, _⟩, hgt⟩)
            · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
              have hi_get : (ν.parts.sort (· ≥ ·)).getD i 0 = x := by
                rw [getD_eq_getElem'' hi, heq]
              have hij : i < 2 * j + 1 := by
                by_contra hge; have := hanti_ν (not_lt.mp hge)
                change (ν.parts.sort (· ≥ ·)).getD i 0 ≤ d1 at this; omega
              exact ⟨i, ⟨hij, by rw [hi_get]; exact hxodd⟩, hi_get⟩
            · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
              have hi_get : (ν.parts.sort (· ≥ ·)).getD i 0 = x := by
                rw [getD_eq_getElem'' hi, heq]
              have hij : i < 2 * j + 1 := by
                by_contra hge; have := hanti_ν (not_lt.mp hge)
                change (ν.parts.sort (· ≥ ·)).getD i 0 ≤ d1 at this; omega
              exact ⟨i, ⟨hij, by rw [hi_get]; exact hxodd⟩, hi_get⟩
        rw [him]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hgt_d1 : d1 < x := by
          rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).2
        have hx_pos : 0 < x := lt_trans hd1_pos hgt_d1
        have hx_odd : Odd x := by
          rcases Finset.mem_union.mp hx with h | h
          · exact (mem_oddPartsOddMult ν).mp (Finset.mem_filter.mp h).1 |>.2.1
          · exact (mem_oddPartsEvenMult ν).mp (Finset.mem_filter.mp h).1 |>.2.1
        rw [← count_eq_card_filter_getD' ν hx_pos
          (le_max_left (ν.parts.sort (· ≥ ·)).length (2 * j + 1))]
        congr 1; ext i; simp only [S, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hi, _⟩, rfl⟩; exact ⟨lt_of_lt_of_le hi (le_max_right _ _), rfl⟩
        · rintro ⟨_, heq⟩
          have hij : i < 2 * j + 1 := by
            by_contra hge; have := hanti_ν (not_lt.mp hge)
            change (ν.parts.sort (· ≥ ·)).getD i 0 ≤ d1 at this; omega
          exact ⟨⟨hij, heq ▸ hx_odd⟩, heq⟩
      have hdisj : Disjoint (ν.oddPartsOddMult.filter (d1 < ·))
          (ν.oddPartsEvenMult.filter (d1 < ·)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h1 := (mem_oddPartsOddMult ν).mp (Finset.mem_filter.mp hx1).1 |>.2.2
        have h2 := (mem_oddPartsEvenMult ν).mp (Finset.mem_filter.mp hx2).1 |>.2.2
        exact (Nat.not_even_iff_odd.mpr h1) h2
      have hs1 : (∑ x ∈ ν.oddPartsOddMult.filter (d1 < ·), ν.parts.count x % 2) =
          (ν.oddPartsOddMult.filter (d1 < ·)).card := by
        rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact Nat.odd_iff.mp ((mem_oddPartsOddMult ν).mp (Finset.mem_filter.mp hx).1).2.2
      have hs2 : (∑ x ∈ ν.oddPartsEvenMult.filter (d1 < ·), ν.parts.count x % 2) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        exact Nat.even_iff.mp ((mem_oddPartsEvenMult ν).mp (Finset.mem_filter.mp hx).1).2.2
      have hm1 := Finset.sum_nat_mod (ν.oddPartsOddMult.filter (d1 < ·)) 2 (ν.parts.count ·)
      have hm2 := Finset.sum_nat_mod (ν.oddPartsEvenMult.filter (d1 < ·)) 2 (ν.parts.count ·)
      rw [hcard_i, Finset.sum_union hdisj, Nat.add_mod, hm1, hm2, hs1, hs2]; omega
    have hodd_i : Odd ((Finset.range (2 * j + 1)).filter fun i ↦
        Odd ((ν.parts.sort (· ≥ ·)).getD i 0)).card := by
      rw [Finset.range_add_one', Finset.filter_insert]
      have h0_odd : Odd ((ν.parts.sort (· ≥ ·)).getD 0 0) := by
        rw [bCollapse_of_isPolarizationB_getD hpol 0, ite_eq_right (by omega)]
        exact Nat.odd_iff.mpr (hpol.1 0 (by omega))
      rw [ite_eq_left h0_odd]
      have hmap : ((Finset.range (2 * j)).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ Odd ((ν.parts.sort (· ≥ ·)).getD i 0)) =
          ((Finset.range (2 * j)).filter fun i ↦
            Odd ((ν.parts.sort (· ≥ ·)).getD (i + 1) 0)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, h'⟩; exact ⟨t, ⟨ht, by simpa using h'⟩, rfl⟩
        · rintro ⟨t, ⟨ht, h'⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, by simpa using h'⟩
      rw [Finset.card_insert_of_notMem (by simp), hmap, Finset.card_map]
      have hev_pair : Even ((Finset.range (2 * j)).filter fun i ↦
          Odd ((ν.parts.sort (· ≥ ·)).getD (i + 1) 0)).card := by
        apply card_filter_even_of_pairs'' j
        intro t _
        change Odd ((ν.parts.sort (· ≥ ·)).getD (2 * t + 1) 0) ↔
          Odd ((ν.parts.sort (· ≥ ·)).getD (2 * t + 2) 0)
        have hsp := (isRichardsonTypeB_bCollapse_of_isPolarizationB hpol).isSpecialTypeB
        have hp := ((isSpecialTypeB_iff_pairedParity ν).mp hsp).2.2 (t + 1) (by omega)
        rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
          show 2 * (t + 1) = 2 * t + 2 by omega] at hp
        simp only [Nat.odd_iff]; rw [hp]
      obtain ⟨r, hr⟩ := hev_pair; exact ⟨r, by omega⟩
    obtain ⟨r, hr⟩ := hodd_i
    rw [Nat.odd_iff, hsum_mod]; omega
  split_ifs with heq
  · have hcnt2 : ν.parts.count d1 = 2 := by
      have hlen_ge : 2 * j + 3 ≤ (ν.parts.sort (· ≥ ·)).length := by
        by_contra hlt
        have := getD_eq_zero_of_le' (by omega : (ν.parts.sort (· ≥ ·)).length ≤ 2 * j + 2)
        change d2 = 0 at this; omega
      rw [← count_eq_card_filter_getD' ν hd1_pos le_rfl]
      have hEq : ((Finset.range (ν.parts.sort (· ≥ ·)).length).filter fun i ↦
          (ν.parts.sort (· ≥ ·)).getD i 0 = d1) = {2 * j + 1, 2 * j + 2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          by_cases h1 : i < 2 * j + 1
          · have := hlt_prev i h1; omega
          · by_cases h2 : 2 * j + 2 < i
            · have := hgt_next i h2; omega
            · omega
        · rintro (rfl | rfl)
          · exact ⟨by omega, rfl⟩
          · exact ⟨by omega, heq.symm⟩
      rw [hEq, Finset.card_pair (by omega)]
    have hd1_even_mult : d1 ∈ ν.oddPartsEvenMult :=
      (mem_oddPartsEvenMult ν).mpr ⟨(mem_distinctOddParts ν).mp hd1_mem |>.1, hd1_odd,
        by rw [hcnt2]; exact ⟨1, rfl⟩⟩
    have hd1_not_odd : d1 ∉ ν.oddPartsOddMult := fun hm ↦ by
      have := ((mem_oddPartsOddMult ν).mp hm).2.2
      rw [hcnt2] at this; exact absurd this (by decide)
    have hinter := sommersIdxB_eq_interval ν hd1_pos hd1_not_odd
    have hm_even :
        Even ((sommersSortedOddB ν).length - (ν.oddPartsOddMult.filter (d1 < ·)).card) := by
      have hlen_odd := sommersSortedOddB_length_odd ν (bCollapse_isEvenPartEvenMult ν')
      have hgt_odd := Nat.odd_iff.mp hgt_d1_odd
      have hle : (ν.oddPartsOddMult.filter (d1 < ·)).card ≤ (sommersSortedOddB ν).length := by
        calc (ν.oddPartsOddMult.filter (d1 < ·)).card
            ≤ ν.oddPartsOddMult.card := Finset.card_filter_le _ _
          _ = (sommersSortedOddB ν).length := (Finset.length_sort _).symm
      exact Nat.even_iff.mpr (by omega)
    exact hf.1 d1 hd1_mem hd1_even_mult _ hinter.1 hm_even hinter.2
  · have hlt_d2_d1 : d2 < d1 := lt_of_le_of_ne hd2_le_d1 (Ne.symm heq)
    have hcnt1_d1 : ν.parts.count d1 = 1 := by
      have hlen_ge : 2 * j + 2 ≤ (ν.parts.sort (· ≥ ·)).length := by
        by_contra hlt
        have := getD_eq_zero_of_le' (by omega : (ν.parts.sort (· ≥ ·)).length ≤ 2 * j + 1)
        change d1 = 0 at this; omega
      rw [← count_eq_card_filter_getD' ν hd1_pos le_rfl]
      have hEq : ((Finset.range (ν.parts.sort (· ≥ ·)).length).filter fun i ↦
          (ν.parts.sort (· ≥ ·)).getD i 0 = d1) = {2 * j + 1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          by_cases h1 : i < 2 * j + 1
          · have := hlt_prev i h1; omega
          · by_cases h2 : i = 2 * j + 1
            · exact h2
            · have := hanti_ν (show 2 * j + 2 ≤ i by omega)
              change (ν.parts.sort (· ≥ ·)).getD i 0 ≤ d2 at this; omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hEq, Finset.card_singleton]
    have hcnt1_d2 : ν.parts.count d2 = 1 := by
      have hlen_ge : 2 * j + 3 ≤ (ν.parts.sort (· ≥ ·)).length := by
        by_contra hlt
        have := getD_eq_zero_of_le' (by omega : (ν.parts.sort (· ≥ ·)).length ≤ 2 * j + 2)
        change d2 = 0 at this; omega
      rw [← count_eq_card_filter_getD' ν hd2_pos le_rfl]
      have hEq : ((Finset.range (ν.parts.sort (· ≥ ·)).length).filter fun i ↦
          (ν.parts.sort (· ≥ ·)).getD i 0 = d2) = {2 * j + 2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          by_cases h1 : i ≤ 2 * j + 1
          · have := hanti_ν h1; change d1 ≤ (ν.parts.sort (· ≥ ·)).getD i 0 at this; omega
          · by_cases h2 : 2 * j + 2 < i
            · have := hgt_next i h2; omega
            · omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hEq, Finset.card_singleton]
    have hd1_odd_mult : d1 ∈ ν.oddPartsOddMult :=
      (mem_oddPartsOddMult ν).mpr ⟨(mem_distinctOddParts ν).mp hd1_mem |>.1, hd1_odd,
        by rw [hcnt1_d1]; exact ⟨0, rfl⟩⟩
    have hd2_odd_mult : d2 ∈ ν.oddPartsOddMult :=
      (mem_oddPartsOddMult ν).mpr ⟨(mem_distinctOddParts ν).mp hd2_mem |>.1, hd2_odd,
        by rw [hcnt1_d2]; exact ⟨0, rfl⟩⟩
    have hnone_between : ∀ x ∈ ν.parts, ¬ (d2 < x ∧ x < d1) := by
      intro x hx ⟨hx1, hx2⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hx)
      have hi_get : (ν.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·))[i] :=
        getD_eq_getElem'' hi
      by_cases hij : i ≤ 2 * j + 1
      · have := hanti_ν hij; rw [hi_get] at this; change d1 ≤ _ at this; omega
      · have := hanti_ν (show 2 * j + 2 ≤ i by omega)
        rw [hi_get] at this; change _ ≤ d2 at this; omega
    have hfilt_eq : ν.oddPartsOddMult.filter (d2 < ·) =
        insert d1 (ν.oddPartsOddMult.filter (d1 < ·)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        by_cases hx1 : d1 < x
        · exact Or.inr ⟨hx, hx1⟩
        · by_cases hxe : x = d1
          · exact Or.inl hxe
          · exfalso; exact hnone_between x ((mem_oddPartsOddMult ν).mp hx).1 ⟨hlt, by omega⟩
      · rintro (rfl | ⟨hx, hx1⟩)
        · exact ⟨hd1_odd_mult, hlt_d2_d1⟩
        · exact ⟨hx, lt_trans hlt_d2_d1 hx1⟩
    have hd1_not_filt : d1 ∉ ν.oddPartsOddMult.filter (d1 < ·) := by simp
    set xs := sommersSortedOddB ν
    set c1 := (ν.oddPartsOddMult.filter (d1 < ·)).card
    have hc2 : (ν.oddPartsOddMult.filter (d2 < ·)).card = c1 + 1 := by
      rw [hfilt_eq, Finset.card_insert_of_notMem hd1_not_filt]
    have hc_le : c1 + 1 ≤ xs.length := by
      calc c1 + 1 = (ν.oddPartsOddMult.filter (d2 < ·)).card := hc2.symm
        _ ≤ ν.oddPartsOddMult.card := Finset.card_filter_le _ _
        _ = xs.length := (Finset.length_sort _).symm
    have hidx1 := sommersIdxB_of_mem_odd ν hd1_odd_mult
    have hidx2 := sommersIdxB_of_mem_odd ν hd2_odd_mult
    set m := xs.length - (c1 + 1)
    have hm_lt : m < xs.length + 1 := by omega
    have hm_odd : Odd m := by
      have hlen_odd : xs.length % 2 = 1 :=
        sommersSortedOddB_length_odd ν (bCollapse_isEvenPartEvenMult ν')
      have hgt_odd : c1 % 2 = 1 := Nat.odd_iff.mp hgt_d1_odd
      exact Nat.odd_iff.mpr (by change (xs.length - (c1 + 1)) % 2 = 1; omega)
    have hm_pos : 0 < m := by obtain ⟨r, hr⟩ := hm_odd; omega
    have hidx_m1 : sommersIdxB ν m = d2 := by
      have h2' := hidx2.2
      rwa [hc2, show (sommersSortedOddB ν).length - (c1 + 1) - 1 + 1 = m by
        change xs.length - (c1 + 1) - 1 + 1 = m; omega] at h2'
    have hidx_m2 : sommersIdxB ν (m + 1) = d1 := by
      have h1' := hidx1.2
      rwa [show (sommersSortedOddB ν).length - (ν.oddPartsOddMult.filter (d1 < ·)).card - 1 + 1 =
        m + 1 by change xs.length - c1 - 1 + 1 = m + 1; omega] at h1'
    have hsom : sommersDeltaB ν f.val (m + 1) + sommersTSumB ν f.val m +
        sommersDeltaB ν f.val m = 0 :=
      hf.2 m hm_lt hm_odd
    have hdelta1 : sommersDeltaB ν f.val (m + 1) = f.val ⟨d1, hd1_mem⟩ := by
      simp only [sommersDeltaB, hidx_m2]
      rw [ite_eq_right (by change ¬ (m + 1 = 0 ∨ xs.length < m + 1); omega), dite_eq_left hd1_mem]
    have hdelta2 : sommersDeltaB ν f.val m = f.val ⟨d2, hd2_mem⟩ := by
      simp only [sommersDeltaB, hidx_m1]
      rw [ite_eq_right (by change ¬ (m = 0 ∨ xs.length < m); omega), dite_eq_left hd2_mem]
    have htsum : sommersTSumB ν f.val m = 0 := by
      simp only [sommersTSumB]; refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hc ↦ ?_
      rw [ite_eq_left (show m < (sommersSortedOddB ν).length by change m < xs.length; omega),
        hidx_m1, hidx_m2] at hc
      exact hnone_between i.val ((mem_distinctOddParts ν).mp i.property).1 hc.2
    rw [hdelta1, htsum, hdelta2, add_zero] at hsom
    have hchar : ∀ z : ZMod 2, z + z = 0 := by decide
    calc f.val ⟨d1, hd1_mem⟩ =
        f.val ⟨d1, hd1_mem⟩ + (f.val ⟨d1, hd1_mem⟩ + f.val ⟨d2, hd2_mem⟩) := by
          rw [hsom, add_zero]
      _ = (f.val ⟨d1, hd1_mem⟩ + f.val ⟨d1, hd1_mem⟩) + f.val ⟨d2, hd2_mem⟩ := by ring
      _ = f.val ⟨d2, hd2_mem⟩ := by rw [hchar, zero_add]

end SommersHesselink

end Nat.Partition
