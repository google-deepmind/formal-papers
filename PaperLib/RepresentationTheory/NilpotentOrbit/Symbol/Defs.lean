/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.RigidSpecial
public import TauCeti.Combinatorics.Young.BetaNumbers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Lusztig Symbols and Transposed Row Counts for Nilpotent Orbits

This module defines classical Lusztig–Springer symbols for partitions in types $B_n$, $C_n$, and
$D_n$, together with type-$D$ rigid partitions `Nat.Partition.IsRigidTypeD`, transposed row lengths
`Nat.Partition.partTailCount` ($L(j) = \sum_{i \ge j} n_i$), and the basic symbol arithmetic and
row-parity invariants.

## Main declarations

- **Type-$D$ rigid partitions**: `Nat.Partition.IsRigidTypeD`, `Nat.Partition.isRigidTypeD_def`,
  `Nat.Partition.isRigidTypeD_iff_forall_fin`, `Nat.Partition.instDecidableIsRigidTypeD`,
  `Nat.Partition.isRigidTypeD_witnesses`.
- **Transposed row lengths and parity theorems**: `Nat.Partition.partTailCount`,
  `Nat.Partition.partTailCount_eq_colLen`, `Nat.Partition.partTailCount_sub_succ`,
  `Nat.Partition.partTailCount_eq_count_ge_list`,
  `Nat.Partition.partTailCount_mod_two_eq_of_isEvenPartEvenMult`,
  `Nat.Partition.partTailCount_mod_two_eq_of_isOddPartEvenMult`,
  `Nat.Partition.odd_partTailCount_one_of_isEvenPartEvenMult`,
  `Nat.Partition.even_partTailCount_one_of_isEvenPartEvenMult`,
  `Nat.Partition.even_partTailCount_last_of_even_head_of_isEvenPartEvenMult`,
  `Nat.Partition.even_partTailCount_last_of_odd_head_of_isOddPartEvenMult`,
  `Nat.Partition.odd_head_of_odd_partTailCount_last`.
- **Classical symbol carrier and operations**: `Nat.Partition.ClassicalSymbol`,
  `Nat.Partition.ClassicalSymbol.zeroShape`, `Nat.Partition.ClassicalSymbol.zipAdd`,
  `Nat.Partition.ClassicalSymbol.sumList`, `Nat.Partition.rightBlock`.
- **Shifted $\beta$-sequences and classical symbols**: `Nat.Partition.shiftedSeq`,
  `Nat.Partition.shiftedSeq_eq_betaNumber`, `Nat.Partition.symbolRowOfVals`,
  `Nat.Partition.symbolOfList`, `Nat.Partition.padEvenLength`, `Nat.Partition.classicalSymbolB`,
  `Nat.Partition.classicalSymbolC`, `Nat.Partition.classicalSymbolD`,
  `Nat.Partition.classicalSymbolB_one`, `Nat.Partition.classicalSymbolC_two_and_one_one`,
  `Nat.Partition.classicalSymbolD_rigid_d4`.

## References

* Bao Shou, Qiao Wu, *Construction of the Symbol Invariant of Partition*, arXiv:1708.07090
  (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Nat.Partition

/-! ### Internal helpers on sorted parts -/

private lemma getD_eq_getElem_s {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_eq_zero_of_le_s {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti_s {n : ℕ} (μ : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    (μ.parts.sort (· ≥ ·)).getD j 0 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 := by
  by_cases hj : j < (μ.parts.sort (· ≥ ·)).length
  · rw [getD_eq_getElem_s (lt_of_le_of_lt hij hj), getD_eq_getElem_s hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ.parts (· ≥ ·)))
        i j (lt_of_le_of_lt hij hj) hj hlt
  · rw [getD_eq_zero_of_le_s (not_lt.mp hj)]
    exact Nat.zero_le _

private lemma mem_sort_parts_iff {n : ℕ} (μ : n.Partition) (x : ℕ) :
    x ∈ μ.parts.sort (· ≥ ·) ↔ x ∈ μ.parts :=
  Multiset.mem_sort (· ≥ ·)

private lemma count_gt_n_eq_zero {n : ℕ} (μ : n.Partition) {a : ℕ} (ha : n < a) :
    μ.parts.count a = 0 := by
  rw [Multiset.count_eq_zero]
  intro hm
  have hle : a ≤ μ.parts.sum := Multiset.le_sum_of_mem hm
  rw [μ.parts_sum] at hle
  omega

private lemma le_head_of_mem_s {n : ℕ} (μ : n.Partition) {a : ℕ} (ha : a ∈ μ.parts) :
    a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((mem_sort_parts_iff μ a).mpr ha)
  have h1 := getD_sort_anti_s μ (Nat.zero_le i)
  rwa [getD_eq_getElem_s hi, heq] at h1

/-! ### 1. Type-$D$ rigid partitions -/

/-- A partition `μ` of `2 * n` is **rigid of type $D_n$** (`def:nilp-rigid-d`) if
`μ ∈ P_1(2n)`, adjacent sorted parts differ by at most `1` (including the smallest part vs `0`),
and no odd part has multiplicity `2`. -/
def IsRigidTypeD {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  μ.IsEvenPartEvenMult ∧
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
    (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2)

@[simp, grind =]
theorem isRigidTypeD_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsRigidTypeD ↔ μ.IsEvenPartEvenMult ∧
      (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
      (∀ a : ℕ, Odd a → μ.parts.count a ≠ 2) :=
  Iff.rfl

/-- Bounded characterization of `IsRigidTypeD` over finite ranges (`isRigidTypeD_def`). -/
theorem isRigidTypeD_iff_forall_fin {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsRigidTypeD ↔ μ.IsEvenPartEvenMult ∧
      (∀ i : Fin ((μ.parts.sort (· ≥ ·)).length + 1),
        (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
      (∀ a : Fin (2 * n + 1), Odd (a : ℕ) → μ.parts.count (a : ℕ) ≠ 2) := by
  rw [isRigidTypeD_def]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i ↦ h2 i, fun a ha ↦ h3 a ha⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i ↦ ?_, fun a ha ↦ ?_⟩⟩
  · by_cases hi : i < (μ.parts.sort (· ≥ ·)).length + 1
    · exact h2 ⟨i, hi⟩
    · rw [getD_eq_zero_of_le_s (by omega)]
      exact Nat.zero_le _
  · by_cases ha_le : a ≤ 2 * n
    · exact h3 ⟨a, Nat.lt_succ_of_le ha_le⟩ ha
    · rw [count_gt_n_eq_zero μ (by omega)]
      omega

instance instDecidableIsRigidTypeD {n : ℕ} (μ : (2 * n).Partition) :
    Decidable μ.IsRigidTypeD :=
  decidable_of_iff _ (isRigidTypeD_iff_forall_fin μ).symm

/-- Positive and negative non-vacuity witnesses for `IsRigidTypeD`: `[3, 2, 2, 1]` is rigid of
type $D_4$, while `[4, 4]` has a gap and is not rigid. -/
theorem isRigidTypeD_witnesses :
    (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition).IsRigidTypeD ∧
      ¬ (ofList [4, 4] (by decide) : (2 * 4).Partition).IsRigidTypeD := by
  refine ⟨?_, ?_⟩
  · have hparts : (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition).parts =
        ({3, 2, 2, 1} : Multiset ℕ) :=
      ofList_parts_of_pos [3, 2, 2, 1] (by decide) (by decide)
    have hsort : (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition).parts.sort (· ≥ ·) =
        [3, 2, 2, 1] :=
      sort_ofList_of_sortedGE_pos [3, 2, 2, 1] (by decide) (by decide) (by decide)
    rw [isRigidTypeD_iff_forall_fin, isEvenPartEvenMult_iff_forall_fin, hsort, hparts]
    decide
  · intro h
    have hgap := (isRigidTypeD_def _).mp h |>.2.1 1
    have hsort : (ofList [4, 4] (by decide) : (2 * 4).Partition).parts.sort (· ≥ ·) = [4, 4] :=
      sort_ofList_of_sortedGE_pos [4, 4] (by decide) (by decide) (by decide)
    rw [hsort] at hgap
    simp at hgap

/-! ### 2. Transposed row lengths (`partTailCount`) and row-parity lemmas -/

/-- The `j`-th transposed row length $L(j) = \sum_{i \ge j} n_i = |\{x \in \mu \mid x \ge j\}|$
(for `j ≥ 1`, the number of parts of `μ` of size at least `j`). -/
def partTailCount {N : ℕ} (μ : N.Partition) (j : ℕ) : ℕ :=
  (μ.parts.filter (j ≤ ·)).card

theorem partTailCount_def {N : ℕ} (μ : N.Partition) (j : ℕ) :
    μ.partTailCount j = (μ.parts.filter (j ≤ ·)).card :=
  rfl

@[simp, grind =]
theorem partTailCount_zero {N : ℕ} (μ : N.Partition) :
    μ.partTailCount 0 = μ.parts.card := by
  simp [partTailCount]

/-- `μ.partTailCount 1` equals the total number of parts `(μ.parts.sort (· ≥ ·)).length`. -/
theorem partTailCount_one {N : ℕ} (μ : N.Partition) :
    μ.partTailCount 1 = (μ.parts.sort (· ≥ ·)).length := by
  rw [partTailCount, Multiset.length_sort]
  have hfilt : μ.parts.filter (1 ≤ ·) = μ.parts :=
    Multiset.filter_eq_self.mpr fun x hx ↦ μ.parts_pos hx
  rw [hfilt]

/-- For `1 ≤ j`, `μ.partTailCount j` agrees with the column length `(j - 1)` of the Young diagram
`YoungDiagram.ofPartition μ`. -/
theorem partTailCount_eq_colLen {N : ℕ} (μ : N.Partition) {j : ℕ} (hj : 1 ≤ j) :
    μ.partTailCount j = (YoungDiagram.ofPartition μ).colLen (j - 1) := by
  rw [partTailCount, YoungDiagram.colLen_ofPartition]
  congr 1
  ext x
  simp only [Multiset.count_filter]
  by_cases hx : j ≤ x <;> by_cases hx1 : j - 1 < x <;> simp [hx, hx1] <;> omega

/-- The difference between consecutive transposed row lengths is the part multiplicity:
`μ.partTailCount j - μ.partTailCount (j + 1) = μ.parts.count j`. -/
theorem partTailCount_sub_succ {N : ℕ} (μ : N.Partition) (j : ℕ) :
    μ.partTailCount j - μ.partTailCount (j + 1) = μ.parts.count j := by
  rw [partTailCount, partTailCount]
  have hsplit : μ.parts.filter (j ≤ ·) =
      μ.parts.filter (· = j) + μ.parts.filter (j + 1 ≤ ·) := by
    ext x
    simp only [Multiset.count_filter, Multiset.count_add]
    by_cases h1 : j ≤ x <;> by_cases h2 : x = j <;> by_cases h3 : j + 1 ≤ x <;>
      simp [h1, h2, h3] <;> omega
  have hc : (μ.parts.filter (· = j)).card = μ.parts.count j := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    ext x
    simp [eq_comm]
  rw [hsplit, Multiset.card_add, hc]
  omega

/-- `μ.partTailCount` is antitone. -/
theorem partTailCount_anti {N : ℕ} (μ : N.Partition) : Antitone μ.partTailCount := by
  intro a b hab
  rw [partTailCount, partTailCount]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
  simp only [Multiset.count_filter]
  split_ifs <;> omega

theorem partTailCount_succ_le {N : ℕ} (μ : N.Partition) (j : ℕ) :
    μ.partTailCount (j + 1) ≤ μ.partTailCount j :=
  μ.partTailCount_anti (Nat.le_succ j)

/-- For `j` strictly above the largest part of `μ`, `μ.partTailCount j = 0`. -/
theorem partTailCount_eq_zero_of_gt_head {N : ℕ} (μ : N.Partition) {j : ℕ}
    (hj : (μ.parts.sort (· ≥ ·)).getD 0 0 < j) :
    μ.partTailCount j = 0 := by
  rw [partTailCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx hle
  have hhead := le_head_of_mem_s μ hx
  omega

/-- `μ.partTailCount j` equals the number of sorted parts of `μ` that are `≥ j`. -/
theorem partTailCount_eq_count_ge_list {N : ℕ} (μ : N.Partition) (j : ℕ) :
    μ.partTailCount j = ((μ.parts.sort (· ≥ ·)).filter (fun x ↦ decide (j ≤ x))).length := by
  rw [partTailCount]
  have hcoe : ∀ xs : List ℕ,
      ((xs : Multiset ℕ).filter (j ≤ ·)).card = (xs.filter fun x ↦ decide (j ≤ x)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a t ih =>
      by_cases ha : j ≤ a <;> simp [ha]
  calc (μ.parts.filter (j ≤ ·)).card
    _ = (((μ.parts.sort (· ≥ ·) : Multiset ℕ)).filter (j ≤ ·)).card := by
      rw [Multiset.sort_eq]
    _ = _ := hcoe _

/-- For an orthogonal partition (`IsEvenPartEvenMult`), `L(j) ≡ L(j + 1) (mod 2)` for every
even `j`. -/
theorem partTailCount_mod_two_eq_of_isEvenPartEvenMult {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsEvenPartEvenMult) {j : ℕ} (hj : Even j) :
    μ.partTailCount j % 2 = μ.partTailCount (j + 1) % 2 := by
  have hsub := partTailCount_sub_succ μ j
  have hle := partTailCount_succ_le μ j
  obtain ⟨k, hk⟩ := hμ j hj
  omega

/-- For a symplectic partition (`IsOddPartEvenMult`), `L(j) ≡ L(j + 1) (mod 2)` for every
odd `j`. -/
theorem partTailCount_mod_two_eq_of_isOddPartEvenMult {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsOddPartEvenMult) {j : ℕ} (hj : Odd j) :
    μ.partTailCount j % 2 = μ.partTailCount (j + 1) % 2 := by
  have hsub := partTailCount_sub_succ μ j
  have hle := partTailCount_succ_le μ j
  obtain ⟨k, hk⟩ := hμ j hj
  omega

/-- Every type-$B_n$ partition (`ν ∈ P_1(2n+1)`) has an odd number of parts (`Odd (L 1)`). -/
theorem odd_partTailCount_one_of_isEvenPartEvenMult {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) :
    Odd (ν.partTailCount 1) := by
  rw [partTailCount_one]
  exact Nat.odd_iff.mpr (length_sort_parts_odd_of_isEvenPartEvenMult ν hν)

/-- Every type-$D_n$ partition (`μ ∈ P_1(2n)`) has an even number of parts (`Even (L 1)`). -/
theorem even_partTailCount_one_of_isEvenPartEvenMult {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) :
    Even (μ.partTailCount 1) := by
  rw [partTailCount_one]
  exact Nat.even_iff.mpr (length_sort_parts_even_of_isEvenPartEvenMult μ hμ)

/-- In an orthogonal partition (`IsEvenPartEvenMult`), if the largest part `m` is even, then
the shortest transposed row `L(m)` is even. -/
theorem even_partTailCount_last_of_even_head_of_isEvenPartEvenMult {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsEvenPartEvenMult) {m : ℕ} (hm : m = (μ.parts.sort (· ≥ ·)).getD 0 0)
    (hme : Even m) :
    Even (μ.partTailCount m) := by
  have hzero : μ.partTailCount (m + 1) = 0 :=
    partTailCount_eq_zero_of_gt_head μ (by omega)
  have hsub := partTailCount_sub_succ μ m
  rw [hzero, Nat.sub_zero] at hsub
  rw [hsub]
  exact hμ m hme

/-- Contrapositive remark for type-$B_n$ partitions: if the shortest transposed row `L(m)` is odd,
then the largest part `m` (the number of transposed rows) must be odd. -/
theorem odd_head_of_odd_partTailCount_last {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsEvenPartEvenMult) {m : ℕ} (hm : m = (μ.parts.sort (· ≥ ·)).getD 0 0)
    (hodd : Odd (μ.partTailCount m)) :
    Odd m := by
  by_contra hne
  have hev := even_partTailCount_last_of_even_head_of_isEvenPartEvenMult hμ hm
    (Nat.not_odd_iff_even.mp hne)
  exact (Nat.not_odd_iff_even.mpr hev) hodd

/-- In a symplectic partition (`IsOddPartEvenMult`), if the largest part `m` is odd, then the
shortest transposed row `L(m)` is even. -/
theorem even_partTailCount_last_of_odd_head_of_isOddPartEvenMult {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsOddPartEvenMult) {m : ℕ} (hm : m = (μ.parts.sort (· ≥ ·)).getD 0 0)
    (hmo : Odd m) :
    Even (μ.partTailCount m) := by
  have hzero : μ.partTailCount (m + 1) = 0 :=
    partTailCount_eq_zero_of_gt_head μ (by omega)
  have hsub := partTailCount_sub_succ μ m
  rw [hzero, Nat.sub_zero] at hsub
  rw [hsub]
  exact hμ m hmo

/-! ### 3. Classical symbol carrier and right-aligned block addition -/

/-- A classical Lusztig–Springer **symbol**, represented by its top row `top` ($\alpha$-entries)
and bottom row `bot` ($\beta$-entries), each listed in nondecreasing order from left to right. -/
@[ext]
structure ClassicalSymbol where
  /-- Top row entries $\alpha_1 \le \alpha_2 \le \cdots$. -/
  top : List ℕ
  /-- Bottom row entries $\beta_1 \le \beta_2 \le \cdots$. -/
  bot : List ℕ
  deriving DecidableEq, Repr

namespace ClassicalSymbol

/-- The zero symbol with top length `tl` and bottom length `bl`. -/
def zeroShape (tl bl : ℕ) : ClassicalSymbol :=
  ⟨List.replicate tl 0, List.replicate bl 0⟩

@[simp, grind =]
theorem zeroShape_top (tl bl : ℕ) :
    (zeroShape tl bl).top = List.replicate tl 0 :=
  rfl

@[simp, grind =]
theorem zeroShape_bot (tl bl : ℕ) :
    (zeroShape tl bl).bot = List.replicate bl 0 :=
  rfl

/-- Componentwise addition of two symbols of matching lengths. -/
def zipAdd (s₁ s₂ : ClassicalSymbol) : ClassicalSymbol :=
  ⟨List.zipWith (· + ·) s₁.top s₂.top, List.zipWith (· + ·) s₁.bot s₂.bot⟩

@[simp, grind =]
theorem zipAdd_top (s₁ s₂ : ClassicalSymbol) :
    (zipAdd s₁ s₂).top = List.zipWith (· + ·) s₁.top s₂.top :=
  rfl

@[simp, grind =]
theorem zipAdd_bot (s₁ s₂ : ClassicalSymbol) :
    (zipAdd s₁ s₂).bot = List.zipWith (· + ·) s₁.bot s₂.bot :=
  rfl

theorem zipAdd_zeroShape_left {tl bl : ℕ} {s : ClassicalSymbol}
    (ht : s.top.length = tl) (hb : s.bot.length = bl) :
    zipAdd (zeroShape tl bl) s = s := by
  ext1
  · apply List.ext_getElem
    · simp [ht]
    · intro i hi1 hi2
      simp only [zipAdd_top, zeroShape_top, List.getElem_zipWith, List.getElem_replicate]
      omega
  · apply List.ext_getElem
    · simp [hb]
    · intro i hi1 hi2
      simp only [zipAdd_bot, zeroShape_bot, List.getElem_zipWith, List.getElem_replicate]
      omega

theorem zipAdd_zeroShape_right {tl bl : ℕ} {s : ClassicalSymbol}
    (ht : s.top.length = tl) (hb : s.bot.length = bl) :
    zipAdd s (zeroShape tl bl) = s := by
  ext1
  · apply List.ext_getElem
    · simp [ht]
    · intro i hi1 hi2
      simp only [zipAdd_top, zeroShape_top, List.getElem_zipWith, List.getElem_replicate]
      omega
  · apply List.ext_getElem
    · simp [hb]
    · intro i hi1 hi2
      simp only [zipAdd_bot, zeroShape_bot, List.getElem_zipWith, List.getElem_replicate]
      omega

theorem zipAdd_comm (s₁ s₂ : ClassicalSymbol) :
    zipAdd s₁ s₂ = zipAdd s₂ s₁ := by
  ext1
  · apply List.ext_getElem
    · simp [min_comm]
    · intro i hi1 hi2
      simp only [zipAdd_top, List.getElem_zipWith]
      exact Nat.add_comm _ _
  · apply List.ext_getElem
    · simp [min_comm]
    · intro i hi1 hi2
      simp only [zipAdd_bot, List.getElem_zipWith]
      exact Nat.add_comm _ _

theorem zipAdd_assoc (s₁ s₂ s₃ : ClassicalSymbol) :
    zipAdd (zipAdd s₁ s₂) s₃ = zipAdd s₁ (zipAdd s₂ s₃) := by
  ext1
  · apply List.ext_getElem
    · simp [min_assoc]
    · intro i hi1 hi2
      simp only [zipAdd_top, List.getElem_zipWith]
      exact Nat.add_assoc _ _ _
  · apply List.ext_getElem
    · simp [min_assoc]
    · intro i hi1 hi2
      simp only [zipAdd_bot, List.getElem_zipWith]
      exact Nat.add_assoc _ _ _

/-- Sum of a list of symbols of target shape `(tl, bl)` via `zipAdd`. -/
def sumList (tl bl : ℕ) (xs : List ClassicalSymbol) : ClassicalSymbol :=
  xs.foldr zipAdd (zeroShape tl bl)

@[simp, grind =]
theorem sumList_nil (tl bl : ℕ) :
    sumList tl bl [] = zeroShape tl bl :=
  rfl

@[simp, grind =]
theorem sumList_cons (tl bl : ℕ) (x : ClassicalSymbol) (xs : List ClassicalSymbol) :
    sumList tl bl (x :: xs) = zipAdd x (sumList tl bl xs) :=
  rfl

theorem sumList_top_length (tl bl : ℕ) (xs : List ClassicalSymbol)
    (hxs : ∀ x ∈ xs, x.top.length = tl) :
    (sumList tl bl xs).top.length = tl := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [sumList_cons, zipAdd_top, List.length_zipWith]
    rw [hxs x (by simp), ih (fun y hy ↦ hxs y (by simp [hy])), min_self]

theorem sumList_bot_length (tl bl : ℕ) (xs : List ClassicalSymbol)
    (hxs : ∀ x ∈ xs, x.bot.length = bl) :
    (sumList tl bl xs).bot.length = bl := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [sumList_cons, zipAdd_bot, List.length_zipWith]
    rw [hxs x (by simp), ih (fun y hy ↦ hxs y (by simp [hy])), min_self]

theorem sumList_append (tl bl : ℕ) (xs ys : List ClassicalSymbol)
    (hxs : ∀ x ∈ xs, x.top.length = tl ∧ x.bot.length = bl)
    (hys : ∀ y ∈ ys, y.top.length = tl ∧ y.bot.length = bl) :
    sumList tl bl (xs ++ ys) = zipAdd (sumList tl bl xs) (sumList tl bl ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sumList_nil]
    rw [zipAdd_zeroShape_left
      (sumList_top_length tl bl ys fun y hy ↦ (hys y hy).1)
      (sumList_bot_length tl bl ys fun y hy ↦ (hys y hy).2)]
  | cons x rest ih =>
    simp only [List.cons_append, sumList_cons]
    rw [ih (fun y hy ↦ hxs y (by simp [hy])), zipAdd_assoc]

theorem sumList_top_getElem (tl bl : ℕ) (xs : List ClassicalSymbol)
    (hxs : ∀ x ∈ xs, x.top.length = tl) {i : ℕ} (hi : i < tl) :
    (sumList tl bl xs).top[i]'(by rw [sumList_top_length tl bl xs hxs]; exact hi) =
      (xs.map fun x ↦ x.top.getD i 0).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : i < x.top.length := by rw [hxs x (by simp)]; exact hi
    simp only [sumList_cons, zipAdd_top, List.getElem_zipWith, List.map_cons, List.sum_cons]
    rw [ih (fun y hy ↦ hxs y (by simp [hy])), getD_eq_getElem_s hx]

theorem sumList_bot_getElem (tl bl : ℕ) (xs : List ClassicalSymbol)
    (hxs : ∀ x ∈ xs, x.bot.length = bl) {i : ℕ} (hi : i < bl) :
    (sumList tl bl xs).bot[i]'(by rw [sumList_bot_length tl bl xs hxs]; exact hi) =
      (xs.map fun x ↦ x.bot.getD i 0).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : i < x.bot.length := by rw [hxs x (by simp)]; exact hi
    simp only [sumList_cons, zipAdd_bot, List.getElem_zipWith, List.map_cons, List.sum_cons]
    rw [ih (fun y hy ↦ hxs y (by simp [hy])), getD_eq_getElem_s hx]

end ClassicalSymbol

/-- A row of length `len` having constant value `val` on a block of width `width` placed `offset`
entries from the right end, and `0` elsewhere:
`0 ... 0 | val ... val (width) | 0 ... 0 (offset)`. -/
def rightBlock (len val width offset : ℕ) : List ℕ :=
  List.replicate (len - offset - width) 0 ++ List.replicate width val ++ List.replicate offset 0

theorem rightBlock_def (len val width offset : ℕ) :
    rightBlock len val width offset =
      List.replicate (len - offset - width) 0 ++ List.replicate width val ++
        List.replicate offset 0 :=
  rfl

@[simp, grind =]
theorem rightBlock_length {len val width offset : ℕ} (hle : width + offset ≤ len) :
    (rightBlock len val width offset).length = len := by
  rw [rightBlock_def, List.length_append, List.length_append,
    List.length_replicate, List.length_replicate, List.length_replicate]
  omega

theorem rightBlock_getElem {len val width offset : ℕ} (hle : width + offset ≤ len)
    {i : ℕ} (hi : i < len) :
    (rightBlock len val width offset)[i]'(by rw [rightBlock_length hle]; exact hi) =
      if len - offset - width ≤ i ∧ i < len - offset then val else 0 := by
  simp only [rightBlock_def]
  by_cases h1 : i < len - offset - width
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate, ite_eq_right (by omega)]
  · by_cases h2 : i < len - offset
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_replicate, ite_eq_left (by omega)]
    · rw [List.getElem_append_right (by simp; omega),
        List.getElem_replicate, ite_eq_right (by omega)]

@[simp]
theorem rightBlock_zero_width (len val offset : ℕ) (hoff : offset ≤ len) :
    rightBlock len val 0 offset = List.replicate len 0 := by
  apply List.ext_getElem
  · rw [rightBlock_length (by omega), List.length_replicate]
  · intro i hi1 hi2
    rw [List.length_replicate] at hi2
    rw [rightBlock_getElem (by omega) hi2, List.getElem_replicate]
    simp

@[simp]
theorem rightBlock_zero_val (len width offset : ℕ) (hle : width + offset ≤ len) :
    rightBlock len 0 width offset = List.replicate len 0 := by
  apply List.ext_getElem
  · rw [rightBlock_length hle, List.length_replicate]
  · intro i hi1 hi2
    rw [List.length_replicate] at hi2
    rw [rightBlock_getElem hle hi2, List.getElem_replicate]
    split_ifs <;> rfl

theorem rightBlock_zipWith_split {len v w offset : ℕ} (hle : w + offset ≤ len) :
    List.zipWith (· + ·) (rightBlock len v offset 0) (rightBlock len v w offset) =
      rightBlock len v (w + offset) 0 := by
  apply List.ext_getElem
  · simp [rightBlock_length (by omega : offset + 0 ≤ len),
      rightBlock_length hle, rightBlock_length (by omega : w + offset + 0 ≤ len)]
  · intro i hi1 hi2
    rw [rightBlock_length (by omega : w + offset + 0 ≤ len)] at hi2
    rw [List.getElem_zipWith, rightBlock_getElem (by omega) hi2,
      rightBlock_getElem hle hi2, rightBlock_getElem (by omega) hi2]
    split_ifs <;> omega

/-! ### 4. Shifted sequence and classical symbols -/

/-- The shifted sequence `l.length - 1 - k + l[k]` for `0 ≤ k < l.length`
(`def:nilp-classical-symbol`). -/
def shiftedSeq (l : List ℕ) : List ℕ :=
  (List.range l.length).map fun k ↦ l.length - 1 - k + l.getD k 0

theorem shiftedSeq_def (l : List ℕ) :
    shiftedSeq l = (List.range l.length).map fun k ↦ l.length - 1 - k + l.getD k 0 :=
  rfl

@[simp, grind =]
theorem shiftedSeq_length (l : List ℕ) : (shiftedSeq l).length = l.length := by
  simp [shiftedSeq_def]

@[simp, grind =]
theorem shiftedSeq_getElem (l : List ℕ) {k : ℕ} (hk : k < l.length) :
    (shiftedSeq l)[k]'(by rw [shiftedSeq_length]; exact hk) =
      l.length - 1 - k + l[k] := by
  simp only [shiftedSeq_def, List.getElem_map, List.getElem_range]
  rw [getD_eq_getElem_s hk]

/-- When `l` is weakly decreasing (`l.SortedGE`), `shiftedSeq l` is strictly decreasing. -/
theorem shiftedSeq_strictAnti_of_sortedGE {l : List ℕ} (hsort : l.SortedGE) :
    (shiftedSeq l).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [shiftedSeq_length] at hi hj
  rw [shiftedSeq_getElem l hi, shiftedSeq_getElem l hj]
  have hle : l[j] ≤ l[i] := (List.pairwise_iff_getElem.mp hsort.pairwise) i j hi hj hij
  omega

/-- Connection to Layer 2 `YoungDiagram.betaNumber`: on the sorted parts of any partition `μ`,
the `k`-th entry of `shiftedSeq` equals `(YoungDiagram.ofPartition μ).betaNumber r k` with
`r = (μ.parts.sort (· ≥ ·)).length`. -/
theorem shiftedSeq_eq_betaNumber {N : ℕ} (μ : N.Partition) {k : ℕ}
    (hk : k < (μ.parts.sort (· ≥ ·)).length) :
    (shiftedSeq (μ.parts.sort (· ≥ ·)))[k]'(by rw [shiftedSeq_length]; exact hk) =
      (YoungDiagram.ofPartition μ).betaNumber (μ.parts.sort (· ≥ ·)).length k := by
  rw [shiftedSeq_getElem _ hk, YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition,
    getD_eq_getElem_s hk, Nat.add_comm]

/-- Maps a strictly increasing sequence `v_0 < v_1 < ...` to `v_i - i`. -/
def symbolRowOfVals (vals : List ℕ) : List ℕ :=
  vals.zipIdx.map fun p ↦ p.1 - p.2

theorem symbolRowOfVals_def (vals : List ℕ) :
    symbolRowOfVals vals = vals.zipIdx.map fun p ↦ p.1 - p.2 :=
  rfl

@[simp, grind =]
theorem symbolRowOfVals_length (vals : List ℕ) :
    (symbolRowOfVals vals).length = vals.length := by
  simp [symbolRowOfVals_def]

@[simp, grind =]
theorem symbolRowOfVals_getElem (vals : List ℕ) {i : ℕ} (hi : i < vals.length) :
    (symbolRowOfVals vals)[i]'(by rw [symbolRowOfVals_length]; exact hi) = vals[i] - i := by
  simp [symbolRowOfVals_def]

/-- When `vals` is strictly increasing, `symbolRowOfVals vals` is weakly increasing (`SortedLE`). -/
theorem symbolRowOfVals_sortedLE_of_strictMono {vals : List ℕ} (hstrict : vals.Pairwise (· < ·)) :
    (symbolRowOfVals vals).SortedLE := by
  rw [List.sortedLE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [symbolRowOfVals_length] at hi hj
  rw [symbolRowOfVals_getElem vals hi, symbolRowOfVals_getElem vals hj]
  have hlt : ∀ a b, (ha : a < vals.length) → (hb : b < vals.length) → a ≤ b →
      vals[a] + (b - a) ≤ vals[b] := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := (List.pairwise_iff_getElem.mp hstrict) (a + d) (a + d + 1)
        (by omega) hb (by omega)
      have heq : a + (d + 1) = a + d + 1 := by omega
      simp only [heq]
      omega
  have := hlt i j hi hj hij.le
  omega

/-- The classical symbol associated with an arbitrary padded part list `l`. -/
def symbolOfList (l : List ℕ) : ClassicalSymbol :=
  let seq := shiftedSeq l
  let odds := ((seq.filter fun x ↦ decide (x % 2 = 1)).reverse).map (· / 2)
  let evens := ((seq.filter fun x ↦ decide (x % 2 = 0)).reverse).map (· / 2)
  ⟨symbolRowOfVals odds, symbolRowOfVals evens⟩

theorem symbolOfList_def (l : List ℕ) :
    symbolOfList l =
      let seq := shiftedSeq l
      let odds := ((seq.filter fun x ↦ decide (x % 2 = 1)).reverse).map (· / 2)
      let evens := ((seq.filter fun x ↦ decide (x % 2 = 0)).reverse).map (· / 2)
      ⟨symbolRowOfVals odds, symbolRowOfVals evens⟩ :=
  rfl

@[simp, grind =]
theorem symbolOfList_top_length (l : List ℕ) :
    (symbolOfList l).top.length =
      ((shiftedSeq l).filter fun x ↦ decide (x % 2 = 1)).length := by
  simp [symbolOfList_def]

@[simp, grind =]
theorem symbolOfList_bot_length (l : List ℕ) :
    (symbolOfList l).bot.length =
      ((shiftedSeq l).filter fun x ↦ decide (x % 2 = 0)).length := by
  simp [symbolOfList_def]

/-- Total number of entries in `symbolOfList l` equals `l.length`. -/
theorem symbolOfList_top_length_add_bot_length (l : List ℕ) :
    (symbolOfList l).top.length + (symbolOfList l).bot.length = l.length := by
  rw [symbolOfList_top_length, symbolOfList_bot_length]
  have hlen : ∀ xs : List ℕ,
      (xs.filter fun x ↦ decide (x % 2 = 1)).length +
        (xs.filter fun x ↦ decide (x % 2 = 0)).length = xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [hm] <;> omega
  rw [hlen, shiftedSeq_length]

private theorem pairwise_strictMono_half_rev_filter {xs : List ℕ} (hanti : xs.Pairwise (· > ·))
    (p : ℕ → Bool) (hmod : ∀ x ∈ xs, p x = true → ∀ y ∈ xs, p y = true → x % 2 = y % 2) :
    (((xs.filter p).reverse).map (· / 2)).Pairwise (· < ·) := by
  have hf : (xs.filter p).Pairwise (· > ·) := hanti.filter p
  have hr : (xs.filter p).reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]
    simpa [gt_iff_lt] using hf
  rw [List.pairwise_iff_getElem] at hr ⊢
  intro i j hi hj hij
  rw [List.length_map] at hi hj
  rw [List.getElem_map, List.getElem_map]
  have hlt := hr i j hi hj hij
  have hmi : (xs.filter p).reverse[i] ∈ xs.filter p :=
    List.mem_reverse.mp (List.getElem_mem hi)
  have hmj : (xs.filter p).reverse[j] ∈ xs.filter p :=
    List.mem_reverse.mp (List.getElem_mem hj)
  rw [List.mem_filter] at hmi hmj
  have heq := hmod _ hmi.1 hmi.2 _ hmj.1 hmj.2
  omega

/-- When `l` is weakly decreasing, `(symbolOfList l).top` is weakly increasing. -/
theorem symbolOfList_top_sortedLE {l : List ℕ} (hsort : l.SortedGE) :
    (symbolOfList l).top.SortedLE := by
  rw [symbolOfList_def]
  apply symbolRowOfVals_sortedLE_of_strictMono
  exact pairwise_strictMono_half_rev_filter (shiftedSeq_strictAnti_of_sortedGE hsort)
    (fun x ↦ decide (x % 2 = 1)) fun x _ hx y _ hy ↦ by simp_all

/-- When `l` is weakly decreasing, `(symbolOfList l).bot` is weakly increasing. -/
theorem symbolOfList_bot_sortedLE {l : List ℕ} (hsort : l.SortedGE) :
    (symbolOfList l).bot.SortedLE := by
  rw [symbolOfList_def]
  apply symbolRowOfVals_sortedLE_of_strictMono
  exact pairwise_strictMono_half_rev_filter (shiftedSeq_strictAnti_of_sortedGE hsort)
    (fun x ↦ decide (x % 2 = 0)) fun x _ hx y _ hy ↦ by simp_all

/-- Pad a list with a single trailing `0` if its length is odd, producing an even-length list
(`def:nilp-classical-symbol` for type $C_n$). -/
def padEvenLength (l : List ℕ) : List ℕ :=
  if l.length % 2 = 1 then l ++ [0] else l

theorem padEvenLength_def (l : List ℕ) :
    padEvenLength l = if l.length % 2 = 1 then l ++ [0] else l :=
  rfl

/-- `padEvenLength l` always has even length. -/
@[simp, grind =]
theorem padEvenLength_length_even (l : List ℕ) : (padEvenLength l).length % 2 = 0 := by
  rw [padEvenLength_def]
  split_ifs with h
  · simp only [List.length_append, List.length_singleton]
    omega
  · omega

/-- `padEvenLength` preserves `SortedGE`. -/
theorem padEvenLength_sortedGE {l : List ℕ} (hsort : l.SortedGE) :
    (padEvenLength l).SortedGE := by
  rw [padEvenLength_def]
  split_ifs
  · rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    exact ⟨hsort.pairwise, by simp, fun a _ b hb ↦ by simp at hb; omega⟩
  · exact hsort

/-- The **type-$B_n$ classical symbol** of `ν : (2 * n + 1).Partition`
(`def:nilp-classical-symbol`). -/
def classicalSymbolB {n : ℕ} (ν : (2 * n + 1).Partition) : ClassicalSymbol :=
  symbolOfList (ν.parts.sort (· ≥ ·))

theorem classicalSymbolB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.classicalSymbolB = symbolOfList (ν.parts.sort (· ≥ ·)) :=
  rfl

/-- The **type-$C_n$ classical symbol** of `μ : (2 * n).Partition`
(`def:nilp-classical-symbol`). -/
def classicalSymbolC {n : ℕ} (μ : (2 * n).Partition) : ClassicalSymbol :=
  symbolOfList (padEvenLength (μ.parts.sort (· ≥ ·)))

theorem classicalSymbolC_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.classicalSymbolC = symbolOfList (padEvenLength (μ.parts.sort (· ≥ ·))) :=
  rfl

/-- The **type-$D_n$ classical symbol** of `μ : (2 * n).Partition`
(`def:nilp-classical-symbol`). -/
def classicalSymbolD {n : ℕ} (μ : (2 * n).Partition) : ClassicalSymbol :=
  symbolOfList (μ.parts.sort (· ≥ ·) ++ [0])

theorem classicalSymbolD_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.classicalSymbolD = symbolOfList (μ.parts.sort (· ≥ ·) ++ [0]) :=
  rfl

/-- Concrete verification on the $B_0$ partition `[1]`: its symbol is `([0], [])`. -/
theorem classicalSymbolB_one :
    (ofList [1] (by decide) : (2 * 0 + 1).Partition).classicalSymbolB = ⟨[0], []⟩ := by
  have hsort : (ofList [1] (by decide) : (2 * 0 + 1).Partition).parts.sort (· ≥ ·) = [1] :=
    sort_ofList_of_sortedGE_pos [1] (by decide) (by decide) (by decide)
  rw [classicalSymbolB_def, hsort]
  decide

/-- Concrete verification on the $C_1$ partitions `[2]` and `[1, 1]`. -/
theorem classicalSymbolC_two_and_one_one :
    (ofList [2] (by decide) : (2 * 1).Partition).classicalSymbolC = ⟨[1], [0]⟩ ∧
      (ofList [1, 1] (by decide) : (2 * 1).Partition).classicalSymbolC = ⟨[0], [1]⟩ := by
  have hs1 : (ofList [2] (by decide) : (2 * 1).Partition).parts.sort (· ≥ ·) = [2] :=
    sort_ofList_of_sortedGE_pos [2] (by decide) (by decide) (by decide)
  have hs2 : (ofList [1, 1] (by decide) : (2 * 1).Partition).parts.sort (· ≥ ·) = [1, 1] :=
    sort_ofList_of_sortedGE_pos [1, 1] (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [classicalSymbolC_def, hs1, padEvenLength_def]
    decide
  · rw [classicalSymbolC_def, hs2, padEvenLength_def]
    decide

/-- Concrete verification on the $D_4$ rigid partition `[3, 2, 2, 1]`: its symbol is
`([2, 2], [0, 0, 0])`. -/
theorem classicalSymbolD_rigid_d4 :
    (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition).classicalSymbolD =
      ⟨[2, 2], [0, 0, 0]⟩ := by
  have hsort : (ofList [3, 2, 2, 1] (by decide) : (2 * 4).Partition).parts.sort (· ≥ ·) =
      [3, 2, 2, 1] :=
    sort_ofList_of_sortedGE_pos [3, 2, 2, 1] (by decide) (by decide) (by decide)
  rw [classicalSymbolD_def, hsort]
  decide

end Nat.Partition
