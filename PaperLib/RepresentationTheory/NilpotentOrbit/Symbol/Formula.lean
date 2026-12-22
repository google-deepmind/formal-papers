/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Table

/-!
# Closed Building-Block Formulas and Rigid Inequalities for Classical Lusztig Symbols

This module derives Shou--Wu's closed building-block formulas for classical Lusztig--Springer
symbols in types $B_n$, $C_n$, and $D_n$ from the column-by-column table formula via Abel
summation (summation by parts), and deduces the symbol row inequalities for rigid partitions.

## Main declarations

- **Building-block operators and width identity**: `Nat.Partition.tailDelta`,
  `Nat.Partition.tailDelta_def`, `Nat.Partition.tailSp`, `Nat.Partition.tailSp_def`,
  `Nat.Partition.blockWidth`, `Nat.Partition.blockWidth_def`,
  `Nat.Partition.two_mul_blockWidth_partTailCount_eq`,
  `Nat.Partition.two_mul_blockWidth_partTailCount_int_eq`,
  `Nat.Partition.two_mul_blockWidth_partTailCount_eq_of_le`.
- **Closed building-block symbols (`thm:nilp-symbol-closed-formulas`(1)--(3))**:
  `Nat.Partition.closedBlockPairTerm`, `Nat.Partition.closedBlockPairTerm_def`,
  `Nat.Partition.closedBlockPairTerm_top_length`,
  `Nat.Partition.closedBlockPairTerm_bot_length`,
  `Nat.Partition.closedBlockPairTerm_top_getElem`,
  `Nat.Partition.closedBlockPairTerm_bot_getElem`,
  `Nat.Partition.closedBlockSymbolBD`, `Nat.Partition.closedBlockSymbolBD_def`,
  `Nat.Partition.closedBlockSymbolBD_top_length`,
  `Nat.Partition.closedBlockSymbolBD_bot_length`,
  `Nat.Partition.closedSymbolB`, `Nat.Partition.closedSymbolB_def`,
  `Nat.Partition.closedSymbolB_top_length`, `Nat.Partition.closedSymbolB_bot_length`,
  `Nat.Partition.closedSymbolD`, `Nat.Partition.closedSymbolD_def`,
  `Nat.Partition.closedSymbolD_top_length`, `Nat.Partition.closedSymbolD_bot_length`,
  `Nat.Partition.closedSymbolC`, `Nat.Partition.closedSymbolC_def`,
  `Nat.Partition.closedSymbolC_top_length`, `Nat.Partition.closedSymbolC_bot_length`.
- **Abel summation and equivalence with `tableSymbol` and `classicalSymbol`**:
  `Nat.Partition.abel_sum_rightBlock`,
  `Nat.Partition.closedSymbolB_eq_tableSymbol`,
  `Nat.Partition.closedSymbolB_eq_classicalSymbolB`,
  `Nat.Partition.closedSymbolC_eq_tableSymbol`,
  `Nat.Partition.closedSymbolC_eq_classicalSymbolC`,
  `Nat.Partition.closedSymbolD_eq_tableSymbol`,
  `Nat.Partition.closedSymbolD_eq_classicalSymbolD`.
- **Rigid symbol inequalities (`thm:nilp-symbol-closed-formulas`(4))**:
  `Nat.Partition.classicalSymbolB_alpha_succ_le_beta_of_no_gap`,
  `Nat.Partition.classicalSymbolB_alpha_succ_le_beta`,
  `Nat.Partition.classicalSymbolB_top_zero_of_no_gap`,
  `Nat.Partition.classicalSymbolB_top_zero`,
  `Nat.Partition.classicalSymbolD_beta_succ_le_alpha`,
  `Nat.Partition.classicalSymbolC_beta_le_alpha_of_odd_tailCounts`,
  `Nat.Partition.classicalSymbolC_alpha_le_beta_of_even_tailCounts`.

## References

* Bao Shou, Qiao Wu, *Construction of the Symbol Invariant of Partition*, arXiv:1708.07090
  (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Nat.Partition

/-! ### 1. Building-block functions and closed-formula APIs -/

/-- Parity remainder $\Delta(j) = L(j) \bmod 2 \in \{0, 1\}$ of a transposed row-length
function `tail`. -/
def tailDelta (tail : ℕ → ℕ) (j : ℕ) : ℕ := tail j % 2

theorem tailDelta_def (tail : ℕ → ℕ) (j : ℕ) : tailDelta tail j = tail j % 2 := rfl

/-- Half-floor $Sp(j) = \lfloor L(j) / 2 \rfloor$ of a transposed row-length function `tail`. -/
def tailSp (tail : ℕ → ℕ) (j : ℕ) : ℕ := tail j / 2

theorem tailSp_def (tail : ℕ → ℕ) (j : ℕ) : tailSp tail j = tail j / 2 := rfl

/-- Pair-rectangle width $W(k) = Sp(k - 1) - Sp(k + 1)$ of a transposed row-length function
`tail`. -/
def blockWidth (tail : ℕ → ℕ) (k : ℕ) : ℕ := tailSp tail (k - 1) - tailSp tail (k + 1)

theorem blockWidth_def (tail : ℕ → ℕ) (k : ℕ) :
    blockWidth tail k = tailSp tail (k - 1) - tailSp tail (k + 1) := rfl

/-- When `2 ≤ k` and `μ.parts.count k` is even, `2 * blockWidth μ.partTailCount k` equals
`μ.parts.count k + tailDelta μ.partTailCount k + μ.parts.count (k - 1) -
tailDelta μ.partTailCount (k - 1)` (the outer subtraction avoids `ℕ` truncation when
`μ.parts.count (k - 1) = 0` and `tailDelta μ.partTailCount (k - 1) = 1`). -/
theorem two_mul_blockWidth_partTailCount_eq {N : ℕ} (μ : N.Partition) {k : ℕ}
    (hk : 2 ≤ k) (hcnt : μ.parts.count k % 2 = 0) :
    2 * blockWidth μ.partTailCount k =
      μ.parts.count k + tailDelta μ.partTailCount k + μ.parts.count (k - 1) -
        tailDelta μ.partTailCount (k - 1) := by
  rw [blockWidth_def, tailSp_def, tailSp_def, tailDelta_def, tailDelta_def]
  have hsub1 : μ.partTailCount (k - 1) - μ.partTailCount k = μ.parts.count (k - 1) := by
    have h := partTailCount_sub_succ μ (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hsub2 := partTailCount_sub_succ μ k
  have hle1 := μ.partTailCount_anti (show k - 1 ≤ k by omega)
  have hle2 := μ.partTailCount_anti (show k ≤ k + 1 by omega)
  omega

/-- Integer form of `two_mul_blockWidth_partTailCount_eq` matching the parenthesized grouping
`(m_k + Δ(k)) + (m_{k-1} - Δ(k - 1))`. -/
theorem two_mul_blockWidth_partTailCount_int_eq {N : ℕ} (μ : N.Partition) {k : ℕ}
    (hk : 2 ≤ k) (hcnt : μ.parts.count k % 2 = 0) :
    (2 * blockWidth μ.partTailCount k : ℤ) =
      ((μ.parts.count k : ℤ) + tailDelta μ.partTailCount k) +
        ((μ.parts.count (k - 1) : ℤ) - tailDelta μ.partTailCount (k - 1)) := by
  have hnat := two_mul_blockWidth_partTailCount_eq μ hk hcnt
  have hsub1 : μ.partTailCount (k - 1) - μ.partTailCount k = μ.parts.count (k - 1) := by
    have h := partTailCount_sub_succ μ (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hsub2 := partTailCount_sub_succ μ k
  have hle1 := μ.partTailCount_anti (show k - 1 ≤ k by omega)
  have hle2 := μ.partTailCount_anti (show k ≤ k + 1 by omega)
  rw [tailDelta_def, tailDelta_def] at hnat ⊢; omega

/-- Guarded `ℕ`-subtraction form of `two_mul_blockWidth_partTailCount_eq` when
`tailDelta μ.partTailCount (k - 1) ≤ μ.parts.count (k - 1)`. -/
theorem two_mul_blockWidth_partTailCount_eq_of_le {N : ℕ} (μ : N.Partition) {k : ℕ}
    (hk : 2 ≤ k) (hcnt : μ.parts.count k % 2 = 0)
    (hle : tailDelta μ.partTailCount (k - 1) ≤ μ.parts.count (k - 1)) :
    2 * blockWidth μ.partTailCount k =
      (μ.parts.count k + tailDelta μ.partTailCount k) +
        (μ.parts.count (k - 1) - tailDelta μ.partTailCount (k - 1)) := by
  have h := two_mul_blockWidth_partTailCount_eq μ hk hcnt; omega

/-- One building-block summand combining a symmetric pair-rectangle `rect` of value `val`,
width `width`, and right offset `sp` with a parity-offset `1`-block of width `dw` on the top row
(when `topFlag = true`) or bottom row (when `topFlag = false`). -/
def closedBlockPairTerm (tl bl val width sp dw : ℕ) (topFlag : Bool) : ClassicalSymbol :=
  let rect : ClassicalSymbol := ⟨rightBlock tl val width sp, rightBlock bl val width sp⟩
  let deltaBlk : ClassicalSymbol :=
    if topFlag then ⟨rightBlock tl 1 dw sp, List.replicate bl 0⟩
    else ⟨List.replicate tl 0, rightBlock bl 1 dw sp⟩
  rect.zipAdd deltaBlk

theorem closedBlockPairTerm_def (tl bl val width sp dw : ℕ) (topFlag : Bool) :
    closedBlockPairTerm tl bl val width sp dw topFlag =
      let rect : ClassicalSymbol := ⟨rightBlock tl val width sp, rightBlock bl val width sp⟩
      let deltaBlk : ClassicalSymbol :=
        if topFlag then ⟨rightBlock tl 1 dw sp, List.replicate bl 0⟩
        else ⟨List.replicate tl 0, rightBlock bl 1 dw sp⟩
      rect.zipAdd deltaBlk := rfl

@[simp, grind =]
theorem closedBlockPairTerm_top_length {tl bl val width sp dw : ℕ} {topFlag : Bool}
    (hw : width + sp ≤ tl) (hdw : topFlag = true → dw + sp ≤ tl) :
    (closedBlockPairTerm tl bl val width sp dw topFlag).top.length = tl := by
  rw [closedBlockPairTerm_def]; dsimp only
  rw [ClassicalSymbol.zipAdd_top, List.length_zipWith, rightBlock_length hw]
  cases topFlag <;> simp [rightBlock_length, hdw]

@[simp, grind =]
theorem closedBlockPairTerm_bot_length {tl bl val width sp dw : ℕ} {topFlag : Bool}
    (hw : width + sp ≤ bl) (hdw : topFlag = false → dw + sp ≤ bl) :
    (closedBlockPairTerm tl bl val width sp dw topFlag).bot.length = bl := by
  rw [closedBlockPairTerm_def]; dsimp only
  rw [ClassicalSymbol.zipAdd_bot, List.length_zipWith, rightBlock_length hw]
  cases topFlag <;> simp [rightBlock_length, hdw]

/-- Elementwise evaluation of the top row of `closedBlockPairTerm`. -/
theorem closedBlockPairTerm_top_getElem {tl bl val width sp dw : ℕ} {topFlag : Bool}
    (hw : width + sp ≤ tl) (hdw : topFlag = true → dw + sp ≤ tl) {i : ℕ} (hi : i < tl) :
    (closedBlockPairTerm tl bl val width sp dw topFlag).top[i]'(by
      rw [closedBlockPairTerm_top_length hw hdw]; exact hi) =
      (if tl - sp - width ≤ i ∧ i < tl - sp then val else 0) +
        if topFlag = true ∧ tl - sp - dw ≤ i ∧ i < tl - sp then 1 else 0 := by
  simp only [closedBlockPairTerm_def, ClassicalSymbol.zipAdd_top, List.getElem_zipWith]
  rw [rightBlock_getElem hw hi]
  cases topFlag with
  | false => simp
  | true => simp only [↓reduceIte, true_and]; rw [rightBlock_getElem (hdw rfl) hi]

/-- Elementwise evaluation of the bottom row of `closedBlockPairTerm`. -/
theorem closedBlockPairTerm_bot_getElem {tl bl val width sp dw : ℕ} {topFlag : Bool}
    (hw : width + sp ≤ bl) (hdw : topFlag = false → dw + sp ≤ bl) {i : ℕ} (hi : i < bl) :
    (closedBlockPairTerm tl bl val width sp dw topFlag).bot[i]'(by
      rw [closedBlockPairTerm_bot_length hw hdw]; exact hi) =
      (if bl - sp - width ≤ i ∧ i < bl - sp then val else 0) +
        if topFlag = false ∧ bl - sp - dw ≤ i ∧ i < bl - sp then 1 else 0 := by
  simp only [closedBlockPairTerm_def, ClassicalSymbol.zipAdd_bot, List.getElem_zipWith]
  rw [rightBlock_getElem hw hi]
  cases topFlag with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    rw [rightBlock_getElem (hdw rfl) hi]
  | true => simp

/-- The common building-block sum for types $B_n$ and $D_n$, summing `closedBlockPairTerm`
over pairs `(2j, 2j + 1)` for `1 ≤ j ≤ (m + 1) / 2`. -/
def closedBlockSymbolBD {N : ℕ} (μ : N.Partition) (tl bl m : ℕ) : ClassicalSymbol :=
  ClassicalSymbol.sumList tl bl ((List.range' 1 ((m + 1) / 2)).map fun j ↦
    closedBlockPairTerm tl bl (j - 1) (blockWidth μ.partTailCount (2 * j))
      (tailSp μ.partTailCount (2 * j + 1))
      (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1))
      (decide (tailDelta μ.partTailCount (2 * j + 1) = 1)))

theorem closedBlockSymbolBD_def {N : ℕ} (μ : N.Partition) (tl bl m : ℕ) :
    closedBlockSymbolBD μ tl bl m =
      ClassicalSymbol.sumList tl bl ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        closedBlockPairTerm tl bl (j - 1) (blockWidth μ.partTailCount (2 * j))
          (tailSp μ.partTailCount (2 * j + 1))
          (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1))
          (decide (tailDelta μ.partTailCount (2 * j + 1) = 1))) := rfl

private lemma mem_range'_one_ge {j n : ℕ} (hj : j ∈ List.range' 1 n) : 1 ≤ j := by
  obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hj; omega

private lemma closedBlock_width_sp_le {N : ℕ} (μ : N.Partition) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (tailSp μ.partTailCount a - tailSp μ.partTailCount b) + tailSp μ.partTailCount b ≤
      μ.partTailCount 1 / 2 := by
  rw [tailSp_def, tailSp_def]
  have h1 := μ.partTailCount_anti ha; have h2 := μ.partTailCount_anti hab; omega

private lemma closedBlock_dw_sp_top_le {N : ℕ} (μ : N.Partition) {k : ℕ}
    (hk : 1 ≤ k) (hflag : decide (tailDelta μ.partTailCount (k + 1) = 1) = true) :
    (μ.parts.count k / 2 + tailDelta μ.partTailCount (k + 1)) +
        tailSp μ.partTailCount (k + 1) ≤
      (μ.partTailCount 1 + 1) / 2 := by
  rw [tailDelta_def] at hflag; rw [tailDelta_def, tailSp_def]
  have hmod : μ.partTailCount (k + 1) % 2 = 1 := of_decide_eq_true hflag
  have hsub := partTailCount_sub_succ μ k
  have hle1 := μ.partTailCount_anti hk
  have hle2 := μ.partTailCount_anti (show k ≤ k + 1 by omega); omega

private lemma closedBlock_dw_sp_bot_le {N : ℕ} (μ : N.Partition) {k : ℕ}
    (hk : 1 ≤ k) (hflag : decide (tailDelta μ.partTailCount (k + 1) = 1) = false) :
    (μ.parts.count k / 2 + tailDelta μ.partTailCount (k + 1)) +
        tailSp μ.partTailCount (k + 1) ≤
      μ.partTailCount 1 / 2 := by
  rw [tailDelta_def] at hflag; rw [tailDelta_def, tailSp_def]
  have hne : μ.partTailCount (k + 1) % 2 ≠ 1 := fun h ↦ by simp [h] at hflag
  have hsub := partTailCount_sub_succ μ k
  have hle1 := μ.partTailCount_anti hk
  have hle2 := μ.partTailCount_anti (show k ≤ k + 1 by omega); omega

private lemma closedBlockBD_top_bounds {N : ℕ} (μ : N.Partition) {tl j : ℕ}
    (hj : 1 ≤ j) (htl : (μ.partTailCount 1 + 1) / 2 ≤ tl) :
    blockWidth μ.partTailCount (2 * j) + tailSp μ.partTailCount (2 * j + 1) ≤ tl ∧
      (decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = true →
        μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1) +
          tailSp μ.partTailCount (2 * j + 1) ≤ tl) := by
  have hw := closedBlock_width_sp_le μ (a := 2 * j - 1) (b := 2 * j + 1) (by omega) (by omega)
  rw [← blockWidth_def] at hw
  exact ⟨by omega, fun hf ↦ le_trans (closedBlock_dw_sp_top_le μ (by omega) hf) htl⟩

private lemma closedBlockBD_bot_bounds {N : ℕ} (μ : N.Partition) {bl j : ℕ}
    (hj : 1 ≤ j) (hbl : μ.partTailCount 1 / 2 ≤ bl) :
    blockWidth μ.partTailCount (2 * j) + tailSp μ.partTailCount (2 * j + 1) ≤ bl ∧
      (decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = false →
        μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1) +
          tailSp μ.partTailCount (2 * j + 1) ≤ bl) := by
  have hw := closedBlock_width_sp_le μ (a := 2 * j - 1) (b := 2 * j + 1) (by omega) (by omega)
  rw [← blockWidth_def] at hw
  exact ⟨by omega, fun hf ↦ le_trans (closedBlock_dw_sp_bot_le μ (by omega) hf) hbl⟩

@[simp, grind =]
theorem closedBlockSymbolBD_top_length {N : ℕ} (μ : N.Partition) (tl bl m : ℕ)
    (htl : (μ.partTailCount 1 + 1) / 2 ≤ tl) :
    (closedBlockSymbolBD μ tl bl m).top.length = tl := by
  rw [closedBlockSymbolBD_def]
  refine ClassicalSymbol.sumList_top_length tl bl _ fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hb := closedBlockBD_top_bounds μ (mem_range'_one_ge hj) htl
  exact closedBlockPairTerm_top_length hb.1 hb.2

@[simp, grind =]
theorem closedBlockSymbolBD_bot_length {N : ℕ} (μ : N.Partition) (tl bl m : ℕ)
    (hbl : μ.partTailCount 1 / 2 ≤ bl) :
    (closedBlockSymbolBD μ tl bl m).bot.length = bl := by
  rw [closedBlockSymbolBD_def]
  refine ClassicalSymbol.sumList_bot_length tl bl _ fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hb := closedBlockBD_bot_bounds μ (mem_range'_one_ge hj) hbl
  exact closedBlockPairTerm_bot_length hb.1 hb.2

/-- Closed building-block symbol formula in type $B_n$ (`thm:nilp-symbol-closed-formulas`(1)). -/
def closedSymbolB {n : ℕ} (ν : (2 * n + 1).Partition) (m : ℕ) : ClassicalSymbol :=
  ClassicalSymbol.zipAdd
    ⟨List.replicate ((ν.partTailCount 1 + 1) / 2) 0,
      List.replicate ((ν.partTailCount 1 - 1) / 2) 1⟩
    (closedBlockSymbolBD ν ((ν.partTailCount 1 + 1) / 2) ((ν.partTailCount 1 - 1) / 2) m)

theorem closedSymbolB_def {n : ℕ} (ν : (2 * n + 1).Partition) (m : ℕ) :
    closedSymbolB ν m =
      ClassicalSymbol.zipAdd
        ⟨List.replicate ((ν.partTailCount 1 + 1) / 2) 0,
          List.replicate ((ν.partTailCount 1 - 1) / 2) 1⟩
        (closedBlockSymbolBD ν ((ν.partTailCount 1 + 1) / 2)
          ((ν.partTailCount 1 - 1) / 2) m) := rfl

@[simp, grind =]
theorem closedSymbolB_top_length {n : ℕ} (ν : (2 * n + 1).Partition) (m : ℕ) :
    (closedSymbolB ν m).top.length = (ν.partTailCount 1 + 1) / 2 := by
  rw [closedSymbolB_def, ClassicalSymbol.zipAdd_top, List.length_zipWith,
    List.length_replicate, closedBlockSymbolBD_top_length _ _ _ _ le_rfl, min_self]

theorem closedSymbolB_bot_length {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) (m : ℕ) :
    (closedSymbolB ν m).bot.length = (ν.partTailCount 1 - 1) / 2 := by
  obtain ⟨k, hk⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν
  rw [closedSymbolB_def, ClassicalSymbol.zipAdd_bot, List.length_zipWith,
    List.length_replicate, closedBlockSymbolBD_bot_length _ _ _ _ (by omega), min_self]

/-- Closed building-block symbol formula in type $D_n$ (`thm:nilp-symbol-closed-formulas`(2)). -/
def closedSymbolD {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) : ClassicalSymbol :=
  ClassicalSymbol.zipAdd
    ⟨List.replicate (μ.partTailCount 1 / 2) 1,
      List.replicate (μ.partTailCount 1 / 2 + 1) 0⟩
    (closedBlockSymbolBD μ (μ.partTailCount 1 / 2) (μ.partTailCount 1 / 2 + 1) m)

theorem closedSymbolD_def {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) :
    closedSymbolD μ m =
      ClassicalSymbol.zipAdd
        ⟨List.replicate (μ.partTailCount 1 / 2) 1,
          List.replicate (μ.partTailCount 1 / 2 + 1) 0⟩
        (closedBlockSymbolBD μ (μ.partTailCount 1 / 2) (μ.partTailCount 1 / 2 + 1) m) := rfl

theorem closedSymbolD_top_length {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) (m : ℕ) :
    (closedSymbolD μ m).top.length = μ.partTailCount 1 / 2 := by
  obtain ⟨k, hk⟩ := even_partTailCount_one_of_isEvenPartEvenMult hμ
  rw [closedSymbolD_def, ClassicalSymbol.zipAdd_top, List.length_zipWith,
    List.length_replicate, closedBlockSymbolBD_top_length _ _ _ _ (by omega), min_self]

@[simp, grind =]
theorem closedSymbolD_bot_length {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) :
    (closedSymbolD μ m).bot.length = μ.partTailCount 1 / 2 + 1 := by
  rw [closedSymbolD_def, ClassicalSymbol.zipAdd_bot, List.length_zipWith,
    List.length_replicate, closedBlockSymbolBD_bot_length _ _ _ _ (by omega), min_self]

/-- Closed building-block symbol formula in type $C_n$ (`thm:nilp-symbol-closed-formulas`(3)),
summing over pairs `(2j - 1, 2j)` for `1 ≤ j ≤ (m + 2) / 2`. -/
def closedSymbolC {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) : ClassicalSymbol :=
  let tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
  ClassicalSymbol.sumList tl tl ((List.range' 1 ((m + 2) / 2)).map fun j ↦
    closedBlockPairTerm tl tl (j - 1)
      (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1))
      (tailSp μ.partTailCount (2 * j))
      (μ.parts.count (2 * j - 1) / 2 + tailDelta μ.partTailCount (2 * j))
      (decide (tailDelta μ.partTailCount (2 * j) = 1)))

theorem closedSymbolC_def {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) :
    closedSymbolC μ m =
      let tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
      ClassicalSymbol.sumList tl tl ((List.range' 1 ((m + 2) / 2)).map fun j ↦
        closedBlockPairTerm tl tl (j - 1)
          (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1))
          (tailSp μ.partTailCount (2 * j))
          (μ.parts.count (2 * j - 1) / 2 + tailDelta μ.partTailCount (2 * j))
          (decide (tailDelta μ.partTailCount (2 * j) = 1))) := rfl

private lemma closedSymbolC_term_bounds {N : ℕ} (μ : N.Partition) {j : ℕ} (hj : 1 ≤ j) :
    let tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
    let w := if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1)
    let sp := tailSp μ.partTailCount (2 * j)
    let dw := μ.parts.count (2 * j - 1) / 2 + tailDelta μ.partTailCount (2 * j)
    let fl := decide (tailDelta μ.partTailCount (2 * j) = 1)
    w + sp ≤ tl ∧ (fl = true → dw + sp ≤ tl) ∧ (fl = false → dw + sp ≤ tl) := by
  dsimp only
  have htl_eq : (μ.partTailCount 1 + 1) / 2 ≤
      (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2 := by omega
  have hw : (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1)) +
      tailSp μ.partTailCount (2 * j) ≤ (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2 := by
    split_ifs
    · rw [Nat.zero_add, tailSp_def]
      have hle := μ.partTailCount_anti (show 1 ≤ 2 * j by omega); omega
    · rw [blockWidth_def]
      have h := closedBlock_width_sp_le μ (a := 2 * j - 2) (b := 2 * j) (by omega) (by omega)
      rw [show 2 * j - 1 - 1 = 2 * j - 2 by omega, show 2 * j - 1 + 1 = 2 * j by omega]; omega
  refine ⟨hw, fun hflag ↦ ?_, fun hflag ↦ ?_⟩
  · have h := closedBlock_dw_sp_top_le μ (k := 2 * j - 1) (by omega)
      (by simpa [show 2 * j - 1 + 1 = 2 * j by omega] using hflag)
    rw [show 2 * j - 1 + 1 = 2 * j by omega] at h; exact le_trans h htl_eq
  · have h := closedBlock_dw_sp_bot_le μ (k := 2 * j - 1) (by omega)
      (by simpa [show 2 * j - 1 + 1 = 2 * j by omega] using hflag)
    rw [show 2 * j - 1 + 1 = 2 * j by omega] at h; omega

private lemma closedSymbolC_term_lengths {n : ℕ} (μ : (2 * n).Partition) {j : ℕ} (hj : 1 ≤ j) :
    let tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
    let term := closedBlockPairTerm tl tl (j - 1)
      (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1))
      (tailSp μ.partTailCount (2 * j))
      (μ.parts.count (2 * j - 1) / 2 + tailDelta μ.partTailCount (2 * j))
      (decide (tailDelta μ.partTailCount (2 * j) = 1))
    term.top.length = tl ∧ term.bot.length = tl := by
  have hb := closedSymbolC_term_bounds μ hj
  exact ⟨closedBlockPairTerm_top_length hb.1 hb.2.1, closedBlockPairTerm_bot_length hb.1 hb.2.2⟩

@[simp, grind =]
theorem closedSymbolC_top_length {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) :
    (closedSymbolC μ m).top.length = (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2 := by
  rw [closedSymbolC_def]; dsimp only
  refine ClassicalSymbol.sumList_top_length _ _ _ fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact (closedSymbolC_term_lengths μ (mem_range'_one_ge hj)).1

@[simp, grind =]
theorem closedSymbolC_bot_length {n : ℕ} (μ : (2 * n).Partition) (m : ℕ) :
    (closedSymbolC μ m).bot.length = (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2 := by
  rw [closedSymbolC_def]; dsimp only
  refine ClassicalSymbol.sumList_bot_length _ _ _ fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact (closedSymbolC_term_lengths μ (mem_range'_one_ge hj)).2

/-! ### 2. Abel summation and equivalence with `tableSymbol` and `classicalSymbol` -/

private lemma getElem_eq_getD {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i] = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma rightBlock_getD_eq {len val w offset : ℕ} (hle : w + offset ≤ len)
    {i : ℕ} (hi : i < len) :
    (rightBlock len val w offset).getD i 0 =
      if len - offset - w ≤ i ∧ i < len - offset then val else 0 := by
  have hlen : i < (rightBlock len val w offset).length := by rw [rightBlock_length hle]; exact hi
  rw [← getElem_eq_getD hlen, rightBlock_getElem hle hi]

private lemma replicate_zero_getD (len i : ℕ) : (List.replicate len 0).getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- Pointwise Abel summation (summation by parts) for right-aligned blocks along any antitone
sequence `f : ℕ → ℕ` bounded by `f 0 ≤ len`. -/
theorem abel_sum_rightBlock {f : ℕ → ℕ} (hf : Antitone f) {len : ℕ} (hf0 : f 0 ≤ len)
    (U : ℕ) {i : ℕ} (hi : i < len) :
    ((List.range' 1 U).map fun j ↦
          (rightBlock len (j - 1) (f (j - 1) - f j) (f j)).getD i 0).sum +
        U * (rightBlock len 1 (f U) 0).getD i 0 =
      ((List.range' 1 U).map fun j ↦ (rightBlock len 1 (f j) 0).getD i 0).sum := by
  induction U with
  | zero => simp
  | succ U ih =>
    have happ : List.range' 1 U ++ List.range' (1 + 1 * U) 1 = List.range' 1 (U + 1) :=
      List.range'_append
    have hsplit : List.range' 1 (U + 1) = List.range' 1 U ++ [1 + U] := by simpa using happ.symm
    rw [hsplit, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hU0 : f U ≤ len := le_trans (hf (Nat.zero_le U)) hf0
    have hU1 : f (U + 1) ≤ f U := hf (show U ≤ U + 1 by omega)
    have h1 := rightBlock_getD_eq (val := U) (by omega : f U - f (U + 1) + f (U + 1) ≤ len) hi
    have h2 := rightBlock_getD_eq (val := 1) (by omega : f (U + 1) + 0 ≤ len) hi
    have h3 := rightBlock_getD_eq (val := 1) (by omega : f U + 0 ≤ len) hi
    simp only [Nat.sub_zero] at h2 h3
    have hstep :
        (rightBlock len U (f U - f (U + 1)) (f (U + 1))).getD i 0 +
            (U + 1) * (rightBlock len 1 (f (U + 1)) 0).getD i 0 =
          U * (rightBlock len 1 (f U) 0).getD i 0 + (rightBlock len 1 (f (U + 1)) 0).getD i 0 := by
      rw [h1, h2, h3]; split_ifs <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega
    rw [show 1 + U - 1 = U by omega, show 1 + U = U + 1 by omega]; omega

private lemma sum_map_add {α : Type*} (xs : List α) (f g : α → ℕ) :
    (xs.map fun x ↦ f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma sum_map_range'_one_eq_of_zero {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (g : ℕ → ℕ)
    (hz : ∀ k, m₁ < k → k ≤ m₂ → g k = 0) :
    ((List.range' 1 m₁).map g).sum = ((List.range' 1 m₂).map g).sum := by
  have happ : List.range' 1 m₁ ++ List.range' (1 + 1 * m₁) (m₂ - m₁) =
      List.range' 1 (m₁ + (m₂ - m₁)) := List.range'_append
  rw [show m₁ + (m₂ - m₁) = m₂ by omega, one_mul] at happ
  rw [← happ, List.map_append, List.sum_append]
  have htail : ((List.range' (1 + m₁) (m₂ - m₁)).map g).sum = 0 := by
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, _, rfl⟩ := List.mem_range'.mp hk
    exact hz (1 + m₁ + 1 * t) (by omega) (by omega)
  rw [htail, Nat.add_zero]

private lemma sum_map_range'_two_mul (U : ℕ) (g : ℕ → ℕ) :
    ((List.range' 1 (2 * U)).map g).sum =
      ((List.range' 1 U).map fun j ↦ g (2 * j - 1) + g (2 * j)).sum := by
  induction U with
  | zero => simp
  | succ U ih =>
    have h1a : List.range' 1 (2 * U) ++ List.range' (1 + 1 * (2 * U)) 2 =
        List.range' 1 (2 * U + 2) := List.range'_append
    have h2a : List.range' 1 U ++ List.range' (1 + 1 * U) 1 = List.range' 1 (U + 1) :=
      List.range'_append
    rw [show 2 * (U + 1) = 2 * U + 2 by omega, ← h1a, show U + 1 = U + 1 from rfl, ← h2a,
      List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp only [one_mul, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [show 1 + 2 * U + 1 = 2 * (1 + U) by omega,
      show 1 + 2 * U = 2 * (1 + U) - 1 by omega]; omega

private lemma sum_map_range'_two_mul_add_one (U : ℕ) (g : ℕ → ℕ) :
    ((List.range' 1 (2 * U + 1)).map g).sum =
      g 1 + ((List.range' 1 U).map fun j ↦ g (2 * j) + g (2 * j + 1)).sum := by
  induction U with
  | zero => simp
  | succ U ih =>
    have h1a : List.range' 1 (2 * U + 1) ++ List.range' (1 + 1 * (2 * U + 1)) 2 =
        List.range' 1 (2 * U + 1 + 2) := List.range'_append
    have h2a : List.range' 1 U ++ List.range' (1 + 1 * U) 1 = List.range' 1 (U + 1) :=
      List.range'_append
    rw [show 2 * (U + 1) + 1 = 2 * U + 1 + 2 by omega, ← h1a, ← h2a,
      List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp only [one_mul, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [show 1 + (2 * U + 1) + 1 = 2 * (1 + U) + 1 by omega,
      show 1 + (2 * U + 1) = 2 * (1 + U) by omega]; omega

private lemma tableColTerm_zero_getD_top (tl bl i : ℕ) (t : ℤ) (k : ℕ) :
    (tableColTerm tl bl 0 i t).top.getD k 0 = 0 := by
  rw [tableColTerm_def]; split_ifs with hp hl1 hl2
  · simp at hl1
  · exact replicate_zero_getD tl k
  · exact replicate_zero_getD tl k
  · rw [rightBlock_zero_width tl 1 0 (Nat.zero_le tl)]; exact replicate_zero_getD tl k

private lemma tableColTerm_zero_getD_bot (tl bl i : ℕ) (t : ℤ) (k : ℕ) :
    (tableColTerm tl bl 0 i t).bot.getD k 0 = 0 := by
  rw [tableColTerm_def]; split_ifs with hp hl1 hl2
  · simp at hl1
  · rw [rightBlock_zero_width bl 1 0 (Nat.zero_le bl)]; exact replicate_zero_getD bl k
  · simp at hl2
  · exact replicate_zero_getD bl k

private lemma tableColTerm_pair_top_getD {N : ℕ} (μ : N.Partition) {k tl bl : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (hcnt : μ.parts.count k % 2 = 0)
    (htl : (μ.partTailCount k + 1) / 2 ≤ tl) {i : ℕ} (hi : i < tl) :
    (tableColTerm tl bl (μ.partTailCount k) k t).top.getD i 0 +
        (tableColTerm tl bl (μ.partTailCount (k + 1)) (k + 1) t).top.getD i 0 =
      (rightBlock tl 1 (tailSp μ.partTailCount (k + 1)) 0).getD i 0 +
        (if decide (tailDelta μ.partTailCount (k + 1) = 1) then
          rightBlock tl 1 (μ.parts.count k / 2 + tailDelta μ.partTailCount (k + 1))
            (tailSp μ.partTailCount (k + 1))
        else List.replicate tl 0).getD i 0 := by
  have ht1 : ¬ (((k + 1 : ℕ) : ℤ) + t + 1) % 2 = 0 := by omega
  have hsub := partTailCount_sub_succ μ k
  have hle := μ.partTailCount_anti (show k ≤ k + 1 by omega)
  rw [tableColTerm_def, tableColTerm_def, ite_eq_left ht, ite_eq_right ht1,
    tailDelta_def, tailSp_def]
  rcases Nat.mod_two_eq_zero_or_one (μ.partTailCount (k + 1)) with heven | hodd
  · have hne : μ.partTailCount (k + 1) % 2 ≠ 1 := by omega
    rw [ite_eq_right (by omega : μ.partTailCount k % 2 ≠ 1),
      ite_eq_right hne, ite_eq_right (by simp [hne])]
    dsimp only; rw [replicate_zero_getD]; omega
  · rw [ite_eq_left (by omega : μ.partTailCount k % 2 = 1),
      ite_eq_left hodd, ite_eq_left (decide_eq_true hodd)]
    dsimp only; rw [replicate_zero_getD, Nat.add_zero, hodd]
    set sp := μ.partTailCount (k + 1) / 2; set dw := μ.parts.count k / 2 + 1
    have h1 := rightBlock_getD_eq (val := 1) (w := (μ.partTailCount k + 1) / 2)
      (offset := 0) (by omega) hi
    have h2 := rightBlock_getD_eq (val := 1) (w := sp) (offset := 0) (by omega) hi
    have h3 := rightBlock_getD_eq (val := 1) (w := dw) (offset := sp) (by omega) hi
    rw [h1, h2, h3, show (μ.partTailCount k + 1) / 2 = dw + sp by omega]
    simp only [Nat.sub_zero]; split_ifs <;> omega

private lemma tableColTerm_pair_bot_getD {N : ℕ} (μ : N.Partition) {k tl bl : ℕ} {t : ℤ}
    (ht : ((k : ℤ) + t + 1) % 2 = 0) (hcnt : μ.parts.count k % 2 = 0)
    (hbl : μ.partTailCount k / 2 ≤ bl) {i : ℕ} (hi : i < bl) :
    (tableColTerm tl bl (μ.partTailCount k) k t).bot.getD i 0 +
        (tableColTerm tl bl (μ.partTailCount (k + 1)) (k + 1) t).bot.getD i 0 =
      (rightBlock bl 1 (tailSp μ.partTailCount (k + 1)) 0).getD i 0 +
        (if decide (tailDelta μ.partTailCount (k + 1) = 1) then List.replicate bl 0
        else rightBlock bl 1 (μ.parts.count k / 2 + tailDelta μ.partTailCount (k + 1))
          (tailSp μ.partTailCount (k + 1))).getD i 0 := by
  have ht1 : ¬ (((k + 1 : ℕ) : ℤ) + t + 1) % 2 = 0 := by omega
  have hsub := partTailCount_sub_succ μ k
  have hle := μ.partTailCount_anti (show k ≤ k + 1 by omega)
  rw [tableColTerm_def, tableColTerm_def, ite_eq_left ht, ite_eq_right ht1,
    tailDelta_def, tailSp_def]
  rcases Nat.mod_two_eq_zero_or_one (μ.partTailCount (k + 1)) with heven | hodd
  · have hne : μ.partTailCount (k + 1) % 2 ≠ 1 := by omega
    rw [ite_eq_right (by omega : μ.partTailCount k % 2 ≠ 1),
      ite_eq_right hne, ite_eq_right (by simp [hne])]
    dsimp only; rw [replicate_zero_getD, Nat.add_zero, heven]
    set sp := μ.partTailCount (k + 1) / 2; set dw := μ.parts.count k / 2 + 0
    have h1 := rightBlock_getD_eq (val := 1) (w := μ.partTailCount k / 2)
      (offset := 0) (by omega) hi
    have h2 := rightBlock_getD_eq (val := 1) (w := sp) (offset := 0) (by omega) hi
    have h3 := rightBlock_getD_eq (val := 1) (w := dw) (offset := sp) (by omega) hi
    rw [h1, h2, h3, show μ.partTailCount k / 2 = dw + sp by omega]
    simp only [Nat.sub_zero]; split_ifs <;> omega
  · rw [ite_eq_left (by omega : μ.partTailCount k % 2 = 1),
      ite_eq_left hodd, ite_eq_left (decide_eq_true hodd)]
    dsimp only; rw [replicate_zero_getD]
    rw [show (μ.partTailCount (k + 1) - 1) / 2 = μ.partTailCount (k + 1) / 2 by omega]; omega

private lemma closedBlockPairTerm_top_getD {tl bl val width sp dw : ℕ} {topFlag : Bool}
    (hw : width + sp ≤ tl) (hdw : topFlag = true → dw + sp ≤ tl) {i : ℕ} (hi : i < tl) :
    (closedBlockPairTerm tl bl val width sp dw topFlag).top.getD i 0 =
      (if tl - sp - width ≤ i ∧ i < tl - sp then val else 0) +
        if topFlag = true ∧ tl - sp - dw ≤ i ∧ i < tl - sp then 1 else 0 := by
  have hlen : i < (closedBlockPairTerm tl bl val width sp dw topFlag).top.length := by
    rw [closedBlockPairTerm_top_length hw hdw]; exact hi
  rw [← getElem_eq_getD hlen, closedBlockPairTerm_top_getElem hw hdw hi]

private lemma closedBlockPairTerm_bot_getD {tl bl val width sp dw : ℕ} {topFlag : Bool}
    (hw : width + sp ≤ bl) (hdw : topFlag = false → dw + sp ≤ bl) {i : ℕ} (hi : i < bl) :
    (closedBlockPairTerm tl bl val width sp dw topFlag).bot.getD i 0 =
      (if bl - sp - width ≤ i ∧ i < bl - sp then val else 0) +
        if topFlag = false ∧ bl - sp - dw ≤ i ∧ i < bl - sp then 1 else 0 := by
  have hlen : i < (closedBlockPairTerm tl bl val width sp dw topFlag).bot.length := by
    rw [closedBlockPairTerm_bot_length hw hdw]; exact hi
  rw [← getElem_eq_getD hlen, closedBlockPairTerm_bot_getElem hw hdw hi]

private lemma closedBlockSymbolBD_top_split {N : ℕ} (μ : N.Partition) {tl bl m : ℕ}
    (htl : (μ.partTailCount 1 + 1) / 2 ≤ tl) {i : ℕ} (hi : i < tl) :
    (closedBlockSymbolBD μ tl bl m).top.getD i 0 =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if tl - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i ∧
            i < tl - tailSp μ.partTailCount (2 * j + 1) then j - 1 else 0).sum +
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = true ∧
            tl - tailSp μ.partTailCount (2 * j + 1) -
              (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1)) ≤ i ∧
            i < tl - tailSp μ.partTailCount (2 * j + 1) then 1 else 0).sum := by
  have hlen := closedBlockSymbolBD_top_length μ tl bl m htl
  rw [← getElem_eq_getD (by omega : i < (closedBlockSymbolBD μ tl bl m).top.length)]
  have hmem : ∀ x ∈ (List.range' 1 ((m + 1) / 2)).map (fun j ↦
      closedBlockPairTerm tl bl (j - 1) (blockWidth μ.partTailCount (2 * j))
        (tailSp μ.partTailCount (2 * j + 1))
        (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1))
        (decide (tailDelta μ.partTailCount (2 * j + 1) = 1))), x.top.length = tl := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hb := closedBlockBD_top_bounds μ (mem_range'_one_ge hj) htl
    exact closedBlockPairTerm_top_length hb.1 hb.2
  simp only [closedBlockSymbolBD_def]
  rw [ClassicalSymbol.sumList_top_getElem tl bl _ hmem hi, List.map_map, ← sum_map_add]
  congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hb := closedBlockBD_top_bounds μ (mem_range'_one_ge hj) htl
  exact closedBlockPairTerm_top_getD hb.1 hb.2 hi

private lemma closedBlockSymbolBD_bot_split {N : ℕ} (μ : N.Partition) {tl bl m : ℕ}
    (hbl : μ.partTailCount 1 / 2 ≤ bl) {i : ℕ} (hi : i < bl) :
    (closedBlockSymbolBD μ tl bl m).bot.getD i 0 =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if bl - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i ∧
            i < bl - tailSp μ.partTailCount (2 * j + 1) then j - 1 else 0).sum +
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = false ∧
            bl - tailSp μ.partTailCount (2 * j + 1) -
              (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1)) ≤ i ∧
            i < bl - tailSp μ.partTailCount (2 * j + 1) then 1 else 0).sum := by
  have hlen := closedBlockSymbolBD_bot_length μ tl bl m hbl
  rw [← getElem_eq_getD (by omega : i < (closedBlockSymbolBD μ tl bl m).bot.length)]
  have hmem : ∀ x ∈ (List.range' 1 ((m + 1) / 2)).map (fun j ↦
      closedBlockPairTerm tl bl (j - 1) (blockWidth μ.partTailCount (2 * j))
        (tailSp μ.partTailCount (2 * j + 1))
        (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1))
        (decide (tailDelta μ.partTailCount (2 * j + 1) = 1))), x.bot.length = bl := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hb := closedBlockBD_bot_bounds μ (mem_range'_one_ge hj) hbl
    exact closedBlockPairTerm_bot_length hb.1 hb.2
  simp only [closedBlockSymbolBD_def]
  rw [ClassicalSymbol.sumList_bot_getElem tl bl _ hmem hi, List.map_map, ← sum_map_add]
  congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hb := closedBlockBD_bot_bounds μ (mem_range'_one_ge hj) hbl
  exact closedBlockPairTerm_bot_getD hb.1 hb.2 hi

private lemma abel_bd_rect_eq {N : ℕ} (μ : N.Partition) {len m i : ℕ}
    (hlen : μ.partTailCount 1 / 2 ≤ len)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) (hi : i < len) :
    ((List.range' 1 ((m + 1) / 2)).map fun j ↦
      if len - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i ∧
          i < len - tailSp μ.partTailCount (2 * j + 1) then j - 1 else 0).sum =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        (rightBlock len 1 (tailSp μ.partTailCount (2 * j + 1)) 0).getD i 0).sum := by
  let f : ℕ → ℕ := fun j ↦ tailSp μ.partTailCount (2 * j + 1)
  have hf : Antitone f := fun a b hab ↦ Nat.div_le_div_right (μ.partTailCount_anti (by omega))
  have hf0 : f 0 ≤ len := by dsimp [f]; rw [tailSp_def]; exact hlen
  have hfU : f ((m + 1) / 2) = 0 := by
    dsimp [f]; rw [tailSp_def, partTailCount_eq_zero_of_gt_head μ (by omega)]
  have habel := abel_sum_rightBlock hf hf0 ((m + 1) / 2) hi
  have hU0 : ((m + 1) / 2) * (rightBlock len 1 (f ((m + 1) / 2)) 0).getD i 0 = 0 := by
    rw [hfU, rightBlock_zero_width len 1 0 (Nat.zero_le len), replicate_zero_getD, Nat.mul_zero]
  rw [hU0, Nat.add_zero] at habel
  rw [← habel]; congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hj1 := mem_range'_one_ge hj
  have hb := (closedBlockBD_bot_bounds μ (bl := len) hj1 hlen).1
  have hbw : blockWidth μ.partTailCount (2 * j) = f (j - 1) - f j := by
    dsimp [f]; rw [blockWidth_def, show 2 * (j - 1) + 1 = 2 * j - 1 by omega]
  have hsp : tailSp μ.partTailCount (2 * j + 1) = f j := rfl
  simp only [hbw, hsp]
  exact (rightBlock_getD_eq (by rw [← hbw, ← hsp]; exact hb) hi).symm

private lemma closedBlockSymbolBD_top_getD {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsEvenPartEvenMult) {tl bl m : ℕ} (htl : (μ.partTailCount 1 + 1) / 2 ≤ tl)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) {i : ℕ} (hi : i < tl) :
    (closedBlockSymbolBD μ tl bl m).top.getD i 0 =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        (tableColTerm tl bl (μ.partTailCount (2 * j)) (2 * j) (-1)).top.getD i 0 +
          (tableColTerm tl bl (μ.partTailCount (2 * j + 1))
            (2 * j + 1) (-1)).top.getD i 0).sum := by
  rw [closedBlockSymbolBD_top_split μ htl hi, abel_bd_rect_eq μ (by omega) hm hi]
  have hdelta : ((List.range' 1 ((m + 1) / 2)).map fun j ↦
      if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = true ∧
          tl - tailSp μ.partTailCount (2 * j + 1) -
            (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1)) ≤ i ∧
          i < tl - tailSp μ.partTailCount (2 * j + 1) then 1 else 0).sum =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        (if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) then
          rightBlock tl 1 (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1))
            (tailSp μ.partTailCount (2 * j + 1))
        else List.replicate tl 0).getD i 0).sum := by
    congr 1; refine List.map_congr_left fun j hj ↦ ?_
    have hb := closedBlockBD_top_bounds μ (mem_range'_one_ge hj) htl
    cases hf_b : decide (tailDelta μ.partTailCount (2 * j + 1) = 1)
    · simp only [Bool.false_eq_true, false_and, ite_false, replicate_zero_getD]
    · simp only [ite_true, true_and]; exact (rightBlock_getD_eq (hb.2 hf_b) hi).symm
  rw [hdelta, ← sum_map_add]; congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hj1 := mem_range'_one_ge hj
  have hcnt : μ.parts.count (2 * j) % 2 = 0 := Nat.even_iff.mp (hμ (2 * j) (even_two_mul j))
  have hle_tl : (μ.partTailCount (2 * j) + 1) / 2 ≤ tl :=
    le_trans (Nat.div_le_div_right (Nat.add_le_add_right (μ.partTailCount_anti (by omega)) 1)) htl
  exact (tableColTerm_pair_top_getD μ (by omega) hcnt hle_tl hi).symm

private lemma closedBlockSymbolBD_bot_getD {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsEvenPartEvenMult) {tl bl m : ℕ} (hbl : μ.partTailCount 1 / 2 ≤ bl)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) {i : ℕ} (hi : i < bl) :
    (closedBlockSymbolBD μ tl bl m).bot.getD i 0 =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        (tableColTerm tl bl (μ.partTailCount (2 * j)) (2 * j) (-1)).bot.getD i 0 +
          (tableColTerm tl bl (μ.partTailCount (2 * j + 1))
            (2 * j + 1) (-1)).bot.getD i 0).sum := by
  rw [closedBlockSymbolBD_bot_split μ hbl hi, abel_bd_rect_eq μ hbl hm hi]
  have hdelta : ((List.range' 1 ((m + 1) / 2)).map fun j ↦
      if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = false ∧
          bl - tailSp μ.partTailCount (2 * j + 1) -
            (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1)) ≤ i ∧
          i < bl - tailSp μ.partTailCount (2 * j + 1) then 1 else 0).sum =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        (if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) then List.replicate bl 0
        else rightBlock bl 1 (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1))
          (tailSp μ.partTailCount (2 * j + 1))).getD i 0).sum := by
    congr 1; refine List.map_congr_left fun j hj ↦ ?_
    have hb := closedBlockBD_bot_bounds μ (mem_range'_one_ge hj) hbl
    cases hf_b : decide (tailDelta μ.partTailCount (2 * j + 1) = 1)
    · simp only [Bool.false_eq_true, ite_false, true_and]
      exact (rightBlock_getD_eq (hb.2 hf_b) hi).symm
    · simp only [Bool.true_eq_false, false_and, ite_false, ite_true, replicate_zero_getD]
  rw [hdelta, ← sum_map_add]; congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hj1 := mem_range'_one_ge hj
  have hcnt : μ.parts.count (2 * j) % 2 = 0 := Nat.even_iff.mp (hμ (2 * j) (even_two_mul j))
  have hle_bl : μ.partTailCount (2 * j) / 2 ≤ bl :=
    le_trans (Nat.div_le_div_right (μ.partTailCount_anti (by omega))) hbl
  exact (tableColTerm_pair_bot_getD μ (by omega) hcnt hle_bl hi).symm

private lemma zipAdd_replicate_getD (len c : ℕ) (xs : List ℕ) (hxs : xs.length = len)
    {i : ℕ} (hi : i < len) :
    (List.zipWith (· + ·) (List.replicate len c) xs).getD i 0 = c + xs.getD i 0 := by
  have hl : i < (List.zipWith (· + ·) (List.replicate len c) xs).length := by simp [hxs, hi]
  rw [← getElem_eq_getD hl, List.getElem_zipWith, List.getElem_replicate,
    ← getElem_eq_getD (by rw [hxs]; exact hi)]

private lemma closedSymbolB_top_getD {n : ℕ} (ν : (2 * n + 1).Partition) (m i : ℕ)
    (hi : i < (ν.partTailCount 1 + 1) / 2) :
    (closedSymbolB ν m).top.getD i 0 =
      (closedBlockSymbolBD ν ((ν.partTailCount 1 + 1) / 2)
        ((ν.partTailCount 1 - 1) / 2) m).top.getD i 0 := by
  rw [closedSymbolB_def, ClassicalSymbol.zipAdd_top, zipAdd_replicate_getD _ 0 _
    (closedBlockSymbolBD_top_length _ _ _ _ le_rfl) hi, Nat.zero_add]

private lemma closedSymbolB_bot_getD {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) (m i : ℕ) (hi : i < (ν.partTailCount 1 - 1) / 2) :
    (closedSymbolB ν m).bot.getD i 0 =
      1 + (closedBlockSymbolBD ν ((ν.partTailCount 1 + 1) / 2)
        ((ν.partTailCount 1 - 1) / 2) m).bot.getD i 0 := by
  obtain ⟨k, hk⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν
  rw [closedSymbolB_def, ClassicalSymbol.zipAdd_bot, zipAdd_replicate_getD _ 1 _
    (closedBlockSymbolBD_bot_length _ _ _ _ (by omega)) hi]

private lemma closedSymbolD_top_getD {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) (m i : ℕ) (hi : i < μ.partTailCount 1 / 2) :
    (closedSymbolD μ m).top.getD i 0 =
      1 + (closedBlockSymbolBD μ (μ.partTailCount 1 / 2)
        (μ.partTailCount 1 / 2 + 1) m).top.getD i 0 := by
  obtain ⟨k, hk⟩ := even_partTailCount_one_of_isEvenPartEvenMult hμ
  rw [closedSymbolD_def, ClassicalSymbol.zipAdd_top, zipAdd_replicate_getD _ 1 _
    (closedBlockSymbolBD_top_length _ _ _ _ (by omega)) hi]

private lemma closedSymbolD_bot_getD {n : ℕ} (μ : (2 * n).Partition) (m i : ℕ)
    (hi : i < μ.partTailCount 1 / 2 + 1) :
    (closedSymbolD μ m).bot.getD i 0 =
      (closedBlockSymbolBD μ (μ.partTailCount 1 / 2)
        (μ.partTailCount 1 / 2 + 1) m).bot.getD i 0 := by
  rw [closedSymbolD_def, ClassicalSymbol.zipAdd_bot, zipAdd_replicate_getD _ 0 _
    (closedBlockSymbolBD_bot_length _ _ _ _ (by omega)) hi, Nat.zero_add]

private lemma tableColTerm_t_shift {N : ℕ} (μ : N.Partition) (tl bl j : ℕ)
    (t t' : ℤ) (ht : t ≡ t' [ZMOD 2]) :
    tableColTerm tl bl (μ.partTailCount j) j t = tableColTerm tl bl (μ.partTailCount j) j t' := by
  have hmod : (((j : ℤ) + t + 1) % 2 = 0) ↔ (((j : ℤ) + t' + 1) % 2 = 0) := by
    have h : ((j : ℤ) + t + 1) % 2 = ((j : ℤ) + t' + 1) % 2 :=
      ((Int.ModEq.refl _).add ht).add_right 1
    rw [h]
  simp only [tableColTerm_def, hmod]

private lemma tableSymbol_bd_top_eq {N : ℕ} {μ : N.Partition} (hμ : μ.IsEvenPartEvenMult)
    {tl bl m i : ℕ} (htl : (μ.partTailCount 1 + 1) / 2 ≤ tl)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) (hi : i < tl)
    {t : ℤ} (ht : t ≡ (-1 : ℤ) [ZMOD 2]) :
    (tableSymbol tl bl t μ.partTailCount m).top.getD i 0 =
      (tableColTerm tl bl (μ.partTailCount 1) 1 t).top.getD i 0 +
        (closedBlockSymbolBD μ tl bl m).top.getD i 0 := by
  have htl_len : ∀ k ∈ List.range' 1 m, (μ.partTailCount k + 1) / 2 ≤ tl := fun k hk ↦
    le_trans (Nat.div_le_div_right (Nat.add_le_add_right
      (μ.partTailCount_anti (mem_range'_one_ge hk)) 1)) htl
  have hm_le : m ≤ 2 * ((m + 1) / 2) + 1 := by omega
  rw [← getElem_eq_getD
    (by rw [tableSymbol_top_length tl bl t μ.partTailCount m htl_len]; exact hi)]
  simp only [tableSymbol_def]
  rw [ClassicalSymbol.sumList_top_getElem tl bl _ (fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact tableColTerm_top_length tl bl _ k t (htl_len k hk)) hi, List.map_map]
  dsimp only [Function.comp_def]
  rw [sum_map_range'_one_eq_of_zero hm_le _ fun k hk1 _ ↦ by
      rw [partTailCount_eq_zero_of_gt_head μ (by omega)]
      exact tableColTerm_zero_getD_top tl bl k t i,
    sum_map_range'_two_mul_add_one, closedBlockSymbolBD_top_getD hμ htl hm hi]
  congr 2; refine List.map_congr_left fun j _ ↦ ?_
  rw [tableColTerm_t_shift μ tl bl (2 * j) t (-1) ht,
    tableColTerm_t_shift μ tl bl (2 * j + 1) t (-1) ht]

private lemma tableSymbol_bd_bot_eq {N : ℕ} {μ : N.Partition} (hμ : μ.IsEvenPartEvenMult)
    {tl bl m i : ℕ} (hbl : μ.partTailCount 1 / 2 ≤ bl)
    (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) (hi : i < bl)
    {t : ℤ} (ht : t ≡ (-1 : ℤ) [ZMOD 2]) :
    (tableSymbol tl bl t μ.partTailCount m).bot.getD i 0 =
      (tableColTerm tl bl (μ.partTailCount 1) 1 t).bot.getD i 0 +
        (closedBlockSymbolBD μ tl bl m).bot.getD i 0 := by
  have hbl_len : ∀ k ∈ List.range' 1 m, μ.partTailCount k / 2 ≤ bl := fun k hk ↦
    le_trans (Nat.div_le_div_right (μ.partTailCount_anti (mem_range'_one_ge hk))) hbl
  have hm_le : m ≤ 2 * ((m + 1) / 2) + 1 := by omega
  rw [← getElem_eq_getD
    (by rw [tableSymbol_bot_length tl bl t μ.partTailCount m hbl_len]; exact hi)]
  simp only [tableSymbol_def]
  rw [ClassicalSymbol.sumList_bot_getElem tl bl _ (fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact tableColTerm_bot_length tl bl _ k t (hbl_len k hk)) hi, List.map_map]
  dsimp only [Function.comp_def]
  rw [sum_map_range'_one_eq_of_zero hm_le _ fun k hk1 _ ↦ by
      rw [partTailCount_eq_zero_of_gt_head μ (by omega)]
      exact tableColTerm_zero_getD_bot tl bl k t i,
    sum_map_range'_two_mul_add_one, closedBlockSymbolBD_bot_getD hμ hbl hm hi]
  congr 2; refine List.map_congr_left fun j _ ↦ ?_
  rw [tableColTerm_t_shift μ tl bl (2 * j) t (-1) ht,
    tableColTerm_t_shift μ tl bl (2 * j + 1) t (-1) ht]

/-- Equivalence between the closed building-block symbol `closedSymbolB` and the column-by-column
table formula `tableSymbol` in type $B_n$ (`thm:nilp-symbol-closed-formulas`(1)). -/
theorem closedSymbolB_eq_tableSymbol {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) {m : ℕ} (hm : (ν.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolB ν m =
      tableSymbol ((ν.partTailCount 1 + 1) / 2) ((ν.partTailCount 1 - 1) / 2) (-1)
        ν.partTailCount m := by
  set tl := (ν.partTailCount 1 + 1) / 2; set bl := (ν.partTailCount 1 - 1) / 2
  obtain ⟨r, hr⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν
  have htl_len : ∀ k ∈ List.range' 1 m, (ν.partTailCount k + 1) / 2 ≤ tl := fun k hk ↦ by
    have hk1 := mem_range'_one_ge hk; have hle := ν.partTailCount_anti hk1; omega
  have hbl_len : ∀ k ∈ List.range' 1 m, ν.partTailCount k / 2 ≤ bl := fun k hk ↦ by
    have hk1 := mem_range'_one_ge hk; have hle := ν.partTailCount_anti hk1; omega
  ext1
  · apply List.ext_getElem
    · rw [closedSymbolB_top_length, tableSymbol_top_length tl bl (-1) ν.partTailCount m htl_len]
    · intro i hi1 hi2
      rw [closedSymbolB_top_length] at hi1
      have h1z : (tableColTerm tl bl (ν.partTailCount 1) 1 (-1)).top.getD i 0 = 0 := by
        rw [tableColTerm_def, ite_eq_right (by decide), ite_eq_left (by omega)]
        exact replicate_zero_getD tl i
      rw [getElem_eq_getD (by rw [closedSymbolB_top_length]; exact hi1), getElem_eq_getD hi2,
        closedSymbolB_top_getD ν m i hi1, tableSymbol_bd_top_eq hν le_rfl hm hi1 (by decide),
        h1z, Nat.zero_add]
  · apply List.ext_getElem
    · rw [closedSymbolB_bot_length hν, tableSymbol_bot_length tl bl (-1) ν.partTailCount m hbl_len]
    · intro i hi1 hi2
      rw [closedSymbolB_bot_length hν] at hi1
      have hi1' : i < bl := hi1
      have h1o : (tableColTerm tl bl (ν.partTailCount 1) 1 (-1)).bot.getD i 0 = 1 := by
        rw [tableColTerm_def, ite_eq_right (by decide), ite_eq_left (by omega)]
        dsimp only; rw [show (ν.partTailCount 1 - 1) / 2 = bl by rfl]
        rw [rightBlock_getD_eq (by omega) hi1', Nat.sub_zero, Nat.sub_self, ite_eq_left (by omega)]
      rw [getElem_eq_getD (by rw [closedSymbolB_bot_length hν]; exact hi1), getElem_eq_getD hi2,
        closedSymbolB_bot_getD hν m i hi1, tableSymbol_bd_bot_eq hν (by omega) hm hi1 (by decide),
        h1o]

/-- Equivalence between `closedSymbolB` and `classicalSymbolB`
(`thm:nilp-symbol-closed-formulas`(1)). -/
theorem closedSymbolB_eq_classicalSymbolB {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) {m : ℕ} (hm : (ν.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolB ν m = ν.classicalSymbolB := by
  rw [closedSymbolB_eq_tableSymbol hν hm, ← classicalSymbolB_eq_tableSymbol hν hm]

/-- Equivalence between the closed building-block symbol `closedSymbolD` and the column-by-column
table formula `tableSymbol` in type $D_n$ (`thm:nilp-symbol-closed-formulas`(2)). -/
theorem closedSymbolD_eq_tableSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolD μ m =
      tableSymbol (μ.partTailCount 1 / 2) (μ.partTailCount 1 / 2 + 1) 1 μ.partTailCount m := by
  set tl := μ.partTailCount 1 / 2; set bl := μ.partTailCount 1 / 2 + 1
  obtain ⟨r, hr⟩ := even_partTailCount_one_of_isEvenPartEvenMult hμ
  have htl_len : ∀ k ∈ List.range' 1 m, (μ.partTailCount k + 1) / 2 ≤ tl := fun k hk ↦ by
    have hk1 := mem_range'_one_ge hk; have hle := μ.partTailCount_anti hk1; omega
  have hbl_len : ∀ k ∈ List.range' 1 m, μ.partTailCount k / 2 ≤ bl := fun k hk ↦ by
    have hk1 := mem_range'_one_ge hk; have hle := μ.partTailCount_anti hk1; omega
  ext1
  · apply List.ext_getElem
    · rw [closedSymbolD_top_length hμ, tableSymbol_top_length tl bl 1 μ.partTailCount m htl_len]
    · intro i hi1 hi2
      rw [closedSymbolD_top_length hμ] at hi1
      have hi1' : i < tl := hi1
      have h1o : (tableColTerm tl bl (μ.partTailCount 1) 1 1).top.getD i 0 = 1 := by
        rw [tableColTerm_def, ite_eq_right (by decide), ite_eq_right (by omega)]
        dsimp only; rw [show μ.partTailCount 1 / 2 = tl by rfl]
        rw [rightBlock_getD_eq (by omega) hi1', Nat.sub_zero, Nat.sub_self, ite_eq_left (by omega)]
      rw [getElem_eq_getD (by rw [closedSymbolD_top_length hμ]; exact hi1), getElem_eq_getD hi2,
        closedSymbolD_top_getD hμ m i hi1,
        tableSymbol_bd_top_eq hμ (by omega) hm hi1 (by decide), h1o]
  · apply List.ext_getElem
    · rw [closedSymbolD_bot_length, tableSymbol_bot_length tl bl 1 μ.partTailCount m hbl_len]
    · intro i hi1 hi2
      rw [closedSymbolD_bot_length] at hi1
      have h1z : (tableColTerm tl bl (μ.partTailCount 1) 1 1).bot.getD i 0 = 0 := by
        rw [tableColTerm_def, ite_eq_right (by decide), ite_eq_right (by omega)]
        exact replicate_zero_getD bl i
      rw [getElem_eq_getD (by rw [closedSymbolD_bot_length]; exact hi1), getElem_eq_getD hi2,
        closedSymbolD_bot_getD μ m i hi1,
        tableSymbol_bd_bot_eq hμ (by omega) hm hi1 (by decide), h1z, Nat.zero_add]

/-- Equivalence between `closedSymbolD` and `classicalSymbolD`
(`thm:nilp-symbol-closed-formulas`(2)). -/
theorem closedSymbolD_eq_classicalSymbolD {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolD μ m = μ.classicalSymbolD := by
  rw [closedSymbolD_eq_tableSymbol hμ hm, ← classicalSymbolD_eq_tableSymbol hμ hm]

private lemma closedSymbolC_top_getD {n : ℕ} (μ : (2 * n).Partition) (m i : ℕ)
    (hi : i < (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) :
    (closedSymbolC μ m).top.getD i 0 =
      ((List.range' 1 ((m + 2) / 2)).map fun j ↦
        (rightBlock ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) (j - 1)
          (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1))
          (tailSp μ.partTailCount (2 * j))).getD i 0 +
        (if decide (tailDelta μ.partTailCount (2 * j) = 1) then
          rightBlock ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) 1
            (μ.parts.count (2 * j - 1) / 2 + tailDelta μ.partTailCount (2 * j))
            (tailSp μ.partTailCount (2 * j))
        else List.replicate ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) 0).getD i 0).sum := by
  set tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
  rw [← getElem_eq_getD (by rw [closedSymbolC_top_length]; exact hi)]
  simp only [closedSymbolC_def]
  rw [ClassicalSymbol.sumList_top_getElem tl tl _ (fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact (closedSymbolC_term_lengths μ (mem_range'_one_ge hj)).1) hi, List.map_map]
  dsimp only [Function.comp_def]
  congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hb := closedSymbolC_term_bounds μ (mem_range'_one_ge hj)
  rw [closedBlockPairTerm_top_getD hb.1 hb.2.1 hi, rightBlock_getD_eq hb.1 hi]
  cases hf_b : decide (tailDelta μ.partTailCount (2 * j) = 1)
  · simp only [Bool.false_eq_true, ite_false, false_and, replicate_zero_getD]
  · simp only [ite_true, true_and]
    exact congrArg (_ + ·) (rightBlock_getD_eq (hb.2.1 hf_b) hi).symm

private lemma closedSymbolC_bot_getD {n : ℕ} (μ : (2 * n).Partition) (m i : ℕ)
    (hi : i < (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) :
    (closedSymbolC μ m).bot.getD i 0 =
      ((List.range' 1 ((m + 2) / 2)).map fun j ↦
        (rightBlock ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) (j - 1)
          (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1))
          (tailSp μ.partTailCount (2 * j))).getD i 0 +
        (if decide (tailDelta μ.partTailCount (2 * j) = 1) then
          List.replicate ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) 0
        else
          rightBlock ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) 1
            (μ.parts.count (2 * j - 1) / 2 + tailDelta μ.partTailCount (2 * j))
            (tailSp μ.partTailCount (2 * j))).getD i 0).sum := by
  set tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
  rw [← getElem_eq_getD (by rw [closedSymbolC_bot_length]; exact hi)]
  simp only [closedSymbolC_def]
  rw [ClassicalSymbol.sumList_bot_getElem tl tl _ (fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact (closedSymbolC_term_lengths μ (mem_range'_one_ge hj)).2) hi, List.map_map]
  dsimp only [Function.comp_def]
  congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hb := closedSymbolC_term_bounds μ (mem_range'_one_ge hj)
  rw [closedBlockPairTerm_bot_getD hb.1 hb.2.2 hi, rightBlock_getD_eq hb.1 hi]
  cases hf_b : decide (tailDelta μ.partTailCount (2 * j) = 1)
  · simp only [Bool.false_eq_true, ite_false, true_and]
    exact congrArg (_ + ·) (rightBlock_getD_eq (hb.2.2 hf_b) hi).symm
  · simp only [Bool.true_eq_false, ite_true, ite_false, false_and, replicate_zero_getD]

/-- Equivalence between the closed building-block symbol `closedSymbolC` and the column-by-column
table formula `tableSymbol` in type $C_n$ (`thm:nilp-symbol-closed-formulas`(3)). -/
theorem closedSymbolC_eq_tableSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolC μ m =
      tableSymbol ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2)
        ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) 0 μ.partTailCount m := by
  set tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
  have htl_def : (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2 = tl := rfl
  have htl_len : ∀ k ∈ List.range' 1 m, (μ.partTailCount k + 1) / 2 ≤ tl := fun k hk ↦ by
    have hk1 := mem_range'_one_ge hk; have hle := μ.partTailCount_anti hk1; omega
  have hbl_len : ∀ k ∈ List.range' 1 m, μ.partTailCount k / 2 ≤ tl := fun k hk ↦ by
    have hk1 := mem_range'_one_ge hk; have hle := μ.partTailCount_anti hk1; omega
  have hm_le : m ≤ 2 * ((m + 2) / 2) := by omega
  let f : ℕ → ℕ := fun j ↦ tailSp μ.partTailCount (2 * max j 1)
  have hf : Antitone f := fun a b hab ↦ Nat.div_le_div_right (μ.partTailCount_anti (by omega))
  have hf0 : f 0 ≤ tl := by
    dsimp [f]; rw [show 2 * max 0 1 = 2 by decide, tailSp_def]
    have hle := μ.partTailCount_anti (show 1 ≤ 2 by omega); omega
  have hfU : f ((m + 2) / 2) = 0 := by
    dsimp [f]; rw [tailSp_def, partTailCount_eq_zero_of_gt_head μ (by omega)]
  have habel_sum : ∀ i, i < tl →
      ((List.range' 1 ((m + 2) / 2)).map fun j ↦
        (rightBlock tl (j - 1) (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1))
          (tailSp μ.partTailCount (2 * j))).getD i 0).sum =
      ((List.range' 1 ((m + 2) / 2)).map fun j ↦
        (rightBlock tl 1 (tailSp μ.partTailCount (2 * j)) 0).getD i 0).sum := by
    intro i hi
    have hrect_rw : ∀ j ∈ List.range' 1 ((m + 2) / 2),
        (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1)) = f (j - 1) - f j ∧
        tailSp μ.partTailCount (2 * j) = f j := fun j hj ↦ by
      have hj1 := mem_range'_one_ge hj; dsimp [f]
      refine ⟨?_, by rw [show max j 1 = j by omega]⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · simp
      · rw [ite_eq_right (by omega), blockWidth_def, show max (j - 1) 1 = j - 1 by omega,
          show max j 1 = j by omega, show 2 * j - 1 - 1 = 2 * (j - 1) by omega,
          show 2 * j - 1 + 1 = 2 * j by omega]
    have hcongr : ((List.range' 1 ((m + 2) / 2)).map fun j ↦
        (rightBlock tl (j - 1) (if j = 1 then 0 else blockWidth μ.partTailCount (2 * j - 1))
          (tailSp μ.partTailCount (2 * j))).getD i 0) =
        (List.range' 1 ((m + 2) / 2)).map fun j ↦
          (rightBlock tl (j - 1) (f (j - 1) - f j) (f j)).getD i 0 :=
      List.map_congr_left fun j hj ↦ by rw [(hrect_rw j hj).1, (hrect_rw j hj).2]
    have habel := abel_sum_rightBlock hf hf0 ((m + 2) / 2) hi
    have hU0 : ((m + 2) / 2) * (rightBlock tl 1 (f ((m + 2) / 2)) 0).getD i 0 = 0 := by
      rw [hfU, rightBlock_zero_width tl 1 0 (Nat.zero_le tl), replicate_zero_getD, Nat.mul_zero]
    rw [hU0, Nat.add_zero] at habel
    rw [hcongr, habel]; congr 1
    exact List.map_congr_left fun j hj ↦ by rw [(hrect_rw j hj).2]
  ext1
  · apply List.ext_getElem
    · rw [closedSymbolC_top_length, tableSymbol_top_length tl tl 0 μ.partTailCount m htl_len]
    · intro i hi1 hi2
      rw [closedSymbolC_top_length] at hi1
      rw [getElem_eq_getD (by rw [closedSymbolC_top_length]; exact hi1),
        closedSymbolC_top_getD μ m i hi1, sum_map_add, habel_sum i hi1, ← sum_map_add]
      simp only [tableSymbol_def]
      rw [ClassicalSymbol.sumList_top_getElem tl tl _ (fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
          exact tableColTerm_top_length tl tl _ k 0 (htl_len k hk)) hi1, List.map_map]
      dsimp only [Function.comp_def]
      rw [sum_map_range'_one_eq_of_zero hm_le _ fun k hk1 _ ↦ by
          rw [partTailCount_eq_zero_of_gt_head μ (by omega)]
          exact tableColTerm_zero_getD_top tl tl k 0 i, sum_map_range'_two_mul]
      congr 1; refine List.map_congr_left fun j hj ↦ ?_
      have hj1 := mem_range'_one_ge hj
      have hcnt : μ.parts.count (2 * j - 1) % 2 = 0 :=
        Nat.even_iff.mp (hμ (2 * j - 1) ⟨j - 1, by omega⟩)
      have hle_tl : (μ.partTailCount (2 * j - 1) + 1) / 2 ≤ tl :=
        le_trans (Nat.div_le_div_right (Nat.add_le_add_right
          (μ.partTailCount_anti (show 1 ≤ 2 * j - 1 by omega)) 1)) (by omega)
      have hpair := tableColTerm_pair_top_getD μ (k := 2 * j - 1) (tl := tl) (bl := tl) (t := 0)
        (by omega) hcnt hle_tl hi1
      rw [show 2 * j - 1 + 1 = 2 * j by omega] at hpair; rw [htl_def, hpair.symm]
  · apply List.ext_getElem
    · rw [closedSymbolC_bot_length, tableSymbol_bot_length tl tl 0 μ.partTailCount m hbl_len]
    · intro i hi1 hi2
      rw [closedSymbolC_bot_length] at hi1
      rw [getElem_eq_getD (by rw [closedSymbolC_bot_length]; exact hi1),
        closedSymbolC_bot_getD μ m i hi1, sum_map_add, habel_sum i hi1, ← sum_map_add]
      simp only [tableSymbol_def]
      rw [ClassicalSymbol.sumList_bot_getElem tl tl _ (fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
          exact tableColTerm_bot_length tl tl _ k 0 (hbl_len k hk)) hi1, List.map_map]
      dsimp only [Function.comp_def]
      rw [sum_map_range'_one_eq_of_zero hm_le _ fun k hk1 _ ↦ by
          rw [partTailCount_eq_zero_of_gt_head μ (by omega)]
          exact tableColTerm_zero_getD_bot tl tl k 0 i, sum_map_range'_two_mul]
      congr 1; refine List.map_congr_left fun j hj ↦ ?_
      have hj1 := mem_range'_one_ge hj
      have hcnt : μ.parts.count (2 * j - 1) % 2 = 0 :=
        Nat.even_iff.mp (hμ (2 * j - 1) ⟨j - 1, by omega⟩)
      have hle_bl : μ.partTailCount (2 * j - 1) / 2 ≤ tl :=
        le_trans (Nat.div_le_div_right
          (μ.partTailCount_anti (show 1 ≤ 2 * j - 1 by omega))) (by omega)
      have hpair := tableColTerm_pair_bot_getD μ (k := 2 * j - 1) (tl := tl) (bl := tl) (t := 0)
        (by omega) hcnt hle_bl hi1
      rw [show 2 * j - 1 + 1 = 2 * j by omega] at hpair; rw [htl_def, hpair.symm]

/-- Equivalence between `closedSymbolC` and `classicalSymbolC`
(`thm:nilp-symbol-closed-formulas`(3)). -/
theorem closedSymbolC_eq_classicalSymbolC {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    closedSymbolC μ m = μ.classicalSymbolC := by
  rw [closedSymbolC_eq_tableSymbol hμ hm, ← classicalSymbolC_eq_tableSymbol hμ hm]

/-! ### 3. Rigid symbol inequalities (`thm:nilp-symbol-closed-formulas`(4)) -/

private lemma sum_map_le_sum_map {α : Type*} (xs : List α) (f g : α → ℕ)
    (hfg : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfg a (by simp)) (ih fun x hx ↦ hfg x (by simp [hx]))

private lemma sum_map_indicator_le_one_of_pairwise_disjoint {xs : List ℕ}
    (hnd : xs.Pairwise (· < ·)) (P : ℕ → Prop) [DecidablePred P]
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a < b → ¬ (P a ∧ P b)) :
    (xs.map fun j ↦ if P j then 1 else 0).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have htsort : t.Pairwise (· < ·) := (List.pairwise_cons.mp hnd).2
    have hdisj_t : ∀ x ∈ t, ∀ y ∈ t, x < y → ¬ (P x ∧ P y) :=
      fun x hx y hy hxy ↦ hdisj x (by simp [hx]) y (by simp [hy]) hxy
    simp only [List.map_cons, List.sum_cons]
    by_cases hpa : P a
    · have hzero : (t.map fun j ↦ if P j then 1 else 0).sum = 0 := by
        refine List.sum_eq_zero fun v hv ↦ ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
        have hab : a < b := (List.pairwise_cons.mp hnd).1 b hb
        exact ite_eq_right (fun hpb ↦ hdisj a (by simp) b (by simp [hb]) hab ⟨hpa, hpb⟩)
      rw [ite_eq_left hpa, hzero]
    · rw [ite_eq_right hpa, Nat.zero_add]; exact ih htsort hdisj_t

private lemma part_mem_of_no_gap {N : ℕ} (μ : N.Partition)
    (hgap : ∀ k : ℕ, (μ.parts.sort (· ≥ ·)).getD k 0 ≤
      (μ.parts.sort (· ≥ ·)).getD (k + 1) 0 + 1)
    {a : ℕ} (ha1 : 1 ≤ a) (ha_le : a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0) :
    a ∈ μ.parts := by
  set l := μ.parts.sort (· ≥ ·)
  have hzero : l.getD l.length 0 ≤ a := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl, Option.getD_none]
    exact Nat.zero_le a
  have hex : ∃ i, l.getD i 0 ≤ a := ⟨l.length, hzero⟩
  classical
  let i := Nat.find hex
  have hi_le : l.getD i 0 ≤ a := Nat.find_spec hex
  have ha_eq : l.getD i 0 = a := by
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · rw [hi0] at hi_le ⊢; omega
    · have hprev : a < l.getD (i - 1) 0 := not_le.mp (Nat.find_min hex (by omega))
      have hs := hgap (i - 1); rw [Nat.sub_add_cancel hipos] at hs; omega
  have hi_lt : i < l.length := by
    by_contra hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge), Option.getD_none]
      at ha_eq; omega
  rw [← getElem_eq_getD hi_lt] at ha_eq
  exact (Multiset.mem_sort (· ≥ ·)).mp (ha_eq ▸ List.getElem_mem hi_lt)

private lemma mem_sort_parts_getD_head_of_partTailCount_pos {N : ℕ} (μ : N.Partition)
    {k : ℕ} (hk : 0 < μ.partTailCount k) :
    k ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
  by_contra hlt; rw [partTailCount_eq_zero_of_gt_head μ (not_le.mp hlt)] at hk; omega

private lemma bd_rect_sum_shift_eq {N : ℕ} (μ : N.Partition) {a b m i : ℕ}
    (ha : a = b + 1) (hb : μ.partTailCount 1 / 2 ≤ b) :
    ((List.range' 1 ((m + 1) / 2)).map fun j ↦
      if a - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i + 1 ∧
          i + 1 < a - tailSp μ.partTailCount (2 * j + 1) then j - 1 else 0).sum =
    ((List.range' 1 ((m + 1) / 2)).map fun j ↦
      if b - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i ∧
          i < b - tailSp μ.partTailCount (2 * j + 1) then j - 1 else 0).sum := by
  congr 1; refine List.map_congr_left fun j hj ↦ ?_
  have hw := (closedBlockBD_bot_bounds μ (bl := b) (mem_range'_one_ge hj) hb).1
  have hiff : (a - tailSp μ.partTailCount (2 * j + 1) -
      blockWidth μ.partTailCount (2 * j) ≤ i + 1 ∧
      i + 1 < a - tailSp μ.partTailCount (2 * j + 1)) ↔
      (b - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i ∧
      i < b - tailSp μ.partTailCount (2 * j + 1)) := by omega
  simp only [hiff]

/-- For any orthogonal partition `ν` of `2 * n + 1` without gaps, the symbol satisfies
$\alpha_{i+1} \le \beta_i$ for all `i + 1 < ν.classicalSymbolB.top.length`
(`thm:nilp-symbol-closed-formulas`(4)). -/
theorem classicalSymbolB_alpha_succ_le_beta_of_no_gap {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult)
    (hgap : ∀ k : ℕ, (ν.parts.sort (· ≥ ·)).getD k 0 ≤
      (ν.parts.sort (· ≥ ·)).getD (k + 1) 0 + 1)
    {i : ℕ} (hi : i + 1 < ν.classicalSymbolB.top.length) :
    ν.classicalSymbolB.top[i + 1] ≤
      ν.classicalSymbolB.bot[i]'(by
        have hlen := classicalSymbolB_length hν
        obtain ⟨k, hk⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν; omega) := by
  set m := (ν.parts.sort (· ≥ ·)).getD 0 0
  set tl := (ν.partTailCount 1 + 1) / 2; set bl := (ν.partTailCount 1 - 1) / 2
  obtain ⟨r, hr⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν
  have hlenB := classicalSymbolB_length hν
  have htl_eq : tl = r + 1 := by dsimp only [tl]; omega
  have hbl_eq : bl = r := by dsimp only [bl]; omega
  have hi_tl : i + 1 < tl := by dsimp only [tl]; rw [← hlenB.1]; exact hi
  have hi_bl : i < bl := by omega
  have hsym := (closedSymbolB_eq_classicalSymbolB hν (le_refl m)).symm
  have htop_eq : ν.classicalSymbolB.top[i + 1] =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if tl - tailSp ν.partTailCount (2 * j + 1) - blockWidth ν.partTailCount (2 * j) ≤ i + 1 ∧
            i + 1 < tl - tailSp ν.partTailCount (2 * j + 1) then j - 1 else 0).sum +
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta ν.partTailCount (2 * j + 1) = 1) = true ∧
            tl - tailSp ν.partTailCount (2 * j + 1) -
              (ν.parts.count (2 * j) / 2 + tailDelta ν.partTailCount (2 * j + 1)) ≤ i + 1 ∧
            i + 1 < tl - tailSp ν.partTailCount (2 * j + 1) then 1 else 0).sum := by
    rw [getElem_eq_getD hi, congrArg (fun s : ClassicalSymbol ↦ s.top.getD (i + 1) 0) hsym,
      closedSymbolB_top_getD ν m (i + 1) hi_tl, closedBlockSymbolBD_top_split ν le_rfl hi_tl]
  have hbot_eq : ν.classicalSymbolB.bot[i]'(by rw [hlenB.2]; exact hi_bl) =
      1 + ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if bl - tailSp ν.partTailCount (2 * j + 1) - blockWidth ν.partTailCount (2 * j) ≤ i ∧
            i < bl - tailSp ν.partTailCount (2 * j + 1) then j - 1 else 0).sum +
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta ν.partTailCount (2 * j + 1) = 1) = false ∧
            bl - tailSp ν.partTailCount (2 * j + 1) -
              (ν.parts.count (2 * j) / 2 + tailDelta ν.partTailCount (2 * j + 1)) ≤ i ∧
            i < bl - tailSp ν.partTailCount (2 * j + 1) then 1 else 0).sum := by
    rw [getElem_eq_getD (by rw [hlenB.2]; exact hi_bl),
      congrArg (fun s : ClassicalSymbol ↦ s.bot.getD i 0) hsym,
      closedSymbolB_bot_getD hν m i hi_bl,
      closedBlockSymbolBD_bot_split ν (by omega) hi_bl, Nat.add_assoc]
  have hrect_eq := bd_rect_sum_shift_eq ν (a := tl) (b := bl) (m := m) (i := i)
    (by omega) (by omega)
  have hdelta_le :
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta ν.partTailCount (2 * j + 1) = 1) = true ∧
            tl - tailSp ν.partTailCount (2 * j + 1) -
              (ν.parts.count (2 * j) / 2 + tailDelta ν.partTailCount (2 * j + 1)) ≤ i + 1 ∧
            i + 1 < tl - tailSp ν.partTailCount (2 * j + 1) then 1 else 0).sum ≤ 1 := by
    refine sum_map_indicator_le_one_of_pairwise_disjoint List.pairwise_lt_range' _ ?_
    intro j₁ hj₁ j₂ hj₂ hjlt ⟨hP₁, hP₂⟩
    have hj₁_1 := mem_range'_one_ge hj₁
    have hd1 := of_decide_eq_true hP₁.1; have hmod2 := of_decide_eq_true hP₂.1
    rw [tailDelta_def] at hd1 hmod2
    have hL2_pos : 0 < ν.partTailCount (2 * j₂) :=
      lt_of_lt_of_le (by omega) (ν.partTailCount_anti (show 2 * j₂ ≤ 2 * j₂ + 1 by omega))
    have h2_le_m : 2 * j₂ ≤ m := mem_sort_parts_getD_head_of_partTailCount_pos ν hL2_pos
    have hcnt_pos : 0 < ν.parts.count (2 * j₂ - 1) :=
      Multiset.count_pos.mpr (part_mem_of_no_gap ν hgap (by omega) (by omega))
    have hsub1 : ν.partTailCount (2 * j₂ - 1) - ν.partTailCount (2 * j₂) =
        ν.parts.count (2 * j₂ - 1) := by
      have h := partTailCount_sub_succ ν (2 * j₂ - 1)
      rwa [show 2 * j₂ - 1 + 1 = 2 * j₂ by omega] at h
    have hsub2 := partTailCount_sub_succ ν (2 * j₂)
    have hcnt_even : ν.parts.count (2 * j₂) % 2 = 0 :=
      Nat.even_iff.mp (hν (2 * j₂) (even_two_mul j₂))
    have hle_a := ν.partTailCount_anti (show 2 * j₂ - 1 ≤ 2 * j₂ by omega)
    have hle_b := ν.partTailCount_anti (show 2 * j₂ ≤ 2 * j₂ + 1 by omega)
    have hle_c := ν.partTailCount_anti (show 2 * j₁ + 1 ≤ 2 * j₂ - 1 by omega)
    have hle1 := ν.partTailCount_anti (show 1 ≤ 2 * j₁ + 1 by omega)
    have hle2 := ν.partTailCount_anti (show 1 ≤ 2 * j₂ + 1 by omega)
    have hP1b := hP₁.2; have hP2b := hP₂.2
    rw [tailDelta_def, tailSp_def] at hP1b hP2b; omega
  rw [htop_eq, hbot_eq, hrect_eq]; omega

/-- Specialization of `classicalSymbolB_alpha_succ_le_beta_of_no_gap` to rigid type-$B_n$
partitions (`thm:nilp-symbol-closed-formulas`(4)). -/
theorem classicalSymbolB_alpha_succ_le_beta {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidTypeB) {i : ℕ} (hi : i + 1 < ν.classicalSymbolB.top.length) :
    ν.classicalSymbolB.top[i + 1] ≤
      ν.classicalSymbolB.bot[i]'(by
        have h1 := ((isRigidTypeB_def ν).mp hν).1
        have hlen := classicalSymbolB_length h1
        obtain ⟨k, hk⟩ := odd_partTailCount_one_of_isEvenPartEvenMult h1; omega) :=
  classicalSymbolB_alpha_succ_le_beta_of_no_gap ((isRigidTypeB_def ν).mp hν).1
    ((isRigidTypeB_def ν).mp hν).2.1 hi

/-- For any orthogonal partition `ν` of `2 * n + 1` without gaps, the first top-row entry is `0`
(`thm:nilp-symbol-closed-formulas`(4)). -/
theorem classicalSymbolB_top_zero_of_no_gap {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult)
    (hgap : ∀ k : ℕ, (ν.parts.sort (· ≥ ·)).getD k 0 ≤
      (ν.parts.sort (· ≥ ·)).getD (k + 1) 0 + 1) :
    ν.classicalSymbolB.top[0]'(by
        have hlen := classicalSymbolB_length hν
        obtain ⟨k, hk⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν; omega) = 0 := by
  set m := (ν.parts.sort (· ≥ ·)).getD 0 0; set tl := (ν.partTailCount 1 + 1) / 2
  obtain ⟨r, hr⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν
  have hlenB := classicalSymbolB_length hν
  have htl_eq : tl = r + 1 := by dsimp only [tl]; omega
  have h0_tl : 0 < tl := by omega
  have hm_pos : 1 ≤ m := mem_sort_parts_getD_head_of_partTailCount_pos ν (by omega)
  have hcnt1 : 0 < ν.parts.count 1 :=
    Multiset.count_pos.mpr (part_mem_of_no_gap ν hgap le_rfl hm_pos)
  have hsub1 := partTailCount_sub_succ ν 1; simp only [Nat.reduceAdd] at hsub1
  have hle21 := ν.partTailCount_anti (show 1 ≤ 2 by omega)
  have hsym := (closedSymbolB_eq_classicalSymbolB hν (le_refl m)).symm
  rw [getElem_eq_getD (by rw [hlenB.1]; exact h0_tl),
    congrArg (fun s : ClassicalSymbol ↦ s.top.getD 0 0) hsym,
    closedSymbolB_top_getD ν m 0 h0_tl, closedBlockSymbolBD_top_split ν le_rfl h0_tl]
  have hz1 : ((List.range' 1 ((m + 1) / 2)).map fun j ↦
      if tl - tailSp ν.partTailCount (2 * j + 1) - blockWidth ν.partTailCount (2 * j) ≤ 0 ∧
          0 < tl - tailSp ν.partTailCount (2 * j + 1) then j - 1 else 0).sum = 0 := by
    refine List.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have hj1 := mem_range'_one_ge hj
    have hle3 := ν.partTailCount_anti (show 1 ≤ 2 * j - 1 by omega)
    have hle4 := ν.partTailCount_anti (show 2 * j - 1 ≤ 2 * j + 1 by omega)
    rw [blockWidth_def, tailSp_def, tailSp_def, ite_eq_right (by omega)]
  have hz2 : ((List.range' 1 ((m + 1) / 2)).map fun j ↦
      if decide (tailDelta ν.partTailCount (2 * j + 1) = 1) = true ∧
          tl - tailSp ν.partTailCount (2 * j + 1) -
            (ν.parts.count (2 * j) / 2 + tailDelta ν.partTailCount (2 * j + 1)) ≤ 0 ∧
          0 < tl - tailSp ν.partTailCount (2 * j + 1) then 1 else 0).sum = 0 := by
    refine List.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have hj1 := mem_range'_one_ge hj
    rw [ite_eq_right]; rintro ⟨hflag, hle0, _⟩
    have hmod := of_decide_eq_true hflag; rw [tailDelta_def] at hmod
    have hsub2j := partTailCount_sub_succ ν (2 * j)
    have hcnt2j : ν.parts.count (2 * j) % 2 = 0 := Nat.even_iff.mp (hν (2 * j) (even_two_mul j))
    have hle_a := ν.partTailCount_anti (show 2 ≤ 2 * j by omega)
    have hle_b := ν.partTailCount_anti (show 2 * j ≤ 2 * j + 1 by omega)
    rw [tailDelta_def, tailSp_def] at hle0; omega
  rw [hz1, hz2]

/-- Specialization of `classicalSymbolB_top_zero_of_no_gap` to rigid type-$B_n$ partitions. -/
theorem classicalSymbolB_top_zero {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRigidTypeB) :
    ν.classicalSymbolB.top[0]'(by
        have h1 := ((isRigidTypeB_def ν).mp hν).1
        have hlen := classicalSymbolB_length h1
        obtain ⟨k, hk⟩ := odd_partTailCount_one_of_isEvenPartEvenMult h1; omega) = 0 :=
  classicalSymbolB_top_zero_of_no_gap ((isRigidTypeB_def ν).mp hν).1
    ((isRigidTypeB_def ν).mp hν).2.1

/-- For every orthogonal partition `μ` of `2 * n` (`IsEvenPartEvenMult`, and in particular every
rigid type-$D_n$ partition), the symbol satisfies $\beta_{i+1} \le \alpha_i$ for all
`i < μ.classicalSymbolD.top.length` (`thm:nilp-symbol-closed-formulas`(4)). -/
theorem classicalSymbolD_beta_succ_le_alpha {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) {i : ℕ} (hi : i < μ.classicalSymbolD.top.length) :
    μ.classicalSymbolD.bot[i + 1]'(by
        have hlen := classicalSymbolD_length hμ; omega) ≤ μ.classicalSymbolD.top[i] := by
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  set tl := μ.partTailCount 1 / 2; set bl := μ.partTailCount 1 / 2 + 1
  obtain ⟨r, hr⟩ := even_partTailCount_one_of_isEvenPartEvenMult hμ
  have hlenD := classicalSymbolD_length hμ
  have htl_eq : tl = r := by dsimp only [tl]; omega
  have hbl_eq : bl = r + 1 := by dsimp only [bl]; omega
  have hi_tl : i < tl := by dsimp only [tl]; rw [← hlenD.1]; exact hi
  have hi_bl : i + 1 < bl := by omega
  have hsym := (closedSymbolD_eq_classicalSymbolD hμ (le_refl m)).symm
  have htop_eq : μ.classicalSymbolD.top[i] =
      1 + ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if tl - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i ∧
            i < tl - tailSp μ.partTailCount (2 * j + 1) then j - 1 else 0).sum +
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = true ∧
            tl - tailSp μ.partTailCount (2 * j + 1) -
              (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1)) ≤ i ∧
            i < tl - tailSp μ.partTailCount (2 * j + 1) then 1 else 0).sum := by
    rw [getElem_eq_getD hi, congrArg (fun s : ClassicalSymbol ↦ s.top.getD i 0) hsym,
      closedSymbolD_top_getD hμ m i hi_tl,
      closedBlockSymbolBD_top_split μ (by omega) hi_tl, Nat.add_assoc]
  have hbot_eq : μ.classicalSymbolD.bot[i + 1]'(by rw [hlenD.2]; exact hi_bl) =
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if bl - tailSp μ.partTailCount (2 * j + 1) - blockWidth μ.partTailCount (2 * j) ≤ i + 1 ∧
            i + 1 < bl - tailSp μ.partTailCount (2 * j + 1) then j - 1 else 0).sum +
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = false ∧
            bl - tailSp μ.partTailCount (2 * j + 1) -
              (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1)) ≤ i + 1 ∧
            i + 1 < bl - tailSp μ.partTailCount (2 * j + 1) then 1 else 0).sum := by
    rw [getElem_eq_getD (by rw [hlenD.2]; exact hi_bl),
      congrArg (fun s : ClassicalSymbol ↦ s.bot.getD (i + 1) 0) hsym,
      closedSymbolD_bot_getD μ m (i + 1) hi_bl,
      closedBlockSymbolBD_bot_split μ (by omega) hi_bl]
  have hrect_eq := (bd_rect_sum_shift_eq μ (a := bl) (b := tl) (m := m) (i := i)
    (by omega) (by omega)).symm
  have hdelta_le :
      ((List.range' 1 ((m + 1) / 2)).map fun j ↦
        if decide (tailDelta μ.partTailCount (2 * j + 1) = 1) = false ∧
            bl - tailSp μ.partTailCount (2 * j + 1) -
              (μ.parts.count (2 * j) / 2 + tailDelta μ.partTailCount (2 * j + 1)) ≤ i + 1 ∧
            i + 1 < bl - tailSp μ.partTailCount (2 * j + 1) then 1 else 0).sum ≤ 1 := by
    refine sum_map_indicator_le_one_of_pairwise_disjoint List.pairwise_lt_range' _ ?_
    intro j₁ hj₁ j₂ hj₂ hjlt ⟨hP₁, hP₂⟩
    have hj₁_1 := mem_range'_one_ge hj₁
    have hmod1 : μ.partTailCount (2 * j₁ + 1) % 2 ≠ 1 := by
      intro h; have h1 := hP₁.1; rw [tailDelta_def, h] at h1; simp at h1
    have hmod2 : μ.partTailCount (2 * j₂ + 1) % 2 ≠ 1 := by
      intro h; have h2 := hP₂.1; rw [tailDelta_def, h] at h2; simp at h2
    have hsub2 := partTailCount_sub_succ μ (2 * j₂)
    have hle_b := μ.partTailCount_anti (show 2 * j₂ ≤ 2 * j₂ + 1 by omega)
    have hle_c := μ.partTailCount_anti (show 2 * j₁ + 1 ≤ 2 * j₂ by omega)
    have hle1 := μ.partTailCount_anti (show 1 ≤ 2 * j₁ + 1 by omega)
    have hle2 := μ.partTailCount_anti (show 1 ≤ 2 * j₂ + 1 by omega)
    have hP1b := hP₁.2; have hP2b := hP₂.2
    rw [tailDelta_def, tailSp_def] at hP1b hP2b; omega
  rw [htop_eq, hbot_eq, hrect_eq]; omega

/-- For a symplectic partition `μ` of `2 * n` (`IsOddPartEvenMult`) whose transposed row lengths
`μ.partTailCount j` (`1 ≤ j ≤ m`) are all odd, the symbol satisfies $\beta_i \le \alpha_i$ for all
`i < μ.classicalSymbolC.top.length` (`thm:nilp-symbol-closed-formulas`(4)). -/
theorem classicalSymbolC_beta_le_alpha_of_odd_tailCounts {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult)
    (hodd : ∀ j, 1 ≤ j → j ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 → Odd (μ.partTailCount j))
    {i : ℕ} (hi : i < μ.classicalSymbolC.top.length) :
    μ.classicalSymbolC.bot[i]'(by
        have hlen := classicalSymbolC_length hμ; omega) ≤ μ.classicalSymbolC.top[i] := by
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  set tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
  have hlenC := classicalSymbolC_length hμ
  have hi_tl : i < tl := by dsimp only [tl]; rw [← hlenC.1]; exact hi
  have hsym := (closedSymbolC_eq_classicalSymbolC hμ (le_refl m)).symm
  have hm_even : m = 0 ∨ Even m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exact Or.inl hm0
    · by_contra hne
      have hmo : Odd m := Nat.not_even_iff_odd.mp (fun h ↦ hne (Or.inr h))
      exact (Nat.not_odd_iff_even.mpr
        (even_partTailCount_last_of_odd_head_of_isOddPartEvenMult hμ rfl hmo))
        (hodd m hmpos (le_refl m))
  rw [getElem_eq_getD (by rw [hlenC.2]; exact hi), getElem_eq_getD hi,
    congrArg (fun s : ClassicalSymbol ↦ s.bot.getD i 0) hsym,
    congrArg (fun s : ClassicalSymbol ↦ s.top.getD i 0) hsym,
    closedSymbolC_bot_getD μ m i hi_tl, closedSymbolC_top_getD μ m i hi_tl]
  refine sum_map_le_sum_map _ _ _ fun j hj ↦ ?_
  have hj1 := mem_range'_one_ge hj
  by_cases h2jm : 2 * j ≤ m
  · have hmod := Nat.odd_iff.mp (hodd (2 * j) (by omega) h2jm)
    have hflag : decide (tailDelta μ.partTailCount (2 * j) = 1) = true :=
      decide_eq_true (by rw [tailDelta_def, hmod])
    simp [hflag]
  · have hm_lt_odd : m < 2 * j - 1 := by rcases hm_even with hm0 | ⟨q, hmq⟩ <;> omega
    have hcnt0 : μ.parts.count (2 * j - 1) = 0 := by
      rw [Multiset.count_eq_zero]; intro hmem
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hmem)
      have h1 : (μ.parts.sort (· ≥ ·)).getD k 0 ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
        rw [← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition]
        exact (YoungDiagram.ofPartition μ).rowLen_anti 0 k (Nat.zero_le k)
      change (μ.parts.sort (· ≥ ·)).getD k 0 ≤ m at h1
      rw [← getElem_eq_getD hk, heq] at h1; omega
    have hL0 : μ.partTailCount (2 * j) = 0 := partTailCount_eq_zero_of_gt_head μ (by omega)
    have hsp0 : tailSp μ.partTailCount (2 * j) = 0 := by rw [tailSp_def, hL0]
    rw [hcnt0, tailDelta_def, hL0, hsp0]
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod,
      rightBlock_zero_width _ 1 0 (Nat.zero_le _)]
    exact le_rfl

/-- For a symplectic partition `μ` of `2 * n` (`IsOddPartEvenMult`) whose transposed row lengths
`μ.partTailCount j` (`1 ≤ j ≤ m`) are all even, the symbol satisfies $\alpha_i \le \beta_i$ for all
`i < μ.classicalSymbolC.top.length` (`thm:nilp-symbol-closed-formulas`(4)). -/
theorem classicalSymbolC_alpha_le_beta_of_even_tailCounts {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult)
    (heven : ∀ j, 1 ≤ j → j ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 → Even (μ.partTailCount j))
    {i : ℕ} (hi : i < μ.classicalSymbolC.top.length) :
    μ.classicalSymbolC.top[i] ≤
      μ.classicalSymbolC.bot[i]'(by
        have hlen := classicalSymbolC_length hμ; omega) := by
  set m := (μ.parts.sort (· ≥ ·)).getD 0 0
  set tl := (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2
  have hlenC := classicalSymbolC_length hμ
  have hi_tl : i < tl := by dsimp only [tl]; rw [← hlenC.1]; exact hi
  have hsym := (closedSymbolC_eq_classicalSymbolC hμ (le_refl m)).symm
  rw [getElem_eq_getD hi, getElem_eq_getD (by rw [hlenC.2]; exact hi),
    congrArg (fun s : ClassicalSymbol ↦ s.top.getD i 0) hsym,
    congrArg (fun s : ClassicalSymbol ↦ s.bot.getD i 0) hsym,
    closedSymbolC_top_getD μ m i hi_tl, closedSymbolC_bot_getD μ m i hi_tl]
  refine sum_map_le_sum_map _ _ _ fun j hj ↦ ?_
  have hj1 := mem_range'_one_ge hj
  have hmod : μ.partTailCount (2 * j) % 2 = 0 := by
    by_cases h2jm : 2 * j ≤ m
    · exact Nat.even_iff.mp (heven (2 * j) (by omega) h2jm)
    · rw [partTailCount_eq_zero_of_gt_head μ (by omega)]
  have hflag : decide (tailDelta μ.partTailCount (2 * j) = 1) = false := by
    rw [tailDelta_def, hmod]; decide
  simp [hflag]

end Nat.Partition
