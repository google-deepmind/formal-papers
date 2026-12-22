module

public import PaperLib.InformationTheory.Coding.PolarCode.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Universal Polar Partial Order, Decreasing Monomial Sets, and Reed–Muller Equivalence

This module develops the universal channel-reliability partial order on synthetic coordinate
indices $\mathrm{Fin}(2^n)$ for binary polar codes, its suffix-weight majorization
characterization and decidability, extreme-weight threshold laws, decreasing polar information
sets and their minimal antichain generators, and the permutation equivalence between weight-sliced
polar codes and binary Reed–Muller codes `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n` under
standard Lean axioms.

## Main declarations

* `InformationTheory.PolarBitDom`, `InformationTheory.polarBitDom_def`,
  `InformationTheory.polarBitDom_iff_ldiff_eq_zero`, `InformationTheory.PolarLeftSwap`,
  `InformationTheory.polarLeftSwap_def`, `InformationTheory.polarLeftSwap_iff_testBit`,
  `InformationTheory.PolarChannelLE`, `InformationTheory.polarChannelLE_def`,
  `InformationTheory.polarChannelLE_refl`, `InformationTheory.polarChannelLE_trans`,
  `InformationTheory.polarChannelLE_of_polarBitDom`,
  `InformationTheory.polarChannelLE_of_polarLeftSwap`,
  `InformationTheory.le_of_polarChannelLE`,
  `InformationTheory.popcount_le_of_polarChannelLE`,
  `InformationTheory.polarChannelLE_antisymm`,
  `InformationTheory.polarChannelLE_zero_left`,
  `InformationTheory.polarChannelLE_last_right`:
  elementary bitwise domination and adjacent left bit-swap generators, together with the induced
  universal partial order $\preceq$ on $\mathrm{Fin}(2^n)$.
* `InformationTheory.polarSuffixWeight`, `InformationTheory.polarSuffixWeight_def`,
  `InformationTheory.polarSuffixWeight_zero_eq_popcount`,
  `InformationTheory.polarBitSwap_lt_two_pow`, `InformationTheory.polarChannelLE_swap_jump`,
  `InformationTheory.polarChannelLE_iff_polarSuffixWeight_le`,
  `InformationTheory.instDecidableRelPolarChannelLE`:
  general upward bit-swap transitions, binary suffix-weight majorization equivalence, and
  computable decidability of `PolarChannelLE`.
* `InformationTheory.polarChannelLE_two_pow_sub_one_iff`,
  `InformationTheory.popcount_two_pow_sub_two_pow`,
  `InformationTheory.polarChannelLE_two_pow_sub_two_pow_of_popcount_eq`,
  `InformationTheory.polarChannelLE_of_two_pow_sub_two_pow_iff`:
  extreme-weight threshold characterizations for $2^m - 1$ and $2^n - 2^{n - m}$.
* `InformationTheory.IsDecreasingPolarSet`, `InformationTheory.isDecreasingPolarSet_def`,
  `InformationTheory.polarUpperClosure`, `InformationTheory.polarMinimalGenerators`,
  `InformationTheory.polarUpperClosure_polarMinimalGenerators`:
  decreasing (upward-closed) polar information sets, upper closures, and minimal generator
  recovery.
* `InformationTheory.polarReedMullerSet`,
  `InformationTheory.polarReedMullerSet_eq_polarUpperClosure`,
  `InformationTheory.polarMinimalGenerators_polarReedMullerSet`,
  `InformationTheory.finrank_polarCode_polarReedMullerSet`,
  `InformationTheory.hammingMinDist_polarCode_polarReedMullerSet`,
  `InformationTheory.isPermutationEquivalent_polarReedMuller_reedMullerCode`:
  weight-threshold polar Reed–Muller sets, exact parameters, and coordinate-permutation
  equivalence with `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n`.

## References

* Andreas Zunker, Marvin Geiselhart, Lucas Johannsen, Claus Kestel, Stephan ten Brink, et al.,
  *Row-Merged Polar Codes: Analysis, Design and Decoder Implementation*, arXiv:2312.14749 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix TauCeti
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Binary bit-support helpers -/

private theorem testBit_eq_false_of_lt_two_pow {x n l : ℕ} (hx : x < 2 ^ n) (hl : n ≤ l) :
    x.testBit l = false :=
  Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hl))

private theorem mem_equivBitIndices_iff_testBit {x r : ℕ} :
    r ∈ Finset.equivBitIndices x ↔ x.testBit r = true := by
  simp [Finset.equivBitIndices_apply]

private theorem equivBitIndices_subset_range_of_lt {x n : ℕ} (hx : x < 2 ^ n) :
    Finset.equivBitIndices x ⊆ Finset.range n := by
  intro r hr
  rw [Finset.mem_range]
  by_contra hnr
  rw [mem_equivBitIndices_iff_testBit,
    testBit_eq_false_of_lt_two_pow hx (Nat.le_of_not_lt hnr)] at hr
  exact Bool.false_ne_true hr

private theorem ldiff_eq_zero_iff_equivBitIndices_subset {a b : ℕ} :
    Nat.ldiff a b = 0 ↔ Finset.equivBitIndices a ⊆ Finset.equivBitIndices b := by
  rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.equivBitIndices_ldiff]
  have h0 : (∅ : Finset ℕ) = Finset.equivBitIndices 0 := by simp
  rw [h0, Finset.equivBitIndices.injective.eq_iff]

private theorem equivBitIndices_le_of_subset {a b : ℕ}
    (h : Finset.equivBitIndices a ⊆ Finset.equivBitIndices b) : a ≤ b := by
  have ha : a = ∑ k ∈ Finset.equivBitIndices a, 2 ^ k := by simp
  have hb : b = ∑ k ∈ Finset.equivBitIndices b, 2 ^ k := by simp
  rw [ha, hb]
  exact Finset.sum_le_sum_of_subset h

private theorem equivBitIndices_add_two_pow {a l : ℕ} (hl : a.testBit l = false) :
    Finset.equivBitIndices (a + 2 ^ l) = insert l (Finset.equivBitIndices a) := by
  have hnot : l ∉ Finset.equivBitIndices a := by
    rw [mem_equivBitIndices_iff_testBit, hl]
    decide
  apply Finset.equivBitIndices.symm.injective
  rw [Finset.equivBitIndices.symm_apply_apply]
  change a + 2 ^ l = ∑ r ∈ insert l (Finset.equivBitIndices a), 2 ^ r
  rw [Finset.sum_insert hnot]
  have hasum : ∑ r ∈ Finset.equivBitIndices a, 2 ^ r = a :=
    Finset.equivBitIndices.symm_apply_apply a
  omega

private theorem equivBitIndices_sub_two_pow {a k : ℕ} (hk : a.testBit k = true) :
    Finset.equivBitIndices (a - 2 ^ k) = (Finset.equivBitIndices a).erase k := by
  have hmem : k ∈ Finset.equivBitIndices a := mem_equivBitIndices_iff_testBit.mpr hk
  apply Finset.equivBitIndices.symm.injective
  rw [Finset.equivBitIndices.symm_apply_apply]
  change a - 2 ^ k = ∑ r ∈ (Finset.equivBitIndices a).erase k, 2 ^ r
  have hasum : 2 ^ k + ∑ r ∈ (Finset.equivBitIndices a).erase k, 2 ^ r = a := by
    rw [Finset.add_sum_erase _ _ hmem]
    exact Finset.equivBitIndices.symm_apply_apply a
  omega

private theorem equivBitIndices_sub_add_two_pow {a k l : ℕ}
    (hk : a.testBit k = true) (hl : a.testBit l = false) :
    Finset.equivBitIndices (a - 2 ^ k + 2 ^ l) =
      insert l ((Finset.equivBitIndices a).erase k) := by
  have hl_sub : (a - 2 ^ k).testBit l = false := by
    by_contra htrue
    rw [Bool.not_eq_false] at htrue
    have hmem : l ∈ Finset.equivBitIndices (a - 2 ^ k) :=
      mem_equivBitIndices_iff_testBit.mpr htrue
    rw [equivBitIndices_sub_two_pow hk] at hmem
    have hla := mem_equivBitIndices_iff_testBit.mp (Finset.mem_of_mem_erase hmem)
    rw [hl] at hla
    exact Bool.false_ne_true hla
  rw [equivBitIndices_add_two_pow hl_sub, equivBitIndices_sub_two_pow hk]

private theorem testBit_sub_add_two_pow {a k l : ℕ} (hkl : k ≠ l)
    (hk : a.testBit k = true) (hl : a.testBit l = false) (r : ℕ) :
    (a - 2 ^ k + 2 ^ l).testBit r =
      if r = l then true else if r = k then false else a.testBit r := by
  rw [Bool.eq_iff_iff, ← mem_equivBitIndices_iff_testBit,
    equivBitIndices_sub_add_two_pow hk hl, Finset.mem_insert, Finset.mem_erase,
    mem_equivBitIndices_iff_testBit]
  rcases eq_or_ne r l with rfl | hrl
  · simp
  · rcases eq_or_ne r k with rfl | hrk
    · simp [hkl]
    · simp [hrl, hrk]

private theorem add_two_pow_lt_two_pow {x n l : ℕ} (hx : x < 2 ^ n) (hl : l < n)
    (hl_bit : x.testBit l = false) : x + 2 ^ l < 2 ^ n := by
  have hand : x &&& 2 ^ l = 0 := by
    rw [Nat.and_two_pow, hl_bit]
    simp
  rw [Nat.add_eq_lor_iff.mpr hand]
  exact Nat.or_lt_two_pow hx (Nat.pow_lt_pow_right Nat.one_lt_two hl)

/-! ### 2. Elementary generators and the universal reliability partial order -/

/-- Bitwise support domination on $\mathrm{Fin}(2^n)$: every set bit of $i$ below $n$ is also set
in $j$. -/
def PolarBitDom (n : ℕ) (i j : Fin (2 ^ n)) : Prop :=
  ∀ l < n, i.val.testBit l = true → j.val.testBit l = true

/-- Definitional expansion of `InformationTheory.PolarBitDom`. -/
theorem polarBitDom_def (n : ℕ) (i j : Fin (2 ^ n)) :
    PolarBitDom n i j = (∀ l < n, i.val.testBit l = true → j.val.testBit l = true) :=
  (rfl)

/-- `PolarBitDom n i j` holds if and only if `Nat.ldiff i.1 j.1 = 0`. -/
@[simp]
theorem polarBitDom_iff_ldiff_eq_zero {n : ℕ} {i j : Fin (2 ^ n)} :
    PolarBitDom n i j ↔ Nat.ldiff i.val j.val = 0 := by
  rw [polarBitDom_def, ldiff_eq_zero_iff_equivBitIndices_subset, Finset.subset_iff]
  constructor
  · intro h l hl
    have hln : l < n := Finset.mem_range.mp (equivBitIndices_subset_range_of_lt i.isLt hl)
    exact mem_equivBitIndices_iff_testBit.mpr
      (h l hln (mem_equivBitIndices_iff_testBit.mp hl))
  · intro h l _ hbit
    exact mem_equivBitIndices_iff_testBit.mp
      (h (mem_equivBitIndices_iff_testBit.mpr hbit))

/-- Adjacent upward bit-swap on $\mathrm{Fin}(2^n)$: at some position $l$ with $l + 1 < n$, $i$
has bit $l$ equal to $1$ and bit $l + 1$ equal to $0$, and $j = i - 2^l + 2^{l+1}$. -/
def PolarLeftSwap (n : ℕ) (i j : Fin (2 ^ n)) : Prop :=
  ∃ l, l + 1 < n ∧ i.val.testBit l = true ∧ i.val.testBit (l + 1) = false ∧
    j.val = i.val - 2 ^ l + 2 ^ (l + 1)

/-- Definitional expansion of `InformationTheory.PolarLeftSwap`. -/
theorem polarLeftSwap_def (n : ℕ) (i j : Fin (2 ^ n)) :
    PolarLeftSwap n i j =
      (∃ l, l + 1 < n ∧ i.val.testBit l = true ∧ i.val.testBit (l + 1) = false ∧
        j.val = i.val - 2 ^ l + 2 ^ (l + 1)) :=
  (rfl)

/-- Bitwise characterization of `InformationTheory.PolarLeftSwap`: $j$ swaps bit $l$ ($1 \to 0$)
and bit $l + 1$ ($0 \to 1$) while agreeing with $i$ at all other bit positions. -/
theorem polarLeftSwap_iff_testBit {n : ℕ} {i j : Fin (2 ^ n)} :
    PolarLeftSwap n i j ↔
      ∃ l, l + 1 < n ∧ i.val.testBit l = true ∧ i.val.testBit (l + 1) = false ∧
        j.val.testBit l = false ∧ j.val.testBit (l + 1) = true ∧
        ∀ r, r ≠ l → r ≠ l + 1 → j.val.testBit r = i.val.testBit r := by
  rw [polarLeftSwap_def]
  constructor
  · rintro ⟨l, hl, hbit0, hbit1, hj⟩
    have hne : l ≠ l + 1 := by omega
    refine ⟨l, hl, hbit0, hbit1, ?_, ?_, ?_⟩
    · rw [hj, testBit_sub_add_two_pow hne hbit0 hbit1 l]
      simp
    · rw [hj, testBit_sub_add_two_pow hne hbit0 hbit1 (l + 1)]
      simp
    · intro r hrl hrl1
      rw [hj, testBit_sub_add_two_pow hne hbit0 hbit1 r]
      simp [hrl, hrl1]
  · rintro ⟨l, hl, hbit0, hbit1, hj0, hj1, hrest⟩
    have hne : l ≠ l + 1 := by omega
    refine ⟨l, hl, hbit0, hbit1, Nat.eq_of_testBit_eq fun r ↦ ?_⟩
    rw [testBit_sub_add_two_pow hne hbit0 hbit1 r]
    rcases eq_or_ne r (l + 1) with rfl | hrl1
    · simp [hj1]
    · rcases eq_or_ne r l with rfl | hrl
      · simp [hj0]
      · simp [hrl, hrl1, hrest r hrl hrl1]

/-- Universal channel-reliability partial order $\preceq$ on $\mathrm{Fin}(2^n)$, defined as the
reflexive-transitive closure of bitwise domination `PolarBitDom` and adjacent upward bit-swaps
`PolarLeftSwap`. -/
def PolarChannelLE (n : ℕ) (i j : Fin (2 ^ n)) : Prop :=
  Relation.ReflTransGen (fun a b ↦ PolarBitDom n a b ∨ PolarLeftSwap n a b) i j

/-- Definitional expansion of `InformationTheory.PolarChannelLE`. -/
theorem polarChannelLE_def (n : ℕ) (i j : Fin (2 ^ n)) :
    PolarChannelLE n i j =
      Relation.ReflTransGen (fun a b ↦ PolarBitDom n a b ∨ PolarLeftSwap n a b) i j :=
  (rfl)

/-- Reflexivity of `InformationTheory.PolarChannelLE`. -/
@[refl, simp]
theorem polarChannelLE_refl (n : ℕ) (i : Fin (2 ^ n)) : PolarChannelLE n i i :=
  Relation.ReflTransGen.refl

/-- Transitivity of `InformationTheory.PolarChannelLE`. -/
theorem polarChannelLE_trans {n : ℕ} {i j k : Fin (2 ^ n)}
    (hij : PolarChannelLE n i j) (hjk : PolarChannelLE n j k) : PolarChannelLE n i k :=
  Relation.ReflTransGen.trans hij hjk

/-- Bitwise support domination implies `InformationTheory.PolarChannelLE`. -/
theorem polarChannelLE_of_polarBitDom {n : ℕ} {i j : Fin (2 ^ n)} (h : PolarBitDom n i j) :
    PolarChannelLE n i j :=
  Relation.ReflTransGen.single (Or.inl h)

/-- An adjacent upward bit-swap implies `InformationTheory.PolarChannelLE`. -/
theorem polarChannelLE_of_polarLeftSwap {n : ℕ} {i j : Fin (2 ^ n)} (h : PolarLeftSwap n i j) :
    PolarChannelLE n i j :=
  Relation.ReflTransGen.single (Or.inr h)

/-- `PolarChannelLE` refines the standard numerical order on $\mathrm{Fin}(2^n)$. -/
theorem le_of_polarChannelLE {n : ℕ} {i j : Fin (2 ^ n)} (h : PolarChannelLE n i j) :
    i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with hdom | ⟨l, _, hbit0, _, hc⟩
    · rw [Fin.le_iff_val_le_val]
      exact equivBitIndices_le_of_subset
        (ldiff_eq_zero_iff_equivBitIndices_subset.mp (polarBitDom_iff_ldiff_eq_zero.mp hdom))
    · rw [Fin.le_iff_val_le_val, hc]
      have hle : 2 ^ l ≤ b.val := Nat.ge_two_pow_of_testBit hbit0
      have hpow : 2 ^ l < 2 ^ (l + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self l)
      omega

/-- `PolarChannelLE` is monotone with respect to binary Hamming weight `Nat.popcount`. -/
theorem popcount_le_of_polarChannelLE {n : ℕ} {i j : Fin (2 ^ n)} (h : PolarChannelLE n i j) :
    i.val.popcount ≤ j.val.popcount := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with hdom | ⟨l, _, hbit0, hbit1, hc⟩
    · rw [Nat.popcount_def, Nat.popcount_def]
      exact Finset.card_le_card
        (ldiff_eq_zero_iff_equivBitIndices_subset.mp (polarBitDom_iff_ldiff_eq_zero.mp hdom))
    · rw [Nat.popcount_def, Nat.popcount_def, hc, equivBitIndices_sub_add_two_pow hbit0 hbit1]
      have hl_mem : l ∈ Finset.equivBitIndices b.val := mem_equivBitIndices_iff_testBit.mpr hbit0
      have hl1_not : l + 1 ∉ (Finset.equivBitIndices b.val).erase l := by
        intro hmem
        have hb := mem_equivBitIndices_iff_testBit.mp (Finset.mem_of_mem_erase hmem)
        rw [hbit1] at hb
        exact Bool.false_ne_true hb
      rw [Finset.card_insert_of_notMem hl1_not, Finset.card_erase_of_mem hl_mem]
      have hpos : 1 ≤ (Finset.equivBitIndices b.val).card := Finset.one_le_card.mpr ⟨l, hl_mem⟩
      omega

/-- Antisymmetry of `InformationTheory.PolarChannelLE`. -/
theorem polarChannelLE_antisymm {n : ℕ} {i j : Fin (2 ^ n)}
    (hij : PolarChannelLE n i j) (hji : PolarChannelLE n j i) : i = j :=
  le_antisymm (le_of_polarChannelLE hij) (le_of_polarChannelLE hji)

/-- Index $0$ is the least element of $\mathrm{Fin}(2^n)$ under `PolarChannelLE`. -/
theorem polarChannelLE_zero_left (n : ℕ) (j : Fin (2 ^ n)) : PolarChannelLE n 0 j := by
  refine polarChannelLE_of_polarBitDom fun l _ h0 ↦ ?_
  change (0 : ℕ).testBit l = true at h0
  rw [Nat.zero_testBit] at h0
  exact (Bool.false_ne_true h0).elim

/-- Index $2^n - 1$ is the greatest element of $\mathrm{Fin}(2^n)$ under `PolarChannelLE`. -/
theorem polarChannelLE_last_right (n : ℕ) (i : Fin (2 ^ n)) :
    PolarChannelLE n i ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ := by
  refine polarChannelLE_of_polarBitDom fun l hl _ ↦ ?_
  dsimp only
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hl

/-! ### 3. General bit-swap jumps, suffix-weight majorization, and decidability -/

/-- Binary suffix weight of $i \in \mathrm{Fin}(2^n)$ from bit position $t$ to $n - 1$: the number
of set bits $k \in [t, n)$ in the binary expansion of $i$. -/
def polarSuffixWeight (n : ℕ) (i : Fin (2 ^ n)) (t : ℕ) : ℕ :=
  ((Finset.Ico t n).filter fun k ↦ i.val.testBit k = true).card

/-- Definitional expansion of `InformationTheory.polarSuffixWeight`. -/
theorem polarSuffixWeight_def (n : ℕ) (i : Fin (2 ^ n)) (t : ℕ) :
    polarSuffixWeight n i t = ((Finset.Ico t n).filter fun k ↦ i.val.testBit k = true).card :=
  (rfl)

/-- At $t = 0$, `polarSuffixWeight n i 0` coincides with `i.1.popcount`. -/
@[simp]
theorem polarSuffixWeight_zero_eq_popcount (n : ℕ) (i : Fin (2 ^ n)) :
    polarSuffixWeight n i 0 = i.val.popcount := by
  rw [polarSuffixWeight_def, Nat.popcount_def]
  congr 1
  ext k
  rw [Finset.mem_filter, Nat.Ico_zero_eq_range, Finset.mem_range, mem_equivBitIndices_iff_testBit]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp
    (equivBitIndices_subset_range_of_lt i.isLt (mem_equivBitIndices_iff_testBit.mpr h)), h⟩⟩

private theorem polarSuffixWeight_step {n t : ℕ} (ht : t < n) (i : Fin (2 ^ n)) :
    polarSuffixWeight n i t =
      (if i.val.testBit t = true then 1 else 0) + polarSuffixWeight n i (t + 1) := by
  rw [polarSuffixWeight_def, polarSuffixWeight_def]
  have hIco : Finset.Ico t n = insert t (Finset.Ico (t + 1) n) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : t ∉ (Finset.Ico (t + 1) n).filter fun k ↦ i.val.testBit k = true := by
    simp
  rw [hIco, Finset.filter_insert]
  split_ifs with hbit
  · rw [Finset.card_insert_of_notMem hnot]
    omega
  · omega

/-- Clearing or subtracting $2^k$ and setting a $0$-bit at position $l < n$ keeps an index in
$\mathrm{Fin}(2^n)$ strictly below $2^n$. -/
theorem polarBitSwap_lt_two_pow {n k l : ℕ} {i : Fin (2 ^ n)} (hl : l < n)
    (hl_bit : i.val.testBit l = false) :
    i.val - 2 ^ k + 2 ^ l < 2 ^ n :=
  (Nat.add_le_add_right (Nat.sub_le i.val (2 ^ k)) (2 ^ l)).trans_lt
    (add_two_pow_lt_two_pow i.isLt hl hl_bit)

/-- General upward bit-swap transition: if $k < l < n$, bit $k$ of $i$ is $1$, and bit $l$ of $i$
is $0$, then $i \preceq i - 2^k + 2^l$ in `PolarChannelLE n`. -/
theorem polarChannelLE_swap_jump {n k l : ℕ} {i : Fin (2 ^ n)} (hkl : k < l) (hl : l < n)
    (hk_bit : i.val.testBit k = true) (hl_bit : i.val.testBit l = false) :
    PolarChannelLE n i ⟨i.val - 2 ^ k + 2 ^ l, polarBitSwap_lt_two_pow hl hl_bit⟩ := by
  have haux : ∀ d : ℕ, ∀ {k l : ℕ} {i : Fin (2 ^ n)}, l - k = d →
      (hkl : k < l) → (hl : l < n) →
      (hk_bit : i.val.testBit k = true) → (hl_bit : i.val.testBit l = false) →
      PolarChannelLE n i ⟨i.val - 2 ^ k + 2 ^ l, polarBitSwap_lt_two_pow hl hl_bit⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k l i hd hkl hl hk_bit hl_bit
      by_cases hstep : l = k + 1
      · subst hstep
        exact polarChannelLE_of_polarLeftSwap ⟨k, hl, hk_bit, hl_bit, rfl⟩
      · have hk1l : k + 1 < l := by omega
        have hk1n : k + 1 < n := hk1l.trans hl
        cases hmid : i.val.testBit (k + 1) with
        | false =>
          let i' : Fin (2 ^ n) := ⟨i.val - 2 ^ k + 2 ^ (k + 1), polarBitSwap_lt_two_pow hk1n hmid⟩
          have h1 : PolarChannelLE n i i' :=
            polarChannelLE_of_polarLeftSwap ⟨k, hk1n, hk_bit, hmid, rfl⟩
          have hi'_k1 : i'.val.testBit (k + 1) = true := by
            change (i.val - 2 ^ k + 2 ^ (k + 1)).testBit (k + 1) = true
            rw [testBit_sub_add_two_pow (by omega) hk_bit hmid (k + 1)]
            simp
          have hi'_l : i'.val.testBit l = false := by
            change (i.val - 2 ^ k + 2 ^ (k + 1)).testBit l = false
            rw [testBit_sub_add_two_pow (by omega) hk_bit hmid l]
            have hlk1 : l ≠ k + 1 := by omega
            have hlk : l ≠ k := by omega
            simp [hlk1, hlk, hl_bit]
          have h2 : PolarChannelLE n i'
              ⟨i'.val - 2 ^ (k + 1) + 2 ^ l, polarBitSwap_lt_two_pow hl hi'_l⟩ :=
            ih (l - (k + 1)) (by omega) rfl hk1l hl hi'_k1 hi'_l
          have heq : (⟨i'.val - 2 ^ (k + 1) + 2 ^ l, polarBitSwap_lt_two_pow hl hi'_l⟩ :
              Fin (2 ^ n)) = ⟨i.val - 2 ^ k + 2 ^ l, polarBitSwap_lt_two_pow hl hl_bit⟩ := by
            apply Fin.ext
            apply Finset.equivBitIndices.injective
            dsimp only [i']
            rw [equivBitIndices_sub_add_two_pow hi'_k1 hi'_l,
              equivBitIndices_sub_add_two_pow hk_bit hmid,
              equivBitIndices_sub_add_two_pow hk_bit hl_bit]
            ext r
            simp only [Finset.mem_insert, Finset.mem_erase, mem_equivBitIndices_iff_testBit]
            rcases eq_or_ne r (k + 1) with rfl | hrk1
            · have hk1_ne_l : k + 1 ≠ l := by omega
              simp [hmid, hk1_ne_l]
            · simp [hrk1]
          rw [heq] at h2
          exact polarChannelLE_trans h1 h2
        | true =>
          let i' : Fin (2 ^ n) := ⟨i.val - 2 ^ (k + 1) + 2 ^ l, polarBitSwap_lt_two_pow hl hl_bit⟩
          have h1 : PolarChannelLE n i i' :=
            ih (l - (k + 1)) (by omega) rfl hk1l hl hmid hl_bit
          have hi'_k : i'.val.testBit k = true := by
            change (i.val - 2 ^ (k + 1) + 2 ^ l).testBit k = true
            rw [testBit_sub_add_two_pow (by omega) hmid hl_bit k]
            have hkl' : k ≠ l := by omega
            simp [hkl', hk_bit]
          have hi'_k1 : i'.val.testBit (k + 1) = false := by
            change (i.val - 2 ^ (k + 1) + 2 ^ l).testBit (k + 1) = false
            rw [testBit_sub_add_two_pow (by omega) hmid hl_bit (k + 1)]
            have hk1l' : k + 1 ≠ l := by omega
            simp [hk1l']
          have h2 : PolarChannelLE n i'
              ⟨i'.val - 2 ^ k + 2 ^ (k + 1), polarBitSwap_lt_two_pow hk1n hi'_k1⟩ :=
            polarChannelLE_of_polarLeftSwap ⟨k, hk1n, hi'_k, hi'_k1, rfl⟩
          have heq : (⟨i'.val - 2 ^ k + 2 ^ (k + 1), polarBitSwap_lt_two_pow hk1n hi'_k1⟩ :
              Fin (2 ^ n)) = ⟨i.val - 2 ^ k + 2 ^ l, polarBitSwap_lt_two_pow hl hl_bit⟩ := by
            apply Fin.ext
            apply Finset.equivBitIndices.injective
            dsimp only [i']
            rw [equivBitIndices_sub_add_two_pow hi'_k hi'_k1,
              equivBitIndices_sub_add_two_pow hmid hl_bit,
              equivBitIndices_sub_add_two_pow hk_bit hl_bit]
            ext r
            simp only [Finset.mem_insert, Finset.mem_erase, mem_equivBitIndices_iff_testBit]
            by_cases hrk1 : r = k + 1
            · subst hrk1
              have hk1_ne_l : k + 1 ≠ l := by omega
              simp [hmid, hk1_ne_l]
            · by_cases hrl : r = l
              · subst hrl
                simp [hrk1, ne_of_gt hkl]
              · simp [hrk1, hrl]
          rw [heq] at h2
          exact polarChannelLE_trans h1 h2
  exact haux (l - k) rfl hkl hl hk_bit hl_bit

private theorem polarSuffixWeight_add_two_pow {n l t : ℕ} {i : Fin (2 ^ n)} (hl : l < n)
    (hl_bit : i.val.testBit l = false) :
    polarSuffixWeight n ⟨i.val + 2 ^ l, add_two_pow_lt_two_pow i.isLt hl hl_bit⟩ t =
      polarSuffixWeight n i t + if t ≤ l then 1 else 0 := by
  have hbit : ∀ r, (i.val + 2 ^ l).testBit r = if r = l then true else i.val.testBit r := by
    intro r
    rw [Bool.eq_iff_iff, ← mem_equivBitIndices_iff_testBit,
      equivBitIndices_add_two_pow hl_bit, Finset.mem_insert, mem_equivBitIndices_iff_testBit]
    by_cases hrl : r = l <;> simp [hrl]
  rw [polarSuffixWeight_def, polarSuffixWeight_def]
  dsimp only
  by_cases htl : t ≤ l
  · have hmem : l ∈ Finset.Ico t n := Finset.mem_Ico.mpr ⟨htl, hl⟩
    have hnot : l ∉ (Finset.Ico t n).filter fun k ↦ i.val.testBit k = true := by
      simp [hl_bit]
    have hset : ((Finset.Ico t n).filter fun k ↦ (i.val + 2 ^ l).testBit k = true) =
        insert l ((Finset.Ico t n).filter fun k ↦ i.val.testBit k = true) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert, hbit]
      rcases eq_or_ne r l with rfl | hrl
      · simp [hmem]
      · simp [hrl]
    rw [hset, Finset.card_insert_of_notMem hnot, ite_eq_left htl]
  · rw [ite_eq_right htl, add_zero]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, hbit]
    rcases eq_or_ne r l with rfl | hrl
    · simp [htl]
    · simp [hrl]

private theorem polarSuffixWeight_sub_add_two_pow {n k l t : ℕ} {i : Fin (2 ^ n)}
    (hkl : k < l) (hl : l < n) (hk_bit : i.val.testBit k = true)
    (hl_bit : i.val.testBit l = false) :
    polarSuffixWeight n ⟨i.val - 2 ^ k + 2 ^ l, polarBitSwap_lt_two_pow hl hl_bit⟩ t =
      polarSuffixWeight n i t + if k < t ∧ t ≤ l then 1 else 0 := by
  have hne : k ≠ l := by omega
  have hbit : ∀ r, (i.val - 2 ^ k + 2 ^ l).testBit r =
      if r = l then true else if r = k then false else i.val.testBit r :=
    testBit_sub_add_two_pow hne hk_bit hl_bit
  rw [polarSuffixWeight_def, polarSuffixWeight_def]
  dsimp only
  by_cases htk : t ≤ k
  · rw [ite_eq_right (by omega), add_zero]
    have hk_mem : k ∈ (Finset.Ico t n).filter fun r ↦ i.val.testBit r = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨htk, hkl.trans hl⟩, hk_bit⟩
    have hl_not : l ∉ ((Finset.Ico t n).filter fun r ↦ i.val.testBit r = true).erase k := by
      simp [hl_bit]
    have hset : ((Finset.Ico t n).filter fun r ↦ (i.val - 2 ^ k + 2 ^ l).testBit r = true) =
        insert l (((Finset.Ico t n).filter fun r ↦ i.val.testBit r = true).erase k) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_erase, hbit]
      rcases eq_or_ne r l with rfl | hrl
      · simp [htk.trans hkl.le, hl]
      · rcases eq_or_ne r k with rfl | hrk
        · simp [hne]
        · simp [hrl, hrk]
    rw [hset, Finset.card_insert_of_notMem hl_not, Finset.card_erase_of_mem hk_mem]
    have hpos : 1 ≤ ((Finset.Ico t n).filter fun r ↦ i.val.testBit r = true).card :=
      Finset.one_le_card.mpr ⟨k, hk_mem⟩
    omega
  · by_cases htl : t ≤ l
    · rw [ite_eq_left ⟨by omega, htl⟩]
      have hl_not : l ∉ (Finset.Ico t n).filter fun r ↦ i.val.testBit r = true := by
        simp [hl_bit]
      have hset : ((Finset.Ico t n).filter fun r ↦ (i.val - 2 ^ k + 2 ^ l).testBit r = true) =
          insert l ((Finset.Ico t n).filter fun r ↦ i.val.testBit r = true) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, hbit]
        rcases eq_or_ne r l with rfl | hrl
        · simp [htl, hl]
        · rcases eq_or_ne r k with rfl | hrk
          · simp [hne, htk]
          · simp [hrl, hrk]
      rw [hset, Finset.card_insert_of_notMem hl_not]
    · rw [ite_eq_right (by omega), add_zero]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico, hbit]
      rcases eq_or_ne r l with rfl | hrl
      · simp [htl]
      · rcases eq_or_ne r k with rfl | hrk
        · simp [htk]
        · simp [hrl, hrk]

/-- **Suffix-weight majorization theorem**: `PolarChannelLE n i j` holds if and only if for every
threshold $t < n$, the suffix Hamming weight of $i$ on $[t, n)$ is at most that of $j$. -/
theorem polarChannelLE_iff_polarSuffixWeight_le {n : ℕ} {i j : Fin (2 ^ n)} :
    PolarChannelLE n i j ↔ ∀ t < n, polarSuffixWeight n i t ≤ polarSuffixWeight n j t := by
  constructor
  · intro h
    induction h with
    | refl => exact fun _ _ ↦ le_rfl
    | @tail b c _ hstep ih =>
      intro t ht
      refine (ih t ht).trans ?_
      rcases hstep with hdom | hswap
      · rw [polarSuffixWeight_def, polarSuffixWeight_def]
        refine Finset.card_le_card fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, hdom r (Finset.mem_Ico.mp hr.1).2 hr.2⟩
      · rcases hswap with ⟨l, hl, hbit0, hbit1, hc⟩
        have hceq : c = ⟨b.val - 2 ^ l + 2 ^ (l + 1), polarBitSwap_lt_two_pow hl hbit1⟩ :=
          Fin.ext hc
        rw [hceq, polarSuffixWeight_sub_add_two_pow (Nat.lt_succ_self l) hl hbit0 hbit1]
        omega
  · have haux : ∀ d : ℕ, ∀ {i : Fin (2 ^ n)}, 2 ^ n - i.val = d →
        (∀ t < n, polarSuffixWeight n i t ≤ polarSuffixWeight n j t) →
        PolarChannelLE n i j := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hd hmaj
        by_cases hij : i = j
        · subst hij
          exact polarChannelLE_refl n i
        · let D : Finset ℕ := (Finset.range n).filter fun r ↦ i.val.testBit r ≠ j.val.testBit r
          have hD : D.Nonempty := by
            by_contra hDempty
            rw [Finset.not_nonempty_iff_eq_empty] at hDempty
            apply hij
            apply Fin.ext
            apply Nat.eq_of_testBit_eq
            intro r
            by_cases hr : r < n
            · by_contra hne
              have hmem : r ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hne⟩
              rw [hDempty] at hmem
              exact Finset.notMem_empty r hmem
            · rw [testBit_eq_false_of_lt_two_pow i.isLt (Nat.le_of_not_lt hr),
                testBit_eq_false_of_lt_two_pow j.isLt (Nat.le_of_not_lt hr)]
          let l : ℕ := D.max' hD
          have hlD : l ∈ D := Finset.max'_mem D hD
          have hln : l < n := Finset.mem_range.mp (Finset.mem_filter.mp hlD).1
          have hl_diff : i.val.testBit l ≠ j.val.testBit l := (Finset.mem_filter.mp hlD).2
          have htail_eq : polarSuffixWeight n i (l + 1) = polarSuffixWeight n j (l + 1) := by
            rw [polarSuffixWeight_def, polarSuffixWeight_def]
            congr 1
            ext r
            simp only [Finset.mem_filter, Finset.mem_Ico]
            refine and_congr_right fun hr ↦ ?_
            have hr_notD : r ∉ D := fun hrD ↦
              Nat.not_le_of_lt hr.1 (Finset.le_max' D r hrD)
            have hr_eq : i.val.testBit r = j.val.testBit r := by
              by_contra hne
              exact hr_notD (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr.2, hne⟩)
            rw [hr_eq]
          have hstep_i := polarSuffixWeight_step hln i
          have hstep_j := polarSuffixWeight_step hln j
          have hl_maj := hmaj l hln
          have hi_l : i.val.testBit l = false := by
            cases hi_b : i.val.testBit l <;> cases hj_b : j.val.testBit l
            · rfl
            · rfl
            · rw [hstep_i, hstep_j, hi_b, hj_b, htail_eq] at hl_maj
              simp at hl_maj
            · exact (hl_diff (hi_b.trans hj_b.symm)).elim
          have hj_l : j.val.testBit l = true := by
            cases hj_b : j.val.testBit l
            · exact (hl_diff (hi_l.trans hj_b.symm)).elim
            · rfl
          have hl_strict : polarSuffixWeight n i l < polarSuffixWeight n j l := by
            rw [hstep_i, hstep_j, hi_l, hj_l, htail_eq]
            simp
          let E : Finset ℕ := (Finset.range (l + 1)).filter fun t ↦
            polarSuffixWeight n i t = polarSuffixWeight n j t
          rcases E.eq_empty_or_nonempty with hEempty | hE
          · let i' : Fin (2 ^ n) := ⟨i.val + 2 ^ l, add_two_pow_lt_two_pow i.isLt hln hi_l⟩
            have h1 : PolarChannelLE n i i' := by
              refine polarChannelLE_of_polarBitDom fun r _ hr_bit ↦ ?_
              rw [← mem_equivBitIndices_iff_testBit] at hr_bit ⊢
              change r ∈ Finset.equivBitIndices (i.val + 2 ^ l)
              rw [equivBitIndices_add_two_pow hi_l]
              exact Finset.mem_insert_of_mem hr_bit
            have hmaj' : ∀ t < n, polarSuffixWeight n i' t ≤ polarSuffixWeight n j t := by
              intro t ht
              rw [polarSuffixWeight_add_two_pow hln hi_l]
              by_cases htl : t ≤ l
              · rw [ite_eq_left htl]
                have hne : polarSuffixWeight n i t ≠ polarSuffixWeight n j t := by
                  intro heq
                  have hmem : t ∈ E :=
                    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
                  rw [hEempty] at hmem
                  exact Finset.notMem_empty t hmem
                have hle := hmaj t ht
                omega
              · rw [ite_eq_right htl, add_zero]
                exact hmaj t ht
            have hlt_val : i.val < i'.val := by
              change i.val < i.val + 2 ^ l
              have hpos := Nat.two_pow_pos l
              omega
            have hi'2 := i'.isLt
            have h2 : PolarChannelLE n i' j := ih (2 ^ n - i'.val) (by omega) rfl hmaj'
            exact polarChannelLE_trans h1 h2
          · let k : ℕ := E.max' hE
            have hkE : k ∈ E := Finset.max'_mem E hE
            have hkl_le : k ≤ l := by
              have hkr := Finset.mem_range.mp (Finset.mem_filter.mp hkE).1
              omega
            have hk_eq : polarSuffixWeight n i k = polarSuffixWeight n j k :=
              (Finset.mem_filter.mp hkE).2
            have hkl : k < l := by
              refine lt_of_le_of_ne hkl_le fun hkeq ↦ ?_
              rw [hkeq] at hk_eq
              exact ne_of_lt hl_strict hk_eq
            have hk1_strict : polarSuffixWeight n i (k + 1) < polarSuffixWeight n j (k + 1) := by
              have hk1_notE : k + 1 ∉ E := fun hmem ↦
                Nat.not_le_of_lt (Nat.lt_succ_self k) (Finset.le_max' E (k + 1) hmem)
              have hk1_ne : polarSuffixWeight n i (k + 1) ≠ polarSuffixWeight n j (k + 1) := by
                intro heq
                exact hk1_notE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
              have hk1_le := hmaj (k + 1) (by omega)
              omega
            have hk_bit : i.val.testBit k = true := by
              have hsi := polarSuffixWeight_step (hkl.trans hln) i
              have hsj := polarSuffixWeight_step (hkl.trans hln) j
              cases hb : i.val.testBit k
              · rw [hsi, hsj, hb] at hk_eq
                simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hk_eq
                omega
              · rfl
            let i' : Fin (2 ^ n) := ⟨i.val - 2 ^ k + 2 ^ l, polarBitSwap_lt_two_pow hln hi_l⟩
            have h1 : PolarChannelLE n i i' := polarChannelLE_swap_jump hkl hln hk_bit hi_l
            have hmaj' : ∀ t < n, polarSuffixWeight n i' t ≤ polarSuffixWeight n j t := by
              intro t ht
              rw [polarSuffixWeight_sub_add_two_pow hkl hln hk_bit hi_l]
              by_cases hcond : k < t ∧ t ≤ l
              · rw [ite_eq_left hcond]
                have ht_notE : t ∉ E := fun hmem ↦
                  Nat.not_le_of_lt hcond.1 (Finset.le_max' E t hmem)
                have ht_ne : polarSuffixWeight n i t ≠ polarSuffixWeight n j t := by
                  intro heq
                  exact ht_notE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
                have ht_le := hmaj t ht
                omega
              · rw [ite_eq_right hcond, add_zero]
                exact hmaj t ht
            have hlt_val : i.val < i'.val := by
              change i.val < i.val - 2 ^ k + 2 ^ l
              have hle_k : 2 ^ k ≤ i.val := Nat.ge_two_pow_of_testBit hk_bit
              have hpow : 2 ^ k < 2 ^ l := Nat.pow_lt_pow_right Nat.one_lt_two hkl
              omega
            have hi'2 := i'.isLt
            have h2 : PolarChannelLE n i' j := ih (2 ^ n - i'.val) (by omega) rfl hmaj'
            exact polarChannelLE_trans h1 h2
    exact haux (2 ^ n - i.val) rfl

/-- Computable decidability of `InformationTheory.PolarChannelLE` via binary suffix-weight
majorization. -/
instance instDecidableRelPolarChannelLE (n : ℕ) : DecidableRel (PolarChannelLE n) :=
  fun i j ↦ decidable_of_iff
    (∀ t < n, polarSuffixWeight n i t ≤ polarSuffixWeight n j t)
    polarChannelLE_iff_polarSuffixWeight_le.symm

/-! ### 4. Extreme-weight threshold theorems -/

/-- For $m \le n$, the lowest weight-$m$ index $2^m - 1$ precedes $j$ in `PolarChannelLE n` if and
only if $m \le \mathrm{popcount}(j)$. -/
theorem polarChannelLE_two_pow_sub_one_iff {n m : ℕ} (hm : m ≤ n) (j : Fin (2 ^ n)) :
    PolarChannelLE n
        ⟨2 ^ m - 1,
          (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos).trans_le
            (Nat.pow_le_pow_right Nat.one_lt_two.le hm)⟩ j ↔
      m ≤ j.val.popcount := by
  constructor
  · intro h
    simpa [Nat.popcount_two_pow_sub_one] using popcount_le_of_polarChannelLE h
  · intro hpop
    rw [polarChannelLE_iff_polarSuffixWeight_le]
    intro t ht
    have hlow : polarSuffixWeight n
        ⟨2 ^ m - 1,
          (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos).trans_le
            (Nat.pow_le_pow_right Nat.one_lt_two.le hm)⟩ t = m - t := by
      rw [polarSuffixWeight_def]
      have hset : ((Finset.Ico t n).filter fun k ↦ (2 ^ m - 1).testBit k = true) =
          Finset.Ico t m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ico, Nat.testBit_two_pow_sub_one,
          decide_eq_true_eq]
        omega
      rw [hset, Nat.card_Ico]
    have hsplit : j.val.popcount ≤ t + polarSuffixWeight n j t := by
      rw [← polarSuffixWeight_zero_eq_popcount n j, polarSuffixWeight_def, polarSuffixWeight_def]
      have hunion : Finset.Ico 0 n = Finset.range t ∪ Finset.Ico t n := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]
        omega
      rw [hunion, Finset.filter_union]
      have hcard := Finset.card_union_le
        ((Finset.range t).filter fun k ↦ j.val.testBit k = true)
        ((Finset.Ico t n).filter fun k ↦ j.val.testBit k = true)
      have hpre : ((Finset.range t).filter fun k ↦ j.val.testBit k = true).card ≤ t :=
        (Finset.card_filter_le _ _).trans (by simp)
      omega
    rw [hlow]
    omega

private theorem sum_two_pow_Ico (a m : ℕ) :
    ∑ k ∈ Finset.Ico a (a + m), 2 ^ k = 2 ^ (a + m) - 2 ^ a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIco : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : a + m ∉ Finset.Ico a (a + m) := by simp
    rw [hIco, Finset.sum_insert hnot, ih]
    have hle : 2 ^ a ≤ 2 ^ (a + m) :=
      Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_add_right a m)
    have hpow : 2 ^ (a + (m + 1)) = 2 * 2 ^ (a + m) := by
      rw [← add_assoc, pow_succ']
    omega

private theorem equivBitIndices_two_pow_sub_two_pow {n m : ℕ} (hm : m ≤ n) :
    Finset.equivBitIndices (2 ^ n - 2 ^ (n - m)) = Finset.Ico (n - m) n := by
  apply Finset.equivBitIndices.symm.injective
  rw [Finset.equivBitIndices.symm_apply_apply]
  change 2 ^ n - 2 ^ (n - m) = ∑ k ∈ Finset.Ico (n - m) n, 2 ^ k
  have hn : n - m + m = n := Nat.sub_add_cancel hm
  have hsum := sum_two_pow_Ico (n - m) m
  rw [hn] at hsum
  exact hsum.symm

/-- For $m \le n$, the highest weight-$m$ index $2^n - 2^{n - m}$ has binary Hamming weight
$m$. -/
theorem popcount_two_pow_sub_two_pow {n m : ℕ} (hm : m ≤ n) :
    (2 ^ n - 2 ^ (n - m)).popcount = m := by
  rw [Nat.popcount_def, equivBitIndices_two_pow_sub_two_pow hm, Nat.card_Ico]
  omega

private theorem testBit_two_pow_sub_two_pow {n m : ℕ} (hm : m ≤ n) (k : ℕ) :
    (2 ^ n - 2 ^ (n - m)).testBit k = decide (n - m ≤ k ∧ k < n) := by
  rw [Bool.eq_iff_iff, ← mem_equivBitIndices_iff_testBit,
    equivBitIndices_two_pow_sub_two_pow hm, Finset.mem_Ico, decide_eq_true_eq]

/-- Every index $i \in \mathrm{Fin}(2^n)$ of binary Hamming weight $m \le n$ precedes the highest
weight-$m$ index $2^n - 2^{n - m}$ in `PolarChannelLE n`. -/
theorem polarChannelLE_two_pow_sub_two_pow_of_popcount_eq {n m : ℕ} (hm : m ≤ n)
    {i : Fin (2 ^ n)} (hi : i.val.popcount = m) :
    PolarChannelLE n i
      ⟨2 ^ n - 2 ^ (n - m), Nat.sub_lt (Nat.two_pow_pos n) (Nat.two_pow_pos _)⟩ := by
  rw [polarChannelLE_iff_polarSuffixWeight_le]
  intro t ht
  have hhigh : polarSuffixWeight n
      ⟨2 ^ n - 2 ^ (n - m), Nat.sub_lt (Nat.two_pow_pos n) (Nat.two_pow_pos _)⟩ t =
        n - max t (n - m) := by
    rw [polarSuffixWeight_def]
    have hset : ((Finset.Ico t n).filter fun k ↦ (2 ^ n - 2 ^ (n - m)).testBit k = true) =
        Finset.Ico (max t (n - m)) n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico, testBit_two_pow_sub_two_pow hm,
        decide_eq_true_eq, max_le_iff]
      tauto
    rw [hset, Nat.card_Ico]
  rw [hhigh]
  by_cases htm : t ≤ n - m
  · rw [max_eq_right htm, show n - (n - m) = m by omega, ← hi,
      ← polarSuffixWeight_zero_eq_popcount n i, polarSuffixWeight_def, polarSuffixWeight_def]
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    exact ⟨⟨Nat.zero_le k, hk.1.2⟩, hk.2⟩
  · rw [max_eq_left (Nat.le_of_not_ge htm), polarSuffixWeight_def]
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])

/-- For $m \le n$, the highest weight-$m$ index $2^n - 2^{n - m}$ precedes
$j \in \mathrm{Fin}(2^n)$ in `PolarChannelLE n` if and only if $2^n - 2^{n - m} \le j$. -/
theorem polarChannelLE_of_two_pow_sub_two_pow_iff {n m : ℕ} (hm : m ≤ n) (j : Fin (2 ^ n)) :
    PolarChannelLE n
        ⟨2 ^ n - 2 ^ (n - m), Nat.sub_lt (Nat.two_pow_pos n) (Nat.two_pow_pos _)⟩ j ↔
      2 ^ n - 2 ^ (n - m) ≤ j.val := by
  constructor
  · exact fun h ↦ Fin.le_iff_val_le_val.mp (le_of_polarChannelLE h)
  · intro hge
    refine polarChannelLE_of_polarBitDom fun l hl hbit ↦ ?_
    dsimp only at hbit
    rw [testBit_two_pow_sub_two_pow hm, decide_eq_true_eq] at hbit
    by_contra hj_false
    rw [Bool.not_eq_true] at hj_false
    have hlt := add_two_pow_lt_two_pow j.isLt hl hj_false
    have hpow : 2 ^ (n - m) ≤ 2 ^ l := Nat.pow_le_pow_right Nat.one_lt_two.le hbit.1
    omega

/-! ### 5. Decreasing polar sets, upper closures, and minimal generators -/

/-- An information set $\mathcal{I} \subseteq \mathrm{Fin}(2^n)$ is a *decreasing polar set* if it
is upward-closed with respect to `PolarChannelLE n` (corresponding to a decreasing monomial set in
$\mathbb{F}_2[X_0, \dots, X_{n-1}]$). -/
def IsDecreasingPolarSet (n : ℕ) (I : Finset (Fin (2 ^ n))) : Prop :=
  ∀ ⦃i j : Fin (2 ^ n)⦄, i ∈ I → PolarChannelLE n i j → j ∈ I

/-- Definitional expansion of `InformationTheory.IsDecreasingPolarSet`. -/
theorem isDecreasingPolarSet_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    IsDecreasingPolarSet n I = ∀ ⦃i j : Fin (2 ^ n)⦄, i ∈ I → PolarChannelLE n i j → j ∈ I :=
  (rfl)

/-- The empty information set is a decreasing polar set. -/
@[simp]
theorem isDecreasingPolarSet_empty (n : ℕ) : IsDecreasingPolarSet n ∅ :=
  fun i _ hi ↦ (Finset.notMem_empty i hi).elim

/-- The full ambient index set `Finset.univ` is a decreasing polar set. -/
@[simp]
theorem isDecreasingPolarSet_univ (n : ℕ) : IsDecreasingPolarSet n Finset.univ :=
  fun _ j _ _ ↦ Finset.mem_univ j

/-- Upper closure of a subset $S \subseteq \mathrm{Fin}(2^n)$ with respect to
`PolarChannelLE n`. -/
def polarUpperClosure (n : ℕ) (S : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun j ↦ ∃ i ∈ S, PolarChannelLE n i j

/-- Definitional expansion of `InformationTheory.polarUpperClosure`. -/
theorem polarUpperClosure_def (n : ℕ) (S : Finset (Fin (2 ^ n))) :
    polarUpperClosure n S = Finset.univ.filter fun j ↦ ∃ i ∈ S, PolarChannelLE n i j :=
  (rfl)

/-- Membership in `InformationTheory.polarUpperClosure`. -/
@[simp]
theorem mem_polarUpperClosure {n : ℕ} {S : Finset (Fin (2 ^ n))} {j : Fin (2 ^ n)} :
    j ∈ polarUpperClosure n S ↔ ∃ i ∈ S, PolarChannelLE n i j := by
  simp [polarUpperClosure_def]

/-- Every finite set $S \subseteq \mathrm{Fin}(2^n)$ is contained in its upper closure. -/
theorem subset_polarUpperClosure (n : ℕ) (S : Finset (Fin (2 ^ n))) :
    S ⊆ polarUpperClosure n S :=
  fun i hi ↦ mem_polarUpperClosure.mpr ⟨i, hi, polarChannelLE_refl n i⟩

/-- For any $S \subseteq \mathrm{Fin}(2^n)$, `polarUpperClosure n S` is a decreasing polar set. -/
theorem isDecreasingPolarSet_polarUpperClosure (n : ℕ) (S : Finset (Fin (2 ^ n))) :
    IsDecreasingPolarSet n (polarUpperClosure n S) := by
  intro i j hi hij
  rcases mem_polarUpperClosure.mp hi with ⟨s, hs, hsi⟩
  exact mem_polarUpperClosure.mpr ⟨s, hs, polarChannelLE_trans hsi hij⟩

/-- The upper closure of a decreasing polar set $\mathcal{I}$ equals $\mathcal{I}$ itself. -/
theorem polarUpperClosure_eq_self_of_isDecreasingPolarSet {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (hI : IsDecreasingPolarSet n I) :
    polarUpperClosure n I = I := by
  refine Finset.Subset.antisymm (fun j hj ↦ ?_) (subset_polarUpperClosure n I)
  rcases mem_polarUpperClosure.mp hj with ⟨i, hi, hij⟩
  exact hI hi hij

/-- The antichain of `PolarChannelLE`-minimal elements of an information set
$\mathcal{I} \subseteq \mathrm{Fin}(2^n)$. -/
def polarMinimalGenerators (n : ℕ) (I : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  I.filter fun i ↦ ∀ k ∈ I, PolarChannelLE n k i → k = i

/-- Definitional expansion of `InformationTheory.polarMinimalGenerators`. -/
theorem polarMinimalGenerators_def (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    polarMinimalGenerators n I = I.filter fun i ↦ ∀ k ∈ I, PolarChannelLE n k i → k = i :=
  (rfl)

/-- Membership in `InformationTheory.polarMinimalGenerators`. -/
@[simp]
theorem mem_polarMinimalGenerators {n : ℕ} {I : Finset (Fin (2 ^ n))} {i : Fin (2 ^ n)} :
    i ∈ polarMinimalGenerators n I ↔ i ∈ I ∧ ∀ k ∈ I, PolarChannelLE n k i → k = i :=
  Finset.mem_filter

/-- The minimal generators of $\mathcal{I}$ form a subset of $\mathcal{I}$. -/
theorem polarMinimalGenerators_subset (n : ℕ) (I : Finset (Fin (2 ^ n))) :
    polarMinimalGenerators n I ⊆ I :=
  Finset.filter_subset _ I

/-- Every decreasing polar set $\mathcal{I}$ is uniquely recovered as the upper closure of its
minimal generator antichain `polarMinimalGenerators n I`. -/
theorem polarUpperClosure_polarMinimalGenerators {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (hI : IsDecreasingPolarSet n I) :
    polarUpperClosure n (polarMinimalGenerators n I) = I := by
  apply Finset.Subset.antisymm
  · intro j hj
    rcases mem_polarUpperClosure.mp hj with ⟨i, hi, hij⟩
    exact hI (polarMinimalGenerators_subset n I hi) hij
  · intro j hj
    let A : Finset (Fin (2 ^ n)) := I.filter fun k ↦ PolarChannelLE n k j
    have hA : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, polarChannelLE_refl n j⟩⟩
    let m : Fin (2 ^ n) := A.min' hA
    have hmA : m ∈ A := Finset.min'_mem A hA
    rcases Finset.mem_filter.mp hmA with ⟨hmI, hmj⟩
    refine mem_polarUpperClosure.mpr ⟨m, mem_polarMinimalGenerators.mpr ⟨hmI, ?_⟩, hmj⟩
    intro k hkI hkm
    have hkA : k ∈ A := Finset.mem_filter.mpr ⟨hkI, polarChannelLE_trans hkm hmj⟩
    exact le_antisymm (le_of_polarChannelLE hkm) (Finset.min'_le A k hkA)

/-! ### 6. Polar Reed–Muller codes and permutation equivalence with `TauCeti.reedMullerCode` -/

/-- The polar Reed–Muller information set of order $r$ in depth $n$, consisting of all indices
$j \in \mathrm{Fin}(2^n)$ of binary Hamming weight at least $n - r$. -/
def polarReedMullerSet (r n : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun j ↦ n - r ≤ j.val.popcount

/-- Definitional expansion of `InformationTheory.polarReedMullerSet`. -/
theorem polarReedMullerSet_def (r n : ℕ) :
    polarReedMullerSet r n = Finset.univ.filter fun j ↦ n - r ≤ j.val.popcount :=
  (rfl)

/-- Membership in `InformationTheory.polarReedMullerSet`. -/
@[simp]
theorem mem_polarReedMullerSet {r n : ℕ} {j : Fin (2 ^ n)} :
    j ∈ polarReedMullerSet r n ↔ n - r ≤ j.val.popcount := by
  simp [polarReedMullerSet_def]

/-- For every $r, n \in \mathbb{N}$, `polarReedMullerSet r n` is nonempty (it always contains
$2^n - 1$). -/
theorem polarReedMullerSet_nonempty (r n : ℕ) : (polarReedMullerSet r n).Nonempty := by
  refine ⟨⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩, ?_⟩
  rw [mem_polarReedMullerSet]
  dsimp only
  rw [Nat.popcount_two_pow_sub_one]
  exact Nat.sub_le n r

/-- Every polar Reed–Muller set `polarReedMullerSet r n` is a decreasing polar set. -/
theorem isDecreasingPolarSet_polarReedMullerSet (r n : ℕ) :
    IsDecreasingPolarSet n (polarReedMullerSet r n) := by
  intro i j hi hij
  rw [mem_polarReedMullerSet] at hi ⊢
  exact hi.trans (popcount_le_of_polarChannelLE hij)

/-- `polarReedMullerSet r n` is the principal upper closure generated by the single index
$2^{n - r} - 1$. -/
theorem polarReedMullerSet_eq_polarUpperClosure (r n : ℕ) :
    polarReedMullerSet r n =
      polarUpperClosure n
        {⟨2 ^ (n - r) - 1,
          (Nat.sub_lt (Nat.two_pow_pos (n - r)) Nat.one_pos).trans_le
            (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le n r))⟩} := by
  ext j
  rw [mem_polarReedMullerSet, mem_polarUpperClosure]
  simp [polarChannelLE_two_pow_sub_one_iff (Nat.sub_le n r) j]

/-- The unique `PolarChannelLE`-minimal generator of `polarReedMullerSet r n` is
$2^{n - r} - 1$. -/
theorem polarMinimalGenerators_polarReedMullerSet (r n : ℕ) :
    polarMinimalGenerators n (polarReedMullerSet r n) =
      {⟨2 ^ (n - r) - 1,
        (Nat.sub_lt (Nat.two_pow_pos (n - r)) Nat.one_pos).trans_le
          (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le n r))⟩} := by
  set g : Fin (2 ^ n) :=
    ⟨2 ^ (n - r) - 1,
      (Nat.sub_lt (Nat.two_pow_pos (n - r)) Nat.one_pos).trans_le
        (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le n r))⟩
  have hg_mem : g ∈ polarReedMullerSet r n := by
    rw [mem_polarReedMullerSet]
    dsimp only [g]
    rw [Nat.popcount_two_pow_sub_one]
  ext i
  rw [mem_polarMinimalGenerators, Finset.mem_singleton]
  constructor
  · rintro ⟨hi_mem, hmin⟩
    have hgi : PolarChannelLE n g i :=
      (polarChannelLE_two_pow_sub_one_iff (Nat.sub_le n r) i).mpr
        (mem_polarReedMullerSet.mp hi_mem)
    exact (hmin g hg_mem hgi).symm
  · rintro rfl
    refine ⟨hg_mem, fun k hk hkg ↦ ?_⟩
    have hgk : PolarChannelLE n g k :=
      (polarChannelLE_two_pow_sub_one_iff (Nat.sub_le n r) k).mpr
        (mem_polarReedMullerSet.mp hk)
    exact polarChannelLE_antisymm hkg hgk

private theorem popcount_le_of_lt_two_pow {x n : ℕ} (hx : x < 2 ^ n) : x.popcount ≤ n := by
  rw [Nat.popcount_def]
  exact (Finset.card_le_card (equivBitIndices_subset_range_of_lt hx)).trans (by simp)

/-- The dimension of the polar Reed–Muller code `polarCode n (polarReedMullerSet r n)` over
$\mathbb{F}_2$ equals $\sum_{s = 0}^{\min(r, n)} \binom{n}{s}$. -/
theorem finrank_polarCode_polarReedMullerSet (r n : ℕ) :
    Module.finrank (ZMod 2) (polarCode n (polarReedMullerSet r n)) =
      ∑ s ∈ Finset.range (min r n + 1), n.choose s := by
  rw [finrank_polarCode]
  let T : Finset (Finset ℕ) :=
    (Finset.range (min r n + 1)).biUnion fun s ↦ (Finset.range n).powersetCard s
  have hT_card : T.card = ∑ s ∈ Finset.range (min r n + 1), n.choose s := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_range]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      exact hne ((Finset.mem_powersetCard.mp hB₁).2.symm.trans (Finset.mem_powersetCard.mp hB₂).2)
  rw [← hT_card]
  refine Finset.card_bij (fun (j : Fin (2 ^ n)) _ ↦ Finset.range n \ Finset.equivBitIndices j.val)
    ?_ ?_ ?_
  · intro j hj
    rw [mem_polarReedMullerSet] at hj
    have hsub := equivBitIndices_subset_range_of_lt j.isLt
    have hpop := popcount_le_of_lt_two_pow j.isLt
    have hcard : (Finset.range n \ Finset.equivBitIndices j.val).card = n - j.val.popcount := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Nat.popcount_def]
    rw [Finset.mem_biUnion]
    refine ⟨n - j.val.popcount, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hcard⟩
  · intro j₁ _ j₂ _ heq
    have hsub₁ := equivBitIndices_subset_range_of_lt j₁.isLt
    have hsub₂ := equivBitIndices_subset_range_of_lt j₂.isLt
    have hbit : Finset.equivBitIndices j₁.val = Finset.equivBitIndices j₂.val := by
      rw [← Finset.sdiff_sdiff_eq_self hsub₁, heq, Finset.sdiff_sdiff_eq_self hsub₂]
    exact Fin.ext (Finset.equivBitIndices.injective hbit)
  · intro B hB
    rw [Finset.mem_biUnion] at hB
    rcases hB with ⟨s, hs_range, hB_pow⟩
    rcases Finset.mem_powersetCard.mp hB_pow with ⟨hB_sub, hB_card⟩
    let A : Finset ℕ := Finset.range n \ B
    have hA_sub : A ⊆ Finset.range n := Finset.sdiff_subset
    have hA_lt : Finset.equivBitIndices.symm A < 2 ^ n := by
      have hle : Finset.equivBitIndices.symm A ≤ 2 ^ n - 1 := by
        have hsub' : Finset.equivBitIndices (Finset.equivBitIndices.symm A) ⊆
            Finset.equivBitIndices (2 ^ n - 1) := by
          rw [Finset.equivBitIndices.apply_symm_apply, Finset.equivBitIndices_two_pow_sub_one]
          exact hA_sub
        exact equivBitIndices_le_of_subset hsub'
      exact hle.trans_lt (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    refine ⟨⟨Finset.equivBitIndices.symm A, hA_lt⟩, ?_, ?_⟩
    · rw [mem_polarReedMullerSet]
      dsimp only
      rw [Nat.popcount_def, Finset.equivBitIndices.apply_symm_apply]
      have hA_card : A.card = n - s := by
        rw [Finset.card_sdiff_of_subset hB_sub, Finset.card_range, hB_card]
      have hs_lt := Finset.mem_range.mp hs_range
      omega
    · dsimp only
      rw [Finset.equivBitIndices.apply_symm_apply]
      exact Finset.sdiff_sdiff_eq_self hB_sub

/-- The minimum Hamming distance of `polarCode n (polarReedMullerSet r n)` is $2^{n - r}$. -/
theorem hammingMinDist_polarCode_polarReedMullerSet (r n : ℕ) :
    Set.hammingMinDist (polarCode n (polarReedMullerSet r n) : Set (Fin (2 ^ n) → ZMod 2)) =
      2 ^ (n - r) := by
  rw [hammingMinDist_polarCode_eq_inf' (polarReedMullerSet_nonempty r n)]
  apply le_antisymm
  · let g : Fin (2 ^ n) :=
      ⟨2 ^ (n - r) - 1,
        (Nat.sub_lt (Nat.two_pow_pos (n - r)) Nat.one_pos).trans_le
          (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le n r))⟩
    have hg : g ∈ polarReedMullerSet r n := by
      rw [mem_polarReedMullerSet]
      dsimp only [g]
      rw [Nat.popcount_two_pow_sub_one]
    have hle := Finset.inf'_le (fun i : Fin (2 ^ n) ↦ 2 ^ i.val.popcount) hg
    have hg_pop : g.val.popcount = n - r := Nat.popcount_two_pow_sub_one (n - r)
    rw [hg_pop] at hle
    exact hle
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    exact Nat.pow_le_pow_right Nat.one_lt_two.le (mem_polarReedMullerSet.mp hi)

private def zeroCoordBitSet {n : ℕ} (x : Fin n → ZMod 2) : Finset ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ x k = 0).map ⟨Fin.val, Fin.val_injective⟩

private theorem zeroCoordBitSet_subset_range {n : ℕ} (x : Fin n → ZMod 2) :
    zeroCoordBitSet x ⊆ Finset.range n := by
  intro m hm
  rcases Finset.mem_map.mp hm with ⟨k, _, rfl⟩
  exact Finset.mem_range.mpr k.isLt

private theorem symm_zeroCoordBitSet_lt {n : ℕ} (x : Fin n → ZMod 2) :
    Finset.equivBitIndices.symm (zeroCoordBitSet x) < 2 ^ n := by
  have hle : Finset.equivBitIndices.symm (zeroCoordBitSet x) ≤ 2 ^ n - 1 := by
    have hsub : Finset.equivBitIndices (Finset.equivBitIndices.symm (zeroCoordBitSet x)) ⊆
        Finset.equivBitIndices (2 ^ n - 1) := by
      rw [Finset.equivBitIndices.apply_symm_apply, Finset.equivBitIndices_two_pow_sub_one]
      exact zeroCoordBitSet_subset_range x
    exact equivBitIndices_le_of_subset hsub
  exact hle.trans_lt (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)

private def polarPointEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) where
  toFun j k := if j.val.testBit k.val then 0 else 1
  invFun x := ⟨Finset.equivBitIndices.symm (zeroCoordBitSet x), symm_zeroCoordBitSet_lt x⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    have hset : zeroCoordBitSet (fun k : Fin n ↦ if j.val.testBit k.val then (0 : ZMod 2) else 1) =
        Finset.equivBitIndices j.val := by
      ext m
      rw [zeroCoordBitSet, Finset.mem_map, mem_equivBitIndices_iff_testBit]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rw [Finset.mem_filter] at hk
        by_cases hb : j.val.testBit k.val
        · exact hb
        · rw [ite_eq_right hb] at hk
          exact (one_ne_zero hk.2).elim
      · intro hbit
        have hmn : m < n := Finset.mem_range.mp
          (equivBitIndices_subset_range_of_lt j.isLt (mem_equivBitIndices_iff_testBit.mpr hbit))
        exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hbit]⟩, rfl⟩
    rw [hset, Finset.equivBitIndices.symm_apply_apply]
  right_inv x := by
    ext k
    dsimp only
    have hbit : (Finset.equivBitIndices.symm (zeroCoordBitSet x)).testBit k.val = true ↔
        x k = 0 := by
      rw [← mem_equivBitIndices_iff_testBit, Finset.equivBitIndices.apply_symm_apply,
        zeroCoordBitSet, Finset.mem_map]
      constructor
      · rintro ⟨k', hk', heq⟩
        have hkk' : k' = k := Fin.ext heq
        subst hkk'
        exact (Finset.mem_filter.mp hk').2
      · intro hxk
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩, rfl⟩
    by_cases hxk : x k = 0
    · rw [ite_eq_left (hbit.mpr hxk), hxk]
    · have hfalse : (Finset.equivBitIndices.symm (zeroCoordBitSet x)).testBit k.val = false := by
        rw [Bool.eq_false_iff]
        exact fun ht ↦ hxk (hbit.mp ht)
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize x k = z at hxk
      fin_cases z
      · exact (hxk rfl).elim
      · rfl

private theorem polarPointEquiv_apply (n : ℕ) (j : Fin (2 ^ n)) (k : Fin n) :
    polarPointEquiv n j k = if j.val.testBit k.val then 0 else 1 :=
  (rfl)

private def polarExponent (n : ℕ) (i : Fin (2 ^ n)) : Fin n → ℕ :=
  fun k ↦ if i.val.testBit k.val then 0 else 1

private theorem sum_polarExponent (n : ℕ) (i : Fin (2 ^ n)) :
    ∑ k : Fin n, polarExponent n i k = n - i.val.popcount := by
  have h1 : (∑ k : Fin n, if i.val.testBit k.val then 1 else 0) = i.val.popcount := by
    rw [← polarSuffixWeight_zero_eq_popcount n i, polarSuffixWeight_def, Nat.Ico_zero_eq_range,
      Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun m ↦ if i.val.testBit m then 1 else 0) n]
  have hadd : (∑ k : Fin n, polarExponent n i k) +
      (∑ k : Fin n, if i.val.testBit k.val then 1 else 0) = n := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        polarExponent n i k + (if i.val.testBit k.val then 1 else 0) = 1 := by
      intro k _
      simp only [polarExponent]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  omega

private theorem funCongrLeft_polarTransformRow (n : ℕ) (i : Fin (2 ^ n)) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (polarPointEquiv n).symm (polarTransformRow n i) =
      TauCeti.monomialFun (ZMod 2) (polarExponent n i) := by
  ext x
  change polarTransformRow n i ((polarPointEquiv n).symm x) =
    TauCeti.monomialFun (ZMod 2) (polarExponent n i) x
  set j := (polarPointEquiv n).symm x
  have hx : polarPointEquiv n j = x := (polarPointEquiv n).apply_symm_apply x
  rw [polarTransformRow_apply, TauCeti.monomialFun_apply]
  by_cases hall : ∀ k : Fin n, j.val.testBit k.val = true → i.val.testBit k.val = true
  · have hrow : polarTransformMatrix n i j = 1 := by
      rw [polarTransformMatrix_eq_one_iff_testBit]
      intro m hm
      have hmn : m < n := Finset.mem_range.mp
        (equivBitIndices_subset_range_of_lt j.isLt (mem_equivBitIndices_iff_testBit.mpr hm))
      exact hall ⟨m, hmn⟩ hm
    rw [hrow]
    symm
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simp only [polarExponent]
    by_cases hik : i.val.testBit k.val = true
    · rw [ite_eq_left hik, pow_zero]
    · rw [ite_eq_right hik, pow_one, ← hx, polarPointEquiv_apply]
      have hjk : j.val.testBit k.val = false := by
        rw [Bool.eq_false_iff]
        exact fun hjt ↦ hik (hall k hjt)
      simp [hjk]
  · push Not at hall
    rcases hall with ⟨k₀, hjk₀, hik₀⟩
    have hrow : polarTransformMatrix n i j = 0 := by
      rw [polarTransformMatrix_eq_zero_iff]
      intro hsub
      have hm := mem_equivBitIndices_iff_testBit.mp
        (hsub (mem_equivBitIndices_iff_testBit.mpr hjk₀))
      exact hik₀ hm
    rw [hrow]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp only [polarExponent, ite_eq_right hik₀, pow_one, ← hx, polarPointEquiv_apply,
      ite_eq_left hjk₀]

/-- **Polar Reed–Muller permutation equivalence**: for every order $r \in \mathbb{N}$ and depth
$n \in \mathbb{N}$, the polar Reed–Muller code `polarCode n (polarReedMullerSet r n)` is
coordinate-permutation equivalent to the binary Reed–Muller code
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n`. -/
theorem isPermutationEquivalent_polarReedMuller_reedMullerCode (r n : ℕ) :
    TauCeti.IsPermutationEquivalent
      (polarCode n (polarReedMullerSet r n))
      (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n) := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨polarPointEquiv n, ?_⟩
  let φ : (Fin (2 ^ n) → ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (polarPointEquiv n).symm :
      (Fin (2 ^ n) → ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2))
  have hspan_polar : polarCode n (polarReedMullerSet r n) =
      Submodule.span (ZMod 2)
        ((polarTransformRow n) '' (polarReedMullerSet r n : Set (Fin (2 ^ n)))) := by
    rw [polarCode_def, Matrix.generatedBy_eq_span_rows]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (polarGeneratorMatrix_row (polarReedMullerSet r n) ⟨i, hi⟩).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, polarGeneratorMatrix_row (polarReedMullerSet r n) ⟨i, hi⟩⟩
  rw [hspan_polar, Submodule.map_span, TauCeti.reedMullerCode_def, ZMod.card, ← Set.image_comp]
  congr 1
  ext g
  simp only [Set.mem_image, Finset.mem_coe, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hmem_rm := mem_polarReedMullerSet.mp hi
    have hpop := popcount_le_of_lt_two_pow i.isLt
    refine ⟨polarExponent n i, ?_, (funCongrLeft_polarTransformRow n i).symm⟩
    rw [TauCeti.mem_reducedExponentsLE_iff]
    refine ⟨fun k ↦ by simp only [polarExponent]; split_ifs <;> omega, ?_⟩
    rw [← Nat.cast_sum, sum_polarExponent]
    omega
  · rintro ⟨d, hd, rfl⟩
    rcases TauCeti.mem_reducedExponentsLE_iff.mp hd with ⟨hd_lt, hd_sum⟩
    let x : Fin n → ZMod 2 := fun k ↦ if d k = 0 then 0 else 1
    let i : Fin (2 ^ n) := (polarPointEquiv n).symm x
    have hpx : polarPointEquiv n i = x := (polarPointEquiv n).apply_symm_apply x
    have hexp : polarExponent n i = d := by
      ext k
      have hk := hd_lt k
      have hxk := congrFun hpx k
      rw [polarPointEquiv_apply] at hxk
      dsimp only [x] at hxk
      simp only [polarExponent]
      by_cases hdk : d k = 0
      · rw [ite_eq_left hdk] at hxk
        by_cases hb : i.val.testBit k.val = true
        · rw [ite_eq_left hb, hdk]
        · rw [ite_eq_right hb] at hxk
          exact (one_ne_zero hxk).elim
      · rw [ite_eq_right hdk] at hxk
        by_cases hb : i.val.testBit k.val = true
        · rw [ite_eq_left hb] at hxk
          exact (zero_ne_one hxk).elim
        · rw [ite_eq_right hb]
          omega
    refine ⟨i, ?_, ?_⟩
    · rw [mem_polarReedMullerSet]
      have hsum := sum_polarExponent n i
      rw [hexp] at hsum
      have hpop := popcount_le_of_lt_two_pow i.isLt
      rw [← Nat.cast_sum, hsum] at hd_sum
      omega
    · change φ (polarTransformRow n i) = TauCeti.monomialFun (ZMod 2) d
      rw [← hexp]
      exact funCongrLeft_polarTransformRow n i

/-! ### 7. Concrete $N = 8$ antichain and sharpness witnesses -/

/-- At depth $n = 3$ ($N = 8$), indices $3 = (011)_2$ and $4 = (100)_2$ satisfy
$\neg(3 \preceq 4)$ because $\mathrm{popcount}(3) = 2 > 1 = \mathrm{popcount}(4)$. -/
theorem not_polarChannelLE_three_three_four :
    ¬ PolarChannelLE 3 (3 : Fin (2 ^ 3)) (4 : Fin (2 ^ 3)) := by
  decide

/-- At depth $n = 3$ ($N = 8$), indices $4 = (100)_2$ and $3 = (011)_2$ satisfy
$\neg(4 \preceq 3)$, witnessing that $\{3, 4\}$ is a two-element antichain in
`PolarChannelLE 3`. -/
theorem not_polarChannelLE_three_four_three :
    ¬ PolarChannelLE 3 (4 : Fin (2 ^ 3)) (3 : Fin (2 ^ 3)) := by
  decide

/-- At depth $n = 3$ ($N = 8$), the upper closure of the antichain $\{3, 4\}$ equals
$\{3, 4, 5, 6, 7\}$. -/
theorem polarUpperClosure_three_three_four :
    polarUpperClosure 3 ({3, 4} : Finset (Fin (2 ^ 3))) = {3, 4, 5, 6, 7} := by
  decide

/-- At depth $n = 3$ ($N = 8$), the minimal generator set of the decreasing polar set
$\{3, 4, 5, 6, 7\}$ is the two-element antichain $\{3, 4\}$. -/
theorem polarMinimalGenerators_three_example :
    polarMinimalGenerators 3 ({3, 4, 5, 6, 7} : Finset (Fin (2 ^ 3))) = {3, 4} := by
  decide

end InformationTheory
