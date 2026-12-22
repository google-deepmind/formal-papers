module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Finite Row Pyramids and Interval Partitions

This module develops the combinatorial theory of finite two-layer **row pyramids** `R_k` (`k` top
white stones and `k - 1` bottom black stones), including downward stability, altered and simple
partitions, interval removals, sharp stone-difference and remaining-stone inequalities, unique
interval decomposition, exact enumeration, and irredundancy witnesses for the simplicity axioms.

## Main declarations

* `Combinatorics.RowPyramidPartition`: downward-stable stone removals from the two-layer row
  pyramid `R_k`, with `Combinatorics.RowPyramidPartition.empty`,
  `Combinatorics.RowPyramidPartition.IsAltered`,
  `Combinatorics.RowPyramidPartition.HasNoExposedBlack`,
  `Combinatorics.RowPyramidPartition.IsConsecutiveWhite`,
  `Combinatorics.RowPyramidPartition.IsSimple`,
  `Combinatorics.RowPyramidPartition.remainingWhite`,
  `Combinatorics.RowPyramidPartition.remainingBlack`, and explicit interval constructor
  `Combinatorics.RowPyramidPartition.ofInterval`.
* `Combinatorics.RowPyramidPartition.blackRemoved_card_lt_of_isAltered`,
  `Combinatorics.RowPyramidPartition.eq_empty_or_blackRemoved_card_lt`,
  `Combinatorics.RowPyramidPartition.whiteRemoved_card_eq_succ_iff`,
  `Combinatorics.RowPyramidPartition.remainingWhite_le_remainingBlack_of_isAltered`,
  `Combinatorics.RowPyramidPartition.remainingWhite_eq_remainingBlack_iff_of_isAltered`,
  `Combinatorics.RowPyramidPartition.existsUnique_ofInterval_of_isSimple_of_isAltered`, and
  `Combinatorics.RowPyramidPartition.card_filter_whiteRemoved_blackRemoved`: sharp stone-difference
  and remaining-stone inequalities, simplicity characterizations, unique interval decomposition,
  and exact enumeration.
* `Combinatorics.RowPyramidPartition.nonSimpleDisconnected3` and
  `Combinatorics.RowPyramidPartition.nonSimpleExposed2`: explicit partitions witnessing the
  independence of consecutive white removals and absence of exposed black stones.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

/-- A stable pyramid partition of the two-layer row pyramid `R_k` with `k` white stones on the top
layer and `k - 1` black stones on the bottom layer: removing black stone `i` requires both
supporting white stones `i` and `i + 1` to be removed. -/
@[ext]
structure RowPyramidPartition (k : ℕ) where
  /-- Indices of removed white stones on the top layer `{0, ..., k - 1}`. -/
  whiteRemoved : Finset (Fin k)
  /-- Indices of removed black stones on the bottom layer `{0, ..., k - 2}`. -/
  blackRemoved : Finset (Fin (k - 1))
  /-- Downward stability: every removed black stone has both supporting white stones removed. -/
  is_stable : ∀ i ∈ blackRemoved,
    (⟨i.val, by omega⟩ : Fin k) ∈ whiteRemoved ∧ (⟨i.val + 1, by omega⟩ : Fin k) ∈ whiteRemoved
  deriving DecidableEq

namespace RowPyramidPartition

/-- Equivalence between `RowPyramidPartition k` and the subtype of stable `(white, black)` stone
pairs, equipping `RowPyramidPartition k` with a computable `Fintype` instance. -/
def subtypeEquiv (k : ℕ) :
    RowPyramidPartition k ≃
      { p : Finset (Fin k) × Finset (Fin (k - 1)) //
        ∀ i ∈ p.2, (⟨i.val, by omega⟩ : Fin k) ∈ p.1 ∧ (⟨i.val + 1, by omega⟩ : Fin k) ∈ p.1 } where
  toFun P := ⟨(P.whiteRemoved, P.blackRemoved), P.is_stable⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem subtypeEquiv_apply_fst (k : ℕ) (P : RowPyramidPartition k) :
    (subtypeEquiv k P).val.1 = P.whiteRemoved := by rfl

@[simp, grind =]
theorem subtypeEquiv_apply_snd (k : ℕ) (P : RowPyramidPartition k) :
    (subtypeEquiv k P).val.2 = P.blackRemoved := by rfl

/-- Finite enumeration of stable partitions of the row pyramid `R_k`. -/
instance instFintype (k : ℕ) : Fintype (RowPyramidPartition k) :=
  Fintype.ofEquiv _ (subtypeEquiv k).symm

/-- The trivial (unaltered) partition of `R_k` with no stones removed. -/
def empty (k : ℕ) : RowPyramidPartition k where
  whiteRemoved := ∅
  blackRemoved := ∅
  is_stable := by simp

theorem empty_def (k : ℕ) : empty k = ⟨∅, ∅, by simp⟩ := by rfl

@[simp, grind =]
theorem empty_whiteRemoved (k : ℕ) : (empty k).whiteRemoved = ∅ := by rfl

@[simp, grind =]
theorem empty_blackRemoved (k : ℕ) : (empty k).blackRemoved = ∅ := by rfl

/-- Default inhabitant of `RowPyramidPartition k` given by `empty k`. -/
instance instInhabited (k : ℕ) : Inhabited (RowPyramidPartition k) := ⟨empty k⟩

@[simp]
theorem default_eq_empty (k : ℕ) : (default : RowPyramidPartition k) = empty k := by rfl

/-- The row pyramid `R_0` has a unique partition (`empty 0`). -/
instance instUniqueZero : Unique (RowPyramidPartition 0) where
  default := empty 0
  uniq P := by ext x <;> exact Fin.elim0 x

/-- If no white stones are removed, stability forces no black stones to be removed. -/
theorem blackRemoved_eq_empty_of_whiteRemoved_eq_empty {k : ℕ} {P : RowPyramidPartition k}
    (hW : P.whiteRemoved = ∅) : P.blackRemoved = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  exact Finset.notMem_empty _ (hW ▸ (P.is_stable i hi).1)

@[simp]
theorem eq_empty_iff_whiteRemoved_eq_empty {k : ℕ} (P : RowPyramidPartition k) :
    P = empty k ↔ P.whiteRemoved = ∅ := by
  refine ⟨fun h ↦ h ▸ rfl, fun hW ↦ ?_⟩
  ext <;> simp only [hW, blackRemoved_eq_empty_of_whiteRemoved_eq_empty hW,
    empty_whiteRemoved, empty_blackRemoved]

/-- A partition of `R_k` is **altered** if at least one white stone is removed. -/
def IsAltered {k : ℕ} (P : RowPyramidPartition k) : Prop :=
  P.whiteRemoved.Nonempty

theorem isAltered_def {k : ℕ} (P : RowPyramidPartition k) :
    P.IsAltered = P.whiteRemoved.Nonempty := by rfl

@[simp, grind =]
theorem isAltered_iff {k : ℕ} (P : RowPyramidPartition k) :
    P.IsAltered ↔ P.whiteRemoved.Nonempty := by rfl

/-- Decidability of `RowPyramidPartition.IsAltered`. -/
instance instDecidablePredIsAltered (k : ℕ) : DecidablePred (@IsAltered k) :=
  fun P ↦ decidable_of_iff _ (isAltered_iff P).symm

/-- A partition of `R_k` is altered if and only if it is distinct from `empty k`. -/
theorem isAltered_iff_ne_empty {k : ℕ} (P : RowPyramidPartition k) :
    P.IsAltered ↔ P ≠ empty k := by
  rw [isAltered_iff, ← Finset.ne_empty_iff_nonempty, ne_eq, ne_eq,
    eq_empty_iff_whiteRemoved_eq_empty]

/-- A partition of `R_k` has **no exposed black stones** if every black stone whose two supporting
white stones are both removed is itself removed. -/
def HasNoExposedBlack {k : ℕ} (P : RowPyramidPartition k) : Prop :=
  ∀ i : Fin (k - 1),
    (⟨i.val, by omega⟩ : Fin k) ∈ P.whiteRemoved →
    (⟨i.val + 1, by omega⟩ : Fin k) ∈ P.whiteRemoved → i ∈ P.blackRemoved

theorem hasNoExposedBlack_def {k : ℕ} (P : RowPyramidPartition k) :
    P.HasNoExposedBlack = ∀ i : Fin (k - 1),
      (⟨i.val, by omega⟩ : Fin k) ∈ P.whiteRemoved →
      (⟨i.val + 1, by omega⟩ : Fin k) ∈ P.whiteRemoved → i ∈ P.blackRemoved := by rfl

@[simp, grind =]
theorem hasNoExposedBlack_iff {k : ℕ} (P : RowPyramidPartition k) :
    P.HasNoExposedBlack ↔ ∀ i : Fin (k - 1),
      (⟨i.val, by omega⟩ : Fin k) ∈ P.whiteRemoved →
      (⟨i.val + 1, by omega⟩ : Fin k) ∈ P.whiteRemoved → i ∈ P.blackRemoved := by rfl

/-- Decidability of `RowPyramidPartition.HasNoExposedBlack`. -/
instance instDecidablePredHasNoExposedBlack (k : ℕ) : DecidablePred (@HasNoExposedBlack k) :=
  fun P ↦ decidable_of_iff _ (hasNoExposedBlack_iff P).symm

/-- A partition of `R_k` has **consecutive removed white stones** if `whiteRemoved` is a single
contiguous interval `[l, r)` in `{0, ..., k - 1}` (possibly empty when `l = r`). -/
def IsConsecutiveWhite {k : ℕ} (P : RowPyramidPartition k) : Prop :=
  ∃ l r : ℕ, l ≤ r ∧ r ≤ k ∧ ∀ x : Fin k, x ∈ P.whiteRemoved ↔ l ≤ x.val ∧ x.val < r

theorem isConsecutiveWhite_def {k : ℕ} (P : RowPyramidPartition k) :
    P.IsConsecutiveWhite =
      ∃ l r : ℕ, l ≤ r ∧ r ≤ k ∧ ∀ x : Fin k, x ∈ P.whiteRemoved ↔ l ≤ x.val ∧ x.val < r := by rfl

@[simp, grind =]
theorem isConsecutiveWhite_iff {k : ℕ} (P : RowPyramidPartition k) :
    P.IsConsecutiveWhite ↔
      ∃ l r : ℕ, l ≤ r ∧ r ≤ k ∧ ∀ x : Fin k, x ∈ P.whiteRemoved ↔ l ≤ x.val ∧ x.val < r := by rfl

/-- Decidability of `RowPyramidPartition.IsConsecutiveWhite`. -/
instance instDecidablePredIsConsecutiveWhite (k : ℕ) : DecidablePred (@IsConsecutiveWhite k) :=
  fun P ↦ decidable_of_iff
    (∃ l : Fin (k + 1), ∃ r : Fin (k + 1),
      l.val ≤ r.val ∧ ∀ x : Fin k, x ∈ P.whiteRemoved ↔ l.val ≤ x.val ∧ x.val < r.val)
    ⟨fun ⟨l, r, hlr, hx⟩ ↦
      (isConsecutiveWhite_iff P).mpr ⟨l.val, r.val, hlr, Nat.lt_succ_iff.mp r.isLt, hx⟩,
     fun h ↦ let ⟨l, r, hlr, hrk, hx⟩ := (isConsecutiveWhite_iff P).mp h
      ⟨⟨l, Nat.lt_succ_of_le (le_trans hlr hrk)⟩, ⟨r, Nat.lt_succ_of_le hrk⟩, hlr, hx⟩⟩

/-- A partition of `R_k` is **simple** if its removed white stones form one consecutive block and
no exposed black stones remain. -/
def IsSimple {k : ℕ} (P : RowPyramidPartition k) : Prop :=
  P.IsConsecutiveWhite ∧ P.HasNoExposedBlack

theorem isSimple_def {k : ℕ} (P : RowPyramidPartition k) :
    P.IsSimple = (P.IsConsecutiveWhite ∧ P.HasNoExposedBlack) := by rfl

@[simp, grind =]
theorem isSimple_iff {k : ℕ} (P : RowPyramidPartition k) :
    P.IsSimple ↔ P.IsConsecutiveWhite ∧ P.HasNoExposedBlack := by rfl

/-- Decidability of `RowPyramidPartition.IsSimple`. -/
instance instDecidablePredIsSimple (k : ℕ) : DecidablePred (@IsSimple k) :=
  fun P ↦ decidable_of_iff _ (isSimple_iff P).symm

/-- Number of non-removed white stones remaining in `P`. -/
def remainingWhite {k : ℕ} (P : RowPyramidPartition k) : ℕ :=
  k - P.whiteRemoved.card

theorem remainingWhite_def {k : ℕ} (P : RowPyramidPartition k) :
    P.remainingWhite = k - P.whiteRemoved.card := by rfl

@[simp, grind =]
theorem empty_remainingWhite (k : ℕ) : (empty k).remainingWhite = k := by
  simp only [remainingWhite_def, empty_whiteRemoved, Finset.card_empty, Nat.sub_zero]

/-- Number of non-removed black stones remaining in `P`. -/
def remainingBlack {k : ℕ} (P : RowPyramidPartition k) : ℕ :=
  (k - 1) - P.blackRemoved.card

theorem remainingBlack_def {k : ℕ} (P : RowPyramidPartition k) :
    P.remainingBlack = (k - 1) - P.blackRemoved.card := by rfl

@[simp, grind =]
theorem empty_remainingBlack (k : ℕ) : (empty k).remainingBlack = k - 1 := by
  simp only [remainingBlack_def, empty_blackRemoved, Finset.card_empty, Nat.sub_zero]

/-- The trivial partition `empty k` is simple for every `k`. -/
theorem isSimple_empty (k : ℕ) : (empty k).IsSimple := by
  rw [isSimple_iff]
  refine ⟨⟨0, 0, le_rfl, Nat.zero_le k, fun x ↦ ?_⟩,
    fun _ hi _ ↦ False.elim (Finset.notMem_empty _ hi)⟩
  simp only [empty_whiteRemoved, Finset.notMem_empty, false_iff]
  omega

/-- At most `k` white stones are removed from `R_k`. -/
theorem whiteRemoved_card_le {k : ℕ} (P : RowPyramidPartition k) :
    P.whiteRemoved.card ≤ k := by
  simpa only [Fintype.card_fin] using P.whiteRemoved.card_le_univ

/-- At most `k - 1` black stones are removed from `R_k`. -/
theorem blackRemoved_card_le {k : ℕ} (P : RowPyramidPartition k) :
    P.blackRemoved.card ≤ k - 1 := by
  simpa only [Fintype.card_fin] using P.blackRemoved.card_le_univ

private def whiteNat {k : ℕ} (P : RowPyramidPartition k) : Finset ℕ :=
  P.whiteRemoved.map ⟨Fin.val, Fin.val_injective⟩

private def blackNat {k : ℕ} (P : RowPyramidPartition k) : Finset ℕ :=
  P.blackRemoved.map ⟨Fin.val, Fin.val_injective⟩

private lemma mem_whiteNat_iff {k : ℕ} (P : RowPyramidPartition k) (n : ℕ) :
    n ∈ whiteNat P ↔ ∃ h : n < k, (⟨n, h⟩ : Fin k) ∈ P.whiteRemoved := by
  simp only [whiteNat, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨x.isLt, hx⟩, fun ⟨hn, hx⟩ ↦ ⟨⟨n, hn⟩, hx, rfl⟩⟩

private lemma mem_blackNat_iff {k : ℕ} (P : RowPyramidPartition k) (n : ℕ) :
    n ∈ blackNat P ↔ ∃ h : n < k - 1, (⟨n, h⟩ : Fin (k - 1)) ∈ P.blackRemoved := by
  simp only [blackNat, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ ⟨i.isLt, hi⟩, fun ⟨hn, hi⟩ ↦ ⟨⟨n, hn⟩, hi, rfl⟩⟩

private lemma blackNat_subset_adjWhite {k : ℕ} (P : RowPyramidPartition k) :
    blackNat P ⊆ (whiteNat P).filter (fun n ↦ n + 1 ∈ whiteNat P) := by
  intro n hn
  rcases (mem_blackNat_iff P n).mp hn with ⟨hnk, hi⟩
  have hst := P.is_stable ⟨n, hnk⟩ hi
  rw [Finset.mem_filter, mem_whiteNat_iff, mem_whiteNat_iff]
  exact ⟨⟨by omega, hst.1⟩, ⟨by omega, hst.2⟩⟩

private lemma adjWhite_subset_blackNat_iff {k : ℕ} (P : RowPyramidPartition k) :
    (whiteNat P).filter (fun n ↦ n + 1 ∈ whiteNat P) ⊆ blackNat P ↔ P.HasNoExposedBlack := by
  rw [hasNoExposedBlack_iff]
  refine ⟨fun hsub i hi0 hi1 ↦ ?_, fun hno n hn ↦ ?_⟩
  · have hm : i.val ∈ (whiteNat P).filter (fun n ↦ n + 1 ∈ whiteNat P) := by
      rw [Finset.mem_filter, mem_whiteNat_iff, mem_whiteNat_iff]
      exact ⟨⟨by omega, hi0⟩, ⟨by omega, hi1⟩⟩
    exact ((mem_blackNat_iff P i.val).mp (hsub hm)).2
  · rw [Finset.mem_filter, mem_whiteNat_iff, mem_whiteNat_iff] at hn
    rcases hn with ⟨⟨_, hw0⟩, ⟨hn1, hw1⟩⟩
    exact (mem_blackNat_iff P n).mpr ⟨by omega, hno ⟨n, by omega⟩ hw0 hw1⟩

private lemma whiteNat_card_split {k : ℕ} (P : RowPyramidPartition k) :
    P.whiteRemoved.card =
      ((whiteNat P).filter (fun n ↦ n + 1 ∈ whiteNat P)).card +
      ((whiteNat P).filter (fun n ↦ n + 1 ∉ whiteNat P)).card := by
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  exact (Finset.card_filter_add_card_filter_not (fun n ↦ n + 1 ∈ whiteNat P)).symm

private lemma max_mem_rightEndpoints {k : ℕ} {P : RowPyramidPartition k}
    (hne : (whiteNat P).Nonempty) :
    (whiteNat P).max' hne ∈ (whiteNat P).filter (fun n ↦ n + 1 ∉ whiteNat P) :=
  Finset.mem_filter.mpr ⟨Finset.max'_mem _ hne, fun hm ↦ by
    have := Finset.le_max' _ _ hm; omega⟩

/-- Every altered partition of `R_k` removes strictly more white stones than black stones. -/
theorem blackRemoved_card_lt_of_isAltered {k : ℕ} {P : RowPyramidPartition k}
    (hP : P.IsAltered) : P.blackRemoved.card + 1 ≤ P.whiteRemoved.card := by
  have hne : (whiteNat P).Nonempty := by
    simpa only [whiteNat, Finset.map_nonempty, isAltered_iff] using hP
  have hB : P.blackRemoved.card ≤ ((whiteNat P).filter (fun n ↦ n + 1 ∈ whiteNat P)).card := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    exact Finset.card_le_card (blackNat_subset_adjWhite P)
  have hE : 1 ≤ ((whiteNat P).filter (fun n ↦ n + 1 ∉ whiteNat P)).card :=
    Finset.card_pos.mpr ⟨_, max_mem_rightEndpoints hne⟩
  have hsplit := whiteNat_card_split P
  omega

/-- Every partition of `R_k` is either empty or removes strictly more white stones than black
stones. -/
theorem eq_empty_or_blackRemoved_card_lt {k : ℕ} (P : RowPyramidPartition k) :
    P = empty k ∨ P.blackRemoved.card + 1 ≤ P.whiteRemoved.card := by
  by_cases hW : P.whiteRemoved = ∅
  · exact Or.inl ((eq_empty_iff_whiteRemoved_eq_empty P).mpr hW)
  · exact Or.inr (blackRemoved_card_lt_of_isAltered (Finset.ne_empty_iff_nonempty.mp hW))

/-- In any altered partition of `R_k`, at most as many white stones remain as black stones. -/
theorem remainingWhite_le_remainingBlack_of_isAltered {k : ℕ} {P : RowPyramidPartition k}
    (ha : P.IsAltered) : P.remainingWhite ≤ P.remainingBlack := by
  have hW := P.whiteRemoved_card_le
  have hlt := blackRemoved_card_lt_of_isAltered ha
  rw [remainingWhite_def, remainingBlack_def]
  omega

/-- Explicit constructor for the simple altered partition of `R_k` removing the contiguous block of
white stones `[l, r)` (`l < r ≤ k`) and all `r - l - 1` supported black stones `[l, r - 1)`. -/
def ofInterval (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) : RowPyramidPartition k where
  whiteRemoved := (Finset.Ico l r).attach.map
    ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le (Finset.mem_Ico.mp x.property).2 hrk⟩,
     fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
  blackRemoved := Finset.univ.filter fun i : Fin (k - 1) ↦ l ≤ i.val ∧ i.val < r - 1
  is_stable i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists] at hi ⊢
    exact ⟨⟨i.val, Finset.mem_Ico.mpr ⟨hi.1, by omega⟩, rfl⟩,
      ⟨i.val + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩⟩

@[simp, grind =]
theorem mem_ofInterval_whiteRemoved (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) (x : Fin k) :
    x ∈ (ofInterval k l r hlr hrk).whiteRemoved ↔ l ≤ x.val ∧ x.val < r := by
  simp only [ofInterval, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Ico]
  exact ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ ha, fun hx ↦ ⟨x.val, hx, Fin.ext rfl⟩⟩

@[simp, grind =]
theorem mem_ofInterval_blackRemoved (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) (i : Fin (k - 1)) :
    i ∈ (ofInterval k l r hlr hrk).blackRemoved ↔ l ≤ i.val ∧ i.val < r - 1 := by
  simp only [ofInterval, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every interval partition `ofInterval k l r hlr hrk` is simple. -/
theorem isSimple_ofInterval (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) :
    (ofInterval k l r hlr hrk).IsSimple := by
  rw [isSimple_iff, isConsecutiveWhite_iff, hasNoExposedBlack_iff]
  refine ⟨⟨l, r, Nat.le_of_lt hlr, hrk, mem_ofInterval_whiteRemoved k l r hlr hrk⟩,
    fun i h0 h1 ↦ ?_⟩
  rw [mem_ofInterval_whiteRemoved] at h0 h1
  exact (mem_ofInterval_blackRemoved k l r hlr hrk i).mpr ⟨h0.1, Nat.lt_pred_iff.mpr h1.2⟩

/-- Every interval partition `ofInterval k l r hlr hrk` (`l < r ≤ k`) is altered. -/
theorem isAltered_ofInterval (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) :
    (ofInterval k l r hlr hrk).IsAltered := by
  exact ⟨⟨l, by omega⟩, (mem_ofInterval_whiteRemoved k l r hlr hrk _).mpr ⟨le_rfl, hlr⟩⟩

@[simp, grind =]
theorem ofInterval_whiteRemoved_card (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) :
    (ofInterval k l r hlr hrk).whiteRemoved.card = r - l := by
  exact (Finset.card_map _).trans (Finset.card_attach.trans (Nat.card_Ico l r))

@[simp, grind =]
theorem ofInterval_blackRemoved_card (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) :
    (ofInterval k l r hlr hrk).blackRemoved.card = r - l - 1 := by
  have hmap : blackNat (ofInterval k l r hlr hrk) = Finset.Ico l (r - 1) := by
    ext n
    rw [mem_blackNat_iff, Finset.mem_Ico]
    exact ⟨fun ⟨_, hi⟩ ↦ (mem_ofInterval_blackRemoved k l r hlr hrk _).mp hi,
      fun hn ↦ ⟨by omega, (mem_ofInterval_blackRemoved k l r hlr hrk _).mpr hn⟩⟩
  have hc : (ofInterval k l r hlr hrk).blackRemoved.card = r - 1 - l := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    exact (congrArg Finset.card hmap).trans (Nat.card_Ico l (r - 1))
  omega

@[simp, grind =]
theorem ofInterval_remainingWhite (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) :
    (ofInterval k l r hlr hrk).remainingWhite = l + (k - r) := by
  rw [remainingWhite_def, ofInterval_whiteRemoved_card]
  omega

@[simp, grind =]
theorem ofInterval_remainingBlack (k l r : ℕ) (hlr : l < r) (hrk : r ≤ k) :
    (ofInterval k l r hlr hrk).remainingBlack = l + (k - r) := by
  rw [remainingBlack_def, ofInterval_blackRemoved_card]
  omega

/-- Two nonempty interval partitions of `R_k` coincide if and only if their endpoints coincide. -/
theorem ofInterval_eq_iff {k l₁ r₁ l₂ r₂ : ℕ} (hlr₁ : l₁ < r₁) (hrk₁ : r₁ ≤ k)
    (hlr₂ : l₂ < r₂) (hrk₂ : r₂ ≤ k) :
    ofInterval k l₁ r₁ hlr₁ hrk₁ = ofInterval k l₂ r₂ hlr₂ hrk₂ ↔ l₁ = l₂ ∧ r₁ = r₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have hw₁ : (⟨l₁, by omega⟩ : Fin k) ∈ (ofInterval k l₂ r₂ hlr₂ hrk₂).whiteRemoved :=
    heq ▸ (mem_ofInterval_whiteRemoved k l₁ r₁ hlr₁ hrk₁ _).mpr ⟨le_rfl, hlr₁⟩
  have hw₂ : (⟨l₂, by omega⟩ : Fin k) ∈ (ofInterval k l₁ r₁ hlr₁ hrk₁).whiteRemoved :=
    heq.symm ▸ (mem_ofInterval_whiteRemoved k l₂ r₂ hlr₂ hrk₂ _).mpr ⟨le_rfl, hlr₂⟩
  rw [mem_ofInterval_whiteRemoved] at hw₁ hw₂
  have hcard := congrArg (fun P ↦ P.whiteRemoved.card) heq
  rw [ofInterval_whiteRemoved_card, ofInterval_whiteRemoved_card] at hcard
  dsimp only at hw₁ hw₂
  exact ⟨by omega, by omega⟩

/-- Every altered simple partition of `R_k` equals `ofInterval k l r hlr hrk` for some
`l < r ≤ k`. -/
theorem exists_ofInterval_of_isSimple_of_isAltered {k : ℕ} {P : RowPyramidPartition k}
    (hs : P.IsSimple) (ha : P.IsAltered) :
    ∃ l r : ℕ, ∃ (hlr : l < r) (hrk : r ≤ k), P = ofInterval k l r hlr hrk := by
  rcases hs with ⟨⟨l, r, _, hrk, hW⟩, hB⟩
  rcases ha with ⟨x₀, hx₀⟩
  have hx₀' := (hW x₀).mp hx₀
  have hlr : l < r := by omega
  refine ⟨l, r, hlr, hrk, ?_⟩
  ext x
  · rw [hW x, mem_ofInterval_whiteRemoved]
  · rw [mem_ofInterval_blackRemoved]
    refine ⟨fun hi ↦ ?_, fun hx ↦ hB x ((hW _).mpr ⟨hx.1, by simp only; omega⟩)
      ((hW _).mpr ⟨by simp only; omega, Nat.lt_pred_iff.mp hx.2⟩)⟩
    have hst := P.is_stable x hi
    exact ⟨((hW _).mp hst.1).1, Nat.lt_pred_iff.mpr ((hW _).mp hst.2).2⟩

/-- Every altered simple partition of `R_k` arises from a **unique** endpoint pair `(l, r)`. -/
theorem existsUnique_ofInterval_of_isSimple_of_isAltered {k : ℕ} {P : RowPyramidPartition k}
    (hs : P.IsSimple) (ha : P.IsAltered) :
    ∃! p : ℕ × ℕ, ∃ (hlr : p.1 < p.2) (hrk : p.2 ≤ k), P = ofInterval k p.1 p.2 hlr hrk := by
  rcases exists_ofInterval_of_isSimple_of_isAltered hs ha with ⟨l, r, hlr, hrk, rfl⟩
  refine ⟨(l, r), ⟨hlr, hrk, rfl⟩, ?_⟩
  rintro ⟨l', r'⟩ ⟨hlr', hrk', heq⟩
  rcases (ofInterval_eq_iff hlr hrk hlr' hrk').mp heq with ⟨rfl, rfl⟩
  rfl

/-- Every simple partition of `R_k` is either `empty k` or `ofInterval k l r hlr hrk`. -/
theorem eq_empty_or_exists_ofInterval_of_isSimple {k : ℕ} {P : RowPyramidPartition k}
    (hs : P.IsSimple) :
    P = empty k ∨ ∃ l r : ℕ, ∃ (hlr : l < r) (hrk : r ≤ k), P = ofInterval k l r hlr hrk := by
  by_cases ha : P.IsAltered
  · exact Or.inr (exists_ofInterval_of_isSimple_of_isAltered hs ha)
  · rw [isAltered_iff_ne_empty, not_not] at ha
    exact Or.inl ha

/-- A partition of `R_k` removes exactly one more white stone than black stones if and only if it
is both simple and altered. -/
theorem whiteRemoved_card_eq_succ_iff {k : ℕ} (P : RowPyramidPartition k) :
    P.whiteRemoved.card = P.blackRemoved.card + 1 ↔ P.IsSimple ∧ P.IsAltered := by
  refine ⟨fun hcard ↦ ?_, fun ⟨hs, ha⟩ ↦ ?_⟩
  · have ha : P.IsAltered := Finset.card_pos.mp (by omega)
    have hne : (whiteNat P).Nonempty := by
      simpa only [whiteNat, Finset.map_nonempty, isAltered_iff] using ha
    let A := (whiteNat P).filter (fun n ↦ n + 1 ∈ whiteNat P)
    let E := (whiteNat P).filter (fun n ↦ n + 1 ∉ whiteNat P)
    have hsplit : P.whiteRemoved.card = A.card + E.card := whiteNat_card_split P
    have hBsub : blackNat P ⊆ A := blackNat_subset_adjWhite P
    have hBle : P.blackRemoved.card ≤ A.card := by
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
      exact Finset.card_le_card hBsub
    let M := (whiteNat P).max' hne
    have hM : M ∈ E := max_mem_rightEndpoints hne
    have hEpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨M, hM⟩
    have hBeq : (blackNat P).card = A.card := by
      have hc : (blackNat P).card = P.blackRemoved.card := Finset.card_map _
      omega
    have hno : P.HasNoExposedBlack := by
      rw [← adjWhite_subset_blackNat_iff, Finset.eq_of_subset_of_card_le hBsub (le_of_eq hBeq.symm)]
    have hEeq : E = {M} :=
      Finset.card_eq_one.mp (by omega : E.card = 1) |>.elim fun y hy ↦
        (Finset.mem_singleton.mp (hy ▸ hM)) ▸ hy
    let m := (whiteNat P).min' hne
    have hrange : ∀ d : ℕ, m + d ≤ M → m + d ∈ whiteNat P := by
      intro d
      induction d with
      | zero => intro _; simpa only [Nat.add_zero] using Finset.min'_mem (whiteNat P) hne
      | succ d ih =>
        intro hd
        have hd' : m + d ∈ whiteNat P := ih (by omega)
        by_contra hnot
        have hmemE : m + d ∈ E := Finset.mem_filter.mpr ⟨hd', hnot⟩
        rw [hEeq, Finset.mem_singleton] at hmemE
        omega
    have hMk : M < k := ((mem_whiteNat_iff P M).mp (Finset.max'_mem _ hne)).1
    have hmM : m ≤ M := Finset.min'_le _ M (Finset.max'_mem _ hne)
    refine ⟨⟨⟨m, M + 1, by omega, hMk, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨hmx, hxM⟩ ↦ ?_⟩⟩, hno⟩, ha⟩
    · have hxW := (mem_whiteNat_iff P x.val).mpr ⟨x.isLt, hx⟩
      exact ⟨Finset.min'_le _ x.val hxW, Nat.lt_succ_of_le (Finset.le_max' _ x.val hxW)⟩
    · have hxW : x.val ∈ whiteNat P := by
        simpa only [Nat.add_sub_of_le hmx] using hrange (x.val - m) (by omega)
      exact ((mem_whiteNat_iff P x.val).mp hxW).2
  · rcases exists_ofInterval_of_isSimple_of_isAltered hs ha with ⟨l, r, hlr, hrk, rfl⟩
    rw [ofInterval_whiteRemoved_card, ofInterval_blackRemoved_card]
    omega

/-- In any altered simple partition of `R_k`, remaining white and black stone counts coincide. -/
theorem remainingWhite_eq_remainingBlack_of_isSimple_of_isAltered {k : ℕ}
    {P : RowPyramidPartition k} (hs : P.IsSimple) (ha : P.IsAltered) :
    P.remainingWhite = P.remainingBlack := by
  rcases exists_ofInterval_of_isSimple_of_isAltered hs ha with ⟨l, r, hlr, hrk, rfl⟩
  rw [ofInterval_remainingWhite, ofInterval_remainingBlack]

/-- For an altered partition of `R_k`, the remaining white and black stone counts coincide if and
only if the partition is simple. -/
theorem remainingWhite_eq_remainingBlack_iff_of_isAltered {k : ℕ}
    {P : RowPyramidPartition k} (ha : P.IsAltered) :
    P.remainingWhite = P.remainingBlack ↔ P.IsSimple := by
  refine ⟨fun hrem ↦ ?_, fun hs ↦ remainingWhite_eq_remainingBlack_of_isSimple_of_isAltered hs ha⟩
  have hW := P.whiteRemoved_card_le
  have hlt := blackRemoved_card_lt_of_isAltered ha
  rw [remainingWhite_def, remainingBlack_def] at hrem
  exact ((whiteRemoved_card_eq_succ_iff P).mp (by omega)).1

/-- Exact count of partitions of `R_k` with `m` white and `m - 1` black stones removed
(`1 ≤ m ≤ k`). -/
theorem card_filter_whiteRemoved_blackRemoved (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (Finset.univ.filter fun P : RowPyramidPartition k ↦
      P.whiteRemoved.card = m ∧ P.blackRemoved.card = m - 1).card = k + 1 - m := by
  symm
  rw [← Finset.card_range (k + 1 - m)]
  refine Finset.card_bij (fun l hl ↦ ofInterval k l (l + m) (by omega)
    (by rw [Finset.mem_range] at hl; omega)) ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofInterval_whiteRemoved_card,
      ofInterval_blackRemoved_card]
    omega
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_range] at hl₁ hl₂
    exact ((ofInterval_eq_iff (by omega) (by omega) (by omega) (by omega)).mp heq).1
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    rcases (whiteRemoved_card_eq_succ_iff P).mp (by omega) with ⟨hs, ha⟩
    rcases exists_ofInterval_of_isSimple_of_isAltered hs ha with ⟨l, r, hlr, hrk, rfl⟩
    have hrl : r - l = m := by simpa only [ofInterval_whiteRemoved_card] using hP.1
    obtain rfl : r = l + m := by omega
    exact ⟨l, Finset.mem_range.mpr (by omega), rfl⟩

/-- When `k < m`, no partition of `R_k` has `m` white stones removed. -/
theorem filter_whiteRemoved_blackRemoved_eq_empty_of_lt (k m : ℕ) (hkm : k < m) :
    (Finset.univ.filter fun P : RowPyramidPartition k ↦
      P.whiteRemoved.card = m ∧ P.blackRemoved.card = m - 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hle := P.whiteRemoved_card_le
  have hm := (Finset.mem_filter.mp hP).2.1
  omega

/-- When `k < m`, the count of partitions of `R_k` with `m` white and `m - 1` black stones removed
is `0`. -/
theorem card_filter_whiteRemoved_blackRemoved_eq_zero_of_lt (k m : ℕ) (hkm : k < m) :
    (Finset.univ.filter fun P : RowPyramidPartition k ↦
      P.whiteRemoved.card = m ∧ P.blackRemoved.card = m - 1).card = 0 := by
  rw [filter_whiteRemoved_blackRemoved_eq_empty_of_lt k m hkm, Finset.card_empty]

/-- Non-simple partition of `R_3` removing non-consecutive white stones `{0, 2}` and no black
stones. -/
def nonSimpleDisconnected3 : RowPyramidPartition 3 := ⟨{0, 2}, ∅, by simp⟩

theorem nonSimpleDisconnected3_def : nonSimpleDisconnected3 = ⟨{0, 2}, ∅, by simp⟩ := by rfl

/-- `nonSimpleDisconnected3` is altered, has no exposed black stones, fails consecutive-white, and
is not simple (`whiteRemoved.card = 2`, `blackRemoved.card = 0`). -/
theorem nonSimpleDisconnected3_properties :
    nonSimpleDisconnected3.IsAltered ∧
      nonSimpleDisconnected3.HasNoExposedBlack ∧
      ¬ nonSimpleDisconnected3.IsConsecutiveWhite ∧
      ¬ nonSimpleDisconnected3.IsSimple ∧
      nonSimpleDisconnected3.whiteRemoved.card = 2 ∧
      nonSimpleDisconnected3.blackRemoved.card = 0 := by
  have hnc : ¬ nonSimpleDisconnected3.IsConsecutiveWhite := by
    rw [isConsecutiveWhite_iff]
    rintro ⟨l, r, _, _, hW⟩
    have h0 := (hW 0).mp (by simp [nonSimpleDisconnected3_def])
    have h2 := (hW 2).mp (by simp [nonSimpleDisconnected3_def])
    have h1 := (hW 1).mpr ⟨by omega, by omega⟩
    simp [nonSimpleDisconnected3_def] at h1
  refine ⟨⟨0, by simp [nonSimpleDisconnected3_def]⟩, ?_, hnc, fun hs ↦ hnc hs.1,
    by decide, by decide⟩
  rw [hasNoExposedBlack_iff]
  intro i hi0 hi1
  fin_cases i <;> simp [nonSimpleDisconnected3_def] at hi0 hi1

/-- Non-simple partition of `R_2` removing consecutive white stones `{0, 1}` while leaving black
stone `0` exposed. -/
def nonSimpleExposed2 : RowPyramidPartition 2 := ⟨{0, 1}, ∅, by simp⟩

theorem nonSimpleExposed2_def : nonSimpleExposed2 = ⟨{0, 1}, ∅, by simp⟩ := by rfl

/-- `nonSimpleExposed2` has consecutive white stones removed, leaves an exposed black stone, and
is not simple. -/
theorem nonSimpleExposed2_properties :
    nonSimpleExposed2.IsConsecutiveWhite ∧
      ¬ nonSimpleExposed2.HasNoExposedBlack ∧
      ¬ nonSimpleExposed2.IsSimple := by
  have hne : ¬ nonSimpleExposed2.HasNoExposedBlack := by
    rw [hasNoExposedBlack_iff]
    intro h
    have h0 := h 0 (by simp [nonSimpleExposed2_def]) (by simp [nonSimpleExposed2_def])
    simp [nonSimpleExposed2_def] at h0
  refine ⟨⟨0, 2, by omega, le_rfl, fun x ↦ ?_⟩, hne, fun hs ↦ hne hs.2⟩
  fin_cases x <;> simp [nonSimpleExposed2_def]

end RowPyramidPartition

end Combinatorics
