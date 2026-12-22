module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive Bases of Order `h`, Postage-Stamp Numbers, and Stöhr's Theorem

This module develops finite additive basis theory for Rohrbach's postage-stamp problem,
three-element integer sumsets `h • A`, and Stöhr's 1955 theorem for `k = 2`.

1. **Finite and set `h`-bases and span**: Using Mathlib's pointwise sumset `h • A`, a set or finset
   `A ⊆ ℤ` is an *additive basis of order `h` for `n`* (`IsAddBasisOfOrder h n A`) if
   `[0, n] ⊆ h • A`. The computable span `A.addBasisSpan h : WithBot ℕ` is the largest `n : ℕ`
   with `[0, n] ⊆ h • A`, or `⊥` if `0 ∉ h • A`. For nonnegative `A` and `1 ≤ h`, we prove
   `1 ≤ A.addBasisSpan h ↔ 0 ∈ A ∧ 1 ∈ A ↔ h ≤ A.addBasisSpan h`.
2. **Three-element integer sumsets**: We characterize `h • {a, b, c}` for arbitrary `a, b, c : ℤ`,
   compute exact spans of `{0, 1, c}` and `{-1, 0, 2}`, prove the interval-covering structure lemma
   (`1 ≤ x < y ≤ h + 1`, `gcd(x, y) = 1`, `1 - h ≤ a`, `n ≤ h * (a + h + 1)`), and derive the
   quadratic bound `N ≤ -y^2 + (h + 3) * y - 2` giving `A.addBasisSpan h ≤ ⌊(h^2 + 6 * h + 1) / 4⌋`
   for every `A : Finset ℤ` with `A.card ≤ 3`.
3. **Rohrbach's postage-stamp function and Stöhr's theorem**: We define `Nat.postageStamp h k`,
   establish basic values, bounds, and monotonicity, and prove Stöhr's theorem
   `Nat.postageStamp h 2 = (h ^ 2 + 6 * h + 1) / 4` with full classification of extremal bases.

## Main declarations

* `Set.IsAddBasisOfOrder`, `Finset.IsAddBasisOfOrder`, `Finset.isAddBasisOfOrder_iff_coe`,
  `Finset.addBasisSpan`, `Finset.coe_le_addBasisSpan_iff`, `Finset.addBasisSpan_eq_coe_iff`,
  `Finset.addBasisSpan_eq_bot_iff`: `h`-bases and computable basis span `n_h(A)`.
* `Finset.zero_le_addBasisSpan_iff_of_nonneg`, `Finset.one_le_addBasisSpan_iff_of_nonneg`,
  `Finset.order_le_addBasisSpan_iff_of_nonneg`,
  `Finset.one_le_addBasisSpan_iff_order_le_of_nonneg`: nonnegative basis span equivalences.
* `Finset.mem_nsmul_triple_iff`, `Finset.addBasisSpan_zero_one_triple`,
  `Finset.addBasisSpan_zero_one_triple_of_gt`, `Finset.addBasisSpan_neg_one_zero_two`:
  three-element integer sumset decomposition and exact spans.
* `Finset.triple_basis_structure`, `Finset.triple_isAddBasisOfOrder_le_quadratic`,
  `Finset.addBasisSpan_le_of_card_eq_three`, `Finset.addBasisSpan_le_of_card_le_three`:
  three-element structure lemma, sharp quadratic bound, and universal upper bound.
* `Nat.postageStamp`, `Nat.isGreatest_postageStamp`, `Nat.isGreatest_addBasisSpan_nonneg`,
  `Finset.IsExtremalAddBasis`: Rohrbach's postage-stamp function and extremal bases.
* `Nat.postageStamp_two`, `Finset.isExtremalAddBasis_two_iff_odd`,
  `Finset.isExtremalAddBasis_two_iff_even`: Stöhr's 1955 theorem for `k = 2`.

## Source correspondence

* `def:add-basis-span`: `Set.IsAddBasisOfOrder`, `Finset.IsAddBasisOfOrder`,
  `Finset.isAddBasisOfOrder_iff_coe`, `Finset.addBasisSpan`
* `prop:add-basis-nonneg`: `Finset.zero_le_addBasisSpan_iff_of_nonneg`,
  `Finset.one_le_addBasisSpan_iff_of_nonneg`, `Finset.order_le_addBasisSpan_iff_of_nonneg`,
  `Finset.one_le_addBasisSpan_iff_order_le_of_nonneg`
* `lem:add-triple-sumset`: `Finset.mem_nsmul_triple_iff`, `Finset.mem_nsmul_triple_add_iff`,
  `Finset.addBasisSpan_zero_one_triple`, `Finset.addBasisSpan_zero_one_triple_of_gt`,
  `Finset.addBasisSpan_neg_one_zero_two`
* `lem:add-triple-structure`: `Finset.triple_basis_structure`
* `thm:add-triple-upper-bound`: `Finset.triple_isAddBasisOfOrder_le_quadratic`,
  `Finset.addBasisSpan_le_of_card_eq_three`, `Finset.addBasisSpan_le_of_card_le_three`
* `def:add-postage-stamp`: `Nat.postageStamp`, `Nat.isGreatest_postageStamp`,
  `Nat.isGreatest_addBasisSpan_nonneg`, `Finset.IsExtremalAddBasis`
* `prop:add-postage-stamp-basic`: `Nat.postageStamp_zero_left`, `Nat.postageStamp_zero_right`,
  `Nat.postageStamp_one_left`, `Nat.postageStamp_one_right`, `Nat.mul_le_postageStamp`,
  `Nat.postageStamp_mono_left`, `Nat.postageStamp_mono_right`
* `thm:add-stohr`: `Nat.postageStamp_two`, `Finset.exists_triple_eq_of_isExtremalAddBasis_two`,
  `Finset.isExtremalAddBasis_two_iff_odd`, `Finset.isExtremalAddBasis_two_iff_even`,
  `Finset.even_extremalAddBasis_two_ne`

## References

* Wouter van Doorn, Pietro Monticone, Melvyn B. Nathanson, *Positivity and negativity for
  $h$-bases for $n$*, arXiv:2610.19470 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Additive `h`-bases on `Set ℤ` and `Finset ℤ` -/

namespace Set

/-- A set `A ⊆ ℤ` is an *additive basis of order `h` for `n`* (an `h`-basis for `n`) if every
integer in `[0, n]` belongs to the `h`-fold pointwise sumset `h • A`. -/
def IsAddBasisOfOrder (h n : ℕ) (A : Set ℤ) : Prop := Set.Icc (0 : ℤ) n ⊆ h • A

theorem isAddBasisOfOrder_def (h n : ℕ) (A : Set ℤ) :
    A.IsAddBasisOfOrder h n ↔ Set.Icc (0 : ℤ) n ⊆ h • A := Iff.rfl

theorem IsAddBasisOfOrder.mono_set {h n : ℕ} {A B : Set ℤ} (hAB : A ⊆ B)
    (hA : A.IsAddBasisOfOrder h n) : B.IsAddBasisOfOrder h n :=
  hA.trans (nsmul_subset_nsmul_left hAB)

theorem IsAddBasisOfOrder.mono_nat {h m n : ℕ} {A : Set ℤ} (hmn : m ≤ n)
    (hA : A.IsAddBasisOfOrder h n) : A.IsAddBasisOfOrder h m :=
  (Set.Icc_subset_Icc_right (Int.ofNat_le.mpr hmn)).trans hA

theorem IsAddBasisOfOrder.mem_nsmul {h n : ℕ} {A : Set ℤ} (hA : A.IsAddBasisOfOrder h n)
    {x : ℤ} (hx0 : 0 ≤ x) (hxn : x ≤ n) : x ∈ h • A := hA ⟨hx0, hxn⟩

@[simp]
theorem isAddBasisOfOrder_zero_order_iff (n : ℕ) (A : Set ℤ) :
    A.IsAddBasisOfOrder 0 n ↔ n = 0 := by
  rw [isAddBasisOfOrder_def, zero_nsmul]
  refine ⟨fun h ↦ by_contra fun hn ↦ one_ne_zero (Set.mem_zero.mp (h ⟨by omega, by omega⟩)), ?_⟩
  rintro rfl x ⟨hx0, hxn⟩; have : x = 0 := by omega
  subst this; exact Set.mem_zero.mpr rfl

end Set

namespace Finset

/-- A finite set `A : Finset ℤ` is an *additive basis of order `h` for `n`* (an `h`-basis for `n`)
if the integer interval `Finset.Icc 0 n` is contained in the `h`-fold pointwise sumset `h • A`. -/
def IsAddBasisOfOrder (h n : ℕ) (A : Finset ℤ) : Prop := Finset.Icc (0 : ℤ) n ⊆ h • A

/-- Decidability of `Finset.IsAddBasisOfOrder h n A` via finite subset testing. -/
instance instDecidableIsAddBasisOfOrder (h n : ℕ) (A : Finset ℤ) :
    Decidable (A.IsAddBasisOfOrder h n) :=
  inferInstanceAs (Decidable (Finset.Icc (0 : ℤ) n ⊆ h • A))

theorem isAddBasisOfOrder_def (h n : ℕ) (A : Finset ℤ) :
    A.IsAddBasisOfOrder h n ↔ Finset.Icc (0 : ℤ) n ⊆ h • A := Iff.rfl

theorem isAddBasisOfOrder_iff_coe (h n : ℕ) (A : Finset ℤ) :
    A.IsAddBasisOfOrder h n ↔ (A : Set ℤ).IsAddBasisOfOrder h n := by
  rw [isAddBasisOfOrder_def, Set.isAddBasisOfOrder_def, ← Finset.coe_subset, Finset.coe_Icc,
    Finset.coe_nsmul]

theorem IsAddBasisOfOrder.mono_set {h n : ℕ} {A B : Finset ℤ} (hAB : A ⊆ B)
    (hA : A.IsAddBasisOfOrder h n) : B.IsAddBasisOfOrder h n :=
  hA.trans (Finset.nsmul_subset_nsmul_left hAB)

theorem IsAddBasisOfOrder.mono_nat {h m n : ℕ} {A : Finset ℤ} (hmn : m ≤ n)
    (hA : A.IsAddBasisOfOrder h n) : A.IsAddBasisOfOrder h m :=
  (Finset.Icc_subset_Icc_right (Int.ofNat_le.mpr hmn)).trans hA

theorem IsAddBasisOfOrder.mem_nsmul {h n : ℕ} {A : Finset ℤ} (hA : A.IsAddBasisOfOrder h n)
    {x : ℤ} (hx0 : 0 ≤ x) (hxn : x ≤ n) : x ∈ h • A := hA (Finset.mem_Icc.mpr ⟨hx0, hxn⟩)

theorem IsAddBasisOfOrder.zero_mem_nsmul {h n : ℕ} {A : Finset ℤ}
    (hA : A.IsAddBasisOfOrder h n) : (0 : ℤ) ∈ h • A := hA.mem_nsmul le_rfl (Int.natCast_nonneg n)

@[simp]
theorem isAddBasisOfOrder_zero_nat_iff (h : ℕ) (A : Finset ℤ) :
    A.IsAddBasisOfOrder h 0 ↔ (0 : ℤ) ∈ h • A := by rw [isAddBasisOfOrder_def]; simp

@[simp]
theorem isAddBasisOfOrder_zero_order_iff (n : ℕ) (A : Finset ℤ) :
    A.IsAddBasisOfOrder 0 n ↔ n = 0 := by
  rw [isAddBasisOfOrder_iff_coe, Set.isAddBasisOfOrder_zero_order_iff]

theorem isAddBasisOfOrder_succ_iff (h n : ℕ) (A : Finset ℤ) :
    A.IsAddBasisOfOrder h (n + 1) ↔ A.IsAddBasisOfOrder h n ∧ ((n + 1 : ℕ) : ℤ) ∈ h • A := by
  refine ⟨fun hA ↦ ⟨hA.mono_nat (Nat.le_succ n), hA.mem_nsmul (Int.natCast_nonneg _) le_rfl⟩, ?_⟩
  rintro ⟨hA, hsucc⟩ x hx; rw [Finset.mem_Icc] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact hsucc
  · exact hA.mem_nsmul hx.1 (by omega)

theorem IsAddBasisOfOrder.lt_card_nsmul {h n : ℕ} {A : Finset ℤ}
    (hA : A.IsAddBasisOfOrder h n) : n < (h • A).card := by
  have hcard := Finset.card_le_card hA; rw [Int.card_Icc] at hcard; omega

theorem IsAddBasisOfOrder.lt_card_pow {h n : ℕ} {A : Finset ℤ}
    (hA : A.IsAddBasisOfOrder h n) : n < A.card ^ h :=
  lt_of_lt_of_le hA.lt_card_nsmul Finset.card_nsmul_le

/-! ### Computable basis span `Finset.addBasisSpan` -/

/-- The *basis span* `n_h(A)` of a finite set `A : Finset ℤ` of order `h`, defined as the greatest
natural number `n` such that `[0, n] ⊆ h • A`, or `⊥` when `0 ∉ h • A`. -/
def addBasisSpan (h : ℕ) (A : Finset ℤ) : WithBot ℕ :=
  ((Finset.range ((h • A).card + 1)).filter (fun n ↦ A.IsAddBasisOfOrder h n)).max

theorem addBasisSpan_def (h : ℕ) (A : Finset ℤ) :
    A.addBasisSpan h =
      ((Finset.range ((h • A).card + 1)).filter (fun n ↦ A.IsAddBasisOfOrder h n)).max := rfl

theorem addBasisSpan_eq_bot_iff (h : ℕ) (A : Finset ℤ) :
    A.addBasisSpan h = ⊥ ↔ (0 : ℤ) ∉ h • A := by
  rw [addBasisSpan_def, Finset.max_eq_bot, Finset.filter_eq_empty_iff]
  exact ⟨fun hE h0 ↦ hE (Finset.mem_range.mpr (Nat.succ_pos _))
    ((isAddBasisOfOrder_zero_nat_iff h A).mpr h0), fun h0 _ _ hB ↦ h0 hB.zero_mem_nsmul⟩

theorem addBasisSpan_ne_bot_iff (h : ℕ) (A : Finset ℤ) :
    A.addBasisSpan h ≠ ⊥ ↔ (0 : ℤ) ∈ h • A := by rw [ne_eq, addBasisSpan_eq_bot_iff, not_not]

theorem coe_le_addBasisSpan_iff {h n : ℕ} {A : Finset ℤ} :
    (n : WithBot ℕ) ≤ A.addBasisSpan h ↔ A.IsAddBasisOfOrder h n := by
  rw [addBasisSpan_def]
  refine ⟨fun hle ↦ ?_, fun hB ↦ Finset.le_max (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hB.lt_card_nsmul), hB⟩)⟩
  have hne : ((Finset.range ((h • A).card + 1)).filter
      (fun m ↦ A.IsAddBasisOfOrder h m)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hE; rw [hE, Finset.max_empty] at hle
    exact not_le_of_gt (WithBot.bot_lt_coe n) hle
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [hm] at hle
  exact (Finset.mem_filter.mp (Finset.mem_of_max hm)).2.mono_nat (WithBot.coe_le_coe.mp hle)

theorem addBasisSpan_eq_coe_iff {h n : ℕ} {A : Finset ℤ} :
    A.addBasisSpan h = (n : WithBot ℕ) ↔
      A.IsAddBasisOfOrder h n ∧ ((n + 1 : ℕ) : ℤ) ∉ h • A := by
  constructor
  · intro heq
    have hBasis : A.IsAddBasisOfOrder h n := coe_le_addBasisSpan_iff.mp heq.ge
    refine ⟨hBasis, fun hsucc ↦ ?_⟩
    have hle : ((n + 1 : ℕ) : WithBot ℕ) ≤ (n : WithBot ℕ) := by
      rw [← heq, coe_le_addBasisSpan_iff, isAddBasisOfOrder_succ_iff]; exact ⟨hBasis, hsucc⟩
    have hlt := WithBot.coe_le_coe.mp hle; simp only [Nat.cast_id] at hlt; omega
  · rintro ⟨hBasis, hnot⟩
    refine le_antisymm ?_ (coe_le_addBasisSpan_iff.mpr hBasis)
    rw [addBasisSpan_def]
    refine Finset.max_le fun m hm ↦ WithBot.coe_le_coe.mpr (by_contra fun hlt ↦ ?_)
    push Not at hlt
    exact hnot ((Finset.mem_filter.mp hm).2.mem_nsmul (Int.natCast_nonneg _) (Int.ofNat_le.mpr hlt))

theorem addBasisSpan_le_coe_iff {h n : ℕ} {A : Finset ℤ} :
    A.addBasisSpan h ≤ (n : WithBot ℕ) ↔ ¬ A.IsAddBasisOfOrder h (n + 1) := by
  cases hspan : A.addBasisSpan h with
  | bot =>
    simp only [bot_le, true_iff]
    exact fun hB ↦ (addBasisSpan_eq_bot_iff h A).mp hspan hB.zero_mem_nsmul
  | coe m =>
    rw [← coe_le_addBasisSpan_iff, hspan]
    refine ⟨fun hle hge ↦ ?_, fun hnot ↦ WithBot.coe_le_coe.mpr (by_contra fun hgt ↦ ?_)⟩
    · have h1 := WithBot.coe_le_coe.mp hle; have h2 := WithBot.coe_le_coe.mp hge
      simp only [Nat.cast_id] at h1 h2; omega
    · push Not at hgt; exact hnot (WithBot.coe_le_coe.mpr (by simpa using Nat.succ_le_of_lt hgt))

theorem addBasisSpan_mono {h : ℕ} {A B : Finset ℤ} (hAB : A ⊆ B) :
    A.addBasisSpan h ≤ B.addBasisSpan h := by
  cases hspan : A.addBasisSpan h with
  | bot => exact bot_le
  | coe n => exact coe_le_addBasisSpan_iff.mpr ((coe_le_addBasisSpan_iff.mp hspan.ge).mono_set hAB)

theorem addBasisSpan_le_card_nsmul (h : ℕ) (A : Finset ℤ) :
    A.addBasisSpan h ≤ ((h • A).card : WithBot ℕ) := by
  cases hspan : A.addBasisSpan h with
  | bot => exact bot_le
  | coe n =>
    exact WithBot.coe_le_coe.mpr (le_of_lt (coe_le_addBasisSpan_iff.mp hspan.ge).lt_card_nsmul)

theorem addBasisSpan_le_card_pow (h : ℕ) (A : Finset ℤ) :
    A.addBasisSpan h ≤ ((A.card ^ h : ℕ) : WithBot ℕ) :=
  (addBasisSpan_le_card_nsmul h A).trans (WithBot.coe_le_coe.mpr Finset.card_nsmul_le)

@[simp]
theorem addBasisSpan_zero_order (A : Finset ℤ) : A.addBasisSpan 0 = (0 : ℕ) := by
  rw [addBasisSpan_eq_coe_iff]; simp

@[simp]
theorem addBasisSpan_empty {h : ℕ} (hh : h ≠ 0) : (∅ : Finset ℤ).addBasisSpan h = ⊥ := by
  rw [addBasisSpan_eq_bot_iff, Finset.nsmul_empty hh]; exact Finset.notMem_empty 0

/-! ### Nonnegative basis characterizations -/

private lemma nonneg_of_mem_nsmul {h : ℕ} {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a)
    {x : ℤ} (hx : x ∈ h • A) : 0 ≤ x := by
  induction h generalizing x with
  | zero => rw [zero_nsmul, Finset.mem_zero] at hx; omega
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩; exact add_nonneg (ih hy) (hA a ha)

private lemma zero_mem_nsmul_iff_of_nonneg {h : ℕ} {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a)
    (hh : 1 ≤ h) : (0 : ℤ) ∈ h • A ↔ (0 : ℤ) ∈ A := by
  refine ⟨fun h0 ↦ ?_, Finset.zero_mem_nsmul⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [succ_nsmul, Finset.mem_add] at h0; rcases h0 with ⟨y, hy, a, ha, hya⟩
  have := nonneg_of_mem_nsmul hA hy; have := hA a ha
  have ha_eq : a = 0 := by omega
  rwa [← ha_eq]

private lemma one_mem_of_one_mem_nsmul_of_nonneg {h : ℕ} {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a)
    (h1 : (1 : ℤ) ∈ h • A) : (1 : ℤ) ∈ A := by
  induction h with
  | zero => rw [zero_nsmul, Finset.mem_zero] at h1; exact absurd h1 one_ne_zero
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at h1; rcases h1 with ⟨y, hy, a, ha, hya⟩
    have := nonneg_of_mem_nsmul hA hy; have := hA a ha
    rcases (show a = 1 ∨ y = 1 by omega) with rfl | rfl
    · exact ha
    · exact ih hy

/-- If `0, 1 ∈ A`, then `A` is an additive basis of order `h` for `h`. -/
theorem isAddBasisOfOrder_self_of_zero_one_mem {h : ℕ} {A : Finset ℤ}
    (h0 : (0 : ℤ) ∈ A) (h1 : (1 : ℤ) ∈ A) : A.IsAddBasisOfOrder h h := by
  induction h with
  | zero => rw [isAddBasisOfOrder_zero_order_iff]
  | succ h ih =>
    intro x hx; rw [Finset.mem_Icc] at hx; rw [succ_nsmul, Finset.mem_add]
    by_cases hxh : x ≤ h
    · exact ⟨x, ih.mem_nsmul hx.1 hxh, 0, h0, add_zero x⟩
    · exact ⟨(h : ℤ), ih.mem_nsmul (Int.natCast_nonneg h) le_rfl, 1, h1, by omega⟩

/-- For a nonnegative finite set `A : Finset ℤ` and `1 ≤ h`, we have `0 ≤ n_h(A)` if and only if
`0 ∈ A`. -/
theorem zero_le_addBasisSpan_iff_of_nonneg {h : ℕ} {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a)
    (hh : 1 ≤ h) : (0 : WithBot ℕ) ≤ A.addBasisSpan h ↔ (0 : ℤ) ∈ A := by
  change ((0 : ℕ) : WithBot ℕ) ≤ A.addBasisSpan h ↔ (0 : ℤ) ∈ A
  rw [coe_le_addBasisSpan_iff, isAddBasisOfOrder_zero_nat_iff, zero_mem_nsmul_iff_of_nonneg hA hh]

/-- For a nonnegative finite set `A : Finset ℤ` and `1 ≤ h`, we have `1 ≤ n_h(A)` if and only if
`0 ∈ A` and `1 ∈ A`. -/
theorem one_le_addBasisSpan_iff_of_nonneg {h : ℕ} {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a)
    (hh : 1 ≤ h) : (1 : WithBot ℕ) ≤ A.addBasisSpan h ↔ (0 : ℤ) ∈ A ∧ (1 : ℤ) ∈ A := by
  change ((1 : ℕ) : WithBot ℕ) ≤ A.addBasisSpan h ↔ (0 : ℤ) ∈ A ∧ (1 : ℤ) ∈ A
  rw [coe_le_addBasisSpan_iff]
  exact ⟨fun hB ↦ ⟨(zero_mem_nsmul_iff_of_nonneg hA hh).mp hB.zero_mem_nsmul,
      one_mem_of_one_mem_nsmul_of_nonneg hA (hB.mem_nsmul (by omega) (by omega))⟩,
    fun ⟨h0, h1⟩ ↦ (isAddBasisOfOrder_self_of_zero_one_mem h0 h1).mono_nat hh⟩

/-- For a nonnegative finite set `A : Finset ℤ` and `1 ≤ h`, we have `h ≤ n_h(A)` if and only if
`0 ∈ A` and `1 ∈ A`. -/
theorem order_le_addBasisSpan_iff_of_nonneg {h : ℕ} {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a)
    (hh : 1 ≤ h) : (h : WithBot ℕ) ≤ A.addBasisSpan h ↔ (0 : ℤ) ∈ A ∧ (1 : ℤ) ∈ A := by
  rw [coe_le_addBasisSpan_iff]
  exact ⟨fun hB ↦ (one_le_addBasisSpan_iff_of_nonneg hA hh).mp
      (coe_le_addBasisSpan_iff.mpr (hB.mono_nat hh)),
    fun ⟨h0, h1⟩ ↦ isAddBasisOfOrder_self_of_zero_one_mem h0 h1⟩

/-- For a nonnegative finite set `A : Finset ℤ` and `1 ≤ h`, the span satisfies `1 ≤ n_h(A)` if and
only if `h ≤ n_h(A)`. -/
theorem one_le_addBasisSpan_iff_order_le_of_nonneg {h : ℕ} {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a)
    (hh : 1 ≤ h) :
    (1 : WithBot ℕ) ≤ A.addBasisSpan h ↔ (h : WithBot ℕ) ≤ A.addBasisSpan h := by
  rw [one_le_addBasisSpan_iff_of_nonneg hA hh, order_le_addBasisSpan_iff_of_nonneg hA hh]

/-! ### Three-element integer sumsets and exact span formulas -/

/-- Membership in the `h`-fold sumset of an arbitrary three-element integer set `{a, b, c}` is
characterized by pairs of natural numbers `s, t` with `s + t ≤ h` and
`n = h * a + s * (b - a) + t * (c - a)`. -/
theorem mem_nsmul_triple_iff (h : ℕ) (a b c n : ℤ) :
    n ∈ h • ({a, b, c} : Finset ℤ) ↔
      ∃ s t : ℕ, s + t ≤ h ∧ n = (h : ℤ) * a + s * (b - a) + t * (c - a) := by
  induction h generalizing n with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    refine ⟨by rintro rfl; exact ⟨0, 0, le_rfl, by simp⟩, ?_⟩
    rintro ⟨s, t, hst, rfl⟩
    have hs : s = 0 := by omega
    have ht : t = 0 := by omega
    simp [hs, ht]
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨m, hm, d, hd, rfl⟩
      obtain ⟨s, t, hst, rfl⟩ := (ih m).mp hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨s, t, by omega, by push_cast; ring⟩
      · exact ⟨s + 1, t, by omega, by push_cast; ring⟩
      · exact ⟨s, t + 1, by omega, by push_cast; ring⟩
    · rintro ⟨s, t, hst, rfl⟩
      by_cases hle : s + t ≤ h
      · exact ⟨(h : ℤ) * a + s * (b - a) + t * (c - a), (ih _).mpr ⟨s, t, hle, rfl⟩,
          a, by simp, by push_cast; ring⟩
      · by_cases hs : 1 ≤ s
        · refine ⟨(h : ℤ) * a + ((s - 1 : ℕ) : ℤ) * (b - a) + t * (c - a),
            (ih _).mpr ⟨s - 1, t, by omega, rfl⟩, b, by simp, ?_⟩
          rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]; push_cast; ring
        · refine ⟨(h : ℤ) * a + s * (b - a) + ((t - 1 : ℕ) : ℤ) * (c - a),
            (ih _).mpr ⟨s, t - 1, by omega, rfl⟩, c, by simp, ?_⟩
          rw [show ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 by omega]; push_cast; ring

/-- Gap-parameterized version of `Finset.mem_nsmul_triple_iff` for `{a, a + x, a + y}`. -/
theorem mem_nsmul_triple_add_iff (h : ℕ) (a x y n : ℤ) :
    n ∈ h • ({a, a + x, a + y} : Finset ℤ) ↔
      ∃ s t : ℕ, s + t ≤ h ∧ n = (h : ℤ) * a + s * x + t * y := by
  rw [mem_nsmul_triple_iff]; simp only [add_sub_cancel_left]

/-- Exact basis span of `{0, 1, c}` in the active range `2 ≤ c ≤ h + 1`:
`n_h({0, 1, c}) = c * (h + 3 - c) - 2`. -/
theorem addBasisSpan_zero_one_triple {h c : ℕ} (hc2 : 2 ≤ c) (hch : c ≤ h + 1) :
    ({0, 1, (c : ℤ)} : Finset ℤ).addBasisSpan h = ((c * (h + 3 - c) - 2 : ℕ) : WithBot ℕ) := by
  have hge2 : 2 ≤ c * (h + 3 - c) := Nat.le_trans hc2 (Nat.le_mul_of_pos_right c (by omega))
  have hmul_step : c * (h + 3 - c) = c * (h + 2 - c) + c := by
    rw [show h + 3 - c = (h + 2 - c) + 1 by omega, Nat.mul_succ]
  rw [addBasisSpan_eq_coe_iff]
  constructor
  · intro x hx; rw [Finset.mem_Icc] at hx
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
    have hm : m ≤ c * (h + 3 - c) - 2 := Int.ofNat_le.mp hx.2
    rw [mem_nsmul_triple_iff]
    refine ⟨m % c, m / c, ?_, ?_⟩
    · have hdiv_le : m / c ≤ h + 2 - c := by_contra fun hgt ↦ by
        push Not at hgt
        have := Nat.mul_le_mul_left c (show h + 3 - c ≤ m / c by omega)
        have := Nat.mul_div_le m c; omega
      have hmod_lt : m % c < c := Nat.mod_lt m (by omega)
      rcases eq_or_lt_of_le hdiv_le with hq | hq
      · have hdm : c * (h + 2 - c) + m % c = m := by rw [← hq]; exact Nat.div_add_mod m c
        omega
      · omega
    · have hdmZ : (c : ℤ) * (m / c : ℕ) + (m % c : ℕ) = (m : ℤ) := by
        exact_mod_cast Nat.div_add_mod m c
      linarith
  · rw [mem_nsmul_triple_iff]
    rintro ⟨s, t, hst, heq⟩
    have heq' : c * (h + 3 - c) - 2 + 1 = s + c * t := by
      have : ((c * (h + 3 - c) - 2 + 1 : ℕ) : ℤ) = (s : ℤ) + (c : ℤ) * t := by
        simpa [mul_comm] using heq
      exact_mod_cast this
    by_cases ht1 : t ≤ h + 1 - c
    · have h1 : s + c * t = (s + t) + t * (c - 1) := by
        have : c * t = t + t * (c - 1) := by
          conv_lhs => rw [show c = 1 + (c - 1) by omega, Nat.add_mul, Nat.one_mul, mul_comm]
        omega
      have := Nat.mul_le_mul_right (c - 1) ht1
      have hgap : h + (h + 1 - c) * (c - 1) < c * (h + 3 - c) - 2 + 1 := by
        zify [hge2, show c ≤ h + 1 by omega, show c ≤ h + 3 by omega, show 1 ≤ c by omega]
        nlinarith
      omega
    · by_cases ht2 : t = h + 2 - c
      · rw [ht2] at heq'; omega
      · have := Nat.mul_le_mul_left c (show h + 3 - c ≤ t by omega); omega

/-- When `h + 1 < c`, the element `c` cannot contribute to representing `h + 1`, so
`n_h({0, 1, c}) = h`. -/
theorem addBasisSpan_zero_one_triple_of_gt {h c : ℕ} (hgt : h + 1 < c) :
    ({0, 1, (c : ℤ)} : Finset ℤ).addBasisSpan h = (h : WithBot ℕ) := by
  rw [addBasisSpan_eq_coe_iff]
  refine ⟨isAddBasisOfOrder_self_of_zero_one_mem (by simp) (by simp), ?_⟩
  rw [mem_nsmul_triple_iff]; rintro ⟨s, t, hst, heq⟩
  have heq' : h + 1 = s + t * c := by
    have : ((h + 1 : ℕ) : ℤ) = (s : ℤ) + (t : ℤ) * c := by simpa using heq
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · omega
  · have := Nat.le_mul_of_pos_left c ht; omega

/-- For every `1 ≤ h`, the integer set `{-1, 0, 2}` has basis span `n_h({-1, 0, 2}) = 2 * h - 2`. -/
theorem addBasisSpan_neg_one_zero_two {h : ℕ} (hh : 1 ≤ h) :
    ({-1, 0, 2} : Finset ℤ).addBasisSpan h = ((2 * h - 2 : ℕ) : WithBot ℕ) := by
  rw [addBasisSpan_eq_coe_iff]
  constructor
  · intro x hx; rw [Finset.mem_Icc] at hx
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
    have hm : m ≤ 2 * h - 2 := Int.ofNat_le.mp hx.2
    rw [mem_nsmul_triple_iff]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨h - k, k, by omega, ?_⟩
      rw [show ((h - k : ℕ) : ℤ) = (h : ℤ) - k by omega]; push_cast; ring
    · refine ⟨h - k - 2, k + 1, by omega, ?_⟩
      rw [show ((h - k - 2 : ℕ) : ℤ) = (h : ℤ) - k - 2 by omega]; push_cast; ring
  · rw [mem_nsmul_triple_iff]; rintro ⟨s, t, hst, heq⟩
    rw [show ((2 * h - 2 + 1 : ℕ) : ℤ) = 2 * (h : ℤ) - 1 by omega] at heq
    have hst3 : (s : ℤ) + 3 * t = 3 * h - 1 := by linarith
    rcases eq_or_lt_of_le (show t ≤ h by omega) with rfl | hlt <;> omega

/-! ### Structure lemma and universal quadratic upper bound for three-element integer sets -/

/-- **Interval-covering structure lemma for three-element integer bases**: if `a < b < c` and
`{a, b, c}` is an `h`-basis for `h + 1` (`1 ≤ h`), then the gaps `x = b - a` and `y = c - a`
satisfy `1 ≤ x < y ≤ h + 1` and `gcd(x, y) = 1`, the minimum element satisfies `1 - h ≤ a`, and
every `n ∈ h • {a, b, c}` satisfies `n ≤ h * (a + h + 1)`. -/
theorem triple_basis_structure {h : ℕ} (hh : 1 ≤ h) {a b c : ℤ}
    (hab : a < b) (hbc : b < c) (hBasis : ({a, b, c} : Finset ℤ).IsAddBasisOfOrder h (h + 1)) :
    1 ≤ b - a ∧ b - a < c - a ∧ c - a ≤ (h + 1 : ℤ) ∧ Int.gcd (b - a) (c - a) = 1 ∧
      1 - (h : ℤ) ≤ a ∧
      ∀ n ∈ h • ({a, b, c} : Finset ℤ), n ≤ (h : ℤ) * (a + h + 1) := by
  set x : ℤ := b - a; set y : ℤ := c - a
  have hrep : ∀ k : ℕ, k ≤ h + 1 →
      ∃ s t : ℕ, s + t ≤ h ∧ (k : ℤ) = (h : ℤ) * a + s * x + t * y := fun k hk ↦
    (mem_nsmul_triple_iff h a b c k).mp
      (hBasis.mem_nsmul (Int.natCast_nonneg k) (Int.ofNat_le.mpr hk))
  have hy_le : y ≤ (h + 1 : ℤ) := by
    choose s t hst using fun k : Fin (h + 2) ↦ hrep k.val (Nat.lt_succ_iff.mp k.isLt)
    have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin (h + 2))), s k ∈ Finset.range (h + 1) :=
      fun k _ ↦ Finset.mem_range.mpr (by have := (hst k).1; omega)
    obtain ⟨k₁, _, k₂, _, hne, hseq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp : (Finset.range (h + 1)).card < (Finset.univ : Finset (Fin (h + 2))).card) hmaps
    have hbound : ∀ i j : Fin (h + 2), i.val < j.val → s i = s j → y ≤ (h + 1 : ℤ) := by
      intro i j hij hsij
      have hdiff : ((j.val : ℤ) - (i.val : ℤ)) = ((t j : ℤ) - (t i : ℤ)) * y := by
        rw [(hst i).2, (hst j).2, hsij]; ring
      have : (0 : ℤ) < ((t j : ℤ) - (t i : ℤ)) * y := by omega
      have : (1 : ℤ) ≤ (t j : ℤ) - (t i : ℤ) := by nlinarith
      nlinarith [j.isLt, i.isLt]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · exact hbound k₁ k₂ hlt' hseq
    · exact hbound k₂ k₁ hgt' hseq.symm
  have hgcd : Int.gcd x y = 1 := by
    obtain ⟨s₀, t₀, _, h0⟩ := hrep 0 (Nat.zero_le _); obtain ⟨s₁, t₁, _, h1⟩ := hrep 1 (by omega)
    push_cast at h0 h1
    have hlin : ((s₁ : ℤ) - s₀) * x + ((t₁ : ℤ) - t₀) * y = 1 := by linarith
    have hdvd : (Int.gcd x y : ℤ) ∣ 1 := by
      rw [← hlin]; exact Int.dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) _)
    exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Int.natCast_nonneg _) hdvd)
  have hupper : ∀ n ∈ h • ({a, b, c} : Finset ℤ), n ≤ (h : ℤ) * (a + h + 1) := by
    intro n hn; obtain ⟨s, t, hst, rfl⟩ := (mem_nsmul_triple_iff h a b c n).mp hn
    have hstZ : (s : ℤ) + (t : ℤ) ≤ (h : ℤ) := by exact_mod_cast hst
    have : (s : ℤ) * x + (t : ℤ) * y ≤ ((s : ℤ) + t) * y := by nlinarith
    have : ((s : ℤ) + t) * y ≤ (h : ℤ) * ((h : ℤ) + 1) := by nlinarith
    linarith
  have ha_ge : 1 - (h : ℤ) ≤ a := by
    have hh1 := hupper ((h + 1 : ℕ) : ℤ) (hBasis.mem_nsmul (Int.natCast_nonneg _) le_rfl)
    by_contra hlt; push Not at hlt
    have := mul_le_mul_of_nonneg_left (show a + (h : ℤ) + 1 ≤ 1 by omega) (Int.natCast_nonneg h)
    push_cast at hh1; linarith
  exact ⟨by omega, by omega, hy_le, hgcd, ha_ge, hupper⟩

/-- **Sharp quadratic upper bound for three-element integer bases**: if `a < b < c`, `1 ≤ h`,
`h + 1 ≤ N`, and `{a, b, c}` is an `h`-basis for `N`, then with `y = c - a` we have
`N ≤ -y^2 + (h + 3) * y - 2`. -/
theorem triple_isAddBasisOfOrder_le_quadratic {h N : ℕ} (hh : 1 ≤ h) (hN : h + 1 ≤ N)
    {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (hBasis : ({a, b, c} : Finset ℤ).IsAddBasisOfOrder h N) :
    (N : ℤ) ≤ - (c - a) ^ 2 + ((h : ℤ) + 3) * (c - a) - 2 := by
  set x : ℤ := b - a; set y : ℤ := c - a
  obtain ⟨hx1, hxy, hy_le, hgcd, _, _⟩ := triple_basis_structure hh hab hbc (hBasis.mono_nat hN)
  have hy_pos : (0 : ℤ) < y := by omega
  have hmod_step : ∀ n : ℤ, n ∈ h • ({a, b, c} : Finset ℤ) → y ∣ n - ((h : ℤ) * a - x) →
      ∃ s t : ℕ, s + t ≤ h ∧ n = (h : ℤ) * a + s * x + t * y ∧ y - 1 ≤ (s : ℤ) := by
    intro n hn hdvd; obtain ⟨s, t, hst, rfl⟩ := (mem_nsmul_triple_iff h a b c n).mp hn
    have hdvd' : y ∣ ((s : ℤ) + 1) * x := by
      rw [show ((s : ℤ) + 1) * x = ((h : ℤ) * a + s * x + t * y - ((h : ℤ) * a - x)) - t * y
        by ring]
      exact Int.dvd_sub hdvd (dvd_mul_left y (t : ℤ))
    have hdvd_nat : y.natAbs ∣ (s + 1) * x.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd'
      rwa [Int.natAbs_mul, show ((s : ℤ) + 1).natAbs = s + 1 by omega] at this
    have hcop : Nat.Coprime y.natAbs x.natAbs := by rw [Nat.Coprime, Nat.gcd_comm]; exact hgcd
    have := Nat.le_of_dvd (Nat.succ_pos s) (hcop.dvd_of_dvd_mul_right hdvd_nat)
    exact ⟨s, t, hst, rfl, by omega⟩
  set n₃ : ℤ := ((h : ℤ) * a - x) % y
  have hn₃_0 := Int.emod_nonneg ((h : ℤ) * a - x) (ne_of_gt hy_pos)
  have hn₃_lt := Int.emod_lt_of_pos ((h : ℤ) * a - x) hy_pos
  obtain ⟨s₃, t₃, _, hn₃_eq, hs₃⟩ := hmod_step n₃ (hBasis.mem_nsmul hn₃_0 (by omega))
    ⟨-(((h : ℤ) * a - x) / y), by linarith [Int.emod_add_mul_ediv ((h : ℤ) * a - x) y]⟩
  have hn₃_lb : (h : ℤ) * a + (y - 1) * x ≤ n₃ := by
    have := mul_nonneg (Int.natCast_nonneg t₃) (le_of_lt hy_pos); nlinarith
  set n₄ : ℤ := (N : ℤ) - ((N : ℤ) - ((h : ℤ) * a - x)) % y
  have hrem_0 := Int.emod_nonneg ((N : ℤ) - ((h : ℤ) * a - x)) (ne_of_gt hy_pos)
  have hrem_lt := Int.emod_lt_of_pos ((N : ℤ) - ((h : ℤ) * a - x)) hy_pos
  obtain ⟨s₄, t₄, hst₄, hn₄_eq, hs₄⟩ := hmod_step n₄ (hBasis.mem_nsmul (by omega) (by omega))
    ⟨((N : ℤ) - ((h : ℤ) * a - x)) / y,
      by linarith [Int.emod_add_mul_ediv ((N : ℤ) - ((h : ℤ) * a - x)) y]⟩
  have hn₄_ub : n₄ ≤ (h : ℤ) * a + (h : ℤ) * y - (y - 1) * (y - x) := by
    have hst₄Z : (s₄ : ℤ) + (t₄ : ℤ) ≤ (h : ℤ) := by exact_mod_cast hst₄
    have : (t₄ : ℤ) * y ≤ ((h : ℤ) - s₄) * y := by nlinarith
    have : (y - 1) * (y - x) ≤ (s₄ : ℤ) * (y - x) := by nlinarith
    linarith
  have : (N : ℤ) - 2 * y + 2 ≤ n₄ - n₃ := by omega
  have : n₄ - n₃ ≤ (h : ℤ) * y - y ^ 2 + y := by nlinarith
  linarith

private lemma exists_triple_lt_of_card_eq_three {A : Finset ℤ} (hA : A.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ A = {a, b, c} := by
  rw [Finset.card_eq_three] at hA
  rcases hA with ⟨u, v, w, huv, huw, hvw, rfl⟩
  rcases lt_or_gt_of_ne huv with h1 | h1
  · rcases lt_or_gt_of_ne hvw with h2 | h2
    · exact ⟨u, v, w, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne huw with h3 | h3
      · exact ⟨u, w, v, h3, h2, by ext z; simp [or_comm]⟩
      · exact ⟨w, u, v, h3, h1, by ext z; simp [or_left_comm, or_comm]⟩
  · rcases lt_or_gt_of_ne huw with h2 | h2
    · exact ⟨v, u, w, h1, h2, by ext z; simp [or_left_comm]⟩
    · rcases lt_or_gt_of_ne hvw with h3 | h3
      · exact ⟨v, w, u, h3, h2, by ext z; simp [or_left_comm, or_comm]⟩
      · exact ⟨w, v, u, h3, h1, by ext z; simp [or_left_comm, or_comm]⟩

/-- **Universal three-element integer upper bound**: for every `1 ≤ h` and every three-element
subset `A : Finset ℤ`, the basis span satisfies `n_h(A) ≤ ⌊(h^2 + 6 * h + 1) / 4⌋`. -/
theorem addBasisSpan_le_of_card_eq_three {h : ℕ} (hh : 1 ≤ h) {A : Finset ℤ} (hA : A.card = 3) :
    A.addBasisSpan h ≤ (((h ^ 2 + 6 * h + 1) / 4 : ℕ) : WithBot ℕ) := by
  cases hspan : A.addBasisSpan h with
  | bot => exact bot_le
  | coe N =>
    apply WithBot.coe_le_coe.mpr
    simp only [Nat.cast_id]
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have hBasis : A.IsAddBasisOfOrder h N := coe_le_addBasisSpan_iff.mp hspan.ge
    by_cases hN : N ≤ h
    · nlinarith
    · push Not at hN
      obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_triple_lt_of_card_eq_three hA
      have hquad := triple_isAddBasisOfOrder_le_quadratic hh hN hab hbc hBasis
      have h4 : (N : ℤ) * 4 ≤ ((h : ℤ) ^ 2 + 6 * h + 1) := by
        have := sq_nonneg (2 * (c - a) - ((h : ℤ) + 3)); linarith
      exact_mod_cast h4

private lemma exists_superset_card_eq_of_le {A : Finset ℤ} {m : ℕ} (hm : A.card ≤ m) :
    ∃ B : Finset ℤ, A ⊆ B ∧ (∀ b ∈ B, b ∉ A → 0 ≤ b) ∧ B.card = m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact ⟨A, Finset.Subset.rfl, fun _ h hna ↦ absurd h hna, by simp⟩
  | succ d ih =>
    obtain ⟨B, hAB, hBnn, hBcard⟩ := ih (by omega)
    let M : ℕ := B.sup Int.toNat
    set z : ℤ := (M : ℤ) + 1
    have hz_not : z ∉ B := fun hz ↦ by
      have : z.toNat ≤ M := Finset.le_sup (f := Int.toNat) hz; omega
    refine ⟨insert z B, hAB.trans (Finset.subset_insert z B), fun b hb hbA ↦ ?_,
      by rw [Finset.card_insert_of_notMem hz_not, hBcard]; omega⟩
    rcases Finset.mem_insert.mp hb with rfl | hbB
    · omega
    · exact hBnn b hbB hbA

/-- Every finite set `A : Finset ℤ` of cardinality at most `3` satisfies
`n_h(A) ≤ ⌊(h^2 + 6 * h + 1) / 4⌋` for all `1 ≤ h`. -/
theorem addBasisSpan_le_of_card_le_three {h : ℕ} (hh : 1 ≤ h) {A : Finset ℤ} (hA : A.card ≤ 3) :
    A.addBasisSpan h ≤ (((h ^ 2 + 6 * h + 1) / 4 : ℕ) : WithBot ℕ) := by
  obtain ⟨B, hAB, _, hB⟩ := exists_superset_card_eq_of_le hA
  exact (addBasisSpan_mono hAB).trans (addBasisSpan_le_of_card_eq_three hh hB)

end Finset

/-! ### Rohrbach's postage-stamp function `Nat.postageStamp` -/

private lemma range_nat_basis_witness (h k : ℕ) :
    ∃ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.IsAddBasisOfOrder h (h * k) := by
  set A : Finset ℤ := (Finset.range (k + 1)).image (fun i : ℕ ↦ (i : ℤ))
  have hmem : ∀ j : ℕ, j ≤ k → (j : ℤ) ∈ A := fun j hj ↦
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  refine ⟨A,
    fun _ ha ↦ by rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; exact Int.natCast_nonneg i,
    by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range], ?_⟩
  induction h with
  | zero => simp
  | succ h ih =>
    intro x hx; rw [Finset.mem_Icc] at hx; rw [succ_nsmul, Finset.mem_add]
    by_cases hxh : x ≤ (h * k : ℕ)
    · exact ⟨x, ih.mem_nsmul hx.1 hxh, 0, hmem 0 (Nat.zero_le k), add_zero x⟩
    · have hxk : ((h + 1) * k : ℕ) = (h * k : ℕ) + k := by ring
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - (h * k : ℕ))
      exact ⟨(h * k : ℕ), ih.mem_nsmul (Int.natCast_nonneg _) le_rfl, (r : ℤ),
        hmem r (by omega), by omega⟩

namespace Nat

/-- **Rohrbach's postage-stamp number** `n_h(k)`: the greatest natural number `n` such that
`[0, n] ⊆ h • A` for some `(k + 1)`-element set `A : Finset ℤ` of nonnegative integers. -/
noncomputable def postageStamp (h k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.IsAddBasisOfOrder h n}

theorem postageStamp_def (h k : ℕ) :
    postageStamp h k =
      sSup {n : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.IsAddBasisOfOrder h n} :=
  rfl

/-- `Nat.postageStamp h k` is the greatest element of the set of spans realized by nonnegative
`(k + 1)`-element `h`-bases. -/
theorem isGreatest_postageStamp (h k : ℕ) :
    IsGreatest
      {n : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.IsAddBasisOfOrder h n}
      (postageStamp h k) := by
  have hne : {n : ℕ | ∃ A : Finset ℤ,
      (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.IsAddBasisOfOrder h n}.Nonempty :=
    ⟨h * k, range_nat_basis_witness h k⟩
  have hbdd : BddAbove {n : ℕ | ∃ A : Finset ℤ,
      (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.IsAddBasisOfOrder h n} :=
    ⟨(k + 1) ^ h, by rintro n ⟨A, _, hcard, hB⟩; rw [← hcard]; exact le_of_lt hB.lt_card_pow⟩
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hn ↦ le_csSup hbdd hn⟩

theorem le_postageStamp_of_isAddBasisOfOrder {h k n : ℕ} {A : Finset ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcard : A.card = k + 1) (hBasis : A.IsAddBasisOfOrder h n) :
    n ≤ postageStamp h k := (isGreatest_postageStamp h k).2 ⟨A, hA, hcard, hBasis⟩

theorem addBasisSpan_le_postageStamp {h k : ℕ} {A : Finset ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcard : A.card = k + 1) :
    A.addBasisSpan h ≤ (postageStamp h k : WithBot ℕ) := by
  cases hspan : A.addBasisSpan h with
  | bot => exact bot_le
  | coe n =>
    exact WithBot.coe_le_coe.mpr
      (le_postageStamp_of_isAddBasisOfOrder hA hcard (Finset.coe_le_addBasisSpan_iff.mp hspan.ge))

/-- There exists a nonnegative `(k + 1)`-element finite set `A : Finset ℤ` whose basis span
achieves `Nat.postageStamp h k`. -/
theorem exists_addBasisSpan_eq_postageStamp (h k : ℕ) :
    ∃ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧
      A.addBasisSpan h = (postageStamp h k : WithBot ℕ) := by
  obtain ⟨A, hA, hcard, hBasis⟩ := (isGreatest_postageStamp h k).1
  exact ⟨A, hA, hcard, le_antisymm (addBasisSpan_le_postageStamp hA hcard)
    (Finset.coe_le_addBasisSpan_iff.mpr hBasis)⟩

/-- `Nat.postageStamp h k` is the greatest value of `A.addBasisSpan h` over all nonnegative
`(k + 1)`-element finite subsets `A : Finset ℤ`. -/
theorem isGreatest_addBasisSpan_nonneg (h k : ℕ) :
    IsGreatest
      {m : WithBot ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.addBasisSpan h = m}
      (postageStamp h k : WithBot ℕ) :=
  ⟨exists_addBasisSpan_eq_postageStamp h k,
    by rintro _ ⟨A, hA, hcard, rfl⟩; exact addBasisSpan_le_postageStamp hA hcard⟩

theorem mul_le_postageStamp (h k : ℕ) : h * k ≤ postageStamp h k :=
  (isGreatest_postageStamp h k).2 (range_nat_basis_witness h k)

theorem postageStamp_lt_pow (h k : ℕ) : postageStamp h k < (k + 1) ^ h := by
  obtain ⟨A, _, hcard, hBasis⟩ := (isGreatest_postageStamp h k).1
  rw [← hcard]; exact hBasis.lt_card_pow

@[simp]
theorem postageStamp_zero_left (k : ℕ) : postageStamp 0 k = 0 := by
  obtain ⟨A, _, _, hBasis⟩ := (isGreatest_postageStamp 0 k).1
  exact (Finset.isAddBasisOfOrder_zero_order_iff _ A).mp hBasis

@[simp]
theorem postageStamp_zero_right (h : ℕ) : postageStamp h 0 = 0 := by
  obtain ⟨A, hA, hcard, hBasis⟩ := (isGreatest_postageStamp h 0).1
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact (Finset.isAddBasisOfOrder_zero_order_iff _ A).mp hBasis
  · have h0 : (0 : ℤ) ∈ A := (Finset.zero_le_addBasisSpan_iff_of_nonneg hA hh).mp
      (Finset.coe_le_addBasisSpan_iff.mpr (hBasis.mono_nat (Nat.zero_le _)))
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard
    have hy : y = 0 := (Finset.mem_singleton.mp h0).symm
    subst hy
    have hmem := hBasis.mem_nsmul (Int.natCast_nonneg _) le_rfl
    rw [Finset.nsmul_singleton, nsmul_zero, Finset.mem_singleton] at hmem
    exact_mod_cast hmem

@[simp]
theorem postageStamp_one_left (k : ℕ) : postageStamp 1 k = k := by
  refine le_antisymm ?_ (by simpa using mul_le_postageStamp 1 k)
  obtain ⟨A, _, hcard, hBasis⟩ := (isGreatest_postageStamp 1 k).1
  have hlt := hBasis.lt_card_nsmul; rw [one_nsmul, hcard] at hlt; omega

@[simp]
theorem postageStamp_one_right (h : ℕ) : postageStamp h 1 = h := by
  refine le_antisymm ?_ (by simpa using mul_le_postageStamp h 1)
  obtain ⟨A, hA, hcard, hBasis⟩ := (isGreatest_postageStamp h 1).1
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · by_cases h0 : postageStamp h 1 = 0
    · omega
    · have h1 : (1 : WithBot ℕ) ≤ A.addBasisSpan h :=
        (WithBot.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr h0)).trans
          (Finset.coe_le_addBasisSpan_iff.mpr hBasis)
      obtain ⟨h0A, h1A⟩ := (Finset.one_le_addBasisSpan_iff_of_nonneg hA hh).mp h1
      have hsub : ({0, 1} : Finset ℤ) ⊆ A := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hAeq : A = {0, 1, 1} := by
        have := (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm
        simpa using this
      rw [hAeq] at hBasis
      obtain ⟨s, t, hst, heq⟩ := (Finset.mem_nsmul_triple_iff h 0 1 1 _).mp
        (hBasis.mem_nsmul (Int.natCast_nonneg _) le_rfl)
      omega

theorem postageStamp_mono_left {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) (k : ℕ) :
    postageStamp h₁ k ≤ postageStamp h₂ k := by
  rcases Nat.eq_zero_or_pos h₁ with rfl | hh1
  · simp
  · obtain ⟨A, hA, hcard, hBasis⟩ := (isGreatest_postageStamp h₁ k).1
    have h0A : (0 : ℤ) ∈ A := (Finset.zero_le_addBasisSpan_iff_of_nonneg hA hh1).mp
      (Finset.coe_le_addBasisSpan_iff.mpr (hBasis.mono_nat (Nat.zero_le _)))
    exact le_postageStamp_of_isAddBasisOfOrder hA hcard
      (hBasis.trans (Finset.nsmul_subset_nsmul_right h0A hh))

theorem postageStamp_mono_right (h : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    postageStamp h k₁ ≤ postageStamp h k₂ := by
  obtain ⟨A, hA, hcard, hBasis⟩ := (isGreatest_postageStamp h k₁).1
  obtain ⟨B, hAB, hBnn, hBcard⟩ :=
    Finset.exists_superset_card_eq_of_le (A := A) (by omega : A.card ≤ k₂ + 1)
  refine le_postageStamp_of_isAddBasisOfOrder (fun b hb ↦ ?_) hBcard (hBasis.mono_set hAB)
  by_cases hbA : b ∈ A
  · exact hA b hbA
  · exact hBnn b hb hbA

end Nat

/-! ### Extremal bases and Stöhr's 1955 theorem (`k = 2`) -/

private lemma nonneg_and_card_zero_one_triple {c : ℕ} (hc : 2 ≤ c) :
    (∀ a ∈ ({0, 1, (c : ℤ)} : Finset ℤ), 0 ≤ a) ∧ ({0, 1, (c : ℤ)} : Finset ℤ).card = 3 := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  · rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

namespace Finset

/-- A finite set `A : Finset ℤ` is an *extremal additive basis* for `Nat.postageStamp h k` if it
consists of `k + 1` nonnegative integers and achieves basis span `Nat.postageStamp h k`. -/
def IsExtremalAddBasis (h k : ℕ) (A : Finset ℤ) : Prop :=
  (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.addBasisSpan h = (Nat.postageStamp h k : WithBot ℕ)

theorem isExtremalAddBasis_def (h k : ℕ) (A : Finset ℤ) :
    A.IsExtremalAddBasis h k ↔
      (∀ a ∈ A, 0 ≤ a) ∧ A.card = k + 1 ∧ A.addBasisSpan h = (Nat.postageStamp h k : WithBot ℕ) :=
  Iff.rfl

theorem exists_isExtremalAddBasis (h k : ℕ) : ∃ A : Finset ℤ, A.IsExtremalAddBasis h k :=
  Nat.exists_addBasisSpan_eq_postageStamp h k

theorem IsExtremalAddBasis.isAddBasisOfOrder {h k : ℕ} {A : Finset ℤ}
    (hA : A.IsExtremalAddBasis h k) : A.IsAddBasisOfOrder h (Nat.postageStamp h k) :=
  coe_le_addBasisSpan_iff.mp hA.2.2.ge

end Finset

private lemma quad_div_even (m : ℕ) : ((m + m) ^ 2 + 6 * (m + m) + 1) / 4 = m ^ 2 + 3 * m := by
  have : (m + m) ^ 2 + 6 * (m + m) + 1 = 4 * (m ^ 2 + 3 * m) + 1 := by ring
  omega

private lemma quad_div_odd (m : ℕ) :
    ((2 * m + 1) ^ 2 + 6 * (2 * m + 1) + 1) / 4 = m ^ 2 + 4 * m + 2 := by
  have : (2 * m + 1) ^ 2 + 6 * (2 * m + 1) + 1 = 4 * (m ^ 2 + 4 * m + 2) := by ring
  omega

namespace Nat

/-- **Stöhr's theorem (1955) for `k = 2`**: for every positive integer `h`,
`Nat.postageStamp h 2 = (h ^ 2 + 6 * h + 1) / 4`. -/
theorem postageStamp_two {h : ℕ} (hh : 1 ≤ h) :
    postageStamp h 2 = (h ^ 2 + 6 * h + 1) / 4 := by
  apply le_antisymm
  · obtain ⟨A, _, hcard, hBasis⟩ := (isGreatest_postageStamp h 2).1
    exact WithBot.coe_le_coe.mp ((Finset.coe_le_addBasisSpan_iff.mpr hBasis).trans
      (Finset.addBasisSpan_le_of_card_eq_three hh hcard))
  · set c : ℕ := (h + 3) / 2
    obtain ⟨hnn, hcard⟩ := nonneg_and_card_zero_one_triple (c := c) (by omega)
    have hspan := Finset.addBasisSpan_zero_one_triple (h := h) (c := c) (by omega) (by omega)
    have hval : c * (h + 3 - c) - 2 = (h ^ 2 + 6 * h + 1) / 4 := by
      rcases Nat.even_or_odd h with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [quad_div_even, show m + m + 3 - c = m + 2 by omega, show c = m + 1 by omega]
        have : (m + 1) * (m + 2) = m ^ 2 + 3 * m + 2 := by ring
        omega
      · rw [quad_div_odd, show 2 * m + 1 + 3 - c = m + 2 by omega, show c = m + 2 by omega]
        have : (m + 2) * (m + 2) = m ^ 2 + 4 * m + 2 + 2 := by ring
        omega
    rw [hval] at hspan
    have hle := addBasisSpan_le_postageStamp (h := h) hnn hcard
    rw [hspan] at hle; exact WithBot.coe_le_coe.mp hle

end Nat

namespace Finset

/-- Every extremal basis `A` for `Nat.postageStamp h 2` (`1 ≤ h`) has the form `{0, 1, c}` for
some integer `c > 1`. -/
theorem exists_triple_eq_of_isExtremalAddBasis_two {h : ℕ} (hh : 1 ≤ h) {A : Finset ℤ}
    (hA : A.IsExtremalAddBasis h 2) : ∃ c : ℕ, 1 < c ∧ A = {0, 1, (c : ℤ)} := by
  obtain ⟨hnn, hcard, hspan⟩ := hA
  have h1 : (1 : WithBot ℕ) ≤ A.addBasisSpan h := by
    rw [hspan, Nat.postageStamp_two hh]
    exact WithBot.coe_le_coe.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by nlinarith))
  obtain ⟨h0A, h1A⟩ := (one_le_addBasisSpan_iff_of_nonneg hnn hh).mp h1
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_triple_lt_of_card_eq_three hcard
  have ha0 : 0 ≤ a := hnn a (by simp)
  have ha_eq : a = 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at h0A; omega
  subst ha_eq
  have hb_eq : b = 1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at h1A; omega
  subst hb_eq
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c)
  exact ⟨m, by omega, rfl⟩

private lemma isExtremalAddBasis_zero_one_triple {h c : ℕ} (hh : 1 ≤ h)
    (hc2 : 2 ≤ c) (hch : c ≤ h + 1) (hval : c * (h + 3 - c) - 2 = (h ^ 2 + 6 * h + 1) / 4) :
    ({0, 1, (c : ℤ)} : Finset ℤ).IsExtremalAddBasis h 2 := by
  obtain ⟨hnn, hcard⟩ := nonneg_and_card_zero_one_triple hc2
  exact ⟨hnn, hcard, by rw [Nat.postageStamp_two hh, addBasisSpan_zero_one_triple hc2 hch, hval]⟩

/-- **Stöhr's extremal-basis classification (odd `h`)**: for every odd `h ≥ 1`, the unique
extremal basis for `Nat.postageStamp h 2` is `{0, 1, (h + 3) / 2}`. -/
theorem isExtremalAddBasis_two_iff_odd {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) (A : Finset ℤ) :
    A.IsExtremalAddBasis h 2 ↔ A = {0, 1, (((h + 3) / 2 : ℕ) : ℤ)} := by
  obtain ⟨m, rfl⟩ := hodd
  have hc_eq : (2 * m + 1 + 3) / 2 = m + 2 := by omega
  constructor
  · intro hA
    obtain ⟨c, hc1, rfl⟩ := exists_triple_eq_of_isExtremalAddBasis_two hh hA
    have hBasis := hA.isAddBasisOfOrder
    rw [Nat.postageStamp_two hh, quad_div_odd] at hBasis
    have hquad := triple_isAddBasisOfOrder_le_quadratic hh (by nlinarith)
      (by omega : (0 : ℤ) < 1) (by omega : (1 : ℤ) < c) hBasis
    have hsq : ((c : ℤ) - ((m : ℤ) + 2)) ^ 2 ≤ 0 := by push_cast at hquad ⊢; linarith
    have : (c : ℤ) = (m : ℤ) + 2 := by nlinarith
    rw [show c = (2 * m + 1 + 3) / 2 by omega]
  · rintro rfl
    refine isExtremalAddBasis_zero_one_triple hh (by omega) (by omega) ?_
    rw [quad_div_odd, hc_eq, show 2 * m + 1 + 3 - (m + 2) = m + 2 by omega]
    have : (m + 2) * (m + 2) = m ^ 2 + 4 * m + 2 + 2 := by ring
    omega

/-- **Stöhr's extremal-basis classification (even `h`)**: for every positive even `h`, the
extremal bases for `Nat.postageStamp h 2` are precisely `{0, 1, h / 2 + 1}` and
`{0, 1, h / 2 + 2}`. -/
theorem isExtremalAddBasis_two_iff_even {h : ℕ} (hh : 1 ≤ h) (heven : Even h) (A : Finset ℤ) :
    A.IsExtremalAddBasis h 2 ↔
      A = {0, 1, ((h / 2 + 1 : ℕ) : ℤ)} ∨ A = {0, 1, ((h / 2 + 2 : ℕ) : ℤ)} := by
  obtain ⟨m, rfl⟩ := heven
  have hdiv2 : (m + m) / 2 = m := by omega
  constructor
  · intro hA
    obtain ⟨c, hc1, rfl⟩ := exists_triple_eq_of_isExtremalAddBasis_two hh hA
    have hBasis := hA.isAddBasisOfOrder
    rw [Nat.postageStamp_two hh, quad_div_even] at hBasis
    have hquad := triple_isAddBasisOfOrder_le_quadratic hh (by nlinarith)
      (by omega : (0 : ℤ) < 1) (by omega : (1 : ℤ) < c) hBasis
    have hsq : (2 * (c : ℤ) - (2 * (m : ℤ) + 3)) ^ 2 ≤ 1 := by push_cast at hquad ⊢; linarith
    have : -1 ≤ 2 * (c : ℤ) - (2 * (m : ℤ) + 3) := by nlinarith
    have : 2 * (c : ℤ) - (2 * (m : ℤ) + 3) ≤ 1 := by nlinarith
    rcases (show c = m + 1 ∨ c = m + 2 by omega) with rfl | rfl
    · left; rw [hdiv2]
    · right; rw [hdiv2]
  · rintro (rfl | rfl)
    · refine isExtremalAddBasis_zero_one_triple hh (by omega) (by omega) ?_
      rw [quad_div_even, hdiv2, show m + m + 3 - (m + 1) = m + 2 by omega]
      have : (m + 1) * (m + 2) = m ^ 2 + 3 * m + 2 := by ring
      omega
    · refine isExtremalAddBasis_zero_one_triple hh (by omega) (by omega) ?_
      rw [quad_div_even, hdiv2, show m + m + 3 - (m + 2) = m + 1 by omega]
      have : (m + 2) * (m + 1) = m ^ 2 + 3 * m + 2 := by ring
      omega

/-- The two extremal bases for even `h` are always distinct. -/
theorem even_extremalAddBasis_two_ne (h : ℕ) :
    ({0, 1, ((h / 2 + 1 : ℕ) : ℤ)} : Finset ℤ) ≠ {0, 1, ((h / 2 + 2 : ℕ) : ℤ)} := by
  intro heq
  have hmem : ((h / 2 + 2 : ℕ) : ℤ) ∈ ({0, 1, ((h / 2 + 1 : ℕ) : ℤ)} : Finset ℤ) := by
    rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega

/-! ### Concrete small-value witnesses and non-vacuity examples -/

/-- Concrete values of `Nat.postageStamp h 2` for `h = 1, 2, 3, 4`. -/
theorem postageStamp_two_small_values :
    Nat.postageStamp 1 2 = 2 ∧ Nat.postageStamp 2 2 = 4 ∧
      Nat.postageStamp 3 2 = 7 ∧ Nat.postageStamp 4 2 = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [Nat.postageStamp_two (by omega)]; rfl)

/-- Non-vacuity and non-tautology witness: `{0, 1, 3}` is an extremal `4`-basis for `k = 2`,
whereas `{0, 1, 2}` is not extremal and `{1, 2}` is not even a `2`-basis for `0`. -/
theorem postageStamp_nonvacuity_witness :
    ({0, 1, 3} : Finset ℤ).IsExtremalAddBasis 4 2 ∧
      ¬ ({0, 1, 2} : Finset ℤ).IsExtremalAddBasis 4 2 ∧
      ¬ ({1, 2} : Finset ℤ).IsAddBasisOfOrder 2 0 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [isExtremalAddBasis_two_iff_even (by omega) ⟨2, rfl⟩]; left; norm_num
  · rw [isExtremalAddBasis_two_iff_even (by omega) ⟨2, rfl⟩]
    rintro (h | h)
    · exact absurd (show (3 : ℤ) ∈ ({0, 1, 2} : Finset ℤ) by rw [h]; decide) (by decide)
    · exact absurd (show (4 : ℤ) ∈ ({0, 1, 2} : Finset ℤ) by rw [h]; decide) (by decide)

end Finset
