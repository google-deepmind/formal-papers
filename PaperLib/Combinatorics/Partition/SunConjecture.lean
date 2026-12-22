module

public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.Nat.Prime.Basic

/-!
# Unitless Partitions, Strict Growth, and Sun's Perfect-Power Conjecture

This module develops the enumerative combinatorics and formal generating series of unitless
partitions (integer partitions with no parts of size `1`), establishes the first-difference
identity and strict monotonicity of Euler's partition function `p(n)` on `Set.Ici 1` together with
a telescoping largest-part power series identity for `p(n) - 1`, and formulates Zhi-Wei Sun's open
perfect-power and squarefree-power conjectures for `p(n)`:

- **Unitless partitions (`unitless`, `unitlessCount`)**:
  A partition `p : n.Partition` is unitless when every part has size at least `2`
  (`mem_unitless_iff`), equivalently `1 ∉ p.parts` (`mem_unitless_iff_one_notMem`). Their count
  `unitlessCount n` satisfies `unitlessCount 0 = 1`, `unitlessCount 1 = 0`, and
  `1 ≤ unitlessCount n` for all `n ≥ 2` (`one_le_unitlessCount`).
- **First-difference identity, strict monotonicity, and cumulative sums**:
  Splitting `(n + 1).Partition` according to whether `1` occurs as a part yields
  `p(n + 1) = p(n) + unitlessCount (n + 1)` (`card_partition_succ_eq_add_unitlessCount`) and
  `unitlessCount (n + 1) = p(n + 1) - p(n)` (`unitlessCount_succ_eq_sub`). Consequently,
  `1 ≤ p(n)` (`one_le_card_partition`), `n ≤ p(n)` (`le_card_partition`), `p` is strictly
  increasing on `{n | 1 ≤ n}` (`strictMonoOn_card_partition`,
  `card_partition_lt_card_partition_iff`, `card_partition_le_card_partition_iff`), and summing
  `unitlessCount` over `[1, n]` recovers `p(n) - 1` (`one_add_sum_Icc_unitlessCount`,
  `sum_Icc_unitlessCount_eq_card_partition_sub_one`), yielding exact small-`n` evaluations up to
  `n = 10` (`unitlessCount_values_le_ten`).
- **Unitless generating series and largest-part telescoping series**:
  The formal power series `unitlessSeries R` satisfies
  `(1 - X) * partitionSeries R = unitlessSeries R` (`one_sub_X_mul_partitionSeries`), admits
  Euler's infinite product `∏' i : ℕ, ∑' j : ℕ, X ^ ((i + 2) * j)` (`hasProd_unitlessSeries`,
  `unitlessSeries_eq_tprod`), and connects to the largest-part telescoping series
  `∑' i : ℕ, X ^ (i + 2) * ∏ j ∈ range (i + 2), (1 - X ^ (j + 1))⁻¹` converging in
  `PowerSeries.WithPiTopology` to `∑_{n ≥ 0} (p(n) - 1) X^n`
  (`hasSum_X_pow_mul_prod_invOfUnit_card_partition_sub_one`).
- **Zhi-Wei Sun's perfect-power conjecture (`SunPowerConjectureAt`, `SunSquareConjecture`,
  `SunPowerConjecture`)**:
  Canonical `Prop` predicates for Zhi-Wei Sun's conjecture (2013/2021) that `p(n)` is never a
  perfect `k`-th power (`k ≥ 2`) for any `n > 1` (and the `k = 2` case independently posed by
  Tewodros Amdeberhan, 2017), together with natural-number and `IsSquare` reformulations,
  exponent-divisibility and prime-exponent reductions, and boundary sharpness at `k = 1` and
  `n ∈ {0, 1}`.

## Main declarations

- `Nat.Partition.unitless`, `Nat.Partition.mem_unitless_iff`,
  `Nat.Partition.mem_unitless_iff_one_notMem`, `Nat.Partition.unitlessCount`,
  `Nat.Partition.unitlessCount_zero`, `Nat.Partition.unitlessCount_one`,
  `Nat.Partition.one_le_unitlessCount`:
  unitless partitions and their basic cardinality properties.
- `Nat.Partition.card_partition_succ_eq_add_unitlessCount`,
  `Nat.Partition.unitlessCount_succ_eq_sub`, `Nat.Partition.one_le_card_partition`,
  `Nat.Partition.le_card_partition`, `Nat.Partition.strictMonoOn_card_partition`,
  `Nat.Partition.card_partition_lt_card_partition_iff`,
  `Nat.Partition.card_partition_le_card_partition_iff`,
  `Nat.Partition.one_add_sum_Icc_unitlessCount`,
  `Nat.Partition.sum_Icc_unitlessCount_eq_card_partition_sub_one`,
  `Nat.Partition.unitlessCount_values_le_ten`:
  first-difference recurrence, strict growth on `Set.Ici 1`, cumulative identity, and exact
  evaluations for `2 ≤ n ≤ 10`.
- `Nat.Partition.unitlessSeries`, `Nat.Partition.one_sub_X_mul_partitionSeries`,
  `Nat.Partition.partitionSeries_mul_one_sub_X`, `Nat.Partition.hasProd_unitlessSeries`,
  `Nat.Partition.unitlessSeries_eq_tprod`,
  `Nat.Partition.hasSum_X_pow_mul_prod_invOfUnit_card_partition_sub_one`:
  formal power series and infinite product/series identities.
- `Nat.Partition.SunPowerConjectureAt`, `Nat.Partition.sunPowerConjectureAt_iff_nat`,
  `Nat.Partition.sunPowerConjectureAt_zero`, `Nat.Partition.SunPowerConjectureAt.of_dvd`,
  `Nat.Partition.SunSquareConjecture`, `Nat.Partition.sunSquareConjecture_iff_not_isSquare`,
  `Nat.Partition.SunSquareConjecture.sunPowerConjectureAt_of_even`,
  `Nat.Partition.SunPowerConjecture`, `Nat.Partition.sunPowerConjecture_iff_forall_gt_one`,
  `Nat.Partition.sunPowerConjecture_iff_forall_prime`,
  `Nat.Partition.SunPowerConjecture.sunSquareConjecture`,
  `Nat.Partition.not_sunPowerConjectureAt_one`, `Nat.Partition.card_partition_zero_eq_one_pow`,
  `Nat.Partition.card_partition_one_eq_one_pow`:
  Sun's perfect-power conjecture predicates, reductions, and boundary sharpness.

## References

* Mircea Merca, Ken Ono, Wei-Lun Tsai, *Do perfect powers repel partition numbers?*,
  arXiv:2501.03754 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### 1. Unitless Partitions and Basic Cardinality Bounds -/

/-- The finite set of unitless partitions of `n`, i.e., partitions of `n` in which every part has
size at least `2` (OEIS A002865). -/
def unitless (n : ℕ) : Finset n.Partition :=
  restricted n (2 ≤ ·)

/-- Definitional unfolding of `Nat.Partition.unitless`. -/
theorem unitless_def (n : ℕ) :
    unitless n = restricted n (2 ≤ ·) :=
  rfl

/-- A partition `p : n.Partition` belongs to `unitless n` if and only if every part of `p` is at
least `2`. -/
@[simp, grind =]
theorem mem_unitless_iff {n : ℕ} {p : n.Partition} :
    p ∈ unitless n ↔ ∀ a ∈ p.parts, 2 ≤ a := by
  simp [unitless_def, restricted]

/-- Since every part of a partition is positive, `p : n.Partition` is unitless if and only if
`1 ∉ p.parts`. -/
theorem mem_unitless_iff_one_notMem {n : ℕ} {p : n.Partition} :
    p ∈ unitless n ↔ 1 ∉ p.parts := by
  rw [mem_unitless_iff]
  constructor
  · intro hp h1
    have h2 := hp 1 h1
    omega
  · intro h1 a ha
    have hpos := p.parts_pos ha
    have hne : a ≠ 1 := fun h ↦ h1 (h ▸ ha)
    omega

/-- The number `p_1(n)` of unitless partitions of `n` (partitions of `n` with no parts equal to
`1`, OEIS A002865). -/
def unitlessCount (n : ℕ) : ℕ :=
  #(unitless n)

/-- Definitional unfolding of `Nat.Partition.unitlessCount`. -/
theorem unitlessCount_def (n : ℕ) :
    unitlessCount n = #(unitless n) :=
  rfl

/-- The empty partition is the unique unitless partition of `0`, so `unitlessCount 0 = 1`. -/
@[simp]
theorem unitlessCount_zero : unitlessCount 0 = 1 := by
  have huniv : unitless 0 = Finset.univ := by
    ext p
    simp only [mem_unitless_iff, Finset.mem_univ, partition_zero_parts p,
      Multiset.notMem_zero, IsEmpty.forall_iff, implies_true]
  rw [unitlessCount_def, huniv, Finset.card_univ, Fintype.card_unique]

/-- No partition of `1` avoids the part `1`, so `unitlessCount 1 = 0`. -/
@[simp]
theorem unitlessCount_one : unitlessCount 1 = 0 := by
  rw [unitlessCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p
  rw [mem_unitless_iff_one_notMem, partition_one_parts p]
  simp

/-- For every `n ≥ 2`, the single-part partition `indiscrete n` is unitless, witnessing
`1 ≤ unitlessCount n`. -/
theorem one_le_unitlessCount {n : ℕ} (hn : 2 ≤ n) : 1 ≤ unitlessCount n := by
  rw [unitlessCount_def, Finset.one_le_card]
  refine ⟨indiscrete n, ?_⟩
  rw [mem_unitless_iff, indiscrete_parts (by omega)]
  intro a ha
  simp only [Multiset.mem_singleton] at ha
  omega

/-! ### 2. First-Difference Identity, Strict Monotonicity, and Cumulative Sum -/

/-- **First-difference partition identity**: for every `n : ℕ`, splitting partitions of `n + 1`
according to whether `1` occurs as a part yields `p(n + 1) = p(n) + unitlessCount (n + 1)`. -/
theorem card_partition_succ_eq_add_unitlessCount (n : ℕ) :
    Fintype.card (n + 1).Partition = Fintype.card n.Partition + unitlessCount (n + 1) := by
  rw [← Finset.card_univ (α := (n + 1).Partition),
    ← Finset.card_filter_add_card_filter_not (fun p : (n + 1).Partition ↦ 1 ∈ p.parts)]
  congr 1
  · rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (partitionWithPartEquiv (le_refl 1) (Nat.le_add_left 1 n))).trans
      (by simp)
  · rw [unitlessCount_def]
    congr 1
    ext p
    rw [Finset.mem_filter, mem_unitless_iff_one_notMem]
    simp

/-- For every `n : ℕ`, the unitless partition count `unitlessCount (n + 1)` equals the first
difference `p(n + 1) - p(n)`. -/
theorem unitlessCount_succ_eq_sub (n : ℕ) :
    unitlessCount (n + 1) = Fintype.card (n + 1).Partition - Fintype.card n.Partition := by
  rw [card_partition_succ_eq_add_unitlessCount, Nat.add_sub_cancel_left]

/-- Every natural number `n` has at least one partition (`1 ≤ p(n)`). -/
theorem one_le_card_partition (n : ℕ) : 1 ≤ Fintype.card n.Partition :=
  Fintype.card_pos_iff.mpr ⟨indiscrete n⟩

/-- Linear lower bound `n ≤ p(n)` for every `n : ℕ`. -/
theorem le_card_partition (n : ℕ) : n ≤ Fintype.card n.Partition := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hpos : 1 ≤ unitlessCount (k + 1) := one_le_unitlessCount (by omega)
      have hrec := card_partition_succ_eq_add_unitlessCount k
      omega

/-- Euler's partition function `n ↦ p(n)` is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictMonoOn_card_partition :
    StrictMonoOn (fun n : ℕ ↦ Fintype.card n.Partition) (Set.Ici 1) := by
  refine strictMonoOn_of_lt_add_one Set.ordConnected_Ici fun m _ hm _ ↦ ?_
  rw [Set.mem_Ici] at hm
  rw [card_partition_succ_eq_add_unitlessCount]
  have hpos : 1 ≤ unitlessCount (m + 1) := one_le_unitlessCount (by omega)
  omega

/-- For `1 ≤ m`, `p(m) < p(n)` holds if and only if `m < n`. -/
theorem card_partition_lt_card_partition_iff {m n : ℕ} (hm : 1 ≤ m) :
    Fintype.card m.Partition < Fintype.card n.Partition ↔ m < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := one_le_card_partition m
    simp only [Fintype.card_unique, not_lt_zero, iff_false, not_lt]
    exact h1
  · exact strictMonoOn_card_partition.lt_iff_lt hm (Set.mem_Ici.mpr hn)

/-- For `1 ≤ m` and `1 ≤ n`, `p(m) ≤ p(n)` holds if and only if `m ≤ n`. -/
theorem card_partition_le_card_partition_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fintype.card m.Partition ≤ Fintype.card n.Partition ↔ m ≤ n :=
  strictMonoOn_card_partition.le_iff_le hm hn

/-- Telescoping cumulative sum: `1 + ∑_{j = 1}^n unitlessCount j = p(n)` for every `n : ℕ`. -/
theorem one_add_sum_Icc_unitlessCount (n : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 n, unitlessCount j = Fintype.card n.Partition := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ← add_assoc, ih,
      card_partition_succ_eq_add_unitlessCount]

/-- Cumulative sum identity: `∑_{j = 1}^n unitlessCount j = p(n) - 1` for every `n : ℕ`. -/
theorem sum_Icc_unitlessCount_eq_card_partition_sub_one (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, unitlessCount j = Fintype.card n.Partition - 1 := by
  rw [← one_add_sum_Icc_unitlessCount n, Nat.add_sub_cancel_left]

private lemma pentagonal_small_values :
    pentagonal 1 = 1 ∧ pentagonal (-1) = 2 ∧ pentagonal 2 = 5 ∧ pentagonal (-2) = 7 := by
  simp only [pentagonal_def]
  decide

private lemma filter_pentagonal_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {1, -1} := by
  obtain ⟨hp1, hpm1, _, _⟩ := pentagonal_small_values
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hk0, hkp⟩
    have h2 := two_mul_natCast_pentagonal k
    have hle : k * (3 * k - 1) ≤ 2 * (n : ℤ) := by
      rw [← h2]
      exact_mod_cast Nat.mul_le_mul_left 2 hkp
    have hn4' : (n : ℤ) ≤ 4 := by exact_mod_cast hn4
    have hbound : -1 ≤ k ∧ k ≤ 1 := by
      constructor <;> by_contra! hlt <;> nlinarith
    omega
  · rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by decide, by omega⟩

private lemma filter_pentagonal_five_six {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≤ 6) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {1, -1, 2} := by
  obtain ⟨hp1, hpm1, hp2, _⟩ := pentagonal_small_values
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hk0, hkp⟩
    have h2 := two_mul_natCast_pentagonal k
    have hle : k * (3 * k - 1) ≤ 2 * (n : ℤ) := by
      rw [← h2]
      exact_mod_cast Nat.mul_le_mul_left 2 hkp
    have hn6' : (n : ℤ) ≤ 6 := by exact_mod_cast hn6
    have hbound : -1 ≤ k ∧ k ≤ 2 := by
      constructor <;> by_contra! hlt <;> nlinarith
    omega
  · rintro (rfl | rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by decide, by omega⟩

private lemma filter_pentagonal_seven_ten {n : ℕ} (hn7 : 7 ≤ n) (hn10 : n ≤ 10) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {1, -1, 2, -2} := by
  obtain ⟨hp1, hpm1, hp2, hpm2⟩ := pentagonal_small_values
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hk0, hkp⟩
    have h2 := two_mul_natCast_pentagonal k
    have hle : k * (3 * k - 1) ≤ 2 * (n : ℤ) := by
      rw [← h2]
      exact_mod_cast Nat.mul_le_mul_left 2 hkp
    have hn10' : (n : ℤ) ≤ 10 := by exact_mod_cast hn10
    have hbound : -2 ≤ k ∧ k ≤ 2 := by
      constructor <;> by_contra! hlt <;> nlinarith
    omega
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by decide, by omega⟩

private lemma card_partition_values_le_ten :
    Fintype.card (0 : ℕ).Partition = 1 ∧
    Fintype.card (1 : ℕ).Partition = 1 ∧
    Fintype.card (2 : ℕ).Partition = 2 ∧
    Fintype.card (3 : ℕ).Partition = 3 ∧
    Fintype.card (4 : ℕ).Partition = 5 ∧
    Fintype.card (5 : ℕ).Partition = 7 ∧
    Fintype.card (6 : ℕ).Partition = 11 ∧
    Fintype.card (7 : ℕ).Partition = 15 ∧
    Fintype.card (8 : ℕ).Partition = 22 ∧
    Fintype.card (9 : ℕ).Partition = 30 ∧
    Fintype.card (10 : ℕ).Partition = 42 := by
  have h0 : Fintype.card (0 : ℕ).Partition = 1 := Fintype.card_unique
  have h1 : Fintype.card (1 : ℕ).Partition = 1 := Fintype.card_unique
  obtain ⟨hp1, hpm1, hp2, hpm2⟩ := pentagonal_small_values
  have hsign : ((1 : ℤ).negOnePow : ℤ) = -1 ∧ ((-1 : ℤ).negOnePow : ℤ) = -1 ∧
      ((2 : ℤ).negOnePow : ℤ) = 1 ∧ ((-2 : ℤ).negOnePow : ℤ) = 1 := by
    simp only [Int.negOnePow_def]
    decide
  obtain ⟨hs1, hsm1, hs2, hsm2⟩ := hsign
  have hsum2 : ∀ f : ℤ → ℤ, ∑ k ∈ ({1, -1} : Finset ℤ), f k = f 1 + f (-1) := by
    intro f
    rw [Finset.sum_pair (by decide)]
  have hsum3 : ∀ f : ℤ → ℤ, ∑ k ∈ ({1, -1, 2} : Finset ℤ), f k = f 1 + f (-1) + f 2 := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  have hsum4 : ∀ f : ℤ → ℤ,
      ∑ k ∈ ({1, -1, 2, -2} : Finset ℤ), f k = f 1 + f (-1) + f 2 + f (-2) := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    ring
  have h2 : Fintype.card (2 : ℕ).Partition = 2 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 2) (by decide)
    rw [filter_pentagonal_le_four (by decide) (by decide), hsum2, hp1, hpm1, hs1, hsm1] at h
    norm_num only at h
    rw [h0, h1] at h
    norm_num only at h
    exact_mod_cast h
  have h3 : Fintype.card (3 : ℕ).Partition = 3 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 3) (by decide)
    rw [filter_pentagonal_le_four (by decide) (by decide), hsum2, hp1, hpm1, hs1, hsm1] at h
    norm_num only at h
    rw [h1, h2] at h
    norm_num only at h
    exact_mod_cast h
  have h4 : Fintype.card (4 : ℕ).Partition = 5 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 4) (by decide)
    rw [filter_pentagonal_le_four (by decide) (by decide), hsum2, hp1, hpm1, hs1, hsm1] at h
    norm_num only at h
    rw [h2, h3] at h
    norm_num only at h
    exact_mod_cast h
  have h5 : Fintype.card (5 : ℕ).Partition = 7 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 5) (by decide)
    rw [filter_pentagonal_five_six (by decide) (by decide), hsum3, hp1, hpm1, hp2, hs1, hsm1,
      hs2] at h
    norm_num only at h
    rw [h0, h3, h4] at h
    norm_num only at h
    exact_mod_cast h
  have h6 : Fintype.card (6 : ℕ).Partition = 11 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 6) (by decide)
    rw [filter_pentagonal_five_six (by decide) (by decide), hsum3, hp1, hpm1, hp2, hs1, hsm1,
      hs2] at h
    norm_num only at h
    rw [h1, h4, h5] at h
    norm_num only at h
    exact_mod_cast h
  have h7 : Fintype.card (7 : ℕ).Partition = 15 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 7) (by decide)
    rw [filter_pentagonal_seven_ten (by decide) (by decide), hsum4, hp1, hpm1, hp2, hpm2,
      hs1, hsm1, hs2, hsm2] at h
    norm_num only at h
    rw [h0, h2, h5, h6] at h
    norm_num only at h
    exact_mod_cast h
  have h8 : Fintype.card (8 : ℕ).Partition = 22 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 8) (by decide)
    rw [filter_pentagonal_seven_ten (by decide) (by decide), hsum4, hp1, hpm1, hp2, hpm2,
      hs1, hsm1, hs2, hsm2] at h
    norm_num only at h
    rw [h1, h3, h6, h7] at h
    norm_num only at h
    exact_mod_cast h
  have h9 : Fintype.card (9 : ℕ).Partition = 30 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 9) (by decide)
    rw [filter_pentagonal_seven_ten (by decide) (by decide), hsum4, hp1, hpm1, hp2, hpm2,
      hs1, hsm1, hs2, hsm2] at h
    norm_num only at h
    rw [h2, h4, h7, h8] at h
    norm_num only at h
    exact_mod_cast h
  have h10 : Fintype.card (10 : ℕ).Partition = 42 := by
    have h := card_partition_eq_sum_neg_negOnePow (n := 10) (by decide)
    rw [filter_pentagonal_seven_ten (by decide) (by decide), hsum4, hp1, hpm1, hp2, hpm2,
      hs1, hsm1, hs2, hsm2] at h
    norm_num only at h
    rw [h3, h5, h8, h9] at h
    norm_num only at h
    exact_mod_cast h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Exact evaluations of the unitless partition numbers `unitlessCount n` for `2 ≤ n ≤ 10`:
`1, 1, 2, 2, 4, 4, 7, 8, 12` (OEIS A002865). -/
theorem unitlessCount_values_le_ten :
    unitlessCount 2 = 1 ∧
    unitlessCount 3 = 1 ∧
    unitlessCount 4 = 2 ∧
    unitlessCount 5 = 2 ∧
    unitlessCount 6 = 4 ∧
    unitlessCount 7 = 4 ∧
    unitlessCount 8 = 7 ∧
    unitlessCount 9 = 8 ∧
    unitlessCount 10 = 12 := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := card_partition_values_le_ten
  simp only [unitlessCount_succ_eq_sub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  decide

/-! ### 3. Generating Series and Largest-Part Telescoping Identity -/

/-- Ordinary generating formal power series
$\sum_{n=0}^{\infty} p_1(n) X^n \in R\llbracket X \rrbracket$
of the unitless partition numbers `unitlessCount n`. -/
noncomputable def unitlessSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (unitlessCount n : R)

/-- Definitional unfolding of `Nat.Partition.unitlessSeries`. -/
theorem unitlessSeries_def (R : Type*) [Semiring R] :
    unitlessSeries R = PowerSeries.mk fun n ↦ (unitlessCount n : R) :=
  rfl

/-- The `n`-th coefficient of `unitlessSeries R` is `(unitlessCount n : R)`. -/
@[simp, grind =]
theorem coeff_unitlessSeries (R : Type*) [Semiring R] (n : ℕ) :
    (unitlessSeries R).coeff n = (unitlessCount n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant term of `unitlessSeries R` is `1`. -/
@[simp]
theorem constantCoeff_unitlessSeries (R : Type*) [Semiring R] :
    (unitlessSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_unitlessSeries, unitlessCount_zero,
    Nat.cast_one]

/-- Applying a semiring homomorphism `φ : R →+* S` coefficientwise maps `unitlessSeries R` to
`unitlessSeries S`. -/
@[simp]
theorem map_unitlessSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (unitlessSeries R) = unitlessSeries S := by
  ext n
  simp

/-- Over any commutative ring `R`, multiplying `partitionSeries R` by `1 - X` extracts the
first differences and yields `unitlessSeries R`. -/
theorem one_sub_X_mul_partitionSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) * partitionSeries R = unitlessSeries R := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_partitionSeries, coeff_unitlessSeries]
  rcases n with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, coeff_partitionSeries,
      card_partition_succ_eq_add_unitlessCount]
    push_cast
    ring

/-- Commuted form of `one_sub_X_mul_partitionSeries`:
`partitionSeries R * (1 - X) = unitlessSeries R` over any commutative ring `R`. -/
theorem partitionSeries_mul_one_sub_X (R : Type*) [CommRing R] :
    partitionSeries R * (1 - PowerSeries.X) = unitlessSeries R := by
  rw [mul_comm, one_sub_X_mul_partitionSeries]

/-- **Euler's infinite product for unitless partitions**: in the coefficientwise topology on
`R⟦X⟧` over any Hausdorff topological commutative semiring `R`, `unitlessSeries R` is the infinite
product $\prod_{i=0}^{\infty} \sum_{j=0}^{\infty} X^{(i + 2) j}$. -/
theorem hasProd_unitlessSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] :
    HasProd (fun i : ℕ ↦ ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 2) * j))
      (unitlessSeries R) := by
  let g : ℕ → R⟦X⟧ :=
    fun k ↦ if 2 ≤ k + 1 then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((k + 1) * j) else 1
  have hrest : HasProd g (unitlessSeries R) := by
    simpa only [g, unitlessSeries_def, unitlessCount_def, unitless_def] using
      hasProd_powerSeriesMk_card_restricted R (2 ≤ ·)
  have hinj : Function.Injective (fun i : ℕ ↦ i + 1) := Nat.succ_injective
  have hg_zero : ∀ k : ℕ, k ∉ Set.range (fun i : ℕ ↦ i + 1) → g k = 1 := by
    intro k hk
    rcases k with _ | k'
    · simp [g]
    · exact (hk ⟨k', rfl⟩).elim
  rw [← hinj.hasProd_iff hg_zero] at hrest
  refine hrest.congr_fun fun i ↦ ?_
  simp [g, Function.comp_apply]

/-- Equality form of Euler's infinite product for `Nat.Partition.unitlessSeries`. -/
theorem unitlessSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] :
    unitlessSeries R = ∏' i : ℕ, ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 2) * j) :=
  (hasProd_unitlessSeries R).tprod_eq.symm

private lemma invOfUnit_one_sub_X_pow_eq_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (k : ℕ) :
    PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) 1 =
      ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((k + 1) * j) := by
  have hconst0 : ((PowerSeries.X : R⟦X⟧) ^ (k + 1)).constantCoeff = 0 := by simp
  have hconst1 : (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)).constantCoeff = (1 : Rˣ) := by simp
  have htsum : (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) *
      ∑' j : ℕ, ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ j = 1 :=
    PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hconst0
  have hinv : PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) 1 *
      (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hconst1
  calc PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) 1
      = PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) 1 *
          ((1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) *
            ∑' j : ℕ, ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ j) := by rw [htsum, mul_one]
    _ = (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) 1 *
          (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))) *
            ∑' j : ℕ, ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ j := (mul_assoc _ _ _).symm
    _ = ∑' j : ℕ, ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ j := by rw [hinv, one_mul]
    _ = ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((k + 1) * j) := by simp_rw [pow_mul]

private lemma coeff_invOfUnit_one_sub_X (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧)) 1) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have heq := invOfUnit_one_sub_X_pow_eq_tsum R 0
  simp only [zero_add, pow_one, one_mul] at heq
  rw [heq]
  have hsum : Summable (fun j : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ j) :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  rw [hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R n)]
  rw [tsum_eq_single n]
  · simp
  · intro b hb
    simp [PowerSeries.coeff_X_pow, hb.symm]

private lemma coeff_prod_invOfUnit_eq_card_partition (R : Type*) [CommRing R]
    {d M : ℕ} (hdM : d ≤ M) :
    PowerSeries.coeff d
        (∏ j ∈ Finset.range M,
          PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) 1) =
      (Fintype.card d.Partition : R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hprod := hasProd_partitionSeries R
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
  have hspec := hprod d
  rw [nhds_discrete, Filter.tendsto_pure] at hspec
  change ∀ᶠ i in Filter.atTop, _ = _ at hspec
  rw [Filter.eventually_atTop] at hspec
  obtain ⟨S₀, hS₀⟩ := hspec
  let N := max M (Finset.sup S₀ id + 1)
  have hS₀_sub : S₀ ⊆ Finset.range N := by
    intro x hx
    rw [Finset.mem_range]
    have hle : x ≤ Finset.sup S₀ id := Finset.le_sup (f := id) hx
    omega
  have hMN : M ≤ N := le_max_left _ _
  have hN_eq : PowerSeries.coeff d
      (∏ i ∈ Finset.range N, ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j)) =
      (Fintype.card d.Partition : R) := by
    simpa [coeff_partitionSeries] using hS₀ (Finset.range N) hS₀_sub
  have hinv_eq : ∀ j : ℕ,
      PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) 1 =
        ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((j + 1) * r) :=
    invOfUnit_one_sub_X_pow_eq_tsum R
  simp_rw [hinv_eq]
  rw [← hN_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hMN
  rw [hk]
  clear hS₀ hS₀_sub hMN hN_eq hk N
  induction k with
  | zero => rw [Nat.add_zero]
  | succ m ih =>
    rw [ih, Nat.add_succ, Finset.prod_range_succ]
    have hfactor : ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((M + m + 1) * r) =
        1 + (PowerSeries.X : R⟦X⟧) ^ (M + m + 1) *
          ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((M + m + 1) * r) := by
      rw [← hinv_eq (M + m)]
      have hconst : (1 - (PowerSeries.X : R⟦X⟧) ^ (M + m + 1)).constantCoeff = (1 : Rˣ) := by simp
      have hmul := PowerSeries.mul_invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (M + m + 1)) 1 hconst
      linear_combination hmul
    rw [hfactor, mul_add, mul_one, map_add]
    have hzero : PowerSeries.coeff d
        ((∏ j ∈ Finset.range (M + m), ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((j + 1) * r)) *
          ((PowerSeries.X : R⟦X⟧) ^ (M + m + 1) *
            ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((M + m + 1) * r))) = 0 := by
      have hcomm :
          (∏ j ∈ Finset.range (M + m), ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((j + 1) * r)) *
            ((PowerSeries.X : R⟦X⟧) ^ (M + m + 1) *
              ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((M + m + 1) * r)) =
          (PowerSeries.X : R⟦X⟧) ^ (M + m + 1) *
            ((∏ j ∈ Finset.range (M + m), ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((j + 1) * r)) *
              ∑' r : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((M + m + 1) * r)) := by ring
      rw [hcomm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [hzero, add_zero]

/-- **Largest-part telescoping generating series**: over any topological commutative ring
`R` (equipped with `PowerSeries.WithPiTopology`), summing
$X^{i+2} \prod_{j=0}^{i+1} (1 - X^{j+1})^{-1}$ over $i \ge 0$ converges to
$\sum_{n=0}^{\infty} (p(n) - 1) X^n$. Combinatorially, the $i$-th summand enumerates partitions
whose largest part equals $i + 2$, i.e., non-all-ones partitions of $n \ge 2$. -/
theorem hasSum_X_pow_mul_prod_invOfUnit_card_partition_sub_one
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum
      (fun i : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ (i + 2) *
        ∏ j ∈ Finset.range (i + 2),
          PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) 1)
      (PowerSeries.mk fun n ↦ ((Fintype.card n.Partition - 1 : ℕ) : R)) := by
  let P : ℕ → R⟦X⟧ := fun m ↦
    ∏ j ∈ Finset.range m, PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) 1
  have hstep : ∀ m : ℕ, P (m + 1) - P m = (PowerSeries.X : R⟦X⟧) ^ (m + 1) * P (m + 1) := by
    intro m
    have hconst : (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)).constantCoeff = (1 : Rˣ) := by simp
    have hmul := PowerSeries.mul_invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1 hconst
    have hPm : P m = (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) * P (m + 1) := by
      simp only [P, Finset.prod_range_succ]
      calc ∏ x ∈ Finset.range m,
              PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (x + 1)) 1
          = (∏ x ∈ Finset.range m,
              PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (x + 1)) 1) *
              ((1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) *
                PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) := by
            rw [hmul, mul_one]
        _ = (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) *
              ((∏ x ∈ Finset.range m,
                PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (x + 1)) 1) *
                PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) := by ring
    rw [hPm]
    ring
  have htel : ∀ M : ℕ,
      ∑ i ∈ Finset.range M, (PowerSeries.X : R⟦X⟧) ^ (i + 2) * P (i + 2) =
        P (M + 1) - P 1 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, ← hstep (M + 1)]
      ring
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range d) fun s hs ↦ ?_
  rw [map_sum, PowerSeries.coeff_mk]
  have hsub_eq : ∑ i ∈ s, PowerSeries.coeff d ((PowerSeries.X : R⟦X⟧) ^ (i + 2) * P (i + 2)) =
      ∑ i ∈ Finset.range d,
        PowerSeries.coeff d ((PowerSeries.X : R⟦X⟧) ^ (i + 2) * P (i + 2)) := by
    refine (Finset.sum_subset hs fun i _ hi ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hi
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [hsub_eq, ← map_sum, htel d, map_sub]
  have hPd : PowerSeries.coeff d (P (d + 1)) = (Fintype.card d.Partition : R) :=
    coeff_prod_invOfUnit_eq_card_partition R (Nat.le_succ d)
  have hP1 : PowerSeries.coeff d (P 1) = 1 := by
    simpa [P] using coeff_invOfUnit_one_sub_X R d
  rw [hPd, hP1, Nat.cast_sub (one_le_card_partition d), Nat.cast_one]

/-! ### 4. Zhi-Wei Sun's Open Perfect-Power and Square Conjectures -/

/-- **Zhi-Wei Sun's `k`-th power partition conjecture** at fixed exponent `k`: for every integer
`n > 1`, the partition number `p(n)` is never an integer `k`-th power `m ^ k`.

References:
- Zhi-Wei Sun, comment on OEIS sequence A000041, December 2, 2013;
- Zhi-Wei Sun, Conjecture 8.9(iii) in *New Conjectures in Number Theory and Combinatorics*
  (Harbin University of Technology Press, 2021). -/
def SunPowerConjectureAt (k : ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ m : ℤ, (Fintype.card n.Partition : ℤ) ≠ m ^ k

/-- Definitional unfolding of `Nat.Partition.SunPowerConjectureAt`. -/
theorem sunPowerConjectureAt_def (k : ℕ) :
    SunPowerConjectureAt k =
      (∀ n : ℕ, 1 < n → ∀ m : ℤ, (Fintype.card n.Partition : ℤ) ≠ m ^ k) :=
  rfl

/-- Natural-number base reformulation of `SunPowerConjectureAt k` for `1 ≤ k`: since `p(n) ≥ 2 > 0`
for `n > 1`, avoiding integer `k`-th powers is equivalent to avoiding natural-number `k`-th
powers. -/
theorem sunPowerConjectureAt_iff_nat {k : ℕ} (hk : 1 ≤ k) :
    SunPowerConjectureAt k ↔
      ∀ n : ℕ, 1 < n → ∀ m : ℕ, Fintype.card n.Partition ≠ m ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [sunPowerConjectureAt_def]
  constructor
  · intro h n hn m heq
    exact h n hn (m : ℤ) (by exact_mod_cast heq)
  · intro h n hn m heq
    rcases le_or_gt 0 m with hm | hm
    · lift m to ℕ using hm
      exact h n hn m (by exact_mod_cast heq)
    · rcases (1 + r).even_or_odd' with ⟨q, hq | hq⟩
      · rw [hq] at heq h
        have habs : m ^ (2 * q) = (m.natAbs : ℤ) ^ (2 * q) := by
          rw [pow_mul, pow_mul, Int.natAbs_sq]
        rw [habs] at heq
        exact h n hn m.natAbs (by exact_mod_cast heq)
      · rw [hq] at heq
        have hneg : m ^ (2 * q + 1) < 0 := Odd.pow_neg ⟨q, rfl⟩ hm
        have hpos : (0 : ℤ) < (Fintype.card n.Partition : ℤ) := by
          exact_mod_cast one_le_card_partition n
        omega

/-- Unconditional base case `k = 0`: for every `n > 1`, `p(n) ≥ 2 > 1 = m ^ 0`. -/
theorem sunPowerConjectureAt_zero : SunPowerConjectureAt 0 := by
  intro n hn m
  have h2 : 2 ≤ Fintype.card n.Partition := le_trans hn (le_card_partition n)
  rw [pow_zero]
  omega

/-- Exponent divisibility transfer: if `k₁ ∣ k₂`, then `SunPowerConjectureAt k₁` implies
`SunPowerConjectureAt k₂`. -/
theorem SunPowerConjectureAt.of_dvd {k₁ k₂ : ℕ} (hdvd : k₁ ∣ k₂) (h : SunPowerConjectureAt k₁) :
    SunPowerConjectureAt k₂ := by
  obtain ⟨d, rfl⟩ := hdvd
  intro n hn m heq
  rw [mul_comm, pow_mul] at heq
  exact h n hn (m ^ d) heq

/-- **Sun–Amdeberhan square partition conjecture**: for every `n > 1`, the partition number `p(n)`
is never a perfect square (`SunPowerConjectureAt 2`).

References:
- Zhi-Wei Sun, OEIS A000041 (Dec. 2, 2013) and Conjecture 8.9(iii) in *New Conjectures in Number
  Theory and Combinatorics* (2021);
- Tewodros Amdeberhan, MathOverflow question 263080 ("Are partition numbers ever perfect squares?"),
  February 25, 2017. -/
def SunSquareConjecture : Prop :=
  SunPowerConjectureAt 2

/-- Definitional unfolding of `Nat.Partition.SunSquareConjecture`. -/
theorem sunSquareConjecture_def :
    SunSquareConjecture = SunPowerConjectureAt 2 :=
  rfl

/-- Explicit integer-square characterization of `Nat.Partition.SunSquareConjecture`. -/
@[simp, grind =]
theorem sunSquareConjecture_iff :
    SunSquareConjecture ↔
      ∀ n : ℕ, 1 < n → ∀ m : ℤ, (Fintype.card n.Partition : ℤ) ≠ m ^ 2 :=
  Iff.rfl

/-- Reformulation of `SunSquareConjecture` via `IsSquare` in `ℕ`: for every `n > 1`,
`¬ IsSquare (Fintype.card n.Partition)`. -/
theorem sunSquareConjecture_iff_not_isSquare :
    SunSquareConjecture ↔ ∀ n : ℕ, 1 < n → ¬ IsSquare (Fintype.card n.Partition) := by
  rw [sunSquareConjecture_def, sunPowerConjectureAt_iff_nat (by decide)]
  refine forall₂_congr fun n _ ↦ ?_
  simp only [IsSquare, sq, not_exists]

/-- `SunSquareConjecture` implies `SunPowerConjectureAt k` for every even exponent `k` (including
`k = 0`). -/
theorem SunSquareConjecture.sunPowerConjectureAt_of_even {k : ℕ} (heven : Even k)
    (h : SunSquareConjecture) : SunPowerConjectureAt k :=
  h.of_dvd (even_iff_two_dvd.mp heven)

/-- **Zhi-Wei Sun's full perfect-power partition conjecture**: for every `n > 1` and every exponent
`k > 1`, the partition number `p(n)` is never an integer `k`-th power `m ^ k`.

References:
- Zhi-Wei Sun, comment on OEIS sequence A000041, December 2, 2013;
- Zhi-Wei Sun, Conjecture 8.9(iii) in *New Conjectures in Number Theory and Combinatorics*
  (Harbin University of Technology Press, 2021). -/
def SunPowerConjecture : Prop :=
  ∀ n : ℕ, 1 < n → ∀ k : ℕ, 1 < k → ∀ m : ℤ, (Fintype.card n.Partition : ℤ) ≠ m ^ k

/-- Definitional unfolding of `Nat.Partition.SunPowerConjecture`. -/
theorem sunPowerConjecture_def :
    SunPowerConjecture =
      (∀ n : ℕ, 1 < n → ∀ k : ℕ, 1 < k → ∀ m : ℤ, (Fintype.card n.Partition : ℤ) ≠ m ^ k) :=
  rfl

/-- Equivalence between `SunPowerConjecture` and `∀ k > 1, SunPowerConjectureAt k`. -/
@[simp, grind =]
theorem sunPowerConjecture_iff_forall_gt_one :
    SunPowerConjecture ↔ ∀ k : ℕ, 1 < k → SunPowerConjectureAt k := by
  simp only [sunPowerConjecture_def, sunPowerConjectureAt_def]
  exact ⟨fun h k hk n hn m ↦ h n hn k hk m, fun h n hn k hk m ↦ h k hk n hn m⟩

/-- Prime-exponent reduction: `SunPowerConjecture` holds if and only if `SunPowerConjectureAt q`
holds for every prime number `q`. -/
theorem sunPowerConjecture_iff_forall_prime :
    SunPowerConjecture ↔ ∀ q : ℕ, q.Prime → SunPowerConjectureAt q := by
  rw [sunPowerConjecture_iff_forall_gt_one]
  constructor
  · exact fun h q hq ↦ h q hq.one_lt
  · intro h k hk
    obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    exact (h q hq).of_dvd hdvd

/-- `SunPowerConjecture` specializes at `k = 2` to `SunSquareConjecture`. -/
theorem SunPowerConjecture.sunSquareConjecture (h : SunPowerConjecture) :
    SunSquareConjecture :=
  sunPowerConjecture_iff_forall_gt_one.mp h 2 (by decide)

/-- Exponent sharpness (`k = 1`): `SunPowerConjectureAt 1` is false since `p(2) = 2 = 2 ^ 1`. -/
theorem not_sunPowerConjectureAt_one : ¬ SunPowerConjectureAt 1 := by
  intro h
  exact h 2 (by decide) (Fintype.card (2 : ℕ).Partition : ℤ) (pow_one _).symm

/-- Index boundary sharpness (`n = 0`): `p(0) = 1 = 1 ^ k` for every exponent `k : ℕ`. -/
theorem card_partition_zero_eq_one_pow (k : ℕ) :
    (Fintype.card (0 : ℕ).Partition : ℤ) = 1 ^ k := by
  simp

/-- Index boundary sharpness (`n = 1`): `p(1) = 1 = 1 ^ k` for every exponent `k : ℕ`. -/
theorem card_partition_one_eq_one_pow (k : ℕ) :
    (Fintype.card (1 : ℕ).Partition : ℤ) = 1 ^ k := by
  simp

end Nat.Partition
