module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Excess Function, Excess Set, and Maximal Intervals for Parking Preferences

This file develops the preference-multiplicity and excess-function framework for parking
preferences `α : Fin n → Fin n` (0-indexed representation of `1`-indexed tuples
`(a₁, ..., aₙ) ∈ {1, ..., n}ⁿ` via `aᵢ = (α i : ℕ) + 1`), together with the characterization of
`Combinatorics.IsParkingFunction` via excess and prefix counts, and the decomposition of finite
subsets of `Fin n` (in particular, the excess set `excessSet α`) into pairwise disjoint maximal
intervals.

## Main declarations

- **Preference multiplicities**: `Combinatorics.prefCount`, `Combinatorics.prefCount_def`,
  `Combinatorics.prefCount_eq_occupationCount`, `Combinatorics.prefCount_comp_perm`,
  `Combinatorics.sum_prefCount_eq_card_filter`, `Combinatorics.sum_prefCount`,
  `Combinatorics.sum_prefCount_ge`, `Combinatorics.sum_prefCount_lt`,
  `Combinatorics.sum_prefCount_Ico`, `Combinatorics.sum_coe_mul_prefCount`.
- **Excess function and excess set**: `Combinatorics.excess`, `Combinatorics.excess_def`,
  `Combinatorics.excess_eq_sum_prefCount_ge`, `Combinatorics.excess_comp_perm`,
  `Combinatorics.excess_zero`, `Combinatorics.excess_eq_sub_sum_lt`,
  `Combinatorics.excess_eq_sub_sum_prefCount_lt`, `Combinatorics.excess_sub_excess`,
  `Combinatorics.excess_eq_succ_add_prefCount_sub_one`, `Combinatorics.excess_le_coe`,
  `Combinatorics.excess_lt_coe_succ`, `Combinatorics.excess_last`, `Combinatorics.sum_excess`,
  `Combinatorics.excessSet`, `Combinatorics.excessSet_def`, `Combinatorics.mem_excessSet`,
  `Combinatorics.zero_notMem_excessSet`, `Combinatorics.excessSet_comp_perm`,
  `Combinatorics.excessSum`, `Combinatorics.excessSum_def`, `Combinatorics.excessSum_comp_perm`,
  `Combinatorics.coe_excessSum`, `Combinatorics.sum_abs_excess_eq`,
  `Combinatorics.sum_neg_excess_compl_eq`.
- **Excess characterizations of classical parking functions**:
  `Combinatorics.isParkingFunction_iff_excess_le_zero`,
  `Combinatorics.isParkingFunction_iff_excessSet_eq_empty`,
  `Combinatorics.isParkingFunction_iff_card_lt_ge`.
- **Maximal intervals**: `Combinatorics.IsMaximalInterval`, `Combinatorics.isMaximalInterval_def`,
  `Combinatorics.isMaximalInterval_iff`, `Combinatorics.maximalIntervals`,
  `Combinatorics.maximalIntervals_def`, `Combinatorics.mem_maximalIntervals`,
  `Combinatorics.IsMaximalInterval.mem_of_le_of_le`, `Combinatorics.IsMaximalInterval.left_mem`,
  `Combinatorics.IsMaximalInterval.right_mem`, `Combinatorics.IsMaximalInterval.eq_of_mem`,
  `Combinatorics.IsMaximalInterval.disjoint_Icc`,
  `Combinatorics.existsUnique_isMaximalInterval_of_mem`, `Combinatorics.biUnion_maximalIntervals`,
  `Combinatorics.sum_eq_sum_maximalIntervals`, `Combinatorics.maximalIntervals_empty`,
  `Combinatorics.maximalIntervals_excessSet_comp_perm`,
  `Combinatorics.pos_of_isMaximalInterval_excessSet`,
  `Combinatorics.excess_left_eq_one_of_isMaximalInterval`,
  `Combinatorics.excess_pred_left_eq_zero_of_isMaximalInterval`,
  `Combinatorics.prefCount_pred_left_eq_zero_of_isMaximalInterval`,
  `Combinatorics.excess_right_add_one_le_prefCount`,
  `Combinatorics.excess_right_toNat_add_one_le_prefCount`,
  `Combinatorics.two_le_prefCount_right_of_isMaximalInterval`.
- **Nontrivial witnesses**: `Combinatorics.allZerosPref3`,
  `Combinatorics.isParkingFunction_allZerosPref3`,
  `Combinatorics.excessSet_allZerosPref3`, `Combinatorics.witnessPref3`,
  `Combinatorics.not_isParkingFunction_witnessPref3`,
  `Combinatorics.excessSet_witnessPref3`,
  `Combinatorics.isMaximalInterval_excessSet_witnessPref3`,
  `Combinatorics.not_isMaximalInterval_excessSet_witnessPref3_singleton`,
  `Combinatorics.excessSum_witnessPref3`, `Combinatorics.witnessPref3Singleton`,
  `Combinatorics.not_isParkingFunction_witnessPref3Singleton`,
  `Combinatorics.excessSet_witnessPref3Singleton`,
  `Combinatorics.isMaximalInterval_excessSet_witnessPref3Singleton`,
  `Combinatorics.excessSum_witnessPref3Singleton`.

## References

* Jennifer Elder, Pamela E. Harris, Lybitina Koene, Ilana Lavene, Lucy Martinez, et al.,
  *Pullback parking functions*, arXiv:2503.17256 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Preference multiplicities -/

section PrefCount

variable {n : ℕ}

/-- The number of cars in a parking preference `α : Fin n → Fin n` whose preferred spot is `j`. -/
def prefCount (α : Fin n → Fin n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ α i = j).card

/-- Definitional unfolding of `prefCount`. -/
lemma prefCount_def (α : Fin n → Fin n) (j : Fin n) :
    prefCount α j = (Finset.univ.filter fun i : Fin n ↦ α i = j).card :=
  rfl

/-- `prefCount` agrees pointwise with `Combinatorics.occupationCount`. -/
lemma prefCount_eq_occupationCount (α : Fin n → Fin n) (j : Fin n) :
    prefCount α j = occupationCount α j :=
  (occupationCount_apply α j).symm

/-- Preference multiplicities are invariant under permuting the cars. -/
@[simp]
lemma prefCount_comp_perm (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    prefCount (α ∘ σ) j = prefCount α j := by
  simp only [prefCount_def]
  exact Finset.card_equiv σ fun i ↦ by simp

/-- Summing `prefCount α k` over any `t : Finset (Fin n)` counts cars with preference in `t`. -/
lemma sum_prefCount_eq_card_filter (α : Fin n → Fin n) (t : Finset (Fin n)) :
    ∑ k ∈ t, prefCount α k = (Finset.univ.filter fun i : Fin n ↦ α i ∈ t).card := by
  simpa only [prefCount_def] using
    Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := t) (g := α)

/-- The preference multiplicities of `α : Fin n → Fin n` sum to `n`. -/
@[simp]
lemma sum_prefCount (α : Fin n → Fin n) : ∑ j : Fin n, prefCount α j = n := by
  rw [sum_prefCount_eq_card_filter]
  simp

/-- The sum of preference multiplicities at positions `k ≥ j` equals the number of cars preferring
a spot at least `j`. -/
lemma sum_prefCount_ge (α : Fin n → Fin n) (j : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j ≤ k), prefCount α k =
      (Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card := by
  rw [sum_prefCount_eq_card_filter]
  simp

/-- The sum of preference multiplicities at positions `k < j` equals the number of cars preferring
a spot strictly less than `j`. -/
lemma sum_prefCount_lt (α : Fin n → Fin n) (j : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), prefCount α k =
      (Finset.univ.filter fun i : Fin n ↦ α i < j).card := by
  rw [sum_prefCount_eq_card_filter]
  simp

/-- The sum of preference multiplicities over `Finset.Ico j₁ j₂` equals the number of cars whose
preferred spot lies in `[j₁, j₂)`. -/
lemma sum_prefCount_Ico (α : Fin n → Fin n) (j₁ j₂ : Fin n) :
    ∑ k ∈ Finset.Ico j₁ j₂, prefCount α k =
      (Finset.univ.filter fun i : Fin n ↦ j₁ ≤ α i ∧ α i < j₂).card := by
  rw [sum_prefCount_eq_card_filter]
  simp [Finset.mem_Ico]

/-- Weighting each position `j : Fin n` by its preference multiplicity sums to `∑ i, (α i : ℕ)`. -/
lemma sum_coe_mul_prefCount (α : Fin n → Fin n) :
    ∑ j : Fin n, (j : ℕ) * prefCount α j = ∑ i : Fin n, (α i : ℕ) := by
  have hfiber :
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α i = j), (α i : ℕ) =
        ∑ i : Fin n, (α i : ℕ) :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := α)
      (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ (α i : ℕ))
  rw [← hfiber]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (j : ℕ) * prefCount α j
        = (Finset.univ.filter fun i : Fin n ↦ α i = j).card * (j : ℕ) := by
          rw [prefCount_def, Nat.mul_comm]
    _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ α i = j), (j : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α i = j), (α i : ℕ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]

end PrefCount

/-! ### Excess function and excess set -/

section Excess

variable {n : ℕ}

/-- The excess of cars having preference at least `j` over the `n - j` spots from `j` onwards. -/
def excess (α : Fin n → Fin n) (j : Fin n) : ℤ :=
  ((Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card : ℤ) - ((n - (j : ℕ)) : ℤ)

/-- Definitional unfolding of `excess`. -/
lemma excess_def (α : Fin n → Fin n) (j : Fin n) :
    excess α j = ((Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card : ℤ) - ((n - (j : ℕ)) : ℤ) :=
  rfl

/-- Expresses `excess α j` as the tail sum of preference multiplicities minus `n - j`. -/
lemma excess_eq_sum_prefCount_ge (α : Fin n → Fin n) (j : Fin n) :
    excess α j =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j ≤ k), (prefCount α k : ℤ)) -
        ((n - (j : ℕ)) : ℤ) := by
  rw [excess_def, ← sum_prefCount_ge, Nat.cast_sum]

/-- The excess function is invariant under permuting the cars. -/
@[simp]
lemma excess_comp_perm (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    excess (α ∘ σ) j = excess α j := by
  simp [excess_eq_sum_prefCount_ge]

/-- The excess at position `0` is always `0`. -/
@[simp]
lemma excess_zero (α : Fin n → Fin n) (hn : 0 < n) : excess α ⟨0, hn⟩ = 0 := by
  rw [excess_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ α i) = Finset.univ := by
    ext i
    simp [Fin.le_def]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  simp

/-- Complementary prefix-count formula for `excess α j`: the excess equals `j` minus the number of
cars preferring a spot strictly less than `j`. -/
lemma excess_eq_sub_sum_lt (α : Fin n → Fin n) (j : Fin n) :
    excess α j = (j : ℤ) - ((Finset.univ.filter fun i : Fin n ↦ α i < j).card : ℤ) := by
  have hpart :
      (Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card +
        (Finset.univ.filter fun i : Fin n ↦ α i < j).card = n := by
    have hcompl :
        (Finset.univ.filter fun i : Fin n ↦ α i < j) =
          (Finset.univ.filter fun i : Fin n ↦ ¬ j ≤ α i) := by
      ext i
      simp [not_le]
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rw [excess_def]
  have hpartZ :
      ((Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card : ℤ) +
        ((Finset.univ.filter fun i : Fin n ↦ α i < j).card : ℤ) = (n : ℤ) := by
    exact_mod_cast hpart
  have hsub : (((n - (j : ℕ)) : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) :=
    Nat.cast_sub j.isLt.le
  omega

/-- Expresses `excess α j` as `j` minus the prefix sum of preference multiplicities below `j`. -/
lemma excess_eq_sub_sum_prefCount_lt (α : Fin n → Fin n) (j : Fin n) :
    excess α j =
      (j : ℤ) - ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), (prefCount α k : ℤ) := by
  rw [excess_eq_sub_sum_lt, ← sum_prefCount_lt, Nat.cast_sum]

/-- Difference identity for the excess function across an interval `[j₁, j₂)`. -/
lemma excess_sub_excess (α : Fin n → Fin n) {j₁ j₂ : Fin n} (h : j₁ ≤ j₂) :
    excess α j₂ - excess α j₁ =
      ((j₂ : ℤ) - (j₁ : ℤ)) - ∑ k ∈ Finset.Ico j₁ j₂, (prefCount α k : ℤ) := by
  rw [excess_eq_sub_sum_prefCount_lt, excess_eq_sub_sum_prefCount_lt]
  have hunion :
      Finset.univ.filter (fun k : Fin n ↦ k < j₂) =
        Finset.univ.filter (fun k : Fin n ↦ k < j₁) ∪ Finset.Ico j₁ j₂ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Ico]
    constructor
    · intro hk
      rcases lt_or_ge k j₁ with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨hge, hk⟩
    · rintro (hlt | ⟨_, hlt⟩)
      · exact lt_of_lt_of_le hlt h
      · exact hlt
  have hdisj :
      Disjoint (Finset.univ.filter fun k : Fin n ↦ k < j₁) (Finset.Ico j₁ j₂) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    exact not_le.mpr (Finset.mem_filter.mp hk₁).2 (Finset.mem_Ico.mp hk₂).1
  rw [hunion, Finset.sum_union hdisj]
  omega

/-- One-step backward recurrence for the excess function. -/
lemma excess_eq_succ_add_prefCount_sub_one (α : Fin n → Fin n) (j : Fin n)
    (hj : (j : ℕ) + 1 < n) :
    excess α j = excess α ⟨(j : ℕ) + 1, hj⟩ + (prefCount α j : ℤ) - 1 := by
  have hle : j ≤ ⟨(j : ℕ) + 1, hj⟩ := by
    simp [Fin.le_def]
  have hdiff := excess_sub_excess α hle
  have hico : Finset.Ico j ⟨(j : ℕ) + 1, hj⟩ = {j} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.le_def, Fin.lt_def, Fin.ext_iff]
    omega
  rw [hico, Finset.sum_singleton] at hdiff
  change excess α ⟨(j : ℕ) + 1, hj⟩ - excess α j =
    (((j : ℕ) + 1 : ℕ) : ℤ) - (j : ℤ) - (prefCount α j : ℤ) at hdiff
  push_cast at hdiff
  omega

/-- Upper bound `excess α j ≤ j` in `0`-indexed coordinates. -/
lemma excess_le_coe (α : Fin n → Fin n) (j : Fin n) : excess α j ≤ j := by
  rw [excess_eq_sub_sum_lt]
  omega

/-- Strict upper bound `excess α j < j + 1`, matching `u_α(j) < j` in `1`-indexed notation. -/
lemma excess_lt_coe_succ (α : Fin n → Fin n) (j : Fin n) : excess α j < (j : ℤ) + 1 := by
  have h := excess_le_coe α j
  omega

/-- The excess at the last position `n - 1` equals `prefCount α (n - 1) - 1`. -/
lemma excess_last (α : Fin n → Fin n) (hn : 0 < n) :
    excess α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      (prefCount α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - 1 := by
  rw [excess_def, prefCount_def]
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ≤ α i) =
        (Finset.univ.filter fun i : Fin n ↦ α i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff]
    have hi := (α i).isLt
    omega
  rw [hfilt]
  have hsub : (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1 := by omega
  change ((Finset.univ.filter fun i : Fin n ↦ α i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).card : ℤ) -
      ((n : ℤ) - ((n - 1 : ℕ) : ℤ)) = _
  rw [hsub]

/-- Total sum of the excess function across all positions. -/
lemma sum_excess (α : Fin n → Fin n) :
    ∑ j : Fin n, excess α j = (∑ i : Fin n, (α i : ℤ)) - (n.choose 2 : ℤ) := by
  simp only [excess_def, Finset.sum_sub_distrib]
  have hcard :
      ∑ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card =
        (∑ i : Fin n, (α i : ℕ)) + n := by
    calc
      ∑ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card
          = ∑ j : Fin n, ∑ i : Fin n, if j ≤ α i then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ i : Fin n, ∑ j : Fin n, if j ≤ α i then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, ((α i : ℕ) + 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.card_filter]
            have hIic : (Finset.univ.filter fun j : Fin n ↦ j ≤ α i) = Finset.Iic (α i) := by
              ext j
              simp
            rw [hIic, Fin.card_Iic]
      _ = (∑ i : Fin n, (α i : ℕ)) + n := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
  have hsum_id : ∑ j : Fin n, (j : ℕ) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id, Nat.choose_two_right]
  have hchoose : 2 * n.choose 2 + n = n * n := by
    rw [Nat.choose_two_right]
    rcases n with _ | m
    · simp
    · have hmul : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
      rw [Nat.add_sub_cancel, hmul]
      ring
  have hcardZ :
      ∑ j : Fin n, ((Finset.univ.filter fun i : Fin n ↦ j ≤ α i).card : ℤ) =
        (∑ i : Fin n, (α i : ℤ)) + (n : ℤ) := by
    rw [← Nat.cast_sum, hcard, Nat.cast_add, Nat.cast_sum]
  have hsum_n : ∑ _j : Fin n, (n : ℤ) = ((n * n : ℕ) : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hsum_j : ∑ j : Fin n, (j : ℤ) = (n.choose 2 : ℤ) := by
    rw [← Nat.cast_sum, hsum_id]
  rw [hcardZ, hsum_n, hsum_j]
  omega

/-- The excess set of `α : Fin n → Fin n`: positions `j` with `excess α j ≥ 1`. -/
def excessSet (α : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ 1 ≤ excess α j

/-- Definitional unfolding of `excessSet`. -/
lemma excessSet_def (α : Fin n → Fin n) :
    excessSet α = Finset.univ.filter fun j : Fin n ↦ 1 ≤ excess α j :=
  rfl

@[simp, grind =]
lemma mem_excessSet (α : Fin n → Fin n) (j : Fin n) : j ∈ excessSet α ↔ 1 ≤ excess α j := by
  simp [excessSet_def]

/-- Position `0` never belongs to `excessSet α`. -/
lemma zero_notMem_excessSet (α : Fin n → Fin n) (hn : 0 < n) : ⟨0, hn⟩ ∉ excessSet α := by
  simp

/-- The excess set is invariant under permuting the cars. -/
@[simp]
lemma excessSet_comp_perm (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    excessSet (α ∘ σ) = excessSet α := by
  ext j
  simp

/-- The total positive excess `∑_{j ∈ excessSet α} excess α j`, valued in `ℕ`. -/
def excessSum (α : Fin n → Fin n) : ℕ :=
  ∑ j ∈ excessSet α, (excess α j).toNat

/-- Definitional unfolding of `excessSum`. -/
lemma excessSum_def (α : Fin n → Fin n) :
    excessSum α = ∑ j ∈ excessSet α, (excess α j).toNat :=
  rfl

/-- The total positive excess is invariant under permuting the cars. -/
@[simp]
lemma excessSum_comp_perm (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    excessSum (α ∘ σ) = excessSum α := by
  simp [excessSum_def]

/-- Casting `excessSum α` to `ℤ` recovers the integer sum of `excess α j` over `excessSet α`. -/
lemma coe_excessSum (α : Fin n → Fin n) :
    (excessSum α : ℤ) = ∑ j ∈ excessSet α, excess α j := by
  rw [excessSum_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h1 : 1 ≤ excess α j := (mem_excessSet α j).mp hj
  exact Int.toNat_of_nonneg (by omega)

/-- The negated sum of nonpositive excesses outside `excessSet α`. -/
lemma sum_neg_excess_compl_eq (α : Fin n → Fin n) :
    -(∑ j ∈ Finset.univ \ excessSet α, excess α j) =
      (n.choose 2 : ℤ) - (∑ i : Fin n, (α i : ℤ)) + (excessSum α : ℤ) := by
  have hsplit := Finset.sum_sdiff (f := excess α) (Finset.subset_univ (excessSet α))
  rw [← coe_excessSum, sum_excess] at hsplit
  omega

/-- The sum of absolute values of `excess α j` expressed via `excessSum α`. -/
lemma sum_abs_excess_eq (α : Fin n → Fin n) :
    ∑ j : Fin n, |excess α j| =
      2 * (excessSum α : ℤ) + (n.choose 2 : ℤ) - ∑ i : Fin n, (α i : ℤ) := by
  have hsplit := Finset.sum_sdiff (f := fun j ↦ |excess α j|) (Finset.subset_univ (excessSet α))
  have hpos : ∑ j ∈ excessSet α, |excess α j| = (excessSum α : ℤ) := by
    rw [coe_excessSum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 : 1 ≤ excess α j := (mem_excessSet α j).mp hj
    exact abs_of_nonneg (by omega)
  have hneg :
      ∑ j ∈ Finset.univ \ excessSet α, |excess α j| =
        -(∑ j ∈ Finset.univ \ excessSet α, excess α j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : excess α j ≤ 0 := by
      have hnot : ¬ 1 ≤ excess α j := by
        simpa [mem_excessSet] using (Finset.mem_sdiff.mp hj).2
      omega
    exact abs_of_nonpos hle
  rw [hpos, hneg, sum_neg_excess_compl_eq] at hsplit
  omega

end Excess

/-! ### Excess characterizations of classical parking functions -/

section ClassicalParkingFunction

variable {n : ℕ}

/-- A parking preference `α : Fin n → Fin n` is a classical parking function iff its excess is
nonpositive at every position `j : Fin n`. -/
theorem isParkingFunction_iff_excess_le_zero (α : Fin n → Fin n) :
    IsParkingFunction α ↔ ∀ j : Fin n, excess α j ≤ 0 := by
  rw [isParkingFunction_iff]
  constructor
  · intro h j
    rw [excess_eq_sub_sum_lt]
    by_cases hj : (j : ℕ) = 0
    · omega
    · have hj' : (j : ℕ) - 1 < n := by omega
      have hle := h ⟨(j : ℕ) - 1, hj'⟩
      have hfilt :
          (Finset.univ.filter fun i : Fin n ↦ α i ≤ ⟨(j : ℕ) - 1, hj'⟩) =
            (Finset.univ.filter fun i : Fin n ↦ α i < j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
        omega
      rw [hfilt] at hle
      change ((j : ℕ) - 1) + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ α i < j).card at hle
      omega
  · intro h j
    by_cases hj : (j : ℕ) + 1 < n
    · have hex := h ⟨(j : ℕ) + 1, hj⟩
      rw [excess_eq_sub_sum_lt] at hex
      have hfilt :
          (Finset.univ.filter fun i : Fin n ↦ α i < ⟨(j : ℕ) + 1, hj⟩) =
            (Finset.univ.filter fun i : Fin n ↦ α i ≤ j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
        omega
      rw [hfilt] at hex
      change (((j : ℕ) + 1 : ℕ) : ℤ) -
        ((Finset.univ.filter fun i : Fin n ↦ α i ≤ j).card : ℤ) ≤ 0 at hex
      omega
    · have hall : (Finset.univ.filter fun i : Fin n ↦ α i ≤ j) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
        have := (α i).isLt
        omega
      rw [hall, Finset.card_univ, Fintype.card_fin]
      omega

/-- A parking preference is a classical parking function iff its excess set is empty. -/
lemma isParkingFunction_iff_excessSet_eq_empty (α : Fin n → Fin n) :
    IsParkingFunction α ↔ excessSet α = ∅ := by
  rw [isParkingFunction_iff_excess_le_zero, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun j ↦ ?_
  rw [mem_excessSet]
  omega

/-- Classical prefix-count characterization: `α` is a classical parking function iff for every
`k ≤ n`, at least `k` cars have preferred spot strictly less than `k`. -/
lemma isParkingFunction_iff_card_lt_ge (α : Fin n → Fin n) :
    IsParkingFunction α ↔
      ∀ k ≤ n, k ≤ (Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < k).card := by
  rw [isParkingFunction_iff_excess_le_zero]
  constructor
  · intro h k hk
    rcases hk.eq_or_lt with hkn | hlt
    · subst hkn
      have hall : (Finset.univ.filter fun i : Fin k ↦ (α i : ℕ) < k) = Finset.univ := by
        ext i
        simp
      rw [hall, Finset.card_univ, Fintype.card_fin]
    · have hj := h ⟨k, hlt⟩
      rw [excess_eq_sub_sum_lt] at hj
      have hfilt :
          (Finset.univ.filter fun i : Fin n ↦ α i < ⟨k, hlt⟩) =
            (Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      rw [hfilt] at hj
      change (k : ℤ) - ((Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < k).card : ℤ) ≤ 0 at hj
      omega
  · intro h j
    rw [excess_eq_sub_sum_lt]
    have hj := h (j : ℕ) j.isLt.le
    have hfilt :
        (Finset.univ.filter fun i : Fin n ↦ α i < j) =
          (Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < (j : ℕ)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [hfilt]
    omega

end ClassicalParkingFunction

/-! ### Maximal intervals in `Fin n` and excess-set intervals -/

section MaximalIntervals

variable {n : ℕ}

/-- `[p, q]` is a maximal contiguous interval contained in `S : Finset (Fin n)`. -/
def IsMaximalInterval (S : Finset (Fin n)) (p q : Fin n) : Prop :=
  p ≤ q ∧
    (∀ j : Fin n, p ≤ j → j ≤ q → j ∈ S) ∧
    (∀ j : Fin n, (j : ℕ) + 1 = p → j ∉ S) ∧
    (∀ j : Fin n, (q : ℕ) + 1 = j → j ∉ S)

/-- Definitional unfolding of `IsMaximalInterval`. -/
lemma isMaximalInterval_def (S : Finset (Fin n)) (p q : Fin n) :
    IsMaximalInterval S p q ↔
      p ≤ q ∧
        (∀ j : Fin n, p ≤ j → j ≤ q → j ∈ S) ∧
        (∀ j : Fin n, (j : ℕ) + 1 = p → j ∉ S) ∧
        (∀ j : Fin n, (q : ℕ) + 1 = j → j ∉ S) :=
  Iff.rfl

@[simp, grind =]
lemma isMaximalInterval_iff (S : Finset (Fin n)) (p q : Fin n) :
    IsMaximalInterval S p q ↔
      p ≤ q ∧
        (∀ j : Fin n, p ≤ j → j ≤ q → j ∈ S) ∧
        (∀ j : Fin n, (j : ℕ) + 1 = p → j ∉ S) ∧
        (∀ j : Fin n, (q : ℕ) + 1 = j → j ∉ S) :=
  Iff.rfl

/-- Decidability of `IsMaximalInterval`. -/
instance instDecidableIsMaximalInterval (S : Finset (Fin n)) (p q : Fin n) :
    Decidable (IsMaximalInterval S p q) :=
  decidable_of_iff' _ (isMaximalInterval_iff S p q)

/-- The finite set of all endpoint pairs `(p, q)` forming maximal intervals of `S`. -/
def maximalIntervals (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun pq ↦ IsMaximalInterval S pq.1 pq.2

/-- Definitional unfolding of `maximalIntervals`. -/
lemma maximalIntervals_def (S : Finset (Fin n)) :
    maximalIntervals S =
      (Finset.univ ×ˢ Finset.univ).filter fun pq ↦ IsMaximalInterval S pq.1 pq.2 :=
  rfl

@[simp, grind =]
lemma mem_maximalIntervals (S : Finset (Fin n)) (pq : Fin n × Fin n) :
    pq ∈ maximalIntervals S ↔ IsMaximalInterval S pq.1 pq.2 := by
  simp [maximalIntervals_def]

/-- Every element in a maximal interval `[p, q]` of `S` belongs to `S`. -/
lemma IsMaximalInterval.mem_of_le_of_le {S : Finset (Fin n)} {p q j : Fin n}
    (h : IsMaximalInterval S p q) (hpj : p ≤ j) (hjq : j ≤ q) : j ∈ S :=
  h.2.1 j hpj hjq

/-- The left endpoint of a maximal interval of `S` belongs to `S`. -/
lemma IsMaximalInterval.left_mem {S : Finset (Fin n)} {p q : Fin n}
    (h : IsMaximalInterval S p q) : p ∈ S :=
  h.2.1 p le_rfl h.1

/-- The right endpoint of a maximal interval of `S` belongs to `S`. -/
lemma IsMaximalInterval.right_mem {S : Finset (Fin n)} {p q : Fin n}
    (h : IsMaximalInterval S p q) : q ∈ S :=
  h.2.1 q h.1 le_rfl

/-- Two maximal intervals of `S` sharing an element have identical endpoints. -/
lemma IsMaximalInterval.eq_of_mem {S : Finset (Fin n)} {p₁ q₁ p₂ q₂ j : Fin n}
    (h₁ : IsMaximalInterval S p₁ q₁) (h₂ : IsMaximalInterval S p₂ q₂)
    (hp₁ : p₁ ≤ j) (hq₁ : j ≤ q₁) (hp₂ : p₂ ≤ j) (hq₂ : j ≤ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hp_le : ∀ {a b c d : Fin n},
      IsMaximalInterval S a b → IsMaximalInterval S c d → a ≤ j → j ≤ b → c ≤ j → ¬ a < c := by
    intro a b c d hab hcd haj hjb hcj hac
    let k : Fin n := ⟨(c : ℕ) - 1, by omega⟩
    have hk_not : k ∉ S := hcd.2.2.1 k (by simp [k]; omega)
    have hk_in : k ∈ S := hab.2.1 k (by simp [Fin.le_def, k]; omega)
      (by simp [Fin.le_def, k]; omega)
    exact hk_not hk_in
  have hq_le : ∀ {a b c d : Fin n},
      IsMaximalInterval S a b → IsMaximalInterval S c d → j ≤ b → c ≤ j → j ≤ d → ¬ b < d := by
    intro a b c d hab hcd hjb hcj hjd hbd
    let k : Fin n := ⟨(b : ℕ) + 1, by omega⟩
    have hk_not : k ∉ S := hab.2.2.2 k (by simp [k])
    have hk_in : k ∈ S := hcd.2.1 k (by simp [Fin.le_def, k]; omega)
      (by simp [Fin.le_def, k]; omega)
    exact hk_not hk_in
  have hp : p₁ = p₂ :=
    le_antisymm (le_of_not_gt (hp_le h₂ h₁ hp₂ hq₂ hp₁)) (le_of_not_gt (hp_le h₁ h₂ hp₁ hq₁ hp₂))
  have hq : q₁ = q₂ :=
    le_antisymm (le_of_not_gt (hq_le h₂ h₁ hq₂ hp₁ hq₁)) (le_of_not_gt (hq_le h₁ h₂ hq₁ hp₂ hq₂))
  exact ⟨hp, hq⟩

/-- Distinct maximal intervals of `S` are pairwise disjoint as closed intervals `Finset.Icc`. -/
lemma IsMaximalInterval.disjoint_Icc {S : Finset (Fin n)} {p₁ q₁ p₂ q₂ : Fin n}
    (h₁ : IsMaximalInterval S p₁ q₁) (h₂ : IsMaximalInterval S p₂ q₂)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    Disjoint (Finset.Icc p₁ q₁) (Finset.Icc p₂ q₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rcases Finset.mem_Icc.mp hj₁ with ⟨hp₁, hq₁⟩
  rcases Finset.mem_Icc.mp hj₂ with ⟨hp₂, hq₂⟩
  exact hne (Prod.ext_iff.mpr (h₁.eq_of_mem h₂ hp₁ hq₁ hp₂ hq₂))

/-- Every element `j ∈ S` lies in a unique maximal interval of `S`. -/
theorem existsUnique_isMaximalInterval_of_mem (S : Finset (Fin n)) {j : Fin n} (hj : j ∈ S) :
    ∃! pq : Fin n × Fin n, IsMaximalInterval S pq.1 pq.2 ∧ pq.1 ≤ j ∧ j ≤ pq.2 := by
  let L : Finset (Fin n) :=
    Finset.univ.filter fun p : Fin n ↦ p ≤ j ∧ ∀ k : Fin n, p ≤ k → k ≤ j → k ∈ S
  let R : Finset (Fin n) :=
    Finset.univ.filter fun q : Fin n ↦ j ≤ q ∧ ∀ k : Fin n, j ≤ k → k ≤ q → k ∈ S
  have hL : L.Nonempty := ⟨j, by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, le_rfl, fun k hjk hkj ↦ ?_⟩
    rwa [le_antisymm hkj hjk]⟩
  have hR : R.Nonempty := ⟨j, by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, le_rfl, fun k hjk hkj ↦ ?_⟩
    rwa [le_antisymm hkj hjk]⟩
  set p := L.min' hL
  set q := R.max' hR
  have hpL : p ∈ L := Finset.min'_mem L hL
  have hqR : q ∈ R := Finset.max'_mem R hR
  rcases (Finset.mem_filter.mp hpL).2 with ⟨hpj, hpS⟩
  rcases (Finset.mem_filter.mp hqR).2 with ⟨hjq, hqS⟩
  have hmax : IsMaximalInterval S p q := by
    refine ⟨le_trans hpj hjq, ?_, ?_, ?_⟩
    · intro k hpk hkq
      rcases le_total k j with hkj | hjk
      · exact hpS k hpk hkj
      · exact hqS k hjk hkq
    · intro k hkp hkS
      have hkL : k ∈ L := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, Fin.le_def.mpr (by omega), fun m hkm hmj ↦ ?_⟩
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact hkS
        · have hkm_lt : (k : ℕ) < (m : ℕ) := Fin.lt_def.mp hlt
          exact hpS m (Fin.le_def.mpr (by omega)) hmj
      have hpk : (p : ℕ) ≤ (k : ℕ) := Fin.le_def.mp (Finset.min'_le L k hkL)
      omega
    · intro k hqk hkS
      have hkR : k ∈ R := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, Fin.le_def.mpr (by omega), fun m hjm hmk ↦ ?_⟩
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · exact hkS
        · have hmk_lt : (m : ℕ) < (k : ℕ) := Fin.lt_def.mp hlt
          exact hqS m hjm (Fin.le_def.mpr (by omega))
      have hkq : (k : ℕ) ≤ (q : ℕ) := Fin.le_def.mp (Finset.le_max' R k hkR)
      omega
  refine ⟨(p, q), ⟨hmax, hpj, hjq⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨h', hp', hq'⟩
  exact Prod.ext_iff.mpr (h'.eq_of_mem hmax hp' hq' hpj hjq)

/-- Every finite subset `S : Finset (Fin n)` is the disjoint union of its maximal intervals. -/
theorem biUnion_maximalIntervals (S : Finset (Fin n)) :
    (maximalIntervals S).biUnion (fun pq ↦ Finset.Icc pq.1 pq.2) = S := by
  ext j
  simp only [Finset.mem_biUnion, mem_maximalIntervals, Finset.mem_Icc]
  constructor
  · rintro ⟨pq, h, hpj, hjq⟩
    exact h.mem_of_le_of_le hpj hjq
  · intro hj
    obtain ⟨pq, ⟨h, hpj, hjq⟩, _⟩ := existsUnique_isMaximalInterval_of_mem S hj
    exact ⟨pq, h, hpj, hjq⟩

/-- Summing a function over `S : Finset (Fin n)` decomposes over the maximal intervals of `S`. -/
theorem sum_eq_sum_maximalIntervals {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin n)) (f : Fin n → M) :
    ∑ j ∈ S, f j = ∑ pq ∈ maximalIntervals S, ∑ j ∈ Finset.Icc pq.1 pq.2, f j := by
  conv_lhs => rw [← biUnion_maximalIntervals S]
  refine Finset.sum_biUnion fun pq₁ hpq₁ pq₂ hpq₂ hne ↦ ?_
  exact ((mem_maximalIntervals S pq₁).mp hpq₁).disjoint_Icc
    ((mem_maximalIntervals S pq₂).mp hpq₂) hne

/-- The empty subset of `Fin n` has no maximal intervals. -/
@[simp]
lemma maximalIntervals_empty : maximalIntervals (∅ : Finset (Fin n)) = ∅ := by
  ext pq
  simp only [mem_maximalIntervals, Finset.notMem_empty, iff_false]
  exact fun h ↦ Finset.notMem_empty pq.1 h.left_mem

/-- The maximal intervals of `excessSet α` are invariant under permuting the cars. -/
lemma maximalIntervals_excessSet_comp_perm (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    maximalIntervals (excessSet (α ∘ σ)) = maximalIntervals (excessSet α) := by
  rw [excessSet_comp_perm]

/-- The left endpoint of any maximal interval of `excessSet α` is strictly positive. -/
lemma pos_of_isMaximalInterval_excessSet {α : Fin n → Fin n} {p q : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) : 0 < (p : ℕ) := by
  by_contra h0
  have hp0 : (p : ℕ) = 0 := Nat.eq_zero_of_not_pos h0
  have hn : 0 < n := p.pos
  have hp : p = ⟨0, hn⟩ := Fin.ext hp0
  have hmem : (⟨0, hn⟩ : Fin n) ∈ excessSet α := hp ▸ h.left_mem
  exact zero_notMem_excessSet α hn hmem

private lemma excess_left_and_pred_of_isMaximalInterval {α : Fin n → Fin n} {p q j : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) (hjp : (j : ℕ) + 1 = p) :
    excess α p = 1 ∧ excess α j = 0 ∧ prefCount α j = 0 := by
  have hj_not : j ∉ excessSet α := h.2.2.1 j hjp
  have hj_le : excess α j ≤ 0 := by
    have : ¬ 1 ≤ excess α j := by simpa [mem_excessSet] using hj_not
    omega
  have hp_ge : 1 ≤ excess α p := (mem_excessSet α p).mp h.left_mem
  have hlt : (j : ℕ) + 1 < n := by omega
  have hstep := excess_eq_succ_add_prefCount_sub_one α j hlt
  have hsucc : (⟨(j : ℕ) + 1, hlt⟩ : Fin n) = p := Fin.ext hjp
  rw [hsucc] at hstep
  omega

/-- At the left endpoint `p` of a maximal interval of `excessSet α`, the excess equals `1`. -/
lemma excess_left_eq_one_of_isMaximalInterval {α : Fin n → Fin n} {p q : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) : excess α p = 1 := by
  have hp_pos : 0 < (p : ℕ) := pos_of_isMaximalInterval_excessSet h
  let j : Fin n := ⟨(p : ℕ) - 1, by omega⟩
  exact (excess_left_and_pred_of_isMaximalInterval h (j := j) (by simp [j]; omega)).1

/-- At the predecessor of the left endpoint of a maximal interval of `excessSet α`, the excess
equals `0`. -/
lemma excess_pred_left_eq_zero_of_isMaximalInterval {α : Fin n → Fin n} {p q : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) :
    ∀ j : Fin n, (j : ℕ) + 1 = p → excess α j = 0 :=
  fun _ hjp ↦ (excess_left_and_pred_of_isMaximalInterval h hjp).2.1

/-- No car prefers the spot immediately preceding the left endpoint of a maximal interval of
`excessSet α`. -/
lemma prefCount_pred_left_eq_zero_of_isMaximalInterval {α : Fin n → Fin n} {p q : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) :
    ∀ j : Fin n, (j : ℕ) + 1 = p → prefCount α j = 0 :=
  fun _ hjp ↦ (excess_left_and_pred_of_isMaximalInterval h hjp).2.2

/-- At the right endpoint `q` of a maximal interval of `excessSet α`, `excess α q + 1` is at most
`prefCount α q`. -/
lemma excess_right_add_one_le_prefCount {α : Fin n → Fin n} {p q : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) :
    excess α q + 1 ≤ (prefCount α q : ℤ) := by
  by_cases hq : (q : ℕ) + 1 < n
  · let r : Fin n := ⟨(q : ℕ) + 1, hq⟩
    have hr_not : r ∉ excessSet α := h.2.2.2 r rfl
    have hr_le : excess α r ≤ 0 := by
      have : ¬ 1 ≤ excess α r := by simpa [mem_excessSet] using hr_not
      omega
    have hstep := excess_eq_succ_add_prefCount_sub_one α q hq
    change excess α q = excess α r + (prefCount α q : ℤ) - 1 at hstep
    omega
  · have hn : 0 < n := q.pos
    have hq_val : (q : ℕ) = n - 1 := by omega
    have hq_last : q = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hq_val
    rw [hq_last, excess_last α hn]
    omega

/-- Natural-number version of `excess_right_add_one_le_prefCount`. -/
lemma excess_right_toNat_add_one_le_prefCount {α : Fin n → Fin n} {p q : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) :
    (excess α q).toNat + 1 ≤ prefCount α q := by
  have h1 : 1 ≤ excess α q := (mem_excessSet α q).mp h.right_mem
  have hle := excess_right_add_one_le_prefCount h
  have hcoe : ((excess α q).toNat : ℤ) = excess α q := Int.toNat_of_nonneg (by omega)
  omega

/-- At the right endpoint `q` of a maximal interval of `excessSet α`, at least two cars prefer
spot `q`. -/
lemma two_le_prefCount_right_of_isMaximalInterval {α : Fin n → Fin n} {p q : Fin n}
    (h : IsMaximalInterval (excessSet α) p q) : 2 ≤ prefCount α q := by
  have h1 : 1 ≤ excess α q := (mem_excessSet α q).mp h.right_mem
  have hle := excess_right_add_one_le_prefCount h
  omega

end MaximalIntervals

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: the all-zeros preference `(0, 0, 0)` (1-indexed `(1, 1, 1)`). -/
def allZerosPref3 : Fin 3 → Fin 3 := fun _ ↦ 0

/-- `allZerosPref3` is a classical parking function. -/
lemma isParkingFunction_allZerosPref3 : IsParkingFunction allZerosPref3 := by
  decide

/-- The excess set of `allZerosPref3` is empty. -/
lemma excessSet_allZerosPref3 : excessSet allZerosPref3 = ∅ :=
  (isParkingFunction_iff_excessSet_eq_empty allZerosPref3).mp
    isParkingFunction_allZerosPref3

/-- Negative witness on `Fin 3`: the preference `![2, 2, 1]` (1-indexed `(3, 3, 2)`). -/
def witnessPref3 : Fin 3 → Fin 3 := ![2, 2, 1]

/-- `witnessPref3` is not a classical parking function. -/
lemma not_isParkingFunction_witnessPref3 : ¬ IsParkingFunction witnessPref3 := by
  decide

/-- The excess set of `witnessPref3` is `{1, 2}` (1-indexed `{2, 3}`). -/
lemma excessSet_witnessPref3 : excessSet witnessPref3 = {1, 2} := by
  decide

/-- `[1, 2]` is a maximal interval of `excessSet witnessPref3`. -/
lemma isMaximalInterval_excessSet_witnessPref3 :
    IsMaximalInterval (excessSet witnessPref3) 1 2 := by
  decide

/-- `[2, 2]` is not a maximal interval of `excessSet witnessPref3`, since `1` also belongs to
`excessSet witnessPref3`. -/
lemma not_isMaximalInterval_excessSet_witnessPref3_singleton :
    ¬ IsMaximalInterval (excessSet witnessPref3) 2 2 := by
  decide

/-- The total positive excess of `witnessPref3` equals `2`. -/
lemma excessSum_witnessPref3 : excessSum witnessPref3 = 2 := by
  decide

/-- Negative witness on `Fin 3` with a singleton excess set: `![2, 2, 0]` (1-indexed `(3, 3, 1)`).
-/
def witnessPref3Singleton : Fin 3 → Fin 3 := ![2, 2, 0]

/-- `witnessPref3Singleton` is not a classical parking function. -/
lemma not_isParkingFunction_witnessPref3Singleton :
    ¬ IsParkingFunction witnessPref3Singleton := by
  decide

/-- The excess set of `witnessPref3Singleton` is `{2}` (1-indexed `{3}`). -/
lemma excessSet_witnessPref3Singleton : excessSet witnessPref3Singleton = {2} := by
  decide

/-- `[2, 2]` is a maximal interval of `excessSet witnessPref3Singleton`. -/
lemma isMaximalInterval_excessSet_witnessPref3Singleton :
    IsMaximalInterval (excessSet witnessPref3Singleton) 2 2 := by
  decide

/-- The total positive excess of `witnessPref3Singleton` equals `1`. -/
lemma excessSum_witnessPref3Singleton : excessSum witnessPref3Singleton = 1 := by
  decide

end Witnesses

end Combinatorics
