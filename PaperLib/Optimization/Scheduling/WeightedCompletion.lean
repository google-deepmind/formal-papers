module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Completion Time, Smith's Rule, and Eastman–Even–Isaacs Bounds

This module develops the theory of weighted total completion time (`∑ w_j C_j`) for single-machine
and identical parallel-machine scheduling (`1 || ∑ w_j C_j` and `P_M || ∑ w_j C_j`):

1. **Weighted Shortest Processing Time (WSPT / Smith's rule) ordering**: `Scheduling.IsWSPT`,
   characterizing job sequences ordered by `w_j p_h ≤ w_h p_j` for `h ≤ j` (and its ratio form
   `p_h / w_h ≤ p_j / w_j` for positive weights), together with the diagonal weighted processing
   cost `Scheduling.diagWeightedCompletion`, the sequential start and completion times
   `Scheduling.strictPrefixProcSum` and `Scheduling.prefixProcSum`, and the single-machine weighted
   completion objective `Scheduling.singleMachineCost`.
2. **Pairwise symmetric decomposition and Smith's optimality theorem (W. E. Smith, 1956)**:
   the triangular decomposition `Scheduling.singleMachineCost_eq_diag_add_sum_lt`, the symmetric
   pairwise minimum identities `Scheduling.singleMachineCost_eq_diag_add_sum_min_of_isWSPT` and
   `Scheduling.singleMachineCost_eq_half_diag_add_half_sum_min_of_isWSPT`, the exact reindexed
   permutation expansion `Scheduling.singleMachineCost_comp_perm_eq`, Smith's permutation optimality
   inequality `Scheduling.singleMachineCost_le_comp_perm` (`Scheduling.smith_rule`), and the lower
   bound `Scheduling.singleMachineCost_le_of_perm_prefix_le` for any completion-time vector
   dominating sequential prefix sums along a permutation.
3. **Eastman–Even–Isaacs parallel-machine bounds (Eastman, Even, and Isaacs, 1964)**:
   - the volume-preservation lower bound
     `Scheduling.one_div_mul_singleMachineCost_le_of_perm_prefix_le`;
   - the machine-partition weighted completion objective `Scheduling.machinePartitionCost`, its
     sum-of-squares telescoping decomposition via `Scheduling.deltaQ`, and the Eastman–Even–Isaacs
     (1964, Theorem 1) Cauchy–Schwarz lower bounds
     `Scheduling.eastman_machinePartition_sub_half_diag_lower_bound`,
     `Scheduling.eastman_machinePartition_lower_bound_with_diag_corr`, and
     `Scheduling.eastman_machinePartition_lower_bound`;
   - the Eastman–Even–Isaacs WSPT parallel-machine upper bounds
     `Scheduling.weightedSum_le_diag_add_strictPrefix_div` and
     `Scheduling.weightedSum_le_diag_add_singleMachineCost_div`.
4. **Concrete benchmark witnesses**: explicit two-job and three-job instances verifying WSPT
   optimality, strict suboptimality of non-WSPT permutations, and strict positivity of the
   Eastman–Even–Isaacs diagonal correction term.

## Main declarations

- **WSPT order and single-machine cost**: `Scheduling.IsWSPT`, `Scheduling.isWSPT_def`,
  `Scheduling.isWSPT_iff`, `Scheduling.isWSPT_iff_div_le`, `Scheduling.diagWeightedCompletion`,
  `Scheduling.diagWeightedCompletion_nonneg`, `Scheduling.diagWeightedCompletion_comp_perm`,
  `Scheduling.prefixProcSum`, `Scheduling.strictPrefixProcSum`,
  `Scheduling.prefixProcSum_eq_strictPrefixProcSum_add`,
  `Scheduling.strictPrefixProcSum_le_prefixProcSum`, `Scheduling.singleMachineCost`,
  `Scheduling.singleMachineCost_nonneg`, `Scheduling.diagWeightedCompletion_le_singleMachineCost`.
- **Smith's rule and pairwise decomposition**:
  `Scheduling.sum_fin_sq_eq_diag_add_lt`,
  `Scheduling.singleMachineCost_eq_diag_add_strictPrefix`,
  `Scheduling.singleMachineCost_eq_diag_add_sum_lt`,
  `Scheduling.singleMachineCost_eq_diag_add_sum_min_of_isWSPT`,
  `Scheduling.singleMachineCost_eq_half_diag_add_half_sum_min_of_isWSPT`,
  `Scheduling.singleMachineCost_comp_perm_eq`,
  `Scheduling.singleMachineCost_le_comp_perm`,
  `Scheduling.smith_rule`,
  `Scheduling.singleMachineCost_le_of_perm_prefix_le`.
- **Eastman–Even–Isaacs parallel-machine bounds**:
  `Scheduling.one_div_mul_singleMachineCost_le_of_perm_prefix_le`,
  `Scheduling.machinePartitionCost`,
  `Scheduling.machinePartitionCost_eq_sum_machines`,
  `Scheduling.deltaQ`,
  `Scheduling.deltaQ_nonneg`,
  `Scheduling.sum_deltaQ_eq_div`,
  `Scheduling.two_mul_machinePartitionCost_sub_diag_eq_sum_sq`,
  `Scheduling.two_mul_singleMachineCost_sub_diag_eq_sum_sq`,
  `Scheduling.eastman_machinePartition_sub_half_diag_lower_bound`,
  `Scheduling.eastman_machinePartition_lower_bound_with_diag_corr`,
  `Scheduling.eastman_machinePartition_lower_bound`,
  `Scheduling.weightedSum_le_diag_add_strictPrefix_div`,
  `Scheduling.weightedSum_le_diag_add_singleMachineCost_div`.

## References

* Ilan Reuven Cohen, Izack Cohen, Iyar Zaks, *Weighted completion time minimization for
  capacitated parallel machines*, arXiv:2105.00440 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Scheduling

open scoped BigOperators

/-! ### Weighted Shortest Processing Time (WSPT) ordering and prefix sums -/

variable {n : ℕ}

/-- A pair of processing-time and weight vectors `(p, w)` on `Fin n` is in Weighted Shortest
Processing Time (WSPT / Smith) order if `w j * p h ≤ w h * p j` whenever `h ≤ j`. -/
@[expose]
def IsWSPT (p w : Fin n → ℝ) : Prop :=
  ∀ h j : Fin n, h ≤ j → w j * p h ≤ w h * p j

lemma isWSPT_def (p w : Fin n → ℝ) :
    IsWSPT p w = (∀ h j : Fin n, h ≤ j → w j * p h ≤ w h * p j) := rfl

lemma isWSPT_iff (p w : Fin n → ℝ) :
    IsWSPT p w ↔ ∀ h j : Fin n, h ≤ j → w j * p h ≤ w h * p j := Iff.rfl

/-- When all job weights are strictly positive, WSPT ordering is equivalent to nondecreasing
ratios `p h / w h ≤ p j / w j` for `h ≤ j`. -/
theorem isWSPT_iff_div_le {p w : Fin n → ℝ} (hw : ∀ j : Fin n, 0 < w j) :
    IsWSPT p w ↔ ∀ h j : Fin n, h ≤ j → p h / w h ≤ p j / w j := by
  rw [isWSPT_iff]
  constructor
  · intro hwspt h j hle
    rw [div_le_div_iff₀ (hw h) (hw j)]
    have := hwspt h j hle
    linarith
  · intro hdiv h j hle
    have := (div_le_div_iff₀ (hw h) (hw j)).mp (hdiv h j hle)
    linarith

/-- The diagonal weighted completion cost `C_n(p, w) = ∑ j, w j * p j` (total weighted processing
time). -/
@[expose]
def diagWeightedCompletion (p w : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, w j * p j

lemma diagWeightedCompletion_def (p w : Fin n → ℝ) :
    diagWeightedCompletion p w = ∑ j : Fin n, w j * p j := rfl

lemma diagWeightedCompletion_apply (p w : Fin n → ℝ) :
    diagWeightedCompletion p w = ∑ j : Fin n, w j * p j := rfl

/-- The diagonal weighted completion cost is nonnegative when processing times and weights are
nonnegative. -/
theorem diagWeightedCompletion_nonneg {p w : Fin n → ℝ}
    (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 ≤ w j) :
    0 ≤ diagWeightedCompletion p w :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hp j)

/-- The diagonal weighted completion cost is invariant under simultaneous permutation of jobs. -/
theorem diagWeightedCompletion_comp_perm (p w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    diagWeightedCompletion (p ∘ σ) (w ∘ σ) = diagWeightedCompletion p w := by
  simpa [diagWeightedCompletion] using
    (Equiv.sum_comp σ fun j : Fin n => w j * p j)

/-- The prefix processing time sum `∑_{h ≤ j} p_h` (sequential completion time of job `j`). -/
@[expose]
def prefixProcSum (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ h : Fin n with h ≤ j, p h

lemma prefixProcSum_def (p : Fin n → ℝ) (j : Fin n) :
    prefixProcSum p j = ∑ h : Fin n with h ≤ j, p h := rfl

lemma prefixProcSum_apply (p : Fin n → ℝ) (j : Fin n) :
    prefixProcSum p j = ∑ h : Fin n with h ≤ j, p h := rfl

/-- The strict prefix processing time sum `∑_{h < j} p_h` (sequential start time of job `j`). -/
@[expose]
def strictPrefixProcSum (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ h : Fin n with h < j, p h

lemma strictPrefixProcSum_def (p : Fin n → ℝ) (j : Fin n) :
    strictPrefixProcSum p j = ∑ h : Fin n with h < j, p h := rfl

lemma strictPrefixProcSum_apply (p : Fin n → ℝ) (j : Fin n) :
    strictPrefixProcSum p j = ∑ h : Fin n with h < j, p h := rfl

/-- Each prefix processing sum decomposes into the strict prefix sum plus the job's own processing
time `p j`. -/
theorem prefixProcSum_eq_strictPrefixProcSum_add (p : Fin n → ℝ) (j : Fin n) :
    prefixProcSum p j = strictPrefixProcSum p j + p j := by
  rw [prefixProcSum, strictPrefixProcSum, Finset.sum_filter, Finset.sum_filter]
  have hpoint :
      ∀ h : Fin n,
        (if h ≤ j then p h else 0) =
          (if h < j then p h else 0) + (if h = j then p h else 0) := by
    intro h
    rcases lt_trichotomy h j with hlt | rfl | hgt
    · simp [le_of_lt hlt, hlt, ne_of_lt hlt]
    · simp
    · simp [not_le_of_gt hgt, not_lt_of_gt hgt, ne_of_gt hgt]
  calc
    (∑ h : Fin n, if h ≤ j then p h else 0)
        = ∑ h : Fin n, ((if h < j then p h else 0) + (if h = j then p h else 0)) :=
      Finset.sum_congr rfl fun h _ => hpoint h
    _ = (∑ h : Fin n, if h < j then p h else 0) +
          (∑ h : Fin n, if h = j then p h else 0) := Finset.sum_add_distrib
    _ = (∑ h : Fin n, if h < j then p h else 0) + p j := by simp

/-- Strict prefix processing sums are nonnegative when processing times are nonnegative. -/
theorem strictPrefixProcSum_nonneg {p : Fin n → ℝ} (hp : ∀ j : Fin n, 0 ≤ p j) (j : Fin n) :
    0 ≤ strictPrefixProcSum p j :=
  Finset.sum_nonneg fun h _ => hp h

/-- Prefix processing sums are nonnegative when processing times are nonnegative. -/
theorem prefixProcSum_nonneg {p : Fin n → ℝ} (hp : ∀ j : Fin n, 0 ≤ p j) (j : Fin n) :
    0 ≤ prefixProcSum p j :=
  Finset.sum_nonneg fun h _ => hp h

/-- The strict prefix processing sum never exceeds the full prefix processing sum when processing
times are nonnegative. -/
theorem strictPrefixProcSum_le_prefixProcSum {p : Fin n → ℝ}
    (hp : ∀ j : Fin n, 0 ≤ p j) (j : Fin n) :
    strictPrefixProcSum p j ≤ prefixProcSum p j := by
  rw [prefixProcSum_eq_strictPrefixProcSum_add]
  linarith [hp j]

/-- The single-machine weighted completion cost `C_1(p, w) = ∑ j, w j * ∑_{h ≤ j} p h`. -/
@[expose]
def singleMachineCost (p w : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, w j * prefixProcSum p j

lemma singleMachineCost_def (p w : Fin n → ℝ) :
    singleMachineCost p w = ∑ j : Fin n, w j * prefixProcSum p j := rfl

lemma singleMachineCost_apply (p w : Fin n → ℝ) :
    singleMachineCost p w = ∑ j : Fin n, w j * prefixProcSum p j := rfl

/-- Single-machine weighted completion cost is nonnegative for nonnegative processing times and
weights. -/
theorem singleMachineCost_nonneg {p w : Fin n → ℝ}
    (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 ≤ w j) :
    0 ≤ singleMachineCost p w :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (prefixProcSum_nonneg hp j)

/-- The single-machine weighted completion cost decomposes into the diagonal weighted completion
cost plus the weighted sum of strict prefix processing sums. -/
theorem singleMachineCost_eq_diag_add_strictPrefix (p w : Fin n → ℝ) :
    singleMachineCost p w =
      diagWeightedCompletion p w + ∑ j : Fin n, w j * strictPrefixProcSum p j := by
  unfold singleMachineCost diagWeightedCompletion
  calc
    (∑ j : Fin n, w j * prefixProcSum p j)
        = ∑ j : Fin n, (w j * p j + w j * strictPrefixProcSum p j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [prefixProcSum_eq_strictPrefixProcSum_add]
      ring
    _ = (∑ j : Fin n, w j * p j) + ∑ j : Fin n, w j * strictPrefixProcSum p j :=
      Finset.sum_add_distrib

/-- The diagonal weighted completion cost is at most the single-machine weighted completion cost
when processing times and weights are nonnegative. -/
theorem diagWeightedCompletion_le_singleMachineCost {p w : Fin n → ℝ}
    (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 ≤ w j) :
    diagWeightedCompletion p w ≤ singleMachineCost p w := by
  rw [singleMachineCost_eq_diag_add_strictPrefix]
  have hnonneg : 0 ≤ ∑ j : Fin n, w j * strictPrefixProcSum p j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (strictPrefixProcSum_nonneg hp j)
  linarith

/-! ### Square decomposition and Smith's rule -/

/-- Any double sum over `Fin n × Fin n` decomposes into the diagonal `h = j` plus the sum over
strictly ordered pairs `h < j` of `f j h + f h j`. -/
theorem sum_fin_sq_eq_diag_add_lt (f : Fin n → Fin n → ℝ) :
    (∑ j : Fin n, ∑ h : Fin n, f j h) =
      (∑ j : Fin n, f j j) + ∑ j : Fin n, ∑ h : Fin n with h < j, (f j h + f h j) := by
  have hpoint :
      ∀ j h : Fin n,
        f j h =
          (if h = j then f j h else 0) +
            ((if h < j then f j h else 0) + (if j < h then f j h else 0)) := by
    intro j h
    rcases lt_trichotomy h j with hlt | rfl | hgt
    · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
    · simp
    · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
  have hdiag : (∑ j : Fin n, ∑ h : Fin n, if h = j then f j h else 0) = ∑ j : Fin n, f j j := by
    refine Finset.sum_congr rfl fun j _ => by simp
  have hswap :
      (∑ j : Fin n, ∑ h : Fin n, if j < h then f j h else 0) =
        ∑ j : Fin n, ∑ h : Fin n, if h < j then f h j else 0 := by
    simpa using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j h : Fin n => if j < h then f j h else 0))
  calc
    (∑ j : Fin n, ∑ h : Fin n, f j h)
        = ∑ j : Fin n, ∑ h : Fin n,
            ((if h = j then f j h else 0) +
              ((if h < j then f j h else 0) + (if j < h then f j h else 0))) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => hpoint j h
    _ = (∑ j : Fin n, ∑ h : Fin n, if h = j then f j h else 0) +
          ((∑ j : Fin n, ∑ h : Fin n, if h < j then f j h else 0) +
            (∑ j : Fin n, ∑ h : Fin n, if j < h then f j h else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = (∑ j : Fin n, f j j) +
          ((∑ j : Fin n, ∑ h : Fin n, if h < j then f j h else 0) +
            (∑ j : Fin n, ∑ h : Fin n, if h < j then f h j else 0)) := by
      rw [hdiag, hswap]
    _ = (∑ j : Fin n, f j j) +
          ∑ j : Fin n, ∑ h : Fin n,
            ((if h < j then f j h else 0) + (if h < j then f h j else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = (∑ j : Fin n, f j j) + ∑ j : Fin n, ∑ h : Fin n with h < j, (f j h + f h j) := by
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs <;> ring

/-- Triangular pairwise expansion of single-machine weighted completion cost. -/
theorem singleMachineCost_eq_diag_add_sum_lt (p w : Fin n → ℝ) :
    singleMachineCost p w =
      diagWeightedCompletion p w + ∑ j : Fin n, ∑ h : Fin n with h < j, w j * p h := by
  rw [singleMachineCost_eq_diag_add_strictPrefix]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [strictPrefixProcSum, Finset.mul_sum]

/-- Under WSPT ordering, the off-diagonal triangular sum equals the sum of pairwise minima
`min (w j * p h) (w h * p j)`. -/
theorem singleMachineCost_eq_diag_add_sum_min_of_isWSPT {p w : Fin n → ℝ} (hwspt : IsWSPT p w) :
    singleMachineCost p w =
      diagWeightedCompletion p w +
        ∑ j : Fin n, ∑ h : Fin n with h < j, min (w j * p h) (w h * p j) := by
  rw [singleMachineCost_eq_diag_add_sum_lt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h hh => ?_
  have hlt : h < j := (Finset.mem_filter.mp hh).2
  exact (min_eq_left (hwspt h j (le_of_lt hlt))).symm

/-- Symmetric full-square representation of single-machine weighted completion cost under WSPT
ordering. -/
theorem singleMachineCost_eq_half_diag_add_half_sum_min_of_isWSPT {p w : Fin n → ℝ}
    (hwspt : IsWSPT p w) :
    singleMachineCost p w =
      (1 / 2 : ℝ) * diagWeightedCompletion p w +
        (1 / 2 : ℝ) * ∑ j : Fin n, ∑ h : Fin n, min (w j * p h) (w h * p j) := by
  rw [singleMachineCost_eq_diag_add_sum_min_of_isWSPT hwspt]
  have hsq := sum_fin_sq_eq_diag_add_lt (fun j h : Fin n => min (w j * p h) (w h * p j))
  have hdiag :
      (∑ j : Fin n, min (w j * p j) (w j * p j)) = diagWeightedCompletion p w := by
    unfold diagWeightedCompletion
    refine Finset.sum_congr rfl fun j _ => min_self (w j * p j)
  have hsymm :
      (∑ j : Fin n, ∑ h : Fin n with h < j,
          (min (w j * p h) (w h * p j) + min (w h * p j) (w j * p h))) =
        2 * ∑ j : Fin n, ∑ h : Fin n with h < j, min (w j * p h) (w h * p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [min_comm (w h * p j) (w j * p h)]
    ring
  rw [hdiag, hsymm] at hsq
  linarith

/-- Reindexed pairwise expansion of `singleMachineCost (p ∘ σ) (w ∘ σ)` for any permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem singleMachineCost_comp_perm_eq (p w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    singleMachineCost (p ∘ σ) (w ∘ σ) =
      diagWeightedCompletion p w +
        ∑ j : Fin n, ∑ h : Fin n with h < j,
          (if σ.symm h < σ.symm j then w j * p h else w h * p j) := by
  have hreindex :
      singleMachineCost (p ∘ σ) (w ∘ σ) =
        ∑ j : Fin n, ∑ h : Fin n,
          (if σ.symm h ≤ σ.symm j then w j * p h else 0) := by
    unfold singleMachineCost prefixProcSum
    calc
      (∑ r : Fin n, w (σ r) * ∑ a : Fin n with a ≤ r, p (σ a))
          = ∑ r : Fin n, ∑ a : Fin n, (if a ≤ r then w (σ r) * p (σ a) else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      _ = ∑ j : Fin n, ∑ a : Fin n, (if a ≤ σ.symm j then w j * p (σ a) else 0) := by
        simpa using
          (Equiv.sum_comp σ.symm fun r : Fin n =>
            ∑ a : Fin n, (if a ≤ r then w (σ r) * p (σ a) else 0)).symm
      _ = ∑ j : Fin n, ∑ h : Fin n, (if σ.symm h ≤ σ.symm j then w j * p h else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simpa using
          (Equiv.sum_comp σ.symm fun a : Fin n =>
            if a ≤ σ.symm j then w j * p (σ a) else 0).symm
  rw [hreindex, sum_fin_sq_eq_diag_add_lt]
  congr 1
  · unfold diagWeightedCompletion
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h hh => ?_
    have hlt : h < j := (Finset.mem_filter.mp hh).2
    have hne : σ.symm h ≠ σ.symm j := σ.symm.injective.ne (ne_of_lt hlt)
    by_cases hσ : σ.symm h < σ.symm j
    · have hle1 : σ.symm h ≤ σ.symm j := le_of_lt hσ
      have hnle2 : ¬ σ.symm j ≤ σ.symm h := not_le_of_gt hσ
      simp [hσ, hle1, hnle2]
    · have hσ' : σ.symm j < σ.symm h := lt_of_le_of_ne (not_lt.mp hσ) hne.symm
      have hnle1 : ¬ σ.symm h ≤ σ.symm j := not_le_of_gt hσ'
      have hle2 : σ.symm j ≤ σ.symm h := le_of_lt hσ'
      simp [hσ, hnle1, hle2]

/-- **Smith's rule** (W. E. Smith, 1956): if `(p, w)` is in WSPT order, then no permutation `σ` of
the jobs can achieve a strictly smaller single-machine weighted completion cost. -/
theorem singleMachineCost_le_comp_perm {p w : Fin n → ℝ} (hwspt : IsWSPT p w)
    (σ : Equiv.Perm (Fin n)) :
    singleMachineCost p w ≤ singleMachineCost (p ∘ σ) (w ∘ σ) := by
  rw [singleMachineCost_eq_diag_add_sum_lt, singleMachineCost_comp_perm_eq]
  gcongr with j _ h hh
  have hlt : h < j := (Finset.mem_filter.mp hh).2
  split_ifs
  · exact le_rfl
  · exact hwspt h j (le_of_lt hlt)

/-- Alias for `singleMachineCost_le_comp_perm`: Smith's optimality rule on a single machine. -/
theorem smith_rule {p w : Fin n → ℝ} (hwspt : IsWSPT p w) (σ : Equiv.Perm (Fin n)) :
    singleMachineCost p w ≤ singleMachineCost (p ∘ σ) (w ∘ σ) :=
  singleMachineCost_le_comp_perm hwspt σ

/-- If `(p, w)` is in WSPT order with nonnegative weights, and a completion-time vector `c`
dominates the sequential prefix processing sums along some permutation `σ`, then
`singleMachineCost p w ≤ ∑ j, w j * c j`. -/
theorem singleMachineCost_le_of_perm_prefix_le {p w c : Fin n → ℝ}
    (hwspt : IsWSPT p w) (hw : ∀ j : Fin n, 0 ≤ w j)
    (σ : Equiv.Perm (Fin n))
    (hc : ∀ r : Fin n, prefixProcSum (p ∘ σ) r ≤ c (σ r)) :
    singleMachineCost p w ≤ ∑ j : Fin n, w j * c j := by
  calc
    singleMachineCost p w ≤ singleMachineCost (p ∘ σ) (w ∘ σ) :=
      singleMachineCost_le_comp_perm hwspt σ
    _ = ∑ r : Fin n, w (σ r) * prefixProcSum (p ∘ σ) r := rfl
    _ ≤ ∑ r : Fin n, w (σ r) * c (σ r) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hc r) (hw (σ r))
    _ = ∑ j : Fin n, w j * c j :=
      Equiv.sum_comp σ fun j : Fin n => w j * c j

/-! ### Eastman–Even–Isaacs parallel-machine bounds -/

/-- **Eastman–Even–Isaacs volume-preservation lower bound**: if `(p, w)` is in WSPT order with
nonnegative weights, `0 < M`, and completion times `c` satisfy
`prefixProcSum (p ∘ σ) r ≤ M * c (σ r)` along a job permutation `σ`, then
`(1 / M) * singleMachineCost p w ≤ ∑ j, w j * c j`. -/
theorem one_div_mul_singleMachineCost_le_of_perm_prefix_le {p w c : Fin n → ℝ} {M : ℕ}
    (hwspt : IsWSPT p w) (hw : ∀ j : Fin n, 0 ≤ w j) (hM : 0 < M)
    (σ : Equiv.Perm (Fin n))
    (hc : ∀ r : Fin n, prefixProcSum (p ∘ σ) r ≤ (M : ℝ) * c (σ r)) :
    (1 / (M : ℝ)) * singleMachineCost p w ≤ ∑ j : Fin n, w j * c j := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hscaled : singleMachineCost p w ≤ ∑ j : Fin n, w j * ((M : ℝ) * c j) :=
    singleMachineCost_le_of_perm_prefix_le (c := fun j => (M : ℝ) * c j) hwspt hw σ hc
  have hfactor :
      (∑ j : Fin n, w j * ((M : ℝ) * c j)) = (M : ℝ) * ∑ j : Fin n, w j * c j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor] at hscaled
  rw [one_div_mul_eq_div, div_le_iff₀' hMpos]
  exact hscaled

/-- The weighted completion cost of processing jobs across `M` identical parallel machines according
to a machine assignment `m : Fin n → Fin M`, where each machine processes its assigned jobs in
increasing index order without idle time. -/
@[expose]
def machinePartitionCost (M : ℕ) (m : Fin n → Fin M) (p w : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, w j * (∑ h : Fin n with h ≤ j ∧ m h = m j, p h)

lemma machinePartitionCost_def (M : ℕ) (m : Fin n → Fin M) (p w : Fin n → ℝ) :
    machinePartitionCost M m p w =
      ∑ j : Fin n, w j * (∑ h : Fin n with h ≤ j ∧ m h = m j, p h) := rfl

lemma machinePartitionCost_apply (M : ℕ) (m : Fin n → Fin M) (p w : Fin n → ℝ) :
    machinePartitionCost M m p w =
      ∑ j : Fin n, w j * (∑ h : Fin n with h ≤ j ∧ m h = m j, p h) := rfl

/-- Fiber decomposition of `machinePartitionCost` by machine index `i : Fin M`. -/
theorem machinePartitionCost_eq_sum_machines (M : ℕ) (m : Fin n → Fin M) (p w : Fin n → ℝ) :
    machinePartitionCost M m p w =
      ∑ i : Fin M, ∑ j : Fin n with m j = i,
        w j * (∑ h : Fin n with h ≤ j ∧ m h = i, p h) := by
  unfold machinePartitionCost
  calc
    (∑ j : Fin n, w j * (∑ h : Fin n with h ≤ j ∧ m h = m j, p h))
        = ∑ j : Fin n, ∑ i : Fin M,
            (if m j = i then w j * (∑ h : Fin n with h ≤ j ∧ m h = i, p h) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    _ = ∑ i : Fin M, ∑ j : Fin n,
          (if m j = i then w j * (∑ h : Fin n with h ≤ j ∧ m h = i, p h) else 0) :=
      Finset.sum_comm
    _ = ∑ i : Fin M, ∑ j : Fin n with m j = i,
          w j * (∑ h : Fin n with h ≤ j ∧ m h = i, p h) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]

/-- The successive WSPT ratio increment `Δq_k`, defined as `p_0 / w_0` at `k = 0` and
`p_k / w_k - p_{k - 1} / w_{k - 1}` for `k > 0`. -/
@[expose]
noncomputable def deltaQ (p w : Fin n → ℝ) (k : Fin n) : ℝ :=
  if hk : (k : ℕ) = 0 then
    p k / w k
  else
    p k / w k - p ⟨(k : ℕ) - 1, by omega⟩ / w ⟨(k : ℕ) - 1, by omega⟩

/-- Under WSPT ordering with nonnegative processing times and positive weights, every ratio
increment `deltaQ p w k` is nonnegative. -/
theorem deltaQ_nonneg {p w : Fin n → ℝ} (hwspt : IsWSPT p w)
    (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 < w j) (k : Fin n) :
    0 ≤ deltaQ p w k := by
  unfold deltaQ
  split_ifs with hk
  · exact div_nonneg (hp k) (le_of_lt (hw k))
  · have hle : (⟨(k : ℕ) - 1, by omega⟩ : Fin n) ≤ k := by
      change (k : ℕ) - 1 ≤ (k : ℕ)
      omega
    have hdiv := (isWSPT_iff_div_le hw).mp hwspt ⟨(k : ℕ) - 1, by omega⟩ k hle
    linarith

/-- Telescoping identity for `deltaQ`: for every `r : Fin n`, summing `deltaQ p w k` over `k ≤ r`
recovers the ratio `p r / w r`. -/
theorem sum_deltaQ_eq_div (p w : Fin n → ℝ) (r : Fin n) :
    (∑ k : Fin n, if k ≤ r then deltaQ p w k else 0) = p r / w r := by
  rcases r with ⟨m, hm⟩
  induction m with
  | zero =>
    have hpoint :
        ∀ k : Fin n,
          (if k ≤ (⟨0, hm⟩ : Fin n) then deltaQ p w k else 0) =
            (if k = (⟨0, hm⟩ : Fin n) then deltaQ p w k else 0) := by
      intro k
      have hiff : k ≤ (⟨0, hm⟩ : Fin n) ↔ k = (⟨0, hm⟩ : Fin n) := by
        refine ⟨fun hle => ?_, fun h => h ▸ le_rfl⟩
        ext; change (k : ℕ) = 0; have : (k : ℕ) ≤ 0 := hle; omega
      simp [hiff]
    calc
      (∑ k : Fin n, if k ≤ (⟨0, hm⟩ : Fin n) then deltaQ p w k else 0)
          = ∑ k : Fin n, if k = (⟨0, hm⟩ : Fin n) then deltaQ p w k else 0 :=
        Finset.sum_congr rfl fun k _ => hpoint k
      _ = deltaQ p w ⟨0, hm⟩ := by simp
      _ = p ⟨0, hm⟩ / w ⟨0, hm⟩ := by simp [deltaQ]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    let r' : Fin n := ⟨m, hm'⟩
    let r : Fin n := ⟨m + 1, hm⟩
    have hsplit :
        ∀ k : Fin n,
          (if k ≤ r then deltaQ p w k else 0) =
            (if k ≤ r' then deltaQ p w k else 0) + (if k = r then deltaQ p w k else 0) := by
      intro k
      by_cases hkr : k = r
      · subst hkr
        have hnle : ¬ r ≤ r' := by change ¬ (m + 1 ≤ m); omega
        simp [hnle]
      · have hiff : k ≤ r ↔ k ≤ r' := by
          have hne : (k : ℕ) ≠ m + 1 := fun hval => hkr (Fin.ext hval)
          exact ⟨fun hle => by have : (k : ℕ) ≤ m + 1 := hle; change (k : ℕ) ≤ m; omega,
            fun hle => by have : (k : ℕ) ≤ m := hle; change (k : ℕ) ≤ m + 1; omega⟩
        simp [hkr, hiff]
    calc
      (∑ k : Fin n, if k ≤ r then deltaQ p w k else 0)
          = ∑ k : Fin n,
              ((if k ≤ r' then deltaQ p w k else 0) + (if k = r then deltaQ p w k else 0)) :=
        Finset.sum_congr rfl fun k _ => hsplit k
      _ = (∑ k : Fin n, if k ≤ r' then deltaQ p w k else 0) +
            (∑ k : Fin n, if k = r then deltaQ p w k else 0) :=
        Finset.sum_add_distrib
      _ = p r' / w r' + deltaQ p w r := by dsimp [r']; rw [ih hm']; simp
      _ = p r / w r := by
        have hdelta : deltaQ p w r = p r / w r - p r' / w r' := by simp [deltaQ, r, r']
        rw [hdelta]; ring

/-- For positive weights, `w (max h j) * p (min h j)` expands into a telescoping sum over
`k ≤ h ∧ k ≤ j` of `deltaQ p w k * (w h * w j)`. -/
theorem weight_max_mul_proc_min_eq_sum_deltaQ {p w : Fin n → ℝ}
    (hw : ∀ j : Fin n, 0 < w j) (h j : Fin n) :
    w (max h j) * p (min h j) =
      ∑ k : Fin n, if k ≤ h ∧ k ≤ j then deltaQ p w k * (w h * w j) else 0 := by
  have hprod :
      w (max h j) * p (min h j) = (p (min h j) / w (min h j)) * (w h * w j) := by
    rcases le_total h j with hle | hle
    · have hwh : w h ≠ 0 := ne_of_gt (hw h)
      rw [max_eq_right hle, min_eq_left hle]
      field_simp [hwh]
    · have hwj : w j ≠ 0 := ne_of_gt (hw j)
      rw [max_eq_left hle, min_eq_right hle]
      field_simp [hwj]
  rw [hprod, ← sum_deltaQ_eq_div p w (min h j), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [le_min_iff]
  split_ifs <;> ring

/-- Exact sum-of-squares decomposition of
`2 * machinePartitionCost M m p w - diagWeightedCompletion p w`
in terms of the WSPT ratio increments `deltaQ p w k`. -/
theorem two_mul_machinePartitionCost_sub_diag_eq_sum_sq
    (M : ℕ) (m : Fin n → Fin M) {p w : Fin n → ℝ} (hw : ∀ j : Fin n, 0 < w j) :
    2 * machinePartitionCost M m p w - diagWeightedCompletion p w =
      ∑ k : Fin n, deltaQ p w k *
        ∑ i : Fin M, (∑ j : Fin n with k ≤ j ∧ m j = i, w j) ^ 2 := by
  have hpart :
      machinePartitionCost M m p w =
        diagWeightedCompletion p w +
          ∑ j : Fin n, ∑ h : Fin n with h < j,
            (if m h = m j then w j * p h else 0) := by
    have hrew :
        machinePartitionCost M m p w =
          ∑ j : Fin n, ∑ h : Fin n, (if h ≤ j ∧ m h = m j then w j * p h else 0) := by
      unfold machinePartitionCost
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs <;> ring
    rw [hrew, sum_fin_sq_eq_diag_add_lt]
    congr 1
    · unfold diagWeightedCompletion
      refine Finset.sum_congr rfl fun j _ => by simp
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h hh => ?_
      have hlt : h < j := (Finset.mem_filter.mp hh).2
      have hle : h ≤ j := le_of_lt hlt
      have hnle : ¬ j ≤ h := not_le_of_gt hlt
      simp [hle, hnle]
  have hsymm_sq :
      (∑ j : Fin n, ∑ h : Fin n,
          (if m h = m j then w (max h j) * p (min h j) else 0)) =
        2 * machinePartitionCost M m p w - diagWeightedCompletion p w := by
    rw [sum_fin_sq_eq_diag_add_lt]
    have hdiag :
        (∑ j : Fin n, (if m j = m j then w (max j j) * p (min j j) else 0)) =
          diagWeightedCompletion p w := by
      unfold diagWeightedCompletion
      refine Finset.sum_congr rfl fun j _ => by simp
    have hoff :
        (∑ j : Fin n, ∑ h : Fin n with h < j,
            ((if m h = m j then w (max h j) * p (min h j) else 0) +
              (if m j = m h then w (max j h) * p (min j h) else 0))) =
          2 * ∑ j : Fin n, ∑ h : Fin n with h < j,
            (if m h = m j then w j * p h else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hlt : h < j := (Finset.mem_filter.mp hh).2
      have hle : h ≤ j := le_of_lt hlt
      rw [max_eq_right hle, min_eq_left hle, max_eq_left hle, min_eq_right hle]
      by_cases hm : m h = m j
      · simp [hm]
        ring
      · have hm' : ¬ m j = m h := fun h' => hm h'.symm
        simp [hm, hm']
    rw [hdiag, hoff, hpart]
    ring
  rw [← hsymm_sq]
  let F (k : Fin n) (i : Fin M) (j h : Fin n) : ℝ :=
    if (k ≤ h ∧ m h = i) ∧ (k ≤ j ∧ m j = i) then deltaQ p w k * (w h * w j) else 0
  have hfiber :
      ∀ j h : Fin n,
        (if m h = m j then w (max h j) * p (min h j) else 0) =
          ∑ k : Fin n, ∑ i : Fin M, F k i j h := by
    intro j h
    rw [weight_max_mul_proc_min_eq_sum_deltaQ hw h j]
    by_cases hmhj : m h = m j
    · simp only [hmhj, ↓reduceIte, F]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsum_i :
          (∑ i : Fin M,
              if (k ≤ h ∧ m j = i) ∧ (k ≤ j ∧ m j = i) then
                deltaQ p w k * (w h * w j)
              else 0) =
            ∑ i : Fin M,
              if i = m j then
                (if k ≤ h ∧ k ≤ j then deltaQ p w k * (w h * w j) else 0)
              else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = m j
        · subst hi; simp
        · have h1 : ¬ m j = i := fun h' => hi h'.symm
          simp [hi, h1]
      rw [hsum_i]; simp
    · simp only [hmhj, ↓reduceIte, F]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((k ≤ h ∧ m h = i) ∧ (k ≤ j ∧ m j = i)) := by
        rintro ⟨⟨_, hi1⟩, ⟨_, hi2⟩⟩; exact hmhj (hi1.trans hi2.symm)
      simp [hnot]
  calc
    (∑ j : Fin n, ∑ h : Fin n,
        (if m h = m j then w (max h j) * p (min h j) else 0))
        = ∑ j : Fin n, ∑ h : Fin n, ∑ k : Fin n, ∑ i : Fin M, F k i j h :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => hfiber j h
    _ = ∑ k : Fin n, ∑ i : Fin M, ∑ j : Fin n, ∑ h : Fin n, F k i j h := by
      rw [Finset.sum_comm]
      calc
        (∑ h : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin M, F k i j h)
            = ∑ h : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin M, F k i j h :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ h : Fin n, ∑ j : Fin n, ∑ i : Fin M, F k i j h := Finset.sum_comm
        _ = ∑ k : Fin n, ∑ h : Fin n, ∑ i : Fin M, ∑ j : Fin n, F k i j h :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin M, ∑ h : Fin n, ∑ j : Fin n, F k i j h :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin M, ∑ j : Fin n, ∑ h : Fin n, F k i j h :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin n, deltaQ p w k *
          ∑ i : Fin M, (∑ j : Fin n with k ≤ j ∧ m j = i, w j) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfactor :
          (∑ j : Fin n, ∑ h : Fin n, F k i j h) =
            deltaQ p w k *
              ((∑ j : Fin n, if k ≤ j ∧ m j = i then w j else 0) *
                (∑ h : Fin n, if k ≤ h ∧ m h = i then w h else 0)) := by
        dsimp [F]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hj : k ≤ j ∧ m j = i <;> by_cases hh : k ≤ h ∧ m h = i
        · simp only [hj, hh, and_self, ↓reduceIte]; ring
        · simp only [hj, hh, false_and, ↓reduceIte, mul_zero]
        · simp only [hj, hh, and_false, ↓reduceIte, zero_mul, mul_zero]
        · simp only [hj, hh, and_false, ↓reduceIte, mul_zero]
      rw [hfactor, Finset.sum_filter, sq]

/-- Specializing `two_mul_machinePartitionCost_sub_diag_eq_sum_sq` to a single machine gives the
sum-of-squares expansion of `2 * singleMachineCost p w - diagWeightedCompletion p w`. -/
theorem two_mul_singleMachineCost_sub_diag_eq_sum_sq
    {p w : Fin n → ℝ} (hw : ∀ j : Fin n, 0 < w j) :
    2 * singleMachineCost p w - diagWeightedCompletion p w =
      ∑ k : Fin n, deltaQ p w k * (∑ j : Fin n with k ≤ j, w j) ^ 2 := by
  have hm1 :
      machinePartitionCost 1 (fun _ : Fin n => (0 : Fin 1)) p w = singleMachineCost p w := by
    simp [machinePartitionCost, singleMachineCost, prefixProcSum]
  have h1 :=
    two_mul_machinePartitionCost_sub_diag_eq_sum_sq 1 (fun _ : Fin n => (0 : Fin 1)) (p := p) hw
  rw [hm1] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- Finite Cauchy–Schwarz inequality on `Fin M`:
`(∑ i : Fin M, x i) ^ 2 ≤ M * ∑ i : Fin M, (x i) ^ 2`. -/
theorem sq_sum_fin_le_card_mul_sum_sq {M : ℕ} (x : Fin M → ℝ) :
    (∑ i : Fin M, x i) ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, (x i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (x i - x j)
  have hexpand :
      (∑ i : Fin M, ∑ j : Fin M, (x i - x j) ^ 2) =
        2 * ((M : ℝ) * ∑ i : Fin M, (x i) ^ 2) - 2 * (∑ i : Fin M, x i) ^ 2 := by
    have hpoint :
        ∀ i j : Fin M, (x i - x j) ^ 2 = (x i ^ 2 + x j ^ 2) - 2 * (x i * x j) := by
      intro i j
      ring
    have h1 :
        (∑ i : Fin M, ∑ j : Fin M, x i ^ 2) = (M : ℝ) * ∑ i : Fin M, x i ^ 2 := by
      simp [Finset.mul_sum]
    have h2 :
        (∑ i : Fin M, ∑ j : Fin M, x j ^ 2) = (M : ℝ) * ∑ i : Fin M, x i ^ 2 := by
      simp
    have h3 :
        (∑ i : Fin M, ∑ j : Fin M, 2 * (x i * x j)) = 2 * (∑ i : Fin M, x i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    calc
      (∑ i : Fin M, ∑ j : Fin M, (x i - x j) ^ 2)
          = ∑ i : Fin M, ∑ j : Fin M, ((x i ^ 2 + x j ^ 2) - 2 * (x i * x j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpoint i j
      _ = ((∑ i : Fin M, ∑ j : Fin M, x i ^ 2) + (∑ i : Fin M, ∑ j : Fin M, x j ^ 2)) -
            (∑ i : Fin M, ∑ j : Fin M, 2 * (x i * x j)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * ((M : ℝ) * ∑ i : Fin M, (x i) ^ 2) - 2 * (∑ i : Fin M, x i) ^ 2 := by
        rw [h1, h2, h3]
        ring
  linarith

/-- **Eastman–Even–Isaacs Theorem 1** (Eastman, Even, and Isaacs, 1964): under WSPT order with
nonnegative processing times, positive weights, and `0 < M`, every machine assignment
`m : Fin n → Fin M` satisfies
`(1 / M) * (singleMachineCost p w - (1 / 2) * diagWeightedCompletion p w) ≤
  machinePartitionCost M m p w - (1 / 2) * diagWeightedCompletion p w`. -/
theorem eastman_machinePartition_sub_half_diag_lower_bound
    {M : ℕ} (m : Fin n → Fin M) {p w : Fin n → ℝ}
    (hwspt : IsWSPT p w) (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 < w j)
    (hM : 0 < M) :
    (1 / (M : ℝ)) * (singleMachineCost p w - (1 / 2 : ℝ) * diagWeightedCompletion p w) ≤
      machinePartitionCost M m p w - (1 / 2 : ℝ) * diagWeightedCompletion p w := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum_le :
      2 * singleMachineCost p w - diagWeightedCompletion p w ≤
        (M : ℝ) * (2 * machinePartitionCost M m p w - diagWeightedCompletion p w) := by
    rw [two_mul_singleMachineCost_sub_diag_eq_sum_sq hw,
      two_mul_machinePartitionCost_sub_diag_eq_sum_sq M m hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpart_k :
        (∑ j : Fin n with k ≤ j, w j) =
          ∑ i : Fin M, ∑ j : Fin n with k ≤ j ∧ m j = i, w j := by
      calc
        (∑ j : Fin n with k ≤ j, w j)
            = ∑ j : Fin n, if k ≤ j then w j else 0 := by rw [Finset.sum_filter]
        _ = ∑ j : Fin n, ∑ i : Fin M, if k ≤ j ∧ m j = i then w j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have :
              (∑ i : Fin M, if k ≤ j ∧ m j = i then w j else 0) =
                ∑ i : Fin M, if i = m j then (if k ≤ j then w j else 0) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i = m j
            · subst hi; simp
            · have h1 : ¬ m j = i := fun h' => hi h'.symm
              simp [hi, h1]
          rw [this]; simp
        _ = ∑ i : Fin M, ∑ j : Fin n, if k ≤ j ∧ m j = i then w j else 0 := Finset.sum_comm
        _ = ∑ i : Fin M, ∑ j : Fin n with k ≤ j ∧ m j = i, w j := by
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hpart_k]
    have hcs := sq_sum_fin_le_card_mul_sum_sq
      (fun i : Fin M => ∑ j : Fin n with k ≤ j ∧ m j = i, w j)
    have hdk : 0 ≤ deltaQ p w k := deltaQ_nonneg hwspt hp hw k
    calc
      deltaQ p w k * (∑ i : Fin M, ∑ j : Fin n with k ≤ j ∧ m j = i, w j) ^ 2
          ≤ deltaQ p w k * ((M : ℝ) * ∑ i : Fin M, (∑ j : Fin n with k ≤ j ∧ m j = i, w j) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hdk
      _ = (M : ℝ) * (deltaQ p w k * ∑ i : Fin M, (∑ j : Fin n with k ≤ j ∧ m j = i, w j) ^ 2) := by
        ring
  have h2 :
      singleMachineCost p w - (1 / 2 : ℝ) * diagWeightedCompletion p w ≤
        (M : ℝ) * (machinePartitionCost M m p w - (1 / 2 : ℝ) * diagWeightedCompletion p w) := by
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀' hMpos]
  exact h2

/-- Rearranging Eastman–Even–Isaacs Theorem 1 yields the lower bound with explicit nonnegative
diagonal correction `((M - 1) / (2 M)) * diagWeightedCompletion p w`. -/
theorem eastman_machinePartition_lower_bound_with_diag_corr
    {M : ℕ} (m : Fin n → Fin M) {p w : Fin n → ℝ}
    (hwspt : IsWSPT p w) (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 < w j)
    (hM : 0 < M) :
    (1 / (M : ℝ)) * singleMachineCost p w +
        (((M : ℝ) - 1) / (2 * (M : ℝ))) * diagWeightedCompletion p w ≤
      machinePartitionCost M m p w := by
  have h := eastman_machinePartition_sub_half_diag_lower_bound m hwspt hp hw hM
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hid :
      (1 / (M : ℝ)) * (singleMachineCost p w - (1 / 2 : ℝ) * diagWeightedCompletion p w) +
          (1 / 2 : ℝ) * diagWeightedCompletion p w =
        (1 / (M : ℝ)) * singleMachineCost p w +
          (((M : ℝ) - 1) / (2 * (M : ℝ))) * diagWeightedCompletion p w := by
    field_simp [hMne]; ring
  linarith

/-- Corollary of Eastman–Even–Isaacs Theorem 1: for any machine assignment `m : Fin n → Fin M`
under WSPT order with nonnegative processing times, positive weights, and `0 < M`,
`(1 / M) * singleMachineCost p w ≤ machinePartitionCost M m p w`. -/
theorem eastman_machinePartition_lower_bound
    {M : ℕ} (m : Fin n → Fin M) {p w : Fin n → ℝ}
    (hwspt : IsWSPT p w) (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 < w j)
    (hM : 0 < M) :
    (1 / (M : ℝ)) * singleMachineCost p w ≤ machinePartitionCost M m p w := by
  have h := eastman_machinePartition_lower_bound_with_diag_corr m hwspt hp hw hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hM
  have hdiag : 0 ≤ diagWeightedCompletion p w :=
    diagWeightedCompletion_nonneg hp (fun j => le_of_lt (hw j))
  have hcorr : 0 ≤ (((M : ℝ) - 1) / (2 * (M : ℝ))) * diagWeightedCompletion p w :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hdiag
  linarith

/-- **Eastman–Even–Isaacs WSPT parallel-machine upper bound (strict-prefix form)**: if weights are
nonnegative and each job `j` completes by `c j ≤ p j + (1 / M) * strictPrefixProcSum p j`, then
`∑ j, w j * c j ≤ diagWeightedCompletion p w + (1 / M) * ∑ j, w j * strictPrefixProcSum p j`. -/
theorem weightedSum_le_diag_add_strictPrefix_div
    {p w c : Fin n → ℝ} {M : ℕ}
    (hw : ∀ j : Fin n, 0 ≤ w j)
    (hc : ∀ j : Fin n, c j ≤ p j + (1 / (M : ℝ)) * strictPrefixProcSum p j) :
    (∑ j : Fin n, w j * c j) ≤
      diagWeightedCompletion p w +
        (1 / (M : ℝ)) * ∑ j : Fin n, w j * strictPrefixProcSum p j := by
  calc
    (∑ j : Fin n, w j * c j)
        ≤ ∑ j : Fin n, w j * (p j + (1 / (M : ℝ)) * strictPrefixProcSum p j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hw j)
    _ = (∑ j : Fin n, w j * p j) +
          (1 / (M : ℝ)) * ∑ j : Fin n, w j * strictPrefixProcSum p j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring

/-- **Eastman–Even–Isaacs WSPT parallel-machine upper bound**: if processing times and weights are
nonnegative and each job `j` completes by `c j ≤ p j + (1 / M) * strictPrefixProcSum p j`, then
`∑ j, w j * c j ≤ diagWeightedCompletion p w + (1 / M) * singleMachineCost p w`. -/
theorem weightedSum_le_diag_add_singleMachineCost_div
    {p w c : Fin n → ℝ} {M : ℕ}
    (hp : ∀ j : Fin n, 0 ≤ p j) (hw : ∀ j : Fin n, 0 ≤ w j)
    (hc : ∀ j : Fin n, c j ≤ p j + (1 / (M : ℝ)) * strictPrefixProcSum p j) :
    (∑ j : Fin n, w j * c j) ≤
      diagWeightedCompletion p w + (1 / (M : ℝ)) * singleMachineCost p w := by
  have h1 := weightedSum_le_diag_add_strictPrefix_div hw hc
  have h2 :
      (1 / (M : ℝ)) * (∑ j : Fin n, w j * strictPrefixProcSum p j) ≤
        (1 / (M : ℝ)) * singleMachineCost p w := by
    have hMnonneg : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hMnonneg
    rw [singleMachineCost_eq_diag_add_strictPrefix]
    have hdiag : 0 ≤ diagWeightedCompletion p w := diagWeightedCompletion_nonneg hp hw
    linarith
  linarith

/-! ### Concrete benchmark examples and non-vacuity checks -/

/-- Two-job benchmark processing times `p = (1, 2)` in strict WSPT order
(`p_0 / w_0 = 1/2 < 2/1 = p_1 / w_1`). -/
@[expose]
def benchmarkProc2 (j : Fin 2) : ℝ := if (j : ℕ) = 0 then 1 else 2

/-- Two-job benchmark weights `w = (2, 1)`. -/
@[expose]
def benchmarkWeight2 (j : Fin 2) : ℝ := if (j : ℕ) = 0 then 2 else 1

/-- The benchmark pair `(benchmarkProc2, benchmarkWeight2)` satisfies `IsWSPT`. -/
theorem isWSPT_benchmark2 : IsWSPT benchmarkProc2 benchmarkWeight2 := by
  intro h j hle
  have h14 : (1 : ℝ) ≤ 2 * 2 := by norm_num
  fin_cases h <;> fin_cases j <;>
    simp [benchmarkProc2, benchmarkWeight2, h14] at hle ⊢

/-- Reversing the two benchmark jobs violates `IsWSPT`, confirming that `IsWSPT` is
non-tautological. -/
theorem not_isWSPT_benchmark2_swap :
    ¬ IsWSPT (benchmarkProc2 ∘ Equiv.swap (0 : Fin 2) 1)
        (benchmarkWeight2 ∘ Equiv.swap (0 : Fin 2) 1) := by
  intro hwspt
  have h01 := hwspt 0 1 (by decide)
  simp [benchmarkProc2, benchmarkWeight2] at h01
  norm_num at h01

/-- On `(benchmarkProc2, benchmarkWeight2)`, the WSPT order achieves `singleMachineCost = 5`, while
the swapped permutation has strictly larger cost `8`. -/
theorem singleMachineCost_benchmark2_lt_swap :
    singleMachineCost benchmarkProc2 benchmarkWeight2 = 5 ∧
      singleMachineCost (benchmarkProc2 ∘ Equiv.swap (0 : Fin 2) 1)
        (benchmarkWeight2 ∘ Equiv.swap (0 : Fin 2) 1) = 8 := by
  constructor
  · simp [singleMachineCost, prefixProcSum, Fin.sum_univ_two, Finset.sum_filter,
      benchmarkProc2, benchmarkWeight2]
    norm_num
  · simp [singleMachineCost, prefixProcSum, Fin.sum_univ_two, Finset.sum_filter,
      benchmarkProc2, benchmarkWeight2]
    norm_num

/-- Three-job benchmark processing times `p = (1, 2, 3)` and unit weights `w = (1, 1, 1)`. -/
@[expose]
def benchmarkProc3 (j : Fin 3) : ℝ := ((j : ℕ) : ℝ) + 1

/-- Three-job unit weights `w = (1, 1, 1)`. -/
@[expose]
def benchmarkWeight3 (_ : Fin 3) : ℝ := 1

/-- The three-job benchmark `(benchmarkProc3, benchmarkWeight3)` satisfies `IsWSPT`. -/
theorem isWSPT_benchmark3 : IsWSPT benchmarkProc3 benchmarkWeight3 := by
  intro h j hle
  simpa [benchmarkProc3, benchmarkWeight3] using hle

/-- Cyclic two-machine assignment `m(j) = j mod 2` for `Fin 3`, witnessing the
Eastman–Even–Isaacs two-machine partition lower bound on `Fin 3`. -/
@[expose]
def benchmarkAssign3 (j : Fin 3) : Fin 2 := ⟨(j : ℕ) % 2, Nat.mod_lt _ (by decide)⟩

/-- On `(benchmarkProc3, benchmarkWeight3)`, `diagWeightedCompletion = 6`,
`singleMachineCost = 10`, and the two-machine cyclic partition achieves
`machinePartitionCost = 7`, strictly exceeding `(1 / 2) * singleMachineCost = 5` and
tightening to the Eastman–Even–Isaacs corrected lower bound `5 + (1 / 4) * 6 = 13 / 2`. -/
theorem eastman_benchmark3_values :
    diagWeightedCompletion benchmarkProc3 benchmarkWeight3 = 6 ∧
      singleMachineCost benchmarkProc3 benchmarkWeight3 = 10 ∧
      machinePartitionCost 2 benchmarkAssign3 benchmarkProc3 benchmarkWeight3 = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [diagWeightedCompletion, Fin.sum_univ_three, benchmarkProc3, benchmarkWeight3]
    norm_num
  · simp [singleMachineCost, prefixProcSum, Fin.sum_univ_three, Finset.sum_filter,
      benchmarkProc3, benchmarkWeight3]
    norm_num
  · simp [machinePartitionCost, Fin.sum_univ_three, Finset.sum_filter,
      benchmarkAssign3, benchmarkProc3, benchmarkWeight3]
    norm_num

end Scheduling
