module

public import PaperLib.Combinatorics.Enumerative.RectangularPartition
public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.Young.BoxGeneratingSeries
import PaperLib.RingTheory.HabiroRing.QMultinomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.Fin.StrictAnti

/-!
# Bounded-Length Partitions, Rothe's $q$-Binomial Theorem, and Moment Derivatives

This module develops bounded-length and strict exact-length restricted integer partition counts on
`Nat.Partition`, constructs the staircase-shift bijection identifying strict bounded-length
partitions with ordinary bounded-length partitions, proves the Gaussian $q$-binomial generating
function, Euler's finite-subset product expansion, and Rothe's $q$-binomial theorem over arbitrary
commutative semirings, and derives exact first and second derivatives at $q = 1$ together with the
resulting weighted partition moment identities.

## Main declarations

- `Nat.Partition.boundedLenCount`, `Nat.Partition.strictExactLenCount`: counts of partitions of
  `w` into at most `ℓ` parts (respectively, `ℓ` distinct parts) lying in `S : Set ℕ`.
- `Nat.Partition.boundedLenIccEquivRectPartitions`, `Nat.Partition.boundedLenCount_Icc_comm`,
  `Nat.Partition.boundedLenCount_Icc_sub`: equivalence with `rectPartitions`, Ferrers conjugation
  symmetry, and box-complement symmetry on `{1, ..., m}`.
- `Nat.Partition.strictPartitionIccEquivRect`, `Nat.Partition.strictPartitionEquivBoundedLen`,
  `Nat.Partition.strictExactLenCount_Icc_eq_boundedLenCount`,
  `Nat.Partition.strictExactLenCount_Icc_add_tri`, `Nat.Partition.strictExactLenCount_Icc_sub`:
  the staircase-shift bijection and symmetry formulas for strict exact-length partitions.
- `QAnalogue.sum_boundedLenCount_mul_pow`, `QAnalogue.coeff_polyQBinom`,
  `QAnalogue.coeff_polyQBinom_sub`: Gaussian $q$-binomial generating polynomial and coefficient
  palindromy.
- `QAnalogue.prod_one_add_mul_pow_eq_sum_powerset`,
  `QAnalogue.coeff_coeff_prod_one_add_X_mul_C_X_pow`, `QAnalogue.rothe_qBinomial`,
  `QAnalogue.rothe_qBinomial_poly`, `QAnalogue.sum_strictExactLenCount_mul_pow`,
  `QAnalogue.rothe_qBinomial_eval_one`, `QAnalogue.coeff_prod_one_add_sub_self`: Euler's strict
  partition product, Rothe's $q$-binomial theorem, and its $q = 1$ specialization.
- `QAnalogue.two_mul_eval_derivative_pow_mul_polyQBinom_one`,
  `QAnalogue.twelve_mul_eval_derivative_X_mul_derivative_pow_mul_polyQBinom_one`,
  `QAnalogue.deriv_pow_mul_qBinom_one`, `QAnalogue.deriv_mul_deriv_pow_mul_qBinom_one`,
  `QAnalogue.sum_mul_strictExactLenCount`, `QAnalogue.sum_sq_mul_strictExactLenCount`,
  `QAnalogue.sum_mul_boundedLenCount`, `QAnalogue.sum_sq_mul_boundedLenCount`: exact first and
  second $q$-derivatives at $q = 1$ and weighted partition moments.

## References

* Andrew V. Sills, *On integer partitions and the Wilcoxon rank-sum statistic*, arXiv:2409.05741
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset Polynomial

namespace Nat.Partition

/-! ### Bounded-Length and Strict Exact-Length Partition Counts -/

/-- The number of integer partitions of `w` with at most `ℓ` parts, all belonging to `S`. -/
noncomputable def boundedLenCount (ℓ w : ℕ) (S : Set ℕ) : ℕ :=
  {p : Nat.Partition w | p.parts.card ≤ ℓ ∧ ∀ a ∈ p.parts, a ∈ S}.ncard

/-- Explicit unfolding of `Nat.Partition.boundedLenCount`. -/
theorem boundedLenCount_def (ℓ w : ℕ) (S : Set ℕ) :
    boundedLenCount ℓ w S =
      {p : Nat.Partition w | p.parts.card ≤ ℓ ∧ ∀ a ∈ p.parts, a ∈ S}.ncard := rfl

/-- For a decidable membership predicate `(· ∈ S)`, `boundedLenCount ℓ w S` equals the
cardinality of the corresponding filtered `Finset` on `Nat.Partition w`. -/
theorem boundedLenCount_eq_card_filter (ℓ w : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    boundedLenCount ℓ w S =
      (Finset.univ.filter fun p : Nat.Partition w ↦
        p.parts.card ≤ ℓ ∧ ∀ a ∈ p.parts, a ∈ S).card := by
  rw [boundedLenCount_def, ← Set.ncard_coe_finset]
  congr 1; ext p; simp

/-- The number of integer partitions of `w` into `ℓ` pairwise distinct parts, all belonging to
`S`. -/
noncomputable def strictExactLenCount (w ℓ : ℕ) (S : Set ℕ) : ℕ :=
  {p : Nat.Partition w | p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ S}.ncard

/-- Explicit unfolding of `Nat.Partition.strictExactLenCount`. -/
theorem strictExactLenCount_def (w ℓ : ℕ) (S : Set ℕ) :
    strictExactLenCount w ℓ S =
      {p : Nat.Partition w | p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ S}.ncard := rfl

/-- For a decidable membership predicate `(· ∈ S)`, `strictExactLenCount w ℓ S` equals the
cardinality of the corresponding filtered `Finset` on `Nat.Partition w`. -/
theorem strictExactLenCount_eq_card_filter (w ℓ : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    strictExactLenCount w ℓ S =
      (Finset.univ.filter fun p : Nat.Partition w ↦
        p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ S).card := by
  rw [strictExactLenCount_def, ← Set.ncard_coe_finset]
  congr 1; ext p; simp

/-- The empty partition is the unique partition of `0`, so `boundedLenCount ℓ 0 S = 1`. -/
@[simp, grind =]
theorem boundedLenCount_zero_right (ℓ : ℕ) (S : Set ℕ) : boundedLenCount ℓ 0 S = 1 := by
  rw [boundedLenCount_def, show {p : Nat.Partition 0 | p.parts.card ≤ ℓ ∧ ∀ a ∈ p.parts, a ∈ S} =
    Set.univ from by ext p; simp, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unique]

/-- A partition has at most `0` parts iff it partitions `0`. -/
@[simp, grind =]
theorem boundedLenCount_zero_left (w : ℕ) (S : Set ℕ) :
    boundedLenCount 0 w S = if w = 0 then 1 else 0 := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  simp only [hw, ↓reduceIte, boundedLenCount_def]; rw [Set.ncard_eq_zero]
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hle, _⟩
  exact hw (by simpa [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)] using p.parts_sum.symm)

/-- The unique partition of `0` is strict of length `0`. -/
@[simp, grind =]
theorem strictExactLenCount_zero_right (ℓ : ℕ) (S : Set ℕ) :
    strictExactLenCount 0 ℓ S = if ℓ = 0 then 1 else 0 := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp only [↓reduceIte, strictExactLenCount_def, show {p : Nat.Partition 0 |
      p.parts.Nodup ∧ p.parts.card = 0 ∧ ∀ a ∈ p.parts, a ∈ S} = Set.univ from by ext p; simp,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unique]
  simp only [hℓ, ↓reduceIte, strictExactLenCount_def]; rw [Set.ncard_eq_zero]
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hcard, _⟩
  rw [partition_zero_parts p, Multiset.card_zero] at hcard; exact hℓ hcard.symm

/-- A partition has `0` parts iff it partitions `0`. -/
@[simp, grind =]
theorem strictExactLenCount_zero_left (w : ℕ) (S : Set ℕ) :
    strictExactLenCount w 0 S = if w = 0 then 1 else 0 := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  simp only [hw, ↓reduceIte, strictExactLenCount_def]; rw [Set.ncard_eq_zero]
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hcard, _⟩
  exact hw (by simpa [Multiset.card_eq_zero.mp hcard] using p.parts_sum.symm)

/-- Removing `0` from `S` leaves `boundedLenCount` unchanged since parts are positive. -/
@[simp, grind =]
theorem boundedLenCount_diff_zero (ℓ w : ℕ) (S : Set ℕ) :
    boundedLenCount ℓ w (S \ {0}) = boundedLenCount ℓ w S := by
  rw [boundedLenCount_def, boundedLenCount_def]; congr 1; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hl, hs⟩ ↦ ⟨hl, fun a ha ↦ (hs a ha).1⟩,
    fun ⟨hl, hs⟩ ↦ ⟨hl, fun a ha ↦ ⟨hs a ha, (p.parts_pos ha).ne'⟩⟩⟩

/-- Removing `0` from `S` leaves `strictExactLenCount` unchanged since parts are positive. -/
@[simp, grind =]
theorem strictExactLenCount_diff_zero (w ℓ : ℕ) (S : Set ℕ) :
    strictExactLenCount w ℓ (S \ {0}) = strictExactLenCount w ℓ S := by
  rw [strictExactLenCount_def, strictExactLenCount_def]; congr 1; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hn, hc, hs⟩ ↦ ⟨hn, hc, fun a ha ↦ (hs a ha).1⟩,
    fun ⟨hn, hc, hs⟩ ↦ ⟨hn, hc, fun a ha ↦ ⟨hs a ha, (p.parts_pos ha).ne'⟩⟩⟩

/-- Monotonicity of `boundedLenCount` with respect to the length bound `ℓ`. -/
theorem boundedLenCount_mono_len {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (w : ℕ) (S : Set ℕ) :
    boundedLenCount ℓ₁ w S ≤ boundedLenCount ℓ₂ w S :=
  Set.ncard_le_ncard (fun _ ⟨hc, hs⟩ ↦ ⟨hc.trans hℓ, hs⟩) (Set.toFinite _)

/-- Monotonicity of `boundedLenCount` with respect to the part set `S`. -/
theorem boundedLenCount_mono_set (ℓ w : ℕ) {S₁ S₂ : Set ℕ} (hS : S₁ ⊆ S₂) :
    boundedLenCount ℓ w S₁ ≤ boundedLenCount ℓ w S₂ :=
  Set.ncard_le_ncard (fun _ ⟨hc, hs⟩ ↦ ⟨hc, fun a ha ↦ hS (hs a ha)⟩) (Set.toFinite _)

/-- Monotonicity of `strictExactLenCount` with respect to the part set `S`. -/
theorem strictExactLenCount_mono_set (w ℓ : ℕ) {S₁ S₂ : Set ℕ} (hS : S₁ ⊆ S₂) :
    strictExactLenCount w ℓ S₁ ≤ strictExactLenCount w ℓ S₂ :=
  Set.ncard_le_ncard (fun _ ⟨hn, hc, hs⟩ ↦ ⟨hn, hc, fun a ha ↦ hS (hs a ha)⟩) (Set.toFinite _)

/-- Vanishing of `boundedLenCount`: if `S ⊆ {1, ..., m}` and `ℓ * m < w`, no partition of `w`
has at most `ℓ` parts in `S`. -/
theorem boundedLenCount_eq_zero_of_mul_lt {ℓ w m : ℕ} {S : Set ℕ}
    (hS : S ⊆ Set.Icc 1 m) (hw : ℓ * m < w) : boundedLenCount ℓ w S = 0 := by
  rw [boundedLenCount_def, Set.ncard_eq_zero]; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hcard, hs⟩
  have hsum : p.parts.sum ≤ p.parts.card * m := by
    simpa [smul_eq_mul] using Multiset.sum_le_card_nsmul p.parts m fun a ha ↦ (hS (hs a ha)).2
  have hle : w ≤ ℓ * m :=
    p.parts_sum.symm.trans_le (hsum.trans (Nat.mul_le_mul_right m hcard))
  omega

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

/-- Sum of positive staircase shifts `∑ i : Fin ℓ, (ℓ - i) = ℓ * (ℓ + 1) / 2`. -/
theorem sum_fin_sub (ℓ : ℕ) : ∑ i : Fin ℓ, (ℓ - (i : ℕ)) = ℓ * (ℓ + 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    rw [tri_succ, add_comm]

private lemma sum_Icc_one (N : ℕ) : ∑ i ∈ Finset.Icc 1 N, i = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih, tri_succ]

/-- Every `i : Fin ℓ` indexes a valid part of a length-`ℓ` partition via `getD`. -/
theorem sort_getD_mem {w ℓ : ℕ} {p : Nat.Partition w} (hcard : p.parts.card = ℓ) (i : Fin ℓ) :
    (p.parts.sort (· ≥ ·)).getD i.val 0 ∈ p.parts := by
  have hi : i.val < (p.parts.sort (· ≥ ·)).length := by simp [hcard]
  rw [← Multiset.mem_sort (· ≥ ·), List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- For a partition with distinct parts of length `ℓ`, indexing its decreasingly sorted list by
`Fin ℓ` is strictly antitone. -/
theorem strictAnti_sort_getD {w ℓ : ℕ} {p : Nat.Partition w}
    (hnodup : p.parts.Nodup) (hcard : p.parts.card = ℓ) :
    StrictAnti (fun i : Fin ℓ ↦ (p.parts.sort (· ≥ ·)).getD i.val 0) := by
  intro a b hab
  let L := p.parts.sort (· ≥ ·)
  have hlen : L.length = ℓ := by simp [L, hcard]
  have ha : a.val < L.length := hlen ▸ a.isLt
  have hb : b.val < L.length := hlen ▸ b.isLt
  have hge : L[b.val] ≤ L[a.val] :=
    List.pairwise_iff_getElem.mp (Multiset.pairwise_sort p.parts (· ≥ ·)) a.val b.val ha hb hab
  have hnodupL : L.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact hnodup)
  have hne : L[a.val] ≠ L[b.val] := fun heq ↦ hab.ne (Fin.ext (hnodupL.getElem_inj_iff.mp heq))
  change L.getD b.val 0 < L.getD a.val 0
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]; omega

/-- Summing the first `ℓ` decreasingly sorted parts of a length-`ℓ` partition recovers `w`. -/
theorem sum_sort_getD {w ℓ : ℕ} {p : Nat.Partition w} (hcard : p.parts.card = ℓ) :
    ∑ i : Fin ℓ, (p.parts.sort (· ≥ ·)).getD i.val 0 = w := by
  let L := p.parts.sort (· ≥ ·)
  have hlen : L.length = ℓ := by simp [L, hcard]
  calc ∑ i : Fin ℓ, L.getD i.val 0
      = (List.ofFn fun i : Fin ℓ ↦ L.getD i.val 0).sum := List.sum_ofFn.symm
    _ = L.sum := by
        congr 1; refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi₂]
    _ = w := p.sum_sort_parts

/-- The `i`-th largest part of a strict length-`ℓ` partition is at least `ℓ - i`. -/
theorem strictAnti_parts_bound {w ℓ : ℕ} {p : Nat.Partition w}
    (hnodup : p.parts.Nodup) (hcard : p.parts.card = ℓ) (i : Fin ℓ) :
    ℓ - (i : ℕ) ≤ (p.parts.sort (· ≥ ·)).getD i.val 0 := by
  let last : Fin ℓ :=
    ⟨ℓ - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.zero_lt_one⟩
  have hgap := (strictAnti_sort_getD hnodup hcard).add_sub_le_nat
    (Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt) : i ≤ last)
  have hlast_pos : 1 ≤ (p.parts.sort (· ≥ ·)).getD last.val 0 :=
    p.parts_pos (sort_getD_mem hcard last)
  have hilast : (i : ℕ) ≤ ℓ - 1 := Nat.le_pred_of_lt i.isLt
  dsimp only [last] at hgap hlast_pos
  omega

/-- Lower bound vanishing of `strictExactLenCount`: a strict partition into `ℓ` parts has sum at
least `ℓ * (ℓ + 1) / 2`. -/
theorem strictExactLenCount_eq_zero_of_lt_tri {w ℓ : ℕ} (S : Set ℕ) (hw : w < ℓ * (ℓ + 1) / 2) :
    strictExactLenCount w ℓ S = 0 := by
  rw [strictExactLenCount_def, Set.ncard_eq_zero]; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hnodup, hcard, _⟩
  have hge : ℓ * (ℓ + 1) / 2 ≤ w :=
    (sum_fin_sub ℓ).symm.trans_le ((Finset.sum_le_sum fun i _ ↦
      strictAnti_parts_bound hnodup hcard i).trans_eq (sum_sort_getD hcard))
  omega

/-- Subset-size vanishing of `strictExactLenCount`: if `S ⊆ {1, ..., m}` and `m < ℓ`, then no
strict partition of length `ℓ` can have all parts in `S`. -/
theorem strictExactLenCount_eq_zero_of_lt_sub {w ℓ m : ℕ} {S : Set ℕ}
    (hS : S ⊆ Set.Icc 1 m) (hm : m < ℓ) : strictExactLenCount w ℓ S = 0 := by
  rw [strictExactLenCount_def, Set.ncard_eq_zero]; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hnodup, hcard, hs⟩
  have hle : p.parts.card ≤ m :=
    (Multiset.toFinset_card_of_nodup hnodup).symm.trans_le
      ((Finset.card_le_card fun a ha ↦ Finset.mem_Icc.mpr
        (hS (hs a (Multiset.mem_toFinset.mp ha)))).trans (by simp))
  omega

/-- Finite-subset characterization: for a `Finset ℕ` of positive integers,
`strictExactLenCount w ℓ (S : Set ℕ)` counts `ℓ`-element subsets of `S` summing to `w`. -/
theorem strictExactLenCount_finset_eq_card_filter (w ℓ : ℕ) {S : Finset ℕ}
    (hS : ∀ i ∈ S, 0 < i) :
    strictExactLenCount w ℓ (S : Set ℕ) =
      ((S.powersetCard ℓ).filter fun T ↦ ∑ i ∈ T, i = w).card := by
  rw [strictExactLenCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ p.parts.toFinset) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun a ha ↦ ?_, ?_⟩, ?_⟩
    · exact hp.2.2 a (Multiset.mem_toFinset.mp ha)
    · rw [Multiset.toFinset_card_of_nodup hp.1, hp.2.1]
    · rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hp.1, p.parts_sum]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    apply Nat.Partition.ext
    rw [← Multiset.dedup_eq_self.mpr hp₁.1, ← Multiset.dedup_eq_self.mpr hp₂.1]
    exact congrArg Finset.val hEq
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    let p : Nat.Partition w :=
      ⟨T.val, fun ha ↦ hS _ (hT.1.1 ha), by simpa using hT.2⟩
    refine ⟨p, ?_, by simp [p]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
    exact ⟨T.nodup, by simpa [p] using hT.1.2, fun a ha ↦ hT.1.1 ha⟩

/-- Upper-sum vanishing for `strictExactLenCount` over a finite positive set `S`. -/
theorem strictExactLenCount_eq_zero_of_sum_lt {w ℓ : ℕ} {S : Finset ℕ}
    (hS : ∀ i ∈ S, 0 < i) (hw : ∑ i ∈ S, i < w) :
    strictExactLenCount w ℓ (S : Set ℕ) = 0 := by
  rw [strictExactLenCount_finset_eq_card_filter w ℓ hS, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro T hT hsum
  have hle : ∑ i ∈ T, i ≤ ∑ i ∈ S, i :=
    Finset.sum_le_sum_of_subset (Finset.mem_powersetCard.mp hT).1
  omega

/-- Upper-sum vanishing of `strictExactLenCount w ℓ (Set.Icc 1 N)` when
`N * (N + 1) / 2 < w`. -/
theorem strictExactLenCount_Icc_eq_zero_of_tri_lt {w ℓ N : ℕ} (hw : N * (N + 1) / 2 < w) :
    strictExactLenCount w ℓ (Set.Icc 1 N) = 0 := by
  rw [← Finset.coe_Icc 1 N]
  refine strictExactLenCount_eq_zero_of_sum_lt (fun i hi ↦ (Finset.mem_Icc.mp hi).1) ?_
  rw [sum_Icc_one]
  exact hw

/-! ### Bridges to Rectangular Partitions, Conjugation, and Staircase-Shift Bijection -/

/-- Canonical equivalence between partitions of `w` with at most `ℓ` parts in `{1, ..., m}` and
rectangular partitions `rectPartitions ℓ m w`. -/
def boundedLenIccEquivRectPartitions (ℓ m w : ℕ) :
    {p : Nat.Partition w // p.parts.card ≤ ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m} ≃
      rectPartitions ℓ m w :=
  (Equiv.subtypeEquivRight fun p ↦ and_congr_right fun _ ↦
    ⟨fun h a ha ↦ (h a ha).2, fun h a ha ↦ ⟨p.parts_pos ha, h a ha⟩⟩).trans
      (rectPartitionsEquivPartition ℓ m w).symm

/-- Forward coordinate evaluation of `Nat.Partition.boundedLenIccEquivRectPartitions`. -/
@[simp]
theorem boundedLenIccEquivRectPartitions_apply_coe (ℓ m w : ℕ)
    (p : {p : Nat.Partition w // p.parts.card ≤ ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m})
    (i : Fin ℓ) :
    (boundedLenIccEquivRectPartitions ℓ m w p : Fin ℓ → ℕ) i =
      (p.val.parts.sort (· ≥ ·)).getD (i : ℕ) 0 := by
  dsimp [boundedLenIccEquivRectPartitions]
  exact rectPartitionsEquivPartition_symm_apply_coe ℓ m w _ i

/-- Inverse parts formula for `Nat.Partition.boundedLenIccEquivRectPartitions`. -/
@[simp]
theorem boundedLenIccEquivRectPartitions_symm_apply_parts (ℓ m w : ℕ)
    (lam : rectPartitions ℓ m w) :
    ((boundedLenIccEquivRectPartitions ℓ m w).symm lam).val.parts =
      ↑((List.ofFn (lam : Fin ℓ → ℕ)).filter (· != 0)) := by
  dsimp [boundedLenIccEquivRectPartitions]
  exact rectPartitionsEquivPartition_apply_parts ℓ m w lam

/-- Identification of `boundedLenCount ℓ w (Set.Icc 1 m)` with `#(rectPartitions ℓ m w)`. -/
theorem boundedLenCount_eq_card_rectPartitions (ℓ m w : ℕ) :
    boundedLenCount ℓ w (Set.Icc 1 m) = #(rectPartitions ℓ m w) := by
  classical
  rw [boundedLenCount_def, ← Nat.card_coe_set_eq]
  change Nat.card {p : Nat.Partition w // p.parts.card ≤ ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m} = _
  rw [Nat.card_congr (boundedLenIccEquivRectPartitions ℓ m w), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private theorem conjugate_parts_card_le_iff {w : ℕ} (p : Nat.Partition w) (m : ℕ) :
    p.conjugate.parts.card ≤ m ↔ ∀ a ∈ p.parts, a ≤ m := by
  have hcol : p.conjugate.parts.card = (YoungDiagram.ofPartition p).rowLen 0 := by
    rw [← YoungDiagram.colLen_zero_ofPartition p.conjugate, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose]
  have hrow : (YoungDiagram.ofPartition p).rowLen 0 ≤ m ↔
      (YoungDiagram.ofPartition p).colLen m = 0 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, not_lt,
      Nat.le_zero]
  rw [hcol, hrow, YoungDiagram.colLen_ofPartition, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact ⟨fun h a ha ↦ not_lt.mp (h a ha), fun h a ha ↦ not_lt.mpr (h a ha)⟩

/-- Ferrers conjugation symmetry: `boundedLenCount ℓ w (Set.Icc 1 m)` equals
`boundedLenCount m w (Set.Icc 1 ℓ)`. -/
theorem boundedLenCount_Icc_comm (ℓ m w : ℕ) :
    boundedLenCount ℓ w (Set.Icc 1 m) = boundedLenCount m w (Set.Icc 1 ℓ) := by
  classical
  rw [boundedLenCount_eq_card_filter, boundedLenCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ p.conjugate) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa using congrArg Nat.Partition.conjugate h)
    (fun q hq ↦ ⟨q.conjugate, ?_, q.conjugate_conjugate⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨(conjugate_parts_card_le_iff p m).mpr fun a ha ↦ (hp.2 a ha).2, fun a ha ↦
      ⟨p.conjugate.parts_pos ha, (conjugate_parts_card_le_iff p.conjugate ℓ).mp
        (by simpa using hp.1) a ha⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨(conjugate_parts_card_le_iff q ℓ).mpr fun a ha ↦ (hq.2 a ha).2, fun a ha ↦
      ⟨q.conjugate.parts_pos ha, (conjugate_parts_card_le_iff q.conjugate m).mp
        (by simpa using hq.1) a ha⟩⟩

/-- Box-complement symmetry for bounded-length partitions: whenever `w ≤ ℓ * m`,
`boundedLenCount ℓ (ℓ * m - w) (Set.Icc 1 m) = boundedLenCount ℓ w (Set.Icc 1 m)`. -/
theorem boundedLenCount_Icc_sub {ℓ m w : ℕ} (hw : w ≤ ℓ * m) :
    boundedLenCount ℓ (ℓ * m - w) (Set.Icc 1 m) = boundedLenCount ℓ w (Set.Icc 1 m) := by
  rw [boundedLenCount_eq_card_rectPartitions, boundedLenCount_eq_card_rectPartitions,
    card_rectPartitions_sub hw]

/-- Explicit staircase-shift equivalence from strict partitions of `w` into `ℓ` parts in
`{1, ..., m}` to rectangular partitions `rectPartitions ℓ (m - ℓ) (w - ℓ * (ℓ + 1) / 2)`. -/
def strictPartitionIccEquivRect (w ℓ m : ℕ) (hℓm : ℓ ≤ m) (hw : ℓ * (ℓ + 1) / 2 ≤ w) :
    {p : Nat.Partition w // p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m} ≃
      rectPartitions ℓ (m - ℓ) (w - ℓ * (ℓ + 1) / 2) where
  toFun p :=
    let μ : Fin ℓ → ℕ := fun i ↦ (p.val.parts.sort (· ≥ ·)).getD i.val 0
    have hμ_strict : StrictAnti μ := strictAnti_sort_getD p.property.1 p.property.2.1
    have hμ_mem : ∀ i : Fin ℓ, μ i ∈ Set.Icc 1 m :=
      fun i ↦ p.property.2.2 _ (sort_getD_mem p.property.2.1 i)
    have hsub_le : ∀ i : Fin ℓ, ℓ - i.val ≤ μ i :=
      fun i ↦ strictAnti_parts_bound p.property.1 p.property.2.1 i
    have hanti : Antitone fun i : Fin ℓ ↦ μ i - (ℓ - i.val) := fun i₁ i₂ hij ↦ by
      dsimp only
      have hgap := hμ_strict.add_sub_le_nat hij
      have hs1 := hsub_le i₁; have hs2 := hsub_le i₂
      have hi12 : i₁.val ≤ i₂.val := hij; have hi2lt : i₂.val < ℓ := i₂.isLt; omega
    have hbound : ∀ i : Fin ℓ, μ i - (ℓ - i.val) ≤ m - ℓ := fun i ↦ by
      let z : Fin ℓ := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
      have hgap := hμ_strict.add_sub_le_nat (Fin.le_def.mpr (Nat.zero_le i.val) : z ≤ i)
      have hz := (hμ_mem z).2; have hi_lt : i.val < ℓ := i.isLt; dsimp only [z] at hgap hz; omega
    have hsum_lam : ∑ i : Fin ℓ, (μ i - (ℓ - i.val)) = w - ℓ * (ℓ + 1) / 2 := by
      have hadd : ∑ i : Fin ℓ, (μ i - (ℓ - i.val)) + ∑ i : Fin ℓ, (ℓ - i.val) = w := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin ℓ, (μ i - (ℓ - i.val) + (ℓ - i.val))
            = ∑ i : Fin ℓ, μ i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hsub_le i)
          _ = w := sum_sort_getD p.property.2.1
      rw [sum_fin_sub] at hadd; omega
    ⟨fun i ↦ μ i - (ℓ - i.val), mem_rectPartitions_iff.mpr ⟨hanti, hbound, hsum_lam⟩⟩
  invFun lam :=
    let hlam := mem_rectPartitions_iff.mp lam.property
    let μ : Fin ℓ → ℕ := fun i ↦ lam.val i + (ℓ - i.val)
    have hμ_strict : StrictAnti μ := fun i₁ i₂ hij ↦ by
      have ha := hlam.1 hij.le; have hi12 : i₁.val < i₂.val := hij
      have hi2lt : i₂.val < ℓ := i₂.isLt; dsimp only [μ]; omega
    have hμ_mem : ∀ i : Fin ℓ, μ i ∈ Set.Icc 1 m := fun i ↦ by
      have hb := hlam.2.1 i; have hilt : i.val < ℓ := i.isLt
      dsimp only [μ]; exact ⟨by omega, by omega⟩
    have hsum_μ : ∑ i : Fin ℓ, μ i = w := by
      rw [Finset.sum_add_distrib, hlam.2.2, sum_fin_sub, Nat.sub_add_cancel hw]
    ⟨⟨↑(List.ofFn μ), fun ha ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha); exact (hμ_mem i).1,
      by rw [Multiset.sum_coe, List.sum_ofFn, hsum_μ]⟩,
     Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hμ_strict.injective), by simp, fun a ha ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha); exact hμ_mem i⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only
    let L := p.val.parts.sort (· ≥ ·)
    have hlen : L.length = ℓ := by simp [L, p.property.2.1]
    have hofFn : List.ofFn (fun i : Fin ℓ ↦ L.getD i.val 0 - (ℓ - i.val) + (ℓ - i.val)) = L := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_ofFn, Nat.sub_add_cancel
        (strictAnti_parts_bound p.property.1 p.property.2.1 ⟨i, by omega⟩),
        List.getD_eq_getElem _ _ hi₂]
    rw [hofFn]; exact Multiset.sort_eq p.val.parts (· ≥ ·)
  right_inv lam := by
    apply Subtype.ext; funext i; dsimp only
    let hlam := mem_rectPartitions_iff.mp lam.property
    let μ : Fin ℓ → ℕ := fun j ↦ lam.val j + (ℓ - j.val)
    have hμ_strict : StrictAnti μ := fun i₁ i₂ hij ↦ by
      have ha := hlam.1 hij.le; have hi12 : i₁.val < i₂.val := hij
      have hi2lt : i₂.val < ℓ := i₂.isLt; dsimp only [μ]; omega
    have hsort : (↑(List.ofFn μ) : Multiset ℕ).sort (· ≥ ·) = List.ofFn μ :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
        (Multiset.pairwise_sort _ _) (List.pairwise_ofFn.mpr fun _ _ hij ↦ (hμ_strict hij).le)
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑(List.ofFn μ) : Multiset ℕ) (· ≥ ·)))
    rw [hsort, List.getD_eq_getElem _ _ (by simp : i.val < (List.ofFn μ).length), List.getElem_ofFn]
    exact Nat.add_sub_cancel _ _

/-- Staircase-shift bijection between strict partitions of `w` into `ℓ` parts in `{1, ..., m}`
and partitions of `w - ℓ * (ℓ + 1) / 2` into at most `ℓ` parts in `{1, ..., m - ℓ}` when
`ℓ ≤ m` and `ℓ * (ℓ + 1) / 2 ≤ w`. -/
def strictPartitionEquivBoundedLen (w ℓ m : ℕ) (hℓm : ℓ ≤ m) (hw : ℓ * (ℓ + 1) / 2 ≤ w) :
    {p : Nat.Partition w // p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m} ≃
      {q : Nat.Partition (w - ℓ * (ℓ + 1) / 2) //
        q.parts.card ≤ ℓ ∧ ∀ b ∈ q.parts, b ∈ Set.Icc 1 (m - ℓ)} :=
  (strictPartitionIccEquivRect w ℓ m hℓm hw).trans
    (boundedLenIccEquivRectPartitions ℓ (m - ℓ) (w - ℓ * (ℓ + 1) / 2)).symm

/-- Coordinate evaluation of `Nat.Partition.strictPartitionEquivBoundedLen` via
`boundedLenIccEquivRectPartitions`. -/
theorem strictPartitionEquivBoundedLen_apply_coe (w ℓ m : ℕ) (hℓm : ℓ ≤ m)
    (hw : ℓ * (ℓ + 1) / 2 ≤ w)
    (p : {p : Nat.Partition w //
      p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m})
    (i : Fin ℓ) :
    (boundedLenIccEquivRectPartitions ℓ (m - ℓ) (w - ℓ * (ℓ + 1) / 2)
      (strictPartitionEquivBoundedLen w ℓ m hℓm hw p) : Fin ℓ → ℕ) i =
      (p.val.parts.sort (· ≥ ·)).getD (i : ℕ) 0 - (ℓ - (i : ℕ)) := by
  dsimp [strictPartitionEquivBoundedLen]
  rw [Equiv.apply_symm_apply]
  dsimp [strictPartitionIccEquivRect]

/-- Forward parts evaluation of `Nat.Partition.strictPartitionEquivBoundedLen`. -/
@[simp]
theorem strictPartitionEquivBoundedLen_apply_parts (w ℓ m : ℕ) (hℓm : ℓ ≤ m)
    (hw : ℓ * (ℓ + 1) / 2 ≤ w)
    (p : {p : Nat.Partition w //
      p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m}) :
    (strictPartitionEquivBoundedLen w ℓ m hℓm hw p).val.parts =
      ↑((List.ofFn fun i : Fin ℓ ↦
        (p.val.parts.sort (· ≥ ·)).getD (i : ℕ) 0 - (ℓ - (i : ℕ))).filter (· != 0)) := by
  dsimp [strictPartitionEquivBoundedLen]
  simp [strictPartitionIccEquivRect]

/-- Inverse parts evaluation of `Nat.Partition.strictPartitionEquivBoundedLen`. -/
@[simp]
theorem strictPartitionEquivBoundedLen_symm_apply_parts (w ℓ m : ℕ) (hℓm : ℓ ≤ m)
    (hw : ℓ * (ℓ + 1) / 2 ≤ w)
    (q : {q : Nat.Partition (w - ℓ * (ℓ + 1) / 2) //
      q.parts.card ≤ ℓ ∧ ∀ b ∈ q.parts, b ∈ Set.Icc 1 (m - ℓ)}) :
    ((strictPartitionEquivBoundedLen w ℓ m hℓm hw).symm q).val.parts =
      ↑(List.ofFn fun i : Fin ℓ ↦ (q.val.parts.sort (· ≥ ·)).getD (i : ℕ) 0 + (ℓ - (i : ℕ))) := by
  dsimp [strictPartitionEquivBoundedLen]
  simp [strictPartitionIccEquivRect]

/-- Counting bridge from `strictExactLenCount` to `rectPartitions` when `ℓ ≤ m` and
`ℓ * (ℓ + 1) / 2 ≤ w`. -/
theorem strictExactLenCount_eq_card_rectPartitions_of_le (w ℓ m : ℕ) (hℓm : ℓ ≤ m)
    (hw : ℓ * (ℓ + 1) / 2 ≤ w) :
    strictExactLenCount w ℓ (Set.Icc 1 m) =
      #(rectPartitions ℓ (m - ℓ) (w - ℓ * (ℓ + 1) / 2)) := by
  rw [strictExactLenCount_def, ← Nat.card_coe_set_eq]
  change Nat.card
    {p : Nat.Partition w // p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m} = _
  rw [Nat.card_congr (strictPartitionIccEquivRect w ℓ m hℓm hw), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Conditional staircase-shift counting identity: when `ℓ ≤ m` and `ℓ * (ℓ + 1) / 2 ≤ w`,
`strictExactLenCount w ℓ (Set.Icc 1 m) = boundedLenCount ℓ (w - ℓ * (ℓ + 1) / 2)
(Set.Icc 1 (m - ℓ))`. -/
theorem strictExactLenCount_Icc_eq_boundedLenCount_of_le (w ℓ m : ℕ) (hℓm : ℓ ≤ m)
    (hw : ℓ * (ℓ + 1) / 2 ≤ w) :
    strictExactLenCount w ℓ (Set.Icc 1 m) =
      boundedLenCount ℓ (w - ℓ * (ℓ + 1) / 2) (Set.Icc 1 (m - ℓ)) := by
  rw [strictExactLenCount_eq_card_rectPartitions_of_le w ℓ m hℓm hw,
    boundedLenCount_eq_card_rectPartitions]

/-- Unconditional staircase-shift counting identity across all `w, ℓ, m : ℕ`. -/
theorem strictExactLenCount_Icc_eq_boundedLenCount (w ℓ m : ℕ) :
    strictExactLenCount w ℓ (Set.Icc 1 m) =
      if ℓ ≤ m ∧ ℓ * (ℓ + 1) / 2 ≤ w then
        boundedLenCount ℓ (w - ℓ * (ℓ + 1) / 2) (Set.Icc 1 (m - ℓ))
      else 0 := by
  split_ifs with h
  · exact strictExactLenCount_Icc_eq_boundedLenCount_of_le w ℓ m h.1 h.2
  · rw [not_and_or, not_le, not_le] at h
    rcases h with hlt | htri
    · exact strictExactLenCount_eq_zero_of_lt_sub Set.Subset.rfl hlt
    · exact strictExactLenCount_eq_zero_of_lt_tri _ htri

/-- Shifted length symmetry for strict partitions inside `{1, ..., n₁ + n₂}` via Ferrers
conjugation. -/
theorem strictExactLenCount_Icc_add_tri (n₁ n₂ t : ℕ) :
    strictExactLenCount (n₁ * (n₁ + 1) / 2 + t) n₁ (Set.Icc 1 (n₁ + n₂)) =
      strictExactLenCount (n₂ * (n₂ + 1) / 2 + t) n₂ (Set.Icc 1 (n₁ + n₂)) := by
  rw [strictExactLenCount_Icc_eq_boundedLenCount_of_le _ n₁ (n₁ + n₂) (Nat.le_add_right _ _)
      (Nat.le_add_right _ _),
    strictExactLenCount_Icc_eq_boundedLenCount_of_le _ n₂ (n₁ + n₂) (Nat.le_add_left _ _)
      (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  exact boundedLenCount_Icc_comm n₁ n₂ t

/-- Subset-complement reversal symmetry for strict partitions inside `{1, ..., n₁ + n₂}`:
for `w ≤ (n₁ + n₂) * (n₁ + n₂ + 1) / 2`, complementing subsets exchanges length `n₁` and `n₂`. -/
theorem strictExactLenCount_Icc_sub {n₁ n₂ w : ℕ} (hw : w ≤ (n₁ + n₂) * (n₁ + n₂ + 1) / 2) :
    strictExactLenCount ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 - w) n₂ (Set.Icc 1 (n₁ + n₂)) =
      strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) := by
  let U := Finset.Icc 1 (n₁ + n₂)
  have hUsum : ∑ i ∈ U, i = (n₁ + n₂) * (n₁ + n₂ + 1) / 2 := sum_Icc_one (n₁ + n₂)
  have hUpos : ∀ i ∈ U, 0 < i := fun i hi ↦ (Finset.mem_Icc.mp hi).1
  rw [← Finset.coe_Icc 1 (n₁ + n₂)]
  change strictExactLenCount ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 - w) n₂ (U : Set ℕ) =
    strictExactLenCount w n₁ (U : Set ℕ)
  rw [strictExactLenCount_finset_eq_card_filter _ n₂ hUpos,
    strictExactLenCount_finset_eq_card_filter _ n₁ hUpos]
  refine Finset.card_bij (fun T _ ↦ U \ T) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
    (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    have hadd := Finset.sum_sdiff hT.1.1 (f := fun i : ℕ ↦ i)
    rw [hUsum, hT.2] at hadd
    exact ⟨⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset hT.1.1, show U.card = n₁ + n₂ by simp [U], hT.1.2]; omega⟩,
      by omega⟩
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
    rw [← Finset.sdiff_sdiff_eq_self hT₁.1.1, ← Finset.sdiff_sdiff_eq_self hT₂.1.1, hEq]
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    have hadd := Finset.sum_sdiff hT.1.1 (f := fun i : ℕ ↦ i)
    rw [hUsum, hT.2] at hadd
    exact ⟨U \ T, ⟨⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset hT.1.1, show U.card = n₁ + n₂ by simp [U], hT.1.2]; omega⟩,
      by omega⟩, Finset.sdiff_sdiff_eq_self hT.1.1⟩

end Nat.Partition

namespace QAnalogue

private lemma coeff_finset_sum {ι A : Type*} [Semiring A] (s : Finset ι) (f : ι → A[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [ha]

private lemma eval_finset_sum {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-! ### Gaussian $q$-Binomial Generating Polynomial, Euler's Product, and Rothe's Theorem -/

private lemma card_boxDiagram_le (ℓ m : ℕ) (μ : YoungDiagram.BoxDiagram ℓ m) :
    μ.val.card ≤ ℓ * m := by
  rw [YoungDiagram.card_eq_sum_range_rowLen μ.val μ.colLen_zero_le,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ μ.val.rowLen i) ℓ]
  calc ∑ i : Fin ℓ, μ.val.rowLen i
      ≤ ∑ _ : Fin ℓ, m := Finset.sum_le_sum fun i _ ↦
        (μ.val.rowLen_anti (0 : ℕ) (i : ℕ) (Nat.zero_le _)).trans (μ.rowLen_le 0)
    _ = ℓ * m := by simp

private def boxDiagramEquivSigmaRect (ℓ m : ℕ) :
    YoungDiagram.BoxDiagram ℓ m ≃
      Σ w : Finset.range (ℓ * m + 1), rectPartitions ℓ m w.val where
  toFun μ :=
    let lam : Fin ℓ → ℕ := fun i ↦ μ.val.rowLen i
    have hsum : ∑ i : Fin ℓ, lam i = μ.val.card := by
      rw [YoungDiagram.card_eq_sum_range_rowLen μ.val μ.colLen_zero_le,
        ← Fin.sum_univ_eq_sum_range (fun i ↦ μ.val.rowLen i) ℓ]
    ⟨⟨μ.val.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (card_boxDiagram_le ℓ m μ))⟩,
      ⟨lam, mem_rectPartitions_iff.mpr
        ⟨fun _ _ h ↦ μ.val.rowLen_anti _ _ h,
         fun i ↦ (μ.val.rowLen_anti (0 : ℕ) (i : ℕ) (Nat.zero_le _)).trans (μ.rowLen_le 0), hsum⟩⟩⟩
  invFun s :=
    let hs := mem_rectPartitions_iff.mp s.2.property
    have hrow0 : (YoungDiagram.ofRowLensFin s.2.val hs.1).rowLen 0 ≤ m := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).symm ▸ Nat.zero_le m
      · exact (YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, hℓ⟩).symm ▸ hs.2.1 ⟨0, hℓ⟩
    ⟨YoungDiagram.ofRowLensFin s.2.val hs.1, YoungDiagram.fitsInBox_iff.mpr
      ⟨YoungDiagram.colLen_zero_ofRowLensFin_le s.2.val hs.1, hrow0⟩⟩
  left_inv μ := Subtype.ext (YoungDiagram.ofRowLensFin_rowLen μ.val μ.colLen_zero_le)
  right_inv s := by
    rcases s with ⟨⟨w, hw⟩, ⟨lam, hlam⟩⟩
    have hs := mem_rectPartitions_iff.mp hlam
    have hcard : (YoungDiagram.ofRowLensFin lam hs.1).card = w := by
      rw [YoungDiagram.card_ofRowLensFin, hs.2.2]
    have hheq : ∀ {a b : Finset.range (ℓ * m + 1)} (hab : a = b) (x : rectPartitions ℓ m a.val)
        (y : rectPartitions ℓ m b.val), (x : Fin ℓ → ℕ) = (y : Fin ℓ → ℕ) → HEq x y := by
      rintro a _ rfl ⟨x, _⟩ ⟨y, _⟩ hxy; subst hxy; rfl
    refine Sigma.ext (Subtype.ext hcard) (hheq (Subtype.ext hcard) _ _ ?_)
    funext i; exact YoungDiagram.rowLen_ofRowLensFin _ _ i

private lemma sum_boundedLenCount_mul_pow_comm {A : Type*} [CommRing A] (q : A) (ℓ m : ℕ) :
    ∑ w ∈ Finset.range (ℓ * m + 1),
        (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : A) * q ^ w =
      qBinom q (m + ℓ) ℓ := by
  rw [← YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom q ℓ m,
    Fintype.sum_equiv (boxDiagramEquivSigmaRect ℓ m)
      (fun μ ↦ q ^ μ.val.card) (fun s ↦ q ^ s.1.val) (fun _ ↦ rfl),
    Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.range (ℓ * m + 1))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [Nat.Partition.boundedLenCount_eq_card_rectPartitions]

/-- Gaussian $q$-binomial generating polynomial for bounded-length partitions in any semiring `A`:
$\sum_{w = 0}^{\ell m} p_{\le \ell}(w, \{1, \dots, m\})\, q^w = \binom{m + \ell}{\ell}_q$. -/
theorem sum_boundedLenCount_mul_pow {A : Type*} [Semiring A] (q : A) (ℓ m : ℕ) :
    ∑ w ∈ Finset.range (ℓ * m + 1),
        (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : A) * q ^ w =
      qBinom q (m + ℓ) ℓ := by
  have hZ :
      ∑ w ∈ Finset.range (ℓ * m + 1),
          Polynomial.C (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : ℤ) *
            (Polynomial.X : ℤ[X]) ^ w =
        polyQBinom ℤ (m + ℓ) ℓ := by
    simpa [Polynomial.C_eq_intCast, polyQBinom_def] using
      sum_boundedLenCount_mul_pow_comm (Polynomial.X : ℤ[X]) ℓ m
  have hN :
      ∑ w ∈ Finset.range (ℓ * m + 1),
          (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : ℕ[X]) *
            (Polynomial.X : ℕ[X]) ^ w =
        polyQBinom ℕ (m + ℓ) ℓ := by
    refine Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    simpa [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_polyQBinom,
      Polynomial.C_eq_intCast] using hZ
  let φ : ℕ[X] →+* A :=
    Polynomial.eval₂RingHom' (Nat.castRingHom A) q fun c ↦ Nat.cast_commute c q
  have hX : φ Polynomial.X = q := Polynomial.eval₂_X _ _
  have hφ := congrArg φ hN
  simpa only [φ, map_sum, map_mul, map_pow, map_natCast, hX, polyQBinom_def, map_qBinom] using hφ

/-- Polynomial version of the Gaussian $q$-binomial generating function in `A[X]` over any
semiring `A`. -/
theorem sum_C_boundedLenCount_mul_X_pow (A : Type*) [Semiring A] (ℓ m : ℕ) :
    ∑ w ∈ Finset.range (ℓ * m + 1),
        Polynomial.C (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : A) *
          (Polynomial.X : A[X]) ^ w =
      polyQBinom A (m + ℓ) ℓ :=
  sum_boundedLenCount_mul_pow (Polynomial.X : A[X]) ℓ m

/-- Coefficient formula for `QAnalogue.polyQBinom`: for all `ℓ, m, w : ℕ` and any semiring `A`,
the `X^w`-coefficient of $\binom{m + \ell}{\ell}_X$ is `boundedLenCount ℓ w (Set.Icc 1 m)`. -/
theorem coeff_polyQBinom (A : Type*) [Semiring A] (ℓ m w : ℕ) :
    (polyQBinom A (m + ℓ) ℓ).coeff w =
      (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : A) := by
  rw [← sum_C_boundedLenCount_mul_X_pow A ℓ m, coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hw : w ∈ Finset.range (ℓ * m + 1)
  · rw [Finset.sum_eq_single w (fun k _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hw h)]; simp
  · have hlt : ℓ * m < w := by simpa [Finset.mem_range] using hw
    rw [Finset.sum_eq_zero (fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [show w ≠ k by omega]),
      Nat.Partition.boundedLenCount_eq_zero_of_mul_lt Set.Subset.rfl hlt, Nat.cast_zero]

/-- Coefficient palindromy of `QAnalogue.polyQBinom` in `A[X]` over any semiring `A`:
for `k ≤ n` and `j ≤ k * (n - k)`, `(polyQBinom A n k).coeff (k * (n - k) - j) =
(polyQBinom A n k).coeff j`. -/
theorem coeff_polyQBinom_sub (A : Type*) [Semiring A] {n k j : ℕ}
    (hk : k ≤ n) (hj : j ≤ k * (n - k)) :
    (polyQBinom A n k).coeff (k * (n - k) - j) = (polyQBinom A n k).coeff j := by
  nth_rw 1 [← Nat.sub_add_cancel hk]
  nth_rw 3 [← Nat.sub_add_cancel hk]
  rw [coeff_polyQBinom A k (n - k) (k * (n - k) - j), coeff_polyQBinom A k (n - k) j,
    Nat.Partition.boundedLenCount_Icc_sub hj]

/-! ### Euler's Product and Rothe's $q$-Binomial Theorem -/

/-- Euler's finite-subset expansion: in any commutative semiring `R`,
$\prod_{i \in S} (1 + z q^i) = \sum_{T \subseteq S} z^{|T|} q^{\sum_{i \in T} i}$. -/
theorem prod_one_add_mul_pow_eq_sum_powerset {R : Type*} [CommSemiring R]
    (S : Finset ℕ) (z q : R) :
    ∏ i ∈ S, (1 + z * q ^ i) = ∑ T ∈ S.powerset, z ^ T.card * q ^ (∑ i ∈ T, i) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]

/-- Coefficient of `Z^k` in Euler's finite product $\prod_{i \in S} (1 + Z X^i) \in R[X][Z]$. -/
theorem coeff_prod_one_add_X_mul_C_X_pow_finset {R : Type*} [CommSemiring R]
    (S : Finset ℕ) (k : ℕ) :
    (∏ i ∈ S, (1 + Polynomial.X * Polynomial.C ((Polynomial.X : R[X]) ^ i))).coeff k =
      ∑ T ∈ S.powersetCard k, (Polynomial.X : R[X]) ^ (∑ i ∈ T, i) := by
  simp_rw [Polynomial.C_pow]
  rw [prod_one_add_mul_pow_eq_sum_powerset, coeff_finset_sum]
  simp_rw [← Polynomial.C_pow, Polynomial.X_pow_mul, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T; simp [Finset.mem_powersetCard, eq_comm]

/-- Double coefficient extraction in `R[X][Z]`: for `S : Finset ℕ` of positive integers,
the coefficient of `Z^k X^w` in $\prod_{i \in S} (1 + Z X^i)$ is `strictExactLenCount w k S`. -/
theorem coeff_coeff_prod_one_add_X_mul_C_X_pow {R : Type*} [CommSemiring R] {S : Finset ℕ}
    (hS : ∀ i ∈ S, 0 < i) (k w : ℕ) :
    ((∏ i ∈ S, (1 + Polynomial.X * Polynomial.C ((Polynomial.X : R[X]) ^ i))).coeff k).coeff w =
      (Nat.Partition.strictExactLenCount w k (S : Set ℕ) : R) := by
  rw [coeff_prod_one_add_X_mul_C_X_pow_finset, coeff_finset_sum]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.Partition.strictExactLenCount_finset_eq_card_filter w k hS]
  congr 2; ext T; simp [eq_comm]

/-- Grouped strict-partition expansion of Euler's finite product over any commutative semiring
`R`. -/
theorem prod_one_add_mul_pow_eq_sum_strictExactLenCount {R : Type*} [CommSemiring R]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 0 < i) (z q : R) :
    ∏ i ∈ S, (1 + z * q ^ i) =
      ∑ k ∈ Finset.range (S.card + 1),
        z ^ k * ∑ w ∈ Finset.range (∑ i ∈ S, i + 1),
          (Nat.Partition.strictExactLenCount w k (S : Set ℕ) : R) * q ^ w := by
  rw [prod_one_add_mul_pow_eq_sum_powerset]
  have hfiber :
      ∑ T ∈ S.powerset, z ^ T.card * q ^ (∑ i ∈ T, i) =
        ∑ k ∈ Finset.range (S.card + 1),
          ∑ T ∈ S.powersetCard k, z ^ k * q ^ (∑ i ∈ T, i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := Finset.range (S.card + 1))
      (g := Finset.card) (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show S.powerset.filter (fun T ↦ T.card = k) = S.powersetCard k from by
      ext T; simp [Finset.mem_powersetCard]]
    exact Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := S.powersetCard k)
    (t := Finset.range (∑ i ∈ S, i + 1)) (g := fun T ↦ ∑ i ∈ T, i)
    (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.sum_le_sum_of_subset (Finset.mem_powersetCard.mp hT).1)))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]),
    Finset.sum_const, nsmul_eq_mul,
    Nat.Partition.strictExactLenCount_finset_eq_card_filter w k hS]

private lemma tri_succ_add (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

/-- **Rothe's $q$-binomial theorem**: in any commutative semiring `A`, for all `q, z : A` and
`N : ℕ`,
$\prod_{i = 1}^N (1 + z q^i) = \sum_{k = 0}^N z^k \binom{N}{k}_q q^{k(k+1)/2}$. -/
theorem rothe_qBinomial {A : Type*} [CommSemiring A] (q z : A) (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, (1 + z * q ^ i) =
      ∑ k ∈ Finset.range (N + 1), z ^ k * qBinom q N k * q ^ (k * (k + 1) / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos N), ih, mul_add, mul_one]
    have h2 :
        (∑ k ∈ Finset.range (N + 1), z ^ k * qBinom q N k * q ^ (k * (k + 1) / 2)) *
            (z * q ^ (N + 1)) =
          ∑ k ∈ Finset.range (N + 1),
            z ^ (k + 1) * (q ^ (N - k) * qBinom q N k) * q ^ ((k + 1) * (k + 2) / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : N + 1 + k * (k + 1) / 2 = (N - k) + (k + 1) * (k + 2) / 2 := by
        rw [tri_succ_add]; omega
      calc z ^ k * qBinom q N k * q ^ (k * (k + 1) / 2) * (z * q ^ (N + 1))
          = z ^ (k + 1) * qBinom q N k * q ^ (N + 1 + k * (k + 1) / 2) := by
              rw [pow_succ, pow_add]; ring
        _ = z ^ (k + 1) * (q ^ (N - k) * qBinom q N k) * q ^ ((k + 1) * (k + 2) / 2) := by
              rw [hexp, pow_add]; ring
    rw [h2,
      Finset.sum_range_succ' (fun k ↦ z ^ k * qBinom q N k * q ^ (k * (k + 1) / 2)) N,
      Finset.sum_range_succ (fun k ↦
        z ^ (k + 1) * (q ^ (N - k) * qBinom q N k) * q ^ ((k + 1) * (k + 2) / 2)) N,
      Finset.sum_range_succ' (fun k ↦ z ^ k * qBinom q (N + 1) k * q ^ (k * (k + 1) / 2)) (N + 1),
      Finset.sum_range_succ (fun k ↦
        z ^ (k + 1) * qBinom q (N + 1) (k + 1) * q ^ ((k + 1) * (k + 2) / 2)) N]
    simp only [pow_zero, qBinom_zero_right, Nat.zero_mul, Nat.zero_div, mul_one,
      Nat.sub_self, qBinom_self]
    have hmid :
        ∑ k ∈ Finset.range N,
            z ^ (k + 1) * qBinom q N (k + 1) * q ^ ((k + 1) * (k + 2) / 2) +
          ∑ k ∈ Finset.range N,
            z ^ (k + 1) * (q ^ (N - k) * qBinom q N k) * q ^ ((k + 1) * (k + 2) / 2) =
        ∑ k ∈ Finset.range N,
            z ^ (k + 1) * qBinom q (N + 1) (k + 1) * q ^ ((k + 1) * (k + 2) / 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [qBinom_succ_succ']; ring
    calc (∑ k ∈ Finset.range N,
              z ^ (k + 1) * qBinom q N (k + 1) * q ^ ((k + 1) * (k + 2) / 2) + 1) +
          (∑ k ∈ Finset.range N,
            z ^ (k + 1) * (q ^ (N - k) * qBinom q N k) * q ^ ((k + 1) * (k + 2) / 2) +
            z ^ (N + 1) * q ^ ((N + 1) * (N + 2) / 2))
        = (∑ k ∈ Finset.range N, z ^ (k + 1) * qBinom q N (k + 1) * q ^ ((k + 1) * (k + 2) / 2) +
            ∑ k ∈ Finset.range N,
              z ^ (k + 1) * (q ^ (N - k) * qBinom q N k) * q ^ ((k + 1) * (k + 2) / 2)) +
            z ^ (N + 1) * q ^ ((N + 1) * (N + 2) / 2) + 1 := by ring
      _ = ∑ k ∈ Finset.range N,
              z ^ (k + 1) * qBinom q (N + 1) (k + 1) * q ^ ((k + 1) * (k + 2) / 2) +
            z ^ (N + 1) * q ^ ((N + 1) * (N + 2) / 2) + 1 := by rw [hmid]

/-- Range-indexed form of Rothe's $q$-binomial theorem over a commutative semiring `A`. -/
theorem rothe_qBinomial_range {A : Type*} [CommSemiring A] (q z : A) (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + z * q ^ (i + 1)) =
      ∑ k ∈ Finset.range (N + 1), z ^ k * qBinom q N k * q ^ (k * (k + 1) / 2) := by
  rw [← rothe_qBinomial]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.succ_pos N), ih]

/-- Bridge between Rothe's $q$-binomial theorem and `QAnalogue.qFallingFactorial` over any
commutative ring `A`. -/
theorem rothe_qBinomial_eq_qFallingFactorial {A : Type*} [CommRing A] (q z : A) (N : ℕ) :
    qFallingFactorial q 1 (-z * q) N =
      ∑ k ∈ Finset.range (N + 1), z ^ k * qBinom q N k * q ^ (k * (k + 1) / 2) := by
  rw [← rothe_qBinomial_range, qFallingFactorial_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']; ring

/-- Bivariate polynomial form of Rothe's $q$-binomial theorem in `A[X][Z]` over any commutative
semiring `A`. -/
theorem rothe_qBinomial_poly (A : Type*) [CommSemiring A] (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ i)) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.X ^ k *
          Polynomial.C (polyQBinom A N k * (Polynomial.X : A[X]) ^ (k * (k + 1) / 2)) := by
  simp_rw [Polynomial.C_pow]
  have h := rothe_qBinomial (Polynomial.C (Polynomial.X : A[X])) (Polynomial.X : A[X][X]) N
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hbin : qBinom (Polynomial.C (Polynomial.X : A[X])) N k =
      Polynomial.C (polyQBinom A N k) := by
    simpa [polyQBinom_def] using (map_qBinom Polynomial.C (Polynomial.X : A[X]) N k).symm
  rw [hbin, ← Polynomial.C_pow, mul_assoc, ← map_mul Polynomial.C]

/-- Coefficient of `Z^k` in $\prod_{i = 1}^N (1 + Z X^i) \in A[X][Z]$. -/
theorem coeff_prod_one_add_X_mul_C_X_pow (A : Type*) [CommSemiring A] (N k : ℕ) :
    (∏ i ∈ Finset.Icc 1 N, (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ i))).coeff k =
      polyQBinom A N k * (Polynomial.X : A[X]) ^ (k * (k + 1) / 2) := by
  rw [rothe_qBinomial_poly, coeff_finset_sum]
  simp_rw [Polynomial.X_pow_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ∈ Finset.range (N + 1)
  · rw [Finset.sum_eq_single k (fun j _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hk h)]; simp
  · have hlt : N < k := by simpa [Finset.mem_range] using hk
    rw [Finset.sum_eq_zero (fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [show k ≠ j by omega]),
      polyQBinom_def, qBinom_eq_zero_of_lt _ hlt, zero_mul]

/-- Coefficient extraction of $X^{k(k+1)/2} \binom{N}{k}_X \in A[X]$ in terms of strict
exact-length partitions inside `{1, ..., N}` over any semiring `A`. -/
theorem coeff_pow_mul_polyQBinom (A : Type*) [Semiring A] (N k w : ℕ) :
    ((Polynomial.X : A[X]) ^ (k * (k + 1) / 2) * polyQBinom A N k).coeff w =
      (Nat.Partition.strictExactLenCount w k (Set.Icc 1 N) : A) := by
  have hN :
      ((Polynomial.X : ℕ[X]) ^ (k * (k + 1) / 2) * polyQBinom ℕ N k).coeff w =
        Nat.Partition.strictExactLenCount w k (Set.Icc 1 N) := by
    have hcoeff := coeff_coeff_prod_one_add_X_mul_C_X_pow (R := ℕ) (S := Finset.Icc 1 N)
      (fun i hi ↦ (Finset.mem_Icc.mp hi).1) k w
    rw [coeff_prod_one_add_X_mul_C_X_pow, Finset.coe_Icc, mul_comm] at hcoeff
    exact hcoeff
  rw [← map_polyQBinom (Nat.castRingHom A) N k, ← Polynomial.map_X (Nat.castRingHom A),
    ← Polynomial.map_pow, ← Polynomial.map_mul, Polynomial.coeff_map, hN, eq_natCast]

/-- Strict-partition generating identity over any semiring `A`:
$\sum_{w = 0}^{N(N+1)/2} s(w, k, \{1, \dots, N\})\, q^w = q^{k(k+1)/2} \binom{N}{k}_q$. -/
theorem sum_strictExactLenCount_mul_pow {A : Type*} [Semiring A] (q : A) (N k : ℕ) :
    ∑ w ∈ Finset.range (N * (N + 1) / 2 + 1),
        (Nat.Partition.strictExactLenCount w k (Set.Icc 1 N) : A) * q ^ w =
      q ^ (k * (k + 1) / 2) * qBinom q N k := by
  have hpolyN :
      ∑ w ∈ Finset.range (N * (N + 1) / 2 + 1),
          (Nat.Partition.strictExactLenCount w k (Set.Icc 1 N) : ℕ[X]) *
            (Polynomial.X : ℕ[X]) ^ w =
        (Polynomial.X : ℕ[X]) ^ (k * (k + 1) / 2) * polyQBinom ℕ N k := by
    ext w
    rw [coeff_finset_sum, coeff_pow_mul_polyQBinom]
    simp_rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
    by_cases hw : w ∈ Finset.range (N * (N + 1) / 2 + 1)
    · rw [Finset.sum_eq_single w (fun j _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hw h)]; simp
    · have hlt : N * (N + 1) / 2 < w := by simpa [Finset.mem_range] using hw
      rw [Finset.sum_eq_zero (fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [show w ≠ j by omega]),
        Nat.Partition.strictExactLenCount_Icc_eq_zero_of_tri_lt hlt, Nat.cast_zero]
  let φ : ℕ[X] →+* A :=
    Polynomial.eval₂RingHom' (Nat.castRingHom A) q fun c ↦ Nat.cast_commute c q
  have hX : φ Polynomial.X = q := Polynomial.eval₂_X _ _
  have hφ := congrArg φ hpolyN
  simpa only [φ, map_sum, map_mul, map_pow, map_natCast, hX, polyQBinom_def, map_qBinom] using hφ

/-- Specialization of Rothe's $q$-binomial theorem at `q = 1`, recovering the binomial theorem. -/
theorem rothe_qBinomial_eval_one {A : Type*} [CommSemiring A] (z : A) (N : ℕ) :
    (1 + z) ^ N = ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : A) * z ^ k := by
  have h := rothe_qBinomial (1 : A) z N
  have hprod : ∏ _i ∈ Finset.Icc 1 N, (1 + z * (1 : A) ^ _i) = (1 + z) ^ N := by simp
  rw [hprod] at h; rw [h]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, qBinom_one_left, mul_comm]

/-- Symmetry relating the `Z^n₁` and `Z^n₂` coefficients of
$\prod_{i = 1}^{n_1 + n_2} (1 + Z X^i) \in A[X][Z]$. -/
theorem coeff_prod_one_add_sub_self (A : Type*) [CommSemiring A] (n₁ n₂ : ℕ) :
    (∏ i ∈ Finset.Icc 1 (n₁ + n₂),
        (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ i))).coeff n₁ *
      (Polynomial.X : A[X]) ^ (n₂ * (n₂ + 1) / 2) =
    (∏ i ∈ Finset.Icc 1 (n₁ + n₂),
        (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ i))).coeff n₂ *
      (Polynomial.X : A[X]) ^ (n₁ * (n₁ + 1) / 2) := by
  rw [coeff_prod_one_add_X_mul_C_X_pow, coeff_prod_one_add_X_mul_C_X_pow]
  have hsym : polyQBinom A (n₁ + n₂) n₁ = polyQBinom A (n₁ + n₂) n₂ := by
    have h := qBinom_sub_self (Polynomial.X : A[X]) (n := n₁ + n₂) (k := n₁) (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at h; exact h.symm
  rw [hsym]; ring

/-! ### Derivatives at $q = 1$ and Exact Weighted Partition Moments -/

private noncomputable def shiftPolyQBinomZ (N k : ℕ) : ℤ[X] :=
  (Polynomial.X : ℤ[X]) ^ (k * (k + 1) / 2) * polyQBinom ℤ N k

private lemma shiftPolyQBinomZ_zero_right (N : ℕ) : shiftPolyQBinomZ N 0 = 1 := by
  simp [shiftPolyQBinomZ]

private lemma shiftPolyQBinomZ_zero_left_succ (k : ℕ) : shiftPolyQBinomZ 0 (k + 1) = 0 := by
  simp [shiftPolyQBinomZ]

private lemma shiftPolyQBinomZ_succ_succ (N k : ℕ) :
    shiftPolyQBinomZ (N + 1) (k + 1) =
      shiftPolyQBinomZ N (k + 1) + (Polynomial.X : ℤ[X]) ^ (N + 1) * shiftPolyQBinomZ N k := by
  by_cases hkn : k ≤ N
  · unfold shiftPolyQBinomZ
    rw [polyQBinom_def, qBinom_succ_succ']
    have hexp : (k + 1) * (k + 2) / 2 + (N - k) = N + 1 + k * (k + 1) / 2 := by
      rw [tri_succ_add]; omega
    calc (Polynomial.X : ℤ[X]) ^ ((k + 1) * (k + 2) / 2) *
          (qBinom (Polynomial.X : ℤ[X]) N (k + 1) +
            (Polynomial.X : ℤ[X]) ^ (N - k) * qBinom (Polynomial.X : ℤ[X]) N k)
        = (Polynomial.X : ℤ[X]) ^ ((k + 1) * (k + 2) / 2) * polyQBinom ℤ N (k + 1) +
            (Polynomial.X : ℤ[X]) ^ ((k + 1) * (k + 2) / 2 + (N - k)) * polyQBinom ℤ N k := by
            rw [mul_add, ← mul_assoc, ← pow_add]; simp only [polyQBinom_def]
      _ = (Polynomial.X : ℤ[X]) ^ ((k + 1) * (k + 2) / 2) * polyQBinom ℤ N (k + 1) +
            (Polynomial.X : ℤ[X]) ^ (N + 1) *
              ((Polynomial.X : ℤ[X]) ^ (k * (k + 1) / 2) * polyQBinom ℤ N k) := by
            rw [hexp, pow_add, mul_assoc]
  · have hlt : N < k := Nat.lt_of_not_ge hkn
    simp [shiftPolyQBinomZ, polyQBinom_def, qBinom_eq_zero_of_lt _ (by omega : N + 1 < k + 1),
      qBinom_eq_zero_of_lt _ (by omega : N < k + 1), qBinom_eq_zero_of_lt _ hlt]

private lemma eval_one_shiftPolyQBinomZ (N k : ℕ) :
    (shiftPolyQBinomZ N k).eval 1 = (Nat.choose N k : ℤ) := by
  simp [shiftPolyQBinomZ]

private lemma eval_derivative_X_pow_mul_one {R : Type*} [CommRing R] (m : ℕ) (h : R[X]) :
    ((Polynomial.X : R[X]) ^ m * h).derivative.eval 1 =
      (m : R) * h.eval 1 + h.derivative.eval 1 := by
  simp [Polynomial.derivative_mul, Polynomial.derivative_X_pow]

private lemma eval_theta_X_pow_mul_one {R : Type*} [CommRing R] (m : ℕ) (h : R[X]) :
    (Polynomial.X * ((Polynomial.X : R[X]) ^ m * h).derivative).derivative.eval 1 =
      (m : R) ^ 2 * h.eval 1 + 2 * (m : R) * h.derivative.eval 1 +
        (Polynomial.X * h.derivative).derivative.eval 1 := by
  cases m with
  | zero => simp
  | succ m =>
    have hd : ((Polynomial.X : R[X]) ^ (m + 1) * h).derivative =
        ((m + 1 : ℕ) : R[X]) * (Polynomial.X : R[X]) ^ m * h +
          (Polynomial.X : R[X]) ^ (m + 1) * h.derivative := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]; simp
    rw [hd, mul_add]
    simp only [← mul_assoc]
    rw [show (Polynomial.X : R[X]) * ((m + 1 : ℕ) : R[X]) * Polynomial.X ^ m =
        ((m + 1 : ℕ) : R[X]) * Polynomial.X ^ (m + 1) by ring,
      show (Polynomial.X : R[X]) * Polynomial.X ^ (m + 1) = Polynomial.X ^ (m + 2) by ring]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_natCast,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, zero_mul, zero_add, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast,
      Polynomial.eval_X, Polynomial.eval_pow, one_pow, mul_one, one_mul]
    push_cast; ring

private lemma deriv_shiftPolyQBinomZ_one (N k : ℕ) :
    2 * ((shiftPolyQBinomZ N k).derivative.eval 1) =
        (k : ℤ) * (N + 1) * (Nat.choose N k : ℤ) ∧
      12 * ((Polynomial.X * (shiftPolyQBinomZ N k).derivative).derivative.eval 1) =
        (k : ℤ) * (N + 1) * (((N : ℤ) - k) + 3 * k * (N + 1)) * (Nat.choose N k : ℤ) := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp [shiftPolyQBinomZ_zero_right]
    | succ k => simp [shiftPolyQBinomZ_zero_left_succ]
  | succ N ih =>
    cases k with
    | zero => simp [shiftPolyQBinomZ_zero_right]
    | succ k =>
      by_cases hkn : k ≤ N
      · have ih1 := ih (k + 1)
        have ih0 := ih k
        have hd1 :
            (shiftPolyQBinomZ (N + 1) (k + 1)).derivative.eval 1 =
              (shiftPolyQBinomZ N (k + 1)).derivative.eval 1 +
                ((N + 1 : ℕ) : ℤ) * (shiftPolyQBinomZ N k).eval 1 +
                (shiftPolyQBinomZ N k).derivative.eval 1 := by
          rw [shiftPolyQBinomZ_succ_succ, Polynomial.derivative_add, Polynomial.eval_add,
            eval_derivative_X_pow_mul_one]; ring
        have hd2 :
            (Polynomial.X * (shiftPolyQBinomZ (N + 1) (k + 1)).derivative).derivative.eval 1 =
              (Polynomial.X * (shiftPolyQBinomZ N (k + 1)).derivative).derivative.eval 1 +
                ((N + 1 : ℕ) : ℤ) ^ 2 * (shiftPolyQBinomZ N k).eval 1 +
                2 * ((N + 1 : ℕ) : ℤ) * (shiftPolyQBinomZ N k).derivative.eval 1 +
                (Polynomial.X * (shiftPolyQBinomZ N k).derivative).derivative.eval 1 := by
          rw [shiftPolyQBinomZ_succ_succ, Polynomial.derivative_add, mul_add,
            Polynomial.derivative_add, Polynomial.eval_add, eval_theta_X_pow_mul_one]; ring
        set c0 : ℤ := (Nat.choose N k : ℤ)
        set c1 : ℤ := (Nat.choose N (k + 1) : ℤ)
        set c2 : ℤ := (Nat.choose (N + 1) (k + 1) : ℤ)
        have hch : c1 = c2 - c0 := by
          have h := Nat.choose_succ_succ' N k; dsimp only [c0, c1, c2]; omega
        have habs : ((N : ℤ) + 1) * c0 = ((k : ℤ) + 1) * c2 := by
          have h := Nat.add_one_mul_choose_eq N k; dsimp only [c0, c2]; zify at h; linarith
        rw [eval_one_shiftPolyQBinomZ] at hd1 hd2
        constructor
        · calc 2 * (shiftPolyQBinomZ (N + 1) (k + 1)).derivative.eval 1
              = 2 * (shiftPolyQBinomZ N (k + 1)).derivative.eval 1 +
                  2 * ((N : ℤ) + 1) * c0 + 2 * (shiftPolyQBinomZ N k).derivative.eval 1 := by
                  rw [hd1]; push_cast; ring
            _ = ((k : ℤ) + 1) * ((N : ℤ) + 1) * (c2 - c0) +
                  ((k : ℤ) + 2) * (((N : ℤ) + 1) * c0) := by
                  rw [ih1.1, ih0.1, hch]; push_cast; ring
            _ = ((k : ℤ) + 1) * ((N : ℤ) + 1) * c2 + (((N : ℤ) + 1) * c0) := by ring
            _ = ((k + 1 : ℕ) : ℤ) * ((N + 1 : ℕ) + 1) * c2 := by rw [habs]; push_cast; ring
        · calc 12 * (Polynomial.X * (shiftPolyQBinomZ (N + 1) (k + 1)).derivative).derivative.eval 1
              = 12 * (Polynomial.X * (shiftPolyQBinomZ N (k + 1)).derivative).derivative.eval 1 +
                  12 * ((N : ℤ) + 1) ^ 2 * c0 +
                  12 * ((N : ℤ) + 1) * (2 * (shiftPolyQBinomZ N k).derivative.eval 1) +
                  12 * (Polynomial.X * (shiftPolyQBinomZ N k).derivative).derivative.eval 1 := by
                  rw [hd2]; push_cast; ring
            _ = ((k : ℤ) + 1) * ((N : ℤ) + 1) *
                    (((N : ℤ) - ((k : ℤ) + 1)) + 3 * ((k : ℤ) + 1) * ((N : ℤ) + 1)) * (c2 - c0) +
                  (12 * ((N : ℤ) + 1) + 12 * (k : ℤ) * ((N : ℤ) + 1) +
                    (k : ℤ) * (((N : ℤ) - k) + 3 * k * ((N : ℤ) + 1))) * (((N : ℤ) + 1) * c0) := by
                  rw [ih1.2, ih0.1, ih0.2, hch]; push_cast; ring
            _ = ((k : ℤ) + 1) * ((N : ℤ) + 1) *
                    (((N : ℤ) - ((k : ℤ) + 1)) + 3 * ((k : ℤ) + 1) * ((N : ℤ) + 1)) * c2 +
                  (12 * ((N : ℤ) + 1) + 12 * (k : ℤ) * ((N : ℤ) + 1) +
                    (k : ℤ) * (((N : ℤ) - k) + 3 * k * ((N : ℤ) + 1)) -
                    ((k : ℤ) + 1) *
                      (((N : ℤ) - ((k : ℤ) + 1)) + 3 * ((k : ℤ) + 1) * ((N : ℤ) + 1))) *
                    (((N : ℤ) + 1) * c0) := by ring
            _ = ((k + 1 : ℕ) : ℤ) * ((N + 1 : ℕ) + 1) *
                    ((((N + 1 : ℕ) : ℤ) - (k + 1 : ℕ)) + 3 * (k + 1 : ℕ) * ((N + 1 : ℕ) + 1)) *
                    c2 := by
                  rw [habs]; push_cast; ring
      · have hlt : N + 1 < k + 1 := by omega
        have hzero : shiftPolyQBinomZ (N + 1) (k + 1) = 0 := by
          simp [shiftPolyQBinomZ, polyQBinom_def, qBinom_eq_zero_of_lt _ hlt]
        simp [hzero, Nat.choose_eq_zero_of_lt hlt]

/-- Cleared-denominator first derivative at $X = 1$ of
$X^{n_1(n_1 + 1)/2} \binom{n_1 + n_2}{n_1}_X$ over any commutative ring `R`. -/
theorem two_mul_eval_derivative_pow_mul_polyQBinom_one (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    2 * (((Polynomial.X : R[X]) ^ (n₁ * (n₁ + 1) / 2) *
        polyQBinom R (n₁ + n₂) n₁).derivative.eval 1) =
      (n₁ : R) * (n₁ + n₂ + 1) * Nat.choose (n₁ + n₂) n₁ := by
  have hZ := (deriv_shiftPolyQBinomZ_one (n₁ + n₂) n₁).1
  have hmap : ((Polynomial.X : R[X]) ^ (n₁ * (n₁ + 1) / 2) * polyQBinom R (n₁ + n₂) n₁) =
      (shiftPolyQBinomZ (n₁ + n₂) n₁).map (Int.castRingHom R) := by
    simp [shiftPolyQBinomZ, map_polyQBinom]
  rw [hmap, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_one,
    show (2 : R) = Int.castRingHom R 2 by simp, ← map_mul, hZ]
  simp only [eq_intCast, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
  push_cast; ring

/-- Cleared-denominator second-moment derivative $(X F')'(1)$ of
$F(X) = X^{n_1(n_1 + 1)/2} \binom{n_1 + n_2}{n_1}_X$ over any commutative ring `R`. -/
theorem twelve_mul_eval_derivative_X_mul_derivative_pow_mul_polyQBinom_one
    (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    12 * ((Polynomial.X * ((Polynomial.X : R[X]) ^ (n₁ * (n₁ + 1) / 2) *
        polyQBinom R (n₁ + n₂) n₁).derivative).derivative.eval 1) =
      (n₁ : R) * (n₁ + n₂ + 1) * (n₂ + 3 * n₁ * (n₁ + n₂ + 1)) * Nat.choose (n₁ + n₂) n₁ := by
  have hZ := (deriv_shiftPolyQBinomZ_one (n₁ + n₂) n₁).2
  have hmap : Polynomial.X * ((Polynomial.X : R[X]) ^ (n₁ * (n₁ + 1) / 2) *
      polyQBinom R (n₁ + n₂) n₁).derivative =
      (Polynomial.X * (shiftPolyQBinomZ (n₁ + n₂) n₁).derivative).map (Int.castRingHom R) := by
    rw [Polynomial.map_mul, Polynomial.map_X, ← Polynomial.derivative_map]
    simp [shiftPolyQBinomZ, map_polyQBinom]
  rw [hmap, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_one,
    show (12 : R) = Int.castRingHom R 12 by simp, ← map_mul, hZ]
  simp only [eq_intCast, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    Int.cast_ofNat]
  push_cast; ring

/-- Cleared-denominator first derivative at $X = 1$ of $\binom{n_1 + n_2}{n_1}_X$ over any
commutative ring `R`. -/
theorem two_mul_eval_derivative_polyQBinom_one (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    2 * ((polyQBinom R (n₁ + n₂) n₁).derivative.eval 1) =
      (n₁ : R) * n₂ * Nat.choose (n₁ + n₂) n₁ := by
  have h := two_mul_eval_derivative_pow_mul_polyQBinom_one R n₁ n₂
  rw [eval_derivative_X_pow_mul_one, polyQBinom_eval_one] at h
  have hdvd : 2 ∣ n₁ * (n₁ + 1) := Nat.even_mul_succ_self n₁ |>.two_dvd
  have hcast : ((n₁ * (n₁ + 1) / 2 : ℕ) : R) * 2 = (n₁ : R) * (n₁ + 1) := by
    have hc := congrArg ((↑) : ℕ → R) (Nat.div_mul_cancel hdvd); push_cast at hc; exact hc
  linear_combination h - (Nat.choose (n₁ + n₂) n₁ : R) * hcast

/-- Cleared-denominator second-moment derivative $(X B')'(1)$ of
$B(X) = \binom{n_1 + n_2}{n_1}_X$ over any commutative ring `R`. -/
theorem twelve_mul_eval_derivative_X_mul_derivative_polyQBinom_one
    (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    12 * ((Polynomial.X * (polyQBinom R (n₁ + n₂) n₁).derivative).derivative.eval 1) =
      (n₁ : R) * n₂ * (n₁ + n₂ + 1 + 3 * n₁ * n₂) * Nat.choose (n₁ + n₂) n₁ := by
  have h1 := two_mul_eval_derivative_polyQBinom_one R n₁ n₂
  have h2 := twelve_mul_eval_derivative_X_mul_derivative_pow_mul_polyQBinom_one R n₁ n₂
  rw [eval_theta_X_pow_mul_one, polyQBinom_eval_one] at h2
  have hdvd : 2 ∣ n₁ * (n₁ + 1) := Nat.even_mul_succ_self n₁ |>.two_dvd
  have hcast : 2 * ((n₁ * (n₁ + 1) / 2 : ℕ) : R) = (n₁ : R) * (n₁ + 1) := by
    have hc := congrArg ((↑) : ℕ → R) (Nat.mul_div_cancel' hdvd); push_cast at hc; exact hc
  set m : R := ((n₁ * (n₁ + 1) / 2 : ℕ) : R)
  have hm2 : 12 * m ^ 2 = 3 * (n₁ : R) ^ 2 * ((n₁ : R) + 1) ^ 2 := by
    linear_combination 3 * (2 * m + (n₁ : R) * (n₁ + 1)) * hcast
  have h24m :
      12 * (2 * m * (polyQBinom R (n₁ + n₂) n₁).derivative.eval 1) =
        6 * (n₁ : R) * (n₁ + 1) * ((n₁ : R) * n₂ * Nat.choose (n₁ + n₂) n₁) := by
    linear_combination 12 * m * h1 + 6 * (n₁ : R) * n₂ * (Nat.choose (n₁ + n₂) n₁ : R) * hcast
  linear_combination h2 - hm2 * (Nat.choose (n₁ + n₂) n₁ : R) - h24m

/-- First derivative at $X = 1$ of $X^{n_1(n_1 + 1)/2} \binom{n_1 + n_2}{n_1}_X$ over any field of
characteristic zero. -/
theorem eval_derivative_pow_mul_polyQBinom_one (K : Type*) [Field K] [CharZero K] (n₁ n₂ : ℕ) :
    (((Polynomial.X : K[X]) ^ (n₁ * (n₁ + 1) / 2) * polyQBinom K (n₁ + n₂) n₁).derivative.eval 1) =
      (n₁ : K) * (n₁ + n₂ + 1) / 2 * Nat.choose (n₁ + n₂) n₁ := by
  linear_combination (1 / 2 : K) * two_mul_eval_derivative_pow_mul_polyQBinom_one K n₁ n₂

/-- Second-moment derivative $(X F')'(1)$ of
$F(X) = X^{n_1(n_1 + 1)/2} \binom{n_1 + n_2}{n_1}_X$ over any field of characteristic zero. -/
theorem eval_derivative_X_mul_derivative_pow_mul_polyQBinom_one
    (K : Type*) [Field K] [CharZero K] (n₁ n₂ : ℕ) :
    ((Polynomial.X * ((Polynomial.X : K[X]) ^ (n₁ * (n₁ + 1) / 2) *
        polyQBinom K (n₁ + n₂) n₁).derivative).derivative.eval 1) =
      (n₁ : K) * (n₁ + n₂ + 1) * (n₂ + 3 * n₁ * (n₁ + n₂ + 1)) / 12 * Nat.choose (n₁ + n₂) n₁ := by
  linear_combination
    (1 / 12 : K) * twelve_mul_eval_derivative_X_mul_derivative_pow_mul_polyQBinom_one K n₁ n₂

/-- First derivative at $X = 1$ of $\binom{n_1 + n_2}{n_1}_X$ over any field of characteristic
zero. -/
theorem eval_derivative_polyQBinom_one (K : Type*) [Field K] [CharZero K] (n₁ n₂ : ℕ) :
    ((polyQBinom K (n₁ + n₂) n₁).derivative.eval 1) =
      (n₁ : K) * n₂ / 2 * Nat.choose (n₁ + n₂) n₁ := by
  linear_combination (1 / 2 : K) * two_mul_eval_derivative_polyQBinom_one K n₁ n₂

/-- Second-moment derivative $(X B')'(1)$ of $B(X) = \binom{n_1 + n_2}{n_1}_X$ over any field of
characteristic zero. -/
theorem eval_derivative_X_mul_derivative_polyQBinom_one
    (K : Type*) [Field K] [CharZero K] (n₁ n₂ : ℕ) :
    ((Polynomial.X * (polyQBinom K (n₁ + n₂) n₁).derivative).derivative.eval 1) =
      (n₁ : K) * n₂ * (n₁ + n₂ + 1 + 3 * n₁ * n₂) / 12 * Nat.choose (n₁ + n₂) n₁ := by
  linear_combination
    (1 / 12 : K) * twelve_mul_eval_derivative_X_mul_derivative_polyQBinom_one K n₁ n₂

private lemma fun_pow_mul_qBinom_eq_eval (n₁ n₂ : ℕ) :
    (fun q : ℝ ↦ q ^ (n₁ * (n₁ + 1) / 2) * qBinom q (n₁ + n₂) n₁) =
      fun q : ℝ ↦ ((Polynomial.X : ℝ[X]) ^ (n₁ * (n₁ + 1) / 2) *
        polyQBinom ℝ (n₁ + n₂) n₁).eval q := by
  ext q; simp [eval_polyQBinom]

private lemma fun_qBinom_eq_eval (n₁ n₂ : ℕ) :
    (fun q : ℝ ↦ qBinom q (n₁ + n₂) n₁) =
      fun q : ℝ ↦ (polyQBinom ℝ (n₁ + n₂) n₁).eval q := by
  ext q; simp [eval_polyQBinom]

/-- Real-analytic first derivative of $q \mapsto q^{n_1(n_1 + 1)/2} \binom{n_1 + n_2}{n_1}_q$ at
$q = 1$. -/
theorem deriv_pow_mul_qBinom_one (n₁ n₂ : ℕ) :
    deriv (fun q : ℝ ↦ q ^ (n₁ * (n₁ + 1) / 2) * qBinom q (n₁ + n₂) n₁) 1 =
      (n₁ : ℝ) * (n₁ + n₂ + 1) / 2 * Nat.choose (n₁ + n₂) n₁ := by
  rw [fun_pow_mul_qBinom_eq_eval, Polynomial.deriv]
  exact eval_derivative_pow_mul_polyQBinom_one ℝ n₁ n₂

/-- Real-analytic second-moment derivative of
$q \mapsto q \frac{d}{dq}\bigl(q^{n_1(n_1 + 1)/2} \binom{n_1 + n_2}{n_1}_q\bigr)$ at $q = 1$. -/
theorem deriv_mul_deriv_pow_mul_qBinom_one (n₁ n₂ : ℕ) :
    deriv (fun q : ℝ ↦ q * deriv (fun r : ℝ ↦ r ^ (n₁ * (n₁ + 1) / 2) * qBinom r (n₁ + n₂) n₁) q)
        1 =
      (n₁ : ℝ) * (n₁ + n₂ + 1) * (n₂ + 3 * n₁ * (n₁ + n₂ + 1)) / 12 * Nat.choose (n₁ + n₂) n₁ := by
  have hfun :
      (fun q : ℝ ↦ q * deriv (fun r : ℝ ↦ r ^ (n₁ * (n₁ + 1) / 2) * qBinom r (n₁ + n₂) n₁) q) =
        fun q : ℝ ↦ (Polynomial.X * ((Polynomial.X : ℝ[X]) ^ (n₁ * (n₁ + 1) / 2) *
          polyQBinom ℝ (n₁ + n₂) n₁).derivative).eval q := by
    ext q; rw [fun_pow_mul_qBinom_eq_eval, Polynomial.deriv]; simp
  rw [hfun, Polynomial.deriv]
  exact eval_derivative_X_mul_derivative_pow_mul_polyQBinom_one ℝ n₁ n₂

/-- Real-analytic first derivative of $q \mapsto \binom{n_1 + n_2}{n_1}_q$ at $q = 1$. -/
theorem deriv_qBinom_one (n₁ n₂ : ℕ) :
    deriv (fun q : ℝ ↦ qBinom q (n₁ + n₂) n₁) 1 = (n₁ : ℝ) * n₂ / 2 * Nat.choose (n₁ + n₂) n₁ := by
  rw [fun_qBinom_eq_eval, Polynomial.deriv]
  exact eval_derivative_polyQBinom_one ℝ n₁ n₂

/-- Real-analytic second-moment derivative of
$q \mapsto q \frac{d}{dq}\binom{n_1 + n_2}{n_1}_q$ at $q = 1$. -/
theorem deriv_mul_deriv_qBinom_one (n₁ n₂ : ℕ) :
    deriv (fun q : ℝ ↦ q * deriv (fun r : ℝ ↦ qBinom r (n₁ + n₂) n₁) q) 1 =
      (n₁ : ℝ) * n₂ * (n₁ + n₂ + 1 + 3 * n₁ * n₂) / 12 * Nat.choose (n₁ + n₂) n₁ := by
  have hfun : (fun q : ℝ ↦ q * deriv (fun r : ℝ ↦ qBinom r (n₁ + n₂) n₁) q) =
      fun q : ℝ ↦ (Polynomial.X * (polyQBinom ℝ (n₁ + n₂) n₁).derivative).eval q := by
    ext q; rw [fun_qBinom_eq_eval, Polynomial.deriv]; simp
  rw [hfun, Polynomial.deriv]
  exact eval_derivative_X_mul_derivative_polyQBinom_one ℝ n₁ n₂

private lemma eval_derivative_sum_C_mul_X_pow_one (n : ℕ) (c : ℕ → ℕ) :
    (∑ w ∈ Finset.range n, Polynomial.C (c w : ℤ) * (Polynomial.X : ℤ[X]) ^ w).derivative.eval 1 =
      ∑ w ∈ Finset.range n, (w : ℤ) * (c w : ℤ) := by
  rw [Polynomial.derivative_sum, eval_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [Polynomial.derivative_mul, Polynomial.derivative_X_pow]; ring

private lemma eval_theta_sum_C_mul_X_pow_one (n : ℕ) (c : ℕ → ℕ) :
    (Polynomial.X *
        (∑ w ∈ Finset.range n,
          Polynomial.C (c w : ℤ) * (Polynomial.X : ℤ[X]) ^ w).derivative).derivative.eval 1 =
      ∑ w ∈ Finset.range n, (w : ℤ) ^ 2 * (c w : ℤ) := by
  rw [Polynomial.derivative_sum, Finset.mul_sum, Polynomial.derivative_sum, eval_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases w with
  | zero => simp
  | succ w => simp [Polynomial.derivative_mul, Polynomial.derivative_X_pow]; ring

private lemma sum_strictExactLenCount_polyZ (n₁ n₂ : ℕ) :
    ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
        Polynomial.C (Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) : ℤ) *
          (Polynomial.X : ℤ[X]) ^ w =
      (Polynomial.X : ℤ[X]) ^ (n₁ * (n₁ + 1) / 2) * polyQBinom ℤ (n₁ + n₂) n₁ := by
  simpa [polyQBinom_def] using
    sum_strictExactLenCount_mul_pow (Polynomial.X : ℤ[X]) (n₁ + n₂) n₁

private lemma sum_boundedLenCount_polyZ (n₁ n₂ : ℕ) :
    ∑ w ∈ Finset.range (n₁ * n₂ + 1),
        Polynomial.C (Nat.Partition.boundedLenCount n₁ w (Set.Icc 1 n₂) : ℤ) *
          (Polynomial.X : ℤ[X]) ^ w =
      polyQBinom ℤ (n₁ + n₂) n₁ := by
  rw [add_comm n₁ n₂]; exact sum_C_boundedLenCount_mul_X_pow ℤ n₁ n₂

/-- First weighted moment in `ℕ` for strict partitions of length `n₁` in `{1, ..., n₁ + n₂}`. -/
theorem sum_mul_strictExactLenCount (n₁ n₂ : ℕ) :
    2 * ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
        w * Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) =
      n₁ * (n₁ + n₂ + 1) * Nat.choose (n₁ + n₂) n₁ := by
  have hderiv := congrArg (fun p : ℤ[X] ↦ 2 * p.derivative.eval 1)
    (sum_strictExactLenCount_polyZ n₁ n₂)
  rw [two_mul_eval_derivative_pow_mul_polyQBinom_one ℤ n₁ n₂,
    eval_derivative_sum_C_mul_X_pow_one] at hderiv
  exact_mod_cast hderiv

/-- Second weighted moment in `ℕ` for strict partitions of length `n₁` in
`{1, ..., n₁ + n₂}`. -/
theorem sum_sq_mul_strictExactLenCount (n₁ n₂ : ℕ) :
    12 * ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
        w ^ 2 * Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) =
      n₁ * (n₁ + n₂ + 1) * (n₂ + 3 * n₁ * (n₁ + n₂ + 1)) * Nat.choose (n₁ + n₂) n₁ := by
  have hderiv := congrArg (fun p : ℤ[X] ↦ 12 * (Polynomial.X * p.derivative).derivative.eval 1)
    (sum_strictExactLenCount_polyZ n₁ n₂)
  rw [twelve_mul_eval_derivative_X_mul_derivative_pow_mul_polyQBinom_one ℤ n₁ n₂,
    eval_theta_sum_C_mul_X_pow_one] at hderiv
  exact_mod_cast hderiv

/-- First weighted moment in `ℕ` for bounded-length partitions into at most `n₁` parts in
`{1, ..., n₂}`. -/
theorem sum_mul_boundedLenCount (n₁ n₂ : ℕ) :
    2 * ∑ w ∈ Finset.range (n₁ * n₂ + 1),
        w * Nat.Partition.boundedLenCount n₁ w (Set.Icc 1 n₂) =
      n₁ * n₂ * Nat.choose (n₁ + n₂) n₁ := by
  have hderiv := congrArg (fun p : ℤ[X] ↦ 2 * p.derivative.eval 1)
    (sum_boundedLenCount_polyZ n₁ n₂)
  rw [two_mul_eval_derivative_polyQBinom_one ℤ n₁ n₂,
    eval_derivative_sum_C_mul_X_pow_one] at hderiv
  exact_mod_cast hderiv

/-- Second weighted moment in `ℕ` for bounded-length partitions into at most `n₁` parts in
`{1, ..., n₂}`. -/
theorem sum_sq_mul_boundedLenCount (n₁ n₂ : ℕ) :
    12 * ∑ w ∈ Finset.range (n₁ * n₂ + 1),
        w ^ 2 * Nat.Partition.boundedLenCount n₁ w (Set.Icc 1 n₂) =
      n₁ * n₂ * (n₁ + n₂ + 1 + 3 * n₁ * n₂) * Nat.choose (n₁ + n₂) n₁ := by
  have hderiv := congrArg (fun p : ℤ[X] ↦ 12 * (Polynomial.X * p.derivative).derivative.eval 1)
    (sum_boundedLenCount_polyZ n₁ n₂)
  rw [twelve_mul_eval_derivative_X_mul_derivative_polyQBinom_one ℤ n₁ n₂,
    eval_theta_sum_C_mul_X_pow_one] at hderiv
  exact_mod_cast hderiv

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

private lemma polyQBinom_four_two :
    polyQBinom ℤ 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have h22 : polyQBinom ℤ 2 2 = 1 := by simp [polyQBinom_def]
  have h31 : polyQBinom ℤ 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_succ, qInt_one_right]; ring
  have h21 : polyQBinom ℤ 2 1 = 1 + Polynomial.X := by
    rw [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_one_right]; ring
  have h32 : polyQBinom ℤ 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [polyQBinom_succ_succ, h22, h21]; ring
  rw [polyQBinom_succ_succ, h32, h31]; ring

/-- Concrete polynomial evaluation $\binom{5}{2}_X = 1 + X + 2 X^2 + 2 X^3 + 2 X^4 + X^5 + X^6$
in $\mathbb{Z}[X]$. -/
theorem polyQBinom_five_two :
    polyQBinom ℤ 5 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  have h41 : polyQBinom ℤ 4 1 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_one_right]; ring
  rw [polyQBinom_succ_succ, polyQBinom_four_two, h41]; ring

/-- Concrete shifted polynomial evaluation for `(n₁, n₂) = (2, 3)`:
$X^3 \binom{5}{2}_X = X^3 + X^4 + 2 X^5 + 2 X^6 + 2 X^7 + X^8 + X^9$ in $\mathbb{Z}[X]$, with
coefficient check at $X^5$. -/
theorem X_cube_mul_polyQBinom_five_two :
    (Polynomial.X : ℤ[X]) ^ 3 * polyQBinom ℤ 5 2 =
      Polynomial.X ^ 3 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 +
        2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 ∧
      Nat.Partition.strictExactLenCount 5 2 (Set.Icc 1 5) = 2 := by
  have hpoly : (Polynomial.X : ℤ[X]) ^ 3 * polyQBinom ℤ 5 2 =
      Polynomial.X ^ 3 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 +
        2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
    rw [polyQBinom_five_two]; ring
  refine ⟨hpoly, ?_⟩
  have hcoeff := coeff_pow_mul_polyQBinom ℤ 5 2 5
  rw [show 2 * (2 + 1) / 2 = 3 from rfl, hpoly] at hcoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at hcoeff
  norm_num at hcoeff; exact_mod_cast hcoeff.symm

/-- Non-vacuity witness: `boundedLenCount 3 5 (Set.Icc 1 4) = 4`. -/
theorem boundedLenCount_three_five_Icc_four :
    Nat.Partition.boundedLenCount 3 5 (Set.Icc 1 4) = 4 := by
  have h73 := coeff_polyQBinom ℤ 3 4 5
  have h53 : polyQBinom ℤ 5 3 = polyQBinom ℤ 5 2 := by
    simpa [polyQBinom_def] using qBinom_sub_self (Polynomial.X : ℤ[X]) (n := 5) (k := 2) (by omega)
  have h51 : polyQBinom ℤ 5 1 =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_succ,
      qInt_one_right]; ring
  have h62 : polyQBinom ℤ 6 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 +
        Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
    rw [polyQBinom_succ_succ, polyQBinom_five_two, h51]; ring
  have h73_val : polyQBinom ℤ 7 3 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        4 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 6 +
        4 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 + 3 * Polynomial.X ^ 9 +
        2 * Polynomial.X ^ 10 + Polynomial.X ^ 11 + Polynomial.X ^ 12 := by
    rw [polyQBinom_succ_succ, polyQBinom_succ_succ, h53, polyQBinom_five_two, h62]; ring
  rw [h73_val] at h73
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h73
  norm_num at h73; exact_mod_cast h73.symm

/-- Non-vacuity witness: `strictExactLenCount 5 2 (Set.Icc 1 4) = 2`. -/
theorem strictExactLenCount_five_two_Icc_four :
    Nat.Partition.strictExactLenCount 5 2 (Set.Icc 1 4) = 2 := by
  rw [Nat.Partition.strictExactLenCount_Icc_eq_boundedLenCount_of_le 5 2 4 (by omega) (by omega)]
  have h42 : (polyQBinom ℤ 4 2).coeff 2 =
      (Nat.Partition.boundedLenCount 2 (5 - 2 * (2 + 1) / 2) (Set.Icc 1 (4 - 2)) : ℤ) := by
    simpa using coeff_polyQBinom ℤ 2 2 2
  rw [polyQBinom_four_two] at h42
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h42
  norm_num at h42; exact_mod_cast h42.symm

/-- Sharpness witnesses for the bounding thresholds of `boundedLenCount` and
`strictExactLenCount`. -/
theorem rothe_partition_sharpness_witnesses :
    Nat.Partition.boundedLenCount 1 2 (Set.Icc 1 1) = 0 ∧
      Nat.Partition.strictExactLenCount 2 2 (Set.Icc 1 4) = 0 ∧
      Nat.Partition.strictExactLenCount 3 3 (Set.Icc 1 2) = 0 :=
  ⟨Nat.Partition.boundedLenCount_eq_zero_of_mul_lt Set.Subset.rfl (by omega),
   Nat.Partition.strictExactLenCount_eq_zero_of_lt_tri _ (by omega),
   Nat.Partition.strictExactLenCount_eq_zero_of_lt_sub Set.Subset.rfl (by omega)⟩

end QAnalogue
