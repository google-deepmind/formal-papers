/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Tactic.NormNum

/-!
# Cyclic Shifts and Raney's Cycle Lemma

Cyclic index shifts via `finCycle : Fin m → Equiv.Perm (Fin m)` and inclusive prefix sums
`finPrefixSum`, Raney's Cycle Lemma (`existsUnique_finCycle_finPrefixSum_pos`, `raneyShift`, and
`existsUnique_rotate_sum_take_pos`) characterizing the unique cyclic shift with strictly positive
partial sums for integer tuples of total sum `1` (Graham–Knuth–Patashnik, *Concrete Mathematics*,
§7.5, p. 359), the orbit-enumeration bijection `raneyActionEquiv` and `Finset` cardinality formula
`mul_card_filter_finPrefixSum_pos`, and concrete non-vacuity and hypothesis-sharpness witnesses.

The published cycle lemma in Dershowitz–Zaks (1990, §1, pp. 35–37) concerns sequences whose
steps are `+1` or `-k`, for a positive integer `k`. With `m` positive steps and `n` negative
steps, it counts `m - k*n` dominating cyclic shifts when `m ≥ k*n`. Its second proof uses
a valley criterion that motivates the last-minimum construction here. Our unit-total theorem
permits arbitrary integer steps, not just these two values; it does not state the general
`m - k*n` counting theorem. The finite-index implementation, weight-parametrized orbit
bijection, and sharpness examples are local constructions.

## Main declarations

- `Combinatorics.val_finCycle_apply`, `Combinatorics.finCycle_zero`,
  `Combinatorics.finCycle_trans`, `Combinatorics.finCycle_symm`,
  `Combinatorics.finCycle_injective`, `Combinatorics.ofFn_comp_finCycle`: explicit coordinate
  formula, group laws, injectivity, and `List.rotate` bridge for `finCycle`.
- `Combinatorics.finPrefixSum`, `Combinatorics.finPrefixSum_def`,
  `Combinatorics.finPrefixSum_zero`, `Combinatorics.finPrefixSum_castSucc_succ`,
  `Combinatorics.finPrefixSum_last`, `Combinatorics.sum_take_ofFn_succ`: inclusive prefix sums on
  `Fin m → M`, boundary/step recurrences, and `List.take` bridge.
- `Combinatorics.existsUnique_finCycle_finPrefixSum_pos`, `Combinatorics.raneyShift`,
  `Combinatorics.raneyShift_spec`, `Combinatorics.eq_raneyShift_iff`,
  `Combinatorics.raneyShift_comp_finCycle`, `Combinatorics.existsUnique_rotate_sum_take_pos`:
  Raney's Cycle Lemma on `Fin m → ℤ` and `List ℤ`, together with the computable canonical shift
  `raneyShift` and its equivariance law.
- `Combinatorics.raneyActionEquiv`, `Combinatorics.raneyActionEquiv_apply`,
  `Combinatorics.raneyActionEquiv_symm_apply_fst_val`,
  `Combinatorics.raneyActionEquiv_symm_apply_snd`,
  `Combinatorics.mul_card_filter_finPrefixSum_pos`: cyclic shift orbit decomposition and `Finset`
  quotient enumeration corollary.
- `Combinatorics.raneyShift_vec_four`, `Combinatorics.finPrefixSum_vec_four_comp_finCycle`:
  concrete exported `m = 4` witness. The nonexported lemmas
  `exists_ne_finCycle_finPrefixSum_pos_of_sum_eq_two` and
  `exists_ne_finCycle_finPrefixSum_pos_rat` are local sharpness checks for the unit-sum and
  integrality hypotheses.

## References

* Nachum Dershowitz, Shmuel Zaks, *The Cycle Lemma and Some Applications*, European Journal of
  Combinatorics 11 (1990), 35–40, §1 (DOI: 10.1016/S0195-6698(13)80053-4).
* Mark Shattuck, *Combinatorial proofs of totals of some statistics on Catalan words*,
  arXiv:2512.07008 (2025) (source licensed under CC BY 4.0).
-/

open scoped Finset

namespace Combinatorics

/-! ### Cyclic Shifts via `finCycle` and Inclusive Prefix Sums -/

section FinCycle

/-- Explicit piecewise coordinate formula for the cyclic shift `finCycle r` on `Fin m`. -/
public theorem val_finCycle_apply {m : ℕ} (r i : Fin m) :
    (finCycle r i : ℕ) =
      if (i : ℕ) + (r : ℕ) < m then (i : ℕ) + (r : ℕ) else (i : ℕ) + (r : ℕ) - m := by
  rw [finCycle_apply, Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h)]
    exact Nat.mod_eq_of_lt (by omega)

/-- Shifting by `0 : Fin m` is the identity permutation `Equiv.refl (Fin m)`. -/
public theorem finCycle_zero {m : ℕ} [NeZero m] : finCycle (0 : Fin m) = Equiv.refl (Fin m) := by
  ext i
  simp

/-- Composing cyclic shifts `finCycle r₁` and `finCycle r₂` adds their shift parameters. -/
public theorem finCycle_trans {m : ℕ} (r₁ r₂ : Fin m) :
    (finCycle r₁).trans (finCycle r₂) = finCycle (r₁ + r₂) := by
  ext i
  simp [add_assoc]

/-- The inverse of `finCycle r` is `finCycle (-r)`. -/
public theorem finCycle_symm {m : ℕ} (r : Fin m) : (finCycle r).symm = finCycle (-r) := by
  have : NeZero m := ⟨Nat.ne_of_gt r.pos⟩
  ext i
  simp [sub_eq_add_neg]

/-- The cyclic shift map `finCycle : Fin m → Equiv.Perm (Fin m)` is injective. -/
public theorem finCycle_injective {m : ℕ} :
    Function.Injective (finCycle : Fin m → Equiv.Perm (Fin m)) := by
  intro r₁ r₂ h
  have : NeZero m := ⟨Nat.ne_of_gt r₁.pos⟩
  simpa using Equiv.congr_fun h 0

private lemma comp_finCycle_comp_finCycle {α : Type*} {m : ℕ} (s : Fin m → α) (r₁ r₂ : Fin m) :
    (s ∘ finCycle r₁) ∘ finCycle r₂ = s ∘ finCycle (r₂ + r₁) := by
  ext i
  change s (((finCycle r₂).trans (finCycle r₁)) i) = s (finCycle (r₂ + r₁) i)
  rw [finCycle_trans]

/-- Precomposing `s : Fin m → α` with `finCycle r` rotates `List.ofFn s` left by `(r : ℕ)`. -/
public theorem ofFn_comp_finCycle {α : Type*} {m : ℕ} (s : Fin m → α) (r : Fin m) :
    List.ofFn (fun i ↦ s (finCycle r i)) = (List.ofFn s).rotate (r : ℕ) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_rotate, List.length_ofFn]
    rfl

end FinCycle

section PrefixSum

variable {M : Type*} [AddCommMonoid M]

/-- Inclusive prefix sum `∑_{i ≤ j} s(i)` of a tuple `s : Fin m → M` up to index `j : Fin m`. -/
@[expose] public def finPrefixSum {m : ℕ} (s : Fin m → M) (j : Fin m) : M :=
  ∑ i : Fin m with i ≤ j, s i

/-- Unfolding identity for `finPrefixSum`. -/
public theorem finPrefixSum_def {m : ℕ} (s : Fin m → M) (j : Fin m) :
    finPrefixSum s j = ∑ i : Fin m with i ≤ j, s i :=
  rfl

/-- At index `0`, `finPrefixSum s 0` equals the initial entry `s 0`. -/
@[simp, grind =]
public theorem finPrefixSum_zero {m : ℕ} (s : Fin (m + 1) → M) :
    finPrefixSum s 0 = s 0 := by
  rw [finPrefixSum_def]
  have hflt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ 0) = {0} := by
    ext i
    simp
  rw [hflt, Finset.sum_singleton]

/-- One-step recurrence for `finPrefixSum` along `Fin.succ` and `Fin.castSucc`. -/
@[simp, grind =]
public theorem finPrefixSum_castSucc_succ {m : ℕ} (s : Fin (m + 1) → M) (i : Fin m) :
    finPrefixSum s i.succ = finPrefixSum s i.castSucc + s i.succ := by
  simp only [finPrefixSum_def]
  have hflt : Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ i.succ) =
      insert i.succ (Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ i.castSucc)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  have hmem : i.succ ∉ Finset.univ.filter (fun k : Fin (m + 1) ↦ k ≤ i.castSucc) := by
    simp [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  rw [hflt, Finset.sum_insert hmem, add_comm]

/-- At the final index `Fin.last m`, `finPrefixSum` equals the total sum over `Fin (m + 1)`. -/
@[simp, grind =]
public theorem finPrefixSum_last {m : ℕ} (s : Fin (m + 1) → M) :
    finPrefixSum s (Fin.last m) = ∑ i : Fin (m + 1), s i := by
  rw [finPrefixSum_def, Finset.filter_true_of_mem (fun i _ ↦ Fin.le_last i)]

private lemma sum_take_ofFn_eq_sum_lt {m : ℕ} (s : Fin m → M) :
    ∀ {k : ℕ}, k ≤ m →
      ((List.ofFn s).take k).sum =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), s i
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    have hlen : k < (List.ofFn s).length := by simpa using hk_lt
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.sum_append,
      List.sum_singleton, List.getElem_ofFn, sum_take_ofFn_eq_sum_lt s (Nat.le_of_lt hk_lt)]
    have hflt : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
        insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hmem : (⟨k, hk_lt⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k) := by
      simp
    rw [hflt, Finset.sum_insert hmem, add_comm]

/-- The sum of the first `(j : ℕ) + 1` elements of `List.ofFn s` equals `finPrefixSum s j`. -/
public theorem sum_take_ofFn_succ {m : ℕ} (s : Fin m → M) (j : Fin m) :
    ((List.ofFn s).take ((j : ℕ) + 1)).sum = finPrefixSum s j := by
  rw [sum_take_ofFn_eq_sum_lt s j.isLt, finPrefixSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

end PrefixSum

/-! ### Raney's Cycle Lemma -/

section Raney

private def finExclPrefixSum {m : ℕ} (s : Fin m → ℤ) (k : Fin m) : ℤ :=
  ∑ i : Fin m with i < k, s i

private lemma finExclPrefixSum_add_sum_ge {m : ℕ} (s : Fin m → ℤ) (k : Fin m) :
    finExclPrefixSum s k + ∑ i : Fin m with k ≤ i, s i = ∑ i : Fin m, s i := by
  simpa [finExclPrefixSum, not_lt] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (· < k) s

private lemma finPrefixSum_comp_finCycle_eq_sum_filter {m : ℕ} (s : Fin m → ℤ) (r j : Fin m) :
    finPrefixSum (s ∘ finCycle r) j = ∑ l : Fin m with (finCycle r).symm l ≤ j, s l := by
  rw [finPrefixSum_def, Finset.sum_filter, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp (finCycle r) fun l ↦ if (finCycle r).symm l ≤ j then s l else 0)
  rw [(finCycle r).symm_apply_apply]
  rfl

private lemma finPrefixSum_comp_finCycle_of_succ_eq {m : ℕ} (s : Fin m → ℤ) (r j : Fin m)
    (hj : (j : ℕ) + 1 = m) :
    finPrefixSum (s ∘ finCycle r) j = ∑ l : Fin m, s l := by
  rw [finPrefixSum_comp_finCycle_eq_sum_filter, Finset.filter_true_of_mem]
  intro l _
  rw [Fin.le_def]
  have hi := ((finCycle r).symm l).isLt
  omega

private lemma finPrefixSum_comp_finCycle_of_lt {m : ℕ} (s : Fin m → ℤ) (r j : Fin m)
    (h : (r : ℕ) + (j : ℕ) + 1 < m) :
    finPrefixSum (s ∘ finCycle r) j =
      finExclPrefixSum s ⟨(r : ℕ) + (j : ℕ) + 1, h⟩ - finExclPrefixSum s r := by
  let k : Fin m := ⟨(r : ℕ) + (j : ℕ) + 1, h⟩
  rw [finPrefixSum_comp_finCycle_eq_sum_filter]
  have hflt : Finset.univ.filter (fun l : Fin m ↦ (finCycle r).symm l ≤ j) =
      Finset.univ.filter (fun l : Fin m ↦ r ≤ l ∧ l < k) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hl : (l : ℕ) = (finCycle r ((finCycle r).symm l) : ℕ) :=
      congrArg Fin.val ((finCycle r).apply_symm_apply l).symm
    rw [val_finCycle_apply] at hl
    have hl_lt := l.isLt
    have hr_lt := r.isLt
    have hj_lt := j.isLt
    have hi_lt := ((finCycle r).symm l).isLt
    change ((finCycle r).symm l : ℕ) ≤ (j : ℕ) ↔
      (r : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) < (r : ℕ) + (j : ℕ) + 1
    split_ifs at hl <;> omega
  have hunion : Finset.univ.filter (fun l : Fin m ↦ l < k) =
      Finset.univ.filter (fun l : Fin m ↦ l < r) ∪
        Finset.univ.filter (fun l : Fin m ↦ r ≤ l ∧ l < k) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (l : ℕ) < (r : ℕ) + (j : ℕ) + 1 ↔
      (l : ℕ) < (r : ℕ) ∨ (r : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) < (r : ℕ) + (j : ℕ) + 1
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun l : Fin m ↦ l < r))
      (Finset.univ.filter (fun l : Fin m ↦ r ≤ l ∧ l < k)) := by
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
    exact not_le_of_gt hl₁ hl₂.1
  have hsum_k : finExclPrefixSum s k =
      finExclPrefixSum s r + ∑ l : Fin m with r ≤ l ∧ l < k, s l := by
    simp only [finExclPrefixSum, hunion]
    exact Finset.sum_union hdisj
  rw [hflt]
  exact eq_sub_of_add_eq' hsum_k.symm

private lemma finPrefixSum_comp_finCycle_of_le {m : ℕ} (s : Fin m → ℤ) (r j : Fin m)
    (hle : m ≤ (r : ℕ) + (j : ℕ) + 1) (hj : (j : ℕ) + 1 < m) :
    finPrefixSum (s ∘ finCycle r) j =
      (∑ l : Fin m, s l) - finExclPrefixSum s r +
        finExclPrefixSum s ⟨(r : ℕ) + (j : ℕ) + 1 - m, by omega⟩ := by
  let k : Fin m := ⟨(r : ℕ) + (j : ℕ) + 1 - m, by omega⟩
  rw [finPrefixSum_comp_finCycle_eq_sum_filter]
  have hflt : Finset.univ.filter (fun l : Fin m ↦ (finCycle r).symm l ≤ j) =
      Finset.univ.filter (fun l : Fin m ↦ r ≤ l) ∪
        Finset.univ.filter (fun l : Fin m ↦ l < k) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hl : (l : ℕ) = (finCycle r ((finCycle r).symm l) : ℕ) :=
      congrArg Fin.val ((finCycle r).apply_symm_apply l).symm
    rw [val_finCycle_apply] at hl
    have hl_lt := l.isLt
    have hr_lt := r.isLt
    have hj_lt := j.isLt
    have hi_lt := ((finCycle r).symm l).isLt
    change ((finCycle r).symm l : ℕ) ≤ (j : ℕ) ↔
      (r : ℕ) ≤ (l : ℕ) ∨ (l : ℕ) < (r : ℕ) + (j : ℕ) + 1 - m
    split_ifs at hl <;> omega
  have hdisj : Disjoint (Finset.univ.filter (fun l : Fin m ↦ r ≤ l))
      (Finset.univ.filter (fun l : Fin m ↦ l < k)) := by
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
    change (r : ℕ) ≤ (l : ℕ) at hl₁
    change (l : ℕ) < (r : ℕ) + (j : ℕ) + 1 - m at hl₂
    omega
  rw [hflt, Finset.sum_union hdisj, ← eq_sub_of_add_eq' (finExclPrefixSum_add_sum_ge s r)]
  rfl

private lemma forall_finPrefixSum_comp_finCycle_pos_iff {m : ℕ} {s : Fin m → ℤ}
    (hsum : ∑ i : Fin m, s i = 1) (r : Fin m) :
    (∀ j : Fin m, 0 < finPrefixSum (s ∘ finCycle r) j) ↔
      (∀ k : Fin m, finExclPrefixSum s r ≤ finExclPrefixSum s k) ∧
        (∀ k : Fin m, r < k → finExclPrefixSum s r < finExclPrefixSum s k) := by
  have hm : 0 < m := r.pos
  constructor
  · intro hpos
    have hlt_right : ∀ k : Fin m, r < k → finExclPrefixSum s r < finExclPrefixSum s k := by
      intro k hrk
      rw [Fin.lt_def] at hrk
      have hk_lt := k.isLt
      let j : Fin m := ⟨(k : ℕ) - (r : ℕ) - 1, by omega⟩
      have hj_lt : (r : ℕ) + (j : ℕ) + 1 < m := by
        change (r : ℕ) + ((k : ℕ) - (r : ℕ) - 1) + 1 < m
        omega
      have hk_eq : (⟨(r : ℕ) + (j : ℕ) + 1, hj_lt⟩ : Fin m) = k := by
        ext
        change (r : ℕ) + ((k : ℕ) - (r : ℕ) - 1) + 1 = (k : ℕ)
        omega
      have hj_pos := hpos j
      rw [finPrefixSum_comp_finCycle_of_lt s r j hj_lt, hk_eq] at hj_pos
      omega
    refine ⟨fun k ↦ ?_, hlt_right⟩
    rcases lt_trichotomy r k with hrk | rfl | hkr
    · exact le_of_lt (hlt_right k hrk)
    · exact le_rfl
    · rw [Fin.lt_def] at hkr
      have hr_lt := r.isLt
      let j : Fin m := ⟨m + (k : ℕ) - 1 - (r : ℕ), by omega⟩
      have hle : m ≤ (r : ℕ) + (j : ℕ) + 1 := by
        change m ≤ (r : ℕ) + (m + (k : ℕ) - 1 - (r : ℕ)) + 1
        omega
      have hj_lt : (j : ℕ) + 1 < m := by
        change (m + (k : ℕ) - 1 - (r : ℕ)) + 1 < m
        omega
      have hk_eq : (⟨(r : ℕ) + (j : ℕ) + 1 - m, by omega⟩ : Fin m) = k := by
        ext
        change (r : ℕ) + (m + (k : ℕ) - 1 - (r : ℕ)) + 1 - m = (k : ℕ)
        omega
      have hj_pos := hpos j
      rw [finPrefixSum_comp_finCycle_of_le s r j hle hj_lt, hk_eq, hsum] at hj_pos
      omega
  · rintro ⟨hmin, hstrict⟩ j
    have hj_bound := j.isLt
    by_cases hj_last : (j : ℕ) + 1 = m
    · rw [finPrefixSum_comp_finCycle_of_succ_eq s r j hj_last, hsum]
      exact zero_lt_one
    · have hj_lt : (j : ℕ) + 1 < m := by omega
      by_cases h_wrap : (r : ℕ) + (j : ℕ) + 1 < m
      · rw [finPrefixSum_comp_finCycle_of_lt s r j h_wrap]
        have hrk : r < ⟨(r : ℕ) + (j : ℕ) + 1, h_wrap⟩ := by
          change (r : ℕ) < (r : ℕ) + (j : ℕ) + 1
          omega
        have hlt := hstrict ⟨(r : ℕ) + (j : ℕ) + 1, h_wrap⟩ hrk
        omega
      · rw [finPrefixSum_comp_finCycle_of_le s r j (not_lt.mp h_wrap) hj_lt, hsum]
        have hle := hmin ⟨(r : ℕ) + (j : ℕ) + 1 - m, by omega⟩
        omega

/-- For an integer tuple `s : Fin m → ℤ` of total sum `1`, `raneyShift s hsum` is the unique
cyclic shift `r : Fin m` for which every inclusive prefix sum of `s ∘ finCycle r` is strictly
positive, computed as the largest index minimizing the exclusive prefix sum of `s`. -/
@[expose]
public def raneyShift {m : ℕ} (s : Fin m → ℤ) (hsum : ∑ i : Fin m, s i = 1) : Fin m :=
  let Q (k : Fin m) : ℤ := ∑ i : Fin m with i < k, s i
  let M := Finset.univ.filter fun r : Fin m ↦ ∀ k : Fin m, Q r ≤ Q k
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hsum)
  have hM : M.Nonempty := by
    let S : Finset ℤ := Finset.univ.image Q
    have hS : S.Nonempty := ⟨Q ⟨0, hm⟩, Finset.mem_image_of_mem Q (Finset.mem_univ _)⟩
    obtain ⟨r, -, hr_eq⟩ := Finset.mem_image.mp (S.min'_mem hS)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun k ↦
      hr_eq ▸ S.min'_le (Q k) (Finset.mem_image_of_mem Q (Finset.mem_univ k))⟩⟩
  M.max' hM

/-- Every inclusive prefix sum of `s ∘ finCycle (raneyShift s hsum)` is strictly positive. -/
public theorem raneyShift_spec {m : ℕ} {s : Fin m → ℤ} (hsum : ∑ i : Fin m, s i = 1) (j : Fin m) :
    0 < finPrefixSum (s ∘ finCycle (raneyShift s hsum)) j := by
  let Q (k : Fin m) : ℤ := ∑ i : Fin m with i < k, s i
  let M := Finset.univ.filter fun r : Fin m ↦ ∀ k : Fin m, Q r ≤ Q k
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hsum)
  have hM : M.Nonempty := by
    let S : Finset ℤ := Finset.univ.image Q
    have hS : S.Nonempty := ⟨Q ⟨0, hm⟩, Finset.mem_image_of_mem Q (Finset.mem_univ _)⟩
    obtain ⟨r, -, hr_eq⟩ := Finset.mem_image.mp (S.min'_mem hS)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun k ↦
      hr_eq ▸ S.min'_le (Q k) (Finset.mem_image_of_mem Q (Finset.mem_univ k))⟩⟩
  have hr₀_mem : raneyShift s hsum ∈ M := Finset.max'_mem M hM
  have hr₀_min : ∀ k : Fin m, finExclPrefixSum s (raneyShift s hsum) ≤ finExclPrefixSum s k :=
    (Finset.mem_filter.mp hr₀_mem).2
  refine (forall_finPrefixSum_comp_finCycle_pos_iff hsum (raneyShift s hsum)).mpr ⟨hr₀_min, ?_⟩ j
  intro k hrk
  by_contra hnot
  push Not at hnot
  have hk_mem : k ∈ M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun i ↦ hnot.trans (hr₀_min i)⟩
  exact not_le_of_gt hrk (Finset.le_max' M k hk_mem)

/-- Characterization of `raneyShift s hsum` as the unique cyclic shift whose inclusive prefix
sums are all strictly positive. -/
public theorem eq_raneyShift_iff {m : ℕ} {s : Fin m → ℤ} (hsum : ∑ i : Fin m, s i = 1)
    {r : Fin m} :
    r = raneyShift s hsum ↔ ∀ j : Fin m, 0 < finPrefixSum (s ∘ finCycle r) j := by
  refine ⟨fun h ↦ h ▸ raneyShift_spec hsum, fun hr ↦ ?_⟩
  obtain ⟨hr_min, hr_strict⟩ := (forall_finPrefixSum_comp_finCycle_pos_iff hsum r).mp hr
  obtain ⟨hr₀_min, hr₀_strict⟩ :=
    (forall_finPrefixSum_comp_finCycle_pos_iff hsum (raneyShift s hsum)).mp (raneyShift_spec hsum)
  rcases lt_trichotomy r (raneyShift s hsum) with hlt | heq | hgt
  · exact absurd (hr_strict (raneyShift s hsum) hlt) (not_lt_of_ge (hr₀_min r))
  · exact heq
  · exact absurd (hr₀_strict r hgt) (not_lt_of_ge (hr_min (raneyShift s hsum)))

/-- **Raney's Cycle Lemma** on `Fin m → ℤ`: for any integer tuple `s : Fin m → ℤ` with
`∑ i, s i = 1`, there exists a unique cyclic shift `r : Fin m` such that all inclusive prefix
sums of `s ∘ finCycle r` are strictly positive. -/
public theorem existsUnique_finCycle_finPrefixSum_pos {m : ℕ} {s : Fin m → ℤ}
    (hsum : ∑ i : Fin m, s i = 1) :
    ∃! r : Fin m, ∀ j : Fin m, 0 < finPrefixSum (s ∘ finCycle r) j :=
  ⟨raneyShift s hsum, raneyShift_spec hsum, fun _ hr ↦ (eq_raneyShift_iff hsum).mpr hr⟩

/-- Shift-equivariance of `raneyShift`: precomposing `s` with `finCycle r` translates
`raneyShift` by `-r`. -/
public theorem raneyShift_comp_finCycle {m : ℕ} {s : Fin m → ℤ} (hsum : ∑ i : Fin m, s i = 1)
    (r : Fin m) :
    raneyShift (s ∘ finCycle r) (by simpa using (Equiv.sum_comp (finCycle r) s).trans hsum) =
      raneyShift s hsum - r := by
  have : NeZero m := ⟨Nat.ne_of_gt r.pos⟩
  symm
  rw [eq_raneyShift_iff]
  intro j
  rw [comp_finCycle_comp_finCycle, sub_add_cancel]
  exact raneyShift_spec hsum j

/-- **Raney's Cycle Lemma** on `List ℤ`: for any list of integers `l : List ℤ` with `l.sum = 1`,
there exists a unique cyclic rotation index `r : Fin l.length` such that every nonempty prefix of
`l.rotate r.1` has strictly positive sum. -/
public theorem existsUnique_rotate_sum_take_pos {l : List ℤ} (hsum : l.sum = 1) :
    ∃! r : Fin l.length, ∀ j : ℕ, 1 ≤ j → j ≤ l.length → 0 < ((l.rotate r.val).take j).sum := by
  let s : Fin l.length → ℤ := fun i ↦ l[i.val]
  have hofFn : List.ofFn s = l := List.ofFn_getElem
  have hsum_s : ∑ i : Fin l.length, s i = 1 := by
    have htake := sum_take_ofFn_eq_sum_lt s (le_refl l.length)
    rw [Finset.filter_true_of_mem (fun i _ ↦ i.isLt)] at htake
    rw [← htake, hofFn, List.take_length, hsum]
  have hiff : ∀ r : Fin l.length,
      (∀ j : ℕ, 1 ≤ j → j ≤ l.length → 0 < ((l.rotate r.val).take j).sum) ↔
        ∀ j' : Fin l.length, 0 < finPrefixSum (s ∘ finCycle r) j' := by
    intro r
    have hrot : ∀ j' : Fin l.length,
        ((l.rotate r.val).take ((j' : ℕ) + 1)).sum = finPrefixSum (s ∘ finCycle r) j' := by
      intro j'
      calc
        ((l.rotate r.val).take ((j' : ℕ) + 1)).sum
            = (((List.ofFn s).rotate r.val).take ((j' : ℕ) + 1)).sum :=
              congrArg (fun xs : List ℤ ↦ ((xs.rotate r.val).take ((j' : ℕ) + 1)).sum) hofFn.symm
        _ = ((List.ofFn (s ∘ finCycle r)).take ((j' : ℕ) + 1)).sum := by
              rw [← ofFn_comp_finCycle s r]
              rfl
        _ = finPrefixSum (s ∘ finCycle r) j' := sum_take_ofFn_succ (s ∘ finCycle r) j'
    constructor
    · intro hr j'
      rw [← hrot j']
      exact hr ((j' : ℕ) + 1) (Nat.le_add_left 1 _) j'.isLt
    · intro hr j hj₁ hj₂
      let j' : Fin l.length := ⟨j - 1, by omega⟩
      have hj_eq : (j' : ℕ) + 1 = j := by
        change (j - 1) + 1 = j
        omega
      rw [← hj_eq, hrot j']
      exact hr j'
  simpa only [hiff] using existsUnique_finCycle_finPrefixSum_pos hsum_s

end Raney

/-! ### Raney Orbit Decomposition and Quotient Enumeration -/

section OrbitEnumeration

/-- Explicit Raney orbit-decomposition bijection: for any weight `w : α → ℤ` and cyclic-shift
invariant predicate `P : (Fin m → α) → Prop` whose elements have total `w`-weight `1`, pairing a
canonical representative with strictly positive prefix sums and a shift `r : Fin m` via
`(x, r) ↦ x ∘ finCycle (-r)` is a bijection onto `{x : Fin m → α // P x}`. -/
@[expose]
public def raneyActionEquiv {α : Type*} {m : ℕ} (w : α → ℤ) (P : (Fin m → α) → Prop)
    (hrot : ∀ x, P x → ∀ r : Fin m, P (x ∘ finCycle r))
    (hsum : ∀ x, P x → ∑ i : Fin m, w (x i) = 1) :
    ({x : Fin m → α // P x ∧ ∀ j : Fin m, 0 < finPrefixSum (w ∘ x) j} × Fin m) ≃
      {x : Fin m → α // P x} where
  toFun p := ⟨p.1.val ∘ finCycle (-p.2), hrot p.1.val p.1.property.1 (-p.2)⟩
  invFun y :=
    let r₀ := raneyShift (w ∘ y.val) (hsum y.val y.property)
    ⟨⟨y.val ∘ finCycle r₀, hrot y.val y.property r₀,
      fun j ↦ raneyShift_spec (hsum y.val y.property) j⟩, r₀⟩
  left_inv := by
    rintro ⟨⟨x, hxP, hxpos⟩, r⟩
    have : NeZero m := ⟨Nat.ne_of_gt r.pos⟩
    have hback : (x ∘ finCycle (-r)) ∘ finCycle r = x := by
      rw [comp_finCycle_comp_finCycle, add_neg_cancel, finCycle_zero]
      rfl
    have hr₀ : raneyShift (w ∘ (x ∘ finCycle (-r))) (hsum _ (hrot x hxP (-r))) = r := by
      symm
      rw [eq_raneyShift_iff]
      intro j
      change 0 < finPrefixSum (w ∘ ((x ∘ finCycle (-r)) ∘ finCycle r)) j
      rw [hback]
      exact hxpos j
    ext : 1
    · apply Subtype.ext
      dsimp
      rw [hr₀, hback]
    · exact hr₀
  right_inv := by
    rintro ⟨y, hyP⟩
    let r₀ := raneyShift (w ∘ y) (hsum y hyP)
    have : NeZero m := ⟨Nat.ne_of_gt r₀.pos⟩
    apply Subtype.ext
    dsimp
    change (y ∘ finCycle r₀) ∘ finCycle (-r₀) = y
    rw [comp_finCycle_comp_finCycle, neg_add_cancel, finCycle_zero]
    rfl

/-- Forward evaluation of `raneyActionEquiv` at `(x, r)` precomposes `x` with `finCycle (-r)`. -/
@[simp, grind =]
public theorem raneyActionEquiv_apply {α : Type*} {m : ℕ} (w : α → ℤ) (P : (Fin m → α) → Prop)
    (hrot : ∀ x, P x → ∀ r : Fin m, P (x ∘ finCycle r))
    (hsum : ∀ x, P x → ∑ i : Fin m, w (x i) = 1)
    (p : {x : Fin m → α // P x ∧ ∀ j : Fin m, 0 < finPrefixSum (w ∘ x) j} × Fin m) :
    (raneyActionEquiv w P hrot hsum p : Fin m → α) = p.1.val ∘ finCycle (-p.2) :=
  rfl

/-- First component of `(raneyActionEquiv w P hrot hsum).symm y`: shifts `y` by its canonical
`raneyShift`. -/
@[simp, grind =]
public theorem raneyActionEquiv_symm_apply_fst_val {α : Type*} {m : ℕ} (w : α → ℤ)
    (P : (Fin m → α) → Prop) (hrot : ∀ x, P x → ∀ r : Fin m, P (x ∘ finCycle r))
    (hsum : ∀ x, P x → ∑ i : Fin m, w (x i) = 1) (y : {x : Fin m → α // P x}) :
    (((raneyActionEquiv w P hrot hsum).symm y).1 : Fin m → α) =
      y.val ∘ finCycle (raneyShift (w ∘ y.val) (hsum y.val y.property)) :=
  rfl

/-- Second component of `(raneyActionEquiv w P hrot hsum).symm y`: records the canonical shift
`raneyShift (w ∘ y.1) (hsum y.1 y.2)`. -/
@[simp, grind =]
public theorem raneyActionEquiv_symm_apply_snd {α : Type*} {m : ℕ} (w : α → ℤ)
    (P : (Fin m → α) → Prop) (hrot : ∀ x, P x → ∀ r : Fin m, P (x ∘ finCycle r))
    (hsum : ∀ x, P x → ∑ i : Fin m, w (x i) = 1) (y : {x : Fin m → α // P x}) :
    ((raneyActionEquiv w P hrot hsum).symm y).2 = raneyShift (w ∘ y.val) (hsum y.val y.property) :=
  rfl

/-- **Raney Orbit Enumeration**: if `S : Finset (Fin m → α)` is invariant under `finCycle` and
every tuple in `S` has total `w`-weight `1`, then `S` partitions into `S.card / m` cyclic orbits
each containing a unique element with strictly positive inclusive prefix sums, so
`m * #{x ∈ S | ∀ j : Fin m, 0 < finPrefixSum (w ∘ x) j} = S.card`. -/
public theorem mul_card_filter_finPrefixSum_pos {α : Type*} {m : ℕ} (S : Finset (Fin m → α))
    (w : α → ℤ) (hrot : ∀ x ∈ S, ∀ r : Fin m, (x ∘ finCycle r) ∈ S)
    (hsum : ∀ x ∈ S, ∑ i : Fin m, w (x i) = 1) :
    m * #{x ∈ S | ∀ j : Fin m, 0 < finPrefixSum (w ∘ x) j} = S.card := by
  let eFilter : ↥{x ∈ S | ∀ j : Fin m, 0 < finPrefixSum (w ∘ x) j} ≃
      {x : Fin m → α // x ∈ S ∧ ∀ j : Fin m, 0 < finPrefixSum (w ∘ x) j} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter
  let eTotal : (↥{x ∈ S | ∀ j : Fin m, 0 < finPrefixSum (w ∘ x) j} × Fin m) ≃ ↥S :=
    (Equiv.prodCongrLeft fun _ ↦ eFilter).trans (raneyActionEquiv w (· ∈ S) hrot hsum)
  have hcard := Fintype.card_congr eTotal
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  rw [Nat.mul_comm, hcard]

end OrbitEnumeration

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `m = 4` witness: for `s = ![-1, 2, -1, 1]`, the total sum is `1` and the unique
Raney shift is `raneyShift s _ = 1`. -/
public theorem raneyShift_vec_four :
    raneyShift ![(-1 : ℤ), 2, -1, 1] (by decide) = 1 := by
  symm
  rw [eq_raneyShift_iff]
  decide

/-- For `s = ![-1, 2, -1, 1]` shifted by `finCycle 1` (`![2, -1, 1, -1]`), the inclusive prefix
sums are `(2, 1, 2, 1)`, all strictly positive. -/
public theorem finPrefixSum_vec_four_comp_finCycle :
    (fun j : Fin 4 ↦ finPrefixSum ((![(-1 : ℤ), 2, -1, 1] : Fin 4 → ℤ) ∘ finCycle 1) j) =
      ![2, 1, 2, 1] := by
  funext j
  revert j
  decide

/-- Sharpness of `∑ i, s i = 1`: for `s = ![(1 : ℤ), 1]` of total sum `2`, both distinct cyclic
shifts `0 ≠ 1` have strictly positive inclusive prefix sums. -/
theorem exists_ne_finCycle_finPrefixSum_pos_of_sum_eq_two :
    (∑ i : Fin 2, (![(1 : ℤ), 1] : Fin 2 → ℤ) i = 2) ∧
      (0 : Fin 2) ≠ 1 ∧
      (∀ j : Fin 2, 0 < finPrefixSum ((![(1 : ℤ), 1] : Fin 2 → ℤ) ∘ finCycle 0) j) ∧
      (∀ j : Fin 2, 0 < finPrefixSum ((![(1 : ℤ), 1] : Fin 2 → ℤ) ∘ finCycle 1) j) := by
  decide

/-- Sharpness of integer weights: over `ℚ`, `s = ![3 / 5, 2 / 5]` has total sum `1` yet both
distinct cyclic shifts `0 ≠ 1` have strictly positive inclusive prefix sums. -/
theorem exists_ne_finCycle_finPrefixSum_pos_rat :
    (∑ i : Fin 2, (![(3 / 5 : ℚ), 2 / 5] : Fin 2 → ℚ) i = 1) ∧
      (0 : Fin 2) ≠ 1 ∧
      (∀ j : Fin 2, 0 < finPrefixSum ((![(3 / 5 : ℚ), 2 / 5] : Fin 2 → ℚ) ∘ finCycle 0) j) ∧
      (∀ j : Fin 2, 0 < finPrefixSum ((![(3 / 5 : ℚ), 2 / 5] : Fin 2 → ℚ) ∘ finCycle 1) j) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · rw [← finPrefixSum_last]
    have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [hlast, finPrefixSum_castSucc_succ, Fin.castSucc_zero, finPrefixSum_zero]
    norm_num
  · rw [Fin.forall_fin_two]
    simp only [finPrefixSum_zero, ← Fin.succ_zero_eq_one, finPrefixSum_castSucc_succ,
      Fin.castSucc_zero, Function.comp_apply, finCycle_zero, Equiv.refl_apply]
    norm_num
  · rw [Fin.forall_fin_two]
    simp only [finPrefixSum_zero, ← Fin.succ_zero_eq_one, finPrefixSum_castSucc_succ,
      Fin.castSucc_zero, Function.comp_apply, finCycle_apply]
    norm_num

end Witnesses

end Combinatorics
