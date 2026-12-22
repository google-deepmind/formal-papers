module

public import PaperLib.NumberTheory.QSeries.RogersRamanujan
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# Gap-Two Partitions and MacMahon's Combinatorial Rogers--Ramanujan Theorem

This module proves the combinatorial Rogers--Ramanujan partition theorems via gap-two partitions,
the staircase bijection, and the formal $q$-series identities from
`PaperLib.NumberTheory.QSeries.RogersRamanujan`:

1. **Gap-two partitions** (`Nat.Partition.IsGapTwo`): definition, equivalence with sorted-part
   differences $\lambda_{j + 1} + 2 \le \lambda_j$, decidability, and the quadratic lower bound
   $k^2 \le n$ on the number of parts.
2. **Staircase, conjugation, and shift bijections**: `Nat.Partition.staircaseEquiv`,
   `Nat.Partition.conjugatePartsLeEquiv`, `Nat.Partition.shiftGapTwoEquiv`, and generating-series
   evaluations in `R⟦X⟧`.
3. **MacMahon's combinatorial Rogers--Ramanujan theorem** and concrete evaluations at
   `n = 8` and `n = 9`.

## Main declarations

* `Nat.Partition.IsGapTwo`, `Nat.Partition.isGapTwo_def`, `Nat.Partition.isGapTwo_iff`,
  `Nat.Partition.instDecidableIsGapTwo`, `Nat.Partition.isGapTwo_iff_nodup`,
  `Nat.Partition.isGapTwo_iff_sort_getElem`, `Nat.Partition.IsGapTwo.sq_card_parts_le`.
* `Nat.Partition.staircaseEquiv`, `Nat.Partition.conjugatePartsLeEquiv`,
  `Nat.Partition.conjugatePartsLeEquiv_apply`, `Nat.Partition.conjugatePartsLeEquiv_symm_apply`,
  `Nat.Partition.shiftGapTwoEquiv`, `Nat.Partition.shiftGapTwoEquiv_apply_parts`,
  `Nat.Partition.shiftGapTwoEquiv_symm_apply_parts`.
* `Nat.Partition.hasSum_rogersRamanujan_first`,
  `Nat.Partition.tsum_rogersRamanujan_first_eq_mk_card`,
  `Nat.Partition.hasSum_rogersRamanujan_second`,
  `Nat.Partition.tsum_rogersRamanujan_second_eq_mk_card`.
* `Nat.Partition.card_rogersRamanujan_first`, `Nat.Partition.card_rogersRamanujan_second`.
* `Nat.Partition.isGapTwo_five_three_one`, `Nat.Partition.not_isGapTwo_four_four`,
  `Nat.Partition.not_isGapTwo_five_four`, `Nat.Partition.card_rogersRamanujan_eight`,
  `Nat.Partition.card_rogersRamanujan_nine`.

## References

* Zahraa Mohsen, Hussein Mourtada, *Neighborly partitions and the numerators of Rogers-Ramanujan
  identities*, arXiv:2201.02481 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Nat.Partition

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

section IsGapTwoAPI

/-- A partition `p : n.Partition` is a *gap-two* (or *2-distant*) partition if it contains neither
repeated parts nor consecutive parts: every part has multiplicity at most `1` and for every
`a ∈ p.parts`, `a + 1 ∉ p.parts`. -/
def IsGapTwo {n : ℕ} (p : n.Partition) : Prop :=
  (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts)

/-- Defining formula for `Nat.Partition.IsGapTwo`. -/
lemma isGapTwo_def {n : ℕ} (p : n.Partition) :
    p.IsGapTwo ↔ (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) := Iff.rfl

/-- Unfolding characterization of `Nat.Partition.IsGapTwo`. -/
lemma isGapTwo_iff {n : ℕ} (p : n.Partition) :
    p.IsGapTwo ↔ (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) := Iff.rfl

/-- Characterization of `Nat.Partition.IsGapTwo` via `Multiset.Nodup`. -/
theorem isGapTwo_iff_nodup {n : ℕ} (p : n.Partition) :
    p.IsGapTwo ↔ p.parts.Nodup ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) := by
  rw [isGapTwo_iff, Multiset.nodup_iff_count_le_one]

/-- Constructive decidability instance for `Nat.Partition.IsGapTwo`. -/
instance instDecidableIsGapTwo {n : ℕ} (p : n.Partition) : Decidable p.IsGapTwo :=
  decidable_of_iff (p.parts.Nodup ∧ ∀ a ∈ p.parts, a + 1 ∉ p.parts)
    (isGapTwo_iff_nodup p).symm

private lemma getElem_step_two_le {l : List ℕ}
    (hl : ∀ (j : ℕ) (hj : j + 1 < l.length), l[j + 1] + 2 ≤ l[j])
    {i r : ℕ} (hir : i ≤ r) (hr : r < l.length) :
    l[r] + 2 * (r - i) ≤ l[i] := by
  induction r with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hir; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hir with rfl | hlt
    · simp
    · have := ih (Nat.le_of_lt_succ hlt) (Nat.lt_of_succ_lt hr)
      have := hl m hr
      omega

/-- A partition `p : n.Partition` is gap-two if and only if its nonincreasingly sorted parts
`l := p.parts.sort (· ≥ ·)` satisfy `l[j + 1] + 2 ≤ l[j]` for every `j + 1 < l.length`. -/
theorem isGapTwo_iff_sort_getElem {n : ℕ} (p : n.Partition) :
    p.IsGapTwo ↔
      let l := p.parts.sort (· ≥ ·)
      ∀ (j : ℕ) (hj : j + 1 < l.length), l[j + 1] + 2 ≤ l[j] := by
  dsimp only
  constructor
  · intro hp j hj
    rw [isGapTwo_iff_nodup] at hp
    have hsort_ge := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hnodup : (p.parts.sort (· ≥ ·)).Nodup := by
      rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hp.1
    have hj0 : j < (p.parts.sort (· ≥ ·)).length := Nat.lt_of_succ_lt hj
    have hge := List.pairwise_iff_getElem.mp hsort_ge j (j + 1) hj0 hj (Nat.lt_succ_self j)
    have hne := List.pairwise_iff_getElem.mp hnodup j (j + 1) hj0 hj (Nat.lt_succ_self j)
    have hmem_j : (p.parts.sort (· ≥ ·))[j] ∈ p.parts :=
      (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj0)
    have hmem_j1 : (p.parts.sort (· ≥ ·))[j + 1] ∈ p.parts :=
      (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj)
    have hnot1 : (p.parts.sort (· ≥ ·))[j] ≠ (p.parts.sort (· ≥ ·))[j + 1] + 1 :=
      fun heq ↦ hp.2 _ hmem_j1 (heq ▸ hmem_j)
    omega
  · intro hl
    rw [isGapTwo_iff_nodup]
    have hnodup : (p.parts.sort (· ≥ ·)).Nodup :=
      List.pairwise_iff_getElem.mpr fun i r hi hr hir ↦ by
        have := getElem_step_two_le hl (Nat.le_of_lt hir) hr; omega
    refine ⟨by rwa [← Multiset.sort_eq p.parts (· ≥ ·), Multiset.coe_nodup], fun a ha ha1 ↦ ?_⟩
    rw [← Multiset.mem_sort (· ≥ ·)] at ha ha1
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨v, hv, hv_eq⟩ := List.getElem_of_mem ha1
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have := getElem_step_two_le hl (Nat.le_of_lt huv) hv; omega
    · omega
    · have := getElem_step_two_le hl (Nat.le_of_lt hvu) hu; omega

private lemma sum_odd_staircase (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 * (k - 1 - i) + 1)) = k ^ 2 := by
  trans ∑ j ∈ Finset.range k, (2 * j + 1)
  · exact Finset.sum_nbij' (fun i ↦ k - 1 - i) (fun j ↦ k - 1 - j)
      (fun i hi ↦ by rw [Finset.mem_range] at hi ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
      (fun _ _ ↦ rfl)
  · induction k with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma list_sum_eq_sum_range_getD (l : List ℕ) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, add_comm]; simp

private lemma sort_parts_staircase_le {n : ℕ} {p : n.Partition} (hp : p.IsGapTwo)
    {i : ℕ} (hi : i < (p.parts.sort (· ≥ ·)).length) :
    2 * ((p.parts.sort (· ≥ ·)).length - 1 - i) + 1 ≤ (p.parts.sort (· ≥ ·))[i] := by
  have hl := (isGapTwo_iff_sort_getElem p).mp hp
  dsimp only at hl
  have hlast_lt : (p.parts.sort (· ≥ ·)).length - 1 < (p.parts.sort (· ≥ ·)).length := by omega
  have hstep := getElem_step_two_le hl (by omega : i ≤ (p.parts.sort (· ≥ ·)).length - 1) hlast_lt
  have hpos : 1 ≤ (p.parts.sort (· ≥ ·))[(p.parts.sort (· ≥ ·)).length - 1] :=
    p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlast_lt))
  omega

/-- Every gap-two partition of `n` with `k` parts satisfies `k ^ 2 ≤ n`. -/
theorem IsGapTwo.sq_card_parts_le {n : ℕ} {p : n.Partition} (hp : p.IsGapTwo) :
    p.parts.card ^ 2 ≤ n := by
  have hlen : (p.parts.sort (· ≥ ·)).length = p.parts.card := Multiset.length_sort _
  calc p.parts.card ^ 2
      = ∑ i ∈ Finset.range (p.parts.sort (· ≥ ·)).length,
          (2 * ((p.parts.sort (· ≥ ·)).length - 1 - i) + 1) := by
        rw [hlen, sum_odd_staircase]
    _ ≤ ∑ i ∈ Finset.range (p.parts.sort (· ≥ ·)).length, (p.parts.sort (· ≥ ·)).getD i 0 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hil := Finset.mem_range.mp hi
        rw [List.getD_eq_getElem _ 0 hil]
        exact sort_parts_staircase_le hp hil
    _ = n := by rw [← list_sum_eq_sum_range_getD, sum_sort_parts]

end IsGapTwoAPI

section StaircaseAndGenFun

private lemma sort_coe_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) hl

private lemma getD_filter_ne_zero_of_pairwise_ge {μ : List ℕ} (hμ : μ.Pairwise (· ≥ ·))
    {i : ℕ} (hi : i < μ.length) :
    (μ.filter (· ≠ 0)).getD i 0 = μ[i] := by
  induction μ generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.pairwise_cons] at hμ
    by_cases ha : a = 0
    · subst ha
      have ht0 : ∀ x ∈ t, x = 0 := fun x hx ↦ Nat.eq_zero_of_le_zero (hμ.1 x hx)
      have hfilt : (0 :: t).filter (· ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · simp
        · simp [ht0 x hxt]
      rw [hfilt, List.getD_nil]
      cases i with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons] at hi
        exact (ht0 t[j] (List.getElem_mem (by omega))).symm
    · have hfilt : (a :: t).filter (· ≠ 0) = a :: t.filter (· ≠ 0) :=
        List.filter_cons_of_pos (p := fun x : ℕ ↦ decide (x ≠ 0)) (by simpa using ha)
      rw [hfilt]
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.length_cons] at hi
        simpa using ih hμ.2 (by omega)

private lemma filter_ne_zero_ofFn_getD {r : List ℕ} {k : ℕ} (hrk : r.length ≤ k)
    (hpos : ∀ x ∈ r, 0 < x) :
    (List.ofFn (fun i : Fin k ↦ r.getD i.val 0)).filter (· ≠ 0) = r := by
  induction k generalizing r with
  | zero =>
    obtain ⟨⟩ : r = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hrk)
    simp
  | succ m ih =>
    cases r with
    | nil =>
      rw [List.filter_eq_nil_iff]
      intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨_, rfl⟩ := hx; simp
    | cons a t =>
      simp only [List.length_cons] at hrk
      have ha0 : a ≠ 0 := (hpos a List.mem_cons_self).ne'
      rw [List.ofFn_succ, show (a :: t).getD (0 : Fin (m + 1)).val 0 = a from rfl,
        List.filter_cons_of_pos (p := fun x : ℕ ↦ decide (x ≠ 0)) (by simpa using ha0)]
      congr 1
      exact ih (by omega : t.length ≤ m) (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))

private lemma sum_ofFn_eq_sum_range {k : ℕ} (f : ℕ → ℕ) :
    (List.ofFn (fun i : Fin k ↦ f i.val)).sum = ∑ i ∈ Finset.range k, f i := by
  rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range]

private lemma sum_range_getD_zero {r : List ℕ} {k : ℕ} (hrk : r.length ≤ k) :
    (∑ i ∈ Finset.range k, r.getD i 0) = r.sum := by
  rw [← Finset.sum_subset (Finset.range_mono hrk) fun i _ hi ↦ by
    rw [Finset.mem_range, not_lt] at hi; exact List.getD_eq_default r 0 hi,
    list_sum_eq_sum_range_getD]

private lemma pairwise_ge_staircaseSubList {n k : ℕ} {p : n.Partition} (hp : p.IsGapTwo)
    (hcard : p.parts.card = k) :
    (List.ofFn fun i : Fin k ↦
      (p.parts.sort (· ≥ ·)).getD i.val 0 - (2 * (k - 1 - i.val) + 1)).Pairwise (· ≥ ·) := by
  have hlen : (p.parts.sort (· ≥ ·)).length = k := (Multiset.length_sort _).trans hcard
  have hl := (isGapTwo_iff_sort_getElem p).mp hp
  dsimp only at hl
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
  have hil : i < (p.parts.sort (· ≥ ·)).length := hlen ▸ hi
  have hjl : j < (p.parts.sort (· ≥ ·)).length := hlen ▸ hj
  rw [List.getD_eq_getElem _ 0 hil, List.getD_eq_getElem _ 0 hjl]
  have hstep := getElem_step_two_le hl (Nat.le_of_lt hij) hjl
  omega

private lemma sum_staircaseSubList {n k : ℕ} {p : n.Partition} (hp : p.IsGapTwo)
    (hcard : p.parts.card = k) :
    (List.ofFn fun i : Fin k ↦
      (p.parts.sort (· ≥ ·)).getD i.val 0 - (2 * (k - 1 - i.val) + 1)).sum = n - k ^ 2 := by
  have hlen : (p.parts.sort (· ≥ ·)).length = k := (Multiset.length_sort _).trans hcard
  rw [sum_ofFn_eq_sum_range (fun i ↦ (p.parts.sort (· ≥ ·)).getD i 0 - (2 * (k - 1 - i) + 1))]
  have hadd : (∑ i ∈ Finset.range k,
        ((p.parts.sort (· ≥ ·)).getD i 0 - (2 * (k - 1 - i) + 1))) +
      (∑ i ∈ Finset.range k, (2 * (k - 1 - i) + 1)) =
      ∑ i ∈ Finset.range k, (p.parts.sort (· ≥ ·)).getD i 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i < (p.parts.sort (· ≥ ·)).length := hlen ▸ Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ 0 hil]
    have hle := sort_parts_staircase_le hp hil
    rw [hlen] at hle; omega
  rw [sum_odd_staircase k, sum_range_getD_zero (le_of_eq hlen), sum_sort_parts p] at hadd
  omega

private lemma pairwise_step_two_staircaseAddList {m k : ℕ} (q : m.Partition) :
    let l' := List.ofFn fun i : Fin k ↦
      (q.parts.sort (· ≥ ·)).getD i.val 0 + (2 * (k - 1 - i.val) + 1)
    ∀ (j : ℕ) (hj : j + 1 < l'.length), l'[j + 1] + 2 ≤ l'[j] := by
  dsimp only
  have hr_ge := Multiset.pairwise_sort q.parts (· ≥ ·)
  intro j hj
  simp only [List.length_ofFn] at hj
  simp only [List.getElem_ofFn]
  have hr_step : (q.parts.sort (· ≥ ·)).getD (j + 1) 0 ≤ (q.parts.sort (· ≥ ·)).getD j 0 := by
    by_cases hj1 : j + 1 < (q.parts.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ 0 hj1, List.getD_eq_getElem _ 0 (by omega)]
      exact List.pairwise_iff_getElem.mp hr_ge j (j + 1) (by omega) hj1 (by omega)
    · rw [List.getD_eq_default _ 0 (Nat.le_of_not_lt hj1)]; exact Nat.zero_le _
  omega

private lemma pairwise_ge_staircaseAddList {m k : ℕ} (q : m.Partition) :
    (List.ofFn fun i : Fin k ↦
      (q.parts.sort (· ≥ ·)).getD i.val 0 + (2 * (k - 1 - i.val) + 1)).Pairwise (· ≥ ·) := by
  have hstep := pairwise_step_two_staircaseAddList (k := k) q
  rw [List.pairwise_iff_getElem]
  intro i j _ hj hij
  have := getElem_step_two_le hstep (Nat.le_of_lt hij) hj
  omega

private lemma step_two_congr {l₁ l₂ : List ℕ} (h : l₁ = l₂)
    (hl₂ : ∀ (j : ℕ) (hj : j + 1 < l₂.length), l₂[j + 1] + 2 ≤ l₂[j]) :
    ∀ (j : ℕ) (hj : j + 1 < l₁.length), l₁[j + 1] + 2 ≤ l₁[j] := by
  subst h; exact hl₂

/-- **Staircase bijection**: when `k ^ 2 ≤ n`, subtracting the odd staircase
`(2k - 1, 2k - 3, …, 3, 1)` from the sorted parts of a gap-two partition of `n` with `k` parts
defines a bijection onto partitions of `n - k ^ 2` with at most `k` parts. -/
def staircaseEquiv {n k : ℕ} (hkn : k ^ 2 ≤ n) :
    {p : n.Partition // p.IsGapTwo ∧ p.parts.card = k} ≃
      {q : (n - k ^ 2).Partition // q.parts.card ≤ k} where
  toFun := fun ⟨p, hp, hcard⟩ ↦
    ⟨ofSums (n - k ^ 2)
        ((List.ofFn fun i : Fin k ↦
          (p.parts.sort (· ≥ ·)).getD i.val 0 -
            (2 * (k - 1 - i.val) + 1) : List ℕ) : Multiset ℕ)
        (by rw [Multiset.sum_coe, sum_staircaseSubList hp hcard]),
      by
        rw [ofSums_parts, Multiset.filter_coe, Multiset.coe_card]
        exact (List.length_filter_le _ _).trans (by simp)⟩
  invFun := fun ⟨q, hq⟩ ↦
    ⟨⟨((List.ofFn fun i : Fin k ↦
          (q.parts.sort (· ≥ ·)).getD i.val 0 +
            (2 * (k - 1 - i.val) + 1) : List ℕ) : Multiset ℕ),
        fun {a} ha ↦ by
          rw [Multiset.mem_coe, List.mem_ofFn] at ha
          obtain ⟨i, rfl⟩ := ha; omega,
        by
          have hrk : (q.parts.sort (· ≥ ·)).length ≤ k := by rw [Multiset.length_sort]; exact hq
          rw [Multiset.sum_coe,
            sum_ofFn_eq_sum_range (fun i ↦ (q.parts.sort (· ≥ ·)).getD i 0 + (2 * (k - 1 - i) + 1)),
            Finset.sum_add_distrib, sum_range_getD_zero hrk, sum_sort_parts q,
            sum_odd_staircase k, Nat.sub_add_cancel hkn]⟩,
      by
        refine ⟨(isGapTwo_iff_sort_getElem _).mpr
          (step_two_congr (sort_coe_of_pairwise_ge (pairwise_ge_staircaseAddList (k := k) q))
            (pairwise_step_two_staircaseAddList q)), by simp⟩⟩
  left_inv := fun ⟨p, hp, hcard⟩ ↦ by
    apply Subtype.ext; apply Partition.ext; dsimp only
    have hlen : (p.parts.sort (· ≥ ·)).length = k := (Multiset.length_sort _).trans hcard
    set μ : List ℕ := List.ofFn fun i : Fin k ↦
      (p.parts.sort (· ≥ ·)).getD i.val 0 - (2 * (k - 1 - i.val) + 1)
    have hμ_ge : μ.Pairwise (· ≥ ·) := pairwise_ge_staircaseSubList hp hcard
    have hq_sort : ((ofSums (n - k ^ 2) (μ : Multiset ℕ)
        (by rw [Multiset.sum_coe, sum_staircaseSubList hp hcard])).parts.sort (· ≥ ·)) =
        μ.filter (· ≠ 0) := by
      rw [ofSums_parts, Multiset.filter_coe]; exact sort_coe_of_pairwise_ge (hμ_ge.filter _)
    rw [hq_sort]
    suffices hlist : (List.ofFn fun i : Fin k ↦
        (μ.filter (· ≠ 0)).getD i.val 0 + (2 * (k - 1 - i.val) + 1)) = p.parts.sort (· ≥ ·) by
      rw [hlist, Multiset.sort_eq]
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn]
    have hiμ : i < μ.length := by simp [μ, hlen.symm ▸ hi2]
    rw [getD_filter_ne_zero_of_pairwise_ge hμ_ge hiμ]
    simp only [μ, List.getElem_ofFn, List.getD_eq_getElem _ 0 hi2]
    have hle := sort_parts_staircase_le hp hi2
    rw [hlen] at hle; omega
  right_inv := fun ⟨q, hq⟩ ↦ by
    apply Subtype.ext; apply Partition.ext; dsimp only
    have hrk : (q.parts.sort (· ≥ ·)).length ≤ k := by rw [Multiset.length_sort]; exact hq
    set l' : List ℕ := List.ofFn fun i : Fin k ↦
      (q.parts.sort (· ≥ ·)).getD i.val 0 + (2 * (k - 1 - i.val) + 1)
    have hl'_sort : ((l' : Multiset ℕ).sort (· ≥ ·)) = l' :=
      sort_coe_of_pairwise_ge (pairwise_ge_staircaseAddList q)
    rw [ofSums_parts, Multiset.filter_coe]
    have hsub : (List.ofFn fun i : Fin k ↦
          ((l' : Multiset ℕ).sort (· ≥ ·)).getD i.val 0 - (2 * (k - 1 - i.val) + 1)) =
        List.ofFn (fun i : Fin k ↦ (q.parts.sort (· ≥ ·)).getD i.val 0) := by
      rw [hl'_sort]
      refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      simp only [List.length_ofFn] at hi1
      have hil' : i < l'.length := by simp [l', hi1]
      simp only [List.getElem_ofFn, List.getD_eq_getElem l' 0 hil', l']
      omega
    rw [hsub, filter_ne_zero_ofFn_getD hrk
      (fun x hx ↦ q.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)), Multiset.sort_eq]

private lemma card_conjugate_parts_le_iff {m k : ℕ} (q : m.Partition) :
    q.conjugate.parts.card ≤ k ↔ ∀ a ∈ q.parts, a ≤ k := by
  have hcard : q.conjugate.parts.card = (q.parts.sort (· ≥ ·)).getD 0 0 := by
    rw [← YoungDiagram.colLen_zero_ofPartition q.conjugate, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose, YoungDiagram.rowLen_ofPartition]
  rw [hcard]
  have hl_ge := Multiset.pairwise_sort q.parts (· ≥ ·)
  have hmem : ∀ a, a ∈ q.parts ↔ a ∈ q.parts.sort (· ≥ ·) :=
    fun a ↦ (Multiset.mem_sort (· ≥ ·)).symm
  simp_rw [hmem]
  generalize q.parts.sort (· ≥ ·) = l at hl_ge ⊢
  cases l with
  | nil => simp
  | cons b t =>
    simp only [List.getD_cons_zero, List.mem_cons]
    rw [List.pairwise_cons] at hl_ge
    exact ⟨fun h0 a ha ↦ ha.elim (fun h ↦ h ▸ h0) (fun hat ↦ (hl_ge.1 a hat).trans h0),
      fun hall ↦ hall b (Or.inl rfl)⟩

/-- **Young-diagram conjugation equivalence**: conjugating a partition of `m` exchanges having at
most `k` parts with having all parts at most `k`. -/
def conjugatePartsLeEquiv (m k : ℕ) :
    {q : m.Partition // q.parts.card ≤ k} ≃ {q : m.Partition // ∀ a ∈ q.parts, a ≤ k} where
  toFun := fun ⟨q, hq⟩ ↦
    ⟨q.conjugate, (card_conjugate_parts_le_iff q.conjugate).mp (by simpa using hq)⟩
  invFun := fun ⟨q, hq⟩ ↦
    ⟨q.conjugate, (card_conjugate_parts_le_iff q).mpr hq⟩
  left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (conjugate_conjugate q)
  right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (conjugate_conjugate q)

@[simp, grind =]
lemma conjugatePartsLeEquiv_apply (m k : ℕ) (q : {q : m.Partition // q.parts.card ≤ k}) :
    (conjugatePartsLeEquiv m k q).val = q.val.conjugate := by
  cases q; rfl

@[simp, grind =]
lemma conjugatePartsLeEquiv_symm_apply (m k : ℕ)
    (q : {q : m.Partition // ∀ a ∈ q.parts, a ≤ k}) :
    ((conjugatePartsLeEquiv m k).symm q).val = q.val.conjugate := by
  cases q; rfl

private lemma multiset_sum_map_sub_one {s : Multiset ℕ} (hs : ∀ a ∈ s, 1 ≤ a) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega

private lemma multiset_sum_map_add_one (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; omega

private lemma multiset_map_congr_id {s : Multiset ℕ} {f : ℕ → ℕ} (hf : ∀ a ∈ s, f a = a) :
    s.map f = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons, hf a (Multiset.mem_cons_self a t),
      ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)]

/-- **Part-shift bijection**: when `k ≤ n`, subtracting `1` from each part defines a bijection
between gap-two partitions of `n` into `k` parts all `≥ 2` and gap-two partitions of `n - k` into
`k` parts. -/
def shiftGapTwoEquiv {n k : ℕ} (hkn : k ≤ n) :
    {p : n.Partition // p.IsGapTwo ∧ (∀ a ∈ p.parts, 2 ≤ a) ∧ p.parts.card = k} ≃
      {q : (n - k).Partition // q.IsGapTwo ∧ q.parts.card = k} where
  toFun := fun ⟨p, hp, hge2, hcard⟩ ↦
    ⟨⟨p.parts.map (· - 1),
        fun {b} hb ↦ by obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb; have := hge2 a ha; omega,
        by
          have hsum := multiset_sum_map_sub_one (s := p.parts)
            (fun a ha ↦ by have := hge2 a ha; omega)
          rw [hcard, p.parts_sum] at hsum; omega⟩,
      by
        rw [isGapTwo_iff_nodup] at hp ⊢
        refine ⟨⟨(Multiset.nodup_map_iff_of_inj_on fun x hx y hy hxy ↦ by
            have := hge2 x hx; have := hge2 y hy; omega).mpr hp.1, ?_⟩, by simp [hcard]⟩
        intro b hb hb1
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
        obtain ⟨c, hc, hc_eq⟩ := Multiset.mem_map.mp hb1
        have := hge2 a ha; have := hge2 c hc
        exact hp.2 a ha ((by omega : c = a + 1) ▸ hc)⟩
  invFun := fun ⟨q, hq, hcard⟩ ↦
    ⟨⟨q.parts.map (· + 1),
        fun {a} ha ↦ by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; omega,
        by rw [multiset_sum_map_add_one, q.parts_sum, hcard, Nat.sub_add_cancel hkn]⟩,
      by
        rw [isGapTwo_iff_nodup] at hq ⊢
        refine ⟨⟨(Multiset.nodup_map_iff_of_injective (add_left_injective 1)).mpr hq.1, ?_⟩,
          fun a ha ↦ by
            obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; have := q.parts_pos hb; omega,
          by simp [hcard]⟩
        intro a ha ha1
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        obtain ⟨c, hc, hc_eq⟩ := Multiset.mem_map.mp ha1
        exact hq.2 b hb ((by omega : c = b + 1) ▸ hc)⟩
  left_inv := fun ⟨p, _, hge2, _⟩ ↦ by
    apply Subtype.ext; apply Partition.ext; dsimp only; rw [Multiset.map_map]
    exact multiset_map_congr_id fun a ha ↦ by
      dsimp only [Function.comp_apply]; have := hge2 a ha; omega
  right_inv := fun ⟨q, _, _⟩ ↦ by
    apply Subtype.ext; apply Partition.ext; dsimp only; rw [Multiset.map_map]
    exact multiset_map_congr_id fun _ _ ↦ rfl

@[simp, grind =]
lemma shiftGapTwoEquiv_apply_parts {n k : ℕ} (hkn : k ≤ n)
    (p : {p : n.Partition // p.IsGapTwo ∧ (∀ a ∈ p.parts, 2 ≤ a) ∧ p.parts.card = k}) :
    (shiftGapTwoEquiv hkn p).val.parts = p.val.parts.map (· - 1) := by
  rcases p with ⟨p, _, _, _⟩; rfl

@[simp, grind =]
lemma shiftGapTwoEquiv_symm_apply_parts {n k : ℕ} (hkn : k ≤ n)
    (q : {q : (n - k).Partition // q.IsGapTwo ∧ q.parts.card = k}) :
    ((shiftGapTwoEquiv hkn).symm q).val.parts = q.val.parts.map (· + 1) := by
  rcases q with ⟨q, _, _⟩; rfl

private lemma mk_card_parts_le_eq_invOfUnit {R : Type*} [CommRing R] (k : ℕ) :
    (PowerSeries.mk fun m ↦ (#({q : m.Partition | q.parts.card ≤ k}) : R)) =
      invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 := by
  have hcard_eq : ∀ m : ℕ,
      #({q : m.Partition | q.parts.card ≤ k}) = #(restricted m (· ≤ k)) := fun m ↦ by
    change #(Finset.univ.filter (fun q : m.Partition ↦ q.parts.card ≤ k)) =
      #(Finset.univ.filter (fun q : m.Partition ↦ ∀ a ∈ q.parts, a ≤ k))
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (conjugatePartsLeEquiv m k)
  suffices hint : (PowerSeries.mk fun m ↦ (#(restricted m (· ≤ k)) : ℤ)) =
      invOfUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
    rw [PowerSeries.map_invOfUnit_ringHom, map_one, map_prod] at hmap
    simp only [map_sub, map_one, map_pow, map_X] at hmap
    ext m; rw [coeff_mk, hcard_eq, ← hmap, coeff_map, coeff_mk]; simp
  have hcc : constantCoeff (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hu : IsUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) :=
    isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)
  refine hu.mul_right_cancel ?_
  rw [invOfUnit_mul _ 1 hcc, powerSeriesMk_card_restricted_eq_tprod ℤ (· ≤ k),
    tprod_eq_prod (s := Finset.range k) fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [show ¬(i + 1 ≤ k) by omega],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have hik : i + 1 ≤ k := Finset.mem_range.mp hi
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h,
    show (fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ ((i + 1) * j)) =
      fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ (i + 1)) ^ j from funext fun j ↦ pow_mul X (i + 1) j]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (by rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero i)])

private lemma coeff_first_rr_term_eq_card {R : Type*} [CommRing R] (n k : ℕ) :
    coeff n ((X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
      (#({p : n.Partition | p.IsGapTwo ∧ p.parts.card = k}) : R) := by
  rw [← mk_card_parts_le_eq_invOfUnit (R := R) k, coeff_X_pow_mul']
  by_cases hkn : k ^ 2 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, coeff_mk]; congr 1
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (staircaseEquiv hkn).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    have hempty : ({p : n.Partition | p.IsGapTwo ∧ p.parts.card = k} : Finset n.Partition) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun p _ hp ↦ hkn (hp.2 ▸ hp.1.sq_card_parts_le)
    simp [hempty]

/-- **Staircase generating-series theorem (First Rogers--Ramanujan)**: over any topological
commutative ring `R`, $\sum_{k=0}^\infty X^{k^2} / (X; X)_k$ converges in `R⟦X⟧` to the generating
series of gap-two partitions. -/
theorem hasSum_rogersRamanujan_first {R : Type*} [CommRing R] [TopologicalSpace R] :
    HasSum
      (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1)
      (PowerSeries.mk fun n ↦ (#({p : n.Partition | p.IsGapTwo}) : R)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk]
  have hfib : #({p : n.Partition | p.IsGapTwo}) =
      ∑ k ∈ Finset.range (n + 1), #({p : n.Partition | p.IsGapTwo ∧ p.parts.card = k}) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : n.Partition ↦ p.parts.card)
      (t := Finset.range (n + 1)) fun p _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ext p; simp
  rw [hfib, Nat.cast_sum, Finset.sum_congr rfl fun k _ ↦ (coeff_first_rr_term_eq_card n k).symm]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hle : n + 1 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)
    n (Nat.lt_succ_self n)

/-- `tsum` form of the generating series for gap-two partitions in `R⟦X⟧`. -/
theorem tsum_rogersRamanujan_first_eq_mk_card {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
      PowerSeries.mk fun n ↦ (#({p : n.Partition | p.IsGapTwo}) : R) :=
  (hasSum_rogersRamanujan_first (R := R)).tsum_eq

/-- **Staircase generating-series theorem (Second Rogers--Ramanujan)**: over any topological
commutative ring `R`, $\sum_{k=0}^\infty X^{k^2 + k} / (X; X)_k$ converges in `R⟦X⟧` to the
generating series of gap-two partitions with all parts at least `2`. -/
theorem hasSum_rogersRamanujan_second {R : Type*} [CommRing R] [TopologicalSpace R] :
    HasSum
      (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1)
      (PowerSeries.mk fun n ↦
        (#({p : n.Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a}) : R)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk]
  have hfib : #({p : n.Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a}) =
      ∑ k ∈ Finset.range (n + 1),
        #({p : n.Partition | p.IsGapTwo ∧ (∀ a ∈ p.parts, 2 ≤ a) ∧ p.parts.card = k}) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : n.Partition ↦ p.parts.card)
      (t := Finset.range (n + 1)) fun p _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ext p; simp [and_assoc]
  rw [hfib, Nat.cast_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff n ((X : R⟦X⟧) ^ (k ^ 2 + k) *
          invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
        (#({p : n.Partition | p.IsGapTwo ∧ (∀ a ∈ p.parts, 2 ≤ a) ∧ p.parts.card = k}) : R) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [add_comm (k ^ 2) k, pow_add, mul_assoc, coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h ↦ absurd hkn h, coeff_first_rr_term_eq_card (n - k) k]
    congr 1; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (shiftGapTwoEquiv hkn).symm
  rw [← Finset.sum_congr rfl hterm]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hle : n + 1 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)
    n (Nat.lt_succ_self n)

/-- `tsum` form of the generating series for gap-two partitions with parts `≥ 2` in `R⟦X⟧`. -/
theorem tsum_rogersRamanujan_second_eq_mk_card {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
      PowerSeries.mk fun n ↦
        (#({p : n.Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a}) : R) :=
  (hasSum_rogersRamanujan_second (R := R)).tsum_eq

private lemma mk_card_restricted_mul_tprod_int (P : ℕ → Prop) [DecidablePred P] :
    (PowerSeries.mk fun n ↦ (#(restricted n P) : ℤ)) *
      (∏' i : ℕ, if P (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) = 1 := by
  rw [powerSeriesMk_card_restricted_eq_tprod ℤ P]
  have hf_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣
        (if P (i + 1) then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      split_ifs
      · rw [show (fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ ((i + 1) * j)) =
            fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ (i + 1)) ^ j from funext fun j ↦ pow_mul X (i + 1) j]
        have hmul := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
          (f := (X : ℤ⟦X⟧) ^ (i + 1))
          (by rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero i)])
        obtain ⟨u, hu_eq⟩ : IsUnit (1 - (X : ℤ⟦X⟧) ^ (i + 1)) :=
          isUnit_iff_constantCoeff.mpr
            (by
              rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero i)]
              simp)
        have hdvd_mul : (X : ℤ⟦X⟧) ^ (d + 1) ∣
            ((∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (i + 1)) ^ j) - 1) * (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
          rw [sub_one_mul, hmul, show (1 : ℤ⟦X⟧) - (1 - X ^ (i + 1)) = X ^ (i + 1) by ring]
          exact pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hi)
        rw [← hu_eq] at hdvd_mul
        simpa only [mul_assoc, Units.mul_inv, mul_one] using
          dvd_mul_of_dvd_left hdvd_mul (u⁻¹ : (ℤ⟦X⟧)ˣ).val
      · simp⟩
  have hg_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (if P (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) - 1 :=
    fun d ↦ ⟨d, fun i hi ↦ by
      split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hi))
      · simp⟩
  rw [tprod_mul_tprod hf_dvd hg_dvd]
  have h1 : (fun i : ℕ ↦ (if P (i + 1) then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) *
      (if P (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1)) = fun _ : ℕ ↦ (1 : ℤ⟦X⟧) := by
    funext i; split_ifs
    · rw [show (fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ ((i + 1) * j)) =
          fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ (i + 1)) ^ j from funext fun j ↦ pow_mul X (i + 1) j]
      exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (by rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero i)])
    · exact mul_one 1
  rw [h1, tprod_one]

/-- **MacMahon's Combinatorial First Rogers--Ramanujan Theorem**: for every `n : ℕ`, the number
of gap-two partitions of `n` equals the number of partitions of `n` into parts congruent to `1`
or `4` modulo `5`. -/
theorem card_rogersRamanujan_first (n : ℕ) :
    #{p : n.Partition | p.IsGapTwo} =
      #{p : n.Partition | ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4} := by
  let P₁ : ℕ → Prop := fun a ↦ a % 5 = 1 ∨ a % 5 = 4
  have htprod_P₁ : (∏' i : ℕ, if P₁ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      (∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 1))) *
      (∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 4))) := by
    rw [tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 5)
      (g := fun i : ℕ ↦ if P₁ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1)
      (fun d ↦ ⟨d, fun i hi ↦ by
        split_ifs
        · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hi))
        · simp⟩),
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    have hr0 : (∏' m : ℕ, if P₁ (5 * m + 0 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 0 + 1) else 1) =
        ∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 1)) :=
      tprod_congr fun m ↦ by simp [P₁, show (5 * m + 1) % 5 = 1 by omega]
    have hr1 : (∏' m : ℕ, if P₁ (5 * m + 1 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 1 + 1) else 1) =
        1 := by
      have h1 : ∀ m : ℕ, ¬P₁ (5 * m + 1 + 1) := fun m ↦ by simp [P₁]; omega
      simp [h1]
    have hr2 : (∏' m : ℕ, if P₁ (5 * m + 2 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 2 + 1) else 1) =
        1 := by
      have h1 : ∀ m : ℕ, ¬P₁ (5 * m + 2 + 1) := fun m ↦ by simp [P₁]; omega
      simp [h1]
    have hr3 : (∏' m : ℕ, if P₁ (5 * m + 3 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 3 + 1) else 1) =
        ∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 4)) :=
      tprod_congr fun m ↦ by
        have hc : P₁ (5 * m + 4) := Or.inr (by omega)
        simp [show 5 * m + 3 + 1 = 5 * m + 4 by omega, hc]
    have hr4 : (∏' m : ℕ, if P₁ (5 * m + 4 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 4 + 1) else 1) =
        1 := by
      have h1 : ∀ m : ℕ, ¬P₁ (5 * m + 4 + 1) := fun m ↦ by simp [P₁]; omega
      simp [h1]
    rw [hr0, hr1, hr2, hr3, hr4]; ring
  have h1 := rogersRamanujan_first_mul_mod_five_eq_one (R := ℤ)
  rw [tsum_rogersRamanujan_first_eq_mk_card (R := ℤ)] at h1
  have h2 := mk_card_restricted_mul_tprod_int P₁
  rw [htprod_P₁] at h2
  have hu := (PowerSeries.isUnit_tprod_arith (R := ℤ) (NeZero.ne 5) (by decide : 0 < 1)).mul
    (PowerSeries.isUnit_tprod_arith (R := ℤ) (NeZero.ne 5) (by decide : 0 < 4))
  have hcoeff := congrArg (coeff n) (hu.mul_right_cancel (h1.trans h2.symm))
  simp only [coeff_mk, Nat.cast_inj] at hcoeff
  exact hcoeff

/-- **MacMahon's Combinatorial Second Rogers--Ramanujan Theorem**: for every `n : ℕ`, the number
of gap-two partitions of `n` with all parts at least `2` equals the number of partitions of `n`
into parts congruent to `2` or `3` modulo `5`. -/
theorem card_rogersRamanujan_second (n : ℕ) :
    #{p : n.Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} =
      #{p : n.Partition | ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3} := by
  let P₂ : ℕ → Prop := fun a ↦ a % 5 = 2 ∨ a % 5 = 3
  have htprod_P₂ : (∏' i : ℕ, if P₂ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1) =
      (∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 2))) *
      (∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 3))) := by
    rw [tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 5)
      (g := fun i : ℕ ↦ if P₂ (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1)
      (fun d ↦ ⟨d, fun i hi ↦ by
        split_ifs
        · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hi))
        · simp⟩),
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    have hr0 : (∏' m : ℕ, if P₂ (5 * m + 0 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 0 + 1) else 1) =
        1 := by
      have h1 : ∀ m : ℕ, ¬P₂ (5 * m + 0 + 1) := fun m ↦ by simp [P₂]
      simp [h1]
    have hr1 : (∏' m : ℕ, if P₂ (5 * m + 1 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 1 + 1) else 1) =
        ∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 2)) :=
      tprod_congr fun m ↦ by
        have hc : P₂ (5 * m + 2) := Or.inl (by omega)
        simp [show 5 * m + 1 + 1 = 5 * m + 2 by omega, hc]
    have hr2 : (∏' m : ℕ, if P₂ (5 * m + 2 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 2 + 1) else 1) =
        ∏' m : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m + 3)) :=
      tprod_congr fun m ↦ by
        have hc : P₂ (5 * m + 3) := Or.inr (by omega)
        simp [show 5 * m + 2 + 1 = 5 * m + 3 by omega, hc]
    have hr3 : (∏' m : ℕ, if P₂ (5 * m + 3 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 3 + 1) else 1) =
        1 := by
      have h1 : ∀ m : ℕ, ¬P₂ (5 * m + 3 + 1) := fun m ↦ by simp [P₂]; omega
      simp [h1]
    have hr4 : (∏' m : ℕ, if P₂ (5 * m + 4 + 1) then 1 - (X : ℤ⟦X⟧) ^ (5 * m + 4 + 1) else 1) =
        1 := by
      have h1 : ∀ m : ℕ, ¬P₂ (5 * m + 4 + 1) := fun m ↦ by simp [P₂]; omega
      simp [h1]
    rw [hr0, hr1, hr2, hr3, hr4]; ring
  have h1 := rogersRamanujan_second_mul_mod_five_eq_one (R := ℤ)
  rw [tsum_rogersRamanujan_second_eq_mk_card (R := ℤ)] at h1
  have h2 := mk_card_restricted_mul_tprod_int P₂
  rw [htprod_P₂] at h2
  have hu := (PowerSeries.isUnit_tprod_arith (R := ℤ) (NeZero.ne 5) (by decide : 0 < 2)).mul
    (PowerSeries.isUnit_tprod_arith (R := ℤ) (NeZero.ne 5) (by decide : 0 < 3))
  have hcoeff := congrArg (coeff n) (hu.mul_right_cancel (h1.trans h2.symm))
  simp only [coeff_mk, Nat.cast_inj] at hcoeff
  exact hcoeff

end StaircaseAndGenFun

/-! ### Examples and Small-Value Evaluations -/

section Benchmarks

/-- The three-part staircase partition `(5, 3, 1)` of `9` is gap-two. -/
theorem isGapTwo_five_three_one :
    (ofSums 9 ({5, 3, 1} : Multiset ℕ) (by decide)).IsGapTwo := by
  rw [isGapTwo_iff_nodup, ofSums_parts]; decide

/-- The partition `(4, 4)` of `8` has repeated parts and is not gap-two. -/
theorem not_isGapTwo_four_four :
    ¬(ofSums 8 ({4, 4} : Multiset ℕ) (by decide)).IsGapTwo := by
  rw [isGapTwo_iff_nodup, ofSums_parts]; decide

/-- The partition `(5, 4)` of `9` has distinct parts but contains consecutive parts, so it is
not gap-two. -/
theorem not_isGapTwo_five_four :
    ¬(ofSums 9 ({5, 4} : Multiset ℕ) (by decide)).IsGapTwo := by
  rw [isGapTwo_iff_nodup, ofSums_parts]; decide

private lemma eq_of_sort_parts_eq {n : ℕ} {p : n.Partition} {l : List ℕ}
    (hp : p.parts.sort (· ≥ ·) = l) (hl : l.sum = n) (hpos : ∀ a ∈ l, a ≠ 0) :
    p = ofSums n (l : Multiset ℕ) (by simpa using hl) := by
  apply Partition.ext
  rw [ofSums_parts, Multiset.filter_eq_self.mpr (by simpa using hpos), ← hp, Multiset.sort_eq]

private lemma list_step_two_eight (w : List ℕ)
    (hstep : ∀ (j : ℕ) (hj : j + 1 < w.length), w[j + 1] + 2 ≤ w[j])
    (hlen : w.length ≤ 2) (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = 8) :
    w = [8] ∨ w = [7, 1] ∨ w = [6, 2] ∨ w = [5, 3] := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hsum
  · simp at hsum; simp [hsum]
  · obtain ⟨⟩ : t = [] :=
      List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    have hab : b + 2 ≤ a := hstep 0 (by simp)
    have hb : 0 < b := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [List.cons.injEq, and_true]; omega

private lemma list_step_two_nine (w : List ℕ)
    (hstep : ∀ (j : ℕ) (hj : j + 1 < w.length), w[j + 1] + 2 ≤ w[j])
    (hlen : w.length ≤ 3) (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = 9) :
    w = [9] ∨ w = [8, 1] ∨ w = [7, 2] ∨ w = [6, 3] ∨ w = [5, 3, 1] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hsum
  · simp at hsum; simp [hsum]
  · have hab : b + 2 ≤ a := hstep 0 (by simp)
    have hb : 0 < b := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [List.cons.injEq, and_true]; omega
  · obtain ⟨⟩ : t = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    have hab : b + 2 ≤ a := hstep 0 (by simp)
    have hbc : c + 2 ≤ b := hstep 1 (by simp)
    have hc : 0 < c := hpos c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [List.cons.injEq, and_true]; omega

/-- Evaluation at `n = 8`: the first Rogers--Ramanujan partition count is `4` and the
second Rogers--Ramanujan partition count is `3`. -/
theorem card_rogersRamanujan_eight :
    #{p : (8 : ℕ).Partition | p.IsGapTwo} = 4 ∧
      #{p : (8 : ℕ).Partition | ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4} = 4 ∧
      #{p : (8 : ℕ).Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} = 3 ∧
      #{p : (8 : ℕ).Partition | ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3} = 3 := by
  let p₁ : (8 : ℕ).Partition := ofSums 8 ([8] : List ℕ) (by decide)
  let p₂ : (8 : ℕ).Partition := ofSums 8 ([7, 1] : List ℕ) (by decide)
  let p₃ : (8 : ℕ).Partition := ofSums 8 ([6, 2] : List ℕ) (by decide)
  let p₄ : (8 : ℕ).Partition := ofSums 8 ([5, 3] : List ℕ) (by decide)
  have h1 : ({p : (8 : ℕ).Partition | p.IsGapTwo} : Finset (8 : ℕ).Partition) =
      {p₁, p₂, p₃, p₄} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · have hcard : p.parts.card ≤ 2 := by have := hp.sq_card_parts_le; nlinarith
      rcases list_step_two_eight (p.parts.sort (· ≥ ·)) ((isGapTwo_iff_sort_getElem p).mp hp)
          ((Multiset.length_sort _).trans_le hcard)
          (fun _ hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)) (sum_sort_parts p)
        with h | h | h | h
      · exact Or.inl (eq_of_sort_parts_eq h (by decide) (by decide))
      · exact Or.inr (Or.inl (eq_of_sort_parts_eq h (by decide) (by decide)))
      · exact Or.inr (Or.inr (Or.inl (eq_of_sort_parts_eq h (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inr (eq_of_sort_parts_eq h (by decide) (by decide))))
    · rintro (rfl | rfl | rfl | rfl) <;>
        (rw [isGapTwo_iff_nodup]; dsimp only [p₁, p₂, p₃, p₄]; rw [ofSums_parts]; decide)
  have h2 : ({p : (8 : ℕ).Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} :
      Finset (8 : ℕ).Partition) = {p₁, p₃, p₄} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hp, hge2⟩ ↦ ?_, ?_⟩
    · have hmem : p = p₁ ∨ p = p₂ ∨ p = p₃ ∨ p = p₄ := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.ext_iff.mp h1 p).mp
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have h1mem : 1 ∈ p₂.parts := by dsimp only [p₂]; rw [ofSums_parts]; decide
        have := hge2 1 h1mem; omega
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;>
        (rw [isGapTwo_iff_nodup]; dsimp only [p₁, p₃, p₄]; rw [ofSums_parts]; decide)
  have hne : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; have hc := congrArg Partition.parts h;
        dsimp only [p₁, p₂, p₃, p₄] at hc; rw [ofSums_parts, ofSums_parts] at hc;
        revert hc; decide)
  have hc1 : #{p : (8 : ℕ).Partition | p.IsGapTwo} = 4 := by
    rw [h1, Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.2]), Finset.card_singleton]
  have hc2 : #{p : (8 : ℕ).Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} = 3 := by
    rw [h2, Finset.card_insert_of_notMem (by simp [hne.2.1, hne.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.2]), Finset.card_singleton]
  exact ⟨hc1, (card_rogersRamanujan_first 8).symm.trans hc1, hc2,
    (card_rogersRamanujan_second 8).symm.trans hc2⟩

/-- Evaluation at `n = 9`: the first Rogers--Ramanujan partition count is `5` (exhibiting
the three-part staircase `(5, 3, 1)`) and the second Rogers--Ramanujan partition count is `3`. -/
theorem card_rogersRamanujan_nine :
    #{p : (9 : ℕ).Partition | p.IsGapTwo} = 5 ∧
      #{p : (9 : ℕ).Partition | ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4} = 5 ∧
      #{p : (9 : ℕ).Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} = 3 ∧
      #{p : (9 : ℕ).Partition | ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3} = 3 := by
  let q₁ : (9 : ℕ).Partition := ofSums 9 ([9] : List ℕ) (by decide)
  let q₂ : (9 : ℕ).Partition := ofSums 9 ([8, 1] : List ℕ) (by decide)
  let q₃ : (9 : ℕ).Partition := ofSums 9 ([7, 2] : List ℕ) (by decide)
  let q₄ : (9 : ℕ).Partition := ofSums 9 ([6, 3] : List ℕ) (by decide)
  let q₅ : (9 : ℕ).Partition := ofSums 9 ([5, 3, 1] : List ℕ) (by decide)
  have h1 : ({p : (9 : ℕ).Partition | p.IsGapTwo} : Finset (9 : ℕ).Partition) =
      {q₁, q₂, q₃, q₄, q₅} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · have hcard : p.parts.card ≤ 3 := by have := hp.sq_card_parts_le; nlinarith
      rcases list_step_two_nine (p.parts.sort (· ≥ ·)) ((isGapTwo_iff_sort_getElem p).mp hp)
          ((Multiset.length_sort _).trans_le hcard)
          (fun _ hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)) (sum_sort_parts p)
        with h | h | h | h | h
      · exact Or.inl (eq_of_sort_parts_eq h (by decide) (by decide))
      · exact Or.inr (Or.inl (eq_of_sort_parts_eq h (by decide) (by decide)))
      · exact Or.inr (Or.inr (Or.inl (eq_of_sort_parts_eq h (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_sort_parts_eq h (by decide) (by decide)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_of_sort_parts_eq h (by decide) (by decide)))))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        (rw [isGapTwo_iff_nodup]; dsimp only [q₁, q₂, q₃, q₄, q₅]; rw [ofSums_parts]; decide)
  have h2 : ({p : (9 : ℕ).Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} :
      Finset (9 : ℕ).Partition) = {q₁, q₃, q₄} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hp, hge2⟩ ↦ ?_, ?_⟩
    · have hmem : p = q₁ ∨ p = q₂ ∨ p = q₃ ∨ p = q₄ ∨ p = q₅ := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.ext_iff.mp h1 p).mp
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have h1mem : 1 ∈ q₂.parts := by dsimp only [q₂]; rw [ofSums_parts]; decide
        have := hge2 1 h1mem; omega
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso
        have h1mem : 1 ∈ q₅.parts := by dsimp only [q₅]; rw [ofSums_parts]; decide
        have := hge2 1 h1mem; omega
    · rintro (rfl | rfl | rfl) <;>
        (rw [isGapTwo_iff_nodup]; dsimp only [q₁, q₃, q₄]; rw [ofSums_parts]; decide)
  have hne : q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₁ ≠ q₄ ∧ q₁ ≠ q₅ ∧ q₂ ≠ q₃ ∧ q₂ ≠ q₄ ∧ q₂ ≠ q₅ ∧
      q₃ ≠ q₄ ∧ q₃ ≠ q₅ ∧ q₄ ≠ q₅ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; have hc := congrArg Partition.parts h;
        dsimp only [q₁, q₂, q₃, q₄, q₅] at hc; rw [ofSums_parts, ofSums_parts] at hc;
        revert hc; decide)
  rcases hne with ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  have hc1 : #{p : (9 : ℕ).Partition | p.IsGapTwo} = 5 := by
    rw [h1, Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
      Finset.card_insert_of_notMem (by simp [h34, h35]),
      Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
  have hc2 : #{p : (9 : ℕ).Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} = 3 := by
    rw [h2, Finset.card_insert_of_notMem (by simp [h13, h14]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  exact ⟨hc1, (card_rogersRamanujan_first 9).symm.trans hc1, hc2,
    (card_rogersRamanujan_second 9).symm.trans hc2⟩

end Benchmarks

end Nat.Partition
