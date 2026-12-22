/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.LatticePath.Subdiagonal
public import PaperLib.Combinatorics.Enumerative.Multinomial.Trinomial
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Schroder

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination

/-!
# Schröder Lattice Paths, Closed Forms, Three-Term Recurrence, and Pascal Matrices

This module builds on `PaperLib.Combinatorics.LatticePath.Subdiagonal` to establish:

1. **Diagonal-insertion expansion and Schröder path identification**:
   - `Combinatorics.card_subdiagDelannoyPaths_eq_sum_choose_mul_subdiagRect`:
     `R(p, q) = ∑ r ≤ q, (p + q - r).choose r * C(p - r, q - r)` for `q ≤ p`.
   - `Combinatorics.cast_card_subdiagDelannoyPaths_eq_sum_trinomial`:
     `R(p, q) = ∑ r ≤ q, ((p - q + 1) / (p - r + 1)) *`
     `PaperLib.Nat.trinomial (p + q - r) (p - r) (q - r)`.
   - `Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder`:
     first-return bijection proving `(subdiagDelannoyPaths n n).card = Nat.largeSchroder n`.
2. **Closed forms and three-term P-recurrence for `Nat.largeSchroder`**:
   - `Nat.largeSchroder_eq_sum_trinomial_div` and `Nat.largeSchroder_eq_two_pow_add_sum`.
   - `Nat.largeSchroder_three_term_recurrence`:
     `(n + 3) * S_{n + 2} + n * S_n = 3 * (2 * n + 3) * S_{n + 1}` (and `ℤ` subtraction form
     `Nat.largeSchroder_three_term_recurrence_int`).
3. **Lower-triangular Pascal matrix factorizations**:
   - `Matrix.pascal`, `Matrix.pascal_mul_transpose`, and `Matrix.pascal_mul_diagonal_mul_transpose`.

## Main declarations

- `Combinatorics.card_subdiagDelannoyPaths_eq_sum_choose_mul_subdiagRect`,
  `Combinatorics.cast_card_subdiagDelannoyPaths_eq_sum_trinomial`,
  `Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder`
- `Nat.largeSchroder_eq_sum_trinomial_div`, `Nat.largeSchroder_eq_two_pow_add_sum`,
  `Nat.largeSchroder_three_term_recurrence`, `Nat.largeSchroder_three_term_recurrence_int`
- `Matrix.pascal`, `Matrix.pascal_def`, `Matrix.pascal_apply`, `Matrix.pascal_apply_eq_zero_of_lt`,
  `Matrix.pascal_diag`, `Matrix.pascal_map`, `Matrix.pascal_mul_transpose`,
  `Matrix.pascal_mul_diagonal_mul_transpose`
- `Combinatorics.subdiag_path_witnesses`, `Matrix.pascal_matrix_witness_int`

## References

* Jishe Feng, *Matrices about the lattice paths*, arXiv:1609.06976 (2016) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Combinatorics

open PaperLib.Combinatorics (DelannoyStep mem_delannoyPaths)

/-! ### Diagonal-insertion expansion for subdiagonal Delannoy paths -/

private def subdiagDelannoyTrinomialSum (p q : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (q + 1), (p + q - r).choose r * (subdiagRectPaths (p - r) (q - r)).card

private lemma subdiagDelannoyTrinomialSum_zero_right (p : ℕ) :
    subdiagDelannoyTrinomialSum p 0 = 1 := by
  simp [subdiagDelannoyTrinomialSum]

private lemma subdiagDelannoyTrinomialSum_diag_succ (n : ℕ) :
    subdiagDelannoyTrinomialSum (n + 1) (n + 1) =
      subdiagDelannoyTrinomialSum n n + subdiagDelannoyTrinomialSum (n + 1) n := by
  have hs1 : subdiagDelannoyTrinomialSum (n + 1) (n + 1) =
      (subdiagRectPaths (n + 1) (n + 1)).card +
        (∑ r ∈ Finset.range n,
          (n + 1 + (n + 1) - (r + 1)).choose (r + 1) *
            (subdiagRectPaths (n + 1 - (r + 1)) (n + 1 - (r + 1))).card) + 1 := by
    rw [subdiagDelannoyTrinomialSum, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, card_subdiagRectPaths_zero_right, mul_one,
      Nat.sub_zero, Nat.choose_zero_right, one_mul,
      show n + 1 + (n + 1) - (n + 1) = n + 1 by omega, Nat.choose_self]
    omega
  have hs2 : subdiagDelannoyTrinomialSum n n =
      (∑ r ∈ Finset.range n,
        (n + n - r).choose r * (subdiagRectPaths (n - r) (n - r)).card) + 1 := by
    rw [subdiagDelannoyTrinomialSum, Finset.sum_range_succ]
    simp only [Nat.sub_self, card_subdiagRectPaths_zero_right, mul_one,
      show n + n - n = n by omega, Nat.choose_self]
  have hs3 : subdiagDelannoyTrinomialSum (n + 1) n =
      (subdiagRectPaths (n + 1) n).card +
        ∑ r ∈ Finset.range n,
          (n + 1 + n - (r + 1)).choose (r + 1) *
            (subdiagRectPaths (n + 1 - (r + 1)) (n - (r + 1))).card := by
    rw [subdiagDelannoyTrinomialSum, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul]
    exact add_comm _ _
  have hfirst : (subdiagRectPaths (n + 1) (n + 1)).card = (subdiagRectPaths (n + 1) n).card := by
    have h := card_subdiagRectPaths_succ_succ (by omega : 1 ≤ n + 1) (le_refl (n + 1))
    rw [show n + 1 - 1 = n by omega,
      subdiagRectPaths_eq_empty_of_lt (Nat.lt_succ_self n), Finset.card_empty, zero_add] at h
    exact h
  have hmid :
      ∑ r ∈ Finset.range n,
          (n + 1 + (n + 1) - (r + 1)).choose (r + 1) *
            (subdiagRectPaths (n + 1 - (r + 1)) (n + 1 - (r + 1))).card =
        (∑ r ∈ Finset.range n,
          (n + n - r).choose r * (subdiagRectPaths (n - r) (n - r)).card) +
          ∑ r ∈ Finset.range n,
          (n + 1 + n - (r + 1)).choose (r + 1) *
            (subdiagRectPaths (n + 1 - (r + 1)) (n - (r + 1))).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := Finset.mem_range.mp hr
    have hdiag : (subdiagRectPaths (n + 1 - (r + 1)) (n + 1 - (r + 1))).card =
        (subdiagRectPaths (n + 1 - (r + 1)) (n - (r + 1))).card := by
      have h := card_subdiagRectPaths_succ_succ (show 1 ≤ n + 1 - (r + 1) by omega) (le_refl _)
      rw [subdiagRectPaths_eq_empty_of_lt (by omega : n + 1 - (r + 1) - 1 < n + 1 - (r + 1)),
        Finset.card_empty, zero_add, show n + 1 - (r + 1) - 1 = n - (r + 1) by omega] at h
      exact h
    have heq1 : n + 1 + (n + 1) - (r + 1) = (n + 1 + n - (r + 1)) + 1 := by omega
    have heq2 : n + 1 + n - (r + 1) = n + n - r := by omega
    have heq3 : n + 1 - (r + 1) = n - r := by omega
    rw [heq1, Nat.choose_succ_succ, heq2]
    simp only [Nat.succ_eq_add_one]
    rw [add_mul]
    congr 1
    · rw [heq3]
    · rw [hdiag, heq3]
  rw [hs1, hs2, hs3, hfirst, hmid]
  omega

private lemma subdiagDelannoyTrinomialSum_succ_succ {p q : ℕ} (hq : q ≤ p) :
    subdiagDelannoyTrinomialSum (p + 1) (q + 1) =
      subdiagDelannoyTrinomialSum p q + subdiagDelannoyTrinomialSum p (q + 1) +
        subdiagDelannoyTrinomialSum (p + 1) q := by
  by_cases hlt : q < p
  · rw [subdiagDelannoyTrinomialSum, subdiagDelannoyTrinomialSum, subdiagDelannoyTrinomialSum,
      subdiagDelannoyTrinomialSum]
    have hsplit1 :
        ∑ r ∈ Finset.range (q + 1 + 1),
            (p + 1 + (q + 1) - r).choose r *
              (subdiagRectPaths (p + 1 - r) (q + 1 - r)).card =
          (subdiagRectPaths (p + 1) (q + 1)).card +
            ∑ r ∈ Finset.range q,
              (p + 1 + (q + 1) - (r + 1)).choose (r + 1) *
                (subdiagRectPaths (p + 1 - (r + 1)) (q + 1 - (r + 1))).card +
            (p + 1).choose (q + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul, Nat.sub_self,
        card_subdiagRectPaths_zero_right, mul_one, show p + 1 + (q + 1) - (q + 1) = p + 1 by omega]
      omega
    have hsplit2 :
        ∑ r ∈ Finset.range (q + 1 + 1),
            (p + (q + 1) - r).choose r * (subdiagRectPaths (p - r) (q + 1 - r)).card =
          (subdiagRectPaths p (q + 1)).card +
            (∑ r ∈ Finset.range q,
              (p + (q + 1) - (r + 1)).choose (r + 1) *
                (subdiagRectPaths (p - (r + 1)) (q + 1 - (r + 1))).card) +
            p.choose (q + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul, Nat.sub_self,
        card_subdiagRectPaths_zero_right, mul_one, show p + (q + 1) - (q + 1) = p by omega]
      omega
    have hsplit3 :
        ∑ r ∈ Finset.range (q + 1),
            (p + 1 + q - r).choose r * (subdiagRectPaths (p + 1 - r) (q - r)).card =
          (subdiagRectPaths (p + 1) q).card +
            ∑ r ∈ Finset.range q,
              (p + 1 + q - (r + 1)).choose (r + 1) *
                (subdiagRectPaths (p + 1 - (r + 1)) (q - (r + 1))).card := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul]
      exact add_comm _ _
    have hsplit4 :
        ∑ r ∈ Finset.range (q + 1),
            (p + q - r).choose r * (subdiagRectPaths (p - r) (q - r)).card =
          (∑ r ∈ Finset.range q,
            (p + q - r).choose r * (subdiagRectPaths (p - r) (q - r)).card) +
            p.choose q := by
      rw [Finset.sum_range_succ]
      simp
    rw [hsplit1, hsplit2, hsplit3, hsplit4]
    have hr0 := card_subdiagRectPaths_succ_succ (by omega : 1 ≤ q + 1) (by omega : q + 1 ≤ p + 1)
    simp only [Nat.add_sub_cancel] at hr0
    have hpas : (p + 1).choose (q + 1) = p.choose q + p.choose (q + 1) := by
      rw [Nat.choose_succ_succ, add_comm]
    have hmid :
        ∑ r ∈ Finset.range q,
            (p + 1 + (q + 1) - (r + 1)).choose (r + 1) *
              (subdiagRectPaths (p + 1 - (r + 1)) (q + 1 - (r + 1))).card =
          ∑ r ∈ Finset.range q,
            ((p + q - r).choose r * (subdiagRectPaths (p - r) (q - r)).card +
              ((p + (q + 1) - (r + 1)).choose (r + 1) *
                (subdiagRectPaths (p - (r + 1)) (q + 1 - (r + 1))).card +
              (p + 1 + q - (r + 1)).choose (r + 1) *
                (subdiagRectPaths (p + 1 - (r + 1)) (q - (r + 1))).card)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrq : r < q := Finset.mem_range.mp hr
      have hrr := card_subdiagRectPaths_succ_succ (show 1 ≤ q - r by omega)
        (show q - r ≤ p - r by omega)
      have he1 : p - r - 1 = p - (r + 1) := by omega
      have he2 : q - r - 1 = q - (r + 1) := by omega
      have he3 : p + 1 - (r + 1) = p - r := by omega
      have he4 : q + 1 - (r + 1) = q - r := by omega
      have he5 : p + 1 + (q + 1) - (r + 1) = (p + q - r) + 1 := by omega
      have he6 : p + (q + 1) - (r + 1) = p + q - r := by omega
      have he7 : p + 1 + q - (r + 1) = p + q - r := by omega
      rw [he1, he2] at hrr
      rw [he3, he4, he5, Nat.choose_succ_succ, he6, he7, hrr]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hmid, Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  · have heq : q = p := le_antisymm hq (not_lt.mp hlt)
    subst heq
    have hzero : subdiagDelannoyTrinomialSum q (q + 1) = 0 := by
      rw [subdiagDelannoyTrinomialSum, Finset.sum_range_succ]
      have h1 : ∑ r ∈ Finset.range (q + 1),
          (q + (q + 1) - r).choose r * (subdiagRectPaths (q - r) (q + 1 - r)).card = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrle : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [subdiagRectPaths_eq_empty_of_lt (by omega : q - r < q + 1 - r), Finset.card_empty,
          mul_zero]
      rw [h1, zero_add, show q + (q + 1) - (q + 1) = q by omega,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q), zero_mul]
    rw [hzero, add_zero]
    exact subdiagDelannoyTrinomialSum_diag_succ q

/-- Diagonal-insertion expansion for subdiagonal HVD (Delannoy) lattice paths (`q ≤ p`):
`R(p, q) = ∑ r ≤ q, (p + q - r).choose r * C(p - r, q - r)`. -/
theorem card_subdiagDelannoyPaths_eq_sum_choose_mul_subdiagRect {p q : ℕ} (hqp : q ≤ p) :
    (subdiagDelannoyPaths p q).card =
      ∑ r ∈ Finset.range (q + 1),
        (p + q - r).choose r * (subdiagRectPaths (p - r) (q - r)).card := by
  change (subdiagDelannoyPaths p q).card = subdiagDelannoyTrinomialSum p q
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    cases q with
    | zero =>
      rw [card_subdiagDelannoyPaths_zero_right, subdiagDelannoyTrinomialSum_zero_right]
    | succ q' =>
      cases p with
      | zero => omega
      | succ p' =>
        have hq'p' : q' ≤ p' := Nat.succ_le_succ_iff.mp hqp
        rw [subdiagDelannoyTrinomialSum_succ_succ hq'p']
        have hcol : ∀ k ≤ p', (subdiagDelannoyPaths (p' + 1) k).card =
            subdiagDelannoyTrinomialSum (p' + 1) k := by
          intro k hk
          induction k with
          | zero =>
            rw [card_subdiagDelannoyPaths_zero_right, subdiagDelannoyTrinomialSum_zero_right]
          | succ k' ihk =>
            have hrec := card_subdiagDelannoyPaths_succ_succ (by omega : 1 ≤ k' + 1)
              (by omega : k' + 1 ≤ p' + 1)
            rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hrec
            have htri := subdiagDelannoyTrinomialSum_succ_succ (by omega : k' ≤ p')
            have ha := ih p' (Nat.lt_succ_self p') (q := k') (by omega)
            have hb := ih p' (Nat.lt_succ_self p') (q := k' + 1) (by omega)
            have hc := ihk (by omega)
            omega
        by_cases hlt : q' < p'
        · have h1 := ih p' (Nat.lt_succ_self p') (q := q') hq'p'
          have h2 := ih p' (Nat.lt_succ_self p') (q := q' + 1) hlt
          have h3 := card_subdiagDelannoyPaths_succ_succ (by omega : 1 ≤ q' + 1) hqp
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at h3
          have h4 := hcol q' hlt.le
          omega
        · have heq : q' = p' := le_antisymm hq'p' (not_lt.mp hlt)
          subst heq
          have he0 : subdiagDelannoyTrinomialSum q' (q' + 1) = 0 := by
            rw [subdiagDelannoyTrinomialSum, Finset.sum_range_succ]
            have h1 : ∑ r ∈ Finset.range (q' + 1),
                (q' + (q' + 1) - r).choose r *
                  (subdiagRectPaths (q' - r) (q' + 1 - r)).card = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hrle : r ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [subdiagRectPaths_eq_empty_of_lt (by omega : q' - r < q' + 1 - r),
                Finset.card_empty, mul_zero]
            rw [h1, zero_add, show q' + (q' + 1) - (q' + 1) = q' by omega,
              Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q'), zero_mul]
          rw [he0, add_zero, card_subdiagDelannoyPaths_diag_succ (by omega : 1 ≤ q' + 1),
            Nat.add_sub_cancel, ih q' (Nat.lt_succ_self q') (q := q') (le_refl q'),
            hcol q' (le_refl q')]

/-- Exact rational trinomial/ballot formula for subdiagonal HVD (Delannoy) lattice paths (`q ≤ p`):
`R(p, q) = ∑ r ≤ q, ((p - q + 1) / (p - r + 1)) *`
`PaperLib.Nat.trinomial (p + q - r) (p - r) (q - r)`. -/
theorem cast_card_subdiagDelannoyPaths_eq_sum_trinomial {p q : ℕ} (hqp : q ≤ p) :
    ((subdiagDelannoyPaths p q).card : ℚ) =
      ∑ r ∈ Finset.range (q + 1),
        ((p : ℚ) - q + 1) / (p - r + 1) *
          (PaperLib.Nat.trinomial (p + q - r) (p - r) (q - r) : ℚ) := by
  rw [card_subdiagDelannoyPaths_eq_sum_choose_mul_subdiagRect hqp, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : q - r ≤ p - r := Nat.sub_le_sub_right hqp r
  rw [Nat.cast_mul, cast_card_subdiagRectPaths_eq hsub]
  have htri : PaperLib.Nat.trinomial (p + q - r) (p - r) (q - r) =
      (p + q - r).choose r * (p - r + (q - r)).choose (q - r) := by
    rw [← PaperLib.Nat.trinomial_symm_sub (by omega : p - r + (q - r) ≤ p + q - r),
      show p + q - r - (p - r) - (q - r) = r by omega, PaperLib.Nat.trinomial_comm,
      PaperLib.Nat.trinomial_def,
      show p + q - r - r = p - r + (q - r) by omega, Nat.choose_symm_add]
  have hcast : ((p - r : ℕ) : ℚ) - ((q - r : ℕ) : ℚ) + 1 = (p : ℚ) - q + 1 := by
    rw [Nat.cast_sub (hrq.trans hqp), Nat.cast_sub hrq]; ring
  rw [Nat.cast_sub (hrq.trans hqp), ← hcast, htri, Nat.cast_mul]
  rw [Nat.cast_sub (hrq.trans hqp)]
  ring

/-! #### First-return decomposition and identification with `Nat.largeSchroder` -/

private def stepBal : DelannoyStep → ℤ
  | .north => 1
  | .east => -1
  | .northEast => 0

private def listBal (w : List DelannoyStep) : ℤ :=
  (w.count .north : ℤ) - (w.count .east : ℤ)

@[simp] private lemma listBal_nil : listBal [] = 0 := rfl

@[simp] private lemma listBal_cons (s : DelannoyStep) (t : List DelannoyStep) :
    listBal (s :: t) = stepBal s + listBal t := by
  cases s <;> simp [listBal, stepBal] <;> omega

@[simp] private lemma listBal_append (u v : List DelannoyStep) :
    listBal (u ++ v) = listBal u + listBal v := by
  simp [listBal, List.count_append]; omega

private lemma isSubdiag_iff_bal (w : List DelannoyStep) :
    IsSubdiagonalPath w ↔ ∀ u, u <+: w → 0 ≤ listBal u := by
  rw [isSubdiagonalPath_iff_forall_prefix_count]
  refine forall_congr' fun u ↦ forall_congr' fun _ ↦ ?_
  simp only [listBal]; omega

private def splitFirstReturn (bal : ℤ) :
    List DelannoyStep → List DelannoyStep × List DelannoyStep
  | [] => ([], [])
  | s :: t =>
    if bal + stepBal s = -1 then ([], t)
    else let p := splitFirstReturn (bal + stepBal s) t; (s :: p.1, p.2)

private lemma splitFirstReturn_append_east {bal : ℤ} {a b : List DelannoyStep}
    (ha : ∀ u, u <+: a → 0 ≤ bal + listBal u) (hbal : bal + listBal a = 0) :
    splitFirstReturn bal (a ++ .east :: b) = (a, b) := by
  induction a generalizing bal with
  | nil =>
    simp only [listBal_nil, add_zero] at hbal
    subst hbal
    simp [splitFirstReturn, stepBal]
  | cons s t ih =>
    have hs : 0 ≤ bal + stepBal s := by
      have h1 := ha [s] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
      simpa using h1
    have hne : bal + stepBal s ≠ -1 := by omega
    simp only [List.cons_append, splitFirstReturn, hne, ↓reduceIte]
    have ht : ∀ u, u <+: t → 0 ≤ (bal + stepBal s) + listBal u := fun u hu ↦ by
      have h' := ha (s :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
      simpa [listBal_cons, add_assoc] using h'
    have hbal' : (bal + stepBal s) + listBal t = 0 := by
      simp only [listBal_cons] at hbal; linarith
    rw [ih ht hbal']

private lemma splitFirstReturn_spec {bal : ℤ} (hb0 : 0 ≤ bal) {t : List DelannoyStep}
    (ht : ∀ u, u <+: t → -1 ≤ bal + listBal u) (hbal : bal + listBal t = -1) :
    let (a, b) := splitFirstReturn bal t
    t = a ++ .east :: b ∧ (∀ u, u <+: a → 0 ≤ bal + listBal u) ∧
      bal + listBal a = 0 ∧ (∀ u, u <+: b → 0 ≤ listBal u) := by
  induction t generalizing bal with
  | nil =>
    simp only [listBal_nil, add_zero] at hbal
    omega
  | cons s t' ih =>
    simp only [splitFirstReturn]
    by_cases hhit : bal + stepBal s = -1
    · simp only [hhit, ↓reduceIte]
      have hbal0 : bal = 0 ∧ s = .east := by
        cases s with
        | north => simp [stepBal] at hhit; omega
        | east => simp [stepBal] at hhit; exact ⟨by omega, rfl⟩
        | northEast => simp [stepBal] at hhit; omega
      rcases hbal0 with ⟨rfl, rfl⟩
      refine ⟨rfl, fun u hu ↦ ?_, rfl, fun u hu ↦ ?_⟩
      · rw [List.prefix_nil.mp hu]; simp
      · have h' := ht (.east :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
        simpa [listBal_cons, stepBal] using h'
    · simp only [hhit, ↓reduceIte]
      have hpos : 0 ≤ bal + stepBal s := by
        have h1 := ht [s] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
        simp only [listBal_cons, listBal_nil, add_zero] at h1
        omega
      have ht' : ∀ u, u <+: t' → -1 ≤ (bal + stepBal s) + listBal u := fun u hu ↦ by
        have h' := ht (s :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
        simpa [listBal_cons, add_assoc] using h'
      have hbal' : (bal + stepBal s) + listBal t' = -1 := by
        simp only [listBal_cons] at hbal; linarith
      obtain ⟨heq, ha, ha0, hb⟩ := ih hpos ht' hbal'
      refine ⟨congrArg (s :: ·) heq, fun u hu ↦ ?_, ?_, hb⟩
      · cases u with
        | nil => simp [hb0]
        | cons s' u' =>
          rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu'⟩
          simpa [listBal_cons, add_assoc] using ha u' hu'
      · simp only [listBal_cons]; linarith

/-- Bijective Catalan-type decomposition proving `(subdiagDelannoyPaths n n).card =
Nat.largeSchroder n`. -/
theorem card_subdiagDelannoyPaths_diag_eq_largeSchroder (n : ℕ) :
    (subdiagDelannoyPaths n n).card = Nat.largeSchroder n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.largeSchroder_succ, ← ih m (Nat.lt_succ_self m)]
      have hsum : ∑ i ∈ Finset.Iic m, Nat.largeSchroder i * Nat.largeSchroder (m - i) =
          ∑ i : Fin (m + 1),
            (subdiagDelannoyPaths i.val i.val).card *
              (subdiagDelannoyPaths (m - i.val) (m - i.val)).card := by
        rw [Fin.sum_univ_eq_sum_range
            (fun i ↦ (subdiagDelannoyPaths i i).card * (subdiagDelannoyPaths (m - i) (m - i)).card)
            (m + 1),
          ← Nat.Iio_eq_range, Finset.Iio_add_one_eq_Iic]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Finset.mem_Iic.mp hi
        rw [ih i (Nat.lt_succ_of_le him), ih (m - i) (by omega)]
      rw [hsum]
      let sNE : Finset (List DelannoyStep) :=
        (subdiagDelannoyPaths m m).image (DelannoyStep.northEast :: ·)
      let sN : Finset (List DelannoyStep) :=
        (subdiagDelannoyPaths (m + 1) (m + 1)).filter fun w ↦ w.head? = some .north
      have hunion : subdiagDelannoyPaths (m + 1) (m + 1) = sNE ∪ sN := by
        ext w
        simp only [sNE, sN, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hw
          rcases mem_subdiagDelannoyPaths.mp hw with ⟨hwD, hwS⟩
          cases w with
          | nil =>
            rcases mem_delannoyPaths.mp hwD with ⟨hx, _⟩
            simp at hx
          | cons s t =>
            cases s with
            | east => exact (not_isSubdiagonalPath_east_cons t hwS).elim
            | northEast =>
              left
              refine ⟨t, mem_subdiagDelannoyPaths.mpr ⟨?_,
                isSubdiagonalPath_northEast_cons_iff.mp hwS⟩, rfl⟩
              rcases mem_delannoyPaths.mp hwD with ⟨hx, hy⟩
              rw [mem_delannoyPaths]
              simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hx hy
              omega
            | north => right; exact ⟨hw, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨hw, _⟩)
          · rcases mem_subdiagDelannoyPaths.mp ht with ⟨htD, htS⟩
            rcases mem_delannoyPaths.mp htD with ⟨hx, hy⟩
            rw [mem_subdiagDelannoyPaths, mem_delannoyPaths]
            refine ⟨⟨?_, ?_⟩, isSubdiagonalPath_northEast_cons_iff.mpr htS⟩
            · simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte]; omega
            · simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte]; omega
          · exact hw
      have hdisj : Disjoint sNE sN := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        have hhd := (Finset.mem_filter.mp h2).2
        simp at hhd
      have hsNE : sNE.card = (subdiagDelannoyPaths m m).card :=
        Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
      have hsN : sN.card =
          ∑ i : Fin (m + 1),
            (subdiagDelannoyPaths i.val i.val).card *
              (subdiagDelannoyPaths (m - i.val) (m - i.val)).card := by
        have hprefix : ∀ (u a b : List DelannoyStep),
            u <+: a ++ b → u <+: a ∨ ∃ u2, u = a ++ u2 ∧ u2 <+: b := by
          intro u a b hu
          induction a generalizing u with
          | nil => right; exact ⟨u, rfl, hu⟩
          | cons s a iha =>
            cases u with
            | nil => left; exact List.nil_prefix
            | cons s' u' =>
              rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu'⟩
              rcases iha u' hu' with h1 | ⟨u2, h2, h3⟩
              · left; exact List.cons_prefix_cons.mpr ⟨rfl, h1⟩
              · right; exact ⟨u2, congrArg (s' :: ·) h2, h3⟩
        have hsigma : ((Finset.univ : Finset (Fin (m + 1))).sigma fun i ↦
            subdiagDelannoyPaths i.val i.val ×ˢ subdiagDelannoyPaths (m - i.val) (m - i.val)).card =
            ∑ i : Fin (m + 1),
              (subdiagDelannoyPaths i.val i.val).card *
                (subdiagDelannoyPaths (m - i.val) (m - i.val)).card := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.card_product _ _
        rw [← hsigma]
        refine Finset.card_bij'
          (fun w hw ↦
            let p := splitFirstReturn 0 w.tail
            ⟨⟨p.1.count .north + p.1.count .northEast, by
              have hmem := (Finset.mem_filter.mp hw).1
              have hhd := (Finset.mem_filter.mp hw).2
              cases w with
              | nil => simp at hhd
              | cons s t =>
                have hs : s = .north := Option.some.inj (by simpa using hhd)
                subst hs
                rcases mem_subdiagDelannoyPaths.mp hmem with ⟨hwD, hwS⟩
                rcases mem_delannoyPaths.mp hwD with ⟨hx, hy⟩
                have ht : ∀ u, u <+: t → -1 ≤ (0 : ℤ) + listBal u := fun u hu ↦ by
                  have h' := (isSubdiag_iff_bal _).mp hwS (.north :: u)
                    (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
                  simp only [listBal_cons, stepBal] at h'; omega
                have hbal : (0 : ℤ) + listBal t = -1 := by
                  simp only [listBal, List.count_cons, beq_iff_eq, ↓reduceIte,
                    reduceCtorEq] at hx hy ⊢
                  omega
                have hsp := splitFirstReturn_spec le_rfl ht hbal
                have hteq : t = p.1 ++ .east :: p.2 := hsp.1
                change p.1.count .north + p.1.count .northEast < m + 1
                have hcn : t.count .north = p.1.count .north + p.2.count .north := by
                  rw [hteq, List.count_append, List.count_cons]; simp
                have hcne : t.count .northEast = p.1.count .northEast + p.2.count .northEast := by
                  rw [hteq, List.count_append, List.count_cons]; simp
                simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq] at hx
                omega⟩, (p.1, p.2)⟩)
          (fun q _ ↦ .north :: q.2.1 ++ .east :: q.2.2)
          ?_ ?_ ?_ ?_
        · intro w hw
          have hmem := (Finset.mem_filter.mp hw).1
          have hhd := (Finset.mem_filter.mp hw).2
          cases w with
          | nil => simp at hhd
          | cons s t =>
            have hs : s = .north := Option.some.inj (by simpa using hhd)
            subst hs
            rcases mem_subdiagDelannoyPaths.mp hmem with ⟨hwD, hwS⟩
            rcases mem_delannoyPaths.mp hwD with ⟨hx, hy⟩
            have ht : ∀ u, u <+: t → -1 ≤ (0 : ℤ) + listBal u := fun u hu ↦ by
              have h' := (isSubdiag_iff_bal _).mp hwS (.north :: u)
                (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
              simp only [listBal_cons, stepBal] at h'; omega
            have hbal : (0 : ℤ) + listBal t = -1 := by
              simp only [listBal, List.count_cons, beq_iff_eq, ↓reduceIte,
                reduceCtorEq] at hx hy ⊢
              omega
            obtain ⟨hteq, ha, ha0, hb⟩ := splitFirstReturn_spec le_rfl ht hbal
            set p := splitFirstReturn 0 t
            have hcn : t.count .north = p.1.count .north + p.2.count .north := by
              rw [hteq, List.count_append, List.count_cons]; simp
            have hce : t.count .east = p.1.count .east + (p.2.count .east + 1) := by
              rw [hteq, List.count_append, List.count_cons]; simp
            have hcne : t.count .northEast = p.1.count .northEast + p.2.count .northEast := by
              rw [hteq, List.count_append, List.count_cons]; simp
            simp only [listBal] at ha0
            simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq] at hx hy
            have h1 : p.1 ∈ subdiagDelannoyPaths (p.1.count .north + p.1.count .northEast)
                (p.1.count .north + p.1.count .northEast) := by
              rw [mem_subdiagDelannoyPaths, mem_delannoyPaths]
              exact ⟨⟨rfl, by omega⟩, (isSubdiag_iff_bal _).mpr fun u hu ↦ by
                simpa using ha u hu⟩
            have h2 : p.2 ∈ subdiagDelannoyPaths (m - (p.1.count .north + p.1.count .northEast))
                (m - (p.1.count .north + p.1.count .northEast)) := by
              rw [mem_subdiagDelannoyPaths, mem_delannoyPaths]
              exact ⟨⟨by omega, by omega⟩, (isSubdiag_iff_bal _).mpr hb⟩
            rw [Finset.mem_sigma, Finset.mem_product]
            exact ⟨Finset.mem_univ _, h1, h2⟩
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
            mem_subdiagDelannoyPaths, mem_delannoyPaths, true_and] at hq
          rcases hq with ⟨⟨⟨ha1, ha2⟩, haS⟩, ⟨⟨hb1, hb2⟩, hbS⟩⟩
          rw [Finset.mem_filter, mem_subdiagDelannoyPaths, mem_delannoyPaths]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
          · simp [List.count_append]; omega
          · simp [List.count_append]; omega
          · rw [isSubdiag_iff_bal]
            intro u hu
            cases u with
            | nil => simp
            | cons s u' =>
              rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu'⟩
              rcases hprefix u' q.2.1 (.east :: q.2.2) hu' with hu1 | ⟨u2, rfl, hu2⟩
              · have := (isSubdiag_iff_bal _).mp haS u' hu1
                simp [listBal_cons, stepBal]; omega
              · cases u2 with
                | nil =>
                  have := (isSubdiag_iff_bal _).mp haS q.2.1 List.prefix_rfl
                  simp [listBal_cons, stepBal]; omega
                | cons s2 u2' =>
                  rcases List.cons_prefix_cons.mp hu2 with ⟨rfl, hu2'⟩
                  have := (isSubdiag_iff_bal _).mp hbS u2' hu2'
                  simp only [listBal_cons, listBal_append, stepBal]
                  simp only [listBal] at *
                  omega
        · intro w hw
          have hhd := (Finset.mem_filter.mp hw).2
          cases w with
          | nil => simp at hhd
          | cons s t =>
            have hs : s = .north := Option.some.inj (by simpa using hhd)
            subst hs
            have hmem := (Finset.mem_filter.mp hw).1
            rcases mem_subdiagDelannoyPaths.mp hmem with ⟨hwD, hwS⟩
            rcases mem_delannoyPaths.mp hwD with ⟨hx, hy⟩
            have ht : ∀ u, u <+: t → -1 ≤ (0 : ℤ) + listBal u := fun u hu ↦ by
              have h' := (isSubdiag_iff_bal _).mp hwS (.north :: u)
                (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
              simp only [listBal_cons, stepBal] at h'; omega
            have hbal : (0 : ℤ) + listBal t = -1 := by
              simp only [listBal, List.count_cons, beq_iff_eq, ↓reduceIte,
                reduceCtorEq] at hx hy ⊢
              omega
            exact congrArg (.north :: ·) (splitFirstReturn_spec le_rfl ht hbal).1.symm
        · intro q hq
          rcases q with ⟨⟨i, hi⟩, ⟨a, b⟩⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
            mem_subdiagDelannoyPaths, mem_delannoyPaths, true_and] at hq
          rcases hq with ⟨⟨⟨ha1, ha2⟩, haS⟩, _⟩
          have ha_bal : (0 : ℤ) + listBal a = 0 := by simp only [listBal]; omega
          have ha_pre : ∀ u, u <+: a → 0 ≤ (0 : ℤ) + listBal u := fun u hu ↦ by
            simpa using (isSubdiag_iff_bal _).mp haS u hu
          have hsp := splitFirstReturn_append_east (b := b) ha_pre ha_bal
          refine Sigma.ext (Fin.ext ?_) (heq_of_eq ?_)
          · change (splitFirstReturn 0 (a ++ .east :: b)).1.count .north +
              (splitFirstReturn 0 (a ++ .east :: b)).1.count .northEast = i
            rw [hsp]
            exact ha1
          · change ((splitFirstReturn 0 (a ++ .east :: b)).1,
              (splitFirstReturn 0 (a ++ .east :: b)).2) = (a, b)
            rw [hsp]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hsNE, hsN]

end Combinatorics

namespace Nat

/-! ### Closed forms and three-term recurrence for `Nat.largeSchroder` -/

/-- Exact rational trinomial/ballot sum for `Nat.largeSchroder n`:
`S_n = ∑ r ≤ n, (1 / (n - r + 1)) * PaperLib.Nat.trinomial (2 * n - r) (n - r) (n - r)`. -/
theorem largeSchroder_eq_sum_trinomial_div (n : ℕ) :
    (largeSchroder n : ℚ) =
      ∑ r ∈ Finset.range (n + 1),
        (1 : ℚ) / (n - r + 1) * (PaperLib.Nat.trinomial (2 * n - r) (n - r) (n - r) : ℚ) := by
  rw [← Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder,
    Combinatorics.cast_card_subdiagDelannoyPaths_eq_sum_trinomial (le_refl n)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [two_mul, sub_self, zero_add]

/-- Sharp closed-form sum for `Nat.largeSchroder n`:
`S_n = 2 ^ n + ∑ r < n, (r * 2 ^ r) / ((n - r) * (n - r + 1)) * n.choose r * (n - 1).choose r`. -/
theorem largeSchroder_eq_two_pow_add_sum (n : ℕ) :
    (largeSchroder n : ℚ) =
      (2 : ℚ) ^ n +
        ∑ r ∈ Finset.range n,
          (r * 2 ^ r : ℚ) / ((n - r) * (n - r + 1)) *
            (n.choose r : ℚ) * ((n - 1).choose r : ℚ) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [← Combinatorics.card_subdiagDelannoyPaths_diag_eq_largeSchroder,
      Combinatorics.card_subdiagDelannoyPaths_eq_sub (by omega : 1 ≤ m + 1) (le_refl (m + 1)),
      Nat.add_sub_cancel]
    have hle := Combinatorics.delannoyNumber_add_one_sub_one_le (by omega : 1 ≤ m + 1)
      (le_refl (m + 1))
    rw [Nat.add_sub_cancel] at hle
    rw [Nat.cast_sub hle, PaperLib.Nat.delannoyNumber_def, PaperLib.Nat.delannoyNumber_def,
      min_self, show min (m + 2) m = m by omega, Finset.sum_range_succ, Nat.choose_self,
      mul_one, mul_one, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat,
      add_sub_right_comm, add_comm _ ((2 : ℚ) ^ (m + 1)), ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r < m + 1 := Finset.mem_range.mp hr
    have h1Q : ((m + 1 : ℚ) - r) * ((m + 1).choose r : ℚ) =
        ((m + 1 : ℚ) * (m.choose r : ℚ)) := by
      have h' := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq m r)
      push_cast [Nat.cast_sub hrm.le] at h'
      linarith
    have h2Q : ((m + 1 : ℚ) - r + 1) * ((m + 2).choose r : ℚ) =
        ((m + 2 : ℚ) * ((m + 1).choose r : ℚ)) := by
      have h' := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq (m + 1) r)
      push_cast [Nat.cast_sub (by omega : r ≤ m + 2)] at h'
      linarith
    have hne1 : (m + 1 : ℚ) - r ≠ 0 := by
      have : (r : ℚ) < m + 1 := by exact_mod_cast hrm
      linarith
    have hne2 : (m + 1 : ℚ) - r + 1 ≠ 0 := by
      have : (r : ℚ) < m + 1 := by exact_mod_cast hrm
      linarith
    have hdiff : ((m + 1).choose r : ℚ) ^ 2 - ((m + 2).choose r : ℚ) * (m.choose r : ℚ) =
        (r : ℚ) / (((m + 1 : ℚ) - r) * ((m + 1 : ℚ) - r + 1)) *
          ((m + 1).choose r : ℚ) * (m.choose r : ℚ) := by
      rw [mul_assoc ((r : ℚ) / _), div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hne1 hne2)]
      linear_combination ((m + 1 : ℚ) - r + 1) * ((m + 1).choose r : ℚ) * h1Q -
        ((m + 1 : ℚ) - r) * (m.choose r : ℚ) * h2Q
    rw [show m + 1 + 1 = m + 2 by omega]
    push_cast
    calc
      (2 : ℚ) ^ r * ((m + 1).choose r : ℚ) * ((m + 1).choose r : ℚ) -
          (2 : ℚ) ^ r * ((m + 2).choose r : ℚ) * (m.choose r : ℚ)
        = (2 : ℚ) ^ r *
            (((m + 1).choose r : ℚ) ^ 2 - ((m + 2).choose r : ℚ) * (m.choose r : ℚ)) := by ring
      _ = (r : ℚ) * (2 : ℚ) ^ r / (((m + 1 : ℚ) - r) * ((m + 1 : ℚ) - r + 1)) *
            ((m + 1).choose r : ℚ) * (m.choose r : ℚ) := by
          rw [hdiff]; ring

private noncomputable def largeSchroderRatSeries : PowerSeries ℚ :=
  PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℚ)

@[simp] private lemma coeff_largeSchroderRatSeries (n : ℕ) :
    PowerSeries.coeff n largeSchroderRatSeries = (largeSchroder n : ℚ) := by
  simp [largeSchroderRatSeries]

open PowerSeries in
private lemma largeSchroderRatSeries_quadratic_eq :
    PowerSeries.X * largeSchroderRatSeries ^ 2 -
      (1 - PowerSeries.X) * largeSchroderRatSeries + 1 = 0 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simp only [map_add, map_one, map_mul, map_pow, PowerSeries.map_X] at h
  change largeSchroderRatSeries =
    1 + PowerSeries.X * largeSchroderRatSeries + PowerSeries.X * largeSchroderRatSeries ^ 2 at h
  linear_combination -h

/-- Three-term P-recurrence for `Nat.largeSchroder` over `ℕ`:
`(n + 3) * S_{n + 2} + n * S_n = 3 * (2 * n + 3) * S_{n + 1}` for all `n : ℕ`. -/
theorem largeSchroder_three_term_recurrence (n : ℕ) :
    (n + 3) * largeSchroder (n + 2) + n * largeSchroder n =
      3 * (2 * n + 3) * largeSchroder (n + 1) := by
  suffices hQ : ((n + 3 : ℚ) * largeSchroder (n + 2) + n * largeSchroder n : ℚ) =
      3 * (2 * n + 3) * largeSchroder (n + 1) by
    exact_mod_cast hQ
  have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have h3C : (3 : PowerSeries ℚ) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
  have h6C : (6 : PowerSeries ℚ) = PowerSeries.C 6 := (map_ofNat PowerSeries.C 6).symm
  let Y : PowerSeries ℚ := 1 - PowerSeries.X - 2 * PowerSeries.X * largeSchroderRatSeries
  have hY2 : Y ^ 2 = 1 - 6 * PowerSeries.X + PowerSeries.X ^ 2 := by
    change (1 - PowerSeries.X - 2 * PowerSeries.X * largeSchroderRatSeries) ^ 2 = _
    linear_combination 4 * PowerSeries.X * largeSchroderRatSeries_quadratic_eq
  have hd : PowerSeries.derivative (Y ^ 2) =
      PowerSeries.derivative (1 - 6 * PowerSeries.X + PowerSeries.X ^ 2) :=
    congrArg PowerSeries.derivative hY2
  have hd_lhs : PowerSeries.derivative (Y ^ 2) = 2 * Y * PowerSeries.derivative Y := by
    rw [PowerSeries.derivative_pow]
    simp only [Nat.cast_ofNat]
    ring
  have hd_rhs : PowerSeries.derivative
      (1 - 6 * (PowerSeries.X : PowerSeries ℚ) + PowerSeries.X ^ 2) =
      2 * ((PowerSeries.X : PowerSeries ℚ) - 3) := by
    rw [h6C, h3C, h2C]
    ext k
    rcases k with _ | _ | k
    · simp [sq]
      norm_num
    · simp [sq]
      norm_num
    · simp [sq]
      ring
  have hYY' : Y * PowerSeries.derivative Y = PowerSeries.X - 3 := by
    have hmul : (2 : PowerSeries ℚ) * (Y * PowerSeries.derivative Y - (PowerSeries.X - 3)) = 0 := by
      linear_combination hd_lhs.symm.trans (hd.trans hd_rhs)
    have h2 : PowerSeries.C (1 / 2 : ℚ) *
        ((2 : PowerSeries ℚ) * (Y * PowerSeries.derivative Y - (PowerSeries.X - 3))) = 0 := by
      rw [hmul, mul_zero]
    rw [← mul_assoc, h2C, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, one_mul] at h2
    exact sub_eq_zero.mp h2
  have hODE : (1 - 6 * PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.derivative Y =
      (PowerSeries.X - 3) * Y := by
    rw [← hY2, sq, mul_assoc, hYY', mul_comm]
  have hcoeff := congrArg (PowerSeries.coeff (n + 2)) hODE
  have hYX : ∀ k, PowerSeries.coeff (k + 2) Y = -2 * (largeSchroder (k + 1) : ℚ) := fun k ↦ by
    have hYeq :
        Y = 1 - PowerSeries.X - PowerSeries.C 2 * (PowerSeries.X * largeSchroderRatSeries) := by
      simp only [Y, ← h2C, mul_assoc]
    rw [hYeq]
    simp only [map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero (k + 1)), PowerSeries.coeff_X,
      ite_eq_right (show k + 2 ≠ 1 by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_largeSchroderRatSeries]
    ring
  have hXmul : ∀ (f : PowerSeries ℚ) k,
      PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := fun f k ↦
    PowerSeries.coeff_succ_X_mul k f
  have hX2mul : ∀ (f : PowerSeries ℚ) k,
      PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff k f := fun f k ↦ by
    rw [sq, mul_assoc, hXmul, hXmul]
  have hLHS : PowerSeries.coeff (n + 2) ((1 - 6 * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.derivative Y) =
      (n + 3 : ℚ) * PowerSeries.coeff (n + 3) Y -
        6 * (n + 2 : ℚ) * PowerSeries.coeff (n + 2) Y +
        (n + 1 : ℚ) * PowerSeries.coeff (n + 1) Y := by
    rw [h6C, add_mul, sub_mul, one_mul, mul_assoc (PowerSeries.C 6), map_add, map_sub,
      PowerSeries.coeff_C_mul, hXmul, hX2mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    push_cast; ring
  have hRHS : PowerSeries.coeff (n + 2) ((PowerSeries.X - 3) * Y) =
      PowerSeries.coeff (n + 1) Y - 3 * PowerSeries.coeff (n + 2) Y := by
    rw [h3C, sub_mul, map_sub, PowerSeries.coeff_C_mul, hXmul]
  rw [hLHS, hRHS, hYX (n + 1), hYX n] at hcoeff
  have hlast : (n : ℚ) * PowerSeries.coeff (n + 1) Y = -2 * (n : ℚ) * (largeSchroder n : ℚ) := by
    cases n with
    | zero => simp
    | succ k => rw [hYX k]; ring
  linarith

/-- Integer subtraction form of the three-term Schröder P-recurrence for all `n : ℕ`:
`(n + 3) * S_{n + 2} = 3 * (2 * n + 3) * S_{n + 1} - n * S_n`. -/
theorem largeSchroder_three_term_recurrence_int (n : ℕ) :
    ((n + 3 : ℤ) * (largeSchroder (n + 2) : ℤ)) =
      3 * (2 * (n : ℤ) + 3) * (largeSchroder (n + 1) : ℤ) -
        (n : ℤ) * (largeSchroder n : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (largeSchroder_three_term_recurrence n)
  push_cast at h
  linarith

end Nat

namespace Matrix

/-! ### Lower-triangular Pascal matrix and matrix factorizations -/

/-- The `n × n` lower-triangular Pascal matrix `P_n` over a semiring `R`, with `(i, j)` entry
`((i : ℕ).choose j : R)`. -/
def pascal (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ ((i : ℕ).choose j : R)

theorem pascal_def (R : Type*) [Semiring R] (n : ℕ) :
    pascal R n = Matrix.of fun (i j : Fin n) ↦ ((i : ℕ).choose j : R) := rfl

@[simp, grind =]
theorem pascal_apply (R : Type*) [Semiring R] {n : ℕ} (i j : Fin n) :
    pascal R n i j = ((i : ℕ).choose j : R) := rfl

theorem pascal_apply_eq_zero_of_lt (R : Type*) [Semiring R] {n : ℕ} {i j : Fin n}
    (h : (i : ℕ) < j) : pascal R n i j = 0 := by
  simp [Nat.choose_eq_zero_of_lt h]

@[grind =]
theorem pascal_diag (R : Type*) [Semiring R] {n : ℕ} (i : Fin n) : pascal R n i i = 1 := by
  simp

@[simp]
theorem pascal_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (pascal R n).map f = pascal S n := by
  ext i j; simp

private lemma sum_fin_choose_mul_choose_eq {n : ℕ} (i j : Fin n) :
    ∑ k : Fin n, ((i : ℕ).choose k : ℕ) * ((j : ℕ).choose k : ℕ) = ((i : ℕ) + j).choose j := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (i : ℕ).choose k * (j : ℕ).choose k) n]
  have hsub : ∑ k ∈ Finset.range n, (i : ℕ).choose k * (j : ℕ).choose k =
      ∑ k ∈ Finset.range ((j : ℕ) + 1), (i : ℕ).choose k * (j : ℕ).choose k := by
    symm
    refine Finset.sum_subset (Finset.range_mono j.isLt) fun k hk hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk hnot
    rw [Nat.choose_eq_zero_of_lt hnot, mul_zero]
  rw [hsub, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (i : ℕ).choose a * (j : ℕ).choose b) (j : ℕ)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hkj]

/-- Symmetric Pascal factorization `P_n * P_nᵀ = Matrix.of (fun i j ↦ ((i + j).choose j : R))`. -/
theorem pascal_mul_transpose (R : Type*) [CommSemiring R] (n : ℕ) :
    pascal R n * (pascal R n)ᵀ = Matrix.of fun (i j : Fin n) ↦ (((i : ℕ) + j).choose j : R) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pascal_apply, Matrix.of_apply]
  have h := congrArg (Nat.cast : ℕ → R) (sum_fin_choose_mul_choose_eq i j)
  push_cast at h
  exact h

/-- Weighted Delannoy matrix factorization
`P_n * diagonal (2 ^ ·) * P_nᵀ = Matrix.of (fun i j ↦ (PaperLib.Nat.delannoyNumber i j : R))`. -/
theorem pascal_mul_diagonal_mul_transpose (R : Type*) [CommSemiring R] (n : ℕ) :
    pascal R n * Matrix.diagonal (fun k : Fin n ↦ (2 : R) ^ (k : ℕ)) * (pascal R n)ᵀ =
      Matrix.of fun (i j : Fin n) ↦ (PaperLib.Nat.delannoyNumber i j : R) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, pascal_apply,
    Matrix.of_apply]
  have hsum : (∑ k : Fin n, ((i : ℕ).choose (k : ℕ) : R) * (2 : R) ^ (k : ℕ) *
      ((j : ℕ).choose (k : ℕ) : R)) =
      ∑ k ∈ Finset.range n,
        ((i : ℕ).choose k : R) * (2 : R) ^ k * ((j : ℕ).choose k : R) :=
    Fin.sum_univ_eq_sum_range
      (fun k ↦ ((i : ℕ).choose k : R) * (2 : R) ^ k * ((j : ℕ).choose k : R)) n
  rw [hsum, PaperLib.Nat.delannoyNumber_def, Nat.cast_sum]
  have hrew : ∑ k ∈ Finset.range (min (i : ℕ) j + 1),
        ((2 ^ k * (i : ℕ).choose k * (j : ℕ).choose k : ℕ) : R) =
      ∑ k ∈ Finset.range (min (i : ℕ) j + 1),
        ((i : ℕ).choose k : R) * (2 : R) ^ k * ((j : ℕ).choose k : R) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [hrew]
  have hle : min (i : ℕ) j + 1 ≤ n := by omega
  symm
  refine Finset.sum_subset (Finset.range_mono hle) fun k hk hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk hnot
  by_cases hki : (i : ℕ) < k
  · simp [Nat.choose_eq_zero_of_lt hki]
  · have hkj : (j : ℕ) < k := by omega
    simp [Nat.choose_eq_zero_of_lt hkj]

end Matrix

/-! ### Non-vacuity and sharpness witnesses -/

namespace Combinatorics

open PaperLib.Combinatorics (DelannoyStep)

/-- Positive and negative subdiagonal path witnesses: `[.north, .east]` is a subdiagonal
rectangular path to `(1, 1)`, whereas `[.east, .north]` is a rectangular path to `(1, 1)` that
crosses above `y = x`. -/
theorem subdiag_path_witnesses :
    [DelannoyStep.north, .east] ∈ subdiagRectPaths 1 1 ∧
      [DelannoyStep.east, .north] ∈ rectPaths 1 1 ∧
      [DelannoyStep.east, .north] ∉ subdiagRectPaths 1 1 := by
  refine ⟨by decide, by decide, by decide⟩

end Combinatorics

namespace Matrix

/-- Non-degenerate `3 × 3` Pascal and Delannoy matrix witnesses over `ℤ`. -/
theorem pascal_matrix_witness_int :
    (pascal ℤ 3 * (pascal ℤ 3)ᵀ) 2 2 = 6 ∧
      (pascal ℤ 3 * diagonal (fun k : Fin 3 ↦ (2 : ℤ) ^ (k : ℕ)) * (pascal ℤ 3)ᵀ) 2 2 = 13 := by
  rw [pascal_mul_transpose, pascal_mul_diagonal_mul_transpose]
  refine ⟨by decide, ?_⟩
  simp [PaperLib.Nat.delannoyNumber_two_two]

end Matrix

end
