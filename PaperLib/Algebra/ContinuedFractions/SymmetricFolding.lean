/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ContinuedFractions.Evaluation

import PaperLib.Algebra.ContinuedFractions.Folding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric Continued-Fraction Folding and Gauss-Fold Zero Collapse

Develops the ring-theoretic matrix factorization, Euler continuant identity, and backward Gauss-fold
evaluation laws governing symmetric continued-fraction folding (`[u; x - ε, x + ε, u^rev]` vs
`[u; x]`) and zero-entry / trailing-unit collapse, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Trailing-unit and Gauss-fold zero collapse**: over any semiring `R`,
   `K(l ++ [c, 1]) = K(l ++ [c + 1])`; over division rings and `ℝ`, `finEvalTail` and `finEvalReal`
   satisfy `[0; l, c, 0, d, r] = [0; l, c + d, r]` and `[l; c, 1] = [l; c + 1]`.
2. **Matrix and continuant folding over commutative rings**: when `ε ^ 2 = 1` in a commutative ring
   `R`, `S(x - ε) * S(x + ε) = [[x^2, x - ε], [x + ε, 1]]`, yielding exact matrix entry formulas for
   `M(u ++ [x - ε, x + ε] ++ u.reverse)` in terms of `M(u ++ [x])` and the folding continuant
   identity `K(u ++ [x - ε, x + ε] ++ u.reverse) = K(u ++ [x]) ^ 2`.
3. **Ordered-field one-step truncation and Folding Lemma**: exact difference formula
   `finEvalTail (u ++ [x]) - finEvalTail u = (-1) ^ u.length / (K(u ++ [x]) * K(u))`, together
   with `finEvalTail_folding`, `finEvalReal_cons_folding`, and `finEvalList_folding` (plus even/odd
   parity specializations) equating `[0; u, x - ε, x + ε, u^rev]` to
   `[0; u, x] + (-1)^|u| * ε / K(u ++ [x])^2` under `0 < b` (`b ∈ u`), `1 ≤ x`, `ε = ±1`, and the
   singleton guard `u = [] → x + ε ≠ 0`.
4. **Witnesses and sharpness counterexamples**: concrete rational folding examples (including
   zero-entry collapses at `x = 1, ε = ±1`) and proofs that both the singleton guard `x + ε ≠ 0`
   at `u = [], x = 1, ε = -1` and the parity sign `(-1) ^ u.length` are sharp.

## Main results

- **Trailing-unit & Gauss-fold collapse**: `GenContFract.continuant_append_collapse`,
  `GenContFract.finEvalTail_append_zero_cons`, `GenContFract.finEvalReal_append_collapse`,
  `GenContFract.finEvalReal_append_zero_cons`.
- **Commutative-ring folding**: `GenContFract.simpStepMatrix_sub_mul_add`,
  `GenContFract.continuantMatrix_folding_zero_zero`,
  `GenContFract.continuantMatrix_folding_one_zero`,
  `GenContFract.continuantMatrix_folding_zero_one`,
  `GenContFract.continuantMatrix_folding_one_one`, `GenContFract.continuant_folding`,
  `GenContFract.continuant_cons_folding`.
- **Truncations & Folding Lemma**: `GenContFract.finEvalTail_eq_div_continuant`,
  `GenContFract.finEvalTail_append_singleton_sub_self`,
  `GenContFract.abs_finEvalTail_append_singleton_sub_self`,
  `GenContFract.finEvalList_append_singleton_sub_self`,
  `GenContFract.abs_finEvalList_append_singleton_sub_self`,
  `GenContFract.finEvalTail_folding`, `GenContFract.finEvalTail_folding_of_even`,
  `GenContFract.finEvalTail_folding_of_odd`, `GenContFract.finEvalReal_cons_folding`,
  `GenContFract.finEvalReal_cons_folding_of_even`, `GenContFract.finEvalReal_cons_folding_of_odd`,
  `GenContFract.finEvalList_folding`, `GenContFract.finEvalList_folding_of_even`,
  `GenContFract.finEvalList_folding_of_odd`.
- **Witnesses & sharpness**: `GenContFract.cf_folding_witness`,
  `GenContFract.not_finEvalTail_folding_singleton_one_neg_one`,
  `GenContFract.not_finEvalTail_folding_odd_without_sign`.

## References

- A. J. van der Poorten and J. Shallit (1992), *Folded continued fractions*, J. Number Theory
  **40** (2), 237–250, `doi:10.1016/0022-314x(92)90042-n`.
- G. Ramharter (1983), *Extremal values of continuants*, Proc. Amer. Math. Soc. **89** (2),
  189–201, `doi:10.1090/s0002-9939-1983-0712621-7`.
- C. D. Olds (1963), *Continued Fractions*, Mathematical Association of America,
  ISBN `978-0-88385-926-1`, `doi:10.5948/upo9780883859261`.
- A. Ya. Khinchin (1963), *Continued Fractions*, University of Chicago Press.
* Jeffrey Shallit, *Runs in Paperfolding Sequences*, arXiv:2412.17930 (2024) (source licensed
  under CC BY 4.0).

## Tags

continued fractions, continuants, folding lemma, Gauss fold, transfer matrix
-/

public section

namespace GenContFract

/-! ### Trailing-Unit and Gauss-Fold Zero Collapse -/

section ZeroCollapseSemiring

variable {R : Type*} [Semiring R]

/-- Trailing-unit continuant collapse over any semiring `R`:
`K(l ++ [c, 1]) = K(l ++ [c + 1])`. -/
theorem continuant_append_collapse (l : List R) (c : R) :
    continuant (l ++ [c, 1]) = continuant (l ++ [c + 1]) := by
  rw [continuant_concat_two, mul_one, ← continuantMatrix_zero_zero,
    continuantMatrix_append, continuantMatrix_singleton,
    ← continuantMatrix_zero_zero (l ++ [c + 1]), continuantMatrix_append,
    continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp only [simpStepMatrix_zero_zero, simpStepMatrix_one_zero, mul_one,
    continuantMatrix_zero_zero]
  rw [left_distrib, mul_one, add_assoc, add_comm (continuantMatrix l 0 1), ← add_assoc]

end ZeroCollapseSemiring

section ZeroCollapseEval

/-- Over any division ring `K` (with totalized inversion `0⁻¹ = 0`), zero-entry collapse preserves
`finEvalTail`: `[0; l, c, 0, d, r] = [0; l, c + d, r]`. -/
theorem finEvalTail_append_zero_cons {K : Type*} [DivisionRing K] (l r : List K) (c d : K) :
    finEvalTail (l ++ [c, 0, d] ++ r) = finEvalTail (l ++ [c + d] ++ r) := by
  rw [List.append_assoc, List.append_assoc, finEvalTail_append l, finEvalTail_append l]
  congr 1
  rw [finEvalTail_append, List.singleton_append, finEvalTail_cons]
  simp only [List.foldr_cons, List.foldr_nil, gaussBranch_eq_inv, zero_add, inv_inv, add_assoc]

/-- Unconditional trailing-unit collapse for `finEvalReal`: `[l; c, 1] = [l; c + 1]`. -/
theorem finEvalReal_append_collapse (l : List ℝ) (c : ℝ) :
    finEvalReal (l ++ [c, 1]) = finEvalReal (l ++ [c + 1]) := by
  cases l with
  | nil => simp [gaussBranch_eq_inv]
  | cons h tl =>
    simp only [List.cons_append, finEvalReal_cons, finEvalTail_append_collapse]

/-- Zero-entry collapse for `finEvalReal`: `[l; c, 0, d, r] = [l; c + d, r]`. -/
theorem finEvalReal_append_zero_cons (l r : List ℝ) (c d : ℝ) :
    finEvalReal (l ++ [c, 0, d] ++ r) = finEvalReal (l ++ [c + d] ++ r) := by
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons_append, finEvalReal_cons, finEvalTail_cons,
      gaussBranch_eq_inv, zero_add, inv_inv, add_assoc]
  | cons h tl =>
    simpa only [List.cons_append, finEvalReal_cons, add_right_inj] using
      finEvalTail_append_zero_cons tl r c d

end ZeroCollapseEval

/-! ### Matrix and Continuant Folding over Commutative Rings -/

section FoldingCommRing

variable {R : Type*} [CommRing R]

/-- When `ε ^ 2 = 1` in a commutative ring `R`, the folding step product simplifies to
`S(x - ε) * S(x + ε) = [[x ^ 2, x - ε], [x + ε, 1]]`. -/
theorem simpStepMatrix_sub_mul_add {x ε : R} (hε : ε ^ 2 = 1) :
    simpStepMatrix (x - ε) * simpStepMatrix (x + ε) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => x ^ 2
        | 0, 1 => x - ε
        | 1, 0 => x + ε
        | 1, 1 => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -hε

private lemma continuantMatrix_folding_entry_aux (u : List R) {x ε : R} (hε : ε ^ 2 = 1) :
    let X := continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse)
    let N := continuantMatrix (u ++ [x])
    X 0 0 = N 0 0 ^ 2 ∧
      X 1 0 = N 0 0 * N 1 0 + (-1 : R) ^ u.length * ε ∧
      X 0 1 = N 0 0 * N 1 0 - (-1 : R) ^ u.length * ε ∧
      X 1 1 = N 1 0 ^ 2 := by
  set M := continuantMatrix u
  set P := simpStepMatrix (x - ε) * simpStepMatrix (x + ε)
  have hX : continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse) = M * P * M.transpose := by
    rw [continuantMatrix_append, continuantMatrix_append, transpose_continuantMatrix,
      show ([x - ε, x + ε] : List R) = [x - ε] ++ [x + ε] from rfl,
      continuantMatrix_append, continuantMatrix_singleton, continuantMatrix_singleton]
  have hN00 : continuantMatrix (u ++ [x]) 0 0 = M 0 0 * x + M 0 1 := by
    rw [continuantMatrix_append, continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two]
    simp [M]
  have hN10 : continuantMatrix (u ++ [x]) 1 0 = M 1 0 * x + M 1 1 := by
    rw [continuantMatrix_append, continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two]
    simp [M]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (-1 : R) ^ u.length := by
    rw [← Matrix.det_fin_two, det_continuantMatrix]
  have hP : P = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => x ^ 2 | 0, 1 => x - ε | 1, 0 => x + ε | 1, 1 => 1 :=
    simpStepMatrix_sub_mul_add hε
  have hP00 : P 0 0 = x ^ 2 := by simp [hP]
  have hP01 : P 0 1 = x - ε := by simp [hP]
  have hP10 : P 1 0 = x + ε := by simp [hP]
  have hP11 : P 1 1 = 1 := by simp [hP]
  dsimp only
  rw [hX, hN00, hN10]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hP00, hP01, hP10, hP11]
  · ring
  · linear_combination ε * hdet
  · linear_combination -ε * hdet
  · ring

/-- Exact `(0, 0)` entry of the folded transfer matrix:
`M(u ++ [x - ε, x + ε] ++ u.reverse) 0 0 = continuant (u ++ [x]) ^ 2`. -/
theorem continuantMatrix_folding_zero_zero (u : List R) {x ε : R} (hε : ε ^ 2 = 1) :
    continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse) 0 0 = continuant (u ++ [x]) ^ 2 := by
  simpa only [continuantMatrix_zero_zero] using (continuantMatrix_folding_entry_aux u hε).1

/-- Exact `(1, 0)` entry of the folded transfer matrix when `ε ^ 2 = 1`. -/
theorem continuantMatrix_folding_one_zero (u : List R) {x ε : R} (hε : ε ^ 2 = 1) :
    continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse) 1 0 =
      continuant (u ++ [x]) * continuantMatrix (u ++ [x]) 1 0 + (-1 : R) ^ u.length * ε := by
  simpa only [continuantMatrix_zero_zero] using (continuantMatrix_folding_entry_aux u hε).2.1

/-- Exact `(0, 1)` entry of the folded transfer matrix when `ε ^ 2 = 1`. -/
theorem continuantMatrix_folding_zero_one (u : List R) {x ε : R} (hε : ε ^ 2 = 1) :
    continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse) 0 1 =
      continuant (u ++ [x]) * continuantMatrix (u ++ [x]) 1 0 - (-1 : R) ^ u.length * ε := by
  simpa only [continuantMatrix_zero_zero] using (continuantMatrix_folding_entry_aux u hε).2.2.1

/-- Exact `(1, 1)` entry of the folded transfer matrix when `ε ^ 2 = 1`. -/
theorem continuantMatrix_folding_one_one (u : List R) {x ε : R} (hε : ε ^ 2 = 1) :
    continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse) 1 1 =
      continuantMatrix (u ++ [x]) 1 0 ^ 2 :=
  (continuantMatrix_folding_entry_aux u hε).2.2.2

/-- **Euler continuant folding identity**: over any commutative ring `R` with `ε ^ 2 = 1`,
`K(u ++ [x - ε, x + ε] ++ u.reverse) = K(u ++ [x]) ^ 2`. -/
theorem continuant_folding (u : List R) {x ε : R} (hε : ε ^ 2 = 1) :
    continuant (u ++ [x - ε, x + ε] ++ u.reverse) = continuant (u ++ [x]) ^ 2 := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_folding_zero_zero u hε]

/-- **Cons-tail Euler continuant folding identity**: over any commutative ring `R` with `ε ^ 2 = 1`,
`K(u ++ [x - ε, x + ε] ++ u.reverse ++ [a]) = K(a :: u ++ [x]) * K(u ++ [x]) - (-1)^|u| * ε`. -/
theorem continuant_cons_folding (a : R) (u : List R) {x ε : R} (hε : ε ^ 2 = 1) :
    continuant (u ++ [x - ε, x + ε] ++ u.reverse ++ [a]) =
      continuant (a :: u ++ [x]) * continuant (u ++ [x]) - (-1 : R) ^ u.length * ε := by
  have h10 := continuantMatrix_folding_one_zero (a :: u) (x := x) hε
  have htail : continuantMatrix ((a :: u) ++ [x - ε, x + ε] ++ (a :: u).reverse) 1 0 =
      continuant (u ++ [x - ε, x + ε] ++ u.reverse ++ [a]) := by
    rw [List.cons_append, List.cons_append, continuantMatrix_one_zero, List.reverse_cons,
      List.append_assoc, List.append_assoc, List.append_assoc]
  have h10' : continuantMatrix ((a :: u) ++ [x]) 1 0 = continuant (u ++ [x]) := by
    rw [List.cons_append, continuantMatrix_one_zero]
  rw [htail, h10', List.length_cons, pow_succ', neg_one_mul] at h10
  rw [h10]
  ring

end FoldingCommRing

/-! ### Prefix Truncation Difference and Ordered-Field Folding Lemma -/

section FoldingOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private lemma mem_append_singleton_pos {u : List K} (hu : ∀ b ∈ u, 0 < b) {x : K} (hx : 0 < x) :
    ∀ b ∈ u ++ [x], 0 < b := fun b hb ↦
  (List.mem_append.mp hb).elim (hu b) fun h ↦ by simpa [List.mem_singleton.mp h] using hx

/-- Expresses `finEvalTail l` as the continuant matrix ratio `M(l)₁,₀ / K(l)` for strictly
positive `l`. -/
theorem finEvalTail_eq_div_continuant {l : List K} (hl : ∀ b ∈ l, 0 < b) :
    finEvalTail l = continuantMatrix l 1 0 / continuant l := by
  have h := add_finEvalTail_eq_div_continuant (0 : K) hl
  rw [zero_add] at h
  rw [h]
  cases l with
  | nil => simp
  | cons a rest => rw [continuantMatrix_one_zero, continuant_cons_cons, zero_mul, zero_add]

/-- Exact one-step truncation difference for `finEvalTail`:
`finEvalTail (u ++ [x]) - finEvalTail u = (-1) ^ u.length / (K(u ++ [x]) * K(u))`. -/
theorem finEvalTail_append_singleton_sub_self {u : List K} (hu : ∀ b ∈ u, 0 < b) {x : K}
    (hx : 0 < x) :
    finEvalTail (u ++ [x]) - finEvalTail u =
      (-1 : K) ^ u.length / (continuant (u ++ [x]) * continuant u) := by
  have hux := mem_append_singleton_pos hu hx
  have hku : 0 < continuant u := continuant_pos_of_pos hu
  have hkux : 0 < continuant (u ++ [x]) := continuant_pos_of_pos hux
  rw [finEvalTail_eq_div_continuant hux, finEvalTail_eq_div_continuant hu,
    div_sub_div _ _ hkux.ne' hku.ne']
  cases u with
  | nil => simp
  | cons a w =>
    have hcas := continuant_mul_sub_mul a w x
    have hk10 : continuantMatrix ((a :: w) ++ [x]) 1 0 = continuant (w ++ [x]) := by
      rw [List.cons_append, continuantMatrix_one_zero]
    rw [hk10, continuantMatrix_one_zero, List.length_cons, pow_succ]
    congr 1
    linear_combination -hcas

/-- Absolute one-step truncation difference for `finEvalTail`:
`|finEvalTail (u ++ [x]) - finEvalTail u| = 1 / (continuant (u ++ [x]) * continuant u)`. -/
theorem abs_finEvalTail_append_singleton_sub_self {u : List K} (hu : ∀ b ∈ u, 0 < b) {x : K}
    (hx : 0 < x) :
    |finEvalTail (u ++ [x]) - finEvalTail u| = 1 / (continuant (u ++ [x]) * continuant u) := by
  have hku : 0 < continuant u := continuant_pos_of_pos hu
  have hkux : 0 < continuant (u ++ [x]) := continuant_pos_of_pos (mem_append_singleton_pos hu hx)
  rw [finEvalTail_append_singleton_sub_self hu hx, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hkux hku)]

private lemma cast_nat_pos {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    ∀ x ∈ l.map (Nat.cast : ℕ → ℝ), (0 : ℝ) < x := fun _ hx ↦ by
  rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
  exact Nat.cast_pos.mpr (hl b hb)

private lemma cast_nat_continuant_real (l : List ℕ) :
    ((continuant l : ℕ) : ℝ) = continuant (l.map (Nat.cast : ℕ → ℝ)) := by
  have h := map_continuant (Nat.castRingHom ℝ) l
  simpa [Function.comp_def] using h

/-- Exact one-step truncation difference for `finEvalList`:
`finEvalList a₀ (u ++ [x]) - finEvalList a₀ u = (-1)^|u| / (K(u ++ [x]) * K(u))`. -/
theorem finEvalList_append_singleton_sub_self (a₀ : ℤ) {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b)
    {x : ℕ} (hx : 1 ≤ x) :
    finEvalList a₀ (u ++ [x]) - finEvalList a₀ u =
      (-1 : ℝ) ^ u.length / (((continuant (u ++ [x]) : ℕ) : ℝ) * ((continuant u : ℕ) : ℝ)) := by
  rw [finEvalList_def, finEvalList_def, add_sub_add_left_eq_sub, List.map_append,
    List.map_singleton, finEvalTail_append_singleton_sub_self (cast_nat_pos hu)
      (Nat.cast_pos.mpr hx), List.length_map, ← List.map_singleton, ← List.map_append,
    cast_nat_continuant_real, cast_nat_continuant_real]

/-- Absolute one-step truncation difference for `finEvalList`:
`|finEvalList a₀ (u ++ [x]) - finEvalList a₀ u| = 1 / (K(u ++ [x]) * K(u))`. -/
theorem abs_finEvalList_append_singleton_sub_self (a₀ : ℤ) {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b)
    {x : ℕ} (hx : 1 ≤ x) :
    |finEvalList a₀ (u ++ [x]) - finEvalList a₀ u| =
      1 / (((continuant (u ++ [x]) : ℕ) : ℝ) * ((continuant u : ℕ) : ℝ)) := by
  rw [finEvalList_def, finEvalList_def, add_sub_add_left_eq_sub, List.map_append,
    List.map_singleton, abs_finEvalTail_append_singleton_sub_self (cast_nat_pos hu)
      (Nat.cast_pos.mpr hx), ← List.map_singleton, ← List.map_append,
    cast_nat_continuant_real, cast_nat_continuant_real]

private lemma folding_pos_eval {l : List K} (hl : ∀ b ∈ l, 0 < b) {u : List K}
    (hu : ∀ b ∈ u, 0 < b) {x ε : K} (hx : 0 < x) (hε : ε ^ 2 = 1)
    (heval : finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) = finEvalTail l)
    (hmat : continuantMatrix l = continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse)) :
    finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) =
      finEvalTail (u ++ [x]) + (-1 : K) ^ u.length * ε / continuant (u ++ [x]) ^ 2 := by
  have hux := mem_append_singleton_pos hu hx
  have hkux_pos : 0 < continuant (u ++ [x]) := continuant_pos_of_pos hux
  have hkux_ne : continuant (u ++ [x]) ≠ 0 := hkux_pos.ne'
  have hkl : continuant l = continuant (u ++ [x]) ^ 2 := by
    rw [← continuantMatrix_zero_zero, hmat, continuantMatrix_folding_zero_zero u hε]
  have hm10 : continuantMatrix l 1 0 =
      continuant (u ++ [x]) * continuantMatrix (u ++ [x]) 1 0 + (-1 : K) ^ u.length * ε := by
    rw [hmat, continuantMatrix_folding_one_zero u hε]
  rw [heval, finEvalTail_eq_div_continuant hl, hkl, hm10, finEvalTail_eq_div_continuant hux]
  field_simp [hkux_ne]

private lemma folding_pos_eval_of_zero_collapse {p q u : List K} (hu : ∀ v ∈ u, 0 < v)
    {a b x ε : K} (hx : 0 < x) (hε : ε ^ 2 = 1) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ v ∈ p, 0 < v) (hq : ∀ v ∈ q, 0 < v)
    (hlist : u ++ [x - ε, x + ε] ++ u.reverse = p ++ [a, 0, b] ++ q) :
    finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) =
      finEvalTail (u ++ [x]) + (-1 : K) ^ u.length * ε / continuant (u ++ [x]) ^ 2 := by
  have hl : ∀ v ∈ p ++ [a + b] ++ q, 0 < v := fun v hv ↦ by
    rcases List.mem_append.mp hv with hv1 | hv2
    · rcases List.mem_append.mp hv1 with hvp | hvm
      · exact hp v hvp
      · rw [List.mem_singleton.mp hvm]
        exact add_pos ha hb
    · exact hq v hv2
  have heval :
      finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) = finEvalTail (p ++ [a + b] ++ q) := by
    rw [hlist]
    exact finEvalTail_append_zero_cons p q a b
  have hmat : continuantMatrix (p ++ [a + b] ++ q) =
      continuantMatrix (u ++ [x - ε, x + ε] ++ u.reverse) := by
    rw [hlist]
    exact (continuantMatrix_append_zero_collapse p q a b).symm
  exact folding_pos_eval hl hu hx hε heval hmat

/-- **Continued-Fraction Folding Lemma** (`finEvalTail`): over any strictly ordered field `K`,
if `0 < b` for all `b ∈ u`, `1 ≤ x`, `ε = 1 ∨ ε = -1`, and `u = [] → x + ε ≠ 0`, then
`[0; u, x - ε, x + ε, u^rev] = [0; u, x] + (-1)^|u| * ε / K(u ++ [x])^2`. -/
theorem finEvalTail_folding {u : List K} (hu : ∀ b ∈ u, 0 < b) {x ε : K} (hx : 1 ≤ x)
    (hε : ε = 1 ∨ ε = -1) (hne : u = [] → x + ε ≠ 0) :
    finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) =
      finEvalTail (u ++ [x]) + (-1 : K) ^ u.length * ε / continuant (u ++ [x]) ^ 2 := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hu_rev : ∀ b ∈ u.reverse, 0 < b := fun b hb ↦ hu b (List.mem_reverse.mp hb)
  -- Step 1: Interior case `x > 1`, where all partial quotients are strictly positive.
  rcases lt_or_eq_of_le hx with hgt | rfl
  · have hm : 0 < x - ε ∧ 0 < x + ε := by
      rcases hε with rfl | rfl <;> constructor <;> linarith
    have hl : ∀ b ∈ u ++ [x - ε, x + ε] ++ u.reverse, 0 < b := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb1 | hb2
      · rcases List.mem_append.mp hb1 with hbu | hbm
        · exact hu b hbu
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
          rcases hbm with rfl | rfl <;> first | exact hm.1 | exact hm.2
      · exact hu_rev b hb2
    exact folding_pos_eval hl hu hxpos hε2 rfl rfl
  -- Step 2: Boundary case `x = 1`, `u = []`, where the guard forces `ε = 1`.
  · rcases u.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
    · have hε1 : ε = 1 := by
        rcases hε with rfl | rfl
        · rfl
        · exact absurd (by ring) (hne rfl)
      subst hε1
      simp only [List.nil_append, List.reverse_nil, List.append_nil, sub_self, List.length_nil,
        pow_zero, one_mul, continuant_singleton, one_pow, div_one]
      rw [finEvalTail_cons, finEvalTail_cons, finEvalTail_nil, gaussBranch_eq_inv,
        gaussBranch_eq_inv, finEvalTail_cons, finEvalTail_nil, gaussBranch_eq_inv]
      norm_num
    -- Step 3: Boundary case `x = 1`, `u = w ++ [c]`, resolved via zero-entry collapse.
    · rw [List.concat_eq_append] at hu hu_rev ⊢
      have hw : ∀ b ∈ w, 0 < b := fun b hb ↦ hu b (List.mem_append_left _ hb)
      have hc : 0 < c := hu c (List.mem_append_right _ List.mem_cons_self)
      have hwr : ∀ b ∈ w.reverse, 0 < b := fun b hb ↦ hw b (List.mem_reverse.mp hb)
      have hrev : (w ++ [c]).reverse = c :: w.reverse := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rcases hε with rfl | rfl
      · have hcr_pos : ∀ b ∈ c :: w.reverse, 0 < b := fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hbw
          · exact hc
          · exact hwr b hbw
        refine folding_pos_eval_of_zero_collapse (a := c) (b := 1 + 1) hu hxpos hε2 hc
          (by positivity) hw hcr_pos ?_
        rw [sub_self, hrev]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · refine folding_pos_eval_of_zero_collapse (a := 1 - -1) (b := c) hu hxpos hε2
          (by linarith) hc hu hwr ?_
        rw [add_neg_cancel, hrev]
        simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Even-prefix specialization of `finEvalTail_folding` (`(-1) ^ u.length = 1`). -/
theorem finEvalTail_folding_of_even {u : List K} (hu : ∀ b ∈ u, 0 < b) (he : Even u.length)
    {x ε : K} (hx : 1 ≤ x) (hε : ε = 1 ∨ ε = -1) (hne : u = [] → x + ε ≠ 0) :
    finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) =
      finEvalTail (u ++ [x]) + ε / continuant (u ++ [x]) ^ 2 := by
  rw [finEvalTail_folding hu hx hε hne, he.neg_one_pow, one_mul]

/-- Odd-prefix specialization of `finEvalTail_folding` (`(-1) ^ u.length = -1`, automatically
ruling out `u = []`). -/
theorem finEvalTail_folding_of_odd {u : List K} (hu : ∀ b ∈ u, 0 < b) (ho : Odd u.length)
    {x ε : K} (hx : 1 ≤ x) (hε : ε = 1 ∨ ε = -1) :
    finEvalTail (u ++ [x - ε, x + ε] ++ u.reverse) =
      finEvalTail (u ++ [x]) - ε / continuant (u ++ [x]) ^ 2 := by
  have hne : u ≠ [] := by rintro rfl; simp at ho
  rw [finEvalTail_folding hu hx hε (fun h ↦ absurd h hne), ho.neg_one_pow, neg_one_mul, neg_div,
    ← sub_eq_add_neg]

end FoldingOrderedField

section FoldingRealAndList

/-- Real continued-fraction folding identity for `finEvalReal (h :: _)`. -/
theorem finEvalReal_cons_folding (h : ℝ) {u : List ℝ} (hu : ∀ b ∈ u, 0 < b) {x ε : ℝ}
    (hx : 1 ≤ x) (hε : ε = 1 ∨ ε = -1) (hne : u = [] → x + ε ≠ 0) :
    finEvalReal (h :: (u ++ [x - ε, x + ε] ++ u.reverse)) =
      finEvalReal (h :: (u ++ [x])) + (-1 : ℝ) ^ u.length * ε / continuant (u ++ [x]) ^ 2 := by
  simp only [finEvalReal_cons, add_assoc]
  rw [finEvalTail_folding hu hx hε hne]

/-- Even-prefix specialization of `finEvalReal_cons_folding`. -/
theorem finEvalReal_cons_folding_of_even (h : ℝ) {u : List ℝ} (hu : ∀ b ∈ u, 0 < b)
    (he : Even u.length) {x ε : ℝ} (hx : 1 ≤ x) (hε : ε = 1 ∨ ε = -1)
    (hne : u = [] → x + ε ≠ 0) :
    finEvalReal (h :: (u ++ [x - ε, x + ε] ++ u.reverse)) =
      finEvalReal (h :: (u ++ [x])) + ε / continuant (u ++ [x]) ^ 2 := by
  simp only [finEvalReal_cons, add_assoc]
  rw [finEvalTail_folding_of_even hu he hx hε hne]

/-- Odd-prefix specialization of `finEvalReal_cons_folding`. -/
theorem finEvalReal_cons_folding_of_odd (h : ℝ) {u : List ℝ} (hu : ∀ b ∈ u, 0 < b)
    (ho : Odd u.length) {x ε : ℝ} (hx : 1 ≤ x) (hε : ε = 1 ∨ ε = -1) :
    finEvalReal (h :: (u ++ [x - ε, x + ε] ++ u.reverse)) =
      finEvalReal (h :: (u ++ [x])) - ε / continuant (u ++ [x]) ^ 2 := by
  simp only [finEvalReal_cons]
  rw [finEvalTail_folding_of_odd hu ho hx hε]
  ring

private lemma finEvalList_folding_aux {u : List ℕ} {x : ℕ} (hx : 1 ≤ x)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ((u ++ [((x : ℤ) - ε).toNat, ((x : ℤ) + ε).toNat] ++ u.reverse).map
        (Nat.cast : ℕ → ℝ)) =
      u.map (Nat.cast : ℕ → ℝ) ++ [(x : ℝ) - (ε : ℝ), (x : ℝ) + (ε : ℝ)] ++
        (u.map (Nat.cast : ℕ → ℝ)).reverse := by
  have hm : 0 ≤ (x : ℤ) - ε := by rcases hε with rfl | rfl <;> omega
  have hp : 0 ≤ (x : ℤ) + ε := by rcases hε with rfl | rfl <;> omega
  have h1 : ((((x : ℤ) - ε).toNat : ℕ) : ℝ) = (x : ℝ) - (ε : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm, Int.cast_sub, Int.cast_natCast]
  have h2 : ((((x : ℤ) + ε).toNat : ℕ) : ℝ) = (x : ℝ) + (ε : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp, Int.cast_add, Int.cast_natCast]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse, h1, h2]

/-- Integer-list folding identity for `finEvalList`: for `u : List ℕ` (`1 ≤ b`), `1 ≤ x`,
`ε ∈ {-1, 1}`, and `u = [] → (x : ℤ) + ε ≠ 0`,
`finEvalList a₀ (u ++ [x - ε, x + ε] ++ u.reverse)` equals
`finEvalList a₀ (u ++ [x]) + (-1)^|u| * ε / K(u ++ [x])^2`. -/
theorem finEvalList_folding (a₀ : ℤ) {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b) {x : ℕ} (hx : 1 ≤ x)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hne : u = [] → (x : ℤ) + ε ≠ 0) :
    finEvalList a₀ (u ++ [((x : ℤ) - ε).toNat, ((x : ℤ) + ε).toNat] ++ u.reverse) =
      finEvalList a₀ (u ++ [x]) +
        (-1 : ℝ) ^ u.length * (ε : ℝ) / ((continuant (u ++ [x]) : ℕ) : ℝ) ^ 2 := by
  have hu' := cast_nat_pos hu
  have hx' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hε' : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with rfl | rfl <;> simp
  have hne' : u.map (Nat.cast : ℕ → ℝ) = [] → (x : ℝ) + (ε : ℝ) ≠ 0 := fun h ↦
    mod_cast hne (List.map_eq_nil_iff.mp h)
  have hk : continuant (u.map (Nat.cast : ℕ → ℝ) ++ [(x : ℝ)]) =
      ((continuant (u ++ [x]) : ℕ) : ℝ) := by
    rw [cast_nat_continuant_real, List.map_append, List.map_singleton]
  rw [finEvalList_def, finEvalList_def, finEvalList_folding_aux hx hε, add_assoc,
    finEvalTail_folding hu' hx' hε' hne', List.length_map, hk, List.map_append, List.map_singleton]

/-- Even-prefix specialization of `finEvalList_folding`. -/
theorem finEvalList_folding_of_even (a₀ : ℤ) {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b) (he : Even u.length)
    {x : ℕ} (hx : 1 ≤ x) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hne : u = [] → (x : ℤ) + ε ≠ 0) :
    finEvalList a₀ (u ++ [((x : ℤ) - ε).toNat, ((x : ℤ) + ε).toNat] ++ u.reverse) =
      finEvalList a₀ (u ++ [x]) + (ε : ℝ) / ((continuant (u ++ [x]) : ℕ) : ℝ) ^ 2 := by
  rw [finEvalList_folding a₀ hu hx hε hne, he.neg_one_pow, one_mul]

/-- Odd-prefix specialization of `finEvalList_folding`. -/
theorem finEvalList_folding_of_odd (a₀ : ℤ) {u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b) (ho : Odd u.length)
    {x : ℕ} (hx : 1 ≤ x) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    finEvalList a₀ (u ++ [((x : ℤ) - ε).toNat, ((x : ℤ) + ε).toNat] ++ u.reverse) =
      finEvalList a₀ (u ++ [x]) - (ε : ℝ) / ((continuant (u ++ [x]) : ℕ) : ℝ) ^ 2 := by
  have hne : u ≠ [] := by rintro rfl; simp at ho
  rw [finEvalList_folding a₀ hu hx hε (fun h ↦ absurd h hne), ho.neg_one_pow, neg_one_mul, neg_div,
    ← sub_eq_add_neg]

end FoldingRealAndList

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete rational folding witnesses:
`[0; 1, 2, 2, 4, 3] = [0; 1, 2, 3] + 1 / 100 = 71 / 100` (the trailing-unit collapse of
`[0; 1, 2, 2, 4, 2, 1]`), and boundary collapses at `x = 1` (`ε = 1` gives
`[0; 1, 4, 3] = 13 / 16` and `ε = -1` gives `[0; 1, 2, 5] = 11 / 16`). -/
theorem cf_folding_witness :
    finEvalList 0 [1, 2, 2, 4, 3] = finEvalList 0 [1, 2, 3] + 1 / 100 ∧
      finEvalList 0 [1, 4, 3] = finEvalList 0 [1, 2, 1] + 1 / 16 ∧
      finEvalList 0 [1, 2, 5] = finEvalList 0 [1, 2, 1] - 1 / 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [finEvalList_cons, finEvalList_nil]

/-- **Sharpness of the singleton guard `u = [] → x + ε ≠ 0`**: for `u = []`, `x = 1`, `ε = -1`,
`finEvalTail [2, 0] = 1 / 2 ≠ 0 = finEvalTail [1] + (-1) / K([1]) ^ 2`. -/
theorem not_finEvalTail_folding_singleton_one_neg_one :
    finEvalTail ([1 - (-1), 1 + (-1)] : List ℝ) ≠
      finEvalTail ([1] : List ℝ) + (-1 : ℝ) ^ ([] : List ℝ).length * (-1) /
        continuant ([1] : List ℝ) ^ 2 := by
  norm_num [finEvalTail_cons, finEvalTail_nil, gaussBranch_eq_inv]

/-- **Sharpness of the parity sign `(-1) ^ u.length`**: for odd-length `u = [2]`, `x = 2`,
`ε = 1`, `[0; 2, 1, 3, 2] = 9 / 25 = 2 / 5 - 1 / 25 ≠ 2 / 5 + 1 / 25`. -/
theorem not_finEvalTail_folding_odd_without_sign :
    finEvalTail ([2] ++ [2 - 1, 2 + 1] ++ [2] : List ℝ) ≠
      finEvalTail ([2, 2] : List ℝ) + 1 / continuant ([2, 2] : List ℝ) ^ 2 := by
  norm_num [finEvalTail_cons, finEvalTail_nil, gaussBranch_eq_inv, continuant_cons_cons,
    continuant_singleton, continuant_nil]

end Witnesses

end GenContFract
