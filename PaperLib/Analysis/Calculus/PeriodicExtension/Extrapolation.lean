/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Group.ForwardDiff

/-!
# Equidistant Polynomial Extrapolation and Lagrange Stencils

Algebraic theory of equidistant polynomial extrapolation of order `d` over commutative rings,
purely recursive left- and right-extrapolation tables, and equidistant Lagrange interpolation
stencils over characteristic-zero fields.

## Main declarations

* `PaperLib.PeriodicExtension.extrapWeight`, `PaperLib.PeriodicExtension.sum_extrapWeight_eq_one`:
  alternating binomial extrapolation weights `(-1) ^ (j - 1) * d.choose j` summing to `1` for
  `0 < d`.
* `PaperLib.PeriodicExtension.equidistantNode`: equidistant grid nodes
  `a + ((k - 1 : ℤ) : R) * h`.
* `PaperLib.PeriodicExtension.eval_left_eq_sum_extrapWeight`,
  `PaperLib.PeriodicExtension.eval_right_eq_sum_extrapWeight`: exact one-step left and right
  equidistant extrapolation for polynomials of degree `< d` over any commutative ring.
* `PaperLib.PeriodicExtension.eval_X_pow_sub_left_extrap`,
  `PaperLib.PeriodicExtension.eval_X_pow_sub_right_extrap`: exact degree-`d` extrapolation
  remainders `(-1) ^ d * d! * h ^ d` and `d! * h ^ d`.
* `PaperLib.PeriodicExtension.eval_equidistantNode_left`,
  `PaperLib.PeriodicExtension.eval_equidistantNode_right`,
  `PaperLib.PeriodicExtension.eval_equidistantNode_add_right`: shifted-stencil polynomial
  recurrences on equidistant grids.
* `PaperLib.PeriodicExtension.leftExtrapTable`, `PaperLib.PeriodicExtension.rightExtrapTable`,
  `PaperLib.PeriodicExtension.leftExtrapTable_eq_eval`,
  `PaperLib.PeriodicExtension.rightExtrapTable_eq_eval`: recursively generated left- and
  right-extrapolation sequences and their exact agreement with polynomial evaluation.
* `PaperLib.PeriodicExtension.equidistantLagrange`,
  `PaperLib.PeriodicExtension.injOn_equidistantNode_fin`,
  `PaperLib.PeriodicExtension.degree_equidistantLagrange_lt`,
  `PaperLib.PeriodicExtension.eval_equidistantLagrange`,
  `PaperLib.PeriodicExtension.eq_equidistantLagrange_of_eval_eq`,
  `PaperLib.PeriodicExtension.eval_equidistantLagrange_left`,
  `PaperLib.PeriodicExtension.eval_equidistantLagrange_right`,
  `PaperLib.PeriodicExtension.leftExtrapTable_eq_eval_equidistantLagrange`,
  `PaperLib.PeriodicExtension.rightExtrapTable_eq_eval_equidistantLagrange`: equidistant Lagrange
  interpolants and their one-step and recursive extrapolation identities.
-/

public section

open scoped fwdDiff

namespace PaperLib.PeriodicExtension

/-! ### 1. Extrapolation Weights and Equidistant Nodes -/

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M]
    (d : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (d + 1), f k = f 0 + ∑ j ∈ Finset.Icc 1 d, f j :=
  Finset.sum_range_eq_add_Ico f (Nat.succ_pos d)

section ExtrapWeights

variable (R : Type*) [Ring R]

/-- The `j`-th polynomial extrapolation weight of order `d`, given by
`(-1 : R) ^ (j - 1) * (d.choose j : R)`. -/
def extrapWeight (d j : ℕ) : R :=
  (-1 : R) ^ (j - 1) * (d.choose j : R)

lemma extrapWeight_def (d j : ℕ) :
    extrapWeight R d j = (-1 : R) ^ (j - 1) * (d.choose j : R) := by
  rw [extrapWeight]

@[simp, grind =]
lemma extrapWeight_succ (d j : ℕ) :
    extrapWeight R d (j + 1) = (-1 : R) ^ j * (d.choose (j + 1) : R) := by
  rw [extrapWeight, Nat.add_sub_cancel]

@[grind =]
lemma extrapWeight_one (d : ℕ) :
    extrapWeight R d 1 = (d : R) := by
  simp

@[simp, grind =]
lemma extrapWeight_self (d : ℕ) :
    extrapWeight R d d = (-1 : R) ^ (d - 1) := by
  simp [extrapWeight]

lemma extrapWeight_eq_zero_of_lt {d j : ℕ} (h : d < j) :
    extrapWeight R d j = 0 := by
  simp [extrapWeight, Nat.choose_eq_zero_of_lt h]

/-- For every positive order `d`, the extrapolation weights over `Finset.Icc 1 d` sum to `1`. -/
theorem sum_extrapWeight_eq_one {d : ℕ} (hd : 0 < d) :
    ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j = 1 := by
  have hbinom : ((-1 : R) + 1) ^ d = 0 := by
    rw [neg_add_cancel, zero_pow hd.ne']
  rw [(Commute.one_right (-1 : R)).add_pow] at hbinom
  simp only [one_pow, mul_one] at hbinom
  rw [sum_range_succ_eq_zero_add_Icc] at hbinom
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbinom
  have hsum :
      ∑ j ∈ Finset.Icc 1 d, (-1 : R) ^ j * (d.choose j : R) =
        - ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [extrapWeight_def, ← neg_mul, ← neg_one_mul ((-1 : R) ^ (j - 1)), ← pow_succ',
      Nat.sub_add_cancel hj1]
  rw [hsum, ← sub_eq_add_neg, sub_eq_zero] at hbinom
  exact hbinom.symm

end ExtrapWeights

section EquidistantNodes

variable {R : Type*} [Ring R]

/-- The `k`-th node of an equidistant grid with base node `a` (at index `k = 1`) and step `h`,
given by `a + ((k - 1 : ℤ) : R) * h`. -/
def equidistantNode (a h : R) (k : ℤ) : R :=
  a + ((k - 1 : ℤ) : R) * h

lemma equidistantNode_def (a h : R) :
    equidistantNode a h = fun k : ℤ ↦ a + ((k - 1 : ℤ) : R) * h := by
  funext k
  rw [equidistantNode]

@[simp, grind =]
lemma equidistantNode_apply (a h : R) (k : ℤ) :
    equidistantNode a h k = a + ((k : R) - 1) * h := by
  simp [equidistantNode]

lemma equidistantNode_one (a h : R) :
    equidistantNode a h 1 = a := by
  simp

lemma equidistantNode_add (a h : R) (k m : ℤ) :
    equidistantNode a h (k + m) = equidistantNode a h k + (m : R) * h := by
  simp only [equidistantNode_apply, Int.cast_add, add_sub_right_comm, add_mul, add_assoc]

lemma equidistantNode_sub (a h : R) (k m : ℤ) :
    equidistantNode a h (k - m) = equidistantNode a h k - (m : R) * h := by
  simp only [equidistantNode_apply, Int.cast_sub, sub_right_comm, sub_mul, add_sub_assoc]

end EquidistantNodes

/-! ### 2. Equidistant Polynomial Extrapolation and Remainder Identities -/

section PolynomialExtrapolation

variable {R : Type*} [CommRing R]

private lemma neg_one_pow_mul_fwdDiff_iter_eq_sub_extrapWeight
    (d : ℕ) (f : R → R) (z₀ h : R) :
    (-1 : R) ^ d * Δ_[h]^[d] f z₀ =
      f z₀ - ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * f (z₀ + (j : R) * h) := by
  rw [TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum,
    sum_range_succ_eq_zero_add_Icc]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, zero_smul, add_zero]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [extrapWeight_def, nsmul_eq_mul, ← neg_mul, ← neg_mul,
    ← neg_one_mul ((-1 : R) ^ (j - 1)), ← pow_succ', Nat.sub_add_cancel hj1]

private lemma fwdDiff_iter_eval_comp_eq (d : ℕ) (p : Polynomial R) (z₀ h : R) :
    Δ_[h]^[d] p.eval z₀ =
      Δ_[1]^[d] (p.comp (Polynomial.C z₀ + Polynomial.C h * Polynomial.X)).eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, zero_add, nsmul_eq_mul, mul_one, mul_comm h]

/-- **Left equidistant polynomial extrapolation.** Over any commutative ring `R`, a polynomial `p`
of degree strictly less than `d` evaluated at `z₀` equals the `extrapWeight`-weighted combination
of its values at the `d` equidistant nodes `z₀ + j * h` (`1 ≤ j ≤ d`). -/
theorem eval_left_eq_sum_extrapWeight {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    (z₀ h : R) :
    p.eval z₀ = ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * p.eval (z₀ + (j : R) * h) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hnat : p.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
    set q : Polynomial R := p.comp (Polynomial.C z₀ + Polynomial.C h * Polynomial.X)
    have hlin : (Polynomial.C z₀ + Polynomial.C h * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le (R := R))
    have hq : q.natDegree < d :=
      lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin))
        (by simpa using hnat)
    have hzero : Δ_[h]^[d] p.eval z₀ = 0 := by
      rw [fwdDiff_iter_eval_comp_eq, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hq]
      rfl
    have hrel := neg_one_pow_mul_fwdDiff_iter_eq_sub_extrapWeight d p.eval z₀ h
    rw [hzero, mul_zero] at hrel
    exact (sub_eq_zero.mp hrel.symm)

/-- **Right equidistant polynomial extrapolation.** Over any commutative ring `R`, a polynomial `p`
of degree strictly less than `d` evaluated at `z₀ + (d + 1) * h` equals the `extrapWeight`
weighted combination of its values at `z₀ + (d + 1 - j) * h` (`1 ≤ j ≤ d`). -/
theorem eval_right_eq_sum_extrapWeight {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    (z₀ h : R) :
    p.eval (z₀ + ((d + 1 : ℕ) : R) * h) =
      ∑ j ∈ Finset.Icc 1 d,
        extrapWeight R d j * p.eval (z₀ + ((d + 1 - j : ℕ) : R) * h) := by
  rw [eval_left_eq_sum_extrapWeight hp (z₀ + ((d + 1 : ℕ) : R) * h) (-h)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ d + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2
  congr 2
  rw [Nat.cast_sub hjle]
  ring

/-- **Exact degree-`d` left extrapolation remainder.** For `X ^ d`, the discrepancy between `z₀`
and order-`d` left extrapolation from `z₀ + j * h` (`1 ≤ j ≤ d`) equals
`(-1) ^ d * d! * h ^ d`. -/
theorem eval_X_pow_sub_left_extrap (d : ℕ) (z₀ h : R) :
    (Polynomial.X ^ d : Polynomial R).eval z₀ -
        ∑ j ∈ Finset.Icc 1 d,
          extrapWeight R d j * (Polynomial.X ^ d : Polynomial R).eval (z₀ + (j : R) * h) =
      (-1 : R) ^ d * (d.factorial : R) * h ^ d := by
  have hrel := neg_one_pow_mul_fwdDiff_iter_eq_sub_extrapWeight d (fun y : R ↦ y ^ d) z₀ h
  have hpow : Δ_[h]^[d] (fun y : R ↦ y ^ d) z₀ = (d.factorial : R) * h ^ d := by
    rw [TauCeti.fwdDiff_iter_pow_eq_sum]
    rw [Finset.sum_eq_single d]
    · simp only [tsub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.stirlingSecond_self]
      ring
    · intro l hl hld
      have hlt : l < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hld
      simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
    · intro hd
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hrel, hpow, mul_assoc]

/-- **Exact degree-`d` right extrapolation remainder.** For the monomial `X ^ d`, the discrepancy
between evaluation at `z₀ + (d + 1) * h` and order-`d` right extrapolation from
`z₀ + (d + 1 - j) * h` (`1 ≤ j ≤ d`) is exact and equal to `d! * h ^ d`. -/
theorem eval_X_pow_sub_right_extrap (d : ℕ) (z₀ h : R) :
    (Polynomial.X ^ d : Polynomial R).eval (z₀ + ((d + 1 : ℕ) : R) * h) -
        ∑ j ∈ Finset.Icc 1 d,
          extrapWeight R d j *
            (Polynomial.X ^ d : Polynomial R).eval (z₀ + ((d + 1 - j : ℕ) : R) * h) =
      (d.factorial : R) * h ^ d := by
  have hleft := eval_X_pow_sub_left_extrap d (z₀ + ((d + 1 : ℕ) : R) * h) (-h)
  have hsum :
      ∑ j ∈ Finset.Icc 1 d,
        extrapWeight R d j *
          (Polynomial.X ^ d : Polynomial R).eval (z₀ + ((d + 1 : ℕ) : R) * h + (j : R) * (-h)) =
      ∑ j ∈ Finset.Icc 1 d,
        extrapWeight R d j *
          (Polynomial.X ^ d : Polynomial R).eval (z₀ + ((d + 1 - j : ℕ) : R) * h) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ d + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2
    congr 2
    rw [Nat.cast_sub hjle]
    ring
  rw [hsum] at hleft
  rw [hleft, neg_eq_neg_one_mul h, mul_pow]
  calc
    (-1 : R) ^ d * (d.factorial : R) * ((-1 : R) ^ d * h ^ d)
      = ((-1 : R) * (-1 : R)) ^ d * (d.factorial : R) * h ^ d := by rw [mul_pow]; ring
    _ = (d.factorial : R) * h ^ d := by simp

/-- Forward shifted-stencil polynomial recurrence at any integer grid index `k`. -/
theorem eval_equidistantNode_forward {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    (a h : R) (k : ℤ) :
    p.eval (equidistantNode a h k) =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * p.eval (equidistantNode a h (k + j)) := by
  rw [eval_left_eq_sum_extrapWeight hp (equidistantNode a h k) h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [equidistantNode_add, Int.cast_natCast]

/-- Backward shifted-stencil polynomial recurrence at any integer grid index `k`. -/
theorem eval_equidistantNode_backward {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    (a h : R) (k : ℤ) :
    p.eval (equidistantNode a h k) =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * p.eval (equidistantNode a h (k - j)) := by
  rw [eval_left_eq_sum_extrapWeight hp (equidistantNode a h k) (-h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [equidistantNode_sub, Int.cast_natCast, mul_neg, sub_eq_add_neg]

/-- Left shifted-stencil recurrence for polynomials of degree `< d` at index `1 - m`. -/
theorem eval_equidistantNode_left {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    (a h : R) (m : ℤ) :
    p.eval (equidistantNode a h (1 - m)) =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * p.eval (equidistantNode a h (1 - m + j)) :=
  eval_equidistantNode_forward hp a h (1 - m)

/-- Right shifted-stencil recurrence for polynomials of degree `< d` at index `d + m`. -/
theorem eval_equidistantNode_right {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    (a h : R) (m : ℤ) :
    p.eval (equidistantNode a h (d + m)) =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * p.eval (equidistantNode a h (d + m - j)) :=
  eval_equidistantNode_backward hp a h (d + m)

/-- General right shifted-stencil recurrence for polynomials of degree `< d` at index `N + m`. -/
theorem eval_equidistantNode_add_right {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    (a h : R) (N m : ℤ) :
    p.eval (equidistantNode a h (N + m)) =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * p.eval (equidistantNode a h (N + m - j)) :=
  eval_equidistantNode_backward hp a h (N + m)

end PolynomialExtrapolation

/-! ### 3. Purely Recursive Extrapolation Tables -/

section RecursiveTables

variable (R : Type*) [Ring R]

/-- Left-extrapolated grid sequence of order `d` generated from `g : ℤ → R`. For `1 ≤ k`, it
agrees with `g k`; for `k < 1`, it is defined recursively by the order-`d` left extrapolation
formula. -/
def leftExtrapTable (d : ℕ) (g : ℤ → R) (k : ℤ) : R :=
  if 1 ≤ k then
    g k
  else
    ∑ j ∈ (Finset.Icc 1 d).attach,
      extrapWeight R d j.val * leftExtrapTable d g (k + j.val)
termination_by (1 - k).toNat
decreasing_by
  have hj : 1 ≤ j.val := (Finset.mem_Icc.mp j.property).1
  omega

lemma leftExtrapTable_def (d : ℕ) (g : ℤ → R) (k : ℤ) :
    leftExtrapTable R d g k =
      if 1 ≤ k then g k
      else ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * leftExtrapTable R d g (k + j) := by
  rw [leftExtrapTable]
  split_ifs
  · rfl
  · exact Finset.sum_attach (Finset.Icc 1 d)
      (fun j ↦ extrapWeight R d j * leftExtrapTable R d g (k + j))

@[simp, grind =]
lemma leftExtrapTable_of_one_le (d : ℕ) (g : ℤ → R) {k : ℤ} (hk : 1 ≤ k) :
    leftExtrapTable R d g k = g k := by
  rw [leftExtrapTable_def]
  simp [hk]

lemma leftExtrapTable_of_lt_one (d : ℕ) (g : ℤ → R) {k : ℤ} (hk : k < 1) :
    leftExtrapTable R d g k =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * leftExtrapTable R d g (k + j) := by
  rw [leftExtrapTable_def]
  simp [not_le.mpr hk]

lemma leftExtrapTable_sub (d : ℕ) (g : ℤ → R) {q : ℕ} (hq : 1 ≤ q) :
    leftExtrapTable R d g (1 - q) =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * leftExtrapTable R d g (1 + j - q) := by
  rw [leftExtrapTable_of_lt_one R d g (by omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  omega

/-- Right-extrapolated grid sequence of order `d` beyond threshold `N` generated from `g`.
For `k ≤ N`, it agrees with `g k`; for `N < k`, it is defined recursively by the order-`d` right
extrapolation formula. -/
def rightExtrapTable (d : ℕ) (N : ℤ) (g : ℤ → R) (k : ℤ) : R :=
  if k ≤ N then
    g k
  else
    ∑ j ∈ (Finset.Icc 1 d).attach,
      extrapWeight R d j.val * rightExtrapTable d N g (k - j.val)
termination_by (k - N).toNat
decreasing_by
  have hj : 1 ≤ j.val := (Finset.mem_Icc.mp j.property).1
  omega

lemma rightExtrapTable_def (d : ℕ) (N : ℤ) (g : ℤ → R) (k : ℤ) :
    rightExtrapTable R d N g k =
      if k ≤ N then g k
      else ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * rightExtrapTable R d N g (k - j) := by
  rw [rightExtrapTable]
  split_ifs
  · rfl
  · exact Finset.sum_attach (Finset.Icc 1 d)
      (fun j ↦ extrapWeight R d j * rightExtrapTable R d N g (k - j))

@[simp, grind =]
lemma rightExtrapTable_of_le (d : ℕ) (N : ℤ) (g : ℤ → R) {k : ℤ} (hk : k ≤ N) :
    rightExtrapTable R d N g k = g k := by
  rw [rightExtrapTable_def]
  simp [hk]

lemma rightExtrapTable_of_gt (d : ℕ) (N : ℤ) (g : ℤ → R) {k : ℤ} (hk : N < k) :
    rightExtrapTable R d N g k =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * rightExtrapTable R d N g (k - j) := by
  rw [rightExtrapTable_def]
  simp [not_le.mpr hk]

lemma rightExtrapTable_add (d : ℕ) (N : ℤ) (g : ℤ → R) {q : ℕ} (hq : 1 ≤ q) :
    rightExtrapTable R d N g (N + q) =
      ∑ j ∈ Finset.Icc 1 d, extrapWeight R d j * rightExtrapTable R d N g (N + q - j) := by
  rw [rightExtrapTable_of_gt R d N g (by omega)]

end RecursiveTables

section RecursiveAgreement

variable {R : Type*} [CommRing R]

/-- **Exact agreement of left recursive extrapolation with polynomial evaluation.** If `p` has
degree `< d` and matches `g` on the initial stencil `1, …, d`, then `leftExtrapTable R d g k`
equals `p.eval (equidistantNode a h k)` for every `k ≤ d`. -/
theorem leftExtrapTable_eq_eval {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    {a h : R} {g : ℤ → R}
    (hg : ∀ j ∈ Finset.Icc 1 d, p.eval (equidistantNode a h j) = g j)
    {k : ℤ} (hk : k ≤ d) :
    leftExtrapTable R d g k = p.eval (equidistantNode a h k) := by
  suffices hmain : ∀ n : ℕ, ∀ k : ℤ, (1 - k).toNat = n → k ≤ d →
      leftExtrapTable R d g k = p.eval (equidistantNode a h k) from
    hmain (1 - k).toNat k rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hkn hkd
    by_cases hk1 : 1 ≤ k
    · rw [leftExtrapTable_of_one_le R d g hk1]
      have hmem : k.toNat ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr (by omega)
      have hcast : (k.toNat : ℤ) = k := by omega
      simpa [hcast] using (hg k.toNat hmem).symm
    · have hklt : k < 1 := not_le.mp hk1
      rw [leftExtrapTable_of_lt_one R d g hklt, eval_equidistantNode_forward hp a h k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
      rw [ih (1 - (k + j)).toNat (by omega) (k + j) rfl (by omega)]

/-- **Exact agreement of right recursive extrapolation with polynomial evaluation.** If `p` has
degree `< d` and matches `g` on the terminal stencil `N + 1 - d, …, N`, then
`rightExtrapTable R d N g k` equals `p.eval (equidistantNode a h k)` for every `k ≥ N + 1 - d`. -/
theorem rightExtrapTable_eq_eval {d : ℕ} {p : Polynomial R} (hp : p.degree < d)
    {a h : R} {N : ℤ} {g : ℤ → R}
    (hg : ∀ j ∈ Finset.Icc 1 d, p.eval (equidistantNode a h (N + 1 - j)) = g (N + 1 - j))
    {k : ℤ} (hk : N + 1 - d ≤ k) :
    rightExtrapTable R d N g k = p.eval (equidistantNode a h k) := by
  suffices hmain : ∀ n : ℕ, ∀ k : ℤ, (k - N).toNat = n → N + 1 - d ≤ k →
      rightExtrapTable R d N g k = p.eval (equidistantNode a h k) from
    hmain (k - N).toNat k rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hkn hkd
    by_cases hkN : k ≤ N
    · rw [rightExtrapTable_of_le R d N g hkN]
      have hmem : (N + 1 - k).toNat ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr (by omega)
      have hcast : N + 1 - ((N + 1 - k).toNat : ℤ) = k := by omega
      rw [← hcast]
      exact (hg (N + 1 - k).toNat hmem).symm
    · have hkgt : N < k := not_le.mp hkN
      rw [rightExtrapTable_of_gt R d N g hkgt, eval_equidistantNode_backward hp a h k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
      rw [ih (k - j - N).toNat (by omega) (k - j) rfl (by omega)]

end RecursiveAgreement

/-! ### 4. Equidistant Lagrange Interpolation -/

section EquidistantLagrange

/-- The Lagrange interpolating polynomial of degree `< d` through the values `vals : Fin d → K`
at the `d` consecutive equidistant nodes `equidistantNode a h (k₀ + i)` (`i : Fin d`). -/
noncomputable def equidistantLagrange {K : Type*} [Field K] (a h : K) (k₀ : ℤ) (d : ℕ)
    (vals : Fin d → K) : Polynomial K :=
  Lagrange.interpolate Finset.univ (fun i : Fin d ↦ equidistantNode a h (k₀ + i)) vals

lemma equidistantLagrange_def {K : Type*} [Field K] (a h : K) (k₀ : ℤ) (d : ℕ)
    (vals : Fin d → K) :
    equidistantLagrange a h k₀ d vals =
      Lagrange.interpolate Finset.univ (fun i : Fin d ↦ equidistantNode a h (k₀ + i)) vals := by
  rw [equidistantLagrange]

@[simp]
lemma equidistantLagrange_zero {K : Type*} [Field K] (a h : K) (k₀ : ℤ) (vals : Fin 0 → K) :
    equidistantLagrange a h k₀ 0 vals = 0 := by
  simp [equidistantLagrange]

/-- The equidistant Lagrange interpolant on `d` nodes always has degree strictly less than `d`. -/
theorem degree_equidistantLagrange_lt {K : Type*} [Field K] (a h : K) (k₀ : ℤ) (d : ℕ)
    (vals : Fin d → K) :
    (equidistantLagrange a h k₀ d vals).degree < d := by
  cases d with
  | zero =>
    simp [equidistantLagrange]
  | succ n =>
    rw [equidistantLagrange_def, Lagrange.interpolate_apply]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))]
    intro i _
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    have hc : (Polynomial.C (vals i)).degree ≤ 0 := Polynomial.degree_C_le
    have hbasis :
        (Lagrange.basis Finset.univ
          (fun j : Fin (n + 1) ↦ equidistantNode a h (k₀ + j)) i).degree ≤
          (n : WithBot ℕ) := by
      rw [Lagrange.basis]
      refine (Polynomial.degree_prod_le _ _).trans ?_
      have hcard : (Finset.univ.erase i).card = n := by
        simp [Finset.card_erase_of_mem]
      calc
        ∑ j ∈ Finset.univ.erase i,
            (Lagrange.basisDivisor (equidistantNode a h (k₀ + i))
              (equidistantNode a h (k₀ + j))).degree
          ≤ ∑ _j ∈ Finset.univ.erase i, (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases heq : equidistantNode a h (k₀ + i) = equidistantNode a h (k₀ + j)
            · rw [heq]
              simp
            · rw [Lagrange.degree_basisDivisor_of_ne heq]
        _ = (n : WithBot ℕ) := by
            rw [Finset.sum_const, hcard, nsmul_one, Nat.cast_withBot]
    exact lt_of_le_of_lt (add_le_add hc hbasis) (by
      rw [zero_add, Nat.cast_withBot]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))

/-- Over a characteristic-zero ring without zero divisors, the equidistant node map on `Fin d`
is injective whenever the step `h` is nonzero. -/
theorem injOn_equidistantNode_fin {R : Type*} [Ring R] [NoZeroDivisors R] [CharZero R]
    (a : R) {h : R} (hh : h ≠ 0) (k₀ : ℤ) (d : ℕ) :
    Set.InjOn (fun i : Fin d ↦ equidistantNode a h (k₀ + i))
      (Finset.univ : Finset (Fin d)) := by
  intro i _ j _ hij
  simp only [equidistantNode_apply, Int.cast_add, Int.cast_natCast] at hij
  have h1 : (((k₀ : R) + (i : R) - 1) - ((k₀ : R) + (j : R) - 1)) * h = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact add_left_cancel hij
  have h2 : ((i : R) - (j : R)) * h = 0 := by
    have hsub : ((k₀ : R) + (i : R) - 1) - ((k₀ : R) + (j : R) - 1) = (i : R) - (j : R) := by
      abel
    rwa [hsub] at h1
  have h3 : (i : R) = (j : R) := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hh)
  exact Fin.ext (Nat.cast_injective h3)

variable {K : Type*} [Field K] [CharZero K]

/-- For nonzero step `h`, the equidistant Lagrange interpolant recovers `vals i` at the `i`-th
grid node `equidistantNode a h (k₀ + i)`. -/
theorem eval_equidistantLagrange (a : K) {h : K} (hh : h ≠ 0) (k₀ : ℤ) {d : ℕ}
    (vals : Fin d → K) (i : Fin d) :
    (equidistantLagrange a h k₀ d vals).eval (equidistantNode a h (k₀ + i)) = vals i :=
  Lagrange.eval_interpolate_at_node vals (injOn_equidistantNode_fin a hh k₀ d) (Finset.mem_univ i)

/-- Uniqueness of the equidistant Lagrange interpolant among polynomials of degree `< d`. -/
theorem eq_equidistantLagrange_of_eval_eq {a h : K} (hh : h ≠ 0) {k₀ : ℤ} {d : ℕ}
    {vals : Fin d → K} {p : Polynomial K} (hp : p.degree < d)
    (heval : ∀ i : Fin d, p.eval (equidistantNode a h (k₀ + i)) = vals i) :
    p = equidistantLagrange a h k₀ d vals :=
  Lagrange.eq_interpolate_of_eval_eq vals (injOn_equidistantNode_fin a hh k₀ d)
    (by simpa using hp) (fun i _ ↦ heval i)

/-- One-step left extrapolation of the equidistant Lagrange interpolant at index `k₀ - 1`,
expressed directly as an `extrapWeight`-weighted sum of the nodal values `vals`. -/
theorem eval_equidistantLagrange_left (a : K) {h : K} (hh : h ≠ 0) (k₀ : ℤ) {d : ℕ}
    (vals : Fin d → K) :
    (equidistantLagrange a h k₀ d vals).eval (equidistantNode a h (k₀ - 1)) =
      ∑ i : Fin d, extrapWeight K d (i.val + 1) * vals i := by
  rw [eval_equidistantNode_forward (degree_equidistantLagrange_lt a h k₀ d vals) a h (k₀ - 1)]
  symm
  refine Finset.sum_bij (fun (i : Fin d) _ ↦ i.val + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
  · intro i₁ _ i₂ _ hij
    exact Fin.ext (Nat.succ.inj hij)
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hj1⟩
  · intro i _
    have hidx : k₀ - 1 + ((i.val + 1 : ℕ) : ℤ) = k₀ + (i : ℤ) := by omega
    rw [hidx, eval_equidistantLagrange a hh k₀ vals]

/-- One-step right extrapolation of the equidistant Lagrange interpolant at index `k₀ + d`,
expressed directly as an `extrapWeight`-weighted sum of the nodal values `vals`. -/
theorem eval_equidistantLagrange_right (a : K) {h : K} (hh : h ≠ 0) (k₀ : ℤ) {d : ℕ}
    (vals : Fin d → K) :
    (equidistantLagrange a h k₀ d vals).eval (equidistantNode a h (k₀ + d)) =
      ∑ i : Fin d, extrapWeight K d (d - i.val) * vals i := by
  rw [eval_equidistantNode_backward (degree_equidistantLagrange_lt a h k₀ d vals) a h (k₀ + d)]
  symm
  refine Finset.sum_bij (fun (i : Fin d) _ ↦ d - i.val) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt i.isLt, Nat.sub_le d i.val⟩
  · intro i₁ _ i₂ _ hij
    exact Fin.ext (by omega)
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    exact ⟨⟨d - j, by omega⟩, Finset.mem_univ _, Nat.sub_sub_self hjd⟩
  · intro i _
    have hidx : k₀ + (d : ℤ) - ((d - i.val : ℕ) : ℤ) = k₀ + (i : ℤ) := by omega
    rw [hidx, eval_equidistantLagrange a hh k₀ vals]

/-- The recursive left-extrapolation table generated from `g` agrees at every index `k ≤ d` with
evaluating the equidistant Lagrange interpolant of `g` on the initial stencil `1, …, d`. -/
theorem leftExtrapTable_eq_eval_equidistantLagrange (a : K) {h : K} (hh : h ≠ 0) (d : ℕ)
    (g : ℤ → K) {k : ℤ} (hk : k ≤ d) :
    leftExtrapTable K d g k =
      (equidistantLagrange a h 1 d (fun i : Fin d ↦ g (1 + i))).eval
        (equidistantNode a h k) := by
  refine leftExtrapTable_eq_eval (degree_equidistantLagrange_lt a h 1 d _) ?_ hk
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
  let i : Fin d := ⟨j - 1, by omega⟩
  have hidx : (j : ℤ) = 1 + (i : ℤ) := by
    dsimp [i]
    omega
  rw [hidx, eval_equidistantLagrange a hh 1]

/-- The recursive right-extrapolation table generated from `g` beyond `N` agrees at every index
`k ≥ N + 1 - d` with evaluating the equidistant Lagrange interpolant of `g` on the terminal
stencil `N + 1 - d, …, N`. -/
theorem rightExtrapTable_eq_eval_equidistantLagrange (a : K) {h : K} (hh : h ≠ 0) (d : ℕ)
    (N : ℤ) (g : ℤ → K) {k : ℤ} (hk : N + 1 - d ≤ k) :
    rightExtrapTable K d N g k =
      (equidistantLagrange a h (N + 1 - d) d (fun i : Fin d ↦ g (N + 1 - d + i))).eval
        (equidistantNode a h k) := by
  refine rightExtrapTable_eq_eval (degree_equidistantLagrange_lt a h (N + 1 - d) d _) ?_ hk
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
  let i : Fin d := ⟨d - j, by omega⟩
  have hidx : N + 1 - (j : ℤ) = N + 1 - d + (i : ℤ) := by
    dsimp [i]
    omega
  rw [hidx, eval_equidistantLagrange a hh (N + 1 - d)]

end EquidistantLagrange

/-! ### 5. Non-Vacuity and Degree-Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: order-`3` left extrapolation is exact for `X ^ 2` over `ℝ`
at `z₀ = 0, h = 1`. -/
private theorem witness_eval_left_X_sq_order_three :
    ((Polynomial.X : Polynomial ℝ) ^ 2).eval 0 =
      ∑ j ∈ Finset.Icc 1 3,
        extrapWeight ℝ 3 j * ((Polynomial.X : Polynomial ℝ) ^ 2).eval (0 + (j : ℝ) * 1) := by
  refine eval_left_eq_sum_extrapWeight (d := 3) ?_ 0 1
  rw [Polynomial.degree_X_pow]
  decide

/-- Positive non-vacuity witness: order-`3` right extrapolation is exact for `X ^ 2` over `ℝ`
at `z₀ = 0, h = 1`. -/
private theorem witness_eval_right_X_sq_order_three :
    ((Polynomial.X : Polynomial ℝ) ^ 2).eval (0 + ((3 + 1 : ℕ) : ℝ) * 1) =
      ∑ j ∈ Finset.Icc 1 3,
        extrapWeight ℝ 3 j *
          ((Polynomial.X : Polynomial ℝ) ^ 2).eval (0 + ((3 + 1 - j : ℕ) : ℝ) * 1) := by
  refine eval_right_eq_sum_extrapWeight (d := 3) ?_ 0 1
  rw [Polynomial.degree_X_pow]
  decide

/-- Negative degree-sharpness witness: order-`2` left extrapolation fails for `X ^ 2` over `ℝ`
at `z₀ = 0, h = 1`, where the remainder equals `2 ≠ 0`. -/
private theorem witness_eval_left_X_sq_order_two_ne :
    ((Polynomial.X : Polynomial ℝ) ^ 2).eval 0 ≠
      ∑ j ∈ Finset.Icc 1 2,
        extrapWeight ℝ 2 j * ((Polynomial.X : Polynomial ℝ) ^ 2).eval (0 + (j : ℝ) * 1) := by
  intro h
  have hrem := eval_X_pow_sub_left_extrap (R := ℝ) 2 0 1
  rw [h, sub_self] at hrem
  norm_num [Nat.factorial] at hrem

end Witnesses

end PaperLib.PeriodicExtension
