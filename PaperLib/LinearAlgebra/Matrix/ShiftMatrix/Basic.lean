/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.Algebra.Ring.GeomSum

/-!
# Discrete Shifts, Superdiagonal Shift Powers, and Reversal Involutions

This module develops the discrete sequence forward shift operator on `ℕ → α`, extends
`TauCeti.superdiagonalShift` with exact entrywise power formulas, nilpotency, binomial powers, and
truncated Neumann-series unipotent inverses, and constructs the anti-diagonal reversal involution
`PaperLib.Matrix.reversal` bridging `Matrix.transpose` and `TauCeti`'s `Matrix.antitranspose`.

## Main definitions

* `PaperLib.Function.forwardShift`: discrete forward shift on sequences `ℕ → α`.
* `PaperLib.Module.forwardShiftEnd`: forward shift as an `R`-linear endomorphism of `ℕ → R`.
* `PaperLib.Matrix.superdiagonalShiftInv`: truncated Neumann-series inverse of
  `1 + c • TauCeti.superdiagonalShift n`.
* `PaperLib.Matrix.reversal`: anti-diagonal reversal permutation matrix on `Fin n`.

## Main results

* `PaperLib.Function.forwardShift_iterate_apply`, `PaperLib.Function.forwardShift_iterate_zero`:
  iterates of the discrete forward shift on `ℕ → α`.
* `PaperLib.Module.forwardShiftEnd_pow_apply`, `PaperLib.Module.forwardShiftEnd_pow_zero_apply`,
  `PaperLib.Module.surjective_forwardShiftEnd`, `PaperLib.Module.not_injective_forwardShiftEnd`:
  power action, surjectivity, and non-injectivity of the forward shift endomorphism.
* `PaperLib.Matrix.superdiagonalShift_pow_apply`,
  `PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le`,
  `PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero`,
  `PaperLib.Matrix.isNilpotent_superdiagonalShift`,
  `PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply`,
  `PaperLib.Matrix.superdiagonalShift_pow_mulVec_zero`: exact power formula, nilpotency at size
  `n`, and truncated vector-shift action of `TauCeti.superdiagonalShift`.
* `PaperLib.Matrix.sum_range_smul_superdiagonalShift_pow_apply`,
  `PaperLib.Matrix.one_add_smul_superdiagonalShift_pow_apply`,
  `PaperLib.Matrix.one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv`,
  `PaperLib.Matrix.superdiagonalShiftInv_mul_one_add_smul_superdiagonalShift`,
  `PaperLib.Matrix.isUnit_one_add_smul_superdiagonalShift`,
  `PaperLib.Matrix.inv_one_add_smul_superdiagonalShift`: polynomial and binomial expansions in
  `TauCeti.superdiagonalShift`, and the explicit truncated Neumann-series inverse.
* `PaperLib.Matrix.reversal_mul_self`, `PaperLib.Matrix.reversal_mul_transpose_mul_reversal`,
  `PaperLib.Matrix.antitranspose_superdiagonalShift`,
  `PaperLib.Matrix.reversal_mul_superdiagonalShift_mul_reversal`: anti-diagonal reversal
  involution, its conjugation bridge to `Matrix.antitranspose`, and shift conjugation.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI: `10.1017/cbo9781139020411`.
* S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
  DOI: `10.1007/978-3-031-41026-0`.
-/

public section

/-! ### 1. Discrete sequence forward shift -/

namespace PaperLib.Function

variable {α : Type*}

/-- The discrete forward shift operator sending a sequence `f : ℕ → α` to `n ↦ f (n + 1)`. -/
def forwardShift (f : ℕ → α) (n : ℕ) : α :=
  f (n + 1)

/-- Definitional expansion of `PaperLib.Function.forwardShift`. -/
theorem forwardShift_def (f : ℕ → α) : forwardShift f = fun n ↦ f (n + 1) := by
  rfl

/-- Evaluation of `Function.forwardShift f` at `n` yields `f (n + 1)`. -/
@[simp, grind =]
theorem forwardShift_apply (f : ℕ → α) (n : ℕ) : forwardShift f n = f (n + 1) := by
  rfl

/-- Iterating `PaperLib.Function.forwardShift` `k` times shifts the index by `k`. -/
theorem forwardShift_iterate_apply (k : ℕ) (f : ℕ → α) (n : ℕ) :
    (forwardShift^[k] f) n = f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [_root_.Function.iterate_succ_apply', forwardShift_apply, ih, Nat.add_assoc,
      Nat.add_comm 1 k]

/-- Evaluating the `k`-fold forward shift of `f` at `0` recovers `f k`. -/
theorem forwardShift_iterate_zero (k : ℕ) (f : ℕ → α) : (forwardShift^[k] f) 0 = f k := by
  rw [forwardShift_iterate_apply, Nat.zero_add]

/-- The forward shift of the zero sequence is the zero sequence. -/
@[simp]
theorem forwardShift_zero [Zero α] : forwardShift (0 : ℕ → α) = 0 := by
  rfl

/-- `PaperLib.Function.forwardShift` preserves pointwise addition. -/
@[simp]
theorem forwardShift_add [Add α] (f g : ℕ → α) :
    forwardShift (f + g) = forwardShift f + forwardShift g := by
  rfl

/-- `PaperLib.Function.forwardShift` preserves pointwise negation. -/
@[simp]
theorem forwardShift_neg [Neg α] (f : ℕ → α) : forwardShift (-f) = -forwardShift f := by
  rfl

/-- `PaperLib.Function.forwardShift` preserves pointwise subtraction. -/
@[simp]
theorem forwardShift_sub [Sub α] (f g : ℕ → α) :
    forwardShift (f - g) = forwardShift f - forwardShift g := by
  rfl

/-- `PaperLib.Function.forwardShift` commutes with pointwise scalar multiplication. -/
@[simp]
theorem forwardShift_smul {R : Type*} [SMul R α] (c : R) (f : ℕ → α) :
    forwardShift (c • f) = c • forwardShift f := by
  rfl

end PaperLib.Function

namespace PaperLib.Module

/-- The discrete forward shift operator `f ↦ (n ↦ f (n + 1))` as an `R`-linear endomorphism
of `ℕ → R`. -/
def forwardShiftEnd (R : Type*) [Semiring R] : _root_.Module.End R (ℕ → R) :=
  LinearMap.funLeft R R Nat.succ

/-- Definitional expansion of `PaperLib.Module.forwardShiftEnd` via `LinearMap.funLeft`. -/
theorem forwardShiftEnd_def (R : Type*) [Semiring R] :
    forwardShiftEnd R = LinearMap.funLeft R R Nat.succ := by
  rfl

/-- Coercing `PaperLib.Module.forwardShiftEnd R` to a function yields
`PaperLib.Function.forwardShift`. -/
theorem coe_forwardShiftEnd (R : Type*) [Semiring R] :
    ⇑(forwardShiftEnd R) = PaperLib.Function.forwardShift := by
  rfl

section ForwardShiftEnd

variable {R : Type*} [Semiring R]

/-- Evaluation of `PaperLib.Module.forwardShiftEnd R f` at `n` yields `f (n + 1)`. -/
@[simp, grind =]
theorem forwardShiftEnd_apply (f : ℕ → R) (n : ℕ) : forwardShiftEnd R f n = f (n + 1) := by
  rfl

/-- Powers of `PaperLib.Module.forwardShiftEnd R` shift sequence indices by `k`. -/
@[simp, grind =]
theorem forwardShiftEnd_pow_apply (k : ℕ) (f : ℕ → R) (n : ℕ) :
    (forwardShiftEnd R ^ k) f n = f (n + k) := by
  rw [pow_apply_eq_iterate]
  exact PaperLib.Function.forwardShift_iterate_apply k f n

/-- Evaluating `(Module.forwardShiftEnd R ^ k) f` at `0` recovers `f k`. -/
theorem forwardShiftEnd_pow_zero_apply (k : ℕ) (f : ℕ → R) :
    (forwardShiftEnd R ^ k) f 0 = f k := by
  simp

end ForwardShiftEnd

/-- The forward shift endomorphism on `ℕ → R` is surjective. -/
theorem surjective_forwardShiftEnd (R : Type*) [Semiring R] :
    _root_.Function.Surjective (forwardShiftEnd R) := by
  intro g
  refine ⟨fun n ↦ match n with | 0 => 0 | n + 1 => g n, funext fun n ↦ ?_⟩
  rfl

/-- Over any nontrivial semiring `R`, the forward shift endomorphism has a nonzero kernel
element `k ↦ if k = 0 then 1 else 0`. -/
theorem exists_ne_zero_forwardShiftEnd_eq_zero (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ f : ℕ → R, f ≠ 0 ∧ forwardShiftEnd R f = 0 := by
  refine ⟨fun n ↦ if n = 0 then 1 else 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · ext n
    simp

/-- Over any nontrivial semiring `R`, `PaperLib.Module.forwardShiftEnd R` is not injective. -/
theorem not_injective_forwardShiftEnd (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ _root_.Function.Injective (forwardShiftEnd R) := by
  intro hinj
  obtain ⟨f, hf0, hfeq⟩ := exists_ne_zero_forwardShiftEnd_eq_zero R
  exact hf0 (hinj (hfeq.trans (map_zero (forwardShiftEnd R)).symm))

end PaperLib.Module

/-! ### 2. Powers, nilpotency, and vector action of `TauCeti.superdiagonalShift` -/

namespace PaperLib.Matrix

open _root_.Matrix
open TauCeti (superdiagonalShift superdiagonalShift_apply)

section SuperdiagonalShiftPowers

variable {R : Type*} [Semiring R]

/-- The `(i, j)` entry of `(TauCeti.superdiagonalShift n) ^ k` is `1` when `(i : ℕ) + k = j`
and `0` otherwise. -/
@[simp, grind =]
theorem superdiagonalShift_pow_apply (n k : ℕ) (i j : Fin n) :
    ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) i j =
      if (i : ℕ) + k = j then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hij : (i : ℕ) + (k + 1) = j
    · have hl : (i : ℕ) + 1 < n := by omega
      let l : Fin n := ⟨(i : ℕ) + 1, hl⟩
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hij h), Finset.sum_eq_single l]
      · simp [superdiagonalShift_apply, ih, l, show (i : ℕ) + 1 + k = j by omega]
      · intro m _ hm
        have hm' : (m : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hm (Fin.ext heq)
        simp [superdiagonalShift_apply, hm']
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ l))
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij)]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hil : (l : ℕ) = (i : ℕ) + 1
      · have hlk : (i : ℕ) + 1 + k ≠ (j : ℕ) := by omega
        simp [superdiagonalShift_apply, ih, hil, hlk]
      · simp [superdiagonalShift_apply, hil]

/-- Every power of `TauCeti.superdiagonalShift n` of exponent `k ≥ n` vanishes. -/
theorem superdiagonalShift_pow_eq_zero_of_le {n k : ℕ} (hk : n ≤ k) :
    (superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k = 0 := by
  ext i j
  rw [superdiagonalShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro hij
  omega

/-- The `n`-th power of the `n × n` superdiagonal shift matrix vanishes. -/
@[simp]
theorem superdiagonalShift_pow_self_eq_zero (n : ℕ) :
    (superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ n = 0 :=
  superdiagonalShift_pow_eq_zero_of_le le_rfl

/-- `TauCeti.superdiagonalShift n` is nilpotent over any semiring. -/
theorem isNilpotent_superdiagonalShift (n : ℕ) :
    IsNilpotent (superdiagonalShift n : Matrix (Fin n) (Fin n) R) :=
  ⟨n, superdiagonalShift_pow_self_eq_zero n⟩

/-- Multiplying a finite vector `v : Fin n → R` on the left by
`(TauCeti.superdiagonalShift n) ^ k` shifts coordinates upward by `k`, clamping entries past
`n - 1` to `0`. -/
theorem superdiagonalShift_pow_mulVec_apply {n : ℕ} (k : ℕ) (v : Fin n → R) (i : Fin n) :
    (((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) *ᵥ v) i =
      if h : (i : ℕ) + k < n then v ⟨i + k, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, superdiagonalShift_pow_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + k, h⟩]
    · simp
    · intro j _ hj
      have hj' : (i : ℕ) + k ≠ j := fun heq ↦ hj (Fin.ext heq.symm)
      simp [hj']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · apply Finset.sum_eq_zero
    intro j _
    have hne : (i : ℕ) + k ≠ j := by have := j.isLt; omega
    simp [hne]

/-- Evaluating `(TauCeti.superdiagonalShift n) ^ k *ᵥ v` at index `0` extracts `v ⟨k, _⟩`
whenever `k < n`, and `0` otherwise. -/
theorem superdiagonalShift_pow_mulVec_zero {n : ℕ} [NeZero n] (k : ℕ) (v : Fin n → R) :
    (((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) *ᵥ v) 0 =
      if h : k < n then v ⟨k, h⟩ else 0 := by
  simpa using superdiagonalShift_pow_mulVec_apply k v (0 : Fin n)

/-- On prefixes of a sequence `f : ℕ → R` within bounds,
`(TauCeti.superdiagonalShift n) ^ k *ᵥ` agrees with `Function.forwardShift^[k]`. -/
theorem superdiagonalShift_pow_mulVec_eq_forwardShift {n : ℕ} (k : ℕ) (f : ℕ → R)
    (i : Fin n) (hi : (i : ℕ) + k < n) :
    (((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) *ᵥ fun j : Fin n ↦ f j) i =
      (PaperLib.Function.forwardShift^[k] f) i := by
  rw [superdiagonalShift_pow_mulVec_apply]
  simp [hi, PaperLib.Function.forwardShift_iterate_apply]

end SuperdiagonalShiftPowers

/-! ### 3. Polynomials in the shift matrix and unipotent Neumann inverses -/

section ShiftPolynomial

variable {R : Type*} [Semiring R]

/-- A weighted sum `∑ k < N, w k • T ^ k` of powers of `T = TauCeti.superdiagonalShift n` has
`(i, j)` entry `w (j - i)` when `i ≤ j` and `j - i < N`, and `0` otherwise. -/
theorem sum_range_smul_superdiagonalShift_pow_apply (n N : ℕ) (w : ℕ → R) (i j : Fin n) :
    (∑ k ∈ Finset.range N,
        w k • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) i j =
      if (i : ℕ) ≤ j ∧ (j : ℕ) - i < N then w ((j : ℕ) - i) else 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, superdiagonalShift_pow_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · rw [ite_eq_left_iff.2 (fun hne ↦ absurd (Nat.add_sub_cancel' h.1) hne)]
    · intro k _ hk
      rw [ite_eq_right_iff.2 (fun heq ↦ absurd (by omega) hk)]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.2 h.2))
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ite_eq_right_iff.2 (fun heq ↦ absurd ⟨by omega, by omega⟩ h)]

/-- Scalar multiples of `TauCeti.superdiagonalShift n` pull powers of the scalar out to the left,
even over a noncommutative semiring, because entries of the shift matrix are `0` or `1`. -/
theorem smul_superdiagonalShift_pow (n : ℕ) (c : R) (k : ℕ) :
    (c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k =
      c ^ k • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, pow_succ', pow_succ']
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, TauCeti.superdiagonalShift_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp

/-- The entries of `(1 + c • TauCeti.superdiagonalShift n) ^ m` are the scaled binomial
coefficients `m.choose (j - i) * c ^ (j - i)` for `i ≤ j`, and `0` below the diagonal. -/
theorem one_add_smul_superdiagonalShift_pow_apply (n m : ℕ) (c : R) (i j : Fin n) :
    ((1 + c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ m) i j =
      if (i : ℕ) ≤ j then (m.choose ((j : ℕ) - i) : R) * c ^ ((j : ℕ) - i) else 0 := by
  let T : Matrix (Fin n) (Fin n) R := TauCeti.superdiagonalShift n
  have hcomm : Commute (c • T) 1 := Commute.one_right _
  have hpow :
      (1 + c • T) ^ m = ∑ k ∈ Finset.range (m + 1), ((m.choose k : R) * c ^ k) • T ^ k := by
    rw [add_comm 1 (c • T), hcomm.add_pow' m]
    simp only [one_pow, mul_one]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k _ ↦ m.choose k • (c • T) ^ k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_superdiagonalShift_pow, ← smul_assoc, nsmul_eq_mul]
  rw [hpow, sum_range_smul_superdiagonalShift_pow_apply]
  by_cases hij : (i : ℕ) ≤ j
  · by_cases hlt : (j : ℕ) - i < m + 1
    · simp [hij, hlt]
    · have hchoose : m.choose ((j : ℕ) - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hij, hlt, hchoose]
  · simp [hij]

end ShiftPolynomial

section ShiftInv

variable {R : Type*} [Ring R]

/-- The truncated Neumann series `∑ k < n, (-c) ^ k • T ^ k` serving as the two-sided inverse
of `1 + c • TauCeti.superdiagonalShift n`. -/
def superdiagonalShiftInv (n : ℕ) (c : R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.range n,
    (-c) ^ k • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k

/-- Definitional expansion of `PaperLib.Matrix.superdiagonalShiftInv`. -/
theorem superdiagonalShiftInv_def (n : ℕ) (c : R) :
    superdiagonalShiftInv n c =
      ∑ k ∈ Finset.range n,
        (-c) ^ k • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k := by
  rfl

/-- The `(i, j)` entry of `PaperLib.Matrix.superdiagonalShiftInv n c` is `(-c) ^ (j - i)` for
`i ≤ j` and `0` otherwise. -/
@[simp, grind =]
theorem superdiagonalShiftInv_apply (n : ℕ) (c : R) (i j : Fin n) :
    superdiagonalShiftInv n c i j = if (i : ℕ) ≤ j then (-c) ^ ((j : ℕ) - i) else 0 := by
  rw [superdiagonalShiftInv, sum_range_smul_superdiagonalShift_pow_apply]
  by_cases hij : (i : ℕ) ≤ j
  · have hlt : (j : ℕ) - i < n := by have := j.isLt; omega
    simp [hij, hlt]
  · simp [hij]

/-- Right inverse identity:
`(1 + c • TauCeti.superdiagonalShift n) * superdiagonalShiftInv n c = 1`. -/
theorem one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv (n : ℕ) (c : R) :
    (1 + c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)) *
        superdiagonalShiftInv n c =
      1 := by
  let X : Matrix (Fin n) (Fin n) R := (-c) • TauCeti.superdiagonalShift n
  have h1 : 1 + c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) = 1 - X := by
    simp [X, neg_smul, sub_neg_eq_add]
  have h2 : superdiagonalShiftInv n c = ∑ k ∈ Finset.range n, X ^ k := by
    rw [superdiagonalShiftInv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (smul_superdiagonalShift_pow n (-c) k).symm
  rw [h1, h2, mul_neg_geom_sum, smul_superdiagonalShift_pow,
    superdiagonalShift_pow_self_eq_zero, smul_zero, sub_zero]

/-- Left inverse identity:
`superdiagonalShiftInv n c * (1 + c • TauCeti.superdiagonalShift n) = 1`. -/
theorem superdiagonalShiftInv_mul_one_add_smul_superdiagonalShift (n : ℕ) (c : R) :
    superdiagonalShiftInv n c *
        (1 + c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)) =
      1 := by
  let X : Matrix (Fin n) (Fin n) R := (-c) • TauCeti.superdiagonalShift n
  have h1 : 1 + c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) = 1 - X := by
    simp [X, neg_smul, sub_neg_eq_add]
  have h2 : superdiagonalShiftInv n c = ∑ k ∈ Finset.range n, X ^ k := by
    rw [superdiagonalShiftInv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (smul_superdiagonalShift_pow n (-c) k).symm
  rw [h1, h2, geom_sum_mul_neg, smul_superdiagonalShift_pow,
    superdiagonalShift_pow_self_eq_zero, smul_zero, sub_zero]

/-- `1 + c • TauCeti.superdiagonalShift n` is a unit over any ring. -/
theorem isUnit_one_add_smul_superdiagonalShift (n : ℕ) (c : R) :
    IsUnit (1 + c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)) :=
  ⟨⟨1 + c • TauCeti.superdiagonalShift n, superdiagonalShiftInv n c,
    one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv n c,
    superdiagonalShiftInv_mul_one_add_smul_superdiagonalShift n c⟩, rfl⟩

/-- Over a commutative ring, the matrix inverse of `1 + c • TauCeti.superdiagonalShift n` equals
`PaperLib.Matrix.superdiagonalShiftInv n c`. -/
theorem inv_one_add_smul_superdiagonalShift {S : Type*} [CommRing S] (n : ℕ) (c : S) :
    (1 + c • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) S))⁻¹ =
      superdiagonalShiftInv n c :=
  Matrix.inv_eq_right_inv (one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv n c)

end ShiftInv

/-! ### 4. Anti-diagonal reversal involution and `Matrix.antitranspose` bridge -/

section Reversal

/-- The `n × n` anti-diagonal reversal permutation matrix, with `1` at `(i, Fin.rev i)` and `0`
elsewhere. -/
def reversal (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if Fin.rev i = j then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.reversal`. -/
theorem reversal_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    reversal n R = Matrix.of fun i j ↦ if Fin.rev i = j then 1 else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.reversal n R`. -/
@[simp, grind =]
theorem reversal_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    reversal n R i j = if Fin.rev i = j then 1 else 0 := by
  rfl

/-- On `Fin (N + 1)`, the `(i, j)` entry of `PaperLib.Matrix.reversal (N + 1) R` is `1` iff
`(i : ℕ) + (j : ℕ) = N`. -/
theorem reversal_succ_apply {N : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin (N + 1)) :
    reversal (N + 1) R i j = if (i : ℕ) + (j : ℕ) = N then 1 else 0 := by
  rw [reversal_apply]
  have hiff : Fin.rev i = j ↔ (i : ℕ) + (j : ℕ) = N := by
    rw [Fin.ext_iff, Fin.val_rev]
    have hi : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
    omega
  simp [hiff]

/-- The reversal matrix is symmetric: `(reversal n R)ᵀ = reversal n R`. -/
@[simp, grind =]
theorem reversal_transpose (n : ℕ) (R : Type*) [Zero R] [One R] :
    (reversal n R)ᵀ = reversal n R := by
  ext i j
  simp only [transpose_apply, reversal_apply]
  have hiff : Fin.rev j = i ↔ Fin.rev i = j := by rw [Fin.rev_eq_iff, eq_comm]
  simp [hiff]

/-- `TauCeti.superdiagonalShift n` is invariant under `Matrix.antitranspose`. -/
@[simp]
theorem antitranspose_superdiagonalShift {R : Type*} [Zero R] [One R] (n : ℕ) :
    (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R).antitranspose =
      TauCeti.superdiagonalShift n := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ N =>
    ext i j
    rw [antitranspose_apply, TauCeti.superdiagonalShift_apply, TauCeti.superdiagonalShift_apply]
    simp only [Fin.val_rev]
    have hi : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
    have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
    have hiff : N - (i : ℕ) = N - (j : ℕ) + 1 ↔ (j : ℕ) = (i : ℕ) + 1 := by omega
    simp [hiff]

section ReversalSemiring

variable {n : ℕ} {R : Type*} [Semiring R]

/-- Left multiplication of a vector `v : Fin n → R` by `PaperLib.Matrix.reversal n R` reverses `v`
via `Fin.rev`. -/
theorem reversal_mulVec (v : Fin n → R) : reversal n R *ᵥ v = v ∘ Fin.rev := by
  ext i
  simp only [mulVec, dotProduct, reversal_apply, ite_mul, one_mul, zero_mul,
    _root_.Function.comp_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Right multiplication of a row vector `v : Fin n → R` by `PaperLib.Matrix.reversal n R`
reverses `v` via `Fin.rev`. -/
theorem vecMul_reversal (v : Fin n → R) : v ᵥ* reversal n R = v ∘ Fin.rev := by
  ext j
  simp only [vecMul, dotProduct, reversal_apply, mul_ite, mul_one, mul_zero,
    _root_.Function.comp_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro i _ hi
    simp [Fin.rev_eq_iff, hi]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Left multiplication by `PaperLib.Matrix.reversal n R` reverses the rows of a matrix. -/
theorem reversal_mul_apply {m : Type*} (A : Matrix (Fin n) m R) (i : Fin n) (j : m) :
    (reversal n R * A) i j = A i.rev j := by
  simp only [Matrix.mul_apply, reversal_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Right multiplication by `PaperLib.Matrix.reversal n R` reverses the columns of a matrix. -/
theorem mul_reversal_apply {m : Type*} (A : Matrix m (Fin n) R) (i : m) (j : Fin n) :
    (A * reversal n R) i j = A i j.rev := by
  simp only [Matrix.mul_apply, reversal_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro k _ hk
    simp [Fin.rev_eq_iff, hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Conjugating a square matrix `A` by `PaperLib.Matrix.reversal n R` reverses both rows and
columns. -/
theorem reversal_mul_mul_reversal (A : Matrix (Fin n) (Fin n) R) :
    reversal n R * A * reversal n R = A.submatrix Fin.rev Fin.rev := by
  ext i j
  rw [mul_reversal_apply, reversal_mul_apply, submatrix_apply]

/-- Conjugating `Aᵀ` by `PaperLib.Matrix.reversal n R` equals `TauCeti`'s `Matrix.antitranspose`. -/
theorem reversal_mul_transpose_mul_reversal (A : Matrix (Fin n) (Fin n) R) :
    reversal n R * Aᵀ * reversal n R = A.antitranspose := by
  ext i j
  rw [mul_reversal_apply, reversal_mul_apply, transpose_apply, antitranspose_apply]

end ReversalSemiring

/-- `PaperLib.Matrix.reversal n R` is an involution under matrix multiplication. -/
@[simp]
theorem reversal_mul_self (n : ℕ) (R : Type*) [Semiring R] :
    reversal n R * reversal n R = 1 := by
  ext i j
  rw [reversal_mul_apply, reversal_apply, Fin.rev_rev, Matrix.one_apply]

/-- Conjugating `TauCeti.superdiagonalShift n` by `PaperLib.Matrix.reversal n R` produces its
transpose, the subdiagonal shift matrix. -/
theorem reversal_mul_superdiagonalShift_mul_reversal (n : ℕ) (R : Type*) [Semiring R] :
    reversal n R * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) * reversal n R =
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)ᵀ := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ N =>
    ext i j
    rw [mul_reversal_apply, reversal_mul_apply, transpose_apply,
      TauCeti.superdiagonalShift_apply, TauCeti.superdiagonalShift_apply]
    simp only [Fin.val_rev]
    have hi : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
    have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
    have hiff : N - (j : ℕ) = N - (i : ℕ) + 1 ↔ (i : ℕ) = (j : ℕ) + 1 := by omega
    simp [hiff]

end Reversal

/-! ### 5. Nontrivial low-dimensional witnesses -/

/-- On `Fin 3` over any nontrivial semiring, `(TauCeti.superdiagonalShift 3) ^ 2 ≠ 0` (sharpness
of the nilpotency index `3`). -/
theorem superdiagonalShift_fin_three_sq_ne_zero {R : Type*} [Semiring R] [Nontrivial R] :
    (superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) R) ^ 2 ≠ 0 := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  rw [superdiagonalShift_pow_apply, Matrix.zero_apply] at h02
  simp at h02


/-- Explicit `Fin 3` witness over `ℤ` for binomial powers and truncated Neumann inversion of
`1 + 2 • TauCeti.superdiagonalShift 3`. -/
private theorem one_add_smul_superdiagonalShift_fin_three_int_witness :
    (((1 + (2 : ℤ) • (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℤ)) ^ 2 :
          Matrix (Fin 3) (Fin 3) ℤ) 0 2) = 4 ∧
      (superdiagonalShiftInv 3 (2 : ℤ)) 0 2 = 4 ∧
      (1 + (2 : ℤ) • (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℤ)) *
          superdiagonalShiftInv 3 2 = 1 := by
  refine ⟨?_, ?_, one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv 3 2⟩
  · rw [one_add_smul_superdiagonalShift_pow_apply]
    decide
  · rw [superdiagonalShiftInv_apply]
    decide

/-- Over any nontrivial semiring, `PaperLib.Matrix.reversal 2 R` is a non-identity involution. -/
theorem reversal_fin_two_ne_one {R : Type*} [Semiring R] [Nontrivial R] :
    reversal 2 R ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [reversal_apply, Matrix.one_apply_ne (by decide)] at h01
  simp at h01

/-- Conjugating `TauCeti.superdiagonalShift 2` by `PaperLib.Matrix.reversal 2 R` yields a matrix
strictly different from `TauCeti.superdiagonalShift 2` over any nontrivial semiring. -/
theorem reversal_mul_superdiagonalShift_mul_reversal_fin_two_ne {R : Type*} [Semiring R]
    [Nontrivial R] :
    reversal 2 R * (TauCeti.superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) R) * reversal 2 R ≠
      TauCeti.superdiagonalShift 2 := by
  rw [reversal_mul_superdiagonalShift_mul_reversal]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [transpose_apply, TauCeti.superdiagonalShift_apply, TauCeti.superdiagonalShift_apply] at h01
  simp at h01

/-- Explicit `Fin 2` witness over `ℤ` separating `Matrix.antitranspose` from
`Matrix.transpose`. -/
private theorem antitranspose_ne_transpose_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.antitranspose ≠ Aᵀ := by
  refine ⟨Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [antitranspose_apply, transpose_apply] at h00
  simp at h00

end PaperLib.Matrix
