/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Vieta
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Descending-Column Bézout Matrices and Companion Row Evaluation

This module develops the theory of order-$n$ descending-column Bézout matrices
$\mathrm{Bez}_n(A, B) \in R^{n \times n}$ associated to univariate polynomials $A, B \in R[X]$
over rings and commutative rings, together with their divided-difference generating identities,
root-vector evaluation formulas, common-root determinantal singularity, and Frobenius
companion-matrix row evaluation. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Over an arbitrary ring `R`, `PaperLib.Polynomial.descBezoutMatrix n A B` has $(i, j)$-entry
  $\sum_{s = 0}^{\min(i, j)} (a_{n - j + s} b_{i - s} - a_{i - s} b_{n - j + s})$, is biadditive,
  and commutes with ring homomorphisms (`PaperLib.Polynomial.descBezoutMatrix_map`).
- Over a commutative ring `R`, `PaperLib.Polynomial.descBezoutMatrix n A B` is $R$-bilinear
  (`PaperLib.Polynomial.descBezoutMatrix_smul_left`,
  `PaperLib.Polynomial.descBezoutMatrix_smul_right`), skew-symmetric
  (`PaperLib.Polynomial.descBezoutMatrix_swap`), vanishes on the diagonal
  (`PaperLib.Polynomial.descBezoutMatrix_self`), is persymmetric across the anti-diagonal
  (`PaperLib.Polynomial.descBezoutMatrix_persymm`), and satisfies the bivariate divided-difference
  generating identity
  `(C X - Y) * ∑ i, ∑ j, C (C (descBezoutMatrix n A B i j)) * Y ^ i.1 * C (X ^ (n - 1 - j.1))`
  `= C A * B.map C - A.map C * C B` whenever $\deg A, \deg B \le n$
  (`PaperLib.Polynomial.descBezoutMatrix_bivariate_generating`) as well as its univariate
  specialization at $Y = y$ (`PaperLib.Polynomial.descBezoutMatrix_eval_generating`).
- When $A(X) = a_0 \prod_{k = 1}^n (X - \alpha_k)$ splits over `R` and $\deg B \le n$, multiplying
  `PaperLib.Polynomial.descBezoutMatrix n A B` on the left by the Vandermonde row vector
  $(1, \alpha_m, \dots, \alpha_m^{n - 1})$ evaluates to the signed elementary symmetric polynomials
  of the remaining roots (`PaperLib.Polynomial.vecMul_descBezoutMatrix_eq_coeff`,
  `PaperLib.Polynomial.vecMul_descBezoutMatrix_eq_esymm`), complemented by the alternating
  root-exclusion expansion `PaperLib.Polynomial.esymm_erase_eq_sum_alt` and common-root singularity
  `PaperLib.Polynomial.det_descBezoutMatrix_eq_zero_of_isRoot`.
- For the companion matrix of $u^{-1} A$ with $u \in R^\times$ and $a_n = u$, the polynomial
  Vandermonde row `PaperLib.Matrix.vandermondeRow n (X : R[X])` satisfies the entrywise
  divisibility congruence $A \mid (\bar{X} H(C_A) - H(X) \bar{X})_j$
  (`PaperLib.Matrix.dvd_vandermondeRow_mul_companion_sub`,
  `PaperLib.Matrix.dvd_vandermondeRow_mul_aeval_companion_sub`) and specializes at any root
  $\alpha$ of $A$ to the left-eigenvector relation $\bar{\alpha} H(C_A) = H(\alpha) \bar{\alpha}$
  (`PaperLib.Matrix.vandermondeRow_vecMul_aeval_companion_of_isRoot`).

## Main definitions

- `PaperLib.Polynomial.descBezoutMatrix`: order-$n$ descending-column Bézout matrix of univariate
  polynomials.
- `PaperLib.Matrix.vandermondeRow`: length-$n$ Vandermonde row vector $(1, x, \dots, x^{n - 1})$.

## Main results

- `PaperLib.Polynomial.descBezoutMatrix_add_left`, `PaperLib.Polynomial.descBezoutMatrix_add_right`,
  `PaperLib.Polynomial.descBezoutMatrix_smul_left`,
  `PaperLib.Polynomial.descBezoutMatrix_smul_right`,
  `PaperLib.Polynomial.descBezoutMatrix_zero_left`,
  `PaperLib.Polynomial.descBezoutMatrix_zero_right`, `PaperLib.Polynomial.descBezoutMatrix_swap`,
  `PaperLib.Polynomial.descBezoutMatrix_self`, `PaperLib.Polynomial.descBezoutMatrix_persymm`,
  `PaperLib.Polynomial.descBezoutMatrix_map`:
  bilinearity, skew-symmetry, persymmetry, and base-change functoriality.
- `PaperLib.Polynomial.descBezoutMatrix_bivariate_generating`,
  `PaperLib.Polynomial.descBezoutMatrix_eval_generating`: bivariate and univariate
  divided-difference generating identities.
- `PaperLib.Polynomial.vecMul_descBezoutMatrix_eq_coeff`,
  `PaperLib.Polynomial.vecMul_descBezoutMatrix_eq_esymm`,
  `PaperLib.Polynomial.esymm_erase_eq_sum_alt`,
  `PaperLib.Polynomial.det_descBezoutMatrix_eq_zero_of_isRoot`:
  root-vector evaluation via Vieta's elementary symmetric polynomials, alternating root-exclusion
  expansion, and common-root determinant vanishing.
- `PaperLib.Matrix.dvd_vandermondeRow_mul_companion_sub`,
  `PaperLib.Matrix.dvd_vandermondeRow_mul_aeval_companion_sub`,
  `PaperLib.Matrix.vandermondeRow_vecMul_aeval_companion_of_isRoot`:
  companion-matrix row evaluation and eigenvector identity.
- `PaperLib.Polynomial.det_descBezoutMatrix_int_common_root`,
  `PaperLib.Polynomial.det_descBezoutMatrix_int_coprime`,
  `PaperLib.Polynomial.det_descBezoutMatrix_int_coprime_ne_zero`:
  concrete integer Bézout determinant checks.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. IV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* G. Heinig and K. Rost, *Algebraic Methods for Toeplitz-like Matrices and Operators* (1984),
  Operator Theory: Advances and Applications 13, Birkhäuser, Basel, Part I, Ch. 1.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), 2nd ed., Cambridge University Press,
  §3.3.
* Hoon Hong, Jing Yang, *Subresultant of several univariate polynomials*, arXiv:2112.15370
  (2021) (source licensed under CC BY 4.0).

## Tags

Bézout matrix, companion matrix, Vandermonde row, divided difference, Vieta
-/

public section

namespace PaperLib

namespace Polynomial

open _root_.Polynomial
open scoped _root_.Polynomial.Bivariate _root_.Matrix

section Ring

variable {R : Type*} [Ring R]

/-- The order-$n$ Bézout matrix $\mathrm{Bez}_n(A, B) \in R^{n \times n}$ associated to univariate
polynomials $A, B \in R[X]$ over a ring $R$, with $(i, j)$-entry
$\sum_{s = 0}^{\min(i, j)} (a_{n - j + s} b_{i - s} - a_{i - s} b_{n - j + s})$. -/
@[expose]
def descBezoutMatrix (n : ℕ) (A B : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    ∑ s ∈ Finset.range (min i.val j.val + 1),
      (A.coeff (n - j.val + s) * B.coeff (i.val - s) -
        A.coeff (i.val - s) * B.coeff (n - j.val + s))

/-- Definitional unfolding of `PaperLib.Polynomial.descBezoutMatrix`. -/
lemma descBezoutMatrix_def (n : ℕ) (A B : R[X]) :
    descBezoutMatrix n A B =
      Matrix.of fun i j ↦
        ∑ s ∈ Finset.range (min i.val j.val + 1),
          (A.coeff (n - j.val + s) * B.coeff (i.val - s) -
            A.coeff (i.val - s) * B.coeff (n - j.val + s)) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Polynomial.descBezoutMatrix`. -/
@[grind =]
lemma descBezoutMatrix_apply (n : ℕ) (A B : R[X]) (i j : Fin n) :
    descBezoutMatrix n A B i j =
      ∑ s ∈ Finset.range (min i.val j.val + 1),
        (A.coeff (n - j.val + s) * B.coeff (i.val - s) -
          A.coeff (i.val - s) * B.coeff (n - j.val + s)) :=
  rfl

/-- Additivity of `PaperLib.Polynomial.descBezoutMatrix` in its first polynomial argument. -/
theorem descBezoutMatrix_add_left (n : ℕ) (A₁ A₂ B : R[X]) :
    descBezoutMatrix n (A₁ + A₂) B = descBezoutMatrix n A₁ B + descBezoutMatrix n A₂ B := by
  ext i j
  simp only [descBezoutMatrix_apply, Matrix.add_apply, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [add_mul, add_mul, add_sub_add_comm]

/-- Additivity of `PaperLib.Polynomial.descBezoutMatrix` in its second polynomial argument. -/
theorem descBezoutMatrix_add_right (n : ℕ) (A B₁ B₂ : R[X]) :
    descBezoutMatrix n A (B₁ + B₂) = descBezoutMatrix n A B₁ + descBezoutMatrix n A B₂ := by
  ext i j
  simp only [descBezoutMatrix_apply, Matrix.add_apply, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_add, mul_add, add_sub_add_comm]

/-- Left vanishing of `PaperLib.Polynomial.descBezoutMatrix` at the zero polynomial. -/
@[simp]
theorem descBezoutMatrix_zero_left (n : ℕ) (B : R[X]) :
    descBezoutMatrix n 0 B = 0 := by
  ext i j
  simp [descBezoutMatrix_apply]

/-- Right vanishing of `PaperLib.Polynomial.descBezoutMatrix` at the zero polynomial. -/
@[simp]
theorem descBezoutMatrix_zero_right (n : ℕ) (A : R[X]) :
    descBezoutMatrix n A 0 = 0 := by
  ext i j
  simp [descBezoutMatrix_apply]

/-- Base-change functoriality of `PaperLib.Polynomial.descBezoutMatrix` under any ring
homomorphism. -/
theorem descBezoutMatrix_map {S : Type*} [Ring S] (φ : R →+* S) (n : ℕ) (A B : R[X]) :
    (descBezoutMatrix n A B).map φ = descBezoutMatrix n (A.map φ) (B.map φ) := by
  ext i j
  simp only [Matrix.map_apply, descBezoutMatrix_apply, map_sum, map_sub, map_mul, coeff_map]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Left $R$-linearity of `PaperLib.Polynomial.descBezoutMatrix` with respect to scalar
multiplication. -/
theorem descBezoutMatrix_smul_left (n : ℕ) (c : R) (A B : R[X]) :
    descBezoutMatrix n (c • A) B = c • descBezoutMatrix n A B := by
  ext i j
  simp only [descBezoutMatrix_apply, Matrix.smul_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Right $R$-linearity of `PaperLib.Polynomial.descBezoutMatrix` with respect to scalar
multiplication. -/
theorem descBezoutMatrix_smul_right (n : ℕ) (c : R) (A B : R[X]) :
    descBezoutMatrix n A (c • B) = c • descBezoutMatrix n A B := by
  ext i j
  simp only [descBezoutMatrix_apply, Matrix.smul_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Skew-symmetry of `PaperLib.Polynomial.descBezoutMatrix` under swapping its polynomial
arguments. -/
theorem descBezoutMatrix_swap (n : ℕ) (A B : R[X]) :
    descBezoutMatrix n B A = -descBezoutMatrix n A B := by
  ext i j
  simp only [descBezoutMatrix_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Diagonal vanishing of `PaperLib.Polynomial.descBezoutMatrix` when both polynomial arguments
coincide. -/
@[simp]
theorem descBezoutMatrix_self (n : ℕ) (A : R[X]) :
    descBezoutMatrix n A A = 0 := by
  ext i j
  simp only [descBezoutMatrix_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  ring

private lemma sum_Icc_add_anti {M : Type*} [AddCommGroup M] (a d : ℕ) (g : ℕ → M)
    (hneg : ∀ x ∈ Finset.Icc a (a + d), g (a + (a + d) - x) = -g x)
    (hmid : ∀ x ∈ Finset.Icc a (a + d), 2 * x = a + (a + d) → g x = 0) :
    ∑ x ∈ Finset.Icc a (a + d), g x = 0 := by
  match d with
  | 0 =>
    rw [add_zero, Finset.Icc_self, Finset.sum_singleton]
    exact hmid a (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (by omega)
  | 1 =>
    have hset : Finset.Icc a (a + 1) = {a, a + 1} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hset, Finset.sum_pair (by omega)]
    have h1 := hneg a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have heq : a + (a + 1) - a = a + 1 := by omega
    rw [heq] at h1
    rw [h1, add_neg_cancel]
  | d + 2 =>
    have hsub : Finset.Icc (a + 1) (a + 1 + d) ⊆ Finset.Icc a (a + (d + 2)) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hsplit : Finset.Icc a (a + (d + 2)) =
        insert a (insert (a + (d + 2)) (Finset.Icc (a + 1) (a + 1 + d))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hmid_sum : ∑ x ∈ Finset.Icc (a + 1) (a + 1 + d), g x = 0 := by
      refine sum_Icc_add_anti (a + 1) d g (fun x hx ↦ ?_) (fun x hx h2 ↦ ?_)
      · have heq : (a + 1) + (a + 1 + d) - x = a + (a + (d + 2)) - x := by omega
        rw [heq]
        exact hneg x (hsub hx)
      · exact hmid x (hsub hx) (by omega)
    have hend := hneg a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have heq : a + (a + (d + 2)) - a = a + (d + 2) := by omega
    rw [heq] at hend
    rw [hmid_sum, add_zero, hend, add_neg_cancel]

private lemma sum_Icc_anti {M : Type*} [AddCommGroup M] (a b : ℕ) (g : ℕ → M)
    (hneg : ∀ x ∈ Finset.Icc a b, g (a + b - x) = -g x)
    (hmid : ∀ x ∈ Finset.Icc a b, 2 * x = a + b → g x = 0) :
    ∑ x ∈ Finset.Icc a b, g x = 0 := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact sum_Icc_add_anti a d g hneg hmid
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]

private lemma descBezoutMatrix_eq_sum_Icc (n : ℕ) (A B : R[X]) (i j : Fin n) :
    descBezoutMatrix n A B i j =
      ∑ v ∈ Finset.Icc (i.val - j.val) i.val,
        (A.coeff (n + i.val - j.val - v) * B.coeff v -
          A.coeff v * B.coeff (n + i.val - j.val - v)) := by
  rw [descBezoutMatrix_apply]
  refine Finset.sum_bij (fun s _ ↦ i.val - s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.mem_Icc]
    omega
  · intro s₁ hs₁ s₂ hs₂ h
    rw [Finset.mem_range] at hs₁ hs₂
    omega
  · intro v hv
    rw [Finset.mem_Icc] at hv
    refine ⟨i.val - v, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  · intro s hs
    rw [Finset.mem_range] at hs
    have hj : j.val < n := j.isLt
    have heq : n - j.val + s = n + i.val - j.val - (i.val - s) := by omega
    rw [heq]

private lemma descBezoutMatrix_persymm_of_le (n : ℕ) (A B : R[X]) {i j : Fin n}
    (hij : i.val ≤ n - 1 - j.val) :
    descBezoutMatrix n A B (Fin.rev j) (Fin.rev i) = descBezoutMatrix n A B i j := by
  -- Step 1: Reindex both entries as interval sums over `v`.
  rw [descBezoutMatrix_eq_sum_Icc, descBezoutMatrix_eq_sum_Icc]
  have hj : j.val < n := j.isLt
  have hrev_i : (Fin.rev i).val = n - (i.val + 1) := Fin.val_rev i
  have hrev_j : (Fin.rev j).val = n - (j.val + 1) := Fin.val_rev j
  have hlow : (Fin.rev j).val - (Fin.rev i).val = i.val - j.val := by omega
  have hsum : n + (Fin.rev j).val - (Fin.rev i).val = n + i.val - j.val := by omega
  simp_rw [hsum]
  rw [hlow, hrev_j]
  -- Step 2: Split `[i - j, n - 1 - j]` at `i` and cancel the antisymmetric tail.
  have hunion : Finset.Icc (i.val - j.val) (n - (j.val + 1)) =
      Finset.Icc (i.val - j.val) i.val ∪ Finset.Icc (i.val + 1) (n - (j.val + 1)) := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (i.val - j.val) i.val)
      (Finset.Icc (i.val + 1) (n - (j.val + 1))) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_Icc] at hv₁ hv₂
    omega
  rw [hunion, Finset.sum_union hdisj, add_eq_left]
  refine sum_Icc_anti (i.val + 1) (n - (j.val + 1)) _ (fun v hv ↦ ?_) (fun v hv h2 ↦ ?_)
  · rw [Finset.mem_Icc] at hv
    have hab : i.val + 1 + (n - (j.val + 1)) - v = n + i.val - j.val - v := by omega
    have hrefl : n + i.val - j.val - (n + i.val - j.val - v) = v := by omega
    rw [hab, hrefl]
    ring
  · rw [Finset.mem_Icc] at hv
    have hmid : n + i.val - j.val - v = v := by omega
    rw [hmid, sub_self]

/-- Persymmetry of `PaperLib.Polynomial.descBezoutMatrix` across the anti-diagonal: swapping and
reversing indices via `Fin.rev` leaves the $(i, j)$-entry unchanged. -/
theorem descBezoutMatrix_persymm (n : ℕ) (A B : R[X]) (i j : Fin n) :
    descBezoutMatrix n A B (Fin.rev j) (Fin.rev i) = descBezoutMatrix n A B i j := by
  by_cases hij : i.val ≤ n - 1 - j.val
  · exact descBezoutMatrix_persymm_of_le n A B hij
  · have hij' : (Fin.rev j).val ≤ n - 1 - (Fin.rev i).val := by
      rw [Fin.val_rev, Fin.val_rev]
      omega
    have h := descBezoutMatrix_persymm_of_le n A B hij'
    rw [Fin.rev_rev, Fin.rev_rev] at h
    exact h.symm

private def bezoutTerm (A B : R[X]) (u v : ℕ) : R :=
  A.coeff u * B.coeff v - A.coeff v * B.coeff u

private lemma bezoutTerm_swap (A B : R[X]) (u v : ℕ) :
    bezoutTerm A B v u = -bezoutTerm A B u v := by
  dsimp [bezoutTerm]
  ring

private lemma bezoutTerm_self (A B : R[X]) (u : ℕ) :
    bezoutTerm A B u u = 0 := by
  dsimp [bezoutTerm]
  ring

private lemma sum_range_bezoutTerm_eq_zero (A B : R[X]) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ s ∈ Finset.range (b + 1 - a), bezoutTerm A B (a + s) (b - s) = 0 := by
  by_cases hrem : b + 1 - a = 0
  · rw [hrem, Finset.range_zero, Finset.sum_empty]
  · have hbij : ∑ s ∈ Finset.range (b + 1 - a), bezoutTerm A B (a + s) (b - s) =
        ∑ u ∈ Finset.Icc a b, bezoutTerm A B u (a + b - u) := by
      refine Finset.sum_bij (fun s _ ↦ a + s) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_range] at hs
        rw [Finset.mem_Icc]
        omega
      · intro s₁ _ s₂ _ h
        omega
      · intro u hu
        rw [Finset.mem_Icc] at hu
        refine ⟨u - a, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs
        rw [Finset.mem_range] at hs
        congr 1
        omega
    rw [hbij]
    refine sum_Icc_anti a b _ (fun u hu ↦ ?_) (fun u _ h2 ↦ ?_)
    · rw [Finset.mem_Icc] at hu
      have hsub : a + b - (a + b - u) = u := by omega
      rw [hsub, bezoutTerm_swap]
    · have hmid : a + b - u = u := by omega
      rw [hmid, bezoutTerm_self]

private def bezoutCoeffAux (n : ℕ) (A B : R[X]) (i k : ℕ) : R :=
  if i < n ∧ k < n then
    ∑ s ∈ Finset.range (min i (n - 1 - k) + 1), bezoutTerm A B (k + 1 + s) (i - s)
  else 0

private def shiftPred {M : Type*} [Zero M] (f : ℕ → M) : ℕ → M
  | 0 => 0
  | n + 1 => f n

private lemma coeff_coeff_bezoutSum (n : ℕ) (A B : R[X]) (i k : ℕ) :
    ((∑ i₀ : Fin n, ∑ j : Fin n,
        C (C (descBezoutMatrix n A B i₀ j)) * (X : R[X][Y]) ^ i₀.val *
          C ((X : R[X]) ^ (n - 1 - j.val))).coeff i).coeff k =
      bezoutCoeffAux n A B i k := by
  have hsum : (∑ i₀ : Fin n, ∑ j : Fin n,
      C (C (descBezoutMatrix n A B i₀ j)) * (X : R[X][Y]) ^ i₀.val *
        C ((X : R[X]) ^ (n - 1 - j.val))) =
      ∑ i₀ : Fin n, C (∑ j : Fin n, C (descBezoutMatrix n A B i₀ j) * X ^ (n - 1 - j.val)) *
        (X : R[X][Y]) ^ i₀.val := by
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, C_pow]
    ring
  rw [hsum, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [↓reduceIte, finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hk : k < n
      · rw [Finset.sum_eq_single ⟨n - 1 - k, by omega⟩]
        · have hk_eq : n - 1 - (n - 1 - k) = k := by omega
          simp only [hk_eq, ↓reduceIte, descBezoutMatrix_apply, bezoutCoeffAux, hi, hk, and_self]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hidx : n - (n - 1 - k) + s = k + 1 + s := by omega
          rw [hidx]
          rfl
        · intro j _ hjne
          have hj : j.val < n := j.isLt
          rw [ite_eq_right]
          intro hkj
          apply hjne
          ext
          dsimp only
          omega
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero, bezoutCoeffAux, ite_eq_right (by omega)]
        intro j _
        have hj : j.val < n := j.isLt
        rw [ite_eq_right]
        omega
    · intro i₀ _ hine
      rw [ite_eq_right]
      intro hii₀
      exact hine (Fin.ext hii₀.symm)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_zero, coeff_zero, bezoutCoeffAux, ite_eq_right (by omega)]
    intro i₀ _
    have hi₀ : i₀.val < n := i₀.isLt
    rw [ite_eq_right]
    omega

private lemma bezoutCoeffAux_step (n : ℕ) (A B : R[X]) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    shiftPred (fun m ↦ bezoutCoeffAux n A B i m) k -
      shiftPred (fun m ↦ bezoutCoeffAux n A B m k) i =
      bezoutTerm A B k i := by
  rcases i with _ | i' <;> rcases k with _ | k'
  · simp [shiftPred, bezoutTerm_self]
  · have hk' : k' < n := by omega
    have h0 : 0 < n := by omega
    simp [shiftPred, bezoutCoeffAux, h0, hk']
  · have hi' : i' < n := by omega
    have h0 : 0 < n := by omega
    simp only [shiftPred, bezoutCoeffAux, hi', h0, and_self, ↓reduceIte, tsub_zero, zero_sub]
    have hmin : min i' (n - 1) = i' := Nat.min_eq_left (by omega)
    rw [hmin, Finset.sum_range_succ]
    have hvan : ∑ s ∈ Finset.range i', bezoutTerm A B (0 + 1 + s) (i' - s) = 0 := by
      simpa only [zero_add, Nat.add_sub_cancel] using
        sum_range_bezoutTerm_eq_zero A B (a := 1) (b := i') (by omega)
    rw [hvan, zero_add, Nat.sub_self, zero_add, bezoutTerm_swap, neg_neg, Nat.add_comm 1 i']
  · by_cases hi_lt : i' + 1 < n
    · by_cases hk_lt : k' + 1 < n
      · -- Interior step: the two shifted sums telescope directly.
        have hi' : i' < n := by omega
        have hk' : k' < n := by omega
        simp only [shiftPred, bezoutCoeffAux, hi_lt, hk', hi', hk_lt, and_self, ↓reduceIte]
        have hmin : min (i' + 1) (n - 1 - k') + 1 = (min i' (n - 1 - (k' + 1)) + 1) + 1 := by
          omega
        rw [hmin, Finset.sum_range_succ']
        have htail : ∑ x ∈ Finset.range (min i' (n - 1 - (k' + 1)) + 1),
            bezoutTerm A B (k' + 1 + (x + 1)) (i' + 1 - (x + 1)) =
            ∑ s ∈ Finset.range (min i' (n - 1 - (k' + 1)) + 1),
              bezoutTerm A B (k' + 1 + 1 + s) (i' - s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 1 <;> omega
        rw [htail, add_zero, tsub_zero, add_sub_cancel_left]
      · -- Upper `k`-boundary (`k = n`): only the `s = 0` term survives.
        have hk_eq : k' + 1 = n := by omega
        have hk' : k' < n := by omega
        simp only [shiftPred, bezoutCoeffAux, hi_lt, hk', and_self, ↓reduceIte, hk_eq, lt_irrefl,
          and_false, sub_zero]
        have hsub : n - 1 - k' = 0 := by omega
        rw [hsub, Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton, add_zero,
          tsub_zero]
    · have hi_eq : i' + 1 = n := by omega
      by_cases hk_lt : k' + 1 < n
      · -- Upper `i`-boundary (`i = n`): antisymmetry cancels the lower prefix.
        have hi' : i' < n := by omega
        simp only [shiftPred, bezoutCoeffAux, hi_eq, lt_irrefl, false_and, ↓reduceIte, hi',
          hk_lt, and_self, zero_sub]
        have hmin : min i' (n - 1 - (k' + 1)) = n - 1 - (k' + 1) := Nat.min_eq_right (by omega)
        have hrange : min i' (n - 1 - (k' + 1)) + 1 = (n - 1 - (k' + 1)) + 1 := by omega
        rw [hrange, Finset.sum_range_succ]
        have hvan : ∑ s ∈ Finset.range (n - 1 - (k' + 1)),
            bezoutTerm A B (k' + 1 + 1 + s) (i' - s) = 0 := by
          have h := sum_range_bezoutTerm_eq_zero A B (a := k' + 2) (b := n - 1) (by omega)
          have hlen : n - 1 + 1 - (k' + 2) = n - 1 - (k' + 1) := by omega
          rw [hlen] at h
          refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h
          rw [show k' + 1 + 1 + s = k' + 2 + s by omega, show i' - s = n - 1 - s by omega]
        rw [hvan, zero_add]
        have hidx1 : k' + 1 + 1 + (n - 1 - (k' + 1)) = n := by omega
        have hidx2 : i' - (n - 1 - (k' + 1)) = k' + 1 := by omega
        rw [hidx1, hidx2, bezoutTerm_swap, neg_neg]
      · -- Corner (`i = n`, `k = n`): both sides vanish.
        have hk_eq : k' + 1 = n := by omega
        simp only [shiftPred, bezoutCoeffAux, hi_eq, hk_eq, lt_irrefl, false_and, and_false,
          ↓reduceIte, sub_zero]
        exact (bezoutTerm_self A B n).symm

/-- Bivariate divided-difference generating identity for `PaperLib.Polynomial.descBezoutMatrix` in
`R[X][Y]`: for polynomials $A, B \in R[X]$ of degree at most $n$, multiplying the generating
polynomial of $\mathrm{Bez}_n(A, B)$ by $X - Y$ equals $A(X) B(Y) - A(Y) B(X)$. -/
theorem descBezoutMatrix_bivariate_generating {n : ℕ} {A B : R[X]}
    (hA : A.degree ≤ (n : ℕ)) (hB : B.degree ≤ (n : ℕ)) :
    (C (X : R[X]) - (X : R[X][Y])) *
        ∑ i : Fin n, ∑ j : Fin n,
          C (C (descBezoutMatrix n A B i j)) * (X : R[X][Y]) ^ i.val *
            C ((X : R[X]) ^ (n - 1 - j.val)) =
      C A * B.map C - A.map C * C B := by
  -- Step 1: Identify the `(i, k)`-coefficient of both sides in `R[X][Y]`.
  set P : R[X][Y] := ∑ i : Fin n, ∑ j : Fin n,
    C (C (descBezoutMatrix n A B i j)) * (X : R[X][Y]) ^ i.val * C ((X : R[X]) ^ (n - 1 - j.val))
  ext i k
  have hlhs_i : ((C (X : R[X]) - (X : R[X][Y])) * P).coeff i =
      X * P.coeff i - shiftPred P.coeff i := by
    rw [sub_mul, coeff_sub, coeff_C_mul]
    rcases i with _ | i'
    · rw [coeff_X_mul_zero]
      rfl
    · rw [coeff_X_mul]
      rfl
  have hlhs_ik : (((C (X : R[X]) - (X : R[X][Y])) * P).coeff i).coeff k =
      shiftPred (fun m ↦ bezoutCoeffAux n A B i m) k -
        shiftPred (fun m ↦ bezoutCoeffAux n A B m k) i := by
    rw [hlhs_i, coeff_sub]
    congr 1
    · rcases k with _ | k'
      · rw [coeff_X_mul_zero]
        rfl
      · rw [coeff_X_mul, coeff_coeff_bezoutSum]
        rfl
    · rcases i with _ | i'
      · rw [shiftPred, coeff_zero]
        rfl
      · rw [shiftPred, coeff_coeff_bezoutSum]
        rfl
  have hrhs_ik : ((C A * B.map C - A.map C * C B).coeff i).coeff k = bezoutTerm A B k i := by
    rw [coeff_sub, coeff_C_mul, mul_comm (A.map C) (C B), coeff_C_mul, coeff_sub,
      coeff_map, coeff_map, mul_comm A (C (B.coeff i)), coeff_C_mul,
      mul_comm B (C (A.coeff i)), coeff_C_mul]
    dsimp [bezoutTerm]
    ring
  rw [hlhs_ik, hrhs_ik]
  -- Step 2: Check `[0, n] × [0, n]` via `bezoutCoeffAux_step` and kill coefficients beyond `n`.
  by_cases hi : i ≤ n
  · by_cases hk : k ≤ n
    · exact bezoutCoeffAux_step n A B hi hk
    · have hnk : (n : WithBot ℕ) < (k : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
      have hBk : B.coeff k = 0 := coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hB hnk)
      have hAk : A.coeff k = 0 := coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hA hnk)
      rcases k with _ | k'
      · omega
      · have hk'_ge : ¬ (k' < n) := by omega
        have h1 : shiftPred (fun m ↦ bezoutCoeffAux n A B i m) (k' + 1) = 0 := by
          simp [shiftPred, bezoutCoeffAux, hk'_ge]
        have h2 : shiftPred (fun m ↦ bezoutCoeffAux n A B m (k' + 1)) i = 0 := by
          rcases i with _ | i'
          · rfl
          · simp [shiftPred, bezoutCoeffAux, show ¬ (k' + 1 < n) by omega]
        rw [h1, h2, sub_self]
        dsimp [bezoutTerm]
        rw [hAk, hBk, zero_mul, mul_zero, sub_self]
  · have hni : (n : WithBot ℕ) < (i : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
    have hBi : B.coeff i = 0 := coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hB hni)
    have hAi : A.coeff i = 0 := coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hA hni)
    rcases i with _ | i'
    · omega
    · have hi'_ge : ¬ (i' < n) := by omega
      have h1 : shiftPred (fun m ↦ bezoutCoeffAux n A B (i' + 1) m) k = 0 := by
        rcases k with _ | k'
        · rfl
        · simp [shiftPred, bezoutCoeffAux, show ¬ (i' + 1 < n) by omega]
      have h2 : shiftPred (fun m ↦ bezoutCoeffAux n A B m k) (i' + 1) = 0 := by
        simp [shiftPred, bezoutCoeffAux, hi'_ge]
      rw [h1, h2, sub_self]
      dsimp [bezoutTerm]
      rw [hAi, hBi, mul_zero, zero_mul, sub_self]

/-- Univariate divided-difference generating identity for `PaperLib.Polynomial.descBezoutMatrix`
obtained by specializing the second variable at $y \in R$. -/
theorem descBezoutMatrix_eval_generating {n : ℕ} {A B : R[X]}
    (hA : A.degree ≤ (n : ℕ)) (hB : B.degree ≤ (n : ℕ)) (y : R) :
    (X - C y) *
        ∑ j : Fin n, C (∑ i : Fin n, y ^ i.val * descBezoutMatrix n A B i j) * X ^ (n - 1 - j.val) =
      C (B.eval y) * A - C (A.eval y) * B := by
  have h := congrArg (_root_.Polynomial.eval (C y))
    (descBezoutMatrix_bivariate_generating hA hB)
  have hlhs : _root_.Polynomial.eval (C y)
      ((C (X : R[X]) - (X : R[X][Y])) *
        ∑ i : Fin n, ∑ j : Fin n,
          C (C (descBezoutMatrix n A B i j)) * (X : R[X][Y]) ^ i.val *
            C ((X : R[X]) ^ (n - 1 - j.val))) =
      (X - C y) *
        ∑ j : Fin n, C (∑ i : Fin n, y ^ i.val * descBezoutMatrix n A B i j) * X ^ (n - 1 -
            j.val) := by
    rw [eval_mul, eval_sub, eval_C, eval_X]
    simp_rw [eval_finsetSum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_X, ← C_pow, ← C_mul,
      mul_comm (descBezoutMatrix n A B i j) (y ^ i.val)]
  have hrhs : _root_.Polynomial.eval (C y) (C A * B.map C - A.map C * C B) =
      C (B.eval y) * A - C (A.eval y) * B := by
    have heval_map : ∀ P : R[X], _root_.Polynomial.eval (C y) (P.map C) = C (P.eval y) := by
      intro P
      induction P using _root_.Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial m a => simp
    simp only [eval_sub, eval_mul, eval_C, heval_map, mul_comm]
  rw [← hlhs, h, hrhs]

private lemma degree_C_mul_le' {S : Type*} [Semiring S] (a : S) (p : S[X]) :
    (C a * p).degree ≤ p.degree :=
  le_trans (degree_mul_le (C a) p)
    (le_trans (add_le_add (degree_C_le : (C a).degree ≤ 0) le_rfl) (zero_add p.degree).le)

private lemma coeff_sum_C_mul_X_pow_rev {n : ℕ} (v : Fin n → R) (j : Fin n) :
    (∑ l : Fin n, C (v l) * X ^ (n - 1 - l.val)).coeff (n - 1 - j.val) = v j := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
  · intro l _ hlj
    rw [ite_eq_right]
    intro heq
    have hl : l.val < n := l.isLt
    have hj : j.val < n := j.isLt
    exact absurd (Fin.ext (by omega)) hlj
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Row-vector evaluation of `PaperLib.Polynomial.descBezoutMatrix n A B` against the Vandermonde
power vector $(1, \alpha_m, \dots, \alpha_m^{n - 1})$ of a root $\alpha_m$ of
$A(X) = a_0 \prod_k (X - \alpha_k)$, expressed as the $(n - 1 - j)$-th coefficient of
$\prod_{k \ne m} (X - \alpha_k)$. -/
theorem vecMul_descBezoutMatrix_eq_coeff {n : ℕ} {A B : R[X]} {a₀ : R} {α : Fin n → R}
    (hA : A = C a₀ * ∏ k : Fin n, (X - C (α k))) (hB : B.degree ≤ (n : ℕ))
    (m : Fin n) (j : Fin n) :
    ((fun i : Fin n ↦ α m ^ i.val) ᵥ* descBezoutMatrix n A B) j =
      a₀ * B.eval (α m) * (∏ k ∈ Finset.univ.erase m, (X - C (α k))).coeff (n - 1 - j.val) := by
  -- Step 1: Establish `A.degree ≤ n` and `A.eval (α m) = 0`, then specialize the generating law.
  have hA_deg : A.degree ≤ (n : ℕ) := by
    rw [hA]
    refine le_trans (degree_C_mul_le' a₀ (∏ k : Fin n, (X - C (α k))))
      (le_trans (degree_prod_le Finset.univ (fun k : Fin n ↦ X - C (α k))) ?_)
    have hsum_deg : ∑ k : Fin n, (X - C (α k)).degree ≤ ∑ _k : Fin n, (1 : WithBot ℕ) :=
      Finset.sum_le_sum fun k _ ↦ degree_X_sub_C_le (α k)
    refine le_trans hsum_deg ?_
    simp
  have hA_eval : A.eval (α m) = 0 := by
    rw [hA, eval_mul, eval_C, eval_prod]
    have hprod : ∏ k : Fin n, (X - C (α k)).eval (α m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
    rw [hprod, mul_zero]
  have hgen := descBezoutMatrix_eval_generating hA_deg hB (α m)
  rw [hA_eval, map_zero, zero_mul, sub_zero] at hgen
  -- Step 2: Cancel the monic factor `(X - C (α m))` and extract the `(n - 1 - j)`-th coefficient.
  have hsplit : ∏ k : Fin n, (X - C (α k)) =
      (X - C (α m)) * ∏ k ∈ Finset.univ.erase m, (X - C (α k)) :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ X - C (α k)) (Finset.mem_univ m)).symm
  have hrhs : C (B.eval (α m)) * A =
      (X - C (α m)) *
        (C (a₀ * B.eval (α m)) * ∏ k ∈ Finset.univ.erase m, (X - C (α k))) := by
    rw [hA, hsplit, map_mul]
    ring
  rw [hrhs] at hgen
  have hpoly : ∑ l : Fin n,
      C (∑ i : Fin n, α m ^ i.val * descBezoutMatrix n A B i l) * X ^ (n - 1 - l.val) =
      C (a₀ * B.eval (α m)) * ∏ k ∈ Finset.univ.erase m, (X - C (α k)) :=
    (monic_X_sub_C (α m)).isRegular.left hgen
  have hcoeff := congrArg (fun P : R[X] ↦ P.coeff (n - 1 - j.val)) hpoly
  rw [coeff_sum_C_mul_X_pow_rev, coeff_C_mul] at hcoeff
  rw [Matrix.vecMul, dotProduct]
  exact hcoeff

/-- Root-vector evaluation of `PaperLib.Polynomial.descBezoutMatrix n A B` against
$(1, \alpha_m, \dots, \alpha_m^{n - 1})$ for a split polynomial $A(X) = a_0 \prod_k (X - \alpha_k)$,
expressed via the $j$-th elementary symmetric polynomial of $(\alpha_k)_{k \ne m}$. -/
theorem vecMul_descBezoutMatrix_eq_esymm {n : ℕ} {A B : R[X]} {a₀ : R} {α : Fin n → R}
    (hA : A = C a₀ * ∏ k : Fin n, (X - C (α k))) (hB : B.degree ≤ (n : ℕ))
    (m : Fin n) (j : Fin n) :
    ((fun i : Fin n ↦ α m ^ i.val) ᵥ* descBezoutMatrix n A B) j =
      (-1) ^ j.val * a₀ * B.eval (α m) * ((Finset.univ.erase m).val.map α).esymm j.val := by
  rw [vecMul_descBezoutMatrix_eq_coeff hA hB m j]
  have hprod : ∏ k ∈ Finset.univ.erase m, (X - C (α k)) =
      (((Finset.univ.erase m).val.map α).map fun t ↦ X - C t).prod := by
    rw [Multiset.map_map, Function.comp_def, Finset.prod_map_val]
  have hcard : Multiset.card ((Finset.univ.erase m).val.map α) = n - 1 := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin]
  have hj : j.val < n := j.isLt
  have hk_le : n - 1 - j.val ≤ Multiset.card ((Finset.univ.erase m).val.map α) := by omega
  rw [hprod, Multiset.prod_X_sub_C_coeff _ hk_le, hcard]
  have hsub : n - 1 - (n - 1 - j.val) = j.val := by omega
  rw [hsub]
  ring

private lemma multiset_esymm_cons (a : R) (s : Multiset R) (j : ℕ) :
    (a ::ₘ s).esymm (j + 1) = a * s.esymm j + s.esymm (j + 1) := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def]
  simp_rw [Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left, add_comm]
  rfl

/-- Alternating expansion of the $j$-th elementary symmetric polynomial of $(\alpha_k)_{k \ne m}$
in terms of the elementary symmetric polynomials of the full tuple $(\alpha_1, \dots, \alpha_n)$
and powers of $\alpha_m$. -/
theorem esymm_erase_eq_sum_alt {n : ℕ} (α : Fin n → R) (m : Fin n) (j : ℕ) (hj : j < n) :
    ((Finset.univ.erase m).val.map α).esymm j =
      ∑ k ∈ Finset.range (j + 1),
        (-1) ^ k * (Finset.univ.val.map α).esymm (j - k) * α m ^ k := by
  let s : Multiset R := (Finset.univ.erase m).val.map α
  have hcons : Finset.univ.val.map α = α m ::ₘ s := by
    have herase : Finset.univ = insert m (Finset.univ.erase m) :=
      (Finset.insert_erase (Finset.mem_univ m)).symm
    conv_lhs => rw [herase]
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase m Finset.univ), Multiset.map_cons]
  change s.esymm j =
    ∑ k ∈ Finset.range (j + 1), (-1) ^ k * (Finset.univ.val.map α).esymm (j - k) * α m ^ k
  rw [hcons]
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hs_succ : s.esymm (j + 1) = (α m ::ₘ s).esymm (j + 1) - α m * s.esymm j :=
      eq_sub_of_add_eq' (multiset_esymm_cons (α m) s j).symm
    have hrhs : ∑ k ∈ Finset.range (j + 1 + 1),
        (-1) ^ k * (α m ::ₘ s).esymm (j + 1 - k) * α m ^ k =
        (α m ::ₘ s).esymm (j + 1) -
          ∑ k ∈ Finset.range (j + 1),
            (-1) ^ k * (α m ::ₘ s).esymm (j - k) * α m ^ (k + 1) := by
      rw [Finset.sum_range_succ', add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [pow_zero, one_mul, tsub_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ, pow_succ]
      ring
    rw [hs_succ, ih (Nat.lt_of_succ_lt hj), hrhs, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Common-root singularity: if $n \ge 1$ and $A, B \in R[X]$ of degree at most $n$ share a common
root $r \in R$, then $\det \mathrm{Bez}_n(A, B) = 0$. -/
theorem det_descBezoutMatrix_eq_zero_of_isRoot {n : ℕ} (hn : 1 ≤ n) {A B : R[X]}
    (hA : A.degree ≤ (n : ℕ)) (hB : B.degree ≤ (n : ℕ)) {r : R}
    (hrA : A.eval r = 0) (hrB : B.eval r = 0) :
    (descBezoutMatrix n A B).det = 0 := by
  have hgen := descBezoutMatrix_eval_generating hA hB r
  rw [hrA, hrB, map_zero, zero_mul, zero_mul, sub_zero] at hgen
  have hzero_poly : ∑ j : Fin n,
      C (∑ i : Fin n, r ^ i.val * descBezoutMatrix n A B i j) * X ^ (n - 1 - j.val) = 0 := by
    apply (monic_X_sub_C r).isRegular.left
    dsimp only
    rw [mul_zero]
    exact hgen
  have hvec : (fun i : Fin n ↦ r ^ i.val) ᵥ* descBezoutMatrix n A B = 0 := by
    ext j
    have hcoeff := congrArg (fun P : R[X] ↦ P.coeff (n - 1 - j.val)) hzero_poly
    rw [coeff_zero, coeff_sum_C_mul_X_pow_rev] at hcoeff
    simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply] using hcoeff
  have hadj := congrArg (fun v : Fin n → R ↦ v ᵥ* (descBezoutMatrix n A B).adjugate) hvec
  rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
  have h0 := congrFun hadj ⟨0, hn⟩
  simpa [Matrix.vecMul, dotProduct, Matrix.one_apply] using h0

/-- Concrete integer Bézout witness with common root $1$:
$\det \mathrm{Bez}_2(X^2 - 1, X^2 - 3X + 2) = 0$. -/
theorem det_descBezoutMatrix_int_common_root :
    (descBezoutMatrix 2 (X ^ 2 - 1 : ℤ[X]) (X ^ 2 - 3 * X + 2)).det = 0 := by
  refine det_descBezoutMatrix_eq_zero_of_isRoot (by decide : 1 ≤ 2) ?_ ?_ (r := 1) ?_ ?_
  · compute_degree!
  · compute_degree!
  · norm_num
  · norm_num

/-- Concrete integer Bézout witness for coprime polynomials:
$\det \mathrm{Bez}_2(X^2 - 1, X + 2) = 3$. -/
theorem det_descBezoutMatrix_int_coprime :
    (descBezoutMatrix 2 (X ^ 2 - 1 : ℤ[X]) (X + 2)).det = 3 := by
  have h2 : (2 : ℤ[X]) = C 2 := (map_ofNat C 2).symm
  rw [h2, Matrix.det_fin_two]
  have h00 : descBezoutMatrix 2 (X ^ 2 - 1 : ℤ[X]) (X + C 2) 0 0 = 2 := by
    simp [descBezoutMatrix_apply, coeff_X_pow, coeff_one, coeff_X]
  have h01 : descBezoutMatrix 2 (X ^ 2 - 1 : ℤ[X]) (X + C 2) 0 1 = 1 := by
    simp [descBezoutMatrix_apply, coeff_X_pow, coeff_one, coeff_X]
  have h10 : descBezoutMatrix 2 (X ^ 2 - 1 : ℤ[X]) (X + C 2) 1 0 = 1 := by
    rw [descBezoutMatrix_apply]
    simp only [Fin.val_one, Fin.val_zero, Nat.min_eq_right (Nat.zero_le 1), zero_add,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
      coeff_sub, coeff_add, coeff_X_pow, coeff_one, coeff_X, coeff_C]
    norm_num
  have h11 : descBezoutMatrix 2 (X ^ 2 - 1 : ℤ[X]) (X + C 2) 1 1 = 2 := by
    rw [descBezoutMatrix_apply]
    simp only [Fin.val_one, min_self, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_self, coeff_sub, coeff_add, coeff_X_pow, coeff_one, coeff_X, coeff_C]
    norm_num
  rw [h00, h01, h10, h11]
  norm_num

/-- Concrete integer Bézout non-singularity witness:
$\det \mathrm{Bez}_2(X^2 - 1, X + 2) \ne 0$. -/
theorem det_descBezoutMatrix_int_coprime_ne_zero :
    (descBezoutMatrix 2 (X ^ 2 - 1 : ℤ[X]) (X + 2)).det ≠ 0 := by
  rw [det_descBezoutMatrix_int_coprime]
  norm_num

end CommRing

end Polynomial

namespace Matrix

open _root_.Polynomial _root_.Matrix
open scoped _root_.Matrix

section Semiring

variable {R : Type*} [Semiring R]

/-- The length-$n$ Vandermonde row vector $(1, x, x^2, \dots, x^{n - 1}) \in R^n$. -/
@[expose]
def vandermondeRow (n : ℕ) (x : R) : Fin n → R :=
  fun i ↦ x ^ i.val

/-- Definitional unfolding of `PaperLib.Matrix.vandermondeRow`. -/
lemma vandermondeRow_def (n : ℕ) (x : R) :
    vandermondeRow n x = fun i ↦ x ^ i.val :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.vandermondeRow`. -/
@[grind =]
lemma vandermondeRow_apply (n : ℕ) (x : R) (i : Fin n) :
    vandermondeRow n x i = x ^ i.val :=
  rfl

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Row-evaluation congruence for the companion matrix $C_A$ of $u^{-1} A$: every entry of
$\bar{X} C_A - X \bar{X}$ is divisible by $A$ in $R[X]$. -/
theorem dvd_vandermondeRow_mul_companion_sub {n : ℕ} (hn : 1 ≤ n) {A : R[X]} {u : Rˣ}
    (hu : A.coeff n = u) (hdeg : A.degree ≤ (n : ℕ)) (j : Fin n) :
    A ∣ ((vandermondeRow n (X : R[X]) ᵥ* (companion n (C (↑u⁻¹ : R) * A)).map C) j -
      X * vandermondeRow n (X : R[X]) j) := by
  set P : R[X] := C (↑u⁻¹ : R) * A
  rw [_root_.Matrix.vecMul, dotProduct]
  by_cases hj : j.val + 1 < n
  · -- Subdiagonal columns (`j + 1 < n`): exact cancellation to zero.
    have hsum : ∑ i : Fin n,
        vandermondeRow n (X : R[X]) i * ((companion n P).map C) i j =
        (X : R[X]) ^ (j.val + 1) := by
      rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · rw [_root_.Matrix.map_apply, companion_apply, ite_eq_left hj, ite_eq_left rfl, map_one,
          mul_one, vandermondeRow_apply]
      · intro i _ hine
        rw [_root_.Matrix.map_apply, companion_apply, ite_eq_left hj,
          ite_eq_right (fun h ↦ hine (Fin.ext h)), map_zero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, vandermondeRow_apply, ← pow_succ', sub_self]
    exact dvd_zero A
  · -- Final column (`j = n - 1`): equals `-u⁻¹ * A`.
    have hP_deg : P.degree ≤ (n : ℕ) := by
      have hmul : P.degree ≤ A.degree :=
        le_trans (degree_mul_le (C (↑u⁻¹ : R)) A)
          (le_trans (add_le_add (degree_C_le : (C (↑u⁻¹ : R)).degree ≤ 0) le_rfl)
            (zero_add A.degree).le)
      exact le_trans hmul hdeg
    have hP_coeff : P.coeff n = 1 := by
      rw [coeff_C_mul, hu, Units.inv_mul]
    have hP_sum : P = (∑ i : Fin n, C (P.coeff i.val) * X ^ i.val) + X ^ n := by
      ext k
      rw [coeff_add, coeff_sum_fin_C_mul_X_pow, coeff_X_pow]
      rcases lt_trichotomy k n with hk | rfl | hk
      · rw [dite_eq_left hk, ite_eq_right hk.ne, add_zero]
      · rw [dite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl, zero_add, hP_coeff]
      · rw [dite_eq_right (Nat.not_lt.mpr hk.le), ite_eq_right hk.ne', add_zero]
        exact coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hP_deg (WithBot.coe_lt_coe.mpr hk))
    have hsum : ∑ i : Fin n,
        vandermondeRow n (X : R[X]) i * ((companion n P).map C) i j =
        - ∑ i : Fin n, C (P.coeff i.val) * X ^ i.val := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.Matrix.map_apply, companion_apply, ite_eq_right hj, map_neg, vandermondeRow_apply]
      ring
    have hj_sub : j.val = n - 1 := by omega
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hsum, vandermondeRow_apply, ← pow_succ', hj_sub]
    have hdiff : (- ∑ i : Fin n, C (P.coeff i.val) * X ^ i.val) - X ^ (n - 1 + 1) =
        A * (- C (↑u⁻¹ : R)) := by
      have hP' : (∑ i : Fin n, C (P.coeff i.val) * X ^ i.val) + X ^ (n - 1 + 1) =
          C (↑u⁻¹ : R) * A := by
        simpa only [hn_eq] using hP_sum.symm
      linear_combination -hP'
    rw [hdiff]
    exact dvd_mul_right A _

private lemma dvd_vandermondeRow_mul_companion_pow_sub {n : ℕ} (hn : 1 ≤ n) {A : R[X]} {u : Rˣ}
    (hu : A.coeff n = u) (hdeg : A.degree ≤ (n : ℕ)) (m : ℕ) (j : Fin n) :
    A ∣ ((vandermondeRow n (X : R[X]) ᵥ*
        ((companion n (C (↑u⁻¹ : R) * A)) ^ m).map C) j -
      X ^ m * vandermondeRow n (X : R[X]) j) := by
  set M := companion n (C (↑u⁻¹ : R) * A)
  induction m generalizing j with
  | zero =>
    have hmap : ((1 : _root_.Matrix (Fin n) (Fin n) R).map C) = 1 := by
      ext r s
      simp [_root_.Matrix.one_apply]
    rw [pow_zero, hmap, _root_.Matrix.vecMul_one, pow_zero, one_mul, sub_self]
    exact dvd_zero A
  | succ m ih =>
    have hpow_map : (M ^ (m + 1)).map C = M.map C * (M ^ m).map C := by
      rw [pow_succ', _root_.Matrix.map_mul]
    have hstep : (vandermondeRow n (X : R[X]) ᵥ* (M ^ (m + 1)).map C) j -
        X ^ (m + 1) * vandermondeRow n (X : R[X]) j =
        ((vandermondeRow n (X : R[X]) ᵥ* M.map C -
            (X : R[X]) • vandermondeRow n (X : R[X])) ᵥ* (M ^ m).map C) j +
          X * ((vandermondeRow n (X : R[X]) ᵥ* (M ^ m).map C) j -
            X ^ m * vandermondeRow n (X : R[X]) j) := by
      rw [hpow_map, ← _root_.Matrix.vecMul_vecMul, _root_.Matrix.sub_vecMul,
        _root_.Matrix.smul_vecMul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ']
      ring
    rw [hstep]
    refine dvd_add ?_ (dvd_mul_of_dvd_right (ih j) X)
    rw [_root_.Matrix.vecMul, dotProduct]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (dvd_vandermondeRow_mul_companion_sub hn hu hdeg i) _

/-- Polynomial row-evaluation congruence for the companion matrix $C_A$ of $u^{-1} A$: for every
polynomial $H \in R[X]$, every entry of $\bar{X} H(C_A) - H(X) \bar{X}$ is divisible by $A$. -/
theorem dvd_vandermondeRow_mul_aeval_companion_sub {n : ℕ} (hn : 1 ≤ n) {A : R[X]} {u : Rˣ}
    (hu : A.coeff n = u) (hdeg : A.degree ≤ (n : ℕ)) (H : R[X]) (j : Fin n) :
    A ∣ ((vandermondeRow n (X : R[X]) ᵥ*
        (_root_.Polynomial.aeval (companion n (C (↑u⁻¹ : R) * A)) H).map C) j -
      H * vandermondeRow n (X : R[X]) j) := by
  set M := companion n (C (↑u⁻¹ : R) * A)
  induction H using _root_.Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hmap : (_root_.Polynomial.aeval M (p + q)).map C =
        (_root_.Polynomial.aeval M p).map C + (_root_.Polynomial.aeval M q).map C := by
      ext r s
      simp [map_add]
    rw [hmap, _root_.Matrix.vecMul_add, Pi.add_apply, add_mul]
    have hsplit : (vandermondeRow n (X : R[X]) ᵥ* (_root_.Polynomial.aeval M p).map C) j +
        (vandermondeRow n (X : R[X]) ᵥ* (_root_.Polynomial.aeval M q).map C) j -
        (p * vandermondeRow n (X : R[X]) j + q * vandermondeRow n (X : R[X]) j) =
        ((vandermondeRow n (X : R[X]) ᵥ* (_root_.Polynomial.aeval M p).map C) j -
          p * vandermondeRow n (X : R[X]) j) +
        ((vandermondeRow n (X : R[X]) ᵥ* (_root_.Polynomial.aeval M q).map C) j -
          q * vandermondeRow n (X : R[X]) j) := by ring
    rw [hsplit]
    exact dvd_add ihp ihq
  | monomial m c =>
    have hmap : (_root_.Polynomial.aeval M (monomial m c)).map C = C c • (M ^ m).map C := by
      ext r s
      rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, _root_.Matrix.map_apply,
        _root_.Matrix.smul_apply, _root_.Matrix.smul_apply, _root_.Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul]
    rw [← C_mul_X_pow_eq_monomial]
    have hmap' : (_root_.Polynomial.aeval M (C c * X ^ m)).map C = C c • (M ^ m).map C := by
      rwa [C_mul_X_pow_eq_monomial]
    rw [hmap', _root_.Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_vandermondeRow_mul_companion_pow_sub hn hu hdeg m j) (C c)

/-- Eigenvector row evaluation for companion matrices: at any root $\alpha \in R$ of $A$, the
Vandermonde row vector $\bar{\alpha} = (1, \alpha, \dots, \alpha^{n - 1})$ satisfies
$\bar{\alpha} H(C_A) = H(\alpha) \bar{\alpha}$ for every $H \in R[X]$. -/
theorem vandermondeRow_vecMul_aeval_companion_of_isRoot {n : ℕ} (hn : 1 ≤ n) {A : R[X]} {u : Rˣ}
    (hu : A.coeff n = u) (hdeg : A.degree ≤ (n : ℕ)) {α : R} (hα : A.eval α = 0) (H : R[X]) :
    vandermondeRow n α ᵥ* _root_.Polynomial.aeval (companion n (C (↑u⁻¹ : R) * A)) H =
      H.eval α • vandermondeRow n α := by
  ext j
  obtain ⟨Q, hQ⟩ := dvd_vandermondeRow_mul_aeval_companion_sub hn hu hdeg H j
  have heval := congrArg (_root_.Polynomial.eval α) hQ
  simp only [eval_sub, eval_mul, hα, zero_mul, sub_eq_zero] at heval
  have hlhs : ((vandermondeRow n (X : R[X]) ᵥ*
      (_root_.Polynomial.aeval (companion n (C (↑u⁻¹ : R) * A)) H).map C) j).eval α =
      (vandermondeRow n α ᵥ* _root_.Polynomial.aeval (companion n (C (↑u⁻¹ : R) * A)) H) j := by
    rw [_root_.Matrix.vecMul, dotProduct, _root_.Matrix.vecMul, dotProduct, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul, _root_.Matrix.map_apply, eval_C, vandermondeRow_apply, vandermondeRow_apply,
      eval_pow, eval_X]
  have hrhs : eval α H * eval α (vandermondeRow n X j) =
      (H.eval α • vandermondeRow n α) j := by
    rw [vandermondeRow_apply, eval_pow, eval_X, Pi.smul_apply, smul_eq_mul, vandermondeRow_apply]
  rw [← hlhs, heval, hrhs]

end CommRing

end Matrix

end PaperLib
