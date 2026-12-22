/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import PaperLib.Analysis.Calculus.Geometric.Field

import PaperLib.Algebra.Group.ForwardDifference

/-!
# Iterated Forward Difference Operators on Abelian Groups and Geometric Sequences

This module defines the `m`-th order sequence forward difference operator $\Delta^m$ on sequences
`x : ℕ → A` in any additive commutative group `A` (`(Δ x)_k = x_k - x_{k+1}`), bridges it to
Mathlib's `fwdDiff 1` via $\Delta^m x = (-1)^m \cdot \Delta_{[1]}^{[m]} x$, and establishes its
additivity, linearity, binomial expansion
\[
  (\Delta^m x)_k = \sum_{\nu = 0}^{m} (-1)^{\nu} \binom{m}{\nu} x_{k + \nu},
\]
exact evaluation on monomial sequences $k \mapsto k^m$ (`seqDiffIter_pow_self` and
`two_mul_seqDiffIter_pow_pred`), telescoping sum identities, and conjugation $\Delta_G^m$ on
geometric complex sequences `ℕ → GeometricComplex`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `GeometricCalculus.seqDiff`: first-order sequence forward difference
  `seqDiff x k = x k - x (k + 1)`.
* `GeometricCalculus.seqDiffIter`: `m`-th order iterated sequence forward difference operator `Δ^m`.
* `GeometricCalculus.seqDiffIterLinearMap`: bundled `R`-linear endomorphism `(ℕ → A) →ₗ[R] (ℕ → A)`.

## Main results

* `GeometricCalculus.seqDiff_eq_neg_fwdDiff`,
  `GeometricCalculus.seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter`: exact bridge to Mathlib's
  `fwdDiff`.
* `GeometricCalculus.seqDiffIter_eq_sum_choose`,
  `GeometricCalculus.seqDiffIter_eq_sum_choose_ring`: binomial expansion
  `seqDiffIter m x k = ∑ ν ∈ Finset.range (m + 1), ((-1 : ℤ) ^ ν * (m.choose ν : ℤ)) • x (k + ν)`
  and its ring-valued form.
* `GeometricCalculus.sum_seqDiffIter_succ_eq_sub`,
  `GeometricCalculus.sum_Ico_seqDiffIter_succ_eq_sub`: telescoping sums.
* `GeometricCalculus.seqDiffIter_pow_eq_zero_of_lt`, `GeometricCalculus.seqDiffIter_pow_self`,
  `GeometricCalculus.two_mul_seqDiffIter_pow_pred`: exact polynomial difference formulas for
  `k ↦ (k : R) ^ d` over any commutative ring `R`.
* `GeometricCalculus.GeometricComplex.toComplex_seqDiffIter`,
  `GeometricCalculus.GeometricComplex.ofComplex_seqDiffIter`,
  `GeometricCalculus.GeometricComplex.seqDiffIter_eq_sum_choose_geom`: conjugation with `ℂ(G)`.

## References

* A. E. Bashirov, E. M. Kurpınar, and A. Özyapıcı, *Multiplicative calculus and its applications*
  (2007), J. Math. Anal. Appl. 337 (1), 36–48, `doi:10.1016/j.jmaa.2007.03.081`.
* C. Türkmen and F. Başar, *Some basic results on the sets of sequences with geometric calculus*
  (2012), Commun. Fac. Sci. Univ. Ank. Ser. A1 Math. Stat. 61 (2), 17–34,
  `doi:10.1501/commua1_0000000677`.
* K. Boruah and B. Hazarika, *Application of geometric calculus in numerical analysis and difference
  sequence spaces* (2016), J. Math. Anal. Appl. 449 (2), 1265–1285,
  `doi:10.1016/j.jmaa.2016.12.066`.
* V. A. Zorich, *Mathematical Analysis II* (2016), Springer, Berlin,
  `doi:10.1007/978-3-662-48993-2`.
* Saubhagyalaxmi Singh, *New Generalized Geometric Difference Sequence Spaces*, arXiv:2211.00284
  (2022) (source licensed under CC BY 4.0).

## Tags

geometric calculus, forward difference, iterated difference, binomial expansion, monomial sequence
-/

public section

open Finset

namespace GeometricCalculus

section AddCommGroup

variable {A : Type*} [AddCommGroup A]

/-- First-order sequence forward difference operator `(Δ x)_k = x_k - x_{k + 1}`. -/
@[expose] def seqDiff (x : ℕ → A) : ℕ → A :=
  fun k ↦ x k - x (k + 1)

/-- Definitional formula for `GeometricCalculus.seqDiff`. -/
theorem seqDiff_def (x : ℕ → A) (k : ℕ) : seqDiff x k = x k - x (k + 1) := rfl

/-- Pointwise evaluation of `seqDiff`: `(Δ x)_k = x_k - x_{k + 1}`. -/
@[simp, grind =]
theorem seqDiff_apply (x : ℕ → A) (k : ℕ) : seqDiff x k = x k - x (k + 1) := rfl

/-- First-order bridge to Mathlib's `fwdDiff`: `seqDiff x = -_root_.fwdDiff 1 x`. -/
theorem seqDiff_eq_neg_fwdDiff (x : ℕ → A) : seqDiff x = -_root_.fwdDiff (1 : ℕ) x := by
  ext k
  simp [seqDiff_apply, _root_.fwdDiff, neg_sub]

/-- `m`-th order iterated sequence forward difference operator `Δ^m` defined recursively by
`Δ^0 x = x` and `Δ^{m+1} x = Δ (Δ^m x)`. -/
@[expose] def seqDiffIter : ℕ → (ℕ → A) → (ℕ → A)
  | 0, x => x
  | m + 1, x => seqDiff (seqDiffIter m x)

/-- Zeroth iterate of `seqDiffIter`: `Δ^0 x = x`. -/
@[simp, grind =]
theorem seqDiffIter_zero (x : ℕ → A) : seqDiffIter 0 x = x := rfl

/-- Recursive step for `seqDiffIter`: `Δ^{m+1} x = Δ (Δ^m x)`. -/
@[simp, grind =]
theorem seqDiffIter_succ (m : ℕ) (x : ℕ → A) :
    seqDiffIter (m + 1) x = seqDiff (seqDiffIter m x) := rfl

/-- First iterate of `seqDiffIter`: `Δ^1 x = Δ x`. -/
@[simp, grind =]
theorem seqDiffIter_one (x : ℕ → A) : seqDiffIter 1 x = seqDiff x := rfl

/-- Pointwise recursive step for `seqDiffIter`:
`(Δ^{m+1} x)_k = (Δ^m x)_k - (Δ^m x)_{k + 1}`. -/
theorem seqDiffIter_succ_apply (m : ℕ) (x : ℕ → A) (k : ℕ) :
    seqDiffIter (m + 1) x k = seqDiffIter m x k - seqDiffIter m x (k + 1) := rfl

/-- Iterated bridge to Mathlib's `fwdDiff`:
`seqDiffIter m x = (-1 : ℤ) ^ m • (_root_.fwdDiff 1)^[m] x`. -/
theorem seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter (m : ℕ) (x : ℕ → A) :
    seqDiffIter m x = (-1 : ℤ) ^ m • (_root_.fwdDiff (1 : ℕ))^[m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [seqDiffIter_succ, ih, seqDiff_eq_neg_fwdDiff, fwdDiff_const_smul,
      Function.iterate_succ_apply', ← neg_zsmul, pow_succ', neg_mul, one_mul]

/-- Semigroup law for iteration order: `Δ^{m + n} x = Δ^m (Δ^n x)`. -/
theorem seqDiffIter_add_order (m n : ℕ) (x : ℕ → A) :
    seqDiffIter (m + n) x = seqDiffIter m (seqDiffIter n x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, seqDiffIter_succ, seqDiffIter_succ, ih]

/-- Right successor identity: `Δ^{m + 1} x = Δ^m (Δ x)`. -/
theorem seqDiffIter_succ_right (m : ℕ) (x : ℕ → A) :
    seqDiffIter (m + 1) x = seqDiffIter m (seqDiff x) := by
  simpa using seqDiffIter_add_order m 1 x

/-- `seqDiffIter` annihilates the zero sequence. -/
@[simp, grind =]
theorem seqDiffIter_zero_seq (m : ℕ) : seqDiffIter m (0 : ℕ → A) = 0 := by
  rw [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, fwdDiff_iter_zero_right, smul_zero]

/-- Additivity of `seqDiffIter`: `Δ^m (x + y) = Δ^m x + Δ^m y`. -/
theorem seqDiffIter_add (m : ℕ) (x y : ℕ → A) :
    seqDiffIter m (x + y) = seqDiffIter m x + seqDiffIter m y := by
  simp only [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, fwdDiff_iter_add, smul_add]

/-- Negation commutes with `seqDiffIter`: `Δ^m (-x) = -Δ^m x`. -/
theorem seqDiffIter_neg (m : ℕ) (x : ℕ → A) :
    seqDiffIter m (-x) = -seqDiffIter m x := by
  simp only [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, fwdDiff_iter_neg, smul_neg]

/-- Subtraction commutes with `seqDiffIter`: `Δ^m (x - y) = Δ^m x - Δ^m y`. -/
theorem seqDiffIter_sub (m : ℕ) (x y : ℕ → A) :
    seqDiffIter m (x - y) = seqDiffIter m x - seqDiffIter m y := by
  rw [sub_eq_add_neg, seqDiffIter_add, seqDiffIter_neg, ← sub_eq_add_neg]

/-- Any constant sequence is annihilated by `seqDiffIter (m + 1)`. -/
theorem seqDiffIter_const_succ (m : ℕ) (c : A) :
    seqDiffIter (m + 1) (fun _ ↦ c) = 0 := by
  rw [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, fwdDiff_iter_const_succ, smul_zero]

/-- Translation covariance of `seqDiffIter`: shifting input shifts output. -/
theorem seqDiffIter_shift (m : ℕ) (x : ℕ → A) (d : ℕ) :
    seqDiffIter m (fun k ↦ x (k + d)) = fun k ↦ seqDiffIter m x (k + d) := by
  ext k
  simp only [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, Pi.smul_apply]
  congr 1
  exact congrFun (fwdDiff_iter_shift 1 d m x) k

/-- If `x` vanishes on `0, ..., m`, then `seqDiffIter m x 0 = 0`. -/
theorem seqDiffIter_zero_of_eq_zero_le {m : ℕ} {x : ℕ → A}
    (hx : ∀ i ≤ m, x i = 0) : seqDiffIter m x 0 = 0 := by
  induction m generalizing x with
  | zero => exact hx 0 le_rfl
  | succ m ih =>
    rw [seqDiffIter_succ_apply]
    have h0 : seqDiffIter m x 0 = 0 := ih fun i hi ↦ hx i (Nat.le_succ_of_le hi)
    have h1 : seqDiffIter m (fun k ↦ x (k + 1)) 0 = 0 :=
      ih fun i hi ↦ hx (i + 1) (Nat.succ_le_succ hi)
    have hshift : seqDiffIter m x 1 = seqDiffIter m (fun k ↦ x (k + 1)) 0 := by
      simpa using (congrFun (seqDiffIter_shift m x 1) 0).symm
    rw [h0, hshift, h1, sub_zero]

/-- Telescoping sum of `(m + 1)`-th differences:
`∑ i ∈ Finset.range n, Δ^{m+1} x_i = Δ^m x_0 - Δ^m x_n`. -/
theorem sum_seqDiffIter_succ_eq_sub (m n : ℕ) (x : ℕ → A) :
    ∑ i ∈ Finset.range n, seqDiffIter (m + 1) x i = seqDiffIter m x 0 - seqDiffIter m x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, seqDiffIter_succ_apply]
    abel

/-- Telescoping sum over an interval `Finset.Ico a b`:
`∑ i ∈ Finset.Ico a b, Δ^{m+1} x_i = Δ^m x_a - Δ^m x_b` when `a ≤ b`. -/
theorem sum_Ico_seqDiffIter_succ_eq_sub (m : ℕ) {a b : ℕ} (hab : a ≤ b) (x : ℕ → A) :
    ∑ i ∈ Finset.Ico a b, seqDiffIter (m + 1) x i = seqDiffIter m x a - seqDiffIter m x b := by
  have h0 := sum_seqDiffIter_succ_eq_sub m a x
  have h1 := sum_seqDiffIter_succ_eq_sub m b x
  have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ seqDiffIter (m + 1) x i) hab
  rw [h0, h1] at hsplit
  rw [eq_sub_of_add_eq' hsplit]
  abel

/-- Explicit binomial expansion of the `m`-th sequence forward difference:
`(Δ^m x)_k = ∑_{ν = 0}^m (-1)^ν C(m, ν) • x_{k + ν}`. -/
theorem seqDiffIter_eq_sum_choose (m : ℕ) (x : ℕ → A) (k : ℕ) :
    seqDiffIter m x k =
      ∑ ν ∈ Finset.range (m + 1), ((-1 : ℤ) ^ ν * (m.choose ν : ℤ)) • x (k + ν) := by
  rw [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, Pi.smul_apply, fwdDiff_iter_eq_sum_shift,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have : ν ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
  rw [smul_smul, nsmul_eq_mul, mul_one]
  congr 1
  have hexp : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - ν) = (-1 : ℤ) ^ ν := by
    rw [← pow_add, show m + (m - ν) = (m - ν) + (m - ν) + ν by omega, pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_mul]
  calc
    (-1 : ℤ) ^ m * ((-1 : ℤ) ^ (m - ν) * (m.choose ν : ℤ))
      = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - ν)) * (m.choose ν : ℤ) := by ring
    _ = (-1 : ℤ) ^ ν * (m.choose ν : ℤ) := by rw [hexp]

/-- Applying an additive group homomorphism commutes with `seqDiffIter`. -/
theorem map_seqDiffIter {B : Type*} [AddCommGroup B] (f : A →+ B) (m : ℕ) (x : ℕ → A) (k : ℕ) :
    f (seqDiffIter m x k) = seqDiffIter m (fun i ↦ f (x i)) k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [seqDiffIter_succ_apply, map_sub, ih]

end AddCommGroup

/-- Ring-valued binomial expansion of the `m`-th sequence forward difference:
`(Δ^m x)_k = ∑_{ν = 0}^m (-1)^ν * C(m, ν) * x_{k + ν}`. -/
theorem seqDiffIter_eq_sum_choose_ring {R : Type*} [Ring R] (m : ℕ) (x : ℕ → R) (k : ℕ) :
    seqDiffIter m x k =
      ∑ ν ∈ Finset.range (m + 1), ((-1 : R) ^ ν * (m.choose ν : R)) * x (k + ν) := by
  rw [seqDiffIter_eq_sum_choose]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [zsmul_eq_mul]
  push_cast
  rfl

section Module

variable {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]

/-- Scalar linearity of `seqDiffIter`. -/
theorem seqDiffIter_smul (m : ℕ) (c : R) (x : ℕ → A) :
    seqDiffIter m (c • x) = c • seqDiffIter m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext k
    simp only [seqDiffIter_succ_apply, ih, Pi.smul_apply, smul_sub]

end Module

/-- Bundled `R`-linear map `seqDiffIterLinearMap R A m : (ℕ → A) →ₗ[R] (ℕ → A)`. -/
@[expose] def seqDiffIterLinearMap (R A : Type*) [Ring R] [AddCommGroup A] [Module R A]
    (m : ℕ) : (ℕ → A) →ₗ[R] (ℕ → A) where
  toFun := seqDiffIter m
  map_add' := seqDiffIter_add m
  map_smul' := seqDiffIter_smul m

/-- Evaluation law for `seqDiffIterLinearMap`. -/
@[simp, grind =]
theorem seqDiffIterLinearMap_apply {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    (m : ℕ) (x : ℕ → A) :
    seqDiffIterLinearMap R A m x = seqDiffIter m x := rfl

/-! ### Forward Differences of Monomial Sequences -/

section Monomials

variable {R : Type*} [CommRing R]

private theorem seqDiffIter_sum_monomial (m n : ℕ) (c : ℕ → R) (k : ℕ) :
    seqDiffIter m (fun i : ℕ ↦ ∑ j ∈ Finset.range n, c j * (i : R) ^ j) k =
      ∑ j ∈ Finset.range n, c j * seqDiffIter m (fun i : ℕ ↦ (i : R) ^ j) k := by
  induction n with
  | zero =>
    have h0' : (fun i : ℕ ↦ ∑ j ∈ Finset.range 0, c j * (i : R) ^ j) = (0 : ℕ → R) := by
      ext; simp
    rw [h0', seqDiffIter_zero_seq]
    simp
  | succ n ihn =>
    have hf :
        (fun i : ℕ ↦ ∑ j ∈ Finset.range (n + 1), c j * (i : R) ^ j) =
          (fun i : ℕ ↦ ∑ j ∈ Finset.range n, c j * (i : R) ^ j) +
            c n • (fun i : ℕ ↦ (i : R) ^ n) := by
      ext i
      rw [Finset.sum_range_succ]
      simp [Pi.add_apply, Pi.smul_apply]
    rw [hf, seqDiffIter_add, seqDiffIter_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, ihn]

private lemma seqDiff_monomial_succ_two (m : ℕ) :
    seqDiff (fun i : ℕ ↦ (i : R) ^ (m + 2)) =
      -(((m + 2 : R) • (fun i : ℕ ↦ (i : R) ^ (m + 1)) +
        (((m + 2).choose m : R) • (fun i : ℕ ↦ (i : R) ^ m))) +
        fun i : ℕ ↦ ∑ j ∈ Finset.range m, (((m + 2).choose j : R) * (i : R) ^ j)) := by
  ext i
  rw [seqDiff_apply, Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.choose_succ_self_right, one_pow, mul_one, Nat.cast_one,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      ∑ x ∈ Finset.range m, (i : R) ^ x * ((m + 2).choose x : R) =
        ∑ j ∈ Finset.range m, ((m + 2).choose j : R) * (i : R) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  push_cast
  ring

private lemma two_mul_choose_add_two (m : ℕ) :
    2 * ((m + 2).choose m : R) = (m + 2 : R) * (m + 1 : R) := by
  have hnat : 2 * (m + 2).choose m = (m + 2) * (m + 1) := by
    rw [Nat.choose_symm_add, Nat.choose_two_right]
    have hdiv : 2 ∣ (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    exact Nat.mul_div_cancel' hdiv
  have hcast := congrArg (Nat.cast (R := R)) hnat
  push_cast at hcast
  exact hcast

/-- The `m`-th forward difference of a polynomial sequence of degree strictly less than `m`
vanishes identically: `Δ^m (k ↦ k^d) = 0` for `d < m`. -/
theorem seqDiffIter_pow_eq_zero_of_lt {d m : ℕ} (h : d < m) (k : ℕ) :
    seqDiffIter m (fun i : ℕ ↦ (i : R) ^ d) k = 0 := by
  have hcomp : (fun i : ℕ ↦ (i : R) ^ d) = (fun r : R ↦ r ^ d) ∘ Nat.castAddMonoidHom R := rfl
  rw [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, Pi.smul_apply, hcomp,
    fwdDiff_iter_comp_addMonoidHom (1 : ℕ) m (fun r : R ↦ r ^ d) (Nat.castAddMonoidHom R),
    Function.comp_apply, Nat.coe_castAddMonoidHom, Nat.cast_one,
    fwdDiff_iter_pow_eq_zero_of_lt h, Pi.zero_apply, smul_zero]

/-- Exact `m`-th forward difference of `i ↦ i^m`: `Δ^m (i ↦ i^m)_k = (-1)^m * m!`. -/
theorem seqDiffIter_pow_self (m k : ℕ) :
    seqDiffIter m (fun i : ℕ ↦ (i : R) ^ m) k = (-1 : R) ^ m * (m.factorial : R) := by
  have hcomp : (fun i : ℕ ↦ (i : R) ^ m) = (fun r : R ↦ r ^ m) ∘ Nat.castAddMonoidHom R := rfl
  rw [seqDiffIter_eq_neg_one_zpow_smul_fwdDiff_iter, Pi.smul_apply, hcomp,
    fwdDiff_iter_comp_addMonoidHom (1 : ℕ) m (fun r : R ↦ r ^ m) (Nat.castAddMonoidHom R),
    Function.comp_apply, Nat.coe_castAddMonoidHom, Nat.cast_one,
    fwdDiff_iter_eq_factorial, Pi.natCast_apply, zsmul_eq_mul]
  push_cast
  rfl

/-- Exact `m`-th forward difference of `i ↦ i^(m + 1)`:
`2 * Δ^m (i ↦ i^(m + 1))_k = (-1)^m * (m + 1)! * (2 * k + m)`. -/
theorem two_mul_seqDiffIter_pow_pred (m k : ℕ) :
    2 * seqDiffIter m (fun i : ℕ ↦ (i : R) ^ (m + 1)) k =
      (-1 : R) ^ m * ((m + 1).factorial : R) * (2 * (k : R) + (m : R)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    -- Step 1: Expand `Δ (i ↦ i^(m + 2))` via the binomial expansion and apply `Δ^m`.
    rw [seqDiffIter_succ_right, seqDiff_monomial_succ_two, seqDiffIter_neg, seqDiffIter_add,
      seqDiffIter_add, seqDiffIter_smul, seqDiffIter_smul]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, seqDiffIter_sum_monomial]
    have hlow :
        ∑ j ∈ Finset.range m, ((m + 2).choose j : R) *
          seqDiffIter m (fun i : ℕ ↦ (i : R) ^ j) k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [seqDiffIter_pow_eq_zero_of_lt (Finset.mem_range.1 hj), mul_zero]
    rw [hlow, add_zero, seqDiffIter_pow_self]
    -- Step 2: Combine the induction hypothesis with `2 * C(m + 2, m) = (m + 2) * (m + 1)`.
    have hfact : ((m + 2).factorial : R) = (m + 2 : R) * ((m + 1).factorial : R) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfact1 : ((m + 1).factorial : R) = (m + 1 : R) * (m.factorial : R) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1 :
        2 * -(((m + 2 : R) * seqDiffIter m (fun i : ℕ ↦ (i : R) ^ (m + 1)) k) +
          ((m + 2).choose m : R) * ((-1 : R) ^ m * (m.factorial : R))) =
        -((m + 2 : R) * (2 * seqDiffIter m (fun i : ℕ ↦ (i : R) ^ (m + 1)) k) +
          (2 * ((m + 2).choose m : R)) * ((-1 : R) ^ m * (m.factorial : R))) := by ring
    rw [h1, ih k, two_mul_choose_add_two, hfact, hfact1, pow_succ]
    push_cast
    ring

end Monomials

/-! ### Conjugation Between `GeometricComplex` and `ℂ` -/

namespace GeometricComplex

/-- Conjugation of `seqDiffIter` through `toComplex : GeometricComplex → ℂ`:
`(Δ_G^m x)_k.toComplex = (Δ^m (toComplex ∘ x))_k`. -/
@[simp, grind =]
theorem toComplex_seqDiffIter (m : ℕ) (x : ℕ → GeometricComplex) (k : ℕ) :
    (seqDiffIter m x k).toComplex = seqDiffIter m (fun i ↦ (x i).toComplex) k :=
  map_seqDiffIter ofComplexRingEquiv.symm.toAddMonoidHom m x k

/-- Conjugation of `seqDiffIter` through `ofComplex : ℂ → GeometricComplex`. -/
@[simp, grind =]
theorem ofComplex_seqDiffIter (m : ℕ) (z : ℕ → ℂ) (k : ℕ) :
    ofComplex (seqDiffIter m z k) = seqDiffIter m (fun i ↦ ofComplex (z i)) k :=
  map_seqDiffIter ofComplexRingEquiv.toAddMonoidHom m z k

/-- Geometric binomial identity for `Δ_G^m`:
`(Δ_G^m x)_k = ∑_{ν=0}^m (-1)^ν * C(m, ν) * x_{k + ν}` in the geometric field `ℂ(G)`. -/
theorem seqDiffIter_eq_sum_choose_geom (m : ℕ) (x : ℕ → GeometricComplex) (k : ℕ) :
    seqDiffIter m x k =
      ∑ ν ∈ Finset.range (m + 1),
        ((-1 : GeometricComplex) ^ ν * (m.choose ν : GeometricComplex)) * x (k + ν) :=
  seqDiffIter_eq_sum_choose_ring m x k

end GeometricComplex

end GeometricCalculus
