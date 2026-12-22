/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.Module.Rat

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Binomial.Basis

/-!
# Shifted Binomial Matrix Determinants and Cramer Polynomial Reconstruction

Given an element `r` of a commutative binomial ring `R` and a dimension `n : ℕ`, the shifted
binomial matrix `Matrix.shiftedBinomial r n : Matrix (Fin n) (Fin n) R` has `(i, j)`-entry
`Ring.choose (r + (j : R)) (i : ℕ)`. Expanding each entry by the Chu–Vandermonde identity in `R`
factors `Matrix.shiftedBinomial r n` into the lower unitriangular matrix
`Matrix.shiftedBinomialLower r n` (with `(i, k)`-entry `Ring.choose r (i - k)` for `k ≤ i` and `0`
for `i < k`) times the upper unitriangular Pascal matrix `(Nat.choose j k : R)`. Consequently,
**Helou–Sellers' theorem** holds unconditionally over every commutative binomial ring:
`(Matrix.shiftedBinomial r n).det = 1`, and `Matrix.shiftedBinomial r n` is a unit in the matrix
ring `Matrix (Fin n) (Fin n) R`.

Specializing to the polynomial ring `K[X]` over a commutative `ℚ`-algebra `K` at `r = X + C s`
gives the polynomial-entry shifted binomial matrix `Matrix.shiftedBinomialPoly K s n` of
determinant `1`. Multiplying on the left by its adjugate (equivalently applying Cramer's rule)
yields **Cramer polynomial reconstruction**: if `n` sequences `a : Fin n → ℕ → K` satisfy that for
every row `i : Fin n` and `x : ℕ`, the shifted-binomial linear combination
`∑ j : Fin n, a j x * Ring.choose ((x : K) + s + (j : K)) (i : ℕ)` agrees with `(p i).eval (x : K)`
for some polynomial tuple `p : Fin n → K[X]`, then each sequence `a j` is itself the restriction to
`ℕ` of a polynomial `P j : K[X]` (uniquely so whenever `K` is an integral domain).

Finally, we provide concrete `ℚ` and `ℚ[X]` witnesses verifying non-vacuity on the `3 × 3` shifted
binomial polynomial matrix at `s = -1` (columns `X - 1`, `X`, `X + 1`, determinant `1`, quadratic
bottom row) together with an explicit `n = 2` alternating-sign counterexample proving that omitting
the last row (`i = 1`) destroys polynomiality of the coefficient sequences. All results are
established unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.shiftedBinomial`: the `n × n` shifted binomial matrix `(i, j) ↦ Ring.choose (r + j) i`.
* `Matrix.shiftedBinomialLower`: the lower unitriangular Chu–Vandermonde factor
  `(i, k) ↦ Ring.choose r (i - k)` for `k ≤ i`.
* `Matrix.shiftedBinomialPoly`: polynomial-entry shifted binomial matrix at `X + C s` over `K[X]`.
* `Polynomial.alternatingSignPair`: alternating-sign sequence pair `x ↦ ±(-1) ^ x` used as the
  row-omission sharpness counterexample.

## Main results

* `Matrix.isLowerTriangular_shiftedBinomialLower` and `Matrix.det_shiftedBinomialLower`:
  lower-triangularity and unit determinant of `Matrix.shiftedBinomialLower r n`.
* `Matrix.shiftedBinomial_eq_shiftedBinomialLower_mul`: Chu–Vandermonde LU factorization of
  `Matrix.shiftedBinomial r n`.
* `Matrix.det_shiftedBinomial` and `Matrix.isUnit_shiftedBinomial`: Helou–Sellers' theorem over any
  commutative binomial ring (`det = 1` and matrix invertibility).
* `Matrix.det_shiftedBinomialPoly`, `Matrix.isUnit_shiftedBinomialPoly`,
  `Matrix.eval_shiftedBinomialPoly_apply`, `Matrix.shiftedBinomialPoly_apply_ne_zero`,
  `Matrix.degree_shiftedBinomialPoly_apply`, and `Matrix.natDegree_shiftedBinomialPoly_apply`:
  polynomial-entry unimodularity, evaluation, nonvanishing, and exact row degrees.
* `Polynomial.cramer_shiftedBinomialPoly_eval_natCast_eq`,
  `Polynomial.exists_poly_of_sum_mul_choose_eq`, and
  `Polynomial.existsUnique_poly_of_sum_mul_choose_eq`: Cramer polynomial reconstruction of
  sequences from shifted-binomial linear combinations.

## References

* I. Gessel and G. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv. in
  Math. **58** (1985), 300–321, `doi:10.1016/0001-8708(85)90121-5`.
* D. M. Bressoud, *Proofs and Confirmations*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511613449`.
* R. Vein and P. Dale, *Determinants and Their Applications in Mathematical Physics*, Springer,
  1999, `doi:10.1007/b98968`.
* C. Krattenthaler, *Advanced Determinant Calculus*, in *The Andrews Festschrift*, Springer,
  2001, `doi:10.1007/978-3-642-56513-7_17`, `arXiv:math/9902004`.
* W. Chu and L. Di Claudio, *Binomial Determinant Evaluations*, Ann. Comb. **9** (2005),
  363–377, `doi:10.1007/s00026-005-0264-4`.
* W. Riley Casper, Ignacio Zurrián, *The Pascal Matrix, Commuting Tridiagonal Operators and
  Fourier Algebras*, arXiv:2407.21680 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### Part 1: Shifted binomial matrices and Chu–Vandermonde LU factorization -/

namespace Matrix

private lemma det_upperPascal_eq_one {R : Type*} [CommRing R] (n : ℕ) :
    (Matrix.of fun (k j : Fin n) ↦ (Nat.choose (j : ℕ) (k : ℕ) : R)).det = 1 := by
  have htri :
      (Matrix.of fun (k j : Fin n) ↦ (Nat.choose (j : ℕ) (k : ℕ) : R)).IsUpperTriangular := by
    intro k j hjk
    have hlt : (j : ℕ) < (k : ℕ) := hjk
    rw [of_apply, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  rw [det_of_isUpperTriangular htri]
  simp only [of_apply, Nat.choose_self, Nat.cast_one, Finset.prod_const_one]

section BinomialRing

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The `n × n` shifted binomial matrix over a commutative binomial ring `R`, whose `(i, j)`-entry
is the generalized binomial coefficient `Ring.choose (r + (j : R)) (i : ℕ)`. -/
@[expose] def shiftedBinomial (r : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ Ring.choose (r + (j : R)) (i : ℕ)

/-- Explicit matrix-of-functions unfolding of `Matrix.shiftedBinomial`. -/
theorem shiftedBinomial_def (r : R) (n : ℕ) :
    shiftedBinomial r n = Matrix.of fun (i j : Fin n) ↦ Ring.choose (r + (j : R)) (i : ℕ) :=
  rfl

@[simp, grind =]
theorem shiftedBinomial_apply (r : R) (n : ℕ) (i j : Fin n) :
    shiftedBinomial r n i j = Ring.choose (r + (j : R)) (i : ℕ) :=
  rfl

/-- Applying a ring homomorphism entrywise to `Matrix.shiftedBinomial r n` shifts the base
parameter `r` to `f r`. -/
theorem map_shiftedBinomial {S F : Type*} [CommRing S] [BinomialRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (r : R) (n : ℕ) :
    (shiftedBinomial r n).map f = shiftedBinomial (f r) n := by
  ext i j
  simp only [map_apply, shiftedBinomial_apply, Ring.map_choose, map_add, map_natCast]

/-- The `n × n` lower unitriangular Chu–Vandermonde factor associated to `r : R`, with
`(i, k)`-entry `Ring.choose r (i - k)` for `k ≤ i` and `0` above the main diagonal. -/
@[expose] def shiftedBinomialLower (r : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i k : Fin n) ↦
    if (k : ℕ) ≤ (i : ℕ) then Ring.choose r ((i : ℕ) - (k : ℕ)) else 0

/-- Explicit matrix-of-functions unfolding of `Matrix.shiftedBinomialLower`. -/
theorem shiftedBinomialLower_def (r : R) (n : ℕ) :
    shiftedBinomialLower r n =
      Matrix.of fun (i k : Fin n) ↦
        if (k : ℕ) ≤ (i : ℕ) then Ring.choose r ((i : ℕ) - (k : ℕ)) else 0 :=
  rfl

/-- Entrywise formula for `Matrix.shiftedBinomialLower`. -/
theorem shiftedBinomialLower_apply (r : R) (n : ℕ) (i k : Fin n) :
    shiftedBinomialLower r n i k =
      if (k : ℕ) ≤ (i : ℕ) then Ring.choose r ((i : ℕ) - (k : ℕ)) else 0 :=
  rfl

@[simp, grind =]
theorem shiftedBinomialLower_apply_self (r : R) (n : ℕ) (i : Fin n) :
    shiftedBinomialLower r n i i = 1 := by
  simp only [shiftedBinomialLower_apply, le_refl, ↓reduceIte, tsub_self,
    Ring.choose_zero_right', pow_zero]

/-- Below and on the main diagonal (`k ≤ i`), `Matrix.shiftedBinomialLower r n i k` equals
`Ring.choose r (i - k)`. -/
theorem shiftedBinomialLower_apply_of_le (r : R) {n : ℕ} {i k : Fin n} (h : (k : ℕ) ≤ (i : ℕ)) :
    shiftedBinomialLower r n i k = Ring.choose r ((i : ℕ) - (k : ℕ)) := by
  simp only [shiftedBinomialLower_apply, h, ↓reduceIte]

/-- Strictly above the main diagonal (`i < k`), `Matrix.shiftedBinomialLower r n i k` vanishes. -/
theorem shiftedBinomialLower_apply_of_lt (r : R) {n : ℕ} {i k : Fin n} (h : (i : ℕ) < (k : ℕ)) :
    shiftedBinomialLower r n i k = 0 := by
  simp only [shiftedBinomialLower_apply, not_le_of_gt h, ↓reduceIte]

/-- The Chu–Vandermonde factor `Matrix.shiftedBinomialLower r n` is lower triangular. -/
theorem isLowerTriangular_shiftedBinomialLower (r : R) (n : ℕ) :
    (shiftedBinomialLower r n).IsLowerTriangular :=
  fun _ _ hik ↦ shiftedBinomialLower_apply_of_lt r hik

/-- Every lower Chu–Vandermonde factor `Matrix.shiftedBinomialLower r n` has determinant `1`. -/
@[simp]
theorem det_shiftedBinomialLower (r : R) (n : ℕ) : (shiftedBinomialLower r n).det = 1 := by
  rw [det_of_isLowerTriangular _ (isLowerTriangular_shiftedBinomialLower r n)]
  simp only [shiftedBinomialLower_apply_self, Finset.prod_const_one]

/-- **Chu–Vandermonde LU factorization**: the shifted binomial matrix factors as the product of the
lower unitriangular matrix `Matrix.shiftedBinomialLower r n` and the upper unitriangular Pascal
matrix `(i, j) ↦ (Nat.choose j i : R)`. -/
theorem shiftedBinomial_eq_shiftedBinomialLower_mul (r : R) (n : ℕ) :
    shiftedBinomial r n =
      shiftedBinomialLower r n *
        Matrix.of fun (k j : Fin n) ↦ (Nat.choose (j : ℕ) (k : ℕ) : R) := by
  ext i j
  rw [shiftedBinomial_apply, add_comm r (j : R),
    Ring.add_choose_eq (i : ℕ) (Commute.all (j : R) r),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Matrix.mul_apply]
  dsimp only
  let g : ℕ → R := fun k ↦
    (if k ≤ (i : ℕ) then Ring.choose r ((i : ℕ) - k) else 0) * (Nat.choose (j : ℕ) k : R)
  calc
    ∑ k ∈ Finset.range ((i : ℕ) + 1), Ring.choose (j : R) k * Ring.choose r ((i : ℕ) - k)
      = ∑ k ∈ Finset.range ((i : ℕ) + 1), g k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [g, hki, ↓reduceIte, Ring.choose_natCast, mul_comm]
    _ = ∑ k ∈ Finset.range n, g k := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun k _ hnot ↦ ?_
        have hki : ¬ k ≤ (i : ℕ) := fun hle ↦
          hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp only [g, hki, ↓reduceIte, zero_mul]
    _ = ∑ k : Fin n,
          shiftedBinomialLower r n i k *
            (Matrix.of fun (k j : Fin n) ↦ (Nat.choose (j : ℕ) (k : ℕ) : R)) k j := by
        simpa only [shiftedBinomialLower_apply, of_apply, g] using
          (Fin.sum_univ_eq_sum_range g n).symm

/-- **Helou–Sellers' Theorem**: for any element `r` of a commutative binomial ring `R` and any
`n : ℕ`, the shifted binomial matrix `Matrix.shiftedBinomial r n` has determinant `1`. -/
@[simp]
theorem det_shiftedBinomial (r : R) (n : ℕ) : (shiftedBinomial r n).det = 1 := by
  rw [shiftedBinomial_eq_shiftedBinomialLower_mul, det_mul, det_shiftedBinomialLower,
    det_upperPascal_eq_one, one_mul]

/-- The shifted binomial matrix `Matrix.shiftedBinomial r n` is an invertible element of the
`n × n` matrix ring over any commutative binomial ring `R`. -/
theorem isUnit_shiftedBinomial (r : R) (n : ℕ) : IsUnit (shiftedBinomial r n) := by
  rw [isUnit_iff_isUnit_det, det_shiftedBinomial]
  exact isUnit_one

end BinomialRing

/-! ### Part 2: Polynomial-entry shifted binomial matrices -/

section Polynomial

attribute [local instance] TauCeti.moduleNNRat

/-- The `n × n` polynomial-entry shifted binomial matrix over a commutative `ℚ`-algebra `K`,
obtained by specializing `Matrix.shiftedBinomial` in `K[X]` to `X + C s`, so that its `(i, j)`-entry
is the degree-`i` polynomial `Ring.choose (X + C s + j) i`. -/
@[expose] noncomputable def shiftedBinomialPoly (K : Type*) [CommRing K] [Algebra ℚ K] (s : K)
    (n : ℕ) : Matrix (Fin n) (Fin n) K[X] :=
  shiftedBinomial (Polynomial.X + Polynomial.C s) n

/-- Unfolding of `Matrix.shiftedBinomialPoly` in terms of `Matrix.shiftedBinomial`. -/
theorem shiftedBinomialPoly_def (K : Type*) [CommRing K] [Algebra ℚ K] (s : K) (n : ℕ) :
    shiftedBinomialPoly K s n = shiftedBinomial (Polynomial.X + Polynomial.C s) n :=
  rfl

@[simp, grind =]
theorem shiftedBinomialPoly_apply {K : Type*} [CommRing K] [Algebra ℚ K] (s : K) (n : ℕ)
    (i j : Fin n) :
    shiftedBinomialPoly K s n i j =
      Ring.choose (Polynomial.X + Polynomial.C s + (j : K[X])) (i : ℕ) :=
  rfl

/-- The polynomial-entry shifted binomial matrix `Matrix.shiftedBinomialPoly K s n` has constant
determinant `1` in `K[X]`. -/
@[simp]
theorem det_shiftedBinomialPoly {K : Type*} [CommRing K] [Algebra ℚ K] (s : K) (n : ℕ) :
    (shiftedBinomialPoly K s n).det = 1 :=
  det_shiftedBinomial (Polynomial.X + Polynomial.C s) n

/-- The polynomial-entry shifted binomial matrix `Matrix.shiftedBinomialPoly K s n` is a unit in
`Matrix (Fin n) (Fin n) K[X]`. -/
theorem isUnit_shiftedBinomialPoly {K : Type*} [CommRing K] [Algebra ℚ K] (s : K) (n : ℕ) :
    IsUnit (shiftedBinomialPoly K s n) :=
  isUnit_shiftedBinomial (Polynomial.X + Polynomial.C s) n

/-- Evaluating the `(i, j)`-entry of `Matrix.shiftedBinomialPoly K s n` at `x : K` yields the
generalized binomial coefficient `Ring.choose (x + s + (j : K)) (i : ℕ)`. -/
theorem eval_shiftedBinomialPoly_apply {K : Type*} [CommRing K] [Algebra ℚ K] (s : K) (n : ℕ)
    (x : K) (i j : Fin n) :
    (shiftedBinomialPoly K s n i j).eval x = Ring.choose (x + s + (j : K)) (i : ℕ) := by
  have h := Ring.map_choose (Polynomial.evalRingHom x)
    (Polynomial.X + Polynomial.C s + (j : K[X])) (i : ℕ)
  simpa only [shiftedBinomialPoly_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_natCast] using h

private lemma ringChoose_X_add_C_eq_comp {K : Type*} [CommRing K] [Algebra ℚ K] (c : K) (m : ℕ) :
    Ring.choose (Polynomial.X + Polynomial.C c) m =
      (Ring.choose (Polynomial.X : K[X]) m).comp (Polynomial.X + Polynomial.C c) := by
  have h := Ring.map_choose
    (Polynomial.eval₂RingHom (Polynomial.C : K →+* K[X]) (Polynomial.X + Polynomial.C c))
    (Polynomial.X : K[X]) m
  change (Ring.choose (Polynomial.X : K[X]) m).comp (Polynomial.X + Polynomial.C c) =
    Ring.choose ((Polynomial.X : K[X]).comp (Polynomial.X + Polynomial.C c)) m at h
  simpa only [Polynomial.X_comp] using h.symm

private lemma shiftedBinomialPoly_apply_eq_comp {K : Type*} [CommRing K] [Algebra ℚ K]
    (s : K) (n : ℕ) (i j : Fin n) :
    shiftedBinomialPoly K s n i j =
      (Ring.choose (Polynomial.X : K[X]) (i : ℕ)).comp
        (Polynomial.X + Polynomial.C (s + (j : K))) := by
  have hshift :
      Polynomial.X + Polynomial.C s + (j : K[X]) =
        Polynomial.X + Polynomial.C (s + (j : K)) := by
    simp only [map_add, map_natCast, add_assoc]
  rw [shiftedBinomialPoly_apply, hshift, ringChoose_X_add_C_eq_comp]

/-- Over a nontrivial commutative `ℚ`-algebra `K`, every entry of `Matrix.shiftedBinomialPoly K s n`
is a nonzero polynomial. -/
theorem shiftedBinomialPoly_apply_ne_zero {K : Type*} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    (s : K) (n : ℕ) (i j : Fin n) :
    shiftedBinomialPoly K s n i j ≠ 0 := by
  rw [shiftedBinomialPoly_apply_eq_comp]
  intro h0
  have hinv := congrArg (fun f : K[X] ↦ f.comp (Polynomial.X - Polynomial.C (s + (j : K)))) h0
  have hid :
      (Polynomial.X + Polynomial.C (s + (j : K))).comp
          (Polynomial.X - Polynomial.C (s + (j : K))) = Polynomial.X := by
    simp [sub_eq_add_neg, add_assoc]
  rw [Polynomial.comp_assoc, hid, Polynomial.comp_X, Polynomial.zero_comp] at hinv
  exact TauCeti.ringChoose_X_ne_zero K (i : ℕ) hinv

/-- Over a nontrivial commutative `ℚ`-algebra `K`, the `(i, j)`-entry of
`Matrix.shiftedBinomialPoly K s n` has natural degree `(i : ℕ)`. -/
theorem natDegree_shiftedBinomialPoly_apply {K : Type*} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    (s : K) (n : ℕ) (i j : Fin n) :
    (shiftedBinomialPoly K s n i j).natDegree = (i : ℕ) := by
  rw [shiftedBinomialPoly_apply_eq_comp]
  have hmonic : (Polynomial.X + Polynomial.C (s + (j : K))).Monic := Polynomial.monic_X_add_C _
  have hunit : IsUnit (Ring.choose (Polynomial.X : K[X]) (i : ℕ)).leadingCoeff :=
    TauCeti.isUnit_leadingCoeff_ringChoose_X K (i : ℕ)
  have hmul :
      (Ring.choose (Polynomial.X : K[X]) (i : ℕ)).leadingCoeff *
        (Polynomial.X + Polynomial.C (s + (j : K))).leadingCoeff ^
          (Ring.choose (Polynomial.X : K[X]) (i : ℕ)).natDegree ≠ 0 := by
    rw [hmonic.leadingCoeff, one_pow, mul_one]
    exact hunit.ne_zero
  rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hmul, TauCeti.natDegree_ringChoose_X K (i : ℕ),
    Polynomial.natDegree_X_add_C, mul_one]

/-- Over a nontrivial commutative `ℚ`-algebra `K`, the `(i, j)`-entry of
`Matrix.shiftedBinomialPoly K s n` has polynomial degree `(i : ℕ)`. -/
theorem degree_shiftedBinomialPoly_apply {K : Type*} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    (s : K) (n : ℕ) (i j : Fin n) :
    (shiftedBinomialPoly K s n i j).degree = (i : ℕ) := by
  rw [Polynomial.degree_eq_natDegree (shiftedBinomialPoly_apply_ne_zero s n i j),
    natDegree_shiftedBinomialPoly_apply]

end Polynomial

end Matrix

/-! ### Part 2 (continued): Cramer / inverse polynomial reconstruction -/

namespace Polynomial

section CramerReconstruction

attribute [local instance] TauCeti.moduleNNRat

/-- Explicit **Cramer reconstruction formula**: if `a : Fin n → ℕ → K` satisfies the shifted
binomial linear system with right-hand side `p : Fin n → K[X]` at every `x : ℕ`, then
`a j x` agrees with evaluating the `j`-th Cramer coordinate
`(Matrix.shiftedBinomialPoly K s n).cramer p j` at `(x : K)`. -/
theorem cramer_shiftedBinomialPoly_eval_natCast_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    {n : ℕ} (s : K) (a : Fin n → ℕ → K) (p : Fin n → K[X])
    (h : ∀ (i : Fin n) (x : ℕ),
      ∑ j : Fin n, a j x * Ring.choose ((x : K) + s + (j : K)) (i : ℕ) = (p i).eval (x : K))
    (j : Fin n) (x : ℕ) :
    a j x = ((Matrix.shiftedBinomialPoly K s n).cramer p j).eval (x : K) := by
  let M : Matrix (Fin n) (Fin n) K[X] := Matrix.shiftedBinomialPoly K s n
  have hadj : M.adjugate * M = 1 := by
    rw [Matrix.adjugate_mul, Matrix.det_shiftedBinomialPoly, one_smul]
  rw [Matrix.cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec, dotProduct, eval_finsetSum, eval_mul]
  calc
    a j x
      = ∑ k : Fin n, a k x * ((1 : Matrix (Fin n) (Fin n) K[X]) j k).eval (x : K) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          rw [Matrix.one_apply_ne (Ne.symm hkj), eval_zero, mul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
    _ = ∑ k : Fin n, a k x * ((M.adjugate * M) j k).eval (x : K) := by
        rw [hadj]
    _ = ∑ k : Fin n,
          a k x * ∑ i : Fin n, (M.adjugate j i).eval (x : K) * (M i k).eval (x : K) := by
        simp only [Matrix.mul_apply, eval_finsetSum, eval_mul]
    _ = ∑ i : Fin n,
          (M.adjugate j i).eval (x : K) * ∑ k : Fin n, a k x * (M i k).eval (x : K) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ∑ i : Fin n, (M.adjugate j i).eval (x : K) * (p i).eval (x : K) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrow :
            (∑ k : Fin n, a k x * (M i k).eval (x : K)) = (p i).eval (x : K) := by
          simpa only [M, Matrix.eval_shiftedBinomialPoly_apply] using h i x
        rw [hrow]

/-- **Cramer polynomial reconstruction (existence)**: over any commutative `ℚ`-algebra `K`, if `n`
sequences `a : Fin n → ℕ → K` satisfy that for all `i : Fin n` and `x : ℕ`, the shifted-binomial
combination `∑ j, a j x * Ring.choose (x + s + j) i` equals `(p i).eval (x : K)`, then there exist
polynomials `P : Fin n → K[X]` such that `a j x = (P j).eval (x : K)` for all `j` and `x`. -/
theorem exists_poly_of_sum_mul_choose_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    {n : ℕ} (s : K) (a : Fin n → ℕ → K) (p : Fin n → K[X])
    (h : ∀ (i : Fin n) (x : ℕ),
      ∑ j : Fin n, a j x * Ring.choose ((x : K) + s + (j : K)) (i : ℕ) = (p i).eval (x : K)) :
    ∃ P : Fin n → K[X], ∀ (j : Fin n) (x : ℕ), a j x = (P j).eval (x : K) :=
  ⟨(Matrix.shiftedBinomialPoly K s n).cramer p,
    cramer_shiftedBinomialPoly_eval_natCast_eq s a p h⟩

/-- **Cramer polynomial reconstruction (existence and uniqueness)**: over any commutative domain
`ℚ`-algebra `K` (such as `ℚ`, `ℝ`, or `ℂ`), a sequence tuple `a : Fin n → ℕ → K` whose shifted
binomial combinations `∑ j, a j x * Ring.choose (x + s + j) i` are polynomial in `x : ℕ` for all
`i : Fin n` is represented by a unique tuple of polynomials `P : Fin n → K[X]`. -/
theorem existsUnique_poly_of_sum_mul_choose_eq {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K]
    {n : ℕ} (s : K) (a : Fin n → ℕ → K) (p : Fin n → K[X])
    (h : ∀ (i : Fin n) (x : ℕ),
      ∑ j : Fin n, a j x * Ring.choose ((x : K) + s + (j : K)) (i : ℕ) = (p i).eval (x : K)) :
    ∃! P : Fin n → K[X], ∀ (j : Fin n) (x : ℕ), a j x = (P j).eval (x : K) := by
  have hchar : CharZero K := algebraRat.charZero K
  refine ⟨(Matrix.shiftedBinomialPoly K s n).cramer p,
    cramer_shiftedBinomialPoly_eval_natCast_eq s a p h, ?_⟩
  intro Q hQ
  funext j
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
  rintro _ ⟨x, rfl⟩
  rw [Set.mem_ofPred_eq, ← hQ j x,
    cramer_shiftedBinomialPoly_eval_natCast_eq s a p h j x]

end CramerReconstruction

end Polynomial

/-! ### Part 3: Concrete non-vacuity and sharpness witnesses -/

namespace Matrix

section MatrixWitnesses

attribute [local instance] TauCeti.moduleNNRat

/-- Concrete `3 × 3` shifted binomial polynomial matrix witness over `ℚ[X]` at `s = -1` (column
shifts `X - 1`, `X`, `X + 1`), verifying `det = 1`. -/
theorem det_shiftedBinomialPoly_neg_one_three :
    (shiftedBinomialPoly ℚ (-1) 3).det = 1 :=
  det_shiftedBinomialPoly (-1 : ℚ) 3

/-- Explicit linear row (`i = 1`) of the `3 × 3` shifted binomial polynomial matrix at `s = -1`,
recovering the column shifts `X - 1`, `X`, and `X + 1`. -/
theorem shiftedBinomialPoly_neg_one_three_row_one :
    shiftedBinomialPoly ℚ (-1) 3 1 0 = Polynomial.X - 1 ∧
      shiftedBinomialPoly ℚ (-1) 3 1 1 = Polynomial.X ∧
      shiftedBinomialPoly ℚ (-1) 3 1 2 = Polynomial.X + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftedBinomialPoly_apply, Fin.val_one, Ring.choose_one_right]
    simp [sub_eq_add_neg]
  · rw [shiftedBinomialPoly_apply, Fin.val_one, Ring.choose_one_right]
    simp
  · rw [shiftedBinomialPoly_apply, Fin.val_one, Ring.choose_one_right]
    simp only [Fin.val_two, map_neg, map_one, Nat.cast_ofNat, add_assoc]
    ring

/-- Explicit quadratic entry `(2, 1)` of `Matrix.shiftedBinomialPoly ℚ (-1) 3`: twice this entry is
`X * (X - 1)`. -/
theorem shiftedBinomialPoly_neg_one_three_two_one :
    2 * shiftedBinomialPoly ℚ (-1) 3 2 1 = Polynomial.X * (Polynomial.X - 1) := by
  have hshift :
      Polynomial.X + Polynomial.C (-1 : ℚ) + ((1 : Fin 3) : ℚ[X]) = Polynomial.X := by
    simp
  have hfac := TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℚ 2
  rw [shiftedBinomialPoly_apply, hshift]
  simpa [Fin.val_two, descPochhammer_succ_right, Polynomial.smul_eq_C_mul, map_ofNat] using hfac

/-- Every entry in the bottom row (`i = 2`) of `Matrix.shiftedBinomialPoly ℚ (-1) 3` is a
non-constant polynomial of degree `2`. -/
theorem natDegree_shiftedBinomialPoly_neg_one_three_row_two (j : Fin 3) :
    (shiftedBinomialPoly ℚ (-1) 3 2 j).natDegree = 2 :=
  natDegree_shiftedBinomialPoly_apply (-1 : ℚ) 3 2 j

end MatrixWitnesses

end Matrix

namespace Polynomial

section Witnesses

attribute [local instance] TauCeti.moduleNNRat

/-- Joint non-vacuity witness for `Polynomial.existsUnique_poly_of_sum_mul_choose_eq` at `n = 3`,
`s = -1` over `ℚ`: non-constant polynomial sequences `x`, `x ^ 2`, `1` satisfy all three shifted
binomial identities and uniquely reconstruct `![X, X ^ 2, 1]`. -/
theorem existsUnique_poly_of_sum_mul_choose_eq_witness_three :
    let P₀ : Fin 3 → ℚ[X] := ![X, X ^ 2, 1]
    let a : Fin 3 → ℕ → ℚ := fun j x ↦ (P₀ j).eval (x : ℚ)
    let p : Fin 3 → ℚ[X] := fun i ↦
      ∑ j : Fin 3, P₀ j * Matrix.shiftedBinomialPoly ℚ (-1) 3 i j
    (∀ (i : Fin 3) (x : ℕ),
      ∑ j : Fin 3, a j x * Ring.choose ((x : ℚ) + (-1 : ℚ) + (j : ℚ)) (i : ℕ) =
        (p i).eval (x : ℚ)) ∧
      ∃! P : Fin 3 → ℚ[X], ∀ (j : Fin 3) (x : ℕ), a j x = (P j).eval (x : ℚ) := by
  dsimp only
  have hsys :
      ∀ (i : Fin 3) (x : ℕ),
        ∑ j : Fin 3,
            (![X, X ^ 2, (1 : ℚ[X])] j).eval (x : ℚ) *
              Ring.choose ((x : ℚ) + (-1 : ℚ) + (j : ℚ)) (i : ℕ) =
          (∑ j : Fin 3,
            ![X, X ^ 2, (1 : ℚ[X])] j * Matrix.shiftedBinomialPoly ℚ (-1) 3 i j).eval (x : ℚ) := by
    intro i x
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, Matrix.eval_shiftedBinomialPoly_apply]
  exact ⟨hsys, existsUnique_poly_of_sum_mul_choose_eq (-1 : ℚ) _ _ hsys⟩

end Witnesses

section SharpnessWitness

/-- The alternating-sign sequence pair `a : Fin 2 → ℕ → ℚ` given by `a 0 x = (-1) ^ x` and
`a 1 x = -((-1) ^ x)`, used as the sharpness counterexample when the last row `i = 1` of the
`2 × 2` shifted binomial system is omitted. -/
@[expose] def alternatingSignPair : Fin 2 → ℕ → ℚ :=
  ![fun x ↦ (-1 : ℚ) ^ x, fun x ↦ -((-1 : ℚ) ^ x)]

/-- Explicit tuple unfolding of `Polynomial.alternatingSignPair`. -/
theorem alternatingSignPair_def :
    alternatingSignPair = ![fun x ↦ (-1 : ℚ) ^ x, fun x ↦ -((-1 : ℚ) ^ x)] :=
  rfl

@[simp, grind =]
theorem alternatingSignPair_zero (x : ℕ) : alternatingSignPair 0 x = (-1 : ℚ) ^ x :=
  rfl

@[simp, grind =]
theorem alternatingSignPair_one (x : ℕ) : alternatingSignPair 1 x = -((-1 : ℚ) ^ x) :=
  rfl

/-- **Sharpness witness (row `i = 0` holds)**: if one imposes the shifted binomial identity for
`n = 2` only on row `i = 0` (omitting the last row `i = 1`), the non-polynomial sequences
`Polynomial.alternatingSignPair` satisfy
`∑ j : Fin 2, alternatingSignPair j x * Ring.choose (x + j) 0 = (0 : ℚ[X]).eval x` for all
`x : ℕ`. -/
theorem sum_alternatingSignPair_mul_choose_zero (x : ℕ) :
    ∑ j : Fin 2, alternatingSignPair j x * Ring.choose ((x : ℚ) + (j : ℚ)) 0 =
      (0 : ℚ[X]).eval (x : ℚ) := by
  rw [Fin.sum_univ_two]
  simp

/-- **Sharpness witness (conclusion fails)**: no polynomial `P : ℚ[X]` agrees with
`Polynomial.alternatingSignPair 0` (`x ↦ (-1) ^ x`) on all `x : ℕ`, showing that all `n` rows
(`0 ≤ i < n`) in `Polynomial.exists_poly_of_sum_mul_choose_eq` are essential. -/
theorem not_exists_poly_eval_eq_alternatingSignPair_zero :
    ¬ ∃ P : ℚ[X], ∀ x : ℕ, alternatingSignPair 0 x = P.eval (x : ℚ) := by
  rintro ⟨P, hP⟩
  have hP_one : P = 1 := by
    apply eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun k : ℕ ↦ ((2 * k : ℕ) : ℚ)) := fun a b hab ↦ by
      have hab' : 2 * a = 2 * b := Nat.cast_injective hab
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, ← hP (2 * k), alternatingSignPair_zero, pow_mul]
    norm_num
  have h1 := hP 1
  rw [hP_one, alternatingSignPair_zero, pow_one, eval_one] at h1
  norm_num at h1

end SharpnessWitness

end Polynomial
