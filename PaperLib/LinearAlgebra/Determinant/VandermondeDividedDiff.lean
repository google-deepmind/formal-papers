/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Difference-of-Powers Determinants and Vandermonde Divided-Difference Identities

This module establishes two reusable determinantal identities and their supporting
symmetric-function and Lagrange divided-difference infrastructure:

1. **Difference-of-powers determinant / antisymmetrizer identity**: over an arbitrary commutative
   ring `R`, for any `n : ℕ` and `x y : Fin n → R`,
   `det ((x i) ^ (j + 1) - (y i) ^ (j + 1))` equals the signed permutation sum
   `∑ σ : Equiv.Perm (Fin n), sign σ * ∏ i, ∏ j ≥ i, (x (σ j) - y (σ i))`.
   The proof works directly over any commutative ring via elementary-symmetric column combinations
   and Laplace expansion along the last column, without assuming an integral domain or inverting
   determinants.
2. **Complete homogeneous symmetric functions and integer-degree reciprocity**:
   `Finset.completeHomog` (over any commutative semiring, bridged to `MvPolynomial.hsymm`) and its
   integer-degree extension `Finset.extCompleteHomog` (over any field), satisfying reciprocity
   `h_d(x) = (-1)^(#s + 1) * (∏ x_i⁻¹) * h_{-d - #s}(x⁻¹)` and Pascal's recurrence across all
   `d : ℤ`.
3. **Vandermonde-quotient determinant identity and Laurent divided-difference expansion**:
   for a field `K`, pairwise distinct nodes `x : Fin n → K`, and functions `f : Fin n → K → K`,
   the Vandermonde determinant times the determinant of prefix Lagrange divided differences
   `Finset.dividedDiffEval (Finset.Iic i) x (f j)` equals `det (f j (x i))`. On monomials `t ^ m`
   (`m : ℕ` unconditionally, and `m : ℤ` on nonzero nodes), `Finset.dividedDiffEval` evaluates to
   `Finset.extCompleteHomog s x (m - #s + 1)`, yielding the exact coefficient expansion for both
   `Polynomial K` and `LaurentPolynomial K`.
4. **Non-vacuity and sharpness witnesses**: explicit `Fin 2` and `Fin 3` rational/integer
   evaluations and a sharpness counterexample showing that nonzero nodes are required for negative
   exponents.

## Main declarations

* `Matrix.det_sub_pow_succ_eq_sum_perm`
* `Finset.completeHomog`, `Finset.completeHomog_def`, `Finset.completeHomog_zero`,
  `Finset.completeHomog_empty_succ`, `Finset.completeHomog_singleton`, `Finset.completeHomog_one`,
  `Finset.map_completeHomog`, `Finset.completeHomog_map`, `Finset.completeHomog_insert`,
  `Finset.completeHomog_insert_succ`, `Finset.completeHomog_univ_eq_eval_hsymm`
* `Finset.extCompleteHomog`, `Finset.extCompleteHomog_def`, `Finset.extCompleteHomog_ofNat`,
  `Finset.extCompleteHomog_of_nonneg`, `Finset.extCompleteHomog_of_neg_card_lt_of_lt_zero`,
  `Finset.extCompleteHomog_of_le_neg_card`, `Finset.extCompleteHomog_map`,
  `Finset.extCompleteHomog_reciprocity`, `Finset.extCompleteHomog_singleton`,
  `Finset.extCompleteHomog_insert_succ`
* `Finset.dividedDiffEval`, `Finset.dividedDiffEval_def`, `Finset.dividedDiffEval_empty`,
  `Finset.dividedDiffEval_singleton`, `Finset.dividedDiffEval_map`, `Finset.dividedDiffEval_pow`,
  `Finset.dividedDiffEval_zpow`, `Finset.dividedDiffEval_polynomial_eval`,
  `Finset.dividedDiffEval_laurent_smeval`
* `Matrix.det_dividedDiffEval_mul_vandermonde`, `Matrix.det_dividedDiffEval_eq_div_vandermonde`
* `Matrix.det_sub_pow_succ_witness_fin_two`, `Matrix.det_sub_pow_succ_witness_fin_three`,
  `Matrix.det_dividedDiffEval_witness_fin_two`, `Finset.dividedDiffEval_zpow_neg_witness_fin_two`,
  `Finset.dividedDiffEval_zpow_zero_node_counterexample`

## References

* Florian Aigner, Ilse Fischer, *The relation between alternating sign matrices and descending
  plane partitions: $n+3$ pairs of equivalent statistics*, arXiv:2106.11568 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### Part 1: Difference-of-Powers Determinant Identity -/

namespace Matrix

section SubPowSucc

variable {R : Type*} [CommRing R]

private lemma prod_sub_eq_sum_esymm {m : ℕ} (x : Fin m → R) (z : R) :
    ∏ k : Fin m, (z - x k) =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : R) ^ r * (Finset.univ.val.map x).esymm r * z ^ (m - r) := by
  have hvieta := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map x)
  have heval := congr_arg (Polynomial.evalRingHom z) hvieta
  have hcard : (Finset.univ.val.map x).card = m := by simp
  rw [hcard] at heval
  have hlhs :
      Polynomial.evalRingHom z
          (((Finset.univ.val.map x).map fun t ↦ Polynomial.X - Polynomial.C t).prod) =
        ∏ k : Fin m, (z - x k) := by
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    change (Finset.univ.val.map fun k : Fin m ↦
      Polynomial.eval z (Polynomial.X - Polynomial.C (x k))).prod = _
    simp [Finset.prod]
  rw [hlhs, map_sum] at heval
  refine heval.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  simp [mul_assoc]

private lemma sum_esymm_mul_sub_pow_succ {m : ℕ} (x y : Fin (m + 1) → R) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1),
        ((-1 : R) ^ (m - j.val) * (Finset.univ.val.map x).esymm (m - j.val)) *
          (x i ^ (j.val + 1) - y i ^ (j.val + 1)) =
      (-1 : R) ^ m * ∏ k : Fin (m + 1), (x k - y i) := by
  have hx : ∏ k : Fin (m + 1), (x i - x k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))
  have hy :
      ∏ k : Fin (m + 1), (y i - x k) = (-1 : R) ^ (m + 1) * ∏ k : Fin (m + 1), (x k - y i) := by
    calc
      ∏ k : Fin (m + 1), (y i - x k)
          = ∏ k : Fin (m + 1), ((-1 : R) * (x k - y i)) :=
            Finset.prod_congr rfl fun k _ ↦ by ring
      _ = (-1 : R) ^ (m + 1) * ∏ k : Fin (m + 1), (x k - y i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hdiff :
      ∏ k : Fin (m + 1), (x i - x k) - ∏ k : Fin (m + 1), (y i - x k) =
        ∑ r ∈ Finset.range (m + 2),
          (-1 : R) ^ r * (Finset.univ.val.map x).esymm r *
            (x i ^ (m + 1 - r) - y i ^ (m + 1 - r)) := by
    rw [prod_sub_eq_sum_esymm x (x i), prod_sub_eq_sum_esymm x (y i), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hlhs_simp :
      ∏ k : Fin (m + 1), (x i - x k) - ∏ k : Fin (m + 1), (y i - x k) =
        (-1 : R) ^ m * ∏ k : Fin (m + 1), (x k - y i) := by
    rw [hx, hy, pow_succ]
    ring
  rw [hlhs_simp, Finset.sum_range_succ] at hdiff
  have hlast : m + 1 - (m + 1) = 0 := Nat.sub_self _
  simp only [hlast, pow_zero, sub_self, mul_zero, add_zero] at hdiff
  rw [hdiff, ← Fin.sum_univ_eq_sum_range]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Equiv.sum_comp Fin.revPerm (fun r : Fin (m + 1) ↦
      (-1 : R) ^ r.val * (Finset.univ.val.map x).esymm r.val *
        (x i ^ (m + 1 - r.val) - y i ^ (m + 1 - r.val))))
  have hrev : (Fin.revPerm j).val = m - j.val := by simp [Fin.val_rev]
  have hexp : m + 1 - (m - j.val) = j.val + 1 := by omega
  rw [hrev, hexp]

private lemma det_updateCol_add_sum_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (c : Fin m → R) :
    (A.updateCol (Fin.last m) (fun i ↦ A i (Fin.last m) + ∑ j : Fin m, c j * A i j.castSucc)).det =
      A.det := by
  have hlin :
      ∀ (s : Finset (Fin m)),
        (A.updateCol (Fin.last m)
          (fun i ↦ A i (Fin.last m) + ∑ j ∈ s, c j * A i j.castSucc)).det = A.det := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, add_zero]
      have hA : A.updateCol (Fin.last m) (fun i ↦ A i (Fin.last m)) = A := by
        ext i j
        by_cases hj : j = Fin.last m
        · subst hj; simp
        · simp [Matrix.updateCol_ne hj]
      rw [hA]
    | @insert a s ha ih =>
      have hcol :
          (fun i ↦ A i (Fin.last m) + ∑ j ∈ insert a s, c j * A i j.castSucc) =
            (fun i ↦ A i (Fin.last m) + ∑ j ∈ s, c j * A i j.castSucc) +
              c a • (fun i ↦ A i a.castSucc) := by
        ext i
        simp [Finset.sum_insert ha, add_left_comm, add_comm]
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ih]
      have hzero : (A.updateCol (Fin.last m) (fun i ↦ A i a.castSucc)).det = 0 := by
        refine Matrix.det_zero_of_column_eq (i := Fin.last m) (j := a.castSucc)
          (Fin.castSucc_lt_last a).ne' ?_
        intro k
        simp
      rw [hzero, mul_zero, add_zero]
  exact hlin Finset.univ

private lemma sum_perm_prod_sub_succ {n : ℕ} (x y : Fin (n + 2) → R) :
    ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : R) *
        ∏ i : Fin (n + 2), ∏ j ∈ Finset.Ici i, (x (σ j) - y (σ i)) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val * (∏ k : Fin (n + 2), (x k - y i)) *
        ∑ τ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign τ : R) *
          ∏ a : Fin (n + 1), ∏ b ∈ Finset.Ici a,
            (x (i.succAbove (τ b)) - y (i.succAbove (τ a))) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Equiv.Perm.decomposeFin'_symm]
  have hsign :
      (Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm i τ) : R) =
        (-1 : R) ^ i.val * (Equiv.Perm.sign τ : R) := by
    rw [Equiv.Perm.sign_decomposeFin'Symm]
    push_cast
    rfl
  rw [hsign, Fin.prod_univ_succ]
  have h0 :
      ∏ j ∈ Finset.Ici (0 : Fin (n + 2)),
          (x (Equiv.Perm.decomposeFin'Symm i τ j) - y (Equiv.Perm.decomposeFin'Symm i τ 0)) =
        ∏ k : Fin (n + 2), (x k - y i) := by
    have hIci0 : Finset.Ici (0 : Fin (n + 2)) = Finset.univ := by
      ext j; simp
    rw [hIci0, Equiv.Perm.decomposeFin'Symm_zero]
    exact Equiv.prod_comp (Equiv.Perm.decomposeFin'Symm i τ) (fun k ↦ x k - y i)
  have htail :
      ∏ a : Fin (n + 1),
          ∏ b ∈ Finset.Ici a.succ,
            (x (Equiv.Perm.decomposeFin'Symm i τ b) - y (Equiv.Perm.decomposeFin'Symm i τ a.succ)) =
        ∏ a : Fin (n + 1), ∏ b ∈ Finset.Ici a,
          (x (i.succAbove (τ b)) - y (i.succAbove (τ a))) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hIci : Finset.Ici a.succ = (Finset.Ici a).map (Fin.succEmb (n + 1)) := by
      ext b
      refine Fin.cases ?_ (fun b' ↦ ?_) b
      · simp
      · simp [Fin.succ_le_succ_iff]
    rw [hIci, Finset.prod_map]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp
  rw [h0, htail]
  ring

/-- **Difference-of-powers determinant / antisymmetrizer identity**:
over any commutative ring `R`, the determinant of the `n × n` matrix with `(i, j)`-entry
`x i ^ (j + 1) - y i ^ (j + 1)` equals the signed permutation sum
`∑ σ, sign σ * ∏ i, ∏ j ≥ i, (x (σ j) - y (σ i))`. -/
theorem det_sub_pow_succ_eq_sum_perm {n : ℕ} (x y : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ x i ^ (j.val + 1) - y i ^ (j.val + 1)).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ici i, (x (σ j) - y (σ i)) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    cases m with
    | zero =>
      simp [Matrix.det_unique]
    | succ k =>
      set A : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
        Matrix.of fun i j ↦ x i ^ (j.val + 1) - y i ^ (j.val + 1)
      let c : Fin (k + 1) → R := fun j ↦
        (-1 : R) ^ (k + 1 - j.val) * (Finset.univ.val.map x).esymm (k + 1 - j.val)
      set B : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
        A.updateCol (Fin.last (k + 1))
          (fun i ↦ A i (Fin.last (k + 1)) + ∑ j : Fin (k + 1), c j * A i j.castSucc)
      have hAB : B.det = A.det := det_updateCol_add_sum_eq A c
      have hBlast : ∀ i : Fin (k + 2),
          B i (Fin.last (k + 1)) = (-1 : R) ^ (k + 1) * ∏ t : Fin (k + 2), (x t - y i) := by
        intro i
        have hsum := sum_esymm_mul_sub_pow_succ x y i
        rw [Fin.sum_univ_castSucc] at hsum
        have hlast_c :
            (-1 : R) ^ (k + 1 - (Fin.last (k + 1)).val) *
              (Finset.univ.val.map x).esymm (k + 1 - (Fin.last (k + 1)).val) = 1 := by
          simp
        rw [hlast_c, one_mul] at hsum
        rw [show B i (Fin.last (k + 1)) =
            A i (Fin.last (k + 1)) + ∑ j : Fin (k + 1), c j * A i j.castSucc by
          simp [B]]
        rw [add_comm]
        exact hsum
      have hBsub : ∀ i : Fin (k + 2),
          B.submatrix i.succAbove (Fin.last (k + 1)).succAbove =
            Matrix.of fun a b : Fin (k + 1) ↦
              x (i.succAbove a) ^ (b.val + 1) - y (i.succAbove a) ^ (b.val + 1) := by
        intro i
        ext a b
        have hne : (Fin.last (k + 1)).succAbove b ≠ Fin.last (k + 1) :=
          Fin.succAbove_ne (Fin.last (k + 1)) b
        simp [B, A]
      rw [← hAB, Matrix.det_succ_column B (Fin.last (k + 1)), sum_perm_prod_sub_succ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hBlast i, hBsub i, ih (fun a ↦ x (i.succAbove a)) (fun a ↦ y (i.succAbove a))]
      have hsign :
          (-1 : R) ^ (i.val + (Fin.last (k + 1)).val) * (-1 : R) ^ (k + 1) = (-1 : R) ^ i.val := by
        rw [Fin.val_last, ← pow_add, show i.val + (k + 1) + (k + 1) = i.val + 2 * (k + 1) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      calc
        (-1 : R) ^ (i.val + (Fin.last (k + 1)).val) *
            ((-1 : R) ^ (k + 1) * ∏ t : Fin (k + 2), (x t - y i)) *
            ∑ σ : Equiv.Perm (Fin (k + 1)), (Equiv.Perm.sign σ : R) *
              ∏ a : Fin (k + 1), ∏ b ∈ Finset.Ici a,
                (x (i.succAbove (σ b)) - y (i.succAbove (σ a)))
            = ((-1 : R) ^ (i.val + (Fin.last (k + 1)).val) * (-1 : R) ^ (k + 1)) *
                (∏ t : Fin (k + 2), (x t - y i)) *
                ∑ σ : Equiv.Perm (Fin (k + 1)), (Equiv.Perm.sign σ : R) *
                  ∏ a : Fin (k + 1), ∏ b ∈ Finset.Ici a,
                    (x (i.succAbove (σ b)) - y (i.succAbove (σ a))) := by
              ring
        _ = (-1 : R) ^ i.val * (∏ t : Fin (k + 2), (x t - y i)) *
              ∑ σ : Equiv.Perm (Fin (k + 1)), (Equiv.Perm.sign σ : R) *
                ∏ a : Fin (k + 1), ∏ b ∈ Finset.Ici a,
                  (x (i.succAbove (σ b)) - y (i.succAbove (σ a))) := by
              rw [hsign]

end SubPowSucc

end Matrix

/-! ### Part 2: Complete Homogeneous Symmetric Functions and Extended Reciprocity -/

namespace Finset

section CompleteHomog

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S] [DecidableEq ι]

/-- The degree-`d` complete homogeneous symmetric function evaluated at `x` over a finite index
set `s`: the sum over all multisets of size `d` supported in `s` of the product of their `x`-values.
-/
def completeHomog (s : Finset ι) (x : ι → R) (d : ℕ) : R :=
  ∑ m ∈ s.sym d, (m.val.map x).prod

theorem completeHomog_def (s : Finset ι) (x : ι → R) (d : ℕ) :
    completeHomog s x d = ∑ m ∈ s.sym d, (m.val.map x).prod := rfl

@[simp]
theorem completeHomog_zero (s : Finset ι) (x : ι → R) : completeHomog s x 0 = 1 := by
  rw [completeHomog, Finset.sym_zero, Finset.sum_singleton]
  change (Multiset.map x 0).prod = 1
  simp

@[simp]
theorem completeHomog_empty_succ (x : ι → R) (d : ℕ) :
    completeHomog (∅ : Finset ι) x (d + 1) = 0 := by
  simp [completeHomog]

@[simp]
theorem completeHomog_singleton (a : ι) (x : ι → R) (d : ℕ) :
    completeHomog ({a} : Finset ι) x d = x a ^ d := by
  rw [completeHomog, Finset.sym_singleton, Finset.sum_singleton]
  change (Multiset.map x (Multiset.replicate d a)).prod = x a ^ d
  simp

theorem completeHomog_congr {s : Finset ι} {x y : ι → R} (h : ∀ i ∈ s, x i = y i) (d : ℕ) :
    completeHomog s x d = completeHomog s y d := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  congr 1
  exact Multiset.map_congr rfl fun i hi ↦ h i (Finset.mem_sym_iff.mp hm i hi)

theorem map_completeHomog (f : R →+* S) (s : Finset ι) (x : ι → R) (d : ℕ) :
    f (completeHomog s x d) = completeHomog s (f ∘ x) d := by
  simp only [completeHomog, map_sum, map_multiset_prod, Multiset.map_map]

theorem completeHomog_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → R) (d : ℕ) :
    completeHomog (insert a s) x d =
      ∑ j ∈ Finset.range (d + 1), x a ^ j * completeHomog s x (d - j) := by
  rw [completeHomog, ← Fin.sum_univ_eq_sum_range]
  have heq :
      ∑ m ∈ (insert a s).sym d, (m.val.map x).prod =
        ∑ m : (insert a s).sym d, (m.val.val.map x).prod :=
    (Finset.sum_coe_sort ((insert a s).sym d) fun m ↦ (m.val.map x).prod).symm
  rw [heq, ← Equiv.sum_comp (Finset.symInsertEquiv ha).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [completeHomog, Finset.mul_sum,
    ← Finset.sum_coe_sort (s.sym (d - j.val)) fun m ↦ x a ^ j.val * (m.val.map x).prod]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hval : (((Finset.symInsertEquiv ha).symm ⟨j, m⟩).val : Sym ι d).val =
      m.val.val + Multiset.replicate j.val a := by
    change (m.val.fill a j).val = m.val.val + Multiset.replicate j.val a
    rfl
  rw [hval, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    mul_comm]

theorem completeHomog_map {κ : Type*} [DecidableEq κ] (e : ι ↪ κ) (s : Finset ι) (x : κ → R)
    (d : ℕ) :
    completeHomog (s.map e) x d = completeHomog s (x ∘ e) d := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    cases d <;> simp
  | @insert a s ha ih =>
    have hea : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, completeHomog_insert hea, completeHomog_insert ha]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih (d - j), Function.comp_apply]

@[simp]
theorem completeHomog_one (s : Finset ι) (x : ι → R) :
    completeHomog s x 1 = ∑ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [completeHomog_insert ha x 1, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_insert ha, ih]
    simp [add_comm]

/-- Pascal's recurrence for complete homogeneous symmetric functions when inserting a new node. -/
theorem completeHomog_insert_succ {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → R) (d : ℕ) :
    completeHomog (insert a s) x (d + 1) =
      completeHomog s x (d + 1) + x a * completeHomog (insert a s) x d := by
  rw [completeHomog_insert ha x (d + 1), Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
    add_comm, completeHomog_insert ha x d, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', mul_assoc, Nat.succ_sub_succ]

/-- Bridge between `Finset.completeHomog` on `Finset.univ` and Mathlib's `MvPolynomial.hsymm`. -/
theorem completeHomog_univ_eq_eval_hsymm [Fintype ι] (x : ι → R) (d : ℕ) :
    completeHomog (Finset.univ : Finset ι) x d =
      MvPolynomial.eval x (MvPolynomial.hsymm ι R d) := by
  rw [completeHomog, MvPolynomial.hsymm, map_sum]
  have hsym : (Finset.univ : Finset ι).sym d = Finset.univ := by
    ext m
    simp
  rw [hsym]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_multiset_prod, Multiset.map_map]
  simp [Function.comp_def]

end CompleteHomog

section ExtCompleteHomog

variable {ι K : Type*} [Field K] [DecidableEq ι]

/-- Extension of the complete homogeneous symmetric function to arbitrary integer degrees `d : ℤ`:
* for `0 ≤ d`, `completeHomog s x d.toNat`;
* for `-s.card < d < 0`, `0`;
* for `d ≤ -s.card`, `(-1)^(s.card + 1) * (∏ i ∈ s, (x i)⁻¹) * completeHomog s (x⁻¹) (-d - #s)`. -/
def extCompleteHomog (s : Finset ι) (x : ι → K) (d : ℤ) : K :=
  if 0 ≤ d then
    completeHomog s x d.toNat
  else if d ≤ -(s.card : ℤ) then
    (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
      completeHomog s (fun i ↦ (x i)⁻¹) (-d - s.card).toNat
  else
    0

theorem extCompleteHomog_def (s : Finset ι) (x : ι → K) (d : ℤ) :
    extCompleteHomog s x d =
      if 0 ≤ d then
        completeHomog s x d.toNat
      else if d ≤ -(s.card : ℤ) then
        (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
          completeHomog s (fun i ↦ (x i)⁻¹) (-d - s.card).toNat
      else
        0 := rfl

@[simp]
theorem extCompleteHomog_ofNat (s : Finset ι) (x : ι → K) (d : ℕ) :
    extCompleteHomog s x (d : ℤ) = completeHomog s x d := by
  simp [extCompleteHomog]

theorem extCompleteHomog_of_nonneg {s : Finset ι} {x : ι → K} {d : ℤ} (hd : 0 ≤ d) :
    extCompleteHomog s x d = completeHomog s x d.toNat := by
  simp [extCompleteHomog, hd]

theorem extCompleteHomog_of_neg_card_lt_of_lt_zero {s : Finset ι} {x : ι → K} {d : ℤ}
    (h1 : -(s.card : ℤ) < d) (h2 : d < 0) :
    extCompleteHomog s x d = 0 := by
  have h1' : ¬ d ≤ -(s.card : ℤ) := not_le.mpr h1
  have h2' : ¬ 0 ≤ d := not_le.mpr h2
  simp [extCompleteHomog, h1', h2']

theorem extCompleteHomog_of_le_neg_card {s : Finset ι} {x : ι → K} {d : ℤ}
    (hs : s.Nonempty) (h : d ≤ -(s.card : ℤ)) :
    extCompleteHomog s x d =
      (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
        completeHomog s (fun i ↦ (x i)⁻¹) (-d - s.card).toNat := by
  have hpos : (0 : ℤ) < s.card := Int.natCast_pos.mpr hs.card_pos
  have hlt : ¬ 0 ≤ d := by omega
  simp [extCompleteHomog, hlt, h]

theorem extCompleteHomog_congr {s : Finset ι} {x y : ι → K} (h : ∀ i ∈ s, x i = y i) (d : ℤ) :
    extCompleteHomog s x d = extCompleteHomog s y d := by
  simp only [extCompleteHomog]
  split_ifs
  · exact completeHomog_congr h _
  · congr 1
    · congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by rw [h i hi]
    · exact completeHomog_congr (fun i hi ↦ by rw [h i hi]) _
  · rfl

theorem extCompleteHomog_map {κ : Type*} [DecidableEq κ] (e : ι ↪ κ) (s : Finset ι) (x : κ → K)
    (d : ℤ) :
    extCompleteHomog (s.map e) x d = extCompleteHomog s (x ∘ e) d := by
  simp only [extCompleteHomog, Finset.card_map, Finset.prod_map]
  split_ifs
  · exact completeHomog_map e s x _
  · congr 1
    exact completeHomog_map e s (fun i ↦ (x i)⁻¹) _
  · rfl

/-- Reciprocity law for the integer-degree extended complete homogeneous symmetric function:
for nonempty `s` and nonzero nodes `x`,
`extCompleteHomog s x d = (-1)^(#s + 1) * (∏ i ∈ s, (x i)⁻¹) * extCompleteHomog s (x⁻¹) (-d - #s)`.
-/
theorem extCompleteHomog_reciprocity {s : Finset ι} (hs : s.Nonempty) {x : ι → K}
    (hx : ∀ i ∈ s, x i ≠ 0) (d : ℤ) :
    extCompleteHomog s x d =
      (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
        extCompleteHomog s (fun i ↦ (x i)⁻¹) (-d - s.card) := by
  have hpos : (0 : ℤ) < s.card := Int.natCast_pos.mpr hs.card_pos
  by_cases hd0 : 0 ≤ d
  · rw [extCompleteHomog_of_nonneg hd0, extCompleteHomog_of_le_neg_card hs (by omega)]
    have hinv : (fun i ↦ ((x i)⁻¹)⁻¹) = x := funext fun i ↦ inv_inv (x i)
    have hdeg : (-(-d - (s.card : ℤ)) - (s.card : ℤ)).toNat = d.toNat := by
      congr 1; omega
    rw [hinv, hdeg]
    have hprod : (∏ i ∈ s, (x i)⁻¹) * (∏ i ∈ s, x i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i hi ↦ inv_mul_cancel₀ (hx i hi)
    have hsign : (-1 : K) ^ (s.card + 1) * (-1 : K) ^ (s.card + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      completeHomog s x d.toNat
          = 1 * 1 * completeHomog s x d.toNat := by ring
      _ = ((-1 : K) ^ (s.card + 1) * (-1 : K) ^ (s.card + 1)) *
            ((∏ i ∈ s, (x i)⁻¹) * (∏ i ∈ s, x i)) * completeHomog s x d.toNat := by
            rw [hsign, hprod]
      _ = (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
            ((-1 : K) ^ (s.card + 1) * (∏ i ∈ s, x i) * completeHomog s x d.toNat) := by
            ring
  · by_cases hd1 : d ≤ -(s.card : ℤ)
    · rw [extCompleteHomog_of_le_neg_card hs hd1, extCompleteHomog_of_nonneg (by omega)]
    · rw [extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega),
        extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega), mul_zero]

@[simp]
theorem extCompleteHomog_singleton (a : ι) (x : ι → K) (d : ℤ) :
    extCompleteHomog ({a} : Finset ι) x d = x a ^ d := by
  by_cases hd : 0 ≤ d
  · lift d to ℕ using hd
    simp
  · have hle : d ≤ -((({a} : Finset ι).card : ℤ)) := by simp; omega
    rw [extCompleteHomog_of_le_neg_card (Finset.singleton_nonempty a) hle]
    simp only [Finset.card_singleton, Finset.prod_singleton, completeHomog_singleton, Nat.cast_one]
    have hsign : (-1 : K) ^ (1 + 1) = 1 := by norm_num
    rw [hsign, one_mul, inv_pow, ← mul_inv, ← pow_succ']
    have hk : (((-d - 1).toNat + 1 : ℕ) : ℤ) = -d := by omega
    rw [← zpow_natCast, hk, zpow_neg, inv_inv]

/-- Extended Pascal recurrence for `extCompleteHomog` across all integer degrees `d : ℤ`. -/
theorem extCompleteHomog_insert_succ {s : Finset ι} (hs : s.Nonempty) {a : ι} (ha : a ∉ s)
    {x : ι → K} (hx : ∀ i ∈ insert a s, x i ≠ 0) (d : ℤ) :
    extCompleteHomog (insert a s) x d =
      extCompleteHomog s x d + x a * extCompleteHomog (insert a s) x (d - 1) := by
  have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
  have hcard_z : ((insert a s).card : ℤ) = (s.card : ℤ) + 1 := by exact_mod_cast hcard
  have hpos : (0 : ℤ) < s.card := Int.natCast_pos.mpr hs.card_pos
  have hxa : x a ≠ 0 := hx a (Finset.mem_insert_self a s)
  have hpow : (-1 : K) ^ (s.card + 1 + 1) = -(-1 : K) ^ (s.card + 1) := by
    rw [pow_succ]; ring
  by_cases hd0 : 0 ≤ d
  · lift d to ℕ using hd0
    cases d with
    | zero =>
      have h0_l : extCompleteHomog (insert a s) x 0 = 1 := by
        simpa using extCompleteHomog_ofNat (insert a s) x 0
      have h0_r : extCompleteHomog s x 0 = 1 := by
        simpa using extCompleteHomog_ofNat s x 0
      have hm1 : extCompleteHomog (insert a s) x (-1) = 0 :=
        extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega)
      simp only [Nat.cast_zero, zero_sub, h0_l, h0_r, hm1, mul_zero, add_zero]
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hk, extCompleteHomog_ofNat, extCompleteHomog_ofNat, extCompleteHomog_ofNat]
      exact completeHomog_insert_succ ha x k
  · by_cases hd1 : -(s.card : ℤ) < d
    · rw [extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega),
        extCompleteHomog_of_neg_card_lt_of_lt_zero hd1 (by omega),
        extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega),
        mul_zero, add_zero]
    · by_cases hd2 : d = -(s.card : ℤ)
      · subst hd2
        rw [extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega),
          extCompleteHomog_of_le_neg_card hs le_rfl,
          extCompleteHomog_of_le_neg_card (Finset.insert_nonempty a s) (by omega)]
        rw [hcard, Finset.prod_insert ha, hpow]
        have h0s : (-(-(s.card : ℤ)) - (s.card : ℤ)).toNat = 0 := by omega
        have h0a : (-(-(s.card : ℤ) - 1) - ((s.card + 1 : ℕ) : ℤ)).toNat = 0 := by omega
        rw [h0s, h0a, completeHomog_zero, completeHomog_zero, mul_one, mul_one]
        have hcancel : x a * (x a)⁻¹ = 1 := mul_inv_cancel₀ hxa
        calc
          (0 : K) = (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) -
              (x a * (x a)⁻¹) * ((-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹)) := by
            rw [hcancel, one_mul, sub_self]
          _ = (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) +
              x a * (-(-1 : K) ^ (s.card + 1) * ((x a)⁻¹ * ∏ i ∈ s, (x i)⁻¹)) := by ring
      · rw [extCompleteHomog_of_le_neg_card (Finset.insert_nonempty a s) (by omega),
          extCompleteHomog_of_le_neg_card hs (by omega),
          extCompleteHomog_of_le_neg_card (Finset.insert_nonempty a s) (by omega)]
        rw [hcard, Finset.prod_insert ha, hpow]
        set k : ℕ := (-d - (s.card : ℤ) - 1).toNat
        have hk1 : (-d - ((s.card + 1 : ℕ) : ℤ)).toNat = k := by
          dsimp [k]; congr 1; omega
        have hk2 : (-d - (s.card : ℤ)).toNat = k + 1 := by
          dsimp [k]; omega
        have hk3 : (-(d - 1) - ((s.card + 1 : ℕ) : ℤ)).toNat = k + 1 := by
          dsimp [k]; omega
        rw [hk1, hk2, hk3]
        have hpas := completeHomog_insert_succ ha (fun i ↦ (x i)⁻¹) k
        have hcancel : x a * (x a)⁻¹ = 1 := mul_inv_cancel₀ hxa
        calc
          -(-1 : K) ^ (s.card + 1) * ((x a)⁻¹ * ∏ i ∈ s, (x i)⁻¹) *
              completeHomog (insert a s) (fun i ↦ (x i)⁻¹) k
              = (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
                  (completeHomog s (fun i ↦ (x i)⁻¹) (k + 1) -
                    completeHomog (insert a s) (fun i ↦ (x i)⁻¹) (k + 1)) := by
                rw [hpas]
                ring
          _ = (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
                completeHomog s (fun i ↦ (x i)⁻¹) (k + 1) +
              (x a * (x a)⁻¹) * (-(-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
                completeHomog (insert a s) (fun i ↦ (x i)⁻¹) (k + 1)) := by
                rw [hcancel, one_mul]
                ring
          _ = (-1 : K) ^ (s.card + 1) * (∏ i ∈ s, (x i)⁻¹) *
                completeHomog s (fun i ↦ (x i)⁻¹) (k + 1) +
              x a * (-(-1 : K) ^ (s.card + 1) * ((x a)⁻¹ * ∏ i ∈ s, (x i)⁻¹) *
                completeHomog (insert a s) (fun i ↦ (x i)⁻¹) (k + 1)) := by
                ring

end ExtCompleteHomog

/-! ### Part 3: Lagrange Divided-Difference Sum and Laurent Monomial Expansion -/

section DividedDiffEval

variable {ι K : Type*} [Field K] [DecidableEq ι]

/-- The Lagrange divided-difference evaluation of `f` on nodes `x` indexed by `s`:
`∑ k ∈ s, f (x k) / ∏ l ∈ s.erase k, (x k - x l)`. -/
def dividedDiffEval (s : Finset ι) (x : ι → K) (f : K → K) : K :=
  ∑ k ∈ s, f (x k) / ∏ l ∈ s.erase k, (x k - x l)

theorem dividedDiffEval_def (s : Finset ι) (x : ι → K) (f : K → K) :
    dividedDiffEval s x f = ∑ k ∈ s, f (x k) / ∏ l ∈ s.erase k, (x k - x l) := rfl

@[simp]
theorem dividedDiffEval_empty (x : ι → K) (f : K → K) :
    dividedDiffEval (∅ : Finset ι) x f = 0 := by
  simp [dividedDiffEval]

@[simp]
theorem dividedDiffEval_singleton (a : ι) (x : ι → K) (f : K → K) :
    dividedDiffEval ({a} : Finset ι) x f = f (x a) := by
  simp [dividedDiffEval]

@[simp]
theorem dividedDiffEval_zero (s : Finset ι) (x : ι → K) :
    dividedDiffEval s x 0 = 0 := by
  simp [dividedDiffEval]

theorem dividedDiffEval_add (s : Finset ι) (x : ι → K) (f g : K → K) :
    dividedDiffEval s x (fun t ↦ f t + g t) =
      dividedDiffEval s x f + dividedDiffEval s x g := by
  simp only [dividedDiffEval, add_div, Finset.sum_add_distrib]

theorem dividedDiffEval_smul (s : Finset ι) (x : ι → K) (c : K) (f : K → K) :
    dividedDiffEval s x (fun t ↦ c * f t) = c * dividedDiffEval s x f := by
  simp only [dividedDiffEval, mul_div_assoc, Finset.mul_sum]

theorem dividedDiffEval_sum {α : Type*} (s : Finset ι) (x : ι → K) (t : Finset α)
    (g : α → K → K) :
    dividedDiffEval s x (fun z ↦ ∑ a ∈ t, g a z) =
      ∑ a ∈ t, dividedDiffEval s x (g a) := by
  simp only [dividedDiffEval, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

theorem dividedDiffEval_congr {s : Finset ι} {x : ι → K} {f g : K → K}
    (h : ∀ i ∈ s, f (x i) = g (x i)) :
    dividedDiffEval s x f = dividedDiffEval s x g := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k hk]

theorem dividedDiffEval_map {κ : Type*} [DecidableEq κ] (e : ι ↪ κ) (s : Finset ι) (x : κ → K)
    (f : K → K) :
    dividedDiffEval (s.map e) x f = dividedDiffEval s (x ∘ e) f := by
  rw [dividedDiffEval, dividedDiffEval, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have herase : (s.map e).erase (e k) = (s.erase k).map e := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h ↦ hne (congr_arg e h), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun h ↦ hne (e.injective h), a, ha, rfl⟩
  rw [herase, Finset.prod_map]
  rfl

private lemma coeff_basis_card_sub_one {s : Finset ι} {x : ι → K}
    (hx : Set.InjOn x s) {k : ι} (hk : k ∈ s) :
    (Lagrange.basis s x k).coeff (s.card - 1) = (∏ l ∈ s.erase k, (x k - x l))⁻¹ := by
  have hdeg : (Lagrange.basis s x k).natDegree = s.card - 1 := Lagrange.natDegree_basis hx hk
  rw [← hdeg, ← Polynomial.leadingCoeff, Lagrange.basis, Polynomial.leadingCoeff_prod,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X_sub_C, mul_one]

private lemma dividedDiffEval_one_eq_zero {s : Finset ι} {x : ι → K}
    (hx : Set.InjOn x s) (hcard : 2 ≤ s.card) :
    dividedDiffEval s x (fun _ ↦ 1) = 0 := by
  have hinterp : Lagrange.interpolate s x (fun _ ↦ (1 : K)) = 1 := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hx
      (Lagrange.degree_interpolate_lt _ hx) ?_ ?_
    · rw [Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr (show 0 < s.card by omega)
    · intro i hi
      rw [Lagrange.eval_interpolate_at_node _ hx hi, Polynomial.eval_one]
  have hcoeff := congr_arg (fun p : Polynomial K ↦ p.coeff (s.card - 1)) hinterp
  have hne : s.card - 1 ≠ 0 := by omega
  simp only [Polynomial.coeff_one, hne, ↓reduceIte] at hcoeff
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  rw [dividedDiffEval, ← hcoeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.coeff_C_mul, one_mul, coeff_basis_card_sub_one hx hk, one_div]

private lemma dividedDiffEval_pow_insert {s : Finset ι} (hs : s.Nonempty) {a : ι} (ha : a ∉ s)
    {x : ι → K} (hx : Set.InjOn x ((insert a s : Finset ι) : Set ι)) (m : ℕ) :
    dividedDiffEval (insert a s) x (fun t ↦ t ^ m) =
      ∑ j ∈ Finset.range m, x a ^ j * dividedDiffEval s x (fun t ↦ t ^ (m - 1 - j)) := by
  have hcard : 2 ≤ (insert a s).card := by
    rw [Finset.card_insert_of_notMem ha]
    have := hs.card_pos
    omega
  cases m with
  | zero =>
    simpa only [pow_zero, Finset.range_zero, Finset.sum_empty] using
      dividedDiffEval_one_eq_zero hx hcard
  | succ m =>
    have hzero := dividedDiffEval_one_eq_zero hx hcard
    rw [dividedDiffEval, Finset.sum_insert ha] at hzero
    have hsum_neg :
        -(∑ k ∈ s, (1 : K) / ∏ l ∈ (insert a s).erase k, (x k - x l)) =
          1 / ∏ l ∈ (insert a s).erase a, (x a - x l) := by
      rw [neg_eq_iff_add_eq_zero, add_comm]
      exact hzero
    have hstep :
        ∑ k ∈ s, (x k ^ (m + 1) - x a ^ (m + 1)) /
            ∏ l ∈ (insert a s).erase k, (x k - x l) =
          ∑ j ∈ Finset.range (m + 1),
            x a ^ j * dividedDiffEval s x (fun t ↦ t ^ (m - j)) := by
      have hgeom : ∀ k ∈ s,
          (x k ^ (m + 1) - x a ^ (m + 1)) / ∏ l ∈ (insert a s).erase k, (x k - x l) =
            ∑ j ∈ Finset.range (m + 1),
              x a ^ j * (x k ^ (m - j) / ∏ l ∈ s.erase k, (x k - x l)) := by
        intro k hk
        have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
        have hxka : x k - x a ≠ 0 := sub_ne_zero.mpr fun h ↦
          hka (hx (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk))
            (Finset.mem_coe.mpr (Finset.mem_insert_self a s)) h)
        have herase : (insert a s).erase k = insert a (s.erase k) :=
          Finset.erase_insert_of_ne hka.symm
        have hanot : a ∉ s.erase k := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [herase, Finset.prod_insert hanot]
        have hfac :
            x k ^ (m + 1) - x a ^ (m + 1) =
              (x k - x a) * ∑ j ∈ Finset.range (m + 1), x a ^ j * x k ^ (m - j) := by
          have hg := geom_sum₂_mul (x a) (x k) (m + 1)
          simp only [Nat.add_sub_cancel] at hg
          rw [← neg_sub (x a ^ (m + 1)), ← hg]
          ring
        rw [hfac, mul_div_mul_left _ _ hxka, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hgeom, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dividedDiffEval, Finset.mul_sum]
    have hsplit :
        ∑ k ∈ s, (x k ^ (m + 1) - x a ^ (m + 1)) /
            ∏ l ∈ (insert a s).erase k, (x k - x l) =
          dividedDiffEval (insert a s) x (fun t ↦ t ^ (m + 1)) := by
      rw [dividedDiffEval, Finset.sum_insert ha]
      calc
        ∑ k ∈ s, (x k ^ (m + 1) - x a ^ (m + 1)) / ∏ l ∈ (insert a s).erase k, (x k - x l)
            = (∑ k ∈ s, x k ^ (m + 1) / ∏ l ∈ (insert a s).erase k, (x k - x l)) -
                x a ^ (m + 1) * ∑ k ∈ s, 1 / ∏ l ∈ (insert a s).erase k, (x k - x l) := by
              simp only [sub_div, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k ∈ s, x k ^ (m + 1) / ∏ l ∈ (insert a s).erase k, (x k - x l)) +
              x a ^ (m + 1) * (1 / ∏ l ∈ (insert a s).erase a, (x a - x l)) := by
              rw [← hsum_neg]
              ring
        _ = x a ^ (m + 1) / ∏ l ∈ (insert a s).erase a, (x a - x l) +
              ∑ k ∈ s, x k ^ (m + 1) / ∏ l ∈ (insert a s).erase k, (x k - x l) := by
              ring
    rw [← hsplit, hstep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- **Monomial divided-difference evaluation**: for any nonempty finite set `s`, injective nodes
`x` on `s`, and `m : ℕ`, the Lagrange divided difference of `t ↦ t ^ m` equals
`extCompleteHomog s x (m - #s + 1)` (i.e., `completeHomog s x (m + 1 - #s)` for `#s ≤ m + 1` and
`0` for `m + 1 < #s`). -/
theorem dividedDiffEval_pow {s : Finset ι} (hs : s.Nonempty) {x : ι → K} (hx : Set.InjOn x s)
    (m : ℕ) :
    dividedDiffEval s x (fun t ↦ t ^ m) = extCompleteHomog s x ((m : ℤ) - s.card + 1) := by
  induction s using Finset.induction_on generalizing m with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp [dividedDiffEval_singleton]
    · have hxs : Set.InjOn x s := hx.mono (Finset.subset_insert a s)
      rw [dividedDiffEval_pow_insert hs' ha hx m]
      have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hcard_z : ((insert a s).card : ℤ) = (s.card : ℤ) + 1 := by exact_mod_cast hcard
      by_cases hm : (insert a s).card ≤ m + 1
      · have hm_z : ((insert a s).card : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast hm
        have hnonneg : (0 : ℤ) ≤ (m : ℤ) - ((insert a s).card : ℤ) + 1 := by omega
        rw [extCompleteHomog_of_nonneg hnonneg]
        set d : ℕ := m - s.card
        have hd_eq : ((m : ℤ) - ((insert a s).card : ℤ) + 1).toNat = d := by
          dsimp [d]; omega
        rw [hd_eq, completeHomog_insert ha x d]
        have hle : d + 1 ≤ m := by
          have hs_pos : 1 ≤ s.card := hs'.card_pos
          rw [hcard] at hm; dsimp [d]; omega
        have hsum_split :
            ∑ j ∈ Finset.range m, x a ^ j * dividedDiffEval s x (fun t ↦ t ^ (m - 1 - j)) =
              ∑ j ∈ Finset.range (d + 1),
                x a ^ j * dividedDiffEval s x (fun t ↦ t ^ (m - 1 - j)) := by
          symm
          refine Finset.sum_subset (Finset.range_mono hle) fun j hj hjnot ↦ ?_
          rw [Finset.mem_range] at hj hjnot
          rw [ih hs' hxs (m - 1 - j)]
          have hzero : extCompleteHomog s x (((m - 1 - j : ℕ) : ℤ) - (s.card : ℤ) + 1) = 0 := by
            refine extCompleteHomog_of_neg_card_lt_of_lt_zero ?_ ?_
            · omega
            · dsimp [d] at hjnot; omega
          rw [hzero, mul_zero]
        rw [hsum_split]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [ih hs' hxs (m - 1 - j)]
        have hge : (0 : ℤ) ≤ ((m - 1 - j : ℕ) : ℤ) - (s.card : ℤ) + 1 := by
          dsimp [d] at hj; omega
        rw [extCompleteHomog_of_nonneg hge]
        congr 2
        dsimp [d] at hj ⊢
        omega
      · rw [extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega)]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [ih hs' hxs (m - 1 - j)]
        rw [extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by rw [hcard] at hm; omega),
          mul_zero]

/-- **Laurent monomial divided-difference evaluation**: for any nonempty finite set `s`, injective
nonzero nodes `x` on `s`, and any integer exponent `m : ℤ`,
`∑ k ∈ s, (x k) ^ m / ∏ l ∈ s.erase k, (x k - x l) = extCompleteHomog s x (m - #s + 1)`. -/
theorem dividedDiffEval_zpow {s : Finset ι} (hs : s.Nonempty) {x : ι → K} (hx : Set.InjOn x s)
    (hx0 : ∀ i ∈ s, x i ≠ 0) (m : ℤ) :
    dividedDiffEval s x (fun t ↦ t ^ m) = extCompleteHomog s x (m - s.card + 1) := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    simpa only [zpow_natCast] using dividedDiffEval_pow hs hx m
  · set n : ℕ := (-m - 1).toNat
    have hm_eq : m = -((n + 1 : ℕ) : ℤ) := by dsimp [n]; omega
    have hcard_pos : 1 ≤ s.card := hs.card_pos
    have hprod_inv :
        ∀ k ∈ s,
          ∏ l ∈ s.erase k, (x k - x l) =
            (-1 : K) ^ (s.card - 1) * x k ^ ((s.card : ℤ) - 2) * (∏ l ∈ s, x l) *
              ∏ l ∈ s.erase k, ((x k)⁻¹ - (x l)⁻¹) := by
      intro k hk
      have hfac : ∀ l ∈ s.erase k,
          x k - x l = (-1 : K) * x k * x l * ((x k)⁻¹ - (x l)⁻¹) := by
        intro l hl
        have hxk : x k ≠ 0 := hx0 k hk
        have hxl : x l ≠ 0 := hx0 l (Finset.mem_of_mem_erase hl)
        field_simp
        ring
      rw [Finset.prod_congr rfl hfac]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hk]
      have hprod_erase : ∏ l ∈ s.erase k, x l = (∏ l ∈ s, x l) * (x k)⁻¹ := by
        have := Finset.mul_prod_erase s x hk
        have hxk : x k ≠ 0 := hx0 k hk
        rw [← this]
        field_simp
      rw [hprod_erase]
      have hxk : x k ≠ 0 := hx0 k hk
      have hpow : x k ^ (s.card - 1) * (x k)⁻¹ = x k ^ ((s.card : ℤ) - 2) := by
        rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hxk]
        congr 1
        omega
      calc
        (-1 : K) ^ (s.card - 1) * x k ^ (s.card - 1) * ((∏ l ∈ s, x l) * (x k)⁻¹) *
            ∏ l ∈ s.erase k, ((x k)⁻¹ - (x l)⁻¹)
            = (-1 : K) ^ (s.card - 1) * (x k ^ (s.card - 1) * (x k)⁻¹) * (∏ l ∈ s, x l) *
                ∏ l ∈ s.erase k, ((x k)⁻¹ - (x l)⁻¹) := by ring
        _ = (-1 : K) ^ (s.card - 1) * x k ^ ((s.card : ℤ) - 2) * (∏ l ∈ s, x l) *
              ∏ l ∈ s.erase k, ((x k)⁻¹ - (x l)⁻¹) := by rw [hpow]
    have hsign_eq : (-1 : K) ^ (s.card - 1) = (-1 : K) ^ (s.card + 1) := by
      have : s.card + 1 = (s.card - 1) + 2 := by omega
      rw [this, pow_add, neg_one_sq, mul_one]
    have hinv_inj : Set.InjOn (fun i ↦ (x i)⁻¹) s :=
      fun i hi j hj hij ↦ hx hi hj (inv_injective hij)
    have hterm :
        dividedDiffEval s x (fun t ↦ t ^ m) =
          (-1 : K) ^ (s.card + 1) * (∏ l ∈ s, (x l)⁻¹) *
            dividedDiffEval s (fun i ↦ (x i)⁻¹) (fun t ↦ t ^ (n + s.card - 1)) := by
      rw [dividedDiffEval, dividedDiffEval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hprod_inv k hk, hsign_eq]
      have hxk : x k ≠ 0 := hx0 k hk
      have hprod_ne : (∏ l ∈ s, x l) ≠ 0 := Finset.prod_ne_zero_iff.mpr hx0
      have hsign_ne : (-1 : K) ^ (s.card + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsign_inv : ((-1 : K) ^ (s.card + 1))⁻¹ = (-1 : K) ^ (s.card + 1) := by
        rw [← inv_pow, inv_neg, inv_one]
      have hpow_ratio : x k ^ m / x k ^ ((s.card : ℤ) - 2) = (x k)⁻¹ ^ (n + s.card - 1) := by
        rw [← zpow_sub₀ hxk, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1
        omega
      rw [Finset.prod_inv_distrib]
      calc
        x k ^ m / ((-1 : K) ^ (s.card + 1) * x k ^ ((s.card : ℤ) - 2) * (∏ l ∈ s, x l) *
            ∏ l ∈ s.erase k, ((x k)⁻¹ - (x l)⁻¹))
            = ((-1 : K) ^ (s.card + 1))⁻¹ * (∏ l ∈ s, x l)⁻¹ *
                ((x k ^ m / x k ^ ((s.card : ℤ) - 2)) /
                  ∏ l ∈ s.erase k, ((x k)⁻¹ - (x l)⁻¹)) := by
              field_simp
        _ = (-1 : K) ^ (s.card + 1) * (∏ l ∈ s, x l)⁻¹ *
              ((x k)⁻¹ ^ (n + s.card - 1) / ∏ l ∈ s.erase k, ((x k)⁻¹ - (x l)⁻¹)) := by
              rw [hsign_inv, hpow_ratio]
    rw [hterm, dividedDiffEval_pow hs hinv_inj (n + s.card - 1)]
    have hdeg_pos : ((n + s.card - 1 : ℕ) : ℤ) - (s.card : ℤ) + 1 = (n : ℤ) := by omega
    rw [hdeg_pos, extCompleteHomog_ofNat]
    rw [extCompleteHomog_of_le_neg_card hs (by omega)]
    have hdeg_neg : (-(m - (s.card : ℤ) + 1) - (s.card : ℤ)).toNat = n := by omega
    rw [hdeg_neg]

/-- Expansion of the Lagrange divided difference of a polynomial in terms of extended complete
homogeneous symmetric functions. -/
theorem dividedDiffEval_polynomial_eval {s : Finset ι} (hs : s.Nonempty) {x : ι → K}
    (hx : Set.InjOn x s) (p : Polynomial K) :
    dividedDiffEval s x (fun t ↦ p.eval t) =
      ∑ m ∈ p.support, p.coeff m * extCompleteHomog s x ((m : ℤ) - s.card + 1) := by
  have heval : ∀ i ∈ s, p.eval (x i) = ∑ m ∈ p.support, p.coeff m * x i ^ m := fun i _ ↦
    p.eval_eq_sum
  rw [dividedDiffEval_congr (g := fun t ↦ ∑ m ∈ p.support, p.coeff m * t ^ m) heval,
    dividedDiffEval_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dividedDiffEval_smul, dividedDiffEval_pow hs hx m]

/-- Expansion of the Lagrange divided difference of a Laurent polynomial in terms of extended
complete homogeneous symmetric functions:
`f[x_1, ..., x_r] = ∑ k, (coeff (r + k - 1) p) * h_k(x_1, ..., x_r)`. -/
theorem dividedDiffEval_laurent_smeval {s : Finset ι} (hs : s.Nonempty) {x : ι → K}
    (hx : Set.InjOn x s) (hx0 : ∀ i ∈ s, x i ≠ 0) (p : LaurentPolynomial K)
    {f : K → K} (hf : ∀ i (hi : i ∈ s), f (x i) = p.smeval (Units.mk0 (x i) (hx0 i hi))) :
    dividedDiffEval s x f =
      ∑ k ∈ p.coeff.support.image (fun m : ℤ ↦ m - (s.card : ℤ) + 1),
        p.coeff ((s.card : ℤ) + k - 1) * extCompleteHomog s x k := by
  have hfn : ∀ i ∈ s, f (x i) = ∑ m ∈ p.coeff.support, p.coeff m * x i ^ m := by
    intro i hi
    rw [hf i hi, LaurentPolynomial.smeval_eq_sum]
    change ∑ m ∈ p.coeff.support, p.coeff m • ((Units.mk0 (x i) (hx0 i hi) ^ m : Kˣ) : K) = _
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Units.val_zpow_eq_zpow_val]
  rw [dividedDiffEval_congr (g := fun t ↦ ∑ m ∈ p.coeff.support, p.coeff m * t ^ m) hfn,
    dividedDiffEval_sum]
  have hinj : Function.Injective (fun m : ℤ ↦ m - (s.card : ℤ) + 1) :=
    fun a b hab ↦ by dsimp at hab; omega
  rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dividedDiffEval_smul, dividedDiffEval_zpow hs hx hx0 m]
  congr 2
  omega

end DividedDiffEval

end Finset

/-! ### Part 4: Vandermonde-Quotient Determinant Identity -/

namespace Matrix

section VandermondeDividedDiff

variable {K : Type*} [Field K]

private lemma prod_Iio_eq_det_vandermonde {n : ℕ} (x : Fin n → K) :
    ∏ i : Fin n, ∏ l ∈ Finset.Iio i, (x i - x l) = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde, Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
    exact hp
  · rintro ⟨i₁, l₁⟩ _ ⟨i₂, l₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro q hq
    refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hq ⊢
    exact hq
  · intro p _
    rfl

/-- **Vandermonde-quotient determinant identity**: for pairwise distinct nodes `x : Fin n → K`
and functions `f : Fin n → K → K`,
`det (vandermonde x) * det (dividedDiffEval (Iic i) x (f j)) = det (f j (x i))`. -/
theorem det_dividedDiffEval_mul_vandermonde {n : ℕ} {x : Fin n → K} (hx : Function.Injective x)
    (f : Fin n → K → K) :
    (Matrix.vandermonde x).det *
        (Matrix.of fun i j : Fin n ↦ Finset.dividedDiffEval (Finset.Iic i) x (f j)).det =
      (Matrix.of fun i j : Fin n ↦ f j (x i)).det := by
  let T : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j ↦
      if j ≤ i then (∏ l ∈ (Finset.Iic i).erase j, (x j - x l))⁻¹ else 0
  let F : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ f j (x i)
  have hT_tri : T.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hnot : ¬ j ≤ i := not_le.mpr hij
    simp [T, hnot]
  have hT_det : T.det = ((Matrix.vandermonde x).det)⁻¹ := by
    rw [Matrix.det_of_isLowerTriangular T hT_tri]
    have hdiag : ∀ i : Fin n, T i i = (∏ l ∈ Finset.Iio i, (x i - x l))⁻¹ := by
      intro i
      have herase : (Finset.Iic i).erase i = Finset.Iio i := by
        ext l
        simp [lt_iff_le_and_ne]
      simp [T, herase]
    simp_rw [hdiag]
    rw [Finset.prod_inv_distrib, prod_Iio_eq_det_vandermonde]
  have hmul :
      T * F = Matrix.of fun i j : Fin n ↦ Finset.dividedDiffEval (Finset.Iic i) x (f j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, T, F, Finset.dividedDiffEval, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ k ≤ i) = Finset.Iic i := by
      ext k; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_inv_mul]
  have hv_ne : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, hT_det] at hdet
  rw [← hdet, ← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul]

/-- Division form of `Matrix.det_dividedDiffEval_mul_vandermonde`:
for pairwise distinct nodes `x : Fin n → K`, the determinant of prefix Lagrange divided differences
equals `det (f j (x i)) / det (vandermonde x)`. -/
theorem det_dividedDiffEval_eq_div_vandermonde {n : ℕ} {x : Fin n → K} (hx : Function.Injective x)
    (f : Fin n → K → K) :
    (Matrix.of fun i j : Fin n ↦ Finset.dividedDiffEval (Finset.Iic i) x (f j)).det =
      (Matrix.of fun i j : Fin n ↦ f j (x i)).det / (Matrix.vandermonde x).det := by
  have hv_ne : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [eq_div_iff hv_ne, mul_comm]
  exact det_dividedDiffEval_mul_vandermonde hx f

end VandermondeDividedDiff

/-! ### Part 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` integer witness for `Matrix.det_sub_pow_succ_eq_sum_perm` with nonzero
determinant `2`. -/
theorem det_sub_pow_succ_witness_fin_two :
    (Matrix.of fun i j : Fin 2 ↦ (![(1 : ℤ), 2] i) ^ (j.val + 1) - (![(0 : ℤ), 0] i) ^ (j.val +
      1)).det
      = 2 ∧
    (∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) *
      ∏ i : Fin 2, ∏ j ∈ Finset.Ici i, (![(1 : ℤ), 2] (σ j) - ![(0 : ℤ), 0] (σ i))) = 2 := by
  have h := det_sub_pow_succ_eq_sum_perm ![(1 : ℤ), 2] ![(0 : ℤ), 0]
  have hdet :
      (Matrix.of fun i j : Fin 2 ↦
        (![(1 : ℤ), 2] i) ^ (j.val + 1) - (![(0 : ℤ), 0] i) ^ (j.val + 1)).det = 2 := by
    rw [Matrix.det_fin_two]
    norm_num
  exact ⟨hdet, h.symm.trans hdet⟩

/-- Nontrivial `Fin 3` integer witness for `Matrix.det_sub_pow_succ_eq_sum_perm` with nonzero
determinant `12`. -/
theorem det_sub_pow_succ_witness_fin_three :
    (Matrix.of fun i j : Fin 3 ↦
      (![(1 : ℤ), 2, 3] i) ^ (j.val + 1) - (![(0 : ℤ), 0, 0] i) ^ (j.val + 1)).det = 12 ∧
    (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) *
      ∏ i : Fin 3, ∏ j ∈ Finset.Ici i, (![(1 : ℤ), 2, 3] (σ j) - ![(0 : ℤ), 0, 0] (σ i))) = 12 := by
  have h := det_sub_pow_succ_eq_sum_perm ![(1 : ℤ), 2, 3] ![(0 : ℤ), 0, 0]
  have hdet :
      (Matrix.of fun i j : Fin 3 ↦
        (![(1 : ℤ), 2, 3] i) ^ (j.val + 1) - (![(0 : ℤ), 0, 0] i) ^ (j.val + 1)).det = 12 := by
    rw [Matrix.det_fin_three]
    norm_num
  exact ⟨hdet, h.symm.trans hdet⟩

/-- Nontrivial `Fin 2` rational witness for `Matrix.det_dividedDiffEval_mul_vandermonde` with
nonzero determinant `6`. -/
theorem det_dividedDiffEval_witness_fin_two :
    let x : Fin 2 → ℚ := ![(1 : ℚ), 2]
    let f : Fin 2 → ℚ → ℚ := ![fun t ↦ t, fun t ↦ t ^ 3]
    (Matrix.vandermonde x).det *
        (Matrix.of fun i j : Fin 2 ↦ Finset.dividedDiffEval (Finset.Iic i) x (f j)).det = 6 ∧
      (Matrix.of fun i j : Fin 2 ↦ f j (x i)).det = 6 := by
  intro x f
  have hx : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have h := det_dividedDiffEval_mul_vandermonde hx f
  have hdet : (Matrix.of fun i j : Fin 2 ↦ f j (x i)).det = 6 := by
    rw [Matrix.det_fin_two]
    norm_num [x, f]
  exact ⟨h.trans hdet, hdet⟩

end Witnesses

end Matrix

namespace Finset

section Witnesses

/-- Nontrivial `Fin 2` rational witness for `Finset.dividedDiffEval_zpow` at a negative exponent
`m = -2`, evaluating both sides to `-3 / 4`. -/
theorem dividedDiffEval_zpow_neg_witness_fin_two :
    dividedDiffEval (Finset.univ : Finset (Fin 2)) ![(1 : ℚ), 2] (fun t ↦ t ^ (-2 : ℤ)) =
        -(3 : ℚ) / 4 ∧
      extCompleteHomog (Finset.univ : Finset (Fin 2)) ![(1 : ℚ), 2] (-3 : ℤ) = -(3 : ℚ) / 4 := by
  have hx : Set.InjOn ![(1 : ℚ), 2] (Finset.univ : Finset (Fin 2)) := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j <;> simp_all
  have hx0 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![(1 : ℚ), 2] i ≠ 0 := by
    intro i _
    fin_cases i <;> norm_num
  have h := dividedDiffEval_zpow (Finset.univ_nonempty (α := Fin 2)) hx hx0 (-2 : ℤ)
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hlhs :
      dividedDiffEval (Finset.univ : Finset (Fin 2)) ![(1 : ℚ), 2] (fun t ↦ t ^ (-2 : ℤ)) =
        -(3 : ℚ) / 4 := by
    rw [dividedDiffEval, Fin.sum_univ_two, he0, he1]
    norm_num
  refine ⟨hlhs, ?_⟩
  simpa using h.symm.trans hlhs

/-- Sharpness witness for `Finset.dividedDiffEval_zpow`: dropping the nonzero-node hypothesis
causes the formula to fail at `m = -1` on nodes `![(0 : ℚ), 1]`, where the left-hand side is `1`
while `extCompleteHomog` evaluates to `0`. -/
theorem dividedDiffEval_zpow_zero_node_counterexample :
    dividedDiffEval (Finset.univ : Finset (Fin 2)) ![(0 : ℚ), 1] (fun t ↦ t ^ (-1 : ℤ)) ≠
      extCompleteHomog (Finset.univ : Finset (Fin 2)) ![(0 : ℚ), 1] (-2 : ℤ) := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hlhs :
      dividedDiffEval (Finset.univ : Finset (Fin 2)) ![(0 : ℚ), 1] (fun t ↦ t ^ (-1 : ℤ)) = 1 := by
    rw [dividedDiffEval, Fin.sum_univ_two, he0, he1]
    norm_num
  have hrhs :
      extCompleteHomog (Finset.univ : Finset (Fin 2)) ![(0 : ℚ), 1] (-2 : ℤ) = 0 := by
    rw [extCompleteHomog_of_le_neg_card (Finset.univ_nonempty (α := Fin 2)) (by norm_num)]
    simp [Fin.prod_univ_two]
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end Finset
