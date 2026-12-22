/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Borchardt's Cauchy Determinant-Permanent Identity and Polynomial Evaluation Determinants

This module establishes two classical determinant theorems over arbitrary fields under standard Lean
axioms:

1. **Cauchy's determinant formula and Borchardt's identity**:
   For vectors `x, y : Fin k → F` with `x i ≠ y j` over any field `F`, the Cauchy matrix
   `PaperLib.Matrix.cauchyMatrix x y` with entries `(x i - y j)⁻¹` satisfies Cauchy's product
   formula (`PaperLib.Matrix.det_cauchyMatrix`), and the entrywise squared Cauchy matrix
   `PaperLib.Matrix.sqCauchyMatrix x y` with entries `((x i - y j) ^ 2)⁻¹` satisfies Borchardt's
   identity (`PaperLib.Matrix.det_sqCauchyMatrix_eq_det_mul_permanent`):
   `(sqCauchyMatrix x y).det = (cauchyMatrix x y).det * (cauchyMatrix x y).permanent`.
   Over the rational function field `FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)` in
   characteristic zero, the permanent of the generic Cauchy matrix is nonzero
   (`PaperLib.Matrix.permanent_genericCauchyMatrix_ne_zero`), hence the generic squared Cauchy
   matrix has nonzero determinant and full rank `k`
   (`PaperLib.Matrix.det_genericSqCauchyMatrix_ne_zero`,
   `PaperLib.Matrix.rank_genericSqCauchyMatrix`).
2. **Multipoint polynomial evaluation determinant criterion**:
   For univariate polynomials `f : Fin ℓ → Polynomial F` over any field `F`, the symbolic
   evaluation matrix `PaperLib.Matrix.polyEvalMatrix f` in `MvPolynomial (Fin ℓ) F` with `(i, j)`
   entry `(f j).aeval (MvPolynomial.X i)` has nonzero determinant if and only if `f` is linearly
   independent over `F` (`PaperLib.Matrix.det_polyEvalMatrix_ne_zero_iff_linearIndependent`).

## Main definitions

* `PaperLib.Matrix.cauchyMatrix`: the Cauchy matrix with `(i, j)` entry `(x i - y j)⁻¹`.
* `PaperLib.Matrix.sqCauchyMatrix`: the entrywise squared Cauchy matrix with `(i, j)` entry
  `((x i - y j) ^ 2)⁻¹`.
* `PaperLib.Matrix.genericCauchyMatrix` and `PaperLib.Matrix.genericSqCauchyMatrix`: the generic
  `k × k` Cauchy and squared Cauchy matrices over `FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)`.
* `PaperLib.Matrix.polyEvalMatrix`: the symbolic multipoint evaluation matrix with `(i, j)` entry
  `(f j).aeval (MvPolynomial.X i)` in `MvPolynomial (Fin ℓ) F`.

## Main results

* `PaperLib.Matrix.det_cauchyMatrix`: Cauchy's closed-form determinant formula over any field.
* `PaperLib.Matrix.det_sqCauchyMatrix_eq_det_mul_permanent`: Borchardt's determinant-permanent
  identity for entrywise squared Cauchy matrices.
* `PaperLib.Matrix.permanent_genericCauchyMatrix_ne_zero`: nonvanishing of the generic Cauchy
  permanent in characteristic zero.
* `PaperLib.Matrix.det_genericSqCauchyMatrix_ne_zero` and
  `PaperLib.Matrix.rank_genericSqCauchyMatrix`: nonvanishing determinant and full rank `k` of the
  generic squared Cauchy matrix in characteristic zero.
* `PaperLib.Matrix.det_polyEvalMatrix_ne_zero_iff_linearIndependent`: nonvanishing of the symbolic
  evaluation determinant characterizes `F`-linear independence of univariate polynomials.

## References

* [C. W. Borchardt, *Bestimmung der symmetrischen Verbindungen vermittelst ihrer erzeugenden
  Function*][borchardt1857] (1857), Journal für die reine und angewandte Mathematik 53, 193–198,
  doi:10.1515/crll.1857.53.193.
* [N. Kayal, *Efficient Algorithms for Some Special Cases of the Polynomial Equivalence
  Problem*][kayal2011] (2011), Proceedings of the Twenty-Second Annual ACM-SIAM Symposium on
  Discrete Algorithms (SODA '11), 1409–1421, doi:10.1137/1.9781611973082.108.
* Manon Blanc, Prateek Dwivedi, Magnus Rahbek Dalgaard Hansen, Nutan Limaye, Meena Mahajan,
  *Tight Lower Bounds for Algebraic Communication and Applications*, arXiv:2609.17082 (2026)
  (source licensed under CC BY 4.0).

## Tags

Cauchy matrix, Borchardt identity, permanent, determinant, polynomial evaluation
-/

public section

namespace PaperLib

namespace Matrix

open scoped BigOperators _root_.Matrix
open Polynomial MvPolynomial

section CauchyAndBorchardt

variable {m n : Type*} {F : Type*} [Field F]

/-- The Cauchy matrix associated to `x : m → F` and `y : n → F`, with `(i, j)` entry
`(x i - y j)⁻¹`. -/
def cauchyMatrix (x : m → F) (y : n → F) : _root_.Matrix m n F :=
  _root_.Matrix.of fun i j ↦ (x i - y j)⁻¹

/-- Entrywise evaluation of `PaperLib.Matrix.cauchyMatrix`. -/
@[simp]
theorem cauchyMatrix_apply (x : m → F) (y : n → F) (i : m) (j : n) :
    cauchyMatrix x y i j = (x i - y j)⁻¹ := by
  rfl

/-- Submatrices of a Cauchy matrix are Cauchy matrices of the restricted point families. -/
theorem submatrix_cauchyMatrix {m' n' : Type*} (x : m → F) (y : n → F) (r : m' → m) (c : n' → n) :
    (cauchyMatrix x y).submatrix r c = cauchyMatrix (x ∘ r) (y ∘ c) := by
  rfl

/-- The entrywise squared Cauchy matrix associated to `x : m → F` and `y : n → F`, with `(i, j)`
entry `((x i - y j) ^ 2)⁻¹`. -/
def sqCauchyMatrix (x : m → F) (y : n → F) : _root_.Matrix m n F :=
  _root_.Matrix.of fun i j ↦ ((x i - y j) ^ 2)⁻¹

/-- Entrywise evaluation of `PaperLib.Matrix.sqCauchyMatrix`. -/
@[simp]
theorem sqCauchyMatrix_apply (x : m → F) (y : n → F) (i : m) (j : n) :
    sqCauchyMatrix x y i j = ((x i - y j) ^ 2)⁻¹ := by
  rfl

/-- Submatrices of a squared Cauchy matrix are squared Cauchy matrices of restricted families. -/
theorem submatrix_sqCauchyMatrix {m' n' : Type*} (x : m → F) (y : n → F)
    (r : m' → m) (c : n' → n) :
    (sqCauchyMatrix x y).submatrix r c = sqCauchyMatrix (x ∘ r) (y ∘ c) := by
  rfl

/-- Permanent cofactor expansion along column `0`. -/
private theorem permanent_succ_column_zero {k : ℕ} {R : Type*} [CommRing R]
    (A : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A.permanent = ∑ i : Fin (k + 1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [_root_.Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Fin.cases ?_ (fun i ↦ ?_) i
  · simp [Fin.prod_univ_succ, _root_.Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Fin.succAbove_zero, _root_.Matrix.submatrix_apply]
  · rw [← _root_.Matrix.permanent_permute_cols i.cycleRange, _root_.Matrix.permanent,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_cycleRange,
      _root_.Matrix.submatrix_apply]

/-- Permanent cofactor expansion along row `0` when row `0` vanishes outside a single column `m`. -/
private theorem permanent_succ_row_zero_single {k : ℕ} {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R) (m : Fin (k + 1))
    (h0 : ∀ j : Fin (k + 1), j ≠ m → M 0 j = 0) :
    M.permanent = M 0 m * (M.submatrix Fin.succ m.succAbove).permanent := by
  rw [← _root_.Matrix.permanent_transpose, permanent_succ_column_zero, Finset.sum_eq_single m]
  · simp [← _root_.Matrix.transpose_submatrix, _root_.Matrix.permanent_transpose]
  · intro j _ hjm
    simp [h0 j hjm]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Determinant cofactor expansion along row `0` when row `0` vanishes outside column `m`. -/
private theorem det_succ_row_zero_single {k : ℕ} {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R) (m : Fin (k + 1))
    (h0 : ∀ j : Fin (k + 1), j ≠ m → M 0 j = 0) :
    M.det = (-1) ^ (m : ℕ) * M 0 m * (M.submatrix Fin.succ m.succAbove).det := by
  rw [_root_.Matrix.det_succ_row_zero, Finset.sum_eq_single m]
  · intro j _ hjm
    rw [h0 j hjm, mul_zero, zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Degree bound for the determinant of a polynomial matrix whose rows `1..k` are constants and
whose row `0` has entries of `natDegree ≤ d`. -/
private theorem natDegree_det_row_zero_le {k d : ℕ} {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R[X])
    (h0 : ∀ j, (M 0 j).natDegree ≤ d)
    (hsucc : ∀ (i : Fin k) (j : Fin (k + 1)), ∃ c : R, M i.succ j = Polynomial.C c) :
    M.det.natDegree ≤ d := by
  rw [_root_.Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hreindex : (∏ i : Fin (k + 1), M (σ i) i) = ∏ j : Fin (k + 1), M j (σ⁻¹ j) :=
    Fintype.prod_equiv σ (fun i ↦ M (σ i) i) (fun j ↦ M j (σ⁻¹ j)) (fun i ↦ by simp)
  rw [hreindex, Fin.prod_univ_succ]
  choose c hc using hsucc
  have hprod : ∏ i : Fin k, M i.succ (σ⁻¹ i.succ) =
      Polynomial.C (∏ i : Fin k, c i (σ⁻¹ i.succ)) := by
    simp [hc]
  rw [hprod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · rw [hsign]
    simp only [Units.val_one, Int.cast_one, one_mul]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (h0 _)
  · rw [hsign]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (h0 _)

/-- Degree bound for the permanent of a polynomial matrix whose rows `1..k` are constants and
whose row `0` has entries of `natDegree ≤ d`. -/
private theorem natDegree_permanent_row_zero_le {k d : ℕ} {R : Type*} [CommRing R]
    (M : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R[X])
    (h0 : ∀ j, (M 0 j).natDegree ≤ d)
    (hsucc : ∀ (i : Fin k) (j : Fin (k + 1)), ∃ c : R, M i.succ j = Polynomial.C c) :
    M.permanent.natDegree ≤ d := by
  rw [_root_.Matrix.permanent]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hreindex : (∏ i : Fin (k + 1), M (σ i) i) = ∏ j : Fin (k + 1), M j (σ⁻¹ j) :=
    Fintype.prod_equiv σ (fun i ↦ M (σ i) i) (fun j ↦ M j (σ⁻¹ j)) (fun i ↦ by simp)
  rw [hreindex, Fin.prod_univ_succ]
  choose c hc using hsucc
  have hprod : ∏ i : Fin k, M i.succ (σ⁻¹ i.succ) =
    Polynomial.C (∏ i : Fin k, c i (σ⁻¹ i.succ)) := by
    simp [hc]
  rw [hprod]
  exact (Polynomial.natDegree_mul_C_le _ _).trans (h0 _)

/-- Two polynomials over a field of `natDegree ≤ d` agreeing on a `Finset` of cardinality at least
`d + 1` are equal. -/
private theorem poly_eq_of_natDegree_le_of_card_roots {d : ℕ} (P Q : F[X])
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (S : Finset F) (hcard : d + 1 ≤ S.card) (heval : ∀ a ∈ S, P.eval a = Q.eval a) :
    P = Q := by
  classical
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
  have hsub_roots : S.val ≤ (P - Q).roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    rw [Polynomial.mem_roots hsub_ne]
    simp [Polynomial.IsRoot, heval a ha]
  have hcard_le := Multiset.card_le_card hsub_roots
  have hroots_le := (P - Q).card_roots'
  rw [Finset.card_def] at hcard
  omega

/-- **Cauchy's determinant identity**: for `x, y : Fin k → F` over any field `F` with
`x i ≠ y j` for all `i, j`, the determinant of `cauchyMatrix x y` equals
`(∏_{i < j} (x j - x i) (y i - y j)) / (∏_{i, j} (x i - y j))`. -/
theorem det_cauchyMatrix : ∀ {k : ℕ} (x y : Fin k → F), (∀ i j, x i ≠ y j) →
    (cauchyMatrix x y).det =
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (x p.2 - x p.1) * (y p.1 - y p.2)) /
      (∏ i : Fin k, ∏ j : Fin k, (x i - y j))
  | 0, x, y, _ => by simp [cauchyMatrix]
  | k + 1, x, y, hxy => by
    classical
    by_cases hx : Function.Injective x
    swap
    · rw [Function.not_injective_iff] at hx
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hx
      wlog hab : a < b generalizing a b
      · exact this b a hab_eq.symm hab_ne.symm (lt_of_le_of_ne (le_of_not_gt hab) hab_ne.symm)
      have hdet0 : (cauchyMatrix x y).det = 0 :=
        _root_.Matrix.det_zero_of_row_eq hab_ne (by ext j; simp [hab_eq])
      have hnum0 : (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
          (x p.2 - x p.1) * (y p.1 - y p.2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)
          (by simp [hab_eq])
      rw [hdet0, hnum0, zero_div]
    by_cases hy : Function.Injective y
    swap
    · rw [Function.not_injective_iff] at hy
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hy
      wlog hab : a < b generalizing a b
      · exact this b a hab_eq.symm hab_ne.symm (lt_of_le_of_ne (le_of_not_gt hab) hab_ne.symm)
      have hdet0 : (cauchyMatrix x y).det = 0 :=
        _root_.Matrix.det_zero_of_column_eq hab_ne (fun i ↦ by simp [hab_eq])
      have hnum0 : (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
          (x p.2 - x p.1) * (y p.1 - y p.2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)
          (by simp [hab_eq])
      rw [hdet0, hnum0, zero_div]
    -- Interpolate in `x 0` as a univariate polynomial of degree at most `k`.
    let rowPoly : Fin (k + 1) → F[X] := fun j ↦
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l))
    let M : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F[X] :=
      _root_.Matrix.of fun i j ↦
        Fin.cases (rowPoly j) (fun i' ↦ Polynomial.C ((x i'.succ - y j)⁻¹)) i
    let Vrest : F :=
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (x p.2.succ - x p.1.succ) * (y p.1.succ - y p.2.succ)) /
      (∏ i : Fin k, ∏ j : Fin (k + 1), (x i.succ - y j))
    let R : F[X] :=
      Polynomial.C (Vrest * ∏ i : Fin k, (y 0 - y i.succ)) *
        ∏ i : Fin k, (Polynomial.C (x i.succ) - Polynomial.X)
    have hM_deg : M.det.natDegree ≤ k := by
      refine natDegree_det_row_zero_le M (fun j ↦ ?_) (fun _ _ ↦ ⟨_, rfl⟩)
      simp only [M, _root_.Matrix.of_apply, Fin.cases_zero]
      calc (rowPoly j).natDegree
          ≤ ∑ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _l ∈ Finset.univ.erase j, 1 := by
            exact Finset.sum_le_sum fun l _ ↦ Polynomial.natDegree_X_sub_C_le (y l)
        _ = k := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hR_deg : R.natDegree ≤ k := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      calc (∏ i : Fin k, (Polynomial.C (x i.succ) - Polynomial.X)).natDegree
          ≤ ∑ i : Fin k, (Polynomial.C (x i.succ) - Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i : Fin k, 1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [show Polynomial.C (x i.succ) - Polynomial.X =
              -(Polynomial.X - Polynomial.C (x i.succ)) by ring, Polynomial.natDegree_neg]
            exact Polynomial.natDegree_X_sub_C_le _
        _ = k := by simp
    let S : Finset F := insert (y 0) (Finset.univ.image (fun i : Fin k ↦ x i.succ))
    have hy0_not_mem : y 0 ∉ Finset.univ.image (fun i : Fin k ↦ x i.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      exact hxy i.succ 0 hi
    have hS_card : S.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hy0_not_mem, Finset.card_image_of_injective]
      · simp
      · exact fun a b h ↦ Fin.succ_injective _ (hx h)
    have hM_eval (a : F) : M.det.eval a =
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (a - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i).det := by
      have := (Polynomial.evalRingHom a).map_det M
      rw [← Polynomial.coe_evalRingHom, this]
      congr 1
      ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        simp [M, rowPoly, Polynomial.eval_prod]
    have hMR_eq : M.det = R := by
      refine poly_eq_of_natDegree_le_of_card_roots M.det R hM_deg hR_deg S hS_card.ge ?_
      intro a ha
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha_img
      · rw [hM_eval (y 0)]
        set N0 : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
          _root_.Matrix.of fun i j ↦
            Fin.cases (∏ l ∈ Finset.univ.erase j, (y 0 - y l))
              (fun i' ↦ (x i'.succ - y j)⁻¹) i
        have hN0_zero : ∀ j : Fin (k + 1), j ≠ 0 → N0 0 j = 0 := by
          intro j hj
          simp only [N0, _root_.Matrix.of_apply, Fin.cases_zero]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ 0⟩)
            (sub_self (y 0))
        rw [det_succ_row_zero_single N0 0 hN0_zero]
        have hN00 : N0 0 0 = ∏ i : Fin k, (y 0 - y i.succ) := by
          simp only [N0, _root_.Matrix.of_apply, Fin.cases_zero]
          have herase : Finset.univ.erase (0 : Fin (k + 1)) = Finset.univ.image Fin.succ := by
            ext l
            rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩ <;> simp [Fin.succ_ne_zero]
          rw [herase, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
        have hsub : N0.submatrix Fin.succ (Fin.succAbove 0) =
            cauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) := by
          ext i j
          simp [N0, cauchyMatrix]
        have ih := det_cauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ)
          (fun i j ↦ hxy i.succ j.succ)
        rw [Fin.val_zero, pow_zero, one_mul, hN00, hsub, ih]
        simp only [R, Vrest, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, Function.comp_apply]
        have hprod_split :
            (∏ i : Fin k, ∏ j : Fin (k + 1), (x i.succ - y j)) =
              (∏ i : Fin k, (x i.succ - y 0)) *
                (∏ i : Fin k, ∏ j : Fin k, (x i.succ - y j.succ)) := by
          simp_rw [Fin.prod_univ_succ]
          rw [Finset.prod_mul_distrib]
        have hx0_ne : (∏ i : Fin k, (x i.succ - y 0)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hxy i.succ 0)
        have hden_sub_ne : (∏ i : Fin k, ∏ j : Fin k, (x i.succ - y j.succ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦
            Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxy i.succ j.succ)
        rw [hprod_split]
        field_simp
      · rw [Finset.mem_image] at ha_img
        obtain ⟨i, _, rfl⟩ := ha_img
        rw [hM_eval (x i.succ)]
        set Ni : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
          _root_.Matrix.of fun r j ↦
            Fin.cases (∏ l ∈ Finset.univ.erase j, (x i.succ - y l))
              (fun i' ↦ (x i'.succ - y j)⁻¹) r
        let P_i : F := ∏ l : Fin (k + 1), (x i.succ - y l)
        have hrow : Ni 0 = P_i • Ni i.succ := by
          ext j
          simp only [Ni, _root_.Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.smul_apply,
            smul_eq_mul, P_i]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hne : x i.succ - y j ≠ 0 := sub_ne_zero.mpr (hxy i.succ j)
          field_simp
        have hNi_eq : Ni = Ni.updateRow 0 (P_i • Ni i.succ) := by
          ext r j
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · simp [hrow]
          · simp [Fin.succ_ne_zero]
        have hdet_zero : Ni.det = 0 := by
          rw [hNi_eq, _root_.Matrix.det_updateRow_smul,
            _root_.Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by simp), mul_zero]
        have hR_zero : R.eval (x i.succ) = 0 := by
          simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X]
          have hp0 : (∏ j : Fin k, (x j.succ - x i.succ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i.succ))
          rw [hp0, mul_zero]
        rw [hdet_zero, hR_zero]
    have heval_x0 := congrArg (Polynomial.eval (x 0)) hMR_eq
    rw [hM_eval (x 0)] at heval_x0
    have hLHS :
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (x 0 - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i).det =
        (∏ j : Fin (k + 1), (x 0 - y j)) * (cauchyMatrix x y).det := by
      let P0 : F := ∏ l : Fin (k + 1), (x 0 - y l)
      have hmat : (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (x 0 - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i) =
          (cauchyMatrix x y).updateRow 0 (P0 • cauchyMatrix x y 0) := by
        ext r j
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · simp only [_root_.Matrix.of_apply, Fin.cases_zero, _root_.Matrix.updateRow_self,
            Pi.smul_apply, smul_eq_mul, cauchyMatrix_apply, P0]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hne : x 0 - y j ≠ 0 := sub_ne_zero.mpr (hxy 0 j)
          field_simp
        · simp [Fin.succ_ne_zero, cauchyMatrix]
      rw [hmat, _root_.Matrix.det_updateRow_smul, _root_.Matrix.updateRow_eq_self]
    rw [hLHS] at heval_x0
    have hfilter_split :
        (∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
          (x p.2 - x p.1) * (y p.1 - y p.2)) =
        (∏ i : Fin k, (x i.succ - x 0) * (y 0 - y i.succ)) *
          (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
            (x p.2.succ - x p.1.succ) * (y p.1.succ - y p.2.succ)) := by
      let S_all := Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2)
      let S_zero : Finset (Fin (k + 1) × Fin (k + 1)) :=
        Finset.univ.image (fun i : Fin k ↦ ((0 : Fin (k + 1)), i.succ))
      let S_succ : Finset (Fin (k + 1) × Fin (k + 1)) :=
        (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).image
          (fun p ↦ (p.1.succ, p.2.succ))
      have hunion : S_all = S_zero ∪ S_succ := by
        ext ⟨a, b⟩
        simp only [S_all, S_zero, S_succ, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image]
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · simp
          · simp [Fin.succ_pos]
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · simp [Fin.succ_ne_zero]
          · simp [Fin.succ_lt_succ_iff, (Fin.succ_ne_zero a').symm]
      have hdisj : Disjoint S_zero S_succ := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        simp only [S_zero, S_succ, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨i, rfl⟩ := h1
        obtain ⟨p, _, hp⟩ := h2
        exact Fin.succ_ne_zero p.1 (Prod.mk.inj hp).1
      change (∏ p ∈ S_all, (x p.2 - x p.1) * (y p.1 - y p.2)) = _
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · rw [Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ (Prod.mk.inj h).2)]
      · rw [Finset.prod_image]
        rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
        exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1)
          (Fin.succ_injective _ (Prod.mk.inj h).2)
    have hP0_ne : (∏ j : Fin (k + 1), (x 0 - y j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxy 0 j)
    have hPrest_ne : (∏ i : Fin k, ∏ j : Fin (k + 1), (x i.succ - y j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxy i.succ j)
    simp only [R, Vrest, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X] at heval_x0
    have hdet_eq : (cauchyMatrix x y).det =
        (((∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
            (x p.2.succ - x p.1.succ) * (y p.1.succ - y p.2.succ)) /
          (∏ i : Fin k, ∏ j : Fin (k + 1), (x i.succ - y j)) *
          (∏ i : Fin k, (y 0 - y i.succ))) *
          (∏ i : Fin k, (x i.succ - x 0))) /
        (∏ j : Fin (k + 1), (x 0 - y j)) :=
      eq_div_of_mul_eq hP0_ne (by rw [mul_comm]; exact heval_x0)
    rw [hdet_eq, hfilter_split, Fin.prod_univ_succ (fun i ↦ ∏ j : Fin (k + 1), (x i - y j)),
      Finset.prod_mul_distrib (f := fun i : Fin k ↦ x i.succ - x 0)
        (g := fun i : Fin k ↦ y 0 - y i.succ)]
    field_simp

/-- **Borchardt's identity**: for `x, y : Fin k → F` over any field `F` with `x i ≠ y j` for all
`i, j`, the determinant of the entrywise squared Cauchy matrix `sqCauchyMatrix x y` equals the
product of the determinant and permanent of `cauchyMatrix x y`. -/
theorem det_sqCauchyMatrix_eq_det_mul_permanent :
    ∀ {k : ℕ} (x y : Fin k → F), (∀ i j, x i ≠ y j) →
      (sqCauchyMatrix x y).det = (cauchyMatrix x y).det * (cauchyMatrix x y).permanent
  | 0, x, y, _ => by simp [sqCauchyMatrix, cauchyMatrix, _root_.Matrix.permanent_isEmpty]
  | k + 1, x, y, hxy => by
    classical
    by_cases hx : Function.Injective x
    swap
    · rw [Function.not_injective_iff] at hx
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hx
      have hsq : (sqCauchyMatrix x y).det = 0 :=
        _root_.Matrix.det_zero_of_row_eq hab_ne (by ext j; simp [hab_eq])
      have hc : (cauchyMatrix x y).det = 0 :=
        _root_.Matrix.det_zero_of_row_eq hab_ne (by ext j; simp [hab_eq])
      rw [hsq, hc, zero_mul]
    by_cases hy : Function.Injective y
    swap
    · rw [Function.not_injective_iff] at hy
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hy
      have hsq : (sqCauchyMatrix x y).det = 0 :=
        _root_.Matrix.det_zero_of_column_eq hab_ne (fun i ↦ by simp [hab_eq])
      have hc : (cauchyMatrix x y).det = 0 :=
        _root_.Matrix.det_zero_of_column_eq hab_ne (fun i ↦ by simp [hab_eq])
      rw [hsq, hc, zero_mul]
    -- Interpolate in `x 0` via polynomials of degree at most `2 * k` at `2 * k + 1` points.
    let rowPoly1 : Fin (k + 1) → F[X] := fun j ↦
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l))
    let rowPoly2 : Fin (k + 1) → F[X] := fun j ↦ (rowPoly1 j) ^ 2
    let M1 : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F[X] :=
      _root_.Matrix.of fun i j ↦
        Fin.cases (rowPoly1 j) (fun i' ↦ Polynomial.C ((x i'.succ - y j)⁻¹)) i
    let M2 : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F[X] :=
      _root_.Matrix.of fun i j ↦
        Fin.cases (rowPoly2 j) (fun i' ↦ Polynomial.C (((x i'.succ - y j) ^ 2)⁻¹)) i
    have hrow1_deg (j : Fin (k + 1)) : (rowPoly1 j).natDegree ≤ k := by
      dsimp only [rowPoly1]
      calc (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l))).natDegree
          ≤ ∑ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _l ∈ Finset.univ.erase j, 1 := by
            exact Finset.sum_le_sum fun l _ ↦ Polynomial.natDegree_X_sub_C_le (y l)
        _ = k := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hL_deg : M2.det.natDegree ≤ 2 * k := by
      refine natDegree_det_row_zero_le M2 (fun j ↦ ?_) (fun _ _ ↦ ⟨_, rfl⟩)
      simp only [M2, _root_.Matrix.of_apply, Fin.cases_zero, rowPoly2]
      rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left 2 (hrow1_deg j)
    have hR_deg : (M1.det * M1.permanent).natDegree ≤ 2 * k := by
      calc (M1.det * M1.permanent).natDegree
          ≤ M1.det.natDegree + M1.permanent.natDegree := Polynomial.natDegree_mul_le
        _ ≤ k + k := add_le_add
            (natDegree_det_row_zero_le M1
              (fun j ↦ by simpa [M1] using hrow1_deg j) fun _ _ ↦ ⟨_, rfl⟩)
            (natDegree_permanent_row_zero_le M1
              (fun j ↦ by simpa [M1] using hrow1_deg j) fun _ _ ↦ ⟨_, rfl⟩)
        _ = 2 * k := (two_mul k).symm
    let Sx : Finset F := Finset.univ.image (fun i : Fin k ↦ x i.succ)
    let Sy : Finset F := Finset.univ.image y
    have hdisj : Disjoint Sx Sy := by
      rw [Finset.disjoint_left]
      rintro a ha hb
      simp only [Sx, Sy, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hjb⟩ := hb
      exact hxy i.succ j hjb.symm
    let S : Finset F := Sx ∪ Sy
    have hS_card : S.card = 2 * k + 1 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h ↦ Fin.succ_injective _ (hx h)),
        Finset.card_image_of_injective _ hy]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hM1_det_eval (a : F) : M1.det.eval a =
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (a - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i).det := by
      have := (Polynomial.evalRingHom a).map_det M1
      rw [← Polynomial.coe_evalRingHom, this]
      congr 1
      ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        simp [M1, rowPoly1, Polynomial.eval_prod]
    have hM1_perm_eval (a : F) : M1.permanent.eval a =
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (a - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i).permanent := by
      simp only [_root_.Matrix.permanent, ← Polynomial.coe_evalRingHom, map_sum, map_prod]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      rcases Fin.eq_zero_or_eq_succ (σ i) with h0 | ⟨i', hi'⟩
      · simp [h0, M1, rowPoly1]
      · simp [hi', M1]
    have hM2_det_eval (a : F) : M2.det.eval a =
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases ((∏ l ∈ Finset.univ.erase j, (a - y l)) ^ 2)
            (fun i' ↦ ((x i'.succ - y j) ^ 2)⁻¹) i).det := by
      have := (Polynomial.evalRingHom a).map_det M2
      rw [← Polynomial.coe_evalRingHom, this]
      congr 1
      ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        simp [M2, rowPoly2, rowPoly1, Polynomial.eval_prod]
    have hpoly_eq : M2.det = M1.det * M1.permanent := by
      refine poly_eq_of_natDegree_le_of_card_roots M2.det (M1.det * M1.permanent)
        hL_deg hR_deg S (by omega) ?_
      intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha_x | ha_y
      · -- At `a = x i.succ`, both `M2.det` and `M1.det` vanish by proportional rows.
        simp only [Sx, Finset.mem_image, Finset.mem_univ, true_and] at ha_x
        obtain ⟨i, rfl⟩ := ha_x
        rw [hM2_det_eval, Polynomial.eval_mul, hM1_det_eval]
        set N1 : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
          _root_.Matrix.of fun r j ↦
            Fin.cases (∏ l ∈ Finset.univ.erase j, (x i.succ - y l))
              (fun i' ↦ (x i'.succ - y j)⁻¹) r
        set N2 : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
          _root_.Matrix.of fun r j ↦
            Fin.cases ((∏ l ∈ Finset.univ.erase j, (x i.succ - y l)) ^ 2)
              (fun i' ↦ ((x i'.succ - y j) ^ 2)⁻¹) r
        let P_i : F := ∏ l : Fin (k + 1), (x i.succ - y l)
        have hN1 : N1 = N1.updateRow 0 (P_i • N1 i.succ) := by
          ext r j
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · simp only [N1, _root_.Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
              _root_.Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, P_i]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hne : x i.succ - y j ≠ 0 := sub_ne_zero.mpr (hxy i.succ j)
            field_simp
          · simp [Fin.succ_ne_zero]
        have hN2 : N2 = N2.updateRow 0 ((P_i ^ 2) • N2 i.succ) := by
          ext r j
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · simp only [N2, _root_.Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
              _root_.Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, P_i]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hne : x i.succ - y j ≠ 0 := sub_ne_zero.mpr (hxy i.succ j)
            field_simp
          · simp [Fin.succ_ne_zero]
        have hN1_det : N1.det = 0 := by
          rw [hN1, _root_.Matrix.det_updateRow_smul,
            _root_.Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by simp), mul_zero]
        have hN2_det : N2.det = 0 := by
          rw [hN2, _root_.Matrix.det_updateRow_smul,
            _root_.Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by simp), mul_zero]
        rw [hN2_det, hN1_det, zero_mul]
      · -- At `a = y m`, row 0 vanishes outside column `m`; apply cofactor expansion + IH.
        simp only [Sy, Finset.mem_image, Finset.mem_univ, true_and] at ha_y
        obtain ⟨m, rfl⟩ := ha_y
        rw [hM2_det_eval, Polynomial.eval_mul, hM1_det_eval, hM1_perm_eval]
        set N1 : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
          _root_.Matrix.of fun r j ↦
            Fin.cases (∏ l ∈ Finset.univ.erase j, (y m - y l))
              (fun i' ↦ (x i'.succ - y j)⁻¹) r
        set N2 : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
          _root_.Matrix.of fun r j ↦
            Fin.cases ((∏ l ∈ Finset.univ.erase j, (y m - y l)) ^ 2)
              (fun i' ↦ ((x i'.succ - y j) ^ 2)⁻¹) r
        have hN1_zero : ∀ j : Fin (k + 1), j ≠ m → N1 0 j = 0 := by
          intro j hj
          simp only [N1, _root_.Matrix.of_apply, Fin.cases_zero]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ m⟩)
            (sub_self (y m))
        have hN2_zero : ∀ j : Fin (k + 1), j ≠ m → N2 0 j = 0 := by
          intro j hj
          simp only [N2, _root_.Matrix.of_apply, Fin.cases_zero]
          have hz : ∏ l ∈ Finset.univ.erase j, (y m - y l) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ m⟩)
              (sub_self (y m))
          rw [hz, sq, zero_mul]
        rw [det_succ_row_zero_single N2 m hN2_zero,
          det_succ_row_zero_single N1 m hN1_zero,
          permanent_succ_row_zero_single N1 m hN1_zero]
        have hsub1 : N1.submatrix Fin.succ m.succAbove =
            cauchyMatrix (x ∘ Fin.succ) (y ∘ m.succAbove) := by
          ext i j; simp [N1, cauchyMatrix]
        have hsub2 : N2.submatrix Fin.succ m.succAbove =
            sqCauchyMatrix (x ∘ Fin.succ) (y ∘ m.succAbove) := by
          ext i j; simp [N2, sqCauchyMatrix]
        have ih := det_sqCauchyMatrix_eq_det_mul_permanent
          (x ∘ Fin.succ) (y ∘ m.succAbove) (fun i j ↦ hxy i.succ (m.succAbove j))
        rw [hsub1, hsub2, ih]
        simp only [N1, N2, _root_.Matrix.of_apply, Fin.cases_zero]
        ring
    -- Evaluate `M2.det = M1.det * M1.permanent` at `x 0` and cancel `(∏ j, (x 0 - y j)) ^ 2 ≠ 0`.
    have heval := congrArg (Polynomial.eval (x 0)) hpoly_eq
    rw [hM2_det_eval, Polynomial.eval_mul, hM1_det_eval, hM1_perm_eval] at heval
    let P0 : F := ∏ l : Fin (k + 1), (x 0 - y l)
    have hP0_ne : P0 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxy 0 j)
    have hLHS :
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases ((∏ l ∈ Finset.univ.erase j, (x 0 - y l)) ^ 2)
            (fun i' ↦ ((x i'.succ - y j) ^ 2)⁻¹) i).det =
        P0 ^ 2 * (sqCauchyMatrix x y).det := by
      have hmat : (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases ((∏ l ∈ Finset.univ.erase j, (x 0 - y l)) ^ 2)
            (fun i' ↦ ((x i'.succ - y j) ^ 2)⁻¹) i) =
          (sqCauchyMatrix x y).updateRow 0 ((P0 ^ 2) • sqCauchyMatrix x y 0) := by
        ext r j
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · simp only [_root_.Matrix.of_apply, Fin.cases_zero, _root_.Matrix.updateRow_self,
            Pi.smul_apply, smul_eq_mul, sqCauchyMatrix_apply, P0]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hne : x 0 - y j ≠ 0 := sub_ne_zero.mpr (hxy 0 j)
          field_simp
        · simp [Fin.succ_ne_zero, sqCauchyMatrix]
      rw [hmat, _root_.Matrix.det_updateRow_smul, _root_.Matrix.updateRow_eq_self]
    have hRHS_det :
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (x 0 - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i).det =
        P0 * (cauchyMatrix x y).det := by
      have hmat : (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (x 0 - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i) =
          (cauchyMatrix x y).updateRow 0 (P0 • cauchyMatrix x y 0) := by
        ext r j
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · simp only [_root_.Matrix.of_apply, Fin.cases_zero, _root_.Matrix.updateRow_self,
            Pi.smul_apply, smul_eq_mul, cauchyMatrix_apply, P0]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hne : x 0 - y j ≠ 0 := sub_ne_zero.mpr (hxy 0 j)
          field_simp
        · simp [Fin.succ_ne_zero, cauchyMatrix]
      rw [hmat, _root_.Matrix.det_updateRow_smul, _root_.Matrix.updateRow_eq_self]
    have hRHS_perm :
        (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (x 0 - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i).permanent =
        P0 * (cauchyMatrix x y).permanent := by
      have hmat : (_root_.Matrix.of fun i j : Fin (k + 1) ↦
          Fin.cases (∏ l ∈ Finset.univ.erase j, (x 0 - y l))
            (fun i' ↦ (x i'.succ - y j)⁻¹) i) =
          (cauchyMatrix x y).updateRow 0 (P0 • cauchyMatrix x y 0) := by
        ext r j
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · simp only [_root_.Matrix.of_apply, Fin.cases_zero, _root_.Matrix.updateRow_self,
            Pi.smul_apply, smul_eq_mul, cauchyMatrix_apply, P0]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hne : x 0 - y j ≠ 0 := sub_ne_zero.mpr (hxy 0 j)
          field_simp
        · simp [Fin.succ_ne_zero, cauchyMatrix]
      rw [hmat, _root_.Matrix.permanent_updateRow_smul, _root_.Matrix.updateRow_eq_self]
    rw [hLHS, hRHS_det, hRHS_perm] at heval
    exact mul_left_cancel₀ (pow_ne_zero 2 hP0_ne) (heval.trans (by ring))

end CauchyAndBorchardt

section GenericCauchy

private theorem generic_X_ne_Y {F : Type*} [Field F] {k : ℕ} (i j : Fin k) :
    algebraMap (MvPolynomial (Fin k ⊕ Fin k) F)
      (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) (MvPolynomial.X (Sum.inl i)) ≠
    algebraMap (MvPolynomial (Fin k ⊕ Fin k) F)
      (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) (MvPolynomial.X (Sum.inr j)) := by
  intro h
  have hX := IsFractionRing.injective (MvPolynomial (Fin k ⊕ Fin k) F)
    (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) h
  exact Sum.inl_ne_inr (MvPolynomial.X_injective hX)

variable (F : Type*) [Field F] (k : ℕ)

/-- The `k × k` generic Cauchy matrix over `FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)` with
`(i, j)` entry `(X_i - Y_j)⁻¹`. -/
noncomputable def genericCauchyMatrix :
    _root_.Matrix (Fin k) (Fin k) (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) :=
  cauchyMatrix
    (fun i ↦ algebraMap (MvPolynomial (Fin k ⊕ Fin k) F) _ (MvPolynomial.X (Sum.inl i)))
    (fun j ↦ algebraMap (MvPolynomial (Fin k ⊕ Fin k) F) _ (MvPolynomial.X (Sum.inr j)))

/-- Entrywise evaluation of `PaperLib.Matrix.genericCauchyMatrix`. -/
theorem genericCauchyMatrix_apply (i j : Fin k) :
    genericCauchyMatrix F k i j =
      (algebraMap (MvPolynomial (Fin k ⊕ Fin k) F)
          (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) (MvPolynomial.X (Sum.inl i)) -
        algebraMap (MvPolynomial (Fin k ⊕ Fin k) F)
          (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) (MvPolynomial.X (Sum.inr j)))⁻¹ := by
  simp [genericCauchyMatrix]

/-- The `k × k` generic squared Cauchy matrix over `FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)`
with `(i, j)` entry `((X_i - Y_j) ^ 2)⁻¹`. -/
noncomputable def genericSqCauchyMatrix :
    _root_.Matrix (Fin k) (Fin k) (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) :=
  sqCauchyMatrix
    (fun i ↦ algebraMap (MvPolynomial (Fin k ⊕ Fin k) F) _ (MvPolynomial.X (Sum.inl i)))
    (fun j ↦ algebraMap (MvPolynomial (Fin k ⊕ Fin k) F) _ (MvPolynomial.X (Sum.inr j)))

/-- Entrywise evaluation of `PaperLib.Matrix.genericSqCauchyMatrix`. -/
theorem genericSqCauchyMatrix_apply (i j : Fin k) :
    genericSqCauchyMatrix F k i j =
      ((algebraMap (MvPolynomial (Fin k ⊕ Fin k) F)
          (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) (MvPolynomial.X (Sum.inl i)) -
        algebraMap (MvPolynomial (Fin k ⊕ Fin k) F)
          (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)) (MvPolynomial.X (Sum.inr j))) ^ 2)⁻¹ := by
  simp [genericSqCauchyMatrix]

/-- Borchardt's identity specialized to the generic `k × k` Cauchy matrices over
`FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)`. -/
theorem det_genericSqCauchyMatrix :
    (genericSqCauchyMatrix F k).det =
      (genericCauchyMatrix F k).det * (genericCauchyMatrix F k).permanent :=
  det_sqCauchyMatrix_eq_det_mul_permanent _ _ generic_X_ne_Y

/-- Over a field `F` of characteristic zero, the permanent of the generic `k × k` Cauchy matrix is
nonzero in `FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)`. -/
theorem permanent_genericCauchyMatrix_ne_zero [CharZero F] :
    (genericCauchyMatrix F k).permanent ≠ 0 := by
  let R := MvPolynomial (Fin k ⊕ Fin k) F
  let K := FractionRing R
  let A : _root_.Matrix (Fin k) (Fin k) R :=
    _root_.Matrix.of fun i j ↦
      ∏ l ∈ Finset.univ.erase j, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr l))
  -- Clear row denominators in `K`: `(A.map (algebraMap R K)).permanent = D * C.permanent`.
  let x : Fin k → K := fun i ↦ algebraMap R K (MvPolynomial.X (Sum.inl i))
  let y : Fin k → K := fun j ↦ algebraMap R K (MvPolynomial.X (Sum.inr j))
  have hA_perm :
      (A.map (algebraMap R K)).permanent =
        (∏ i : Fin k, ∏ l : Fin k, (x i - y l)) * (genericCauchyMatrix F k).permanent := by
    simp only [_root_.Matrix.permanent, Finset.mul_sum, genericCauchyMatrix, cauchyMatrix_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hperm_x : (∏ r : Fin k, ∏ l : Fin k, (x r - y l)) =
        ∏ i : Fin k, ∏ l : Fin k, (x (σ i) - y l) :=
      (Equiv.prod_comp σ (fun r ↦ ∏ l : Fin k, (x r - y l))).symm
    rw [hperm_x, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [_root_.Matrix.map_apply, A, _root_.Matrix.of_apply, map_prod, map_sub]
    change (∏ l ∈ Finset.univ.erase i, (x (σ i) - y l)) =
      (∏ l : Fin k, (x (σ i) - y l)) * (x (σ i) - y i)⁻¹
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),
      mul_inv_cancel_right₀ (sub_ne_zero.mpr (generic_X_ne_Y (σ i) i))]
  -- Show `A.permanent ≠ 0` by evaluating at `(0, 1, ..., k-1)` where `A` becomes diagonal.
  have hA_poly_ne : A.permanent ≠ 0 := by
    let pt : Fin k ⊕ Fin k → F := Sum.elim (fun i ↦ (i : ℕ)) (fun j ↦ (j : ℕ))
    intro hzero
    have heval : MvPolynomial.eval pt A.permanent = 0 := by rw [hzero, map_zero]
    have hmap : MvPolynomial.eval pt A.permanent = (A.map (MvPolynomial.eval pt)).permanent := by
      simp [_root_.Matrix.permanent, map_sum, map_prod]
    have hdiag : A.map (MvPolynomial.eval pt) =
        _root_.Matrix.diagonal (fun i : Fin k ↦
          ∏ l ∈ Finset.univ.erase i, ((i : F) - (l : F))) := by
      ext i j
      simp only [_root_.Matrix.map_apply, A, _root_.Matrix.of_apply, map_prod, map_sub,
        MvPolynomial.eval_X, pt, Sum.elim_inl, Sum.elim_inr]
      by_cases hij : i = j
      · subst hij
        simp [_root_.Matrix.diagonal_apply_eq]
      · rw [_root_.Matrix.diagonal_apply_ne _ hij]
        exact Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (sub_self _)
    rw [hmap, hdiag, _root_.Matrix.permanent_diagonal] at heval
    have hprod_ne : (∏ i : Fin k, ∏ l ∈ Finset.univ.erase i, ((i : F) - (l : F))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      exact sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hli.symm))
    exact hprod_ne heval
  have hAK_ne : (A.map (algebraMap R K)).permanent ≠ 0 := by
    have hhom : (A.map (algebraMap R K)).permanent = algebraMap R K A.permanent := by
      simp [_root_.Matrix.permanent, map_sum, map_prod]
    rw [hhom]
    exact fun h ↦ hA_poly_ne (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  intro hperm0
  rw [hperm0, mul_zero] at hA_perm
  exact hAK_ne hA_perm

/-- Over any field `F`, the generic `k × k` Cauchy matrix has nonzero determinant. -/
theorem det_genericCauchyMatrix_ne_zero :
    (genericCauchyMatrix F k).det ≠ 0 := by
  let R := MvPolynomial (Fin k ⊕ Fin k) F
  let K := FractionRing R
  let x : Fin k → K := fun i ↦ algebraMap R K (MvPolynomial.X (Sum.inl i))
  let y : Fin k → K := fun j ↦ algebraMap R K (MvPolynomial.X (Sum.inr j))
  change (cauchyMatrix x y).det ≠ 0
  rw [det_cauchyMatrix x y generic_X_ne_Y]
  refine div_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp.2
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
    · intro h
      have hX := IsFractionRing.injective R K h
      exact hne.symm (Sum.inl_injective (MvPolynomial.X_injective hX))
    · intro h
      have hY := IsFractionRing.injective R K h
      exact hne (Sum.inr_injective (MvPolynomial.X_injective hY))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (generic_X_ne_Y i j)

/-- Over a field `F` of characteristic zero, the generic `k × k` squared Cauchy matrix has nonzero
determinant. -/
theorem det_genericSqCauchyMatrix_ne_zero [CharZero F] :
    (genericSqCauchyMatrix F k).det ≠ 0 := by
  rw [det_genericSqCauchyMatrix]
  exact mul_ne_zero (det_genericCauchyMatrix_ne_zero F k)
    (permanent_genericCauchyMatrix_ne_zero F k)

/-- Over a field `F` of characteristic zero, the generic `k × k` squared Cauchy matrix has full
rank `k` over `FractionRing (MvPolynomial (Fin k ⊕ Fin k) F)`. -/
theorem rank_genericSqCauchyMatrix [CharZero F] :
    (genericSqCauchyMatrix F k).rank = k := by
  have hunit : IsUnit (genericSqCauchyMatrix F k).det :=
    (det_genericSqCauchyMatrix_ne_zero F k).isUnit
  have hmul : (genericSqCauchyMatrix F k) * (genericSqCauchyMatrix F k)⁻¹ = 1 :=
    _root_.Matrix.mul_nonsing_inv _ hunit
  refine le_antisymm ((_root_.Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin k)) ?_
  calc k = (1 : _root_.Matrix (Fin k) (Fin k)
            (FractionRing (MvPolynomial (Fin k ⊕ Fin k) F))).rank := by
          simp [_root_.Matrix.rank_one]
    _ = ((genericSqCauchyMatrix F k) * (genericSqCauchyMatrix F k)⁻¹).rank := by rw [hmul]
    _ ≤ (genericSqCauchyMatrix F k).rank := _root_.Matrix.rank_mul_le_left _ _

end GenericCauchy

section PolyEvalCriterion

variable {F : Type*} [Field F]

/-- The `ℓ × ℓ` symbolic multipoint evaluation matrix of univariate polynomials
`f : Fin ℓ → Polynomial F`, with `(i, j)` entry `(f j).aeval (MvPolynomial.X i)` in
`MvPolynomial (Fin ℓ) F`. -/
noncomputable def polyEvalMatrix {ℓ : ℕ} (f : Fin ℓ → F[X]) :
    _root_.Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin ℓ) F) :=
  _root_.Matrix.of fun i j ↦ Polynomial.aeval (MvPolynomial.X i) (f j)

/-- Entrywise formula for `PaperLib.Matrix.polyEvalMatrix`. -/
@[simp]
theorem polyEvalMatrix_apply {ℓ : ℕ} (f : Fin ℓ → F[X]) (i j : Fin ℓ) :
    polyEvalMatrix f i j = Polynomial.aeval (MvPolynomial.X i) (f j) := by
  rfl

/-- **Multipoint polynomial evaluation determinant criterion**: for `f : Fin ℓ → Polynomial F` over
any field `F`, the symbolic evaluation matrix `polyEvalMatrix f` has nonzero determinant in
`MvPolynomial (Fin ℓ) F` if and only if `f` is linearly independent over `F`. -/
theorem det_polyEvalMatrix_ne_zero_iff_linearIndependent :
    ∀ {ℓ : ℕ} (f : Fin ℓ → F[X]),
      (polyEvalMatrix f).det ≠ 0 ↔ LinearIndependent F f
  | 0, f => by
    simp [polyEvalMatrix]
  | k + 1, f => by
    refine ⟨fun hdet ↦ ?_, fun hlin ↦ ?_⟩
    · -- Contrapositive: an `F`-linear relation annihilates the columns of `polyEvalMatrix f`.
      by_contra hdep
      rw [Fintype.not_linearIndependent_iff] at hdep
      obtain ⟨c, hc_sum, j₀, hcj₀⟩ := hdep
      let R := MvPolynomial (Fin (k + 1)) F
      let K := FractionRing R
      let MK : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
        (algebraMap R K).mapMatrix (polyEvalMatrix f)
      let v : Fin (k + 1) → K := fun j ↦ algebraMap R K (MvPolynomial.C (c j))
      have hv_ne : v ≠ 0 := by
        intro hv
        have hj := congrFun hv j₀
        simp only [v, Pi.zero_apply] at hj
        have hC := IsFractionRing.injective R K (hj.trans (map_zero _).symm)
        exact hcj₀ (MvPolynomial.C_injective (Fin (k + 1)) F (hC.trans (map_zero _).symm))
      have hmul0 : MK *ᵥ v = 0 := by
        ext i
        simp only [_root_.Matrix.mulVec, dotProduct, MK, RingHom.mapMatrix_apply,
          _root_.Matrix.map_apply, polyEvalMatrix_apply, v, Pi.zero_apply]
        rw [← map_zero (algebraMap R K)]
        simp only [← map_mul, ← map_sum]
        congr 1
        have haeval :
            (∑ x : Fin (k + 1), Polynomial.aeval (MvPolynomial.X i : R) (f x) *
              MvPolynomial.C (c x)) =
            Polynomial.aeval (MvPolynomial.X i : R) (∑ x : Fin (k + 1), c x • f x) := by
          simp [map_sum, Algebra.smul_def, mul_comm]
        rw [haeval, hc_sum, map_zero]
      have hdetK : MK.det = 0 :=
        _root_.Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul0⟩
      rw [← RingHom.map_det] at hdetK
      exact hdet (IsFractionRing.injective R K (hdetK.trans (map_zero _).symm))
    · -- Inductive direction: expand `det` along row `0` and separate `X 0` via `finSuccEquiv`.
      have hlin_succ : LinearIndependent F (f ∘ Fin.succ) :=
        hlin.comp Fin.succ (Fin.succ_injective k)
      have ih : (polyEvalMatrix (f ∘ Fin.succ)).det ≠ 0 :=
        (det_polyEvalMatrix_ne_zero_iff_linearIndependent (f ∘ Fin.succ)).mpr hlin_succ
      obtain ⟨e, he⟩ : ∃ e, (polyEvalMatrix (f ∘ Fin.succ)).det.coeff e ≠ 0 := by
        by_contra hall
        push Not at hall
        exact ih (MvPolynomial.ext _ _ fun m ↦ by simpa using hall m)
      intro hdet0
      -- Express each `(k × k)` cofactor in variables `Fin.succ` via `rename Fin.succ`.
      let Msub : Fin (k + 1) → _root_.Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) F) :=
        fun j ↦ polyEvalMatrix (f ∘ j.succAbove)
      have hsub_eq (j : Fin (k + 1)) :
          ((polyEvalMatrix f).submatrix Fin.succ j.succAbove).det =
            MvPolynomial.rename Fin.succ (Msub j).det := by
        have hmat : (polyEvalMatrix f).submatrix Fin.succ j.succAbove =
            (MvPolynomial.rename Fin.succ).toRingHom.mapMatrix (Msub j) := by
          refine _root_.Matrix.ext fun i m ↦ ?_
          simp only [_root_.Matrix.submatrix_apply, polyEvalMatrix_apply, RingHom.mapMatrix_apply,
            _root_.Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Msub,
            Function.comp_apply]
          rw [← MvPolynomial.rename_X (R := F) Fin.succ i,
            Polynomial.aeval_algHom_apply (MvPolynomial.rename (R := F) Fin.succ)
              (MvPolynomial.X i) (f (j.succAbove m))]
        rw [hmat, ← RingHom.map_det]
        rfl
      have hfin_rename (P : MvPolynomial (Fin k) F) :
          MvPolynomial.finSuccEquiv F k (MvPolynomial.rename Fin.succ P) = Polynomial.C P := by
        induction P using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.finSuccEquiv_apply]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp => simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_succ]
      have haeval_X (q : F[X]) :
          Polynomial.aeval (Polynomial.X : Polynomial (MvPolynomial (Fin k) F)) q =
            q.map (algebraMap F (MvPolynomial (Fin k) F)) := by
        induction q using Polynomial.induction_on' with
        | add p r hp hr => simp [map_add, hp, hr]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, map_mul, Polynomial.aeval_C, map_pow,
            Polynomial.aeval_X]
          rfl
      -- Apply `finSuccEquiv F k` to the Laplace expansion along row 0.
      have hexp :
          MvPolynomial.finSuccEquiv F k (polyEvalMatrix f).det =
            ∑ j : Fin (k + 1),
              (-1) ^ (j : ℕ) *
                (f j).map (algebraMap F (MvPolynomial (Fin k) F)) *
                Polynomial.C (Msub j).det := by
        rw [_root_.Matrix.det_succ_row_zero, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsub_eq j, polyEvalMatrix_apply]
        simp only [map_mul, map_pow, map_neg, map_one, hfin_rename]
        congr 1
        congr 1
        have ha := (Polynomial.aeval_algHom_apply (MvPolynomial.finSuccEquiv F k).toAlgHom
          (MvPolynomial.X (0 : Fin (k + 1))) (f j)).symm
        change MvPolynomial.finSuccEquiv F k
            (Polynomial.aeval (MvPolynomial.X (0 : Fin (k + 1))) (f j)) =
          Polynomial.aeval (MvPolynomial.finSuccEquiv F k (MvPolynomial.X (0 : Fin (k + 1))))
            (f j) at ha
        rw [MvPolynomial.finSuccEquiv_X_zero] at ha
        exact ha.trans (haeval_X (f j))
      rw [hdet0, map_zero] at hexp
      -- Extract coefficient `(d, e)` to obtain an `F`-linear dependence among `f j`.
      have hrel : ∑ j : Fin (k + 1),
          ((-1 : F) ^ (j : ℕ) * (Msub j).det.coeff e) • f j = 0 := by
        ext d
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
        have hd := congrArg
          (fun P : Polynomial (MvPolynomial (Fin k) F) ↦
            MvPolynomial.coeffAddMonoidHom e (P.coeff d)) hexp.symm
        simp only [Polynomial.coeff_zero, map_zero, Polynomial.finsetSum_coeff, map_sum,
          MvPolynomial.coeffAddMonoidHom_apply] at hd
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hd
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
        have hsignP : (-1 : Polynomial (MvPolynomial (Fin k) F)) ^ (j : ℕ) =
            Polynomial.C ((-1 : MvPolynomial (Fin k) F) ^ (j : ℕ)) := by
          simp
        have hterm :
            (-1 : Polynomial (MvPolynomial (Fin k) F)) ^ (j : ℕ) *
                (f j).map (algebraMap F (MvPolynomial (Fin k) F)) *
                Polynomial.C (Msub j).det =
              Polynomial.C ((-1 : MvPolynomial (Fin k) F) ^ (j : ℕ) * (Msub j).det) *
                (f j).map (algebraMap F (MvPolynomial (Fin k) F)) := by
          rw [hsignP, mul_right_comm, ← Polynomial.C_mul]
        rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_map, MvPolynomial.algebraMap_eq]
        have hsign : (-1 : MvPolynomial (Fin k) F) ^ (j : ℕ) =
            MvPolynomial.C ((-1 : F) ^ (j : ℕ)) := by
          simp
        have hrhs :
            (-1 : MvPolynomial (Fin k) F) ^ (j : ℕ) * (Msub j).det *
                MvPolynomial.C ((f j).coeff d) =
              MvPolynomial.C ((-1 : F) ^ (j : ℕ) * (f j).coeff d) * (Msub j).det := by
          rw [hsign, mul_right_comm, ← map_mul]
        rw [hrhs, MvPolynomial.coeff_C_mul]
        ring
      have hc0 := Fintype.linearIndependent_iff.mp hlin
        (fun j ↦ (-1 : F) ^ (j : ℕ) * (Msub j).det.coeff e) hrel 0
      have hMsub0 : Msub 0 = polyEvalMatrix (f ∘ Fin.succ) := by
        dsimp [Msub]
      rw [Fin.val_zero, pow_zero, one_mul, hMsub0] at hc0
      exact he hc0

-- Concrete non-vacuity sanity check: `2 × 2` Cauchy matrix over `ℚ`.
example :
    let x : Fin 2 → ℚ := ![3, 4]
    let y : Fin 2 → ℚ := ![1, 2]
    (sqCauchyMatrix x y).det = (cauchyMatrix x y).det * (cauchyMatrix x y).permanent :=
  det_sqCauchyMatrix_eq_det_mul_permanent ![3, 4] ![1, 2] (by decide)

end PolyEvalCriterion

end Matrix

end PaperLib
