/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Cauchy Matrices, Shifted Hilbert Matrices, and Reciprocal Factorial Hankel Determinants

Over an arbitrary field `K`, this module develops the closed-form determinant theory and
invertibility criteria for three classical families of structured matrices:

1. **Cauchy matrices** (`Matrix.cauchyMatrix`, `Matrix.cauchySubMatrix`):
   for `x y : Fin n → K`, the Cauchy matrix `(cauchyMatrix x y) i j = (x i + y j)⁻¹` satisfies
   Cauchy's exact determinant identity (`Matrix.det_cauchyMatrix`)
   `det (cauchyMatrix x y) = (∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) /`
   `∏ i, ∏ j, (x i + y j)`
   whenever `∀ i j, x i + y j ≠ 0`, proved directly by induction on `n` via unit-diagonal
   lower- and upper-triangular row/column elimination. Consequently, under `∀ i j, x i + y j ≠ 0`,
   `cauchyMatrix x y` is invertible if and only if both `x` and `y` are injective
   (`Matrix.det_cauchyMatrix_ne_zero_iff`, `Matrix.isUnit_cauchyMatrix_iff`), while non-injectivity
   of `x` or `y` forces vanishing unconditionally
   (`Matrix.det_cauchyMatrix_eq_zero_of_not_injective`).
   Substituting `-y` yields the difference-denominator variant `Matrix.cauchySubMatrix`.
2. **Shifted Hilbert and Hilbert matrices** (`Matrix.shiftedHilbertMatrix`, `Matrix.hilbertMatrix`):
   specializing `x i = i + c` and `y j = j` gives the shifted Hilbert matrix with `(i, j)`-entry
   `((i : K) + (j : K) + c)⁻¹` and the classical Hilbert matrix (`c = 1`). Combining
   `Matrix.det_cauchyMatrix` with the integer-node Vandermonde identity
   `Matrix.det_vandermonde_natCast` evaluates `det (shiftedHilbertMatrix K c n)` and, in
   characteristic zero, yields the exact factorial product formulas
   `det (shiftedHilbertMatrix K (k + 1 : K) n) = ∏ i : Fin n, ((i! ^ 2 * (k + i)!) / (k + n + i)!)`
   and `det (hilbertMatrix K n) = ∏ i : Fin n, ((i! ^ 3) / (n + i)!)`, proving nonsingularity for
   all `k, n : ℕ`.
3. **Reciprocal factorial Hankel matrices** (`Matrix.invFactorialHankel`):
   for `k m : ℕ`, the symmetric `m × m` Hankel matrix with `(i, j)`-entry `((k + i + j)! : K)⁻¹`
   satisfies in characteristic zero (`Matrix.det_invFactorialHankel`)
   `det (invFactorialHankel K k m) = (-1) ^ (m * (m - 1) / 2) *`
   `∏ i : Fin m, i! / (k + (m - 1) + i)!`
   for all `m : ℕ`, proved by scaling row `i` by `(k + (m - 1) + i)!`, reversing columns via
   `Fin.revPerm` (`Fin.sign_revPerm`), and reducing the resulting falling-factorial matrix to a
   shifted Vandermonde matrix via `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`.
4. **Low-order evaluations and sharpness witnesses**:
   explicit `2 × 2` closed forms over fields and `ℚ`, a singular non-injective Cauchy witness with
   all denominators nonzero, and a totalized-pole counterexample showing the necessity of the
   `∀ i j, x i + y j ≠ 0` guard in `Matrix.det_cauchyMatrix`.

## Main declarations

* `Matrix.cauchyMatrix`, `Matrix.cauchyMatrix_def`, `Matrix.cauchyMatrix_apply`,
  `Matrix.cauchyMatrix_transpose`, `Matrix.cauchyMatrix_submatrix`, `Matrix.cauchyMatrix_map`,
  `Matrix.cauchySubMatrix`, `Matrix.cauchySubMatrix_def`, `Matrix.cauchySubMatrix_apply`,
  `Matrix.cauchySubMatrix_eq_cauchyMatrix`
* `Matrix.det_cauchyMatrix`, `Matrix.det_cauchyMatrix_mul_prod`,
  `Matrix.det_cauchyMatrix_ne_zero_iff`, `Matrix.det_cauchyMatrix_ne_zero`,
  `Matrix.isUnit_cauchyMatrix_iff`, `Matrix.det_cauchyMatrix_eq_zero_of_not_injective`,
  `Matrix.det_cauchyMatrix_eq_zero_of_not_injective_right`,
  `Matrix.det_cauchySubMatrix`, `Matrix.det_cauchySubMatrix_mul_prod`,
  `Matrix.det_cauchySubMatrix_ne_zero_iff`, `Matrix.det_cauchySubMatrix_ne_zero`,
  `Matrix.isUnit_cauchySubMatrix_iff`
* `Matrix.det_vandermonde_natCast`, `Matrix.shiftedHilbertMatrix`,
  `Matrix.shiftedHilbertMatrix_def`, `Matrix.shiftedHilbertMatrix_apply`,
  `Matrix.shiftedHilbertMatrix_transpose`, `Matrix.shiftedHilbertMatrix_eq_cauchyMatrix`,
  `Matrix.hilbertMatrix`, `Matrix.hilbertMatrix_def`, `Matrix.hilbertMatrix_apply`,
  `Matrix.hilbertMatrix_transpose`, `Matrix.hilbertMatrix_eq_shiftedHilbertMatrix`,
  `Matrix.det_shiftedHilbertMatrix`, `Matrix.det_shiftedHilbertMatrix_ne_zero`,
  `Matrix.isUnit_shiftedHilbertMatrix`, `Matrix.det_shiftedHilbertMatrix_natCast_succ`,
  `Matrix.det_shiftedHilbertMatrix_natCast_succ_ne_zero`, `Matrix.det_hilbertMatrix`,
  `Matrix.det_hilbertMatrix_ne_zero`, `Matrix.isUnit_hilbertMatrix`
* `Matrix.invFactorialHankel`, `Matrix.invFactorialHankel_def`, `Matrix.invFactorialHankel_apply`,
  `Matrix.invFactorialHankel_transpose`, `Matrix.det_invFactorialHankel`,
  `Matrix.det_invFactorialHankel_ne_zero`, `Matrix.isUnit_invFactorialHankel`
* `Matrix.det_cauchyMatrix_fin_two`, `Matrix.det_hilbertMatrix_fin_two`,
  `Matrix.det_hilbertMatrix_rat_two`, `Matrix.det_invFactorialHankel_zero_two`,
  `Matrix.det_invFactorialHankel_one_two`, `Matrix.det_invFactorialHankel_rat_zero_two`,
  `Matrix.det_invFactorialHankel_rat_one_two`, `Matrix.det_cauchyMatrix_const_rat_two_eq_zero`,
  `Matrix.det_cauchyMatrix_pole_rat_two_ne_formula`

## References

* Junyi Zhu, Yonghui Kuang, *Cusp solitons to the long-short waves equation and the
  $\bar\partial$-dressing method*, arXiv:1406.6749 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Cauchy matrices and Cauchy's determinant formula -/

section Cauchy

variable {K : Type*} [Field K]

/-- The `n × n` Cauchy matrix associated with vectors `x y : Fin n → K`, whose `(i, j)`-entry is
`(x i + y j)⁻¹`. -/
def cauchyMatrix {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (x i + y j)⁻¹

/-- Definitional unfolding of `Matrix.cauchyMatrix`. -/
theorem cauchyMatrix_def {n : ℕ} (x y : Fin n → K) :
    cauchyMatrix x y = Matrix.of fun i j ↦ (x i + y j)⁻¹ := rfl

@[simp, grind =]
theorem cauchyMatrix_apply {n : ℕ} (x y : Fin n → K) (i j : Fin n) :
    cauchyMatrix x y i j = (x i + y j)⁻¹ := rfl

@[simp]
theorem cauchyMatrix_transpose {n : ℕ} (x y : Fin n → K) :
    (cauchyMatrix x y)ᵀ = cauchyMatrix y x := by
  ext i j
  simp [add_comm]

theorem cauchyMatrix_submatrix {m n : ℕ} (x y : Fin n → K) (f g : Fin m → Fin n) :
    (cauchyMatrix x y).submatrix f g = cauchyMatrix (x ∘ f) (y ∘ g) := rfl

theorem cauchyMatrix_map {L : Type*} [Field L] {n : ℕ} (φ : K →+* L) (x y : Fin n → K) :
    φ.mapMatrix (cauchyMatrix x y) = cauchyMatrix (fun i ↦ φ (x i)) (fun j ↦ φ (y j)) := by
  ext i j
  simp

/-- The difference-denominator `n × n` Cauchy matrix associated with `x y : Fin n → K`, whose
`(i, j)`-entry is `(x i - y j)⁻¹`. -/
def cauchySubMatrix {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (x i - y j)⁻¹

/-- Definitional unfolding of `Matrix.cauchySubMatrix`. -/
theorem cauchySubMatrix_def {n : ℕ} (x y : Fin n → K) :
    cauchySubMatrix x y = Matrix.of fun i j ↦ (x i - y j)⁻¹ := rfl

@[simp, grind =]
theorem cauchySubMatrix_apply {n : ℕ} (x y : Fin n → K) (i j : Fin n) :
    cauchySubMatrix x y i j = (x i - y j)⁻¹ := rfl

/-- The difference-denominator Cauchy matrix is `cauchyMatrix x (-y)`. -/
theorem cauchySubMatrix_eq_cauchyMatrix {n : ℕ} (x y : Fin n → K) :
    cauchySubMatrix x y = cauchyMatrix x (-y) := by
  ext i j
  simp [sub_eq_add_neg]

private theorem det_cauchyMatrix_succ_step {n : ℕ} (x y : Fin (n + 1) → K)
    (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      (x 0 + y 0)⁻¹ *
        (∏ r : Fin n, (x r.succ - x 0) / (x r.succ + y 0)) *
        (∏ s : Fin n, (y s.succ - y 0) / (x 0 + y s.succ)) *
        (cauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ)).det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := cauchyMatrix x y
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun k j ↦ if k = j then 1 else if k = 0 then -((x 0 + y 0) / (x 0 + y j)) else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [L, hne, hj0]
  have hU_tri : U.IsUpperTriangular := by
    intro k j hkj
    have hne : k ≠ j := ne_of_gt hkj
    have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hkj)
    simp [U, hne, hk0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := L * M
  have hA_zero : ∀ j : Fin (n + 1), A 0 j = (x 0 + y j)⁻¹ := by
    intro j
    dsimp only [A]
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [L, M]
    · intro k _ hk
      simp [L, hk, hk.symm]
    · simp
  have hA_succ : ∀ (r : Fin n) (j : Fin (n + 1)),
      A r.succ j = (x r.succ + y j)⁻¹ - (x 0 + y j)⁻¹ := by
    intro r j
    dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single r (fun k _ hk ↦ by simp [L, Fin.succ_ne_zero, hk.symm]) (by simp)]
    simp [L, M, Fin.succ_ne_zero]
    ring
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := A * U
  have hB_det : B.det = M.det := by
    simp [B, A, Matrix.det_mul, hL_det, hU_det]
  have hB_zero_zero : B 0 0 = (x 0 + y 0)⁻¹ := by
    dsimp only [B]
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [U, hA_zero]
    · intro k _ hk
      simp [U, hk]
    · simp
  have hB_zero_succ : ∀ s : Fin n, B 0 s.succ = 0 := by
    intro s
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single s (fun k _ hk ↦ by simp [U, Fin.succ_ne_zero, hk]) (by simp)]
    simp only [U, Matrix.of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte, hA_zero, mul_one]
    have h00 : x 0 + y 0 ≠ 0 := hxy 0 0
    have h0s : x 0 + y s.succ ≠ 0 := hxy 0 s.succ
    field_simp
    ring
  have hB_succ_succ : ∀ r s : Fin n,
      B r.succ s.succ =
        ((x r.succ - x 0) / (x r.succ + y 0)) *
          ((y s.succ - y 0) / (x 0 + y s.succ) *
            cauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) r s) := by
    intro r s
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single s (fun k _ hk ↦ by simp [U, Fin.succ_ne_zero, hk]) (by simp)]
    simp only [U, Matrix.of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte, hA_succ, mul_one,
      cauchyMatrix_apply, Function.comp_apply]
    have h00 : x 0 + y 0 ≠ 0 := hxy 0 0
    have h0s : x 0 + y s.succ ≠ 0 := hxy 0 s.succ
    have hr0 : x r.succ + y 0 ≠ 0 := hxy r.succ 0
    have hrs : x r.succ + y s.succ ≠ 0 := hxy r.succ s.succ
    field_simp
    ring
  have hsub : B.submatrix Fin.succ Fin.succ =
      Matrix.of fun r s ↦
        ((x r.succ - x 0) / (x r.succ + y 0)) *
          ((Matrix.of fun r s ↦
            ((y s.succ - y 0) / (x 0 + y s.succ)) *
              cauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) r s) r s) := by
    ext r s
    exact hB_succ_succ r s
  have hdet_B : B.det = (x 0 + y 0)⁻¹ * (B.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [hB_zero_zero, Fin.succAbove_zero]
    · intro j _ hj
      obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hj
      simp [hB_zero_succ s]
    · simp
  rw [← hB_det, hdet_B, hsub, Matrix.det_mul_column, Matrix.det_mul_row]
  ring

/-- **Cauchy's determinant formula**: if `x i + y j ≠ 0` for all `i, j : Fin n`, then the
determinant of the Cauchy matrix `(x i + y j)⁻¹` equals
`(∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) / ∏ i, ∏ j, (x i + y j)`. -/
theorem det_cauchyMatrix {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) /
        (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_cauchyMatrix_succ_step x y hxy,
      ih (x := x ∘ Fin.succ) (y := y ∘ Fin.succ) (fun r s ↦ hxy r.succ s.succ)]
    have hnum :
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) =
          (∏ r : Fin n, (x r.succ - x 0)) * (∏ s : Fin n, (y s.succ - y 0)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (x j.succ - x i.succ) * (y j.succ - y i.succ)) := by
      rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map, Finset.prod_mul_distrib]
      simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ, mul_assoc]
    have hden :
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (x i + y j)) =
          (x 0 + y 0) * (∏ r : Fin n, (x r.succ + y 0)) *
            (∏ s : Fin n, (x 0 + y s.succ)) *
            (∏ r : Fin n, ∏ s : Fin n, (x r.succ + y s.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ]
      rw [Finset.prod_mul_distrib]
      ring
    rw [hnum, hden, Finset.prod_div_distrib, Finset.prod_div_distrib]
    simp only [Function.comp_apply]
    have h00 : x 0 + y 0 ≠ 0 := hxy 0 0
    have hr0 : (∏ r : Fin n, (x r.succ + y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ hxy r.succ 0
    have h0s : (∏ s : Fin n, (x 0 + y s.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ hxy 0 s.succ
    have hrs : (∏ r : Fin n, ∏ s : Fin n, (x r.succ + y s.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s _ ↦
        hxy r.succ s.succ
    field_simp

/-- Cleared-denominator form of Cauchy's determinant formula. -/
theorem det_cauchyMatrix_mul_prod {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det * (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i) := by
  have hden : (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  rw [det_cauchyMatrix hxy, div_mul_cancel₀ _ hden]

/-- Nonvanishing criterion for Cauchy matrices: when all denominators `x i + y j` are nonzero,
`(cauchyMatrix x y).det ≠ 0` if and only if both `x` and `y` are injective. -/
theorem det_cauchyMatrix_ne_zero_iff {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det ≠ 0 ↔ Function.Injective x ∧ Function.Injective y := by
  have hden : (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  rw [det_cauchyMatrix hxy, div_ne_zero_iff, and_iff_left hden]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, Finset.mem_Ioi, forall_true_left,
    mul_ne_zero_iff, sub_ne_zero]
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim ((h i j hlt).1 hij.symm)
      · rfl
      · exact False.elim ((h j i hgt).1 hij)
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim ((h i j hlt).2 hij.symm)
      · rfl
      · exact False.elim ((h j i hgt).2 hij)
  · rintro ⟨hx, hy⟩ i j hij
    exact ⟨fun h ↦ (ne_of_gt hij) (hx h), fun h ↦ (ne_of_gt hij) (hy h)⟩

/-- A Cauchy matrix with nonzero denominators and injective node vectors has nonzero
determinant. -/
theorem det_cauchyMatrix_ne_zero {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i + y j ≠ 0)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (cauchyMatrix x y).det ≠ 0 :=
  (det_cauchyMatrix_ne_zero_iff hxy).mpr ⟨hx, hy⟩

/-- Invertibility criterion for Cauchy matrices: under `∀ i j, x i + y j ≠ 0`, `cauchyMatrix x y`
is a unit in `Matrix (Fin n) (Fin n) K` if and only if `x` and `y` are both injective. -/
theorem isUnit_cauchyMatrix_iff {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i + y j ≠ 0) :
    IsUnit (cauchyMatrix x y) ↔ Function.Injective x ∧ Function.Injective y := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_cauchyMatrix_ne_zero_iff hxy]

/-- If the row-node vector `x` is not injective, then `cauchyMatrix x y` has two equal rows and
hence determinant zero (even without a nonvanishing-denominator hypothesis). -/
theorem det_cauchyMatrix_eq_zero_of_not_injective {n : ℕ} {x y : Fin n → K}
    (hx : ¬ Function.Injective x) :
    (cauchyMatrix x y).det = 0 := by
  simp only [Function.Injective, not_forall] at hx
  rcases hx with ⟨i, j, hij, hne⟩
  refine Matrix.det_zero_of_row_eq hne ?_
  ext k
  simp [hij]

/-- If the column-node vector `y` is not injective, then `cauchyMatrix x y` has two equal columns
and hence determinant zero (even without a nonvanishing-denominator hypothesis). -/
theorem det_cauchyMatrix_eq_zero_of_not_injective_right {n : ℕ} {x y : Fin n → K}
    (hy : ¬ Function.Injective y) :
    (cauchyMatrix x y).det = 0 := by
  rw [← Matrix.det_transpose, cauchyMatrix_transpose]
  exact det_cauchyMatrix_eq_zero_of_not_injective hy

/-- **Cauchy's determinant formula (difference-denominator form)**: if `x i - y j ≠ 0` for all
`i, j : Fin n`, then the determinant of `(x i - y j)⁻¹` equals
`(∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y i - y j)) / ∏ i, ∏ j, (x i - y j)`. -/
theorem det_cauchySubMatrix {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i - y j ≠ 0) :
    (cauchySubMatrix x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y i - y j)) /
        (∏ i : Fin n, ∏ j : Fin n, (x i - y j)) := by
  rw [cauchySubMatrix_eq_cauchyMatrix,
    det_cauchyMatrix (fun i j ↦ by simpa [sub_eq_add_neg] using hxy i j)]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Pi.neg_apply]
    ring
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp [sub_eq_add_neg]

/-- Cleared-denominator form of the difference-denominator Cauchy determinant formula. -/
theorem det_cauchySubMatrix_mul_prod {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i - y j ≠ 0) :
    (cauchySubMatrix x y).det * (∏ i : Fin n, ∏ j : Fin n, (x i - y j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y i - y j) := by
  have hden : (∏ i : Fin n, ∏ j : Fin n, (x i - y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  rw [det_cauchySubMatrix hxy, div_mul_cancel₀ _ hden]

/-- Nonvanishing criterion for difference-denominator Cauchy matrices. -/
theorem det_cauchySubMatrix_ne_zero_iff {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i - y j ≠ 0) :
    (cauchySubMatrix x y).det ≠ 0 ↔ Function.Injective x ∧ Function.Injective y := by
  rw [cauchySubMatrix_eq_cauchyMatrix,
    det_cauchyMatrix_ne_zero_iff (fun i j ↦ by simpa [sub_eq_add_neg] using hxy i j),
    and_congr_right_iff]
  intro _
  constructor
  · intro h i j hij
    exact h (by simp [hij])
  · intro h i j hij
    exact h (neg_inj.mp hij)

/-- A difference-denominator Cauchy matrix with nonzero denominators and injective node vectors
has nonzero determinant. -/
theorem det_cauchySubMatrix_ne_zero {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i - y j ≠ 0)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (cauchySubMatrix x y).det ≠ 0 :=
  (det_cauchySubMatrix_ne_zero_iff hxy).mpr ⟨hx, hy⟩

/-- Invertibility criterion for difference-denominator Cauchy matrices. -/
theorem isUnit_cauchySubMatrix_iff {n : ℕ} {x y : Fin n → K} (hxy : ∀ i j, x i - y j ≠ 0) :
    IsUnit (cauchySubMatrix x y) ↔ Function.Injective x ∧ Function.Injective y := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_cauchySubMatrix_ne_zero_iff hxy]

end Cauchy

/-! ### 2. Integer-node Vandermonde, shifted Hilbert, and Hilbert matrices -/

section Hilbert

/-- Over any commutative ring `R` and for every `n : ℕ` (including `n = 0`), the Vandermonde
determinant at nodes `0, 1, ..., n - 1` equals `∏ i : Fin n, (i! : R)`. -/
theorem det_vandermonde_natCast {R : Type*} [CommRing R] (n : ℕ) :
    (vandermonde fun i : Fin n ↦ (i : R)).det = ∏ i : Fin n, (i.val.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_vandermonde, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.val_zero, Nat.cast_zero, sub_zero, Fin.prod_Ioi_succ,
      Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    rw [← det_vandermonde, ih, Fin.prod_univ_castSucc, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun m : ℕ ↦ (m : R) + 1) n,
      ← Finset.prod_range_add_one_eq_factorial n]
    push_cast
    rfl

/-- The `n × n` shifted Hilbert matrix over `K` with shift `c : K`, whose `(i, j)`-entry is
`((i : K) + (j : K) + c)⁻¹`. -/
def shiftedHilbertMatrix (K : Type*) [Field K] (c : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ ((i : K) + (j : K) + c)⁻¹

/-- The classical `n × n` Hilbert matrix over `K`, whose `(i, j)`-entry is
`((i : K) + (j : K) + 1)⁻¹`. -/
def hilbertMatrix (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  shiftedHilbertMatrix K 1 n

variable {K : Type*} [Field K]

/-- Definitional unfolding of `Matrix.shiftedHilbertMatrix`. -/
theorem shiftedHilbertMatrix_def (c : K) (n : ℕ) :
    shiftedHilbertMatrix K c n = Matrix.of fun i j : Fin n ↦ ((i : K) + (j : K) + c)⁻¹ := rfl

@[simp, grind =]
theorem shiftedHilbertMatrix_apply (c : K) (n : ℕ) (i j : Fin n) :
    shiftedHilbertMatrix K c n i j = ((i : K) + (j : K) + c)⁻¹ := rfl

@[simp]
theorem shiftedHilbertMatrix_transpose (c : K) (n : ℕ) :
    (shiftedHilbertMatrix K c n)ᵀ = shiftedHilbertMatrix K c n := by
  ext i j
  simp [add_comm]

/-- A shifted Hilbert matrix is a Cauchy matrix with `x i = i + c` and `y j = j`. -/
theorem shiftedHilbertMatrix_eq_cauchyMatrix (c : K) (n : ℕ) :
    shiftedHilbertMatrix K c n =
      cauchyMatrix (fun i : Fin n ↦ (i : K) + c) (fun j : Fin n ↦ (j : K)) := by
  ext i j
  simp [add_right_comm]

/-- Definitional unfolding of `Matrix.hilbertMatrix`. -/
theorem hilbertMatrix_def (n : ℕ) :
    hilbertMatrix K n = Matrix.of fun i j : Fin n ↦ ((i : K) + (j : K) + 1)⁻¹ := rfl

@[simp, grind =]
theorem hilbertMatrix_apply (n : ℕ) (i j : Fin n) :
    hilbertMatrix K n i j = ((i : K) + (j : K) + 1)⁻¹ := rfl

@[simp]
theorem hilbertMatrix_transpose (n : ℕ) :
    (hilbertMatrix K n)ᵀ = hilbertMatrix K n :=
  shiftedHilbertMatrix_transpose 1 n

/-- `hilbertMatrix K n` is `shiftedHilbertMatrix K 1 n`. -/
theorem hilbertMatrix_eq_shiftedHilbertMatrix (n : ℕ) :
    hilbertMatrix K n = shiftedHilbertMatrix K 1 n := rfl

/-- Exact determinant formula for a shifted Hilbert matrix with nonvanishing denominators:
`det (shiftedHilbertMatrix K c n) = (∏ i, (i!)^2) / ∏ i, ∏ j, (i + j + c)`. -/
theorem det_shiftedHilbertMatrix {c : K} {n : ℕ}
    (hc : ∀ i j : Fin n, (i : K) + (j : K) + c ≠ 0) :
    (shiftedHilbertMatrix K c n).det =
      (∏ i : Fin n, (i.val.factorial : K) ^ 2) /
        (∏ i : Fin n, ∏ j : Fin n, ((i : K) + (j : K) + c)) := by
  rw [shiftedHilbertMatrix_eq_cauchyMatrix,
    det_cauchyMatrix (fun i j ↦ by simpa [add_right_comm] using hc i j)]
  congr 1
  · calc
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((j : K) + c) - ((i : K) + c)) * ((j : K) - (i : K)))
          = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j : K) - (i : K)) ^ 2 := by
            refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
            ring
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j : K) - (i : K))) ^ 2 := by
            simp only [Finset.prod_pow]
      _ = (∏ i : Fin n, (i.val.factorial : K)) ^ 2 := by
            rw [← det_vandermonde, det_vandermonde_natCast]
      _ = ∏ i : Fin n, (i.val.factorial : K) ^ 2 := by
            rw [Finset.prod_pow]
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    ring

/-- In characteristic zero, every shifted Hilbert matrix with nonzero denominators is
nonsingular. -/
theorem det_shiftedHilbertMatrix_ne_zero [CharZero K] {c : K} {n : ℕ}
    (hc : ∀ i j : Fin n, (i : K) + (j : K) + c ≠ 0) :
    (shiftedHilbertMatrix K c n).det ≠ 0 := by
  rw [shiftedHilbertMatrix_eq_cauchyMatrix]
  refine det_cauchyMatrix_ne_zero (fun i j ↦ by simpa [add_right_comm] using hc i j) ?_ ?_
  · intro i j hij
    exact Fin.ext (Nat.cast_injective (add_right_cancel hij))
  · intro i j hij
    exact Fin.ext (Nat.cast_injective hij)

/-- In characteristic zero, every shifted Hilbert matrix with nonzero denominators is a unit. -/
theorem isUnit_shiftedHilbertMatrix [CharZero K] {c : K} {n : ℕ}
    (hc : ∀ i j : Fin n, (i : K) + (j : K) + c ≠ 0) :
    IsUnit (shiftedHilbertMatrix K c n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_shiftedHilbertMatrix_ne_zero hc

private theorem factorial_mul_prod_add_succ (a n : ℕ) :
    a.factorial * ∏ j : Fin n, (a + j.val + 1) = (a + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← add_assoc, Nat.factorial_succ]
    ring

/-- Exact factorial product formula for the determinant of the integer-shifted Hilbert matrix
`shiftedHilbertMatrix K (k + 1 : K) n` in characteristic zero. -/
theorem det_shiftedHilbertMatrix_natCast_succ [CharZero K] (k n : ℕ) :
    (shiftedHilbertMatrix K ((k : K) + 1) n).det =
      ∏ i : Fin n,
        ((i.val.factorial : K) ^ 2 * ((k + i.val).factorial : K)) /
          ((k + n + i.val).factorial : K) := by
  have hc : ∀ i j : Fin n, (i : K) + (j : K) + ((k : K) + 1) ≠ 0 := by
    intro i j
    have hpos : 0 < k + i.val + j.val + 1 := Nat.succ_pos _
    have hcast : (i : K) + (j : K) + ((k : K) + 1) = ((k + i.val + j.val + 1 : ℕ) : K) := by
      push_cast
      ring
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [det_shiftedHilbertMatrix hc, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfac_prod :
      ∏ j : Fin n, ((i : K) + (j : K) + ((k : K) + 1)) =
        ((k + n + i.val).factorial : K) / ((k + i.val).factorial : K) := by
    have hki_ne : ((k + i.val).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hki_ne]
    have hnat :
        ((k + i.val).factorial : K) * ∏ j : Fin n, (((k + i.val + j.val + 1 : ℕ) : K)) =
          ((k + i.val + n).factorial : K) := by
      exact_mod_cast factorial_mul_prod_add_succ (k + i.val) n
    have hcomm : k + i.val + n = k + n + i.val := by omega
    rw [hcomm] at hnat
    rw [mul_comm, ← hnat]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hfac_prod, div_div_eq_mul_div]

/-- In characteristic zero, every integer-shifted Hilbert matrix `shiftedHilbertMatrix K (k + 1) n`
has nonzero determinant. -/
theorem det_shiftedHilbertMatrix_natCast_succ_ne_zero [CharZero K] (k n : ℕ) :
    (shiftedHilbertMatrix K ((k : K) + 1) n).det ≠ 0 := by
  refine det_shiftedHilbertMatrix_ne_zero fun i j ↦ ?_
  have hcast : (i : K) + (j : K) + ((k : K) + 1) = ((k + i.val + j.val + 1 : ℕ) : K) := by
    push_cast
    ring
  rw [hcast]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

/-- Exact factorial product formula for the determinant of the `n × n` Hilbert matrix in
characteristic zero: `det (hilbertMatrix K n) = ∏ i : Fin n, (i!)^3 / (n + i)!`. -/
theorem det_hilbertMatrix [CharZero K] (n : ℕ) :
    (hilbertMatrix K n).det =
      ∏ i : Fin n, (i.val.factorial : K) ^ 3 / ((n + i.val).factorial : K) := by
  have h := det_shiftedHilbertMatrix_natCast_succ (K := K) 0 n
  simpa only [hilbertMatrix_eq_shiftedHilbertMatrix, Nat.cast_zero, zero_add, pow_succ] using h

/-- In characteristic zero, every Hilbert matrix `hilbertMatrix K n` has nonzero determinant. -/
theorem det_hilbertMatrix_ne_zero [CharZero K] (n : ℕ) :
    (hilbertMatrix K n).det ≠ 0 := by
  have h := det_shiftedHilbertMatrix_natCast_succ_ne_zero (K := K) 0 n
  simpa only [hilbertMatrix_eq_shiftedHilbertMatrix, Nat.cast_zero, zero_add] using h

/-- In characteristic zero, every Hilbert matrix `hilbertMatrix K n` is invertible. -/
theorem isUnit_hilbertMatrix [CharZero K] (n : ℕ) :
    IsUnit (hilbertMatrix K n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_hilbertMatrix_ne_zero n

end Hilbert

/-! ### 3. Reciprocal factorial Hankel matrices -/

section InvFactorialHankel

/-- The `m × m` reciprocal factorial Hankel matrix over `K` with parameter `k : ℕ`, whose
`(i, j)`-entry is `(((k + i.1 + j.1).factorial : K))⁻¹`. -/
def invFactorialHankel (K : Type*) [Field K] (k m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (((k + i.val + j.val).factorial : K))⁻¹

variable {K : Type*} [Field K]

/-- Definitional unfolding of `Matrix.invFactorialHankel`. -/
theorem invFactorialHankel_def (k m : ℕ) :
    invFactorialHankel K k m =
      Matrix.of fun i j : Fin m ↦ (((k + i.val + j.val).factorial : K))⁻¹ :=
  rfl

@[simp, grind =]
theorem invFactorialHankel_apply (k m : ℕ) (i j : Fin m) :
    invFactorialHankel K k m i j = (((k + i.val + j.val).factorial : K))⁻¹ := rfl

@[simp]
theorem invFactorialHankel_transpose (k m : ℕ) :
    (invFactorialHankel K k m)ᵀ = invFactorialHankel K k m := by
  ext i j
  simp [add_right_comm]

private theorem descFactorial_mul_factorial_sub {a r : ℕ} (hra : r ≤ a) :
    a.descFactorial r * (a - r).factorial = a.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.factorial,
    Nat.choose_mul_factorial_mul_factorial hra]

/-- Exact closed-form determinant of the `m × m` reciprocal factorial Hankel matrix over a field
of characteristic zero, valid for all `k, m : ℕ`:
`det (invFactorialHankel K k m) = (-1)^(m * (m - 1) / 2) * ∏ i : Fin m, i! / (k + (m - 1) + i)!`. -/
theorem det_invFactorialHankel [CharZero K] (k m : ℕ) :
    (invFactorialHankel K k m).det =
      (-1 : K) ^ (m * (m - 1) / 2) *
        ∏ i : Fin m, (i.val.factorial : K) / ((k + (m - 1) + i.val).factorial : K) := by
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    let w : Fin (n + 1) → K := fun i ↦ ((k + n + i.val).factorial : K)
    have hw_ne : (∏ i : Fin (n + 1), w i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j ↦ w i * invFactorialHankel K k (n + 1) i j
    have hM_det : M.det = (∏ i : Fin (n + 1), w i) * (invFactorialHankel K k (n + 1)).det :=
      Matrix.det_mul_column w (invFactorialHankel K k (n + 1))
    have hM_entry : ∀ i j : Fin (n + 1),
        M i j = (descPochhammer K j.rev.val).eval ((k + n + i.val : ℕ) : K) := by
      intro i j
      rw [descPochhammer_eval_eq_descFactorial]
      simp only [M, w, Matrix.of_apply, invFactorialHankel_apply]
      have hj_le : j.rev.val ≤ k + n + i.val := by
        simp only [Fin.val_rev]
        omega
      have hsub : k + n + i.val - j.rev.val = k + i.val + j.val := by
        simp only [Fin.val_rev]
        omega
      have hfac_eq :
          ((k + n + i.val).descFactorial j.rev.val : K) * ((k + i.val + j.val).factorial : K) =
            ((k + n + i.val).factorial : K) := by
        rw [← hsub]
        exact_mod_cast descFactorial_mul_factorial_sub hj_le
      have hden_ne : ((k + i.val + j.val).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (mul_inv_eq_iff_eq_mul₀ hden_ne).mpr hfac_eq.symm
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) K := M.submatrix id Fin.revPerm
    have hP_entry : P = Matrix.of fun i j : Fin (n + 1) ↦
        (descPochhammer K j.val).eval ((k + n + i.val : ℕ) : K) := by
      ext i j
      simp [P, hM_entry i j.rev]
    have hP_det : P.det = ∏ i : Fin (n + 1), (i.val.factorial : K) := by
      rw [hP_entry, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
        (fun i : Fin (n + 1) ↦ ((k + n + i.val : ℕ) : K))
        (fun j : Fin (n + 1) ↦ descPochhammer K j.val)
        (fun j ↦ descPochhammer_natDegree K j.val)
        (fun j ↦ monic_descPochhammer K j.val)]
      have hv : (fun i : Fin (n + 1) ↦ ((k + n + i.val : ℕ) : K)) =
          fun i : Fin (n + 1) ↦ (i : K) + ((k + n : ℕ) : K) := by
        ext i
        push_cast
        ring
      rw [hv, Matrix.det_vandermonde_add, det_vandermonde_natCast]
    have hP_sign : P.det = (-1 : K) ^ ((n + 1) * n / 2) * M.det := by
      have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin (n + 1))) M
      rw [Fin.sign_revPerm, Nat.choose_two_right] at hperm
      simpa [P, Units.val_pow_eq_pow_val] using hperm
    have hM_val :
        M.det = (-1 : K) ^ ((n + 1) * n / 2) * ∏ i : Fin (n + 1), (i.val.factorial : K) := by
      rw [← hP_det, hP_sign, ← mul_assoc, ← mul_pow]
      simp
    rw [Finset.prod_div_distrib, ← mul_div_assoc]
    refine (eq_div_iff hw_ne).mpr ?_
    rw [mul_comm, ← hM_det, hM_val]

/-- In characteristic zero, every reciprocal factorial Hankel matrix has nonzero determinant. -/
theorem det_invFactorialHankel_ne_zero [CharZero K] (k m : ℕ) :
    (invFactorialHankel K k m).det ≠ 0 := by
  rw [det_invFactorialHankel]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero ?_ ?_
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- In characteristic zero, every reciprocal factorial Hankel matrix is invertible. -/
theorem isUnit_invFactorialHankel [CharZero K] (k m : ℕ) :
    IsUnit (invFactorialHankel K k m) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_invFactorialHankel_ne_zero k m

end InvFactorialHankel

/-! ### 4. Low-order evaluations and sharpness witnesses -/

section Witnesses

variable {K : Type*} [Field K]

/-- Explicit `2 × 2` Cauchy determinant formula over any field. -/
theorem det_cauchyMatrix_fin_two {x y : Fin 2 → K} (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      ((x 1 - x 0) * (y 1 - y 0)) /
        ((x 0 + y 0) * (x 0 + y 1) * (x 1 + y 0) * (x 1 + y 1)) := by
  rw [det_cauchyMatrix hxy, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.prod_univ_two]
  have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [hIoi0, hIoi1]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
  ring

/-- Explicit determinant `1 / 12` of the `2 × 2` Hilbert matrix in characteristic zero. -/
theorem det_hilbertMatrix_fin_two [CharZero K] :
    (hilbertMatrix K 2).det = (12 : K)⁻¹ := by
  rw [det_hilbertMatrix, Fin.prod_univ_two]
  norm_num [Nat.factorial]

/-- Concrete rational evaluation `det (hilbertMatrix ℚ 2) = 1 / 12`. -/
theorem det_hilbertMatrix_rat_two : (hilbertMatrix ℚ 2).det = 1 / 12 := by
  simpa [one_div] using det_hilbertMatrix_fin_two (K := ℚ)

/-- Explicit determinant `-1 / 2` of `invFactorialHankel K 0 2` in characteristic zero. -/
theorem det_invFactorialHankel_zero_two [CharZero K] :
    (invFactorialHankel K 0 2).det = -(2 : K)⁻¹ := by
  rw [det_invFactorialHankel, Fin.prod_univ_two]
  norm_num [Nat.factorial]

/-- Explicit determinant `-1 / 12` of `invFactorialHankel K 1 2` in characteristic zero. -/
theorem det_invFactorialHankel_one_two [CharZero K] :
    (invFactorialHankel K 1 2).det = -(12 : K)⁻¹ := by
  rw [det_invFactorialHankel, Fin.prod_univ_two]
  norm_num [Nat.factorial]

/-- Concrete rational evaluation `det (invFactorialHankel ℚ 0 2) = -1 / 2`. -/
theorem det_invFactorialHankel_rat_zero_two : (invFactorialHankel ℚ 0 2).det = -1 / 2 := by
  rw [det_invFactorialHankel_zero_two]
  norm_num

/-- Concrete rational evaluation `det (invFactorialHankel ℚ 1 2) = -1 / 12`. -/
theorem det_invFactorialHankel_rat_one_two : (invFactorialHankel ℚ 1 2).det = -1 / 12 := by
  rw [det_invFactorialHankel_one_two]
  norm_num

/-- Singular witness for `cauchyMatrix` over `ℚ`: constant `x = ![1, 1]` and injective
`y = ![0, 1]` satisfy `∀ i j, x i + y j ≠ 0`, yet `cauchyMatrix x y` has determinant zero and is
not a unit. -/
theorem det_cauchyMatrix_const_rat_two_eq_zero :
    let x : Fin 2 → ℚ := fun _ ↦ 1
    let y : Fin 2 → ℚ := fun j ↦ (j : ℚ)
    (∀ i j, x i + y j ≠ 0) ∧ Function.Injective y ∧ ¬ Function.Injective x ∧
      (cauchyMatrix x y).det = 0 ∧ ¬ IsUnit (cauchyMatrix x y) := by
  dsimp only
  have hxy : ∀ i j : Fin 2, (1 : ℚ) + (j : ℚ) ≠ 0 := by
    intro i j
    fin_cases j <;> norm_num
  have hy : Function.Injective (fun j : Fin 2 ↦ (j : ℚ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have hx : ¬ Function.Injective (fun _ : Fin 2 ↦ (1 : ℚ)) := by
    intro h
    have h01 : (0 : Fin 2) = 1 := h rfl
    exact Fin.zero_ne_one h01
  refine ⟨hxy, hy, hx, det_cauchyMatrix_eq_zero_of_not_injective hx, ?_⟩
  rw [isUnit_cauchyMatrix_iff hxy]
  exact fun h ↦ hx h.1

/-- Sharpness of the nonvanishing-denominator hypothesis in `Matrix.det_cauchyMatrix`: when
`x 0 + y 0 = 0`, Mathlib's totalized `0⁻¹ = 0` gives `cauchyMatrix ![1, 2] ![-1, 0]` determinant
`-1`, whereas the right-hand side of Cauchy's formula divides by `0` and evaluates to `0`. -/
theorem det_cauchyMatrix_pole_rat_two_ne_formula :
    let x : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 2
    let y : Fin 2 → ℚ := fun j ↦ if j = 0 then -1 else 0
    Function.Injective x ∧ Function.Injective y ∧ x 0 + y 0 = 0 ∧
      (cauchyMatrix x y).det ≠
        (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) /
          (∏ i : Fin 2, ∏ j : Fin 2, (x i + y j)) := by
  dsimp only
  have hx : Function.Injective (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hy : Function.Injective (fun j : Fin 2 ↦ if j = 0 then (-1 : ℚ) else 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  refine ⟨hx, hy, by norm_num, ?_⟩
  have hden :
      (∏ i : Fin 2, ∏ j : Fin 2,
        ((if i = 0 then (1 : ℚ) else 2) + (if j = 0 then -1 else 0))) = 0 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num
  rw [hden, div_zero, Matrix.det_fin_two]
  norm_num [cauchyMatrix_apply]

end Witnesses

end Matrix
