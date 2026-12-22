/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The Calogero-Perelomov Cotangent Matrix and Its Spectrum

This module defines the `n × n` Hermitian cotangent matrix introduced by Calogero and Perelomov
(F. Calogero and A. M. Perelomov, "Some Diophantine relations involving circular functions of
rational angles", *Linear Algebra and its Applications* **25** (1979), 91-94), together with its
explicit integer eigenvalues `2(i + 1) - n - 1` and orthonormal Fourier eigenvectors. It proves
that the matrix is Hermitian, establishes its complete spectral decomposition and characteristic
polynomial factorization, and computes its closed-form determinant `(-1)^(n/2) ((n - 1)‼)^2` for
even `n > 0`.

## Main declarations

- `Matrix.calogeroPerelomovMat`: the `n × n` complex matrix with zero diagonal and off-diagonal
  entries `1 + i cot((j - k) π / n)`.
- `Matrix.calogeroPerelomovEigval`: the `i`-th eigenvalue `2(i + 1) - n - 1` (for `i : Fin n`).
- `Matrix.calogeroPerelomovEigvec`: the `i`-th unit eigenvector with `j`-th coordinate
  `exp(-2πi (i + 1)(j + 1) / n) / √n`.
- `Matrix.calogeroPerelomovBasis`: the orthonormal eigenbasis of `EuclideanSpace ℂ (Fin n)`
  for `0 < n`.
- `Matrix.sin_sub_mul_pi_div_ne_zero` and `Matrix.calogeroPerelomovMat_apply_ne_eq_two_div`:
  non-vanishing of denominators and root-of-unity representation `2 / (1 - ζ₀^(j - k))`.
- `Matrix.isHermitian_calogeroPerelomovMat`: Hermiticity of `calogeroPerelomovMat n`.
- `Matrix.orthonormal_calogeroPerelomovEigvec` and `Matrix.norm_calogeroPerelomovEigvec`:
  orthonormality of the Fourier eigenvectors.
- `Matrix.calogeroPerelomovMat_mulVec_eigvec`, `Matrix.charpoly_calogeroPerelomovMat`, and
  `Matrix.calogero_perelomov_theorem`: eigenvector equation, characteristic polynomial
  factorization, and bundled spectral theorem.
- `Matrix.det_calogeroPerelomovMat_even`: determinant formula for even `n > 0`.
- `Matrix.calogero_perelomov_fin2_witness`: concrete non-vacuity witness for `n = 2`.

## References

* Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei, *The eigenvectors-eigenvalues identity and Sun's
  conjectures on determinants and permanents*, arXiv:2206.02592 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace Matrix

open scoped BigOperators Matrix Nat Polynomial

/-- The `n × n` Calogero-Perelomov off-diagonal Hermitian cotangent matrix with entries
`(1 - δ_jk)(1 + i cot((j - k) π / n))`. -/
noncomputable def calogeroPerelomovMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (j k : Fin n) ↦
    if j = k then 0 else 1 + Complex.I * Complex.cot (((j : ℤ) - (k : ℤ)) * Real.pi / n)

/-- Definitional unfolding of `calogeroPerelomovMat`. -/
theorem calogeroPerelomovMat_def (n : ℕ) :
    calogeroPerelomovMat n =
      Matrix.of fun (j k : Fin n) ↦
        if j = k then 0 else 1 + Complex.I * Complex.cot (((j : ℤ) - (k : ℤ)) * Real.pi / n) := by
  rfl

/-- Diagonal entries of `calogeroPerelomovMat n` vanish. -/
@[simp]
theorem calogeroPerelomovMat_apply_self (n : ℕ) (j : Fin n) :
    calogeroPerelomovMat n j j = 0 := by
  simp [calogeroPerelomovMat_def]

/-- Off-diagonal `(j, k)` entries of `calogeroPerelomovMat n` equal
`1 + i cot((j - k) π / n)`. -/
@[simp]
theorem calogeroPerelomovMat_apply_ne (n : ℕ) {j k : Fin n} (hjk : j ≠ k) :
    calogeroPerelomovMat n j k =
      1 + Complex.I * Complex.cot (((j : ℤ) - (k : ℤ)) * Real.pi / n) := by
  simp [calogeroPerelomovMat_def, hjk]

/-- The `i`-th Calogero-Perelomov eigenvalue `2(i + 1) - n - 1` (indexing `i : Fin n` from `0`). -/
def calogeroPerelomovEigval (n : ℕ) (i : Fin n) : ℝ :=
  2 * ((i : ℕ) + 1 : ℝ) - n - 1

/-- Definitional unfolding of `calogeroPerelomovEigval`. -/
theorem calogeroPerelomovEigval_def (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigval n i = 2 * ((i : ℕ) + 1 : ℝ) - n - 1 := by
  rfl

/-- Evaluation of `calogeroPerelomovEigval n i` as `2(i + 1) - n - 1`. -/
@[simp]
theorem calogeroPerelomovEigval_apply (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigval n i = 2 * ((i : ℕ) + 1 : ℝ) - n - 1 := by
  rfl

/-- Each eigenvalue `calogeroPerelomovEigval n i` equals the integer `2(i + 1) - n - 1` cast to
`ℝ`. -/
theorem calogeroPerelomovEigval_eq_intCast (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigval n i = ((2 * ((i : ℕ) + 1 : ℤ) - (n : ℤ) - 1 : ℤ) : ℝ) := by
  rw [calogeroPerelomovEigval_apply]; push_cast; ring

/-- The `i`-th Calogero-Perelomov unit eigenvector with `j`-th component
`exp(-2πi (i + 1)(j + 1) / n) / √n`. -/
noncomputable def calogeroPerelomovEigvec (n : ℕ) (i : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun (j : Fin n) ↦
    Complex.exp (-2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) /
      Real.sqrt n

/-- Definitional unfolding of `calogeroPerelomovEigvec`. -/
theorem calogeroPerelomovEigvec_def (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigvec n i =
      WithLp.toLp 2 fun (j : Fin n) ↦
        Complex.exp (-2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) /
          Real.sqrt n := by
  rfl

/-- Coordinate evaluation of `calogeroPerelomovEigvec n i` at index `j : Fin n`. -/
@[simp]
theorem calogeroPerelomovEigvec_apply (n : ℕ) (i j : Fin n) :
    ⇑(calogeroPerelomovEigvec n i) j =
      Complex.exp (-2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) /
        Real.sqrt n := by
  rw [calogeroPerelomovEigvec_def]

private noncomputable def stdRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

private lemma stdRoot_isPrimitiveRoot {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (stdRoot n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

private lemma stdRoot_ne_zero (n : ℕ) : stdRoot n ≠ 0 :=
  Complex.exp_ne_zero _

private lemma stdRoot_zpow_ne_one {n : ℕ} (hn : 0 < n) {d : ℤ} (hd0 : d ≠ 0) (hdlt : |d| < n) :
    stdRoot n ^ d ≠ 1 := by
  intro h1
  obtain ⟨q, hq⟩ := ((stdRoot_isPrimitiveRoot hn).zpow_eq_one_iff_dvd d).mp h1
  have hqn : q ≠ 0 := fun hq0 ↦ hd0 (by simp [hq, hq0])
  have hle : (n : ℤ) ≤ |d| := by
    rw [hq, abs_mul, abs_of_pos (Int.natCast_pos.mpr hn)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg n) (Int.one_le_abs hqn)
  exact absurd hdlt (not_lt.mpr hle)

private lemma one_sub_stdRoot_zpow_ne_zero {n : ℕ} (hn : 0 < n) {j k : Fin n} (hjk : j ≠ k) :
    1 - stdRoot n ^ ((j : ℤ) - (k : ℤ)) ≠ 0 := by
  refine sub_ne_zero.mpr (Ne.symm (stdRoot_zpow_ne_one hn (fun h0 ↦ hjk (Fin.ext (by omega))) ?_))
  have hj := j.isLt; have hk := k.isLt; exact abs_lt.mpr ⟨by omega, by omega⟩

private lemma star_stdRoot {n : ℕ} : star (stdRoot n) = (stdRoot n)⁻¹ := by
  rw [stdRoot, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

private lemma stdRoot_zpow_modEq {n : ℕ} (hn : 0 < n) {a b : ℤ} (hab : a ≡ b [ZMOD n]) :
    stdRoot n ^ a = stdRoot n ^ b := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hab
  rw [show b = a + (n : ℤ) * q by omega, zpow_add₀ (stdRoot_ne_zero n), _root_.zpow_mul,
    zpow_natCast, (stdRoot_isPrimitiveRoot hn).pow_eq_one, _root_.one_zpow, mul_one]

private lemma real_sin_sub_mul_pi_div_pos {n : ℕ} (hn : 0 < n) {a b : Fin n} (hab : b.val < a.val) :
    0 < Real.sin (((a : ℝ) - (b : ℝ)) * Real.pi / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff_pos : (0 : ℝ) < (a : ℝ) - (b : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hdiff_lt : (a : ℝ) - (b : ℝ) < n := sub_lt_iff_lt_add.mpr
    (lt_of_lt_of_le (Nat.cast_lt.mpr a.isLt) (le_add_of_nonneg_right b.val.cast_nonneg))
  refine Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos hdiff_pos Real.pi_pos) hnR) ((div_lt_iff₀ hnR).mpr ?_)
  simpa [mul_comm] using mul_lt_mul_of_pos_right hdiff_lt Real.pi_pos

/-- For `0 < n` and distinct indices `j ≠ k` in `Fin n`, `sin (((j - k) * π) / n)` is nonzero,
so `cot (((j - k) * π) / n)` in the off-diagonal entries of `calogeroPerelomovMat n` is never
evaluated at a pole. -/
theorem sin_sub_mul_pi_div_ne_zero {n : ℕ} (hn : 0 < n) {j k : Fin n} (hjk : j ≠ k) :
    Complex.sin (((j : ℤ) - (k : ℤ)) * Real.pi / n) ≠ 0 := by
  rw [show (((j : ℤ) - (k : ℤ)) * Real.pi / n : ℂ) =
      ((((j : ℝ) - (k : ℝ)) * Real.pi / n : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
  rcases lt_trichotomy j.val k.val with hlt | heq | hgt
  · rw [show ((j : ℝ) - (k : ℝ)) * Real.pi / n = -(((k : ℝ) - (j : ℝ)) * Real.pi / n) by ring,
      Real.sin_neg, neg_ne_zero]
    exact (real_sin_sub_mul_pi_div_pos hn hlt).ne'
  · exact absurd (Fin.ext heq) hjk
  · exact (real_sin_sub_mul_pi_div_pos hn hgt).ne'

/-- Off-diagonal entries of `calogeroPerelomovMat n` equal `2 / (1 - ζ₀ ^ (j - k))`, where
`ζ₀ = exp (2πi / n)`. -/
theorem calogeroPerelomovMat_apply_ne_eq_two_div {n : ℕ} (hn : 0 < n) {j k : Fin n}
    (hjk : j ≠ k) :
    calogeroPerelomovMat n j k =
      2 / (1 - (Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((j : ℤ) - (k : ℤ))) := by
  have hsub : 1 - stdRoot n ^ ((j : ℤ) - (k : ℤ)) ≠ 0 := one_sub_stdRoot_zpow_ne_zero hn hjk
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ)) / (n : ℂ))) =
      stdRoot n ^ ((j : ℤ) - (k : ℤ)) := by
    rw [show (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ)) / (n : ℂ))) =
        ((((j : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) by push_cast; ring,
      Complex.exp_intCast_mul ((j : ℤ) - (k : ℤ)) (2 * Real.pi * Complex.I / (n : ℂ))]
    rfl
  rw [calogeroPerelomovMat_apply_ne n hjk,
    show (((j : ℤ) - (k : ℤ)) * Real.pi / n : ℂ) = Real.pi * (((j : ℤ) - (k : ℤ)) / n) by ring,
    Complex.cot_pi_eq_exp_ratio, hexp]
  change 1 + Complex.I * ((stdRoot n ^ ((j : ℤ) - (k : ℤ)) + 1) /
      (Complex.I * (1 - stdRoot n ^ ((j : ℤ) - (k : ℤ))))) =
    2 / (1 - stdRoot n ^ ((j : ℤ) - (k : ℤ)))
  field_simp [Complex.I_ne_zero, hsub]; ring

/-- The Calogero-Perelomov matrix `calogeroPerelomovMat n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_calogeroPerelomovMat (n : ℕ) : (calogeroPerelomovMat n).IsHermitian := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact Fin.elim0 j
  · ext j k
    change star (calogeroPerelomovMat n k j) = calogeroPerelomovMat n j k
    by_cases hjk : j = k
    · subst hjk; simp [calogeroPerelomovMat_apply_self]
    · rw [calogeroPerelomovMat_apply_ne_eq_two_div hn (Ne.symm hjk),
        calogeroPerelomovMat_apply_ne_eq_two_div hn hjk]
      change star (2 / (1 - stdRoot n ^ ((k : ℤ) - (j : ℤ)))) =
        2 / (1 - stdRoot n ^ ((j : ℤ) - (k : ℤ)))
      rw [Complex.star_def, map_div₀, map_ofNat, map_sub, map_one, map_zpow₀,
        ← Complex.star_def, star_stdRoot, _root_.inv_zpow, ← _root_.zpow_neg, neg_sub]

/-- Every component of `calogeroPerelomovEigvec n i` has squared norm `n⁻¹` for `0 < n`. -/
theorem calogeroPerelomovEigvec_norm_sq {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ‖⇑(calogeroPerelomovEigvec n i) j‖ ^ 2 = (n : ℝ)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [calogeroPerelomovEigvec_apply, norm_div,
    show ‖Complex.exp (-2 * Real.pi * Complex.I *
        (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n)‖ = 1 by
      rw [show (-2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) =
          (((-2 * Real.pi * (((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ)) / n : ℝ) : ℂ) *
            Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I],
    Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), one_div]

/-- The vectors `calogeroPerelomovEigvec n` form an orthonormal family in
`EuclideanSpace ℂ (Fin n)` for `0 < n`. -/
theorem orthonormal_calogeroPerelomovEigvec {n : ℕ} (hn : 0 < n) :
    Orthonormal ℂ (calogeroPerelomovEigvec n) := by
  rw [orthonormal_iff_ite]
  intro i i'
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hterm : ∀ j : Fin n,
        ⇑(calogeroPerelomovEigvec n i) j * star (⇑(calogeroPerelomovEigvec n i) j) = (n : ℂ)⁻¹ :=
      fun j ↦ by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          calogeroPerelomovEigvec_norm_sq hn i j, Complex.ofReal_inv, Complex.ofReal_natCast]
    refine (Finset.sum_congr rfl fun j _ ↦ hterm j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  · simp only [hii', ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    let ξ : ℂ := stdRoot n ^ ((i : ℤ) - (i' : ℤ))
    have hξ_ne : ξ ≠ 1 := by
      refine stdRoot_zpow_ne_one hn (fun h0 ↦ hii' (Fin.ext (by omega))) ?_
      have hi := i.isLt; have hi' := i'.isLt; exact abs_lt.mpr ⟨by omega, by omega⟩
    have hξ_pow : ξ ^ n = 1 := by
      dsimp [ξ]; rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        (stdRoot_isPrimitiveRoot hn).pow_eq_one, _root_.one_zpow]
    have hterm : ∀ j : Fin n,
        ⇑(calogeroPerelomovEigvec n i') j * star (⇑(calogeroPerelomovEigvec n i) j) =
          (ξ / (n : ℂ)) * ξ ^ (j : ℕ) := fun j ↦ by
      rw [calogeroPerelomovEigvec_apply, calogeroPerelomovEigvec_apply, Complex.star_def,
        map_div₀, Complex.conj_ofReal, ← Complex.exp_conj,
        show (starRingEnd ℂ) (-2 * Real.pi * Complex.I *
              (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) =
            2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n by
          simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_add, Complex.conj_natCast, map_one]; ring,
        div_mul_div_comm, ← Complex.exp_add, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
      have hexp_ξ : Complex.exp (-2 * Real.pi * Complex.I *
            (((i' : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n +
            2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) =
          ξ * ξ ^ (j : ℕ) := by
        dsimp [ξ]
        rw [← zpow_natCast (stdRoot n ^ ((i : ℤ) - (i' : ℤ))),
          ← zpow_one_add₀ (zpow_ne_zero _ (stdRoot_ne_zero n)), ← _root_.zpow_mul,
          show stdRoot n ^ (((i : ℤ) - (i' : ℤ)) * (1 + (j : ℕ) : ℤ)) =
            Complex.exp (((((i : ℤ) - (i' : ℤ)) * (1 + (j : ℕ) : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I / n)) from by rw [Complex.exp_intCast_mul]; rfl]
        congr 1; push_cast; ring
      rw [hexp_ξ]; ring
    refine (Finset.sum_congr rfl fun j _ ↦ hterm j).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ξ ^ k)]
    have hgeom : ∑ k ∈ Finset.range n, ξ ^ k = 0 :=
      eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hξ_ne)
        (by rw [geom_sum_mul, hξ_pow, sub_self])
    rw [hgeom, mul_zero]

/-- Each eigenvector `calogeroPerelomovEigvec n i` has Euclidean norm `1` for `0 < n`. -/
theorem norm_calogeroPerelomovEigvec {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ‖calogeroPerelomovEigvec n i‖ = 1 :=
  (orthonormal_calogeroPerelomovEigvec hn).1 i

/-- The orthonormal eigenbasis of `calogeroPerelomovMat n` in `EuclideanSpace ℂ (Fin n)` for
`0 < n`. -/
noncomputable def calogeroPerelomovBasis {n : ℕ} (hn : 0 < n) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  OrthonormalBasis.mk (orthonormal_calogeroPerelomovEigvec hn)
    ((orthonormal_calogeroPerelomovEigvec hn).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp)).ge

/-- Definitional unfolding of `calogeroPerelomovBasis`. -/
theorem calogeroPerelomovBasis_def {n : ℕ} (hn : 0 < n) :
    calogeroPerelomovBasis hn =
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      OrthonormalBasis.mk (orthonormal_calogeroPerelomovEigvec hn)
        ((orthonormal_calogeroPerelomovEigvec hn).linearIndependent.span_eq_top_of_card_eq_finrank
          (by simp)).ge := by
  rfl

/-- Applying `calogeroPerelomovBasis hn` to `i : Fin n` yields `calogeroPerelomovEigvec n i`. -/
@[simp]
theorem calogeroPerelomovBasis_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    calogeroPerelomovBasis hn i = calogeroPerelomovEigvec n i := by
  rw [calogeroPerelomovBasis_def, OrthonormalBasis.coe_mk]

private lemma calogeroPerelomov_cot_sum {n : ℕ} (hn : 0 < n) (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    2 * ∑ m ∈ Finset.Ico 1 n, stdRoot n ^ (r * m) / (1 - stdRoot n ^ m) =
      2 * (r : ℂ) - n - 1 := by
  let S : ℕ → ℂ := fun t ↦ ∑ m ∈ Finset.Ico 1 n, stdRoot n ^ (t * m) / (1 - stdRoot n ^ m)
  have hden : ∀ m ∈ Finset.Ico 1 n, 1 - stdRoot n ^ m ≠ 0 := fun m hm ↦ by
    rw [Finset.mem_Ico] at hm
    exact sub_ne_zero.mpr fun h1 ↦ Nat.not_dvd_of_pos_of_lt hm.1 hm.2
      (((stdRoot_isPrimitiveRoot hn).pow_eq_one_iff_dvd m).mp h1.symm)
  have hS0 : 2 * S 0 = (n : ℂ) - 1 := by
    have hrev : S 0 = ∑ m ∈ Finset.Ico 1 n, 1 / (1 - stdRoot n ^ (n - m)) := by
      refine Finset.sum_nbij' (fun m ↦ n - m) (fun m ↦ n - m)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega) fun m hm ↦ by
          rw [Finset.mem_Ico] at hm; simp only [zero_mul, pow_zero, show n - (n - m) = m by omega]
    have hpair : ∀ m ∈ Finset.Ico 1 n,
        1 / (1 - stdRoot n ^ m) + 1 / (1 - stdRoot n ^ (n - m)) = 1 := fun m hm ↦ by
      have hm_lt : m < n := (Finset.mem_Ico.mp hm).2
      let z : ℂ := stdRoot n ^ m
      have hz : z ≠ 0 := pow_ne_zero m (stdRoot_ne_zero n)
      have hpow_nm : stdRoot n ^ (n - m) = z⁻¹ := eq_inv_of_mul_eq_one_left <| by
        dsimp [z]
        rw [← pow_add, Nat.sub_add_cancel hm_lt.le, (stdRoot_isPrimitiveRoot hn).pow_eq_one]
      rw [hpow_nm, show 1 - z⁻¹ = -(1 - z) / z from by field_simp [hz]; ring]
      have h1z : 1 - z ≠ 0 := hden m hm
      change 1 / (1 - z) + 1 / (-(1 - z) / z) = 1
      rw [one_div_div, div_neg, one_div]; field_simp [h1z]; ring
    calc 2 * S 0 = S 0 + S 0 := two_mul _
      _ = ∑ m ∈ Finset.Ico 1 n, 1 / (1 - stdRoot n ^ m) +
            ∑ m ∈ Finset.Ico 1 n, 1 / (1 - stdRoot n ^ (n - m)) := by
          conv_lhs => lhs; dsimp [S]; simp only [zero_mul, pow_zero]
          rw [hrev]
      _ = ∑ m ∈ Finset.Ico 1 n, (1 / (1 - stdRoot n ^ m) + 1 / (1 - stdRoot n ^ (n - m))) :=
          (Finset.sum_add_distrib).symm
      _ = (n : ℂ) - 1 := by
          rw [Finset.sum_congr rfl hpair, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul, mul_one, Nat.cast_sub hn]; simp
  have hdiff : ∀ t : ℕ, S t - S (t + 1) = ∑ m ∈ Finset.Ico 1 n, stdRoot n ^ (t * m) := fun t ↦ by
    dsimp [S]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [show (t + 1) * m = t * m + m by ring, pow_add]; field_simp [hden m hm]
  have hS1 : 2 * S 1 = 2 * (1 : ℂ) - n - 1 := by
    have hd0 : S 0 - S 1 = (n : ℂ) - 1 := by
      rw [hdiff 0]; simp only [zero_mul, pow_zero, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, mul_one, Nat.cast_sub hn]; simp
    linear_combination hS0 - 2 * hd0
  have hstep : ∀ t : ℕ, 1 ≤ t → t < n → 2 * S (t + 1) = 2 * S t + 2 := fun t ht1 htn ↦ by
    have hξ_ne : stdRoot n ^ t ≠ 1 := fun h1 ↦ Nat.not_dvd_of_pos_of_lt ht1 htn
      (((stdRoot_isPrimitiveRoot hn).pow_eq_one_iff_dvd t).mp h1)
    have hgeom_full : ∑ m ∈ Finset.range n, (stdRoot n ^ t) ^ m = 0 :=
      eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hξ_ne) <| by
        rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul,
          (stdRoot_isPrimitiveRoot hn).pow_eq_one, one_pow, sub_self]
    have hsplit : ∑ m ∈ Finset.range n, (stdRoot n ^ t) ^ m =
        (stdRoot n ^ t) ^ 0 + ∑ m ∈ Finset.Ico 1 n, (stdRoot n ^ t) ^ m := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
    rw [hgeom_full, pow_zero] at hsplit
    have hgeom_ico : ∑ m ∈ Finset.Ico 1 n, stdRoot n ^ (t * m) = -1 := by
      rw [Finset.sum_congr rfl fun m _ ↦ pow_mul (stdRoot n) t m]; linear_combination -hsplit
    linear_combination -2 * ((hdiff t).trans hgeom_ico)
  induction r with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hr1 with hteq | htgt
    · rw [← hteq]; simpa [S] using hS1
    · rw [hstep t (by omega) (by omega), ih (by omega) (by omega)]; push_cast; ring

/-- For `0 < n` and `i : Fin n`, `calogeroPerelomovEigvec n i` is an eigenvector of
`calogeroPerelomovMat n` with eigenvalue `calogeroPerelomovEigval n i = 2(i + 1) - n - 1`. -/
theorem calogeroPerelomovMat_mulVec_eigvec {n : ℕ} (hn : 0 < n) (i : Fin n) :
    calogeroPerelomovMat n *ᵥ ⇑(calogeroPerelomovEigvec n i) =
      (calogeroPerelomovEigval n i : ℂ) • ⇑(calogeroPerelomovEigvec n i) := by
  ext j
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    calogeroPerelomovEigval_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    calogeroPerelomovMat_apply_self, zero_mul, zero_add]
  have hterm : ∀ k ∈ Finset.univ.erase j,
      calogeroPerelomovMat n j k * ⇑(calogeroPerelomovEigvec n i) k =
        2 * ⇑(calogeroPerelomovEigvec n i) j *
          (stdRoot n ^ (((i : ℤ) + 1) * ((j : ℤ) - (k : ℤ))) /
            (1 - stdRoot n ^ ((j : ℤ) - (k : ℤ)))) := fun k hk ↦ by
    rw [calogeroPerelomovMat_apply_ne_eq_two_div hn (Finset.mem_erase.mp hk).1.symm]
    have hvec : ⇑(calogeroPerelomovEigvec n i) k = ⇑(calogeroPerelomovEigvec n i) j *
          stdRoot n ^ (((i : ℤ) + 1) * ((j : ℤ) - (k : ℤ))) := by
      rw [calogeroPerelomovEigvec_apply, calogeroPerelomovEigvec_apply]
      have hpow_z : stdRoot n ^ (((i : ℤ) + 1) * ((j : ℤ) - (k : ℤ))) =
          Complex.exp (((((i : ℤ) + 1) * ((j : ℤ) - (k : ℤ)) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I / n)) := by rw [Complex.exp_intCast_mul]; rfl
      rw [div_mul_eq_mul_div, hpow_z, ← Complex.exp_add]; congr 2; push_cast; ring
    change (2 / (1 - stdRoot n ^ ((j : ℤ) - (k : ℤ)))) * ⇑(calogeroPerelomovEigvec n i) k = _
    rw [hvec]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreindex :
      ∑ k ∈ Finset.univ.erase j,
          stdRoot n ^ (((i : ℤ) + 1) * ((j : ℤ) - (k : ℤ))) /
            (1 - stdRoot n ^ ((j : ℤ) - (k : ℤ))) =
        ∑ m ∈ Finset.Ico 1 n, stdRoot n ^ ((i.val + 1) * m) / (1 - stdRoot n ^ m) := by
    let f : Fin n → ℕ := fun k ↦ if k.val ≤ j.val then j.val - k.val else n + j.val - k.val
    let g : ℕ → Fin n := fun m ↦
      ⟨(if m ≤ j.val then j.val - m else n + j.val - m) % n, Nat.mod_lt _ hn⟩
    refine Finset.sum_nbij' f g ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hne : k.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      rw [Finset.mem_Ico]; dsimp [f]; split_ifs <;> omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
      have hlt : (if m ≤ j.val then j.val - m else n + j.val - m) < n := by split_ifs <;> omega
      have hval : (g m).val = j.val := congrArg Fin.val hEq
      dsimp [g] at hval; rw [Nat.mod_eq_of_lt hlt] at hval; split_ifs at hval <;> omega
    · intro k _; apply Fin.ext
      rw [show (g (f k)).val = if f k ≤ j.val then j.val - f k else n + j.val - f k from
        Nat.mod_eq_of_lt (by dsimp [f]; split_ifs <;> omega)]
      dsimp [f]; split_ifs <;> omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      dsimp [f]; rw [show (g m).val = if m ≤ j.val then j.val - m else n + j.val - m from
        Nat.mod_eq_of_lt (by split_ifs <;> omega)]
      split_ifs <;> omega
    · intro k _
      have hmod : ((f k : ℕ) : ℤ) ≡ (j : ℤ) - (k : ℤ) [ZMOD n] := by
        dsimp [f]; split_ifs with hle
        · rw [show ((j.val - k.val : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) by omega]
        · rw [show ((n + j.val - k.val : ℕ) : ℤ) = (n : ℤ) + ((j : ℤ) - (k : ℤ)) by omega]
          exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      rw [← zpow_natCast (stdRoot n) (f k), ← zpow_natCast (stdRoot n) ((i.val + 1) * f k),
        ← stdRoot_zpow_modEq hn hmod,
        show (((i.val + 1) * f k : ℕ) : ℤ) = ((i : ℤ) + 1) * (f k : ℕ) by push_cast; ring,
        ← stdRoot_zpow_modEq hn (hmod.mul_left ((i : ℤ) + 1))]
  rw [hreindex, mul_assoc, mul_comm (⇑(calogeroPerelomovEigvec n i) j), ← mul_assoc,
    calogeroPerelomov_cot_sum hn (i.val + 1) (Nat.succ_pos _) i.isLt]
  push_cast; ring

private lemma calogeroPerelomovMat_eq_unitary_mul_diagonal {n : ℕ} (hn : 0 < n) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      calogeroPerelomovMat n =
        U * (Matrix.diagonal fun k ↦ (calogeroPerelomovEigval n k : ℂ)) * Uᴴ := by
  classical
  let v := calogeroPerelomovBasis hn
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix v.toBasis
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary v
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hUentry : ∀ r k : Fin n, U r k = ⇑(calogeroPerelomovEigvec n k) r := fun r k ↦ by
    simp only [U, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    rw [← calogeroPerelomovBasis_apply hn k]; rfl
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k ↦ (calogeroPerelomovEigval n k : ℂ)
  have hAU : calogeroPerelomovMat n * U = U * D := by
    ext r k; dsimp [D]; rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hL : ∑ x : Fin n, calogeroPerelomovMat n r x * U x k =
        (calogeroPerelomovMat n *ᵥ ⇑(calogeroPerelomovEigvec n k)) r :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hUentry x k]
    rw [hL, calogeroPerelomovMat_mulVec_eigvec hn k, Pi.smul_apply, smul_eq_mul, ← hUentry r k,
      mul_comm]
  refine ⟨U, hU1, hU2, ?_⟩
  rw [← mul_one (calogeroPerelomovMat n), ← hU1, ← Matrix.mul_assoc, hAU]

/-- The determinant of `calogeroPerelomovMat n` for even `n > 0` equals
`(-1) ^ (n / 2) * ((n - 1)‼) ^ 2`. -/
theorem det_calogeroPerelomovMat_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (calogeroPerelomovMat n).det = (-1 : ℂ) ^ (n / 2) * (((n - 1)‼ : ℕ) : ℂ) ^ 2 := by
  obtain ⟨U, hU1, _, hAeq⟩ := calogeroPerelomovMat_eq_unitary_mul_diagonal hn
  have hdet_prod :
      (calogeroPerelomovMat n).det = ∏ i : Fin n, (calogeroPerelomovEigval n i : ℂ) := by
    rw [hAeq, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (Matrix.diagonal _).det,
      ← mul_assoc, ← Matrix.det_mul, hU1, Matrix.det_one, one_mul, Matrix.det_diagonal]
  rw [hdet_prod]
  obtain ⟨m, hm⟩ := heven
  have hm_eq : m = n / 2 := by omega
  subst hm_eq
  let q := n / 2
  have hq : 0 < q := by omega
  let f : Fin (q + q) → ℂ := fun i ↦ (calogeroPerelomovEigval n ⟨i.val, by omega⟩ : ℂ)
  rw [Fintype.prod_equiv (finCongr (by omega : n = q + q)) _ f (fun i ↦ by simp [f]),
    Fin.prod_univ_add]
  have hn2 : (n : ℂ) = 2 * (q : ℂ) := by exact_mod_cast (by omega : n = 2 * q)
  have hright : ∏ i : Fin q, f (Fin.natAdd q i) = ∏ i : Fin q, ((2 * i.val + 1 : ℕ) : ℂ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [f, Fin.val_natAdd, calogeroPerelomovEigval_apply]; push_cast; rw [hn2]; ring
  have hleft : ∏ i : Fin q, f (Fin.castAdd q i) =
      (-1 : ℂ) ^ q * ∏ i : Fin q, ((2 * i.val + 1 : ℕ) : ℂ) := by
    have hneg : ∏ i : Fin q, f (Fin.castAdd q i) =
        ∏ i : Fin q, (-((2 * (q - (i.val + 1)) + 1 : ℕ) : ℂ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [f, Fin.val_castAdd, calogeroPerelomovEigval_apply]; push_cast
      have hqsub : (2 : ℂ) * ((q - (i.val + 1) : ℕ) : ℂ) + 2 * (i.val : ℂ) + 2 = 2 * (q : ℂ) := by
        exact_mod_cast (by omega : 2 * (q - (i.val + 1)) + 2 * i.val + 2 = 2 * q)
      rw [hn2]; linear_combination hqsub
    rw [hneg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    exact congrArg _ (Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by simp [Fin.val_rev])
  have hodd_df : ∏ i : Fin q, ((2 * i.val + 1 : ℕ) : ℂ) = (((n - 1)‼ : ℕ) : ℂ) := by
    exact_mod_cast (show ∏ i : Fin q, (2 * i.val + 1) = (n - 1)‼ by
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ 2 * k + 1), show q = (q - 1) + 1 by omega,
        Finset.prod_range_succ']
      simp only [Nat.mul_zero, Nat.zero_add, mul_one]
      rw [← Nat.doubleFactorial_eq_prod_odd, show n - 1 = 2 * (q - 1) + 1 by omega])
  rw [hleft, hright, hodd_df]; ring

/-- The characteristic polynomial of `calogeroPerelomovMat n` splits into linear factors over the
eigenvalues `calogeroPerelomovEigval n i = 2(i + 1) - n - 1`. -/
theorem charpoly_calogeroPerelomovMat (n : ℕ) :
    (calogeroPerelomovMat n).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (calogeroPerelomovEigval n i : ℂ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Matrix.charpoly_isEmpty, Fin.prod_univ_zero]
  · obtain ⟨U, hU1, hU2, hAeq⟩ := calogeroPerelomovMat_eq_unitary_mul_diagonal hn
    let D : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal fun k ↦ (calogeroPerelomovEigval n k : ℂ)
    let P : Matrix (Fin n) (Fin n) ℂ[X] := U.map Polynomial.C
    let Q : Matrix (Fin n) (Fin n) ℂ[X] := Uᴴ.map Polynomial.C
    have hPQ : P * Q = 1 := by
      dsimp [P, Q]
      rw [← Matrix.map_mul, hU1, Matrix.map_one _ (map_zero _) (map_one _)]
    have hAU : calogeroPerelomovMat n * U = U * D := by
      rw [hAeq, Matrix.mul_assoc, hU2, Matrix.mul_one]
    have hchar : (calogeroPerelomovMat n).charmatrix = P * D.charmatrix * Q := by
      calc (calogeroPerelomovMat n).charmatrix
          = (calogeroPerelomovMat n).charmatrix * (P * Q) := by rw [hPQ, mul_one]
        _ = ((calogeroPerelomovMat n).charmatrix * P) * Q := (Matrix.mul_assoc _ _ _).symm
        _ = (P * D.charmatrix) * Q := by rw [Matrix.charmatrix_mul_map_C_of_mul_eq_mul hAU]
        _ = P * D.charmatrix * Q := rfl
    rw [Matrix.charpoly, hchar, Matrix.det_mul, Matrix.det_mul, mul_assoc,
      mul_comm D.charmatrix.det, ← mul_assoc, ← Matrix.det_mul, hPQ, Matrix.det_one, one_mul,
      ← Matrix.charpoly, Matrix.charpoly_diagonal]

/-- The Calogero-Perelomov spectral theorem: for every `n : ℕ`, `calogeroPerelomovMat n` is
Hermitian with integer eigenvalues `2(i + 1) - n - 1`, orthonormal eigenvectors
`calogeroPerelomovEigvec n i` (for `0 < n`), and characteristic polynomial splitting into linear
factors over those eigenvalues. -/
theorem calogero_perelomov_theorem (n : ℕ) :
    (calogeroPerelomovMat n).IsHermitian ∧
    (∀ i : Fin n, ∃ m : ℤ, calogeroPerelomovEigval n i = (m : ℝ)) ∧
    (0 < n →
      (∀ i : Fin n, ‖calogeroPerelomovEigvec n i‖ = 1) ∧
      Orthonormal ℂ (calogeroPerelomovEigvec n) ∧
      ∀ i : Fin n,
        calogeroPerelomovMat n *ᵥ ⇑(calogeroPerelomovEigvec n i) =
          (calogeroPerelomovEigval n i : ℂ) • ⇑(calogeroPerelomovEigvec n i)) ∧
    (calogeroPerelomovMat n).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (calogeroPerelomovEigval n i : ℂ)) :=
  ⟨isHermitian_calogeroPerelomovMat n,
    fun i ↦ ⟨2 * ((i : ℕ) + 1 : ℤ) - (n : ℤ) - 1, calogeroPerelomovEigval_eq_intCast n i⟩,
    fun hn ↦ ⟨norm_calogeroPerelomovEigvec hn, orthonormal_calogeroPerelomovEigvec hn,
      calogeroPerelomovMat_mulVec_eigvec hn⟩,
    charpoly_calogeroPerelomovMat n⟩

/-- Non-degenerate `n = 2` witness for `calogeroPerelomovMat 2`: Hermiticity, eigenvalues `-1` and
`1`, and determinant `-1`. -/
theorem calogero_perelomov_fin2_witness :
    (calogeroPerelomovMat 2).IsHermitian ∧
    calogeroPerelomovEigval 2 ⟨0, by decide⟩ = -1 ∧
    calogeroPerelomovEigval 2 ⟨1, by decide⟩ = 1 ∧
    (calogeroPerelomovMat 2).det = -1 := by
  have hdet : (calogeroPerelomovMat 2).det = -1 := by
    have h := det_calogeroPerelomovMat_even (by decide : 0 < 2) ⟨1, rfl⟩
    norm_num at h; exact h
  exact ⟨isHermitian_calogeroPerelomovMat 2,
    by simp only [calogeroPerelomovEigval_apply]; norm_num,
    by simp only [calogeroPerelomovEigval_apply]; norm_num, hdet⟩

end Matrix
