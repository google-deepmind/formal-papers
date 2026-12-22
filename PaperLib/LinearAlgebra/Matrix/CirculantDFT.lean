/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Unitary DFT Diagonalization and Exponential Calculus for Circulant Matrices

This module develops the discrete Fourier transform (DFT) eigenvalue formula, the unitary
Circulant Diagonalization Theorem (CDT) with respect to `Matrix.dftMatrix`, the closed-form
circulant matrix exponential `NormedSpace.exp (z • rowCirculant c)`, and concrete `N = 3`
non-vacuity and sharpness witnesses.

## Main declarations

1. **Circulant eigenvalues and trigonometric reduction**:
   - `Matrix.dftCirculantEigenvalue`: the `r`-th Fourier eigenvalue
     `∑ j : Fin N, c j * Complex.exp (-2 * Real.pi * Complex.I * r * j / N)` of a row-circulant
     matrix with first row `c : Fin N → ℂ`.
   - `Matrix.dftCirculantEigenvalue_eq_eval_circulantPoly`,
     `Matrix.dftCirculantEigenvalue_eq_sqrt_mul_dftMatrix_mulVec`,
     `Matrix.dftCirculantEigenvalue_single_zero`, `Matrix.dftCirculantEigenvalue_const_one`,
     `Matrix.dftCirculantEigenvalue_const_one_off_diag`.
   - `Matrix.re_dftCirculantEigenvalue_ofReal`, `Matrix.im_dftCirculantEigenvalue_ofReal`,
     `Matrix.dftCirculantEigenvalue_eq_sum_cos_of_symm`,
     `Matrix.im_dftCirculantEigenvalue_eq_zero_of_symm`.
2. **Unitary Circulant Diagonalization Theorem (CDT)**:
   - `Matrix.dftMatrix_mul_conjTranspose_self`: `dftMatrix N * (dftMatrix N)ᴴ = 1` for `[NeZero N]`.
   - `Matrix.rowCirculant_mul_dftMatrix`:
     `rowCirculant c * dftMatrix N = dftMatrix N * diagonal (dftCirculantEigenvalue c)`.
   - `Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix`:
     `(dftMatrix N)ᴴ * rowCirculant c * dftMatrix N = diagonal (dftCirculantEigenvalue c)`.
   - `Matrix.rowCirculant_eq_dftMatrix_mul_diagonal`:
     `rowCirculant c = dftMatrix N * diagonal (dftCirculantEigenvalue c) * (dftMatrix N)ᴴ`.
   - `Matrix.circulant_eq_dftMatrix_mul_diagonal_of_isSymm` and
     `Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal`.
3. **Circulant matrix exponential**:
   - `Matrix.exp_smul_rowCirculant`: spectral diagonalization of
     `NormedSpace.exp (z • rowCirculant c)`.
   - `Matrix.exp_smul_rowCirculant_mulVec`: DFT action formula for
     `NormedSpace.exp (z • rowCirculant c)`.
   - `Matrix.exp_smul_rowCirculant_apply`: entrywise inverse-DFT formula.

## References

- R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, Foundations and Trends in
  Communications and Information Theory, 2006, DOI `10.1561/0100000006`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, ISBN `9781421408590`, DOI `10.56021/9781421407944`.
* Lyle Muller, Ján Mináč, Tung T. Nguyen, *An algebraic approach to the Kuramoto model*,
  arXiv:2105.04923 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-! ### Circulant eigenvalues and trigonometric reduction -/

section CirculantEigenvalue

/-- The `r`-th discrete Fourier eigenvalue of a complex `N × N` row-circulant matrix with first
row `c : Fin N → ℂ`, given by `∑ j : Fin N, c j * Complex.exp (-2 * π * I * r * j / N)`. -/
@[expose] noncomputable def dftCirculantEigenvalue {N : ℕ} (c : Fin N → ℂ) (r : Fin N) : ℂ :=
  ∑ j : Fin N, c j * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ))

theorem dftCirculantEigenvalue_def {N : ℕ} (c : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue c r =
      ∑ j : Fin N, c j * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ)) :=
  rfl

/-- `dftCirculantEigenvalue c r` equals the evaluation of the circulant representer polynomial
`circulantPoly c` at the `r`-th Fourier root of unity `exp (-2 * π * I * r / N)`. -/
theorem dftCirculantEigenvalue_eq_eval_circulantPoly {N : ℕ} (c : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue c r =
      (circulantPoly c).eval (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))) := by
  rw [dftCirculantEigenvalue_def, eval_circulantPoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_natCast_mul]
  congr 2
  ring

/-- `dftCirculantEigenvalue c` is the scaled DFT transform `(√N : ℂ) * (dftMatrix N *ᵥ c)`. -/
theorem dftCirculantEigenvalue_eq_sqrt_mul_dftMatrix_mulVec {N : ℕ} (c : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue c r = (Real.sqrt N : ℂ) * (dftMatrix N *ᵥ c) r := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos r))).ne'
  rw [dftCirculantEigenvalue_def, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dftMatrix_apply]
  linear_combination
    (c j * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ))) *
      (mul_inv_cancel₀ hsqrt).symm

@[simp, grind =]
theorem dftCirculantEigenvalue_zero {N : ℕ} (r : Fin N) :
    dftCirculantEigenvalue (0 : Fin N → ℂ) r = 0 := by
  simp [dftCirculantEigenvalue_def]

@[simp, grind =]
theorem dftCirculantEigenvalue_apply_zero {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    dftCirculantEigenvalue c 0 = ∑ j : Fin N, c j := by
  simp [dftCirculantEigenvalue_def]

@[simp, grind =]
theorem dftCirculantEigenvalue_add {N : ℕ} (c d : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue (c + d) r = dftCirculantEigenvalue c r + dftCirculantEigenvalue d r := by
  simp only [dftCirculantEigenvalue_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem dftCirculantEigenvalue_sub {N : ℕ} (c d : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue (c - d) r = dftCirculantEigenvalue c r - dftCirculantEigenvalue d r := by
  simp only [dftCirculantEigenvalue_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem dftCirculantEigenvalue_neg {N : ℕ} (c : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue (-c) r = -dftCirculantEigenvalue c r := by
  simp only [dftCirculantEigenvalue_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp, grind =]
theorem dftCirculantEigenvalue_smul {N : ℕ} (z : ℂ) (c : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue (z • c) r = z * dftCirculantEigenvalue c r := by
  simp only [dftCirculantEigenvalue_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Evaluation of `dftCirculantEigenvalue` on a single-index impulse `Pi.single k a`. -/
theorem dftCirculantEigenvalue_single {N : ℕ} (k : Fin N) (a : ℂ) (r : Fin N) :
    dftCirculantEigenvalue (Pi.single k a) r =
      a * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (N : ℂ)) := by
  rw [dftCirculantEigenvalue_def, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · exact fun hm ↦ absurd (Finset.mem_univ k) hm

/-- Evaluation of `dftCirculantEigenvalue` on an impulse `Pi.single 0 a` at index `0`. -/
@[simp, grind =]
theorem dftCirculantEigenvalue_single_zero {N : ℕ} [NeZero N] (a : ℂ) (r : Fin N) :
    dftCirculantEigenvalue (Pi.single 0 a) r = a := by
  simp [dftCirculantEigenvalue_single]

/-- Eigenvalues of the all-ones `N × N` row-circulant matrix `J_N` (`N` at `r = 0`,
`0` otherwise). -/
@[simp, grind =]
theorem dftCirculantEigenvalue_const_one {N : ℕ} [NeZero N] (r : Fin N) :
    dftCirculantEigenvalue (fun _ : Fin N ↦ (1 : ℂ)) r = if r = 0 then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hr
  · subst hr
    simp [dftCirculantEigenvalue_apply_zero]
  · set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))
    have hω_pow : ω ^ N = 1 := by
      rw [← Complex.exp_natCast_mul,
        show (N : ℂ) * (-2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) =
          ((-(r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hNne],
        Complex.exp_int_mul_two_pi_mul_I]
    have hω_ne : ω ≠ 1 := fun h1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : -((r : ℂ) / (N : ℂ)) = (m : ℂ) :=
        mul_left_cancel₀ h2piI <| by linear_combination hm
      have hint : (-(r : ℤ) : ℤ) = (N : ℤ) * m := by
        exact_mod_cast (show (-(r : ℂ) : ℂ) = (N : ℂ) * (m : ℂ) by
          rw [← hdiv]; field_simp [hNne])
      have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast NeZero.pos N
      have hr_pos : (0 : ℤ) < (r : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ hr (Fin.ext h0)
      have hr_lt : (r : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr r.isLt
      rcases (by omega : m ≤ -1 ∨ 0 ≤ m) with hm | hm <;> nlinarith
    rw [dftCirculantEigenvalue_def]
    calc ∑ j : Fin N, (1 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ))
        = ∑ j : Fin N, ω ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_mul, ← Complex.exp_natCast_mul]
          congr 2
          ring
      _ = ∑ j ∈ Finset.range N, ω ^ j := Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) N
      _ = (ω ^ N - 1) / (ω - 1) := geom_sum_eq hω_ne N
      _ = 0 := by rw [hω_pow, sub_self, zero_div]

/-- Eigenvalues of the complete-graph adjacency row-circulant matrix `J_N - I_N`
(`N - 1` at `r = 0`, `-1` otherwise). -/
@[simp, grind =]
theorem dftCirculantEigenvalue_const_one_off_diag {N : ℕ} [NeZero N] (r : Fin N) :
    dftCirculantEigenvalue (fun j : Fin N ↦ if j = 0 then (0 : ℂ) else 1) r =
      if r = 0 then (N : ℂ) - 1 else -1 := by
  have hvec : (fun j : Fin N ↦ if j = 0 then (0 : ℂ) else 1) =
      (fun _ : Fin N ↦ (1 : ℂ)) - Pi.single 0 (1 : ℂ) := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  rw [hvec, dftCirculantEigenvalue_sub, dftCirculantEigenvalue_const_one,
    dftCirculantEigenvalue_single_zero]
  split_ifs <;> ring

private lemma exp_neg_two_pi_I_fin_neg {N : ℕ} (r j : Fin N) :
    Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * ((-j : Fin N) : ℂ) / (N : ℂ)) =
      starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ))) := by
  have : NeZero N := r.neZero
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← Complex.exp_conj, show starRingEnd ℂ
      (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ) by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring]
  by_cases hj : (j : ℕ) = 0
  · obtain rfl : j = 0 := Fin.ext hj
    simp
  · have hneg_val : ((-j : Fin N) : ℂ) = (N : ℂ) - (j : ℂ) := by
      have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj
      rw [Fin.val_neg' j, Nat.mod_eq_of_lt (by omega), Nat.cast_sub j.isLt.le]
    rw [hneg_val, show -2 * Real.pi * Complex.I * (r : ℂ) * ((N : ℂ) - (j : ℂ)) / (N : ℂ) =
        2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ) +
          ((-(r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hNne]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugating `dftCirculantEigenvalue c r` conjugates `c` and negates the frequency index `r`. -/
theorem star_dftCirculantEigenvalue {N : ℕ} (c : Fin N → ℂ) (r : Fin N) :
    star (dftCirculantEigenvalue c r) = dftCirculantEigenvalue (star ∘ c) (-r) := by
  rw [dftCirculantEigenvalue_def, dftCirculantEigenvalue_def, RCLike.star_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Function.comp_apply]
  congr 1
  rw [show -2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ) =
    -2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (N : ℂ) by ring,
    ← exp_neg_two_pi_I_fin_neg j r]
  congr 2
  ring

/-- Reversing the first row `j ↦ c (-j)` negates the frequency index `r ↦ -r`. -/
theorem dftCirculantEigenvalue_comp_neg {N : ℕ} (c : Fin N → ℂ) (r : Fin N) :
    dftCirculantEigenvalue (fun j ↦ c (-j)) r = dftCirculantEigenvalue c (-r) := by
  rw [dftCirculantEigenvalue_def, dftCirculantEigenvalue_def]
  refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun j ↦ ?_
  simp only [Equiv.neg_apply]
  congr 1
  have h1 : Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin N) : ℂ) * (j : ℂ) / (N : ℂ)) =
      starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ))) := by
    rw [show -2 * Real.pi * Complex.I * ((-r : Fin N) : ℂ) * (j : ℂ) / (N : ℂ) =
      -2 * Real.pi * Complex.I * (j : ℂ) * ((-r : Fin N) : ℂ) / (N : ℂ) by ring,
      exp_neg_two_pi_I_fin_neg j r]
    congr 2
    ring
  rw [show -2 * Real.pi * Complex.I * ((-r : Fin N) : ℂ) * ((-j : Fin N) : ℂ) / (N : ℂ) =
    -2 * Real.pi * Complex.I * ((-r : Fin N) : ℂ) * ((-j : Fin N) : ℂ) / (N : ℂ) from rfl,
    exp_neg_two_pi_I_fin_neg (-r) j, h1, Complex.conj_conj]

/-- Real part of `dftCirculantEigenvalue` on any real vector `c : Fin N → ℝ`. -/
theorem re_dftCirculantEigenvalue_ofReal {N : ℕ} (c : Fin N → ℝ) (r : Fin N) :
    (dftCirculantEigenvalue (Complex.ofReal ∘ c) r).re =
      ∑ j : Fin N, c j * Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ)) := by
  rw [dftCirculantEigenvalue_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, show -2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ) =
      ((-2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_re, show -2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ) =
      -(2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ)) by ring,
    Real.cos_neg]

/-- Imaginary part of `dftCirculantEigenvalue` on any real vector `c : Fin N → ℝ`. -/
theorem im_dftCirculantEigenvalue_ofReal {N : ℕ} (c : Fin N → ℝ) (r : Fin N) :
    (dftCirculantEigenvalue (Complex.ofReal ∘ c) r).im =
      - ∑ j : Fin N, c j * Real.sin (2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ)) := by
  rw [dftCirculantEigenvalue_def, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.comp_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, show -2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ) =
      ((-2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_im, show -2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ) =
      -(2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ)) by ring,
    Real.sin_neg, mul_neg]

/-- If `c : Fin N → ℝ` is even (`∀ j, c (-j) = c j`), its circulant eigenvalues have zero
imaginary part. -/
theorem im_dftCirculantEigenvalue_eq_zero_of_symm {N : ℕ} {c : Fin N → ℝ}
    (hc : ∀ j : Fin N, c (-j) = c j) (r : Fin N) :
    (dftCirculantEigenvalue (Complex.ofReal ∘ c) r).im = 0 := by
  have hstar_vec : star ∘ (Complex.ofReal ∘ c) = Complex.ofReal ∘ c := by
    ext j
    simp
  have hsym_vec : (fun j : Fin N ↦ (Complex.ofReal ∘ c) (-j)) = Complex.ofReal ∘ c := by
    ext j
    simp [hc j]
  have hconj : star (dftCirculantEigenvalue (Complex.ofReal ∘ c) r) =
      dftCirculantEigenvalue (Complex.ofReal ∘ c) r := by
    calc star (dftCirculantEigenvalue (Complex.ofReal ∘ c) r)
        = dftCirculantEigenvalue (star ∘ (Complex.ofReal ∘ c)) (-r) :=
          star_dftCirculantEigenvalue _ r
      _ = dftCirculantEigenvalue (Complex.ofReal ∘ c) (-r) := by rw [hstar_vec]
      _ = dftCirculantEigenvalue (fun j ↦ (Complex.ofReal ∘ c) (-j)) r :=
          (dftCirculantEigenvalue_comp_neg _ r).symm
      _ = dftCirculantEigenvalue (Complex.ofReal ∘ c) r := by rw [hsym_vec]
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Real symmetric circulant cosine formula**: if `c : Fin N → ℝ` satisfies `∀ j, c (-j) = c j`,
then `dftCirculantEigenvalue (Complex.ofReal ∘ c) r` equals
`Complex.ofReal (∑ j : Fin N, c j * Real.cos (2 * π * r * j / N))`. -/
theorem dftCirculantEigenvalue_eq_sum_cos_of_symm {N : ℕ} {c : Fin N → ℝ}
    (hc : ∀ j : Fin N, c (-j) = c j) (r : Fin N) :
    dftCirculantEigenvalue (Complex.ofReal ∘ c) r =
      Complex.ofReal (∑ j : Fin N, c j * Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ))) :=
  Complex.ext (re_dftCirculantEigenvalue_ofReal c r)
    (im_dftCirculantEigenvalue_eq_zero_of_symm hc r)

/-- Cosine eigenvalue formula when `Matrix.circulant c` is symmetric. -/
theorem dftCirculantEigenvalue_eq_sum_cos_of_isSymm {N : ℕ} {c : Fin N → ℝ}
    (hc : (Matrix.circulant c).IsSymm) (r : Fin N) :
    dftCirculantEigenvalue (Complex.ofReal ∘ c) r =
      Complex.ofReal (∑ j : Fin N, c j * Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (N : ℝ))) :=
  dftCirculantEigenvalue_eq_sum_cos_of_symm (Matrix.Fin.circulant_isSymm_apply hc) r

end CirculantEigenvalue

/-! ### Unitary Circulant Diagonalization Theorem (CDT) -/

section CirculantDFT

/-- The normalized DFT matrix is complex-symmetric: `(dftMatrix N)ᵀ = dftMatrix N`. -/
@[simp]
theorem transpose_dftMatrix (N : ℕ) : (dftMatrix N)ᵀ = dftMatrix N := by
  ext i j
  simp only [transpose_apply, dftMatrix_apply]
  congr 2
  ring

/-- Right unitarity of `dftMatrix N`: `dftMatrix N * (dftMatrix N)ᴴ = 1` for `N ≠ 0`. -/
theorem dftMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    dftMatrix N * (dftMatrix N)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (dftMatrix_mem_unitaryGroup N)

/-- `dftMatrix N` is a unit in `Matrix (Fin N) (Fin N) ℂ` for `N ≠ 0`. -/
theorem isUnit_dftMatrix (N : ℕ) [NeZero N] : IsUnit (dftMatrix N) :=
  ⟨⟨dftMatrix N, (dftMatrix N)ᴴ, dftMatrix_mul_conjTranspose_self N,
    dftMatrix_conjTranspose_mul_self N⟩, rfl⟩

/-- The matrix inverse of `dftMatrix N` is its conjugate transpose `(dftMatrix N)ᴴ` for `N ≠ 0`. -/
@[simp]
theorem inv_dftMatrix (N : ℕ) [NeZero N] : (dftMatrix N)⁻¹ = (dftMatrix N)ᴴ :=
  Matrix.inv_eq_right_inv (dftMatrix_mul_conjTranspose_self N)

/-- Entrywise expansion of `dftMatrix N * diagonal d * (dftMatrix N)ᴴ`. -/
theorem dftMatrix_mul_diagonal_mul_conjTranspose_apply {N : ℕ} (d : Fin N → ℂ)
    (a b : Fin N) :
    (dftMatrix N * diagonal d * (dftMatrix N)ᴴ) a b =
      (N : ℂ)⁻¹ * ∑ r : Fin N, d r *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((b : ℂ) - (a : ℂ)) / (N : ℂ)) := by
  have hsqrt_sq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
    show starRingEnd ℂ (-2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (N : ℂ) by
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]; ring]
  calc ((Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / (N : ℂ))) *
        (d r * ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (N : ℂ))))
      = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (d r *
          (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (N : ℂ)) *
           Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / (N : ℂ)))) := by ring
    _ = (N : ℂ)⁻¹ * (d r *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((b : ℂ) - (a : ℂ)) / (N : ℂ))) := by
        rw [hsqrt_sq, ← Complex.exp_add]
        congr 3
        ring

/-- **Eigenvalue matrix equation for row-circulant matrices**:
`rowCirculant c * dftMatrix N = dftMatrix N * diagonal (dftCirculantEigenvalue c)` for `N ≠ 0`. -/
theorem rowCirculant_mul_dftMatrix {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    rowCirculant c * dftMatrix N = dftMatrix N * diagonal (dftCirculantEigenvalue c) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i r
  rw [Matrix.mul_apply, Matrix.mul_diagonal, dftMatrix_apply]
  set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))
  have hω_pow : ω ^ N = 1 := by
    rw [← Complex.exp_natCast_mul,
      show (N : ℂ) * (-2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) =
        ((-(r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne],
      Complex.exp_int_mul_two_pi_mul_I]
  have heig := congrFun (rowCirculant_mulVec_pow hω_pow c) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
  have heval : (circulantPoly c).eval ω = dftCirculantEigenvalue c r :=
    (dftCirculantEigenvalue_eq_eval_circulantPoly c r).symm
  have hωi : ω ^ (i : ℕ) =
      Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (r : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  calc ∑ j : Fin N, rowCirculant c i j * dftMatrix N j r
      = (Real.sqrt N : ℂ)⁻¹ * ∑ j : Fin N, rowCirculant c i j * ω ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dftMatrix_apply, ← Complex.exp_natCast_mul]
        have harg : (j : ℕ) * (-2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) =
            -2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (N : ℂ) := by ring
        rw [harg]
        ring
    _ = (Real.sqrt N : ℂ)⁻¹ * (dftCirculantEigenvalue c r * ω ^ (i : ℕ)) := by
        rw [heig, heval]
    _ = (Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (r : ℂ) / (N : ℂ)) *
          dftCirculantEigenvalue c r := by
        rw [hωi]
        ring

/-- **Unitary Circulant Diagonalization Theorem (diagonalized form)**:
`(dftMatrix N)ᴴ * rowCirculant c * dftMatrix N = diagonal (dftCirculantEigenvalue c)`. -/
theorem dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix {N : ℕ} [NeZero N]
    (c : Fin N → ℂ) :
    (dftMatrix N)ᴴ * rowCirculant c * dftMatrix N = diagonal (dftCirculantEigenvalue c) := by
  rw [Matrix.mul_assoc, rowCirculant_mul_dftMatrix, ← Matrix.mul_assoc,
    dftMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- **Unitary Circulant Diagonalization Theorem (spectral factorization)**:
`rowCirculant c = dftMatrix N * diagonal (dftCirculantEigenvalue c) * (dftMatrix N)ᴴ`. -/
theorem rowCirculant_eq_dftMatrix_mul_diagonal {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    rowCirculant c = dftMatrix N * diagonal (dftCirculantEigenvalue c) * (dftMatrix N)ᴴ := by
  have h := congrArg (· * (dftMatrix N)ᴴ) (rowCirculant_mul_dftMatrix c)
  simpa only [Matrix.mul_assoc, dftMatrix_mul_conjTranspose_self, Matrix.mul_one] using h

/-- **Unitary CDT for symmetric column-circulant matrices**: if `(Matrix.circulant c).IsSymm`, then
`Matrix.circulant c = dftMatrix N * diagonal (dftCirculantEigenvalue c) * (dftMatrix N)ᴴ`. -/
theorem circulant_eq_dftMatrix_mul_diagonal_of_isSymm {N : ℕ} [NeZero N] {c : Fin N → ℂ}
    (hc : (Matrix.circulant c).IsSymm) :
    Matrix.circulant c = dftMatrix N * diagonal (dftCirculantEigenvalue c) * (dftMatrix N)ᴴ := by
  have hrc : Matrix.circulant c = rowCirculant c := by
    rw [← transpose_rowCirculant c]
    calc (rowCirculant c)ᵀ = ((rowCirculant c)ᵀ)ᵀ := hc.eq.symm
      _ = rowCirculant c := transpose_transpose _
  rw [hrc]
  exact rowCirculant_eq_dftMatrix_mul_diagonal c

/-- **Unitary CDT for real row-circulant matrices** embedded into `M_N(ℂ)`:
`(rowCirculant c).map Complex.ofReal =
  dftMatrix N * diagonal (dftCirculantEigenvalue (Complex.ofReal ∘ c)) * (dftMatrix N)ᴴ`. -/
theorem rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal {N : ℕ} [NeZero N] (c : Fin N → ℝ) :
    (rowCirculant c).map Complex.ofReal =
      dftMatrix N * diagonal (dftCirculantEigenvalue (Complex.ofReal ∘ c)) * (dftMatrix N)ᴴ := by
  rw [map_rowCirculant]
  exact rowCirculant_eq_dftMatrix_mul_diagonal (Complex.ofReal ∘ c)

/-- **Determinant product formula via `dftCirculantEigenvalue`**:
`(rowCirculant c).det = ∏ r : Fin N, dftCirculantEigenvalue c r` for `N ≠ 0`. -/
theorem det_rowCirculant_eq_prod_dftCirculantEigenvalue {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    (rowCirculant c).det = ∏ r : Fin N, dftCirculantEigenvalue c r := by
  calc (rowCirculant c).det
      = (dftMatrix N * diagonal (dftCirculantEigenvalue c) * (dftMatrix N)ᴴ).det := by
        rw [rowCirculant_eq_dftMatrix_mul_diagonal]
    _ = (dftMatrix N).det * (diagonal (dftCirculantEigenvalue c)).det * ((dftMatrix N)ᴴ).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
    _ = (dftMatrix N * (dftMatrix N)ᴴ).det * (diagonal (dftCirculantEigenvalue c)).det := by
        rw [Matrix.det_mul]
        ring
    _ = ∏ r : Fin N, dftCirculantEigenvalue c r := by
        rw [dftMatrix_mul_conjTranspose_self, Matrix.det_one, one_mul, Matrix.det_diagonal]

end CirculantDFT

/-! ### Circulant matrix exponential -/

section CirculantExp

/-- **Spectral diagonalization of the circulant matrix exponential**: for `N ≠ 0`, `z : ℂ`, and
`c : Fin N → ℂ`,
`NormedSpace.exp (z • rowCirculant c) =
  dftMatrix N * diagonal (fun r ↦ Complex.exp (z * dftCirculantEigenvalue c r)) *
    (dftMatrix N)ᴴ`. -/
theorem exp_smul_rowCirculant {N : ℕ} [NeZero N] (z : ℂ) (c : Fin N → ℂ) :
    NormedSpace.exp (z • rowCirculant c) =
      dftMatrix N * diagonal (fun r ↦ Complex.exp (z * dftCirculantEigenvalue c r)) *
        (dftMatrix N)ᴴ := by
  have hsmul : z • rowCirculant c =
      dftMatrix N * diagonal (fun r ↦ z * dftCirculantEigenvalue c r) * (dftMatrix N)⁻¹ := by
    rw [rowCirculant_eq_dftMatrix_mul_diagonal c, ← Matrix.smul_mul, ← Matrix.mul_smul,
      inv_dftMatrix N]
    congr 2
    ext i j
    simp [diagonal_apply]
  rw [hsmul, Matrix.exp_conj (dftMatrix N) _ (isUnit_dftMatrix N), inv_dftMatrix N,
    Matrix.exp_diagonal, Pi.exp_def]
  simp only [Complex.exp_eq_exp_ℂ]

/-- **DFT action formula for the circulant matrix exponential**:
`NormedSpace.exp (z • rowCirculant c) *ᵥ x =
  dftMatrix N *ᵥ (diagonal (fun r ↦ Complex.exp (z * dftCirculantEigenvalue c r)) *ᵥ
    ((dftMatrix N)ᴴ *ᵥ x))`. -/
theorem exp_smul_rowCirculant_mulVec {N : ℕ} [NeZero N] (z : ℂ) (c : Fin N → ℂ)
    (x : Fin N → ℂ) :
    NormedSpace.exp (z • rowCirculant c) *ᵥ x =
      dftMatrix N *ᵥ (diagonal (fun r ↦ Complex.exp (z * dftCirculantEigenvalue c r)) *ᵥ
        ((dftMatrix N)ᴴ *ᵥ x)) := by
  rw [exp_smul_rowCirculant, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Entrywise inverse-DFT formula for the circulant matrix exponential**:
`(NormedSpace.exp (z • rowCirculant c)) a b =
  (N : ℂ)⁻¹ * ∑ r : Fin N, Complex.exp (z * dftCirculantEigenvalue c r) *
    Complex.exp (2 * π * I * r * (b - a) / N)`. -/
theorem exp_smul_rowCirculant_apply {N : ℕ} [NeZero N] (z : ℂ) (c : Fin N → ℂ)
    (a b : Fin N) :
    (NormedSpace.exp (z • rowCirculant c)) a b =
      (N : ℂ)⁻¹ * ∑ r : Fin N, Complex.exp (z * dftCirculantEigenvalue c r) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((b : ℂ) - (a : ℂ)) / (N : ℂ)) := by
  rw [exp_smul_rowCirculant, dftMatrix_mul_diagonal_mul_conjTranspose_apply]

end CirculantExp

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/- **Positive `N = 3` non-vacuity witness** on the adjacency matrix of the `3`-cycle `C_3` with
first row `![0, 1, 1]`: computes the exact eigenvalues `2, -1, -1`, unitary CDT diagonalization,
and closed-form matrix exponential. -/
private theorem dftCirculantEigenvalue_cycleThree_witness (z : ℂ) :
    let c : Fin 3 → ℂ := ![0, 1, 1]
    dftCirculantEigenvalue c 0 = 2 ∧
    dftCirculantEigenvalue c 1 = -1 ∧
    dftCirculantEigenvalue c 2 = -1 ∧
    rowCirculant c = dftMatrix 3 * diagonal ![2, -1, -1] * (dftMatrix 3)ᴴ ∧
    (dftMatrix 3)ᴴ * rowCirculant c * dftMatrix 3 = diagonal ![2, -1, -1] ∧
    NormedSpace.exp (z • rowCirculant c) =
      dftMatrix 3 * diagonal ![Complex.exp (2 * z), Complex.exp (-z), Complex.exp (-z)] *
        (dftMatrix 3)ᴴ := by
  intro c
  have hc_eq : c = fun j : Fin 3 ↦ if j = 0 then (0 : ℂ) else 1 := by
    ext j
    fin_cases j <;> rfl
  have h0 : dftCirculantEigenvalue c 0 = 2 := by
    rw [hc_eq, dftCirculantEigenvalue_const_one_off_diag]
    norm_num
  have h1 : dftCirculantEigenvalue c 1 = -1 := by
    rw [hc_eq, dftCirculantEigenvalue_const_one_off_diag]
    simp
  have h2 : dftCirculantEigenvalue c 2 = -1 := by
    rw [hc_eq, dftCirculantEigenvalue_const_one_off_diag]
    simp
  have hdiag_vec : dftCirculantEigenvalue c = ![2, -1, -1] := by
    ext r
    fin_cases r <;> simp [h0, h1, h2]
  have hdiag : rowCirculant c = dftMatrix 3 * diagonal ![2, -1, -1] * (dftMatrix 3)ᴴ := by
    rw [← hdiag_vec]
    exact rowCirculant_eq_dftMatrix_mul_diagonal c
  have hconj : (dftMatrix 3)ᴴ * rowCirculant c * dftMatrix 3 = diagonal ![2, -1, -1] := by
    rw [← hdiag_vec]
    exact dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix c
  have hexp_vec : (fun r : Fin 3 ↦ Complex.exp (z * dftCirculantEigenvalue c r)) =
      ![Complex.exp (2 * z), Complex.exp (-z), Complex.exp (-z)] := by
    ext r
    fin_cases r <;> simp [h0, h1, h2, mul_comm z 2]
  have hexp : NormedSpace.exp (z • rowCirculant c) =
      dftMatrix 3 * diagonal ![Complex.exp (2 * z), Complex.exp (-z), Complex.exp (-z)] *
        (dftMatrix 3)ᴴ := by
    rw [← hexp_vec]
    exact exp_smul_rowCirculant z c
  exact ⟨h0, h1, h2, hdiag, hconj, hexp⟩

/- **Negative `N = 3` sharpness witness**: the adjacency matrix `A_P3` of the path graph
`0 - 1 - 2` is symmetric yet non-circulant, and `((dftMatrix 3)ᴴ * A_P3 * dftMatrix 3) 0 1 ≠ 0`,
showing that `dftMatrix 3` does not diagonalize general symmetric non-circulant matrices. -/
private theorem dftMatrix_not_diagonalize_pathThree_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0
    A.IsSymm ∧
    (∀ c : Fin 3 → ℂ, A ≠ rowCirculant c) ∧
    ((dftMatrix 3)ᴴ * A * dftMatrix 3) 0 1 ≠ 0 ∧
    ∀ d : Fin 3 → ℂ, (dftMatrix 3)ᴴ * A * dftMatrix 3 ≠ diagonal d := by
  intro A
  have hsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hnot_circ : ∀ c : Fin 3 → ℂ, A ≠ rowCirculant c := by
    intro c h
    have h02 := congrFun (congrFun h 0) 2
    have h10 := congrFun (congrFun h 1) 0
    simp only [A, of_apply, rowCirculant_apply] at h02 h10
    have hidx : ((2 : Fin 3) - 0) = ((0 : Fin 3) - 1) := by decide
    rw [hidx] at h02
    have h01 : (0 : ℂ) = 1 := h02.trans h10.symm
    exact zero_ne_one h01
  set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 3)
  have hsum_ω : 1 + ω + ω ^ 2 = 0 := by
    have h1 := dftCirculantEigenvalue_const_one (N := 3) 1
    have h1_ne : (1 : Fin 3) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1_ne, dftCirculantEigenvalue_def,
      Fin.sum_univ_three] at h1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero, mul_one, one_mul] at h1
    have hω1 : Complex.exp (-2 * Real.pi * Complex.I / 3) = ω := rfl
    have hω2 : Complex.exp (-2 * Real.pi * Complex.I * 2 / 3) = ω ^ 2 := by
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    rw [hω1, hω2] at h1
    exact h1
  have hsqrt_sq : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hentry : ((dftMatrix 3)ᴴ * A * dftMatrix 3) 0 1 = (3 : ℂ)⁻¹ * ω := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix_apply, RCLike.star_def,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero, mul_one, map_inv₀, Complex.conj_ofReal]
    have hA00 : A 0 0 = 0 := rfl
    have hA01 : A 0 1 = 1 := rfl
    have hA02 : A 0 2 = 0 := rfl
    have hA10 : A 1 0 = 1 := rfl
    have hA11 : A 1 1 = 0 := rfl
    have hA12 : A 1 2 = 1 := rfl
    have hA20 : A 2 0 = 0 := rfl
    have hA21 : A 2 1 = 1 := rfl
    have hA22 : A 2 2 = 0 := rfl
    have hω1 : Complex.exp (-2 * Real.pi * Complex.I / 3) = ω := rfl
    have hω2 : Complex.exp (-2 * Real.pi * Complex.I * 2 / 3) = ω ^ 2 := by
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    rw [hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22, hω1, hω2]
    calc ((Real.sqrt 3 : ℂ)⁻¹ * 0 + (Real.sqrt 3 : ℂ)⁻¹ * 1 + (Real.sqrt 3 : ℂ)⁻¹ * 0) *
            (Real.sqrt 3 : ℂ)⁻¹ +
          ((Real.sqrt 3 : ℂ)⁻¹ * 1 + (Real.sqrt 3 : ℂ)⁻¹ * 0 + (Real.sqrt 3 : ℂ)⁻¹ * 1) *
            ((Real.sqrt 3 : ℂ)⁻¹ * ω) +
          ((Real.sqrt 3 : ℂ)⁻¹ * 0 + (Real.sqrt 3 : ℂ)⁻¹ * 1 + (Real.sqrt 3 : ℂ)⁻¹ * 0) *
            ((Real.sqrt 3 : ℂ)⁻¹ * ω ^ 2)
        = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) * ((1 + ω + ω ^ 2) + ω) := by ring
      _ = (3 : ℂ)⁻¹ * ω := by rw [hsqrt_sq, hsum_ω, zero_add]
  have hentry_ne : ((dftMatrix 3)ᴴ * A * dftMatrix 3) 0 1 ≠ 0 := by
    rw [hentry]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hnot_diag : ∀ d : Fin 3 → ℂ, (dftMatrix 3)ᴴ * A * dftMatrix 3 ≠ diagonal d := by
    intro d h
    exact hentry_ne (by simpa [diagonal_apply] using congrFun (congrFun h 0) 1)
  exact ⟨hsymm, hnot_circ, hentry_ne, hnot_diag⟩

end Witnesses

end Matrix
