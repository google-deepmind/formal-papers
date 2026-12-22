/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# General Complex Bilharz–Frank Routh–Hurwitz Stability Criterion

This module develops the Bilharz–Frank Routh–Hurwitz stability theory for complex polynomials of
arbitrary degree `n ≥ 1`, characterizing when every root `μ : ℂ` of
`P(μ) = ∑_{j=0}^n (a_j + i b_j) μ^{n-j}` satisfies `(i μ).re < 0` (equivalently `0 < μ.im`),
via strict alternating-sign positivity `0 < (-1)^k * Δ_{2k}` (`1 ≤ k ≤ n`):

1. **Complex polynomial & Bilharz determinants**: `Polynomial.complexPoly`,
   `Polynomial.complexPolyRealPart`, `Polynomial.complexPolyImagPart`, `Polynomial.bilharzMatrix`,
   `Polynomial.bilharzMinor`, and `Polynomial.IsBilharzStable`.
2. **Phase rotation and Frank reduction**: block-diagonal phase invariance
   `Polynomial.bilharzMinor_phase_mul` under `(r + i s)` scaling and Frank's `(2k + 2) × (2k + 2)`
   degree-reduction determinant identity `Polynomial.bilharzMinor_succ_monic`.
3. **General complex Bilharz–Frank theorem (`n ≥ 1`)**: inductive proof of
   `Polynomial.forall_im_pos_of_complexPoly_iff` and
   `Polynomial.forall_re_I_mul_neg_of_complexPoly_iff` for `n ≥ 1` and
   `(a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0`.
4. **Low-degree criteria, Hopf boundary, and half-plane bridges**: degree-1 and degree-2 criteria
   (`Polynomial.forall_re_I_mul_neg_of_complex_linear_iff`,
   `Polynomial.forall_re_I_mul_neg_of_complex_quadratic_iff`), Hopf-boundary factorization
   (`Polynomial.complex_quadratic_hopf_factor`,
   `Polynomial.forall_re_I_mul_neg_le_zero_of_complex_quadratic_boundary`,
   `Polynomial.exists_real_root_of_complex_quadratic_boundary`), and bridges to
   `Polynomial.IsHalfPlaneStable` (`Polynomial.isHalfPlaneStable_comp_neg_of_forall_re_I_mul_neg`,
   `Polynomial.forall_re_I_mul_neg_iff_comp_neg_isHalfPlaneStable_and_real_ne_zero`).
5. **Non-vacuity and sharpness witnesses (under standard Lean axioms)**: positive and negative
   witnesses in degrees
   `1`, `2`, and `3` isolating `Δ₂`, `Δ₄`, `Δ₆`, and the Hopf boundary.

## Main declarations

* Definitions & invariants: `Polynomial.complexPoly`, `Polynomial.complexPolyRealPart`,
  `Polynomial.complexPolyImagPart`, `Polynomial.bilharzMatrix`, `Polynomial.bilharzMinor`,
  `Polynomial.IsBilharzStable`, `Polynomial.bilharzPhaseMatrix`.
* Phase & Frank reduction: `Polynomial.complexPoly_phase_mul`, `Polynomial.bilharzMatrix_phase_mul`,
  `Polynomial.det_bilharzPhaseMatrix`, `Polynomial.bilharzMinor_phase_mul`,
  `Polynomial.isBilharzStable_phase_mul_iff`, `Polynomial.bilharzMinor_succ_monic`,
  `Polynomial.neg_one_pow_mul_bilharzMinor_succ_monic`.
* Main criterion & bridges: `Polynomial.forall_im_pos_of_complexPoly_iff`,
  `Polynomial.forall_re_I_mul_neg_of_complexPoly_iff`,
  `Polynomial.forall_im_pos_of_complexPoly_iff_isBilharzStable`,
  `Polynomial.forall_re_I_mul_neg_of_complexPoly_iff_isBilharzStable`,
  `Polynomial.forall_re_I_mul_neg_of_complex_linear_iff`,
  `Polynomial.forall_re_I_mul_neg_of_complex_quadratic_iff`,
  `Polynomial.complex_quadratic_hopf_factor`,
  `Polynomial.forall_re_I_mul_neg_le_zero_of_complex_quadratic_boundary`,
  `Polynomial.exists_real_root_of_complex_quadratic_boundary`,
  `Polynomial.isHalfPlaneStable_comp_neg_of_forall_re_I_mul_neg`,
  `Polynomial.forall_re_I_mul_neg_iff_comp_neg_isHalfPlaneStable_and_real_ne_zero`,
  `Polynomial.isBilharzStable_iff_comp_neg_isHalfPlaneStable_and_real_ne_zero`.
* Witnesses: `Polynomial.exists_complexRouthHurwitz_deg_one_witnesses`,
  `Polynomial.exists_complexRouthHurwitz_deg_two_witnesses`,
  `Polynomial.exists_complexRouthHurwitz_deg_three_witnesses`.

## References

* A. Chertock, P. Degond, G. Dimarco, M. Lukáčová-Medviďová, A. Ruhi, *On a hybrid
  continuum-kinetic model for complex fluids*, arXiv:2202.00327 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Matrix Polynomial

namespace Polynomial

/-! ### 1. Complex Polynomial Decomposition and Bilharz Matrices -/

section BilharzDefinitions

/-- Complex polynomial `(a 0 + i b 0) μ^n + (a 1 + i b 1) μ^(n - 1) + ... + (a n + i b n)`. -/
noncomputable def complexPoly (n : ℕ) (a b : ℕ → ℝ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (n + 1), C ((a j : ℂ) + Complex.I * (b j : ℂ)) * X ^ (n - j)

theorem complexPoly_def (n : ℕ) (a b : ℕ → ℝ) :
    complexPoly n a b =
      ∑ j ∈ Finset.range (n + 1), C ((a j : ℂ) + Complex.I * (b j : ℂ)) * X ^ (n - j) := rfl

@[simp, grind =] theorem coeff_complexPoly (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) :
    (complexPoly n a b).coeff k =
      if k ≤ n then (a (n - k) : ℂ) + Complex.I * (b (n - k) : ℂ) else 0 := by
  rw [complexPoly_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single (n - k)]
    · simp [Nat.sub_sub_self hkn]
    · intro j hj _; have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ite_eq_right (by omega)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right (by have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)

@[simp, grind =] theorem complexPoly_zero (a b : ℕ → ℝ) :
    complexPoly 0 a b = C ((a 0 : ℂ) + Complex.I * (b 0 : ℂ)) := by simp [complexPoly_def]

@[simp, grind =] theorem complexPoly_one (a b : ℕ → ℝ) : complexPoly 1 a b =
    C ((a 0 : ℂ) + Complex.I * (b 0 : ℂ)) * X + C ((a 1 : ℂ) + Complex.I * (b 1 : ℂ)) := by
  rw [complexPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

@[simp, grind =] theorem complexPoly_two (a b : ℕ → ℝ) :
    complexPoly 2 a b =
      C ((a 0 : ℂ) + Complex.I * (b 0 : ℂ)) * X ^ 2 +
        C ((a 1 : ℂ) + Complex.I * (b 1 : ℂ)) * X + C ((a 2 : ℂ) + Complex.I * (b 2 : ℂ)) := by
  rw [complexPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Monic degree-2 evaluation of `Polynomial.complexPoly` when `a 0 = 1` and `b 0 = 0`. -/
theorem complexPoly_two_monic {a b : ℕ → ℝ} (ha0 : a 0 = 1) (hb0 : b 0 = 0) :
    complexPoly 2 a b = X ^ 2 + C ((a 1 : ℂ) + Complex.I * (b 1 : ℂ)) * X +
      C ((a 2 : ℂ) + Complex.I * (b 2 : ℂ)) := by simp [ha0, hb0]

@[simp, grind =] theorem eval_complexPoly (n : ℕ) (a b : ℕ → ℝ) (μ : ℂ) :
    (complexPoly n a b).eval μ =
      ∑ j ∈ Finset.range (n + 1), ((a j : ℂ) + Complex.I * (b j : ℂ)) * μ ^ (n - j) := by
  rw [complexPoly_def, eval_finsetSum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Nonvanishing of the leading coefficient guarantees `complexPoly n a b ≠ 0`. -/
theorem complexPoly_ne_zero_of_ne_zero {n : ℕ} {a b : ℕ → ℝ}
    (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) : complexPoly n a b ≠ 0 := by
  intro h0; have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) h0
  rw [coeff_complexPoly, ite_eq_left le_rfl, Nat.sub_self, coeff_zero] at hc; exact hlead hc

@[simp, grind =] theorem natDegree_complexPoly_eq_of_ne_zero {n : ℕ} {a b : ℕ → ℝ}
    (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) :
    (complexPoly n a b).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_complexPoly, ite_eq_right (not_le_of_gt hk)])
    (le_natDegree_of_ne_zero (by
      rw [coeff_complexPoly, ite_eq_left le_rfl, Nat.sub_self]; exact hlead))

@[simp, grind =] theorem leadingCoeff_complexPoly_of_ne_zero {n : ℕ} {a b : ℕ → ℝ}
    (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) :
    (complexPoly n a b).leadingCoeff = (a 0 : ℂ) + Complex.I * (b 0 : ℂ) := by
  rw [leadingCoeff, natDegree_complexPoly_eq_of_ne_zero hlead, coeff_complexPoly,
    ite_eq_left le_rfl, Nat.sub_self]

/-- Monicity of `Polynomial.complexPoly n a b` when `a 0 = 1` and `b 0 = 0`. -/
theorem complexPoly_monic {n : ℕ} {a b : ℕ → ℝ} (ha0 : a 0 = 1) (hb0 : b 0 = 0) :
    (complexPoly n a b).Monic := by
  rw [Monic, leadingCoeff_complexPoly_of_ne_zero (by simp [ha0, hb0]), ha0, hb0]; simp

/-- Real-coefficient polynomial `a 0 * X^n + a 1 * X^(n - 1) + ... + a n`. -/
noncomputable def complexPolyRealPart (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1), C (a j) * X ^ (n - j)

theorem complexPolyRealPart_def (n : ℕ) (a : ℕ → ℝ) :
    complexPolyRealPart n a = ∑ j ∈ Finset.range (n + 1), C (a j) * X ^ (n - j) := rfl

@[simp, grind =] theorem coeff_complexPolyRealPart (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (complexPolyRealPart n a).coeff k = if k ≤ n then a (n - k) else 0 := by
  rw [complexPolyRealPart_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single (n - k)]
    · simp [Nat.sub_sub_self hkn]
    · intro j hj _; have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ite_eq_right (by omega)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right (by have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)

@[simp, grind =] theorem eval_complexPolyRealPart (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (complexPolyRealPart n a).eval x = ∑ j ∈ Finset.range (n + 1), a j * x ^ (n - j) := by
  rw [complexPolyRealPart_def, eval_finsetSum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Degree upper bound `(complexPolyRealPart n a).natDegree ≤ n`. -/
theorem natDegree_complexPolyRealPart_le (n : ℕ) (a : ℕ → ℝ) :
    (complexPolyRealPart n a).natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
  rw [coeff_complexPolyRealPart, ite_eq_right (not_le_of_gt hk)]

/-- Imaginary-part polynomial `b 0 * X^n + b 1 * X^(n - 1) + ... + b n`. -/
noncomputable def complexPolyImagPart (n : ℕ) (b : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1), C (b j) * X ^ (n - j)

theorem complexPolyImagPart_def (n : ℕ) (b : ℕ → ℝ) :
    complexPolyImagPart n b = ∑ j ∈ Finset.range (n + 1), C (b j) * X ^ (n - j) := rfl

@[simp, grind =] theorem coeff_complexPolyImagPart (n : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    (complexPolyImagPart n b).coeff k = if k ≤ n then b (n - k) else 0 := by
  rw [complexPolyImagPart_def, ← complexPolyRealPart_def, coeff_complexPolyRealPart]

@[simp, grind =] theorem eval_complexPolyImagPart (n : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    (complexPolyImagPart n b).eval x = ∑ j ∈ Finset.range (n + 1), b j * x ^ (n - j) := by
  rw [complexPolyImagPart_def, eval_finsetSum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Degree upper bound `(complexPolyImagPart n b).natDegree ≤ n`. -/
theorem natDegree_complexPolyImagPart_le (n : ℕ) (b : ℕ → ℝ) :
    (complexPolyImagPart n b).natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
  rw [coeff_complexPolyImagPart, ite_eq_right (not_le_of_gt hk)]

/-- Decomposition of `Polynomial.complexPoly n a b` into its real and imaginary polynomials. -/
theorem complexPoly_eq_map_add_I_mul_map (n : ℕ) (a b : ℕ → ℝ) :
    complexPoly n a b =
      (complexPolyRealPart n a).map (algebraMap ℝ ℂ) +
        C Complex.I * (complexPolyImagPart n b).map (algebraMap ℝ ℂ) := by
  ext k
  simp only [coeff_complexPoly, coeff_add, coeff_C_mul, coeff_map, Complex.coe_algebraMap,
    coeff_complexPolyRealPart, coeff_complexPolyImagPart]
  split_ifs <;> simp

/-- Multiplying all coefficients of `complexPoly` by `(r + i s)` scales the polynomial by
`C ((r : ℂ) + Complex.I * (s : ℂ))`. -/
theorem complexPoly_phase_mul (n : ℕ) (r s : ℝ) (a b : ℕ → ℝ) :
    complexPoly n (fun j ↦ r * a j - s * b j) (fun j ↦ s * a j + r * b j) =
      C ((r : ℂ) + Complex.I * (s : ℂ)) * complexPoly n a b := by
  ext k; simp only [coeff_complexPoly, coeff_C_mul]
  split_ifs with hk
  · push_cast; ring_nf; rw [Complex.I_sq]; ring
  · ring

/-- The `2k × 2k` real Bilharz matrix associated with `(a, b)` in degree `n`. -/
def bilharzMatrix (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j ↦
    if i.val / 2 ≤ j.val ∧ j.val - i.val / 2 ≤ n then
      if i.val % 2 = 0 then a (j.val - i.val / 2) else b (j.val - i.val / 2)
    else 0

/-- Defining formula for `Polynomial.bilharzMatrix`. -/
theorem bilharzMatrix_def (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) :
    bilharzMatrix n a b k = Matrix.of fun i j ↦ if i.val / 2 ≤ j.val ∧ j.val - i.val / 2 ≤ n then
      if i.val % 2 = 0 then a (j.val - i.val / 2) else b (j.val - i.val / 2) else 0 := rfl

/-- Entrywise evaluation of `Polynomial.bilharzMatrix`. -/
@[simp, grind =]
theorem bilharzMatrix_apply (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) (i j : Fin (2 * k)) :
    bilharzMatrix n a b k i j = if i.val / 2 ≤ j.val ∧ j.val - i.val / 2 ≤ n then
      if i.val % 2 = 0 then a (j.val - i.val / 2) else b (j.val - i.val / 2) else 0 := rfl

/-- The `2k × 2k` Bilharz minor `Δ_{2k} = det (bilharzMatrix n a b k)`. -/
def bilharzMinor (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) : ℝ := (bilharzMatrix n a b k).det

/-- Defining formula for `Polynomial.bilharzMinor`. -/
theorem bilharzMinor_def (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) :
    bilharzMinor n a b k = (bilharzMatrix n a b k).det := rfl

/-- Order-0 Bilharz minor equals `1`. -/
@[simp, grind =]
theorem bilharzMinor_zero (n : ℕ) (a b : ℕ → ℝ) : bilharzMinor n a b 0 = 1 := by
  rw [bilharzMinor_def, ← Matrix.det_reindex_self (finCongr (by decide : 2 * 0 = 0)),
    Matrix.det_isEmpty]

/-- Order-1 Bilharz minor `Δ₂` for `1 ≤ n` equals `a 0 * b 1 - a 1 * b 0`. -/
@[simp, grind =]
theorem bilharzMinor_one {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℝ) :
    bilharzMinor n a b 1 = a 0 * b 1 - a 1 * b 0 := by
  rw [bilharzMinor_def, Matrix.det_fin_two]; simp [bilharzMatrix_apply, hn]

/-- Monic order-1 Bilharz minor: when `1 ≤ n`, `a 0 = 1`, and `b 0 = 0`, `Δ₂ = b 1`. -/
theorem bilharzMinor_one_monic {n : ℕ} (hn : 1 ≤ n) {a b : ℕ → ℝ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 0) : bilharzMinor n a b 1 = b 1 := by simp [hn, ha0, hb0]

/-- Order-2 Bilharz minor `Δ₄` in degree `n = 2`. -/
@[simp, grind =]
theorem bilharzMinor_two (a b : ℕ → ℝ) : bilharzMinor 2 a b 2 =
    (a 0 * b 1 - a 1 * b 0) * (a 1 * b 2 - a 2 * b 1) - (a 0 * b 2 - a 2 * b 0) ^ 2 := by
  rw [bilharzMinor_def, Matrix.det_fin_four]; simp only [bilharzMatrix_apply]; norm_num; ring

/-- Monic order-2 Bilharz minor `Δ₄` in degree `n = 2`: when `a 0 = 1` and `b 0 = 0`,
`Δ₄ = a 1 * b 1 * b 2 - a 2 * b 1 ^ 2 - b 2 ^ 2`. -/
theorem bilharzMinor_two_monic {a b : ℕ → ℝ} (ha0 : a 0 = 1) (hb0 : b 0 = 0) :
    bilharzMinor 2 a b 2 = a 1 * b 1 * b 2 - a 2 * b 1 ^ 2 - b 2 ^ 2 := by
  rw [bilharzMinor_two, ha0, hb0]; ring

/-- Bilharz–Frank stability condition in degree `n`: `(-1)^k * Δ_{2k} > 0` for all
`k ∈ Finset.Icc 1 n`. -/
def IsBilharzStable (n : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ k * bilharzMinor n a b k

/-- Defining formula for `Polynomial.IsBilharzStable`. -/
theorem isBilharzStable_def (n : ℕ) (a b : ℕ → ℝ) : IsBilharzStable n a b =
    (∀ k ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ k * bilharzMinor n a b k) := rfl

/-- Equational characterization of `Polynomial.IsBilharzStable`. -/
@[simp, grind =]
theorem isBilharzStable_iff (n : ℕ) (a b : ℕ → ℝ) : IsBilharzStable n a b ↔
    ∀ k ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ k * bilharzMinor n a b k := Iff.rfl

end BilharzDefinitions

/-! ### 2. Phase Rotation Invariance and Frank Degree-Reduction Identity -/

section PhaseAndFrankReduction

/-- Block-diagonal `2k × 2k` rotation matrix with `2 × 2` blocks `[[r, -s], [s, r]]`. -/
def bilharzPhaseMatrix (r s : ℝ) (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i l ↦
    if i.val / 2 = l.val / 2 then
      if i.val % 2 = 0 then (if l.val % 2 = 0 then r else -s)
      else (if l.val % 2 = 0 then s else r)
    else 0

/-- Defining formula for `Polynomial.bilharzPhaseMatrix`. -/
theorem bilharzPhaseMatrix_def (r s : ℝ) (k : ℕ) :
    bilharzPhaseMatrix r s k = Matrix.of fun i l ↦ if i.val / 2 = l.val / 2 then
      if i.val % 2 = 0 then (if l.val % 2 = 0 then r else -s)
      else (if l.val % 2 = 0 then s else r) else 0 := rfl

/-- Entrywise evaluation of `Polynomial.bilharzPhaseMatrix`. -/
@[simp, grind =]
theorem bilharzPhaseMatrix_apply (r s : ℝ) (k : ℕ) (i l : Fin (2 * k)) :
    bilharzPhaseMatrix r s k i l = if i.val / 2 = l.val / 2 then
      if i.val % 2 = 0 then (if l.val % 2 = 0 then r else -s)
      else (if l.val % 2 = 0 then s else r) else 0 := rfl

private def splitTwoEquiv (k : ℕ) : Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma splitTwoEquiv_inl (k : ℕ) (i : Fin 2) :
    (splitTwoEquiv k (Sum.inl i)).val = i.val := rfl

private lemma splitTwoEquiv_inr (k : ℕ) (i : Fin (2 * k)) :
    (splitTwoEquiv k (Sum.inr i)).val = 2 + i.val := rfl

/-- Determinant of `Polynomial.bilharzPhaseMatrix r s k` equals `(r^2 + s^2)^k`. -/
@[simp, grind =]
theorem det_bilharzPhaseMatrix (r s : ℝ) (k : ℕ) :
    (bilharzPhaseMatrix r s k).det = (r ^ 2 + s ^ 2) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, ← Matrix.det_reindex_self (finCongr (by decide : 2 * 0 = 0)), Matrix.det_isEmpty]
  | succ k ih =>
    let e := splitTwoEquiv k
    let rot2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then r else -s) else (if j = 0 then s else r)
    have hblock :
        (bilharzPhaseMatrix r s (k + 1)).submatrix e e =
          Matrix.fromBlocks rot2 0 0 (bilharzPhaseMatrix r s k) := by
      ext (i | i) (j | j)
      · simp only [Matrix.submatrix_apply, bilharzPhaseMatrix_apply, Matrix.fromBlocks_apply₁₁,
          rot2, Matrix.of_apply, e, splitTwoEquiv_inl]
        fin_cases i <;> fin_cases j <;> simp
      · simp only [Matrix.submatrix_apply, bilharzPhaseMatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        have hi : (e (Sum.inl i)).val = i.val := rfl
        have hj : (e (Sum.inr j)).val = 2 + j.val := rfl
        exact ite_eq_right (by omega)
      · simp only [Matrix.submatrix_apply, bilharzPhaseMatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply]
        have hi : (e (Sum.inr i)).val = 2 + i.val := rfl
        have hj : (e (Sum.inl j)).val = j.val := rfl
        exact ite_eq_right (by omega)
      · have hi : (e (Sum.inr i)).val = 2 + i.val := rfl
        have hj : (e (Sum.inr j)).val = 2 + j.val := rfl
        have hd : ((e (Sum.inr i)).val / 2 = (e (Sum.inr j)).val / 2) ↔
            (i.val / 2 = j.val / 2) := by rw [hi, hj]; omega
        have hm1 : ((e (Sum.inr i)).val % 2 = 0) ↔ (i.val % 2 = 0) := by rw [hi]; omega
        have hm2 : ((e (Sum.inr j)).val % 2 = 0) ↔ (j.val % 2 = 0) := by rw [hj]; omega
        simp only [Matrix.submatrix_apply, bilharzPhaseMatrix_apply, Matrix.fromBlocks_apply₂₂,
          hd, hm1, hm2]
    rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₂₁, ih]
    have hrot2 : rot2.det = r ^ 2 + s ^ 2 := by rw [Matrix.det_fin_two]; simp [rot2]; ring
    rw [hrot2]; ring

/-- Matrix factorization for phase-rotated Bilharz matrices:
`bilharzMatrix n (r a - s b) (s a + r b) k = bilharzPhaseMatrix r s k * bilharzMatrix n a b k`. -/
theorem bilharzMatrix_phase_mul (n : ℕ) (r s : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    bilharzMatrix n (fun j ↦ r * a j - s * b j) (fun j ↦ s * a j + r * b j) k =
      bilharzPhaseMatrix r s k * bilharzMatrix n a b k := by
  ext i j; rw [Matrix.mul_apply, bilharzMatrix_apply]
  let l₀ : Fin (2 * k) := ⟨2 * (i.val / 2), by omega⟩
  let l₁ : Fin (2 * k) := ⟨2 * (i.val / 2) + 1, by omega⟩
  have hne : l₀ ≠ l₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [l₀, l₁] at hv
  have hsum : (∑ l : Fin (2 * k), bilharzPhaseMatrix r s k i l * bilharzMatrix n a b k l j) =
      bilharzPhaseMatrix r s k i l₀ * bilharzMatrix n a b k l₀ j +
        bilharzPhaseMatrix r s k i l₁ * bilharzMatrix n a b k l₁ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l₁⟩)]
    have hzero : (∑ l ∈ (Finset.univ.erase l₀).erase l₁,
        bilharzPhaseMatrix r s k i l * bilharzMatrix n a b k l j) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl1 := (Finset.mem_erase.mp hl).1
      have hl0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hdiv : i.val / 2 ≠ l.val / 2 := fun _ ↦ by
        rcases Nat.mod_two_eq_zero_or_one l.val with _ | _
        · exact hl0 (Fin.ext (by simp [l₀]; omega))
        · exact hl1 (Fin.ext (by simp [l₁]; omega))
      simp [bilharzPhaseMatrix_apply, hdiv]
    rw [hzero, add_zero]
  rw [hsum]
  simp only [bilharzPhaseMatrix_apply, bilharzMatrix_apply,
    show l₀.val / 2 = i.val / 2 by simp [l₀], show l₁.val / 2 = i.val / 2 by simp [l₁]; omega,
    show l₀.val % 2 = 0 by simp [l₀], show l₁.val % 2 = 1 by simp [l₁], ↓reduceIte, one_ne_zero]
  rcases Nat.mod_two_eq_zero_or_one i.val with hmod | hmod
  · simp only [hmod, ↓reduceIte]; split_ifs <;> ring
  · simp only [hmod, one_ne_zero, ↓reduceIte]; split_ifs <;> ring

/-- Unsigned Bilharz minor scaling under complex phase multiplication by `(r + i s)`. -/
theorem bilharzMinor_phase_mul_eq (n : ℕ) (r s : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    bilharzMinor n (fun j ↦ r * a j - s * b j) (fun j ↦ s * a j + r * b j) k =
      (r ^ 2 + s ^ 2) ^ k * bilharzMinor n a b k := by
  rw [bilharzMinor_def, bilharzMatrix_phase_mul, Matrix.det_mul, det_bilharzPhaseMatrix,
    ← bilharzMinor_def]

/-- Signed Bilharz minor scaling under complex phase multiplication by `(r + i s)`:
`(-1)^k * Δ_{2k}(a', b') = (r^2 + s^2)^k * ((-1)^k * Δ_{2k}(a, b))`. -/
theorem bilharzMinor_phase_mul (n : ℕ) (r s : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * bilharzMinor n (fun j ↦ r * a j - s * b j) (fun j ↦ s * a j + r * b j) k =
      (r ^ 2 + s ^ 2) ^ k * ((-1 : ℝ) ^ k * bilharzMinor n a b k) := by
  rw [bilharzMinor_phase_mul_eq]; ring

/-- `Polynomial.IsBilharzStable` is invariant under nonzero complex phase rotation `(r + i s)`. -/
theorem isBilharzStable_phase_mul_iff (n : ℕ) {r s : ℝ} (hrs : r ^ 2 + s ^ 2 ≠ 0) (a b : ℕ → ℝ) :
    IsBilharzStable n (fun j ↦ r * a j - s * b j) (fun j ↦ s * a j + r * b j) ↔
      IsBilharzStable n a b := by
  have hpos : ∀ k : ℕ, 0 < (r ^ 2 + s ^ 2) ^ k :=
    fun k ↦ pow_pos (lt_of_le_of_ne (by positivity) hrs.symm) k
  simp_rw [isBilharzStable_iff, bilharzMinor_phase_mul]
  exact forall₂_congr fun k _ ↦ mul_pos_iff_of_pos_left (hpos k)

private noncomputable def frankReduceStep (n k : ℕ) (a b : ℕ → ℝ) :
    ℕ → Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ
  | 0 => bilharzMatrix (n + 1) a b (k + 1)
  | t + 1 => if ht : t < k then (frankReduceStep n k a b t).updateRow ⟨2 * (t + 1), by omega⟩
      (frankReduceStep n k a b t ⟨2 * (t + 1), by omega⟩ +
        (-(b 1)⁻¹) • frankReduceStep n k a b t ⟨2 * t + 1, by omega⟩)
    else frankReduceStep n k a b t

private lemma det_frankReduceStep (n k : ℕ) (a b : ℕ → ℝ) (t : ℕ) :
    (frankReduceStep n k a b t).det = bilharzMinor (n + 1) a b (k + 1) := by
  induction t with | zero => rfl | succ t ih =>
    rw [frankReduceStep]; split_ifs with ht
    · have hne : (⟨2 * (t + 1), by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * t + 1, by omega⟩ :=
        fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
      rw [Matrix.det_updateRow_add_smul_self _ hne, ih]
    · exact ih

private lemma frankReduceStep_odd_or_gt (n k : ℕ) (a b : ℕ → ℝ) (t : ℕ)
    (i : Fin (2 * (k + 1))) (hi : i.val % 2 = 1 ∨ i.val = 0 ∨ 2 * t < i.val) :
    frankReduceStep n k a b t i = bilharzMatrix (n + 1) a b (k + 1) i := by
  induction t with | zero => rfl | succ t ih =>
    rw [frankReduceStep]; split_ifs with ht
    · have hne : i ≠ ⟨2 * (t + 1), by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; rcases hi with h1 | h0 | hgt <;> omega
      rw [Matrix.updateRow_ne hne]
      exact ih (by rcases hi with h1 | h0 | hgt <;> [left; right; right] <;> omega)
    · exact ih (by rcases hi with h1 | h0 | hgt <;> [left; right; right] <;> omega)

private lemma frankReduceStep_even_le (n k : ℕ) (a b : ℕ → ℝ) (t : ℕ) (htk : t ≤ k)
    (i iPred : Fin (2 * (k + 1))) (hpred : iPred.val + 1 = i.val)
    (himod : i.val % 2 = 0) (hile : i.val ≤ 2 * t) :
    frankReduceStep n k a b t i = bilharzMatrix (n + 1) a b (k + 1) i +
      (-(b 1)⁻¹) • bilharzMatrix (n + 1) a b (k + 1) iPred := by
  induction t with | zero => omega | succ t ih =>
    have ht : t < k := by omega
    rw [frankReduceStep, dite_eq_left ht]
    by_cases heq : i.val = 2 * (t + 1)
    · have hi_eq : i = ⟨2 * (t + 1), by omega⟩ := Fin.ext heq
      have hp_eq : iPred = ⟨2 * t + 1, by omega⟩ := Fin.ext (by simp; omega)
      conv_lhs => rw [hi_eq]
      rw [Matrix.updateRow_self, hp_eq,
        frankReduceStep_odd_or_gt n k a b t _ (Or.inr (Or.inr (by simp))),
        frankReduceStep_odd_or_gt n k a b t _ (Or.inl (by simp)), ← hi_eq]
    · have hne : i ≠ ⟨2 * (t + 1), by omega⟩ := fun h ↦ heq (congrArg Fin.val h)
      rw [Matrix.updateRow_ne hne]; exact ih (by omega) (by omega)

private lemma bilharzMatrix_apply_even (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) (i j : Fin (2 * k))
    (hm : i.val % 2 = 0) : bilharzMatrix n a b k i j =
      if i.val / 2 ≤ j.val ∧ j.val - i.val / 2 ≤ n then a (j.val - i.val / 2) else 0 := by
  simp [bilharzMatrix_apply, hm]

private lemma bilharzMatrix_apply_odd (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) (i j : Fin (2 * k))
    (hm : i.val % 2 = 1) : bilharzMatrix n a b k i j =
      if i.val / 2 ≤ j.val ∧ j.val - i.val / 2 ≤ n then b (j.val - i.val / 2) else 0 := by
  simp [bilharzMatrix_apply, hm]

/-- **Frank reduction determinant identity**: when `a 0 = 1`, `b 0 = 0`, and `b 1 ≠ 0`,
`Δ_{2(k + 1)}(n + 1; a, b) = b 1 * Δ_{2k}(n; a', b')` for all `k : ℕ`, where
`a' j = a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0)` and `b' j = b (j + 1)`. -/
theorem bilharzMinor_succ_monic (n k : ℕ) {a b : ℕ → ℝ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 0) (hb1 : b 1 ≠ 0) :
    bilharzMinor (n + 1) a b (k + 1) =
      b 1 * bilharzMinor n
        (fun j ↦ a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0))
        (fun j ↦ b (j + 1)) k := by
  let a' : ℕ → ℝ := fun j ↦ a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0)
  let b' : ℕ → ℝ := fun j ↦ b (j + 1)
  let e := splitTwoEquiv k
  let topLeft : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else a 1) else (if j = 0 then 0 else b 1)
  let topRight : Matrix (Fin 2) (Fin (2 * k)) ℝ := Matrix.of fun i j ↦
    bilharzMatrix (n + 1) a b (k + 1) (e (Sum.inl i)) (e (Sum.inr j))
  have hblock : (frankReduceStep n k a b k).submatrix e e =
      Matrix.fromBlocks topLeft topRight 0 (bilharzMatrix n a' b' k) := by
    have hinl_row : ∀ i : Fin 2, frankReduceStep n k a b k (e (Sum.inl i)) =
        bilharzMatrix (n + 1) a b (k + 1) (e (Sum.inl i)) := fun i ↦
      frankReduceStep_odd_or_gt n k a b k _ (by
        rcases Nat.mod_two_eq_zero_or_one i.val with h | h
        · right; left; simp [e, splitTwoEquiv_inl]; omega
        · left; simp [e, splitTwoEquiv_inl, h])
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, hinl_row, Matrix.fromBlocks_apply₁₁, topLeft,
        Matrix.of_apply, bilharzMatrix_apply, e, splitTwoEquiv_inl]
      fin_cases i <;> fin_cases j <;> simp [ha0, hb0]
    · simp only [Matrix.submatrix_apply, hinl_row, Matrix.fromBlocks_apply₁₂, topRight,
        Matrix.of_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hi : (e (Sum.inr i)).val = 2 + i.val := rfl
      have hj : (e (Sum.inl j)).val = j.val := rfl
      have hj_lt : j.val < 2 := j.isLt
      rcases Nat.mod_two_eq_zero_or_one i.val with hmod | hmod
      · let iPred : Fin (2 * (k + 1)) := ⟨1 + i.val, by omega⟩
        have hp : iPred.val = 1 + i.val := rfl
        have hrow := frankReduceStep_even_le n k a b k le_rfl (e (Sum.inr i)) iPred
          (by omega) (by omega) (by omega)
        rw [congrFun hrow (e (Sum.inl j))]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          bilharzMatrix_apply_even _ _ _ _ _ _ (by omega : (e (Sum.inr i)).val % 2 = 0),
          bilharzMatrix_apply_odd _ _ _ _ _ _ (by omega : iPred.val % 2 = 1)]
        by_cases h01 : i.val / 2 = 0 ∧ j.val = 1
        · have hc1 : (e (Sum.inr i)).val / 2 ≤ (e (Sum.inl j)).val ∧
              (e (Sum.inl j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1 := by omega
          have hc2 : iPred.val / 2 ≤ (e (Sum.inl j)).val ∧
              (e (Sum.inl j)).val - iPred.val / 2 ≤ n + 1 := by omega
          rw [ite_eq_left hc1, ite_eq_left hc2,
            show (e (Sum.inl j)).val - (e (Sum.inr i)).val / 2 = 0 by omega,
            show (e (Sum.inl j)).val - iPred.val / 2 = 1 by omega, ha0]; simp [hb1]
        · have hc1 : ¬ ((e (Sum.inr i)).val / 2 ≤ (e (Sum.inl j)).val ∧
              (e (Sum.inl j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1) := by rintro ⟨_, _⟩; omega
          rw [ite_eq_right hc1]
          by_cases h00 : iPred.val / 2 ≤ (e (Sum.inl j)).val ∧
              (e (Sum.inl j)).val - iPred.val / 2 ≤ n + 1
          · rw [ite_eq_left h00, show (e (Sum.inl j)).val - iPred.val / 2 = 0 by omega, hb0]; ring
          · rw [ite_eq_right h00]; ring
      · have hrow := frankReduceStep_odd_or_gt n k a b k (e (Sum.inr i)) (Or.inl (by omega))
        rw [congrFun hrow (e (Sum.inl j)),
          bilharzMatrix_apply_odd _ _ _ _ _ _ (by omega : (e (Sum.inr i)).val % 2 = 1)]
        by_cases hcond : (e (Sum.inr i)).val / 2 ≤ (e (Sum.inl j)).val ∧
            (e (Sum.inl j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1
        · rw [ite_eq_left hcond,
            show (e (Sum.inl j)).val - (e (Sum.inr i)).val / 2 = 0 by omega, hb0]
        · exact ite_eq_right hcond
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      have hi : (e (Sum.inr i)).val = 2 + i.val := rfl
      have hj : (e (Sum.inr j)).val = 2 + j.val := rfl
      rcases Nat.mod_two_eq_zero_or_one i.val with hmod | hmod
      · let iPred : Fin (2 * (k + 1)) := ⟨1 + i.val, by omega⟩
        have hp : iPred.val = 1 + i.val := rfl
        have hrow := frankReduceStep_even_le n k a b k le_rfl (e (Sum.inr i)) iPred
          (by omega) (by omega) (by omega)
        rw [congrFun hrow (e (Sum.inr j))]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          bilharzMatrix_apply_even _ _ _ _ _ _ (by omega : (e (Sum.inr i)).val % 2 = 0),
          bilharzMatrix_apply_odd _ _ _ _ _ _ (by omega : iPred.val % 2 = 1),
          bilharzMatrix_apply_even _ _ _ _ _ _ hmod]
        by_cases hmain : i.val / 2 ≤ j.val ∧ j.val - i.val / 2 ≤ n
        · have hc1 : (e (Sum.inr i)).val / 2 ≤ (e (Sum.inr j)).val ∧
              (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1 := by omega
          rw [ite_eq_left hc1, ite_eq_left hmain,
            show (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 = j.val - i.val / 2 + 1 by omega]
          by_cases h2 : j.val - i.val / 2 + 2 ≤ n + 1
          · have hc2 : iPred.val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - iPred.val / 2 ≤ n + 1 := by omega
            rw [ite_eq_left hc2,
              show (e (Sum.inr j)).val - iPred.val / 2 = j.val - i.val / 2 + 2 by omega]
            simp only [a', ite_eq_left h2]; ring
          · have hc2 : ¬ (iPred.val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - iPred.val / 2 ≤ n + 1) := by rintro ⟨_, _⟩; omega
            rw [ite_eq_right hc2]; simp only [a', ite_eq_right h2]; ring
        · by_cases heq_idx : j.val + 1 = i.val / 2
          · have hc1 : (e (Sum.inr i)).val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1 := by omega
            have hc2 : iPred.val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - iPred.val / 2 ≤ n + 1 := by omega
            rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_right hmain,
              show (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 = 0 by omega,
              show (e (Sum.inr j)).val - iPred.val / 2 = 1 by omega, ha0]; simp [hb1]
          · have hc1 : ¬ ((e (Sum.inr i)).val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1) := by rintro ⟨_, _⟩; omega
            rw [ite_eq_right hc1, ite_eq_right hmain]
            by_cases hc2 : iPred.val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - iPred.val / 2 ≤ n + 1
            · rw [ite_eq_left hc2, show (e (Sum.inr j)).val - iPred.val / 2 = 0 by omega, hb0]; ring
            · rw [ite_eq_right hc2]; ring
      · have hrow := frankReduceStep_odd_or_gt n k a b k (e (Sum.inr i)) (Or.inl (by omega))
        rw [congrFun hrow (e (Sum.inr j)),
          bilharzMatrix_apply_odd _ _ _ _ _ _ (by omega : (e (Sum.inr i)).val % 2 = 1),
          bilharzMatrix_apply_odd _ _ _ _ _ _ hmod]
        by_cases hmain : i.val / 2 ≤ j.val ∧ j.val - i.val / 2 ≤ n
        · have hc : (e (Sum.inr i)).val / 2 ≤ (e (Sum.inr j)).val ∧
              (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1 := by omega
          rw [ite_eq_left hc, ite_eq_left hmain,
            show (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 = j.val - i.val / 2 + 1 by omega]
        · by_cases heq_idx : j.val + 1 = i.val / 2
          · have hc : (e (Sum.inr i)).val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1 := by omega
            rw [ite_eq_left hc, ite_eq_right hmain,
              show (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 = 0 by omega, hb0]
          · have hc : ¬ ((e (Sum.inr i)).val / 2 ≤ (e (Sum.inr j)).val ∧
                (e (Sum.inr j)).val - (e (Sum.inr i)).val / 2 ≤ n + 1) := by rintro ⟨_, _⟩; omega
            rw [ite_eq_right hc, ite_eq_right hmain]
  rw [← det_frankReduceStep n k a b k, ← Matrix.det_submatrix_equiv_self e, hblock,
    Matrix.det_fromBlocks_zero₂₁, ← bilharzMinor_def]
  have htl : topLeft.det = b 1 := by rw [Matrix.det_fin_two]; simp [topLeft]
  rw [htl]

/-- Signed Frank reduction identity:
`(-1)^(k + 1) * Δ_{2(k + 1)}(n + 1; a, b) = (-b 1) * ((-1)^k * Δ_{2k}(n; a', b'))`. -/
theorem neg_one_pow_mul_bilharzMinor_succ_monic (n k : ℕ) {a b : ℕ → ℝ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 0) (hb1 : b 1 ≠ 0) :
    (-1 : ℝ) ^ (k + 1) * bilharzMinor (n + 1) a b (k + 1) =
      (-b 1) * ((-1 : ℝ) ^ k * bilharzMinor n
        (fun j ↦ a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0))
        (fun j ↦ b (j + 1)) k) := by
  rw [bilharzMinor_succ_monic n k ha0 hb0 hb1, pow_succ']; ring

end PhaseAndFrankReduction

/-! ### 3. General Complex Bilharz–Frank Routh–Hurwitz Theorem -/

section MainBilharzFrankTheorem

private lemma normSq_sub_mul_I_sub_add_mul_I (u v : ℂ) :
    Complex.normSq (u - Complex.I * v) - Complex.normSq (u + Complex.I * v) =
      4 * (u.re * v.im - u.im * v.re) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; ring

private lemma im_div_neg_of_ne_zero (u v : ℂ) :
    (u / (-v)).im = (u.re * v.im - u.im * v.re) / Complex.normSq v := by
  rw [div_neg, Complex.neg_im, Complex.div_im, neg_sub]; ring

private lemma im_neg_ofReal_div (w : ℝ) (z : ℂ) :
    ((-(w : ℂ)) / z).im = w * z.im / Complex.normSq z := by rw [Complex.div_im]; simp; ring

private lemma im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]

private lemma eval_real_decomp_eq_zero_iff (A B : Polynomial ℝ) (x : ℝ) :
    ((A.map (algebraMap ℝ ℂ) + C Complex.I * B.map (algebraMap ℝ ℂ)).eval (x : ℂ) = 0) ↔
      A.eval x = 0 ∧ B.eval x = 0 := by
  simp only [eval_add, eval_mul, eval_C, eval_map_algebraMap]
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, aeval_algebraMap_apply,
    Complex.coe_algebraMap]
  exact ⟨fun h ↦ ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩,
    fun ⟨hA, hB⟩ ↦ by simp [hA, hB]⟩

private lemma norm_sub_lt_norm_sub_conj {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖z - w‖ < ‖z - starRingEnd ℂ w‖ := by
  have hsq : Complex.normSq (z - w) < Complex.normSq (z - starRingEnd ℂ w) := by
    have hdiff : Complex.normSq (z - starRingEnd ℂ w) - Complex.normSq (z - w) = 4 * z.im * w.im :=
      by simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im]; ring
    nlinarith [mul_pos hz hw]
  have hsq' : ‖z - w‖ ^ 2 < ‖z - starRingEnd ℂ w‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using hsq
  nlinarith [norm_nonneg (z - w), norm_nonneg (z - starRingEnd ℂ w)]

private lemma norm_eval_lt_norm_conj_eval {A B : Polynomial ℝ}
    (hdeg : 1 ≤ ((A.map (algebraMap ℝ ℂ)) + C Complex.I * (B.map (algebraMap ℝ ℂ))).natDegree)
    (hroots : ∀ μ : ℂ,
      ((A.map (algebraMap ℝ ℂ)) + C Complex.I * (B.map (algebraMap ℝ ℂ))).eval μ = 0 →
        0 < μ.im) {z : ℂ} (hz : 0 < z.im) :
    ‖((A.map (algebraMap ℝ ℂ)) + C Complex.I * (B.map (algebraMap ℝ ℂ))).eval z‖ <
      ‖((A.map (algebraMap ℝ ℂ)) - C Complex.I * (B.map (algebraMap ℝ ℂ))).eval z‖ := by
  let P : Polynomial ℂ := A.map (algebraMap ℝ ℂ) + C Complex.I * B.map (algebraMap ℝ ℂ)
  let Pbar : Polynomial ℂ := A.map (algebraMap ℝ ℂ) - C Complex.I * B.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := fun h0 ↦ by
    change 1 ≤ P.natDegree at hdeg; rw [h0, natDegree_zero] at hdeg; omega
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : 1 ≤ P.roots.card := by rwa [← hsplits.natDegree_eq_card_roots]
  have hPbar_eq : Pbar = P.map (starRingEnd ℂ) := by
    simp only [P, Pbar, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_map, sub_eq_add_neg]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext x; simp
    rw [hcomp]; simp [Complex.conj_I, neg_mul]
  have hPbar_splits : Pbar.Splits := hPbar_eq ▸ hsplits.map (starRingEnd ℂ)
  have hPbar_roots : Pbar.roots = P.roots.map (starRingEnd ℂ) :=
    hPbar_eq ▸ hsplits.roots_map _
  have hPbar_lc : ‖Pbar.leadingCoeff‖ = ‖P.leadingCoeff‖ := by
    rw [hPbar_eq, leadingCoeff_map_of_injective (starRingEnd ℂ).injective]
    exact Complex.norm_conj _
  change ‖P.eval z‖ < ‖Pbar.eval z‖
  rw [hsplits.eval_eq_prod_roots z, hPbar_splits.eval_eq_prod_roots z, hPbar_roots,
    Multiset.map_map, norm_mul, norm_mul, hPbar_lc]
  refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP0))
  have hprod_lt : ∀ (s : Multiset ℂ), s ≠ 0 → (∀ w ∈ s, 0 < w.im) →
      ‖(s.map (z - ·)).prod‖ < ‖(s.map (fun w ↦ z - starRingEnd ℂ w)).prod‖ := by
    intro s hsne hsw; induction s using Multiset.induction_on with
    | empty => exact absurd rfl hsne
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        norm_mul, norm_mul]
      have ha_lt := norm_sub_lt_norm_sub_conj hz (hsw a (Multiset.mem_cons_self a s))
      by_cases hs0 : s = 0
      · subst hs0; simpa using ha_lt
      · exact mul_lt_mul'' ha_lt (ih hs0 fun w hw ↦ hsw w (Multiset.mem_cons_of_mem hw))
          (norm_nonneg _) (norm_nonneg _)
  exact hprod_lt P.roots (Multiset.card_pos.mp (by omega))
    fun w hw ↦ hroots w (isRoot_of_mem_roots hw)

private lemma im_realPart_div_neg_imagPart_pos_of_forall_im_pos {A B : Polynomial ℝ}
    (hdeg : 1 ≤ ((A.map (algebraMap ℝ ℂ)) + C Complex.I * (B.map (algebraMap ℝ ℂ))).natDegree)
    (hroots : ∀ μ : ℂ,
      ((A.map (algebraMap ℝ ℂ)) + C Complex.I * (B.map (algebraMap ℝ ℂ))).eval μ = 0 →
        0 < μ.im) {z : ℂ} (hz : 0 < z.im) :
    B.aeval z ≠ 0 ∧ 0 < (A.aeval z / (-B.aeval z)).im := by
  have hlt := norm_eval_lt_norm_conj_eval hdeg hroots hz
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_map_algebraMap] at hlt
  have hsq : Complex.normSq (A.aeval z + Complex.I * B.aeval z) <
      Complex.normSq (A.aeval z - Complex.I * B.aeval z) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg (A.aeval z + Complex.I * B.aeval z)]) hlt
  have hdiff : 0 < 4 * ((A.aeval z).re * (B.aeval z).im - (A.aeval z).im * (B.aeval z).re) := by
    linarith [normSq_sub_mul_I_sub_add_mul_I (A.aeval z) (B.aeval z)]
  have hBne : B.aeval z ≠ 0 := fun h0 ↦ by simp [h0] at hdiff
  refine ⟨hBne, ?_⟩; rw [im_div_neg_of_ne_zero]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hBne)

private lemma eval_ne_zero_of_im_neg_of_upper {A B : Polynomial ℝ}
    (hupper : ∀ z : ℂ, 0 < z.im → B.aeval z ≠ 0 ∧ 0 < (A.aeval z / (-B.aeval z)).im)
    {μ : ℂ} (hμ_lt : μ.im < 0) :
    ((A.map (algebraMap ℝ ℂ)) + C Complex.I * (B.map (algebraMap ℝ ℂ))).eval μ ≠ 0 := by
  intro hμ; obtain ⟨hBc_ne, hpos_c⟩ := hupper (starRingEnd ℂ μ) (by simpa using hμ_lt)
  have hBμ_ne : B.aeval μ ≠ 0 := fun h0 ↦ hBc_ne (by rw [Polynomial.aeval_conj, h0, map_zero])
  have hconj_val : A.aeval μ / (-B.aeval μ) =
      starRingEnd ℂ (A.aeval (starRingEnd ℂ μ) / (-B.aeval (starRingEnd ℂ μ))) := by
    rw [map_div₀, map_neg, Polynomial.aeval_conj, Polynomial.aeval_conj]; simp
  have him_neg : (A.aeval μ / (-B.aeval μ)).im < 0 := by
    rw [hconj_val, Complex.conj_im]; exact neg_lt_zero.mpr hpos_c
  simp only [eval_add, eval_mul, eval_C, eval_map_algebraMap] at hμ
  have hratio : A.aeval μ / (-B.aeval μ) = Complex.I := by
    have h1 : A.aeval μ = Complex.I * (-B.aeval μ) := by linear_combination hμ
    rw [h1, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hBμ_ne)]
  rw [hratio, Complex.I_im] at him_neg; linarith

private lemma complexPolyImagPart_shift_eq (n : ℕ) {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    complexPolyImagPart n (fun j ↦ b (j + 1)) = complexPolyImagPart (n + 1) b := by
  ext k; rw [coeff_complexPolyImagPart, coeff_complexPolyImagPart]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, ite_eq_left (by omega : k ≤ n + 1)]; congr 1; omega
  · by_cases hkn1 : k = n + 1
    · subst hkn1; rw [ite_eq_right hkn, ite_eq_left le_rfl, Nat.sub_self, hb0]
    · rw [ite_eq_right hkn, ite_eq_right (by omega : ¬ k ≤ n + 1)]

private lemma complexPolyRealPart_frank_eq (n : ℕ) {a b : ℕ → ℝ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 0) (hb1 : b 1 ≠ 0) :
    complexPolyRealPart n
        (fun j ↦ a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0)) =
      complexPolyRealPart (n + 1) a - C (b 1)⁻¹ * X * complexPolyImagPart (n + 1) b := by
  ext k; rw [coeff_complexPolyRealPart, coeff_sub, coeff_complexPolyRealPart, mul_assoc,
    coeff_C_mul]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, ite_eq_left (by omega : k ≤ n + 1)]
    cases k with
    | zero =>
      simp only [Nat.sub_zero, coeff_X_mul_zero, mul_zero, sub_zero]
      rw [ite_eq_right (by omega : ¬ (n + 2 ≤ n + 1))]; ring
    | succ k =>
      rw [coeff_X_mul, coeff_complexPolyImagPart, ite_eq_left (by omega : k ≤ n + 1),
        ite_eq_left (by omega : n - (k + 1) + 2 ≤ n + 1)]
      rw [show n - (k + 1) + 1 = n + 1 - (k + 1) by omega,
        show n - (k + 1) + 2 = n + 1 - k by omega]
  · by_cases hkn1 : k = n + 1
    · subst hkn1; rw [ite_eq_right hkn, ite_eq_left le_rfl, Nat.sub_self, ha0, coeff_X_mul,
        coeff_complexPolyImagPart, ite_eq_left (by omega : n ≤ n + 1),
        show n + 1 - n = 1 by omega, inv_mul_cancel₀ hb1, sub_self]
    · rw [ite_eq_right hkn, ite_eq_right (by omega : ¬ k ≤ n + 1)]
      cases k with
      | zero => exact absurd (Nat.zero_le n) hkn
      | succ k =>
        rw [coeff_X_mul, coeff_complexPolyImagPart]; by_cases hkeq : k = n + 1
        · subst hkeq; rw [ite_eq_left le_rfl, Nat.sub_self, hb0, mul_zero, sub_zero]
        · rw [ite_eq_right (by omega : ¬ (k ≤ n + 1)), mul_zero, sub_zero]

private lemma rootMultiplicity_eq_one_and_residue_pos {A R₀ : Polynomial ℝ}
    (hR₀ : R₀ ≠ 0) {r : ℝ} (hr : R₀.IsRoot r) (hAr : A.eval r ≠ 0)
    (hpos : ∀ z : ℂ, 0 < z.im → R₀.aeval z ≠ 0 ∧ 0 < (A.aeval z / R₀.aeval z).im) :
    R₀.rootMultiplicity r = 1 ∧ 0 < -(A.eval r / R₀.derivative.eval r) := by
  obtain ⟨H, hR₀_eq, hndvd⟩ := R₀.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR₀ r
  set p := R₀.rootMultiplicity r; have hp_pos : 1 ≤ p := (rootMultiplicity_pos hR₀).mpr hr
  have hHr : H.eval r ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
  set c₀ : ℝ := A.eval r / H.eval r; have hc₀ : c₀ ≠ 0 := div_ne_zero hAr hHr
  have hcont : ContinuousAt (fun z : ℂ ↦ A.aeval z / H.aeval z) (r : ℂ) := by
    have hA_c : Continuous fun z : ℂ ↦ A.aeval z := by
      simp_rw [aeval_def, eval₂_eq_eval_map]; exact (A.map (algebraMap ℝ ℂ)).continuous
    have hH_c : Continuous fun z : ℂ ↦ H.aeval z := by
      simp_rw [aeval_def, eval₂_eq_eval_map]; exact (H.map (algebraMap ℝ ℂ)).continuous
    refine hA_c.continuousAt.div hH_c.continuousAt ?_
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply]; exact Complex.ofReal_ne_zero.mpr hHr
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (|c₀| / 2) (by positivity)
  have h_sector : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      0 < ((c₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ p).im + |c₀| / 2 := by
    intro θ hθ0 hθpi; set ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
    set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I); set z : ℂ := (r : ℂ) + (ε : ℂ) * w
    have hw_eq : w = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      dsimp only [w]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, hw_eq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
          zero_add]; rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg w]
    have hw_im : w.im = Real.sin θ := by
      rw [hw_eq]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    have hz_im : 0 < z.im := by
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add, hw_im]
      exact mul_pos hε_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
    have hz_dist : dist z (r : ℂ) < δ := by
      rw [dist_eq_norm, show z - (r : ℂ) = (ε : ℂ) * w by simp [z], norm_mul, hw_norm, mul_one,
        Complex.norm_of_nonneg hε_pos.le]; exact half_lt_self hδ_pos
    have hg_close : ‖A.aeval z / H.aeval z - (c₀ : ℂ)‖ < |c₀| / 2 := by
      have hg0 : A.aeval (r : ℂ) / H.aeval (r : ℂ) = (c₀ : ℂ) := by
        rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, aeval_algebraMap_apply]; simp [c₀]
      simpa [dist_eq_norm, hg0] using hδ hz_dist
    obtain ⟨hR₀z_ne, him_pos⟩ := hpos z hz_im; have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hR₀z_eq : R₀.aeval z = ((ε : ℂ) * w) ^ p * H.aeval z := by
      have hsub : z - (r : ℂ) = (ε : ℂ) * w := by simp [z]
      simpa [map_mul, map_pow, map_sub, aeval_X, aeval_C, hsub] using congrArg (aeval z) hR₀_eq
    have hHz_ne : H.aeval z ≠ 0 := fun h0 ↦ hR₀z_ne (by rw [hR₀z_eq, h0, mul_zero])
    have hscale : ((ε : ℂ) ^ p) * (A.aeval z / R₀.aeval z) =
        (A.aeval z / H.aeval z) * (w⁻¹) ^ p := by
      rw [hR₀z_eq, mul_pow, inv_pow]
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      field_simp [hεC, hw_ne, hHz_ne]
    have hpos_scaled : 0 < ((A.aeval z / H.aeval z) * (w⁻¹) ^ p).im := by
      rw [← hscale, show ((ε : ℂ) ^ p) = ((ε ^ p : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
      exact mul_pos (pow_pos hε_pos p) him_pos
    have herr_bound : |((A.aeval z / H.aeval z - (c₀ : ℂ)) * (w⁻¹) ^ p).im| < |c₀| / 2 := calc
      |((A.aeval z / H.aeval z - (c₀ : ℂ)) * (w⁻¹) ^ p).im|
          ≤ ‖(A.aeval z / H.aeval z - (c₀ : ℂ)) * (w⁻¹) ^ p‖ := Complex.abs_im_le_norm _
      _ = ‖A.aeval z / H.aeval z - (c₀ : ℂ)‖ := by simp [hw_norm]
      _ < |c₀| / 2 := hg_close
    have hdecomp : ((A.aeval z / H.aeval z) * (w⁻¹) ^ p).im =
        ((c₀ : ℂ) * (w⁻¹) ^ p).im + ((A.aeval z / H.aeval z - (c₀ : ℂ)) * (w⁻¹) ^ p).im := by
      rw [← Complex.add_im, ← add_mul]; simp
    linarith [(abs_lt.mp herr_bound).2]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc₀_neg : c₀ < 0 := by
    have hs1 := h_sector (Real.pi / (2 * (p : ℝ))) (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hp1])
    have hpow1 : (Complex.exp (((Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ p =
        Complex.I := by
      rw [← Complex.exp_natCast_mul]
      have harg : (p : ℂ) * (((Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) / 2 * Complex.I := by push_cast; field_simp [hpC]
      rw [harg, Complex.exp_pi_div_two_mul_I]
    rw [inv_pow, hpow1, Complex.inv_I] at hs1
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero] at hs1
    by_contra hge; push Not at hge; rw [abs_of_pos (lt_of_le_of_ne hge hc₀.symm)] at hs1; linarith
  have hp_eq_one : p = 1 := by
    by_contra hne1; have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
    have hs2 := h_sector (3 * Real.pi / (2 * (p : ℝ))) (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hp2])
    have hpow2 : (Complex.exp (((3 * Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ p =
        -Complex.I := by
      rw [← Complex.exp_natCast_mul]
      have harg : (p : ℂ) * (((3 * Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) * Complex.I := by
        push_cast; field_simp [hpC]; ring
      rw [harg, Complex.exp_add_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    rw [inv_pow, hpow2, inv_neg, Complex.inv_I, neg_neg] at hs2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero] at hs2; rw [abs_of_neg hc₀_neg] at hs2; linarith
  refine ⟨hp_eq_one, ?_⟩
  have hR₀_lin : R₀ = (X - C r) * H := by simpa [p, hp_eq_one] using hR₀_eq
  have hderiv : R₀.derivative.eval r = H.eval r := by
    rw [hR₀_lin, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, add_zero]
  rw [hderiv]; linarith [hc₀_neg]

private lemma im_div_pos_of_simple_real_roots {A' R₀ : Polynomial ℝ}
    (hR₀ : R₀ ≠ 0) (hR₀_deg : 1 ≤ R₀.natDegree) (hA'_deg : A'.natDegree ≤ R₀.natDegree)
    (hreal : ∀ z : ℂ, R₀.aeval z = 0 → z.im = 0)
    (hsimple : ∀ r : ℝ, R₀.IsRoot r →
      R₀.rootMultiplicity r = 1 ∧ 0 < -(A'.eval r / R₀.derivative.eval r))
    {z : ℂ} (hz : 0 < z.im) :
    R₀.aeval z ≠ 0 ∧ 0 < (A'.aeval z / R₀.aeval z).im := by
  have hR₀_splits : R₀.Splits := (IsAlgClosed.splits _).of_splits_map (algebraMap ℝ ℂ) fun w hw ↦
    ⟨w.re, Complex.ext rfl (by
      have hw0 : R₀.aeval w = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]; exact isRoot_of_mem_roots hw
      simp [hreal w hw0])⟩
  have hnodup : R₀.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro r
    by_cases hr : r ∈ R₀.roots
    · rw [count_roots]; exact (hsimple r (isRoot_of_mem_roots hr)).1.le
    · rw [Multiset.count_eq_zero_of_notMem hr]; exact zero_le_one
  let S : Finset ℝ := R₀.roots.toFinset
  have hS_val : S.val = R₀.roots := Multiset.dedup_eq_self.mpr hnodup
  have hS_card : S.card = R₀.natDegree := by
    change S.val.card = R₀.natDegree; rw [hS_val, hR₀_splits.natDegree_eq_card_roots]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hR₀_prod : R₀ = C R₀.leadingCoeff * ∏ s ∈ S, (X - C s) := by
    conv_lhs => rw [hR₀_splits.eq_prod_roots, ← hS_val]
    conv_rhs => rw [Finset.prod_eq_multiset_prod]
  let H : ℝ → Polynomial ℝ := fun r ↦ C R₀.leadingCoeff * ∏ s ∈ S.erase r, (X - C s)
  have hR₀_factor : ∀ r ∈ S, R₀ = (X - C r) * H r := fun r hr ↦ by
    rw [hR₀_prod, ← Finset.mul_prod_erase S _ hr]; dsimp only [H]; ring
  have hH_eval : ∀ r ∈ S, (H r).eval r = R₀.derivative.eval r := fun r hr ↦ by
    rw [hR₀_factor r hr, derivative_mul, derivative_X_sub_C, one_mul]; simp
  have hH_deg : ∀ r ∈ S, (H r).natDegree < R₀.natDegree := fun r hr ↦ by
    have hle := natDegree_prod_le (S.erase r) (fun s ↦ X - C s)
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hr] at hle
    have hmul := (natDegree_C_mul_le R₀.leadingCoeff _).trans hle; dsimp [H]; omega
  let d : ℝ := A'.coeff R₀.natDegree / R₀.leadingCoeff
  let w : ℝ → ℝ := fun r ↦ -(A'.eval r / R₀.derivative.eval r)
  have hw_pos : ∀ r ∈ S, 0 < w r :=
    fun r hr ↦ (hsimple r (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))).2
  let F : Polynomial ℝ := (A' - C d * R₀) - ∑ r ∈ S, C (-w r) * H r
  have hF_coeff : ∀ k ≥ R₀.natDegree, F.coeff k = 0 := by
    intro k hk; have hlc : R₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hR₀
    have hsum_coeff : (∑ r ∈ S, C (-w r) * H r).coeff k = 0 := by
      rw [finsetSum_coeff]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hH_deg r hr) hk), mul_zero]
    rw [coeff_sub, coeff_sub, coeff_C_mul, hsum_coeff, sub_zero]
    by_cases hkeq : k = R₀.natDegree
    · subst hkeq; dsimp [d]; rw [div_mul_cancel₀ _ hlc, sub_self]
    · have hkgt : R₀.natDegree < k := lt_of_le_of_ne hk (Ne.symm hkeq)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA'_deg hkgt),
        coeff_eq_zero_of_natDegree_lt hkgt, mul_zero, sub_zero]
  have hF_roots : ∀ t ∈ S, F.eval t = 0 := fun t ht ↦ by
    have ht_root : R₀.eval t = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht)
    have hsum_eval : (∑ r ∈ S, C (-w r) * H r).eval t = A'.eval t := by
      rw [eval_finsetSum, Finset.sum_eq_single t]
      · have hderiv_ne : R₀.derivative.eval t ≠ 0 :=
          fun h0 ↦ by have hw0 := hw_pos t ht; simp [w, h0] at hw0
        rw [eval_mul, eval_C, hH_eval t ht]; dsimp [w]; field_simp [hderiv_ne]
      · intro r _ hne; have hmem := Finset.mem_erase.mpr ⟨hne.symm, ht⟩
        rw [eval_mul, eval_C, show (H r).eval t = 0 from by
          dsimp [H]; rw [eval_mul, eval_C, eval_prod, Finset.prod_eq_zero hmem (by simp), mul_zero],
          mul_zero]
      · exact fun hnot ↦ absurd ht hnot
    simp only [F, eval_sub, eval_mul, eval_C, ht_root, mul_zero, sub_zero, hsum_eval, sub_self]
  have hF_zero : F = 0 := by
    by_contra hF0
    have hle : S.val ≤ F.roots := by
      rw [Multiset.le_iff_count]; intro t; by_cases ht : t ∈ S
      · rw [hS_val, Multiset.count_eq_one_of_mem hnodup (Multiset.mem_toFinset.mp ht)]
        exact Multiset.count_pos.mpr ((mem_roots hF0).mpr (hF_roots t ht))
      · rw [hS_val, Multiset.count_eq_zero.mpr (fun hm ↦ ht (Multiset.mem_toFinset.mpr hm))]
        exact Nat.zero_le _
    have hcard_le : S.card ≤ F.natDegree := (Multiset.card_le_card hle).trans (card_roots' F)
    have hdeg_lt : F.natDegree < R₀.natDegree := by
      by_contra hge; push Not at hge; exact leadingCoeff_ne_zero.mpr hF0 (hF_coeff F.natDegree hge)
    omega
  have hA'_decomp : A' = C d * R₀ + ∑ r ∈ S, C (-w r) * H r := by
    dsimp [F] at hF_zero; linear_combination hF_zero
  have hR₀z_ne : R₀.aeval z ≠ 0 := fun h0 ↦ by linarith [hreal z h0]
  refine ⟨hR₀z_ne, ?_⟩
  have hzr_ne : ∀ r : ℝ, z - (r : ℂ) ≠ 0 :=
    fun r h0 ↦ by have him := congrArg Complex.im h0; simp at him; linarith
  have hfrac : A'.aeval z / R₀.aeval z = (d : ℂ) + ∑ r ∈ S, (-(w r : ℂ)) / (z - (r : ℂ)) := by
    conv_lhs => rw [hA'_decomp]
    rw [map_add, map_mul, aeval_C, map_sum, add_div, mul_div_cancel_right₀ _ hR₀z_ne]
    congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hfac := congrArg (aeval z) (hR₀_factor r hr)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at hfac
    have hHz_ne : (H r).aeval z ≠ 0 := fun h0 ↦ hR₀z_ne (by rw [hfac, h0, mul_zero])
    rw [map_mul, aeval_C, hfac]; field_simp [hzr_ne r, hHz_ne]
    simp only [Complex.coe_algebraMap, map_neg]; ring
  rw [hfrac, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_sum]
  refine Finset.sum_pos (fun r hr ↦ ?_) hS_ne
  rw [im_neg_ofReal_div (w r) (z - (r : ℂ))]
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact div_pos (mul_pos (hw_pos r hr) hz) (Complex.normSq_pos.mpr (hzr_ne r))

private lemma forall_im_pos_phase_step {k : ℕ}
    (hmonic : ∀ {c d : ℕ → ℝ}, c 0 = 1 → d 0 = 0 →
      ((∀ μ : ℂ, (complexPoly k c d).eval μ = 0 → 0 < μ.im) ↔
        ∀ j ∈ Finset.Icc 1 k, 0 < (-1 : ℝ) ^ j * bilharzMinor k c d j))
    {c d : ℕ → ℝ} (hlead : (c 0 : ℂ) + Complex.I * (d 0 : ℂ) ≠ 0) :
    (∀ μ : ℂ, (complexPoly k c d).eval μ = 0 → 0 < μ.im) ↔
      ∀ j ∈ Finset.Icc 1 k, 0 < (-1 : ℝ) ^ j * bilharzMinor k c d j := by
  set z₀ : ℂ := (c 0 : ℂ) + Complex.I * (d 0 : ℂ)
  let r : ℝ := (z₀⁻¹).re; let s : ℝ := (z₀⁻¹).im
  let c' : ℕ → ℝ := fun j ↦ r * c j - s * d j; let d' : ℕ → ℝ := fun j ↦ s * c j + r * d j
  have hz₀_inv : (r : ℂ) + Complex.I * (s : ℂ) = z₀⁻¹ := by
    simpa [r, s, mul_comm] using Complex.re_add_im (z₀⁻¹)
  have hrot0 : (c' 0 : ℂ) + Complex.I * (d' 0 : ℂ) = 1 := by
    have hmul : ((r : ℂ) + Complex.I * (s : ℂ)) * z₀ = (c' 0 : ℂ) + Complex.I * (d' 0 : ℂ) := by
      simp only [c', d', z₀]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [← hmul, hz₀_inv, inv_mul_cancel₀ hlead]
  have hc'0 : c' 0 = 1 := by simpa using congrArg Complex.re hrot0
  have hd'0 : d' 0 = 0 := by simpa using congrArg Complex.im hrot0
  have hpoly_eq : complexPoly k c' d' = C (z₀⁻¹) * complexPoly k c d := by
    rw [← hz₀_inv]; exact complexPoly_phase_mul k r s c d
  have hroots_iff : (∀ μ : ℂ, (complexPoly k c d).eval μ = 0 → 0 < μ.im) ↔
      (∀ μ : ℂ, (complexPoly k c' d').eval μ = 0 → 0 < μ.im) := by
    simp only [hpoly_eq, eval_mul, eval_C, mul_eq_zero, inv_ne_zero hlead, false_or]
  have hrs_pos : 0 < r ^ 2 + s ^ 2 := by
    have hnorm : r ^ 2 + s ^ 2 = Complex.normSq (z₀⁻¹) := by rw [Complex.normSq_apply, sq, sq]
    rw [hnorm]; exact Complex.normSq_pos.mpr (inv_ne_zero hlead)
  have hminors_iff : (∀ j ∈ Finset.Icc 1 k, 0 < (-1 : ℝ) ^ j * bilharzMinor k c' d' j) ↔
      (∀ j ∈ Finset.Icc 1 k, 0 < (-1 : ℝ) ^ j * bilharzMinor k c d j) := by
    refine forall₂_congr fun j _ ↦ ?_
    rw [bilharzMinor_phase_mul k r s c d j]; exact mul_pos_iff_of_pos_left (pow_pos hrs_pos j)
  rw [hroots_iff, ← hminors_iff]; exact hmonic hc'0 hd'0

private lemma multiset_sum_pos_of_ne_zero {s : Multiset ℝ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons x s ih =>
    rw [Multiset.sum_cons]; have hx := hpos x (Multiset.mem_cons_self x s)
    by_cases hs0 : s = 0
    · subst hs0; simpa using hx
    · exact add_pos hx (ih hs0 fun y hy ↦ hpos y (Multiset.mem_cons_of_mem hy))

private lemma monic_frank_step_mpr {n : ℕ} (hn_pos : 0 < n) {a b : ℕ → ℝ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 0)
    (hIH_gen : ∀ {c d : ℕ → ℝ}, (c 0 : ℂ) + Complex.I * (d 0 : ℂ) ≠ 0 →
      ((∀ μ : ℂ, (complexPoly n c d).eval μ = 0 → 0 < μ.im) ↔
        ∀ j ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ j * bilharzMinor n c d j))
    (hB : ∀ k ∈ Finset.Icc 1 (n + 1), 0 < (-1 : ℝ) ^ k * bilharzMinor (n + 1) a b k) :
    ∀ μ : ℂ, (complexPoly (n + 1) a b).eval μ = 0 → 0 < μ.im := by
  let P := complexPoly (n + 1) a b; let A := complexPolyRealPart (n + 1) a
  let B := complexPolyImagPart (n + 1) b
  let a' : ℕ → ℝ := fun j ↦ a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0)
  let b' : ℕ → ℝ := fun j ↦ b (j + 1)
  let Q := complexPoly n a' b'; let A' := complexPolyRealPart n a'
  let B' := complexPolyImagPart n b'
  have hP_decomp : P = A.map (algebraMap ℝ ℂ) + C Complex.I * B.map (algebraMap ℝ ℂ) :=
    complexPoly_eq_map_add_I_mul_map (n + 1) a b
  have hQ_decomp : Q = A'.map (algebraMap ℝ ℂ) + C Complex.I * B'.map (algebraMap ℝ ℂ) :=
    complexPoly_eq_map_add_I_mul_map n a' b'
  have hB_eq : B' = B := complexPolyImagPart_shift_eq n hb0
  have h1 : 0 < -b 1 := by
    have h := hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [pow_one, bilharzMinor_one_monic (by omega) ha0 hb0] at h; linarith
  have hb1_ne : b 1 ≠ 0 := by linarith
  have hIH_minors : ∀ j ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ j * bilharzMinor n a' b' j := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    have hpos_succ := hB (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [neg_one_pow_mul_bilharzMinor_succ_monic n j ha0 hb0 hb1_ne] at hpos_succ
    exact (mul_pos_iff_of_pos_left h1).mp hpos_succ
  have hQ_lead : (a' 0 : ℂ) + Complex.I * (b' 0 : ℂ) ≠ 0 :=
    fun h0 ↦ hb1_ne (by simpa [b'] using congrArg Complex.im h0)
  have hQ_roots : ∀ μ : ℂ, Q.eval μ = 0 → 0 < μ.im := (hIH_gen hQ_lead).mpr hIH_minors
  have hQ_deg : Q.natDegree = n := natDegree_complexPoly_eq_of_ne_zero hQ_lead
  have hA'_eq : A' = A - C (b 1)⁻¹ * X * B := complexPolyRealPart_frank_eq n ha0 hb0 hb1_ne
  have hP_upper : ∀ z : ℂ, 0 < z.im → B.aeval z ≠ 0 ∧ 0 < (A.aeval z / (-B.aeval z)).im := by
    have hQ_deg_pos :
        1 ≤ (A'.map (algebraMap ℝ ℂ) + C Complex.I * B'.map (algebraMap ℝ ℂ)).natDegree := by
      rw [← hQ_decomp, hQ_deg]; exact hn_pos
    intro z hz
    obtain ⟨hB'ne, hQ_im⟩ := im_realPart_div_neg_imagPart_pos_of_forall_im_pos hQ_deg_pos
      (fun μ hμ ↦ hQ_roots μ (by rw [hQ_decomp]; exact hμ)) hz
    rw [hB_eq] at hB'ne hQ_im; refine ⟨hB'ne, ?_⟩
    have hratio : A.aeval z / (-B.aeval z) = A'.aeval z / (-B.aeval z) + z / (-b 1 : ℂ) := by
      conv_lhs => rw [show A = A' + C (b 1)⁻¹ * X * B by rw [hA'_eq]; ring]
      simp only [map_add, map_mul, aeval_C, aeval_X, map_inv₀, Complex.coe_algebraMap]
      have hb1C : (b 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb1_ne
      field_simp [hB'ne, hb1C]; ring
    rw [hratio, Complex.add_im]
    refine add_pos hQ_im ?_
    rw [show (-b 1 : ℂ) = ((-b 1 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    exact div_pos hz h1
  intro μ hμ; by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with him0 | hlt
  · have hμR : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [show complexPoly (n + 1) a b = P from rfl, hP_decomp, hμR,
      eval_real_decomp_eq_zero_iff] at hμ
    have hA'0 : A'.eval μ.re = 0 := by
      rw [hA'_eq, eval_sub, eval_mul, eval_mul, eval_C, eval_X, hμ.2, mul_zero, sub_zero, hμ.1]
    simpa using hQ_roots (μ.re : ℂ) (by
      rw [hQ_decomp, hB_eq, eval_real_decomp_eq_zero_iff]; exact ⟨hA'0, hμ.2⟩)
  · exact eval_ne_zero_of_im_neg_of_upper hP_upper hlt (hP_decomp ▸ hμ)

private theorem forall_im_pos_of_complexPoly_monic_iff :
    ∀ {n : ℕ}, 0 < n → ∀ {a b : ℕ → ℝ}, a 0 = 1 → b 0 = 0 →
      ((∀ μ : ℂ, (complexPoly n a b).eval μ = 0 → 0 < μ.im) ↔
        ∀ k ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ k * bilharzMinor n a b k)
  | 0, hn, _, _, _, _ => absurd hn (lt_irrefl 0)
  | 1, _, a, b, ha0, hb0 => by
    have hP : complexPoly 1 a b = X + C ((a 1 : ℂ) + Complex.I * (b 1 : ℂ)) := by
      rw [complexPoly_one, ha0, hb0]; simp
    refine ⟨fun h k hk ↦ ?_, fun h μ hμ ↦ ?_⟩
    · have hk1 : k = 1 := by rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; omega
      subst hk1; rw [pow_one, bilharzMinor_one_monic le_rfl ha0 hb0]
      have hroot : (complexPoly 1 a b).eval (-((a 1 : ℂ) + Complex.I * (b 1 : ℂ))) = 0 := by
        rw [hP, eval_add, eval_X, eval_C, neg_add_cancel]
      simpa using h _ hroot
    · have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      rw [pow_one, bilharzMinor_one_monic le_rfl ha0 hb0] at h1
      rw [hP, eval_add, eval_X, eval_C] at hμ; rw [eq_neg_of_add_eq_zero_left hμ]; simpa using h1
  | m + 2, _, a, b, ha0, hb0 => by
    set n : ℕ := m + 1; have hn_pos : 0 < n := Nat.succ_pos m
    let P := complexPoly (n + 1) a b; let A := complexPolyRealPart (n + 1) a
    let B := complexPolyImagPart (n + 1) b
    have hP_decomp : P = A.map (algebraMap ℝ ℂ) + C Complex.I * B.map (algebraMap ℝ ℂ) :=
      complexPoly_eq_map_add_I_mul_map (n + 1) a b
    have hP_monic : P.Monic := complexPoly_monic ha0 hb0
    have hP_deg : P.natDegree = n + 1 := natDegree_complexPoly_eq_of_ne_zero (by simp [ha0, hb0])
    let a' : ℕ → ℝ := fun j ↦ a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0)
    let b' : ℕ → ℝ := fun j ↦ b (j + 1)
    let Q := complexPoly n a' b'; let A' := complexPolyRealPart n a'
    let B' := complexPolyImagPart n b'
    have hQ_decomp : Q = A'.map (algebraMap ℝ ℂ) + C Complex.I * B'.map (algebraMap ℝ ℂ) :=
      complexPoly_eq_map_add_I_mul_map n a' b'
    have hB_eq : B' = B := complexPolyImagPart_shift_eq n hb0
    have hIH_gen : ∀ {c d : ℕ → ℝ}, (c 0 : ℂ) + Complex.I * (d 0 : ℂ) ≠ 0 →
        ((∀ μ : ℂ, (complexPoly n c d).eval μ = 0 → 0 < μ.im) ↔
          ∀ j ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ j * bilharzMinor n c d j) :=
      forall_im_pos_phase_step fun hc hd ↦ forall_im_pos_of_complexPoly_monic_iff hn_pos hc hd
    refine ⟨fun hP ↦ ?_, monic_frank_step_mpr hn_pos ha0 hb0 hIH_gen⟩
    have hP' : ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ) + C Complex.I * B.map (algebraMap ℝ ℂ)).eval μ =
        0 → 0 < μ.im := fun μ hμ ↦
      hP μ (by rw [show complexPoly (n + 1) a b = P from rfl, hP_decomp]; exact hμ)
    have hsplits : P.Splits := IsAlgClosed.splits P
    have hroots_ne : P.roots ≠ 0 :=
      Multiset.card_pos.mp (by rw [← hsplits.natDegree_eq_card_roots, hP_deg]; omega)
    have hnext := hsplits.nextCoeff_eq_neg_sum_roots_of_monic hP_monic
    have hnext_val : P.nextCoeff = (a 1 : ℂ) + Complex.I * (b 1 : ℂ) := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hP_deg]
      simp only [P, Nat.add_sub_cancel, coeff_complexPoly, ite_eq_left (by omega : n ≤ n + 1),
        show n + 1 - n = 1 by omega]
    have hb1_neg : b 1 < 0 := by
      have him : b 1 = -(P.roots.map Complex.im).sum := by
        have h := congrArg Complex.im (hnext_val.symm.trans hnext)
        simpa [im_multiset_sum] using h
      rw [him, neg_lt_zero]; refine multiset_sum_pos_of_ne_zero (by simpa using hroots_ne) ?_
      intro x hx; obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
      exact hP μ (isRoot_of_mem_roots hμ)
    have hneg_b1_pos : 0 < -b 1 := neg_pos.mpr hb1_neg
    have hb1_ne : b 1 ≠ 0 := hb1_neg.ne
    have hA'_eq : A' = A - C (b 1)⁻¹ * X * B := complexPolyRealPart_frank_eq n ha0 hb0 hb1_ne
    let R₀ : Polynomial ℝ := -B
    have hR₀_deg : R₀.natDegree = n := by
      have hlc : B'.coeff n ≠ 0 := by
        rw [coeff_complexPolyImagPart, ite_eq_left le_rfl, Nat.sub_self]; exact hb1_ne
      have hdegB' : B'.natDegree = n :=
        le_antisymm (natDegree_complexPolyImagPart_le n b') (le_natDegree_of_ne_zero hlc)
      rw [show R₀ = -B' by simp [R₀, hB_eq], natDegree_neg, hdegB']
    have hR₀_ne : R₀ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hR₀_deg; omega
    have hupper : ∀ z : ℂ, 0 < z.im → R₀.aeval z ≠ 0 ∧ 0 < (A.aeval z / R₀.aeval z).im := by
      have hP_deg_pos :
          1 ≤ (A.map (algebraMap ℝ ℂ) + C Complex.I * B.map (algebraMap ℝ ℂ)).natDegree := by
        rw [← hP_decomp, hP_deg]; exact Nat.succ_pos _
      intro z hz; simpa [R₀, map_neg] using
        im_realPart_div_neg_imagPart_pos_of_forall_im_pos hP_deg_pos hP' hz
    have hR₀_real : ∀ z : ℂ, R₀.aeval z = 0 → z.im = 0 := fun z hz ↦ by
      by_contra hne0; rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact (hupper (starRingEnd ℂ z) (by simpa using hlt)).1
          (by rw [Polynomial.aeval_conj, hz, map_zero])
      · exact (hupper z hgt).1 hz
    have hsimple : ∀ r : ℝ, R₀.IsRoot r →
        R₀.rootMultiplicity r = 1 ∧ 0 < -(A'.eval r / R₀.derivative.eval r) := by
      intro r hr; have hBr : B.eval r = 0 := by simpa [R₀] using hr
      have hAr : A.eval r ≠ 0 := fun h0 ↦ by
        have hPr : P.eval (r : ℂ) = 0 := by
          rw [hP_decomp, eval_real_decomp_eq_zero_iff]; exact ⟨h0, hBr⟩
        simpa using hP (r : ℂ) hPr
      have hA'r : A'.eval r = A.eval r := by
        rw [hA'_eq, eval_sub, eval_mul, eval_mul, eval_C, eval_X, hBr, mul_zero, sub_zero]
      rw [hA'r]; exact rootMultiplicity_eq_one_and_residue_pos hR₀_ne hr hAr hupper
    have hA'_upper : ∀ z : ℂ, 0 < z.im →
        B'.aeval z ≠ 0 ∧ 0 < (A'.aeval z / (-B'.aeval z)).im := fun z hz ↦ by
      simpa [R₀, hB_eq, map_neg] using im_div_pos_of_simple_real_roots hR₀_ne (by omega)
        (hR₀_deg ▸ natDegree_complexPolyRealPart_le n a') hR₀_real hsimple hz
    have hQ_roots : ∀ μ : ℂ, Q.eval μ = 0 → 0 < μ.im := fun μ hμ ↦ by
      by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with him0 | hlt
      · have hμR : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him0])
        rw [hQ_decomp, hμR, hB_eq, eval_real_decomp_eq_zero_iff] at hμ
        have hA0 : A.eval μ.re = 0 := by
          have hA'eval := congrArg (eval μ.re) hA'_eq.symm
          simpa [hμ.1, hμ.2] using hA'eval
        have hP0 : P.eval (μ.re : ℂ) = 0 := by
          rw [hP_decomp, eval_real_decomp_eq_zero_iff]; exact ⟨hA0, hμ.2⟩
        simpa using hP (μ.re : ℂ) hP0
      · exact eval_ne_zero_of_im_neg_of_upper hA'_upper hlt (hQ_decomp ▸ hμ)
    have hQ_lead : (a' 0 : ℂ) + Complex.I * (b' 0 : ℂ) ≠ 0 :=
      fun h0 ↦ hb1_ne (by simpa [b'] using congrArg Complex.im h0)
    have hIH := (hIH_gen hQ_lead).mp hQ_roots
    intro k hk; by_cases hk1 : k = 1
    · subst hk1; rw [pow_one, bilharzMinor_one_monic (by omega) ha0 hb0, neg_one_mul]
      exact hneg_b1_pos
    · rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; let j := k - 1
      rw [show k = j + 1 by omega, neg_one_pow_mul_bilharzMinor_succ_monic n j ha0 hb0 hb1_ne]
      exact mul_pos hneg_b1_pos (hIH j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
termination_by n => n

/-- **General Complex Bilharz–Frank Routh–Hurwitz Criterion (`Im(μ) > 0` form)**:
for every degree `n ≥ 1` and leading coefficient `(a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0`,
every root `μ` of `complexPoly n a b` lies in the open upper half-plane `{μ : ℂ | 0 < μ.im}`
if and only if `(-1)^k * bilharzMinor n a b k > 0` for all `1 ≤ k ≤ n`. -/
theorem forall_im_pos_of_complexPoly_iff {n : ℕ} (hn : 0 < n) {a b : ℕ → ℝ}
    (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) :
    (∀ μ : ℂ, (complexPoly n a b).eval μ = 0 → 0 < μ.im) ↔
      ∀ k ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ k * bilharzMinor n a b k :=
  forall_im_pos_phase_step (fun hc hd ↦ forall_im_pos_of_complexPoly_monic_iff hn hc hd) hlead

/-- **General Complex Bilharz–Frank Routh–Hurwitz Criterion (`Re(i μ) < 0` form)**:
for every degree `n ≥ 1` and leading coefficient `(a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0`,
every root `μ` of `complexPoly n a b` satisfies `(Complex.I * μ).re < 0` if and only if
`(-1)^k * bilharzMinor n a b k > 0` for all `1 ≤ k ≤ n`. -/
theorem forall_re_I_mul_neg_of_complexPoly_iff {n : ℕ} (hn : 0 < n) {a b : ℕ → ℝ}
    (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) :
    (∀ μ : ℂ, (complexPoly n a b).eval μ = 0 → (Complex.I * μ).re < 0) ↔
      ∀ k ∈ Finset.Icc 1 n, 0 < (-1 : ℝ) ^ k * bilharzMinor n a b k := by
  have hre_iff : ∀ μ : ℂ, (Complex.I * μ).re < 0 ↔ 0 < μ.im := fun μ ↦ by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_lt_zero]
  simp_rw [hre_iff]; exact forall_im_pos_of_complexPoly_iff hn hlead

/-- `IsBilharzStable` characterization of `0 < μ.im` for all roots of `complexPoly n a b`. -/
theorem forall_im_pos_of_complexPoly_iff_isBilharzStable {n : ℕ} (hn : 0 < n) {a b : ℕ → ℝ}
    (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) :
    (∀ μ : ℂ, (complexPoly n a b).eval μ = 0 → 0 < μ.im) ↔ IsBilharzStable n a b :=
  (forall_im_pos_of_complexPoly_iff hn hlead).trans (isBilharzStable_iff n a b).symm

/-- `IsBilharzStable` characterization of `(Complex.I * μ).re < 0` for all roots of
`complexPoly n a b`. -/
theorem forall_re_I_mul_neg_of_complexPoly_iff_isBilharzStable {n : ℕ} (hn : 0 < n) {a b : ℕ → ℝ}
    (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) :
    (∀ μ : ℂ, (complexPoly n a b).eval μ = 0 → (Complex.I * μ).re < 0) ↔
      IsBilharzStable n a b :=
  (forall_re_I_mul_neg_of_complexPoly_iff hn hlead).trans (isBilharzStable_iff n a b).symm

end MainBilharzFrankTheorem

/-! ### 4. Low-Degree Specializations, Quadratic Hopf Boundary, and Half-Plane Bridges -/

section SpecializationsAndBridges

/-- **Degree-1 complex Routh–Hurwitz criterion**: every root `μ` of the monic linear polynomial
`μ + (a₁ + i b₁)` satisfies `(Complex.I * μ).re < 0` if and only if `0 < -b₁`. -/
theorem forall_re_I_mul_neg_of_complex_linear_iff (a₁ b₁ : ℝ) :
    (∀ μ : ℂ, μ + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) = 0 → (Complex.I * μ).re < 0) ↔
      0 < -b₁ := by
  let a : ℕ → ℝ := fun | 0 => 1 | _ => a₁; let b : ℕ → ℝ := fun | 0 => 0 | _ => b₁
  have ha0 : a 0 = 1 := rfl; have hb0 : b 0 = 0 := rfl
  have hpoly : ∀ μ : ℂ, (complexPoly 1 a b).eval μ = μ + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) :=
    fun μ ↦ by simp [complexPoly_one, a, b]
  have hiff := forall_re_I_mul_neg_of_complexPoly_iff (n := 1) (a := a) (b := b)
    one_pos (by simp [ha0, hb0])
  simp_rw [hpoly] at hiff; rw [hiff]
  constructor
  · intro h; simpa [pow_one, bilharzMinor_one_monic le_rfl ha0 hb0, b] using
      h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  · intro hb k hk; have hk1 : k = 1 := by rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; omega
    subst hk1; simpa [pow_one, bilharzMinor_one_monic le_rfl ha0 hb0, b] using hb

/-- **Degree-2 complex Bilharz–Frank Routh–Hurwitz criterion**: every root `μ` of the monic
complex quadratic `μ^2 + (a₁ + i b₁) μ + (a₂ + i b₂)` satisfies `(Complex.I * μ).re < 0` if and
only if `0 < -b₁` and `0 < a₁ * b₁ * b₂ - a₂ * b₁ ^ 2 - b₂ ^ 2`. -/
theorem forall_re_I_mul_neg_of_complex_quadratic_iff (a₁ b₁ a₂ b₂ : ℝ) :
    (∀ μ : ℂ, μ ^ 2 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * μ +
        ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) = 0 → (Complex.I * μ).re < 0) ↔
      0 < -b₁ ∧ 0 < a₁ * b₁ * b₂ - a₂ * b₁ ^ 2 - b₂ ^ 2 := by
  let a : ℕ → ℝ := fun | 0 => 1 | 1 => a₁ | _ => a₂
  let b : ℕ → ℝ := fun | 0 => 0 | 1 => b₁ | _ => b₂
  have ha0 : a 0 = 1 := rfl; have hb0 : b 0 = 0 := rfl
  have hpoly : ∀ μ : ℂ, (complexPoly 2 a b).eval μ =
      μ ^ 2 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * μ + ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) :=
    fun μ ↦ by simp [complexPoly_two_monic ha0 hb0, a, b]
  have hiff := forall_re_I_mul_neg_of_complexPoly_iff (n := 2) (a := a) (b := b)
    (by decide) (by simp [ha0, hb0])
  simp_rw [hpoly] at hiff; rw [hiff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
  · have h1 := h 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    have h2 := h 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    rw [pow_one, bilharzMinor_one_monic (by decide) ha0 hb0, neg_one_mul] at h1
    rw [neg_one_sq, one_mul, bilharzMinor_two_monic ha0 hb0] at h2; exact ⟨h1, h2⟩
  · rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; interval_cases k
    · rw [pow_one, bilharzMinor_one_monic (n := 2) (by decide) ha0 hb0, neg_one_mul]; exact h1
    · rw [neg_one_sq, one_mul, bilharzMinor_two_monic ha0 hb0]; exact h2

/-- **Complex quadratic Hopf boundary factorization**: when `b₁ ≠ 0` and
`a₁ * b₁ * b₂ - a₂ * b₁^2 - b₂^2 = 0`, the monic complex quadratic factors identically as
`(μ - (-b₂ / b₁)) * (μ + ((a₁ - b₂ / b₁) + i b₁))`. -/
theorem complex_quadratic_hopf_factor {a₁ b₁ a₂ b₂ : ℝ} (hb1 : b₁ ≠ 0)
    (hhopf : a₁ * b₁ * b₂ - a₂ * b₁ ^ 2 - b₂ ^ 2 = 0) (μ : ℂ) :
    μ ^ 2 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * μ + ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) =
      (μ - ((-b₂ / b₁ : ℝ) : ℂ)) *
        (μ + (((a₁ - b₂ / b₁ : ℝ) : ℂ) + Complex.I * (b₁ : ℂ))) := by
  have ha2_eq : a₂ = a₁ * (b₂ / b₁) - (b₂ / b₁) ^ 2 := by field_simp [hb1]; linarith [hhopf]
  rw [ha2_eq]; push_cast; have hb1C : (b₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb1
  field_simp [hb1C]; ring

/-- **Complex quadratic Hopf boundary stability**: when `b₁ < 0` and
`a₁ * b₁ * b₂ - a₂ * b₁^2 - b₂^2 = 0`, every complex root `μ` of
`μ^2 + (a₁ + i b₁) μ + (a₂ + i b₂) = 0` satisfies `(Complex.I * μ).re ≤ 0`. -/
theorem forall_re_I_mul_neg_le_zero_of_complex_quadratic_boundary {a₁ b₁ a₂ b₂ : ℝ}
    (hb1 : b₁ < 0) (hhopf : a₁ * b₁ * b₂ - a₂ * b₁ ^ 2 - b₂ ^ 2 = 0) :
    ∀ μ : ℂ,
      μ ^ 2 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * μ + ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) = 0 →
        (Complex.I * μ).re ≤ 0 := fun μ hμ ↦ by
  rw [complex_quadratic_hopf_factor hb1.ne hhopf, mul_eq_zero] at hμ
  rcases hμ with hlin1 | hlin2
  · rw [sub_eq_zero.mp hlin1]; simp
  · rw [eq_neg_of_add_eq_zero_left hlin2]; simpa using hb1.le

/-- **Complex quadratic Hopf boundary real root**: when `b₁ < 0` and
`a₁ * b₁ * b₂ - a₂ * b₁^2 - b₂^2 = 0`, `-b₂ / b₁` is a real root of
`μ^2 + (a₁ + i b₁) μ + (a₂ + i b₂) = 0`. -/
theorem exists_real_root_of_complex_quadratic_boundary {a₁ b₁ a₂ b₂ : ℝ}
    (hb1 : b₁ < 0) (hhopf : a₁ * b₁ * b₂ - a₂ * b₁ ^ 2 - b₂ ^ 2 = 0) :
    ((-b₂ / b₁ : ℝ) : ℂ) ^ 2 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * ((-b₂ / b₁ : ℝ) : ℂ) +
      ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) = 0 := by
  rw [complex_quadratic_hopf_factor hb1.ne hhopf, sub_self, zero_mul]

/-- If every root `μ` of `p : Polynomial ℂ` satisfies `(Complex.I * μ).re < 0`, then `p.comp (-X)`
is upper half-plane stable (`Polynomial.IsHalfPlaneStable`). -/
theorem isHalfPlaneStable_comp_neg_of_forall_re_I_mul_neg {p : Polynomial ℂ}
    (hp : ∀ μ : ℂ, p.eval μ = 0 → (Complex.I * μ).re < 0) :
    (p.comp (-X)).IsHalfPlaneStable := by
  rw [isHalfPlaneStable_iff_forall]; intro z hz hzero; rw [eval_comp, eval_neg, eval_X] at hzero
  have hlt := hp (-z) hzero
  simp only [mul_neg, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, neg_neg] at hlt; linarith

/-- Exact bridge between strict lower-frequency stability `(Complex.I * μ).re < 0` and
`Polynomial.IsHalfPlaneStable (p.comp (-X))`: all roots of `p` satisfy `(Complex.I * μ).re < 0`
if and only if `p.comp (-X)` is half-plane stable and `p` has no real roots. -/
theorem forall_re_I_mul_neg_iff_comp_neg_isHalfPlaneStable_and_real_ne_zero
    (p : Polynomial ℂ) :
    (∀ μ : ℂ, p.eval μ = 0 → (Complex.I * μ).re < 0) ↔
      (p.comp (-X)).IsHalfPlaneStable ∧ ∀ x : ℝ, p.eval (x : ℂ) ≠ 0 := by
  refine ⟨fun hp ↦ ⟨isHalfPlaneStable_comp_neg_of_forall_re_I_mul_neg hp, fun x hx ↦ ?_⟩, ?_⟩
  · have hlt := hp (x : ℂ) hx; simp at hlt
  · rintro ⟨hstab, hreal⟩ μ hμ
    have him : 0 < μ.im := by
      by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with him0 | hlt
      · exact hreal μ.re (by rwa [show (μ.re : ℂ) = μ from Complex.ext rfl (by simp [him0])])
      · have hev := hstab.eval_ne_zero (by simpa using hlt : 0 < (-μ).im)
        rw [eval_comp, eval_neg, eval_X, neg_neg] at hev; exact hev hμ
    simpa using him

/-- Bilharz–Frank bridge to `Polynomial.IsHalfPlaneStable`: when `0 < n` and
`(a 0 : ℂ) + I * (b 0 : ℂ) ≠ 0`, `IsBilharzStable n a b` holds if and only if
`(complexPoly n a b).comp (-X)` is half-plane stable and `complexPoly n a b` has no real roots. -/
theorem isBilharzStable_iff_comp_neg_isHalfPlaneStable_and_real_ne_zero {n : ℕ} (hn : 0 < n)
    {a b : ℕ → ℝ} (hlead : (a 0 : ℂ) + Complex.I * (b 0 : ℂ) ≠ 0) :
    IsBilharzStable n a b ↔
      ((complexPoly n a b).comp (-X)).IsHalfPlaneStable ∧
        ∀ x : ℝ, (complexPoly n a b).eval (x : ℂ) ≠ 0 := by
  rw [← forall_re_I_mul_neg_of_complexPoly_iff_isBilharzStable hn hlead]
  exact forall_re_I_mul_neg_iff_comp_neg_isHalfPlaneStable_and_real_ne_zero _

end SpecializationsAndBridges

/-! ### 5. Non-Vacuity and Sharpness Witnesses (under standard Lean axioms) -/

section Witnesses

/-- Standard Lean axioms degree-1 witnesses: (1) a stable linear polynomial `μ + (2 - i)` satisfying
  both
`IsBilharzStable` and `IsHalfPlaneStable (comp (-X))`, (2) the `Δ₂ = 0` boundary `μ + 1`, and
(3) the unstable `Δ₂ < 0` counterexample `μ + (1 + i)`. -/
theorem exists_complexRouthHurwitz_deg_one_witnesses :
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧ IsBilharzStable 1 a b ∧
      (∀ μ : ℂ, (complexPoly 1 a b).eval μ = 0 → (Complex.I * μ).re < 0) ∧
      ((complexPoly 1 a b).comp (-X)).IsHalfPlaneStable) ∧
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧ (-1 : ℝ) ^ 1 * bilharzMinor 1 a b 1 = 0 ∧
      ¬ IsBilharzStable 1 a b ∧ (complexPoly 1 a b).eval (-1 : ℂ) = 0) ∧
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧ (-1 : ℝ) ^ 1 * bilharzMinor 1 a b 1 < 0 ∧
      ¬ IsBilharzStable 1 a b ∧ (complexPoly 1 a b).eval (-1 - Complex.I) = 0) := by
  let a₁ : ℕ → ℝ := fun | 0 => 1 | _ => 2; let b₁ : ℕ → ℝ := fun | 0 => 0 | _ => -1
  let a₂ : ℕ → ℝ := fun | 0 => 1 | _ => 1; let b₂ : ℕ → ℝ := fun _ ↦ 0
  let a₃ : ℕ → ℝ := fun | 0 => 1 | _ => 1; let b₃ : ℕ → ℝ := fun | 0 => 0 | _ => 1
  have h1_stab : IsBilharzStable 1 a₁ b₁ := fun k hk ↦ by
    have hk1 : k = 1 := by rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; omega
    subst hk1; simp [bilharzMinor_one le_rfl, a₁, b₁]
  have h1_roots : ∀ μ : ℂ, (complexPoly 1 a₁ b₁).eval μ = 0 → (Complex.I * μ).re < 0 :=
    (forall_re_I_mul_neg_of_complexPoly_iff_isBilharzStable one_pos
      (by simp [a₁, b₁])).mpr h1_stab
  refine ⟨⟨a₁, b₁, rfl, rfl, h1_stab, h1_roots,
      isHalfPlaneStable_comp_neg_of_forall_re_I_mul_neg h1_roots⟩,
    ⟨a₂, b₂, rfl, rfl, by simp [bilharzMinor_one le_rfl, a₂, b₂],
      fun h ↦ by have h0 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩); simp [a₂, b₂] at h0,
      by simp [complexPoly_one, a₂, b₂]⟩,
    ⟨a₃, b₃, rfl, rfl, by simp [bilharzMinor_one le_rfl, a₃, b₃],
      fun h ↦ by
        have h0 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩); simp [a₃, b₃] at h0; linarith,
      by simp [complexPoly_one, a₃, b₃]⟩⟩

/-- Standard Lean axioms degree-2 witnesses: damped-wave positive witness `μ^2 + (1 - 2i) μ + (-2 -
  i)`,
Hopf-boundary witness `μ^2 + (-1 - i) μ + i = (μ - 1)(μ - i)`, and `Δ₂ ≤ 0` / `Δ₄ ≤ 0`
sharpness counterexamples. -/
theorem exists_complexRouthHurwitz_deg_two_witnesses :
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧ 0 < -b 1 ∧ 0 < bilharzMinor 2 a b 2 ∧
      IsBilharzStable 2 a b ∧
      (∀ μ : ℂ, (complexPoly 2 a b).eval μ = 0 → (Complex.I * μ).re < 0) ∧
      ((complexPoly 2 a b).comp (-X)).IsHalfPlaneStable) ∧
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧ 0 < -b 1 ∧ bilharzMinor 2 a b 2 = 0 ∧
      (complexPoly 2 a b).eval (1 : ℂ) = 0 ∧
      (∀ μ : ℂ, (complexPoly 2 a b).eval μ = 0 → (Complex.I * μ).re ≤ 0) ∧
      ((complexPoly 2 a b).comp (-X)).IsHalfPlaneStable ∧ ¬ IsBilharzStable 2 a b) ∧
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧ (-1 : ℝ) ^ 1 * bilharzMinor 2 a b 1 < 0 ∧
      0 < (-1 : ℝ) ^ 2 * bilharzMinor 2 a b 2 ∧ ¬ IsBilharzStable 2 a b) ∧
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧ 0 < (-1 : ℝ) ^ 1 * bilharzMinor 2 a b 1 ∧
      (-1 : ℝ) ^ 2 * bilharzMinor 2 a b 2 < 0 ∧ ¬ IsBilharzStable 2 a b) := by
  let a₁ : ℕ → ℝ := fun | 0 => 1 | 1 => 1 | _ => -2
  let b₁ : ℕ → ℝ := fun | 0 => 0 | 1 => -2 | _ => -1
  let a₂ : ℕ → ℝ := fun | 0 => 1 | 1 => -1 | _ => 0
  let b₂ : ℕ → ℝ := fun | 0 => 0 | 1 => -1 | _ => 1
  let a₃ : ℕ → ℝ := fun | 0 => 1 | 1 => -1 | _ => -3
  let b₃ : ℕ → ℝ := fun | 0 => 0 | 1 => 1 | _ => 1
  let a₄ : ℕ → ℝ := fun | 0 => 1 | 1 => 1 | _ => 1
  let b₄ : ℕ → ℝ := fun | 0 => 0 | 1 => -1 | _ => 0
  have h1_stab : IsBilharzStable 2 a₁ b₁ := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
    interval_cases k <;> [simp [a₁, b₁]; norm_num [bilharzMinor_two, a₁, b₁]]
  have h1_roots : ∀ μ : ℂ, (complexPoly 2 a₁ b₁).eval μ = 0 → (Complex.I * μ).re < 0 :=
    (forall_re_I_mul_neg_of_complexPoly_iff_isBilharzStable (by decide)
      (by simp [a₁, b₁])).mpr h1_stab
  have h2_le : ∀ μ : ℂ, (complexPoly 2 a₂ b₂).eval μ = 0 → (Complex.I * μ).re ≤ 0 := fun μ hμ ↦ by
    rw [complexPoly_two_monic rfl rfl, eval_add, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      eval_C] at hμ
    exact forall_re_I_mul_neg_le_zero_of_complex_quadratic_boundary
      (by dsimp [b₂]; norm_num) (by dsimp [a₂, b₂]; norm_num) μ hμ
  have h2_hps : ((complexPoly 2 a₂ b₂).comp (-X)).IsHalfPlaneStable := by
    rw [isHalfPlaneStable_iff_forall]; intro z _ h0; rw [eval_comp, eval_neg, eval_X] at h0
    have hle := h2_le (-z) h0
    simp only [mul_neg, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, neg_neg] at hle; linarith
  refine ⟨⟨a₁, b₁, rfl, rfl, by dsimp [b₁]; norm_num,
      by dsimp [a₁, b₁]; norm_num [bilharzMinor_two],
      h1_stab, h1_roots, isHalfPlaneStable_comp_neg_of_forall_re_I_mul_neg h1_roots⟩,
    ⟨a₂, b₂, rfl, rfl, by dsimp [b₂]; norm_num, by dsimp [a₂, b₂]; norm_num [bilharzMinor_two],
      by simp [complexPoly_two_monic (a := a₂) (b := b₂) rfl rfl, a₂, b₂], h2_le, h2_hps,
      fun h ↦ by have hm := h 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
                 dsimp [a₂, b₂] at hm; norm_num [bilharzMinor_two] at hm⟩,
    ⟨a₃, b₃, rfl, rfl, by simp [bilharzMinor_one (by decide : 1 ≤ 2), a₃, b₃],
      by dsimp [a₃, b₃]; norm_num [bilharzMinor_two], fun h ↦ by
        have hm := h 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
        simp [a₃, b₃] at hm; linarith⟩,
    ⟨a₄, b₄, rfl, rfl, by simp [bilharzMinor_one (by decide : 1 ≤ 2), a₄, b₄],
      by dsimp [a₄, b₄]; norm_num [bilharzMinor_two], fun h ↦ by
        have hm := h 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
        dsimp [a₄, b₄] at hm; norm_num [bilharzMinor_two] at hm⟩⟩

/-- Standard Lean axioms degree-3 witnesses: coupled positive witness
`(μ - i)(μ^2 + (1 - 2i) μ + (-2 - i))` (`-Δ₂ = 3`, `Δ₄ = 32`, `-Δ₆ = 261`) and sharpness
counterexample `(μ + i)(μ^2 + (1 - 3i) μ + (-3 - 2i))` (`-Δ₂ = 2 > 0`, `Δ₄ = 7 > 0`,
`-Δ₆ = -58 < 0`, unstable root `-i`). -/
theorem exists_complexRouthHurwitz_deg_three_witnesses :
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧
      0 < (-1 : ℝ) ^ 1 * bilharzMinor 3 a b 1 ∧ 0 < (-1 : ℝ) ^ 2 * bilharzMinor 3 a b 2 ∧
      0 < (-1 : ℝ) ^ 3 * bilharzMinor 3 a b 3 ∧ IsBilharzStable 3 a b ∧
      (∀ μ : ℂ, (complexPoly 3 a b).eval μ = 0 → (Complex.I * μ).re < 0)) ∧
    (∃ a b : ℕ → ℝ, a 0 = 1 ∧ b 0 = 0 ∧
      0 < (-1 : ℝ) ^ 1 * bilharzMinor 3 a b 1 ∧ 0 < (-1 : ℝ) ^ 2 * bilharzMinor 3 a b 2 ∧
      (-1 : ℝ) ^ 3 * bilharzMinor 3 a b 3 < 0 ∧
      ¬ IsBilharzStable 3 a b ∧ (complexPoly 3 a b).eval (-Complex.I) = 0) := by
  let a₁ : ℕ → ℝ := fun | 0 => 1 | 1 => 1 | 2 => -4 | _ => -1
  let b₁ : ℕ → ℝ := fun | 0 => 0 | 1 => -3 | 2 => -2 | _ => 2
  let a₂ : ℕ → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 0 | _ => 2
  let b₂ : ℕ → ℝ := fun | 0 => 0 | 1 => -2 | 2 => -1 | _ => -3
  have h1_m1 : (-1 : ℝ) ^ 1 * bilharzMinor 3 a₁ b₁ 1 = 3 := by
    simp [bilharzMinor_one (by decide : 1 ≤ 3), a₁, b₁]
  have h1_m2 : (-1 : ℝ) ^ 2 * bilharzMinor 3 a₁ b₁ 2 = 32 := by
    rw [neg_one_pow_mul_bilharzMinor_succ_monic 2 1 rfl rfl (by dsimp [b₁]; norm_num), pow_one,
      bilharzMinor_one (by decide)]; dsimp [a₁, b₁]; norm_num
  have h1_m3 : (-1 : ℝ) ^ 3 * bilharzMinor 3 a₁ b₁ 3 = 261 := by
    rw [neg_one_pow_mul_bilharzMinor_succ_monic 2 2 rfl rfl (by dsimp [b₁]; norm_num), neg_one_sq,
      one_mul, bilharzMinor_two]; dsimp [a₁, b₁]; norm_num
  have h1_stab : IsBilharzStable 3 a₁ b₁ := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; interval_cases k <;> linarith [h1_m1, h1_m2, h1_m3]
  have h1_roots := (forall_re_I_mul_neg_of_complexPoly_iff_isBilharzStable (by decide)
    (by simp [a₁, b₁])).mpr h1_stab
  have h2_m1 : (-1 : ℝ) ^ 1 * bilharzMinor 3 a₂ b₂ 1 = 2 := by
    simp [bilharzMinor_one (by decide : 1 ≤ 3), a₂, b₂]
  have h2_m2 : (-1 : ℝ) ^ 2 * bilharzMinor 3 a₂ b₂ 2 = 7 := by
    rw [neg_one_pow_mul_bilharzMinor_succ_monic 2 1 rfl rfl (by dsimp [b₂]; norm_num), pow_one,
      bilharzMinor_one (by decide)]; dsimp [a₂, b₂]; norm_num
  have h2_m3 : (-1 : ℝ) ^ 3 * bilharzMinor 3 a₂ b₂ 3 = -58 := by
    rw [neg_one_pow_mul_bilharzMinor_succ_monic 2 2 rfl rfl (by dsimp [b₂]; norm_num), neg_one_sq,
      one_mul, bilharzMinor_two]; dsimp [a₂, b₂]; norm_num
  refine ⟨⟨a₁, b₁, rfl, rfl, by linarith, by linarith, by linarith, h1_stab, h1_roots⟩,
    ⟨a₂, b₂, rfl, rfl, by linarith, by linarith, by linarith,
      fun h ↦ by have hm := h 3 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩); linarith, by
        rw [eval_complexPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]; simp only [a₂, b₂]; norm_num
        rw [show (-Complex.I) ^ 3 = Complex.I by
          calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
            _ = Complex.I := by rw [Complex.I_sq]; ring]; ring⟩⟩

end Witnesses

end Polynomial

end
