module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.Algebra.Polynomial

/-!
# Zernike Polynomials on the Unit Disk

Defines radial Zernike polynomials `Polynomial.zernikeRadial n m` via
`Polynomial.jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)` evaluated at `2 * X ^ 2 - 1`, proves their
boundary normalizations, degrees, low-order formulas, and `[0, 1]` radial `ρ`-weighted `L²`
orthogonality, and constructs the real orthonormal Zernike modes `Polynomial.zernikePolar` and
`Polynomial.zernikeDisk` on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, establishing polar
and Euclidean `L²` orthonormality, zero pupil mean for non-piston modes, the Parseval / RMS
wavefront error identity, and concrete optical aberration and sharpness witnesses.

## Main declarations

* **Radial**: `Polynomial.zernikeRadial`, `Polynomial.eval_one_zernikeRadial`,
  `Polynomial.eval_zero_zernikeRadial_of_pos`, `Polynomial.natDegree_zernikeRadial`,
  `Polynomial.zernikeRadial_zero_zero`..`Polynomial.zernikeRadial_four_zero`,
  `Polynomial.integral_zernikeRadial_mul_eq_zero`, `Polynomial.integral_zernikeRadial_sq`.
* **Polar**: `Polynomial.zernikeNormConst`, `Polynomial.zernikeAngular`,
  `Polynomial.integral_zernikeAngular_mul_eq_zero`, `Polynomial.integral_zernikeAngular_sq`,
  `Polynomial.zernikePolar`, `Polynomial.integral_zernikePolar_mul_eq_zero`,
  `Polynomial.integral_zernikePolar_mul`.
* **Cartesian & `L²`**: `Polynomial.zernikeDisk`, `Polynomial.zernikeDisk_polarCoord`,
  `Polynomial.zernikeDisk_eq_complex`, `Polynomial.continuous_zernikeDisk`,
  `Polynomial.zernikeDisk_zero_zero`..`Polynomial.zernikeDisk_four_zero`,
  `Polynomial.integral_zernikeDisk_mul_eq_zero`, `Polynomial.integral_zernikeDisk_mul`,
  `Polynomial.integral_zernikeDisk_eq_zero_of_ne_zero`,
  `Polynomial.integral_sq_sum_zernikeDisk_eq_sum_sq`,
  `Polynomial.sqrt_integral_sq_sum_zernikeDisk_eq_sqrt_sum_sq`,
  `Polynomial.integral_sum_zernikeDisk_eq_of_mem`,
  `Polynomial.integral_sq_sub_mean_sum_zernikeDisk`.
* **Witnesses**: `Polynomial.zernikeDisk_defocus_spherical_parseval_witness`,
  `Polynomial.zernikeDisk_zero_zero_pupil_mean_ne_zero`,
  `Polynomial.zernikeDisk_invalid_index_norm_ne_one`.

## References

* Chelsea Drum, Lucas Onisk, Ariana N. Brown, James G. Nagy, *Optical Fourier Transform-Based
  Preconditioning for Large-Scale Inverse Problems*, arXiv:2610.17275 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real

namespace Polynomial

/-! ### 1. Radial Zernike Polynomials -/

section Radial

/-- The radial Zernike polynomial $R_n^m(X) \in \mathbb{R}[X]$, defined by
$X^m P_{(n - m) / 2}^{(0, m)}(2X^2 - 1)$ when $m \le n$ and $2 \mid (n - m)$, and $0$ otherwise. -/
noncomputable def zernikeRadial (n m : ℕ) : ℝ[X] :=
  if m ≤ n ∧ (n - m) % 2 = 0 then
    X ^ m * (jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).comp (2 * X ^ 2 - 1) else 0

/-- Definitional expansion of `Polynomial.zernikeRadial`. -/
theorem zernikeRadial_def (n m : ℕ) : zernikeRadial n m =
    if m ≤ n ∧ (n - m) % 2 = 0 then
      X ^ m * (jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).comp (2 * X ^ 2 - 1) else 0 := by rfl

/-- Vanishing of `zernikeRadial n m` when `¬(m ≤ n ∧ (n - m) % 2 = 0)`. -/
@[simp, grind =] theorem zernikeRadial_of_not {n m : ℕ} (h : ¬(m ≤ n ∧ (n - m) % 2 = 0)) :
    zernikeRadial n m = 0 := by rw [zernikeRadial_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Jacobi representation of `zernikeRadial n m` when `m ≤ n` and `(n - m) % 2 = 0`. -/
theorem zernikeRadial_eq_jacobiPoly {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0) :
    zernikeRadial n m = X ^ m * (jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).comp (2 * X ^ 2 - 1) := by
  rw [zernikeRadial_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, heven⟩ h]

/-- Boundary normalization `R_n^m(1) = 1` whenever `m ≤ n` and `(n - m) % 2 = 0`. -/
theorem eval_one_zernikeRadial {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0) :
    (zernikeRadial n m).eval 1 = 1 := by
  rw [zernikeRadial_eq_jacobiPoly hm heven]
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_comp, eval_sub, eval_ofNat,
    eval_one]
  norm_num [Ring.choose_natCast]

/-- Origin vanishing `R_n^m(0) = 0` for all `n : ℕ` whenever `0 < m`. -/
theorem eval_zero_zernikeRadial_of_pos (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (zernikeRadial n m).eval 0 = 0 := by
  by_cases h : m ≤ n ∧ (n - m) % 2 = 0
  · rw [zernikeRadial_eq_jacobiPoly h.1 h.2, eval_mul, eval_pow, eval_X, zero_pow hm.ne', zero_mul]
  · simp [h]

/-- Origin sign alternation `R_{2k}^0(0) = (-1)^k` for azimuthally symmetric radial modes. -/
theorem eval_zero_zernikeRadial_zero (k : ℕ) : (zernikeRadial (2 * k) 0).eval 0 = (-1 : ℝ) ^ k := by
  rw [zernikeRadial_eq_jacobiPoly (Nat.zero_le _) (by simp)]
  simp only [pow_zero, one_mul, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, eval_one, zero_sub,
    Nat.sub_zero, Nat.mul_div_right _ zero_lt_two, eval_neg_one_jacobiPoly]
  norm_num [Ring.choose_natCast]

/-- Degree upper bound `(zernikeRadial n m).degree ≤ n`. -/
theorem degree_zernikeRadial_le (n m : ℕ) : (zernikeRadial n m).degree ≤ (n : WithBot ℕ) := by
  by_cases h : m ≤ n ∧ (n - m) % 2 = 0
  · rw [zernikeRadial_eq_jacobiPoly h.1 h.2]
    have hq : (2 * X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le_iff_left (by simp)).mpr (natDegree_mul_le.trans (by simp))
    have hcomp : ((jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).comp (2 * X ^ 2 - 1)).natDegree ≤
        2 * ((n - m) / 2) := natDegree_comp_le.trans
      ((Nat.mul_le_mul (natDegree_jacobiPoly_le ℝ 0 (m : ℝ) _) hq).trans (by rw [mul_comm]))
    refine (degree_mul_le _ _).trans
      ((add_le_add (degree_X_pow_le m) (degree_le_of_natDegree_le hcomp)).trans ?_)
    norm_cast; omega
  · simp [h]

/-- Natural degree upper bound `(zernikeRadial n m).natDegree ≤ n`. -/
theorem natDegree_zernikeRadial_le (n m : ℕ) : (zernikeRadial n m).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_zernikeRadial_le n m)

private lemma natDegree_two_mul_X_sq_sub_one : (2 * X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
  have h2X : (2 * X ^ 2 : ℝ[X]) = C (2 : ℝ) * X ^ 2 := by simp [C_ofNat]
  have hdeg : (C (2 : ℝ) * X ^ 2).natDegree = 2 := natDegree_C_mul_X_pow 2 (2 : ℝ) (by norm_num)
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, h2X, hdeg]; omega), h2X, hdeg]

/-- Exact natural degree `(zernikeRadial n m).natDegree = n` when `m ≤ n` and `(n - m) % 2 = 0`. -/
theorem natDegree_zernikeRadial {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0) :
    (zernikeRadial n m).natDegree = n := by
  let k := (n - m) / 2
  have hp_deg : (jacobiPoly ℝ 0 (m : ℝ) k).natDegree = k :=
    natDegree_jacobiPoly 0 (m : ℝ) k fun j _ ↦ by positivity
  have hq_deg : (2 * X ^ 2 - 1 : ℝ[X]).natDegree = 2 := natDegree_two_mul_X_sq_sub_one
  have hcomp_ne : (jacobiPoly ℝ 0 (m : ℝ) k).comp (2 * X ^ 2 - 1) ≠ 0 := by
    intro h0; have hnd := congrArg natDegree h0
    rw [natDegree_comp, hp_deg, hq_deg, natDegree_zero] at hnd
    rcases mul_eq_zero.mp hnd with hk0 | h20
    · rw [hk0, jacobiPoly_zero] at h0; simp at h0
    · omega
  rw [zernikeRadial_eq_jacobiPoly hm heven, natDegree_mul (pow_ne_zero m X_ne_zero) hcomp_ne,
    natDegree_X_pow, natDegree_comp, hp_deg, hq_deg]
  change m + k * 2 = n; omega

private lemma jacobiPoly_zero_zero_two :
    jacobiPoly ℝ 0 0 2 = C (3 / 2 : ℝ) * X ^ 2 - C (1 / 2 : ℝ) := by
  have h22 : Ring.choose (2 : ℝ) 2 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  have h2 : (C (1 / 2 : ℝ) ^ 2 * 2 : ℝ[X]) = C (1 / 2) := by
    rw [← C_ofNat, ← map_pow, ← map_mul]; norm_num
  have h6 : (C (1 / 2 : ℝ) ^ 2 * 6 : ℝ[X]) = C (3 / 2) := by
    rw [← C_ofNat, ← map_pow, ← map_mul]; norm_num
  rw [jacobiPoly_def, sum_range_succ, sum_range_succ, Finset.range_one, sum_singleton]
  norm_num [Ring.choose_zero_right, Ring.choose_one_right, h22]
  simp only [C_ofNat]; linear_combination -h2 + X ^ 2 * h6

/-- Piston radial polynomial `R_0^0(X) = 1`. -/
theorem zernikeRadial_zero_zero : zernikeRadial 0 0 = 1 := by
  rw [zernikeRadial_eq_jacobiPoly le_rfl (by decide)]; simp [jacobiPoly_zero]

/-- Tilt radial polynomial `R_1^1(X) = X`. -/
theorem zernikeRadial_one_one : zernikeRadial 1 1 = X := by
  rw [zernikeRadial_eq_jacobiPoly le_rfl (by decide)]; simp [jacobiPoly_zero]

/-- Defocus radial polynomial `R_2^0(X) = 2 X ^ 2 - 1`. -/
theorem zernikeRadial_two_zero : zernikeRadial 2 0 = 2 * X ^ 2 - 1 := by
  rw [zernikeRadial_eq_jacobiPoly (Nat.zero_le 2) (by decide)]; simp [jacobiPoly_one]

/-- Primary astigmatism radial polynomial `R_2^2(X) = X ^ 2`. -/
theorem zernikeRadial_two_two : zernikeRadial 2 2 = X ^ 2 := by
  rw [zernikeRadial_eq_jacobiPoly le_rfl (by decide)]; simp [jacobiPoly_zero]

/-- Primary coma radial polynomial `R_3^1(X) = 3 X ^ 3 - 2 X`. -/
theorem zernikeRadial_three_one : zernikeRadial 3 1 = 3 * X ^ 3 - 2 * X := by
  rw [zernikeRadial_eq_jacobiPoly (by decide) (by decide), show (3 - 1) / 2 = 1 by decide,
    jacobiPoly_one]
  have h32 : (C (3 / 2 : ℝ) * 2 : ℝ[X]) = 3 := by
    rw [← C_ofNat, ← map_mul]; norm_num; simp [C_ofNat]
  have hsum : (C (3 / 2 : ℝ) * (-1) + C (-1 / 2 : ℝ) : ℝ[X]) = -2 := by
    rw [← map_one C, ← map_neg, ← map_mul, ← map_add]; norm_num; simp [C_ofNat]
  simp only [pow_one, Nat.cast_one, zero_add, zero_sub, add_comp, mul_comp, C_comp, X_comp,
    show (1 + 2 : ℝ) / 2 = 3 / 2 by norm_num]
  linear_combination X * hsum + X ^ 3 * h32

/-- Trefoil radial polynomial `R_3^3(X) = X ^ 3`. -/
theorem zernikeRadial_three_three : zernikeRadial 3 3 = X ^ 3 := by
  rw [zernikeRadial_eq_jacobiPoly le_rfl (by decide)]; simp [jacobiPoly_zero]

/-- Primary spherical radial polynomial `R_4^0(X) = 6 X ^ 4 - 6 X ^ 2 + 1`. -/
theorem zernikeRadial_four_zero : zernikeRadial 4 0 = 6 * X ^ 4 - 6 * X ^ 2 + 1 := by
  rw [zernikeRadial_eq_jacobiPoly (Nat.zero_le 4) (by decide)]
  simp only [Nat.cast_zero, Nat.sub_zero, pow_zero, one_mul]
  rw [show 4 / 2 = 2 by decide, jacobiPoly_zero_zero_two]
  have h4 : (C (3 / 2 : ℝ) * 4 : ℝ[X]) = 6 := by
    rw [← C_ofNat, ← map_mul]; norm_num; simp [C_ofNat]
  have h1 : (C (3 / 2 : ℝ) - C (1 / 2 : ℝ) : ℝ[X]) = 1 := by rw [← map_sub]; norm_num
  simp only [sub_comp, mul_comp, C_comp, pow_comp, X_comp]
  linear_combination (X ^ 4 - X ^ 2) * h4 + h1

private lemma integral_comp_two_mul_sq_sub_one_mul {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ρ in (0 : ℝ)..1, f (2 * ρ ^ 2 - 1) * ρ = (1 / 4 : ℝ) * ∫ t in (-1 : ℝ)..1, f t := by
  have hd : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 - 1) (4 * ρ) ρ :=
    fun ρ _ ↦ by simpa [mul_assoc] using
      (((hasDerivAt_pow 2 ρ).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
  have hsub := intervalIntegral.integral_comp_mul_deriv hd
    (continuous_const.mul continuous_id).continuousOn hf
  simp only [Function.comp_def, show (2 : ℝ) * 0 ^ 2 - 1 = -1 by norm_num,
    show (2 : ℝ) * 1 ^ 2 - 1 = 1 by norm_num] at hsub
  rw [show (fun ρ : ℝ ↦ f (2 * ρ ^ 2 - 1) * (4 * ρ)) =
      fun ρ ↦ 4 * (f (2 * ρ ^ 2 - 1) * ρ) by ext ρ; ring,
    intervalIntegral.integral_const_mul] at hsub
  linarith

private lemma integral_zernikeRadial_mul_eq_jacobi {n n' m : ℕ}
    (hm : m ≤ n) (heven : (n - m) % 2 = 0) (hm' : m ≤ n') (heven' : (n' - m) % 2 = 0) :
    ∫ ρ in (0 : ℝ)..1, (zernikeRadial n m).eval ρ * (zernikeRadial n' m).eval ρ * ρ =
      (1 / (2 ^ (m + 2) : ℝ)) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (0 : ℝ) * (1 + t) ^ (m : ℝ) *
        (jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).eval t *
        (jacobiPoly ℝ 0 (m : ℝ) ((n' - m) / 2)).eval t := by
  let P := jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)
  let Q := jacobiPoly ℝ 0 (m : ℝ) ((n' - m) / 2)
  let f : ℝ → ℝ := fun t ↦ ((1 + t) / 2) ^ m * P.eval t * Q.eval t
  have heq : (fun ρ : ℝ ↦ (zernikeRadial n m).eval ρ * (zernikeRadial n' m).eval ρ * ρ) =
      fun ρ ↦ f (2 * ρ ^ 2 - 1) * ρ := by
    ext ρ; rw [zernikeRadial_eq_jacobiPoly hm heven, zernikeRadial_eq_jacobiPoly hm' heven']
    simp only [f, eval_mul, eval_pow, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one]
    have hpow : ρ ^ m * ρ ^ m = ((1 + (2 * ρ ^ 2 - 1)) / 2) ^ m := by
      rw [show (1 + (2 * ρ ^ 2 - 1)) / 2 = ρ ^ 2 by ring, ← pow_mul, ← pow_add, two_mul]
    linear_combination (P.eval (2 * ρ ^ 2 - 1) * Q.eval (2 * ρ ^ 2 - 1) * ρ) * hpow
  rw [heq, integral_comp_two_mul_sq_sub_one_mul (f := f) (by fun_prop)]
  have hcon : ∫ t in (-1 : ℝ)..1, f t = (1 / (2 ^ m : ℝ)) * ∫ t in (-1 : ℝ)..1,
      (1 - t) ^ (0 : ℝ) * (1 + t) ^ (m : ℝ) * P.eval t * Q.eval t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1t : 0 ≤ 1 + t := by linarith [ht.1]
    simp only [f, div_pow, Real.rpow_zero, one_mul, Real.rpow_natCast]; ring
  rw [hcon]; change (1 / 4 : ℝ) * ((1 / (2 ^ m : ℝ)) * _) = (1 / (2 ^ (m + 2) : ℝ)) * _
  rw [pow_add]; ring

/-- **Radial Zernike orthogonality** on `[0, 1]` with weight `ρ`: for `n ≠ n'` and any `m`,
`∫ ρ in 0..1, R_n^m(ρ) * R_{n'}^m(ρ) * ρ = 0` (unconditionally, as invalid modes vanish). -/
theorem integral_zernikeRadial_mul_eq_zero {n n' m : ℕ} (hne : n ≠ n') :
    ∫ ρ in (0 : ℝ)..1, (zernikeRadial n m).eval ρ * (zernikeRadial n' m).eval ρ * ρ = 0 := by
  by_cases h1 : m ≤ n ∧ (n - m) % 2 = 0
  · by_cases h2 : m ≤ n' ∧ (n' - m) % 2 = 0
    · rw [integral_zernikeRadial_mul_eq_jacobi h1.1 h1.2 h2.1 h2.2,
        integral_jacobiPoly_mul_eq_zero (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (by omega : (n - m) / 2 ≠ (n' - m) / 2), mul_zero]
    · simp [zernikeRadial_of_not h2]
  · simp [zernikeRadial_of_not h1]

/-- **Radial Zernike squared `L²` norm** on `[0, 1]` with weight `ρ`: whenever `m ≤ n` and
`(n - m) % 2 = 0`, `∫ ρ in 0..1, (R_n^m(ρ)) ^ 2 * ρ = 1 / (2 * (n + 1))`. -/
theorem integral_zernikeRadial_sq {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0) :
    ∫ ρ in (0 : ℝ)..1, ((zernikeRadial n m).eval ρ) ^ 2 * ρ = 1 / (2 * ((n : ℝ) + 1)) := by
  simp_rw [sq]; rw [integral_zernikeRadial_mul_eq_jacobi hm heven hm heven]
  set k := (n - m) / 2
  have hm_ne : Real.Gamma ((k : ℝ) + (m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk_fac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsq : ∫ t in (-1 : ℝ)..1, (1 - t) ^ (0 : ℝ) * (1 + t) ^ (m : ℝ) *
      (jacobiPoly ℝ 0 (m : ℝ) k).eval t * (jacobiPoly ℝ 0 (m : ℝ) k).eval t =
      ∫ t in (-1 : ℝ)..1, (1 - t) ^ (0 : ℝ) * (1 + t) ^ (m : ℝ) *
        ((jacobiPoly ℝ 0 (m : ℝ) k).eval t) ^ 2 := intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsq, integral_jacobiPoly_sq (α := 0) (β := (m : ℝ)) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) k (Or.inr (by positivity))]
  simp only [add_zero, zero_add]
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one,
    show (2 : ℝ) * k + (m : ℝ) + 1 = (n : ℝ) + 1 from
      by exact_mod_cast congrArg (· + 1) (by omega : 2 * k + m = n)]
  field_simp [hm_ne, hk_fac, hn_ne]; rw [pow_add]

end Radial

/-! ### 2. Normalization Constants, Angular Modes, and Polar Zernike Functions -/

section Polar

/-- Orthonormalizing prefactor $\sqrt{n + 1}$ when $m = 0$ and $\sqrt{2(n + 1)}$ when
$m \ne 0$ for the unit-disk measure $\frac{1}{\pi}\,\mathrm{d}x$. -/
noncomputable def zernikeNormConst (n : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt (if m = 0 then (n : ℝ) + 1 else 2 * ((n : ℝ) + 1))

/-- Definitional formula for `Polynomial.zernikeNormConst`. -/
theorem zernikeNormConst_def (n : ℕ) (m : ℤ) :
    zernikeNormConst n m = Real.sqrt (if m = 0 then (n : ℝ) + 1 else 2 * ((n : ℝ) + 1)) := by rfl

/-- Positivity of `zernikeNormConst n m`. -/
theorem zernikeNormConst_pos (n : ℕ) (m : ℤ) : 0 < zernikeNormConst n m := by
  rw [zernikeNormConst_def]; apply Real.sqrt_pos.mpr; split_ifs <;> positivity

/-- Squared normalization constant `(zernikeNormConst n m) ^ 2`. -/
theorem zernikeNormConst_sq (n : ℕ) (m : ℤ) :
    zernikeNormConst n m ^ 2 = if m = 0 then (n : ℝ) + 1 else 2 * ((n : ℝ) + 1) := by
  rw [zernikeNormConst_def, Real.sq_sqrt]; split_ifs <;> positivity

/-- Normalization constant for azimuthally symmetric modes `m = 0`. -/
@[simp] theorem zernikeNormConst_zero (n : ℕ) :
    zernikeNormConst n 0 = Real.sqrt ((n : ℝ) + 1) := by simp [zernikeNormConst_def]

/-- Normalization constant for non-axisymmetric modes `m ≠ 0`. -/
theorem zernikeNormConst_of_ne_zero (n : ℕ) {m : ℤ} (hm : m ≠ 0) :
    zernikeNormConst n m = Real.sqrt (2 * ((n : ℝ) + 1)) := by
  rw [zernikeNormConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm]

/-- Real angular Zernike mode $\Theta_m(\theta)$: $\cos(|m|\theta)$ for $m \ge 0$ and
$\sin(|m|\theta)$ for $m < 0$. -/
noncomputable def zernikeAngular (m : ℤ) (θ : ℝ) : ℝ :=
  if 0 ≤ m then Real.cos ((m.natAbs : ℝ) * θ) else Real.sin ((m.natAbs : ℝ) * θ)

/-- Definitional formula for `Polynomial.zernikeAngular`. -/
theorem zernikeAngular_def (m : ℤ) (θ : ℝ) : zernikeAngular m θ =
    if 0 ≤ m then Real.cos ((m.natAbs : ℝ) * θ) else Real.sin ((m.natAbs : ℝ) * θ) := by rfl

/-- Azimuthally symmetric mode `zernikeAngular 0 θ = 1`. -/
@[simp] theorem zernikeAngular_zero (θ : ℝ) : zernikeAngular 0 θ = 1 := by simp [zernikeAngular_def]

/-- Cosine angular mode for `0 ≤ m`. -/
theorem zernikeAngular_of_nonneg {m : ℤ} (hm : 0 ≤ m) (θ : ℝ) :
    zernikeAngular m θ = Real.cos ((m.natAbs : ℝ) * θ) := by
  rw [zernikeAngular_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- Sine angular mode for `m < 0`. -/
theorem zernikeAngular_of_neg {m : ℤ} (hm : m < 0) (θ : ℝ) :
    zernikeAngular m θ = Real.sin ((m.natAbs : ℝ) * θ) := by
  rw [zernikeAngular_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm)]

/-- Continuity of `zernikeAngular m`. -/
@[fun_prop] theorem continuous_zernikeAngular (m : ℤ) : Continuous (zernikeAngular m) := by
  by_cases hm : 0 ≤ m
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).congr
      fun θ ↦ (zernikeAngular_of_nonneg hm θ).symm
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).congr
      fun θ ↦ (zernikeAngular_of_neg (not_le.mp hm) θ).symm

private lemma integral_cos_int_mul_neg_pi_pi (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]; ring
  · rw [intervalIntegral.integral_comp_mul_left Real.cos (Int.cast_ne_zero.mpr hk), integral_cos]
    simp [mul_neg, Real.sin_neg, Real.sin_int_mul_pi]

private lemma integral_odd_neg_pi_pi {f : ℝ → ℝ} (hf : ∀ θ, f (-θ) = -f θ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg, hf, intervalIntegral.integral_neg] at hcomp; linarith

private lemma integral_half_cos_comb_neg_pi_pi (s : ℝ) {k₁ k₂ : ℤ} (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi,
        (Real.cos ((k₁ : ℝ) * θ) / 2 + s * (Real.cos ((k₂ : ℝ) * θ) / 2)) = 0 := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    integral_cos_int_mul_neg_pi_pi, integral_cos_int_mul_neg_pi_pi,
    ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  norm_num

/-- **Angular Zernike orthogonality** on `[-π, π]`: distinct modes `m ≠ m'` are orthogonal. -/
theorem integral_zernikeAngular_mul_eq_zero {m m' : ℤ} (hmm' : m ≠ m') :
    ∫ θ in (-Real.pi)..Real.pi, zernikeAngular m θ * zernikeAngular m' θ = 0 := by
  by_cases hm : 0 ≤ m <;> by_cases hm' : 0 ≤ m'
  · simp only [zernikeAngular_of_nonneg hm, zernikeAngular_of_nonneg hm']
    rw [show (fun θ : ℝ ↦ Real.cos ((m.natAbs : ℝ) * θ) * Real.cos ((m'.natAbs : ℝ) * θ)) =
        fun θ ↦ Real.cos ((((m.natAbs : ℤ) - m'.natAbs : ℤ) : ℝ) * θ) / 2 +
          1 * (Real.cos ((((m.natAbs : ℤ) + m'.natAbs : ℤ) : ℝ) * θ) / 2) by
      ext θ; rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, sub_mul, add_mul,
        one_mul, ← add_div, ← Real.two_mul_cos_mul_cos]; ring]
    exact integral_half_cos_comb_neg_pi_pi 1 (by omega) (by omega)
  · simp only [zernikeAngular_of_nonneg hm, zernikeAngular_of_neg (not_le.mp hm')]
    exact integral_odd_neg_pi_pi fun θ ↦ by simp [Real.cos_neg, Real.sin_neg]
  · simp only [zernikeAngular_of_neg (not_le.mp hm), zernikeAngular_of_nonneg hm']
    exact integral_odd_neg_pi_pi fun θ ↦ by simp [Real.cos_neg, Real.sin_neg]
  · simp only [zernikeAngular_of_neg (not_le.mp hm), zernikeAngular_of_neg (not_le.mp hm')]
    rw [show (fun θ : ℝ ↦ Real.sin ((m.natAbs : ℝ) * θ) * Real.sin ((m'.natAbs : ℝ) * θ)) =
        fun θ ↦ Real.cos ((((m.natAbs : ℤ) - m'.natAbs : ℤ) : ℝ) * θ) / 2 +
          (-1) * (Real.cos ((((m.natAbs : ℤ) + m'.natAbs : ℤ) : ℝ) * θ) / 2) by
      ext θ; rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, sub_mul, add_mul,
        neg_one_mul, ← sub_eq_add_neg, ← sub_div, ← Real.two_mul_sin_mul_sin]; ring]
    exact integral_half_cos_comb_neg_pi_pi (-1) (by omega) (by omega)

private lemma integral_sq_half_cos_neg_pi_pi {m : ℤ} (htwo : (2 : ℤ) * m.natAbs ≠ 0) (s : ℝ)
    (f : ℝ → ℝ) (hf : ∀ θ, f θ = (1 : ℝ) / 2 +
      s * (Real.cos ((((2 : ℤ) * m.natAbs : ℤ) : ℝ) * θ) / 2)) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = Real.pi := by
  simp_rw [hf]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    integral_cos_int_mul_neg_pi_pi, ite_eq_right_iff.mpr fun h ↦ absurd h htwo]
  norm_num; ring

/-- **Angular Zernike squared norm** on `[-π, π]`: `2 * π` for `m = 0` and `π` for `m ≠ 0`. -/
theorem integral_zernikeAngular_sq (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, zernikeAngular m θ ^ 2 =
      if m = 0 then 2 * Real.pi else Real.pi := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [zernikeAngular_zero]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
    have htwo : (2 : ℤ) * m.natAbs ≠ 0 := by omega
    by_cases hm : 0 ≤ m
    · simp only [zernikeAngular_of_nonneg hm]
      refine integral_sq_half_cos_neg_pi_pi htwo 1 _ fun θ ↦ ?_
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_assoc, Real.cos_sq,
        mul_comm (2 : ℝ) ((m.natAbs : ℝ) * θ)]; ring
    · simp only [zernikeAngular_of_neg (not_le.mp hm)]
      refine integral_sq_half_cos_neg_pi_pi htwo (-1) _ fun θ ↦ ?_
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_assoc, Real.sin_sq_eq_half_sub,
        mul_comm (2 : ℝ) ((m.natAbs : ℝ) * θ)]; ring

/-- Real polar Zernike mode $Z_n^m(\rho, \theta)$, defined by
`zernikeNormConst n m * (zernikeRadial n m.natAbs).eval ρ * zernikeAngular m θ` when
`|m| ≤ n` and `2 ∣ (n - |m|)`, and `0` otherwise. -/
noncomputable def zernikePolar (n : ℕ) (m : ℤ) (ρ θ : ℝ) : ℝ :=
  if m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 then
    zernikeNormConst n m * (zernikeRadial n m.natAbs).eval ρ * zernikeAngular m θ else 0

/-- Definitional formula for `Polynomial.zernikePolar`. -/
theorem zernikePolar_def (n : ℕ) (m : ℤ) (ρ θ : ℝ) : zernikePolar n m ρ θ =
    if m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 then
      zernikeNormConst n m * (zernikeRadial n m.natAbs).eval ρ * zernikeAngular m θ else 0 := by rfl

/-- Vanishing of `zernikePolar n m` when `¬(m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0)`. -/
@[simp, grind =] theorem zernikePolar_of_not {n : ℕ} {m : ℤ}
    (h : ¬(m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0)) (ρ θ : ℝ) : zernikePolar n m ρ θ = 0 := by
  rw [zernikePolar_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Expanded formula for `zernikePolar n m` at valid Zernike indices. -/
theorem zernikePolar_eq {n : ℕ} {m : ℤ} (hm : m.natAbs ≤ n) (heven : (n - m.natAbs) % 2 = 0)
    (ρ θ : ℝ) : zernikePolar n m ρ θ =
      zernikeNormConst n m * (zernikeRadial n m.natAbs).eval ρ * zernikeAngular m θ := by
  rw [zernikePolar_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, heven⟩ h]

/-- Joint continuity of `p ↦ zernikePolar n m p.1 p.2` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_zernikePolar (n : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ zernikePolar n m p.1 p.2) := by
  by_cases h : m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0
  · simp_rw [zernikePolar_eq h.1 h.2]
    exact (continuous_const.mul ((zernikeRadial n m.natAbs).continuous.comp continuous_fst)).mul
      ((continuous_zernikeAngular m).comp continuous_snd)
  · simp_rw [zernikePolar_of_not h]; exact continuous_const

private lemma setIntegral_zernikePolar_mul_factor {n n' : ℕ} {m m' : ℤ}
    (h1 : m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0)
    (h2 : m'.natAbs ≤ n' ∧ (n' - m'.natAbs) % 2 = 0) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        zernikePolar n m p.1 p.2 * zernikePolar n' m' p.1 p.2 * p.1 =
      (zernikeNormConst n m * zernikeNormConst n' m' *
        ∫ ρ in (0 : ℝ)..1,
          (zernikeRadial n m.natAbs).eval ρ * (zernikeRadial n' m'.natAbs).eval ρ * ρ) *
        ∫ θ in (-Real.pi)..Real.pi, zernikeAngular m θ * zernikeAngular m' θ := by
  let fr : ℝ → ℝ := fun ρ ↦ zernikeNormConst n m * zernikeNormConst n' m' *
    ((zernikeRadial n m.natAbs).eval ρ * (zernikeRadial n' m'.natAbs).eval ρ * ρ)
  let fa : ℝ → ℝ := fun θ ↦ zernikeAngular m θ * zernikeAngular m' θ
  have hsep : (fun p : ℝ × ℝ ↦ zernikePolar n m p.1 p.2 * zernikePolar n' m' p.1 p.2 * p.1) =
      fun p ↦ fr p.1 * fa p.2 := by
    ext p; dsimp only [fr, fa]; rw [zernikePolar_eq h1.1 h1.2, zernikePolar_eq h2.1 h2.2]; ring
  rw [hsep, Measure.volume_eq_prod, setIntegral_prod_mul fr fa]
  dsimp only [fr, fa]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const_mul]

/-- **Polar unit-disk `L²` orthogonality** for distinct `(n, m) ≠ (n', m')`. Holds unconditionally
since invalid modes vanish identically. -/
theorem integral_zernikePolar_mul_eq_zero {n n' : ℕ} {m m' : ℤ} (hne : (n, m) ≠ (n', m')) :
    (1 / Real.pi) * ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        zernikePolar n m p.1 p.2 * zernikePolar n' m' p.1 p.2 * p.1 = 0 := by
  by_cases h1 : m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0
  · by_cases h2 : m'.natAbs ≤ n' ∧ (n' - m'.natAbs) % 2 = 0
    · rw [setIntegral_zernikePolar_mul_factor h1 h2]
      rcases eq_or_ne m m' with rfl | hmm'
      · rw [integral_zernikeRadial_mul_eq_zero (fun h ↦ hne (Prod.ext h rfl)),
          mul_zero, zero_mul, mul_zero]
      · rw [integral_zernikeAngular_mul_eq_zero hmm', mul_zero, mul_zero]
    · simp [zernikePolar_of_not h2]
  · simp [zernikePolar_of_not h1]

/-- **Polar unit-disk `L²` orthonormality** for valid Zernike indices `(n, m)` and `(n', m')`. -/
theorem integral_zernikePolar_mul {n n' : ℕ} {m m' : ℤ}
    (hm : m.natAbs ≤ n) (heven : (n - m.natAbs) % 2 = 0)
    (hm' : m'.natAbs ≤ n') (heven' : (n' - m'.natAbs) % 2 = 0) :
    (1 / Real.pi) * ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        zernikePolar n m p.1 p.2 * zernikePolar n' m' p.1 p.2 * p.1 =
      if (n, m) = (n', m') then 1 else 0 := by
  split_ifs with heq
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    rw [setIntegral_zernikePolar_mul_factor ⟨hm, heven⟩ ⟨hm, heven⟩]
    simp_rw [← sq, integral_zernikeRadial_sq hm heven, integral_zernikeAngular_sq m,
      zernikeNormConst_sq n m]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    split_ifs <;> field_simp [hpi, hn1]
  · exact integral_zernikePolar_mul_eq_zero heq

end Polar

/-! ### 3. Cartesian Zernike Modes on `EuclideanSpace ℝ (Fin 2)` -/

section Disk

/-- Cartesian Zernike mode $Z_n^m(x)$ on `EuclideanSpace ℝ (Fin 2)`, defined via polar
coordinates `ρ = ‖x‖` and `θ = Complex.arg ⟨x 0, x 1⟩`. -/
noncomputable def zernikeDisk (n : ℕ) (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikePolar n m ‖x‖ (Complex.arg ⟨x 0, x 1⟩)

/-- Definitional formula for `Polynomial.zernikeDisk`. -/
theorem zernikeDisk_def (n : ℕ) (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk n m x = zernikePolar n m ‖x‖ (Complex.arg ⟨x 0, x 1⟩) := by rfl

/-- Vanishing of `zernikeDisk n m` when `¬(m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0)`. -/
@[simp, grind =] theorem zernikeDisk_of_not {n : ℕ} {m : ℤ}
    (h : ¬(m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0)) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk n m x = 0 := by rw [zernikeDisk_def, zernikePolar_of_not h]

private lemma norm_polar_finTwo {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(|r * Real.cos θ| ^ 2 + |r * Real.sin θ| ^ 2) = r
  simp only [sq_abs]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr]

/-- Agreement of `zernikeDisk n m` with `zernikePolar n m` on `0 < r`, `θ ∈ (-π, π)`. -/
theorem zernikeDisk_polarCoord {n : ℕ} {m : ℤ} {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    zernikeDisk n m !₂[r * Real.cos θ, r * Real.sin θ] = zernikePolar n m r θ := by
  have hz : (⟨(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 0,
      (!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have harg : Complex.arg
      ⟨(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 0,
        (!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 1⟩ = θ := by
    rw [hz]; exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
  rw [zernikeDisk_def, norm_polar_finTwo hr.le θ, harg]

private lemma norm_euclideanFinTwo_eq_complex_norm (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = ‖(⟨x 0, x 1⟩ : ℂ)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, ← sq]

private lemma norm_pow_mul_exp_arg (z : ℂ) (k : ℕ) :
    (‖z‖ : ℂ) ^ k * Complex.exp (((k : ℝ) * Complex.arg z : ℝ) * Complex.I) = z ^ k := by
  calc (‖z‖ : ℂ) ^ k * Complex.exp (((k : ℝ) * Complex.arg z : ℝ) * Complex.I)
      = (‖z‖ : ℂ) ^ k * Complex.exp ((k : ℕ) * (Complex.arg z * Complex.I)) := by
        congr 2; push_cast; ring
    _ = (‖z‖ : ℂ) ^ k * (Complex.exp (Complex.arg z * Complex.I)) ^ k := by
        rw [Complex.exp_natCast_mul]
    _ = ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) ^ k := by rw [← mul_pow]
    _ = z ^ k := by rw [Complex.norm_mul_exp_arg_mul_I]

private lemma norm_pow_mul_cos_arg (z : ℂ) (k : ℕ) :
    ‖z‖ ^ k * Real.cos ((k : ℝ) * Complex.arg z) = (z ^ k).re := by
  have h := congrArg Complex.re (norm_pow_mul_exp_arg z k)
  simpa only [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] using h

private lemma norm_pow_mul_sin_arg (z : ℂ) (k : ℕ) :
    ‖z‖ ^ k * Real.sin ((k : ℝ) * Complex.arg z) = (z ^ k).im := by
  have h := congrArg Complex.im (norm_pow_mul_exp_arg z k)
  simpa only [Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] using h

/-- Global polynomial-and-harmonic-monomial Cartesian representation of `zernikeDisk n m` on
`EuclideanSpace ℝ (Fin 2)` for valid indices `m.natAbs ≤ n` and `(n - m.natAbs) % 2 = 0`. -/
theorem zernikeDisk_eq_complex {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (heven : (n - m.natAbs) % 2 = 0) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk n m x = zernikeNormConst n m *
      (jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) *
      (if 0 ≤ m then (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).re)
       else (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).im)) := by
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have htrig : ‖x‖ ^ m.natAbs * zernikeAngular m (Complex.arg ⟨x 0, x 1⟩) =
      if 0 ≤ m then (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).re)
      else (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).im) := by
    rw [norm_euclideanFinTwo_eq_complex_norm]
    split_ifs with hm0
    · rw [zernikeAngular_of_nonneg hm0, norm_pow_mul_cos_arg]
    · rw [zernikeAngular_of_neg (not_le.mp hm0), norm_pow_mul_sin_arg]
  rw [zernikeDisk_def, zernikePolar_eq hm heven, zernikeRadial_eq_jacobiPoly hm heven]
  simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one, hnorm_sq]
  linear_combination (zernikeNormConst n m *
    (jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1)) *
    htrig

/-- Global continuity of `zernikeDisk n m` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem continuous_zernikeDisk (n : ℕ) (m : ℤ) : Continuous (zernikeDisk n m) := by
  by_cases h : m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0
  · have heq : zernikeDisk n m = fun x ↦ zernikeNormConst n m *
        (jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) *
        (if 0 ≤ m then (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).re)
         else (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).im)) := by
      ext x; exact zernikeDisk_eq_complex h.1 h.2 x
    have hx0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hx1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hz : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ) := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ)) =
          fun x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I by ext x; apply Complex.ext <;> simp]
      exact (Complex.continuous_ofReal.comp hx0).add
        ((Complex.continuous_ofReal.comp hx1).mul continuous_const)
    have hpoly : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        (jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).eval
          (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) :=
      (jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).continuous.comp
        ((continuous_const.mul ((hx0.pow 2).add (hx1.pow 2))).sub continuous_const)
    have hang : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        if 0 ≤ m then (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).re)
        else (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).im) := by
      split_ifs <;> [exact Complex.continuous_re.comp (hz.pow m.natAbs);
        exact Complex.continuous_im.comp (hz.pow m.natAbs)]
    rw [heq]; exact (continuous_const.mul hpoly).mul hang
  · rw [show zernikeDisk n m = fun _ ↦ 0 by ext x; exact zernikeDisk_of_not h x]
    exact continuous_const

private lemma sqrt_four_eq : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Piston mode `Z_0^0(x) = 1`. -/
theorem zernikeDisk_zero_zero (x : EuclideanSpace ℝ (Fin 2)) : zernikeDisk 0 0 x = 1 := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]; simp [jacobiPoly_zero]

/-- Horizontal tilt mode `Z_1^1(x) = 2 x_0`. -/
theorem zernikeDisk_one_one (x : EuclideanSpace ℝ (Fin 2)) : zernikeDisk 1 1 x = 2 * x 0 := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]
  norm_num [jacobiPoly_zero, zernikeNormConst_def, sqrt_four_eq]

/-- Vertical tilt mode `Z_1^{-1}(x) = 2 x_1`. -/
theorem zernikeDisk_one_neg_one (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 1 (-1) x = 2 * x 1 := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]
  norm_num [jacobiPoly_zero, zernikeNormConst_def, sqrt_four_eq]

/-- Defocus mode `Z_2^0(x) = √3 * (2 (x_0^2 + x_1^2) - 1)`. -/
theorem zernikeDisk_two_zero (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 2 0 x = Real.sqrt 3 * (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]
  norm_num [jacobiPoly_one, zernikeNormConst_def]

/-- `0°/90°` x-astigmatism mode `Z_2^2(x) = √6 * (x_0^2 - x_1^2)`. -/
theorem zernikeDisk_two_two (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 2 2 x = Real.sqrt 6 * (x 0 ^ 2 - x 1 ^ 2) := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]
  norm_num [jacobiPoly_zero, zernikeNormConst_def, sq, Complex.mul_re]

/-- `45°` y-astigmatism mode `Z_2^{-2}(x) = √6 * (2 x_0 x_1)`. -/
theorem zernikeDisk_two_neg_two (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 2 (-2) x = Real.sqrt 6 * (2 * x 0 * x 1) := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]
  norm_num [jacobiPoly_zero, zernikeNormConst_def, sq, Complex.mul_im]; ring

/-- Horizontal (x-)coma mode `Z_3^1(x) = 2 √2 * (3 (x_0^2 + x_1^2) - 2) * x_0`. -/
theorem zernikeDisk_three_one (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 3 1 x = 2 * Real.sqrt 2 * (3 * (x 0 ^ 2 + x 1 ^ 2) - 2) * x 0 := by
  rw [zernikeDisk_eq_complex (by decide) (by decide), zernikeNormConst_of_ne_zero _ (by decide)]
  simp only [Int.natAbs_one, Nat.cast_one, Nat.cast_ofNat, show (3 - 1) / 2 = 1 by decide,
    jacobiPoly_one, eval_add, eval_mul, eval_C, eval_X, show (0 : ℤ) ≤ 1 by decide, ↓reduceIte,
    pow_one, show ((⟨x 0, x 1⟩ : ℂ).re) = x 0 from rfl]
  rw [show 2 * ((3 : ℝ) + 1) = 8 by norm_num, sqrt_eight_eq]; ring

/-- Vertical (y-)coma mode `Z_3^{-1}(x) = 2 √2 * (3 (x_0^2 + x_1^2) - 2) * x_1`. -/
theorem zernikeDisk_three_neg_one (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 3 (-1) x = 2 * Real.sqrt 2 * (3 * (x 0 ^ 2 + x 1 ^ 2) - 2) * x 1 := by
  rw [zernikeDisk_eq_complex (by decide) (by decide), zernikeNormConst_of_ne_zero _ (by decide)]
  simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, Nat.cast_ofNat,
    show (3 - 1) / 2 = 1 by decide, jacobiPoly_one, eval_add, eval_mul, eval_C, eval_X,
    show ¬((0 : ℤ) ≤ -1) by decide, ↓reduceIte, pow_one,
    show ((⟨x 0, x 1⟩ : ℂ).im) = x 1 from rfl]
  rw [show 2 * ((3 : ℝ) + 1) = 8 by norm_num, sqrt_eight_eq]; ring

/-- Horizontal (x-)trefoil mode `Z_3^3(x) = 2 √2 * (x_0^3 - 3 x_0 x_1^2)`. -/
theorem zernikeDisk_three_three (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 3 3 x = 2 * Real.sqrt 2 * (x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]
  norm_num [jacobiPoly_zero, zernikeNormConst_def, sqrt_eight_eq, pow_succ, Complex.mul_re,
    Complex.mul_im]; ring

/-- Vertical (y-)trefoil mode `Z_3^{-3}(x) = 2 √2 * (3 x_0^2 x_1 - x_1^3)`. -/
theorem zernikeDisk_three_neg_three (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 3 (-3) x = 2 * Real.sqrt 2 * (3 * x 0 ^ 2 * x 1 - x 1 ^ 3) := by
  rw [zernikeDisk_eq_complex (by decide) (by decide)]
  norm_num [jacobiPoly_zero, zernikeNormConst_def, sqrt_eight_eq, pow_succ, Complex.mul_re,
    Complex.mul_im]; ring

/-- Primary spherical mode `Z_4^0(x) = √5 * (6 (x_0^2 + x_1^2)^2 - 6 (x_0^2 + x_1^2) + 1)`. -/
theorem zernikeDisk_four_zero (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDisk 4 0 x =
      Real.sqrt 5 * (6 * (x 0 ^ 2 + x 1 ^ 2) ^ 2 - 6 * (x 0 ^ 2 + x 1 ^ 2) + 1) := by
  rw [zernikeDisk_eq_complex (by decide) (by decide), zernikeNormConst_zero]
  simp only [Int.natAbs_zero, Nat.cast_zero, Nat.sub_zero, pow_zero, show 4 / 2 = 2 by decide,
    jacobiPoly_zero_zero_two, eval_sub, eval_mul, eval_C, eval_pow, eval_X, le_refl, ↓reduceIte,
    Complex.one_re, mul_one]
  norm_num; ring

end Disk

/-! ### 4. Euclidean Unit-Disk `L²` Orthonormality, Zero Pupil Mean, and Parseval Identity -/

section UnitDiskOrthogonality

private lemma integral_ball_fin_two_eq_polar (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        f !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] * p.1 := by
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have he_apply (p : ℝ × ℝ) : e p = !₂[p.1, p.2] := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  rw [← integral_indicator measurableSet_ball, ← he_mp.integral_comp',
    ← integral_comp_polarCoord_symm]
  have hset : ∀ p ∈ polarCoord.target,
      p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f (e (polarCoord.symm p)) =
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ f !₂[q.1 * Real.cos q.2, q.1 * Real.sin q.2] * q.1) p := by
    intro p hp
    have hep : e (polarCoord.symm p) = !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
      rw [he_apply]; rfl
    have hiff : e (polarCoord.symm p) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
        p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      rw [Metric.mem_ball, dist_zero_right, hep, norm_polar_finTwo hp.1.le p.2]
      exact ⟨fun hlt ↦ ⟨⟨hp.1, hlt⟩, hp.2⟩, fun hmem ↦ hmem.1.2⟩
    by_cases hmem : e (polarCoord.symm p) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem), hep, smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hiff.mpr hmem), smul_zero]
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr hsub]

private lemma integral_zernikeDisk_mul_eq_polar (n n' : ℕ) (m m' : ℤ) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeDisk n m x * zernikeDisk n' m' x =
      (1 / Real.pi) * ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        zernikePolar n m p.1 p.2 * zernikePolar n' m' p.1 p.2 * p.1 := by
  rw [integral_ball_fin_two_eq_polar]
  exact congrArg (1 / Real.pi * ·) (setIntegral_congr_fun
    (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ by
      rw [zernikeDisk_polarCoord hp.1.1 hp.2, zernikeDisk_polarCoord hp.1.1 hp.2])

/-- Integrability of `zernikeDisk n m * zernikeDisk n' m'` on `Metric.ball 0 1`. -/
theorem integrableOn_zernikeDisk_mul (n n' : ℕ) (m m' : ℤ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ zernikeDisk n m x * zernikeDisk n' m' x)
      (Metric.ball 0 1) volume :=
  ((continuous_zernikeDisk n m).mul
    (continuous_zernikeDisk n' m')).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall

/-- **Euclidean unit-disk `L²` orthogonality** for distinct `(n, m) ≠ (n', m')` (unconditional). -/
theorem integral_zernikeDisk_mul_eq_zero {n n' : ℕ} {m m' : ℤ} (hne : (n, m) ≠ (n', m')) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeDisk n m x * zernikeDisk n' m' x = 0 := by
  rw [integral_zernikeDisk_mul_eq_polar]; exact integral_zernikePolar_mul_eq_zero hne

/-- **Euclidean unit-disk `L²` orthonormality** for valid Zernike indices `(n, m)` and
`(n', m')`. -/
theorem integral_zernikeDisk_mul {n n' : ℕ} {m m' : ℤ}
    (hm : m.natAbs ≤ n) (heven : (n - m.natAbs) % 2 = 0)
    (hm' : m'.natAbs ≤ n') (heven' : (n' - m'.natAbs) % 2 = 0) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeDisk n m x * zernikeDisk n' m' x = if (n, m) = (n', m') then 1 else 0 := by
  rw [integral_zernikeDisk_mul_eq_polar]; exact integral_zernikePolar_mul hm heven hm' heven'

/-- **Zero pupil mean for non-piston Zernike modes**: for every `(n, m) ≠ (0, 0)`,
`∫_{B(0, 1)} Z_n^m(x) dx = 0` (unconditional, as invalid modes vanish). -/
theorem integral_zernikeDisk_eq_zero_of_ne_zero {n : ℕ} {m : ℤ} (hne : (n, m) ≠ (0, 0)) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, zernikeDisk n m x = 0 := by
  have h0 := integral_zernikeDisk_mul_eq_zero hne
  rw [show (fun x ↦ zernikeDisk n m x * zernikeDisk 0 0 x) = fun x ↦ zernikeDisk n m x by
    ext x; rw [zernikeDisk_zero_zero, mul_one]] at h0
  exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero Real.pi_pos.ne')

/-- **Parseval / squared RMS wavefront error identity** on `Metric.ball 0 1` for a finite set `S`
of valid Zernike indices and coefficients `a : ℕ × ℤ → ℝ`. -/
theorem integral_sq_sum_zernikeDisk_eq_sum_sq (S : Finset (ℕ × ℤ))
    (hS : ∀ k ∈ S, k.2.natAbs ≤ k.1 ∧ (k.1 - k.2.natAbs) % 2 = 0) (a : ℕ × ℤ → ℝ) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) ^ 2 = ∑ k ∈ S, a k ^ 2 := by
  have hexp : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) ^ 2) = fun x ↦ ∑ k ∈ S, ∑ l ∈ S,
        (a k * a l) * (zernikeDisk k.1 k.2 x * zernikeDisk l.1 l.2 x) := by
    ext x; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp, integral_finsetSum S]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum S fun l _ ↦
      (integrableOn_zernikeDisk_mul k.1 l.1 k.2 l.2).const_mul (a k * a l), Finset.mul_sum]
    have hdiag : ∑ l ∈ S, (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        a k * a l * (zernikeDisk k.1 k.2 x * zernikeDisk l.1 l.2 x) =
        ∑ l ∈ S, (a k * a l) * (if k = l then 1 else 0) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [integral_const_mul, mul_left_comm,
          integral_zernikeDisk_mul (hS k hk).1 (hS k hk).2 (hS l hl).1 (hS l hl).2]
    rw [hdiag, Finset.sum_eq_single k]
    · simp [sq]
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro hnk; exact absurd hk hnk
  · intro k _; exact integrable_finsetSum S fun l _ ↦
      (integrableOn_zernikeDisk_mul k.1 l.1 k.2 l.2).const_mul (a k * a l)

/-- **RMS wavefront error identity**: square-root form of
`integral_sq_sum_zernikeDisk_eq_sum_sq`. -/
theorem sqrt_integral_sq_sum_zernikeDisk_eq_sqrt_sum_sq (S : Finset (ℕ × ℤ))
    (hS : ∀ k ∈ S, k.2.natAbs ≤ k.1 ∧ (k.1 - k.2.natAbs) % 2 = 0) (a : ℕ × ℤ → ℝ) :
    Real.sqrt ((1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) ^ 2) = Real.sqrt (∑ k ∈ S, a k ^ 2) := by
  rw [integral_sq_sum_zernikeDisk_eq_sum_sq S hS a]

/-- **Pupil mean identity** for a finite Zernike wavefront expansion: when `(0, 0) ∈ S`, the
normalized pupil average equals `a (0, 0)` (and `0` otherwise). -/
theorem integral_sum_zernikeDisk_eq_of_mem (S : Finset (ℕ × ℤ)) (a : ℕ × ℤ → ℝ) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∑ k ∈ S, a k * zernikeDisk k.1 k.2 x = if (0, 0) ∈ S then a (0, 0) else 0 := by
  classical
  have hint : ∀ k ∈ S, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      a k * zernikeDisk k.1 k.2 x) (Metric.ball 0 1) volume := fun k _ ↦ by
    simpa only [IntegrableOn, zernikeDisk_zero_zero, mul_one] using
      (integrableOn_zernikeDisk_mul k.1 0 k.2 0).const_mul (a k)
  rw [integral_finsetSum S hint, Finset.mul_sum]
  have hterm : ∀ k ∈ S, (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      a k * zernikeDisk k.1 k.2 x = if k = (0, 0) then a (0, 0) else 0 := by
    intro k _; rw [integral_const_mul, mul_left_comm]
    by_cases hk : k = (0, 0)
    · subst hk
      have h00 := integral_zernikeDisk_mul (n := 0) (n' := 0) (m := 0) (m' := 0)
        (by decide) (by decide) (by decide) (by decide)
      simp only [zernikeDisk_zero_zero, mul_one, ↓reduceIte] at h00
      dsimp only; simp only [zernikeDisk_zero_zero, h00, mul_one, ↓reduceIte]
    · rw [integral_zernikeDisk_eq_zero_of_ne_zero hk, mul_zero, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  rw [Finset.sum_congr rfl hterm]; simp [Finset.sum_ite_eq']

/-- **Piston-removed RMS variance identity**: when `(0, 0) ∈ S` and all indices in `S` are valid,
subtracting `a (0, 0)` yields the sum of squared non-piston coefficients. -/
theorem integral_sq_sub_mean_sum_zernikeDisk {S : Finset (ℕ × ℤ)}
    (hS : ∀ k ∈ S, k.2.natAbs ≤ k.1 ∧ (k.1 - k.2.natAbs) % 2 = 0)
    (h0 : (0, 0) ∈ S) (a : ℕ × ℤ → ℝ) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) - a (0, 0)) ^ 2 =
      ∑ k ∈ S.erase (0, 0), a k ^ 2 := by
  classical
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) - a (0, 0)) ^ 2) =
      fun x ↦ (∑ k ∈ S.erase (0, 0), a k * zernikeDisk k.1 k.2 x) ^ 2 by
    ext x; rw [← Finset.add_sum_erase S (fun k ↦ a k * zernikeDisk k.1 k.2 x) h0,
      zernikeDisk_zero_zero, mul_one, add_sub_cancel_left]]
  exact integral_sq_sum_zernikeDisk_eq_sum_sq (S.erase (0, 0))
    (fun k hk ↦ hS k (Finset.mem_of_mem_erase hk)) a

end UnitDiskOrthogonality

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Concrete Parseval and zero-mean witness**: for `W(x) = 3 Z_2^0(x) + 4 Z_4^0(x)` combining
defocus and primary spherical aberration, the pupil mean vanishes, the mean-square wavefront error
equals `25`, and the RMS wavefront error equals `5`. -/
theorem zernikeDisk_defocus_spherical_parseval_witness :
    let S : Finset (ℕ × ℤ) := {(2, 0), (4, 0)}
    let a : ℕ × ℤ → ℝ := fun k ↦ if k = (2, 0) then 3 else if k = (4, 0) then 4 else 0
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∑ k ∈ S, a k * zernikeDisk k.1 k.2 x = 0 ∧
      (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) ^ 2 = 25 ∧
      Real.sqrt ((1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) ^ 2) = 5 := by
  classical
  dsimp only
  let S : Finset (ℕ × ℤ) := {(2, 0), (4, 0)}
  let a : ℕ × ℤ → ℝ := fun k ↦ if k = (2, 0) then 3 else if k = (4, 0) then 4 else 0
  have hS : ∀ k ∈ S, k.2.natAbs ≤ k.1 ∧ (k.1 - k.2.natAbs) % 2 = 0 := fun k hk ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> decide
  have hsq : (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∑ k ∈ S, a k * zernikeDisk k.1 k.2 x) ^ 2 = 25 := by
    rw [integral_sq_sum_zernikeDisk_eq_sum_sq S hS a, Finset.sum_pair (by decide)]
    simp [a]; norm_num
  refine ⟨?_, hsq, by rw [hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]⟩
  rw [integral_sum_zernikeDisk_eq_of_mem S a,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (0, 0) ∉ S)]

/-- **Sharpness of `(n, m) ≠ (0, 0)`**: the piston mode `(0, 0)` has normalized pupil mean
`1 ≠ 0` (and unweighted integral `π ≠ 0`). -/
theorem zernikeDisk_zero_zero_pupil_mean_ne_zero :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, zernikeDisk 0 0 x = 1 ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, zernikeDisk 0 0 x ≠ 0 := by
  have h1 : (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      zernikeDisk 0 0 x = 1 := by
    simpa [zernikeDisk_zero_zero] using integral_zernikeDisk_mul (n := 0) (n' := 0) (m := 0)
      (m' := 0) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h1, fun h0 ↦ ?_⟩; rw [h0, mul_zero] at h1; norm_num at h1

/-- **Sharpness of `|m| ≤ n ∧ (n - |m|) % 2 = 0`**: at `(n, m) = (2, 1)` where `(2 - 1) % 2 = 1`,
`zernikeDisk 2 1` vanishes identically so its squared `L²` norm is `0 ≠ 1`. -/
theorem zernikeDisk_invalid_index_norm_ne_one :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeDisk 2 1 x * zernikeDisk 2 1 x = 0 ∧
      (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeDisk 2 1 x * zernikeDisk 2 1 x ≠ 1 := by
  have h0 : (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      zernikeDisk 2 1 x * zernikeDisk 2 1 x = 0 := by
    simp_rw [zernikeDisk_of_not (by decide : ¬(((1 : ℤ).natAbs) ≤ 2 ∧
      (2 - (1 : ℤ).natAbs) % 2 = 0))]; simp
  exact ⟨h0, by rw [h0]; norm_num⟩

end Witnesses

end Polynomial
