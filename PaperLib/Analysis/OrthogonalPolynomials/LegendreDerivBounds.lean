module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import PaperLib.Analysis.OrthogonalPolynomials.LegendreDerivBounds.BesselEnvelope
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Antonov–Kholshevnikov–Shaidulin Uniform Bounds for Legendre Polynomial Differences and Derivatives

Formalizes the sharp uniform inequality of Antonov, Kholshevnikov, and Shaidulin (2010, eq. 27)
for differences and derivatives of classical real Legendre polynomials `Polynomial.legendre`:
$$\left|P_{n-1}(x) - P_{n+1}(x)\right| <
  \frac{2 A (1 - x^2)^{1 / 4}}{\sqrt{n + 1 / 3}}, \qquad
  A = \frac{825031}{1000000},$$
for all $n \ge 2$ and $x \in (-1, 1)$ (with nonstrict inequality on $[-1, 1]$), together with
the implied $(1 - x^2) |P_n'(x)|$ bound and sharp $n = 1$ and endpoint counterexamples.

## Main declarations

* `Polynomial.antonovConst`, `Polynomial.antonovConst_def`: the sharp constant
  `825031 / 1000000`.
* `Polynomial.one_sub_X_sq_mul_derivative_legendre`: the identity
  $(1 - X^2) P_n' = \frac{n(n+1)}{2n+1}(P_{n-1} - P_{n+1})$ for $n \ge 1$.
* `Polynomial.abs_legendre_one_sub_three_lt`, `Polynomial.abs_legendre_one_sub_three_le`:
  direct $n = 2$ proof via $(1 - x^2)^{3/4} |x|$ maximization on $[0, 1]$.
* `Polynomial.abs_legendre_sub_lt`, `Polynomial.abs_legendre_sub_le`:
  Antonov–Kholshevnikov–Shaidulin inequality for all $n \ge 2$ on $(-1, 1)$ and $[-1, 1]$.
* `Polynomial.abs_one_sub_sq_mul_derivative_legendre_lt`,
  `Polynomial.abs_one_sub_sq_mul_derivative_legendre_le`: derivative forms for $n \ge 2$.
* `Polynomial.not_abs_legendre_sub_le_one_at_zero`,
  `Polynomial.not_abs_one_sub_sq_mul_derivative_legendre_le_one_at_zero`,
  `Polynomial.not_abs_legendre_sub_lt_at_one`,
  `Polynomial.not_abs_legendre_sub_lt_at_neg_one`: sharpness counterexamples at $n = 1$ and
  $x = \pm 1$.

## References

* Mehdi Hamzehnejad, Mohammad Mehdi Hosseini, Abbas Salemi, *An improved bound on Legendre
  approximation*, arXiv:2207.13477 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology Real

namespace Polynomial

/-- Sharp Antonov–Kholshevnikov–Shaidulin constant $A = \lceil 10^6 \sup_{z \ge 0}
\sqrt{z}\, J_1(z) \rceil / 10^6 = 825031 / 1000000$. -/
def antonovConst : ℝ := 825031 / 1000000

/-- Definitional unfolding of `Polynomial.antonovConst`. -/
lemma antonovConst_def : antonovConst = 825031 / 1000000 := rfl

section AlgebraicIdentities

private lemma shiftedLegendre_coeff_diff_step (n k : ℕ) (hk : k ≤ n + 1) :
    ((k + 1 : ℤ) * ((n + 2).choose (k + 1) * (n + k + 3).choose (n + 2) -
        n.choose (k + 1) * (n + k + 1).choose n)) =
      2 * (2 * (n : ℤ) + 3) * (n + 1).choose k * (n + k + 1).choose (n + 1) := by
  have h1 : (n + 2).choose (k + 1) * (k + 1) = (n + 2) * (n + 1).choose k := by
    rw [mul_comm, show n + 2 = (n + 1) + 1 by rfl, Nat.add_one_mul_choose_eq (n + 1) k, mul_comm]
  have h2 : (n + k + 3).choose (n + 2) * (n + 2) = (n + k + 3) * (n + k + 2).choose (n + 1) := by
    rw [mul_comm, show n + k + 3 = (n + k + 2) + 1 by omega, show n + 2 = (n + 1) + 1 by rfl,
      Nat.add_one_mul_choose_eq (n + k + 2) (n + 1), mul_comm]
  have h3 : (n + k + 2).choose (n + 1) * (k + 1) = (n + k + 2) * (n + k + 1).choose (n + 1) := by
    have h := (Nat.choose_mul_succ_eq (n + k + 1) (n + 1)).symm
    rw [show n + k + 1 + 1 = n + k + 2 by omega, show n + k + 2 - (n + 1) = k + 1 by omega] at h
    linarith
  have ht1 : (k + 1) * ((k + 1) * (n + 2).choose (k + 1) * (n + k + 3).choose (n + 2)) =
      (n + k + 3) * (n + k + 2) * (n + 1).choose k * (n + k + 1).choose (n + 1) := by
    rw [show (k + 1) * ((k + 1) * (n + 2).choose (k + 1) * (n + k + 3).choose (n + 2)) =
        (k + 1) * (((n + 2).choose (k + 1) * (k + 1)) * (n + k + 3).choose (n + 2)) by ring, h1,
      show (k + 1) * ((n + 2) * (n + 1).choose k * (n + k + 3).choose (n + 2)) =
        (k + 1) * (n + 1).choose k * ((n + k + 3).choose (n + 2) * (n + 2)) by ring, h2,
      show (k + 1) * (n + 1).choose k * ((n + k + 3) * (n + k + 2).choose (n + 1)) =
        (n + k + 3) * (n + 1).choose k * ((n + k + 2).choose (n + 1) * (k + 1)) by ring, h3]
    ring
  have ht1z := congr_arg (Nat.cast : ℕ → ℤ) ht1; push_cast at ht1z
  have hpoly : ((n : ℤ) + k + 3) * ((n : ℤ) + k + 2) - ((n + 1 : ℤ) - k) * ((n : ℤ) - k) =
      2 * (2 * (n : ℤ) + 3) * (k + 1) := by ring
  rcases Nat.lt_or_ge n (k + 1) with hnk | hnk
  · have hzero : ((n + 1 : ℤ) - k) * ((n : ℤ) - k) = 0 := by
      rcases (by omega : k = n ∨ k = n + 1) with rfl | rfl <;> (push_cast; ring)
    rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul, sub_zero]
    have hlhs : ((k + 1 : ℤ) * ((k + 1 : ℤ) * (((n + 2).choose (k + 1) : ℤ) *
        ((n + k + 3).choose (n + 2) : ℤ)))) = (k + 1 : ℤ) * (2 * (2 * (n : ℤ) + 3) *
          ((n + 1).choose k : ℤ) * ((n + k + 1).choose (n + 1) : ℤ)) := by
      linear_combination ht1z + (((n + 1).choose k : ℤ) * ((n + k + 1).choose (n + 1) : ℤ)) *
        (hpoly + hzero)
    exact mul_left_cancel₀ (by positivity : (k + 1 : ℤ) ≠ 0) (by linear_combination hlhs)
  · have ha : (n + 1).choose (k + 1) * (k + 1) = (n + 1 - k) * (n + 1).choose k := by
      simpa [mul_comm] using Nat.choose_succ_right_eq (n + 1) k
    have hb : (n + 1).choose (k + 1) * (n - k) = (n + 1) * n.choose (k + 1) := by
      have h := (Nat.choose_mul_succ_eq n (k + 1)).symm
      rw [show n + 1 - (k + 1) = n - k by omega] at h; linarith
    have hc : (n + k + 1).choose n * (k + 1) = (n + k + 1).choose (n + 1) * (n + 1) := by
      have h := Nat.choose_succ_right_eq (n + k + 1) n
      rw [show n + k + 1 - n = k + 1 by omega] at h; linarith
    have ht2 : (k + 1) * ((k + 1) * n.choose (k + 1) * (n + k + 1).choose n) =
        (n + 1 - k) * (n - k) * (n + 1).choose k * (n + k + 1).choose (n + 1) := by
      have hmul : (n + 1) * ((k + 1) * ((k + 1) * n.choose (k + 1) * (n + k + 1).choose n)) =
          (n + 1) * ((n + 1 - k) * (n - k) * (n + 1).choose k * (n + k + 1).choose (n + 1)) := by
        rw [show (n + 1) * ((k + 1) * ((k + 1) * n.choose (k + 1) * (n + k + 1).choose n)) =
            (k + 1) * ((n + 1) * n.choose (k + 1)) * ((n + k + 1).choose n * (k + 1)) by ring,
          ← hb, hc, show (k + 1) * ((n + 1).choose (k + 1) * (n - k)) *
              ((n + k + 1).choose (n + 1) * (n + 1)) =
            (n + 1) * (n - k) * ((n + 1).choose (k + 1) * (k + 1)) *
              (n + k + 1).choose (n + 1) by ring, ha]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul
    have ht2z := congr_arg (Nat.cast : ℕ → ℤ) ht2
    push_cast [show k ≤ n + 1 by omega, show k ≤ n by omega] at ht2z
    have hlhs : (k + 1 : ℤ) * ((k + 1 : ℤ) * (((n + 2).choose (k + 1) : ℤ) *
        ((n + k + 3).choose (n + 2) : ℤ) - (n.choose (k + 1) : ℤ) *
          ((n + k + 1).choose n : ℤ))) = (k + 1 : ℤ) * (2 * (2 * (n : ℤ) + 3) *
          ((n + 1).choose k : ℤ) * ((n + k + 1).choose (n + 1) : ℤ)) := by
      linear_combination ht1z - ht2z +
        (((n + 1).choose k : ℤ) * ((n + k + 1).choose (n + 1) : ℤ)) * hpoly
    exact mul_left_cancel₀ (by positivity : (k + 1 : ℤ) ≠ 0) (by linear_combination hlhs)

private lemma derivative_shiftedLegendre_add_two_sub (n : ℕ) :
    derivative (shiftedLegendre (n + 2)) - derivative (shiftedLegendre n) =
      -C (2 * (2 * (n : ℤ) + 3)) * shiftedLegendre (n + 1) := by
  ext k
  rw [coeff_sub, coeff_derivative, coeff_derivative, neg_mul, coeff_neg, coeff_C_mul,
    coeff_shiftedLegendre, coeff_shiftedLegendre, coeff_shiftedLegendre]
  rcases lt_or_ge (n + 1) k with hk | hk
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < k + 1), Nat.choose_eq_zero_of_lt hk]; simp
  · have hstep := shiftedLegendre_coeff_diff_step n k hk
    rw [show n + 2 + (k + 1) = n + k + 3 by omega, show n + (k + 1) = n + k + 1 by omega,
      show n + 1 + k = n + k + 1 by omega, pow_succ (-1 : ℤ) k]
    linear_combination (-1 : ℤ) ^ k * (-1 : ℤ) * hstep

private lemma derivative_legendre_add_two_sub (n : ℕ) :
    derivative (legendre (n + 2)) - derivative (legendre n) =
      C (2 * (n : ℝ) + 3) * legendre (n + 1) := by
  set q : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  have hq : derivative q = C (-1 / 2 : ℝ) := by
    rw [derivative_C_mul, derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg_one,
      ← C_neg, neg_div]
  have hd (m : ℕ) : derivative (legendre m) =
      C (-1 / 2 : ℝ) * ((derivative (shiftedLegendre m)).map (algebraMap ℤ ℝ)).comp q := by
    rw [legendre_def, derivative_comp, hq, derivative_map]
  rw [hd (n + 2), hd n, ← mul_sub, ← sub_comp, ← Polynomial.map_sub,
    derivative_shiftedLegendre_add_two_sub n, neg_mul, Polynomial.map_neg, Polynomial.map_mul,
    Polynomial.map_C, neg_comp, mul_comp, C_comp, ← legendre_def]
  have hc : (algebraMap ℤ ℝ) (2 * (2 * (n : ℤ) + 3)) = 2 * (2 * (n : ℝ) + 3) := by
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast]
  rw [hc]; apply Polynomial.funext; intro t; simp only [eval_neg, eval_mul, eval_C]; ring

/-- Identity $(1 - X^2) P_n' = \frac{n(n + 1)}{2n + 1} (P_{n - 1} - P_{n + 1})$ for `1 ≤ n`. -/
theorem one_sub_X_sq_mul_derivative_legendre {n : ℕ} (hn : 1 ≤ n) :
    (1 - X ^ 2) * derivative (legendre n) =
      C ((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) * (legendre (n - 1) - legendre (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  set L : ℝ[X] := (1 - X ^ 2) * derivative (legendre (m + 1))
  set R : ℝ[X] := C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) /
      (2 * ((m + 1 : ℕ) : ℝ) + 1)) * (legendre m - legendre (m + 2))
  have hdL : derivative L = -C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) *
      legendre (m + 1) := by
    have hd : derivative L = (1 - X ^ 2) * derivative^[2] (legendre (m + 1)) -
        C (2 : ℝ) * X * derivative (legendre (m + 1)) := by
      simp only [L, derivative_mul, derivative_sub, derivative_one, derivative_X_sq, zero_sub,
        Function.iterate_succ_apply', Function.iterate_zero, id_eq]; ring
    linear_combination hd + legendre_ode (m + 1)
  have hdR : derivative R = -C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) *
      legendre (m + 1) := by
    have htel := derivative_legendre_add_two_sub m
    rw [show 2 * (m : ℝ) + 3 = 2 * ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at htel
    have hneg : derivative (legendre m - legendre (m + 2)) =
        -C (2 * ((m + 1 : ℕ) : ℝ) + 1) * legendre (m + 1) := by
      rw [derivative_sub]; linear_combination -htel
    rw [show derivative R = C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) /
          (2 * ((m + 1 : ℕ) : ℝ) + 1)) * derivative (legendre m - legendre (m + 2)) by
        simp only [R, derivative_C_mul], hneg, ← mul_assoc, ← C_neg, ← C_mul, ← C_neg]
    congr 2; field_simp [(by positivity : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0)]
  have hd0 : derivative (L - R) = 0 := by rw [derivative_sub, hdL, hdR, sub_self]
  have hconst := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd0)
  have h1 : (L - R).eval 1 = 0 := by
    simp only [L, R, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, legendre_eval_one]
    ring
  rw [hconst, eval_C] at h1; rw [h1, map_zero] at hconst; exact sub_eq_zero.mp hconst

end AlgebraicIdentities

section DegreeTwo

private lemma eval_legendre_three (x : ℝ) :
    (legendre 3).eval x = (5 * x ^ 3 - 3 * x) / 2 := by
  have hode := congr_arg (eval x) (one_sub_X_sq_mul_derivative_legendre (n := 2) (by omega))
  have hd2 (t : ℝ) : (derivative (legendre 2)).eval t = 3 * t := by
    rw [legendre_two, derivative_sub, derivative_C_mul, derivative_X_sq, derivative_C, sub_zero,
      eval_mul, eval_C, eval_mul, eval_C, eval_X]; ring
  rw [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl] at hode
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, Nat.cast_ofNat,
    legendre_one, hd2] at hode; linarith

private lemma poly_max_t_sq_one_sub_t_cube {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 * (1 - t) ^ 3 ≤ 108 / 3125 := by
  have hfactor : 108 - 3125 * t ^ 2 * (1 - t) ^ 3 =
      (5 * t - 2) ^ 2 * (125 * t * (1 - t) ^ 2 + (28 - (5 * t - 1) ^ 2)) := by ring
  have hq1 : 0 ≤ 125 * t * (1 - t) ^ 2 := by positivity
  have hq2 : (5 * t - 1) ^ 2 ≤ 28 := by nlinarith
  have hprod : 0 ≤ (5 * t - 2) ^ 2 * (125 * t * (1 - t) ^ 2 + (28 - (5 * t - 1) ^ 2)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Antonov–Kholshevnikov–Shaidulin strict inequality for $n = 2$ on $(-1, 1)$. -/
theorem abs_legendre_one_sub_three_lt {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |(legendre 1).eval x - (legendre 3).eval x| <
      2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (2 + 1 / 3) := by
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hdiff : (legendre 1).eval x - (legendre 3).eval x = (5 / 2 : ℝ) * x * (1 - x ^ 2) := by
    rw [legendre_one, eval_X, eval_legendre_three]; ring
  have hpow4_lhs : |(legendre 1).eval x - (legendre 3).eval x| ^ 4 =
      (625 / 16 : ℝ) * ((x ^ 2) ^ 2 * (1 - x ^ 2) ^ 3) * (1 - x ^ 2) := by
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hx1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2),
      mul_pow, mul_pow, show |x| ^ 4 = (x ^ 2) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]]; ring
  have htmax : (x ^ 2) ^ 2 * (1 - x ^ 2) ^ 3 ≤ 108 / 3125 :=
    poly_max_t_sq_one_sub_t_cube (sq_nonneg x) (by nlinarith [hx.1, hx.2])
  have hpow4_rhs : (2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (2 + 1 / 3)) ^ 4 =
      (144 / 49 : ℝ) * antonovConst ^ 4 * (1 - x ^ 2) := by
    have hrpow : ((1 - x ^ 2) ^ (1 / 4 : ℝ)) ^ 4 = 1 - x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx1.le]; norm_num
    have hsqrt4 : (Real.sqrt (2 + 1 / 3 : ℝ)) ^ 4 = (7 / 3 : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    rw [div_pow, mul_pow, mul_pow, hrpow, hsqrt4]; ring
  have hconst : (625 / 16 : ℝ) * (108 / 3125 : ℝ) < (144 / 49 : ℝ) * antonovConst ^ 4 := by
    rw [antonovConst_def]; norm_num
  have h4lt : |(legendre 1).eval x - (legendre 3).eval x| ^ 4 <
      (2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (2 + 1 / 3)) ^ 4 := by
    rw [hpow4_lhs, hpow4_rhs]
    calc (625 / 16 : ℝ) * ((x ^ 2) ^ 2 * (1 - x ^ 2) ^ 3) * (1 - x ^ 2)
        ≤ (625 / 16 : ℝ) * (108 / 3125 : ℝ) * (1 - x ^ 2) := by gcongr
      _ < (144 / 49 : ℝ) * antonovConst ^ 4 * (1 - x ^ 2) := by gcongr
  have hrhs_nn : 0 ≤ 2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (2 + 1 / 3) := by
    rw [antonovConst_def]; positivity
  by_contra hge; push Not at hge; exact h4lt.not_ge (pow_le_pow_left₀ hrhs_nn hge 4)

/-- Antonov–Kholshevnikov–Shaidulin nonstrict inequality for $n = 2$ on $[-1, 1]$. -/
theorem abs_legendre_one_sub_three_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendre 1).eval x - (legendre 3).eval x| ≤
      2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (2 + 1 / 3) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [legendre_one, eval_X, eval_legendre_three]; norm_num
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · rw [legendre_one, eval_X, eval_legendre_three]; norm_num
    · exact (abs_legendre_one_sub_three_lt ⟨hx1, hx2⟩).le

end DegreeTwo

section ThreeLe

private def vFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin t * Real.sqrt (Real.sin t) * (derivative (legendre n)).eval (Real.cos t)

private def vpFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (Real.sin t) *
    ((3 / 2 : ℝ) * Real.cos t * (derivative (legendre n)).eval (Real.cos t) -
      Real.sin t ^ 2 * (derivative^[2] (legendre n)).eval (Real.cos t))

private def wbFun (k t : ℝ) : ℝ := Real.sqrt t * Real.besselJ 1 (k * t)

private def wbpFun (k t : ℝ) : ℝ :=
  Real.sqrt t * (k * Real.besselJ 0 (k * t) - Real.besselJ 1 (k * t) / (2 * t))

private def qvFun (M t : ℝ) : ℝ := M ^ 2 - 3 / (4 * Real.sin t ^ 2)

private lemma continuous_vFun (n : ℕ) : Continuous (vFun n) :=
  (Real.continuous_sin.mul (Real.continuous_sqrt.comp Real.continuous_sin)).mul
    ((derivative (legendre n)).continuous.comp Real.continuous_cos)

private lemma continuous_vpFun (n : ℕ) : Continuous (vpFun n) :=
  (Real.continuous_sqrt.comp Real.continuous_sin).mul
    (((continuous_const.mul Real.continuous_cos).mul
      ((derivative (legendre n)).continuous.comp Real.continuous_cos)).sub
      ((Real.continuous_sin.pow 2).mul
        ((derivative^[2] (legendre n)).continuous.comp Real.continuous_cos)))

private lemma three_fourths_inv_sin_sq_sub_inv_sq_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 7 / 10) :
    3 / 4 * (1 / Real.sin θ ^ 2 - 1 / θ ^ 2) ≤ 3 / 10 := by
  have hsin_low : θ - θ ^ 3 / 6 < Real.sin θ := Real.sin_gt_sub_cube hθ0
  have hsq_le : θ ^ 2 ≤ 49 / 100 := by nlinarith
  have hlow_pos : 0 < θ - θ ^ 3 / 6 := by nlinarith
  have hsin_pos : 0 < Real.sin θ := hlow_pos.trans hsin_low
  have hsin_sq : (θ - θ ^ 3 / 6) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
  have hpoly : 5 * θ ^ 2 ≤ (θ - θ ^ 3 / 6) ^ 2 * (5 + 2 * θ ^ 2) := by
    have hdiff : (θ - θ ^ 3 / 6) ^ 2 * (5 + 2 * θ ^ 2) - 5 * θ ^ 2 =
        θ ^ 4 * (12 - 19 * θ ^ 2 + 2 * θ ^ 4) / 36 := by ring
    have hfac : 0 ≤ 12 - 19 * θ ^ 2 + 2 * θ ^ 4 := by nlinarith [sq_nonneg (θ ^ 2)]
    have hnum : 0 ≤ θ ^ 4 * (12 - 19 * θ ^ 2 + 2 * θ ^ 4) / 36 := by positivity
    linarith
  have hcleared : 5 * θ ^ 2 ≤ Real.sin θ ^ 2 * (5 + 2 * θ ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_right hsin_sq (by positivity))
  have hdiv : 1 / Real.sin θ ^ 2 - 1 / θ ^ 2 ≤ 2 / 5 := by
    rw [one_div, one_div, inv_sub_inv (pow_ne_zero 2 hsin_pos.ne') (pow_ne_zero 2 hθ0.ne'),
      div_le_iff₀ (mul_pos (pow_pos hsin_pos 2) (pow_pos hθ0 2))]
    linarith
  linarith

private lemma deriv_legendre_eval_one (n : ℕ) :
    (derivative (legendre n)).eval 1 = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have hode := congr_arg (eval (1 : ℝ)) (legendre_ode n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq, legendre_eval_one] at hode
  linarith

private lemma hasDerivAt_sqrt_sin {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (fun t ↦ Real.sqrt (Real.sin t)) (Real.cos θ / (2 * Real.sqrt (Real.sin θ))) θ := by
  have h := (Real.hasDerivAt_sqrt hsin).comp θ (Real.hasDerivAt_sin θ)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
    (by simp [div_eq_mul_inv, mul_comm])

private lemma hasDerivAt_vFun (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (vFun n) (vpFun n θ) θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hsq : Real.sqrt (Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hsin).ne'
  have h1 : HasDerivAt (fun t ↦ Real.sin t * Real.sqrt (Real.sin t))
      ((3 / 2 : ℝ) * Real.sqrt (Real.sin θ) * Real.cos θ) θ := by
    refine ((Real.hasDerivAt_sin θ).mul (hasDerivAt_sqrt_sin hsin.ne')).congr_deriv ?_
    field_simp [hsq]; rw [Real.sq_sqrt hsin.le]; ring
  have h2 : HasDerivAt (fun t ↦ (derivative (legendre n)).eval (Real.cos t))
      (-(Real.sin θ * (derivative^[2] (legendre n)).eval (Real.cos θ))) θ := by
    have hp := ((derivative (legendre n)).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    rw [show derivative (derivative (legendre n)) = derivative^[2] (legendre n) from
      (Function.iterate_succ_apply' derivative 1 (legendre n)).symm] at hp
    exact hp.congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [vpFun]; ring

private lemma hasDerivAt_vpFun (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (vpFun n) (-(qvFun ((n : ℝ) + 1 / 2) θ) * vFun n θ) θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hsq : Real.sqrt (Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hsin).ne'
  have ha := hasDerivAt_sqrt_sin hsin.ne'
  have hb1 : HasDerivAt
      (fun t ↦ (3 / 2 : ℝ) * Real.cos t * (derivative (legendre n)).eval (Real.cos t))
      ((3 / 2 : ℝ) * (-Real.sin θ) * (derivative (legendre n)).eval (Real.cos θ) +
        (3 / 2 : ℝ) * Real.cos θ *
          (-(Real.sin θ * (derivative^[2] (legendre n)).eval (Real.cos θ)))) θ := by
    have hcos : HasDerivAt (fun t ↦ (3 / 2 : ℝ) * Real.cos t) ((3 / 2 : ℝ) * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul (3 / 2 : ℝ)
    have hp := ((derivative (legendre n)).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    rw [show derivative (derivative (legendre n)) = derivative^[2] (legendre n) from
      (Function.iterate_succ_apply' derivative 1 (legendre n)).symm] at hp
    exact hcos.mul (hp.congr_deriv (by ring))
  have hb2 : HasDerivAt (fun t ↦ Real.sin t ^ 2 * (derivative^[2] (legendre n)).eval (Real.cos t))
      (2 * Real.sin θ * Real.cos θ * (derivative^[2] (legendre n)).eval (Real.cos θ) +
        Real.sin θ ^ 2 * (-(Real.sin θ * (derivative^[3] (legendre n)).eval (Real.cos θ)))) θ := by
    have hs2 : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
      ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by ring)
    have hp :=
      ((derivative^[2] (legendre n)).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    rw [show derivative (derivative^[2] (legendre n)) = derivative^[3] (legendre n) from
      (Function.iterate_succ_apply' derivative 2 (legendre n)).symm] at hp
    exact hs2.mul (hp.congr_deriv (by ring))
  refine (ha.mul (hb1.sub hb2)).congr_deriv ?_
  have hode := iterate_derivative_legendre_eval_ode n 1 (Real.cos θ)
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have htrig' : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith
  rw [htrig'] at hode
  simp only [Nat.cast_one, Function.iterate_one] at hode
  dsimp only [Pi.sub_apply, vFun, qvFun]
  field_simp [hsin.ne', hsq]
  rw [Real.sq_sqrt hsin.le]
  linear_combination 16 * Real.sin θ ^ 3 * hode +
    12 * Real.sin θ * (derivative (legendre n)).eval (Real.cos θ) * htrig

private lemma hasDerivAt_wbFun {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    HasDerivAt (wbFun k) (wbpFun k θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k θ := by
    simpa using (hasDerivAt_id' θ).const_mul k
  have hcomp := (Real.hasDerivAt_sqrt_mul_besselJ_one (mul_pos hk hθ)).comp θ hlin
  have hsqrtk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have heq : wbFun k =
      fun t ↦ (Real.sqrt k)⁻¹ * (Real.sqrt (k * t) * Real.besselJ 1 (k * t)) := by
    ext t
    rcases le_or_gt 0 t with ht | ht
    · dsimp only [wbFun]; rw [Real.sqrt_mul hk.le t]; field_simp [hsqrtk]
    · simp [wbFun, Real.sqrt_eq_zero_of_nonpos ht.le,
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk.le ht.le)]
  rw [heq]
  refine (hcomp.const_mul (Real.sqrt k)⁻¹).congr_deriv ?_
  dsimp only [wbpFun]; rw [Real.sqrt_mul hk.le θ]; field_simp [hk.ne', hθ.ne', hsqrtk]

private lemma hasDerivAt_wbpFun {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    HasDerivAt (wbpFun k) (-(k ^ 2 - 3 / (4 * θ ^ 2)) * wbFun k θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k θ := by
    simpa using (hasDerivAt_id' θ).const_mul k
  have hcomp := (Real.hasDerivAt_sqrt_mul_besselJ_one_deriv (mul_pos hk hθ)).comp θ hlin
  have hsqrtk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have heq : wbpFun k = fun t ↦ Real.sqrt k *
      (Real.sqrt (k * t) * (Real.besselJ 0 (k * t) - Real.besselJ 1 (k * t) / (2 * (k * t)))) := by
    ext t
    rcases le_or_gt 0 t with ht | ht
    · dsimp only [wbpFun]; rw [Real.sqrt_mul hk.le t]; field_simp [hk.ne']
      rw [Real.sq_sqrt hk.le]; ring
    · simp [wbpFun, Real.sqrt_eq_zero_of_nonpos ht.le,
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk.le ht.le)]
  rw [heq]
  refine (hcomp.const_mul (Real.sqrt k)).congr_deriv ?_
  dsimp only [wbFun]; rw [Real.sqrt_mul hk.le θ]; field_simp [hk.ne', hθ.ne', hsqrtk]
  rw [Real.sq_sqrt hk.le]

private lemma hasDerivAt_wronskian (n : ℕ) {k θ : ℝ} (hk : 0 < k) (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun s ↦ vpFun n s * wbFun k s - vFun n s * wbpFun k s)
      (((k ^ 2 - ((n : ℝ) + 1 / 2) ^ 2) + 3 / (4 * Real.sin θ ^ 2) - 3 / (4 * θ ^ 2)) *
        vFun n θ * wbFun k θ) θ := by
  refine (((hasDerivAt_vpFun n hθ).mul (hasDerivAt_wbFun hk hθ.1)).sub
    ((hasDerivAt_vFun n hθ).mul (hasDerivAt_wbpFun hk hθ.1))).congr_deriv ?_
  dsimp only [qvFun]; ring

private lemma tendsto_wronskian_nhdsGT_zero (n : ℕ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ vpFun n t * wbFun k t - vFun n t * wbpFun k t) (𝓝[>] 0) (𝓝 0) := by
  let P' := derivative (legendre n)
  let P'' := derivative^[2] (legendre n)
  obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-1 : ℝ) 1) ⟨0, by norm_num⟩
    P'.continuous.abs.continuousOn
  obtain ⟨t2, _, ht2⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 π)
    ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩
    (((continuous_const.mul Real.continuous_cos).mul (P'.continuous.comp Real.continuous_cos)).sub
      ((Real.continuous_sin.pow 2).mul (P''.continuous.comp Real.continuous_cos))).abs.continuousOn
  let C1 : ℝ := |P'.eval x1|
  let C2 : ℝ := |(3 / 2 : ℝ) * Real.cos t2 * P'.eval (Real.cos t2) -
    Real.sin t2 ^ 2 * P''.eval (Real.cos t2)|
  let C : ℝ := C2 * (k / 2) + C1 * (k + k / 4)
  have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), |vpFun n t * wbFun k t - vFun n t * wbpFun k t| ≤ C * t ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have ht0 : 0 < t := ht.1
    have hsin_nn : 0 ≤ Real.sin t := (Real.sin_pos_of_mem_Ioo ht).le
    have hsin_le : Real.sin t ≤ t := (Real.sin_le ht0.le).trans_eq (by ring)
    have hv_le : |vFun n t| ≤ C1 * (t * Real.sqrt t) := by
      dsimp only [vFun]
      rw [abs_mul, abs_mul, abs_of_nonneg hsin_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul (mul_le_mul hsin_le (Real.sqrt_le_sqrt hsin_le)
        (Real.sqrt_nonneg _) ht0.le) (hx1 ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩)
        (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ C1)
    have hvp_le : |vpFun n t| ≤ C2 * Real.sqrt t := by
      dsimp only [vpFun]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm C2]
      exact mul_le_mul (Real.sqrt_le_sqrt hsin_le) (ht2 (Ioo_subset_Icc_self ht))
        (abs_nonneg _) (Real.sqrt_nonneg _)
    have hJ1_le : |Real.besselJ 1 (k * t)| ≤ k * t / 2 := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two] using
        Real.abs_besselJ_le_div_Gamma (ν := 1) (by norm_num) (mul_pos hk ht0)
    have hJ0_le : |Real.besselJ 0 (k * t)| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 0 (k * t)
    have hwb_le : |wbFun k t| ≤ (k / 2) * (t * Real.sqrt t) := by
      dsimp only [wbFun]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hJ1_le (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hwbp_le : |wbpFun k t| ≤ (k + k / 4) * Real.sqrt t := by
      dsimp only [wbpFun]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsub : |k * Real.besselJ 0 (k * t) - Real.besselJ 1 (k * t) / (2 * t)| ≤ k + k / 4 := by
        calc |k * Real.besselJ 0 (k * t) - Real.besselJ 1 (k * t) / (2 * t)|
            ≤ k * |Real.besselJ 0 (k * t)| + |Real.besselJ 1 (k * t)| / (2 * t) := by
              simpa [abs_mul, abs_of_pos hk, abs_div, abs_of_pos (mul_pos two_pos ht0)] using
                abs_sub (k * Real.besselJ 0 (k * t)) (Real.besselJ 1 (k * t) / (2 * t))
          _ ≤ k * 1 + (k * t / 2) / (2 * t) := by gcongr
          _ = k + k / 4 := by field_simp [ht0.ne']; ring
      exact (mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hsqt : Real.sqrt t * (t * Real.sqrt t) = t ^ 2 := by
      rw [mul_left_comm, Real.mul_self_sqrt ht0.le, sq]
    calc |vpFun n t * wbFun k t - vFun n t * wbpFun k t|
        ≤ |vpFun n t| * |wbFun k t| + |vFun n t| * |wbpFun k t| := by
          simpa [abs_mul (vpFun n t), abs_mul (vFun n t)] using
            abs_sub (vpFun n t * wbFun k t) (vFun n t * wbpFun k t)
      _ ≤ (C2 * Real.sqrt t) * ((k / 2) * (t * Real.sqrt t)) +
            (C1 * (t * Real.sqrt t)) * ((k + k / 4) * Real.sqrt t) := by gcongr
      _ = C * t ^ 2 := by dsimp only [C]; rw [← hsqt]; ring
  have htend_bound : Tendsto (fun t : ℝ ↦ C * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ C * t ^ 2) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.mul ((continuous_pow 2).tendsto 0)
    rw [zero_pow two_ne_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_bound
  simpa only [sub_zero, Real.norm_eq_abs] using hbd

private lemma theta1_bounds {n : ℕ} (hn : 3 ≤ n) :
    let M : ℝ := (n : ℝ) + 1 / 2
    let μ : ℝ := Real.sqrt (M ^ 2 - 3 / 10)
    let θ₁ : ℝ := 9 / (4 * μ)
    0 < μ ∧ μ ^ 2 = M ^ 2 - 3 / 10 ∧ 0 < θ₁ ∧ θ₁ ≤ 7 / 10 ∧
      θ₁ < π / 2 ∧ θ₁ < π ∧ M * θ₁ ≤ 23 / 10 ∧ μ * θ₁ = 9 / 4 := by
  intro M μ θ₁
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmu2 : (239 / 20 : ℝ) ≤ M ^ 2 - 3 / 10 := by dsimp only [M]; nlinarith
  have hmu_pos : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  have hmu_sq : μ ^ 2 = M ^ 2 - 3 / 10 := Real.sq_sqrt (by linarith)
  have hθ₁_pos : 0 < θ₁ := by positivity
  have hθ₁_le : θ₁ ≤ 7 / 10 := by
    have hsq : (9 / 4 : ℝ) ^ 2 ≤ (7 / 10 * μ) ^ 2 := by rw [mul_pow, hmu_sq]; nlinarith
    have hlin : 9 / 4 ≤ 7 / 10 * μ := by nlinarith
    dsimp only [θ₁]; rw [div_le_iff₀ (by positivity)]; linarith
  have hθ₁_hp : θ₁ < π / 2 := hθ₁_le.trans_lt (by linarith [Real.two_le_pi])
  have hθ₁_pi : θ₁ < π := hθ₁_hp.trans (by linarith [Real.pi_pos])
  have hMθ₁ : M * θ₁ ≤ 23 / 10 := by
    have hsq : (9 / 4 * M) ^ 2 ≤ (23 / 10 * μ) ^ 2 := by
      rw [mul_pow, mul_pow, hmu_sq]; dsimp only [M]; nlinarith
    have hlin : 9 / 4 * M ≤ 23 / 10 * μ := by nlinarith
    dsimp only [θ₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  exact ⟨hmu_pos, hmu_sq, hθ₁_pos, hθ₁_le, hθ₁_hp, hθ₁_pi, hMθ₁,
    by dsimp only [θ₁]; field_simp [hmu_pos.ne']⟩

private lemma vFun_pos_on_Ioc {n : ℕ} (hn : 1 ≤ n) {θ₁ : ℝ} (hθ₁_pos : 0 < θ₁)
    (hθ₁_lt_pi : θ₁ < π) (hMθ₁ : ((n : ℝ) + 1 / 2) * θ₁ ≤ 23 / 10) :
    ∀ t ∈ Ioc 0 θ₁, 0 < vFun n t := by
  let M : ℝ := (n : ℝ) + 1 / 2
  have hM_pos : 0 < M := by positivity
  have hP1 : 0 < (derivative (legendre n)).eval 1 := by rw [deriv_legendre_eval_one]; positivity
  have hc_cos : Continuous fun t : ℝ ↦ (derivative (legendre n)).eval (Real.cos t) :=
    (derivative (legendre n)).continuous.comp Real.continuous_cos
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hc_cos.continuousAt (x := 0))
    ((derivative (legendre n)).eval 1) (by simpa using hP1)
  let δ : ℝ := min θ₁ (r / 2)
  have hδ_pos : 0 < δ := lt_min hθ₁_pos (half_pos hr)
  have hpos_small : ∀ t ∈ Ioc 0 δ, 0 < vFun n t := fun t ht ↦ by
    have hlt := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)))
    rw [Real.dist_eq, Real.cos_zero, abs_lt] at hlt
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_mem_Ioo ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt hθ₁_lt_pi)⟩
    exact mul_pos (mul_pos hsin (Real.sqrt_pos.mpr hsin)) (by linarith)
  by_contra! hnonpos; obtain ⟨tbad, htbad, hvbad⟩ := hnonpos
  have htbad_gt : δ < tbad := by
    by_contra hle; push Not at hle; exact (hpos_small tbad ⟨htbad.1, hle⟩).not_ge hvbad
  let S : Set ℝ := {t ∈ Icc δ θ₁ | vFun n t = 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨c, hc, hvc⟩ := intermediate_value_Icc' htbad_gt.le (continuous_vFun n).continuousOn
      ⟨hvbad, (hpos_small δ ⟨hδ_pos, le_rfl⟩).le⟩
    exact ⟨c, ⟨⟨hc.1, hc.2.trans htbad.2⟩, hvc⟩⟩
  have hS_bdd : BddBelow S := ⟨δ, fun _ h ↦ h.1.1⟩
  let θ₀ : ℝ := sInf S
  have hθ₀_mem : θ₀ ∈ S :=
    (isClosed_Icc.inter (isClosed_eq (continuous_vFun n) continuous_const)).csInf_mem hS_ne hS_bdd
  have hθ₀_Icc : θ₀ ∈ Icc δ θ₁ := hθ₀_mem.1
  have hvθ₀ : vFun n θ₀ = 0 := hθ₀_mem.2
  have hθ₀_pos : 0 < θ₀ := hδ_pos.trans (lt_of_le_of_ne hθ₀_Icc.1 fun heq ↦
    (hpos_small δ ⟨hδ_pos, le_rfl⟩).ne' (heq ▸ hvθ₀))
  have hθ₀_lt_pi : θ₀ < π := hθ₀_Icc.2.trans_lt hθ₁_lt_pi
  have hv_pos_lt : ∀ t ∈ Ioo 0 θ₀, 0 < vFun n t := fun t ht ↦ by
    by_cases htd : t ≤ δ
    · exact hpos_small t ⟨ht.1, htd⟩
    · push Not at htd; by_contra hvt_np; push Not at hvt_np
      obtain ⟨c, hc, hvc⟩ := intermediate_value_Icc' htd.le (continuous_vFun n).continuousOn
        ⟨hvt_np, (hpos_small δ ⟨hδ_pos, le_rfl⟩).le⟩
      have hle := csInf_le hS_bdd ⟨⟨hc.1, hc.2.trans (ht.2.le.trans hθ₀_Icc.2)⟩, hvc⟩
      linarith [hc.2, ht.2]
  have hvp_np : vpFun n θ₀ ≤ 0 := by
    have hslope : Tendsto (slope (vFun n) θ₀) (𝓝[<] θ₀) (𝓝 (vpFun n θ₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_vFun n ⟨hθ₀_pos, hθ₀_lt_pi⟩)).mono_left
        (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT hθ₀_pos] with t ht
    rw [slope_def_field]
    exact (div_neg_of_pos_of_neg (by rw [hvθ₀, sub_zero]; exact hv_pos_lt t ht)
      (sub_neg.mpr ht.2)).le
  let Wu : ℝ → ℝ := fun t ↦ vpFun n t * wbFun M t - vFun n t * wbpFun M t
  have hWu_cont : ContinuousOn Wu (Ioc 0 θ₀) := fun t ht ↦
    (((continuous_vpFun n).continuousAt.mul (hasDerivAt_wbFun hM_pos ht.1).continuousAt).sub
      ((continuous_vFun n).continuousAt.mul
        (hasDerivAt_wbpFun hM_pos ht.1).continuousAt)).continuousWithinAt
  have hWu_mono : StrictMonoOn Wu (Ioc 0 θ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 θ₀) hWu_cont fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    have ht_Ioo : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans hθ₀_lt_pi⟩
    rw [(hasDerivAt_wronskian n hM_pos ht_Ioo).deriv]
    have hsin_lt : Real.sin t < t := Real.sin_lt ht.1
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht_Ioo
    have hsin_sq_lt : Real.sin t ^ 2 < t ^ 2 := by nlinarith
    have hcoef : 0 < (M ^ 2 - ((n : ℝ) + 1 / 2) ^ 2) +
        3 / (4 * Real.sin t ^ 2) - 3 / (4 * t ^ 2) := by
      have hlt : 3 / (4 * t ^ 2) < 3 / (4 * Real.sin t ^ 2) := by gcongr
      dsimp only [M]; linarith
    have hwb_t : 0 < wbFun M t := mul_pos (Real.sqrt_pos.mpr ht.1)
      (Real.besselJ_one_pos_of_pos_of_le (mul_pos hM_pos ht.1)
        ((mul_le_mul_of_nonneg_left (ht.2.le.trans hθ₀_Icc.2) hM_pos.le).trans hMθ₁))
    exact mul_pos (mul_pos hcoef (hv_pos_lt t ht)) hwb_t
  have hWu_half : 0 ≤ Wu (θ₀ / 2) := by
    have hlim : Tendsto Wu (𝓝[>] 0) (𝓝 0) := tendsto_wronskian_nhdsGT_zero n hM_pos
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hθ₀_pos)] with t ht
    exact (hWu_mono ⟨ht.1, ht.2.le.trans (half_le_self hθ₀_pos.le)⟩
      ⟨half_pos hθ₀_pos, half_le_self hθ₀_pos.le⟩ ht.2).le
  have hWu_lt : Wu (θ₀ / 2) < Wu θ₀ :=
    hWu_mono ⟨half_pos hθ₀_pos, half_le_self hθ₀_pos.le⟩ ⟨hθ₀_pos, le_rfl⟩ (half_lt_self hθ₀_pos)
  have hWu_np : Wu θ₀ ≤ 0 := by
    dsimp only [Wu]; rw [hvθ₀, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hvp_np (mul_pos (Real.sqrt_pos.mpr hθ₀_pos)
      (Real.besselJ_one_pos_of_pos_of_le (mul_pos hM_pos hθ₀_pos)
        ((mul_le_mul_of_nonneg_left hθ₀_Icc.2 hM_pos.le).trans hMθ₁))).le
  linarith

private lemma vFun_bound_on_Ioc_and_vpFun_neg {n : ℕ} (hn : 3 ≤ n) :
    let M : ℝ := (n : ℝ) + 1 / 2
    let μ : ℝ := Real.sqrt (M ^ 2 - 3 / 10)
    let θ₁ : ℝ := 9 / (4 * μ)
    (∀ t ∈ Ioc 0 θ₁, 0 < vFun n t ∧
      vFun n t ≤ (n : ℝ) * ((n : ℝ) + 1) / (μ * Real.sqrt μ) * antonovConst) ∧
      vpFun n θ₁ < 0 := by
  intro M μ θ₁
  obtain ⟨hmu_pos, hmu_sq, hθ₁_pos, hθ₁_le_710, _, hθ₁_lt_pi, hMθ₁_le, hmuθ₁⟩ := theta1_bounds hn
  have hv_pos := vFun_pos_on_Ioc (by omega : 1 ≤ n) hθ₁_pos hθ₁_lt_pi hMθ₁_le
  have hwb_mu_pos : ∀ t ∈ Ioc 0 θ₁, 0 < wbFun μ t := fun t ht ↦
    mul_pos (Real.sqrt_pos.mpr ht.1)
      (Real.besselJ_one_pos_of_pos_of_le (mul_pos hmu_pos ht.1) (by nlinarith [ht.2, hmuθ₁]))
  let Ww : ℝ → ℝ := fun t ↦ vpFun n t * wbFun μ t - vFun n t * wbpFun μ t
  have hWw_cont : ContinuousOn Ww (Ioc 0 θ₁) := fun t ht ↦
    (((continuous_vpFun n).continuousAt.mul (hasDerivAt_wbFun hmu_pos ht.1).continuousAt).sub
      ((continuous_vFun n).continuousAt.mul
        (hasDerivAt_wbpFun hmu_pos ht.1).continuousAt)).continuousWithinAt
  have hWw_anti : AntitoneOn Ww (Ioc 0 θ₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 θ₁) hWw_cont
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hasDerivAt_wronskian n hmu_pos ⟨ht.1, ht.2.trans hθ₁_lt_pi⟩
          ).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ioc] at ht
        rw [(hasDerivAt_wronskian n hmu_pos ⟨ht.1, ht.2.trans hθ₁_lt_pi⟩).deriv]
        have hbd := three_fourths_inv_sin_sq_sub_inv_sq_le ht.1 (ht.2.le.trans hθ₁_le_710)
        have hrew : 3 / (4 * Real.sin t ^ 2) - 3 / (4 * t ^ 2) =
            3 / 4 * (1 / Real.sin t ^ 2 - 1 / t ^ 2) := by ring
        have hcoef : (μ ^ 2 - M ^ 2) + 3 / (4 * Real.sin t ^ 2) - 3 / (4 * t ^ 2) ≤ 0 := by
          rw [hmu_sq]; dsimp only [M]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hcoef (hv_pos t (Ioo_subset_Ioc_self ht)).le)
          (hwb_mu_pos t (Ioo_subset_Ioc_self ht)).le
  have hWw_np : ∀ t ∈ Ioc 0 θ₁, Ww t ≤ 0 := fun t ht ↦ by
    have hlim : Tendsto Ww (𝓝[>] 0) (𝓝 0) := tendsto_wronskian_nhdsGT_zero n hmu_pos
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hWw_anti ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le
  have hvpθ₁_neg : vpFun n θ₁ < 0 := by
    have hneg := Real.deriv_sqrt_mul_besselJ_one_nine_div_four_neg
    rw [(Real.hasDerivAt_sqrt_mul_besselJ_one (by norm_num : (0 : ℝ) < 9 / 4)).deriv] at hneg
    have hsub_neg : Real.besselJ 0 (9 / 4 : ℝ) - Real.besselJ 1 (9 / 4 : ℝ) / (2 * (9 / 4)) < 0 :=
      lt_of_not_ge fun h ↦ hneg.not_ge (mul_nonneg (Real.sqrt_nonneg _) h)
    have hwbp_eq : wbpFun μ θ₁ = Real.sqrt θ₁ * μ *
        (Real.besselJ 0 (9 / 4 : ℝ) - Real.besselJ 1 (9 / 4 : ℝ) / (2 * (9 / 4))) := by
      dsimp only [wbpFun]; rw [hmuθ₁]
      have h2θ : 2 * θ₁ = 2 * (9 / 4 : ℝ) / μ := by dsimp only [θ₁]; field_simp [hmu_pos.ne']
      rw [h2θ]; field_simp [hmu_pos.ne']
    have hwbp_neg : wbpFun μ θ₁ < 0 := by
      rw [hwbp_eq]
      exact mul_neg_of_pos_of_neg (mul_pos (Real.sqrt_pos.mpr hθ₁_pos) hmu_pos) hsub_neg
    have hWθ₁ := hWw_np θ₁ ⟨hθ₁_pos, le_rfl⟩
    have hmul_neg : vpFun n θ₁ * wbFun μ θ₁ < 0 := by
      dsimp only [Ww] at hWθ₁
      linarith [mul_neg_of_pos_of_neg (hv_pos θ₁ ⟨hθ₁_pos, le_rfl⟩) hwbp_neg]
    exact lt_of_not_ge fun h ↦ hmul_neg.not_ge (mul_nonneg h (hwb_mu_pos θ₁ ⟨hθ₁_pos, le_rfl⟩).le)
  let r : ℝ → ℝ := fun t ↦ vFun n t / wbFun μ t
  have hr_cont : ContinuousOn r (Ioc 0 θ₁) := fun t ht ↦
    ((continuous_vFun n).continuousAt.div (hasDerivAt_wbFun hmu_pos ht.1).continuousAt
      (hwb_mu_pos t ht).ne').continuousWithinAt
  have hr_anti : AntitoneOn r (Ioc 0 θ₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 θ₁) hr_cont
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact ((hasDerivAt_vFun n ⟨ht.1, ht.2.trans hθ₁_lt_pi⟩).div (hasDerivAt_wbFun hmu_pos ht.1)
          (hwb_mu_pos t (Ioo_subset_Ioc_self ht)).ne').differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ioc] at ht
        change deriv (vFun n / wbFun μ) t ≤ 0
        rw [((hasDerivAt_vFun n ⟨ht.1, ht.2.trans hθ₁_lt_pi⟩).div (hasDerivAt_wbFun hmu_pos ht.1)
          (hwb_mu_pos t (Ioo_subset_Ioc_self ht)).ne').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (hWw_np t (Ioo_subset_Ioc_self ht)) (sq_nonneg _)
  have hr_tend : Tendsto r (𝓝[>] 0) (𝓝 ((n : ℝ) * ((n : ℝ) + 1) / μ)) := by
    have hsin_div : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] 0) (𝓝 1) := by
      simpa [slope_def_field, div_eq_mul_inv, mul_comm] using
        (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    have hc_cos : Continuous fun t : ℝ ↦ (derivative (legendre n)).eval (Real.cos t) :=
      (derivative (legendre n)).continuous.comp Real.continuous_cos
    have hP_lim : Tendsto (fun t : ℝ ↦ (derivative (legendre n)).eval (Real.cos t)) (𝓝[>] 0)
        (𝓝 ((n : ℝ) * ((n : ℝ) + 1) / 2)) := by
      simpa [deriv_legendre_eval_one] using (hc_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    have hJ_lim : Tendsto (fun t : ℝ ↦ (μ * t) ^ (-(1 : ℝ)) * Real.besselJ 1 (μ * t))
        (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
      have hmul : Tendsto (fun t : ℝ ↦ μ * t) (𝓝[>] 0) (𝓝[>] 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ μ * t) (𝓝 0) (𝓝 (μ * 0)) :=
          tendsto_const_nhds.mul (continuous_id.tendsto 0)
        rw [mul_zero] at h0
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (h0.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos hmu_pos ht
      simpa [Function.comp_def, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two] using
        (PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero 1).comp hmul
    have hlim_prod : Tendsto (fun t : ℝ ↦
        ((Real.sin t / t) * Real.sqrt (Real.sin t / t) *
          (derivative (legendre n)).eval (Real.cos t)) /
          (μ * ((μ * t) ^ (-(1 : ℝ)) * Real.besselJ 1 (μ * t))))
        (𝓝[>] 0) (𝓝 ((n : ℝ) * ((n : ℝ) + 1) / μ)) := by
      have hp := ((hsin_div.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hsin_div)).mul
        hP_lim).div (tendsto_const_nhds.mul hJ_lim) (by positivity)
      rwa [show (1 * Real.sqrt 1 * ((n : ℝ) * ((n : ℝ) + 1) / 2)) / (μ * (1 / 2)) =
          (n : ℝ) * ((n : ℝ) + 1) / μ by rw [Real.sqrt_one]; field_simp [hmu_pos.ne']] at hp
    refine hlim_prod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
    have h1 : (Real.sin t / t) * Real.sqrt (Real.sin t / t) =
        Real.sin t * Real.sqrt (Real.sin t) / (t * Real.sqrt t) := by
      rw [Real.sqrt_div (Real.sin_pos_of_mem_Ioo ht).le]; ring
    have h2 : μ * ((μ * t) ^ (-(1 : ℝ)) * Real.besselJ 1 (μ * t)) = Real.besselJ 1 (μ * t) / t := by
      rw [Real.rpow_neg (mul_pos hmu_pos ht.1).le, Real.rpow_one, mul_inv]
      calc μ * (μ⁻¹ * t⁻¹ * Real.besselJ 1 (μ * t))
          = (μ * μ⁻¹) * (t⁻¹ * Real.besselJ 1 (μ * t)) := by ring
        _ = Real.besselJ 1 (μ * t) / t := by
            rw [mul_inv_cancel₀ hmu_pos.ne', one_mul, div_eq_mul_inv, mul_comm]
    dsimp only [r, vFun, wbFun]; rw [h1, h2]; field_simp [ht.1.ne', hsqt]
  refine ⟨fun t ht ↦ ⟨hv_pos t ht, ?_⟩, hvpθ₁_neg⟩
  have hr_le : r t ≤ (n : ℝ) * ((n : ℝ) + 1) / μ := by
    refine ge_of_tendsto hr_tend ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hr_anti ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le
  have hsqrt_mu : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hmu_pos).ne'
  have hwb_eq : wbFun μ t = (Real.sqrt μ)⁻¹ * (Real.sqrt (μ * t) * Real.besselJ 1 (μ * t)) := by
    dsimp only [wbFun]
    rw [Real.sqrt_mul hmu_pos.le t, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsqrt_mu, one_mul]
  have hJ := Real.abs_sqrt_mul_besselJ_one_le (mul_pos hmu_pos ht.1).le
  rw [← antonovConst_def] at hJ
  calc vFun n t
      ≤ ((n : ℝ) * ((n : ℝ) + 1) / μ) * wbFun μ t := (div_le_iff₀ (hwb_mu_pos t ht)).mp hr_le
    _ ≤ ((n : ℝ) * ((n : ℝ) + 1) / μ) * ((Real.sqrt μ)⁻¹ * antonovConst) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hwb_eq]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hJ) (by positivity)
    _ = (n : ℝ) * ((n : ℝ) + 1) / (μ * Real.sqrt μ) * antonovConst := by ring

private lemma abs_vFun_le_of_three_le {n : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 (π / 2)) :
    let M : ℝ := (n : ℝ) + 1 / 2
    let μ : ℝ := Real.sqrt (M ^ 2 - 3 / 10)
    |vFun n θ| ≤ (n : ℝ) * ((n : ℝ) + 1) / (μ * Real.sqrt μ) * antonovConst := by
  intro M μ
  obtain ⟨_, _, hθ₁_pos, _, hθ₁_lt_half_pi, hθ₁_lt_pi, _, _⟩ := theta1_bounds hn
  let θ₁ : ℝ := 9 / (4 * μ)
  obtain ⟨hbd_Ioc, hvpθ₁_neg⟩ := vFun_bound_on_Ioc_and_vpFun_neg hn
  have hv0 : vFun n 0 = 0 := by simp [vFun]
  obtain ⟨θpos, hθpos_Ioo, hvp_pos_eq⟩ :=
    exists_hasDerivAt_eq_slope (vFun n) (vpFun n) hθ₁_pos (continuous_vFun n).continuousOn
      fun t ht ↦ hasDerivAt_vFun n ⟨ht.1, ht.2.trans hθ₁_lt_pi⟩
  have hvp_pos : 0 < vpFun n θpos := by
    rw [hvp_pos_eq, hv0, sub_zero, sub_zero]
    exact div_pos (hbd_Ioc θ₁ ⟨hθ₁_pos, le_rfl⟩).1 hθ₁_pos
  obtain ⟨θstar, hθstar_Icc, hvpθstar⟩ := intermediate_value_Icc' hθpos_Ioo.2.le
    (continuous_vpFun n).continuousOn ⟨hvpθ₁_neg.le, hvp_pos.le⟩
  have hθstar_pos : 0 < θstar := hθpos_Ioo.1.trans_le hθstar_Icc.1
  have hθstar_lt_θ₁ : θstar < θ₁ :=
    lt_of_le_of_ne hθstar_Icc.2 fun h ↦ by rw [h] at hvpθstar; linarith
  have hθstar_lt_half_pi : θstar < π / 2 := hθstar_lt_θ₁.trans hθ₁_lt_half_pi
  have hqv_pos : 0 < qvFun M θstar := by
    by_contra hqv_np; push Not at hqv_np
    obtain ⟨c, hc_Ioo, hvpc⟩ := exists_hasDerivAt_eq_slope (vFun n) (vpFun n) hθstar_pos
      (continuous_vFun n).continuousOn
      fun t ht ↦ hasDerivAt_vFun n ⟨ht.1, ht.2.trans (hθstar_lt_half_pi.trans
        (by linarith [Real.pi_pos]))⟩
    have hvpc_pos : 0 < vpFun n c := by
      rw [hvpc, hv0, sub_zero, sub_zero]
      exact div_pos (hbd_Ioc θstar ⟨hθstar_pos, hθstar_lt_θ₁.le⟩).1 hθstar_pos
    have hvp_mono : MonotoneOn (vpFun n) (Icc c θstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c θstar) (continuous_vpFun n).continuousOn
        (fun t ht ↦ by rw [interior_Icc] at ht; exact (hasDerivAt_vpFun n ⟨hc_Ioo.1.trans ht.1,
          (ht.2.trans hθstar_lt_θ₁).trans hθ₁_lt_pi⟩).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_pi : t ∈ Ioo 0 π :=
            ⟨hc_Ioo.1.trans ht.1, (ht.2.trans hθstar_lt_θ₁).trans hθ₁_lt_pi⟩
          rw [(hasDerivAt_vpFun n ht_pi).deriv]
          have hsin_le : Real.sin t ≤ Real.sin θstar := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos, hc_Ioo.1, ht.1], (ht.2.trans hθstar_lt_half_pi).le⟩
            ⟨by linarith [Real.pi_pos, hθstar_pos], hθstar_lt_half_pi.le⟩ ht.2.le
          have hsin_t : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht_pi
          have hsin_sq : Real.sin t ^ 2 ≤ Real.sin θstar ^ 2 := by nlinarith
          have hqv_t : qvFun M t ≤ qvFun M θstar := by dsimp only [qvFun]; gcongr
          have hvt_pos : 0 < vFun n t :=
            (hbd_Ioc t ⟨hc_Ioo.1.trans ht.1, ht.2.le.trans hθstar_lt_θ₁.le⟩).1
          dsimp only [M] at hqv_t hqv_np ⊢; nlinarith [hqv_t, hqv_np, hvt_pos]
    have hle := hvp_mono (left_mem_Icc.mpr hc_Ioo.2.le) (right_mem_Icc.mpr hc_Ioo.2.le) hc_Ioo.2.le
    linarith
  let B : ℝ := (n : ℝ) * ((n : ℝ) + 1) / (μ * Real.sqrt μ) * antonovConst
  have hB_nn : 0 ≤ B := by dsimp only [B]; rw [antonovConst_def]; positivity
  by_cases hle_star : θ ≤ θstar
  · obtain ⟨hv_t_pos, hv_t_le⟩ := hbd_Ioc θ ⟨hθ.1, hle_star.trans hθstar_lt_θ₁.le⟩
    rwa [abs_of_pos hv_t_pos]
  · push Not at hle_star
    have hqv_ge : ∀ {t : ℝ}, t ∈ Icc θstar (π / 2) → qvFun M θstar ≤ qvFun M t := fun {t} ht ↦ by
      have hsin_le : Real.sin θstar ≤ Real.sin t := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hθstar_pos], hθstar_lt_half_pi.le⟩
        ⟨by linarith [Real.pi_pos, hθstar_pos, ht.1], ht.2⟩ ht.1
      have hsin_star : 0 < Real.sin θstar :=
        Real.sin_pos_of_mem_Ioo ⟨hθstar_pos, hθstar_lt_half_pi.trans (by linarith [Real.pi_pos])⟩
      have hsin_sq : Real.sin θstar ^ 2 ≤ Real.sin t ^ 2 := by nlinarith
      dsimp only [qvFun]; gcongr
    have hqv_deriv : ∀ {t : ℝ}, t ∈ Ioo 0 π →
        HasDerivAt (qvFun M) (3 * Real.cos t / (2 * Real.sin t ^ 3)) t := fun {t} ht ↦ by
      have hsin : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
      have hp : HasDerivAt (fun y : ℝ ↦ 4 * Real.sin y ^ 2) (8 * Real.sin t * Real.cos t) t := by
        simpa [mul_assoc] using (((Real.hasDerivAt_sin t).pow 2).const_mul 4).congr_deriv (by ring)
      have hdiv : HasDerivAt (fun y : ℝ ↦ 3 / (4 * Real.sin y ^ 2))
          (-(3 * Real.cos t / (2 * Real.sin t ^ 3))) t := by
        refine ((hp.inv (by positivity)).const_mul (3 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
        field_simp [hsin.ne']; ring
      exact ((hdiv.const_sub (M ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (neg_neg _)
    let Phi : ℝ → ℝ := fun t ↦ vFun n t ^ 2 + vpFun n t ^ 2 / qvFun M t
    have hPhi_cont : ContinuousOn Phi (Icc θstar (π / 2)) := by
      have hqv_cont : ContinuousOn (qvFun M) (Icc θstar (π / 2)) :=
        continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun t ht ↦
          mul_ne_zero four_ne_zero (pow_ne_zero 2 (Real.sin_pos_of_mem_Ioo
            ⟨hθstar_pos.trans_le ht.1, ht.2.trans_lt (by linarith [Real.pi_pos])⟩).ne'))
      exact ((continuous_vFun n).continuousOn.pow 2).add
        (((continuous_vpFun n).continuousOn.pow 2).div hqv_cont fun t ht ↦
          (hqv_pos.trans_le (hqv_ge ht)).ne')
    have hPhi_diff_at : ∀ t ∈ Ioo θstar (π / 2),
        HasDerivAt Phi (-(vpFun n t ^ 2 * (3 * Real.cos t / (2 * Real.sin t ^ 3)) /
          qvFun M t ^ 2)) t := fun t ht ↦ by
      have ht_pi : t ∈ Ioo 0 π := ⟨hθstar_pos.trans ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩
      have hqt : 0 < qvFun M t := hqv_pos.trans_le (hqv_ge (Ioo_subset_Icc_self ht))
      have hdv : HasDerivAt (fun s ↦ vFun n s ^ 2) (2 * vFun n t * vpFun n t) t := by
        simpa [mul_assoc] using ((hasDerivAt_vFun n ht_pi).fun_pow 2).congr_deriv (by ring)
      have hdvp : HasDerivAt (fun s ↦ vpFun n s ^ 2)
          (2 * vpFun n t * (-(qvFun M t) * vFun n t)) t := by
        refine ((hasDerivAt_vpFun n ht_pi).fun_pow 2).congr_deriv ?_; dsimp only [M]; ring
      refine (hdv.add (hdvp.div (hqv_deriv ht_pi) hqt.ne')).congr_deriv ?_
      field_simp [hqt.ne']; ring
    have hPhi_anti : AntitoneOn Phi (Icc θstar (π / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc θstar (π / 2)) hPhi_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hPhi_diff_at t ht).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_pi : t ∈ Ioo 0 π :=
            ⟨hθstar_pos.trans ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩
          rw [(hPhi_diff_at t ht).deriv]
          have hcos_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos, hθstar_pos, ht.1], ht.2.le⟩
          have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht_pi
          have hpos :
              0 ≤ vpFun n t ^ 2 * (3 * Real.cos t / (2 * Real.sin t ^ 3)) / qvFun M t ^ 2 := by
            positivity
          linarith
    have hθ_mem : θ ∈ Icc θstar (π / 2) := ⟨hle_star.le, hθ.2⟩
    have hqt : 0 < qvFun M θ := hqv_pos.trans_le (hqv_ge hθ_mem)
    obtain ⟨_, hvθstar_bd⟩ := hbd_Ioc θstar ⟨hθstar_pos, hθstar_lt_θ₁.le⟩
    have hsq_le : vFun n θ ^ 2 ≤ B ^ 2 := by
      calc vFun n θ ^ 2 ≤ Phi θ := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hqt.le)
        _ ≤ Phi θstar := hPhi_anti (left_mem_Icc.mpr hθstar_lt_half_pi.le) hθ_mem hle_star.le
        _ = vFun n θstar ^ 2 := by dsimp only [Phi]; rw [hvpθstar]; ring
        _ ≤ B ^ 2 := by nlinarith
    rw [← sq_abs (vFun n θ)] at hsq_le; nlinarith [abs_nonneg (vFun n θ)]

private lemma algebraic_M_div_mu_pow_three_half_lt {n : ℕ} (hn : 3 ≤ n) :
    let M : ℝ := (n : ℝ) + 1 / 2
    let μ : ℝ := Real.sqrt (M ^ 2 - 3 / 10)
    M / (μ * Real.sqrt μ) < 1 / Real.sqrt ((n : ℝ) + 1 / 3) := by
  intro M μ
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hn13_pos : 0 < (n : ℝ) + 1 / 3 := by linarith
  have hmu2_pos : 0 < M ^ 2 - 3 / 10 := by dsimp only [M]; nlinarith
  have hmu_pos : 0 < μ := Real.sqrt_pos.mpr hmu2_pos
  have hmu_sq : μ ^ 2 = M ^ 2 - 3 / 10 := Real.sq_sqrt hmu2_pos.le
  have hpoly : M ^ 4 * ((n : ℝ) + 1 / 3) ^ 2 < (M ^ 2 - 3 / 10) ^ 3 := by
    rw [show (n : ℝ) + 1 / 3 = M - 1 / 6 by dsimp only [M]; ring]
    have hdiff : (M ^ 2 - 3 / 10) ^ 3 - M ^ 4 * (M - 1 / 6) ^ 2 =
        M ^ 4 * (1 / 3 * M - 167 / 180) + (27 / 100 * M ^ 2 - 27 / 1000) := by ring
    have h1 : 0 < 1 / 3 * M - 167 / 180 := by dsimp only [M]; linarith
    have h2 : 0 < 27 / 100 * M ^ 2 - 27 / 1000 := by dsimp only [M]; nlinarith
    nlinarith [pow_pos hM_pos 4]
  have h3_lt : M ^ 2 * ((n : ℝ) + 1 / 3) < μ ^ 3 := by
    have hsq : (M ^ 2 * ((n : ℝ) + 1 / 3)) ^ 2 < (μ ^ 3) ^ 2 := by
      calc (M ^ 2 * ((n : ℝ) + 1 / 3)) ^ 2 = M ^ 4 * ((n : ℝ) + 1 / 3) ^ 2 := by ring
        _ < (M ^ 2 - 3 / 10) ^ 3 := hpoly
        _ = (μ ^ 3) ^ 2 := by rw [← hmu_sq]; ring
    nlinarith [mul_pos (sq_pos_of_pos hM_pos) hn13_pos, pow_pos hmu_pos 3]
  have hsq_final : (M * Real.sqrt ((n : ℝ) + 1 / 3)) ^ 2 < (μ * Real.sqrt μ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn13_pos.le, Real.sq_sqrt hmu_pos.le]
    simpa [pow_succ] using h3_lt
  have hlin_final : M * Real.sqrt ((n : ℝ) + 1 / 3) < μ * Real.sqrt μ :=
    lt_of_not_ge fun h ↦ hsq_final.not_ge (pow_le_pow_left₀ (by positivity) h 2)
  rw [div_lt_div_iff₀ (mul_pos hmu_pos (Real.sqrt_pos.mpr hmu_pos)) (Real.sqrt_pos.mpr hn13_pos),
    one_mul]; exact hlin_final

private lemma abs_legendre_sub_lt_of_three_le_nonneg {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    |(legendre (n - 1)).eval x - (legendre (n + 1)).eval x| <
      2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3) := by
  let θ : ℝ := Real.arccos x
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hx1
  have hθ_le : θ ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hx0
  have hcos : Real.cos θ = x := Real.cos_arccos (by linarith) hx1.le
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ_pos, hθ_le.trans_lt (by linarith [Real.pi_pos])⟩
  have h1x : 1 - x ^ 2 = Real.sin θ ^ 2 := by rw [← hcos]; linarith [Real.sin_sq_add_cos_sq θ]
  have hrpow : (1 - x ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sin θ) := by
    rw [h1x, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsin_pos.le]; norm_num
  have hid := congr_arg (eval x) (one_sub_X_sq_mul_derivative_legendre (by omega : 1 ≤ n))
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at hid
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff_eq : (legendre (n - 1)).eval x - (legendre (n + 1)).eval x =
      (2 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) *
        ((1 - x ^ 2) * (derivative (legendre n)).eval x) := by
    rw [hid]; field_simp [hn_pos.ne', hn1_pos.ne', (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1).ne']
  have hv_eq : (1 - x ^ 2) * |(derivative (legendre n)).eval x| =
      Real.sqrt (Real.sin θ) * |vFun n θ| := by
    have hsqsin : Real.sin θ ^ 2 = Real.sqrt (Real.sin θ) * (Real.sin θ * Real.sqrt (Real.sin θ)) :=
      by rw [mul_left_comm, Real.mul_self_sqrt hsin_pos.le, sq]
    dsimp only [vFun]
    rw [h1x, ← hcos, hsqsin, abs_mul, abs_mul, abs_of_pos hsin_pos,
      abs_of_pos (Real.sqrt_pos.mpr hsin_pos)]; ring
  have hv_bd := abs_vFun_le_of_three_le hn ⟨hθ_pos, hθ_le⟩
  have hM_lt := algebraic_M_div_mu_pow_three_half_lt hn
  have hA_pos : 0 < antonovConst := by rw [antonovConst_def]; norm_num
  calc |(legendre (n - 1)).eval x - (legendre (n + 1)).eval x|
      = (2 * ((n : ℝ) + 1 / 2) / ((n : ℝ) * ((n : ℝ) + 1))) *
          (Real.sqrt (Real.sin θ) * |vFun n θ|) := by
          rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos (by positivity),
            abs_of_pos (by rw [h1x]; positivity), show (2 * (n : ℝ) + 1) = 2 * ((n : ℝ) + 1 / 2)
              by ring, hv_eq]
    _ ≤ (2 * ((n : ℝ) + 1 / 2) / ((n : ℝ) * ((n : ℝ) + 1))) * (Real.sqrt (Real.sin θ) *
          ((n : ℝ) * ((n : ℝ) + 1) / (Real.sqrt (((n : ℝ) + 1 / 2) ^ 2 - 3 / 10) *
            Real.sqrt (Real.sqrt (((n : ℝ) + 1 / 2) ^ 2 - 3 / 10))) * antonovConst)) := by gcongr
    _ = 2 * antonovConst * Real.sqrt (Real.sin θ) * (((n : ℝ) + 1 / 2) /
          (Real.sqrt (((n : ℝ) + 1 / 2) ^ 2 - 3 / 10) *
            Real.sqrt (Real.sqrt (((n : ℝ) + 1 / 2) ^ 2 - 3 / 10)))) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
    _ < 2 * antonovConst * Real.sqrt (Real.sin θ) * (1 / Real.sqrt ((n : ℝ) + 1 / 3)) :=
          mul_lt_mul_of_pos_left hM_lt
            (mul_pos (mul_pos two_pos hA_pos) (Real.sqrt_pos.mpr hsin_pos))
    _ = 2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3) := by
          rw [hrpow, mul_one_div]

end ThreeLe

section MainTheorems

/-- **Antonov–Kholshevnikov–Shaidulin (2010, eq. 27) inequality** on $(-1, 1)$ for all $n \ge 2$:
$\left|P_{n-1}(x) - P_{n+1}(x)\right| < \frac{2 A (1 - x^2)^{1/4}}{\sqrt{n + 1/3}}$, where
$A = 825031 / 1000000$. -/
theorem abs_legendre_sub_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |(legendre (n - 1)).eval x - (legendre (n + 1)).eval x| <
      2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using abs_legendre_one_sub_three_lt hx
  · rcases le_or_gt 0 x with hx0 | hx0
    · exact abs_legendre_sub_lt_of_three_le_nonneg hn3 hx0 hx.2
    · have hpar : |(legendre (n - 1)).eval x - (legendre (n + 1)).eval x| =
          |(legendre (n - 1)).eval (-x) - (legendre (n + 1)).eval (-x)| := by
        have hpow : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n - 1) := by
          rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; norm_num
        rw [legendre_eval_neg (n - 1) x, legendre_eval_neg (n + 1) x, hpow, ← mul_sub, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [hpar, show 1 - x ^ 2 = 1 - (-x) ^ 2 by ring]
      exact abs_legendre_sub_lt_of_three_le_nonneg hn3 (by linarith) (by linarith [hx.1])

/-- **Antonov–Kholshevnikov–Shaidulin (2010, eq. 27) inequality** on $[-1, 1]$ for all $n \ge 2$. -/
theorem abs_legendre_sub_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendre (n - 1)).eval x - (legendre (n + 1)).eval x| ≤
      2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [legendre_eval_neg_one, legendre_eval_neg_one, show n + 1 = (n - 1) + 2 by omega, pow_add]
    norm_num
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · rw [legendre_eval_one, legendre_eval_one]; norm_num
    · exact (abs_legendre_sub_lt hn ⟨hx1, hx2⟩).le

/-- Weighted Legendre derivative bound on $(-1, 1)$ for all $n \ge 2$:
$(1 - x^2) |P_n'(x)| < \frac{n(n+1)}{n + 1/2} \frac{A (1 - x^2)^{1/4}}{\sqrt{n + 1/3}}$. -/
theorem abs_one_sub_sq_mul_derivative_legendre_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) * |(derivative (legendre n)).eval x| <
      (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1 / 2) * antonovConst *
        (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3) := by
  have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hid := congr_arg (eval x) (one_sub_X_sq_mul_derivative_legendre (by omega : 1 ≤ n))
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at hid
  have hcoef_pos : 0 < (n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) := by positivity
  have hle_eq : (1 - x ^ 2) * |(derivative (legendre n)).eval x| =
      ((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) *
        |(legendre (n - 1)).eval x - (legendre (n + 1)).eval x| := by
    rw [← abs_of_nonneg hx1, ← abs_mul, hid, abs_mul, abs_of_pos hcoef_pos]
  rw [hle_eq]
  calc ((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) *
        |(legendre (n - 1)).eval x - (legendre (n + 1)).eval x|
      < ((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) *
          (2 * antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3)) :=
        mul_lt_mul_of_pos_left (abs_legendre_sub_lt hn hx) hcoef_pos
    _ = (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1 / 2) * antonovConst *
          (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3) := by
        field_simp [(by positivity : 2 * (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 1 / 2 ≠ 0)]

/-- Weighted Legendre derivative bound on $[-1, 1]$ for all $n \ge 2$. -/
theorem abs_one_sub_sq_mul_derivative_legendre_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) * |(derivative (legendre n)).eval x| ≤
      (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1 / 2) * antonovConst *
        (1 - x ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · simp
    · exact (abs_one_sub_sq_mul_derivative_legendre_lt hn ⟨hx1, hx2⟩).le

end MainTheorems

section Counterexamples

/-- Sharpness of `2 ≤ n` in `Polynomial.abs_legendre_sub_le`: at $n = 1$ and $x = 0$,
$|P_0(0) - P_2(0)| = 3 / 2 > \sqrt{3}\, A$. -/
theorem not_abs_legendre_sub_le_one_at_zero :
    ¬ (|(legendre 0).eval 0 - (legendre 2).eval 0| ≤
      2 * antonovConst * (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((1 : ℝ) + 1 / 3)) := by
  have hlhs : |(legendre 0).eval 0 - (legendre 2).eval 0| = 3 / 2 := by
    rw [legendre_zero, legendre_two]; simp; norm_num
  have hrhs_lt : 2 * antonovConst * (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) /
      Real.sqrt ((1 : ℝ) + 1 / 3) < 3 / 2 := by
    rw [show (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) = 1 by norm_num,
      show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, mul_one]
    have hsq : (2 * antonovConst) ^ 2 < (3 / 2 * Real.sqrt (4 / 3 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), antonovConst_def]; norm_num
    have hlt : 2 * antonovConst < 3 / 2 * Real.sqrt (4 / 3 : ℝ) := by
      nlinarith [show 0 ≤ 2 * antonovConst by rw [antonovConst_def]; norm_num,
        Real.sqrt_nonneg (4 / 3 : ℝ)]
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hlt
  linarith

/-- Sharpness of `2 ≤ n` in `Polynomial.abs_one_sub_sq_mul_derivative_legendre_le`:
at $n = 1$ and $x = 0$, $(1 - 0^2)|P_1'(0)| = 1 > \frac{2}{\sqrt{3}}\, A$. -/
theorem not_abs_one_sub_sq_mul_derivative_legendre_le_one_at_zero :
    ¬ ((1 - (0 : ℝ) ^ 2) * |(derivative (legendre 1)).eval 0| ≤
      (1 : ℝ) * ((1 : ℝ) + 1) / ((1 : ℝ) + 1 / 2) * antonovConst *
        (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((1 : ℝ) + 1 / 3)) := by
  have hlhs : (1 - (0 : ℝ) ^ 2) * |(derivative (legendre 1)).eval 0| = 1 := by
    rw [legendre_one, derivative_X, eval_one]; norm_num
  have hrhs_lt : (1 : ℝ) * ((1 : ℝ) + 1) / ((1 : ℝ) + 1 / 2) * antonovConst *
      (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((1 : ℝ) + 1 / 3) < 1 := by
    rw [show (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) = 1 by norm_num,
      show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, mul_one,
      show (1 : ℝ) * ((1 : ℝ) + 1) / ((1 : ℝ) + 1 / 2) * antonovConst =
        (4 / 3 : ℝ) * antonovConst by ring]
    have hsq : ((4 / 3 : ℝ) * antonovConst) ^ 2 < (Real.sqrt (4 / 3 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), antonovConst_def]; norm_num
    have hlt : (4 / 3 : ℝ) * antonovConst < Real.sqrt (4 / 3 : ℝ) := by
      nlinarith [show 0 ≤ (4 / 3 : ℝ) * antonovConst by rw [antonovConst_def]; norm_num,
        Real.sqrt_nonneg (4 / 3 : ℝ)]
    exact (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hlt
  linarith

/-- Sharpness of the open interval `(-1, 1)` in `Polynomial.abs_legendre_sub_lt`: at $x = 1$,
both sides vanish for every $n \ge 1$. -/
theorem not_abs_legendre_sub_lt_at_one (n : ℕ) :
    ¬ (|(legendre (n - 1)).eval 1 - (legendre (n + 1)).eval 1| <
      2 * antonovConst * (1 - (1 : ℝ) ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3)) := by
  rw [legendre_eval_one, legendre_eval_one]; norm_num

/-- Sharpness of the open interval `(-1, 1)` in `Polynomial.abs_legendre_sub_lt`: at $x = -1$,
both sides vanish for every $n \ge 1$. -/
theorem not_abs_legendre_sub_lt_at_neg_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ (|(legendre (n - 1)).eval (-1) - (legendre (n + 1)).eval (-1)| <
      2 * antonovConst * (1 - (-1 : ℝ) ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 3)) := by
  rw [legendre_eval_neg_one, legendre_eval_neg_one, show n + 1 = (n - 1) + 2 by omega, pow_add]
  norm_num

end Counterexamples

end Polynomial

end
