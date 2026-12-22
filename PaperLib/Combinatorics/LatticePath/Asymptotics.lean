module

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Determinant
import TauCeti.Combinatorics.Enumerative.Catalan.Hankel
import TauCeti.Combinatorics.Enumerative.Catalan.Triangulation
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Singular Series Asymptotics, Darboux Convolution Transfer, and Motzkin Asymptotics

Real-analytic coefficient asymptotics for singular algebraic power series in lattice-path
enumeration, Darboux discrete-convolution transfer for polynomially bounded analytic factors, and
exact leading asymptotics and consecutive ratio limits of the Motzkin numbers together with
evaluations of $(1 + X)^{-b / 2}$ at $X = 1 / 3$.

## Main declarations

- **Central binomial, Catalan, and Gamma limits**:
  `Nat.tendsto_centralBinom_mul_sqrt_div_four_pow`,
  `Nat.tendsto_catalan_mul_sqrt_pi_mul_rpow_div_four_pow`,
  `Nat.tendsto_four_pow_div_catalan_mul_rpow`, `Real.Gamma_neg_one_half`,
  `Real.Gamma_int_add_half_ne_zero`, `Real.Gamma_three_mul_sub_one_div_two_ne_zero`,
  `Real.Gamma_half_pos`.
- **Singular inverse square-root series $(1 - 4X)^{-1/2}$ and $(1 - 3X)^{-1/2}$**:
  `PowerSeries.invSqrtOneSubFourX`, `PowerSeries.invSqrtOneSubFourX_def`,
  `PowerSeries.coeff_invSqrtOneSubFourX`, `PowerSeries.constantCoeff_invSqrtOneSubFourX`,
  `PowerSeries.invSqrtOneSubFourX_eq_X_mul_derivative_add_catalanSeries`,
  `PowerSeries.one_sub_two_mul_X_mul_catalanSeries_mul_invSqrtOneSubFourX`,
  `PowerSeries.posSqrt_one_sub_four_mul_X_mul_invSqrtOneSubFourX`,
  `PowerSeries.one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq`,
  `PowerSeries.invSqrtOneSubFourX_sq_eq_mk_four_pow`, `PowerSeries.coeff_invSqrtOneSubFourX_sq`,
  `PowerSeries.derivative_invSqrtOneSubFourX`, `PowerSeries.X_mul_derivative_invSqrtOneSubFourX`,
  `PowerSeries.invSqrtOneSubFourX_pow_add_two`,
  `PowerSeries.coeff_invSqrtOneSubFourX_pow_add_two`,
  `PowerSeries.tendsto_coeff_invSqrtOneSubFourX_pow`, `PowerSeries.invSqrtOneSubThreeX`,
  `PowerSeries.invSqrtOneSubThreeX_def`, `PowerSeries.coeff_invSqrtOneSubThreeX`,
  `PowerSeries.constantCoeff_invSqrtOneSubThreeX`,
  `PowerSeries.one_sub_three_mul_X_mul_invSqrtOneSubThreeX_sq`,
  `PowerSeries.posSqrt_one_sub_three_mul_X_mul_invSqrtOneSubThreeX`,
  `PowerSeries.tendsto_coeff_invSqrtOneSubThreeX_pow`.
- **Darboux discrete-convolution transfer**:
  `Real.summable_abs_div_pow_of_poly_bound`, `Real.summable_div_pow_of_poly_bound`,
  `Real.tendsto_convolution_div_pow_mul_rpow`.
- **Motzkin asymptotics and $(1 + X)^{-b/2}$ evaluations**:
  `PowerSeries.motzkinDiscriminant_eq_mul`, `PowerSeries.posSqrt_motzkinDiscriminant`,
  `PowerSeries.posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq`,
  `PowerSeries.posSqrt_one_sub_three_mul_X_eq_rescale`,
  `PowerSeries.posSqrt_one_add_X_eq_rescale`,
  `PowerSeries.coeff_succ_posSqrt_one_sub_three_mul_X`,
  `PowerSeries.coeff_succ_posSqrt_one_add_X`,
  `PowerSeries.tendsto_coeff_posSqrt_one_sub_three_mul_X`,
  `PowerSeries.abs_coeff_posSqrt_one_add_X_le_one`,
  `PowerSeries.tsum_coeff_posSqrt_one_add_X_div_three_pow`,
  `PowerSeries.coeff_add_two_posSqrt_motzkinDiscriminant`,
  `PowerSeries.coeff_add_two_posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq`,
  `PowerSeries.tendsto_coeff_posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq`,
  `Nat.tendsto_motzkin_mul_rpow_div_three_pow`, `Nat.tendsto_three_pow_div_motzkin_mul_rpow`,
  `Nat.tendsto_motzkin_succ_div_motzkin`, `PowerSeries.invSqrtOneAddX`,
  `PowerSeries.invSqrtOneAddX_def`, `PowerSeries.coeff_invSqrtOneAddX`,
  `PowerSeries.constantCoeff_invSqrtOneAddX`, `PowerSeries.one_add_X_mul_invSqrtOneAddX_sq`,
  `PowerSeries.posSqrt_one_add_X_mul_invSqrtOneAddX`,
  `PowerSeries.X_mul_derivative_invSqrtOneAddX`, `PowerSeries.abs_coeff_invSqrtOneAddX_pow_le`,
  `PowerSeries.exists_poly_bound_coeff_invSqrtOneAddX_pow`,
  `PowerSeries.tsum_coeff_invSqrtOneAddX_pow_div_three_pow`,
  `PowerSeries.latticePath_asymptotics_witnesses`, `Real.not_summable_const_one_div_one_pow`,
  `Real.not_pos_Gamma_zero_div_two`.

## References

* AJ Bu, Shalosh B. Ekhad, Doron Zeilberger, *Explicit Expressions for the First 20 Moments of
  the Area Under Dyck and Motzkin Paths*, arXiv:2405.03079 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter
open scoped Nat Topology PowerSeries

private lemma tendsto_add_div_rpow (c : ℕ) (α : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n + c : ℕ) : ℝ) / (n : ℝ)) ^ α) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (c : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (c : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rwa [add_zero] at h0
  have h2 : Tendsto (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    push_cast; field_simp [hn_pos.ne']
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp h2

private lemma tendsto_div_add_rpow (c : ℕ) (α : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + c : ℕ) : ℝ)) ^ α) atTop (𝓝 1) := by
  refine (tendsto_add_div_rpow c (-α)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnc_pos : (0 : ℝ) < ((n + c : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-! ### Central binomial, Catalan, and half-integer Gamma helpers -/

namespace Nat

/-- **Central binomial asymptotic limit**: as $n \to \infty$,
$\binom{2n}{n} \sqrt{\pi n} / 4^n \to 1$. -/
theorem tendsto_centralBinom_mul_sqrt_div_four_pow :
    Tendsto (fun n : ℕ ↦ (n.centralBinom : ℝ) * Real.sqrt (Real.pi * n) / (4 : ℝ) ^ n)
      atTop (𝓝 1) := by
  have hlow_lim : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (2 * (n : ℝ)))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (2 * (n : ℝ))) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    rw [add_zero] at h1
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  have hsqrt_lim :
      Tendsto (fun n : ℕ ↦ Real.sqrt (((1 : ℝ) + 1 / (2 * (n : ℝ)))⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hlow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsqrt_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hlb := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom n
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlb.le (Real.sqrt_nonneg (Real.pi * n))) h4.le
    have hsimp : (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) *
        Real.sqrt (Real.pi * n) / (4 : ℝ) ^ n =
        Real.sqrt (((1 : ℝ) + 1 / (2 * (n : ℝ)))⁻¹) := by
      have hden_pos : (0 : ℝ) < Real.pi * ((n : ℝ) + 1 / 2) := by positivity
      calc
        (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) *
              Real.sqrt (Real.pi * n) / (4 : ℝ) ^ n
            = Real.sqrt (Real.pi * n) / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) := by
              field_simp [h4.ne', (Real.sqrt_pos.mpr hden_pos).ne']
        _ = Real.sqrt (((1 : ℝ) + 1 / (2 * (n : ℝ)))⁻¹) := by
              rw [← Real.sqrt_div (by positivity)]; congr 1
              field_simp [Real.pi_pos.ne', hn_pos.ne']
    rwa [hsimp] at hmul
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpin_pos : (0 : ℝ) < Real.pi * n := mul_pos Real.pi_pos (Nat.cast_pos.mpr hn)
    have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hn).le (Real.sqrt_nonneg (Real.pi * n))) h4.le
    have h1 : ((4 : ℝ) ^ n / Real.sqrt (Real.pi * n)) * Real.sqrt (Real.pi * n) / (4 : ℝ) ^ n =
        1 := by field_simp [h4.ne', (Real.sqrt_pos.mpr hpin_pos).ne']
    rwa [h1] at hmul

/-- **Catalan asymptotic limit**: as $n \to \infty$, $C_n \sqrt{\pi} n^{3 / 2} / 4^n \to 1$. -/
theorem tendsto_catalan_mul_sqrt_pi_mul_rpow_div_four_pow :
    Tendsto (fun n : ℕ ↦
        (catalan n : ℝ) * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 2) / (4 : ℝ) ^ n)
      atTop (𝓝 1) := by
  have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [Real.rpow_one] using tendsto_div_add_rpow 1 1
  have hprod : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      ((n.centralBinom : ℝ) * Real.sqrt (Real.pi * n) / (4 : ℝ) ^ n)) atTop (𝓝 1) := by
    simpa only [one_mul] using hrat.mul tendsto_centralBinom_mul_sqrt_div_four_pow
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcat : ((n : ℝ) + 1) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_add_one hn_pos.ne']; norm_num
  push_cast; rw [← hcat, Real.sqrt_mul Real.pi_pos.le, hrpow]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (4 : ℝ) ^ n ≠ 0)]

/-- **Reciprocal Catalan asymptotic limit**: as $n \to \infty$,
$4^n / (C_n n^{3 / 2}) \to \sqrt{\pi}$. -/
theorem tendsto_four_pow_div_catalan_mul_rpow :
    Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ n / ((catalan n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  have hdiv : Tendsto (fun n : ℕ ↦ Real.sqrt Real.pi /
      ((catalan n : ℝ) * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 2) / (4 : ℝ) ^ n))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
    have h0 := (tendsto_const_nhds (x := Real.sqrt Real.pi)).div
      tendsto_catalan_mul_sqrt_pi_mul_rpow_div_four_pow one_ne_zero
    rw [div_one] at h0
    exact h0.congr fun _ ↦ rfl
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcat_pos : 0 < catalan n :=
    Nat.pos_of_mul_pos_left (succ_mul_catalan_eq_centralBinom n ▸ n.centralBinom_pos)
  field_simp [Nat.cast_ne_zero.mpr hcat_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', (by positivity : (4 : ℝ) ^ n ≠ 0)]

end Nat

namespace Real

/-- Exact value of Euler's Gamma function at $-1 / 2$: $\Gamma(-1 / 2) = -2 \sqrt{\pi}$. -/
theorem Gamma_neg_one_half : Real.Gamma (-(1 : ℝ) / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (by norm_num : (-(1 : ℝ) / 2) ≠ 0)
  rw [show (-(1 : ℝ) / 2) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h; linarith

/-- Nonvanishing of Euler's Gamma function at every half-integer $k + 1 / 2$
($k \in \mathbb{Z}$). -/
theorem Gamma_int_add_half_ne_zero (k : ℤ) : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := by
  rcases k with n | n
  · rw [show ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) from Int.cast_natCast n]
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  · induction n with
    | zero =>
      have harg : ((Int.negSucc 0 : ℤ) : ℝ) + 1 / 2 = -(1 : ℝ) / 2 := by
        rw [Int.cast_negSucc]; norm_num
      rw [harg, Gamma_neg_one_half]
      exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne'
    | succ n ih =>
      have hne : ((Int.negSucc (n + 1) : ℤ) : ℝ) + 1 / 2 ≠ 0 := by
        rw [Int.cast_negSucc]; push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hstep := Real.Gamma_add_one hne
      have hadd : ((Int.negSucc (n + 1) : ℤ) : ℝ) + 1 / 2 + 1 =
          ((Int.negSucc n : ℤ) : ℝ) + 1 / 2 := by
        rw [Int.cast_negSucc, Int.cast_negSucc]; push_cast; ring
      rw [hadd] at hstep
      intro h0
      rw [h0, mul_zero] at hstep
      exact ih hstep

/-- Nonvanishing of $\Gamma((3k - 1) / 2)$ for every $k \in \mathbb{N}$. -/
theorem Gamma_three_mul_sub_one_div_two_ne_zero (k : ℕ) :
    Real.Gamma ((3 * (k : ℝ) - 1) / 2) ≠ 0 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [show (3 * ((0 : ℕ) : ℝ) - 1) / 2 = ((-1 : ℤ) : ℝ) + 1 / 2 by norm_num]
    exact Gamma_int_add_half_ne_zero (-1)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'

/-- Strict positivity of $\Gamma(m / 2)$ for every integer $m \ge 1$. -/
theorem Gamma_half_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Real.Gamma ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact Real.Gamma_pos_of_pos (by positivity)

end Real

/-! ### Singular inverse square-root power series and power-coefficient asymptotics -/

namespace PowerSeries

private lemma rescale_one_sub_four_mul_X {R : Type*} [CommRing R] (a : R) :
    rescale a (1 - 4 * X : R⟦X⟧) = 1 - C (4 * a) * X := by
  ext n; rw [coeff_rescale]
  rcases n with _ | _ | n <;> simp [coeff_X, mul_comm]

private lemma eq_div_smul_of_smul_eq {a b : ℚ} (hb : b ≠ 0) {x y : ℚ⟦X⟧}
    (h : b • x = a • y) : x = (a / b) • y := by
  have h1 := congrArg (b⁻¹ • ·) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, inv_mul_eq_div] at h1

private lemma natCast_smul_powerSeries (k : ℕ) (f : ℚ⟦X⟧) :
    (k : ℚ) • f = (k : ℚ⟦X⟧) * f := by
  rw [Algebra.smul_def, map_natCast]

private lemma two_smul_powerSeries (f : ℚ⟦X⟧) :
    (2 : ℚ) • f = 2 * f := by
  rw [Algebra.smul_def, map_ofNat]

/-- The formal inverse square-root series $(1 - 4X)^{-1 / 2} \in \mathbb{Q}\llbracket X \rrbracket$,
whose $n$-th coefficient is the central binomial coefficient $\binom{2n}{n}$. -/
def invSqrtOneSubFourX : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (n.centralBinom : ℚ)

/-- Definitional expansion of `PowerSeries.invSqrtOneSubFourX`. -/
theorem invSqrtOneSubFourX_def :
    invSqrtOneSubFourX = PowerSeries.mk fun n ↦ (n.centralBinom : ℚ) := rfl

@[simp, grind =]
theorem coeff_invSqrtOneSubFourX (n : ℕ) :
    coeff n invSqrtOneSubFourX = (n.centralBinom : ℚ) := coeff_mk n _

@[simp, grind =]
theorem constantCoeff_invSqrtOneSubFourX : constantCoeff invSqrtOneSubFourX = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invSqrtOneSubFourX, Nat.centralBinom_zero,
    Nat.cast_one]

/-- Differential expression of `invSqrtOneSubFourX` in terms of the Catalan generating series:
$(1 - 4X)^{-1/2} = X C'(X) + C(X)$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem invSqrtOneSubFourX_eq_X_mul_derivative_add_catalanSeries :
    invSqrtOneSubFourX =
      X * d⁄dX (catalanSeries.map (Nat.castRingHom ℚ)) +
        catalanSeries.map (Nat.castRingHom ℚ) := by
  ext n
  rw [coeff_invSqrtOneSubFourX, map_add, coeff_X_mul_derivative, coeff_map, catalanSeries_coeff]
  have hcb : ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) = (n.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [← hcb]; push_cast; ring

/-- Multiplicative inverse relation between $1 - 2X C(X)$ and `invSqrtOneSubFourX` in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_two_mul_X_mul_catalanSeries_mul_invSqrtOneSubFourX :
    (1 - 2 * X * catalanSeries.map (Nat.castRingHom ℚ)) * invSqrtOneSubFourX = 1 := by
  set C_Q : ℚ⟦X⟧ := catalanSeries.map (Nat.castRingHom ℚ)
  have hcat : C_Q ^ 2 * X + 1 = C_Q := by
    simpa [C_Q] using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have hd : d⁄dX (C_Q ^ 2 * X + 1) = d⁄dX C_Q := congrArg d⁄dX hcat
  simp only [map_add, derivative_one, Derivation.leibniz, derivative_pow, derivative_X,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul, mul_one, add_zero] at hd
  rw [invSqrtOneSubFourX_eq_X_mul_derivative_add_catalanSeries]
  change (1 - 2 * X * C_Q) * (X * d⁄dX C_Q + C_Q) = 1
  linear_combination -X * hd - hcat

/-- `PowerSeries.posSqrt (1 - 4 * X)` and `PowerSeries.invSqrtOneSubFourX` are mutual inverses in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem posSqrt_one_sub_four_mul_X_mul_invSqrtOneSubFourX :
    posSqrt (1 - 4 * X : ℚ⟦X⟧) * invSqrtOneSubFourX = 1 := by
  rw [posSqrt_one_sub_four_mul_X]
  exact one_sub_two_mul_X_mul_catalanSeries_mul_invSqrtOneSubFourX

/-- Quadratic inverse identity $(1 - 4X) \cdot \mathrm{invSqrtOneSubFourX}^2 = 1$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq :
    (1 - 4 * X) * invSqrtOneSubFourX ^ 2 = 1 := by
  have hsq : posSqrt (1 - 4 * X : ℚ⟦X⟧) ^ 2 = 1 - 4 * X := posSqrt_sq (by simp)
  calc
    (1 - 4 * X) * invSqrtOneSubFourX ^ 2
        = posSqrt (1 - 4 * X : ℚ⟦X⟧) ^ 2 * invSqrtOneSubFourX ^ 2 := by rw [hsq]
    _ = (posSqrt (1 - 4 * X : ℚ⟦X⟧) * invSqrtOneSubFourX) ^ 2 := (mul_pow _ _ 2).symm
    _ = 1 := by rw [posSqrt_one_sub_four_mul_X_mul_invSqrtOneSubFourX, one_pow]

/-- Exact geometric-series expansion $\mathrm{invSqrtOneSubFourX}^2 = \sum_{n \ge 0} 4^n X^n$. -/
theorem invSqrtOneSubFourX_sq_eq_mk_four_pow :
    invSqrtOneSubFourX ^ 2 = mk fun n ↦ (4 : ℚ) ^ n := by
  have hgeom : (1 - 4 * X : ℚ⟦X⟧) * (mk fun n ↦ (4 : ℚ) ^ n) = 1 := by
    ext n; rcases n with _ | n
    · simp
    · rw [sub_mul, one_mul, map_sub, mul_assoc, ← map_ofNat C 4, coeff_C_mul, coeff_succ_X_mul,
        coeff_mk, coeff_mk, coeff_one, ite_eq_right (Nat.succ_ne_zero n), pow_succ]
      ring
  calc
    invSqrtOneSubFourX ^ 2
        = ((1 - 4 * X : ℚ⟦X⟧) * (mk fun n ↦ (4 : ℚ) ^ n)) * invSqrtOneSubFourX ^ 2 := by
          rw [hgeom, one_mul]
    _ = (mk fun n ↦ (4 : ℚ) ^ n) * ((1 - 4 * X) * invSqrtOneSubFourX ^ 2) := by ring
    _ = mk fun n ↦ (4 : ℚ) ^ n := by rw [one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq, mul_one]

/-- The $n$-th coefficient of `invSqrtOneSubFourX ^ 2` is $4^n$. -/
@[simp, grind =]
theorem coeff_invSqrtOneSubFourX_sq (n : ℕ) : coeff n (invSqrtOneSubFourX ^ 2) = (4 : ℚ) ^ n := by
  rw [invSqrtOneSubFourX_sq_eq_mk_four_pow, coeff_mk]

/-- Autonomous differential equation $\frac{d}{dX} \mathrm{invSqrtOneSubFourX} =
2 \cdot \mathrm{invSqrtOneSubFourX}^3$. -/
theorem derivative_invSqrtOneSubFourX :
    d⁄dX invSqrtOneSubFourX = (2 : ℚ) • invSqrtOneSubFourX ^ 3 := by
  set U : ℚ⟦X⟧ := invSqrtOneSubFourX
  have hsq : (1 - 4 * X) * U ^ 2 = 1 := one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq
  have hd : d⁄dX ((1 - 4 * X) * U ^ 2) = 0 := by rw [hsq, derivative_one]
  have hd1 : d⁄dX (1 - 4 * X : ℚ⟦X⟧) = -4 := by
    rw [map_sub, derivative_one, zero_sub, ← map_ofNat C 4, Derivation.leibniz,
      derivative_C, derivative_X]; simp
  rw [Derivation.leibniz, hd1, derivative_pow, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one] at hd
  have h2 : 2 * d⁄dX U = 4 * U ^ 3 := by linear_combination U * hd - 2 * d⁄dX U * hsq
  have hsmul : (2 : ℚ) • d⁄dX U = (4 : ℚ) • U ^ 3 := by
    simpa using (natCast_smul_powerSeries 2 (d⁄dX U)).trans
      (h2.trans (natCast_smul_powerSeries 4 (U ^ 3)).symm)
  have hdiv := eq_div_smul_of_smul_eq (by norm_num : (2 : ℚ) ≠ 0) hsmul
  rwa [show (4 : ℚ) / 2 = 2 by norm_num] at hdiv

/-- Euler-operator differential identity
$X \frac{d}{dX} \mathrm{invSqrtOneSubFourX} =
\frac{1}{2} (\mathrm{invSqrtOneSubFourX}^3 - \mathrm{invSqrtOneSubFourX})$. -/
theorem X_mul_derivative_invSqrtOneSubFourX :
    X * d⁄dX invSqrtOneSubFourX =
      (1 / 2 : ℚ) • (invSqrtOneSubFourX ^ 3 - invSqrtOneSubFourX) := by
  set U : ℚ⟦X⟧ := invSqrtOneSubFourX
  have hderiv : d⁄dX U = 2 * U ^ 3 := by
    rw [derivative_invSqrtOneSubFourX, Algebra.smul_def, map_ofNat]
  have h2 : 2 * (X * d⁄dX U) = U ^ 3 - U := by
    rw [hderiv]; linear_combination -U * one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq
  have hsmul : (2 : ℚ) • (X * d⁄dX U) = (1 : ℚ) • (U ^ 3 - U) := by
    rw [two_smul_powerSeries, one_smul, h2]
  exact eq_div_smul_of_smul_eq (by norm_num : (2 : ℚ) ≠ 0) hsmul

/-- Two-step differential recurrence for powers of `invSqrtOneSubFourX`: for every $m \ge 1$,
$\mathrm{invSqrtOneSubFourX}^{m + 2} = \frac{2}{m} X \frac{d}{dX}(\mathrm{invSqrtOneSubFourX}^m) +
\mathrm{invSqrtOneSubFourX}^m$. -/
theorem invSqrtOneSubFourX_pow_add_two {m : ℕ} (hm : 1 ≤ m) :
    invSqrtOneSubFourX ^ (m + 2) =
      ((2 : ℚ) / m) • (X * d⁄dX (invSqrtOneSubFourX ^ m)) + invSqrtOneSubFourX ^ m := by
  set U : ℚ⟦X⟧ := invSqrtOneSubFourX
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow1 : U ^ (m - 1) * U = U ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have hpow3 : U ^ (m - 1) * U ^ 3 = U ^ (m + 2) := by
    rw [← pow_add, show m - 1 + 3 = m + 2 by omega]
  have h2der : 2 * (X * d⁄dX U) = U ^ 3 - U := by
    have h := congrArg ((2 : ℚ) • ·) X_mul_derivative_invSqrtOneSubFourX
    rwa [smul_smul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_smul, Algebra.smul_def,
      map_ofNat] at h
  have h2m : (m : ℚ⟦X⟧) * (U ^ (m + 2) - U ^ m) = 2 * (X * d⁄dX (U ^ m)) := by
    calc
      (m : ℚ⟦X⟧) * (U ^ (m + 2) - U ^ m)
          = (m : ℚ⟦X⟧) * (U ^ (m - 1) * (U ^ 3 - U)) := by rw [← hpow3, ← hpow1]; ring
      _ = (m : ℚ⟦X⟧) * (U ^ (m - 1) * (2 * (X * d⁄dX U))) := by rw [h2der]
      _ = 2 * (X * ((m : ℚ⟦X⟧) * U ^ (m - 1) * d⁄dX U)) := by ring
      _ = 2 * (X * d⁄dX (U ^ m)) := by rw [derivative_pow]
  have hsmul : (m : ℚ) • (U ^ (m + 2) - U ^ m) = (2 : ℚ) • (X * d⁄dX (U ^ m)) := by
    rw [natCast_smul_powerSeries, h2m, two_smul_powerSeries]
  rw [← eq_div_smul_of_smul_eq hm_ne hsmul, sub_add_cancel]

/-- Exact two-step coefficient recurrence for `invSqrtOneSubFourX ^ m` ($m \ge 1$):
$[X^n] U^{m + 2} = \frac{2n + m}{m} [X^n] U^m$. -/
theorem coeff_invSqrtOneSubFourX_pow_add_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    coeff n (invSqrtOneSubFourX ^ (m + 2)) =
      ((2 * (n : ℚ) + m) / m) * coeff n (invSqrtOneSubFourX ^ m) := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [invSqrtOneSubFourX_pow_add_two hm, map_add, coeff_smul, coeff_X_mul_derivative, smul_eq_mul]
  field_simp [hm_ne]

/-- **Power-coefficient asymptotics for $(1 - 4X)^{-m / 2}$**: for every integer $m \ge 1$,
$\frac{[X^n] \mathrm{invSqrtOneSubFourX}^m}{4^n n^{m / 2 - 1}} \to \frac{1}{\Gamma(m / 2)}$
as $n \to \infty$. -/
theorem tendsto_coeff_invSqrtOneSubFourX_pow {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ ((coeff n (invSqrtOneSubFourX ^ m) : ℚ) : ℝ) /
        ((4 : ℝ) ^ n * (n : ℝ) ^ ((m : ℝ) / 2 - 1)))
      atTop (𝓝 (1 / Real.Gamma ((m : ℝ) / 2))) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · omega
    · have hlim : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt Real.pi) *
          ((n.centralBinom : ℝ) * Real.sqrt (Real.pi * n) / (4 : ℝ) ^ n))
          atTop (𝓝 (1 / Real.Gamma (((1 : ℕ) : ℝ) / 2))) := by
        rw [Nat.cast_one, Real.Gamma_one_half_eq]
        simpa only [mul_one] using
          (tendsto_const_nhds (x := 1 / Real.sqrt Real.pi)).mul
            Nat.tendsto_centralBinom_mul_sqrt_div_four_pow
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [pow_one, coeff_invSqrtOneSubFourX, Rat.cast_natCast, Nat.cast_one,
        show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne',
        (by positivity : (4 : ℝ) ^ n ≠ 0)]
    · rcases k with _ | j
      · have hm2 : 0 + 1 + 1 = 2 := rfl
        rw [hm2, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        rw [coeff_invSqrtOneSubFourX_sq, Rat.cast_pow, Rat.cast_ofNat, sub_self, Real.rpow_zero,
          mul_one, div_self (by positivity)]
      · set m₀ : ℕ := j + 1
        have hm_eq : j + 1 + 1 + 1 = m₀ + 2 := rfl
        rw [hm_eq]
        have hm₀ : 1 ≤ m₀ := Nat.succ_pos j
        have h_ih := ih m₀ (by omega) hm₀
        have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
        have hfactor : Tendsto (fun n : ℕ ↦ (2 : ℝ) / m₀ + 1 / (n : ℝ))
            atTop (𝓝 ((2 : ℝ) / m₀)) := by
          have h0 := (tendsto_const_nhds (x := (2 : ℝ) / m₀)).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
          rwa [add_zero] at h0
        have hprod := hfactor.mul h_ih
        have htarget : ((2 : ℝ) / m₀) * (1 / Real.Gamma ((m₀ : ℝ) / 2)) =
            1 / Real.Gamma (((m₀ + 2 : ℕ) : ℝ) / 2) := by
          rw [show (((m₀ + 2 : ℕ) : ℝ) / 2) = (m₀ : ℝ) / 2 + 1 by push_cast; ring,
            Real.Gamma_add_one (by positivity)]
          field_simp [hm₀_pos.ne', (Real.Gamma_half_pos hm₀).ne']
        rw [htarget] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hrec_real : ((coeff n (invSqrtOneSubFourX ^ (m₀ + 2)) : ℚ) : ℝ) =
            ((2 * (n : ℝ) + m₀) / m₀) * ((coeff n (invSqrtOneSubFourX ^ m₀) : ℚ) : ℝ) := by
          rw [coeff_invSqrtOneSubFourX_pow_add_two hm₀ n]; push_cast; rfl
        have hrpow : (n : ℝ) ^ (((m₀ + 2 : ℕ) : ℝ) / 2 - 1) =
            (n : ℝ) ^ ((m₀ : ℝ) / 2 - 1) * (n : ℝ) := by
          rw [← Real.rpow_add_one hn_pos.ne']; congr 1; push_cast; ring
        rw [hrec_real, hrpow]
        field_simp [hm₀_pos.ne', hn_pos.ne', (by positivity : (4 : ℝ) ^ n ≠ 0),
          (Real.rpow_pos_of_pos hn_pos ((m₀ : ℝ) / 2 - 1)).ne']

/-- The rescaled inverse square-root series $(1 - 3X)^{-1 / 2} \in \mathbb{Q}\llbracket X
\rrbracket$, defined by rescaling `invSqrtOneSubFourX` at $3 / 4$. -/
noncomputable def invSqrtOneSubThreeX : PowerSeries ℚ :=
  PowerSeries.rescale (3 / 4 : ℚ) invSqrtOneSubFourX

/-- Definitional expansion of `PowerSeries.invSqrtOneSubThreeX`. -/
theorem invSqrtOneSubThreeX_def :
    invSqrtOneSubThreeX = PowerSeries.rescale (3 / 4 : ℚ) invSqrtOneSubFourX := rfl

@[simp, grind =]
theorem coeff_invSqrtOneSubThreeX (n : ℕ) :
    coeff n invSqrtOneSubThreeX = (n.centralBinom : ℚ) * (3 / 4 : ℚ) ^ n := by
  rw [invSqrtOneSubThreeX_def, coeff_rescale, coeff_invSqrtOneSubFourX, mul_comm]

@[simp, grind =]
theorem constantCoeff_invSqrtOneSubThreeX : constantCoeff invSqrtOneSubThreeX = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invSqrtOneSubThreeX, Nat.centralBinom_zero,
    pow_zero, Nat.cast_one, mul_one]

/-- Quadratic inverse identity $(1 - 3X) \cdot \mathrm{invSqrtOneSubThreeX}^2 = 1$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_three_mul_X_mul_invSqrtOneSubThreeX_sq :
    (1 - 3 * X) * invSqrtOneSubThreeX ^ 2 = 1 := by
  have h := congrArg (rescale (3 / 4 : ℚ)) one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq
  rwa [map_mul, map_pow, map_one, rescale_one_sub_four_mul_X,
    show (4 : ℚ) * (3 / 4) = 3 by norm_num, map_ofNat] at h

/-- `PowerSeries.posSqrt (1 - 3 * X)` and `PowerSeries.invSqrtOneSubThreeX` are mutual inverses in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem posSqrt_one_sub_three_mul_X_mul_invSqrtOneSubThreeX :
    posSqrt (1 - 3 * X : ℚ⟦X⟧) * invSqrtOneSubThreeX = 1 := by
  have h := congrArg (rescale (3 / 4 : ℚ)) posSqrt_one_sub_four_mul_X_mul_invSqrtOneSubFourX
  rwa [map_mul, map_one, rescale_posSqrt, rescale_one_sub_four_mul_X,
    show (4 : ℚ) * (3 / 4) = 3 by norm_num, map_ofNat] at h

/-- **Power-coefficient asymptotics for $(1 - 3X)^{-m / 2}$**: for every integer $m \ge 1$,
$\frac{[X^n] \mathrm{invSqrtOneSubThreeX}^m}{3^n n^{m / 2 - 1}} \to \frac{1}{\Gamma(m / 2)}$
as $n \to \infty$. -/
theorem tendsto_coeff_invSqrtOneSubThreeX_pow {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ ((coeff n (invSqrtOneSubThreeX ^ m) : ℚ) : ℝ) /
        ((3 : ℝ) ^ n * (n : ℝ) ^ ((m : ℝ) / 2 - 1)))
      atTop (𝓝 (1 / Real.Gamma ((m : ℝ) / 2))) := by
  refine (tendsto_coeff_invSqrtOneSubFourX_pow hm).congr fun n ↦ ?_
  have hcoeff : coeff n (invSqrtOneSubThreeX ^ m) =
      (3 / 4 : ℚ) ^ n * coeff n (invSqrtOneSubFourX ^ m) := by
    rw [invSqrtOneSubThreeX_def, ← map_pow, coeff_rescale]
  rw [hcoeff]; push_cast; rw [div_pow]
  field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0), (by positivity : (4 : ℝ) ^ n ≠ 0)]

end PowerSeries

/-! ### Darboux discrete-convolution transfer theorem -/

namespace Real

private lemma exists_geom_bound_of_poly_bound {R : ℝ} (hR : 1 < R) {b : ℕ → ℝ}
    (hb : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ, |b k| ≤ C * ((k : ℝ) + 1) ^ D) :
    ∃ K ≥ 0, ∀ k : ℕ, |b k| / R ^ k ≤ K * (1 / Real.sqrt R) ^ k := by
  obtain ⟨C, hC, D, hD⟩ := hb
  have hR_pos : 0 < R := zero_lt_one.trans hR
  set s : ℝ := Real.sqrt R
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hR_pos
  have hs_gt : 1 < s := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hs_sq : s ^ 2 = R := Real.sq_sqrt hR_pos.le
  have hpoly_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ D / s ^ k) atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := s)).mul
      ((tendsto_pow_const_div_const_pow_of_one_lt D hs_gt).comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    dsimp only [Function.comp_def]; rw [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hs_pos.ne', (pow_pos hs_pos k).ne']
  obtain ⟨B, hB_pos, hB⟩ := (Metric.isBounded_range_of_tendsto _ hpoly_zero).exists_pos_norm_le
  refine ⟨C * B, mul_nonneg hC hB_pos.le, fun k ↦ ?_⟩
  have hk_le : ((k : ℝ) + 1) ^ D / s ^ k ≤ B := by
    have hnorm := hB (((k : ℝ) + 1) ^ D / s ^ k) (Set.mem_range_self k)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hnorm
  calc
    |b k| / R ^ k ≤ (C * ((k : ℝ) + 1) ^ D) / (s ^ k * s ^ k) := by
      rw [show R ^ k = s ^ k * s ^ k by rw [← hs_sq, sq, mul_pow]]
      exact div_le_div_of_nonneg_right (hD k) (by positivity)
    _ = C * (((k : ℝ) + 1) ^ D / s ^ k) * (1 / s) ^ k := by
      rw [one_div, inv_pow]; field_simp [(pow_pos hs_pos k).ne']
    _ ≤ (C * B) * (1 / s) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hC) (by positivity)

/-- **Polynomial-to-exponential summability**: if $R > 1$ and $|b_k| \le C (k + 1)^D$ for all
$k \in \mathbb{N}$, then $\sum_{k=0}^{\infty} |b_k| / R^k$ converges. -/
theorem summable_abs_div_pow_of_poly_bound {R : ℝ} (hR : 1 < R) {b : ℕ → ℝ}
    (hb : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ, |b k| ≤ C * ((k : ℝ) + 1) ^ D) :
    Summable (fun k : ℕ ↦ |b k| / R ^ k) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  obtain ⟨K, _, hK⟩ := exists_geom_bound_of_poly_bound hR hb
  have hs_gt : 1 < Real.sqrt R := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hq1 : 1 / Real.sqrt R < 1 := (div_lt_one (zero_lt_one.trans hs_gt)).mpr hs_gt
  exact Summable.of_nonneg_of_le (fun k ↦ div_nonneg (abs_nonneg _) (pow_nonneg hR_pos.le k)) hK
    ((summable_geometric_of_lt_one (by positivity) hq1).mul_left K)

/-- If $R > 1$ and $b_k$ is polynomially bounded, then $\sum_{k=0}^{\infty} b_k / R^k$ converges. -/
theorem summable_div_pow_of_poly_bound {R : ℝ} (hR : 1 < R) {b : ℕ → ℝ}
    (hb : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ, |b k| ≤ C * ((k : ℝ) + 1) ^ D) :
    Summable (fun k : ℕ ↦ b k / R ^ k) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  refine Summable.of_norm_bounded (summable_abs_div_pow_of_poly_bound hR hb) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR_pos k)]

private lemma tendsto_convolution_tail_zero {R γ L : ℝ} (hR : 1 < R) {a b : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ a n / (R ^ n * (n : ℝ) ^ γ)) atTop (𝓝 L))
    (hb : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ, |b k| ≤ C * ((k : ℝ) + 1) ^ D) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1),
      (a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ)) atTop (𝓝 0) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  let u : ℕ → ℝ := fun m ↦ a m / (R ^ m * (m : ℝ) ^ γ)
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := (Metric.isBounded_range_of_tendsto u ha).exists_pos_norm_le
  set M : ℝ := max M₁ |a 0|
  have hM_nn : 0 ≤ M := hM₁_pos.le.trans (le_max_left _ _)
  have hu_le : ∀ m : ℕ, |u m| ≤ M := fun m ↦
    (by simpa [Real.norm_eq_abs] using hM₁ (u m) (Set.mem_range_self m) : |u m| ≤ M₁).trans
      (le_max_left _ _)
  have hterm_all : ∀ {n k : ℕ}, 1 ≤ n → k ≤ n →
      |(a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ)| ≤
        M * (n : ℝ) ^ |γ| * (|b k| / R ^ k) := by
    intro n k hn hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hRn : R ^ n = R ^ (n - k) * R ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    have hsplit : |(a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ)| =
        (|a (n - k)| / (R ^ (n - k) * (n : ℝ) ^ γ)) * (|b k| / R ^ k) := by
      rw [hRn, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hR_pos (n - k)),
        abs_of_pos (pow_pos hR_pos k), abs_of_pos (Real.rpow_pos_of_pos hn_pos γ)]
      field_simp [(pow_pos hR_pos (n - k)).ne', (pow_pos hR_pos k).ne',
        (Real.rpow_pos_of_pos hn_pos γ).ne']
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (abs_nonneg _) (pow_nonneg hR_pos.le k))
    rcases (n - k).eq_zero_or_pos with hm0 | hm_pos
    · rw [hm0, pow_zero, one_mul, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      exact mul_le_mul (le_max_right M₁ |a 0|)
        (Real.rpow_le_rpow_of_exponent_le hn_ge_one (neg_le_abs γ))
        (Real.rpow_nonneg hn_pos.le _) hM_nn
    · set m : ℕ := n - k
      have hm_le_n : (m : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
      have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have ha_eq : |a m| = |u m| * (R ^ m * (m : ℝ) ^ γ) := by
        dsimp [u]
        have hden : 0 < R ^ m * (m : ℝ) ^ γ :=
          mul_pos (pow_pos hR_pos m) (Real.rpow_pos_of_pos hm_cast_pos γ)
        rw [abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne']
      have hratio_le : (m : ℝ) ^ γ / (n : ℝ) ^ γ ≤ (n : ℝ) ^ |γ| := by
        rcases le_or_gt 0 γ with hγ | hγ
        · exact ((div_le_one (Real.rpow_pos_of_pos hn_pos γ)).mpr
            (Real.rpow_le_rpow hm_cast_pos.le hm_le_n hγ)).trans
            (Real.one_le_rpow hn_ge_one (abs_nonneg γ))
        · have hm1 : (m : ℝ) ^ γ ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hm_ge_one hγ.le
          calc
            (m : ℝ) ^ γ / (n : ℝ) ^ γ ≤ 1 / (n : ℝ) ^ γ :=
              div_le_div_of_nonneg_right hm1 (Real.rpow_nonneg hn_pos.le γ)
            _ = (n : ℝ) ^ |γ| := by rw [one_div, ← Real.rpow_neg hn_pos.le, abs_of_neg hγ]
      have hrewrite :
          |a m| / (R ^ m * (n : ℝ) ^ γ) = |u m| * ((m : ℝ) ^ γ / (n : ℝ) ^ γ) := by
        rw [ha_eq]; field_simp [(pow_pos hR_pos m).ne', (Real.rpow_pos_of_pos hn_pos γ).ne']
      rw [hrewrite]
      exact mul_le_mul (hu_le m) hratio_le
        (div_nonneg (Real.rpow_nonneg hm_cast_pos.le γ) (Real.rpow_nonneg hn_pos.le γ)) hM_nn
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_geom_bound_of_poly_bound hR hb
  set q : ℝ := 1 / Real.sqrt R
  have hs_gt : 1 < Real.sqrt R := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt : q < 1 := (div_lt_one (zero_lt_one.trans hs_gt)).mpr hs_gt
  set p : ℝ := Real.sqrt q
  have hp_pos : 0 < p := Real.sqrt_pos.mpr hq_pos
  have hp_lt : p < 1 := by dsimp [p]; rwa [Real.sqrt_lt' zero_lt_one, one_pow]
  have hp_sq : p ^ 2 = q := Real.sq_sqrt hq_pos.le
  let N : ℕ := Nat.ceil |γ|
  have hdec : Tendsto (fun n : ℕ ↦ (2 * M * K₀ * p⁻¹) * ((n : ℝ) ^ (N + 1) / (p⁻¹) ^ n))
      atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := 2 * M * K₀ * p⁻¹)).mul
      (tendsto_pow_const_div_const_pow_of_one_lt (N + 1) ((one_lt_inv₀ hp_pos).mpr hp_lt))
    rwa [mul_zero] at h0
  refine squeeze_zero_norm' ?_ hdec
  filter_upwards [eventually_ge_atTop 2] with n hn2
  rw [Real.norm_eq_abs]
  have hn1 : 1 ≤ n := by omega
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hγN : (n : ℝ) ^ |γ| ≤ (n : ℝ) ^ N := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (Nat.le_ceil |γ|)
  have hq_half : q ^ (n / 2) ≤ p⁻¹ * p ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    have hsub : p⁻¹ * p ^ (m + 1) = p ^ m := by rw [pow_succ', inv_mul_cancel_left₀ hp_pos.ne']
    rw [← hp_sq, ← pow_mul, hsub]
    exact pow_le_pow_of_le_one hp_pos.le hp_lt.le (by omega)
  calc
    |∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ)|
        ≤ ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1),
            |(a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Ico (n / 2 + 1) (n + 1), M * (n : ℝ) ^ N * (K₀ * q ^ (n / 2)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_Ico.mp hk
      have h2 : |b k| / R ^ k ≤ K₀ * q ^ (n / 2) :=
        (hK₀ k).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq_pos.le hq_lt.le (by omega)) hK₀_nn)
      exact (hterm_all hn1 (by omega)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hγN hM_nn) h2
          (div_nonneg (abs_nonneg _) (pow_nonneg hR_pos.le k)) (by positivity))
    _ = ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) * (M * (n : ℝ) ^ N * (K₀ * q ^ (n / 2))) :=
      by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) * (M * (n : ℝ) ^ N * (K₀ * (p⁻¹ * p ^ n))) := by
      have hcard : ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) ≤ 2 * (n : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : n + 1 - (n / 2 + 1) ≤ 2 * n)
      exact mul_le_mul hcard
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_half hK₀_nn) (by positivity))
        (by positivity) (by positivity)
    _ = (2 * M * K₀ * p⁻¹) * ((n : ℝ) ^ (N + 1) / (p⁻¹) ^ n) := by
      rw [pow_succ, inv_pow, div_inv_eq_mul]; ring

/-- **Darboux discrete-convolution transfer theorem**: if $R > 1$, $\gamma, L \in \mathbb{R}$,
$a_n / (R^n n^{\gamma}) \to L$ as $n \to \infty$, and $b_k$ is polynomially bounded, then
$$\frac{\sum_{k=0}^{n} a_{n - k} b_k}{R^n n^{\gamma}} \longrightarrow
L \sum_{k=0}^{\infty} \frac{b_k}{R^k} \qquad (n \to \infty).$$ -/
theorem tendsto_convolution_div_pow_mul_rpow {R γ L : ℝ} (hR : 1 < R) {a b : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ a n / (R ^ n * (n : ℝ) ^ γ)) atTop (𝓝 L))
    (hb : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ, |b k| ≤ C * ((k : ℝ) + 1) ^ D) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a (n - k) * b k) /
        (R ^ n * (n : ℝ) ^ γ))
      atTop (𝓝 (L * ∑' k : ℕ, b k / R ^ k)) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  let u : ℕ → ℝ := fun m ↦ a m / (R ^ m * (m : ℝ) ^ γ)
  obtain ⟨M, hM_pos, hM⟩ := (Metric.isBounded_range_of_tendsto u ha).exists_pos_norm_le
  have hu_le : ∀ m : ℕ, |u m| ≤ M := fun m ↦ by
    simpa [Real.norm_eq_abs] using hM (u m) (Set.mem_range_self m)
  let F : ℕ → ℕ → ℝ := fun n k ↦
    if 2 ≤ n ∧ k ≤ n / 2 then (a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ) else 0
  have hF_fact : ∀ {n k : ℕ}, 2 ≤ n → k ≤ n / 2 →
      (a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ) =
        u (n - k) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ γ * (b k / R ^ k) := by
    intro n k hn2 hk2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsub_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRn : R ^ n = R ^ (n - k) * R ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    dsimp [u]; rw [hRn, Real.div_rpow hsub_pos.le hn_pos.le]
    field_simp [(pow_pos hR_pos (n - k)).ne', (pow_pos hR_pos k).ne',
      (Real.rpow_pos_of_pos hsub_pos γ).ne', (Real.rpow_pos_of_pos hn_pos γ).ne']
  have hF_bound : ∀ n k : ℕ, ‖F n k‖ ≤ (M * (2 : ℝ) ^ |γ|) * (|b k| / R ^ k) := by
    intro n k; dsimp only [F]; split_ifs with hnk
    · obtain ⟨hn2, hk2⟩ := hnk
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsub_cast_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hhalf_le : (1 / 2 : ℝ) ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hreal : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - k))
        linarith
      have hle_one : ((n - k : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast Nat.sub_le n k)
      have hrpow_le : (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ γ ≤ (2 : ℝ) ^ |γ| := by
        rcases le_or_gt 0 γ with hγ | hγ
        · exact ((Real.rpow_le_rpow (by positivity) hle_one hγ).trans_eq (Real.one_rpow γ)).trans
            (Real.one_le_rpow one_le_two (abs_nonneg γ))
        · calc
            (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ γ ≤ (1 / 2 : ℝ) ^ γ :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le hγ.le
            _ = (2 : ℝ) ^ |γ| := by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, abs_of_neg hγ]
      rw [Real.norm_eq_abs, hF_fact hn2 hk2, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (div_pos hsub_cast_pos hn_pos) γ),
        abs_div (b k) (R ^ k), abs_of_pos (pow_pos hR_pos k)]
      exact mul_le_mul (mul_le_mul (hu_le (n - k)) hrpow_le (by positivity) hM_pos.le)
        le_rfl (div_nonneg (abs_nonneg _) (pow_nonneg hR_pos.le k)) (by positivity)
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (div_nonneg (abs_nonneg _) (pow_nonneg hR_pos.le k))
  have hF_lim : ∀ k : ℕ, Tendsto (fun n ↦ F n k) atTop (𝓝 (L * (b k / R ^ k))) := by
    intro k
    have hu_sub : Tendsto (fun n : ℕ ↦ u (n - k)) atTop (𝓝 L) := ha.comp (tendsto_sub_atTop_nat k)
    have hrat_one : Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (k : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
        rwa [sub_zero] at h0
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub (by omega : k ≤ n)]; field_simp [hn_pos.ne']
    have hrpow_one : Tendsto (fun n : ℕ ↦ (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ γ) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp hrat_one
    have hprod : Tendsto
        (fun n : ℕ ↦ u (n - k) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ γ * (b k / R ^ k))
        atTop (𝓝 (L * (b k / R ^ k))) := by
      simpa only [mul_one] using (hu_sub.mul hrpow_one).mul_const (b k / R ^ k)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * k + 2)] with n hn
    have hcond : 2 ≤ n ∧ k ≤ n / 2 := ⟨by omega, by omega⟩
    dsimp only [F]; split_ifs
    exact (hF_fact hcond.1 hcond.2).symm
  have hhead : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, F n k) atTop
      (𝓝 (L * ∑' k : ℕ, b k / R ^ k)) := by
    have ht := tendsto_tsum_of_dominated_convergence
      ((summable_abs_div_pow_of_poly_bound hR hb).mul_left (M * (2 : ℝ) ^ |γ|))
      hF_lim (Eventually.of_forall hF_bound)
    rwa [tsum_mul_left] at ht
  have hsum_lim := hhead.add (tendsto_convolution_tail_zero hR ha hb)
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hF_sum : ∑' k : ℕ, F n k =
      ∑ k ∈ Finset.range (n / 2 + 1), (a (n - k) * b k) / (R ^ n * (n : ℝ) ^ γ) := by
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      dsimp only [F]; split_ifs with hif
      · rfl
      · exact False.elim (hif ⟨hn2, hk⟩)
    · intro k hk
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
      dsimp only [F]; split_ifs with hif
      · exact False.elim (not_le.mpr hk hif.2)
      · rfl
  rw [hF_sum, Finset.sum_div, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega : n / 2 + 1 ≤ n + 1)]

end Real

/-! ### Motzkin discriminant factorization, exact evaluations, and Motzkin asymptotics -/

namespace PowerSeries

private lemma summable_norm_div_three_pow {b : ℕ → ℝ}
    (hb : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ, |b k| ≤ C * ((k : ℝ) + 1) ^ D) :
    Summable (fun k : ℕ ↦ ‖b k / (3 : ℝ) ^ k‖) := by
  refine (Real.summable_abs_div_pow_of_poly_bound (by norm_num : (1 : ℝ) < 3) hb).congr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ k)]

private lemma tsum_coeff_div_three_pow_mul {A B : ℚ⟦X⟧}
    (hA : Summable fun k : ℕ ↦ ‖((coeff k A : ℚ) : ℝ) / (3 : ℝ) ^ k‖)
    (hB : Summable fun k : ℕ ↦ ‖((coeff k B : ℚ) : ℝ) / (3 : ℝ) ^ k‖) :
    (∑' k : ℕ, ((coeff k A : ℚ) : ℝ) / (3 : ℝ) ^ k) *
        (∑' k : ℕ, ((coeff k B : ℚ) : ℝ) / (3 : ℝ) ^ k) =
      ∑' n : ℕ, ((coeff n (A * B) : ℚ) : ℝ) / (3 : ℝ) ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hB]
  congr 1; ext n
  rw [coeff_mul, Rat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [Rat.cast_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]
  field_simp [(by positivity : (3 : ℝ) ^ kl.1 ≠ 0), (by positivity : (3 : ℝ) ^ kl.2 ≠ 0)]

/-- Factorization of `PowerSeries.motzkinDiscriminant` over any commutative ring $R$:
$1 - 2X - 3X^2 = (1 - 3X)(1 + X)$. -/
theorem motzkinDiscriminant_eq_mul (R : Type*) [CommRing R] :
    motzkinDiscriminant R = (1 - 3 * X) * (1 + X) := by
  rw [motzkinDiscriminant_def]; ring

/-- Multiplicative factorization of `posSqrt (motzkinDiscriminant R)` over any commutative ring $R$
in which $2$ is invertible. -/
theorem posSqrt_motzkinDiscriminant (R : Type*) [CommRing R] [Invertible (2 : R)] :
    posSqrt (motzkinDiscriminant R) = posSqrt (1 - 3 * X) * posSqrt (1 + X) := by
  rw [motzkinDiscriminant_eq_mul, posSqrt_mul (by simp) (by simp)]

/-- Multiplicative factorization of $\sqrt{1 - 2X - 3X^2}$ into $\sqrt{1 - 3X} \cdot \sqrt{1 + X}$
over any commutative ring $R$ in which $2$ is invertible. -/
theorem posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    posSqrt (1 - 2 * X - 3 * X ^ 2 : R⟦X⟧) = posSqrt (1 - 3 * X) * posSqrt (1 + X) := by
  rw [← motzkinDiscriminant_def, posSqrt_motzkinDiscriminant]

/-- Expression of $\sqrt{1 - 3X}$ in $\mathbb{Q}\llbracket X \rrbracket$ as a rescaling of
$\sqrt{1 - 4X}$ at $3 / 4$. -/
theorem posSqrt_one_sub_three_mul_X_eq_rescale :
    posSqrt (1 - 3 * X : ℚ⟦X⟧) = rescale (3 / 4 : ℚ) (posSqrt (1 - 4 * X : ℚ⟦X⟧)) := by
  rw [rescale_posSqrt, rescale_one_sub_four_mul_X, show (4 : ℚ) * (3 / 4) = 3 by norm_num,
    map_ofNat]

/-- Expression of $\sqrt{1 + X}$ in $\mathbb{Q}\llbracket X \rrbracket$ as a rescaling of
$\sqrt{1 - 4X}$ at $-1 / 4$. -/
theorem posSqrt_one_add_X_eq_rescale :
    posSqrt (1 + X : ℚ⟦X⟧) = rescale (-1 / 4 : ℚ) (posSqrt (1 - 4 * X : ℚ⟦X⟧)) := by
  rw [rescale_posSqrt, rescale_one_sub_four_mul_X, show (4 : ℚ) * (-1 / 4) = -1 by norm_num,
    map_neg, map_one, neg_one_mul, sub_neg_eq_add]

/-- Explicit positive-degree coefficients of $\sqrt{1 - 3X} \in \mathbb{Q}\llbracket X
\rrbracket$: $[X^{n + 1}] \sqrt{1 - 3X} = -2 C_n (3 / 4)^{n + 1}$. -/
theorem coeff_succ_posSqrt_one_sub_three_mul_X (n : ℕ) :
    coeff (n + 1) (posSqrt (1 - 3 * X : ℚ⟦X⟧)) =
      -2 * (catalan n : ℚ) * (3 / 4 : ℚ) ^ (n + 1) := by
  rw [posSqrt_one_sub_three_mul_X_eq_rescale, coeff_rescale, coeff_succ_posSqrt_one_sub_four_mul_X]
  ring

/-- Explicit positive-degree coefficients of $\sqrt{1 + X} \in \mathbb{Q}\llbracket X \rrbracket$:
$[X^{n + 1}] \sqrt{1 + X} = -2 C_n (-1 / 4)^{n + 1}$. -/
theorem coeff_succ_posSqrt_one_add_X (n : ℕ) :
    coeff (n + 1) (posSqrt (1 + X : ℚ⟦X⟧)) =
      -2 * (catalan n : ℚ) * (-1 / 4 : ℚ) ^ (n + 1) := by
  rw [posSqrt_one_add_X_eq_rescale, coeff_rescale, coeff_succ_posSqrt_one_sub_four_mul_X]; ring

/-- **Coefficient asymptotics of $\sqrt{1 - 3X}$**:
$\frac{[X^m] \sqrt{1 - 3X}}{3^m m^{-3 / 2}} \to -\frac{1}{2\sqrt{\pi}}$ as $m \to \infty$. -/
theorem tendsto_coeff_posSqrt_one_sub_three_mul_X :
    Tendsto (fun m : ℕ ↦ ((coeff m (posSqrt (1 - 3 * X : ℚ⟦X⟧)) : ℚ) : ℝ) /
        ((3 : ℝ) ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)))
      atTop (𝓝 (-1 / (2 * Real.sqrt Real.pi))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hprod : Tendsto (fun k : ℕ ↦ (-1 / (2 * Real.sqrt Real.pi)) *
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ ((3 : ℝ) / 2) *
      ((catalan k : ℝ) * Real.sqrt Real.pi * (k : ℝ) ^ ((3 : ℝ) / 2) / (4 : ℝ) ^ k))
      atTop (𝓝 (-1 / (2 * Real.sqrt Real.pi))) := by
    simpa only [mul_one] using
      ((tendsto_const_nhds (x := -1 / (2 * Real.sqrt Real.pi))).mul
        (tendsto_add_div_rpow 1 ((3 : ℝ) / 2))).mul
        Nat.tendsto_catalan_mul_sqrt_pi_mul_rpow_div_four_pow
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [coeff_succ_posSqrt_one_sub_three_mul_X, Real.div_rpow hk1_pos.le hk_pos.le,
    show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hk1_pos.le,
    Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_natCast, div_pow, pow_succ (4 : ℝ)]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (by positivity : (3 : ℝ) ^ (k + 1) ≠ 0),
    (by positivity : (4 : ℝ) ^ k ≠ 0), (Real.rpow_pos_of_pos hk_pos ((3 : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos hk1_pos ((3 : ℝ) / 2)).ne']
  ring

/-- Every coefficient of $\sqrt{1 + X} \in \mathbb{Q}\llbracket X \rrbracket$ has real absolute
value at most $1$. -/
theorem abs_coeff_posSqrt_one_add_X_le_one (k : ℕ) :
    |((coeff k (posSqrt (1 + X : ℚ⟦X⟧)) : ℚ) : ℝ)| ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_succ_posSqrt_one_add_X]; push_cast
    rw [abs_mul, abs_mul, abs_pow, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (Nat.cast_nonneg _), show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num,
      one_div, inv_pow, pow_succ]
    have hcat : (catalan m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast Nat.catalan_le_four_pow m
    have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    calc
      (2 : ℝ) * (catalan m : ℝ) * ((4 : ℝ) ^ m * 4)⁻¹
          ≤ 2 * (4 : ℝ) ^ m * ((4 : ℝ) ^ m * 4)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcat zero_le_two) (by positivity)
      _ = 1 / 2 := by field_simp [h4.ne']; norm_num
      _ ≤ 1 := by norm_num

/-- **Exact evaluation of $\sqrt{1 + X}$ at $X = 1 / 3$**:
$\sum_{k=0}^{\infty} \frac{[X^k] \sqrt{1 + X}}{3^k} = \frac{2}{\sqrt{3}}$. -/
theorem tsum_coeff_posSqrt_one_add_X_div_three_pow :
    ∑' k : ℕ, ((coeff k (posSqrt (1 + X : ℚ⟦X⟧)) : ℚ) : ℝ) / (3 : ℝ) ^ k =
      2 / Real.sqrt 3 := by
  let b : ℕ → ℝ := fun k ↦ ((coeff k (posSqrt (1 + X : ℚ⟦X⟧)) : ℚ) : ℝ)
  let f : ℕ → ℝ := fun k ↦ b k / (3 : ℝ) ^ k
  have hf_norm : Summable (fun k : ℕ ↦ ‖f k‖) :=
    summable_norm_div_three_pow
      ⟨1, zero_le_one, 0, fun k ↦ by simpa using abs_coeff_posSqrt_one_add_X_le_one k⟩
  have hf_sum : Summable f := Summable.of_norm hf_norm
  have hsq : (∑' k : ℕ, f k) ^ 2 = 4 / 3 := by
    rw [sq, tsum_coeff_div_three_pow_mul hf_norm hf_norm, ← sq, posSqrt_sq (by simp),
      tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [map_add, coeff_one, coeff_X]; norm_num
    · intro n hn; rw [Finset.mem_range, not_lt] at hn
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp [coeff_one, coeff_X, hn0, hn1]
  have hb0 : f 0 = 1 := by simp [f, b]
  have hb1 : f 1 = 1 / 6 := by
    dsimp [f, b]; rw [coeff_succ_posSqrt_one_add_X 0, catalan_zero]; norm_num
  have htail_le : |∑' k : ℕ, f (k + 2)| ≤ 1 / 6 := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 9 : ℝ) * (1 / 3 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 9)
    have hfn_le : ∀ k : ℕ, ‖f (k + 2)‖ ≤ (1 / 9 : ℝ) * (1 / 3 : ℝ) ^ k := by
      intro k; rw [Real.norm_eq_abs]; dsimp only [f]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ (k + 2)),
        pow_add, show (3 : ℝ) ^ 2 = 9 by norm_num, one_div, one_div, inv_pow]
      calc
        |b (k + 2)| / ((3 : ℝ) ^ k * 9) ≤ 1 / ((3 : ℝ) ^ k * 9) :=
          div_le_div_of_nonneg_right (abs_coeff_posSqrt_one_add_X_le_one (k + 2)) (by positivity)
        _ = 9⁻¹ * ((3 : ℝ) ^ k)⁻¹ := by ring
    have hsub_norm : Summable (fun k : ℕ ↦ ‖f (k + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfn_le hgeom
    calc
      |∑' k : ℕ, f (k + 2)| = ‖∑' k : ℕ, f (k + 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + 2)‖ := norm_tsum_le_tsum_norm hsub_norm
      _ ≤ ∑' k : ℕ, (1 / 9 : ℝ) * (1 / 3 : ℝ) ^ k := hsub_norm.tsum_le_tsum hfn_le hgeom
      _ = 1 / 6 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    rw [← hf_sum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have hf_pos : 0 < ∑' k : ℕ, f k := by linarith [(abs_le.mp htail_le).1, hsplit, hb0, hb1]
  have hrhs_sq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  exact (sq_eq_sq₀ hf_pos.le (by positivity)).mp (hsq.trans hrhs_sq.symm)

/-- Coefficient identity $[X^{n + 2}] \sqrt{\Delta_{\mathrm{Mot}}(X)} = -2 M_n$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem coeff_add_two_posSqrt_motzkinDiscriminant (n : ℕ) :
    coeff (n + 2) (posSqrt (motzkinDiscriminant ℚ)) = -2 * (Nat.motzkin n : ℚ) := by
  have h := congrArg (coeff (n + 2)) (two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt ℚ)
  have hlhs : coeff (n + 2) (2 * X ^ 2 * motzkinSeries ℚ) = 2 * (Nat.motzkin n : ℚ) := by
    rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, coeff_X_pow_mul, coeff_motzkinSeries]
  have hrhs : coeff (n + 2) (1 - X - posSqrt (motzkinDiscriminant ℚ)) =
      -coeff (n + 2) (posSqrt (motzkinDiscriminant ℚ)) := by
    rw [map_sub, map_sub, coeff_one, coeff_X,
      ite_eq_right (by omega : n + 2 ≠ 0), ite_eq_right (by omega : n + 2 ≠ 1), sub_zero, zero_sub]
  rw [hlhs, hrhs] at h; linarith

/-- Coefficient identity $[X^{n + 2}] \sqrt{1 - 2X - 3X^2} = -2 M_n$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem coeff_add_two_posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq (n : ℕ) :
    coeff (n + 2) (posSqrt (1 - 2 * X - 3 * X ^ 2 : ℚ⟦X⟧)) = -2 * (Nat.motzkin n : ℚ) := by
  rw [← motzkinDiscriminant_def, coeff_add_two_posSqrt_motzkinDiscriminant]

/-- **Coefficient asymptotics of $\sqrt{1 - 2X - 3X^2}$** via Darboux convolution transfer:
$\frac{[X^m] \sqrt{1 - 2X - 3X^2}}{3^m m^{-3 / 2}} \to -\frac{1}{\sqrt{3} \sqrt{\pi}}$ as
$m \to \infty$. -/
theorem tendsto_coeff_posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq :
    Tendsto (fun m : ℕ ↦
        ((coeff m (posSqrt (1 - 2 * X - 3 * X ^ 2 : ℚ⟦X⟧)) : ℚ) : ℝ) /
          ((3 : ℝ) ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)))
      atTop (𝓝 (-1 / (Real.sqrt 3 * Real.sqrt Real.pi))) := by
  let b : ℕ → ℝ := fun k ↦ ((coeff k (posSqrt (1 + X : ℚ⟦X⟧)) : ℚ) : ℝ)
  have hconv := Real.tendsto_convolution_div_pow_mul_rpow (by norm_num : (1 : ℝ) < 3)
    tendsto_coeff_posSqrt_one_sub_three_mul_X
    ⟨1, zero_le_one, 0, fun k ↦ by simpa using abs_coeff_posSqrt_one_add_X_le_one k⟩
  rw [tsum_coeff_posSqrt_one_add_X_div_three_pow] at hconv
  have hlim_eq : (-1 / (2 * Real.sqrt Real.pi)) * (2 / Real.sqrt 3) =
      -1 / (Real.sqrt 3 * Real.sqrt Real.pi) := by
    field_simp [(by positivity : Real.sqrt 3 ≠ 0), (by positivity : Real.sqrt Real.pi ≠ 0)]
  rw [hlim_eq] at hconv
  refine hconv.congr fun m ↦ ?_
  congr 1
  rw [posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  dsimp only [Prod.swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j ↦ coeff j (posSqrt (1 - 3 * X : ℚ⟦X⟧)) * coeff k (posSqrt (1 + X : ℚ⟦X⟧))),
    Rat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (Rat.cast_mul _ _).symm

end PowerSeries

namespace Nat

/-- **Exact Motzkin number asymptotics**: as $n \to \infty$,
$\frac{M_n n^{3 / 2}}{3^n} \to \frac{3 \sqrt{3}}{2 \sqrt{\pi}}$. -/
theorem tendsto_motzkin_mul_rpow_div_three_pow :
    Tendsto (fun n : ℕ ↦ (Nat.motzkin n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) / (3 : ℝ) ^ n)
      atTop (𝓝 (3 * Real.sqrt 3 / (2 * Real.sqrt Real.pi))) := by
  have hshift := PowerSeries.tendsto_coeff_posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq.comp
    (tendsto_add_atTop_nat 2)
  have hprod := ((tendsto_const_nhds (x := -(9 / 2 : ℝ))).mul
    (tendsto_div_add_rpow 2 ((3 : ℝ) / 2))).mul hshift
  have hlim_eq : (-(9 / 2 : ℝ) * 1) * (-1 / (Real.sqrt 3 * Real.sqrt Real.pi)) =
      3 * Real.sqrt 3 / (2 * Real.sqrt Real.pi) := by
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [(by positivity : Real.sqrt 3 ≠ 0), (by positivity : Real.sqrt Real.pi ≠ 0)]
    linarith
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [PowerSeries.coeff_add_two_posSqrt_one_sub_two_mul_X_sub_three_mul_X_sq,
    Real.div_rpow hn_pos.le hn2_pos.le, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
    Real.rpow_neg hn2_pos.le, pow_add (3 : ℝ) n 2, show (3 : ℝ) ^ 2 = 9 by norm_num,
    Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast]
  field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0), (Real.rpow_pos_of_pos hn_pos _).ne',
    (Real.rpow_pos_of_pos hn2_pos _).ne']

/-- **Reciprocal Motzkin asymptotic limit**: as $n \to \infty$,
$\frac{3^n}{M_n n^{3 / 2}} \to \frac{2 \sqrt{\pi}}{3 \sqrt{3}}$. -/
theorem tendsto_three_pow_div_motzkin_mul_rpow :
    Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n / ((Nat.motzkin n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 (2 * Real.sqrt Real.pi / (3 * Real.sqrt 3))) := by
  have hc_ne : 3 * Real.sqrt 3 / (2 * Real.sqrt Real.pi) ≠ 0 := by positivity
  have hinv := tendsto_motzkin_mul_rpow_div_three_pow.inv₀ hc_ne
  rw [inv_div] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp [Nat.cast_ne_zero.mpr (Nat.motzkin_pos n).ne',
    (Real.rpow_pos_of_pos hn_pos ((3 : ℝ) / 2)).ne', (by positivity : (3 : ℝ) ^ n ≠ 0)]

/-- **Motzkin consecutive ratio limit**: as $n \to \infty$, $M_{n + 1} / M_n \to 3$. -/
theorem tendsto_motzkin_succ_div_motzkin :
    Tendsto (fun n : ℕ ↦ (Nat.motzkin (n + 1) : ℝ) / (Nat.motzkin n : ℝ)) atTop (𝓝 3) := by
  let g : ℕ → ℝ := fun n ↦ (Nat.motzkin n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) / (3 : ℝ) ^ n
  have hc_ne : 3 * Real.sqrt 3 / (2 * Real.sqrt Real.pi) ≠ 0 := by positivity
  have hg_ratio : Tendsto (fun n : ℕ ↦ g (n + 1) / g n) atTop (𝓝 1) := by
    have h0 := (tendsto_motzkin_mul_rpow_div_three_pow.comp (tendsto_add_atTop_nat 1)).div
      tendsto_motzkin_mul_rpow_div_three_pow hc_ne
    rw [div_self hc_ne] at h0
    exact h0.congr fun _ ↦ rfl
  have hprod : Tendsto
      (fun n : ℕ ↦ (3 : ℝ) * (g (n + 1) / g n) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2))
      atTop (𝓝 3) := by
    simpa only [mul_one] using
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hg_ratio).mul (tendsto_div_add_rpow 1 ((3 : ℝ) / 2))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [g]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [Real.div_rpow hn_pos.le hn1_pos.le, pow_succ (3 : ℝ) n]
  field_simp [Nat.cast_ne_zero.mpr (Nat.motzkin_pos n).ne',
    (Real.rpow_pos_of_pos hn_pos ((3 : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos hn1_pos ((3 : ℝ) / 2)).ne', (by positivity : (3 : ℝ) ^ n ≠ 0)]

end Nat

/-! ### Formal series $(1 + X)^{-1 / 2}$ and $(1 + X)^{-b / 2}$ evaluations at $X = 1 / 3$ -/

namespace PowerSeries

/-- The formal inverse square-root series $(1 + X)^{-1 / 2} \in \mathbb{Q}\llbracket X \rrbracket$,
defined by rescaling `invSqrtOneSubFourX` at $-1 / 4$. -/
noncomputable def invSqrtOneAddX : PowerSeries ℚ :=
  PowerSeries.rescale (-1 / 4 : ℚ) invSqrtOneSubFourX

/-- Definitional expansion of `PowerSeries.invSqrtOneAddX`. -/
theorem invSqrtOneAddX_def :
    invSqrtOneAddX = PowerSeries.rescale (-1 / 4 : ℚ) invSqrtOneSubFourX := rfl

@[simp, grind =]
theorem coeff_invSqrtOneAddX (n : ℕ) :
    coeff n invSqrtOneAddX = (n.centralBinom : ℚ) * (-1 / 4 : ℚ) ^ n := by
  rw [invSqrtOneAddX_def, coeff_rescale, coeff_invSqrtOneSubFourX, mul_comm]

@[simp, grind =]
theorem constantCoeff_invSqrtOneAddX : constantCoeff invSqrtOneAddX = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invSqrtOneAddX, Nat.centralBinom_zero,
    pow_zero, Nat.cast_one, mul_one]

/-- Quadratic inverse identity $(1 + X) \cdot \mathrm{invSqrtOneAddX}^2 = 1$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_add_X_mul_invSqrtOneAddX_sq : (1 + X) * invSqrtOneAddX ^ 2 = 1 := by
  have h := congrArg (rescale (-1 / 4 : ℚ)) one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq
  rwa [map_mul, map_pow, map_one, rescale_one_sub_four_mul_X,
    show (4 : ℚ) * (-1 / 4) = -1 by norm_num, map_neg, map_one, neg_one_mul, sub_neg_eq_add] at h

/-- `PowerSeries.posSqrt (1 + X)` and `PowerSeries.invSqrtOneAddX` are mutual inverses in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem posSqrt_one_add_X_mul_invSqrtOneAddX : posSqrt (1 + X : ℚ⟦X⟧) * invSqrtOneAddX = 1 := by
  have h := congrArg (rescale (-1 / 4 : ℚ)) posSqrt_one_sub_four_mul_X_mul_invSqrtOneSubFourX
  rwa [map_mul, map_one, ← posSqrt_one_add_X_eq_rescale] at h

/-- Differential identity $X \frac{d}{dX} \mathrm{invSqrtOneAddX} =
-\frac{1}{2} X \cdot \mathrm{invSqrtOneAddX}^3$. -/
theorem X_mul_derivative_invSqrtOneAddX :
    X * d⁄dX invSqrtOneAddX = -(1 / 2 : ℚ) • (X * invSqrtOneAddX ^ 3) := by
  set W : ℚ⟦X⟧ := invSqrtOneAddX
  have hsq : (1 + X) * W ^ 2 = 1 := one_add_X_mul_invSqrtOneAddX_sq
  have hd : d⁄dX ((1 + X) * W ^ 2) = 0 := by rw [hsq, derivative_one]
  rw [Derivation.leibniz, map_add, derivative_one, derivative_X, zero_add,
    derivative_pow, smul_eq_mul, smul_eq_mul, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one] at hd
  have h2 : 2 * (X * d⁄dX W) = -(X * W ^ 3) := by
    linear_combination X * W * hd - 2 * X * d⁄dX W * hsq
  have hsmul : (2 : ℚ) • (X * d⁄dX W) = (-1 : ℚ) • (X * W ^ 3) := by
    rw [two_smul_powerSeries, neg_one_smul, h2]
  simpa [neg_div, neg_smul] using eq_div_smul_of_smul_eq (by norm_num : (2 : ℚ) ≠ 0) hsmul

private lemma abs_coeff_invSqrtOneAddX_le_one (k : ℕ) :
    |((coeff k invSqrtOneAddX : ℚ) : ℝ)| ≤ 1 := by
  rw [coeff_invSqrtOneAddX]; push_cast
  rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
    show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num, one_div, inv_pow]
  have hcb : (k.centralBinom : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast Nat.centralBinom_le_four_pow k
  exact (mul_le_mul_of_nonneg_right hcb (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))

/-- Explicit polynomial bound $|[X^k] (1 + X)^{-b / 2}| \le (k + 1)^b$ for all $b, k \in
\mathbb{N}$. -/
theorem abs_coeff_invSqrtOneAddX_pow_le (b k : ℕ) :
    |((coeff k (invSqrtOneAddX ^ b) : ℚ) : ℝ)| ≤ ((k : ℝ) + 1) ^ b := by
  induction b generalizing k with
  | zero => rw [pow_zero, pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ b ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (invSqrtOneAddX ^ b) * coeff j invSqrtOneAddX), Rat.cast_sum]
    calc
      |∑ i ∈ Finset.range (k + 1),
          ((coeff i (invSqrtOneAddX ^ b) * coeff (k - i) invSqrtOneAddX : ℚ) : ℝ)|
          ≤ ∑ i ∈ Finset.range (k + 1),
              |((coeff i (invSqrtOneAddX ^ b) : ℚ) : ℝ)| *
                |((coeff (k - i) invSqrtOneAddX : ℚ) : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Rat.cast_mul, abs_mul]
      _ ≤ ∑ _i ∈ Finset.range (k + 1), ((k : ℝ) + 1) ^ b := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1
        exact (mul_le_mul (ih i) (abs_coeff_invSqrtOneAddX_le_one (k - i))
          (abs_nonneg _) (by positivity)).trans
          (by rw [mul_one]; exact pow_le_pow_left₀ (by positivity) hik b)
      _ = ((k : ℝ) + 1) ^ (b + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          pow_succ']

/-- Polynomial boundedness of the coefficients of `invSqrtOneAddX ^ b` for every $b \in \mathbb{N}$,
matching the hypothesis shape of `Real.tendsto_convolution_div_pow_mul_rpow`. -/
theorem exists_poly_bound_coeff_invSqrtOneAddX_pow (b : ℕ) :
    ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ,
      |((coeff k (invSqrtOneAddX ^ b) : ℚ) : ℝ)| ≤ C * ((k : ℝ) + 1) ^ D :=
  ⟨1, zero_le_one, b, fun k ↦ by simpa using abs_coeff_invSqrtOneAddX_pow_le b k⟩

/-- **Exact evaluation of $(1 + X)^{-b / 2}$ at $X = 1 / 3$**: for every $b \in \mathbb{N}$,
$\sum_{k=0}^{\infty} \frac{[X^k] \mathrm{invSqrtOneAddX}^b}{3^k} = (\sqrt{3} / 2)^b$. -/
theorem tsum_coeff_invSqrtOneAddX_pow_div_three_pow (b : ℕ) :
    ∑' k : ℕ, ((coeff k (invSqrtOneAddX ^ b) : ℚ) : ℝ) / (3 : ℝ) ^ k =
      (Real.sqrt 3 / 2) ^ b := by
  let g : ℕ → ℕ → ℝ := fun m k ↦ ((coeff k (invSqrtOneAddX ^ m) : ℚ) : ℝ) / (3 : ℝ) ^ k
  have hg_norm : ∀ m : ℕ, Summable (fun k : ℕ ↦ ‖g m k‖) := fun m ↦
    summable_norm_div_three_pow (exists_poly_bound_coeff_invSqrtOneAddX_pow m)
  have hg1 : ∑' k : ℕ, g 1 k = Real.sqrt 3 / 2 := by
    have hf_norm : Summable (fun k : ℕ ↦ ‖((coeff k (posSqrt (1 + X : ℚ⟦X⟧)) : ℚ) : ℝ) /
        (3 : ℝ) ^ k‖) := summable_norm_div_three_pow
      ⟨1, zero_le_one, 0, fun k ↦ by simpa using abs_coeff_posSqrt_one_add_X_le_one k⟩
    have hprod : (∑' k : ℕ, ((coeff k (posSqrt (1 + X : ℚ⟦X⟧)) : ℚ) : ℝ) / (3 : ℝ) ^ k) *
        (∑' k : ℕ, g 1 k) = 1 := by
      rw [tsum_coeff_div_three_pow_mul hf_norm (hg_norm 1), pow_one,
        posSqrt_one_add_X_mul_invSqrtOneAddX, tsum_eq_single 0]
      · simp
      · intro n hn; simp [coeff_one, hn]
    rw [tsum_coeff_posSqrt_one_add_X_div_three_pow] at hprod
    field_simp [(by positivity : Real.sqrt 3 ≠ 0)] at hprod ⊢; linarith
  induction b with
  | zero =>
    change ∑' k : ℕ, g 0 k = (Real.sqrt 3 / 2) ^ 0
    rw [pow_zero, tsum_eq_single 0]
    · simp [g]
    · intro k hk; simp [g, coeff_one, hk]
  | succ m ih =>
    change ∑' k : ℕ, g (m + 1) k = (Real.sqrt 3 / 2) ^ (m + 1)
    rw [pow_succ, ← ih, ← hg1, tsum_coeff_div_three_pow_mul (hg_norm m) (hg_norm 1)]
    simp only [g, pow_one, ← pow_succ]

/-! ### Concrete benchmark witnesses and sharpness checks -/

/-- Concrete benchmark evaluations and joint non-vacuity witnesses for the singular power series,
Darboux convolution transfer, and Motzkin discriminant coefficients. -/
theorem latticePath_asymptotics_witnesses :
    coeff 2 invSqrtOneSubFourX = 6 ∧
      coeff 2 invSqrtOneSubThreeX = 27 / 8 ∧
      coeff 2 invSqrtOneAddX = 3 / 8 ∧
      coeff 4 (posSqrt (motzkinDiscriminant ℚ)) = -4 ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (n - k) * 1) /
          ((2 : ℝ) ^ n * (n : ℝ) ^ (0 : ℝ))) atTop (𝓝 2) := by
  have hcb2 : (2 : ℕ).centralBinom = 6 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_invSqrtOneSubFourX, hcb2]; norm_num
  · rw [coeff_invSqrtOneSubThreeX, hcb2]; norm_num
  · rw [coeff_invSqrtOneAddX, hcb2]; norm_num
  · rw [show (4 : ℕ) = 2 + 2 from rfl, coeff_add_two_posSqrt_motzkinDiscriminant, Nat.motzkin_two]
    norm_num
  · have ha : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n / ((2 : ℝ) ^ n * (n : ℝ) ^ (0 : ℝ)))
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [Real.rpow_zero, mul_one, div_self (by positivity)]
    have hconv := Real.tendsto_convolution_div_pow_mul_rpow (b := fun _ ↦ (1 : ℝ))
      (by norm_num : (1 : ℝ) < 2) ha ⟨1, zero_le_one, 0, fun _ ↦ by norm_num⟩
    have htsum : ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k = 2 := by
      have h1 : (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
        ext k; rw [div_pow, one_pow]
      rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rwa [htsum, one_mul] at hconv

end PowerSeries

namespace Real

/-- Hypothesis-sharpness witness for `Real.summable_abs_div_pow_of_poly_bound`: at the critical
boundary $R = 1$, the constant sequence $b_k = 1$ satisfies $|b_k| \le 1 \cdot (k + 1)^0$ while
$\sum_{k \ge 0} |b_k| / 1^k$ diverges. -/
theorem not_summable_const_one_div_one_pow :
    ¬ Summable (fun k : ℕ ↦ |(1 : ℝ)| / (1 : ℝ) ^ k) := by
  intro h; have h0 := h.tendsto_atTop_zero; norm_num at h0

/-- Hypothesis-sharpness witness for `Real.Gamma_half_pos`: at $m = 0$, $\Gamma(0 / 2) = 0$ fails
to be strictly positive. -/
theorem not_pos_Gamma_zero_div_two : ¬ 0 < Real.Gamma (((0 : ℕ) : ℝ) / 2) := by
  simp [Real.Gamma_zero]

end Real
