module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Euler's Logarithmic Sinc Series and Cotangent Monotonicity

This module establishes Euler's Dirichlet-series expansion of `1 / x - π * cot (π * x)` in terms
of even Riemann zeta values, integrates it termwise to obtain the Maclaurin expansion of
`-Real.log (Real.sinc x)` on `(-π, π)` and the asymptotic expansion of
`s * Real.log (π / (s * Real.sin (π / s)))` on `(1, ∞)`, establishes positivity, strict
monotonicity, and convexity of `s ↦ s * Real.log (π / (s * Real.sin (π / s)))` on `(1, ∞)` via the
cotangent helper `x ↦ x * (Real.cos x / Real.sin x) + Real.log (x / Real.sin x)` on `(0, π)`,
and provides explicit evaluations and domain-sharpness witnesses.

## Main declarations

* `Real.hasSum_zeta_even_re`, `Real.hasSum_inv_nat_add_one_pow_zeta_even_re`,
  `Real.zeta_even_re_pos`, `Real.one_lt_zeta_even_re`, `Real.zeta_even_re_le_zeta_two`:
  real Dirichlet series representation, positivity, and upper bound for
  `(riemannZeta (2 * (k + 1 : ℕ))).re`.
* `Real.hasSum_inv_sub_mul_cot`: Euler's series expansion
  `∑' k, 2 * (riemannZeta (2 * (k + 1 : ℕ))).re * x ^ (2 * k + 1) =`
  `1 / x - π * (cos (π * x) / sin (π * x))` for `x ≠ 0` and `|x| < 1`.
* `Real.hasSum_neg_log_sinc`: logarithmic sinc expansion
  `∑' k, (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) * (x / π) ^ (2 * (k + 1)) =`
  `-Real.log (Real.sinc x)` for `|x| < π`.
* `Real.hasSum_mul_log_pi_div_mul_sin`: rescaled series for
  `s * Real.log (π / (s * Real.sin (π / s)))` on `1 < s`.
* `Real.hasDerivAt_mul_cot_add_log_div_sin`, `Real.one_div_sub_div_sin_sq_neg`,
  `Real.strictAntiOn_mul_cot_add_log_div_sin`, `Real.tendsto_mul_cot_add_log_div_sin_nhdsGT_zero`,
  `Real.mul_cot_add_log_div_sin_lt_one`: derivative, strict antitonicity on `(0, π)`,
  right-hand limit `1` at `0⁺`, and strict upper bound `< 1` for
  `x ↦ x * (Real.cos x / Real.sin x) + Real.log (x / Real.sin x)`.
* `Real.mul_log_pi_div_mul_sin_pos`, `Real.hasDerivAt_mul_log_pi_div_mul_sin`,
  `Real.strictAntiOn_mul_log_pi_div_mul_sin`, `Real.strictConvexOn_mul_log_pi_div_mul_sin`,
  `Real.convexOn_mul_log_pi_div_mul_sin`: positivity, derivative, strict antitonicity, and strict
  convexity of `s ↦ s * Real.log (π / (s * Real.sin (π / s)))` on `Set.Ioi (1 : ℝ)`.
* `Real.mul_log_pi_div_mul_sin_two`, `Real.two_mul_log_pi_div_two_pos`,
  `Real.hasSum_mul_log_pi_div_mul_sin_two`, `Real.hasSum_inv_sub_mul_cot_one_half`,
  `Real.hasSum_neg_log_sinc_pi_div_two`, `Real.not_summable_neg_log_sinc_pi`,
  `Real.mul_cot_add_log_div_sin_pi_div_two`:
  concrete special values and boundary-sharpness witnesses.

## References

* Francesco Cellarosi, *Density of large holes among power-free lattice points*,
  arXiv:2609.25457 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Even Riemann zeta values and cotangent power series -/

private lemma summable_inv_nat_add_one_pow {m : ℕ} (hm : 1 < m) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ m)⁻¹) := by
  have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ m)⁻¹) := by
    simpa [one_div] using summable_one_div_nat_pow.mpr hm
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ m)⁻¹) 1).mpr h0

/-- Real Dirichlet series formula for `(riemannZeta (2 * (k + 1 : ℕ))).re`. -/
theorem hasSum_zeta_even_re (k : ℕ) :
    (riemannZeta (2 * (k + 1 : ℕ))).re = ∑' n : ℕ, ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ := by
  have hre : 1 < ((2 * ((k + 1 : ℕ) : ℂ)) : ℂ).re := by
    norm_cast
    omega
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹) :=
    summable_inv_nat_add_one_pow (by omega)
  have hmap :
      ((∑' n : ℕ, ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ : ℝ) : ℂ) =
        ∑' n : ℕ, ((((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ : ℝ) : ℂ) :=
    Complex.ofRealCLM.map_tsum hsum
  have hofReal :
      (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (2 * ((k + 1 : ℕ) : ℂ))) =
        ((∑' n : ℕ, ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ : ℝ) : ℂ) := by
    rw [hmap]
    refine tsum_congr fun n ↦ ?_
    have hexp : (2 * ((k + 1 : ℕ) : ℂ)) = ((2 * (k + 1) : ℕ) : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_natCast, one_div]
    push_cast
    rfl
  rw [hzeta, hofReal, Complex.ofReal_re]

/-- `HasSum` version of the Dirichlet series for `(riemannZeta (2 * (k + 1 : ℕ))).re`. -/
theorem hasSum_inv_nat_add_one_pow_zeta_even_re (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹)
      (riemannZeta (2 * (k + 1 : ℕ))).re := by
  rw [hasSum_zeta_even_re k]
  exact (summable_inv_nat_add_one_pow (by omega : 1 < 2 * (k + 1))).hasSum

/-- Every even positive integer value `(riemannZeta (2 * (k + 1 : ℕ))).re` exceeds `1`. -/
theorem one_lt_zeta_even_re (k : ℕ) : 1 < (riemannZeta (2 * (k + 1 : ℕ))).re := by
  have hs := hasSum_inv_nat_add_one_pow_zeta_even_re k
  have h01 : (1 : ℝ) + ((2 : ℝ) ^ (2 * (k + 1)))⁻¹ ≤ (riemannZeta (2 * (k + 1 : ℕ))).re := by
    have hsum := hs.summable.sum_le_tsum (Finset.range 2) (fun n _ ↦ by positivity)
    rw [hs.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simpa [Nat.cast_zero, zero_add, one_pow, inv_one, Nat.cast_one, one_add_one_eq_two] using hsum
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (2 * (k + 1)))⁻¹ := by positivity
  linarith

/-- Every even positive integer value `(riemannZeta (2 * (k + 1 : ℕ))).re` is positive. -/
theorem zeta_even_re_pos (k : ℕ) : 0 < (riemannZeta (2 * (k + 1 : ℕ))).re :=
  zero_lt_one.trans (one_lt_zeta_even_re k)

/-- Monotonicity bound `(riemannZeta (2 * (k + 1 : ℕ))).re ≤ (riemannZeta 2).re` for all `k`. -/
theorem zeta_even_re_le_zeta_two (k : ℕ) :
    (riemannZeta (2 * (k + 1 : ℕ))).re ≤ (riemannZeta 2).re := by
  have h2 : (riemannZeta 2).re = ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := by
    simpa using hasSum_zeta_even_re 0
  rw [hasSum_zeta_even_re k, h2]
  refine (summable_inv_nat_add_one_pow (by omega : 1 < 2 * (k + 1))).tsum_le_tsum (fun n ↦ ?_)
    (summable_inv_nat_add_one_pow one_lt_two)
  refine inv_anti₀ (by positivity) ?_
  have hn : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact pow_le_pow_right₀ hn (by omega : 2 ≤ 2 * (k + 1))

private lemma ofReal_mem_integerComplement {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    (x : ℂ) ∈ Complex.integerComplement := by
  rintro ⟨m, hm⟩
  have hxm : (m : ℝ) = x := by
    have hre := congrArg Complex.re hm
    simpa using hre
  have hmabs : |(m : ℝ)| < 1 := hxm ▸ hx1
  have hm_int : |m| < 1 := by exact_mod_cast hmabs
  have hm0 : m = 0 := Int.abs_lt_one_iff.mp hm_int
  exact hx0 (by rw [← hxm, hm0, Int.cast_zero])

private lemma inv_sub_mul_cot_eq_tsum {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    Summable (fun n : ℕ ↦ 2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2)) ∧
      1 / x - π * (cos (π * x) / sin (π * x)) =
        ∑' n : ℕ, 2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2) := by
  have hx_sq_lt : x ^ 2 < 1 := by
    have habs : |x| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hx1 (abs_nonneg x) two_ne_zero
    simpa [sq_abs] using habs
  have hden_pos : ∀ n : ℕ, 0 < (n + 1 : ℝ) ^ 2 - x ^ 2 := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    linarith
  have hsumm : Summable (fun n : ℕ ↦ 2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2)) := by
    refine .of_norm_bounded ((summable_inv_nat_add_one_pow one_lt_two).mul_left
      (2 * |x| / (1 - x ^ 2))) fun n ↦ ?_
    have hlow : (n + 1 : ℝ) ^ 2 * (1 - x ^ 2) ≤ (n + 1 : ℝ) ^ 2 - x ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      nlinarith [sq_nonneg x]
    have hlow_pos : 0 < (n + 1 : ℝ) ^ 2 * (1 - x ^ 2) := by
      positivity [sub_pos.mpr hx_sq_lt]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_of_pos (hden_pos n)]
    calc
      2 * |x| / ((n + 1 : ℝ) ^ 2 - x ^ 2)
          ≤ 2 * |x| / ((n + 1 : ℝ) ^ 2 * (1 - x ^ 2)) := by
            gcongr
      _ = 2 * |x| / (1 - x ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
            field_simp [(by positivity : (n + 1 : ℝ) ≠ 0), (sub_pos.mpr hx_sq_lt).ne']
  have hcot := cot_series_rep' (ofReal_mem_integerComplement hx0 hx1)
  have hcot_neg : 1 / (x : ℂ) - (π : ℂ) * Complex.cot (π * (x : ℂ)) =
      ∑' n : ℕ, -(1 / ((x : ℂ) - (n + 1)) + 1 / ((x : ℂ) + (n + 1))) := by
    rw [tsum_neg, ← hcot]
    ring
  have hLHS : 1 / (x : ℂ) - (π : ℂ) * Complex.cot (π * (x : ℂ)) =
      ((1 / x - π * (cos (π * x) / sin (π * x)) : ℝ) : ℂ) := by
    rw [Complex.cot_eq_cos_div_sin, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    rfl
  have hmap :
      ((∑' n : ℕ, 2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2) : ℝ) : ℂ) =
        ∑' n : ℕ, ((2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.map_tsum hsumm
  have hRHS :
      (∑' n : ℕ, -(1 / ((x : ℂ) - (n + 1)) + 1 / ((x : ℂ) + (n + 1)))) =
        ((∑' n : ℕ, 2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2) : ℝ) : ℂ) := by
    rw [hmap]
    refine tsum_congr fun n ↦ ?_
    have hm1 : (x : ℝ) - (n + 1) ≠ 0 := by
      intro h
      have hlt : |x| < n + 1 := hx1.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [abs_lt.mp hlt]
    have hm2 : (x : ℝ) + (n + 1) ≠ 0 := by
      intro h
      have hlt : |x| < n + 1 := hx1.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [abs_lt.mp hlt]
    have hden : (n + 1 : ℝ) ^ 2 - x ^ 2 ≠ 0 := (hden_pos n).ne'
    have hreal : -(1 / (x - (n + 1 : ℝ)) + 1 / (x + (n + 1 : ℝ))) =
        2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2) := by
      field_simp [hm1, hm2, hden]
      ring
    exact_mod_cast hreal
  rw [hLHS, hRHS, Complex.ofReal_inj] at hcot_neg
  exact ⟨hsumm, hcot_neg⟩

private lemma hasSum_two_mul_div_sub_sq {y : ℝ} (hy : |y| < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ 2 * ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ * y ^ (2 * k + 1))
      (2 * y / ((n + 1 : ℝ) ^ 2 - y ^ 2)) := by
  have hy_sq : y ^ 2 < 1 := by
    have habs : |y| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hy (abs_nonneg y) two_ne_zero
    simpa [sq_abs] using habs
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hden : (n + 1 : ℝ) ^ 2 - y ^ 2 ≠ 0 := by linarith
  have hr_nn : 0 ≤ (y / (n + 1 : ℝ)) ^ 2 := sq_nonneg _
  have hr_lt : (y / (n + 1 : ℝ)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (2 * y / (n + 1 : ℝ) ^ 2)
  convert hgeom using 1
  · ext k
    simp only [div_pow, ← pow_mul]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_add y (2 * k) 1, pow_one]
    field_simp [hn_ne]
  · field_simp [hn_ne, hden]

/-- Euler's cotangent series expansion: for `x ≠ 0` and `|x| < 1`,
`∑' k, 2 * (riemannZeta (2 * (k + 1 : ℕ))).re * x ^ (2 * k + 1) =`
`1 / x - π * (cos (π * x) / sin (π * x))`. -/
theorem hasSum_inv_sub_mul_cot {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    HasSum (fun k : ℕ ↦ 2 * (riemannZeta (2 * (k + 1 : ℕ))).re * x ^ (2 * k + 1))
      (1 / x - π * (cos (π * x) / sin (π * x))) := by
  let a : ℕ → ℕ → ℝ := fun n k ↦ 2 * ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ * x ^ (2 * k + 1)
  let b : ℕ → ℕ → ℝ := fun n k ↦ 2 * ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ * |x| ^ (2 * k + 1)
  have hrow_a : ∀ n : ℕ, HasSum (a n) (2 * x / ((n + 1 : ℝ) ^ 2 - x ^ 2)) :=
    hasSum_two_mul_div_sub_sq hx1
  have hrow_b : ∀ n : ℕ, HasSum (b n) (2 * |x| / ((n + 1 : ℝ) ^ 2 - |x| ^ 2)) :=
    hasSum_two_mul_div_sub_sq (by simpa using hx1)
  have hb_nonneg : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry b p := fun ⟨n, k⟩ ↦ by
    dsimp [b]
    positivity
  have hb_outer : Summable (fun n : ℕ ↦ ∑' k : ℕ, b n k) := by
    have h := (inv_sub_mul_cot_eq_tsum (abs_pos.mpr hx0).ne' (by simpa using hx1)).1
    refine h.congr fun n ↦ ?_
    rw [(hrow_b n).tsum_eq, sq_abs]
  have hb_prod : Summable (Function.uncurry b) :=
    (summable_prod_of_nonneg hb_nonneg).mpr ⟨fun n ↦ (hrow_b n).summable, hb_outer⟩
  have ha_prod : Summable (Function.uncurry a) := by
    refine hb_prod.of_norm_bounded fun ⟨n, k⟩ ↦ ?_
    simp only [Function.uncurry_apply_pair, a, b, Real.norm_eq_abs, abs_mul, abs_two, abs_inv,
      abs_pow]
    have h1 : |(n + 1 : ℝ)| = n + 1 := abs_of_pos (by positivity)
    rw [h1]
  have hcomm : ∑' k : ℕ, ∑' n : ℕ, a n k = ∑' n : ℕ, ∑' k : ℕ, a n k :=
    ha_prod.tsum_comm' ha_prod.prod_factor ha_prod.prod_symm.prod_factor
  have hcol : ∀ k : ℕ, ∑' n : ℕ, a n k =
      2 * (riemannZeta (2 * (k + 1 : ℕ))).re * x ^ (2 * k + 1) := by
    intro k
    have hrew : (fun n : ℕ ↦ a n k) = fun n : ℕ ↦
        ((n + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ * (2 * x ^ (2 * k + 1)) := by
      ext n
      simp [a]
      ring
    rw [hrew, tsum_mul_right, ← hasSum_zeta_even_re k]
    ring
  have hsum_k :
      Summable (fun k : ℕ ↦ 2 * (riemannZeta (2 * (k + 1 : ℕ))).re * x ^ (2 * k + 1)) := by
    have hswap : Summable (fun k : ℕ ↦ ∑' n : ℕ, a n k) := by
      simpa only [Function.uncurry, Prod.swap_prod_mk] using ha_prod.prod_symm.prod
    exact hswap.congr hcol
  have hval : ∑' k : ℕ, 2 * (riemannZeta (2 * (k + 1 : ℕ))).re * x ^ (2 * k + 1) =
      1 / x - π * (cos (π * x) / sin (π * x)) := by
    simp_rw [← hcol]
    rw [hcomm, (inv_sub_mul_cot_eq_tsum hx0 hx1).2]
    refine tsum_congr fun n ↦ (hrow_a n).tsum_eq
  rw [← hval]
  exact hsum_k.hasSum

/-! ### Euler's logarithmic sinc series -/

private lemma hasDerivAt_log_sinc_mul_pi {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    HasDerivAt (fun w : ℝ ↦ log (sinc (π * w))) (π * (cos (π * z) / sin (π * z)) - 1 / z) z := by
  have hpz₀ : 0 < π * z := mul_pos pi_pos hz₀
  have hpzπ : π * z < π := mul_lt_of_lt_one_right pi_pos hz₁
  have hsin_pos : 0 < sin (π * z) := sin_pos_of_pos_of_lt_pi hpz₀ hpzπ
  have heq : (fun w : ℝ ↦ log (sinc (π * w))) =ᶠ[𝓝 z] fun w : ℝ ↦ log (sin (π * w) / (π * w)) := by
    filter_upwards [eventually_ne_nhds hz₀.ne'] with w hw
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hw)]
  have harg : HasDerivAt (fun w : ℝ ↦ sin (π * w) / (π * w))
      ((cos (π * z) * π * (π * z) - sin (π * z) * π) / (π * z) ^ 2) z := by
    have hnum : HasDerivAt (fun w : ℝ ↦ sin (π * w)) (cos (π * z) * π) z := by
      simpa [mul_comm] using ((hasDerivAt_id' z).const_mul π).sin
    have hden : HasDerivAt (fun w : ℝ ↦ π * w) π z := by
      simpa using (hasDerivAt_id' z).const_mul π
    exact hnum.div hden hpz₀.ne'
  have hlog := harg.log (div_pos hsin_pos hpz₀).ne'
  refine (hlog.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [pi_ne_zero, hz₀.ne', hsin_pos.ne']

private lemma hasSum_neg_log_sinc_of_pos {x : ℝ} (hx₀ : 0 < x) (hxπ : x < π) :
    HasSum
      (fun k : ℕ ↦ (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) * (x / π) ^ (2 * (k + 1)))
      (-log (sinc x)) := by
  set t : ℝ := x / π
  have ht₀ : 0 < t := div_pos hx₀ pi_pos
  have ht₁ : t < 1 := (div_lt_one pi_pos).mpr hxπ
  set r : ℝ := (t + 1) / 2
  have htr : t < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hr₀ : 0 < r := ht₀.trans htr
  let g : ℕ → ℝ → ℝ := fun k w ↦
    (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) * w ^ (2 * (k + 1))
  let g' : ℕ → ℝ → ℝ := fun k w ↦
    2 * (riemannZeta (2 * (k + 1 : ℕ))).re * w ^ (2 * k + 1)
  let u : ℕ → ℝ := fun k ↦ 2 * (riemannZeta 2).re * r ^ (2 * k + 1)
  have hu : Summable u := by
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hgeom := (summable_geometric_of_lt_one hr2_nn hr2_lt).mul_left (2 * (riemannZeta 2).re * r)
    refine hgeom.congr fun k ↦ ?_
    simp only [u, ← pow_mul]
    rw [pow_add, pow_one]
    ring
  have hg_deriv : ∀ k : ℕ, ∀ w ∈ Set.Ioo (-r) r, HasDerivAt (g k) (g' k w) w := by
    intro k w _
    have hp := (hasDerivAt_pow (2 * (k + 1)) w).const_mul
      ((riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ))
    refine hp.congr_deriv ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hcoeff : ((2 * (k + 1) : ℕ) : ℝ) / (k + 1 : ℝ) = 2 := by
      push_cast
      field_simp [hk1]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    calc
      (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) *
          (((2 * (k + 1) : ℕ) : ℝ) * w ^ (2 * k + 1))
          = (riemannZeta (2 * (k + 1 : ℕ))).re *
              (((2 * (k + 1) : ℕ) : ℝ) / (k + 1 : ℝ)) * w ^ (2 * k + 1) := by ring
      _ = g' k w := by rw [hcoeff]; dsimp [g']; ring
  have hg'_bound : ∀ k : ℕ, ∀ w ∈ Set.Ioo (-r) r, ‖g' k w‖ ≤ u k := by
    intro k w hw
    have hw_abs : |w| ≤ r := (abs_lt.mpr hw).le
    have hzeta_nn : 0 ≤ (riemannZeta (2 * (k + 1 : ℕ))).re := (zeta_even_re_pos k).le
    have hzeta_le : (riemannZeta (2 * (k + 1 : ℕ))).re ≤ (riemannZeta 2).re :=
      zeta_even_re_le_zeta_two k
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_two, abs_of_nonneg hzeta_nn, abs_pow]
    have hpow : |w| ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_left₀ (abs_nonneg w) hw_abs _
    nlinarith [pow_nonneg (abs_nonneg w) (2 * k + 1)]
  have hg0 : Summable (fun k ↦ g k 0) := by
    simp [g]
  have hF_deriv : ∀ w ∈ Set.Ioo (-r) r, HasDerivAt (fun z ↦ ∑' k, g k z) (∑' k, g' k w) w :=
    fun w hw ↦ hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound (by constructor <;> linarith) hg0 hw
  have ht_summ : Summable (fun k ↦ g k t) :=
    summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound (by constructor <;> linarith) hg0 ⟨by linarith, htr⟩
  let H : ℝ → ℝ := fun z ↦ (∑' k, g k z) + log (sinc (π * z))
  have hH_cont : ContinuousOn H (Set.Icc 0 t) := by
    intro z hz
    have hz_Ioo : z ∈ Set.Ioo (-r) r := ⟨by linarith [hz.1], hz.2.trans_lt htr⟩
    have hF_cont : ContinuousAt (fun w ↦ ∑' k, g k w) z := (hF_deriv z hz_Ioo).continuousAt
    have hsinc_pos : 0 < sinc (π * z) := by
      refine sinc_pos ?_
      rw [abs_of_nonneg (mul_nonneg pi_pos.le hz.1)]
      calc
        π * z ≤ π * t := mul_le_mul_of_nonneg_left hz.2 pi_pos.le
        _ = x := by simp [t, mul_div_cancel₀ _ pi_ne_zero]
        _ < π := hxπ
    have hlog_cont : ContinuousAt (fun w ↦ log (sinc (π * w))) z :=
      ContinuousAt.log
        (continuous_sinc.continuousAt.comp (continuous_const.mul continuous_id).continuousAt)
        hsinc_pos.ne'
    exact (hF_cont.add hlog_cont).continuousWithinAt
  have hH_deriv : ∀ z ∈ Set.Ioo 0 t, HasDerivAt H 0 z := by
    intro z hz
    have hz_Ioo : z ∈ Set.Ioo (-r) r := ⟨by linarith [hz.1], hz.2.trans htr⟩
    have hz₁ : z < 1 := hz.2.trans ht₁
    have hcot := hasSum_inv_sub_mul_cot hz.1.ne' (by rw [abs_of_pos hz.1]; exact hz₁)
    have h1 := hF_deriv z hz_Ioo
    rw [hcot.tsum_eq] at h1
    have h2 := hasDerivAt_log_sinc_mul_pi hz.1 hz₁
    convert h1.add h2 using 1
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) ht₀ hH_cont hH_deriv
  have hH_zero : H 0 = 0 := by
    simp [H, g]
  have hHt : H t = 0 := by
    have hsub : H t - H 0 = 0 := by
      have ht_ne : t - 0 ≠ 0 := sub_ne_zero.mpr ht₀.ne'
      exact (div_eq_zero_iff.mp hc.symm).resolve_right ht_ne
    linarith
  have hsum_eq : ∑' k, g k t = -log (sinc x) := by
    have hpt : π * t = x := mul_div_cancel₀ x pi_ne_zero
    have heq : ∑' k, g k t + log (sinc x) = 0 := by simpa [H, hpt] using hHt
    linarith
  rw [← hsum_eq]
  exact ht_summ.hasSum

/-- Euler's logarithmic sinc power series: for `|x| < π`,
`∑' k, (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) * (x / π) ^ (2 * (k + 1)) =`
`-Real.log (Real.sinc x)`. -/
theorem hasSum_neg_log_sinc {x : ℝ} (hx : |x| < π) :
    HasSum
      (fun k : ℕ ↦ (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) * (x / π) ^ (2 * (k + 1)))
      (-log (sinc x)) := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hpos : 0 < -x := neg_pos.mpr hx0
    have hlt : -x < π := (abs_lt.mp hx).1 |> fun h ↦ by linarith
    have hs := hasSum_neg_log_sinc_of_pos hpos hlt
    rw [sinc_neg] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [neg_div, Even.neg_pow (even_two.mul_right _)]
  · simp [hasSum_zero]
  · exact hasSum_neg_log_sinc_of_pos hx0 (abs_lt.mp hx).2

/-- Rescaled logarithmic sinc series on `(1, ∞)`: for `1 < s`,
`∑' k, (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) * s ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)) =`
`s * Real.log (π / (s * Real.sin (π / s)))`. -/
theorem hasSum_mul_log_pi_div_mul_sin {s : ℝ} (hs : 1 < s) :
    HasSum
      (fun k : ℕ ↦ (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) *
        s ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)))
      (s * log (π / (s * sin (π / s)))) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hpi_s_pos : 0 < π / s := div_pos pi_pos hs0
  have hpi_s_lt : π / s < π := div_lt_self pi_pos hs
  have habs : |π / s| < π := by
    rw [abs_of_pos hpi_s_pos]
    exact hpi_s_lt
  have hsinc := (hasSum_neg_log_sinc habs).mul_left s
  have hsin_pos : 0 < sin (π / s) := sin_pos_of_pos_of_lt_pi hpi_s_pos hpi_s_lt
  have hrhs : s * (-log (sinc (π / s))) = s * log (π / (s * sin (π / s))) := by
    rw [sinc_of_ne_zero hpi_s_pos.ne', ← log_inv, inv_div]
    congr 2
    field_simp [hs0.ne', hsin_pos.ne']
  rw [hrhs] at hsinc
  refine hsinc.congr_fun fun k ↦ ?_
  have hdiv : (π / s) / π = s⁻¹ := by field_simp [pi_ne_zero, hs0.ne']
  have hexp : (1 - 2 * ((k + 1 : ℕ) : ℤ)) = (1 : ℤ) + -(2 * (k + 1) : ℤ) := by
    push_cast
    ring
  have hcast : ((2 * (k + 1) : ℕ) : ℤ) = (2 * (k + 1) : ℤ) := by
    push_cast
    rfl
  rw [hdiv, inv_pow, ← zpow_natCast, hcast, ← zpow_neg, hexp, zpow_add₀ hs0.ne', zpow_one]
  ring

/-! ### Cotangent monotonicity helper on `(0, π)` -/

/-- Derivative of `x ↦ x * (cos x / sin x) + log (x / sin x)` on `(0, π)`. -/
theorem hasDerivAt_mul_cot_add_log_div_sin {x : ℝ} (hx₀ : 0 < x) (hxπ : x < π) :
    HasDerivAt (fun t : ℝ ↦ t * (cos t / sin t) + log (t / sin t)) (1 / x - x / sin x ^ 2) x := by
  have hsin_pos : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ hxπ
  have hsin_ne : sin x ≠ 0 := hsin_pos.ne'
  have hcot : HasDerivAt (fun t : ℝ ↦ cos t / sin t) (-1 / sin x ^ 2) x := by
    have hd := (hasDerivAt_cos x).div (hasDerivAt_sin x) hsin_ne
    refine hd.congr_deriv ?_
    have htrig := sin_sq_add_cos_sq x
    field_simp [hsin_ne]
    nlinarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (cos t / sin t))
      (1 * (cos x / sin x) + x * (-1 / sin x ^ 2)) x :=
    (hasDerivAt_id' x).mul hcot
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / sin t) ((1 * sin x - x * cos x) / sin x ^ 2) x :=
    (hasDerivAt_id' x).div (hasDerivAt_sin x) hsin_ne
  have h2 : HasDerivAt (fun t : ℝ ↦ log (t / sin t))
      (((1 * sin x - x * cos x) / sin x ^ 2) / (x / sin x)) x :=
    hdiv.log (div_pos hx₀ hsin_pos).ne'
  refine (h1.add h2).congr_deriv ?_
  field_simp [hx₀.ne', hsin_ne]
  ring

/-- Strictly negative derivative sign `1 / x - x / sin x ^ 2 < 0` on `(0, π)`. -/
theorem one_div_sub_div_sin_sq_neg {x : ℝ} (hx₀ : 0 < x) (hxπ : x < π) :
    1 / x - x / sin x ^ 2 < 0 := by
  have hsin_pos : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ hxπ
  have hsin_lt : sin x < x := sin_lt hx₀
  have hsq : sin x ^ 2 < x ^ 2 := by nlinarith
  rw [sub_lt_zero, div_lt_div_iff₀ hx₀ (sq_pos_of_pos hsin_pos)]
  linarith

/-- Strict antitonicity of `x ↦ x * (cos x / sin x) + log (x / sin x)` on `(0, π)`. -/
theorem strictAntiOn_mul_cot_add_log_div_sin :
    StrictAntiOn (fun x : ℝ ↦ x * (cos x / sin x) + log (x / sin x)) (Set.Ioo 0 π) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 π) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hasDerivAt_mul_cot_add_log_div_sin hx.1 hx.2).continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hx
    rw [(hasDerivAt_mul_cot_add_log_div_sin hx.1 hx.2).deriv]
    exact one_div_sub_div_sin_sq_neg hx.1 hx.2

/-- Right-hand limit `1` of `x ↦ x * (cos x / sin x) + log (x / sin x)` at `0⁺`. -/
theorem tendsto_mul_cot_add_log_div_sin_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * (cos x / sin x) + log (x / sin x)) (𝓝[>] 0) (𝓝 1) := by
  have hsinc_inv : Tendsto (fun x : ℝ ↦ (sinc x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h := (continuous_sinc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).inv₀ (by simp : sinc 0 ≠ 0)
    simpa only [sinc_zero, inv_one] using h
  have hcos : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    have h := (continuous_cos.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [cos_zero] using h
  have hlog : Tendsto (fun x : ℝ ↦ log (sinc x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).tendsto.comp hsinc_inv
    simpa only [Function.comp_def, log_one] using h
  have hlim : Tendsto (fun x : ℝ ↦ cos x * (sinc x)⁻¹ + log (sinc x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hcos.mul hsinc_inv).add hlog
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx₀ : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
  rw [sinc_of_ne_zero hx₀, inv_div]
  ring

/-- Strict upper bound `x * (cos x / sin x) + log (x / sin x) < 1` for `0 < x < π`. -/
theorem mul_cot_add_log_div_sin_lt_one {x : ℝ} (hx₀ : 0 < x) (hxπ : x < π) :
    x * (cos x / sin x) + log (x / sin x) < 1 := by
  have hhalf_mem : x / 2 ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
  have hlt : x * (cos x / sin x) + log (x / sin x) <
      (x / 2) * (cos (x / 2) / sin (x / 2)) + log ((x / 2) / sin (x / 2)) :=
    strictAntiOn_mul_cot_add_log_div_sin hhalf_mem ⟨hx₀, hxπ⟩ (by linarith)
  have hle : (x / 2) * (cos (x / 2) / sin (x / 2)) + log ((x / 2) / sin (x / 2)) ≤ 1 := by
    refine ge_of_tendsto tendsto_mul_cot_add_log_div_sin_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x / 2)] with t ht
    exact strictAntiOn_mul_cot_add_log_div_sin.antitoneOn
      ⟨ht.1, ht.2.trans (by linarith)⟩ hhalf_mem ht.2.le
  exact hlt.trans_le hle

/-! ### Positivity, monotonicity, and convexity of `s ↦ s * log (π / (s * sin (π / s)))` -/

/-- Strict positivity `0 < s * log (π / (s * sin (π / s)))` for `1 < s`. -/
theorem mul_log_pi_div_mul_sin_pos {s : ℝ} (hs : 1 < s) :
    0 < s * log (π / (s * sin (π / s))) := by
  have hs₀ : 0 < s := zero_lt_one.trans hs
  have hpi_s_pos : 0 < π / s := div_pos pi_pos hs₀
  have hpi_s_lt : π / s < π := div_lt_self pi_pos hs
  have hsin_pos : 0 < sin (π / s) := sin_pos_of_pos_of_lt_pi hpi_s_pos hpi_s_lt
  have hsin_lt : sin (π / s) < π / s := sin_lt hpi_s_pos
  have hmul_pos : 0 < s * sin (π / s) := mul_pos hs₀ hsin_pos
  have hmul_lt : s * sin (π / s) < π := (lt_div_iff₀' hs₀).mp hsin_lt
  have hratio : 1 < π / (s * sin (π / s)) := (one_lt_div hmul_pos).mpr hmul_lt
  exact mul_pos hs₀ (log_pos hratio)

/-- Derivative of `s ↦ s * log (π / (s * sin (π / s)))` on `(1, ∞)`. -/
theorem hasDerivAt_mul_log_pi_div_mul_sin {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t : ℝ ↦ t * log (π / (t * sin (π / t))))
      ((π / s) * (cos (π / s) / sin (π / s)) + log ((π / s) / sin (π / s)) - 1) s := by
  have hs₀ : 0 < s := zero_lt_one.trans hs
  have hpi_s_pos : 0 < π / s := div_pos pi_pos hs₀
  have hpi_s_lt : π / s < π := div_lt_self pi_pos hs
  have hsin_pos : 0 < sin (π / s) := sin_pos_of_pos_of_lt_pi hpi_s_pos hpi_s_lt
  have harg : HasDerivAt (fun t : ℝ ↦ π / t) (-π / s ^ 2) s := by
    have hd := (hasDerivAt_const s π).div (hasDerivAt_id' s) hs₀.ne'
    refine hd.congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun t : ℝ ↦ sin (π / t)) (cos (π / s) * (-π / s ^ 2)) s :=
    harg.sin
  have hmul : HasDerivAt (fun t : ℝ ↦ t * sin (π / t))
      (1 * sin (π / s) + s * (cos (π / s) * (-π / s ^ 2))) s :=
    (hasDerivAt_id' s).mul hsin
  have hmul_ne : s * sin (π / s) ≠ 0 := (mul_pos hs₀ hsin_pos).ne'
  have hquot : HasDerivAt (fun t : ℝ ↦ π / (t * sin (π / t)))
      ((0 * (s * sin (π / s)) - π * (1 * sin (π / s) + s * (cos (π / s) * (-π / s ^ 2)))) /
        (s * sin (π / s)) ^ 2) s :=
    (hasDerivAt_const s π).div hmul hmul_ne
  have hlog := hquot.log (div_pos pi_pos (mul_pos hs₀ hsin_pos)).ne'
  have hprod := (hasDerivAt_id' s).mul hlog
  refine hprod.congr_deriv ?_
  have hrw : π / (s * sin (π / s)) = (π / s) / sin (π / s) := by ring
  rw [hrw]
  field_simp [hs₀.ne', pi_ne_zero, hsin_pos.ne']
  ring

/-- Strict antitonicity of `s ↦ s * log (π / (s * sin (π / s)))` on `Set.Ioi (1 : ℝ)`. -/
theorem strictAntiOn_mul_log_pi_div_mul_sin :
    StrictAntiOn (fun s : ℝ ↦ s * log (π / (s * sin (π / s)))) (Set.Ioi (1 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ)) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · exact (hasDerivAt_mul_log_pi_div_mul_sin hs).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hs
    rw [(hasDerivAt_mul_log_pi_div_mul_sin hs).deriv, sub_lt_zero]
    have hs₀ : 0 < s := zero_lt_one.trans hs
    exact mul_cot_add_log_div_sin_lt_one (div_pos pi_pos hs₀) (div_lt_self pi_pos hs)

/-- Strict convexity of `s ↦ s * log (π / (s * sin (π / s)))` on `Set.Ioi (1 : ℝ)`. -/
theorem strictConvexOn_mul_log_pi_div_mul_sin :
    StrictConvexOn ℝ (Set.Ioi (1 : ℝ)) (fun s : ℝ ↦ s * log (π / (s * sin (π / s)))) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (1 : ℝ)) (fun s hs ↦ ?_) ?_
  · exact (hasDerivAt_mul_log_pi_div_mul_sin hs).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    rw [(hasDerivAt_mul_log_pi_div_mul_sin hs₁).deriv,
      (hasDerivAt_mul_log_pi_div_mul_sin hs₂).deriv]
    have hs₁₀ : 0 < s₁ := zero_lt_one.trans hs₁
    have hs₂₀ : 0 < s₂ := zero_lt_one.trans hs₂
    have hm1 : π / s₁ ∈ Set.Ioo 0 π := ⟨div_pos pi_pos hs₁₀, div_lt_self pi_pos hs₁⟩
    have hm2 : π / s₂ ∈ Set.Ioo 0 π := ⟨div_pos pi_pos hs₂₀, div_lt_self pi_pos hs₂⟩
    have hlt : π / s₂ < π / s₁ := div_lt_div_of_pos_left pi_pos hs₁₀ hs₁₂
    linarith [strictAntiOn_mul_cot_add_log_div_sin hm2 hm1 hlt]

/-- Convexity of `s ↦ s * log (π / (s * sin (π / s)))` on `Set.Ioi (1 : ℝ)`. -/
theorem convexOn_mul_log_pi_div_mul_sin :
    ConvexOn ℝ (Set.Ioi (1 : ℝ)) (fun s : ℝ ↦ s * log (π / (s * sin (π / s)))) :=
  strictConvexOn_mul_log_pi_div_mul_sin.convexOn

/-! ### Non-tautology evaluations and boundary-sharpness witnesses -/

/-- Exact evaluation at `s = 2`: `2 * log (π / (2 * sin (π / 2))) = 2 * log (π / 2)`. -/
theorem mul_log_pi_div_mul_sin_two :
    (2 : ℝ) * log (π / (2 * sin (π / 2))) = 2 * log (π / 2) := by
  rw [sin_pi_div_two, mul_one]

/-- Positivity witness at `s = 2`: `0 < 2 * log (π / 2)`. -/
theorem two_mul_log_pi_div_two_pos : 0 < (2 : ℝ) * log (π / 2) := by
  simpa [mul_log_pi_div_mul_sin_two] using mul_log_pi_div_mul_sin_pos one_lt_two

/-- Concrete Euler series evaluation at `s = 2` summing to `2 * log (π / 2)`. -/
theorem hasSum_mul_log_pi_div_mul_sin_two :
    HasSum
      (fun k : ℕ ↦ (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) *
        (2 : ℝ) ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)))
      (2 * log (π / 2)) := by
  simpa [mul_log_pi_div_mul_sin_two] using hasSum_mul_log_pi_div_mul_sin one_lt_two

/-- Half-integer Euler cotangent sum
`∑' k, 2 * (riemannZeta (2 * (k + 1 : ℕ))).re * (1 / 2) ^ (2 * k + 1) = 2`. -/
theorem hasSum_inv_sub_mul_cot_one_half :
    HasSum (fun k : ℕ ↦ 2 * (riemannZeta (2 * (k + 1 : ℕ))).re * (1 / 2 : ℝ) ^ (2 * k + 1)) 2 := by
  have h := hasSum_inv_sub_mul_cot (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show π * (1 / 2 : ℝ) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two, zero_div, mul_zero,
    sub_zero, show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
  exact h

/-- Half-period logarithmic sinc series evaluation:
`∑' k, (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) * (1 / 2) ^ (2 * (k + 1)) = log (π / 2)`. -/
theorem hasSum_neg_log_sinc_pi_div_two :
    HasSum
      (fun k : ℕ ↦ (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) *
        (1 / 2 : ℝ) ^ (2 * (k + 1)))
      (log (π / 2)) := by
  have habs : |π / 2| < π := by
    rw [abs_of_pos pi_div_two_pos]
    linarith [pi_pos]
  have h := hasSum_neg_log_sinc habs
  have hdiv : (π / 2) / π = 1 / 2 := by field_simp [pi_ne_zero]
  have hsinc : -log (sinc (π / 2)) = log (π / 2) := by
    rw [sinc_of_ne_zero pi_div_two_pos.ne', sin_pi_div_two, one_div_div, ← log_inv, inv_div]
  simpa [hdiv, hsinc] using h

/-- Domain-sharpness witness for `hasSum_neg_log_sinc` at `x = π`: the series diverges by
comparison with the harmonic series, so `|x| < π` cannot be relaxed to `|x| ≤ π`. -/
theorem not_summable_neg_log_sinc_pi :
    ¬ Summable
      (fun k : ℕ ↦ (riemannZeta (2 * (k + 1 : ℕ))).re / (k + 1 : ℝ) *
        (π / π) ^ (2 * (k + 1))) := by
  intro hs
  have hdiv : Summable (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) := by
    refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [div_self pi_ne_zero, one_pow, mul_one]
    gcongr
    exact (one_lt_zeta_even_re k).le
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp (by simpa using hdiv)
  exact not_summable_one_div_natCast hnat

/-- Concrete witness for `mul_cot_add_log_div_sin_lt_one` at `x = π / 2`: the helper evaluates to
`log (π / 2) < 1`. -/
theorem mul_cot_add_log_div_sin_pi_div_two :
    (π / 2) * (cos (π / 2) / sin (π / 2)) + log ((π / 2) / sin (π / 2)) = log (π / 2) ∧
      log (π / 2) < 1 := by
  refine ⟨by simp [cos_pi_div_two, sin_pi_div_two], ?_⟩
  simpa [cos_pi_div_two, sin_pi_div_two] using
    mul_cot_add_log_div_sin_lt_one pi_div_two_pos (by linarith [pi_pos])

end Real
