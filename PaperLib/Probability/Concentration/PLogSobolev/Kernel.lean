module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The `p`-Log-Sobolev Difference Kernel and Variational Transition Cost

This module develops the scalar difference kernel
`PaperLib.ProbabilityTheory.pLogSobolevKernel` (`H_p`), its homogenized bivariate form
`PaperLib.ProbabilityTheory.pLogSobolevBivar` (`K_p`), and the discrete Barthe–Roberto variational
transition cost `PaperLib.ProbabilityTheory.bartheRobertoAlpha` (`\alpha_{x, \rho}(k)`)
governing `p`-log-Sobolev energies of reversible Markov semigroups and birth–death chains for
`p ∈ (0, 2]`:

1. **Algebraic Hölder conjugate and univariate kernel `H_p`**:
   `PaperLib.ProbabilityTheory.holderConjReal` (`p' = p / (p - 1)`), its involution and
   reciprocal-sum laws, `PaperLib.ProbabilityTheory.pLogSobolevKernel`, and explicit first and
   second derivative formulas on `(0, ∞)`.
2. **Homogenized bivariate kernel `K_p`, clamping contraction, and exponential MVT bound**:
   `PaperLib.ProbabilityTheory.pLogSobolevBivar` (`K_p(a, b) = a H_p(b / a)`), contraction under
   two-sided clamping `max m (min M ·)`, and the uniform quadratic exponential bound on `[-M, M]`.
3. **Hyperbolic Taylor expansion and monotonicity in `p`**:
   `PaperLib.ProbabilityTheory.hasSum_pLogSobolevBivar`, symmetry, nonnegativity, diagonal zero
   rigidity, strict antitonicity of `p ↦ K_p(a, b)` on `(0, 2]`, and monotonicity of
   `p ↦ K_p(a, b) / (p p')` on `(1, 2]`.
4. **Convexity, lower bounds, and scaling inequalities of `H_p`**: strict convexity on `(0, ∞)`,
   monotonicity on `[1, ∞)`, perspective antitonicity of `x ↦ x H_p(1 + Δ / x)`, the logarithmic
   lower bound `(\log x)^2 ≤ H_p(x)`, the `x \log x` comparison on `(0, 1]`, multiplicative
   rescaling `H_p(x c)` on `(0, 2]`, and secant ratio bounds.
5. **Discrete Barthe–Roberto variational transition cost**:
   `PaperLib.ProbabilityTheory.BartheRobertoSeq`,
   `PaperLib.ProbabilityTheory.bartheRobertoAlpha`, harmonic Cauchy–Schwarz and final-jump lower
   bounds, strict positivity, and `[Nontrivial]` separation witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.holderConjReal`, `PaperLib.ProbabilityTheory.holderConjReal_def`,
  `PaperLib.ProbabilityTheory.holderConjReal_zero`,
  `PaperLib.ProbabilityTheory.holderConjReal_two`,
  `PaperLib.ProbabilityTheory.holderConjReal_involutive`,
  `PaperLib.ProbabilityTheory.holderConjReal_ne_zero`,
  `PaperLib.ProbabilityTheory.holderConjReal_ne_one`,
  `PaperLib.ProbabilityTheory.inv_add_inv_holderConjReal`,
  `PaperLib.ProbabilityTheory.mul_holderConjReal_eq`: algebraic Hölder conjugate `p / (p - 1)`.
* `PaperLib.ProbabilityTheory.pLogSobolevKernel`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_def`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_one`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_of_ne_one`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_two`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_apply_one`,
  `PaperLib.ProbabilityTheory.hasDerivAt_pLogSobolevKernel`,
  `PaperLib.ProbabilityTheory.deriv_pLogSobolevKernel_one_right`,
  `PaperLib.ProbabilityTheory.deriv_deriv_pLogSobolevKernel`,
  `PaperLib.ProbabilityTheory.deriv_pLogSobolevKernel_pos`: univariate kernel `H_p` and
  derivatives.
* `PaperLib.ProbabilityTheory.pLogSobolevBivar`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_def`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_one_eq`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_of_ne_one_eq`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_self`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_const_mul`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_clamp_le`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_exp_le`: bivariate kernel `K_p(a, b)`, clamping
  contraction, and exponential MVT bound.
* `PaperLib.ProbabilityTheory.hasSum_pLogSobolevBivar`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_comm`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_nonneg`,
  `PaperLib.ProbabilityTheory.pLogSobolevBivar_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.antitoneOn_pLogSobolevBivar`,
  `PaperLib.ProbabilityTheory.strictAntiOn_pLogSobolevBivar`,
  `PaperLib.ProbabilityTheory.antitoneOn_pLogSobolevKernel`,
  `PaperLib.ProbabilityTheory.monotoneOn_pLogSobolevBivar_div`: hyperbolic series and
  `p`-monotonicity.
* `PaperLib.ProbabilityTheory.convexOn_pLogSobolevKernel_Ioi`,
  `PaperLib.ProbabilityTheory.convexOn_pLogSobolevKernel_Ici`,
  `PaperLib.ProbabilityTheory.strictMonoOn_pLogSobolevKernel_Ici`,
  `PaperLib.ProbabilityTheory.monotoneOn_pLogSobolevKernel_Ici`,
  `PaperLib.ProbabilityTheory.antitoneOn_mul_pLogSobolevKernel_one_add_div`,
  `PaperLib.ProbabilityTheory.sq_log_le_pLogSobolevKernel`,
  `PaperLib.ProbabilityTheory.mul_log_min_factor_pos`,
  `PaperLib.ProbabilityTheory.mul_log_min_le_pLogSobolevKernel`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_mul_min_factor_pos`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_mul_min_le`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_div_le_mul_div`: convexity, lower bounds, and
  scaling.
* `PaperLib.ProbabilityTheory.BartheRobertoSeq`,
  `PaperLib.ProbabilityTheory.bartheRobertoSeq_def`,
  `PaperLib.ProbabilityTheory.mem_bartheRobertoSeq_iff`,
  `PaperLib.ProbabilityTheory.bartheRobertoSeq_nonempty`,
  `PaperLib.ProbabilityTheory.bartheRobertoAlpha`,
  `PaperLib.ProbabilityTheory.bartheRobertoAlpha_def`,
  `PaperLib.ProbabilityTheory.bartheRobertoAlpha_le_of_mem`,
  `PaperLib.ProbabilityTheory.inv_sum_inv_mul_sq_log_le_bartheRobertoAlpha`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_mul_le_bartheRobertoAlpha`,
  `PaperLib.ProbabilityTheory.bartheRobertoAlpha_pos`,
  `PaperLib.ProbabilityTheory.pLogSobolevKernel_two_four_lt_one_four`,
  `PaperLib.ProbabilityTheory.exists_pLogSobolevKernel_pos_and_eq_zero`,
  `PaperLib.ProbabilityTheory.exists_mem_and_notMem_bartheRobertoSeq`: Barthe–Roberto variational
  cost and `[Nontrivial]` separation witnesses.

## References

* Bartłomiej Polaczyk, *$P$-log-Sobolev inequalities on $\mathbb{N}$*, arXiv:2309.01263 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Algebraic Hölder conjugate and univariate kernel `H_p` -/

/-- The real algebraic Hölder conjugate `p' = p / (p - 1)` of `p : ℝ`. -/
noncomputable def holderConjReal (p : ℝ) : ℝ := p / (p - 1)

/-- Explicit formula for `PaperLib.ProbabilityTheory.holderConjReal`. -/
theorem holderConjReal_def (p : ℝ) : holderConjReal p = p / (p - 1) := (rfl)

@[simp, grind =]
theorem holderConjReal_zero : holderConjReal 0 = 0 := by simp [holderConjReal_def]

@[simp, grind =]
theorem holderConjReal_two : holderConjReal 2 = 2 := by norm_num [holderConjReal_def]

/-- Product identity `p * p' = p^2 / (p - 1)` for `PaperLib.ProbabilityTheory.holderConjReal`. -/
theorem mul_holderConjReal_eq (p : ℝ) : p * holderConjReal p = p ^ 2 / (p - 1) := by
  rw [holderConjReal_def, ← mul_div_assoc, sq]

/-- Sum-equals-product identity `p + p' = p * p'` for `p ≠ 1`. -/
theorem add_holderConjReal_eq_mul {p : ℝ} (hp1 : p ≠ 1) :
    p + holderConjReal p = p * holderConjReal p := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  rw [holderConjReal_def]; field_simp [hsub]; ring

/-- For `p ≠ 0` and `p ≠ 1`, the algebraic Hölder conjugate `p / (p - 1)` is nonzero. -/
theorem holderConjReal_ne_zero {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    holderConjReal p ≠ 0 :=
  div_ne_zero hp0 (sub_ne_zero.mpr hp1)

/-- Reciprocal-sum law `p⁻¹ + (p')⁻¹ = 1` for `p ≠ 0` and `p ≠ 1`. -/
theorem inv_add_inv_holderConjReal {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    p⁻¹ + (holderConjReal p)⁻¹ = 1 := by
  have hq0 : holderConjReal p ≠ 0 := holderConjReal_ne_zero hp0 hp1
  calc
    p⁻¹ + (holderConjReal p)⁻¹ = (holderConjReal p + p) / (p * holderConjReal p) := by
      field_simp [hp0, hq0]
    _ = (p * holderConjReal p) / (p * holderConjReal p) := by
      rw [add_comm, add_holderConjReal_eq_mul hp1]
    _ = 1 := div_self (mul_ne_zero hp0 hq0)

/-- For `p ≠ 0`, the algebraic Hölder conjugate `p / (p - 1)` is never equal to `1`. -/
theorem holderConjReal_ne_one {p : ℝ} (hp : p ≠ 0) : holderConjReal p ≠ 1 := by
  rcases eq_or_ne p 1 with rfl | hp1
  · simp [holderConjReal_def]
  · intro h
    have hinv := inv_add_inv_holderConjReal hp hp1
    rw [h, inv_one] at hinv
    exact hp (inv_eq_zero.mp (by linarith))

/-- The algebraic Hölder conjugate is involutive away from `p = 1`. -/
theorem holderConjReal_involutive {p : ℝ} (hp : p ≠ 1) :
    holderConjReal (holderConjReal p) = p := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hsub' : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp [hsub]; ring
  rw [holderConjReal_def, holderConjReal_def, hsub']
  field_simp [hsub]

/-- For `1 < p`, `holderConjReal p` is strictly greater than `1`. -/
theorem one_lt_holderConjReal {p : ℝ} (hp : 1 < p) : 1 < holderConjReal p := by
  rw [holderConjReal_def, one_lt_div (sub_pos.mpr hp)]; linarith

/-- For `p ∈ (0, 1)`, `holderConjReal p` is strictly negative. -/
theorem holderConjReal_neg_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    holderConjReal p < 0 :=
  div_neg_of_pos_of_neg hp.1 (sub_neg.mpr hp.2)

/-- The univariate `p`-log-Sobolev difference kernel `H_p(x)`:
`(x - 1) \log x` at `p = 1`, and `p p' (x^{1/p} - 1) (x^{1/p'} - 1)` for `p ≠ 1`. -/
noncomputable def pLogSobolevKernel (p x : ℝ) : ℝ :=
  if p = 1 then (x - 1) * Real.log x
  else p * holderConjReal p * (x ^ p⁻¹ - 1) * (x ^ (holderConjReal p)⁻¹ - 1)

/-- Explicit piecewise definition of `PaperLib.ProbabilityTheory.pLogSobolevKernel`. -/
theorem pLogSobolevKernel_def (p x : ℝ) :
    pLogSobolevKernel p x =
      if p = 1 then (x - 1) * Real.log x
      else p * holderConjReal p * (x ^ p⁻¹ - 1) * (x ^ (holderConjReal p)⁻¹ - 1) := (rfl)

@[simp, grind =]
theorem pLogSobolevKernel_one (x : ℝ) :
    pLogSobolevKernel 1 x = (x - 1) * Real.log x := by simp [pLogSobolevKernel_def]

/-- Evaluation of `PaperLib.ProbabilityTheory.pLogSobolevKernel` for `p ≠ 1`. -/
theorem pLogSobolevKernel_of_ne_one {p : ℝ} (hp : p ≠ 1) (x : ℝ) :
    pLogSobolevKernel p x =
      p * holderConjReal p * (x ^ p⁻¹ - 1) * (x ^ (holderConjReal p)⁻¹ - 1) := by
  simp [pLogSobolevKernel_def, hp]

/-- At `p = 2` and `0 ≤ x`, `H_2(x) = 4 (\sqrt{x} - 1)^2`. -/
theorem pLogSobolevKernel_two {x : ℝ} (hx : 0 ≤ x) :
    pLogSobolevKernel 2 x = 4 * (Real.sqrt x - 1) ^ 2 := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  rw [pLogSobolevKernel_of_ne_one (by norm_num), holderConjReal_two,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  linarith [hsq, show 2 * 2 * (Real.sqrt x - 1) * (Real.sqrt x - 1) =
    4 * (Real.sqrt x - 1) ^ 2 by ring]

@[simp, grind =]
theorem pLogSobolevKernel_apply_one (p : ℝ) : pLogSobolevKernel p 1 = 0 := by
  by_cases hp : p = 1 <;> simp [pLogSobolevKernel_def, hp]

/-- Expanded linear-power representation of `H_p(x)` for `x > 0` and `p ∉ {0, 1}`. -/
theorem pLogSobolevKernel_eq_expanded {p x : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hx : 0 < x) :
    pLogSobolevKernel p x =
      p * holderConjReal p * (x - x ^ p⁻¹ - x ^ (holderConjReal p)⁻¹ + 1) := by
  rw [pLogSobolevKernel_of_ne_one hp1]
  have hprod : x ^ p⁻¹ * x ^ (holderConjReal p)⁻¹ = x := by
    rw [← Real.rpow_add hx, inv_add_inv_holderConjReal hp0 hp1, Real.rpow_one]
  linear_combination p * holderConjReal p * hprod

/-- First derivative of `H_1(x) = (x - 1) \log x` at `x > 0`. -/
theorem hasDerivAt_pLogSobolevKernel_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pLogSobolevKernel 1) (Real.log x + 1 - x⁻¹) x := by
  have hEq : pLogSobolevKernel 1 = fun y ↦ (y - 1) * Real.log y := funext pLogSobolevKernel_one
  rw [hEq]
  have hd : HasDerivAt (fun y : ℝ ↦ (y - 1) * Real.log y)
      (1 * Real.log x + (x - 1) * x⁻¹) x :=
    ((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_log hx.ne')
  exact hd.congr_deriv (by field_simp [hx.ne']; ring)

/-- First derivative of `H_p` at `x > 0` for `p ∉ {0, 1}`. -/
theorem hasDerivAt_pLogSobolevKernel_of_ne_one {p x : ℝ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hx : 0 < x) :
    HasDerivAt (pLogSobolevKernel p)
      (p * holderConjReal p - holderConjReal p * x ^ (p⁻¹ - 1) -
        p * x ^ ((holderConjReal p)⁻¹ - 1)) x := by
  set q := holderConjReal p
  have hq0 : q ≠ 0 := holderConjReal_ne_zero hp0 hp1
  have hev : pLogSobolevKernel p =ᶠ[nhds x] fun y ↦ p * q * (y - y ^ p⁻¹ - y ^ q⁻¹ + 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact pLogSobolevKernel_eq_expanded hp0 hp1 hy
  rw [hev.hasDerivAt_iff]
  have hd_inner : HasDerivAt (fun y : ℝ ↦ y - y ^ p⁻¹ - y ^ q⁻¹ + 1)
      (1 - p⁻¹ * x ^ (p⁻¹ - 1) - q⁻¹ * x ^ (q⁻¹ - 1) + 0) x :=
    (((hasDerivAt_id x).sub (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))).sub
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))).add (hasDerivAt_const x 1)
  convert hd_inner.const_mul (p * q) using 1
  field_simp [hp0, hq0]; ring

/-- Unified `HasDerivAt` formula for `H_p` at `x > 0` for all `p ∈ (0, 2]`. -/
theorem hasDerivAt_pLogSobolevKernel {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    HasDerivAt (pLogSobolevKernel p)
      (if p = 1 then Real.log x + 1 - x⁻¹
       else p * holderConjReal p - holderConjReal p * x ^ (p⁻¹ - 1) -
         p * x ^ ((holderConjReal p)⁻¹ - 1)) x := by
  by_cases hp1 : p = 1
  · subst hp1; simpa only [↓reduceIte] using hasDerivAt_pLogSobolevKernel_one hx
  · simp only [hp1, ↓reduceIte]
    exact hasDerivAt_pLogSobolevKernel_of_ne_one hp.1.ne' hp1 hx

/-- Differentiability of `H_p` at `x > 0` for `p ∈ (0, 2]`. -/
theorem differentiableAt_pLogSobolevKernel {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    DifferentiableAt ℝ (pLogSobolevKernel p) x :=
  (hasDerivAt_pLogSobolevKernel hp hx).differentiableAt

/-- Continuity of `H_p` on `(0, ∞)` for `p ∈ (0, 2]`. -/
theorem continuousOn_pLogSobolevKernel {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    ContinuousOn (pLogSobolevKernel p) (Set.Ioi 0) :=
  fun _ hx ↦ (differentiableAt_pLogSobolevKernel hp hx).continuousAt.continuousWithinAt

/-- Explicit formula for `deriv (pLogSobolevKernel p) x` on `x > 0` for `p ∈ (0, 2]`. -/
theorem deriv_pLogSobolevKernel_eq {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    deriv (pLogSobolevKernel p) x =
      if p = 1 then Real.log x + 1 - x⁻¹
      else p * holderConjReal p - holderConjReal p * x ^ (p⁻¹ - 1) -
        p * x ^ ((holderConjReal p)⁻¹ - 1) :=
  (hasDerivAt_pLogSobolevKernel hp hx).deriv

/-- At `x = 1`, the first derivative of `H_p` vanishes for all `p ∈ (0, 2]`. -/
theorem deriv_pLogSobolevKernel_one_right {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    deriv (pLogSobolevKernel p) 1 = 0 := by
  rw [deriv_pLogSobolevKernel_eq hp zero_lt_one]
  by_cases hp1 : p = 1
  · simp [hp1]
  · simp only [hp1, ↓reduceIte, Real.one_rpow, mul_one]
    linarith [add_holderConjReal_eq_mul hp1]

/-- Second derivative `HasDerivAt` formula for `H_p` at `x > 0` for `p ∈ (0, 2]`:
`H_p''(x) = (x^{1/p} + x^{1/p'}) / x^2` (with exponent `0` in place of `1/p'` at `p = 1`). -/
theorem hasDerivAt_deriv_pLogSobolevKernel {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    HasDerivAt (deriv (pLogSobolevKernel p))
      ((x ^ p⁻¹ + x ^ (if p = 1 then 0 else (holderConjReal p)⁻¹)) / x ^ 2) x := by
  by_cases hp1 : p = 1
  · subst hp1
    have hev : deriv (pLogSobolevKernel 1) =ᶠ[nhds x] fun y ↦ Real.log y + 1 - y⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      simp [deriv_pLogSobolevKernel_eq ⟨zero_lt_one, by norm_num⟩ hy]
    rw [hev.hasDerivAt_iff]
    have hd := ((Real.hasDerivAt_log hx.ne').add (hasDerivAt_const x 1)).sub (hasDerivAt_inv hx.ne')
    convert hd using 1
    simp only [↓reduceIte, inv_one, Real.rpow_one, Real.rpow_zero]
    field_simp [hx.ne']; ring
  · set q := holderConjReal p
    have hp0 : p ≠ 0 := hp.1.ne'
    have hq0 : q ≠ 0 := holderConjReal_ne_zero hp0 hp1
    have hinv : p⁻¹ + q⁻¹ = 1 := inv_add_inv_holderConjReal hp0 hp1
    have hev : deriv (pLogSobolevKernel p) =ᶠ[nhds x]
        fun y ↦ p * q - q * y ^ (p⁻¹ - 1) - p * y ^ (q⁻¹ - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      simp [deriv_pLogSobolevKernel_eq hp hy, hp1, q]
    rw [hev.hasDerivAt_iff]
    have hd := ((hasDerivAt_const x (p * q)).sub
      ((Real.hasDerivAt_rpow_const (p := p⁻¹ - 1) (Or.inl hx.ne')).const_mul q)).sub
      ((Real.hasDerivAt_rpow_const (p := q⁻¹ - 1) (Or.inl hx.ne')).const_mul p)
    convert hd using 1
    simp only [hp1, ↓reduceIte]
    have hc1 : -q * (p⁻¹ - 1) = 1 := by
      rw [show p⁻¹ - 1 = -q⁻¹ by linarith, mul_neg, neg_mul, neg_neg, mul_inv_cancel₀ hq0]
    have hc2 : -p * (q⁻¹ - 1) = 1 := by
      rw [show q⁻¹ - 1 = -p⁻¹ by linarith, mul_neg, neg_mul, neg_neg, mul_inv_cancel₀ hp0]
    have hx1 : x ^ (p⁻¹ - 1 - 1) = x ^ p⁻¹ / x ^ 2 := by
      rw [show p⁻¹ - 1 - 1 = p⁻¹ - 2 by ring, Real.rpow_sub hx, Real.rpow_two]
    have hx2 : x ^ (q⁻¹ - 1 - 1) = x ^ q⁻¹ / x ^ 2 := by
      rw [show q⁻¹ - 1 - 1 = q⁻¹ - 2 by ring, Real.rpow_sub hx, Real.rpow_two]
    rw [hx1, hx2]
    linear_combination -(x ^ p⁻¹ / x ^ 2) * hc1 - (x ^ q⁻¹ / x ^ 2) * hc2

/-- Explicit second-derivative formula for `H_p` at `x > 0` for `p ∈ (0, 2]`. -/
theorem deriv_deriv_pLogSobolevKernel {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    deriv (deriv (pLogSobolevKernel p)) x =
      (x ^ p⁻¹ + x ^ (if p = 1 then 0 else (holderConjReal p)⁻¹)) / x ^ 2 :=
  (hasDerivAt_deriv_pLogSobolevKernel hp hx).deriv

/-- For `p ∈ (0, 2]` and `x > 0`, the second derivative `H_p''(x)` is strictly positive. -/
theorem deriv_deriv_pLogSobolevKernel_pos {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    0 < deriv (deriv (pLogSobolevKernel p)) x := by
  rw [deriv_deriv_pLogSobolevKernel hp hx]
  exact div_pos (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)) (sq_pos_of_pos hx)

/-- For `p ∈ (0, 2]`, `deriv (pLogSobolevKernel p)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_deriv_pLogSobolevKernel {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    StrictMonoOn (deriv (pLogSobolevKernel p)) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_deriv_pLogSobolevKernel hp hy).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  exact deriv_deriv_pLogSobolevKernel_pos hp hy

/-- For `p ∈ (0, 2]` and `1 < x`, `0 < deriv (pLogSobolevKernel p) x`. -/
theorem deriv_pLogSobolevKernel_pos {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 1 < x) :
    0 < deriv (pLogSobolevKernel p) x := by
  rw [← deriv_pLogSobolevKernel_one_right hp]
  exact strictMonoOn_deriv_pLogSobolevKernel hp zero_lt_one (zero_lt_one.trans hx) hx

/-- For `p ∈ (0, 2]` and `0 < x < 1`, `deriv (pLogSobolevKernel p) x < 0`. -/
theorem deriv_pLogSobolevKernel_neg {p x : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (pLogSobolevKernel p) x < 0 := by
  rw [← deriv_pLogSobolevKernel_one_right hp]
  exact strictMonoOn_deriv_pLogSobolevKernel hp hx0 zero_lt_one hx1

/-! ### Convexity and monotonicity of `H_p` on `(0, ∞)` and `[1, ∞)` -/

/-- For `p ∈ (0, 2]`, `pLogSobolevKernel p` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_pLogSobolevKernel_Ioi {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    StrictConvexOn ℝ (Set.Ioi 0) (pLogSobolevKernel p) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioi 0) (continuousOn_pLogSobolevKernel hp)
    fun _ hx ↦ deriv_deriv_pLogSobolevKernel_pos hp hx

/-- For `p ∈ (0, 2]`, `pLogSobolevKernel p` is convex on `(0, ∞)`. -/
theorem convexOn_pLogSobolevKernel_Ioi {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    ConvexOn ℝ (Set.Ioi 0) (pLogSobolevKernel p) :=
  (strictConvexOn_pLogSobolevKernel_Ioi hp).convexOn

/-- For `p ∈ (0, 2]`, `pLogSobolevKernel p` is convex on `[1, ∞)`. -/
theorem convexOn_pLogSobolevKernel_Ici {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    ConvexOn ℝ (Set.Ici 1) (pLogSobolevKernel p) :=
  (convexOn_pLogSobolevKernel_Ioi hp).subset (fun _ hy ↦ zero_lt_one.trans_le hy) (convex_Ici 1)

/-- For `p ∈ (0, 2]`, `pLogSobolevKernel p` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_pLogSobolevKernel_Ici {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    StrictMonoOn (pLogSobolevKernel p) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    ((continuousOn_pLogSobolevKernel hp).mono fun _ hy ↦ zero_lt_one.trans_le hy) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact deriv_pLogSobolevKernel_pos hp hy

/-- For `p ∈ (0, 2]`, `pLogSobolevKernel p` is monotone nondecreasing on `[1, ∞)`. -/
theorem monotoneOn_pLogSobolevKernel_Ici {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    MonotoneOn (pLogSobolevKernel p) (Set.Ici 1) :=
  (strictMonoOn_pLogSobolevKernel_Ici hp).monotoneOn

/-- For `p ∈ (0, 2]`, `pLogSobolevKernel p` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_pLogSobolevKernel_Ioc {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    StrictAntiOn (pLogSobolevKernel p) (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    ((continuousOn_pLogSobolevKernel hp).mono fun _ hy ↦ hy.1) fun y hy ↦ ?_
  rw [interior_Ioc] at hy
  exact deriv_pLogSobolevKernel_neg hp hy.1 hy.2

/-- For `p ∈ (0, 2]` and `x > 0`, `x ≠ 1`, `pLogSobolevKernel p x` is strictly positive. -/
theorem pLogSobolevKernel_pos_of_ne_one {p x : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) (hx1 : x ≠ 1) :
    0 < pLogSobolevKernel p x := by
  rw [← pLogSobolevKernel_apply_one p]
  rcases hx1.lt_or_gt with hlt | hgt
  · exact strictAntiOn_pLogSobolevKernel_Ioc hp ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · exact strictMonoOn_pLogSobolevKernel_Ici hp le_rfl hgt.le hgt

/-- For `p ∈ (0, 2]` and `x > 0`, `pLogSobolevKernel p x` is nonnegative. -/
theorem pLogSobolevKernel_nonneg {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    0 ≤ pLogSobolevKernel p x := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  · exact (pLogSobolevKernel_pos_of_ne_one hp hx hx1).le

/-- For `p ∈ (0, 2]` and `x > 0`, `pLogSobolevKernel p x = 0` if and only if `x = 1`. -/
theorem pLogSobolevKernel_eq_zero_iff {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 0 < x) :
    pLogSobolevKernel p x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pLogSobolevKernel_apply_one p⟩
  by_contra hx1
  exact (pLogSobolevKernel_pos_of_ne_one hp hx hx1).ne' h

/-! ### Homogenized bivariate kernel `K_p(a, b)`, clamping, and exponential MVT bound -/

/-- The homogenized bivariate `p`-log-Sobolev kernel `K_p(a, b) = a H_p(b / a)`. -/
noncomputable def pLogSobolevBivar (p a b : ℝ) : ℝ := a * pLogSobolevKernel p (b / a)

/-- Explicit definition of `PaperLib.ProbabilityTheory.pLogSobolevBivar`. -/
theorem pLogSobolevBivar_def (p a b : ℝ) :
    pLogSobolevBivar p a b = a * pLogSobolevKernel p (b / a) := (rfl)

/-- At `p = 1` and `a, b > 0`, `K_1(a, b) = (b - a) (\log b - \log a)`. -/
theorem pLogSobolevBivar_one_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pLogSobolevBivar 1 a b = (b - a) * (Real.log b - Real.log a) := by
  rw [pLogSobolevBivar_def, pLogSobolevKernel_one, Real.log_div hb.ne' ha.ne']
  field_simp [ha.ne']

/-- For `p ∉ {0, 1}` and `a, b > 0`,
`K_p(a, b) = p p' (a^{1/p} - b^{1/p}) (a^{1/p'} - b^{1/p'})`. -/
theorem pLogSobolevBivar_of_ne_one_eq {p a b : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) (ha : 0 < a) (hb : 0 < b) :
    pLogSobolevBivar p a b =
      p * holderConjReal p * (a ^ p⁻¹ - b ^ p⁻¹) *
        (a ^ (holderConjReal p)⁻¹ - b ^ (holderConjReal p)⁻¹) := by
  set q := holderConjReal p
  rw [pLogSobolevBivar_def, pLogSobolevKernel_of_ne_one hp1]
  have ha_prod : a ^ p⁻¹ * a ^ q⁻¹ = a := by
    rw [← Real.rpow_add ha, inv_add_inv_holderConjReal hp hp1, Real.rpow_one]
  have hb_p : b ^ p⁻¹ = a ^ p⁻¹ * (b / a) ^ p⁻¹ := by
    rw [← Real.mul_rpow ha.le (div_pos hb ha).le, mul_div_cancel₀ b ha.ne']
  have hb_q : b ^ q⁻¹ = a ^ q⁻¹ * (b / a) ^ q⁻¹ := by
    rw [← Real.mul_rpow ha.le (div_pos hb ha).le, mul_div_cancel₀ b ha.ne']
  rw [hb_p, hb_q]
  linear_combination -(p * q * ((b / a) ^ p⁻¹ - 1) * ((b / a) ^ q⁻¹ - 1)) * ha_prod

@[simp, grind =]
theorem pLogSobolevBivar_self (p a : ℝ) : pLogSobolevBivar p a a = 0 := by
  by_cases ha : a = 0 <;> simp [pLogSobolevBivar_def, ha]

/-- Positive homogeneity `K_p(c a, c b) = c K_p(a, b)` for `c > 0`. -/
theorem pLogSobolevBivar_const_mul {p c a b : ℝ} (hc : 0 < c) :
    pLogSobolevBivar p (c * a) (c * b) = c * pLogSobolevBivar p a b := by
  rw [pLogSobolevBivar_def, pLogSobolevBivar_def, mul_div_mul_left b a hc.ne', mul_assoc]

/-- Symmetry `K_p(a, b) = K_p(b, a)` for all `p : ℝ` and `a, b > 0`. -/
theorem pLogSobolevBivar_comm {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pLogSobolevBivar p a b = pLogSobolevBivar p b a := by
  rcases eq_or_ne p 1 with rfl | hp1
  · rw [pLogSobolevBivar_one_eq ha hb, pLogSobolevBivar_one_eq hb ha]; ring
  · rcases eq_or_ne p 0 with rfl | hp0
    · simp [pLogSobolevBivar_def, pLogSobolevKernel_of_ne_one hp1]
    · rw [pLogSobolevBivar_of_ne_one_eq hp0 hp1 ha hb, pLogSobolevBivar_of_ne_one_eq hp0 hp1 hb ha]
      ring

/-- For `p ∈ (0, 2]` and `a, b > 0`, `K_p(a, b) ≥ 0`. -/
theorem pLogSobolevBivar_nonneg {p a b : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ pLogSobolevBivar p a b :=
  mul_nonneg ha.le (pLogSobolevKernel_nonneg hp (div_pos hb ha))

/-- For `p ∈ (0, 2]`, `a, b > 0`, and `a ≠ b`, `K_p(a, b) > 0`. -/
theorem pLogSobolevBivar_pos_of_ne {p a b : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < pLogSobolevBivar p a b := by
  refine mul_pos ha (pLogSobolevKernel_pos_of_ne_one hp (div_pos hb ha) ?_)
  rw [ne_eq, div_eq_one_iff_eq ha.ne']; exact hab.symm

/-- For `p ∈ (0, 2]` and `a, b > 0`, `K_p(a, b) = 0` if and only if `a = b`. -/
theorem pLogSobolevBivar_eq_zero_iff {p a b : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (ha : 0 < a) (hb : 0 < b) :
    pLogSobolevBivar p a b = 0 ↔ a = b := by
  rw [pLogSobolevBivar_def, mul_eq_zero, or_iff_right ha.ne',
    pLogSobolevKernel_eq_zero_iff hp (div_pos hb ha), div_eq_one_iff_eq ha.ne', eq_comm]

private lemma mul_sub_clamp_le_of_monotoneOn_aux {f g : ℝ → ℝ} {m M a b : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hf : MonotoneOn f (Set.Ioi 0)) (hg : MonotoneOn g (Set.Ioi 0))
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (f (max m (min M b)) - f (max m (min M a))) *
        (g (max m (min M b)) - g (max m (min M a))) ≤
      (f b - f a) * (g b - g a) := by
  have hfa : 0 ≤ f b - f a := sub_nonneg.mpr (hf ha hb hab)
  have hrhs : 0 ≤ (f b - f a) * (g b - g a) := mul_nonneg hfa (sub_nonneg.mpr (hg ha hb hab))
  rcases le_or_gt b m with hbm | hmb
  · rw [max_eq_left ((min_le_right M a).trans (hab.trans hbm)),
      max_eq_left ((min_le_right M b).trans hbm), sub_self, zero_mul]
    exact hrhs
  · rcases le_or_gt M a with hMa | haM
    · rw [min_eq_left hMa, min_eq_left (hMa.trans hab), max_eq_right hmM, sub_self, zero_mul]
      exact hrhs
    · have hca_ge : a ≤ max m (min M a) := by rw [min_eq_right haM.le]; exact le_max_right m a
      have hcb_le : max m (min M b) ≤ b := by
        rw [max_eq_right (le_min hmM hmb.le)]; exact min_le_right M b
      have hcab : max m (min M a) ≤ max m (min M b) := max_le_max_left m (min_le_min_left M hab)
      have hca_pos : 0 < max m (min M a) := lt_of_lt_of_le hm (le_max_left _ _)
      have hcb_pos : 0 < max m (min M b) := lt_of_lt_of_le hm (le_max_left _ _)
      exact mul_le_mul (sub_le_sub (hf hcb_pos hb hcb_le) (hf ha hca_pos hca_ge))
        (sub_le_sub (hg hcb_pos hb hcb_le) (hg ha hca_pos hca_ge))
        (sub_nonneg.mpr (hg hca_pos hcb_pos hcab)) hfa

private lemma mul_sub_clamp_le_of_monotoneOn {f g : ℝ → ℝ} {m M a b : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hf : MonotoneOn f (Set.Ioi 0)) (hg : MonotoneOn g (Set.Ioi 0))
    (ha : 0 < a) (hb : 0 < b) :
    (f (max m (min M b)) - f (max m (min M a))) *
        (g (max m (min M b)) - g (max m (min M a))) ≤
      (f b - f a) * (g b - g a) := by
  rcases le_total a b with hab | hba
  · exact mul_sub_clamp_le_of_monotoneOn_aux hm hmM hf hg ha hb hab
  · convert mul_sub_clamp_le_of_monotoneOn_aux hm hmM hf hg hb ha hba using 1 <;> ring

/-- Two-sided interval clamping `x ↦ max m (min M x)` (`0 < m ≤ M`) contracts `K_p(a, b)` for all
`p ∈ (0, 2]` and `a, b > 0`. -/
theorem pLogSobolevBivar_clamp_le {p m M a b : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hm : 0 < m) (hmM : m ≤ M) (ha : 0 < a) (hb : 0 < b) :
    pLogSobolevBivar p (max m (min M a)) (max m (min M b)) ≤ pLogSobolevBivar p a b := by
  have hca : 0 < max m (min M a) := lt_of_lt_of_le hm (le_max_left _ _)
  have hcb : 0 < max m (min M b) := lt_of_lt_of_le hm (le_max_left _ _)
  rcases eq_or_ne p 1 with rfl | hp1
  · rw [pLogSobolevBivar_one_eq hca hcb, pLogSobolevBivar_one_eq ha hb]
    exact mul_sub_clamp_le_of_monotoneOn hm hmM
      (fun _ _ _ _ h ↦ h) (fun _ hx _ _ h ↦ Real.log_le_log hx h) ha hb
  · have hp0 : p ≠ 0 := hp.1.ne'
    rw [pLogSobolevBivar_of_ne_one_eq hp0 hp1 hca hcb, pLogSobolevBivar_of_ne_one_eq hp0 hp1 ha hb]
    have hmono_p : MonotoneOn (fun x : ℝ ↦ x ^ p⁻¹) (Set.Ioi 0) :=
      fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx.le hxy (inv_nonneg.mpr hp.1.le)
    rcases lt_or_gt_of_ne hp1 with hplt1 | hp1lt
    · have hqneg : holderConjReal p < 0 := holderConjReal_neg_of_mem_Ioo ⟨hp.1, hplt1⟩
      have hmono_q : MonotoneOn (fun x : ℝ ↦ -(x ^ (holderConjReal p)⁻¹)) (Set.Ioi 0) :=
        fun _ hx _ _ hxy ↦ neg_le_neg
          (Real.rpow_le_rpow_of_nonpos hx hxy (inv_nonpos.mpr hqneg.le))
      have hstep := mul_le_mul_of_nonneg_left
        (mul_sub_clamp_le_of_monotoneOn hm hmM hmono_p hmono_q ha hb)
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.1.le hqneg.le))
      linear_combination hstep
    · have hqpos : 0 < holderConjReal p := zero_lt_one.trans (one_lt_holderConjReal hp1lt)
      have hmono_q : MonotoneOn (fun x : ℝ ↦ x ^ (holderConjReal p)⁻¹) (Set.Ioi 0) :=
        fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx.le hxy (inv_nonneg.mpr hqpos.le)
      have hstep := mul_le_mul_of_nonneg_left
        (mul_sub_clamp_le_of_monotoneOn hm hmM hmono_p hmono_q ha hb)
        (mul_nonneg hp.1.le hqpos.le)
      linear_combination hstep

private lemma abs_exp_mul_sub_le {M ε r u v : ℝ}
    (hε : 0 ≤ ε) (hu : u ∈ Set.Icc (-M) M) (hv : v ∈ Set.Icc (-M) M) :
    |Real.exp (ε * r * u) - Real.exp (ε * r * v)| ≤
      ε * |r| * Real.exp (ε * M * |r|) * |u - v| := by
  have hbd (w : ℝ) (hw : w ∈ Set.Icc (-M) M) : ε * r * w ≤ ε * M * |r| := by
    calc
      ε * r * w ≤ |ε * r * w| := le_abs_self _
      _ = ε * |r| * |w| := by rw [abs_mul, abs_mul, abs_of_nonneg hε]
      _ ≤ ε * |r| * M :=
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hw.1, hw.2⟩) (mul_nonneg hε (abs_nonneg r))
      _ = ε * M * |r| := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.Iic (ε * M * |r|)) (f := Real.exp) (C := Real.exp (ε * M * |r|))
    (fun _ _ ↦ Real.differentiableAt_exp)
    (fun z hz ↦ by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
      exact Real.exp_le_exp.mpr hz)
    (convex_Iic _) (hbd v hv) (hbd u hu)
  simp only [Real.norm_eq_abs] at hmvt
  calc
    |Real.exp (ε * r * u) - Real.exp (ε * r * v)|
      ≤ Real.exp (ε * M * |r|) * |ε * r * u - ε * r * v| := hmvt
    _ = ε * |r| * Real.exp (ε * M * |r|) * |u - v| := by
        rw [show ε * r * u - ε * r * v = ε * r * (u - v) by ring,
          abs_mul, abs_mul, abs_of_nonneg hε]
        ring

/-- Uniform quadratic exponential bound for `K_p(e^{\varepsilon u}, e^{\varepsilon v})` on
`[-M, M]` for `p ∈ (0, 2]` and `0 ≤ ε`. -/
theorem pLogSobolevBivar_exp_le {p M ε u v : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hε : 0 ≤ ε) (hu : u ∈ Set.Icc (-M) M) (hv : v ∈ Set.Icc (-M) M) :
    pLogSobolevBivar p (Real.exp (ε * u)) (Real.exp (ε * v)) ≤
      ε ^ 2 *
        (if p = 1 then Real.exp (ε * M)
         else Real.exp (ε * M * (p⁻¹ + |(holderConjReal p)⁻¹|))) * (u - v) ^ 2 := by
  rw [← abs_of_nonneg (pLogSobolevBivar_nonneg hp (Real.exp_pos _) (Real.exp_pos _))]
  by_cases hp1 : p = 1
  · subst hp1; simp only [↓reduceIte]
    rw [pLogSobolevBivar_one_eq (Real.exp_pos _) (Real.exp_pos _),
      Real.log_exp, Real.log_exp, abs_mul, abs_sub_comm (Real.exp (ε * v)),
      show ε * v - ε * u = -(ε * (u - v)) by ring, abs_neg, abs_mul, abs_of_nonneg hε]
    have hb := abs_exp_mul_sub_le (r := 1) hε hu hv
    simp only [mul_one, abs_one] at hb
    calc
      |Real.exp (ε * u) - Real.exp (ε * v)| * (ε * |u - v|)
        ≤ (ε * Real.exp (ε * M) * |u - v|) * (ε * |u - v|) :=
          mul_le_mul_of_nonneg_right hb (mul_nonneg hε (abs_nonneg _))
      _ = ε ^ 2 * Real.exp (ε * M) * |u - v| ^ 2 := by ring
      _ = ε ^ 2 * Real.exp (ε * M) * (u - v) ^ 2 := by rw [sq_abs]
  · simp only [hp1, ↓reduceIte]
    set q := holderConjReal p
    have hp0 : p ≠ 0 := hp.1.ne'
    have hq0 : q ≠ 0 := holderConjReal_ne_zero hp0 hp1
    rw [pLogSobolevBivar_of_ne_one_eq hp0 hp1 (Real.exp_pos _) (Real.exp_pos _)]
    have hexp_pow (r w : ℝ) : Real.exp (ε * w) ^ r = Real.exp (ε * r * w) := by
      rw [← Real.exp_mul]; ring_nf
    rw [hexp_pow, hexp_pow, hexp_pow, hexp_pow, abs_mul, abs_mul]
    have hb1 := abs_exp_mul_sub_le (r := p⁻¹) hε hu hv
    rw [abs_of_pos (inv_pos.mpr hp.1)] at hb1
    have hprod_le := mul_le_mul hb1 (abs_exp_mul_sub_le (r := q⁻¹) hε hu hv) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hε (inv_nonneg.mpr hp.1.le)) (Real.exp_nonneg _))
        (abs_nonneg _))
    calc
      |p * q| * |Real.exp (ε * p⁻¹ * u) - Real.exp (ε * p⁻¹ * v)| *
          |Real.exp (ε * q⁻¹ * u) - Real.exp (ε * q⁻¹ * v)|
        ≤ |p * q| * ((ε * p⁻¹ * Real.exp (ε * M * p⁻¹) * |u - v|) *
            (ε * |q⁻¹| * Real.exp (ε * M * |q⁻¹|) * |u - v|)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
      _ = (|p| * p⁻¹) * (|q| * |q⁻¹|) * ε ^ 2 *
            (Real.exp (ε * M * p⁻¹) * Real.exp (ε * M * |q⁻¹|)) * |u - v| ^ 2 := by
          rw [abs_mul p q]; ring
      _ = ε ^ 2 * Real.exp (ε * M * (p⁻¹ + |q⁻¹|)) * (u - v) ^ 2 := by
          rw [abs_of_pos hp.1, mul_inv_cancel₀ hp0, ← abs_mul q q⁻¹, mul_inv_cancel₀ hq0,
            abs_one, ← Real.exp_add, sq_abs]
          ring_nf

/-! ### Hyperbolic power series and monotonicity in `p` -/

private lemma sqrt_mul_exp_half_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) * Real.exp (Real.log (b / a) / 2) = b := by
  have hexp : Real.exp (Real.log (b / a) / 2) = Real.sqrt (b / a) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hb ha)]; ring_nf
  rw [hexp, ← Real.sqrt_mul (mul_nonneg ha.le hb.le),
    show a * b * (b / a) = b ^ 2 by field_simp [ha.ne'], Real.sqrt_sq hb.le]

private lemma sqrt_mul_exp_neg_half_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) * Real.exp (-(Real.log (b / a) / 2)) = a := by
  rw [show -(Real.log (b / a) / 2) = Real.log (a / b) / 2 by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring, mul_comm a b]
  exact sqrt_mul_exp_half_log hb ha

/-- Hyperbolic identity `K_p(a, b) / (p p') = 2 \sqrt{a b} (\cosh z - \cosh(r_p z))` for
`p ∉ {0, 1}` and `a, b > 0`, where `z = \log(b / a) / 2` and `r_p = 2 / p - 1`. -/
theorem pLogSobolevBivar_div_eq_cosh_sub_cosh {p a b : ℝ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (ha : 0 < a) (hb : 0 < b) :
    pLogSobolevBivar p a b / (p * holderConjReal p) =
      2 * Real.sqrt (a * b) *
        (Real.cosh (Real.log (b / a) / 2) -
          Real.cosh ((2 / p - 1) * (Real.log (b / a) / 2))) := by
  set z := Real.log (b / a) / 2
  set r := 2 / p - 1
  set q := holderConjReal p
  have hq0 : q ≠ 0 := holderConjReal_ne_zero hp0 hp1
  rw [pLogSobolevBivar_def, pLogSobolevKernel_eq_expanded hp0 hp1 (div_pos hb ha),
    mul_left_comm a (p * q), mul_div_cancel_left₀ _ (mul_ne_zero hp0 hq0)]
  have hsqrt : Real.sqrt (a * b) = a * Real.exp z := by
    calc
      Real.sqrt (a * b) = (Real.sqrt (a * b) * Real.exp (-z)) * Real.exp z := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = a * Real.exp z := by rw [sqrt_mul_exp_neg_half_log ha hb]
  have hr_pos : Real.sqrt (a * b) * Real.exp (r * z) = a * (b / a) ^ p⁻¹ := by
    rw [hsqrt, mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos (div_pos hb ha)]
    congr 2; simp only [z, r]; field_simp [hp0]; ring
  have hr_neg : Real.sqrt (a * b) * Real.exp (-(r * z)) = a * (b / a) ^ q⁻¹ := by
    have hq_inv : q⁻¹ = 1 - p⁻¹ := by linarith [inv_add_inv_holderConjReal hp0 hp1]
    rw [hsqrt, mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos (div_pos hb ha), hq_inv]
    congr 2; simp only [z, r]; field_simp [hp0]; ring
  have hcoshz : 2 * Real.sqrt (a * b) * Real.cosh z = b + a := by
    rw [Real.cosh_eq]; linarith [sqrt_mul_exp_half_log ha hb, sqrt_mul_exp_neg_half_log ha hb]
  have hcoshrz : 2 * Real.sqrt (a * b) * Real.cosh (r * z) =
      a * (b / a) ^ p⁻¹ + a * (b / a) ^ q⁻¹ := by
    rw [Real.cosh_eq]; linarith [hr_pos, hr_neg]
  have lhs_eq : a * (b / a - (b / a) ^ p⁻¹ - (b / a) ^ q⁻¹ + 1) =
      (b + a) - (a * (b / a) ^ p⁻¹ + a * (b / a) ^ q⁻¹) := by field_simp [ha.ne']; ring
  linear_combination lhs_eq + hcoshz.symm - hcoshrz.symm

/-- Convergent hyperbolic Taylor series for `K_p(a, b)` on `p ∈ (0, 2]` and `a, b > 0`. -/
theorem hasSum_pLogSobolevBivar {p a b : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (ha : 0 < a) (hb : 0 < b) :
    HasSum
      (fun k : ℕ ↦ 8 * Real.sqrt (a * b) *
        ((Real.log (b / a) / 2) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) *
        ∑ j ∈ Finset.range (k + 1), (2 / p - 1) ^ (2 * j))
      (pLogSobolevBivar p a b) := by
  set z := Real.log (b / a) / 2
  set r := 2 / p - 1
  by_cases hp1 : p = 1
  · subst hp1
    have hr1 : r = 1 := by norm_num [r]
    have hsum_sinh := (Real.hasSum_sinh z).mul_left (4 * Real.sqrt (a * b) * z)
    have hval : 4 * Real.sqrt (a * b) * z * Real.sinh z = pLogSobolevBivar 1 a b := by
      rw [Real.sinh_eq, pLogSobolevBivar_one_eq ha hb, ← Real.log_div hb.ne' ha.ne']
      have hdiff : Real.sqrt (a * b) * (Real.exp z - Real.exp (-z)) = b - a := by
        linarith [sqrt_mul_exp_half_log ha hb, sqrt_mul_exp_neg_half_log ha hb]
      calc
        4 * Real.sqrt (a * b) * z * ((Real.exp z - Real.exp (-z)) / 2)
          = (Real.sqrt (a * b) * (Real.exp z - Real.exp (-z))) * (2 * z) := by ring
        _ = (b - a) * Real.log (b / a) := by rw [hdiff]; dsimp only [z]; ring
    rw [← hval]
    refine hsum_sinh.congr_fun fun k ↦ ?_
    rw [hr1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hfact : ((2 * (k + 1)).factorial : ℝ) =
        2 * ((k : ℝ) + 1) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hf_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfact, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    push_cast
    field_simp [hk_ne, hf_ne]
    ring
  · have hp0 : p ≠ 0 := hp.1.ne'
    have hq0 : holderConjReal p ≠ 0 := holderConjReal_ne_zero hp0 hp1
    have hcoshz : HasSum (fun k : ℕ ↦ z ^ (2 * (k + 1)) / (2 * (k + 1)).factorial)
        (Real.cosh z - 1) := by simpa using (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh z)
    have hcoshrz : HasSum (fun k : ℕ ↦ (r * z) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial)
        (Real.cosh (r * z) - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (r * z))
    have hr_sq : 1 - r ^ 2 = 4 / (p * holderConjReal p) := by
      rw [mul_holderConjReal_eq]; simp only [r]
      have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
      field_simp [hp0, hsub]; ring
    have hr_ne : r ^ 2 - 1 ≠ 0 := by
      intro h0
      have h4 : (4 : ℝ) / (p * holderConjReal p) ≠ 0 :=
        div_ne_zero (by norm_num) (mul_ne_zero hp0 hq0)
      exact h4 (by linear_combination -hr_sq - h0)
    have hdiff := (hcoshz.sub hcoshrz).mul_left (2 * p * holderConjReal p * Real.sqrt (a * b))
    have hval : 2 * p * holderConjReal p * Real.sqrt (a * b) *
        ((Real.cosh z - 1) - (Real.cosh (r * z) - 1)) = pLogSobolevBivar p a b := by
      have hmul := (div_eq_iff (mul_ne_zero hp0 hq0)).mp
        (pLogSobolevBivar_div_eq_cosh_sub_cosh hp0 hp1 ha hb)
      linear_combination -hmul
    rw [← hval]
    refine hdiff.congr_fun fun k ↦ ?_
    have hgeom : ∑ j ∈ Finset.range (k + 1), r ^ (2 * j) =
        (1 - r ^ (2 * (k + 1))) / (1 - r ^ 2) := by
      have hg := geom_sum_eq (x := r ^ 2) (fun h1 ↦ hr_ne (sub_eq_zero.mpr h1)) (k + 1)
      have hlhs : ∑ j ∈ Finset.range (k + 1), r ^ (2 * j) =
          ∑ j ∈ Finset.range (k + 1), (r ^ 2) ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul]
      have h1r : 1 - r ^ 2 ≠ 0 := fun h0 ↦ hr_ne (by linarith)
      rw [hlhs, hg, ← pow_mul]; field_simp [hr_ne, h1r]; ring
    have hcoeff : 8 / (1 - r ^ 2) = 2 * p * holderConjReal p := by
      rw [hr_sq]; field_simp [hp0, hq0]; ring
    rw [hgeom, mul_pow r z]
    calc
      8 * Real.sqrt (a * b) * (z ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) *
          ((1 - r ^ (2 * (k + 1))) / (1 - r ^ 2))
        = (8 / (1 - r ^ 2)) * Real.sqrt (a * b) *
            (z ^ (2 * (k + 1)) / (2 * (k + 1)).factorial -
              r ^ (2 * (k + 1)) * z ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) := by ring
      _ = 2 * p * holderConjReal p * Real.sqrt (a * b) *
            (z ^ (2 * (k + 1)) / (2 * (k + 1)).factorial -
              r ^ (2 * (k + 1)) * z ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) := by rw [hcoeff]

/-- For `a, b > 0`, `p ↦ K_p(a, b)` is antitone on `(0, 2]`. -/
theorem antitoneOn_pLogSobolevBivar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AntitoneOn (fun p ↦ pLogSobolevBivar p a b) (Set.Ioc 0 2) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  refine hasSum_le (fun k ↦ ?_)
    (hasSum_pLogSobolevBivar hp₂ ha hb) (hasSum_pLogSobolevBivar hp₁ ha hb)
  have hr_nonneg : 0 ≤ 2 / p₂ - 1 := sub_nonneg.mpr ((one_le_div hp₂.1).mpr hp₂.2)
  have hr_le : 2 / p₂ - 1 ≤ 2 / p₁ - 1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left zero_le_two hp₁.1 hp₁₂) 1
  have hpre : 0 ≤ 8 * Real.sqrt (a * b) *
      ((Real.log (b / a) / 2) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) := by
    refine mul_nonneg (by positivity) (div_nonneg ?_ (Nat.cast_nonneg _))
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nonneg hr_le (2 * j)) hpre

/-- For `a, b > 0` with `a ≠ b`, `p ↦ K_p(a, b)` is strictly antitone on `(0, 2]`. -/
theorem strictAntiOn_pLogSobolevBivar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    StrictAntiOn (fun p ↦ pLogSobolevBivar p a b) (Set.Ioc 0 2) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  have hs₁ := hasSum_pLogSobolevBivar hp₁ ha hb
  have hs₂ := hasSum_pLogSobolevBivar hp₂ ha hb
  have hr_nonneg : 0 ≤ 2 / p₂ - 1 := sub_nonneg.mpr ((one_le_div hp₂.1).mpr hp₂.2)
  have hr_lt : 2 / p₂ - 1 < 2 / p₁ - 1 :=
    sub_lt_sub_right (div_lt_div_of_pos_left zero_lt_two hp₁.1 hp₁₂) 1
  have hle : ∀ k : ℕ,
      8 * Real.sqrt (a * b) *
        ((Real.log (b / a) / 2) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) *
        ∑ j ∈ Finset.range (k + 1), (2 / p₂ - 1) ^ (2 * j) ≤
      8 * Real.sqrt (a * b) *
        ((Real.log (b / a) / 2) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) *
        ∑ j ∈ Finset.range (k + 1), (2 / p₁ - 1) ^ (2 * j) := fun k ↦ by
    have hpre : 0 ≤ 8 * Real.sqrt (a * b) *
        ((Real.log (b / a) / 2) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) := by
      refine mul_nonneg (by positivity) (div_nonneg ?_ (Nat.cast_nonneg _))
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nonneg hr_lt.le _) hpre
  have hz_ne : Real.log (b / a) / 2 ≠ 0 := by
    refine div_ne_zero (Real.log_ne_zero_of_pos_of_ne_one (div_pos hb ha) ?_) two_ne_zero
    rw [ne_eq, div_eq_one_iff_eq ha.ne']; exact hab.symm
  have hpre_pos : 0 < 8 * Real.sqrt (a * b) * ((Real.log (b / a) / 2) ^ 4 / (4 : ℕ).factorial) :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos ha hb)))
      (div_pos (Even.pow_pos ⟨2, rfl⟩ hz_ne) (by norm_num))
  have hlt1 :
      8 * Real.sqrt (a * b) * ((Real.log (b / a) / 2) ^ 4 / (4 : ℕ).factorial) *
        ∑ j ∈ Finset.range 2, (2 / p₂ - 1) ^ (2 * j) <
      8 * Real.sqrt (a * b) * ((Real.log (b / a) / 2) ^ 4 / (4 : ℕ).factorial) *
        ∑ j ∈ Finset.range 2, (2 / p₁ - 1) ^ (2 * j) := by
    refine mul_lt_mul_of_pos_left ?_ hpre_pos
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [mul_zero, pow_zero, mul_one]
    linarith [pow_lt_pow_left₀ hr_lt hr_nonneg two_ne_zero]
  have hsub := le_hasSum (hs₁.sub hs₂) 1 (fun j _ ↦ sub_nonneg.mpr (hle j))
  linarith

/-- For `x > 0`, `p ↦ H_p(x)` is antitone on `(0, 2]`. -/
theorem antitoneOn_pLogSobolevKernel {x : ℝ} (hx : 0 < x) :
    AntitoneOn (fun p ↦ pLogSobolevKernel p x) (Set.Ioc 0 2) := fun _ hp₁ _ hp₂ hp₁₂ ↦ by
  simpa [pLogSobolevBivar_def] using antitoneOn_pLogSobolevBivar zero_lt_one hx hp₁ hp₂ hp₁₂

/-- For `x > 0` with `x ≠ 1`, `p ↦ H_p(x)` is strictly antitone on `(0, 2]`. -/
theorem strictAntiOn_pLogSobolevKernel {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    StrictAntiOn (fun p ↦ pLogSobolevKernel p x) (Set.Ioc 0 2) := fun _ hp₁ _ hp₂ hp₁₂ ↦ by
  simpa [pLogSobolevBivar_def] using
    strictAntiOn_pLogSobolevBivar zero_lt_one hx hx1.symm hp₁ hp₂ hp₁₂

/-- For `a, b > 0`, the normalized kernel `p ↦ K_p(a, b) / (p p')` is monotone nondecreasing on
`(1, 2]`. -/
theorem monotoneOn_pLogSobolevBivar_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MonotoneOn (fun p ↦ pLogSobolevBivar p a b / (p * holderConjReal p)) (Set.Ioc 1 2) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  dsimp only
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁.1
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂.1
  rw [pLogSobolevBivar_div_eq_cosh_sub_cosh hp₁0.ne' hp₁.1.ne' ha hb,
    pLogSobolevBivar_div_eq_cosh_sub_cosh hp₂0.ne' hp₂.1.ne' ha hb]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
  rw [← Real.cosh_abs ((2 / p₂ - 1) * _), ← Real.cosh_abs ((2 / p₁ - 1) * _)]
  have hr₂_nonneg : 0 ≤ 2 / p₂ - 1 := sub_nonneg.mpr ((one_le_div hp₂0).mpr hp₂.2)
  have hr_le : 2 / p₂ - 1 ≤ 2 / p₁ - 1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left zero_le_two hp₁0 hp₁₂) 1
  have habs_le : |(2 / p₂ - 1) * (Real.log (b / a) / 2)| ≤
      |(2 / p₁ - 1) * (Real.log (b / a) / 2)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr₂_nonneg, abs_of_nonneg (hr₂_nonneg.trans hr_le)]
    exact mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)
  exact hasSum_le
    (fun n ↦ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) habs_le (2 * n)) (Nat.cast_nonneg _))
    (Real.hasSum_cosh _) (Real.hasSum_cosh _)

/-- For `x > 0`, `p ↦ H_p(x) / (p p')` is monotone nondecreasing on `(1, 2]`. -/
theorem monotoneOn_pLogSobolevKernel_div {x : ℝ} (hx : 0 < x) :
    MonotoneOn (fun p ↦ pLogSobolevKernel p x / (p * holderConjReal p)) (Set.Ioc 1 2) :=
  fun _ hp₁ _ hp₂ hp₁₂ ↦ by
    simpa [pLogSobolevBivar_def] using monotoneOn_pLogSobolevBivar_div zero_lt_one hx hp₁ hp₂ hp₁₂

/-! ### Perspective scaling and sharp lower bounds for `H_p` -/

private lemma pLogSobolevKernel_div_sub_one_mono {p y x : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hy : 1 < y) (hyx : y ≤ x) :
    pLogSobolevKernel p y / (y - 1) ≤ pLogSobolevKernel p x / (x - 1) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact le_rfl
  · have hx1 : 1 < x := hy.trans hlt
    have hconv := (convexOn_pLogSobolevKernel_Ici hp).2 (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hx1.le
      (div_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hx1.le))
      (div_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hx1.le))
      (by field_simp [sub_ne_zero.mpr hx1.ne']; ring)
    have hpt : ((x - y) / (x - 1)) • (1 : ℝ) + ((y - 1) / (x - 1)) • x = y := by
      simp only [smul_eq_mul]; field_simp [sub_ne_zero.mpr hx1.ne']; ring
    rw [hpt, pLogSobolevKernel_apply_one, smul_zero, zero_add, smul_eq_mul] at hconv
    rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx1)]
    calc
      pLogSobolevKernel p y * (x - 1)
        ≤ (y - 1) / (x - 1) * pLogSobolevKernel p x * (x - 1) :=
          mul_le_mul_of_nonneg_right hconv (sub_pos.mpr hx1).le
      _ = pLogSobolevKernel p x * (y - 1) := by field_simp [sub_ne_zero.mpr hx1.ne']

/-- For `p ∈ (0, 2]` and `Δ > 0`, `x ↦ x H_p(1 + Δ / x)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_mul_pLogSobolevKernel_one_add_div {p Δ : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hΔ : 0 < Δ) :
    AntitoneOn (fun x ↦ x * pLogSobolevKernel p (1 + Δ / x)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hdiv : Δ / y ≤ Δ / x := div_le_div_of_nonneg_left hΔ.le hx hxy
  have huv : 1 + Δ / y ≤ 1 + Δ / x := by linear_combination hdiv
  have hsec := pLogSobolevKernel_div_sub_one_mono hp (lt_add_of_pos_right 1 (div_pos hΔ hy)) huv
  simp only [add_sub_cancel_left] at hsec
  calc
    y * pLogSobolevKernel p (1 + Δ / y)
      = Δ * (pLogSobolevKernel p (1 + Δ / y) / (Δ / y)) := by field_simp [hy.ne', hΔ.ne']
    _ ≤ Δ * (pLogSobolevKernel p (1 + Δ / x) / (Δ / x)) := mul_le_mul_of_nonneg_left hsec hΔ.le
    _ = x * pLogSobolevKernel p (1 + Δ / x) := by field_simp [hx.ne', hΔ.ne']

/-- Universal logarithmic lower bound `(\log x)^2 ≤ H_p(x)` for all `p ∈ (0, 2]` and `x ≥ 1`. -/
theorem sq_log_le_pLogSobolevKernel {p x : ℝ} (hp : p ∈ Set.Ioc 0 2) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ pLogSobolevKernel p x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have h2_le : pLogSobolevKernel 2 x ≤ pLogSobolevKernel p x :=
    antitoneOn_pLogSobolevKernel hx_pos hp ⟨zero_lt_two, le_rfl⟩ hp.2
  rw [pLogSobolevKernel_two hx_pos.le] at h2_le
  have hexp_half : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; ring_nf
  have hlin : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
    linarith [Real.add_one_le_exp (Real.log x / 2), hexp_half]
  exact (pow_le_pow_left₀ (Real.log_nonneg hx) hlin 2).trans (by linarith)

private lemma le_of_second_deriv_le_on_Ici {lam : ℝ} {f g f' g' f'' g'' : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Ici lam, HasDerivAt f (f' y) y)
    (hg : ∀ y ∈ Set.Ici lam, HasDerivAt g (g' y) y)
    (hf' : ∀ y ∈ Set.Ici lam, HasDerivAt f' (f'' y) y)
    (hg' : ∀ y ∈ Set.Ici lam, HasDerivAt g' (g'' y) y)
    (h0 : g lam ≤ f lam) (h1 : g' lam ≤ f' lam)
    (h2 : ∀ y ∈ Set.Ici lam, g'' y ≤ f'' y) :
    ∀ x ∈ Set.Ici lam, g x ≤ f x := by
  have hd'_mono : MonotoneOn (fun y ↦ f' y - g' y) (Set.Ici lam) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici lam)
      (fun y hy ↦ ((hf' y hy).sub (hg' y hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ((hf' y (interior_subset hy)).sub (hg' y (interior_subset hy))).hasDerivWithinAt)
      (fun y hy ↦ sub_nonneg.mpr (h2 y (interior_subset hy)))
  have hd'_nonneg : ∀ y ∈ Set.Ici lam, 0 ≤ f' y - g' y := fun y hy ↦
    (sub_nonneg.mpr h1).trans (hd'_mono (le_rfl : lam ∈ Set.Ici lam) hy hy)
  have hd_mono : MonotoneOn (fun y ↦ f y - g y) (Set.Ici lam) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici lam)
      (fun y hy ↦ ((hf y hy).sub (hg y hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ((hf y (interior_subset hy)).sub (hg y (interior_subset hy))).hasDerivWithinAt)
      (fun y hy ↦ hd'_nonneg y (interior_subset hy))
  exact fun x hx ↦
    sub_nonneg.mp ((sub_nonneg.mpr h0).trans (hd_mono (le_rfl : lam ∈ Set.Ici lam) hx hx))

/-- Strict positivity of the comparison factor in
`PaperLib.ProbabilityTheory.mul_log_min_le_pLogSobolevKernel` for `p ∈ (0, 2]` and `lam > 1`. -/
theorem mul_log_min_factor_pos {p lam : ℝ} (hp : p ∈ Set.Ioc 0 2) (hlam : 1 < lam) :
    0 < min (pLogSobolevKernel p lam / (lam * Real.log lam))
      (min (deriv (pLogSobolevKernel p) lam / (1 + Real.log lam)) 1) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  exact lt_min (div_pos (pLogSobolevKernel_pos_of_ne_one hp hlam0 hlam.ne') (mul_pos hlam0 hlog))
    (lt_min (div_pos (deriv_pLogSobolevKernel_pos hp hlam) (by linarith)) zero_lt_one)

/-- For `p ∈ (0, 1]` and `1 < lam ≤ x`, `H_p(x)` dominates `(x \log x)` times an explicit positive
minimum factor determined at `lam`. -/
theorem mul_log_min_le_pLogSobolevKernel {p lam x : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (hlam : 1 < lam) (hx : lam ≤ x) :
    x * Real.log x *
      min (pLogSobolevKernel p lam / (lam * Real.log lam))
        (min (deriv (pLogSobolevKernel p) lam / (1 + Real.log lam)) 1) ≤
      pLogSobolevKernel p x := by
  have hp2 : p ∈ Set.Ioc 0 2 := ⟨hp.1, hp.2.trans one_le_two⟩
  set m := min (pLogSobolevKernel p lam / (lam * Real.log lam))
    (min (deriv (pLogSobolevKernel p) lam / (1 + Real.log lam)) 1)
  have hm1 : m ≤ pLogSobolevKernel p lam / (lam * Real.log lam) := min_le_left _ _
  have hm2 : m ≤ deriv (pLogSobolevKernel p) lam / (1 + Real.log lam) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  refine le_of_second_deriv_le_on_Ici
    (f := pLogSobolevKernel p) (g := fun y ↦ y * Real.log y * m)
    (f' := deriv (pLogSobolevKernel p)) (g' := fun y ↦ (1 + Real.log y) * m)
    (f'' := fun y ↦ (y ^ p⁻¹ + y ^ (if p = 1 then 0 else (holderConjReal p)⁻¹)) / y ^ 2)
    (g'' := fun y ↦ y⁻¹ * m)
    (fun y hy ↦ (hasDerivAt_pLogSobolevKernel hp2 (hlam0.trans_le hy)).congr_deriv
      (deriv_pLogSobolevKernel_eq hp2 (hlam0.trans_le hy)).symm)
    (fun y hy ↦ by
      have hy0 : 0 < y := hlam0.trans_le hy
      exact (((hasDerivAt_id' y).mul (Real.hasDerivAt_log hy0.ne')).mul_const m).congr_deriv
        (by rw [one_mul, mul_inv_cancel₀ hy0.ne', add_comm]))
    (fun y hy ↦ hasDerivAt_deriv_pLogSobolevKernel hp2 (hlam0.trans_le hy))
    (fun y hy ↦ by
      have hy0 : 0 < y := hlam0.trans_le hy
      simpa using (((hasDerivAt_const y 1).add (Real.hasDerivAt_log hy0.ne')).mul_const m))
    ((le_div_iff₀' (mul_pos hlam0 (Real.log_pos hlam))).mp hm1)
    ((le_div_iff₀' (by linarith [Real.log_pos hlam])).mp hm2)
    (fun y hy ↦ ?_) x hx
  have hy1 : 1 ≤ y := hlam.le.trans hy
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hy_pow : y ≤ y ^ p⁻¹ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hy1 ((one_le_inv₀ hp.1).mpr hp.2)
  calc
    y⁻¹ * m ≤ y⁻¹ * 1 := mul_le_mul_of_nonneg_left hm3 (inv_nonneg.mpr hy0.le)
    _ = y / y ^ 2 := by field_simp [hy0.ne']
    _ ≤ (y ^ p⁻¹ + y ^ (if p = 1 then 0 else (holderConjReal p)⁻¹)) / y ^ 2 :=
        div_le_div_of_nonneg_right
          (by linarith [Real.rpow_pos_of_pos hy0 (if p = 1 then (0 : ℝ) else (holderConjReal p)⁻¹)])
          (sq_nonneg y)

/-- Strict positivity of the multiplicative scaling factor in
`PaperLib.ProbabilityTheory.pLogSobolevKernel_mul_min_le` for `p ∈ (0, 2]`, `lam > 1`, and
`c > 1`. -/
theorem pLogSobolevKernel_mul_min_factor_pos {p lam c : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hlam : 1 < lam) (hc : 1 < c) :
    0 < min (pLogSobolevKernel p lam / pLogSobolevKernel p (lam * c))
      (min (deriv (pLogSobolevKernel p) lam / (c * deriv (pLogSobolevKernel p) (lam * c)))
        (c ^ (-p⁻¹))) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlamc : 1 < lam * c := by nlinarith
  exact lt_min
    (div_pos (pLogSobolevKernel_pos_of_ne_one hp hlam0 hlam.ne')
      (pLogSobolevKernel_pos_of_ne_one hp (mul_pos hlam0 hc0) hlamc.ne'))
    (lt_min (div_pos (deriv_pLogSobolevKernel_pos hp hlam)
      (mul_pos hc0 (deriv_pLogSobolevKernel_pos hp hlamc))) (Real.rpow_pos_of_pos hc0 _))

/-- Multiplicative scaling lower bound for `H_p`: for `p ∈ (0, 2]`, `1 < lam ≤ x`, and `c > 1`,
`H_p(x c)` times an explicit positive minimum factor is bounded above by `H_p(x)`. -/
theorem pLogSobolevKernel_mul_min_le {p lam x c : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hlam : 1 < lam) (hx : lam ≤ x) (hc : 1 < c) :
    pLogSobolevKernel p (x * c) *
      min (pLogSobolevKernel p lam / pLogSobolevKernel p (lam * c))
        (min (deriv (pLogSobolevKernel p) lam / (c * deriv (pLogSobolevKernel p) (lam * c)))
          (c ^ (-p⁻¹))) ≤
      pLogSobolevKernel p x := by
  set m := min (pLogSobolevKernel p lam / pLogSobolevKernel p (lam * c))
    (min (deriv (pLogSobolevKernel p) lam / (c * deriv (pLogSobolevKernel p) (lam * c)))
      (c ^ (-p⁻¹)))
  have hm1 : m ≤ pLogSobolevKernel p lam / pLogSobolevKernel p (lam * c) := min_le_left _ _
  have hm2 : m ≤ deriv (pLogSobolevKernel p) lam / (c * deriv (pLogSobolevKernel p) (lam * c)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ c ^ (-p⁻¹) := (min_le_right _ _).trans (min_le_right _ _)
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlamc : 1 < lam * c := by nlinarith
  set r := if p = 1 then (0 : ℝ) else (holderConjReal p)⁻¹
  refine le_of_second_deriv_le_on_Ici
    (f := pLogSobolevKernel p) (g := fun y ↦ pLogSobolevKernel p (y * c) * m)
    (f' := deriv (pLogSobolevKernel p)) (g' := fun y ↦ c * deriv (pLogSobolevKernel p) (y * c) * m)
    (f'' := fun y ↦ (y ^ p⁻¹ + y ^ r) / y ^ 2)
    (g'' := fun y ↦ c ^ 2 * (((y * c) ^ p⁻¹ + (y * c) ^ r) / (y * c) ^ 2) * m)
    (fun y hy ↦ (hasDerivAt_pLogSobolevKernel hp (hlam0.trans_le hy)).congr_deriv
      (deriv_pLogSobolevKernel_eq hp (hlam0.trans_le hy)).symm)
    (fun y hy ↦ by
      have hyc0 : 0 < y * c := mul_pos (hlam0.trans_le hy) hc0
      have hd_in : HasDerivAt (fun z : ℝ ↦ z * c) (1 * c) y := (hasDerivAt_id' y).mul_const c
      have hd_out : HasDerivAt (pLogSobolevKernel p)
          (deriv (pLogSobolevKernel p) ((fun z : ℝ ↦ z * c) y)) ((fun z : ℝ ↦ z * c) y) :=
        (hasDerivAt_pLogSobolevKernel hp hyc0).congr_deriv
          (deriv_pLogSobolevKernel_eq hp hyc0).symm
      have hc1 := (hd_out.comp y hd_in).mul_const m
      dsimp only [Function.comp_def] at hc1
      exact hc1.congr_deriv (by ring))
    (fun y hy ↦ hasDerivAt_deriv_pLogSobolevKernel hp (hlam0.trans_le hy))
    (fun y hy ↦ by
      have hyc0 : 0 < y * c := mul_pos (hlam0.trans_le hy) hc0
      have hd_in : HasDerivAt (fun z : ℝ ↦ z * c) (1 * c) y := (hasDerivAt_id' y).mul_const c
      have hd_out : HasDerivAt (deriv (pLogSobolevKernel p))
          (((y * c) ^ p⁻¹ + (y * c) ^ r) / (y * c) ^ 2) ((fun z : ℝ ↦ z * c) y) :=
        hasDerivAt_deriv_pLogSobolevKernel hp hyc0
      have hc2 := ((hd_out.comp y hd_in).const_mul c).mul_const m
      dsimp only [Function.comp_def] at hc2
      exact hc2.congr_deriv (by ring))
    ((le_div_iff₀' (pLogSobolevKernel_pos_of_ne_one hp (mul_pos hlam0 hc0) hlamc.ne')).mp hm1)
    ((le_div_iff₀' (mul_pos hc0 (deriv_pLogSobolevKernel_pos hp hlamc))).mp hm2)
    (fun y hy ↦ ?_) x hx
  have hy0 : 0 < y := hlam0.trans_le hy
  have hsimp : c ^ 2 * (((y * c) ^ p⁻¹ + (y * c) ^ r) / (y * c) ^ 2) =
      (y ^ p⁻¹ * c ^ p⁻¹ + y ^ r * c ^ r) / y ^ 2 := by
    rw [Real.mul_rpow hy0.le hc0.le, Real.mul_rpow hy0.le hc0.le]
    field_simp [hy0.ne', hc0.ne']
  rw [hsimp]
  have hnum_pos : 0 ≤ (y ^ p⁻¹ * c ^ p⁻¹ + y ^ r * c ^ r) / y ^ 2 :=
    div_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hc0.le _))
      (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hc0.le _))) (sq_nonneg y)
  have hr_le : r ≤ p⁻¹ := by
    by_cases hp1 : p = 1
    · simp [r, hp1]
    · simp only [r, hp1, ↓reduceIte]
      linarith [inv_add_inv_holderConjReal hp.1.ne' hp1, inv_anti₀ hp.1 hp.2]
  have hcr : c ^ r * c ^ (-p⁻¹) ≤ 1 := by
    rw [← Real.rpow_add hc0]
    exact (Real.rpow_le_rpow_of_exponent_le hc.le (by linarith)).trans_eq (Real.rpow_zero c)
  have hcp : c ^ p⁻¹ * c ^ (-p⁻¹) = 1 := by
    rw [← Real.rpow_add hc0, add_neg_cancel, Real.rpow_zero]
  calc
    (y ^ p⁻¹ * c ^ p⁻¹ + y ^ r * c ^ r) / y ^ 2 * m
      ≤ (y ^ p⁻¹ * c ^ p⁻¹ + y ^ r * c ^ r) / y ^ 2 * c ^ (-p⁻¹) :=
        mul_le_mul_of_nonneg_left hm3 hnum_pos
    _ = (y ^ p⁻¹ * (c ^ p⁻¹ * c ^ (-p⁻¹)) + y ^ r * (c ^ r * c ^ (-p⁻¹))) / y ^ 2 := by ring
    _ ≤ (y ^ p⁻¹ + y ^ r) / y ^ 2 := by
        rw [hcp]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_left hcr (Real.rpow_nonneg hy0.le r)]) (sq_nonneg y)

/-- Secant-ratio bound `H_p(y) / y ≤ (lam / (lam - 1)) (H_p(x) / x)` for `p ∈ (0, 2]` and
`1 < lam ≤ y ≤ x`. -/
theorem pLogSobolevKernel_div_le_mul_div {p lam y x : ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hlam : 1 < lam) (hy : lam ≤ y) (hyx : y ≤ x) :
    pLogSobolevKernel p y / y ≤ (lam / (lam - 1)) * (pLogSobolevKernel p x / x) := by
  have hy1 : 1 < y := hlam.trans_le hy
  have hx1 : 1 < x := hy1.trans_le hyx
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have h2 : x / (x - 1) ≤ lam / (lam - 1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hx1) (sub_pos.mpr hlam)]; nlinarith
  calc
    pLogSobolevKernel p y / y
      ≤ pLogSobolevKernel p y / (y - 1) :=
        div_le_div_of_nonneg_left (pLogSobolevKernel_nonneg hp hy0) (sub_pos.mpr hy1) (by linarith)
    _ ≤ pLogSobolevKernel p x / (x - 1) := pLogSobolevKernel_div_sub_one_mono hp hy1 hyx
    _ = (x / (x - 1)) * (pLogSobolevKernel p x / x) := by
        field_simp [hx0.ne', (sub_pos.mpr hx1).ne']
    _ ≤ (lam / (lam - 1)) * (pLogSobolevKernel p x / x) :=
        mul_le_mul_of_nonneg_right h2 (div_nonneg (pLogSobolevKernel_nonneg hp hx0) hx0.le)

/-! ### Discrete Barthe–Roberto variational transition cost `\alpha_{x, \rho}(k)` -/

/-- The set of admissible step sequences `g : ℕ → ℝ` for the discrete Barthe–Roberto variational
transition cost at parameters `x`, `ρ`, and horizon `k`. -/
def BartheRobertoSeq (x ρ : ℝ) (k : ℕ) : Set (ℕ → ℝ) :=
  { g | g 0 = 1 ∧ (∀ s < k, g s ≤ g (s + 1)) ∧ g (k - 1) < ρ ∧ x ≤ g k }

/-- Explicit set-builder definition of `PaperLib.ProbabilityTheory.BartheRobertoSeq`. -/
theorem bartheRobertoSeq_def (x ρ : ℝ) (k : ℕ) :
    BartheRobertoSeq x ρ k =
      { g | g 0 = 1 ∧ (∀ s < k, g s ≤ g (s + 1)) ∧ g (k - 1) < ρ ∧ x ≤ g k } := (rfl)

@[grind =]
theorem mem_bartheRobertoSeq_iff {x ρ : ℝ} {k : ℕ} {g : ℕ → ℝ} :
    g ∈ BartheRobertoSeq x ρ k ↔
      g 0 = 1 ∧ (∀ s < k, g s ≤ g (s + 1)) ∧ g (k - 1) < ρ ∧ x ≤ g k := (Iff.rfl)

/-- Every admissible sequence `g ∈ BartheRobertoSeq x ρ k` satisfies `1 ≤ g s` on `s ≤ k`. -/
theorem one_le_of_mem_bartheRobertoSeq {x ρ : ℝ} {k s : ℕ} {g : ℕ → ℝ}
    (hg : g ∈ BartheRobertoSeq x ρ k) (hs : s ≤ k) :
    1 ≤ g s := by
  induction s with
  | zero => exact hg.1.symm.le
  | succ n ih => exact (ih (Nat.lt_of_succ_le hs).le).trans (hg.2.1 n (Nat.lt_of_succ_le hs))

/-- For `1 < ρ ≤ x` and `1 ≤ k`, `BartheRobertoSeq x ρ k` is nonempty. -/
theorem bartheRobertoSeq_nonempty {x ρ : ℝ} {k : ℕ}
    (hρ : 1 < ρ) (hx : ρ ≤ x) (hk : 1 ≤ k) :
    (BartheRobertoSeq x ρ k).Nonempty := by
  refine ⟨fun s ↦ if s < k then 1 else x, ?_⟩
  rw [mem_bartheRobertoSeq_iff]
  refine ⟨by simp [show 0 < k by omega], fun s hs ↦ ?_, by simp [Nat.sub_lt hk zero_lt_one, hρ],
    by simp⟩
  simp only [hs, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · exact hρ.le.trans hx

/-- The discrete Barthe–Roberto variational transition cost `\alpha_{x, \rho}(k)` with respect to
a measure `μ` on `ℕ` and exponent `p`. -/
noncomputable def bartheRobertoAlpha (μ : Measure ℕ) (p x ρ : ℝ) (k : ℕ) : ℝ :=
  sInf ((fun g : ℕ → ℝ ↦
    ∑ s ∈ Finset.range k, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s}) ''
    BartheRobertoSeq x ρ k)

/-- Explicit `sInf` definition of `PaperLib.ProbabilityTheory.bartheRobertoAlpha`. -/
theorem bartheRobertoAlpha_def (μ : Measure ℕ) (p x ρ : ℝ) (k : ℕ) :
    bartheRobertoAlpha μ p x ρ k =
      sInf ((fun g : ℕ → ℝ ↦
        ∑ s ∈ Finset.range k, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s}) ''
        BartheRobertoSeq x ρ k) := (rfl)

private lemma bddBelow_bartheRobertoAlpha_image (μ : Measure ℕ) {p x ρ : ℝ} (k : ℕ)
    (hp : p ∈ Set.Ioc 0 2) :
    BddBelow ((fun g : ℕ → ℝ ↦
      ∑ s ∈ Finset.range k, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s}) ''
      BartheRobertoSeq x ρ k) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine Finset.sum_nonneg fun s hs ↦ ?_
  have hs_lt : s < k := Finset.mem_range.mp hs
  have hgs : 0 < g s := zero_lt_one.trans_le (one_le_of_mem_bartheRobertoSeq hg hs_lt.le)
  have hgs1 : 0 < g (s + 1) := zero_lt_one.trans_le (one_le_of_mem_bartheRobertoSeq hg hs_lt)
  exact mul_nonneg (pLogSobolevKernel_nonneg hp (div_pos hgs1 hgs)) measureReal_nonneg

/-- Any admissible sequence `g ∈ BartheRobertoSeq x ρ k` bounds `bartheRobertoAlpha` from above
for `p ∈ (0, 2]`. -/
theorem bartheRobertoAlpha_le_of_mem {μ : Measure ℕ} {p x ρ : ℝ} {k : ℕ} {g : ℕ → ℝ}
    (hp : p ∈ Set.Ioc 0 2) (hg : g ∈ BartheRobertoSeq x ρ k) :
    bartheRobertoAlpha μ p x ρ k ≤
      ∑ s ∈ Finset.range k, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s} :=
  csInf_le (bddBelow_bartheRobertoAlpha_image μ k hp) ⟨g, hg, rfl⟩

/-- Harmonic-weight Cauchy–Schwarz lower bound
`(\sum_{s=0}^{k-1} \mu_s^{-1})^{-1} (\log x)^2 ≤ \alpha_{x, \rho}(k)` for `p ∈ (0, 2]` and any
fully supported finite measure `μ` on `ℕ`. -/
theorem inv_sum_inv_mul_sq_log_le_bartheRobertoAlpha {μ : Measure ℕ} [IsFiniteMeasure μ]
    {p x ρ : ℝ} {k : ℕ} (hsupp : ∀ s, μ {s} ≠ 0) (hp : p ∈ Set.Ioc 0 2)
    (hρ : 1 < ρ) (hx : ρ ≤ x) (hk : 1 ≤ k) :
    (∑ s ∈ Finset.range k, (μ.real {s})⁻¹)⁻¹ * Real.log x ^ 2 ≤
      bartheRobertoAlpha μ p x ρ k := by
  have hμ_pos : ∀ s : ℕ, 0 < μ.real {s} := fun s ↦
    ENNReal.toReal_pos (hsupp s) (measure_ne_top μ {s})
  have hsum_inv_pos : 0 < ∑ s ∈ Finset.range k, (μ.real {s})⁻¹ :=
    Finset.sum_pos (fun s _ ↦ inv_pos.mpr (hμ_pos s))
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (by omega))⟩
  refine le_csInf ((bartheRobertoSeq_nonempty hρ hx hk).image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  have hgs_pos : ∀ s ≤ k, 0 < g s := fun s hs ↦
    zero_lt_one.trans_le (one_le_of_mem_bartheRobertoSeq hg hs)
  have htel : ∑ s ∈ Finset.range k, Real.log (g (s + 1) / g s) = Real.log (g k) := by
    have hcongr : ∑ s ∈ Finset.range k, Real.log (g (s + 1) / g s) =
        ∑ s ∈ Finset.range k, (Real.log (g (s + 1)) - Real.log (g s)) :=
      Finset.sum_congr rfl fun s hs ↦ Real.log_div
        (hgs_pos (s + 1) (Finset.mem_range.mp hs)).ne'
        (hgs_pos s (Finset.mem_range.mp hs).le).ne'
    rw [hcongr, Finset.sum_range_sub (fun s ↦ Real.log (g s)), hg.1, Real.log_one, sub_zero]
  have hlog_le : Real.log x ≤ ∑ s ∈ Finset.range k, Real.log (g (s + 1) / g s) := by
    rw [htel]; exact Real.log_le_log (zero_lt_one.trans (hρ.trans_le hx)) hg.2.2.2
  have hcs_eq : ∑ s ∈ Finset.range k, Real.log (g (s + 1) / g s) =
      ∑ s ∈ Finset.range k,
        (Real.log (g (s + 1) / g s) * Real.sqrt (μ.real {s})) * (Real.sqrt (μ.real {s}))⁻¹ :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hμ_pos s)), mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun s ↦ Real.log (g (s + 1) / g s) * Real.sqrt (μ.real {s}))
    (fun s ↦ (Real.sqrt (μ.real {s}))⁻¹)
  have hsq1 : ∑ s ∈ Finset.range k,
      (Real.log (g (s + 1) / g s) * Real.sqrt (μ.real {s})) ^ 2 =
      ∑ s ∈ Finset.range k, Real.log (g (s + 1) / g s) ^ 2 * μ.real {s} :=
    Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hμ_pos s).le]
  have hsq2 : ∑ s ∈ Finset.range k, ((Real.sqrt (μ.real {s}))⁻¹) ^ 2 =
      ∑ s ∈ Finset.range k, (μ.real {s})⁻¹ :=
    Finset.sum_congr rfl fun s _ ↦ by rw [inv_pow, Real.sq_sqrt (hμ_pos s).le]
  rw [← hcs_eq, hsq1, hsq2] at hcs
  have hdiv : (∑ s ∈ Finset.range k, (μ.real {s})⁻¹)⁻¹ * Real.log x ^ 2 ≤
      ∑ s ∈ Finset.range k, Real.log (g (s + 1) / g s) ^ 2 * μ.real {s} := by
    rw [inv_mul_eq_div, div_le_iff₀ hsum_inv_pos]
    exact (pow_le_pow_left₀ (Real.log_nonneg (hρ.le.trans hx)) hlog_le 2).trans hcs
  refine hdiv.trans (Finset.sum_le_sum fun s hs ↦ ?_)
  have hs_lt : s < k := Finset.mem_range.mp hs
  exact mul_le_mul_of_nonneg_right
    (sq_log_le_pLogSobolevKernel hp ((one_le_div (hgs_pos s hs_lt.le)).mpr (hg.2.1 s hs_lt)))
    measureReal_nonneg

/-- Final-jump lower bound `H_p(x \rho^{-1}) \mu_{k-1} ≤ \alpha_{x, \rho}(k)` for `p ∈ (0, 2]`,
`1 < ρ ≤ x`, and `1 ≤ k`. -/
theorem pLogSobolevKernel_mul_le_bartheRobertoAlpha {μ : Measure ℕ} {p x ρ : ℝ} {k : ℕ}
    (hp : p ∈ Set.Ioc 0 2) (hρ : 1 < ρ) (hx : ρ ≤ x) (hk : 1 ≤ k) :
    pLogSobolevKernel p (x * ρ⁻¹) * μ.real {k - 1} ≤ bartheRobertoAlpha μ p x ρ k := by
  refine le_csInf ((bartheRobertoSeq_nonempty hρ hx hk).image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  have hk_mem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (Nat.sub_lt hk zero_lt_one)
  have hsingle : pLogSobolevKernel p (g (k - 1 + 1) / g (k - 1)) * μ.real {k - 1} ≤
      ∑ s ∈ Finset.range k, pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s} := by
    refine Finset.single_le_sum
      (f := fun s ↦ pLogSobolevKernel p (g (s + 1) / g s) * μ.real {s}) (fun s hs ↦ ?_) hk_mem
    have hs_lt : s < k := Finset.mem_range.mp hs
    have hgs : 0 < g s := zero_lt_one.trans_le (one_le_of_mem_bartheRobertoSeq hg hs_lt.le)
    have hgs1 : 0 < g (s + 1) := zero_lt_one.trans_le (one_le_of_mem_bartheRobertoSeq hg hs_lt)
    exact mul_nonneg (pLogSobolevKernel_nonneg hp (div_pos hgs1 hgs)) measureReal_nonneg
  rw [Nat.sub_add_cancel hk] at hsingle
  have hgkm1_pos : 0 < g (k - 1) :=
    zero_lt_one.trans_le (one_le_of_mem_bartheRobertoSeq hg (Nat.sub_le k 1))
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hxρ_ge : 1 ≤ x * ρ⁻¹ := by rw [← div_eq_mul_inv, one_le_div hρ_pos]; exact hx
  have hratio_le : x * ρ⁻¹ ≤ g k / g (k - 1) := by
    calc
      x * ρ⁻¹ = x / ρ := (div_eq_mul_inv x ρ).symm
      _ ≤ g k / ρ := div_le_div_of_nonneg_right hg.2.2.2 hρ_pos.le
      _ ≤ g k / g (k - 1) :=
          div_le_div_of_nonneg_left (hρ_pos.le.trans (hx.trans hg.2.2.2)) hgkm1_pos hg.2.2.1.le
  exact (mul_le_mul_of_nonneg_right
    (monotoneOn_pLogSobolevKernel_Ici hp hxρ_ge (hxρ_ge.trans hratio_le) hratio_le)
    measureReal_nonneg).trans hsingle

/-- Strict positivity `0 < \alpha_{x, \rho}(k)` for `p ∈ (0, 2]`, `1 < ρ ≤ x`, `1 ≤ k`, and any
fully supported finite measure `μ` on `ℕ`. -/
theorem bartheRobertoAlpha_pos {μ : Measure ℕ} [IsFiniteMeasure μ]
    {p x ρ : ℝ} {k : ℕ} (hsupp : ∀ s, μ {s} ≠ 0) (hp : p ∈ Set.Ioc 0 2)
    (hρ : 1 < ρ) (hx : ρ ≤ x) (hk : 1 ≤ k) :
    0 < bartheRobertoAlpha μ p x ρ k := by
  refine lt_of_lt_of_le ?_ (inv_sum_inv_mul_sq_log_le_bartheRobertoAlpha hsupp hp hρ hx hk)
  have hsum_pos : 0 < ∑ s ∈ Finset.range k, (μ.real {s})⁻¹ :=
    Finset.sum_pos (fun s _ ↦ inv_pos.mpr (ENNReal.toReal_pos (hsupp s) (measure_ne_top μ {s})))
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (by omega))⟩
  exact mul_pos (inv_pos.mpr hsum_pos) (sq_pos_of_pos (Real.log_pos (hρ.trans_le hx)))

/-! ### `[Nontrivial]` separation witnesses -/

/-- Strict separation `H_2(4) < H_1(4)` (`4 < 3 \log 4`) witnessing strict antitonicity in `p`. -/
theorem pLogSobolevKernel_two_four_lt_one_four :
    pLogSobolevKernel 2 4 < pLogSobolevKernel 1 4 :=
  strictAntiOn_pLogSobolevKernel (by norm_num : (0 : ℝ) < 4) (by norm_num)
    ⟨zero_lt_one, one_le_two⟩ ⟨zero_lt_two, le_rfl⟩ one_lt_two

/-- Non-vacuity witness on `ℝ` exhibiting both vanishing at `x = 1` and strict positivity at
`x = 2` for `PaperLib.ProbabilityTheory.pLogSobolevKernel`. -/
theorem exists_pLogSobolevKernel_pos_and_eq_zero :
    (∃ x : ℝ, 0 < x ∧ pLogSobolevKernel 1 x = 0) ∧
      ∃ x : ℝ, 0 < x ∧ 0 < pLogSobolevKernel 1 x :=
  ⟨⟨1, zero_lt_one, pLogSobolevKernel_apply_one 1⟩,
    ⟨2, zero_lt_two,
      pLogSobolevKernel_pos_of_ne_one ⟨zero_lt_one, one_le_two⟩ zero_lt_two (by norm_num)⟩⟩

/-- Non-vacuity and non-tautology witness on `ℕ → ℝ` for
`PaperLib.ProbabilityTheory.BartheRobertoSeq`. -/
theorem exists_mem_and_notMem_bartheRobertoSeq :
    (∃ g : ℕ → ℝ, g ∈ BartheRobertoSeq 3 2 1) ∧
      ∃ g : ℕ → ℝ, g ∉ BartheRobertoSeq 3 2 1 :=
  ⟨bartheRobertoSeq_nonempty (by norm_num) (by norm_num) le_rfl,
    ⟨fun _ ↦ 0, by simp [mem_bartheRobertoSeq_iff]⟩⟩

end PaperLib.ProbabilityTheory

end
