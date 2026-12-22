/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Asymptotic Term and Derivative Estimates for Divisor-Chain Partitions

Analytic properties, derivatives, concavity, Taylor bounds, little-$o$ tail bounds, and half-step
asymptotic matching for the quadratic-logarithmic main term
`PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm` ($M(x)$) governing the unrestricted
divisor-chain partition count $f(n)$, proved under standard Lean axioms:
- **Main term and derivatives**: `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm`
  ($M(x)$), `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv` ($M'(x)$), and
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv2` ($M''(x)$), with exact
  derivatives on $(1, \infty)$ and leading-order limits as $x \to \infty$.
- **Eventual inequalities, monotonicity, concavity, and Taylor bounds**: eventual positivity of
  $M'$, eventual negativity of $M''$, parameterized upper and lower bounds for $x M'(x)$,
  $-M''(x)$, and $M(x) - M(x / c)$, mean-value monotonicity, concavity tangent inequality, and
  second-order Taylor lower bound for $M(m - k)$.
- **Asymptotic tail bounds and half-step saddle-point matching**: little-$o$ decay of the tail
  $(1 + x \log x) \exp(M(x / c) - M(x))$ for $c > 2$, limit and little-$o$ decay of the
  quadratic Taylor remainder factor, and asymptotic matching
  $|M(\lfloor n/2 \rfloor - 1) + \log(1 / M'(\lfloor n/2 \rfloor - 1)) - M(n)|
  = O(\log\log n / \log n)$.

## Main declarations

- `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_def`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_zero`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_one`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_add_log_sub_log_log`.
- `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv_def`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv_zero`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv2`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv2_def`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv2_zero`.
- `PaperLib.NumberTheory.DivisorPartition.hasDerivAt_divisorChainMainTerm`,
  `PaperLib.NumberTheory.DivisorPartition.hasDerivAt_divisorChainMainTermDeriv`,
  `PaperLib.NumberTheory.DivisorPartition.tendsto_divisorChainMainTermDeriv_mul_div_log`,
  `PaperLib.NumberTheory.DivisorPartition.tendsto_divisorChainMainTermDeriv_zero`,
  `PaperLib.NumberTheory.DivisorPartition.tendsto_divisorChainMainTermDeriv2_mul_sq_div_log`,
  `PaperLib.NumberTheory.DivisorPartition.tendsto_divisorChainMainTerm_div_sq`,
  `PaperLib.NumberTheory.DivisorPartition.tendsto_divisorChainMainTerm_div_log`,
  `PaperLib.NumberTheory.DivisorPartition.tendsto_divisorChainMainTerm_sub_div_log`.
- `PaperLib.NumberTheory.DivisorPartition.eventually_divisorChainMainTermDeriv_pos`,
  `PaperLib.NumberTheory.DivisorPartition.eventually_le_mul_divisorChainMainTermDeriv`,
  `PaperLib.NumberTheory.DivisorPartition.eventually_mul_divisorChainMainTermDeriv_le`,
  `PaperLib.NumberTheory.DivisorPartition.eventually_divisorChainMainTermDeriv2_neg`,
  `PaperLib.NumberTheory.DivisorPartition.eventually_neg_divisorChainMainTermDeriv2_le`,
  `PaperLib.NumberTheory.DivisorPartition.eventually_mul_le_divisorChainMainTerm_sub`.
- `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_mono_on_ge`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_concave_on_ge`,
  `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_sub_quad_ge`.
- `PaperLib.NumberTheory.DivisorPartition.isLittleO_divisorChainMainTerm_div_tail`,
  `PaperLib.NumberTheory.DivisorPartition.tendsto_divisorChainMainTermDeriv_quad_rem`,
  `PaperLib.NumberTheory.DivisorPartition.isLittleO_divisorChainMainTermDeriv_quad_rem`,
  `PaperLib.NumberTheory.DivisorPartition.eventually_divisorChainMainTerm_half_step`.

## References

- P. Erdős and J. H. Loxton, *Some problems in partitio numerorum*,
  *J. Austral. Math. Soc. Ser. A* 27 (1979), 319–332, doi:10.1017/s144678870001243x.
- W. B. Pennington, *On Mahler's partition problem*,
  *Ann. of Math.* 57 (1953), 531–546, doi:10.2307/1969735.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*,
  Cambridge Univ. Press, 2009, doi:10.1017/cbo9780511801655.
* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib.NumberTheory.DivisorPartition

/-! ### 1. Main term and derivative definitions -/

/-- Quadratic-logarithmic asymptotic main term governing the logarithm of the unrestricted
divisor-chain partition count:
`M(x) = (log x - log (log x))^2 / (2 log 2) + (-1/2 + (1 + log log 2) / log 2) log x`
`- (log log 2 / log 2) log (log x)`. -/
noncomputable def divisorChainMainTerm (x : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) * (Real.log x - Real.log (Real.log x)) ^ 2 +
    (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log x -
    (Real.log (Real.log 2) / Real.log 2) * Real.log (Real.log x)

/-- Unfolded equality for `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm`. -/
theorem divisorChainMainTerm_def (x : ℝ) :
    divisorChainMainTerm x =
      (1 / (2 * Real.log 2)) * (Real.log x - Real.log (Real.log x)) ^ 2 +
        (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log x -
        (Real.log (Real.log 2) / Real.log 2) * Real.log (Real.log x) := by rfl

/-- Base value `divisorChainMainTerm 0 = 0`. -/
@[simp] theorem divisorChainMainTerm_zero : divisorChainMainTerm 0 = 0 := by
  simp [divisorChainMainTerm_def]

/-- Base value `divisorChainMainTerm 1 = 0`. -/
@[simp] theorem divisorChainMainTerm_one : divisorChainMainTerm 1 = 0 := by
  simp [divisorChainMainTerm_def]

/-- Adding `Real.log x - Real.log (Real.log x)` to
`PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm x` shifts the coefficient `-1 / 2` of
`Real.log x` to `1 / 2` and `-(log log 2 / log 2)` to `-(1 + log log 2 / log 2)`. -/
theorem divisorChainMainTerm_add_log_sub_log_log (x : ℝ) :
    divisorChainMainTerm x + (Real.log x - Real.log (Real.log x)) =
      (1 / (2 * Real.log 2)) * (Real.log x - Real.log (Real.log x)) ^ 2 +
        ((1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log x -
        (1 + Real.log (Real.log 2) / Real.log 2) * Real.log (Real.log x) := by
  rw [divisorChainMainTerm_def]; ring

/-- First derivative `M'(x)` of `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm` on
`(1, ∞)`. -/
noncomputable def divisorChainMainTermDeriv (x : ℝ) : ℝ :=
  ((Real.log x - Real.log (Real.log x) + Real.log (Real.log 2)) / Real.log 2 - 1 / 2 +
    (Real.log (Real.log x) - Real.log (Real.log 2)) / (Real.log x * Real.log 2)) / x

/-- Unfolded equality for `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv`. -/
theorem divisorChainMainTermDeriv_def (x : ℝ) :
    divisorChainMainTermDeriv x =
      ((Real.log x - Real.log (Real.log x) + Real.log (Real.log 2)) / Real.log 2 - 1 / 2 +
        (Real.log (Real.log x) - Real.log (Real.log 2)) / (Real.log x * Real.log 2)) / x := by
  rfl

/-- Base value `divisorChainMainTermDeriv 0 = 0`. -/
@[simp] theorem divisorChainMainTermDeriv_zero : divisorChainMainTermDeriv 0 = 0 := by
  simp [divisorChainMainTermDeriv_def]

/-- Second derivative `M''(x)` of `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm` on
`(1, ∞)`. -/
noncomputable def divisorChainMainTermDeriv2 (x : ℝ) : ℝ :=
  (-(x * divisorChainMainTermDeriv x) + 1 / Real.log 2 - 1 / (Real.log x * Real.log 2) +
    (1 - Real.log (Real.log x) + Real.log (Real.log 2)) /
      ((Real.log x) ^ 2 * Real.log 2)) / x ^ 2

/-- Unfolded equality for `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv2`. -/
theorem divisorChainMainTermDeriv2_def (x : ℝ) :
    divisorChainMainTermDeriv2 x =
      (-(x * divisorChainMainTermDeriv x) + 1 / Real.log 2 - 1 / (Real.log x * Real.log 2) +
        (1 - Real.log (Real.log x) + Real.log (Real.log 2)) /
          ((Real.log x) ^ 2 * Real.log 2)) / x ^ 2 := by rfl

/-- Base value `divisorChainMainTermDeriv2 0 = 0`. -/
@[simp] theorem divisorChainMainTermDeriv2_zero : divisorChainMainTermDeriv2 0 = 0 := by
  simp [divisorChainMainTermDeriv2_def]

/-! ### 2. Exact derivatives and elementary logarithmic estimates -/

/-- For `1 < x`, `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm` has derivative
`PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv x`. -/
theorem hasDerivAt_divisorChainMainTerm {x : ℝ} (hx : 1 < x) :
    HasDerivAt divisorChainMainTerm (divisorChainMainTermDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx
  have hdL := Real.hasDerivAt_log hx0
  have hdLL : HasDerivAt (fun t ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
    (Real.hasDerivAt_log hLx.ne').comp x hdL
  refine (((((hdL.fun_sub hdLL).fun_pow 2).const_mul (1 / (2 * Real.log 2))).fun_add
    (hdL.const_mul (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2))).fun_sub
    (hdLL.const_mul (Real.log (Real.log 2) / Real.log 2))).congr_deriv ?_
  rw [divisorChainMainTermDeriv_def]
  field_simp [hx0, hLx.ne', (Real.log_pos one_lt_two).ne']; ring

/-- For `1 < x`, `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv` has derivative
`PaperLib.NumberTheory.DivisorPartition.divisorChainMainTermDeriv2 x`. -/
theorem hasDerivAt_divisorChainMainTermDeriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt divisorChainMainTermDeriv (divisorChainMainTermDeriv2 x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hdL := Real.hasDerivAt_log hx0
  have hdLL : HasDerivAt (fun t ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
    (Real.hasDerivAt_log hLx.ne').comp x hdL
  have hdg1 := (((hdL.fun_sub hdLL).add_const (Real.log (Real.log 2))).div_const
    (Real.log 2)).sub_const (1 / 2 : ℝ)
  have hdg2 := (hdLL.sub_const (Real.log (Real.log 2))).fun_div
    (hdL.mul_const (Real.log 2)) (mul_ne_zero hLx.ne' hlog2)
  refine ((hdg1.fun_add hdg2).fun_div (hasDerivAt_id' x) hx0).congr_deriv ?_
  rw [divisorChainMainTermDeriv2_def, divisorChainMainTermDeriv_def]
  field_simp [hx0, hLx.ne', hlog2]; ring

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith [(abs_le.1 hu).left]
  have hupper : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hid : (1 + u)⁻¹ - (1 - u) = u ^ 2 * (1 + u)⁻¹ := by field_simp [hpos.ne']; ring
  have hinv_le : (1 + u)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]; linarith [(abs_le.1 hu).left]
  have hinv : (1 + u)⁻¹ ≤ Real.exp (-u + 2 * u ^ 2) :=
    (by nlinarith [sq_nonneg u] : (1 + u)⁻¹ ≤ 1 - u + 2 * u ^ 2).trans
      (by linarith [Real.add_one_le_exp (-u + 2 * u ^ 2)])
  have hlog := Real.log_le_log (inv_pos.2 hpos) hinv; rw [Real.log_inv, Real.log_exp] at hlog
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h := abs_log_one_add_sub_le hu
  have h1 := abs_add_le (Real.log (1 + u) - u) u; rw [sub_add_cancel] at h1
  have hsq : u ^ 2 ≤ (1 / 2) * |u| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg u)
  linarith

/-! ### 3. Leading-order limits, eventual bounds, and mean-value Taylor inequalities -/

private lemma tendsto_log_log_div_log :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) Filter.atTop (𝓝 0) := by
  refine (((_root_.isLittleO_log_rpow_atTop (r := 1) one_pos).comp_tendsto
    Real.tendsto_log_atTop).tendsto_div_nhds_zero).congr' (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]; rw [Real.rpow_one]

private lemma tendsto_nat_log_log_div_log :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (𝓝 0) := tendsto_log_log_div_log.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_pow_div_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ s) Filter.atTop (𝓝 0) := by
  refine (_root_.isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.congr'
    (Filter.Eventually.of_forall fun x ↦ congrArg (· / x ^ s) (Real.rpow_natCast (Real.log x) k))

/-- Leading asymptotic order `x * M'(x) / log x → 1 / log 2` as `x → ∞`. -/
theorem tendsto_divisorChainMainTermDeriv_mul_div_log :
    Filter.Tendsto (fun x : ℝ ↦ x * divisorChainMainTermDeriv x / Real.log x)
      Filter.atTop (𝓝 (1 / Real.log 2)) := by
  have hL := Real.tendsto_log_atTop; have hLL := tendsto_log_log_div_log
  have hc1 := (tendsto_const_nhds (x := Real.log (Real.log 2))).div_atTop hL
  have hc2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hL.const_mul_atTop zero_lt_two)
  have ht := ((((((tendsto_const_nhds (x := (1 : ℝ))).sub hLL).add hc1).div_const
    (Real.log 2)).sub hc2).add ((hLL.sub hc1).div_atTop (hL.atTop_mul_const
    (Real.log_pos one_lt_two))))
  rw [show (1 - (0 : ℝ) + 0) / Real.log 2 - 0 + 0 = 1 / Real.log 2 by ring] at ht
  refine ht.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  rw [divisorChainMainTermDeriv_def]
  field_simp [(by linarith : x ≠ 0), (Real.log_pos hx).ne', (Real.log_pos one_lt_two).ne']

/-- First derivative decay `M'(x) → 0` as `x → ∞`. -/
theorem tendsto_divisorChainMainTermDeriv_zero :
    Filter.Tendsto divisorChainMainTermDeriv Filter.atTop (𝓝 0) := by
  have hlim := tendsto_divisorChainMainTermDeriv_mul_div_log.mul
    (tendsto_log_pow_div_rpow 1 one_pos)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hLx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [pow_one, Real.rpow_one]
  field_simp [hx0, hLx]

/-- Second-derivative asymptotic order `x ^ 2 * M''(x) / log x → -(1 / log 2)` as `x → ∞`. -/
theorem tendsto_divisorChainMainTermDeriv2_mul_sq_div_log :
    Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * divisorChainMainTermDeriv2 x / Real.log x)
      Filter.atTop (𝓝 (-(1 / Real.log 2))) := by
  have hL := Real.tendsto_log_atTop
  have hL2 : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2) Filter.atTop Filter.atTop := by
    simpa [sq] using hL.atTop_mul_atTop₀ hL
  have hLc := hL.atTop_mul_const (Real.log_pos one_lt_two)
  have hL2c := hL2.atTop_mul_const (Real.log_pos one_lt_two)
  have hnum := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL).sub
    tendsto_log_log_div_log).add ((tendsto_const_nhds (x := Real.log (Real.log 2))).div_atTop hL)
  have ht := ((tendsto_divisorChainMainTermDeriv_mul_div_log.neg.add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hLc)).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL2c)).add (hnum.div_atTop hL2c)
  rw [show -(1 / Real.log 2) + (0 : ℝ) - 0 + 0 = -(1 / Real.log 2) by ring] at ht
  refine ht.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  rw [divisorChainMainTermDeriv2_def]
  field_simp [(by linarith : x ≠ 0), (Real.log_pos hx).ne', (Real.log_pos one_lt_two).ne']

/-- Leading quadratic order `M(x) / ((log x)^2 / (2 log 2)) → 1` as `x → ∞`. -/
theorem tendsto_divisorChainMainTerm_div_sq :
    Filter.Tendsto
      (fun x : ℝ ↦ divisorChainMainTerm x / ((Real.log x) ^ 2 / (2 * Real.log 2)))
      Filter.atTop (𝓝 1) := by
  have hc0 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hL := Real.tendsto_log_atTop; have hq := tendsto_log_log_div_log
  let c_lin := (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * (2 * Real.log 2)
  let c_ll := (Real.log (Real.log 2) / Real.log 2) * (2 * Real.log 2)
  have ht := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow 2).add
    ((tendsto_const_nhds (x := c_lin)).div_atTop hL)).sub ((hq.div_atTop hL).const_mul c_ll)
  rw [show (1 - (0 : ℝ)) ^ 2 + 0 - c_ll * 0 = 1 by ring] at ht
  refine ht.congr' ?_; filter_upwards [hL.eventually_gt_atTop 0] with x hLx
  rw [divisorChainMainTerm_def]; dsimp only [c_lin, c_ll]; field_simp [hLx.ne', hc0]

/-- Superlogarithmic divergence `M(x) / log x → ∞` as `x → ∞`. -/
theorem tendsto_divisorChainMainTerm_div_log :
    Filter.Tendsto (fun x : ℝ ↦ divisorChainMainTerm x / Real.log x)
      Filter.atTop Filter.atTop := by
  have hc_pos : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos one_lt_two)
  refine ((Real.tendsto_log_atTop.atTop_div_const hc_pos).atTop_mul_pos zero_lt_one
    tendsto_divisorChainMainTerm_div_sq).congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hLx
  field_simp [hLx.ne', hc_pos.ne']

/-- Scaled difference limit `(M(x) - M(x / c)) / log x → log c / log 2` for `0 < c`. -/
theorem tendsto_divisorChainMainTerm_sub_div_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun x : ℝ ↦ (divisorChainMainTerm x - divisorChainMainTerm (x / c)) / Real.log x)
      Filter.atTop (𝓝 (Real.log c / Real.log 2)) := by
  have hL := Real.tendsto_log_atTop; have hLL := tendsto_log_log_div_log
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hdiff_ll : Filter.Tendsto
      (fun x : ℝ ↦ Real.log (Real.log (x / c)) - Real.log (Real.log x)) Filter.atTop (𝓝 0) := by
    have harg : Filter.Tendsto (fun x : ℝ ↦ 1 - Real.log c / Real.log x) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := Real.log c)).div_atTop hL)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    rw [Real.log_one] at hlog; refine hlog.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left 1 c) hx
    have hxc : 1 < x / c := (one_lt_div hc).2 (lt_of_le_of_lt (le_max_right 1 c) hx)
    have hLx : 0 < Real.log x := Real.log_pos hx1
    have hLxc : 0 < Real.log (x / c) := Real.log_pos hxc
    dsimp only [Function.comp_def]
    rw [show 1 - Real.log c / Real.log x = (Real.log x - Real.log c) / Real.log x by
      field_simp [hLx.ne'], ← Real.log_div (by linarith) hc.ne',
      Real.log_div hLxc.ne' hLx.ne']
  have hsum_div : Filter.Tendsto
      (fun x : ℝ ↦ ((Real.log x - Real.log (Real.log x)) +
        (Real.log (x / c) - Real.log (Real.log (x / c)))) / Real.log x) Filter.atTop (𝓝 2) := by
    have ht := (((tendsto_const_nhds (x := (2 : ℝ))).sub hLL).sub hLL).sub
      (((tendsto_const_nhds (x := Real.log c)).div_atTop hL).add (hdiff_ll.div_atTop hL))
    rw [show (2 : ℝ) - 0 - 0 - (0 + 0) = 2 by ring] at ht; refine ht.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left 1 c) hx
    rw [Real.log_div (by linarith) hc.ne']
    field_simp [(Real.log_pos hx1).ne']; ring
  have hdiff_arg : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log x - Real.log (Real.log x)) -
        (Real.log (x / c) - Real.log (Real.log (x / c)))) Filter.atTop (𝓝 (Real.log c)) := by
    have ht := (tendsto_const_nhds (x := Real.log c)).add hdiff_ll; rw [add_zero] at ht
    refine ht.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left 1 c) hx
    rw [Real.log_div (by linarith) hc.ne']; ring
  let c_lin := (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log c
  have ht := ((hdiff_arg.mul hsum_div).div_const (2 * Real.log 2)).add
    (((tendsto_const_nhds (x := c_lin)).div_atTop hL).add
      ((hdiff_ll.div_atTop hL).const_mul (Real.log (Real.log 2) / Real.log 2)))
  rw [show Real.log c * 2 / (2 * Real.log 2) + (0 + Real.log (Real.log 2) / Real.log 2 * 0) =
    Real.log c / Real.log 2 by field_simp [hlog2]; ring] at ht
  refine ht.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hx
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left 1 c) hx
  rw [divisorChainMainTerm_def, divisorChainMainTerm_def,
    Real.log_div (by linarith) hc.ne']
  dsimp only [c_lin]; field_simp [(Real.log_pos hx1).ne', hlog2]; ring

/-- Eventually `0 < M'(x)` as `x → ∞`. -/
theorem eventually_divisorChainMainTermDeriv_pos :
    ∀ᶠ x : ℝ in Filter.atTop, 0 < divisorChainMainTermDeriv x := by
  have hpos : (0 : ℝ) < 1 / Real.log 2 := one_div_pos.2 (Real.log_pos one_lt_two)
  filter_upwards [tendsto_divisorChainMainTermDeriv_mul_div_log (Ioi_mem_nhds hpos),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hx_lim hx1
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hmul : 0 < x * divisorChainMainTermDeriv x := by
    simpa using (lt_div_iff₀ hLx).1 hx_lim
  exact pos_of_mul_pos_right hmul (by linarith)

/-- For any `a < 1 / log 2`, eventually `a * log x ≤ x * M'(x)`. -/
theorem eventually_le_mul_divisorChainMainTermDeriv {a : ℝ} (ha : a < 1 / Real.log 2) :
    ∀ᶠ x : ℝ in Filter.atTop, a * Real.log x ≤ x * divisorChainMainTermDeriv x := by
  filter_upwards [tendsto_divisorChainMainTermDeriv_mul_div_log (Ioi_mem_nhds ha),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hLx
  exact (le_div_iff₀ hLx).1 hx.le

/-- For any `b > 1 / log 2`, eventually `x * M'(x) ≤ b * log x`. -/
theorem eventually_mul_divisorChainMainTermDeriv_le {b : ℝ} (hb : 1 / Real.log 2 < b) :
    ∀ᶠ x : ℝ in Filter.atTop, x * divisorChainMainTermDeriv x ≤ b * Real.log x := by
  filter_upwards [tendsto_divisorChainMainTermDeriv_mul_div_log (Iio_mem_nhds hb),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hLx
  exact (div_le_iff₀ hLx).1 hx.le

/-- Eventually `M''(x) < 0` as `x → ∞`. -/
theorem eventually_divisorChainMainTermDeriv2_neg :
    ∀ᶠ x : ℝ in Filter.atTop, divisorChainMainTermDeriv2 x < 0 := by
  have hneg : -(1 / Real.log 2) < (0 : ℝ) := neg_lt_zero.2 (one_div_pos.2 (Real.log_pos one_lt_two))
  filter_upwards [tendsto_divisorChainMainTermDeriv2_mul_sq_div_log (Iio_mem_nhds hneg),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hx_lim hx1
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos (by linarith)
  have hmul : x ^ 2 * divisorChainMainTermDeriv2 x < 0 := by
    simpa using (div_lt_iff₀ hLx).1 hx_lim
  by_contra hge
  push Not at hge
  linarith [mul_nonneg hx2.le hge]

/-- For any `C > 1 / log 2`, eventually `-M''(x) ≤ C * log x / x ^ 2`. -/
theorem eventually_neg_divisorChainMainTermDeriv2_le {C : ℝ} (hC : 1 / Real.log 2 < C) :
    ∀ᶠ x : ℝ in Filter.atTop, -divisorChainMainTermDeriv2 x ≤ C * Real.log x / x ^ 2 := by
  filter_upwards [tendsto_divisorChainMainTermDeriv2_mul_sq_div_log (Ioi_mem_nhds (neg_lt_neg hC)),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hx_lim hx1
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos (by linarith)
  have hle : -C * Real.log x ≤ x ^ 2 * divisorChainMainTermDeriv2 x :=
    (le_div_iff₀ hLx).1 hx_lim.le
  rw [le_div_iff₀ hx2]
  linarith

/-- For any `c > 0` and `a < log c / log 2`, eventually `a * log x ≤ M(x) - M(x / c)`. -/
theorem eventually_mul_le_divisorChainMainTerm_sub {c a : ℝ} (hc : 0 < c)
    (ha : a < Real.log c / Real.log 2) :
    ∀ᶠ x : ℝ in Filter.atTop,
      a * Real.log x ≤ divisorChainMainTerm x - divisorChainMainTerm (x / c) := by
  filter_upwards [(tendsto_divisorChainMainTerm_sub_div_log hc) (Ioi_mem_nhds ha),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hLx
  exact (le_div_iff₀ hLx).1 hx.le

private lemma exists_slope_mainTerm {x y : ℝ} (hx : 1 < x) (hlt : x < y) :
    ∃ ξ ∈ Set.Ioo x y, divisorChainMainTermDeriv ξ =
      (divisorChainMainTerm y - divisorChainMainTerm x) / (y - x) :=
  exists_hasDerivAt_eq_slope divisorChainMainTerm divisorChainMainTermDeriv hlt
    (fun _ hz ↦
      (hasDerivAt_divisorChainMainTerm (hx.trans_le hz.left)).continuousAt.continuousWithinAt)
    fun _ hz ↦ hasDerivAt_divisorChainMainTerm (hx.trans hz.left)

private lemma exists_slope_mainTermDeriv {x y : ℝ} (hx : 1 < x) (hlt : x < y) :
    ∃ η ∈ Set.Ioo x y, divisorChainMainTermDeriv2 η =
      (divisorChainMainTermDeriv y - divisorChainMainTermDeriv x) / (y - x) :=
  exists_hasDerivAt_eq_slope divisorChainMainTermDeriv divisorChainMainTermDeriv2 hlt
    (fun _ hz ↦
      (hasDerivAt_divisorChainMainTermDeriv (hx.trans_le hz.left)).continuousAt.continuousWithinAt)
    fun _ hz ↦ hasDerivAt_divisorChainMainTermDeriv (hx.trans hz.left)

/-- Mean-value monotonicity of `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm` on
`[B₀, ∞)` whenever `1 < x` and `0 < divisorChainMainTermDeriv x` hold on `[B₀, ∞)`. -/
theorem divisorChainMainTerm_mono_on_ge {B₀ : ℝ}
    (hderiv_pos : ∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x)
    {x y : ℝ} (hx : B₀ ≤ x) (hxy : x ≤ y) :
    divisorChainMainTerm x ≤ divisorChainMainTerm y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  rcases exists_slope_mainTerm (hderiv_pos hx).left hlt with ⟨ξ, hξ, hslope⟩
  have hξ_pos := (hderiv_pos (hx.trans hξ.left.le)).right
  rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; nlinarith [sub_pos.2 hlt]

private lemma mainTermDeriv_anti_on_ge {B₀ : ℝ}
    (hderiv2_neg : ∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0)
    {x y : ℝ} (hx : B₀ ≤ x) (hxy : x ≤ y) :
    divisorChainMainTermDeriv y ≤ divisorChainMainTermDeriv x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  rcases exists_slope_mainTermDeriv (hderiv2_neg hx).left hlt with ⟨η, hη, hslope⟩
  have hη_neg := (hderiv2_neg (hx.trans hη.left.le)).right
  rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; nlinarith [sub_pos.2 hlt]

/-- Concavity tangent inequality `M(x) ≤ M(y) - (y - x) * M'(y)` on `[B₀, ∞)` whenever `1 < x` and
`M''(x) < 0` on `[B₀, ∞)`. -/
theorem divisorChainMainTerm_concave_on_ge {B₀ : ℝ}
    (hderiv2_neg : ∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0)
    {x y : ℝ} (hx : B₀ ≤ x) (hxy : x ≤ y) :
    divisorChainMainTerm x ≤
      divisorChainMainTerm y - (y - x) * divisorChainMainTermDeriv y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
  rcases exists_slope_mainTerm (hderiv2_neg hx).left hlt with ⟨ξ, hξ, hslope⟩
  have hξ_ge := mainTermDeriv_anti_on_ge hderiv2_neg (hx.trans hξ.left.le) hξ.right.le
  rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; nlinarith [sub_pos.2 hlt]

/-- Second-order Taylor lower bound
`M(m) - k * M'(m) - (4 * C * log m / m ^ 2) * k ^ 2 ≤ M(m - k)` for `0 ≤ k ≤ m / 2` and
`B₀ ≤ m / 2`, assuming `0 < C` and `1 < x ∧ -M''(x) ≤ C * log x / x ^ 2` for all `x ≥ B₀`. -/
theorem divisorChainMainTerm_sub_quad_ge {B₀ C : ℝ} (hC : 0 < C)
    (hderiv2_bd : ∀ {x : ℝ}, B₀ ≤ x →
      1 < x ∧ -divisorChainMainTermDeriv2 x ≤ C * Real.log x / x ^ 2)
    {m k : ℝ} (hm2 : B₀ ≤ m / 2) (hk0 : 0 ≤ k) (hkm : k ≤ m / 2) :
    divisorChainMainTerm m - k * divisorChainMainTermDeriv m -
      (4 * C * Real.log m / m ^ 2) * k ^ 2 ≤
        divisorChainMainTerm (m - k) := by
  rcases eq_or_lt_of_le hk0 with rfl | hk_pos; · simp
  have hlt : m - k < m := by linarith
  have hm_ge : B₀ ≤ m - k := by linarith
  rcases exists_slope_mainTerm (hderiv2_bd hm_ge).left hlt with ⟨ξ, hξ, hslope⟩
  rcases exists_slope_mainTermDeriv (hderiv2_bd (hm_ge.trans hξ.left.le)).left hξ.right with
    ⟨η, hη, hslope'⟩
  have hm2_gt1 : 1 < m / 2 := (hderiv2_bd hm2).left
  have hη_bd := hderiv2_bd (hm2.trans (by linarith [hξ.left, hη.left, hkm] : m / 2 ≤ η))
  have hm_pos : 0 < m := by linarith
  have hlog_η : Real.log η ≤ Real.log m :=
    Real.log_le_log (by linarith [hη_bd.left]) hη.right.le
  have hlog_m0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hη2 : m ^ 2 / 4 ≤ η ^ 2 := by nlinarith [hξ.left, hη.left, hkm]
  have hneg_d2 : -divisorChainMainTermDeriv2 η ≤ 4 * C * Real.log m / m ^ 2 :=
    hη_bd.right.trans <| calc
      C * Real.log η / η ^ 2
          ≤ C * Real.log m / η ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_η hC.le) (sq_nonneg η)
      _ ≤ C * Real.log m / (m ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by positivity)
          (_root_.div_pos (sq_pos_of_pos hm_pos) (by norm_num)) hη2
      _ = 4 * C * Real.log m / m ^ 2 := by ring
  have hdiff_slope : divisorChainMainTermDeriv ξ - divisorChainMainTermDeriv m =
      (m - ξ) * (-divisorChainMainTermDeriv2 η) := by
    rw [eq_div_iff (sub_ne_zero.2 hξ.right.ne')] at hslope'; linarith
  have hderiv_diff_le : divisorChainMainTermDeriv ξ - divisorChainMainTermDeriv m ≤
      k * (4 * C * Real.log m / m ^ 2) := by
    have h1 : (m - ξ) * (-divisorChainMainTermDeriv2 η) ≤
        (m - ξ) * (4 * C * Real.log m / m ^ 2) :=
      mul_le_mul_of_nonneg_left hneg_d2 (by linarith [hξ.right])
    have h2 : (m - ξ) * (4 * C * Real.log m / m ^ 2) ≤
        k * (4 * C * Real.log m / m ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hξ.left]) (by positivity)
    exact hdiff_slope ▸ h1.trans h2
  have hM_diff : divisorChainMainTerm m - divisorChainMainTerm (m - k) =
      k * divisorChainMainTermDeriv ξ := by
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; linarith
  nlinarith [mul_le_mul_of_nonneg_left hderiv_diff_le hk_pos.le]

example :
    ∃ B₀ C : ℝ, 0 < C ∧
      (∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x) ∧
      (∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0) ∧
      (∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ -divisorChainMainTermDeriv2 x ≤ C * Real.log x / x ^ 2) := by
  let C : ℝ := 2 / Real.log 2
  have hC : 1 / Real.log 2 < C :=
    div_lt_div_of_pos_right one_lt_two (Real.log_pos one_lt_two)
  have hC_pos : 0 < C := by positivity
  have hEv := (Filter.eventually_gt_atTop (1 : ℝ)).and
    (eventually_divisorChainMainTermDeriv_pos.and
      (eventually_divisorChainMainTermDeriv2_neg.and
        (eventually_neg_divisorChainMainTermDeriv2_le hC)))
  rcases Filter.eventually_atTop.1 hEv with ⟨B₀, hB₀⟩
  refine ⟨B₀, C, hC_pos, ?_, ?_, ?_⟩
  · intro x hx
    rcases hB₀ x hx with ⟨hx1, hdp, _, _⟩
    exact ⟨hx1, hdp⟩
  · intro x hx
    rcases hB₀ x hx with ⟨hx1, _, hd2n, _⟩
    exact ⟨hx1, hd2n⟩
  · intro x hx
    rcases hB₀ x hx with ⟨hx1, _, _, hd2b⟩
    exact ⟨hx1, hd2b⟩

/-! ### 4. Asymptotic tail bounds and half-step saddle-point matching -/

/-- Tail decay at `x / c` for `2 < c`:
`(1 + x * log x) * exp (M (x / c) - M x) =o[atTop] (log (log x) / log x)`. -/
theorem isLittleO_divisorChainMainTerm_div_tail {c : ℝ} (hc : 2 < c) :
    (fun x : ℝ ↦
      (1 + x * Real.log x) * Real.exp (divisorChainMainTerm (x / c) - divisorChainMainTerm x))
      =o[Filter.atTop] fun x : ℝ ↦ Real.log (Real.log x) / Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < c := by linarith
  have hratio : 1 < Real.log c / Real.log 2 :=
    (one_lt_div hlog2).2 (Real.log_lt_log zero_lt_two hc)
  let α : ℝ := (1 + Real.log c / Real.log 2) / 2
  have hα_gt : 1 < α := by dsimp only [α]; linarith
  have hα_lt : α < Real.log c / Real.log 2 := by dsimp only [α]; linarith
  have hnum_lim : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log x) ^ 1 / x ^ α + (Real.log x) ^ 2 / x ^ (α - 1))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_rpow 1 (by linarith)).add
      (tendsto_log_pow_div_rpow 2 (by linarith))
  have hmaj_lim : Filter.Tendsto
      (fun x : ℝ ↦ ((Real.log x) ^ 1 / x ^ α + (Real.log x) ^ 2 / x ^ (α - 1)) /
        Real.log (Real.log x))
      Filter.atTop (𝓝 0) :=
    hnum_lim.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hquot_lim : Filter.Tendsto
      (fun x : ℝ ↦ ((1 + x * Real.log x) *
        Real.exp (divisorChainMainTerm (x / c) - divisorChainMainTerm x)) /
        (Real.log (Real.log x) / Real.log x))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        Real.tendsto_log_atTop.eventually_gt_atTop 0,
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with
        x hx hLx hLLx
      dsimp only [Function.comp_def] at hLLx
      positivity
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        eventually_mul_le_divisorChainMainTerm_sub hc_pos hα_lt,
        Real.tendsto_log_atTop.eventually_gt_atTop 0,
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with
        x hx hsub hLx hLLx
      dsimp only [Function.comp_def] at hLLx
      have hexp_le : Real.exp (divisorChainMainTerm (x / c) - divisorChainMainTerm x) ≤
          x ^ (-α) := by
        rw [Real.rpow_def_of_pos hx, mul_comm]
        exact Real.exp_le_exp.2 (by linarith)
      have hsplit : ((1 + x * Real.log x) * x ^ (-α)) /
          (Real.log (Real.log x) / Real.log x) =
          ((Real.log x) ^ 1 / x ^ α + (Real.log x) ^ 2 / x ^ (α - 1)) /
            Real.log (Real.log x) := by
        have hrpow_sub : x * x ^ (-α) = (x ^ (α - 1))⁻¹ := by
          rw [← Real.rpow_neg hx.le, ← Real.rpow_one_add' hx.le (by linarith)]
          congr 1; ring
        rw [Real.rpow_neg hx.le, ← div_eq_mul_inv]
        calc ((1 + x * Real.log x) * (x ^ α)⁻¹) / (Real.log (Real.log x) / Real.log x)
            = ((Real.log x) ^ 1 / x ^ α + (x * (x ^ α)⁻¹) * (Real.log x) ^ 2) /
                Real.log (Real.log x) := by
              field_simp [hLx.ne', hLLx.ne']
          _ = _ := by
              rw [← Real.rpow_neg hx.le, hrpow_sub]; ring
      rw [← hsplit]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        (_root_.div_pos hLLx hLx).le
  refine Asymptotics.isLittleO_of_tendsto' ?_ hquot_lim
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with
    x hLx hLLx hg
  dsimp only [Function.comp_def] at hLLx
  exfalso
  exact (_root_.div_pos hLLx hLx).ne' hg

/-- Quadratic Taylor remainder asymptotic limit:
`((log x / x ^ 2) / (1 - exp (-M'(x))) ^ 2) * log x → (log 2) ^ 2` as `x → ∞`. -/
theorem tendsto_divisorChainMainTermDeriv_quad_rem :
    Filter.Tendsto
      (fun x : ℝ ↦
        ((Real.log x / x ^ 2) / (1 - Real.exp (-divisorChainMainTermDeriv x)) ^ 2) *
          Real.log x)
      Filter.atTop (𝓝 ((Real.log 2) ^ 2)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[≠] 0) (𝓝 1) := by
    refine hderiv.tendsto_slope_zero.congr fun t ↦ ?_
    simp [div_eq_mul_inv, mul_comm]
  have hd_within : Filter.Tendsto divisorChainMainTermDeriv Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_divisorChainMainTermDeriv_zero,
      eventually_divisorChainMainTermDeriv_pos.mono fun _ h ↦ h.ne'⟩
  have hratio1 : Filter.Tendsto
      (fun x : ℝ ↦ (1 - Real.exp (-divisorChainMainTermDeriv x)) / divisorChainMainTermDeriv x)
      Filter.atTop (𝓝 1) := hslope.comp hd_within
  have hratio2 : Filter.Tendsto
      (fun x : ℝ ↦ (divisorChainMainTermDeriv x /
        (1 - Real.exp (-divisorChainMainTermDeriv x))) ^ 2)
      Filter.atTop (𝓝 1) := by
    simpa using (hratio1.inv₀ one_ne_zero).pow 2
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hfront : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log x / (x * divisorChainMainTermDeriv x)) ^ 2)
      Filter.atTop (𝓝 ((Real.log 2) ^ 2)) := by
    have hinv := tendsto_divisorChainMainTermDeriv_mul_div_log.inv₀ (one_div_ne_zero hlog2)
    rw [one_div, inv_inv] at hinv
    simpa [inv_div] using hinv.pow 2
  have hprod := hfront.mul hratio2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    eventually_divisorChainMainTermDeriv_pos] with x hx1 hdx
  have hx0 : x ≠ 0 := by linarith
  have hexp_ne : 1 - Real.exp (-divisorChainMainTermDeriv x) ≠ 0 :=
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hdx))).ne'
  field_simp [hx0, hdx.ne', hexp_ne]

/-- Quadratic Taylor remainder decay:
`(log x / x ^ 2) / (1 - exp (-M'(x))) ^ 2 =o[atTop] (log (log x) / log x)`. -/
theorem isLittleO_divisorChainMainTermDeriv_quad_rem :
    (fun x : ℝ ↦ (Real.log x / x ^ 2) / (1 - Real.exp (-divisorChainMainTermDeriv x)) ^ 2)
      =o[Filter.atTop] fun x : ℝ ↦ Real.log (Real.log x) / Real.log x := by
  have hquot : Filter.Tendsto
      (fun x : ℝ ↦ ((Real.log x / x ^ 2) / (1 - Real.exp (-divisorChainMainTermDeriv x)) ^ 2) /
        (Real.log (Real.log x) / Real.log x))
      Filter.atTop (𝓝 0) := by
    refine (tendsto_divisorChainMainTermDeriv_quad_rem.div_atTop
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with
      x hx1 hLLx
    dsimp only [Function.comp_def] at hLLx ⊢
    have hLx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    field_simp [hLx, hLLx.ne']
  refine Asymptotics.isLittleO_of_tendsto' ?_ hquot
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with
    x hLx hLLx hg
  dsimp only [Function.comp_def] at hLLx
  exfalso
  exact (_root_.div_pos hLLx hLx).ne' hg

private lemma half_step_mainTerm_diff_le {m_val n_val L Λ δL δΛ : ℝ}
    (hc : 0 < Real.log 2) (hL : 1 < L) (hΛ : 0 < Λ) (hq17 : Λ / L ≤ 1 / 17)
    (hL_eq : Real.log n_val = L) (hΛ_eq : Real.log (Real.log n_val) = Λ)
    (hLm_eq : Real.log m_val = L - Real.log 2 + δL)
    (hΛm_eq : Real.log (Real.log m_val) = Λ - Real.log 2 / L + δΛ)
    (hδL : |δL| ≤ 8 * (Λ / L)) (hLδL : L * |δL| ≤ Λ / L)
    (hδΛ : |δΛ| ≤ 9 * (Λ / L)) (hLδΛ : L * |δΛ| ≤ 9 * (Λ / L)) (hinvL : L⁻¹ ≤ Λ / L) :
    |divisorChainMainTerm m_val - divisorChainMainTerm n_val +
        (L - Λ - Real.log 2 + Real.log (Real.log 2))| ≤
      (1 + 34 / Real.log 2 + Real.log 2 / 2 + |Real.log (Real.log 2) - Real.log 2| +
        34 + 17 / (2 * Real.log 2) +
        8 * |-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2| +
        9 * |Real.log (Real.log 2) / Real.log 2|) * (Λ / L) := by
  let c := Real.log 2; let k := Real.log (Real.log 2); let q := Λ / L; let η := δL - δΛ
  have hc0 : c ≠ 0 := hc.ne'; have hq0 : 0 ≤ q := _root_.div_nonneg hΛ.le (by linarith)
  have hinvL2 : L⁻¹ ^ 2 ≤ q := by
    rw [sq]
    exact (mul_le_of_le_one_left (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ hL.le)).trans hinvL
  have hη : |η| ≤ 17 * q := (abs_sub _ _).trans (by linarith)
  have hη1 : |η| ≤ 1 := hη.trans (by linarith)
  have hLη : L * |η| ≤ 17 * q :=
    (mul_le_mul_of_nonneg_left (abs_sub _ _) (by linarith)).trans (by linarith)
  have hΛη : Λ * |η| ≤ 17 * q := (mul_le_mul_of_nonneg_right
    ((div_le_one (by linarith : 0 < L)).1 (hq17.trans (by norm_num))) (abs_nonneg _)).trans hLη
  have hηL : |η / L| ≤ 17 * q := by
    rw [abs_div, abs_of_pos (by linarith : 0 < L)]
    exact (_root_.div_le_self (abs_nonneg _) hL.le).trans hη
  have hη2 : η ^ 2 ≤ 17 * q := by
    rw [← sq_abs, sq]; exact (mul_le_mul_of_nonneg_right hη1 (abs_nonneg _)).trans (by linarith)
  have halg : divisorChainMainTerm m_val - divisorChainMainTerm n_val + (L - Λ - c + k) =
      (-q + (L * η - Λ * η) / c) + ((c / 2) * L⁻¹ ^ 2 + (k - c) * L⁻¹ + η / L - η) +
        (η ^ 2 / (2 * c) + (-(1 / 2 : ℝ) + (1 + k) / c) * δL - (k / c) * δΛ) := by
    rw [divisorChainMainTerm_def, divisorChainMainTerm_def, hΛm_eq, hLm_eq, hΛ_eq, hL_eq]
    dsimp only [q, η, c, k]; field_simp [hc0, (by linarith : L ≠ 0)]; ring
  have hA : |-q + (L * η - Λ * η) / c| ≤ (1 + 34 / c) * q := by
    calc |-q + (L * η - Λ * η) / c| ≤ |-q| + |(L * η - Λ * η) / c| := abs_add_le _ _
      _ = q + |L * η - Λ * η| / c := by rw [abs_neg, abs_of_nonneg hq0, abs_div, abs_of_pos hc]
      _ ≤ q + (L * |η| + Λ * |η|) / c := by
          gcongr; exact (abs_sub _ _).trans
            (by rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < L), abs_of_pos hΛ])
      _ ≤ q + (17 * q + 17 * q) / c := by gcongr
      _ = (1 + 34 / c) * q := by ring
  have hB : |(c / 2) * L⁻¹ ^ 2 + (k - c) * L⁻¹ + η / L - η| ≤
      (c / 2 + |k - c| + 34) * q := by
    have t1 := abs_sub ((c / 2) * L⁻¹ ^ 2 + (k - c) * L⁻¹ + η / L) η
    have t2 := abs_add_le ((c / 2) * L⁻¹ ^ 2 + (k - c) * L⁻¹) (η / L)
    have t3 := abs_add_le ((c / 2) * L⁻¹ ^ 2) ((k - c) * L⁻¹)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2), abs_of_nonneg (sq_nonneg L⁻¹),
      abs_of_nonneg (inv_nonneg.2 (by linarith : 0 ≤ L))] at t3
    have h1 := mul_le_mul_of_nonneg_left hinvL2 (by positivity : 0 ≤ c / 2)
    have h2 := mul_le_mul_of_nonneg_left hinvL (abs_nonneg (k - c))
    linarith only [t1, t2, t3, h1, h2, hηL, hη]
  have hC : |η ^ 2 / (2 * c) + (-(1 / 2 : ℝ) + (1 + k) / c) * δL - (k / c) * δΛ| ≤
      (17 / (2 * c) + 8 * |-(1 / 2 : ℝ) + (1 + k) / c| + 9 * |k / c|) * q := by
    have t1 := abs_sub (η ^ 2 / (2 * c) + (-(1 / 2 : ℝ) + (1 + k) / c) * δL) ((k / c) * δΛ)
    have t2 := abs_add_le (η ^ 2 / (2 * c)) ((-(1 / 2 : ℝ) + (1 + k) / c) * δL)
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg η), abs_of_pos (by positivity : 0 < 2 * c)] at t2
    rw [abs_mul] at t1
    have h1 : η ^ 2 / (2 * c) ≤ (17 / (2 * c)) * q :=
      (div_le_div_of_nonneg_right hη2 (by positivity)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hδL (abs_nonneg (-(1 / 2 : ℝ) + (1 + k) / c))
    have h3 := mul_le_mul_of_nonneg_left hδΛ (abs_nonneg (k / c))
    linarith only [t1, t2, h1, h2, h3]
  have hsum :
      |-q + (L * η - Λ * η) / c + ((c / 2) * L⁻¹ ^ 2 + (k - c) * L⁻¹ + η / L - η) +
          (η ^ 2 / (2 * c) + (-(1 / 2 : ℝ) + (1 + k) / c) * δL - (k / c) * δΛ)| ≤
        |-q + (L * η - Λ * η) / c| + |(c / 2) * L⁻¹ ^ 2 + (k - c) * L⁻¹ + η / L - η| +
          |η ^ 2 / (2 * c) + (-(1 / 2 : ℝ) + (1 + k) / c) * δL - (k / c) * δΛ| :=
    (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  rw [halg]
  calc _ ≤ _ := hsum
    _ ≤ (1 + 34 / c) * q + (c / 2 + |k - c| + 34) * q +
          (17 / (2 * c) + 8 * |-(1 / 2 : ℝ) + (1 + k) / c| + 9 * |k / c|) * q := by
        linarith only [hA, hB, hC]
    _ = _ := by dsimp only [c, k, q]; ring

private lemma half_step_deriv_diff_le {m_val L Λ δL δΛ : ℝ}
    (hc : 0 < Real.log 2) (hm_pos : 0 < m_val) (hL : 10 < L)
    (hΛ : |Real.log (Real.log 2)| + Real.log 2 + 4 < Λ) (hq17 : Λ / L ≤ 1 / 17)
    (hΛ_eq : Real.log L = Λ) (hLm_eq : Real.log m_val = L - Real.log 2 + δL)
    (hΛm_eq : Real.log (Real.log m_val) = Λ - Real.log 2 / L + δΛ)
    (hδL1 : |δL| ≤ 1) (hδL : |δL| ≤ 8 * (Λ / L)) (hδΛ1 : |δΛ| ≤ 1) :
    |Real.log (1 / divisorChainMainTermDeriv m_val) -
        (L - Λ - Real.log 2 + Real.log (Real.log 2))| ≤ 16 * (Λ / L) := by
  let w : ℝ := (Real.log m_val - L - Real.log (Real.log m_val) + Real.log (Real.log 2) -
    Real.log 2 / 2 + (Real.log (Real.log m_val) - Real.log (Real.log 2)) / Real.log m_val) / L
  have hc0 : Real.log 2 ≠ 0 := hc.ne'
  have hc1 : Real.log 2 < 1 :=
    (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
  have hk0 : 0 ≤ |Real.log (Real.log 2)| := abs_nonneg _
  have hΛ0 : 0 ≤ Λ := by linarith only [hΛ, hc, hk0]
  have hLm_ge : L / 2 ≤ Real.log m_val := by linarith only [hLm_eq, (abs_le.1 hδL1).left, hL, hc1]
  have hLm_pos : 0 < Real.log m_val := by linarith only [hLm_ge, hL]
  have hΛm_abs : |Real.log (Real.log m_val)| ≤ Λ + 2 := by
    have h1 : Real.log 2 / L ≤ 1 :=
      (div_le_one (by linarith only [hL])).2 (by linarith only [hL, hc1])
    have h2 : 0 ≤ Real.log 2 / L := _root_.div_nonneg hc.le (by linarith only [hL])
    rw [hΛm_eq]; exact abs_le.2 ⟨by linarith only [(abs_le.1 hδΛ1).left, h1, hΛ0],
      by linarith only [(abs_le.1 hδΛ1).right, h2]⟩
  have hquot_abs : |(Real.log (Real.log m_val) - Real.log (Real.log 2)) / Real.log m_val| ≤ Λ := by
    rw [abs_div, abs_of_pos hLm_pos, div_le_iff₀ hLm_pos]
    have hnum : |Real.log (Real.log m_val) - Real.log (Real.log 2)| ≤
        Λ + 2 + |Real.log (Real.log 2)| :=
      (abs_sub (Real.log (Real.log m_val)) (Real.log (Real.log 2))).trans
        (by linarith only [hΛm_abs])
    have h1 : Λ + 2 + |Real.log (Real.log 2)| ≤ Λ * 5 := by linarith only [hΛ, hc, hk0]
    have h2 := mul_le_mul_of_nonneg_left (by linarith only [hL] : 5 ≤ L / 2) hΛ0
    have h3 := mul_le_mul_of_nonneg_left hLm_ge hΛ0
    linarith only [hnum, h1, h2, h3]
  have hnum_abs : |Real.log m_val - L - Real.log (Real.log m_val) + Real.log (Real.log 2) -
      Real.log 2 / 2 + (Real.log (Real.log m_val) - Real.log (Real.log 2)) / Real.log m_val| ≤
      4 * Λ := by
    rw [show Real.log m_val - L - Real.log (Real.log m_val) + Real.log (Real.log 2) -
        Real.log 2 / 2 + (Real.log (Real.log m_val) - Real.log (Real.log 2)) / Real.log m_val =
        (-Real.log 2 + δL) - Real.log (Real.log m_val) + Real.log (Real.log 2) - Real.log 2 / 2 +
        (Real.log (Real.log m_val) - Real.log (Real.log 2)) / Real.log m_val by rw [hLm_eq]; ring]
    have ha1 := abs_add_le ((-Real.log 2 + δL) - Real.log (Real.log m_val) +
      Real.log (Real.log 2) - Real.log 2 / 2)
      ((Real.log (Real.log m_val) - Real.log (Real.log 2)) / Real.log m_val)
    have ha2 := abs_sub ((-Real.log 2 + δL) - Real.log (Real.log m_val) +
      Real.log (Real.log 2)) (Real.log 2 / 2)
    have ha3 := abs_add_le ((-Real.log 2 + δL) - Real.log (Real.log m_val)) (Real.log (Real.log 2))
    have ha4 := abs_sub (-Real.log 2 + δL) (Real.log (Real.log m_val))
    have ha5 := abs_add_le (-Real.log 2) δL
    rw [abs_neg, abs_of_pos hc] at ha5; rw [abs_of_pos (by positivity : 0 < Real.log 2 / 2)] at ha2
    linarith only [ha1, ha2, ha3, ha4, ha5, hΛm_abs, hquot_abs, hδL1, hΛ, hc, hc1, hk0]
  have hw_abs : |w| ≤ 4 * (Λ / L) := by
    dsimp only [w]; rw [abs_div, abs_of_pos (by linarith only [hL] : 0 < L)]
    exact (div_le_div_of_nonneg_right hnum_abs (by linarith only [hL])).trans_eq (by ring)
  have hw_half : |w| ≤ 1 / 2 := hw_abs.trans (by linarith only [hq17])
  have hw_pos : 0 < 1 + w := by linarith only [(abs_le.1 hw_half).left]
  have hg_eq : divisorChainMainTermDeriv m_val = ((L / Real.log 2) * (1 + w)) / m_val := by
    rw [divisorChainMainTermDeriv_def]; dsimp only [w]
    field_simp [hc0, (by linarith only [hL] : L ≠ 0), hLm_pos.ne', hm_pos.ne']; ring
  have hg_pos : 0 < (L / Real.log 2) * (1 + w) :=
    mul_pos (_root_.div_pos (by linarith only [hL]) hc) hw_pos
  have hlog_eq : Real.log (1 / divisorChainMainTermDeriv m_val) -
      (L - Λ - Real.log 2 + Real.log (Real.log 2)) = δL - Real.log (1 + w) := by
    rw [hg_eq, one_div_div, Real.log_div hm_pos.ne' hg_pos.ne',
      Real.log_mul (_root_.div_pos (by linarith only [hL]) hc).ne' hw_pos.ne',
      Real.log_div (by linarith only [hL] : L ≠ 0) hc0, hΛ_eq, hLm_eq]; ring
  rw [hlog_eq]
  have hlogw : |Real.log (1 + w)| ≤ 2 * |w| := abs_log_one_add_le hw_half
  calc |δL - Real.log (1 + w)| ≤ |δL| + |Real.log (1 + w)| := abs_sub _ _
    _ ≤ 8 * (Λ / L) + 2 * |w| := by gcongr
    _ ≤ 16 * (Λ / L) := by linarith only [hw_abs]

/-- **Half-step saddle-point matching**: there exists `C₀' > 0` such that eventually for `n : ℕ`
with `m = n / 2 - 1`,
`|M(m) + log (1 / M'(m)) - M(n)| ≤ C₀' * (log (log n) / log n)`. -/
theorem eventually_divisorChainMainTerm_half_step :
    ∃ C₀' > 0, ∀ᶠ n : ℕ in Filter.atTop,
      |divisorChainMainTerm ((n / 2 - 1 : ℕ) : ℝ) +
          Real.log (1 / divisorChainMainTermDeriv ((n / 2 - 1 : ℕ) : ℝ)) -
          divisorChainMainTerm (n : ℝ)| ≤
        C₀' * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
  let c : ℝ := Real.log 2; let k : ℝ := Real.log (Real.log 2)
  have hc_pos : 0 < c := Real.log_pos one_lt_two
  have hc1 : c < 1 := (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
  have hL_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hΛ_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hL_nat
  have hL_div_n : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    refine ((tendsto_log_pow_div_rpow 2 one_pos).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _; rw [Function.comp_apply, Real.rpow_one]
  let C_M : ℝ := 1 + 34 / c + c / 2 + |k - c| + 34 + 17 / (2 * c) +
    8 * |-(1 / 2 : ℝ) + (1 + k) / c| + 9 * |k / c|
  refine ⟨C_M + 16, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 10, hL_nat.eventually_gt_atTop 10,
    hΛ_nat.eventually_gt_atTop (max (|k| + c + 4) 1),
    tendsto_nat_log_log_div_log (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 17)),
    hL_div_n (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hLn hΛn hq17 hL2n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let L := Real.log (n : ℝ); let Λ := Real.log (Real.log (n : ℝ))
  let q := Λ / L; let m : ℕ := n / 2 - 1
  have hLn_gt1 : 1 < L := by linarith only [hLn]
  have hΛn_ge1 : 1 ≤ Λ := le_trans (le_max_right _ _) hΛn.le
  have hq0 : 0 ≤ q := _root_.div_nonneg (by linarith only [hΛn_ge1]) (by linarith only [hLn])
  have hm_bounds : (n : ℝ) / 2 - 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ (n : ℝ) / 2 - 1 := by
    have hcast : (m : ℝ) = ((n / 2 : ℕ) : ℝ) - 1 := by
      dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ n / 2), Nat.cast_one]
    have hdiv : 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_add_mod n 2
    have hrem : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : n % 2 ≤ 1)
    constructor <;> linarith only [hcast, hdiv, hrem]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    linarith only [hm_bounds.left, show (10 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hL2_le : L ^ 2 ≤ (n : ℝ) / 8 := by
    have : L ^ 2 / (n : ℝ) ≤ 1 / 8 := hL2n; rw [div_le_iff₀ hn_pos] at this; linarith only [this]
  have hinvL_le_q : L⁻¹ ≤ q := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hΛn_ge1 (by linarith only [hLn])
  have hinvn_le_L2 : (n : ℝ)⁻¹ ≤ L⁻¹ ^ 2 / 8 := by
    rw [inv_eq_one_div, inv_eq_one_div, div_pow, one_pow, div_div,
      one_div_le hn_pos (by positivity)]
    linarith only [hL2_le]
  let δL := Real.log (m : ℝ) - (L - c); let δΛ := Real.log (Real.log (m : ℝ)) - (Λ - c / L)
  have hδL_abs : |δL| ≤ 8 / (n : ℝ) := by
    let u := (m : ℝ) / ((n : ℝ) / 2) - 1
    have hu_abs : |u| ≤ 4 / (n : ℝ) := by
      have hid : u = ((m : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2) := by
        dsimp only [u]; field_simp [hn_pos.ne']
      have h1 : (-4 : ℝ) / (n : ℝ) ≤ ((m : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2) := by
        rw [div_le_div_iff₀ hn_pos (by linarith only [hn_pos])]
        nlinarith only [hm_bounds.left, hn_pos]
      have h2 : ((m : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2) ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [hn_pos]) hn_pos]
        nlinarith only [hm_bounds.right, hn_pos]
      rw [hid]; exact abs_le.2 ⟨by
        linarith only [h1, show -(4 / (n : ℝ)) = (-4 : ℝ) / (n : ℝ) by ring], h2⟩
    have hu_half : |u| ≤ 1 / 2 := hu_abs.trans (by
      rw [div_le_iff₀ hn_pos]
      linarith only [show (8 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 8 ≤ n)])
    have hδL_eq : δL = Real.log (1 + u) := by
      have hmul : (m : ℝ) = ((n : ℝ) / 2) * (1 + u) := by
        dsimp only [u]; field_simp [hn_pos.ne']; ring
      dsimp only [δL, L, c]
      rw [hmul, Real.log_mul (by linarith only [hn_pos] : (0 : ℝ) < (n : ℝ) / 2).ne'
        (by linarith only [(abs_le.1 hu_half).left] : 0 < 1 + u).ne',
        Real.log_div hn_pos.ne' two_ne_zero]; ring
    rw [hδL_eq]; exact (abs_log_one_add_le hu_half).trans
      ((mul_le_mul_of_nonneg_left hu_abs zero_le_two).trans_eq (by ring))
  have hδL_le_1 : |δL| ≤ 1 := hδL_abs.trans (by
    rw [div_le_one hn_pos]; exact_mod_cast (by omega : 8 ≤ n))
  have hinvL2_le_q : L⁻¹ ^ 2 ≤ q := by
    rw [sq]
    exact (mul_le_of_le_one_left (inv_nonneg.2 (by linarith only [hLn]))
      (inv_le_one_of_one_le₀ hLn_gt1.le)).trans hinvL_le_q
  have hδL_le_q : |δL| ≤ 8 * q := by
    have h1 := mul_le_mul_of_nonneg_left hinvn_le_L2 (by norm_num : (0 : ℝ) ≤ 8)
    linarith only [hδL_abs, show 8 / (n : ℝ) = 8 * (n : ℝ)⁻¹ by ring, h1, hinvL2_le_q, hq0]
  have hL_δL_le : L * |δL| ≤ q := by
    have h1 := mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hδL_abs)
      (by linarith only [hLn] : 0 ≤ L)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinvn_le_L2
      (by norm_num : (0 : ℝ) ≤ 8)) (by linarith only [hLn] : 0 ≤ L)
    have h3 : L * L⁻¹ ^ 2 = L⁻¹ := by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ (by linarith only [hLn] : L ≠ 0), one_mul]
    linarith only [h1, h2, h3, hinvL_le_q]
  have hv_abs : |(-c + δL) / L| ≤ 2 / L := by
    rw [abs_div, abs_of_pos (by linarith only [hLn] : 0 < L)]
    refine div_le_div_of_nonneg_right ?_ (by linarith only [hLn])
    have := abs_add_le (-c) δL; rw [abs_neg, abs_of_pos hc_pos] at this
    linarith only [this, hc1, hδL_le_1]
  have hv_half : |(-c + δL) / L| ≤ 1 / 2 :=
    hv_abs.trans (by rw [div_le_iff₀ (by linarith only [hLn])]; linarith only [hLn])
  have hδΛ_abs : |δΛ| ≤ 9 * L⁻¹ ^ 2 := by
    let v := (-c + δL) / L
    have hLm_eq : Real.log (m : ℝ) = L * (1 + v) := by
      dsimp only [v, δL]; field_simp [(by linarith only [hLn] : L ≠ 0)]; ring
    have hδΛ_eq : δΛ = δL / L + (Real.log (1 + v) - v) := by
      dsimp only [δΛ, Λ]
      rw [hLm_eq, Real.log_mul (by linarith only [hLn] : 0 < L).ne'
        (by linarith only [(abs_le.1 hv_half).left] : 0 < 1 + v).ne']; dsimp only [v]; ring
    have h1 : |δL / L| ≤ L⁻¹ ^ 2 := by
      rw [abs_div, abs_of_pos (by linarith only [hLn] : 0 < L), div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv] using hδL_abs)
        (by positivity)).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinvn_le_L2 (by norm_num)) (by positivity)).trans ?_)
      rw [show 8 * (L⁻¹ ^ 2 / 8) * L⁻¹ = L⁻¹ ^ 2 * L⁻¹ by ring]
      exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hLn_gt1.le)
        (sq_nonneg _)).trans_eq (mul_one _)
    have h2 : |Real.log (1 + v) - v| ≤ 8 * L⁻¹ ^ 2 :=
      (abs_log_one_add_sub_le hv_half).trans
        ((sq_abs v ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv_abs 2)
          (by norm_num)).trans_eq (by ring))
    exact hδΛ_eq ▸ (abs_add_le _ _).trans (by linarith only [h1, h2])
  have hδΛ_le_q : |δΛ| ≤ 9 * q := by linarith only [hδΛ_abs, hinvL2_le_q]
  have hδΛ_le_1 : |δΛ| ≤ 1 := by
    have : L⁻¹ ^ 2 ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hLn]
    linarith only [hδΛ_abs, this]
  have hL_δΛ_le : L * |δΛ| ≤ 9 * q := by
    have h1 := mul_le_mul_of_nonneg_left hδΛ_abs (by linarith only [hLn] : 0 ≤ L)
    have h2 : L * (9 * L⁻¹ ^ 2) = 9 * L⁻¹ := by
      rw [sq]; field_simp [(by linarith only [hLn] : L ≠ 0)]
    linarith only [h1, h2, hinvL_le_q]
  have hM_diff := half_step_mainTerm_diff_le (m_val := (m : ℝ)) (n_val := (n : ℝ)) hc_pos hLn_gt1
    (by linarith only [hΛn_ge1]) hq17 rfl rfl (by dsimp only [δL, c]; ring)
    (by dsimp only [δΛ, c]; ring) hδL_le_q hL_δL_le hδΛ_le_q hL_δΛ_le hinvL_le_q
  have hD_diff := half_step_deriv_diff_le hc_pos hm_pos hLn
    (lt_of_le_of_lt (le_max_left _ _) hΛn) hq17 rfl
    (by dsimp only [δL, c]; ring) (by dsimp only [δΛ, c]; ring) hδL_le_1 hδL_le_q hδΛ_le_1
  rw [show divisorChainMainTerm (m : ℝ) + Real.log (1 / divisorChainMainTermDeriv (m : ℝ)) -
      divisorChainMainTerm (n : ℝ) =
      (divisorChainMainTerm (m : ℝ) - divisorChainMainTerm (n : ℝ) + (L - Λ - c + k)) +
      (Real.log (1 / divisorChainMainTermDeriv (m : ℝ)) - (L - Λ - c + k)) by ring]
  exact (abs_add_le _ _).trans
    (by dsimp only [C_M, c, k, L, Λ, q]; linarith only [hM_diff, hD_diff])

end PaperLib.NumberTheory.DivisorPartition
