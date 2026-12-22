module

public import PaperLib.Analysis.SpecialFunctions.Kaniadakis

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Kaniadakis Deformed Exponential and Logarithm

Compatibility and bridge API for the one-parameter Kaniadakis deformed exponential `Real.kappaExp`
($\exp_\kappa$) and deformed logarithm `Real.kappaLog` ($\ln_\kappa$), factored onto the canonical
carriers `Real.kExp`, `Real.kLog`, and `Real.kExpPoly` in
`PaperLib.Analysis.SpecialFunctions.Kaniadakis` (`Real.kappaExp = Real.kExp`,
`Real.kappaExpPoly = Real.kExpPoly`, and `Real.kappaLog = Real.kLog` on $[0, \infty)$, preserving
real-power continuation on $(-\infty, 0)$).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Real.kappaExp`, `Real.kappaExp_eq_kExp`, `Real.kappaExp_def`, `Real.kappaExp_of_ne_zero`,
  `Real.kappaExp_zero_left`, `Real.kappaExp_zero_right`, `Real.kappaExp_pos`, `Real.kappaExp_neg`,
  `Real.kappaExp_neg_param`, `Real.kappaLog`, `Real.kappaLog_eq_kLog`, `Real.kappaLog_def`,
  `Real.kappaLog_of_ne_zero`, `Real.kappaLog_zero_left`, `Real.kappaLog_one`, `Real.kappaLog_inv`,
  `Real.kappaLog_neg_param`: definitions, canonical carrier identifications, and basic identities.
* `Real.kappaExp_eq_exp_arsinh_div`, `Real.kappaLog_eq_sinh_log_div`, `Real.kappaLog_kappaExp`,
  `Real.kappaExp_kappaLog`, `Real.kappaLog_eq_iff`, `Real.kappaLog_le_iff`,
  `Real.le_kappaLog_iff`, `Real.strictMono_kappaExp`, `Real.strictMonoOn_kappaLog`,
  `Real.range_kappaExp`: hyperbolic representations, mutual invertibility, and monotonicity.
* `Real.hasDerivAt_kappaExp`, `Real.deriv_kappaExp`, `Real.hasDerivAt_deriv_kappaExp`,
  `Real.contDiff_kappaExp`, `Real.continuous_kappaExp`, `Real.measurable_kappaExp`,
  `Real.hasDerivAt_kappaLog`, `Real.deriv_kappaLog`, `Real.hasDerivAt_deriv_kappaLog`,
  `Real.contDiffOn_kappaLog`, `Real.continuousOn_kappaLog`, `Real.measurable_kappaLog`:
  first and second derivatives, smoothness, continuity, and measurability.
* `Real.kappaExp_rpow`, `Real.kappaExp_pow`, `Real.kappaLog_mul`,
  `Real.kappaLog_eq_half_integral`, `Real.kappaExp_le_two_rpow`,
  `Real.tendsto_kappaExp_atTop`, `Real.tendsto_kappaExp_atBot`,
  `Real.tendsto_kappaLog_nhdsGT_zero`, `Real.tendsto_kappaLog_atTop`,
  `Real.tendsto_kappaExp_param_zero`, `Real.tendsto_kappaLog_param_zero`:
  power identities, deformed addition law, integral representation, growth bound, and limits.
* `Real.kappaExpPoly`, `Real.kappaExpPoly_eq_kExpPoly`, `Real.kappaExpPoly_def`,
  `Real.kappaExpPoly_zero`, `Real.kappaExpPoly_one`, `Real.kappaExpPoly_two`,
  `Real.kappaExpPoly_add_two`, `Real.iteratedDeriv_kappaExp_zero`, `Real.hasSum_kappaExp`:
  Kaniadakis Taylor polynomials, iterated derivatives at $0$, and convergent power series.
* `Real.kappaLog_one_two`, `Real.kappaExp_one_three_fourths`, `Real.not_kappaLog_mul_neg`:
  concrete evaluations and a negative-domain counterexample.

## References

* G. Kaniadakis, *Non-linear kinetics underlying generalized statistics*, Physica A **296**
  (2001), 405–425, doi:10.1016/S0378-4371(01)00184-4.
* G. Kaniadakis, *Statistical mechanics in the context of special relativity*, Phys. Rev. E **66**
  (2002), 056125, doi:10.1103/PhysRevE.66.056125.
* G. Kaniadakis, *Statistical mechanics in the context of special relativity. II*, Phys. Rev. E
  **72** (2005), 036108, doi:10.1103/PhysRevE.72.036108.
* Dionissios T. Hristopulos, Anastassia Baxevani, Giorgio Kaniadakis, *Stochastic Processes with
  Modified Lognormal Distribution Featuring Flexible Upper Tail*, arXiv:2505.14713 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology ContDiff

namespace Real

/-! ### Definitions, canonical identifications, and basic algebraic API -/

/-- Kaniadakis deformed exponential `exp_κ(y)`, equal to `exp y` when `κ = 0` and
`(√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ)` when `κ ≠ 0`. Factored onto `Real.kExp`. -/
@[expose]
def kappaExp (κ y : ℝ) : ℝ :=
  kExp κ y

/-- Identification of `Real.kappaExp` with the canonical carrier `Real.kExp`. -/
theorem kappaExp_eq_kExp (κ y : ℝ) : kappaExp κ y = kExp κ y :=
  rfl

/-- Unfolding formula for `Real.kappaExp`. -/
theorem kappaExp_def (κ y : ℝ) :
    kappaExp κ y = if κ = 0 then Real.exp y else (√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ) := by
  by_cases hκ : κ = 0
  · simp [kappaExp, hκ]
  · simp [kappaExp, hκ, kExp_eq_rpow hκ]

/-- Evaluation of `Real.kappaExp` for nonzero deformation parameter `κ ≠ 0`. -/
theorem kappaExp_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    kappaExp κ y = (√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ) :=
  kExp_eq_rpow hκ y

/-- At `κ = 0`, `Real.kappaExp 0 y` reduces to `Real.exp y`. -/
@[simp, grind =]
theorem kappaExp_zero_left (y : ℝ) : kappaExp 0 y = Real.exp y :=
  kExp_zero_param y

/-- At `y = 0`, `Real.kappaExp κ 0 = 1` for every `κ : ℝ`. -/
@[simp, grind =]
theorem kappaExp_zero_right (κ : ℝ) : kappaExp κ 0 = 1 :=
  kExp_zero κ

/-- Kaniadakis deformed logarithm `ln_κ(x)`, equal to `log x` when `κ = 0` and
`(x ^ κ - x ^ (-κ)) / (2 * κ)` when `κ ≠ 0`. Factored onto `Real.kLog` on `[0, ∞)`. -/
@[expose]
def kappaLog (κ x : ℝ) : ℝ :=
  if 0 ≤ x then kLog κ x else if κ = 0 then Real.log x else (x ^ κ - x ^ (-κ)) / (2 * κ)

/-- Identification of `Real.kappaLog` with the canonical carrier `Real.kLog` on `[0, ∞)`. -/
theorem kappaLog_eq_kLog {κ x : ℝ} (hx : 0 ≤ x) : kappaLog κ x = kLog κ x := by
  simp [kappaLog, hx]

/-- Unfolding formula for `Real.kappaLog`. -/
theorem kappaLog_def (κ x : ℝ) :
    kappaLog κ x = if κ = 0 then Real.log x else (x ^ κ - x ^ (-κ)) / (2 * κ) := by
  rw [kappaLog]
  split_ifs with hx hκ
  · simp [hκ]
  · rcases eq_or_lt_of_le hx with rfl | hpos
    · simp [kLog_def, zero_rpow hκ, zero_rpow (neg_ne_zero.mpr hκ)]
    · exact kLog_eq_rpow_div hκ hpos
  · rfl
  · rfl

/-- Evaluation of `Real.kappaLog` for nonzero deformation parameter `κ ≠ 0`. -/
theorem kappaLog_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    kappaLog κ x = (x ^ κ - x ^ (-κ)) / (2 * κ) := by
  simp [kappaLog_def, hκ]

/-- At `κ = 0`, `Real.kappaLog 0 x` reduces to `Real.log x`. -/
@[simp, grind =]
theorem kappaLog_zero_left (x : ℝ) : kappaLog 0 x = Real.log x := by
  simp [kappaLog_def]

/-- At `x = 1`, `Real.kappaLog κ 1 = 0` for every `κ : ℝ`. -/
@[simp, grind =]
theorem kappaLog_one (κ : ℝ) : kappaLog κ 1 = 0 := by
  rw [kappaLog_eq_kLog zero_le_one, kLog_one]

/-- Hyperbolic inverse-sine representation of `Real.kappaExp` for `κ ≠ 0`. -/
theorem kappaExp_eq_exp_arsinh_div {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    kappaExp κ y = Real.exp (Real.arsinh (κ * y) / κ) := by
  simp [kappaExp, kExp_def, kNum_def, hκ]

/-- Hyperbolic sine representation of `Real.kappaLog` for `κ ≠ 0` and `0 < x`. -/
theorem kappaLog_eq_sinh_log_div {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) :
    kappaLog κ x = Real.sinh (κ * Real.log x) / κ := by
  simp [kappaLog_eq_kLog hx.le, kLog_def, kDualNum_def, hκ]

/-- `Real.kappaExp κ y` is strictly positive for all `κ, y : ℝ`. -/
theorem kappaExp_pos (κ y : ℝ) : 0 < kappaExp κ y :=
  kExp_pos κ y

/-- Reciprocal identity `kappaExp κ (-y) = (kappaExp κ y)⁻¹`. -/
theorem kappaExp_neg (κ y : ℝ) : kappaExp κ (-y) = (kappaExp κ y)⁻¹ :=
  kExp_neg κ y

/-- Parameter parity `kappaExp (-κ) y = kappaExp κ y`. -/
theorem kappaExp_neg_param (κ y : ℝ) : kappaExp (-κ) y = kappaExp κ y :=
  kExp_neg_param κ y

/-- Reciprocal identity `kappaLog κ x⁻¹ = -kappaLog κ x` for `0 < x`. -/
theorem kappaLog_inv (κ : ℝ) {x : ℝ} (hx : 0 < x) : kappaLog κ x⁻¹ = -kappaLog κ x := by
  rw [kappaLog_eq_kLog (inv_pos.mpr hx).le, kappaLog_eq_kLog hx.le, kLog_inv]

/-- Parameter parity `kappaLog (-κ) x = kappaLog κ x` for all `κ, x : ℝ`. -/
theorem kappaLog_neg_param (κ x : ℝ) : kappaLog (-κ) x = kappaLog κ x := by
  by_cases hx : 0 ≤ x
  · rw [kappaLog_eq_kLog hx, kappaLog_eq_kLog hx, kLog_neg_param]
  · rw [kappaLog_def, kappaLog_def]
    by_cases hκ : κ = 0
    · simp [hκ]
    · simp only [hκ, neg_eq_zero, ↓reduceIte, neg_neg]
      ring

/-! ### Mutual invertibility, order equivalences, monotonicity, and range -/

/-- Left-inverse identity `kappaLog κ (kappaExp κ y) = y` for all `κ, y : ℝ`. -/
@[simp, grind =]
theorem kappaLog_kappaExp (κ y : ℝ) : kappaLog κ (kappaExp κ y) = y := by
  rw [kappaExp, kappaLog_eq_kLog (kExp_pos κ y).le, kLog_kExp]

/-- Right-inverse identity `kappaExp κ (kappaLog κ x) = x` for `0 < x`. -/
@[simp, grind =]
theorem kappaExp_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) : kappaExp κ (kappaLog κ x) = x := by
  rw [kappaExp, kappaLog_eq_kLog hx.le, kExp_kLog hx]

/-- `Real.kappaExp κ` is strictly increasing on `ℝ` for every `κ : ℝ`. -/
theorem strictMono_kappaExp (κ : ℝ) : StrictMono (kappaExp κ) :=
  strictMono_kExp κ

/-- `Real.kappaLog κ` is strictly increasing on `(0, ∞)` for every `κ : ℝ`. -/
theorem strictMonoOn_kappaLog (κ : ℝ) : StrictMonoOn (kappaLog κ) (Set.Ioi 0) :=
  (strictMonoOn_kLog κ).congr fun _ hx ↦ (kappaLog_eq_kLog hx.le).symm

/-- Equation equivalence `kappaLog κ x = y ↔ kappaExp κ y = x` for `0 < x`. -/
theorem kappaLog_eq_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    kappaLog κ x = y ↔ kappaExp κ y = x := by
  rw [kappaExp, kappaLog_eq_kLog hx.le]
  exact kLog_eq_iff κ hx y

/-- Order equivalence `kappaLog κ x ≤ y ↔ x ≤ kappaExp κ y` for `0 < x`. -/
theorem kappaLog_le_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    kappaLog κ x ≤ y ↔ x ≤ kappaExp κ y := by
  rw [kappaExp, kappaLog_eq_kLog hx.le]
  exact kLog_le_iff κ hx y

/-- Order equivalence `y ≤ kappaLog κ x ↔ kappaExp κ y ≤ x` for `0 < x`. -/
theorem le_kappaLog_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    y ≤ kappaLog κ x ↔ kappaExp κ y ≤ x := by
  rw [kappaExp, kappaLog_eq_kLog hx.le]
  exact le_kLog_iff κ hx y

/-- The range of `Real.kappaExp κ` is `(0, ∞)` for every `κ : ℝ`. -/
theorem range_kappaExp (κ : ℝ) : Set.range (kappaExp κ) = Set.Ioi 0 :=
  range_kExp κ

/-! ### Derivatives, smoothness, continuity, and measurability -/

/-- First derivative of `Real.kappaExp κ`: `d/dy exp_κ(y) = exp_κ(y) / √(1 + κ ^ 2 * y ^ 2)`. -/
theorem hasDerivAt_kappaExp (κ y : ℝ) :
    HasDerivAt (kappaExp κ) (kappaExp κ y / √(1 + κ ^ 2 * y ^ 2)) y :=
  hasDerivAt_kExp κ y

/-- Evaluation of `deriv (Real.kappaExp κ) y`. -/
theorem deriv_kappaExp (κ y : ℝ) :
    deriv (kappaExp κ) y = kappaExp κ y / √(1 + κ ^ 2 * y ^ 2) :=
  deriv_kExp κ y

/-- Derivative of `t ↦ kappaExp κ t / √(1 + κ ^ 2 * t ^ 2)`, giving the second derivative of
`Real.kappaExp κ`. -/
theorem hasDerivAt_deriv_kappaExp (κ y : ℝ) :
    HasDerivAt (fun t ↦ kappaExp κ t / √(1 + κ ^ 2 * t ^ 2))
      (kappaExp κ y * (√(1 + κ ^ 2 * y ^ 2) - κ ^ 2 * y) /
        (1 + κ ^ 2 * y ^ 2) ^ ((3 : ℝ) / 2)) y :=
  hasDerivAt_deriv_kExp κ y

/-- `Real.kappaExp κ` is `C^∞`-smooth on `ℝ` for every `κ : ℝ`. -/
theorem contDiff_kappaExp (κ : ℝ) : ContDiff ℝ ∞ (kappaExp κ) :=
  contDiff_kExp κ

/-- `Real.kappaExp κ` is continuous on `ℝ` for every `κ : ℝ`. -/
@[fun_prop]
theorem continuous_kappaExp (κ : ℝ) : Continuous (kappaExp κ) :=
  continuous_kExp κ

/-- `Real.kappaExp κ` is measurable for every `κ : ℝ`. -/
@[fun_prop]
theorem measurable_kappaExp (κ : ℝ) : Measurable (kappaExp κ) :=
  measurable_kExp κ

/-- First derivative of `Real.kappaLog κ` at `0 < x`. -/
theorem hasDerivAt_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kappaLog κ) ((x ^ κ + x ^ (-κ)) / (2 * x)) x := by
  have hev : kappaLog κ =ᶠ[𝓝 x] kLog κ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact kappaLog_eq_kLog ht.le
  refine ((hasDerivAt_kLog hx).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [cosh_eq, rpow_def_of_pos hx, rpow_def_of_pos hx, mul_comm κ (log x),
    show -(log x * κ) = log x * (-κ) by ring]
  ring

/-- Evaluation of `deriv (Real.kappaLog κ) x` for `0 < x`. -/
theorem deriv_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kappaLog κ) x = (x ^ κ + x ^ (-κ)) / (2 * x) :=
  (hasDerivAt_kappaLog κ hx).deriv

/-- Derivative of `t ↦ (t ^ κ + t ^ (-κ)) / (2 * t)` at `0 < x`, giving the second derivative
of `Real.kappaLog κ`. -/
theorem hasDerivAt_deriv_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ (t ^ κ + t ^ (-κ)) / (2 * t))
      (((κ - 1) * x ^ κ - (κ + 1) * x ^ (-κ)) / (2 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ κ) (κ * x ^ (κ - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-κ)) ((-κ) * x ^ (-κ - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  refine ((h1.add h2).div hden (by positivity)).congr_deriv ?_
  simp only [Pi.add_apply]
  rw [rpow_sub hx, rpow_sub hx, rpow_one]
  field_simp [hx.ne']
  ring

/-- `Real.kappaLog κ` is `C^∞`-smooth on `(0, ∞)` for every `κ : ℝ`. -/
theorem contDiffOn_kappaLog (κ : ℝ) : ContDiffOn ℝ ∞ (kappaLog κ) (Set.Ioi 0) :=
  (contDiffOn_kLog κ).congr fun _ hx ↦ kappaLog_eq_kLog hx.le

/-- `Real.kappaLog κ` is continuous on `(0, ∞)` for every `κ : ℝ`. -/
theorem continuousOn_kappaLog (κ : ℝ) : ContinuousOn (kappaLog κ) (Set.Ioi 0) :=
  (contDiffOn_kappaLog κ).continuousOn

/-- `Real.kappaLog κ` is measurable on `ℝ` for every `κ : ℝ`. -/
@[fun_prop]
theorem measurable_kappaLog (κ : ℝ) : Measurable (kappaLog κ) := by
  have hneg :
      Measurable (fun x : ℝ ↦ if κ = 0 then Real.log x else (x ^ κ - x ^ (-κ)) / (2 * κ)) := by
    by_cases hκ : κ = 0
    · simp only [hκ, ↓reduceIte]
      exact measurable_log
    · simp only [hκ, ↓reduceIte]
      exact ((measurable_id.pow_const κ).sub (measurable_id.pow_const (-κ))).div_const (2 * κ)
  exact Measurable.ite measurableSet_Ici (measurable_kLog κ) hneg

/-! ### Algebraic identities, integral representation, growth, and limits -/

/-- Real power law `(kappaExp κ y) ^ r = kappaExp (κ / r) (r * y)` for `r ≠ 0`. -/
theorem kappaExp_rpow (κ : ℝ) {r : ℝ} (hr : r ≠ 0) (y : ℝ) :
    kappaExp κ y ^ r = kappaExp (κ / r) (r * y) :=
  kExp_rpow κ hr y

/-- Natural power law `(kappaExp κ y) ^ n = kappaExp (κ / n) (n * y)` for `n ≠ 0`. -/
theorem kappaExp_pow (κ : ℝ) {n : ℕ} (hn : n ≠ 0) (y : ℝ) :
    kappaExp κ y ^ n = kappaExp (κ / n) (n * y) :=
  kExp_pow κ hn y

/-- Deformed multiplicative addition law for `Real.kappaLog` on `(0, ∞)`. -/
theorem kappaLog_mul (κ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kappaLog κ (x * y) =
      kappaLog κ x * √(1 + κ ^ 2 * kappaLog κ y ^ 2) +
        kappaLog κ y * √(1 + κ ^ 2 * kappaLog κ x ^ 2) := by
  rw [kappaLog_eq_kLog (mul_pos hx hy).le, kappaLog_eq_kLog hx.le, kappaLog_eq_kLog hy.le,
    kLog_mul hx hy, kAdd_eq_sqrt]

/-- Symmetric integral representation `kappaLog κ x = (1 / 2) * ∫ t in x⁻¹..x, t ^ (-κ - 1)`
for `0 < x`. -/
theorem kappaLog_eq_half_integral (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLog κ x = (1 / 2) * ∫ t in x⁻¹..x, t ^ (-κ - 1) := by
  rw [kappaLog_eq_kLog hx.le]
  exact kLog_eq_half_integral κ hx

/-- Polynomial upper bound `kappaExp κ y ≤ 2 ^ (1 / κ) * (1 + κ ^ 2 * y ^ 2) ^ (1 / (2 * κ))`
for `0 < κ`. -/
theorem kappaExp_le_two_rpow {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    kappaExp κ y ≤ 2 ^ (1 / κ) * (1 + κ ^ 2 * y ^ 2) ^ (1 / (2 * κ)) :=
  kExp_le_two_rpow hκ y

/-- Asymptotic limit `kappaExp κ y → +∞` as `y → +∞`. -/
theorem tendsto_kappaExp_atTop (κ : ℝ) : Tendsto (kappaExp κ) atTop atTop :=
  tendsto_kExp_atTop κ

/-- Asymptotic limit `kappaExp κ y → 0` as `y → -∞`. -/
theorem tendsto_kappaExp_atBot (κ : ℝ) : Tendsto (kappaExp κ) atBot (𝓝 0) :=
  tendsto_kExp_atBot κ

/-- Boundary limit `kappaLog κ x → -∞` as `x → 0⁺`. -/
theorem tendsto_kappaLog_nhdsGT_zero (κ : ℝ) : Tendsto (kappaLog κ) (𝓝[>] 0) atBot := by
  refine (tendsto_kLog_nhdsGT_zero_atBot κ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (kappaLog_eq_kLog hx.le).symm

/-- Asymptotic limit `kappaLog κ x → +∞` as `x → +∞`. -/
theorem tendsto_kappaLog_atTop (κ : ℝ) : Tendsto (kappaLog κ) atTop atTop := by
  refine (tendsto_kLog_atTop_atTop κ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (kappaLog_eq_kLog hx.le).symm

/-- Classical exponential limit `kappaExp κ y → exp y` as `κ → 0`. -/
theorem tendsto_kappaExp_param_zero (y : ℝ) :
    Tendsto (fun κ ↦ kappaExp κ y) (𝓝 0) (𝓝 (Real.exp y)) :=
  tendsto_kExp_param_zero y

/-- Classical logarithm limit `kappaLog κ x → log x` as `κ → 0` for `0 < x`. -/
theorem tendsto_kappaLog_param_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun κ ↦ kappaLog κ x) (𝓝 0) (𝓝 (Real.log x)) :=
  (tendsto_kLog_param_zero x).congr fun _ ↦ (kappaLog_eq_kLog hx.le).symm

/-! ### Taylor polynomials, ODE recurrence, and Taylor series -/

/-- Kaniadakis Taylor polynomial `P_n(κ)`: `1` for `n < 2` and
`∏ j ∈ Finset.Ico 1 n, (1 - (2 * j - n) * κ)` for `n ≥ 2`. Factored onto `Real.kExpPoly`. -/
@[expose]
def kappaExpPoly (n : ℕ) (κ : ℝ) : ℝ :=
  kExpPoly n κ

/-- Identification of `Real.kappaExpPoly` with `Real.kExpPoly`. -/
theorem kappaExpPoly_eq_kExpPoly (n : ℕ) (κ : ℝ) : kappaExpPoly n κ = kExpPoly n κ :=
  rfl

/-- Unfolding formula for `Real.kappaExpPoly`. -/
theorem kappaExpPoly_def (n : ℕ) (κ : ℝ) :
    kappaExpPoly n κ =
      if n < 2 then 1 else ∏ j ∈ Finset.Ico 1 n, (1 - (2 * (j : ℝ) - n) * κ) :=
  kExpPoly_def n κ

/-- Evaluation `kappaExpPoly 0 κ = 1`. -/
theorem kappaExpPoly_zero (κ : ℝ) : kappaExpPoly 0 κ = 1 :=
  kExpPoly_zero κ

/-- Evaluation `kappaExpPoly 1 κ = 1`. -/
theorem kappaExpPoly_one (κ : ℝ) : kappaExpPoly 1 κ = 1 :=
  kExpPoly_one κ

/-- Evaluation `kappaExpPoly 2 κ = 1`. -/
theorem kappaExpPoly_two (κ : ℝ) : kappaExpPoly 2 κ = 1 :=
  kExpPoly_two κ

/-- Two-step recurrence `kappaExpPoly (n + 2) κ = (1 - n ^ 2 * κ ^ 2) * kappaExpPoly n κ`. -/
theorem kappaExpPoly_add_two (n : ℕ) (κ : ℝ) :
    kappaExpPoly (n + 2) κ = (1 - (n : ℝ) ^ 2 * κ ^ 2) * kappaExpPoly n κ :=
  kExpPoly_add_two n κ

/-- Exact formula for the `n`-th derivative of `Real.kappaExp κ` at `0`:
`iteratedDeriv n (kappaExp κ) 0 = kappaExpPoly n κ`. -/
theorem iteratedDeriv_kappaExp_zero (n : ℕ) (κ : ℝ) :
    iteratedDeriv n (kappaExp κ) 0 = kappaExpPoly n κ :=
  iteratedDeriv_kExp_zero n κ

/-- Convergent Kaniadakis Taylor series `∑' n, kappaExpPoly n κ * y ^ n / n! = kappaExp κ y`
whenever `(κ * y) ^ 2 < 1`. -/
theorem hasSum_kappaExp {κ y : ℝ} (h : (κ * y) ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ kappaExpPoly n κ * y ^ n / (n ! : ℝ)) (kappaExp κ y) :=
  @hasSum_kExp κ y h

/-! ### Concrete evaluations and counterexample -/

/-- Exact evaluation `kappaLog 1 2 = 3 / 4`. -/
theorem kappaLog_one_two : kappaLog 1 2 = 3 / 4 := by
  rw [kappaLog_of_ne_zero one_ne_zero]
  norm_num

/-- Exact evaluation `kappaExp 1 (3 / 4) = 2`. -/
theorem kappaExp_one_three_fourths : kappaExp 1 (3 / 4) = 2 := by
  rw [← kappaLog_one_two]
  exact kappaExp_kappaLog 1 (by norm_num)

/-- Counterexample showing that the deformed addition law `kappaLog_mul` fails for negative
inputs. -/
theorem not_kappaLog_mul_neg :
    ∃ κ x y : ℝ, 0 < κ ∧ x < 0 ∧ y < 0 ∧
      kappaLog κ (x * y) ≠
        kappaLog κ x * √(1 + κ ^ 2 * kappaLog κ y ^ 2) +
          kappaLog κ y * √(1 + κ ^ 2 * kappaLog κ x ^ 2) := by
  refine ⟨1, -2, -1, one_pos, by norm_num, by norm_num, ?_⟩
  have hxy : kappaLog 1 ((-2) * (-1)) = 3 / 4 := by
    rw [show (-2 : ℝ) * (-1) = 2 by norm_num]
    exact kappaLog_one_two
  have hx : kappaLog 1 (-2) = -3 / 4 := by
    rw [kappaLog_of_ne_zero one_ne_zero, rpow_one, rpow_neg_one]
    norm_num
  have hy : kappaLog 1 (-1) = 0 := by
    rw [kappaLog_of_ne_zero one_ne_zero, rpow_one, rpow_neg_one]
    norm_num
  rw [hxy, hx, hy]
  norm_num

end Real
