module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Hyperbolic Cotangent, Exponential Chord Symbol, and Analytic Pole Obstruction

This module develops calculus and asymptotic properties of Mathlib's real and complex hyperbolic
cotangent functions `Real.coth` and `Complex.coth`, the everywhere-positive exponential chord
(Duhamel) symbol `Real.expChordTwo u = (1 - exp (-2 u)) / u`, and the regularized hyperbolic symbol
`Real.mulCoth u = u * coth u` together with its complex meromorphic extension `Complex.mulCoth`.
Building on `TauCeti`'s hyperbolic tangent calculus, exponential divided-difference theory, and
`oneSubExpNegDivSelf` power series, it proves regularity, algebraic coupling identities, sharp
positivity and asymptotic excess bounds, pole blow-up at $\pm i\pi$, and the resulting radius-$\pi$
power-series obstruction on both complex disks and real intervals.

## Main declarations

* `Real.coth_sq_sub_one`, `Real.continuousAt_coth`, `Real.hasDerivAt_coth`, `Real.deriv_coth`,
  `Real.tendsto_coth_atTop`, `Real.tendsto_coth_atBot`: Pythagorean identity, calculus away from
  zero, and limits at $\pm\infty$ for Mathlib's `Real.coth`.
* `Complex.continuousAt_coth`, `Complex.hasDerivAt_coth`: continuity and complex derivative of
  Mathlib's `Complex.coth`.
* `Real.expChordTwo`, `Real.expChordTwo_def`, `Real.expChordTwo_zero`,
  `Real.expChordTwo_of_ne_zero`, `Real.mul_expChordTwo`, `Real.expChordTwo_pos`,
  `Real.expChordTwo_ne_zero`, `Real.contDiff_expChordTwo`, `Real.continuous_expChordTwo`,
  `Real.two_mul_integral_exp_neg_two_mul_eq_expChordTwo`,
  `Real.expChordTwo_eq_two_mul_oneSubExpNegDivSelf`, `Real.hasSum_expChordTwo`: the exponential
  chord symbol $\psi_1(u) = 2\,\mathrm{dslope}(\exp, 0)(-2 u)$, its integral representation, bridge
  to `oneSubExpNegDivSelf`, and everywhere-convergent Maclaurin series.
* `Real.mulCoth`, `Real.mulCoth_def`, `Real.mulCoth_zero`, `Real.mulCoth_of_ne_zero`,
  `Real.mulCoth_neg`, `Real.even_mulCoth`, `Real.one_le_mulCoth`,
  `Real.one_lt_mulCoth_of_ne_zero`, `Real.mulCoth_pos`, `Real.contDiff_mulCoth`,
  `Real.continuous_mulCoth`, `Real.mulCoth_mul_expChordTwo`,
  `Real.mulCoth_eq_one_add_exp_neg_two_mul_div_expChordTwo`,
  `Real.mulCoth_sub_self_eq_two_mul_exp_div_expChordTwo`, `Real.inv_expChordTwo_mul_exp_symm_skew`,
  `Real.mulCoth_sub_abs_pos`, `Real.tendsto_mulCoth_sub_abs_atTop`,
  `Real.tendsto_mulCoth_sub_abs_atBot`: the regularized symbol $\psi_2(u) = u \coth u$, coupling
  identities with `Real.expChordTwo`, strict lower bounds, and asymptotic decay of
  $\psi_2(u) - |u|$ at $\pm\infty$.
* `Complex.mulCoth`, `Complex.mulCoth_def`, `Complex.mulCoth_zero`, `Complex.mulCoth_of_ne_zero`,
  `Complex.mulCoth_neg`, `Complex.mulCoth_ofReal`, `Complex.continuousAt_mulCoth_zero`,
  `Complex.tendsto_norm_mulCoth_pi_mul_I`, `Complex.tendsto_norm_mulCoth_neg_pi_mul_I`,
  `Complex.not_hasSum_mulCoth_on_ball_of_pi_lt`, `Real.not_hasSum_mulCoth_on_Ioo_of_pi_lt`:
  complex meromorphic extension of $z \coth z$, removable singularity at $0$, simple poles at
  $\pm i\pi$, and failure of power-series convergence beyond radius $\pi$ on both $\mathbb{C}$ and
  $\mathbb{R}$.
-/

@[expose] public section

open Filter
open scoped ContDiff Nat NNReal Topology

/-! ### Real hyperbolic cotangent -/

namespace Real

/-- Pythagorean identity `coth x ^ 2 - 1 = 1 / sinh x ^ 2` for `x ≠ 0`. -/
theorem coth_sq_sub_one {x : ℝ} (hx : x ≠ 0) : coth x ^ 2 - 1 = 1 / sinh x ^ 2 := by
  have hsh : sinh x ≠ 0 := sinh_ne_zero.mpr hx
  rw [coth_eq_cosh_div_sinh]
  field_simp [hsh]
  linarith [cosh_sq_sub_sinh_sq x]

/-- `Real.coth` is continuous at every nonzero real number. -/
theorem continuousAt_coth {x : ℝ} (hx : x ≠ 0) : ContinuousAt coth x := by
  rw [show coth = fun t ↦ cosh t / sinh t from funext coth_eq_cosh_div_sinh]
  exact continuous_cosh.continuousAt.div continuous_sinh.continuousAt (sinh_ne_zero.mpr hx)

/-- Derivative of `Real.coth` away from `0`: `HasDerivAt coth (-1 / sinh x ^ 2) x`. -/
theorem hasDerivAt_coth {x : ℝ} (hx : x ≠ 0) : HasDerivAt coth (-1 / sinh x ^ 2) x := by
  have hsh : sinh x ≠ 0 := sinh_ne_zero.mpr hx
  have h : HasDerivAt (fun t ↦ cosh t / sinh t) _ x :=
    (hasDerivAt_cosh x).div (hasDerivAt_sinh x) hsh
  rw [← funext coth_eq_cosh_div_sinh] at h
  convert h using 1
  have hpyth := cosh_sq_sub_sinh_sq x
  field_simp [hsh]
  linarith

/-- Explicit derivative `deriv Real.coth x = -1 / sinh x ^ 2` for `x ≠ 0`. -/
theorem deriv_coth {x : ℝ} (hx : x ≠ 0) : deriv coth x = -1 / sinh x ^ 2 :=
  (hasDerivAt_coth hx).deriv

/-- `Real.coth x` tends to `1` as `x → +∞`. -/
theorem tendsto_coth_atTop : Tendsto coth atTop (𝓝 1) := by
  rw [funext coth_eq_inv_tanh]
  simpa using tendsto_tanh_atTop.inv₀ one_ne_zero

/-- `Real.coth x` tends to `-1` as `x → -∞`. -/
theorem tendsto_coth_atBot : Tendsto coth atBot (𝓝 (-1)) := by
  rw [funext coth_eq_inv_tanh]
  simpa using tendsto_tanh_atBot.inv₀ (by norm_num)

end Real

/-! ### Complex hyperbolic cotangent -/

namespace Complex

/-- `Complex.coth` is continuous at every point where `sinh z ≠ 0`. -/
theorem continuousAt_coth {z : ℂ} (hz : sinh z ≠ 0) : ContinuousAt coth z := by
  rw [show coth = fun w ↦ cosh w / sinh w from funext coth_eq_cosh_div_sinh]
  exact continuous_cosh.continuousAt.div continuous_sinh.continuousAt hz

/-- Complex derivative of `Complex.coth` at every point where `sinh z ≠ 0`. -/
theorem hasDerivAt_coth {z : ℂ} (hz : sinh z ≠ 0) : HasDerivAt coth (-1 / sinh z ^ 2) z := by
  have h : HasDerivAt (fun w ↦ cosh w / sinh w) _ z :=
    (hasDerivAt_cosh z).div (hasDerivAt_sinh z) hz
  rw [← funext coth_eq_cosh_div_sinh] at h
  convert h using 1
  have hpyth := cosh_sq_sub_sinh_sq z
  field_simp [hz]
  linear_combination hpyth

end Complex

/-! ### Exponential chord symbol $\psi_1(u) = (1 - e^{-2u}) / u$ -/

namespace Real

/-- The real exponential chord (Duhamel) symbol $\psi_1(u) = (1 - e^{-2 u}) / u$ for $u \ne 0$
with removable singularity $\psi_1(0) = 2$, defined globally via `dslope Real.exp 0 (-2 * u)`. -/
noncomputable def expChordTwo (u : ℝ) : ℝ :=
  2 * dslope exp 0 (-2 * u)

/-- Definitional unfolding of `Real.expChordTwo`. -/
theorem expChordTwo_def (u : ℝ) : expChordTwo u = 2 * dslope exp 0 (-2 * u) :=
  rfl

/-- Removable-singularity value `Real.expChordTwo 0 = 2`. -/
@[simp, grind =]
theorem expChordTwo_zero : expChordTwo 0 = 2 := by
  rw [expChordTwo_def, mul_zero, dslope_same, (hasDerivAt_exp 0).deriv, exp_zero, mul_one]

/-- Quotient formula `Real.expChordTwo u = (1 - exp (-2 * u)) / u` for `u ≠ 0`. -/
theorem expChordTwo_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    expChordTwo u = (1 - exp (-2 * u)) / u := by
  have hne : -2 * u ≠ 0 := mul_ne_zero (by norm_num) hu
  rw [expChordTwo_def, dslope_of_ne exp hne, slope_def_field, exp_zero, sub_zero]
  field_simp [hu]
  ring

/-- Factorization identity `u * Real.expChordTwo u = 1 - exp (-2 * u)` for all `u : ℝ`. -/
@[simp, grind =]
theorem mul_expChordTwo (u : ℝ) : u * expChordTwo u = 1 - exp (-2 * u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [expChordTwo_of_ne_zero hu, mul_div_cancel₀ _ hu]

/-- Strict positivity `0 < Real.expChordTwo u` for all `u : ℝ`. -/
theorem expChordTwo_pos (u : ℝ) : 0 < expChordTwo u :=
  mul_pos two_pos (dslope_exp_pos 0 (-2 * u))

/-- Nonvanishing `Real.expChordTwo u ≠ 0` for all `u : ℝ`. -/
theorem expChordTwo_ne_zero (u : ℝ) : expChordTwo u ≠ 0 :=
  (expChordTwo_pos u).ne'

/-- `Real.expChordTwo` is smooth (and real-analytic) on `ℝ`. -/
@[fun_prop]
theorem contDiff_expChordTwo {m : ℕ∞ω} : ContDiff ℝ m expChordTwo := by
  rw [show expChordTwo = fun u ↦ 2 * dslope exp 0 (-2 * u) from funext expChordTwo_def]
  exact contDiff_const.mul
    ((contDiff_dslope_exp m).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id)))

/-- `Real.expChordTwo` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_expChordTwo : Continuous expChordTwo :=
  (contDiff_expChordTwo (m := 0)).continuous

/-- Integral representation $2 \int_0^1 e^{-2 a u}\,\mathrm{d}a = \mathrm{expChordTwo}(u)$
for all $u \in \mathbb{R}$. -/
theorem two_mul_integral_exp_neg_two_mul_eq_expChordTwo (u : ℝ) :
    2 * (∫ a in (0 : ℝ)..1, exp (-2 * a * u)) = expChordTwo u := by
  rw [expChordTwo_def, dslope_exp_eq_integral]
  congr 1
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  congr 1
  ring

/-- Bridge between `Real.expChordTwo` and `TauCeti`'s normed-algebra series
`oneSubExpNegDivSelf`: `expChordTwo u = 2 * oneSubExpNegDivSelf ℝ (2 * u)`. -/
theorem expChordTwo_eq_two_mul_oneSubExpNegDivSelf (u : ℝ) :
    expChordTwo u = 2 * oneSubExpNegDivSelf ℝ (2 * u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · apply mul_left_cancel₀ hu
    have hmul : (2 * u) * oneSubExpNegDivSelf ℝ (2 * u) = 1 - exp (-2 * u) := by
      rw [mul_oneSubExpNegDivSelf (𝕂 := ℝ) (2 * u), ← exp_eq_exp_ℝ]
      congr 2
      ring
    rw [mul_expChordTwo]
    linarith

/-- Everywhere-convergent Maclaurin series
$\sum_{k=0}^\infty \frac{2 (-2)^k}{(k + 1)!} u^k = \mathrm{expChordTwo}(u)$ on $\mathbb{R}$. -/
theorem hasSum_expChordTwo (u : ℝ) :
    HasSum (fun k : ℕ ↦ (2 * (-2 : ℝ) ^ k / ((k + 1)! : ℝ)) * u ^ k) (expChordTwo u) := by
  rw [expChordTwo_eq_two_mul_oneSubExpNegDivSelf]
  have hs : HasSum (fun k : ℕ ↦ (((k + 1)! : ℝ)⁻¹) • (-(2 * u)) ^ k)
      (oneSubExpNegDivSelf ℝ (2 * u)) := by
    rw [oneSubExpNegDivSelf_eq_tsum]
    exact (summable_oneSubExpNegDivSelf (𝕂 := ℝ) (2 * u)).hasSum
  refine (hs.mul_left 2).congr_fun fun k ↦ ?_
  have hneg : -(2 * u) = (-2 : ℝ) * u := by ring
  rw [smul_eq_mul, hneg, mul_pow]
  ring

end Real

/-! ### Regularized real symbol $\psi_2(u) = u \coth u$ -/

namespace Real

/-- The regularized real hyperbolic symbol $\psi_2(u) = u \coth u$ for $u \ne 0$, filled in by
continuity with $\psi_2(0) = 1$. -/
noncomputable def mulCoth (u : ℝ) : ℝ :=
  if u = 0 then 1 else u * coth u

/-- Definitional unfolding of `Real.mulCoth`. -/
theorem mulCoth_def (u : ℝ) : mulCoth u = if u = 0 then 1 else u * coth u :=
  rfl

/-- Removable-singularity value `Real.mulCoth 0 = 1`. -/
@[simp, grind =]
theorem mulCoth_zero : mulCoth 0 = 1 := by
  simp [mulCoth_def]

/-- Formula `Real.mulCoth u = u * coth u` for `u ≠ 0`. -/
theorem mulCoth_of_ne_zero {u : ℝ} (hu : u ≠ 0) : mulCoth u = u * coth u := by
  simp [mulCoth_def, hu]

/-- Even parity of `Real.mulCoth`. -/
@[simp, grind =]
theorem mulCoth_neg (u : ℝ) : mulCoth (-u) = mulCoth u := by
  by_cases hu : u = 0
  · subst hu; simp
  · simp [mulCoth_def, hu]

/-- `Real.mulCoth` is an even function on `ℝ`. -/
theorem even_mulCoth : Function.Even mulCoth :=
  mulCoth_neg

/-- Elementary strict inequality `sinh u < u * cosh u` for `0 < u`. -/
private lemma sinh_lt_mul_cosh {u : ℝ} (hu : 0 < u) : sinh u < u * cosh u := by
  let g : ℝ → ℝ := fun t ↦ t * cosh t - sinh t
  have hcont : ContinuousOn g (Set.Icc 0 u) := by fun_prop
  have hderiv : ∀ t ∈ interior (Set.Icc 0 u), 0 < deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    have hgt : HasDerivAt g (t * sinh t) t := by
      convert ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
      ring
    rw [hgt.deriv]
    exact mul_pos ht.1 (sinh_pos_iff.mpr ht.1)
  have hmono : StrictMonoOn g (Set.Icc 0 u) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont hderiv
  have h0 : g 0 < g u := hmono (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
  simpa [g] using h0

/-- Strict lower bound `1 < Real.mulCoth u` for every nonzero real `u`. -/
theorem one_lt_mulCoth_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 1 < mulCoth u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hpos : 0 < -u := neg_pos.mpr hlt
    rw [← mulCoth_neg, mulCoth_of_ne_zero hpos.ne', coth_eq_cosh_div_sinh, mul_div_assoc',
      one_lt_div (sinh_pos_iff.mpr hpos)]
    exact sinh_lt_mul_cosh hpos
  · rw [mulCoth_of_ne_zero hgt.ne', coth_eq_cosh_div_sinh, mul_div_assoc',
      one_lt_div (sinh_pos_iff.mpr hgt)]
    exact sinh_lt_mul_cosh hgt

/-- Global lower bound `1 ≤ Real.mulCoth u` for all `u : ℝ`. -/
theorem one_le_mulCoth (u : ℝ) : 1 ≤ mulCoth u := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (one_lt_mulCoth_of_ne_zero hu).le

/-- Strict positivity `0 < Real.mulCoth u` for all `u : ℝ`. -/
theorem mulCoth_pos (u : ℝ) : 0 < mulCoth u :=
  lt_of_lt_of_le zero_lt_one (one_le_mulCoth u)

/-- Everywhere-regular quotient identity
`Real.mulCoth u = (1 + exp (-2 * u)) / Real.expChordTwo u` with strictly positive denominator. -/
theorem mulCoth_eq_one_add_exp_neg_two_mul_div_expChordTwo (u : ℝ) :
    mulCoth u = (1 + exp (-2 * u)) / expChordTwo u := by
  by_cases hu : u = 0
  · subst hu; norm_num
  · rw [mulCoth_of_ne_zero hu, coth_eq_cosh_div_sinh, expChordTwo_of_ne_zero hu]
    have hsh : sinh u ≠ 0 := sinh_ne_zero.mpr hu
    have hexp_ne : exp (-u) ≠ 0 := exp_ne_zero (-u)
    have hexp1 : exp (-u) * exp u = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have hexp2 : exp (-u) * exp (-u) = exp (-2 * u) := by
      rw [← exp_add]; ring_nf
    have hdiff : 1 - exp (-2 * u) = 2 * exp (-u) * sinh u := by
      rw [sinh_eq]; linarith
    have hsum : 1 + exp (-2 * u) = 2 * exp (-u) * cosh u := by
      rw [cosh_eq]; linarith
    rw [div_div_eq_mul_div, hdiff, hsum]
    field_simp [hu, hsh, hexp_ne]

/-- Product identity `Real.mulCoth u * Real.expChordTwo u = 1 + exp (-2 * u)` for all `u : ℝ`. -/
@[simp, grind =]
theorem mulCoth_mul_expChordTwo (u : ℝ) : mulCoth u * expChordTwo u = 1 + exp (-2 * u) := by
  rw [mulCoth_eq_one_add_exp_neg_two_mul_div_expChordTwo, div_mul_cancel₀ _ (expChordTwo_ne_zero u)]

/-- `Real.mulCoth` is smooth (and real-analytic) on `ℝ`. -/
@[fun_prop]
theorem contDiff_mulCoth {m : ℕ∞ω} : ContDiff ℝ m mulCoth := by
  rw [funext mulCoth_eq_one_add_exp_neg_two_mul_div_expChordTwo]
  exact (contDiff_const.add (contDiff_exp.comp (contDiff_const.mul contDiff_id))).div
    (contDiff_expChordTwo (m := m)) expChordTwo_ne_zero

/-- `Real.mulCoth` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_mulCoth : Continuous mulCoth :=
  (contDiff_mulCoth (m := 0)).continuous

/-- Exponential-cancellation identity `Real.mulCoth u - u = 2 * exp (-2 * u) / Real.expChordTwo u`
for all `u : ℝ`. -/
theorem mulCoth_sub_self_eq_two_mul_exp_div_expChordTwo (u : ℝ) :
    mulCoth u - u = 2 * exp (-2 * u) / expChordTwo u := by
  rw [eq_div_iff (expChordTwo_ne_zero u), sub_mul, mulCoth_mul_expChordTwo, mul_expChordTwo]
  ring

/-- Combined symmetric/skew-symmetric scalar identity:
`(exp (-2 * u) * (a + b) + (a - b)) / expChordTwo u = mulCoth u * a - u * b`
for all `u, a, b : ℝ`. -/
theorem inv_expChordTwo_mul_exp_symm_skew (u a b : ℝ) :
    (exp (-2 * u) * (a + b) + (a - b)) / expChordTwo u = mulCoth u * a - u * b := by
  rw [div_eq_iff (expChordTwo_ne_zero u), sub_mul, mul_right_comm _ a, mulCoth_mul_expChordTwo,
    mul_right_comm _ b, mul_expChordTwo]
  ring

/-- Strict excess `0 < Real.mulCoth u - |u|` for all `u : ℝ`. -/
theorem mulCoth_sub_abs_pos (u : ℝ) : 0 < mulCoth u - |u| := by
  wlog hu : 0 ≤ u generalizing u
  · have hneg := this (-u) (by linarith)
    rwa [mulCoth_neg, abs_neg] at hneg
  rw [abs_of_nonneg hu, mulCoth_sub_self_eq_two_mul_exp_div_expChordTwo]
  exact div_pos (mul_pos two_pos (exp_pos _)) (expChordTwo_pos u)

/-- Positive-ray asymptotic `Real.mulCoth u - |u| → 0` as `u → +∞`. -/
theorem tendsto_mulCoth_sub_abs_atTop :
    Tendsto (fun u : ℝ ↦ mulCoth u - |u|) atTop (𝓝 0) := by
  have hlin : Tendsto (fun u : ℝ ↦ 2 * u) atTop atTop :=
    Tendsto.const_mul_atTop two_pos tendsto_id
  have hexp0 : Tendsto (fun u : ℝ ↦ exp (-2 * u)) atTop (𝓝 0) := by
    refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)).congr fun u ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    ring
  have hnum0 : Tendsto (fun u : ℝ ↦ 2 * (2 * u * exp (-(2 * u)))) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
    simpa only [Function.comp_def, pow_one, mul_zero] using hpow.const_mul (2 : ℝ)
  have hden2 : Tendsto (fun u : ℝ ↦ 2 * (1 - exp (-2 * u))) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul (2 : ℝ)
  have hquot : Tendsto
      (fun u : ℝ ↦ (2 * (2 * u * exp (-(2 * u)))) / (2 * (1 - exp (-2 * u))))
      atTop (𝓝 (0 / 2)) :=
    hnum0.div hden2 two_ne_zero
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [abs_of_pos hu, mulCoth_sub_self_eq_two_mul_exp_div_expChordTwo, expChordTwo_of_ne_zero hu.ne']
  have hneg : -(2 * u) = -2 * u := by ring
  rw [hneg]
  field_simp [hu.ne']

/-- Negative-ray asymptotic `Real.mulCoth u - |u| → 0` as `u → -∞`. -/
theorem tendsto_mulCoth_sub_abs_atBot :
    Tendsto (fun u : ℝ ↦ mulCoth u - |u|) atBot (𝓝 0) := by
  refine (tendsto_mulCoth_sub_abs_atTop.comp tendsto_neg_atBot_atTop).congr fun u ↦ ?_
  simp only [Function.comp_apply, mulCoth_neg, abs_neg]

end Real

/-! ### Complex extension $z \coth z$, poles at $\pm i\pi$, and power-series obstruction -/

namespace Complex

/-- Complex meromorphic extension of $z \coth z$, defined by `1` at the removable singularity
`z = 0` and `z * coth z` elsewhere. -/
noncomputable def mulCoth (z : ℂ) : ℂ :=
  if z = 0 then 1 else z * coth z

/-- Definitional unfolding of `Complex.mulCoth`. -/
theorem mulCoth_def (z : ℂ) : mulCoth z = if z = 0 then 1 else z * coth z :=
  rfl

/-- Removable-singularity value `Complex.mulCoth 0 = 1`. -/
@[simp, grind =]
theorem mulCoth_zero : mulCoth 0 = 1 := by
  simp [mulCoth_def]

/-- Formula `Complex.mulCoth z = z * coth z` for `z ≠ 0`. -/
theorem mulCoth_of_ne_zero {z : ℂ} (hz : z ≠ 0) : mulCoth z = z * coth z := by
  simp [mulCoth_def, hz]

/-- Even parity of `Complex.mulCoth`. -/
@[simp, grind =]
theorem mulCoth_neg (z : ℂ) : mulCoth (-z) = mulCoth z := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp [mulCoth_def, hz]

/-- Exact agreement of `Complex.mulCoth` along the real axis with `Real.mulCoth`. -/
@[simp, grind =]
theorem mulCoth_ofReal (u : ℝ) : mulCoth (u : ℂ) = (Real.mulCoth u : ℂ) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
    rw [mulCoth_of_ne_zero huC, Real.mulCoth_of_ne_zero hu, ← ofReal_coth, ofReal_mul]

/-- Continuity of `Complex.mulCoth` at its removable singularity `0`. -/
theorem continuousAt_mulCoth_zero : ContinuousAt mulCoth 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, mulCoth_zero]
  have hd : HasDerivAt sinh 1 0 := by
    simpa [cosh_zero] using hasDerivAt_sinh 0
  have hslope : Tendsto (fun z : ℂ ↦ z⁻¹ * sinh z) (𝓝[≠] 0) (𝓝 1) := by
    have hs : Tendsto (fun z : ℂ ↦ (z - 0)⁻¹ * (sinh z - sinh 0)) (𝓝[≠] 0) (𝓝 1) :=
      hasDerivAt_iff_tendsto_slope.mp hd
    simpa [sinh_zero] using hs
  have hinv : Tendsto (fun z : ℂ ↦ (z⁻¹ * sinh z)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hslope.inv₀ one_ne_zero
  have hcosh : Tendsto cosh (𝓝[≠] 0) (𝓝 1) := by
    have hc0 : ContinuousAt cosh 0 := continuous_cosh.continuousAt
    simpa [cosh_zero] using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun z : ℂ ↦ (z⁻¹ * sinh z)⁻¹ * cosh z) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hinv.mul hcosh
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Set.mem_compl_singleton_iff] at hz
  rw [mulCoth_of_ne_zero hz, coth_eq_cosh_div_sinh, mul_inv_rev, inv_inv]
  ring

private lemma sinh_pi_mul_I : sinh (Real.pi * I) = 0 := by
  rw [sinh_mul_I, ← ofReal_sin, Real.sin_pi, ofReal_zero, zero_mul]

private lemma cosh_pi_mul_I : cosh (Real.pi * I) = -1 := by
  rw [cosh_mul_I, ← ofReal_cos, Real.cos_pi, ofReal_neg, ofReal_one]

private lemma tendsto_norm_mulCoth_atTop_of_pole {z₀ : ℂ}
    (hs₀ : sinh z₀ = 0) (hc₀ : cosh z₀ = -1) (hz₀ : z₀ ≠ 0) :
    Tendsto (fun z : ℂ ↦ ‖mulCoth z‖) (𝓝[≠] z₀) atTop := by
  have hd : HasDerivAt sinh (-1) z₀ := hc₀ ▸ hasDerivAt_sinh z₀
  have hslope : Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ * (sinh z - sinh z₀)) (𝓝[≠] z₀) (𝓝 (-1)) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] z₀, sinh z ≠ 0 := by
    refine (hslope.eventually_ne (b₂ := 0) (by norm_num)).mono fun z hz hsz ↦ hz ?_
    rw [hsz, hs₀, sub_self, mul_zero]
  have hnorm_gt : Tendsto (fun z : ℂ ↦ ‖sinh z‖) (𝓝[≠] z₀) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hne.mono fun z hz ↦ norm_pos_iff.mpr hz⟩
    have hc : ContinuousAt (fun z : ℂ ↦ ‖sinh z‖) z₀ := continuous_sinh.continuousAt.norm
    simpa [hs₀] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv_top : Tendsto (fun z : ℂ ↦ ‖sinh z‖⁻¹) (𝓝[≠] z₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp hnorm_gt
  have hnum_pos : 0 < ‖z₀ * cosh z₀‖ := by
    rw [hc₀, mul_neg_one, norm_neg, norm_pos_iff]
    exact hz₀
  have hnum_lim : Tendsto (fun z : ℂ ↦ ‖z * cosh z‖) (𝓝[≠] z₀) (𝓝 ‖z₀ * cosh z₀‖) :=
    (continuousAt_id.mul continuous_cosh.continuousAt).norm.tendsto.mono_left nhdsWithin_le_nhds
  refine (Tendsto.pos_mul_atTop hnum_pos hnum_lim hinv_top).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀)] with z hz
  rw [mulCoth_of_ne_zero hz, coth_eq_cosh_div_sinh, mul_div_assoc', norm_div, div_eq_mul_inv]

/-- Norm blow-up `‖Complex.mulCoth z‖ → +∞` as `z → i π` through `ℂ \ {i π}`. -/
theorem tendsto_norm_mulCoth_pi_mul_I :
    Tendsto (fun z : ℂ ↦ ‖mulCoth z‖) (𝓝[≠] (Real.pi * I)) atTop :=
  tendsto_norm_mulCoth_atTop_of_pole sinh_pi_mul_I cosh_pi_mul_I
    (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)

/-- Norm blow-up `‖Complex.mulCoth z‖ → +∞` as `z → -i π` through `ℂ \ {-i π}`. -/
theorem tendsto_norm_mulCoth_neg_pi_mul_I :
    Tendsto (fun z : ℂ ↦ ‖mulCoth z‖) (𝓝[≠] (-(Real.pi * I))) atTop := by
  have hs : sinh (-(Real.pi * I)) = 0 := by rw [sinh_neg, sinh_pi_mul_I, neg_zero]
  have hc : cosh (-(Real.pi * I)) = -1 := by rw [cosh_neg, cosh_pi_mul_I]
  exact tendsto_norm_mulCoth_atTop_of_pole hs hc
    (neg_ne_zero.mpr (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero))

/-- Open-disk power-series obstruction for `Complex.mulCoth`: due to the simple poles at
`± i π`, no complex power series `∑ k, c k * z ^ k` converges to `Complex.mulCoth z` throughout
`Metric.ball 0 R` when `π < R`. -/
theorem not_hasSum_mulCoth_on_ball_of_pi_lt {c : ℕ → ℂ} {R : ℝ} (hR : Real.pi < R) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun k : ℕ ↦ c k * z ^ k) (mulCoth z) := by
  intro h
  let r : ℝ := (Real.pi + R) / 2
  have hr_pi : Real.pi < r := by dsimp [r]; linarith
  have hr_R : r < R := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_trans Real.pi_pos hr_pi
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_R
  have hsum_r : Summable (fun k : ℕ ↦ ‖c k‖ * r ^ k) := by
    have hs := (h (r : ℂ) hr_mem).summable.norm
    simpa [norm_mul, norm_real, abs_of_pos hr_pos] using hs
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' k : ℕ, c k * z ^ k) (Metric.closedBall 0 r) := by
    refine continuousOn_tsum (fun k ↦ by fun_prop) hsum_r fun k z hz ↦ ?_
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)
  let z₀ : ℂ := Real.pi * I
  have hz₀_norm : ‖z₀‖ = Real.pi := by
    simp [z₀, norm_real, abs_of_pos Real.pi_pos]
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) r := by
    simp [Metric.mem_ball, dist_zero_right, hz₀_norm, hr_pi]
  have hcont_at : ContinuousAt (fun z : ℂ ↦ ∑' k : ℕ, c k * z ^ k) z₀ :=
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem hz₀_ball)
  have hlim_fin : Tendsto (fun z : ℂ ↦ ‖∑' k : ℕ, c k * z ^ k‖) (𝓝[≠] z₀)
      (𝓝 ‖∑' k : ℕ, c k * z₀ ^ k‖) :=
    hcont_at.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : (fun z : ℂ ↦ ‖∑' k : ℕ, c k * z ^ k‖) =ᶠ[𝓝[≠] z₀]
      fun z : ℂ ↦ ‖mulCoth z‖ := by
    have hball_R : Metric.ball (0 : ℂ) R ∈ 𝓝[≠] z₀ :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
        simp [Metric.mem_ball, dist_zero_right, hz₀_norm, hR]))
    filter_upwards [hball_R] with z hz
    rw [(h z hz).tsum_eq]
  have hlim_top : Tendsto (fun z : ℂ ↦ ‖∑' k : ℕ, c k * z ^ k‖) (𝓝[≠] z₀) atTop :=
    tendsto_norm_mulCoth_pi_mul_I.congr' hev_eq.symm
  exact not_tendsto_atTop_of_tendsto_nhds hlim_fin hlim_top

end Complex

namespace Real

/-- Real-interval power-series obstruction for `Real.mulCoth`: because its complex analytic
continuation has simple poles at `± i π`, no real power series `∑ k, c k * u ^ k` converges to
`Real.mulCoth u` throughout `Set.Ioo (-R) R` when `π < R`. -/
theorem not_hasSum_mulCoth_on_Ioo_of_pi_lt {c : ℕ → ℝ} {R : ℝ} (hR : Real.pi < R) :
    ¬ ∀ u ∈ Set.Ioo (-R) R, HasSum (fun k : ℕ ↦ c k * u ^ k) (mulCoth u) := by
  intro h
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (c k : ℂ))
  let r : ℝ≥0 := ⟨(Real.pi + R) / 2, by linarith [Real.pi_pos]⟩
  have hr_val : (r : ℝ) = (Real.pi + R) / 2 := rfl
  have hr_pos : 0 < (r : ℝ) := by rw [hr_val]; linarith [Real.pi_pos]
  have hr_le : (r : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_tendsto p (l := 0)
    have hsum : Summable (fun k : ℕ ↦ |c k| * (r : ℝ) ^ k) := by
      have hr_mem : (r : ℝ) ∈ Set.Ioo (-R) R := by
        rw [hr_val]
        exact ⟨by linarith [Real.pi_pos], by linarith⟩
      have hs := (h (r : ℝ) hr_mem).summable.abs
      simpa [abs_mul, abs_pow, abs_of_nonneg r.val_nonneg] using hs
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hsum.tendsto_atTop_zero
  have hrad_pos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr_pos) hr_le
  let U : Set ℂ := Metric.ball (0 : ℂ) (r : ℝ)
  have hU_sub : U ⊆ Metric.eball 0 p.radius := by
    dsimp only [U]
    rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball hr_le
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conn : IsPreconnected U := (convex_ball (0 : ℂ) (r : ℝ)).isPreconnected
  have han_p : AnalyticOnNhd ℂ p.sum U :=
    ((p.hasFPowerSeriesOnBall hrad_pos).analyticOnNhd).mono hU_sub
  let g : ℂ → ℂ := fun z ↦ Complex.sinh z * p.sum z - z * Complex.cosh z
  have han_g : AnalyticOnNhd ℂ g U := by
    have han_s : AnalyticOnNhd ℂ Complex.sinh U :=
      Complex.differentiable_sinh.differentiableOn.analyticOnNhd hU_open
    have han_zc : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * Complex.cosh z) U :=
      (differentiable_id.mul Complex.differentiable_cosh).differentiableOn.analyticOnNhd hU_open
    exact (han_s.mul han_p).sub han_zc
  have h0_mem : (0 : ℂ) ∈ U := Metric.mem_ball_self hr_pos
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0, g z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := hV
    obtain ⟨δ, hδ_pos, hδW⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    let u : ℝ := min (δ / 2) ((r : ℝ) / 2)
    have hu_pos : 0 < u := lt_min (by linarith) (by linarith)
    have hu_lt_r : u < (r : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hu_lt_R : u < R := lt_trans hu_lt_r (by rw [hr_val]; linarith)
    have hu_W : (u : ℂ) ∈ W := hδW (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    refine ⟨(u : ℂ), hWV ⟨hu_W, hu_ne⟩, ?_⟩
    have hpsum : p.sum (u : ℂ) = (mulCoth u : ℂ) := by
      have hu_U : (u : ℂ) ∈ U := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hu_pos]
        exact hu_lt_r
      have hp_sum : HasSum (fun k : ℕ ↦ p k fun _ ↦ (u : ℂ)) (p.sum (u : ℂ)) := by
        simpa using (p.hasFPowerSeriesOnBall hrad_pos).hasSum (hU_sub hu_U)
      have hc_sum : HasSum (fun k : ℕ ↦ p k fun _ ↦ (u : ℂ)) (mulCoth u : ℂ) := by
        refine (Complex.ofRealCLM.hasSum (h u ⟨by linarith [Real.pi_pos], hu_lt_R⟩)).congr_fun
          fun k ↦ ?_
        rw [FormalMultilinearSeries.ofScalars_apply_eq]
        simp
      exact hp_sum.unique hc_sum
    dsimp only [g]
    rw [hpsum, mulCoth_of_ne_zero hu_pos.ne', coth_eq_cosh_div_sinh]
    push_cast
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    have hsh_ne : (Real.sinh u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hu_pos.ne')
    field_simp [hsh_ne]
    ring
  have hg0 := han_g.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn h0_mem hfreq
  let z₀ : ℂ := Real.pi * Complex.I
  have hz₀_U : z₀ ∈ U := by
    simp only [U, z₀, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, hr_val]
    linarith
  have hz₀_zero : g z₀ = 0 := hg0 hz₀_U
  have hz₀_val : g z₀ = Real.pi * Complex.I := by
    simp only [g, z₀, Complex.sinh_pi_mul_I, zero_mul, Complex.cosh_pi_mul_I, mul_neg_one,
      zero_sub, neg_neg]
  rw [hz₀_val] at hz₀_zero
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero hz₀_zero

end Real
