module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous and Discrete Cosine Time-Averaging Filters

This module develops continuous and discrete cosine time-averaging filter kernels, closed-form
identities and derivatives for composite trapezoidal cosine sums, the pole-free optimal baseline
parameter $\alpha(\theta) = \cos\theta / (1 + \cos\theta)$, carrier-frequency local-maximum
optimality, and Nyquist aliasing failure.

## Main declarations

* `Real.cosineFilter`, `Real.cosineFilter_def`, `Real.cosineFilter_eq_sinc`,
  `Real.cosineFilter_neg`, `Real.even_cosineFilter`, `Real.continuous_cosineFilter`,
  `Real.differentiable_cosineFilter`, `Real.abs_cosineFilter_le`,
  `Real.cosineFilter_zero_right`, `Real.cosineFilter_self_of_mul_eq_two_pi_mul_nat`,
  `Real.cosineFilter_mul_nat_eq_zero`: continuous cosine time-averaging kernel and harmonic
  selectivity.
* `Real.uniformTrapWeight`, `Real.uniformTrapWeight_def`, `Real.uniformTrapWeight_zero`,
  `Real.uniformTrapWeight_self`, `Real.uniformTrapWeight_of_mem_Ioo`,
  `Real.trapezoidalCosSum`, `Real.trapezoidalCosSum_def`, `Real.trapezoidalCosSum_neg`,
  `Real.two_mul_sin_half_mul_trapezoidalCosSum`, `Real.trapezoidalCosSum_eq_sin_mul_cos_div`,
  `Real.trapezoidalCosSum_eq_sin_div_two_mul_tan`, `Real.trapezoidalCosSum_of_mul_eq_two_pi_int`,
  `Real.trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int`, `Real.hasDerivAt_trapezoidalCosSum`,
  `Real.deriv_trapezoidalCosSum_of_mul_eq_two_pi_int`,
  `Real.deriv_deriv_trapezoidalCosSum_of_mul_eq_two_pi_int`: composite trapezoidal weights,
  closed-form Dirichlet-type sums, and exact first and second derivatives.
* `Real.discreteCosineFilter`, `Real.discreteCosineFilter_def`, `Real.discreteCosineFilter_neg`,
  `Real.continuous_discreteCosineFilter`, `Real.differentiable_discreteCosineFilter`,
  `Real.hasDerivAt_discreteCosineFilter`, `Real.optimalDiscreteFilterAlpha`,
  `Real.optimalDiscreteFilterAlpha_def`, `Real.optimalDiscreteFilterAlpha_eq_tan_div_tan`,
  `Real.tendsto_optimalDiscreteFilterAlpha_zero`: discrete cosine filter and optimal baseline.
* `Real.discreteCosineFilter_uniformTrap_eq`, `Real.discreteCosineFilter_uniformTrap_self`,
  `Real.deriv_discreteCosineFilter_uniformTrap_self_eq_zero`,
  `Real.deriv_deriv_discreteCosineFilter_uniformTrap_self_neg`,
  `Real.isLocalMax_discreteCosineFilter_uniformTrap_self`,
  `Real.eventually_lt_discreteCosineFilter_uniformTrap_self`,
  `Real.discreteCosineFilter_uniformTrap_nyquist_eq_two`: uniform trapezoidal optimality and
  Nyquist doubling failure.
* `Real.cosineFilter_one_two_pi_one`, `Real.cosineFilter_one_two_pi_two`,
  `Real.optimalDiscreteFilterAlpha_pi_div_three`, `Real.optimalDiscreteFilterAlpha_pi_div_two`,
  `Real.discreteCosineFilter_uniformTrap_nyquist_witness`: concrete non-vacuity and sharpness
  witnesses.

## References

* Francis Appiah, Daniel Appelö, Jeffrey W. Banks, Cassandra Carrick, William D. Henshaw, et
  al., *A Multi-Frequency Helmholtz Solver Based on the WaveHoltz Algorithm*, arXiv:2507.23613
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private trigonometric and calculus helpers -/

private lemma sin_eq_two_mul_sin_half_mul_cos_half (θ : ℝ) :
    sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
  simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using sin_two_mul (θ / 2)

private lemma one_add_cos_eq_two_mul_cos_half_sq (θ : ℝ) :
    1 + cos θ = 2 * cos (θ / 2) ^ 2 := by
  have := cos_two_mul (θ / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at this
  linarith

private lemma cos_neg_of_mem_Ioo_pi_div_two_pi {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) :
    cos θ < 0 := by
  have hpos : 0 < cos (π - θ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  rw [cos_pi_sub] at hpos; linarith

private lemma hasDerivAt_sinc_zero : HasDerivAt sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcos : Tendsto (fun x ↦ ‖slope cos 0 x‖) (𝓝[≠] 0) (𝓝 0) := by
    have hd : HasDerivAt cos 0 0 := by simpa using hasDerivAt_cos 0
    simpa only [norm_zero] using (hasDerivAt_iff_tendsto_slope.mp hd).norm
  refine squeeze_zero_norm' ?_ hcos
  filter_upwards [nhdsWithin_le_nhds
    (Ioo_mem_nhds (neg_lt_zero.mpr pi_div_two_pos) pi_div_two_pos)] with x hx
  have hle : cos x ≤ sinc x := cos_le_sinc (abs_lt.mpr hx)
  simp only [slope_def_field, sinc_zero, cos_zero, sub_zero, norm_eq_abs, abs_div,
    abs_of_nonpos (sub_nonpos.mpr (sinc_le_one x)), abs_of_nonpos (sub_nonpos.mpr (cos_le_one x)),
    neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg x)

private lemma differentiable_sinc : Differentiable ℝ sinc := fun x ↦ by
  by_cases hx : x = 0
  · subst hx; exact hasDerivAt_sinc_zero.differentiableAt
  · exact (hasDerivAt_sinc_of_ne_zero hx).differentiableAt

private lemma inv_mul_integral_cos_mul (c : ℝ) {T : ℝ} (hT : T ≠ 0) :
    (1 / T) * ∫ t in (0 : ℝ)..T, cos (c * t) = sinc (c * T) := by
  by_cases hc : c = 0
  · subst hc; simp [hT]
  · have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T) cos hc
    rw [mul_zero, integral_cos, sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at hsub
    rw [hsub, sinc_of_ne_zero (mul_ne_zero hc hT)]
    field_simp

private lemma sinc_two_pi_mul_int {m : ℤ} (hm : m ≠ 0) : sinc (2 * π * m) = 0 := by
  have hne : 2 * π * (m : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (Int.cast_ne_zero.mpr hm)
  rw [sinc_of_ne_zero hne, show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
    sin_int_mul_pi, zero_div]

/-! ### Continuous cosine time-averaging filter -/

/-- Continuous cosine time-averaging filter kernel at carrier frequency `ω`, averaging window `T`,
baseline parameter `α`, and test frequency `μ`. -/
noncomputable def cosineFilter (ω T α μ : ℝ) : ℝ :=
  (2 / T) * ∫ t in (0 : ℝ)..T, (cos (ω * t) - α / 2) * cos (μ * t)

/-- Definitional unfolding of `Real.cosineFilter`. -/
theorem cosineFilter_def (ω T α μ : ℝ) :
    cosineFilter ω T α μ = (2 / T) * ∫ t in (0 : ℝ)..T, (cos (ω * t) - α / 2) * cos (μ * t) :=
  rfl

/-- Exact sinc decomposition of `Real.cosineFilter` for every nonzero window `T`. -/
theorem cosineFilter_eq_sinc (ω : ℝ) {T : ℝ} (hT : T ≠ 0) (α μ : ℝ) :
    cosineFilter ω T α μ =
      sinc ((ω - μ) * T) + sinc ((ω + μ) * T) - α * sinc (μ * T) := by
  rw [cosineFilter_def]
  have hpt : ∀ t : ℝ, 2 * ((cos (ω * t) - α / 2) * cos (μ * t)) =
      cos ((ω - μ) * t) + cos ((ω + μ) * t) - α * cos (μ * t) := fun t ↦ by
    have : 2 * (cos (ω * t) * cos (μ * t)) = cos ((ω - μ) * t) + cos ((ω + μ) * t) := by
      rw [show (ω - μ) * t = ω * t - μ * t by ring, show (ω + μ) * t = ω * t + μ * t by ring,
        cos_sub, cos_add]; ring
    linarith
  have hi : ∀ c : ℝ, IntervalIntegrable (fun t ↦ cos (c * t)) MeasureTheory.volume 0 T := fun c ↦
    (by fun_prop : Continuous fun t ↦ cos (c * t)).intervalIntegrable 0 T
  have h1 : (2 / T) * ∫ t in (0 : ℝ)..T, (cos (ω * t) - α / 2) * cos (μ * t) =
      (1 / T) * ∫ t in (0 : ℝ)..T, (cos ((ω - μ) * t) + cos ((ω + μ) * t) - α * cos (μ * t)) := by
    simp_rw [← hpt, intervalIntegral.integral_const_mul]; ring
  rw [h1, intervalIntegral.integral_sub ((hi _).add (hi _)) ((hi _).const_mul α),
    intervalIntegral.integral_add (hi _) (hi _), intervalIntegral.integral_const_mul, mul_sub,
    mul_add, mul_left_comm (1 / T) α, inv_mul_integral_cos_mul (ω - μ) hT,
    inv_mul_integral_cos_mul (ω + μ) hT, inv_mul_integral_cos_mul μ hT]

@[simp, grind =]
theorem cosineFilter_neg (ω T α μ : ℝ) : cosineFilter ω T α (-μ) = cosineFilter ω T α μ := by
  simp only [cosineFilter_def, neg_mul, cos_neg]

/-- The continuous cosine filter kernel is an even function of the test frequency `μ`. -/
theorem even_cosineFilter (ω T α : ℝ) : Function.Even (cosineFilter ω T α) :=
  fun μ ↦ cosineFilter_neg ω T α μ

/-- The continuous cosine filter kernel is differentiable in the test frequency `μ`. -/
@[fun_prop]
theorem differentiable_cosineFilter (ω T α : ℝ) : Differentiable ℝ (cosineFilter ω T α) := by
  by_cases hT : T = 0
  · subst hT
    rw [show cosineFilter ω 0 α = fun _ ↦ 0 from funext fun _ ↦ by simp [cosineFilter_def]]
    exact differentiable_const 0
  · rw [show cosineFilter ω T α =
        fun μ ↦ sinc ((ω - μ) * T) + sinc ((ω + μ) * T) - α * sinc (μ * T) from
      funext fun μ ↦ cosineFilter_eq_sinc ω hT α μ]
    exact ((differentiable_sinc.comp
        (((differentiable_const ω).sub differentiable_id).mul_const T)).add
      (differentiable_sinc.comp
        (((differentiable_const ω).add differentiable_id).mul_const T))).sub
      ((differentiable_sinc.comp (differentiable_id.mul_const T)).const_mul α)

/-- The continuous cosine filter kernel is continuous in the test frequency `μ`. -/
@[fun_prop]
theorem continuous_cosineFilter (ω T α : ℝ) : Continuous (cosineFilter ω T α) :=
  (differentiable_cosineFilter ω T α).continuous

/-- Global uniform bound `|cosineFilter ω T α μ| ≤ 2 + |α|` for all real parameters. -/
theorem abs_cosineFilter_le (ω T α μ : ℝ) : |cosineFilter ω T α μ| ≤ 2 + |α| := by
  by_cases hT : T = 0
  · subst hT; simp only [cosineFilter_def, div_zero, zero_mul, abs_zero]; positivity
  · rw [cosineFilter_eq_sinc ω hT α μ]
    have h1 := abs_sinc_le_one ((ω - μ) * T)
    have h2 := abs_sinc_le_one ((ω + μ) * T)
    have h3 := mul_le_of_le_one_right (abs_nonneg α) (abs_sinc_le_one (μ * T))
    have htri : |sinc ((ω - μ) * T) + sinc ((ω + μ) * T) - α * sinc (μ * T)| ≤
        |sinc ((ω - μ) * T)| + |sinc ((ω + μ) * T)| + |α| * |sinc (μ * T)| :=
      (abs_sub _ _).trans (by rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl)
    linarith

/-- Zero-frequency evaluation of `Real.cosineFilter` for every nonzero window `T`. -/
theorem cosineFilter_zero_right (ω : ℝ) {T : ℝ} (hT : T ≠ 0) (α : ℝ) :
    cosineFilter ω T α 0 = 2 * sinc (ω * T) - α := by
  rw [cosineFilter_eq_sinc ω hT α 0]; simp [two_mul]

/-- At an integer number of full carrier periods (`ω * T = 2 * π * N` with `0 < N`), the
continuous cosine filter evaluates to `1` at the carrier frequency `μ = ω` for every `α`. -/
theorem cosineFilter_self_of_mul_eq_two_pi_mul_nat {ω T : ℝ} {N : ℕ} (hN : 0 < N) (hT : T ≠ 0)
    (hωT : ω * T = 2 * π * N) (α : ℝ) : cosineFilter ω T α ω = 1 := by
  rw [cosineFilter_eq_sinc ω hT α ω, show (ω - ω) * T = 0 by ring, sinc_zero,
    show (ω + ω) * T = 2 * π * ((2 * (N : ℤ) : ℤ) : ℝ) by push_cast; linarith,
    show ω * T = 2 * π * ((N : ℤ) : ℝ) by push_cast; exact hωT,
    sinc_two_pi_mul_int (by positivity), sinc_two_pi_mul_int (by positivity)]
  ring

/-- At an integer number of full carrier periods (`ω * T = 2 * π * N` with `0 < N`), the
continuous cosine filter annihilates every higher harmonic `μ = k * ω` (`2 ≤ k`) for every `α`. -/
theorem cosineFilter_mul_nat_eq_zero {ω T : ℝ} {N k : ℕ} (hN : 0 < N) (hT : T ≠ 0)
    (hωT : ω * T = 2 * π * N) (hk : 2 ≤ k) (α : ℝ) :
    cosineFilter ω T α ((k : ℝ) * ω) = 0 := by
  rw [cosineFilter_eq_sinc ω hT α ((k : ℝ) * ω),
    show (ω - (k : ℝ) * ω) * T = 2 * π * (((1 - (k : ℤ)) * (N : ℤ) : ℤ) : ℝ) by
      push_cast; nlinarith [hωT],
    show (ω + (k : ℝ) * ω) * T = 2 * π * (((1 + (k : ℤ)) * (N : ℤ) : ℤ) : ℝ) by
      push_cast; nlinarith [hωT],
    show (k : ℝ) * ω * T = 2 * π * (((k : ℤ) * (N : ℤ) : ℤ) : ℝ) by push_cast; nlinarith [hωT],
    sinc_two_pi_mul_int (mul_ne_zero (by omega) (by omega)),
    sinc_two_pi_mul_int (mul_ne_zero (by omega) (by omega)),
    sinc_two_pi_mul_int (mul_ne_zero (by omega) (by omega))]
  ring

/-! ### Composite trapezoidal cosine sums -/

/-- Unit-step composite trapezoidal quadrature weight on `N + 1` nodes `0, 1, ..., N`:
endpoints `0` and `N` receive weight `1 / 2`, and interior nodes receive weight `1`. -/
noncomputable def uniformTrapWeight (N n : ℕ) : ℝ :=
  if n = 0 ∨ n = N then 1 / 2 else 1

/-- Definitional unfolding of `Real.uniformTrapWeight`. -/
theorem uniformTrapWeight_def (N n : ℕ) :
    uniformTrapWeight N n = if n = 0 ∨ n = N then 1 / 2 else 1 := rfl

@[simp, grind =]
theorem uniformTrapWeight_zero (N : ℕ) : uniformTrapWeight N 0 = 1 / 2 := by
  simp [uniformTrapWeight_def]

@[simp, grind =]
theorem uniformTrapWeight_self (N : ℕ) : uniformTrapWeight N N = 1 / 2 := by
  simp [uniformTrapWeight_def]

/-- Interior nodes `n ∈ (0, N)` receive unit trapezoidal weight `1`. -/
theorem uniformTrapWeight_of_mem_Ioo {N n : ℕ} (hn : n ∈ Ioo 0 N) :
    uniformTrapWeight N n = 1 := by
  simp [uniformTrapWeight_def, hn.1.ne', hn.2.ne]

/-- Composite trapezoidal cosine sum `∑_{n=0}^{N} w_{N, n} cos(n ψ)` over `N + 1` uniform nodes. -/
noncomputable def trapezoidalCosSum (N : ℕ) (ψ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), uniformTrapWeight N n * cos ((n : ℝ) * ψ)

/-- Definitional unfolding of `Real.trapezoidalCosSum`. -/
theorem trapezoidalCosSum_def (N : ℕ) (ψ : ℝ) :
    trapezoidalCosSum N ψ = ∑ n ∈ Finset.range (N + 1), uniformTrapWeight N n * cos ((n : ℝ) * ψ) :=
  rfl

@[simp, grind =]
theorem trapezoidalCosSum_neg (N : ℕ) (ψ : ℝ) :
    trapezoidalCosSum N (-ψ) = trapezoidalCosSum N ψ := by
  simp only [trapezoidalCosSum_def, mul_neg, cos_neg]

private lemma sum_uniformTrapWeight_succ {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.range (N + 1 + 1), uniformTrapWeight (N + 1) n * f n) =
      (∑ n ∈ Finset.range (N + 1), uniformTrapWeight N n * f n) +
        (1 / 2) * f N + (1 / 2) * f (N + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    uniformTrapWeight_self (N + 1), uniformTrapWeight_self N,
    uniformTrapWeight_of_mem_Ioo ⟨by omega, Nat.lt_succ_self N⟩]
  have hcongr : ∑ n ∈ Finset.range N, uniformTrapWeight (N + 1) n * f n =
      ∑ n ∈ Finset.range N, uniformTrapWeight N n * f n :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hlt : n < N := Finset.mem_range.mp hn
      have hne2 : n ≠ N + 1 := by omega
      simp [uniformTrapWeight_def, hlt.ne, hne2]
  rw [hcongr]; ring

/-- Closed-form product identity for the composite trapezoidal cosine sum: for every `1 ≤ N` and
`ψ ∈ ℝ`, `2 sin(ψ / 2) * trapezoidalCosSum N ψ = sin(N ψ) cos(ψ / 2)`. -/
theorem two_mul_sin_half_mul_trapezoidalCosSum {N : ℕ} (hN : 1 ≤ N) (ψ : ℝ) :
    2 * sin (ψ / 2) * trapezoidalCosSum N ψ = sin ((N : ℝ) * ψ) * cos (ψ / 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [trapezoidalCosSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.cast_zero, zero_mul, cos_zero, uniformTrapWeight_zero, Nat.cast_one, one_mul,
      uniformTrapWeight_self]
    have hsin := sin_eq_two_mul_sin_half_mul_cos_half ψ
    have hcos : cos ψ = 2 * cos (ψ / 2) ^ 2 - 1 := by
      linarith [one_add_cos_eq_two_mul_cos_half_sq ψ]
    rw [hsin, hcos]; ring
  | succ k hk ih =>
    have hstep : trapezoidalCosSum (k + 1) ψ = trapezoidalCosSum k ψ +
        (1 / 2) * cos ((k : ℝ) * ψ) + (1 / 2) * cos (((k + 1 : ℕ) : ℝ) * ψ) :=
      sum_uniformTrapWeight_succ hk fun n ↦ cos ((n : ℝ) * ψ)
    rw [hstep, mul_add, mul_add, ih]
    have hadd := sin_add ((k : ℝ) * ψ) (ψ / 2)
    have hsub := sin_sub (((k + 1 : ℕ) : ℝ) * ψ) (ψ / 2)
    rw [show ((k + 1 : ℕ) : ℝ) * ψ - ψ / 2 = (k : ℝ) * ψ + ψ / 2 by push_cast; ring] at hsub
    linarith

/-- Quotient closed form for the composite trapezoidal cosine sum whenever `sin(ψ / 2) ≠ 0`. -/
theorem trapezoidalCosSum_eq_sin_mul_cos_div {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ}
    (hsin : sin (ψ / 2) ≠ 0) :
    trapezoidalCosSum N ψ = sin ((N : ℝ) * ψ) * cos (ψ / 2) / (2 * sin (ψ / 2)) :=
  eq_div_of_mul_eq (mul_ne_zero two_ne_zero hsin)
    (by rw [mul_comm]; exact two_mul_sin_half_mul_trapezoidalCosSum hN ψ)

/-- Tangent closed form `trapezoidalCosSum N ψ = sin(N ψ) / (2 tan(ψ / 2))` away from both
`sin(ψ / 2) = 0` and `cos(ψ / 2) = 0`. -/
theorem trapezoidalCosSum_eq_sin_div_two_mul_tan {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ}
    (hsin : sin (ψ / 2) ≠ 0) (hcos : cos (ψ / 2) ≠ 0) :
    trapezoidalCosSum N ψ = sin ((N : ℝ) * ψ) / (2 * tan (ψ / 2)) := by
  rw [trapezoidalCosSum_eq_sin_mul_cos_div hN hsin, tan_eq_sin_div_cos]; field_simp

/-- At any integer multiple of `2π`, the composite trapezoidal cosine sum equals `N`. -/
theorem trapezoidalCosSum_of_mul_eq_two_pi_int {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ}
    (hψ : ∃ k : ℤ, ψ = 2 * π * k) : trapezoidalCosSum N ψ = N := by
  rcases hψ with ⟨k, rfl⟩
  have hcos : ∀ n : ℕ, cos ((n : ℝ) * (2 * π * (k : ℝ))) = 1 := fun n ↦ by
    rw [show (n : ℝ) * (2 * π * (k : ℝ)) = ((n * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      cos_int_mul_two_pi]
  simp only [trapezoidalCosSum_def, hcos, mul_one]
  induction N, hN using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]; norm_num
  | succ m hm ih =>
    have hstep := sum_uniformTrapWeight_succ hm (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hstep; rw [hstep, ih]; push_cast; ring

/-- At any nontrivial `N`-th root-of-unity phase (`N ψ = 2 π k` with `sin(ψ / 2) ≠ 0`), the
composite trapezoidal cosine sum vanishes. -/
theorem trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ}
    (hsin : sin (ψ / 2) ≠ 0) (hNψ : ∃ k : ℤ, (N : ℝ) * ψ = 2 * π * k) :
    trapezoidalCosSum N ψ = 0 := by
  rw [trapezoidalCosSum_eq_sin_mul_cos_div hN hsin]
  rcases hNψ with ⟨k, hk⟩
  rw [hk, show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi,
    zero_mul, zero_div]

/-- Termwise derivative of `Real.trapezoidalCosSum`. -/
theorem hasDerivAt_trapezoidalCosSum (N : ℕ) (ψ : ℝ) :
    HasDerivAt (trapezoidalCosSum N)
      (-∑ n ∈ Finset.range (N + 1), uniformTrapWeight N n * (n : ℝ) * sin ((n : ℝ) * ψ)) ψ := by
  have hterm : ∀ n ∈ Finset.range (N + 1),
      HasDerivAt (fun x : ℝ ↦ uniformTrapWeight N n * cos ((n : ℝ) * x))
        (-(uniformTrapWeight N n * (n : ℝ) * sin ((n : ℝ) * ψ))) ψ := fun n _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) ψ := by
      simpa using (hasDerivAt_id' ψ).const_mul (n : ℝ)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1.cos.const_mul (uniformTrapWeight N n)
  have hsum := HasDerivAt.fun_sum hterm
  rwa [Finset.sum_neg_distrib] at hsum

private lemma hasDerivAt_deriv_trapezoidalCosSum (N : ℕ) (ψ : ℝ) :
    HasDerivAt (deriv (trapezoidalCosSum N))
      (-∑ n ∈ Finset.range (N + 1), uniformTrapWeight N n * (n : ℝ) ^ 2 * cos ((n : ℝ) * ψ)) ψ := by
  have hderiv_eq : deriv (trapezoidalCosSum N) =
      fun x ↦ -∑ n ∈ Finset.range (N + 1), uniformTrapWeight N n * (n : ℝ) * sin ((n : ℝ) * x) := by
    ext x; exact (hasDerivAt_trapezoidalCosSum N x).deriv
  rw [hderiv_eq]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      HasDerivAt (fun x : ℝ ↦ uniformTrapWeight N n * (n : ℝ) * sin ((n : ℝ) * x))
        (uniformTrapWeight N n * (n : ℝ) ^ 2 * cos ((n : ℝ) * ψ)) ψ := fun n _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) ψ := by
      simpa using (hasDerivAt_id' ψ).const_mul (n : ℝ)
    have h3 := h1.sin.const_mul (uniformTrapWeight N n * (n : ℝ))
    rwa [show uniformTrapWeight N n * (n : ℝ) * (cos ((n : ℝ) * ψ) * (n : ℝ)) =
        uniformTrapWeight N n * (n : ℝ) ^ 2 * cos ((n : ℝ) * ψ) by ring] at h3
  exact (HasDerivAt.fun_sum hterm).neg

private lemma hasDerivAt_sin_half (ψ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ sin (x / 2)) ((1 / 2) * cos (ψ / 2)) ψ := by
  have h := ((hasDerivAt_id' ψ).div_const 2).sin
  rwa [show cos (ψ / 2) * (1 / 2) = (1 / 2) * cos (ψ / 2) by ring] at h

private lemma hasDerivAt_cos_half (ψ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cos (x / 2)) (-(1 / 2) * sin (ψ / 2)) ψ := by
  have h := ((hasDerivAt_id' ψ).div_const 2).cos
  rwa [show -sin (ψ / 2) * (1 / 2) = -(1 / 2) * sin (ψ / 2) by ring] at h

private lemma hasDerivAt_two_sin_half (ψ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * sin (x / 2)) (cos (ψ / 2)) ψ := by
  have h := (hasDerivAt_sin_half ψ).const_mul 2
  rwa [show 2 * ((1 / 2) * cos (ψ / 2)) = cos (ψ / 2) by ring] at h

private lemma cos_sin_of_two_pi_int {x : ℝ} (hx : ∃ k : ℤ, x = 2 * π * k) :
    cos x = 1 ∧ sin x = 0 := by
  rcases hx with ⟨k, rfl⟩
  exact ⟨by rw [show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring, cos_int_mul_two_pi],
    by rw [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]⟩

private lemma deriv_trapezoidalCosSum_prod_identity {N : ℕ} (hN : 1 ≤ N) (ψ : ℝ) :
    cos (ψ / 2) * trapezoidalCosSum N ψ + 2 * sin (ψ / 2) * deriv (trapezoidalCosSum N) ψ =
      (N : ℝ) * cos ((N : ℝ) * ψ) * cos (ψ / 2) - (1 / 2) * sin ((N : ℝ) * ψ) * sin (ψ / 2) := by
  have hfun : (fun x : ℝ ↦ 2 * sin (x / 2) * trapezoidalCosSum N x) =
      fun x ↦ sin ((N : ℝ) * x) * cos (x / 2) :=
    funext fun x ↦ two_mul_sin_half_mul_trapezoidalCosSum hN x
  have hmulN : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) ψ := by
    simpa using (hasDerivAt_id' ψ).const_mul (N : ℝ)
  have hL := (hasDerivAt_two_sin_half ψ).fun_mul
    (hasDerivAt_trapezoidalCosSum N ψ).differentiableAt.hasDerivAt
  rw [hfun] at hL
  linarith [hL.unique (hmulN.sin.fun_mul (hasDerivAt_cos_half ψ))]

/-- Exact first derivative of `Real.trapezoidalCosSum N` at any nontrivial `N`-th root-of-unity
phase (`N ψ = 2 π k` with `sin(ψ / 2) ≠ 0`). -/
theorem deriv_trapezoidalCosSum_of_mul_eq_two_pi_int {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ}
    (hsin : sin (ψ / 2) ≠ 0) (hNψ : ∃ k : ℤ, (N : ℝ) * ψ = 2 * π * k) :
    deriv (trapezoidalCosSum N) ψ = (N : ℝ) * cos (ψ / 2) / (2 * sin (ψ / 2)) := by
  have hprod := deriv_trapezoidalCosSum_prod_identity hN ψ
  obtain ⟨hcosN, hsinN⟩ := cos_sin_of_two_pi_int hNψ
  rw [trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int hN hsin hNψ, mul_zero, zero_add, hcosN,
    hsinN] at hprod
  exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hsin) (by linarith)

/-- Exact second derivative of `Real.trapezoidalCosSum N` at any nontrivial `N`-th root-of-unity
phase (`N ψ = 2 π k` with `sin(ψ / 2) ≠ 0`). -/
theorem deriv_deriv_trapezoidalCosSum_of_mul_eq_two_pi_int {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ}
    (hsin : sin (ψ / 2) ≠ 0) (hNψ : ∃ k : ℤ, (N : ℝ) * ψ = 2 * π * k) :
    deriv (deriv (trapezoidalCosSum N)) ψ = -(N : ℝ) / (2 * sin (ψ / 2) ^ 2) := by
  have hfun : (fun x : ℝ ↦
      cos (x / 2) * trapezoidalCosSum N x + 2 * sin (x / 2) * deriv (trapezoidalCosSum N) x) =
      fun x ↦ (N : ℝ) * cos ((N : ℝ) * x) * cos (x / 2) -
        (1 / 2) * sin ((N : ℝ) * x) * sin (x / 2) :=
    funext fun x ↦ deriv_trapezoidalCosSum_prod_identity hN x
  have hmulN : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) ψ := by
    simpa using (hasDerivAt_id' ψ).const_mul (N : ℝ)
  have hL := ((hasDerivAt_cos_half ψ).fun_mul
      (hasDerivAt_trapezoidalCosSum N ψ).differentiableAt.hasDerivAt).fun_add
    ((hasDerivAt_two_sin_half ψ).fun_mul
      (hasDerivAt_deriv_trapezoidalCosSum N ψ).differentiableAt.hasDerivAt)
  have hR := ((hmulN.cos.const_mul (N : ℝ)).fun_mul (hasDerivAt_cos_half ψ)).fun_sub
    ((hmulN.sin.const_mul (1 / 2)).fun_mul (hasDerivAt_sin_half ψ))
  rw [hfun] at hL
  have heq := hL.unique hR
  obtain ⟨hcosN, hsinN⟩ := cos_sin_of_two_pi_int hNψ
  rw [trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int hN hsin hNψ,
    deriv_trapezoidalCosSum_of_mul_eq_two_pi_int hN hsin hNψ, hcosN, hsinN] at heq
  apply eq_div_of_mul_eq (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin))
  have hcalc : sin (ψ / 2) * (cos (ψ / 2) * ((N : ℝ) * cos (ψ / 2) / (2 * sin (ψ / 2)))) =
      (N : ℝ) * cos (ψ / 2) ^ 2 / 2 := by field_simp
  nlinarith [hcalc, sin_sq_add_cos_sq (ψ / 2), congrArg (sin (ψ / 2) * ·) heq]

private lemma deriv_trapezoidalCosSum_zero (N : ℕ) : deriv (trapezoidalCosSum N) 0 = 0 := by
  rw [(hasDerivAt_trapezoidalCosSum N 0).deriv]; simp

private lemma deriv_deriv_trapezoidalCosSum_zero {N : ℕ} (hN : 1 ≤ N) :
    deriv (deriv (trapezoidalCosSum N)) 0 = -((N : ℝ) * (2 * (N : ℝ) ^ 2 + 1)) / 6 := by
  have hsum : 6 * ∑ n ∈ Finset.range (N + 1), uniformTrapWeight N n * (n : ℝ) ^ 2 =
      (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1) := by
    induction N, hN using Nat.le_induction with
    | base => simp [Finset.sum_range_succ]; norm_num
    | succ m hm ih =>
      rw [sum_uniformTrapWeight_succ hm (fun n ↦ (n : ℝ) ^ 2)]; push_cast; linarith
  rw [(hasDerivAt_deriv_trapezoidalCosSum N 0).deriv]
  simp only [mul_zero, cos_zero, mul_one]; linarith

/-! ### Discrete cosine filter and optimal baseline parameter -/

/-- Weighted discrete cosine time-averaging filter over `N + 1` uniform sample times `n * h` with
quadrature weights `σ`. -/
noncomputable def discreteCosineFilter (ω T α h : ℝ) (N : ℕ) (σ : ℕ → ℝ) (μ : ℝ) : ℝ :=
  (2 / T) *
    ∑ n ∈ Finset.range (N + 1), σ n * (cos (ω * ((n : ℝ) * h)) - α / 2) * cos (μ * ((n : ℝ) * h))

/-- Definitional unfolding of `Real.discreteCosineFilter`. -/
theorem discreteCosineFilter_def (ω T α h : ℝ) (N : ℕ) (σ : ℕ → ℝ) (μ : ℝ) :
    discreteCosineFilter ω T α h N σ μ =
      (2 / T) * ∑ n ∈ Finset.range (N + 1),
        σ n * (cos (ω * ((n : ℝ) * h)) - α / 2) * cos (μ * ((n : ℝ) * h)) := rfl

@[simp, grind =]
theorem discreteCosineFilter_neg (ω T α h : ℝ) (N : ℕ) (σ : ℕ → ℝ) (μ : ℝ) :
    discreteCosineFilter ω T α h N σ (-μ) = discreteCosineFilter ω T α h N σ μ := by
  simp only [discreteCosineFilter_def, neg_mul, cos_neg]

/-- `Real.discreteCosineFilter` is continuous in the test frequency `μ`. -/
@[fun_prop]
theorem continuous_discreteCosineFilter (ω T α h : ℝ) (N : ℕ) (σ : ℕ → ℝ) :
    Continuous (discreteCosineFilter ω T α h N σ) := by
  unfold discreteCosineFilter; fun_prop

/-- Exact derivative of `Real.discreteCosineFilter` with respect to the test frequency `μ`. -/
theorem hasDerivAt_discreteCosineFilter (ω T α h : ℝ) (N : ℕ) (σ : ℕ → ℝ) (μ : ℝ) :
    HasDerivAt (discreteCosineFilter ω T α h N σ)
      (-(2 / T) * ∑ n ∈ Finset.range (N + 1),
        σ n * (cos (ω * ((n : ℝ) * h)) - α / 2) * ((n : ℝ) * h) * sin (μ * ((n : ℝ) * h))) μ := by
  have hterm : ∀ n ∈ Finset.range (N + 1),
      HasDerivAt (fun x : ℝ ↦
        σ n * (cos (ω * ((n : ℝ) * h)) - α / 2) * cos (x * ((n : ℝ) * h)))
        (-(σ n * (cos (ω * ((n : ℝ) * h)) - α / 2) * ((n : ℝ) * h) *
          sin (μ * ((n : ℝ) * h)))) μ := fun n _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * ((n : ℝ) * h)) ((n : ℝ) * h) μ := by
      simpa using (hasDerivAt_id' μ).mul_const ((n : ℝ) * h)
    have h3 := h1.cos.const_mul (σ n * (cos (ω * ((n : ℝ) * h)) - α / 2))
    rwa [show σ n * (cos (ω * ((n : ℝ) * h)) - α / 2) *
        (-sin (μ * ((n : ℝ) * h)) * ((n : ℝ) * h)) =
        -(σ n * (cos (ω * ((n : ℝ) * h)) - α / 2) * ((n : ℝ) * h) *
          sin (μ * ((n : ℝ) * h))) by ring] at h3
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (2 / T)
  rwa [Finset.sum_neg_distrib, mul_neg, ← neg_mul] at hsum

/-- `Real.discreteCosineFilter` is differentiable in the test frequency `μ`. -/
@[fun_prop]
theorem differentiable_discreteCosineFilter (ω T α h : ℝ) (N : ℕ) (σ : ℕ → ℝ) :
    Differentiable ℝ (discreteCosineFilter ω T α h N σ) :=
  fun μ ↦ (hasDerivAt_discreteCosineFilter ω T α h N σ μ).differentiableAt

/-- Pole-free optimal baseline cancellation parameter `cos θ / (1 + cos θ)` for a discrete
trapezoidal cosine filter at phase increment `θ = ω * h`. -/
noncomputable def optimalDiscreteFilterAlpha (θ : ℝ) : ℝ :=
  cos θ / (1 + cos θ)

/-- Definitional unfolding of `Real.optimalDiscreteFilterAlpha`. -/
theorem optimalDiscreteFilterAlpha_def (θ : ℝ) :
    optimalDiscreteFilterAlpha θ = cos θ / (1 + cos θ) := rfl

private lemma sin_half_ne_zero_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : sin (θ / 2) ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])).ne'

/-- Tangent-ratio form `optimalDiscreteFilterAlpha θ = tan (θ / 2) / tan θ` on
`(0, π) \ {π / 2}`. -/
theorem optimalDiscreteFilterAlpha_eq_tan_div_tan {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hθ2 : θ ≠ π / 2) : optimalDiscreteFilterAlpha θ = tan (θ / 2) / tan θ := by
  have hsin_half := sin_half_ne_zero_of_Ioo hθ
  have hcos_half : cos (θ / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩).ne'
  have hcos : cos θ ≠ 0 := by
    rcases lt_or_gt_of_ne hθ2 with hlt | hgt
    · exact (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hlt⟩).ne'
    · exact (cos_neg_of_mem_Ioo_pi_div_two_pi hgt hθ.2).ne
  rw [optimalDiscreteFilterAlpha_def, tan_eq_sin_div_cos, tan_eq_sin_div_cos,
    one_add_cos_eq_two_mul_cos_half_sq θ, sin_eq_two_mul_sin_half_mul_cos_half θ]
  field_simp

/-- Continuous-time limit `optimalDiscreteFilterAlpha θ → 1 / 2` as `θ → 0`. -/
theorem tendsto_optimalDiscreteFilterAlpha_zero :
    Tendsto optimalDiscreteFilterAlpha (𝓝 0) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt optimalDiscreteFilterAlpha 0 :=
    continuous_cos.continuousAt.div (continuousAt_const.add continuous_cos.continuousAt) (by simp)
  simpa [optimalDiscreteFilterAlpha_def, one_add_one_eq_two] using hcont.tendsto

/-! ### Uniform composite trapezoidal specialization and local-maximum optimality -/

/-- Exact decomposition of the uniform composite trapezoidal discrete cosine filter into three
shifted evaluations of `Real.trapezoidalCosSum`. -/
theorem discreteCosineFilter_uniformTrap_eq {ω T α h : ℝ} {N : ℕ} (hN : 1 ≤ N) (hh : h ≠ 0)
    (hT : T = (N : ℝ) * h) (μ : ℝ) :
    discreteCosineFilter ω T α h N (fun n ↦ h * uniformTrapWeight N n) μ =
      (1 / (N : ℝ)) * (trapezoidalCosSum N ((ω - μ) * h) +
        trapezoidalCosSum N ((ω + μ) * h) - α * trapezoidalCosSum N (μ * h)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [discreteCosineFilter_def, hT, trapezoidalCosSum_def, trapezoidalCosSum_def,
    trapezoidalCosSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * ((ω - μ) * h) = ω * ((n : ℝ) * h) - μ * ((n : ℝ) * h) by ring,
    show (n : ℝ) * ((ω + μ) * h) = ω * ((n : ℝ) * h) + μ * ((n : ℝ) * h) by ring,
    show (n : ℝ) * (μ * h) = μ * ((n : ℝ) * h) by ring, cos_sub, cos_add]
  field_simp; ring

private lemma hasDerivAt_three_shift {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c s ω α h μ : ℝ) :
    HasDerivAt (fun x ↦ c * (s * g ((ω - x) * h) + g ((ω + x) * h) - α * g (x * h)))
      (c * h * (-s * deriv g ((ω - μ) * h) + deriv g ((ω + μ) * h) - α * deriv g (μ * h))) μ := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ (ω - x) * h) (-h) μ := by
    simpa using ((hasDerivAt_const μ ω).fun_sub (hasDerivAt_id' μ)).mul_const h
  have hd2 : HasDerivAt (fun x : ℝ ↦ (ω + x) * h) h μ := by
    simpa using ((hasDerivAt_const μ ω).fun_add (hasDerivAt_id' μ)).mul_const h
  have hd3 : HasDerivAt (fun x : ℝ ↦ x * h) h μ := by simpa using (hasDerivAt_id' μ).mul_const h
  have hc1 : HasDerivAt (fun x : ℝ ↦ g ((ω - x) * h)) (deriv g ((ω - μ) * h) * -h) μ :=
    (hg ((ω - μ) * h)).hasDerivAt.comp μ hd1
  have hc2 : HasDerivAt (fun x : ℝ ↦ g ((ω + x) * h)) (deriv g ((ω + μ) * h) * h) μ :=
    (hg ((ω + μ) * h)).hasDerivAt.comp μ hd2
  have hc3 : HasDerivAt (fun x : ℝ ↦ g (x * h)) (deriv g (μ * h) * h) μ :=
    (hg (μ * h)).hasDerivAt.comp μ hd3
  have hall := (((hc1.const_mul s).fun_add hc2).fun_sub (hc3.const_mul α)).const_mul c
  rwa [show c * (s * (deriv g ((ω - μ) * h) * -h) + deriv g ((ω + μ) * h) * h -
      α * (deriv g (μ * h) * h)) =
      c * h * (-s * deriv g ((ω - μ) * h) + deriv g ((ω + μ) * h) - α * deriv g (μ * h)) by
    ring] at hall

/-- At an integer number of sub-Nyquist carrier periods (`N (ω h) = 2 π Np` with `ω h ∈ (0, π)`),
the uniform trapezoidal discrete cosine filter evaluates to `1` at `μ = ω` for every `α`. -/
theorem discreteCosineFilter_uniformTrap_self {ω T h : ℝ} {N Np : ℕ} (hN : 1 ≤ N) (hh : h ≠ 0)
    (hT : T = (N : ℝ) * h) (hωh : (N : ℝ) * (ω * h) = 2 * π * Np) (hθ : ω * h ∈ Ioo 0 π)
    (α : ℝ) :
    discreteCosineFilter ω T α h N (fun n ↦ h * uniformTrapWeight N n) ω = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [discreteCosineFilter_uniformTrap_eq hN hh hT ω]
  have h0 := trapezoidalCosSum_of_mul_eq_two_pi_int hN (ψ := (ω - ω) * h) ⟨0, by ring⟩
  have hsin2 : sin ((ω + ω) * h / 2) ≠ 0 := by
    rw [show (ω + ω) * h / 2 = ω * h by ring]; exact (sin_pos_of_mem_Ioo hθ).ne'
  have h2 := trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int hN hsin2
    ⟨2 * (Np : ℤ), by push_cast; linarith⟩
  have h1 := trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int hN (sin_half_ne_zero_of_Ioo hθ)
    ⟨(Np : ℤ), by push_cast; exact hωh⟩
  rw [h0, h2, h1]; field_simp; ring

private lemma hasDerivAt_discreteCosineFilter_uniformTrap {ω T α h : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hh : h ≠ 0) (hT : T = (N : ℝ) * h) (μ : ℝ) :
    HasDerivAt (discreteCosineFilter ω T α h N (fun n ↦ h * uniformTrapWeight N n))
      ((h / (N : ℝ)) * (-deriv (trapezoidalCosSum N) ((ω - μ) * h) +
        deriv (trapezoidalCosSum N) ((ω + μ) * h) -
        α * deriv (trapezoidalCosSum N) (μ * h))) μ := by
  rw [show discreteCosineFilter ω T α h N (fun n ↦ h * uniformTrapWeight N n) =
      fun x ↦ (1 / (N : ℝ)) * (1 * trapezoidalCosSum N ((ω - x) * h) +
        trapezoidalCosSum N ((ω + x) * h) - α * trapezoidalCosSum N (x * h)) from
    funext fun x ↦ by rw [one_mul]; exact discreteCosineFilter_uniformTrap_eq hN hh hT x]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hasDerivAt_three_shift
    (fun y ↦ (hasDerivAt_trapezoidalCosSum N y).differentiableAt) (1 / (N : ℝ)) 1 ω α h μ

private lemma hasDerivAt_deriv_discreteCosineFilter_uniformTrap {ω T α h : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hh : h ≠ 0) (hT : T = (N : ℝ) * h) (μ : ℝ) :
    HasDerivAt (deriv (discreteCosineFilter ω T α h N (fun n ↦ h * uniformTrapWeight N n)))
      ((h ^ 2 / (N : ℝ)) * (deriv (deriv (trapezoidalCosSum N)) ((ω - μ) * h) +
        deriv (deriv (trapezoidalCosSum N)) ((ω + μ) * h) -
        α * deriv (deriv (trapezoidalCosSum N)) (μ * h))) μ := by
  rw [show deriv (discreteCosineFilter ω T α h N (fun n ↦ h * uniformTrapWeight N n)) =
      fun x ↦ (h / (N : ℝ)) * ((-1) * deriv (trapezoidalCosSum N) ((ω - x) * h) +
        deriv (trapezoidalCosSum N) ((ω + x) * h) - α * deriv (trapezoidalCosSum N) (x * h)) from
    funext fun x ↦ by
      simp only [neg_one_mul]; exact (hasDerivAt_discreteCosineFilter_uniformTrap hN hh hT x).deriv]
  have hd := hasDerivAt_three_shift
    (fun y ↦ (hasDerivAt_deriv_trapezoidalCosSum N y).differentiableAt) (h / (N : ℝ)) (-1) ω α h μ
  rwa [show h / (N : ℝ) * h * (-(-1) * deriv (deriv (trapezoidalCosSum N)) ((ω - μ) * h) +
      deriv (deriv (trapezoidalCosSum N)) ((ω + μ) * h) -
      α * deriv (deriv (trapezoidalCosSum N)) (μ * h)) =
      h ^ 2 / (N : ℝ) * (deriv (deriv (trapezoidalCosSum N)) ((ω - μ) * h) +
      deriv (deriv (trapezoidalCosSum N)) ((ω + μ) * h) -
      α * deriv (deriv (trapezoidalCosSum N)) (μ * h)) by ring] at hd

/-- Stationarity at the carrier frequency `μ = ω`: with the optimal baseline parameter
`α = optimalDiscreteFilterAlpha (ω * h)`, the first derivative of the uniform trapezoidal discrete
cosine filter vanishes at `ω`. -/
theorem deriv_discreteCosineFilter_uniformTrap_self_eq_zero {ω T h : ℝ} {N Np : ℕ} (hN : 1 ≤ N)
    (hh : h ≠ 0) (hT : T = (N : ℝ) * h) (hωh : (N : ℝ) * (ω * h) = 2 * π * Np)
    (hθ : ω * h ∈ Ioo 0 π) :
    deriv (discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * h)) h N
      (fun n ↦ h * uniformTrapWeight N n)) ω = 0 := by
  set θ := ω * h
  rw [(hasDerivAt_discreteCosineFilter_uniformTrap hN hh hT ω).deriv]
  have h0 : deriv (trapezoidalCosSum N) ((ω - ω) * h) = 0 := by
    rw [show (ω - ω) * h = 0 by ring]; exact deriv_trapezoidalCosSum_zero N
  have hsin_half := sin_half_ne_zero_of_Ioo hθ
  have hcos_half : cos (θ / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩).ne'
  have h2 : deriv (trapezoidalCosSum N) ((ω + ω) * h) = (N : ℝ) * cos θ / (2 * sin θ) := by
    have hsin2 : sin ((ω + ω) * h / 2) ≠ 0 := by
      rw [show (ω + ω) * h / 2 = θ by ring]; exact (sin_pos_of_mem_Ioo hθ).ne'
    rw [deriv_trapezoidalCosSum_of_mul_eq_two_pi_int hN hsin2
      ⟨2 * (Np : ℤ), by push_cast; linarith⟩, show (ω + ω) * h / 2 = θ by ring]
  have h1 := deriv_trapezoidalCosSum_of_mul_eq_two_pi_int hN hsin_half
    ⟨(Np : ℤ), by push_cast; exact hωh⟩
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [h0, h2, h1, optimalDiscreteFilterAlpha_def, neg_zero, zero_add,
    sin_eq_two_mul_sin_half_mul_cos_half θ, one_add_cos_eq_two_mul_cos_half_sq θ]
  field_simp; ring

/-- Strict concavity at the carrier frequency `μ = ω`: with the optimal baseline parameter
`α = optimalDiscreteFilterAlpha (ω * h)`, the second derivative of the uniform trapezoidal discrete
cosine filter at `ω` is strictly negative. -/
theorem deriv_deriv_discreteCosineFilter_uniformTrap_self_neg {ω T h : ℝ} {N Np : ℕ} (hN : 1 ≤ N)
    (hh : h ≠ 0) (hT : T = (N : ℝ) * h) (hωh : (N : ℝ) * (ω * h) = 2 * π * Np)
    (hθ : ω * h ∈ Ioo 0 π) :
    deriv (deriv (discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * h)) h N
      (fun n ↦ h * uniformTrapWeight N n))) ω < 0 := by
  set θ := ω * h
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [(hasDerivAt_deriv_discreteCosineFilter_uniformTrap hN hh hT ω).deriv]
  have h0 : deriv (deriv (trapezoidalCosSum N)) ((ω - ω) * h) =
      -((N : ℝ) * (2 * (N : ℝ) ^ 2 + 1)) / 6 := by
    rw [show (ω - ω) * h = 0 by ring]; exact deriv_deriv_trapezoidalCosSum_zero hN
  have hsin_half := sin_half_ne_zero_of_Ioo hθ
  have hcos_half : cos (θ / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩).ne'
  have hsin_pos : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have h2 : deriv (deriv (trapezoidalCosSum N)) ((ω + ω) * h) = -(N : ℝ) / (2 * sin θ ^ 2) := by
    have hsin2 : sin ((ω + ω) * h / 2) ≠ 0 := by
      rw [show (ω + ω) * h / 2 = θ by ring]; exact hsin_pos.ne'
    rw [deriv_deriv_trapezoidalCosSum_of_mul_eq_two_pi_int hN hsin2
      ⟨2 * (Np : ℤ), by push_cast; linarith⟩, show (ω + ω) * h / 2 = θ by ring]
  have h1 := deriv_deriv_trapezoidalCosSum_of_mul_eq_two_pi_int hN hsin_half
    ⟨(Np : ℤ), by push_cast; exact hωh⟩
  have hcomb : deriv (deriv (trapezoidalCosSum N)) ((ω + ω) * h) -
      optimalDiscreteFilterAlpha θ * deriv (deriv (trapezoidalCosSum N)) θ =
      (N : ℝ) * (2 * cos θ - 1) / (2 * sin θ ^ 2) := by
    rw [h2, h1, optimalDiscreteFilterAlpha_def, sin_eq_two_mul_sin_half_mul_cos_half θ,
      one_add_cos_eq_two_mul_cos_half_sq θ]; field_simp; ring
  rw [add_sub_assoc, h0, hcomb]
  refine mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hh) hN_pos) ?_
  by_cases hcos : 2 * cos θ - 1 ≤ 0
  · have := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN_pos.le hcos)
      (by positivity : 0 ≤ 2 * sin θ ^ 2)
    have hpos0 : 0 < (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1) := by positivity
    linarith
  · push Not at hcos
    have hθ_le : θ ≤ π / 2 := by
      by_contra hgt; push Not at hgt; linarith [cos_neg_of_mem_Ioo_pi_div_two_pi hgt hθ.2]
    have hNp_one : (1 : ℝ) ≤ Np := by
      exact_mod_cast (Nat.pos_of_ne_zero fun h0' ↦ by
        rw [h0', Nat.cast_zero, mul_zero] at hωh; linarith [mul_pos hN_pos hθ.1])
    have hsin_lb : 4 / (N : ℝ) ≤ sin θ := by
      have hθ_eq : 2 / π * θ = 4 * (Np : ℝ) / (N : ℝ) := by
        have hpi0 := pi_ne_zero; field_simp; linarith [hωh]
      have h4 : 4 / (N : ℝ) ≤ 4 * (Np : ℝ) / (N : ℝ) := by gcongr; linarith
      linarith [mul_le_sin hθ.1.le hθ_le]
    have hden : 32 / (N : ℝ) ^ 2 ≤ 2 * sin θ ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 4 / (N : ℝ)) hsin_lb
      have : 2 * (4 / (N : ℝ) * (4 / (N : ℝ))) = 32 / (N : ℝ) ^ 2 := by ring
      nlinarith
    have hub : (N : ℝ) * (2 * cos θ - 1) / (2 * sin θ ^ 2) ≤ (N : ℝ) ^ 3 / 32 :=
      (div_le_div_of_nonneg_right (by nlinarith [cos_le_one θ]) (by positivity)).trans
        ((div_le_div_of_nonneg_left hN_pos.le (by positivity) hden).trans_eq (by field_simp))
    have hpos_sum : 0 < 29 * (N : ℝ) ^ 3 + 16 * (N : ℝ) := by positivity
    linarith

/-- Local maximum optimality at the carrier frequency `μ = ω` for the uniform trapezoidal discrete
cosine filter with optimal baseline parameter `α = optimalDiscreteFilterAlpha (ω * h)`. -/
theorem isLocalMax_discreteCosineFilter_uniformTrap_self {ω T h : ℝ} {N Np : ℕ} (hN : 1 ≤ N)
    (hh : h ≠ 0) (hT : T = (N : ℝ) * h) (hωh : (N : ℝ) * (ω * h) = 2 * π * Np)
    (hθ : ω * h ∈ Ioo 0 π) :
    IsLocalMax (discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * h)) h N
      (fun n ↦ h * uniformTrapWeight N n)) ω :=
  isLocalMax_of_deriv_deriv_neg
    (deriv_deriv_discreteCosineFilter_uniformTrap_self_neg hN hh hT hωh hθ)
    (deriv_discreteCosineFilter_uniformTrap_self_eq_zero hN hh hT hωh hθ)
    (continuous_discreteCosineFilter ..).continuousAt

/-- Strict local maximum optimality at `μ = ω`: on a punctured neighborhood of `ω`, the uniform
trapezoidal discrete cosine filter with optimal baseline parameter lies strictly below its value
at `ω`. -/
theorem eventually_lt_discreteCosineFilter_uniformTrap_self {ω T h : ℝ} {N Np : ℕ} (hN : 1 ≤ N)
    (hh : h ≠ 0) (hT : T = (N : ℝ) * h) (hωh : (N : ℝ) * (ω * h) = 2 * π * Np)
    (hθ : ω * h ∈ Ioo 0 π) :
    ∀ᶠ μ in 𝓝[≠] ω,
      discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * h)) h N
        (fun n ↦ h * uniformTrapWeight N n) μ <
      discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * h)) h N
        (fun n ↦ h * uniformTrapWeight N n) ω := by
  let f := discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * h)) h N
    (fun n ↦ h * uniformTrapWeight N n)
  have hf_cont : Continuous f := continuous_discreteCosineFilter ..
  have hf1 : deriv f ω = 0 := deriv_discreteCosineFilter_uniformTrap_self_eq_zero hN hh hT hωh hθ
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) ω) ω :=
    (hasDerivAt_deriv_discreteCosineFilter_uniformTrap hN hh hT ω).differentiableAt.hasDerivAt
  have hneg : ∀ᶠ x in 𝓝[≠] ω, slope (deriv f) ω x < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).eventually
      (Iio_mem_nhds (deriv_deriv_discreteCosineFilter_uniformTrap_self_neg hN hh hT hωh hθ))
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg) with ⟨δ, hδ, hball⟩
  filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds ω hδ) {ω}] with μ hμ
  have hdist : |μ - ω| < δ := by simpa [Real.dist_eq] using hμ.1
  rcases lt_or_gt_of_ne hμ.2 with hlt | hgt
  · refine (strictMonoOn_of_deriv_pos (convex_Icc μ ω) hf_cont.continuousOn fun x hx ↦ ?_)
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    rw [interior_Icc] at hx
    have hxs := hball (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [(abs_lt.mp hdist).1, hx.1, hx.2]) hx.2.ne
    rw [slope_def_field, hf1, sub_zero, div_neg_iff] at hxs
    rcases hxs with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hx.2]
  · refine (strictAntiOn_of_deriv_neg (convex_Icc ω μ) hf_cont.continuousOn fun x hx ↦ ?_)
      (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    rw [interior_Icc] at hx
    have hxs := hball (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [(abs_lt.mp hdist).2, hx.1, hx.2]) hx.1.ne'
    rw [slope_def_field, hf1, sub_zero, div_neg_iff] at hxs
    rcases hxs with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hx.1]

/-- Nyquist aliasing failure: at the Nyquist phase increment `ω * h = π`, the uniform trapezoidal
discrete cosine filter evaluates to `2` (rather than `1`) at `μ = ω` for every `1 ≤ N`, `h ≠ 0`,
and `α ∈ ℝ`. -/
theorem discreteCosineFilter_uniformTrap_nyquist_eq_two {ω T h : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hh : h ≠ 0) (hT : T = (N : ℝ) * h) (hωh : ω * h = π) (α : ℝ) :
    discreteCosineFilter ω T α h N (fun n ↦ h * uniformTrapWeight N n) ω = 2 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [discreteCosineFilter_uniformTrap_eq hN hh hT ω]
  have h0 := trapezoidalCosSum_of_mul_eq_two_pi_int hN (ψ := (ω - ω) * h) ⟨0, by ring⟩
  have h2 := trapezoidalCosSum_of_mul_eq_two_pi_int hN (ψ := (ω + ω) * h)
    ⟨1, by push_cast; linarith⟩
  have h1 : trapezoidalCosSum N (ω * h) = 0 := by
    rw [hωh]
    have hprod := two_mul_sin_half_mul_trapezoidalCosSum hN π
    rw [sin_pi_div_two, cos_pi_div_two] at hprod; linarith
  rw [h0, h2, h1]; field_simp; ring

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Concrete witness for `Real.cosineFilter`: at `ω = 1`, `T = 2π`, `α = 1/2`, the response at the
carrier frequency `μ = 1` equals `1`. -/
theorem cosineFilter_one_two_pi_one : cosineFilter 1 (2 * π) (1 / 2) 1 = 1 :=
  cosineFilter_self_of_mul_eq_two_pi_mul_nat (N := 1) Nat.one_pos two_pi_pos.ne' (by simp) (1 / 2)

/-- Concrete witness for `Real.cosineFilter`: at `ω = 1`, `T = 2π`, `α = 1/2`, the response at the
second harmonic `μ = 2` vanishes. -/
theorem cosineFilter_one_two_pi_two : cosineFilter 1 (2 * π) (1 / 2) 2 = 0 := by
  simpa using cosineFilter_mul_nat_eq_zero (N := 1) (k := 2) (ω := 1) (T := 2 * π)
    Nat.one_pos two_pi_pos.ne' (by simp) le_rfl (1 / 2)

/-- Concrete witness: `optimalDiscreteFilterAlpha (π / 3) = 1 / 3`. -/
theorem optimalDiscreteFilterAlpha_pi_div_three : optimalDiscreteFilterAlpha (π / 3) = 1 / 3 := by
  rw [optimalDiscreteFilterAlpha_def, cos_pi_div_three]; norm_num

/-- Concrete witness: `optimalDiscreteFilterAlpha (π / 2) = 0`. -/
theorem optimalDiscreteFilterAlpha_pi_div_two : optimalDiscreteFilterAlpha (π / 2) = 0 := by
  rw [optimalDiscreteFilterAlpha_def, cos_pi_div_two]; norm_num

/-- Concrete Nyquist failure witness: for `N = 2`, `h = 1`, `T = 2`, `ω = π`, `α = 0`, the uniform
trapezoidal discrete cosine filter evaluates to `2 ≠ 1` at `μ = π`. -/
theorem discreteCosineFilter_uniformTrap_nyquist_witness :
    discreteCosineFilter π 2 0 1 2 (fun n ↦ 1 * uniformTrapWeight 2 n) π = 2 ∧
      discreteCosineFilter π 2 0 1 2 (fun n ↦ 1 * uniformTrapWeight 2 n) π ≠ 1 := by
  have hval : discreteCosineFilter π 2 0 1 2 (fun n ↦ 1 * uniformTrapWeight 2 n) π = 2 :=
    discreteCosineFilter_uniformTrap_nyquist_eq_two (N := 2) (by decide) one_ne_zero (by norm_num)
      (by ring) 0
  exact ⟨hval, by rw [hval]; norm_num⟩

end Real
