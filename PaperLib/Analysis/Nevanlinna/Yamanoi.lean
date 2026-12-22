module

public import PaperLib.Analysis.Nevanlinna.LogDensity
public import PaperLib.Analysis.Nevanlinna.Milloux
public import PaperLib.Meta.Megatheorem

/-!
# Yamanoi's Theorem on Zeros of Higher Derivatives

This module provides Yamanoi's second-main-theorem inequality for zeros of higher derivatives
(K. Yamanoi, *Zeros of higher derivatives of meromorphic functions in the complex plane*,
Proc. London Math. Soc. (3) 106 (2013), 703–780), together with its standard
`@[megatheorem_corollary]` consequences and unmarked theorems under standard Lean axioms
establishing base cases and hypothesis sharpness:

1. **Unmarked base cases and sharpness witnesses (under standard Lean axioms)**:
   - `yamanoi_higher_deriv_zeros_k_zero`: unconditional `k = 0` bound for arbitrary
     `Meromorphic f` and `1 ≤ r` via `sum_sub_truncatedLogCounting_le_logCounting_deriv_zero`.
   - `characteristic_cexp_top`, `yamanoi_higher_deriv_zeros_cexp`, and
     `yamanoi_higher_deriv_zeros_cexp_eq_and_lt`: unconditional `f = Complex.exp` witness with
     `T(r, exp) = r / π` (`0 ≤ r`), `E = ∅`, and the exact equality-and-strict-inequality chain
     `LHS = 0 < ε r / π = N(r, 1/(exp)⁽ᵏ⁺¹⁾) + ε * T(r, exp)` for `0 < ε`, `0 < r`.
   - `not_isTranscendental_inv` and `not_yamanoi_higher_deriv_zeros_inv`: sharpness counterexample
     dropping `IsTranscendental f` with `f = (·)⁻¹`, `k = 1`, `A = ∅`, and any `ε < 1`.
   - `not_isTranscendental_pow_three` and `not_yamanoi_higher_deriv_zeros_pow_three`: sharpness
     counterexample dropping `IsTranscendental f` with `f = fun z ↦ z ^ 3`, `k = 3`, `A = {0}`,
     and any `ε < 2 / 3`.
   - `not_yamanoi_higher_deriv_zeros_neg_eps`: sharpness counterexample showing `0 < ε` cannot be
     relaxed to `ε < 0` on `f = Complex.exp` (`k = 1`, `A = ∅`, `ε = -1`).
2. **Canonical megatheorem (`ValueDistribution.yamanoi_higher_deriv_zeros`)**:
   for any transcendental meromorphic `f : ℂ → ℂ`, `k ≥ 1`, `ε > 0`, and `A : Finset ℂ`, there
   exists `E ⊆ (e, ∞)` of zero logarithmic density (`HasZeroLogDensity E`) such that for all
   `r > e` with `r ∉ E`,
   `k * N̄(r, f) + ∑ a ∈ A, (N(r, 1/(f - a)) - N̄(r, 1/(f - a))) ≤ N(r, 1/f⁽ᵏ⁺¹⁾) + ε * T(r, f)`.
3. **Standard `@[megatheorem_corollary]` consequences**:
   - `yamanoi_higher_deriv_zeros_singleton_zero`: `A = {0}` specialization.
   - `yamanoi_higher_deriv_zeros_empty`: `A = ∅` specialization.
   - `yamanoi_higher_deriv_zeros_goldberg`: Gol'dberg's `m ≥ 2` inequality
     `N̄(r, f) ≤ (m - 1)⁻¹ * N(r, 1/f⁽ᵐ⁾) + (ε / (m - 1)) * T(r, f) ≤ N(r, 1/f⁽ᵐ⁾) + ε * T(r, f)`.
   - `yamanoi_higher_deriv_zeros_avoiding_hasZeroLogDensity`: combines Yamanoi's exceptional set
     with an arbitrary prescribed `E₀` satisfying `HasZeroLogDensity E₀`.
   - `yamanoi_higher_deriv_zeros_frequently` and
     `yamanoi_higher_deriv_zeros_singleton_zero_frequently`: arbitrarily large `r ∉ E₀` with
     `r > exp 1` satisfying Yamanoi's inequality.

## Main declarations

* `ValueDistribution.yamanoi_higher_deriv_zeros_k_zero`
* `ValueDistribution.characteristic_cexp_top`
* `ValueDistribution.yamanoi_higher_deriv_zeros_cexp`
* `ValueDistribution.yamanoi_higher_deriv_zeros_cexp_eq_and_lt`
* `ValueDistribution.not_isTranscendental_inv`
* `ValueDistribution.not_yamanoi_higher_deriv_zeros_inv`
* `ValueDistribution.not_isTranscendental_pow_three`
* `ValueDistribution.not_yamanoi_higher_deriv_zeros_pow_three`
* `ValueDistribution.not_yamanoi_higher_deriv_zeros_neg_eps`
* `ValueDistribution.yamanoi_higher_deriv_zeros`
* `ValueDistribution.yamanoi_higher_deriv_zeros_singleton_zero`
* `ValueDistribution.yamanoi_higher_deriv_zeros_empty`
* `ValueDistribution.yamanoi_higher_deriv_zeros_goldberg`
* `ValueDistribution.yamanoi_higher_deriv_zeros_avoiding_hasZeroLogDensity`
* `ValueDistribution.yamanoi_higher_deriv_zeros_frequently`
* `ValueDistribution.yamanoi_higher_deriv_zeros_singleton_zero_frequently`

## Source correspondence

* K. Yamanoi, *Zeros of higher derivatives of meromorphic functions in the complex plane*,
  Proc. London Math. Soc. (3) 106 (2013), 703–780, Theorem 1.1: `yamanoi_higher_deriv_zeros`
  and its `@[megatheorem_corollary]` consequences.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *A note on Hayman's conjecture*, arXiv:2003.08846 (2020)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeromorphicOn Metric Real Set Topology
open scoped Finset

namespace ValueDistribution

/-! ### Section 1: Unmarked Base Cases and Sharpness Counterexamples -/

section StandardAxioms

private lemma iteratedDeriv_cexp (n : ℕ) : iteratedDeriv n Complex.exp = Complex.exp := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih => rw [iteratedDeriv_succ', Complex.deriv_exp, ih]

private lemma divisor_cexp : divisor Complex.exp univ = 0 := by
  ext z
  have han : AnalyticOnNhd ℂ Complex.exp univ :=
    Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ
  rw [han.divisor_apply (mem_univ z),
    analyticOrderAt_eq_zero.mpr (Or.inr (Complex.exp_ne_zero z))]
  simp

private lemma divisor_cexp_sub_posPart_le_one (a z : ℂ) :
    (divisor (fun w ↦ Complex.exp w - a) univ)⁺ z ≤ 1 := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp w - a
  have hdiff : Differentiable ℂ g := Complex.differentiable_exp.sub (differentiable_const a)
  have han : AnalyticOnNhd ℂ g univ := hdiff.differentiableOn.analyticOnNhd isOpen_univ
  rw [Function.locallyFinsuppWithin.posPart_apply, han.divisor_apply (mem_univ z)]
  by_cases hgz : g z = 0
  · have hderiv : deriv g z = Complex.exp z := by
      change deriv (fun w ↦ Complex.exp w - a) z = Complex.exp z
      rw [deriv_sub_const, Complex.deriv_exp]
    have hord : analyticOrderAt g z = 1 :=
      (han z (mem_univ z)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hgz
        (hderiv ▸ Complex.exp_ne_zero z)
    rw [hord]
    simp
  · rw [analyticOrderAt_eq_zero.mpr (Or.inr hgz)]
    simp

private lemma truncatedLogCounting_cexp_coe_eq (a : ℂ) (r : ℝ) :
    truncatedLogCounting Complex.exp a r = logCounting Complex.exp a r := by
  have htr : (divisor (fun w ↦ Complex.exp w - a) univ)⁺.truncate₁ =
      (divisor (fun w ↦ Complex.exp w - a) univ)⁺ := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate_apply]
    exact min_eq_left (divisor_cexp_sub_posPart_le_one a z)
  simp only [truncatedLogCounting_coe, logCounting_coe, htr]

private lemma divisor_id_univ :
    divisor (id : ℂ → ℂ) univ = Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ) := by
  ext z
  have hid : (id : ℂ → ℂ) = (· - (0 : ℂ)) := funext fun w ↦ (sub_zero w).symm
  rw [hid]
  by_cases hz : z = 0
  · subst hz
    simpa using divisor_sub_const_self (𝕜 := ℂ) (z₀ := (0 : ℂ)) (U := univ) (mem_univ 0)
  · simpa [hz] using divisor_sub_const_of_ne (𝕜 := ℂ) (U := univ) (z₀ := (0 : ℂ)) hz

private lemma logCounting_single_zero_one {r : ℝ} (hr : 1 ≤ r) :
    Function.locallyFinsuppWithin.logCounting
      (Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ)) r = log r := by
  have h0r : ‖(0 : ℂ)‖ ≤ r := by simp [zero_le_one.trans hr]
  rw [Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const h0r]
  simp

private lemma logCounting_id_zero {r : ℝ} (hr : 1 ≤ r) :
    logCounting (id : ℂ → ℂ) 0 r = log r := by
  have hpos : (divisor (id : ℂ → ℂ) univ)⁺ = Function.locallyFinsuppWithin.single (0 : ℂ) 1 := by
    rw [divisor_id_univ, posPart_eq_self.mpr]
    intro z
    by_cases hz : z = 0 <;> simp [hz]
  rw [logCounting_zero, hpos, logCounting_single_zero_one hr]

private lemma truncatedLogCounting_id_zero {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (id : ℂ → ℂ) 0 r = log r := by
  have hpos : (divisor (id : ℂ → ℂ) univ)⁺ = Function.locallyFinsuppWithin.single (0 : ℂ) 1 := by
    rw [divisor_id_univ, posPart_eq_self.mpr]
    intro z
    by_cases hz : z = 0 <;> simp [hz]
  have htr : (Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ)).truncate₁ =
      Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ) := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> norm_num
  rw [truncatedLogCounting_zero, hpos, htr, logCounting_single_zero_one hr]

private lemma characteristic_id_top {r : ℝ} (hr : 1 ≤ r) :
    characteristic (id : ℂ → ℂ) ⊤ r = log r := by
  have hdiv : (divisor (id : ℂ → ℂ) univ)⁻ = 0 := by
    rw [divisor_id_univ, negPart_eq_zero]
    intro z
    by_cases hz : z = 0 <;> simp [hz]
  have hprox : proximity (id : ℂ → ℂ) ⊤ r = log r := by
    rw [proximity_top]
    refine circleAverage_const_on_circle fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg (zero_le_one.trans hr)] at hz
    simp only [id_eq, hz,
      posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hr)]; exact hr)]
  simp [characteristic, hprox, logCounting_top, hdiv]

private lemma characteristic_inv_top {r : ℝ} (hr : 1 ≤ r) :
    characteristic (fun z : ℂ ↦ z⁻¹) ⊤ r = log r := by
  have hprox : proximity (fun z : ℂ ↦ z⁻¹) ⊤ r = 0 := by
    rw [proximity_top]
    refine circleAverage_const_on_circle fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg (zero_le_one.trans hr)] at hz
    rw [norm_inv, hz, posLog_eq_zero_iff, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr))]
    exact inv_le_one_of_one_le₀ hr
  have hcnt : logCounting (fun z : ℂ ↦ z⁻¹) ⊤ r = log r := by
    rw [show (fun z : ℂ ↦ z⁻¹) = (id : ℂ → ℂ)⁻¹ from rfl, logCounting_inv, logCounting_id_zero hr]
  change proximity (fun z : ℂ ↦ z⁻¹) ⊤ r + logCounting (fun z : ℂ ↦ z⁻¹) ⊤ r = log r
  rw [hprox, hcnt, zero_add]

private lemma logCounting_iteratedDeriv_two_inv_zero (r : ℝ) :
    logCounting (iteratedDeriv (1 + 1) (fun z : ℂ ↦ z⁻¹)) 0 r = 0 := by
  let f : ℂ → ℂ := fun z ↦ z⁻¹
  have hf : Meromorphic f := Meromorphic.id.inv
  have hf2 : Meromorphic (iteratedDeriv 2 f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hf.deriv.deriv
  have hdiv_le : divisor (iteratedDeriv 2 f) univ ≤ 0 := fun z ↦ by
    rw [divisor_apply hf2.meromorphicOn (mem_univ z)]
    by_cases hz : z = 0
    · subst hz
      have hord0 : meromorphicOrderAt f 0 = (-1 : ℤ) := by
        change meromorphicOrderAt (id : ℂ → ℂ)⁻¹ 0 = _
        rw [meromorphicOrderAt_inv, meromorphicOrderAt_id]
        rfl
      have hord1 : meromorphicOrderAt (deriv f) 0 = (-2 : ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (by norm_num) hord0
      have hord2 : meromorphicOrderAt (iteratedDeriv 2 f) 0 = (-3 : ℤ) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (by norm_num) hord1
      rw [hord2]
      norm_num
    · have hderiv1 : deriv f =ᶠ[𝓝 z] fun w ↦ -(w ^ 2)⁻¹ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
        exact (hasDerivAt_inv hw).deriv
      have hderiv2 : iteratedDeriv 2 f =ᶠ[𝓝 z] fun w ↦ 2 * (w ^ 3)⁻¹ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        filter_upwards [hderiv1.deriv, isOpen_compl_singleton.mem_nhds hz] with w hdw hw
        rw [hdw]
        have hd : HasDerivAt (fun x : ℂ ↦ -(x ^ 2)⁻¹) (2 * (w ^ 3)⁻¹) w := by
          have hpow : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * w) w := by
            simpa using hasDerivAt_pow 2 w
          have hinv := (hpow.inv (pow_ne_zero 2 hw)).neg
          convert hinv using 1
          field_simp [hw]
        exact hd.deriv
      have han : AnalyticAt ℂ (fun w : ℂ ↦ 2 * (w ^ 3)⁻¹) z := by
        refine analyticAt_const.mul ((analyticAt_id.pow 3).inv (pow_ne_zero 3 hz))
      have hord : meromorphicOrderAt (iteratedDeriv 2 f) z = 0 := by
        rw [meromorphicOrderAt_congr (nhdsWithin_le_nhds hderiv2), han.meromorphicOrderAt_eq,
          han.analyticOrderAt_eq_zero.mpr
            (mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 3 hz)))]
        simp
      rw [hord]
      simp
  have hpos : (divisor (iteratedDeriv 2 f) univ)⁺ = 0 := posPart_eq_zero.mpr hdiv_le
  rw [show (1 + 1 : ℕ) = 2 from rfl, logCounting_zero, hpos, map_zero, Pi.zero_apply]

private lemma iteratedDeriv_four_pow_three :
    iteratedDeriv (3 + 1) (fun z : ℂ ↦ z ^ 3) = 0 := by
  have hd1 : deriv (fun z : ℂ ↦ z ^ 3) = fun z : ℂ ↦ 3 * z ^ 2 := by
    ext z; simp [(hasDerivAt_pow 3 z).deriv]
  have hd2 : deriv (fun z : ℂ ↦ 3 * z ^ 2) = fun z : ℂ ↦ 6 * z := by
    ext z
    have h := (hasDerivAt_pow 2 z).const_mul (3 : ℂ)
    convert h.deriv using 1; ring
  have hd3 : deriv (fun z : ℂ ↦ 6 * z) = fun _ : ℂ ↦ (6 : ℂ) := by
    ext z; simp
  have hd4 : deriv (fun _ : ℂ ↦ (6 : ℂ)) = 0 := by
    ext z; simp
  rw [show (3 + 1 : ℕ) = 4 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3, hd4]

/-- Unmarked base case under standard Lean axioms (`k = 0`) of Yamanoi's inequality: for any
meromorphic function `f : ℂ → ℂ`, finite set `A : Finset ℂ`, and `1 ≤ r`,
`0 * N̄(r, f) + ∑ a ∈ A, (N(r, 1/(f - a)) - N̄(r, 1/(f - a))) ≤ N(r, 1/f')`. -/
theorem yamanoi_higher_deriv_zeros_k_zero {f : ℂ → ℂ} (hf : Meromorphic f) (A : Finset ℂ)
    {r : ℝ} (hr : 1 ≤ r) :
    (0 : ℝ) * truncatedLogCounting f ⊤ r +
        ∑ a ∈ A, (logCounting f a r - truncatedLogCounting f a r) ≤
      logCounting (iteratedDeriv (0 + 1) f) 0 r := by
  simpa [iteratedDeriv_one] using sum_sub_truncatedLogCounting_le_logCounting_deriv_zero hf A hr

/-- Unmarked theorem under standard Lean axioms: exact Nevanlinna characteristic of
`Complex.exp` at `⊤` for `0 ≤ r` is `r / Real.pi`. -/
theorem characteristic_cexp_top {r : ℝ} (hr : 0 ≤ r) :
    characteristic Complex.exp ⊤ r = r / Real.pi := by
  rw [characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r,
    proximity_top, circleAverage_def, smul_eq_mul]
  have hfn : (fun θ : ℝ ↦ posLog ‖Complex.exp (circleMap 0 r θ)‖) =
      fun θ : ℝ ↦ max (r * cos θ) 0 := by
    ext θ
    have hre : (circleMap (0 : ℂ) r θ).re = r * cos θ := by
      rw [circleMap, zero_add, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp [Complex.norm_exp, hre, Real.posLog_def, max_comm]
  rw [hfn]
  have hcont : Continuous fun θ : ℝ ↦ max (r * cos θ) 0 :=
    (continuous_const.mul continuous_cos).max continuous_const
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ max (r * cos θ) 0) MeasureTheory.volume 0 (π / 2) :=
    hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ max (r * cos θ) 0)
      MeasureTheory.volume (π / 2) (3 * π / 2) :=
    hcont.intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ max (r * cos θ) 0)
      MeasureTheory.volume (3 * π / 2) (2 * π) :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hi1 : ∫ θ in (0 : ℝ)..(π / 2), max (r * cos θ) 0 = r := by
    have hcongr : ∫ θ in (0 : ℝ)..(π / 2), max (r * cos θ) 0 =
        ∫ θ in (0 : ℝ)..(π / 2), r * cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
      exact max_eq_left (mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩))
    rw [hcongr, intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two, sin_zero,
      sub_zero, mul_one]
  have hi2 : ∫ θ in (π / 2)..(3 * π / 2), max (r * cos θ) 0 = 0 := by
    have hcongr : ∫ θ in (π / 2)..(3 * π / 2), max (r * cos θ) 0 =
        ∫ θ in (π / 2)..(3 * π / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by linarith [pi_pos] : π / 2 ≤ 3 * π / 2)] at hθ
      have hcos : cos θ ≤ 0 := by
        have hsin := sin_nonneg_of_mem_Icc (x := θ - π / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rwa [sin_sub_pi_div_two, neg_nonneg] at hsin
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr hcos)
    rw [hcongr, intervalIntegral.integral_zero]
  have hi3 : ∫ θ in (3 * π / 2)..(2 * π), max (r * cos θ) 0 = r := by
    have hcongr : ∫ θ in (3 * π / 2)..(2 * π), max (r * cos θ) 0 =
        ∫ θ in (3 * π / 2)..(2 * π), r * cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by linarith [pi_pos] : 3 * π / 2 ≤ 2 * π)] at hθ
      have hcos : 0 ≤ cos θ := by
        rw [← cos_sub_two_pi]
        exact cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [pi_pos, hθ.2]⟩
      exact max_eq_left (mul_nonneg hr hcos)
    rw [hcongr, intervalIntegral.integral_const_mul, integral_cos, sin_two_pi,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    ring
  rw [hi1, hi2, hi3]
  field_simp [pi_pos.ne']
  ring

/-- Unmarked witness under standard Lean axioms (`f = Complex.exp`): for all `k : ℕ`,
`A : Finset ℂ`, `0 ≤ ε`, and `1 ≤ r`, Yamanoi's inequality holds unconditionally with empty
exceptional set `E = ∅`. -/
theorem yamanoi_higher_deriv_zeros_cexp (k : ℕ) (A : Finset ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {r : ℝ} (hr : 1 ≤ r) :
    (k : ℝ) * truncatedLogCounting Complex.exp ⊤ r +
        ∑ a ∈ A, (logCounting Complex.exp a r - truncatedLogCounting Complex.exp a r) ≤
      logCounting (iteratedDeriv (k + 1) Complex.exp) 0 r +
        ε * characteristic Complex.exp ⊤ r := by
  have htop : truncatedLogCounting Complex.exp ⊤ r = 0 := by
    simp [truncatedLogCounting_top, divisor_cexp]
  have hsum : ∑ a ∈ A, (logCounting Complex.exp a r - truncatedLogCounting Complex.exp a r) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [truncatedLogCounting_cexp_coe_eq a r, sub_self]
  have hderiv : logCounting (iteratedDeriv (k + 1) Complex.exp) 0 r = 0 := by
    simp [iteratedDeriv_cexp, logCounting_zero, divisor_cexp]
  rw [htop, mul_zero, zero_add, hsum, hderiv, zero_add]
  exact mul_nonneg hε (characteristic_nonneg hr)

/-- Unmarked exact verification witness under standard Lean axioms (`f = Complex.exp`): for all
`k : ℕ`, `A : Finset ℂ`, `0 < ε`, and `0 < r`,
`k * N̄(r, exp) + ∑ a ∈ A, (N(r, 1/(exp - a)) - N̄(r, 1/(exp - a))) = 0`, `0 < ε * r / Real.pi`,
and `N(r, 1/(exp)⁽ᵏ⁺¹⁾) + ε * T(r, exp) = ε * r / Real.pi`. -/
theorem yamanoi_higher_deriv_zeros_cexp_eq_and_lt (k : ℕ) (A : Finset ℂ) {ε : ℝ} (hε : 0 < ε)
    {r : ℝ} (hr : 0 < r) :
    (k : ℝ) * truncatedLogCounting Complex.exp ⊤ r +
          ∑ a ∈ A, (logCounting Complex.exp a r - truncatedLogCounting Complex.exp a r) =
        0 ∧
      0 < ε * r / Real.pi ∧
      logCounting (iteratedDeriv (k + 1) Complex.exp) 0 r +
          ε * characteristic Complex.exp ⊤ r =
        ε * r / Real.pi := by
  have htop : truncatedLogCounting Complex.exp ⊤ r = 0 := by
    simp [truncatedLogCounting_top, divisor_cexp]
  have hsum : ∑ a ∈ A, (logCounting Complex.exp a r - truncatedLogCounting Complex.exp a r) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [truncatedLogCounting_cexp_coe_eq a r, sub_self]
  have hderiv : logCounting (iteratedDeriv (k + 1) Complex.exp) 0 r = 0 := by
    simp [iteratedDeriv_cexp, logCounting_zero, divisor_cexp]
  refine ⟨by rw [htop, mul_zero, zero_add, hsum], div_pos (mul_pos hε hr) Real.pi_pos, ?_⟩
  rw [hderiv, zero_add, characteristic_cexp_top hr.le, mul_div_assoc']

/-- Unmarked witness under standard Lean axioms showing that `z ↦ z⁻¹` is not transcendental. -/
theorem not_isTranscendental_inv : ¬ IsTranscendental (fun z : ℂ ↦ z⁻¹) := by
  intro hf
  have hev : (fun r : ℝ ↦ log r / characteristic (fun z : ℂ ↦ z⁻¹) ⊤ r) =ᶠ[atTop] fun _ ↦ 1 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    rw [characteristic_inv_top hr.le, div_self (log_pos hr).ne']
  have hlim : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := hf.2.2.congr' hev
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Unmarked sharpness counterexample under standard Lean axioms dropping `IsTranscendental f`
for `f = (·)⁻¹`, `k = 1`, `A = ∅`, and any `ε < 1`: no set `E` of zero logarithmic density can
avoid violation of Yamanoi's inequality for all `r > exp 1`. -/
theorem not_yamanoi_higher_deriv_zeros_inv {ε : ℝ} (hε : ε < 1) :
    ¬ ∃ E : Set ℝ, HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (1 : ℝ) * truncatedLogCounting (fun z : ℂ ↦ z⁻¹) ⊤ r +
            ∑ a ∈ (∅ : Finset ℂ),
              (logCounting (fun z : ℂ ↦ z⁻¹) a r -
                truncatedLogCounting (fun z : ℂ ↦ z⁻¹) a r) ≤
          logCounting (iteratedDeriv (1 + 1) (fun z : ℂ ↦ z⁻¹)) 0 r +
            ε * characteristic (fun z : ℂ ↦ z⁻¹) ⊤ r := by
  rintro ⟨E, hE, h⟩
  obtain ⟨r, hrE, hr_exp⟩ :=
    (hE.frequently_notMem.and_eventually (eventually_gt_atTop (Real.exp 1))).exists
  have hr1 : 1 < r := (Real.one_le_exp zero_le_one).trans_lt hr_exp
  have hineq := h r hr_exp hrE
  have htr : truncatedLogCounting (fun z : ℂ ↦ z⁻¹) ⊤ r = log r := by
    rw [show (fun z : ℂ ↦ z⁻¹) = (id : ℂ → ℂ)⁻¹ from rfl, truncatedLogCounting_inv,
      truncatedLogCounting_id_zero hr1.le]
  rw [htr, Finset.sum_empty, logCounting_iteratedDeriv_two_inv_zero r,
    characteristic_inv_top hr1.le] at hineq
  nlinarith [log_pos hr1]

/-- Unmarked witness under standard Lean axioms showing that `z ↦ z ^ 3` is not
transcendental. -/
theorem not_isTranscendental_pow_three : ¬ IsTranscendental (fun z : ℂ ↦ z ^ 3) := by
  intro hf
  have hev : (fun r : ℝ ↦ log r / characteristic (fun z : ℂ ↦ z ^ 3) ⊤ r) =ᶠ[atTop]
      fun _ ↦ 1 / 3 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    rw [show (fun z : ℂ ↦ z ^ 3) = (id : ℂ → ℂ) ^ 3 from rfl,
      characteristic_pow_top Meromorphic.id, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      characteristic_id_top hr.le]
    field_simp [(log_pos hr).ne']
  have hlim : Tendsto (fun _ : ℝ ↦ (1 / 3 : ℝ)) atTop (𝓝 0) := hf.2.2.congr' hev
  have hne : (1 / 3 : ℝ) ≠ 0 := by norm_num
  exact hne (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Unmarked sharpness counterexample under standard Lean axioms dropping `IsTranscendental f`
for the entire polynomial `f = fun z : ℂ ↦ z ^ 3`, `k = 3`, `A = {0}`, and any `ε < 2 / 3`: no set
`E` of zero logarithmic density can satisfy Yamanoi's inequality for all `r > exp 1`. -/
theorem not_yamanoi_higher_deriv_zeros_pow_three {ε : ℝ} (hε : ε < 2 / 3) :
    ¬ ∃ E : Set ℝ, HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (3 : ℝ) * truncatedLogCounting (fun z : ℂ ↦ z ^ 3) ⊤ r +
            ∑ a ∈ ({0} : Finset ℂ),
              (logCounting (fun z : ℂ ↦ z ^ 3) a r -
                truncatedLogCounting (fun z : ℂ ↦ z ^ 3) a r) ≤
          logCounting (iteratedDeriv (3 + 1) (fun z : ℂ ↦ z ^ 3)) 0 r +
            ε * characteristic (fun z : ℂ ↦ z ^ 3) ⊤ r := by
  rintro ⟨E, hE, h⟩
  obtain ⟨r, hrE, hr_exp⟩ :=
    (hE.frequently_notMem.and_eventually (eventually_gt_atTop (Real.exp 1))).exists
  have hr1 : 1 < r := (Real.one_le_exp zero_le_one).trans_lt hr_exp
  have hineq := h r hr_exp hrE
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ z ^ 3) := differentiable_id.pow 3
  have htop_le : truncatedLogCounting (fun z : ℂ ↦ z ^ 3) ⊤ r ≤ 0 := by
    refine (truncatedLogCounting_le hr1.le).trans_eq ?_
    exact logCounting_top_of_differentiable hdiff r
  have htop0 : truncatedLogCounting (fun z : ℂ ↦ z ^ 3) ⊤ r = 0 :=
    le_antisymm htop_le (truncatedLogCounting_nonneg hr1.le)
  have hpow0 : logCounting (fun z : ℂ ↦ z ^ 3) 0 r = 3 * log r := by
    rw [show (fun z : ℂ ↦ z ^ 3) = (id : ℂ → ℂ) ^ 3 from rfl, logCounting_pow_zero Meromorphic.id,
      Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, logCounting_id_zero hr1.le]
  have htr0 : truncatedLogCounting (fun z : ℂ ↦ z ^ 3) 0 r = log r := by
    have hdiv : (divisor ((id : ℂ → ℂ) ^ 3) univ)⁺ =
        Function.locallyFinsuppWithin.single (0 : ℂ) (3 : ℤ) := by
      rw [divisor_pow Meromorphic.id.meromorphicOn 3, divisor_id_univ, posPart_eq_self.mpr]
      · ext z
        simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
          Function.locallyFinsuppWithin.single_apply]
        split_ifs <;> ring
      · intro z
        simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
          Function.locallyFinsuppWithin.single_apply]
        split_ifs <;> norm_num
    have htr_single : (Function.locallyFinsuppWithin.single (0 : ℂ) (3 : ℤ)).truncate₁ =
        Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ) := by
      ext z
      simp only [Function.locallyFinsuppWithin.truncate_apply,
        Function.locallyFinsuppWithin.single_apply]
      split_ifs <;> norm_num
    rw [show (fun z : ℂ ↦ z ^ 3) = (id : ℂ → ℂ) ^ 3 from rfl, truncatedLogCounting_zero, hdiv,
      htr_single, logCounting_single_zero_one hr1.le]
  have hT : characteristic (fun z : ℂ ↦ z ^ 3) ⊤ r = 3 * log r := by
    rw [show (fun z : ℂ ↦ z ^ 3) = (id : ℂ → ℂ) ^ 3 from rfl,
      characteristic_pow_top Meromorphic.id, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      characteristic_id_top hr1.le]
  rw [htop0, Finset.sum_singleton, WithTop.coe_zero, hpow0, htr0, iteratedDeriv_four_pow_three,
    logCounting_const_zero, Pi.zero_apply, hT] at hineq
  nlinarith [log_pos hr1]

/-- Unmarked sharpness counterexample under standard Lean axioms showing that `0 < ε` cannot be
relaxed to `ε < 0` in Yamanoi's theorem, even for `f = Complex.exp` (`k = 1`, `A = ∅`,
`ε = -1`). -/
theorem not_yamanoi_higher_deriv_zeros_neg_eps :
    ¬ ∃ E : Set ℝ, HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (1 : ℝ) * truncatedLogCounting Complex.exp ⊤ r +
            ∑ a ∈ (∅ : Finset ℂ),
              (logCounting Complex.exp a r - truncatedLogCounting Complex.exp a r) ≤
          logCounting (iteratedDeriv (1 + 1) Complex.exp) 0 r +
            (-1 : ℝ) * characteristic Complex.exp ⊤ r := by
  rintro ⟨E, hE, h⟩
  obtain ⟨r, hrE, hr_exp, hT_pos⟩ :=
    (hE.frequently_notMem.and_eventually
      ((eventually_gt_atTop (Real.exp 1)).and isTranscendental_exp.2.1)).exists
  have hineq := h r hr_exp hrE
  have htop : truncatedLogCounting Complex.exp ⊤ r = 0 := by
    simp [truncatedLogCounting_top, divisor_cexp]
  have hderiv : logCounting (iteratedDeriv (1 + 1) Complex.exp) 0 r = 0 := by
    simp [iteratedDeriv_cexp, logCounting_zero, divisor_cexp]
  rw [htop, mul_zero, Finset.sum_empty, add_zero, hderiv, zero_add] at hineq
  linarith

end StandardAxioms

/-! ### Section 2: Yamanoi's Theorem on Zeros of Higher Derivatives -/

section Megatheorem

/-- **Yamanoi's Theorem on Zeros of Higher Derivatives** (K. Yamanoi, *Zeros of higher
derivatives of meromorphic functions in the complex plane*, Proc. London Math. Soc. (3) 106 (2013),
703–780, Theorem 1.1): for every transcendental meromorphic function `f : ℂ → ℂ`, integer `k ≥ 1`,
real `ε > 0`, and finite set `A : Finset ℂ`, there exists an exceptional set `E ⊆ (e, ∞)` of zero
logarithmic density (`HasZeroLogDensity E`) such that for all `r > e` outside `E`,
`k * N̄(r, f) + ∑ a ∈ A, (N(r, 1/(f - a)) - N̄(r, 1/(f - a))) ≤ N(r, 1/f⁽ᵏ⁺¹⁾) + ε * T(r, f)`. -/
megatheorem yamanoi_higher_deriv_zeros
    {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (A : Finset ℂ) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi (Real.exp 1) ∧ HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (k : ℝ) * truncatedLogCounting f ⊤ r +
          ∑ a ∈ A, (logCounting f a r - truncatedLogCounting f a r) ≤
        logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r

end Megatheorem

/-! ### Section 3: Standard Corollaries of Yamanoi's Theorem -/

section Corollaries

/-- Specialization of `ValueDistribution.yamanoi_higher_deriv_zeros` to `A = {0}`:
`k * N̄(r, f) + (N(r, 1/f) - N̄(r, 1/f)) ≤ N(r, 1/f⁽ᵏ⁺¹⁾) + ε * T(r, f)` outside a set of zero
logarithmic density in `(e, ∞)`. -/
@[megatheorem_corollary]
theorem yamanoi_higher_deriv_zeros_singleton_zero
    {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi (Real.exp 1) ∧ HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (k : ℝ) * truncatedLogCounting f ⊤ r +
            (logCounting f 0 r - truncatedLogCounting f 0 r) ≤
          logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r := by
  simpa [WithTop.coe_zero] using yamanoi_higher_deriv_zeros hf hk hε ({0} : Finset ℂ)

/-- Specialization of `ValueDistribution.yamanoi_higher_deriv_zeros` to `A = ∅`:
`k * N̄(r, f) ≤ N(r, 1/f⁽ᵏ⁺¹⁾) + ε * T(r, f)` outside a set of zero logarithmic density in
`(e, ∞)`. -/
@[megatheorem_corollary]
theorem yamanoi_higher_deriv_zeros_empty
    {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi (Real.exp 1) ∧ HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (k : ℝ) * truncatedLogCounting f ⊤ r ≤
          logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r := by
  simpa using yamanoi_higher_deriv_zeros hf hk hε (∅ : Finset ℂ)

/-- Gol'dberg's `m ≥ 2` bound from `ValueDistribution.yamanoi_higher_deriv_zeros`: for any
transcendental meromorphic `f : ℂ → ℂ`, `2 ≤ m`, and `0 < ε`, there exists `E ⊆ (e, ∞)` of zero
logarithmic density such that for all `r > e` outside `E`,
`N̄(r, f) ≤ (m - 1)⁻¹ * N(r, 1/f⁽ᵐ⁾) + (ε / (m - 1)) * T(r, f) ≤ N(r, 1/f⁽ᵐ⁾) + ε * T(r, f)`. -/
@[megatheorem_corollary]
theorem yamanoi_higher_deriv_zeros_goldberg
    {f : ℂ → ℂ} (hf : IsTranscendental f) {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi (Real.exp 1) ∧ HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        truncatedLogCounting f ⊤ r ≤
            (1 / ((m : ℝ) - 1)) * logCounting (iteratedDeriv m f) 0 r +
              (ε / ((m : ℝ) - 1)) * characteristic f ⊤ r ∧
          (1 / ((m : ℝ) - 1)) * logCounting (iteratedDeriv m f) 0 r +
              (ε / ((m : ℝ) - 1)) * characteristic f ⊤ r ≤
            logCounting (iteratedDeriv m f) 0 r + ε * characteristic f ⊤ r := by
  obtain ⟨E, hE_sub, hE_dens, hE⟩ :=
    yamanoi_higher_deriv_zeros_empty hf (k := m - 1) (hk := by omega) hε
  refine ⟨E, hE_sub, hE_dens, fun r hr_exp hrE ↦ ?_⟩
  have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr_exp.le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_pos : 0 < (m : ℝ) - 1 := zero_lt_one.trans_le hm1
  have hbound := hE r hr_exp hrE
  rw [show m - 1 + 1 = m by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hbound
  have hdiv : truncatedLogCounting f ⊤ r ≤
      (logCounting (iteratedDeriv m f) 0 r + ε * characteristic f ⊤ r) / ((m : ℝ) - 1) :=
    (le_div_iff₀' hm_pos).mpr hbound
  have hfirst : truncatedLogCounting f ⊤ r ≤
      (1 / ((m : ℝ) - 1)) * logCounting (iteratedDeriv m f) 0 r +
        (ε / ((m : ℝ) - 1)) * characteristic f ⊤ r :=
    hdiv.trans_eq (by ring)
  have hN_nn : 0 ≤ logCounting (iteratedDeriv m f) 0 r := logCounting_nonneg hr1
  have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
  have hinv_le : 1 / ((m : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hm1 hm_pos.le
  have heps_le : ε / ((m : ℝ) - 1) ≤ ε := div_le_self hε.le hm1
  refine ⟨hfirst, add_le_add ?_ ?_⟩
  · exact mul_le_of_le_one_left hN_nn hinv_le
  · exact mul_le_mul_of_nonneg_right heps_le hT_nn

/-- Exceptional-set combination form of `ValueDistribution.yamanoi_higher_deriv_zeros`: given any
prescribed `E₀ : Set ℝ` with `HasZeroLogDensity E₀`, there exists `E ⊆ (e, ∞)` of zero
logarithmic density containing `E₀ ∩ (e, ∞)` outside which Yamanoi's inequality holds for all
`r > e`. -/
@[megatheorem_corollary]
theorem yamanoi_higher_deriv_zeros_avoiding_hasZeroLogDensity
    {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (A : Finset ℂ) {E₀ : Set ℝ} (hE₀ : HasZeroLogDensity E₀) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi (Real.exp 1) ∧ HasZeroLogDensity E ∧
      E₀ ∩ Set.Ioi (Real.exp 1) ⊆ E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (k : ℝ) * truncatedLogCounting f ⊤ r +
            ∑ a ∈ A, (logCounting f a r - truncatedLogCounting f a r) ≤
          logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r := by
  obtain ⟨E₁, hE₁_sub, hE₁_dens, hE₁⟩ := yamanoi_higher_deriv_zeros hf hk hε A
  refine ⟨E₁ ∪ (E₀ ∩ Ioi (Real.exp 1)), union_subset hE₁_sub inter_subset_right,
    hasZeroLogDensity_union hE₁_dens (hasZeroLogDensity_subset inter_subset_left hE₀),
    subset_union_right, fun r hr_exp hrE ↦ hE₁ r hr_exp fun hmem ↦ hrE (Or.inl hmem)⟩

/-- Frequent-radius form of `ValueDistribution.yamanoi_higher_deriv_zeros`: given any `E₀ : Set ℝ`
with `HasZeroLogDensity E₀`, arbitrarily large radii `r > e` outside `E₀` satisfy Yamanoi's
inequality. -/
@[megatheorem_corollary]
theorem yamanoi_higher_deriv_zeros_frequently
    {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (A : Finset ℂ) {E₀ : Set ℝ} (hE₀ : HasZeroLogDensity E₀) :
    ∃ᶠ r : ℝ in atTop, r ∉ E₀ ∧ Real.exp 1 < r ∧
      (k : ℝ) * truncatedLogCounting f ⊤ r +
          ∑ a ∈ A, (logCounting f a r - truncatedLogCounting f a r) ≤
        logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r := by
  obtain ⟨E, _, hE_dens, hE₀_sub, hE⟩ :=
    yamanoi_higher_deriv_zeros_avoiding_hasZeroLogDensity hf hk hε A hE₀
  refine (hE_dens.frequently_notMem.and_eventually (eventually_gt_atTop (Real.exp 1))).mono ?_
  intro r ⟨hrE, hr_exp⟩
  exact ⟨fun hmem ↦ hrE (hE₀_sub ⟨hmem, hr_exp⟩), hr_exp, hE r hr_exp hrE⟩

/-- Frequent-radius `A = {0}` form of `ValueDistribution.yamanoi_higher_deriv_zeros`: given any
`E₀ : Set ℝ` with `HasZeroLogDensity E₀`, arbitrarily large radii `r > e` outside `E₀` satisfy
`k * N̄(r, f) + (N(r, 1/f) - N̄(r, 1/f)) ≤ N(r, 1/f⁽ᵏ⁺¹⁾) + ε * T(r, f)`. -/
@[megatheorem_corollary]
theorem yamanoi_higher_deriv_zeros_singleton_zero_frequently
    {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {E₀ : Set ℝ} (hE₀ : HasZeroLogDensity E₀) :
    ∃ᶠ r : ℝ in atTop, r ∉ E₀ ∧ Real.exp 1 < r ∧
      (k : ℝ) * truncatedLogCounting f ⊤ r +
          (logCounting f 0 r - truncatedLogCounting f 0 r) ≤
        logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r := by
  simpa [WithTop.coe_zero] using
    yamanoi_higher_deriv_zeros_frequently hf hk hε ({0} : Finset ℂ) hE₀

end Corollaries

end ValueDistribution
