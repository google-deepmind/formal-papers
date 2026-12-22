module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.Distributions.Semicircle.Moments

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds

/-!
# Holographic Quadratic Macdonald Integrals, Semicircle Bessel Moments, and Catalan Gamma Ratios

This module develops three reusable special-function identities bridging Macdonald's modified
Bessel functions `Real.besselK`, the first-kind modified Bessel function `Real.besselI`, the
Wigner semicircle measure `TauCeti.Probability.semicircleReal`, and the Catalan numbers `catalan`:

1. **Macdonald quadratic energy derivative, improper tail integral, and cutoff logarithmic
   asymptotic**: exact antiderivative
   `-(t * besselK 0 t * besselK 1 t)` of `x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)` on `(0, ∞)`,
   evaluation of `∫ x in Ioi ε, x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)` as
   `ε * besselK 0 ε * besselK 1 ε`,
   its Euler–Mascheroni logarithmic limit `-γ` as `ε → 0⁺`, and the rescaled radial mode identity
   and near-origin flux limit for `t ↦ besselK 0 (α * t)`.
2. **Wigner semicircle exponential moment via `Real.besselI 1`**: power-series evaluation of
   `∫ x, exp (c * x) ∂(semicircleReal 0 v)` and closed form
   `besselI 1 (2 * c * √v) / (c * √v)` for `0 < v` and `c ≠ 0`.
3. **Catalan–Gamma ratio identities**: expression of `catalan m` in terms of
   `Gamma (m + 1 / 2) / Gamma (m + 2)` and the even-exponent `π`-power Gamma ratio
   `π ^ ((2 * m - 1) / 2) * 2 ^ (2 * m) * Gamma ((2 * m + 1) / 2) / Gamma ((2 * m) / 2 + 2)`
   equaling `π ^ m * catalan m`.
4. **Concrete non-vacuity witnesses**: strict positivity of the quadratic Macdonald tail integral
   at `ε = 1`, concrete semicircle Bessel moment at `v = 1`, `c = 1`, and concrete Catalan–Gamma
   identity at `m = 2`.

## Main declarations

* `Real.hasDerivAt_besselK_zero`, `Real.hasDerivAt_mul_besselK_one`,
  `Real.hasDerivAt_neg_mul_besselK_zero_mul_besselK_one`,
  `Real.tendsto_mul_besselK_zero_mul_besselK_one_atTop`: derivatives of `K_0`, `t ↦ t K_1(t)`,
  the quadratic energy primitive `-(t K_0(t) K_1(t))`, and vanishing at `+∞`.
* `Real.integrableOn_mul_besselK_zero_sq_add_one_sq`,
  `Real.integral_Ioi_mul_besselK_zero_sq_add_one_sq`,
  `Real.tendsto_mul_besselK_zero_mul_besselK_one_add_log_nhdsGT_zero`,
  `Real.tendsto_integral_Ioi_mul_besselK_sq_add_log_nhdsGT_zero`: improper quadratic Macdonald
  integral on `(ε, ∞)` and its near-origin Euler–Mascheroni logarithmic asymptotic.
* `Real.hasDerivAt_mul_deriv_besselK_zero_mul`,
  `Real.tendsto_mul_deriv_besselK_zero_mul_nhdsGT_zero`: radial Sturm–Liouville derivative and
  near-origin boundary flux limit `-1` for `s ↦ K_0(α s)` (`0 < α`).
* `Real.hasSum_integral_exp_semicircleReal_zero`,
  `Real.integral_exp_semicircleReal_zero_eq_besselI_one`: exponential moment series and
  `Real.besselI 1` closed form for `TauCeti.Probability.semicircleReal 0 v`.
* `Real.catalan_eq_gamma_ratio`, `Real.pi_rpow_mul_two_pow_mul_gamma_ratio_even`: Catalan number
  Gamma-ratio formulas.
* `Real.integral_Ioi_one_mul_besselK_zero_sq_add_one_sq_pos`,
  `Real.integral_exp_semicircleReal_zero_one_one`,
  `Real.pi_rpow_mul_two_pow_mul_gamma_ratio_even_two`: concrete non-vacuity witnesses at `ε = 1`,
  `(v, c) = (1, 1)`, and `m = 2`.

## References

* Lukasz Stepien, Krzysztof Pomorski, *Bogomolny approach in description of superconducting
  structures*, arXiv:2308.09172 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace Real

/-! ### Macdonald quadratic energy derivative, tail integral, and logarithmic asymptotic -/

/-- For `0 < x`, `Real.besselK 0` has derivative `-besselK 1 x` at `x`. -/
theorem hasDerivAt_besselK_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselK 0) (-besselK 1 x) x := by
  refine (hasDerivAt_besselK 0 hx).congr_deriv ?_
  have hneg : besselK (0 - 1) x = besselK 1 x := by
    rw [zero_sub, besselK_neg_left]
  rw [hneg, zero_add]
  ring

/-- For `0 < x`, `t ↦ t * besselK 1 t` has derivative `-x * besselK 0 x` at `x`. -/
theorem hasDerivAt_mul_besselK_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * besselK 1 t) (-x * besselK 0 x) x := by
  have hd : HasDerivAt (besselK 1) ((1 / x) * besselK 1 x - besselK 2 x) x := by
    refine (hasDerivAt_besselK 1 hx).congr_deriv ?_
    rw [← deriv_besselK_eq_neg_add_div 1 hx, deriv_besselK 1 hx]
    norm_num
  refine ((hasDerivAt_id' x).mul hd).congr_deriv ?_
  have hrec := besselK_add_one_sub_besselK_sub_one 1 hx
  rw [show (1 : ℝ) + 1 = 2 by norm_num, sub_self] at hrec
  field_simp [hx.ne'] at hrec
  have hxinv : x * (1 / x) = 1 := mul_one_div_cancel hx.ne'
  linear_combination besselK 1 x * hxinv - hrec

/-- Exact radial antiderivative identity for Macdonald's functions on `(0, ∞)`:
the derivative of `t ↦ -(t * besselK 0 t * besselK 1 t)` at `x > 0` is
`x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)`. -/
theorem hasDerivAt_neg_mul_besselK_zero_mul_besselK_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -(t * besselK 0 t * besselK 1 t))
      (x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)) x := by
  have hprod : HasDerivAt (fun t : ℝ ↦ besselK 0 t * (t * besselK 1 t))
      (-besselK 1 x * (x * besselK 1 x) + besselK 0 x * (-x * besselK 0 x)) x :=
    (hasDerivAt_besselK_zero hx).mul (hasDerivAt_mul_besselK_one hx)
  have heq : (fun t : ℝ ↦ -(t * besselK 0 t * besselK 1 t)) =
      fun t : ℝ ↦ -(besselK 0 t * (t * besselK 1 t)) := by
    ext t; ring
  rw [heq]
  exact hprod.neg.congr_deriv (by ring)

/-- Rapid vanishing `t * besselK 0 t * besselK 1 t → 0` as `t → +∞`. -/
theorem tendsto_mul_besselK_zero_mul_besselK_one_atTop :
    Tendsto (fun t : ℝ ↦ t * besselK 0 t * besselK 1 t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t * exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
  have h0_lim : Tendsto (fun t : ℝ ↦ exp t * besselK 0 t) atTop (𝓝 0) :=
    PaperLib.Real.tendsto_exp_mul_besselK_atTop 0
  have h1_lim : Tendsto (fun t : ℝ ↦ exp t * besselK 1 t) atTop (𝓝 0) :=
    PaperLib.Real.tendsto_exp_mul_besselK_atTop 1
  have hprod : Tendsto (fun t : ℝ ↦ (t * exp (-t)) * exp (-t) *
      (exp t * besselK 0 t) * (exp t * besselK 1 t)) atTop (𝓝 0) := by
    simpa using ((h1.mul tendsto_exp_neg_atTop_nhds_zero).mul h0_lim).mul h1_lim
  refine hprod.congr' (Eventually.of_forall fun t ↦ ?_)
  have hexp : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  calc (t * exp (-t)) * exp (-t) * (exp t * besselK 0 t) * (exp t * besselK 1 t)
      = t * (exp (-t) * exp t) * (exp (-t) * exp t) * besselK 0 t * besselK 1 t := by ring
    _ = t * besselK 0 t * besselK 1 t := by rw [hexp]; ring

/-- For every `ε > 0`, `x ↦ x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)` is integrable on `(ε, ∞)`. -/
theorem integrableOn_mul_besselK_zero_sq_add_one_sq {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ ↦ x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)) (Ioi ε) := by
  have htop : Tendsto (fun t : ℝ ↦ -(t * besselK 0 t * besselK 1 t)) atTop (𝓝 0) := by
    simpa using tendsto_mul_besselK_zero_mul_besselK_one_atTop.neg
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x (hx : ε ≤ x) ↦ hasDerivAt_neg_mul_besselK_zero_mul_besselK_one (hε.trans_le hx))
    (fun x (hx : ε < x) ↦ by have hx0 : 0 < x := hε.trans hx; positivity) htop

/-- Exact evaluation of the improper quadratic Macdonald integral on `(ε, ∞)` for `ε > 0`:
`∫ x in Ioi ε, x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) = ε * besselK 0 ε * besselK 1 ε`. -/
theorem integral_Ioi_mul_besselK_zero_sq_add_one_sq {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Ioi ε, x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) =
      ε * besselK 0 ε * besselK 1 ε := by
  have htop : Tendsto (fun t : ℝ ↦ -(t * besselK 0 t * besselK 1 t)) atTop (𝓝 0) := by
    simpa using tendsto_mul_besselK_zero_mul_besselK_one_atTop.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x (hx : ε ≤ x) ↦ hasDerivAt_neg_mul_besselK_zero_mul_besselK_one (hε.trans_le hx))
    (fun x (hx : ε < x) ↦ by have hx0 : 0 < x := hε.trans hx; positivity) htop
  linarith

/-- Near-origin Euler–Mascheroni logarithmic asymptotic of `ε ↦ ε * besselK 0 ε * besselK 1 ε`:
`ε * besselK 0 ε * besselK 1 ε + log (ε / 2) → -eulerMascheroniConstant` as `ε → 0⁺`. -/
theorem tendsto_mul_besselK_zero_mul_besselK_one_add_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε * besselK 0 ε * besselK 1 ε + Real.log (ε / 2))
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hrem : Tendsto (fun ε : ℝ ↦ besselK 0 ε * (1 - ε * besselK 1 ε)) (𝓝[>] 0) (𝓝 0) := by
    have hlog1 : Tendsto (fun ε : ℝ ↦ log ε * ε ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hlog2 : Tendsto (fun ε : ℝ ↦ log ε * ε ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero zero_lt_two
    have hid0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    let B : ℝ → ℝ := fun ε ↦
      (log 2 + exp (-1)) * (-2 * (log ε * ε ^ (2 : ℝ)) + ε ^ 3) +
        2 * (log ε * ε ^ (1 : ℝ)) ^ 2 - (log ε * ε ^ (1 : ℝ)) * ε ^ 2
    have hB0 : Tendsto B (𝓝[>] 0) (𝓝 0) := by
      have hp2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hid0.pow 2
      have hp3 : Tendsto (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] 0) (𝓝 0) := by simpa using hid0.pow 3
      have ht1 : Tendsto (fun ε : ℝ ↦
          (log 2 + exp (-1)) * (-2 * (log ε * ε ^ (2 : ℝ)) + ε ^ 3)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((hlog2.const_mul (-2)).add hp3).const_mul (log 2 + exp (-1))
      have ht2 : Tendsto (fun ε : ℝ ↦ 2 * (log ε * ε ^ (1 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hlog1.pow 2).const_mul 2
      have ht3 : Tendsto (fun ε : ℝ ↦ (log ε * ε ^ (1 : ℝ)) * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using hlog1.mul hp2
      simpa [B] using (ht1.add ht2).sub ht3
    refine squeeze_zero' ?_ ?_ hB0
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε (hε : 0 < ε) (hε_lt : ε < 1 / 2)
      exact mul_nonneg (besselK_pos 0 hε).le
        (PaperLib.Real.one_sub_mul_besselK_one_bounds hε hε_lt.le).1
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε (hε : 0 < ε) (hε_lt : ε < 1 / 2)
      have hbK0 := besselK_zero_le_log_two_div_add_exp_neg_one hε (by linarith)
      have hbK1 := PaperLib.Real.one_sub_mul_besselK_one_bounds hε hε_lt.le
      calc besselK 0 ε * (1 - ε * besselK 1 ε)
          ≤ (log (2 / ε) + exp (-1)) * (2 * ε ^ 2 * log (1 / ε) + ε ^ 3) :=
            mul_le_mul hbK0 hbK1.2 hbK1.1 ((besselK_pos 0 hε).le.trans hbK0)
        _ = B ε := by
            dsimp only [B]
            rw [log_div two_ne_zero hε.ne', one_div, log_inv, rpow_one, rpow_two]
            ring
  have hdiff := PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero.sub hrem
  rw [sub_zero] at hdiff
  refine hdiff.congr' (Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  ring

/-- Near-origin Euler–Mascheroni logarithmic asymptotic of the quadratic Macdonald tail integral:
`(∫ x in Ioi ε, x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)) + log (ε / 2) → -eulerMascheroniConstant`
as `ε → 0⁺`. -/
theorem tendsto_integral_Ioi_mul_besselK_sq_add_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦
        (∫ x in Ioi ε, x * (besselK 0 x ^ 2 + besselK 1 x ^ 2)) + Real.log (ε / 2))
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  refine tendsto_mul_besselK_zero_mul_besselK_one_add_log_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_Ioi_mul_besselK_zero_sq_add_one_sq hε]

/-! ### Rescaled radial mode ODE and near-origin flux limit -/

private lemma deriv_besselK_zero_mul_pos {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    deriv (fun u : ℝ ↦ besselK 0 (α * u)) s = -α * besselK 1 (α * s) := by
  have hd : HasDerivAt (fun u : ℝ ↦ besselK 0 (α * u)) (-α * besselK 1 (α * s)) s := by
    refine ((hasDerivAt_besselK_zero (mul_pos hα hs)).comp s
      ((hasDerivAt_id s).const_mul α)).congr_deriv ?_
    ring
  exact hd.deriv

/-- Radial Sturm–Liouville mode identity for `s ↦ besselK 0 (α * s)`: for `0 < α` and `0 < x`,
`t ↦ t * deriv (fun s ↦ besselK 0 (α * s)) t` has derivative `α ^ 2 * x * besselK 0 (α * x)`
at `x`. -/
theorem hasDerivAt_mul_deriv_besselK_zero_mul {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * deriv (fun s : ℝ ↦ besselK 0 (α * s)) t)
      (α ^ 2 * x * besselK 0 (α * x)) x := by
  have hev : (fun t : ℝ ↦ -((α * t) * besselK 1 (α * t))) =ᶠ[𝓝 x]
      fun t : ℝ ↦ t * deriv (fun s : ℝ ↦ besselK 0 (α * s)) t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_besselK_zero_mul_pos hα ht]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ -((α * t) * besselK 1 (α * t)))
      (α ^ 2 * x * besselK 0 (α * x)) x := by
    refine (((hasDerivAt_mul_besselK_one (mul_pos hα hx)).comp x
      ((hasDerivAt_id x).const_mul α)).neg).congr_deriv ?_
    ring
  exact hd.congr_of_eventuallyEq hev.symm

/-- Near-origin radial flux limit for `s ↦ besselK 0 (α * s)`: for `0 < α`,
`x * deriv (fun s ↦ besselK 0 (α * s)) x → -1` as `x → 0⁺`. -/
theorem tendsto_mul_deriv_besselK_zero_mul_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ x * deriv (fun s : ℝ ↦ besselK 0 (α * s)) x) (𝓝[>] 0) (𝓝 (-1)) := by
  have h1 : Tendsto (fun z : ℝ ↦ 1 - z * besselK 1 z) (𝓝[>] 0) (𝓝 0) := by
    have hmul := PaperLib.Real.tendsto_one_sub_mul_besselK_one_div_nhdsGT_zero.mul
      (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    exact div_mul_cancel₀ _ hz.ne'
  have hz_lim : Tendsto (fun z : ℝ ↦ -(z * besselK 1 z)) (𝓝[>] 0) (𝓝 (-1)) := by
    have hsub := h1.sub_const 1
    rw [zero_sub] at hsub
    exact hsub.congr fun z ↦ by ring
  have hscale : Tendsto (fun x : ℝ ↦ α * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_id.const_mul α).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx ↦ mul_pos hα hx⟩
  refine (hz_lim.comp hscale).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [deriv_besselK_zero_mul_pos hα hx]
  ring

/-! ### Wigner semicircle exponential moment via `Real.besselI 1` -/

private lemma catalan_div_two_mul_factorial (n : ℕ) :
    (catalan n : ℝ) / ((2 * n).factorial : ℝ) =
      1 / (((n + 1).factorial : ℝ) * (n.factorial : ℝ)) := by
  have hcat : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hbinom : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
    rw [show 2 * n - n = n by omega] at h
    exact_mod_cast h
  have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hf2 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hf2n : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  rw [div_eq_div_iff hf2n (mul_ne_zero hf2 hf1), one_mul, Nat.factorial_succ]
  push_cast at hcat ⊢
  linear_combination (n.factorial : ℝ) * (n.factorial : ℝ) * hcat + hbinom

/-- Power-series expansion of the exponential moment of the centred Wigner semicircle law
`TauCeti.Probability.semicircleReal 0 v`: for all `v : ℝ≥0` and `c : ℝ`,
`∫ x, exp (c * x) ∂(semicircleReal 0 v) = ∑' n, (c^2 * v)^n / ((n + 1)! * n!)`. -/
theorem hasSum_integral_exp_semicircleReal_zero (v : NNReal) (c : ℝ) :
    HasSum (fun n : ℕ ↦ (c ^ 2 * (v : ℝ)) ^ n / (((n + 1).factorial : ℝ) * (n.factorial : ℝ)))
      (∫ x : ℝ, Real.exp (c * x) ∂(TauCeti.Probability.semicircleReal 0 v)) := by
  let μ : Measure ℝ := TauCeti.Probability.semicircleReal 0 v
  let R : ℝ := 2 * |c| * √(v : ℝ)
  have hae_bound : ∀ᵐ x ∂μ, |c * x| ≤ R := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 v] with x hx
    rw [zero_sub, zero_add] at hx
    have habs_x : |x| ≤ 2 * √(v : ℝ) := abs_le.mpr hx
    calc |c * x| = |c| * |x| := abs_mul c x
      _ ≤ |c| * (2 * √(v : ℝ)) := mul_le_mul_of_nonneg_left habs_x (abs_nonneg c)
      _ = R := by dsimp [R]; ring
  have hdom : HasSum
      (fun k : ℕ ↦ ∫ x : ℝ, (c * x) ^ k / (k.factorial : ℝ) ∂μ)
      (∫ x : ℝ, exp (c * x) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun k _ ↦ R ^ k / (k.factorial : ℝ))
      (fun k ↦ by fun_prop) (fun k ↦ ?_)
      (ae_of_all μ fun _ ↦ summable_pow_div_factorial R)
      (integrable_const _)
      (ae_of_all μ fun x ↦ ?_)
    · filter_upwards [hae_bound] with x hx
      rw [norm_eq_abs, abs_div, abs_pow,
        abs_eq_self.mpr (Nat.cast_nonneg (α := ℝ) k.factorial)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx k)
        (Nat.cast_nonneg k.factorial)
    · simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (c * x)
  have heven : ∀ n : ℕ,
      (∫ x : ℝ, (c * x) ^ (2 * n) / ((2 * n).factorial : ℝ) ∂μ) =
        (c ^ 2 * (v : ℝ)) ^ n / (((n + 1).factorial : ℝ) * (n.factorial : ℝ)) := by
    intro n
    have hconst : (fun x : ℝ ↦ (c * x) ^ (2 * n) / ((2 * n).factorial : ℝ)) =
        fun x : ℝ ↦ (c ^ (2 * n) / ((2 * n).factorial : ℝ)) * x ^ (2 * n) := by
      ext x; rw [mul_pow]; ring
    rw [hconst, integral_const_mul,
      TauCeti.Probability.integral_pow_two_mul_semicircleReal_zero v n, pow_mul c 2 n, mul_pow]
    calc (c ^ 2) ^ n / ((2 * n).factorial : ℝ) * ((v : ℝ) ^ n * (catalan n : ℝ))
        = (c ^ 2) ^ n * (v : ℝ) ^ n * ((catalan n : ℝ) / ((2 * n).factorial : ℝ)) := by ring
      _ = (c ^ 2) ^ n * (v : ℝ) ^ n *
          (1 / (((n + 1).factorial : ℝ) * (n.factorial : ℝ))) := by
          rw [catalan_div_two_mul_factorial]
      _ = (c ^ 2) ^ n * (v : ℝ) ^ n / (((n + 1).factorial : ℝ) * (n.factorial : ℝ)) := by ring
  have hodd : ∀ n : ℕ,
      (∫ x : ℝ, (c * x) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ∂μ) = 0 := by
    intro n
    have hconst : (fun x : ℝ ↦ (c * x) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) =
        fun x : ℝ ↦ (c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * x ^ (2 * n + 1) := by
      ext x; rw [mul_pow]; ring
    rw [hconst, integral_const_mul,
      TauCeti.Probability.integral_pow_two_mul_add_one_semicircleReal_zero v n, mul_zero]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    dsimp only at hab; omega
  have hsupp : ∀ k ∉ range (fun n : ℕ ↦ 2 * n),
      (∫ x : ℝ, (c * x) ^ k / (k.factorial : ℝ) ∂μ) = 0 := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · exact False.elim (hk ⟨n, rfl⟩)
    · exact hodd n
  rw [← hinj.hasSum_iff hsupp] at hdom
  exact hdom.congr_fun fun n ↦ (heven n).symm

/-- Closed-form modified Bessel formula for the exponential moment of the centred Wigner semicircle
law `TauCeti.Probability.semicircleReal 0 v`: for `0 < v` and `c ≠ 0`,
`∫ x, exp (c * x) ∂(semicircleReal 0 v) = besselI 1 (2 * c * √v) / (c * √v)`. -/
theorem integral_exp_semicircleReal_zero_eq_besselI_one {v : NNReal} (hv : 0 < v)
    {c : ℝ} (hc : c ≠ 0) :
    ∫ x : ℝ, Real.exp (c * x) ∂(TauCeti.Probability.semicircleReal 0 v) =
      Real.besselI 1 (2 * c * Real.sqrt (v : ℝ)) / (c * Real.sqrt (v : ℝ)) := by
  have hv_real : 0 < (v : ℝ) := by exact_mod_cast hv
  have hsqrt_ne : √(v : ℝ) ≠ 0 := (sqrt_pos.mpr hv_real).ne'
  have hcs_ne : c * √(v : ℝ) ≠ 0 := mul_ne_zero hc hsqrt_ne
  refine (hasSum_integral_exp_semicircleReal_zero v c).unique ?_
  have hb := (hasSum_besselI_natCast 1 (2 * c * √(v : ℝ))).div_const (c * √(v : ℝ))
  refine (Nat.cast_one (R := ℝ) ▸ hb).congr_fun fun n ↦ ?_
  have hdiv : 2 * c * √(v : ℝ) / 2 = c * √(v : ℝ) := by ring
  have hpow : (c * √(v : ℝ)) ^ (2 * n) = (c ^ 2 * (v : ℝ)) ^ n := by
    rw [pow_mul, mul_pow, sq_sqrt hv_real.le]
  rw [hdiv, pow_add, pow_one, hpow, add_comm n 1]
  field_simp [hcs_ne]

/-! ### Catalan–Gamma ratio identities -/

/-- Gamma-ratio representation of the `m`th Catalan number:
`(catalan m : ℝ) = 2 ^ (2 * m) * Gamma (m + 1 / 2) / (√π * Gamma (m + 2))`. -/
theorem catalan_eq_gamma_ratio (m : ℕ) :
    (catalan m : ℝ) =
      2 ^ (2 * m) * Real.Gamma ((m : ℝ) + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + 2)) := by
  have hhalf := Gamma_nat_add_half_eq_factorial m
  have hg2 : Gamma ((m : ℝ) + 2) = ((m + 1).factorial : ℝ) := by
    rw [show (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  have hcat := catalan_div_two_mul_factorial m
  have hfour : (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  have hpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hf_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hf_m1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hf_2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  rw [hhalf, hg2, ← hfour]
  have hcat' : (catalan m : ℝ) =
      ((2 * m).factorial : ℝ) / (((m + 1).factorial : ℝ) * (m.factorial : ℝ)) := by
    rw [div_eq_div_iff hf_2m (mul_ne_zero hf_m1 hf_m)] at hcat
    rw [eq_div_iff (mul_ne_zero hf_m1 hf_m)]
    linarith
  rw [hcat']
  field_simp [hpi_ne, hf_m, hf_m1]

/-- Even-index `π`-power Catalan–Gamma ratio identity:
`π ^ ((2 * m - 1) / 2) * 2 ^ (2 * m) * Gamma ((2 * m + 1) / 2) / Gamma ((2 * m) / 2 + 2)`
equals `π ^ m * catalan m`. -/
theorem pi_rpow_mul_two_pow_mul_gamma_ratio_even (m : ℕ) :
    Real.pi ^ (((2 * m : ℝ) - 1) / 2) * (2 : ℝ) ^ (2 * m) *
        Real.Gamma (((2 * m : ℝ) + 1) / 2) / Real.Gamma ((2 * m : ℝ) / 2 + 2) =
      Real.pi ^ m * (catalan m : ℝ) := by
  have hpi_split : π ^ (m : ℝ) = π ^ (((2 * m : ℝ) - 1) / 2) * √π := by
    rw [sqrt_eq_rpow, ← rpow_add pi_pos]
    congr 1; ring
  have ha1 : ((2 * m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by ring
  have ha2 : (2 * m : ℝ) / 2 + 2 = (m : ℝ) + 2 := by ring
  have hpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hg_ne : Gamma ((m : ℝ) + 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [ha1, ha2, catalan_eq_gamma_ratio m, ← rpow_natCast π m, hpi_split]
  field_simp [hpi_ne, hg_ne]

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness at `ε = 1`: the improper quadratic Macdonald tail integral on `(1, ∞)` is
strictly positive and equals `besselK 0 1 * besselK 1 1`. -/
theorem integral_Ioi_one_mul_besselK_zero_sq_add_one_sq_pos :
    ∫ x in Ioi (1 : ℝ), x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) =
      besselK 0 1 * besselK 1 1 ∧
      0 < ∫ x in Ioi (1 : ℝ), x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) := by
  have heq : ∫ x in Ioi (1 : ℝ), x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) =
      besselK 0 1 * besselK 1 1 := by
    simpa using integral_Ioi_mul_besselK_zero_sq_add_one_sq zero_lt_one
  exact ⟨heq, heq ▸ mul_pos (besselK_pos 0 zero_lt_one) (besselK_pos 1 zero_lt_one)⟩

/-- Non-vacuity witness for the Wigner semicircle exponential moment at `v = 1` and `c = 1`:
`∫ x, exp x ∂(semicircleReal 0 1) = besselI 1 2` and `0 < ∫ x, exp x ∂(semicircleReal 0 1)`. -/
theorem integral_exp_semicircleReal_zero_one_one :
    ∫ x : ℝ, Real.exp x ∂(TauCeti.Probability.semicircleReal 0 1) = Real.besselI 1 2 ∧
      0 < ∫ x : ℝ, Real.exp x ∂(TauCeti.Probability.semicircleReal 0 1) := by
  have heq : ∫ x : ℝ, Real.exp x ∂(TauCeti.Probability.semicircleReal 0 1) = Real.besselI 1 2 := by
    simpa using
      integral_exp_semicircleReal_zero_eq_besselI_one (v := 1) one_pos (c := 1) one_ne_zero
  exact ⟨heq, heq ▸ besselI_pos (by norm_num : (-1 : ℝ) < 1) two_pos⟩

/-- Non-vacuity witness for the even-index Catalan–Gamma ratio identity at `m = 2`:
`π ^ (3 / 2) * 16 * Gamma (5 / 2) / Gamma 4 = 2 * π ^ 2`. -/
theorem pi_rpow_mul_two_pow_mul_gamma_ratio_even_two :
    Real.pi ^ ((3 : ℝ) / 2) * 16 * Real.Gamma ((5 : ℝ) / 2) / Real.Gamma 4 =
      2 * Real.pi ^ 2 := by
  have h := pi_rpow_mul_two_pow_mul_gamma_ratio_even 2
  norm_num [catalan_two] at h
  have hg4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hg4]
  linarith

end Real

end
