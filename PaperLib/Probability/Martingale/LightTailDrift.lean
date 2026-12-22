module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Azuma
import PaperLib.Probability.Martingale.QueueDrift
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Light-Tail Martingale Concentration, Piecewise Queue Drift, and Bad-Event Azuma Bounds

Reusable concentration and drift machinery for discrete-time adapted stochastic processes:

1. **Lan light-tail martingale-difference concentration**: the scalar exponential majorant
   `Real.exp x ≤ x + Real.exp (9 / 16 * x ^ 2)`, conditional moment-generating bound
   `P[exp (lam * Y) | m] ≤ exp (3 / 4 * lam ^ 2 * σ ^ 2)`, multi-step `Ico` exponential moment
   control, and sub-Gaussian-type tail bounds `P.real {∑ D k ≥ ρ * σ * √K} ≤ exp (-ρ ^ 2 / 3)`
   without bounded increments.
2. **Yu–Neely–Wei piecewise queue drift**: expectation and tail bounds for adapted processes
   with bounded one-step jumps `|Z (t + 1) - Z t| ≤ δmax` and negative conditional `t₀`-step
   drift `-t₀ * ζ` above threshold `θ` for all `t : ℕ` (`0 ≤ t`), generalizing `0 < μ < 1` to
   all `0 < μ`.
3. **Supermartingale bad-event Azuma inequality**: splitting increment excursions exceeding `c` into
   an adapted bad-event sequence `Y t > 0` via a truncated supermartingale.
4. **Non-vacuity and sharpness witnesses on `Bool`**: Rademacher light-tail witnesses, failure of
   exponent `1 / 2` in place of `9 / 16`, a nontrivial piecewise-drift process, a counterexample
   showing `0 ≤ t` cannot be weakened to `1 ≤ t`, and a nontrivial bad-event Azuma witness.

## Main declarations

* `Real.exp_le_add_exp_nine_div_sixteen_mul_sq`
* `ProbabilityTheory.integrable_exp_mul_of_integrable_exp_sq_div`,
  `ProbabilityTheory.condExp_exp_mul_le_exp_three_div_four_sq`,
  `ProbabilityTheory.integral_exp_mul_sum_Ico_le_of_lightTail`,
  `ProbabilityTheory.measureReal_sum_range_ge_le_exp_of_lightTail`,
  `ProbabilityTheory.measureReal_sum_range_ge_mul_sqrt_le_exp_of_lightTail`,
  `ProbabilityTheory.measureReal_inv_mul_sum_range_ge_le_exp_of_lightTail`
* `ProbabilityTheory.integral_exp_le_of_piecewise_drift`,
  `ProbabilityTheory.integral_le_of_piecewise_drift`,
  `ProbabilityTheory.measureReal_ge_le_of_piecewise_drift`
* `MeasureTheory.Supermartingale.measureReal_ge_le_exp_add_sum_bad`
* `ProbabilityTheory.exists_nontrivial_lightTail_condExp_witness`,
  `ProbabilityTheory.exists_not_exp_le_add_exp_half_sq_sharpness`,
  `ProbabilityTheory.exists_nontrivial_piecewise_drift_witness`,
  `ProbabilityTheory.exists_nontrivial_one_le_piecewise_drift_counterexample`,
  `ProbabilityTheory.exists_nontrivial_supermartingale_bad_event_witness`

## References

* G. Lan, *First-Order and Stochastic Optimization Methods for Machine Learning*, Springer, 2020,
  Lemma 4.1 (light-tail scalar MGF majorant and martingale-difference concentration).
* H. Yu, M. J. Neely, and X. Wei, *SIAM J. Optim.* 27(2), 2017, Lemmas 5 and 9 (piecewise queue
  drift and bad-event Azuma inequality, strengthening the `1 ≤ t` index range in Lemma 5 to all
  `t : ℕ` and generalizing `0 < μ < 1` to all `0 < μ`).
* Liwei Zhang, Yule Zhang, Jia Wu, Xiantao Xiao, *Solving Stochastic Optimization with
  Expectation Constraints Efficiently by a Stochastic Augmented Lagrangian-Type Algorithm*,
  arXiv:2106.11577 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Real

/-- Lan's scalar exponential majorant: for every `x : ℝ`,
`Real.exp x ≤ x + Real.exp (9 / 16 * x ^ 2)`. -/
theorem exp_le_add_exp_nine_div_sixteen_mul_sq (x : ℝ) :
    Real.exp x ≤ x + Real.exp (9 / 16 * x ^ 2) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · have h1 := Real.exp_le_one_add_add_sq_div_two_of_nonpos hx0
    have h2 := Real.add_one_le_exp (9 / 16 * x ^ 2)
    nlinarith [sq_nonneg x]
  · rcases le_or_gt (16 / 9 : ℝ) x with hxhi | hxhi
    · have h1 : x ≤ 9 / 16 * x ^ 2 := by nlinarith
      linarith [Real.exp_le_exp.mpr h1]
    · have hnorm : ‖(x : ℂ)‖ / (6 + 1 : ℕ) ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        push_cast
        linarith
      have hbd := Complex.exp_bound' (n := 6) hnorm
      have hreal : |Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)| ≤
          x ^ 6 / ((6 : ℕ).factorial : ℝ) * 2 := by
        have h1 : |Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)| =
            ‖Complex.exp (x : ℂ) - ∑ m ∈ Finset.range 6, (x : ℂ) ^ m / (m.factorial : ℂ)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1
          push_cast [Complex.ofReal_exp]
          rfl
        have h2 : ‖(x : ℂ)‖ ^ 6 / ((6 : ℕ).factorial : ℝ) * 2 =
            x ^ 6 / ((6 : ℕ).factorial : ℝ) * 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        rwa [h1, ← h2]
      have hup : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
          x ^ 5 / 120 + x ^ 6 / 360 := by
        have hs := (abs_sub_le_iff.mp hreal).1
        have hcalc : (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) =
            1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
          ring
        rw [hcalc] at hs
        have hfac : x ^ 6 / ((6 : ℕ).factorial : ℝ) * 2 = x ^ 6 / 360 := by
          norm_num [Nat.factorial]; ring
        linarith
      have hlo : 1 + 9 / 16 * x ^ 2 + (9 / 16 * x ^ 2) ^ 2 / 2 +
          (9 / 16 * x ^ 2) ^ 3 / 6 ≤ Real.exp (9 / 16 * x ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 9 / 16 * x ^ 2) 4
        refine le_trans (le_of_eq ?_) hsum
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        ring
      have hpoly : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 360 ≤
          x + (1 + 9 / 16 * x ^ 2 + (9 / 16 * x ^ 2) ^ 2 / 2 +
            (9 / 16 * x ^ 2) ^ 3 / 6) := by
        have hdiff : x + (1 + 9 / 16 * x ^ 2 + (9 / 16 * x ^ 2) ^ 2 / 2 +
              (9 / 16 * x ^ 2) ^ 3 / 6) -
            (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 360) =
            x ^ 2 * ((1 / 4 - x / 3) ^ 2 + (25 / 4608) * (x - 96 / 125 * x ^ 2) ^ 2 +
              (1091419 / 46080000) * x ^ 4) := by
          ring
        have hnn : 0 ≤ (1 / 4 - x / 3) ^ 2 + (25 / 4608) * (x - 96 / 125 * x ^ 2) ^ 2 +
            (1091419 / 46080000) * x ^ 4 := by
          positivity
        linarith [mul_nonneg (sq_nonneg x) hnn]
      linarith

end Real

namespace ProbabilityTheory

/-! ### Light-tail martingale-difference concentration -/

section LightTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Integrability of `exp (lam * Y)` follows from integrability of `exp (Y ^ 2 / σ ^ 2)`
for `0 < σ` and `Integrable Y P`. -/
theorem integrable_exp_mul_of_integrable_exp_sq_div {Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hY_int : Integrable Y P) (hY_exp : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / σ ^ 2)) P)
    (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * Y ω)) P := by
  refine Integrable.mono' (hY_exp.const_mul (Real.exp (lam ^ 2 * σ ^ 2 / 4))) ?_ ?_
  · exact Real.continuous_exp.comp_aestronglyMeasurable (hY_int.aestronglyMeasurable.const_mul lam)
  · refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (lam * σ / 2 - Y ω / σ) ^ 2 := sq_nonneg _
    nlinarith [show (lam * σ / 2 - Y ω / σ) ^ 2 =
      lam ^ 2 * σ ^ 2 / 4 - lam * Y ω + Y ω ^ 2 / σ ^ 2 by field_simp [hσ.ne']; ring]

private lemma integrable_exp_mul_sq_div_of_le {Y : Ω → ℝ} {σ p : ℝ} (hp1 : p ≤ 1)
    (hY_int : Integrable Y P)
    (hY_exp : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / σ ^ 2)) P) :
    Integrable (fun ω ↦ Real.exp (p * (Y ω ^ 2 / σ ^ 2))) P := by
  refine Integrable.mono' hY_exp ?_ ?_
  · exact Real.continuous_exp.comp_aestronglyMeasurable
      (((hY_int.aestronglyMeasurable.pow 2).mul_const (σ ^ 2)⁻¹).const_mul p)
  · refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (by positivity) hp1)

private lemma condExp_exp_mul_le_exp_three_div_four_sq_unit [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY_int : Integrable Y P)
    (hY_zero : P[Y | m] =ᵐ[P] 0)
    (hY_exp : Integrable (fun ω ↦ Real.exp (Y ω ^ 2)) P)
    (hY_lt : P[fun ω ↦ Real.exp (Y ω ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1) (lam : ℝ) :
    P[fun ω ↦ Real.exp (lam * Y ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (3 / 4 * lam ^ 2) := by
  have hY_exp' : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / 1 ^ 2)) P := by simpa using hY_exp
  have hlamY_int : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P :=
    integrable_exp_mul_of_integrable_exp_sq_div zero_lt_one hY_int hY_exp' lam
  rcases le_or_gt |lam| (4 / 3 : ℝ) with hlam_le | hlam_gt
  · set p : ℝ := 9 / 16 * lam ^ 2
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      have hsq : lam ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
        rw [← sq_abs lam]
        exact pow_le_pow_left₀ (abs_nonneg lam) hlam_le 2
      dsimp only [p]; linarith
    have hp_int : Integrable (fun ω ↦ Real.exp (p * Y ω ^ 2)) P := by
      simpa using integrable_exp_mul_sq_div_of_le hp1 hY_int hY_exp'
    have hpt : (fun ω ↦ Real.exp (lam * Y ω)) ≤
        fun ω ↦ lam * Y ω + Real.exp (p * Y ω ^ 2) := fun ω ↦ by
      refine (Real.exp_le_add_exp_nine_div_sixteen_mul_sq (lam * Y ω)).trans_eq ?_
      dsimp only [p]; congr 2; ring
    have hce_le := condExp_mono (m := m) hlamY_int ((hY_int.const_mul lam).add hp_int)
      (ae_of_all _ hpt)
    have hadd := condExp_add (hY_int.const_mul lam) hp_int m
    have hsmul := condExp_smul (m := m) (μ := P) lam Y
    have hconc := (Real.concaveOn_rpow hp0 hp1).condExp_map_le (μ := P) hm
      (Real.continuous_rpow_const hp0).continuousOn.upperSemicontinuousOn
      (ae_of_all _ fun ω ↦ (Real.exp_pos (Y ω ^ 2)).le) isClosed_Ici hY_exp ?_
    · have hp_eq : (fun x : ℝ ↦ x ^ p) ∘ (fun ω ↦ Real.exp (Y ω ^ 2)) =
          fun ω ↦ Real.exp (p * Y ω ^ 2) := by
        ext ω; simp [Function.comp_apply, ← Real.exp_mul, mul_comm]
      rw [hp_eq] at hconc
      have hce_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω ↦ Real.exp (Y ω ^ 2) | m] :=
        condExp_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      filter_upwards [hce_le, hadd, hsmul, hY_zero, hconc, hY_lt, hce_nn] with
        ω h1 h2 h3 h4 h5 h6 h7
      have h3' : P[fun x ↦ lam * Y x | m] ω = lam * P[Y | m] ω := h3
      have h4' : P[Y | m] ω = 0 := h4
      have hrhs : (P[fun ω ↦ Real.exp (Y ω ^ 2) | m] ω) ^ p ≤ Real.exp p := by
        calc (P[fun ω ↦ Real.exp (Y ω ^ 2) | m] ω) ^ p
            ≤ (Real.exp 1) ^ p := Real.rpow_le_rpow h7 h6 hp0
          _ = Real.exp p := by rw [← Real.exp_mul, one_mul]
      have h916 : p ≤ 3 / 4 * lam ^ 2 := by dsimp only [p]; nlinarith [sq_nonneg lam]
      calc P[fun ω' ↦ Real.exp (lam * Y ω') | m] ω
          ≤ lam * P[Y | m] ω + P[fun ω' ↦ Real.exp (p * Y ω' ^ 2) | m] ω := by
            simpa [h2, h3'] using h1
        _ = P[fun ω' ↦ Real.exp (p * Y ω' ^ 2) | m] ω := by rw [h4', mul_zero, zero_add]
        _ ≤ (P[fun ω' ↦ Real.exp (Y ω' ^ 2) | m] ω) ^ p := h5
        _ ≤ Real.exp p := hrhs
        _ ≤ Real.exp (3 / 4 * lam ^ 2) := Real.exp_le_exp.mpr h916
    · have hp_eq : (fun x : ℝ ↦ x ^ p) ∘ (fun ω ↦ Real.exp (Y ω ^ 2)) =
          fun ω ↦ Real.exp (p * Y ω ^ 2) := by
        ext ω; simp [Function.comp_apply, ← Real.exp_mul, mul_comm]
      rwa [hp_eq]
  · set p : ℝ := 2 / 3
    have hp0 : 0 ≤ p := by norm_num
    have hp1 : p ≤ 1 := by norm_num
    have hp_int : Integrable (fun ω ↦ Real.exp (p * Y ω ^ 2)) P := by
      simpa using integrable_exp_mul_sq_div_of_le hp1 hY_int hY_exp'
    have hpt : (fun ω ↦ Real.exp (lam * Y ω)) ≤
        fun ω ↦ Real.exp (3 / 8 * lam ^ 2) * Real.exp (p * Y ω ^ 2) := fun ω ↦ by
      dsimp only
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (3 * lam - 4 * Y ω) ^ 2 := sq_nonneg _
      dsimp only [p]; linarith
    have hce_le := condExp_mono (m := m) hlamY_int (hp_int.const_mul (Real.exp (3 / 8 * lam ^ 2)))
      (ae_of_all _ hpt)
    have hsmul := condExp_smul (m := m) (μ := P) (Real.exp (3 / 8 * lam ^ 2))
      (fun ω ↦ Real.exp (p * Y ω ^ 2))
    have hconc := (Real.concaveOn_rpow hp0 hp1).condExp_map_le (μ := P) hm
      (Real.continuous_rpow_const hp0).continuousOn.upperSemicontinuousOn
      (ae_of_all _ fun ω ↦ (Real.exp_pos (Y ω ^ 2)).le) isClosed_Ici hY_exp ?_
    · have hp_eq : (fun x : ℝ ↦ x ^ p) ∘ (fun ω ↦ Real.exp (Y ω ^ 2)) =
          fun ω ↦ Real.exp (p * Y ω ^ 2) := by
        ext ω; simp [Function.comp_apply, ← Real.exp_mul, mul_comm]
      rw [hp_eq] at hconc
      have hce_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω ↦ Real.exp (Y ω ^ 2) | m] :=
        condExp_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      filter_upwards [hce_le, hsmul, hconc, hY_lt, hce_nn] with ω h1 h2 h3 h4 h5
      have h2' : P[fun x ↦ Real.exp (3 / 8 * lam ^ 2) * Real.exp (p * Y x ^ 2) | m] ω =
          Real.exp (3 / 8 * lam ^ 2) * P[fun x ↦ Real.exp (p * Y x ^ 2) | m] ω := h2
      have hrhs : (P[fun ω ↦ Real.exp (Y ω ^ 2) | m] ω) ^ p ≤ Real.exp p := by
        calc (P[fun ω ↦ Real.exp (Y ω ^ 2) | m] ω) ^ p
            ≤ (Real.exp 1) ^ p := Real.rpow_le_rpow h5 h4 hp0
          _ = Real.exp p := by rw [← Real.exp_mul, one_mul]
      have hlam_sq : 16 / 9 ≤ lam ^ 2 := by
        have : (4 / 3 : ℝ) ^ 2 ≤ |lam| ^ 2 := by gcongr
        rw [sq_abs] at this; linarith
      have hexp_le : 3 / 8 * lam ^ 2 + p ≤ 3 / 4 * lam ^ 2 := by dsimp only [p]; linarith
      calc P[fun ω' ↦ Real.exp (lam * Y ω') | m] ω
          ≤ Real.exp (3 / 8 * lam ^ 2) * P[fun ω' ↦ Real.exp (p * Y ω' ^ 2) | m] ω := by
            simpa [h2'] using h1
        _ ≤ Real.exp (3 / 8 * lam ^ 2) * (P[fun ω' ↦ Real.exp (Y ω' ^ 2) | m] ω) ^ p :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ ≤ Real.exp (3 / 8 * lam ^ 2) * Real.exp p :=
            mul_le_mul_of_nonneg_left hrhs (Real.exp_pos _).le
        _ = Real.exp (3 / 8 * lam ^ 2 + p) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (3 / 4 * lam ^ 2) := Real.exp_le_exp.mpr hexp_le
    · have hp_eq : (fun x : ℝ ↦ x ^ p) ∘ (fun ω ↦ Real.exp (Y ω ^ 2)) =
          fun ω ↦ Real.exp (p * Y ω ^ 2) := by
        ext ω; simp [Function.comp_apply, ← Real.exp_mul, mul_comm]
      rwa [hp_eq]

/-- **Lan's conditional light-tail MGF bound**: if `Y` is integrable with `P[Y | m] =ᵐ[P] 0`
and `P[exp (Y ^ 2 / σ ^ 2) | m] ≤ᵐ[P] exp 1` for `0 < σ`, then for every `lam : ℝ`,
`P[exp (lam * Y) | m] ≤ᵐ[P] exp (3 / 4 * lam ^ 2 * σ ^ 2)`. -/
theorem condExp_exp_mul_le_exp_three_div_four_sq [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hY_int : Integrable Y P) (hY_zero : P[Y | m] =ᵐ[P] 0)
    (hY_exp : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / σ ^ 2)) P)
    (hY_lt : P[fun ω ↦ Real.exp (Y ω ^ 2 / σ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1) (lam : ℝ) :
    P[fun ω ↦ Real.exp (lam * Y ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (3 / 4 * lam ^ 2 * σ ^ 2) := by
  let Z : Ω → ℝ := fun ω ↦ σ⁻¹ * Y ω
  have hZ_int : Integrable Z P := hY_int.const_mul σ⁻¹
  have hZ_zero : P[Z | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul (m := m) (μ := P) σ⁻¹ Y, hY_zero] with ω h1 h2
    have h1' : P[Z | m] ω = σ⁻¹ * P[Y | m] ω := h1
    have h2' : P[Y | m] ω = 0 := h2
    simp [h1', h2']
  have hZ_sq : (fun ω ↦ Real.exp (Z ω ^ 2)) = fun ω ↦ Real.exp (Y ω ^ 2 / σ ^ 2) := by
    ext ω; simp only [Z, mul_pow, inv_pow, div_eq_inv_mul]
  have hunit := condExp_exp_mul_le_exp_three_div_four_sq_unit hm hZ_int hZ_zero
    (hZ_sq ▸ hY_exp) (hZ_sq ▸ hY_lt) (lam * σ)
  have hmul : (fun ω ↦ Real.exp (lam * σ * Z ω)) = fun ω ↦ Real.exp (lam * Y ω) := by
    ext ω; simp only [Z]; congr 1
    field_simp [hσ.ne']
  rw [hmul] at hunit
  filter_upwards [hunit] with ω hω
  refine hω.trans_eq ?_
  congr 1; ring

private lemma integrable_and_integral_exp_mul_sum_Ico_le_of_lightTail [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {σ : ℕ → ℝ} (lam : ℝ) (t τ : ℕ)
    (hσ : ∀ k ∈ Finset.Ico t (t + τ), 0 < σ k)
    (hD_meas : ∀ k ∈ Finset.Ico t (t + τ), StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k ∈ Finset.Ico t (t + τ), Integrable (D k) P)
    (hD_zero : ∀ k ∈ Finset.Ico t (t + τ), P[D k | ℱ k] =ᵐ[P] 0)
    (hD_exp : ∀ k ∈ Finset.Ico t (t + τ), Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / σ k ^ 2)) P)
    (hD_lt : ∀ k ∈ Finset.Ico t (t + τ),
      P[fun ω ↦ Real.exp (D k ω ^ 2 / σ k ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ k ∈ Finset.Ico t (t + τ), D k ω)) P ∧
    ∫ ω, Real.exp (lam * ∑ k ∈ Finset.Ico t (t + τ), D k ω) ∂P ≤
      Real.exp (3 / 4 * lam ^ 2 * ∑ k ∈ Finset.Ico t (t + τ), σ k ^ 2) := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    have hsub : ∀ k ∈ Finset.Ico t (t + τ), k ∈ Finset.Ico t (t + (τ + 1)) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk ⊢; omega
    have hlast : t + τ ∈ Finset.Ico t (t + (τ + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hIH := ih (fun k hk ↦ hσ k (hsub k hk)) (fun k hk ↦ hD_meas k (hsub k hk))
      (fun k hk ↦ hD_int k (hsub k hk)) (fun k hk ↦ hD_zero k (hsub k hk))
      (fun k hk ↦ hD_exp k (hsub k hk)) (fun k hk ↦ hD_lt k (hsub k hk))
    let A : Ω → ℝ := fun ω ↦ Real.exp (lam * ∑ k ∈ Finset.Ico t (t + τ), D k ω)
    let B : Ω → ℝ := fun ω ↦ Real.exp (lam * D (t + τ) ω)
    have hA_meas : StronglyMeasurable[ℱ (t + τ)] A :=
      Real.continuous_exp.comp_stronglyMeasurable <|
        (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
          (hD_meas k (hsub k hk)).mono (ℱ.mono (by rw [Finset.mem_Ico] at hk; omega))).const_mul lam
    have hB_meas : StronglyMeasurable B :=
      (Real.continuous_exp.comp_stronglyMeasurable ((hD_meas _ hlast).const_mul lam)).mono
        (ℱ.le (t + τ + 1))
    have hB_int : Integrable B P :=
      integrable_exp_mul_of_integrable_exp_sq_div (hσ _ hlast) (hD_int _ hlast) (hD_exp _ hlast) lam
    have hAB_eq : (fun ω ↦ Real.exp (lam * ∑ k ∈ Finset.Ico t (t + (τ + 1)), D k ω)) = A * B := by
      ext ω
      rw [show t + (τ + 1) = (t + τ) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right t τ)]
      simp [A, B, mul_add, Real.exp_add]
    have hB_ce := condExp_exp_mul_le_exp_three_div_four_sq (ℱ.le (t + τ)) (hσ _ hlast)
      (hD_int _ hlast) (hD_zero _ hlast) (hD_exp _ hlast) (hD_lt _ hlast) lam
    have hA_pos : ∀ ω, 0 ≤ A ω := fun _ ↦ (Real.exp_pos _).le
    have hB_pos : ∀ ω, 0 ≤ B ω := fun _ ↦ (Real.exp_pos _).le
    let Cτ : ℝ := Real.exp (3 / 4 * lam ^ 2 * σ (t + τ) ^ 2)
    let An : ℕ → Ω → ℝ := fun n ω ↦ min (A ω) (n : ℝ)
    have hAn_meas : ∀ n, StronglyMeasurable[ℱ (t + τ)] (An n) := fun n ↦
      (hA_meas.measurable.min measurable_const).stronglyMeasurable
    have hAn_bdd : ∀ n ω, ‖An n ω‖ ≤ (n : ℝ) := fun n ω ↦ by
      rw [Real.norm_of_nonneg (le_min (hA_pos ω) (Nat.cast_nonneg n))]
      exact min_le_right _ _
    have hAnB_int : ∀ n, Integrable (An n * B) P := fun n ↦
      hB_int.bdd_mul ((hAn_meas n).mono (ℱ.le (t + τ))).aestronglyMeasurable
        (ae_of_all _ (hAn_bdd n))
    have hstep_int : ∀ n, ∫ ω, (An n * B) ω ∂P ≤ Cτ * ∫ ω, A ω ∂P := fun n ↦ by
      have hpul := condExp_mul_of_stronglyMeasurable_left (hAn_meas n) (hAnB_int n) hB_int
      rw [← integral_condExp (ℱ.le (t + τ))]
      refine (integral_mono_ae integrable_condExp (hIH.1.const_mul Cτ) ?_).trans ?_
      · filter_upwards [hpul, hB_ce] with ω h1 h2
        rw [h1, Pi.mul_apply, mul_comm Cτ (A ω)]
        exact (mul_le_mul_of_nonneg_left h2 (le_min (hA_pos ω) (Nat.cast_nonneg n))).trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
      · rw [integral_const_mul]
    have hlint : ∫⁻ ω, ENNReal.ofReal ((A * B) ω) ∂P < ⊤ := by
      have hmono : Monotone fun n ω ↦ ENNReal.ofReal ((An n * B) ω) := fun m n hmn ω ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (min_le_min le_rfl (Nat.cast_le.mpr hmn)) (hB_pos ω))
      have hlim : (fun ω ↦ ENNReal.ofReal ((A * B) ω)) =
          fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal ((An n * B) ω) := by
        ext ω
        obtain ⟨n, hn⟩ := exists_nat_ge (A ω)
        refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (hB_pos ω)))
        exact le_iSup_of_le n (le_of_eq (by simp [An, min_eq_left hn]))
      have hm_meas : ∀ n, Measurable fun ω ↦ ENNReal.ofReal ((An n * B) ω) := fun n ↦
        (((hAn_meas n).mono (ℱ.le (t + τ))).measurable.mul hB_meas.measurable).ennreal_ofReal
      rw [hlim, lintegral_iSup hm_meas hmono]
      refine (iSup_le (a := ENNReal.ofReal (Cτ * ∫ ω, A ω ∂P)) fun n ↦ ?_).trans_lt
        ENNReal.ofReal_lt_top
      rw [← ofReal_integral_eq_lintegral_ofReal (hAnB_int n)
        (ae_of_all _ fun ω ↦ mul_nonneg (le_min (hA_pos ω) (Nat.cast_nonneg n)) (hB_pos ω))]
      exact ENNReal.ofReal_le_ofReal (hstep_int n)
    have hAB_int : Integrable (A * B) P := by
      refine ⟨((hA_meas.mono (ℱ.le (t + τ))).aestronglyMeasurable.mul hB_meas.aestronglyMeasurable),
        ?_⟩
      rw [HasFiniteIntegral]
      have habs : ∀ ω, |A ω * B ω| = A ω * B ω := fun ω ↦
        abs_of_nonneg (mul_nonneg (hA_pos ω) (hB_pos ω))
      simpa only [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, habs] using hlint
    have hAB_bd : ∫ ω, (A * B) ω ∂P ≤ Cτ * ∫ ω, A ω ∂P := by
      have hpul := condExp_mul_of_stronglyMeasurable_left hA_meas hAB_int hB_int
      rw [← integral_condExp (ℱ.le (t + τ))]
      refine (integral_mono_ae integrable_condExp (hIH.1.const_mul Cτ) ?_).trans ?_
      · filter_upwards [hpul, hB_ce] with ω h1 h2
        rw [h1, Pi.mul_apply, mul_comm Cτ (A ω)]
        exact mul_le_mul_of_nonneg_left h2 (hA_pos ω)
      · rw [integral_const_mul]
    rw [hAB_eq]
    refine ⟨hAB_int, hAB_bd.trans ?_⟩
    rw [show t + (τ + 1) = (t + τ) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right t τ),
      mul_add, Real.exp_add, mul_comm _ (Real.exp (3 / 4 * lam ^ 2 * σ (t + τ) ^ 2))]
    exact mul_le_mul_of_nonneg_left hIH.2 (Real.exp_pos _).le

/-- **Multi-step light-tail exponential moment bound**: for a light-tail adapted martingale
difference sequence on `Finset.Ico t (t + τ)`,
`∫ exp (lam * ∑ D k) ∂P ≤ exp (3 / 4 * lam ^ 2 * ∑ σ k ^ 2)`. -/
theorem integral_exp_mul_sum_Ico_le_of_lightTail [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {σ : ℕ → ℝ} (lam : ℝ) (t τ : ℕ)
    (hσ : ∀ k ∈ Finset.Ico t (t + τ), 0 < σ k)
    (hD_meas : ∀ k ∈ Finset.Ico t (t + τ), StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k ∈ Finset.Ico t (t + τ), Integrable (D k) P)
    (hD_zero : ∀ k ∈ Finset.Ico t (t + τ), P[D k | ℱ k] =ᵐ[P] 0)
    (hD_exp : ∀ k ∈ Finset.Ico t (t + τ), Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / σ k ^ 2)) P)
    (hD_lt : ∀ k ∈ Finset.Ico t (t + τ),
      P[fun ω ↦ Real.exp (D k ω ^ 2 / σ k ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1) :
    ∫ ω, Real.exp (lam * ∑ k ∈ Finset.Ico t (t + τ), D k ω) ∂P ≤
      Real.exp (3 / 4 * lam ^ 2 * ∑ k ∈ Finset.Ico t (t + τ), σ k ^ 2) :=
  (integrable_and_integral_exp_mul_sum_Ico_le_of_lightTail lam t τ
    hσ hD_meas hD_int hD_zero hD_exp hD_lt).2

/-- **Lan's light-tail martingale-difference concentration inequality (sum form)**:
`P.real {ω | ε ≤ ∑ k ∈ range K, D k ω} ≤ Real.exp (-ε ^ 2 / (3 * ∑ k ∈ range K, σ k ^ 2))`. -/
theorem measureReal_sum_range_ge_le_exp_of_lightTail [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {σ : ℕ → ℝ} (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hσ : ∀ k < K, 0 < σ k)
    (hD_meas : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < K, Integrable (D k) P)
    (hD_zero : ∀ k < K, P[D k | ℱ k] =ᵐ[P] 0)
    (hD_exp : ∀ k < K, Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / σ k ^ 2)) P)
    (hD_lt : ∀ k < K,
      P[fun ω ↦ Real.exp (D k ω ^ 2 / σ k ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1) :
    P.real {ω | ε ≤ ∑ k ∈ Finset.range K, D k ω} ≤
      Real.exp (-ε ^ 2 / (3 * ∑ k ∈ Finset.range K, σ k ^ 2)) := by
  set V : ℝ := ∑ k ∈ Finset.range K, σ k ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
  · rw [← hV0, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero]
      exact measureReal_le_one
    · set lam : ℝ := 2 * ε / (3 * V)
      have hlam : 0 ≤ lam := by positivity
      have hmem : ∀ k ∈ Finset.Ico 0 (0 + K), k < K := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; omega
      obtain ⟨hint, hbd⟩ := integrable_and_integral_exp_mul_sum_Ico_le_of_lightTail lam 0 K
        (fun k hk ↦ hσ k (hmem k hk)) (fun k hk ↦ hD_meas k (hmem k hk))
        (fun k hk ↦ hD_int k (hmem k hk)) (fun k hk ↦ hD_zero k (hmem k hk))
        (fun k hk ↦ hD_exp k (hmem k hk)) (fun k hk ↦ hD_lt k (hmem k hk))
      simp only [zero_add, Nat.Ico_zero_eq_range] at hint hbd
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint (Real.exp (lam * ε))
      have hsub : {ω | ε ≤ ∑ k ∈ Finset.range K, D k ω} ⊆
          {ω | Real.exp (lam * ε) ≤ Real.exp (lam * ∑ k ∈ Finset.range K, D k ω)} :=
        fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
      have hmeas : Real.exp (lam * ε) * P.real {ω | ε ≤ ∑ k ∈ Finset.range K, D k ω} ≤
          Real.exp (3 / 4 * lam ^ 2 * V) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
          (hmarkov.trans hbd)
      have hdiv : P.real {ω | ε ≤ ∑ k ∈ Finset.range K, D k ω} ≤
          Real.exp (3 / 4 * lam ^ 2 * V - lam * ε) := by
        rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hmeas
      refine hdiv.trans_eq ?_
      congr 1
      dsimp only [lam, V]
      field_simp [hV_pos.ne']
      ring

/-- Constant-variance light-tail martingale-difference sum bound: for `1 ≤ K`, `0 < σ`, and
`0 ≤ ρ`,
`P.real {ω | ρ * σ * Real.sqrt K ≤ ∑ k ∈ Finset.range K, D k ω} ≤ Real.exp (-ρ ^ 2 / 3)`. -/
theorem measureReal_sum_range_ge_mul_sqrt_le_exp_of_lightTail [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {σ : ℝ} (K : ℕ) (hK : 1 ≤ K) (hσ : 0 < σ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hD_meas : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < K, Integrable (D k) P)
    (hD_zero : ∀ k < K, P[D k | ℱ k] =ᵐ[P] 0)
    (hD_exp : ∀ k < K, Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / σ ^ 2)) P)
    (hD_lt : ∀ k < K,
      P[fun ω ↦ Real.exp (D k ω ^ 2 / σ ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1) :
    P.real {ω | ρ * σ * Real.sqrt (K : ℝ) ≤ ∑ k ∈ Finset.range K, D k ω} ≤
      Real.exp (-ρ ^ 2 / 3) := by
  have h := measureReal_sum_range_ge_le_exp_of_lightTail (σ := fun _ ↦ σ)
    (ε := ρ * σ * Real.sqrt (K : ℝ)) K (by positivity) (fun _ _ ↦ hσ)
    hD_meas hD_int hD_zero hD_exp hD_lt
  refine h.trans_eq ?_
  congr 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ _k ∈ Finset.range K, σ ^ 2 = (K : ℝ) * σ ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum, mul_pow, mul_pow, Real.sq_sqrt hK_pos.le]
  field_simp [hK_pos.ne', hσ.ne']

/-- Constant-variance light-tail martingale-difference Cesàro-average bound: for `1 ≤ K`, `0 < σ`,
and `0 ≤ ρ`,
`P.real {ω | ρ * σ / Real.sqrt K ≤ (1 / K) * ∑ k ∈ range K, D k ω} ≤ Real.exp (-ρ ^ 2 / 3)`. -/
theorem measureReal_inv_mul_sum_range_ge_le_exp_of_lightTail [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {σ : ℝ} (K : ℕ) (hK : 1 ≤ K) (hσ : 0 < σ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hD_meas : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < K, Integrable (D k) P)
    (hD_zero : ∀ k < K, P[D k | ℱ k] =ᵐ[P] 0)
    (hD_exp : ∀ k < K, Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / σ ^ 2)) P)
    (hD_lt : ∀ k < K,
      P[fun ω ↦ Real.exp (D k ω ^ 2 / σ ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1) :
    P.real {ω | ρ * σ / Real.sqrt (K : ℝ) ≤
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, D k ω} ≤
      Real.exp (-ρ ^ 2 / 3) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hset : {ω | ρ * σ / Real.sqrt (K : ℝ) ≤ (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, D k ω} =
      {ω | ρ * σ * Real.sqrt (K : ℝ) ≤ ∑ k ∈ Finset.range K, D k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hmul : ρ * σ / Real.sqrt (K : ℝ) * (K : ℝ) = ρ * σ * Real.sqrt (K : ℝ) := by
      have hsq : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
      calc ρ * σ / Real.sqrt (K : ℝ) * (K : ℝ)
          = ρ * σ / Real.sqrt (K : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) := by
            rw [Real.mul_self_sqrt hK_pos.le]
        _ = ρ * σ * Real.sqrt (K : ℝ) := by
            field_simp [hsq]
    constructor <;> intro h
    · refine (mul_le_mul_of_nonneg_right h hK_pos.le).trans_eq' ?_ |>.trans_eq ?_
      · exact hmul
      · rw [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hK_pos.ne']
    · refine (div_le_div_of_nonneg_right h hK_pos.le).trans_eq' ?_ |>.trans_eq ?_
      · rw [← hmul, mul_div_cancel_right₀ _ hK_pos.ne']
      · rw [one_div, inv_mul_eq_div]
  rw [hset]
  exact measureReal_sum_range_ge_mul_sqrt_le_exp_of_lightTail K hK hσ hρ
    hD_meas hD_int hD_zero hD_exp hD_lt

end LightTail

/-! ### Piecewise queue drift exponential moment, expectation, and tail bounds -/

section PiecewiseDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma ae_abs_sub_le_of_step {Z : ℕ → Ω → ℝ} {δmax : ℝ}
    (hZ_step : ∀ t, ∀ᵐ ω ∂P, |Z (t + 1) ω - Z t ω| ≤ δmax) (t τ : ℕ) :
    ∀ᵐ ω ∂P, |Z (t + τ) ω - Z t ω| ≤ (τ : ℝ) * δmax := by
  induction τ with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih, hZ_step (t + k)] with ω h1 h2
    have htri : |Z (t + (k + 1)) ω - Z t ω| ≤
        |Z (t + k + 1) ω - Z (t + k) ω| + |Z (t + k) ω - Z t ω| := by
      simpa only [show t + (k + 1) = t + k + 1 by omega, sub_add_sub_cancel] using
        abs_add_le (Z (t + k + 1) ω - Z (t + k) ω) (Z (t + k) ω - Z t ω)
    push_cast
    linarith

private lemma ae_le_mul_of_step {Z : ℕ → Ω → ℝ} {δmax : ℝ}
    (hZ₀ : Z 0 =ᵐ[P] 0) (hZ_step : ∀ t, ∀ᵐ ω ∂P, |Z (t + 1) ω - Z t ω| ≤ δmax) (s : ℕ) :
    ∀ᵐ ω ∂P, Z s ω ≤ (s : ℝ) * δmax := by
  filter_upwards [hZ₀, ae_abs_sub_le_of_step hZ_step 0 s] with ω h0 hs
  simp only [Pi.zero_apply] at h0
  rw [zero_add, h0, sub_zero] at hs
  exact (le_abs_self _).trans hs

private lemma integrable_Z_and_exp_of_step [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {δmax : ℝ}
    (hZ_adp : StronglyAdapted ℱ Z) (hZ₀ : Z 0 =ᵐ[P] 0)
    (hZ_step : ∀ t, ∀ᵐ ω ∂P, |Z (t + 1) ω - Z t ω| ≤ δmax) (r : ℝ) (t : ℕ) :
    Integrable (Z t) P ∧ Integrable (fun ω ↦ Real.exp (r * Z t ω)) P := by
  have hmeas : AEStronglyMeasurable (Z t) P := ((hZ_adp t).mono (ℱ.le t)).aestronglyMeasurable
  have hbdd : ∀ᵐ ω ∂P, |Z t ω| ≤ (t : ℝ) * δmax := by
    filter_upwards [hZ₀, ae_abs_sub_le_of_step hZ_step 0 t] with ω h0 ht
    simp only [Pi.zero_apply] at h0
    rwa [zero_add, h0, sub_zero] at ht
  have hZ_int : Integrable (Z t) P :=
    Integrable.of_bound hmeas ((t : ℝ) * δmax)
      (hbdd.mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hexp_int : Integrable (fun ω ↦ Real.exp (r * Z t ω)) P := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hmeas.const_mul r))
      (Real.exp (|r| * ((t : ℝ) * δmax))) ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg r)
  exact ⟨hZ_int, hexp_int⟩

/-- Piecewise-drift exponential moment bound: under bounded one-step jumps
`|Z (t + 1) - Z t| ≤ δmax` and negative conditional `t₀`-step drift `-t₀ * ζ` on `{θ ≤ Z t}` for
all `t : ℕ`, with `r = ζ / (4 * δmax ^ 2 * t₀)` and `ρ = 1 - ζ ^ 2 / (8 * δmax ^ 2)`, one has
`∫ exp (r * Z t) ∂P ≤ exp (r * (θ + t₀ * δmax)) / (1 - ρ)` for every `t : ℕ`. -/
theorem integral_exp_le_of_piecewise_drift [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {t₀ : ℕ} {θ δmax ζ : ℝ}
    (ht₀ : 1 ≤ t₀) (hθ : 0 ≤ θ) (hδ : 0 < δmax) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ δmax)
    (hZ_adp : StronglyAdapted ℱ Z) (hZ₀ : Z 0 =ᵐ[P] 0)
    (hZ_step : ∀ t, ∀ᵐ ω ∂P, |Z (t + 1) ω - Z t ω| ≤ δmax)
    (hZ_drift : ∀ t, ∀ᵐ ω ∂P,
      θ ≤ Z t ω → P[fun ω' ↦ Z (t + t₀) ω' - Z t ω' | ℱ t] ω ≤ -(t₀ : ℝ) * ζ) (t : ℕ) :
    let r : ℝ := ζ / (4 * δmax ^ 2 * (t₀ : ℝ))
    let ρ : ℝ := 1 - ζ ^ 2 / (8 * δmax ^ 2)
    ∫ ω, Real.exp (r * Z t ω) ∂P ≤ Real.exp (r * (θ + (t₀ : ℝ) * δmax)) / (1 - ρ) := by
  intro r ρ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hζ_sq : ζ ^ 2 ≤ δmax ^ 2 := pow_le_pow_left₀ hζ₀.le hζ₁ 2
  have hρ0 : 0 ≤ ρ := by
    dsimp only [ρ]
    have hdiv : ζ ^ 2 / (8 * δmax ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    have hpos : 0 < ζ ^ 2 / (8 * δmax ^ 2) := by positivity
    linarith
  let M : ℝ := Real.exp (r * (θ + (t₀ : ℝ) * δmax)) / (1 - ρ)
  have hstep : ∀ k : ℕ, ∫ ω, Real.exp (r * Z (k + t₀) ω) ∂P ≤
      ρ * ∫ ω, Real.exp (r * Z k ω) ∂P + Real.exp (r * ((t₀ : ℝ) * δmax + θ)) := fun k ↦ by
    have hZk := integrable_Z_and_exp_of_step hZ_adp hZ₀ hZ_step r k
    have hZkt := integrable_Z_and_exp_of_step hZ_adp hZ₀ hZ_step r (k + t₀)
    have hsub_bdd := ae_abs_sub_le_of_step hZ_step k t₀
    have hsub_int : Integrable (fun ω ↦ Real.exp (r * (Z (k + t₀) ω - Z k ω))) P := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp_aestronglyMeasurable
          ((hZkt.1.aestronglyMeasurable.sub hZk.1.aestronglyMeasurable).const_mul r))
        (Real.exp (r * ((t₀ : ℝ) * δmax))) ?_
      filter_upwards [hsub_bdd] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hr_pos.le)
    have hsmall : ∀ᵐ ω ∂P, Z k ω ≤ θ → Z (k + t₀) ω - Z k ω ≤ (t₀ : ℝ) * δmax :=
      hsub_bdd.mono fun ω hω _ ↦ (le_abs_self _).trans hω
    have hΔ_int : Integrable (fun ω ↦ Z (k + t₀) ω - Z k ω) P := hZkt.1.sub hZk.1
    have hquad_int : Integrable (fun ω ↦
        1 + r * (Z (k + t₀) ω - Z k ω) + (r * ((t₀ : ℝ) * δmax)) ^ 2) P :=
      ((integrable_const 1).add (hΔ_int.const_mul r)).add (integrable_const _)
    have hpt : (fun ω ↦ Real.exp (r * (Z (k + t₀) ω - Z k ω))) ≤ᵐ[P]
        fun ω ↦ 1 + r * (Z (k + t₀) ω - Z k ω) + (r * ((t₀ : ℝ) * δmax)) ^ 2 := by
      filter_upwards [hsub_bdd] with ω hω
      have harg_le : |r * (Z (k + t₀) ω - Z k ω)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr_pos]
        have hm := mul_le_mul_of_nonneg_left hω hr_pos.le
        have hr_prod : r * ((t₀ : ℝ) * δmax) = ζ / (4 * δmax) := by
          dsimp only [r]; field_simp [hδ.ne', ht₀_pos.ne']
        have hq : ζ / (4 * δmax) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hexp := (abs_sub_le_iff.mp (Real.abs_exp_sub_one_sub_id_le harg_le)).1
      have hsq : (r * (Z (k + t₀) ω - Z k ω)) ^ 2 ≤ (r * ((t₀ : ℝ) * δmax)) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2) (sq_nonneg r)
      linarith
    have hce_mono := condExp_mono (m := ℱ k) hsub_int hquad_int hpt
    have hce_add1 := condExp_add ((integrable_const (1 : ℝ)).add (hΔ_int.const_mul r))
      (integrable_const ((r * ((t₀ : ℝ) * δmax)) ^ 2)) (ℱ k)
    have hce_add2 := condExp_add (integrable_const (1 : ℝ)) (hΔ_int.const_mul r) (ℱ k)
    have hce_smul := condExp_smul (m := ℱ k) (μ := P) r (fun ω ↦ Z (k + t₀) ω - Z k ω)
    have hce_c1 : P[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
    have hce_c2 : P[(fun _ : Ω ↦ (r * ((t₀ : ℝ) * δmax)) ^ 2) | ℱ k] =
        fun _ ↦ (r * ((t₀ : ℝ) * δmax)) ^ 2 :=
      condExp_const (ℱ.le k) _
    have hlarge : ∀ᵐ ω ∂P, θ < Z k ω →
        P[fun ω' ↦ Real.exp (r * (Z (k + t₀) ω' - Z k ω')) | ℱ k] ω ≤ ρ := by
      filter_upwards [hce_mono, hce_add1, hce_add2, hce_smul, hZ_drift k] with
        ω hm ha1 ha2 hs hd hω
      have h1' : P[((fun _ ↦ (1 : ℝ)) + fun ω' ↦ r * (Z (k + t₀) ω' - Z k ω')) +
            fun _ ↦ (r * ((t₀ : ℝ) * δmax)) ^ 2 | ℱ k] ω =
          P[(fun _ ↦ (1 : ℝ)) + fun ω' ↦ r * (Z (k + t₀) ω' - Z k ω') | ℱ k] ω +
            (r * ((t₀ : ℝ) * δmax)) ^ 2 := by
        simpa [hce_c2] using ha1
      have h2' : P[(fun _ ↦ (1 : ℝ)) + fun ω' ↦ r * (Z (k + t₀) ω' - Z k ω') | ℱ k] ω =
          1 + r * P[fun ω' ↦ Z (k + t₀) ω' - Z k ω' | ℱ k] ω := by
        have hs' : P[fun x ↦ r * (Z (k + t₀) x - Z k x) | ℱ k] ω =
            r * P[fun x ↦ Z (k + t₀) x - Z k x | ℱ k] ω := hs
        simpa [hce_c1, hs'] using ha2
      have h_rhs : P[fun ω' ↦ 1 + r * (Z (k + t₀) ω' - Z k ω') +
            (r * ((t₀ : ℝ) * δmax)) ^ 2 | ℱ k] ω =
          1 + r * P[fun ω' ↦ Z (k + t₀) ω' - Z k ω' | ℱ k] ω +
            (r * ((t₀ : ℝ) * δmax)) ^ 2 := by
        calc P[fun ω' ↦ 1 + r * (Z (k + t₀) ω' - Z k ω') +
              (r * ((t₀ : ℝ) * δmax)) ^ 2 | ℱ k] ω
            = P[((fun _ ↦ (1 : ℝ)) + fun ω' ↦ r * (Z (k + t₀) ω' - Z k ω')) +
                fun _ ↦ (r * ((t₀ : ℝ) * δmax)) ^ 2 | ℱ k] ω := rfl
          _ = P[(fun _ ↦ (1 : ℝ)) + fun ω' ↦ r * (Z (k + t₀) ω' - Z k ω') | ℱ k] ω +
                (r * ((t₀ : ℝ) * δmax)) ^ 2 := h1'
          _ = 1 + r * P[fun ω' ↦ Z (k + t₀) ω' - Z k ω' | ℱ k] ω +
                (r * ((t₀ : ℝ) * δmax)) ^ 2 := by rw [h2']
      have hdr := mul_le_mul_of_nonneg_left (hd hω.le) hr_pos.le
      have halg : 1 + r * (-(t₀ : ℝ) * ζ) + (r * ((t₀ : ℝ) * δmax)) ^ 2 =
          1 - 3 / 16 * (ζ ^ 2 / δmax ^ 2) := by
        dsimp only [r]; field_simp [hδ.ne', ht₀_pos.ne']; ring
      set u : ℝ := ζ ^ 2 / δmax ^ 2
      have hu : 0 ≤ u := by positivity
      have hρ_eq : ρ = 1 - u / 8 := by dsimp only [ρ, u]; ring
      linarith [hm, h_rhs, hdr, halg, hu, hρ_eq]
    exact integral_exp_queue_step_le (ℱ.le k) hr_pos.le hρ0 (hZ_adp k)
      hZk.2 hZkt.2 hsub_int hsmall hlarge
  have hinit : ∀ s, 0 ≤ s → s < 0 + t₀ → ∫ ω, Real.exp (r * Z s ω) ∂P ≤ M := by
    intro s _ hs
    have hZs := integrable_Z_and_exp_of_step hZ_adp hZ₀ hZ_step r s
    have hbound : ∫ ω, Real.exp (r * Z s ω) ∂P ≤ Real.exp (r * (θ + (t₀ : ℝ) * δmax)) := by
      calc ∫ ω, Real.exp (r * Z s ω) ∂P
          ≤ ∫ _ : Ω, Real.exp (r * (θ + (t₀ : ℝ) * δmax)) ∂P := by
            refine integral_mono_ae hZs.2 (integrable_const _) ?_
            filter_upwards [ae_le_mul_of_step hZ₀ hZ_step s] with ω hω
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr_pos.le)
            have hs_le : (s : ℝ) * δmax ≤ (t₀ : ℝ) * δmax :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ.le
            linarith
        _ = Real.exp (r * (θ + (t₀ : ℝ) * δmax)) := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hdiv : Real.exp (r * (θ + (t₀ : ℝ) * δmax)) ≤ M := by
      dsimp only [M]
      exact le_div_self (Real.exp_pos _).le (sub_pos.mpr hρ1) (by linarith)
    exact hbound.trans hdiv
  have hM_le : Real.exp (r * ((t₀ : ℝ) * δmax + θ)) / (1 - ρ) ≤ M := by
    dsimp only [M]; rw [add_comm ((t₀ : ℝ) * δmax) θ]
  exact integral_exp_queue_unroll_le ht₀ hρ0 hρ1 (fun k _ ↦ hstep k) hinit hM_le t (Nat.zero_le t)

/-- Piecewise-drift expectation bound: under bounded one-step jumps `|Z (t + 1) - Z t| ≤ δmax`
and negative conditional `t₀`-step drift `-t₀ * ζ` on `{θ ≤ Z t}` for all `t : ℕ`,
`∫ ω, Z t ω ∂P ≤ θ + t₀ * δmax + t₀ * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2)`
for every `t : ℕ`. -/
theorem integral_le_of_piecewise_drift [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {t₀ : ℕ} {θ δmax ζ : ℝ}
    (ht₀ : 1 ≤ t₀) (hθ : 0 ≤ θ) (hδ : 0 < δmax) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ δmax)
    (hZ_adp : StronglyAdapted ℱ Z) (hZ₀ : Z 0 =ᵐ[P] 0)
    (hZ_step : ∀ t, ∀ᵐ ω ∂P, |Z (t + 1) ω - Z t ω| ≤ δmax)
    (hZ_drift : ∀ t, ∀ᵐ ω ∂P,
      θ ≤ Z t ω → P[fun ω' ↦ Z (t + t₀) ω' - Z t ω' | ℱ t] ω ≤ -(t₀ : ℝ) * ζ) (t : ℕ) :
    ∫ ω, Z t ω ∂P ≤ θ + (t₀ : ℝ) * δmax +
      (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) := by
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := ζ / (4 * δmax ^ 2 * (t₀ : ℝ))
  set ρ : ℝ := 1 - ζ ^ 2 / (8 * δmax ^ 2)
  have hr_pos : 0 < r := by positivity
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    have hpos : 0 < ζ ^ 2 / (8 * δmax ^ 2) := by positivity
    linarith
  have hZt := integrable_Z_and_exp_of_step hZ_adp hZ₀ hZ_step r t
  have hbd := integral_exp_le_of_piecewise_drift ht₀ hθ hδ hζ₀ hζ₁ hZ_adp hZ₀ hZ_step hZ_drift t
  have hj := integral_queue_le_of_exp_drift_bound hr_pos hρ1 hZt.1 hZt.2 hbd
  refine hj.trans_eq ?_
  have h1ρ : 1 / (1 - ρ) = 8 * δmax ^ 2 / ζ ^ 2 := by
    dsimp only [ρ]; field_simp [hδ.ne', hζ₀.ne']; ring
  have hinv_r : 1 / r = (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) := by
    dsimp only [r]; field_simp [hδ.ne', hζ₀.ne', ht₀_pos.ne']
  rw [h1ρ, div_eq_mul_inv _ r, ← one_div, hinv_r]
  ring

/-- Piecewise-drift exponential-tail bound: under bounded one-step jumps
`|Z (t + 1) - Z t| ≤ δmax` and negative conditional `t₀`-step drift `-t₀ * ζ` on `{θ ≤ Z t}` for
all `t : ℕ`, for every `0 < μ` and `t : ℕ`, `P.real {ω | z ≤ Z t ω} ≤ μ`. -/
theorem measureReal_ge_le_of_piecewise_drift [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {t₀ : ℕ} {θ δmax ζ μ : ℝ}
    (ht₀ : 1 ≤ t₀) (hθ : 0 ≤ θ) (hδ : 0 < δmax) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ δmax)
    (hμ : 0 < μ) (hZ_adp : StronglyAdapted ℱ Z) (hZ₀ : Z 0 =ᵐ[P] 0)
    (hZ_step : ∀ t, ∀ᵐ ω ∂P, |Z (t + 1) ω - Z t ω| ≤ δmax)
    (hZ_drift : ∀ t, ∀ᵐ ω ∂P,
      θ ≤ Z t ω → P[fun ω' ↦ Z (t + t₀) ω' - Z t ω' | ℱ t] ω ≤ -(t₀ : ℝ) * ζ) (t : ℕ) :
    P.real {ω | θ + (t₀ : ℝ) * δmax +
        (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) +
        (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (1 / μ) ≤ Z t ω} ≤ μ := by
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := ζ / (4 * δmax ^ 2 * (t₀ : ℝ))
  set ρ : ℝ := 1 - ζ ^ 2 / (8 * δmax ^ 2)
  set z : ℝ := θ + (t₀ : ℝ) * δmax +
    (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) +
    (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (1 / μ)
  have hr_pos : 0 < r := by positivity
  have hZt := integrable_Z_and_exp_of_step hZ_adp hZ₀ hZ_step r t
  have hbd := integral_exp_le_of_piecewise_drift ht₀ hθ hδ hζ₀ hζ₁ hZ_adp hZ₀ hZ_step hZ_drift t
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hZt.2 (Real.exp (r * z))
  have hsub : {ω | z ≤ Z t ω} ⊆ {ω | Real.exp (r * z) ≤ Real.exp (r * Z t ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hr_pos.le)
  have hle : Real.exp (r * z) * P.real {ω | z ≤ Z t ω} ≤
      Real.exp (r * (θ + (t₀ : ℝ) * δmax)) / (1 - ρ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hbd)
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)] at hle
  refine hle.trans_eq ?_
  have hprod : r * ((t₀ : ℝ) * (4 * δmax ^ 2 / ζ)) = 1 := by
    dsimp only [r]; field_simp [hδ.ne', hζ₀.ne', ht₀_pos.ne']
  have hrz : r * z = r * (θ + (t₀ : ℝ) * δmax) +
      Real.log (8 * δmax ^ 2 / ζ ^ 2) + Real.log (1 / μ) := by
    dsimp only [z]
    calc r * (θ + (t₀ : ℝ) * δmax +
          (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) +
          (t₀ : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (1 / μ))
        = r * (θ + (t₀ : ℝ) * δmax) +
            (r * ((t₀ : ℝ) * (4 * δmax ^ 2 / ζ))) * Real.log (8 * δmax ^ 2 / ζ ^ 2) +
            (r * ((t₀ : ℝ) * (4 * δmax ^ 2 / ζ))) * Real.log (1 / μ) := by ring
      _ = _ := by rw [hprod, one_mul, one_mul]
  have hden : Real.exp (r * z) =
      Real.exp (r * (θ + (t₀ : ℝ) * δmax)) * (8 * δmax ^ 2 / ζ ^ 2) * (1 / μ) := by
    rw [hrz, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
  have h1ρ' : 1 - ρ = ζ ^ 2 / (8 * δmax ^ 2) := by
    dsimp only [ρ]; field_simp [hδ.ne']; ring
  rw [div_div, hden, h1ρ']
  field_simp [hδ.ne', hζ₀.ne', hμ.ne', (Real.exp_pos (r * (θ + (t₀ : ℝ) * δmax))).ne']

end PiecewiseDrift

end ProbabilityTheory

namespace MeasureTheory

/-! ### Supermartingale bad-event Azuma inequality -/

section BadEventAzuma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Supermartingale bad-event Azuma inequality: if `Z` is a supermartingale with `Z 0 =ᵐ[μ] 0`,
`Y` is strongly adapted, and `{c < |Z (t + 1) - Z t|} ⊆ {0 < Y t}` `μ`-a.e. (`0 ≤ c`), then for
all `t : ℕ` and `z ≥ 0`,
`μ.real {ω | z ≤ Z t ω} ≤ exp (-z ^ 2 / (2 * t * c ^ 2)) + ∑ j ∈ range t, μ.real {0 < Y j}`. -/
theorem Supermartingale.measureReal_ge_le_exp_add_sum_bad [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ μ) (hZ₀ : Z 0 =ᵐ[μ] 0)
    (hY_adp : StronglyAdapted ℱ Y) {c : ℝ} (hc : 0 ≤ c)
    (hbad : ∀ t, ∀ᵐ ω ∂μ, c < |Z (t + 1) ω - Z t ω| → 0 < Y t ω)
    (t : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    μ.real {ω | z ≤ Z t ω} ≤
      Real.exp (-z ^ 2 / (2 * (t : ℝ) * c ^ 2)) +
        ∑ j ∈ Finset.range t, μ.real {ω | 0 < Y j ω} := by
  let W : ℕ → Ω → ℝ := Nat.rec (Z 0) fun k Wk ω ↦
    Wk ω + if Y k ω ≤ 0 then Z (k + 1) ω - Z k ω else 0
  have hW_adp : StronglyAdapted ℱ W := fun n ↦ by
    induction n with
    | zero => exact hZ.stronglyMeasurable 0
    | succ k ih =>
      have hset : MeasurableSet[ℱ k] {ω | Y k ω ≤ 0} :=
        measurableSet_le (hY_adp k).measurable measurable_const
      have hinc : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ if Y k ω ≤ 0 then Z (k + 1) ω - Z k ω else 0) :=
        StronglyMeasurable.ite (ℱ.mono (Nat.le_succ k) _ hset)
          ((hZ.stronglyMeasurable (k + 1)).sub
            ((hZ.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k))))
          stronglyMeasurable_const
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add hinc
  have hW_int : ∀ n, Integrable (W n) μ := fun n ↦ by
    induction n with
    | zero => exact hZ.integrable 0
    | succ k ih =>
      have hset : MeasurableSet {ω | Y k ω ≤ 0} :=
        ℱ.le k _ (measurableSet_le (hY_adp k).measurable measurable_const)
      refine ih.add (((hZ.integrable (k + 1)).sub (hZ.integrable k)).indicator hset |>.congr ?_)
      exact ae_of_all _ fun ω ↦ by by_cases hω : Y k ω ≤ 0 <;> simp [Set.indicator, hω]
  have hW_sup : Supermartingale W ℱ μ := by
    refine supermartingale_of_condExp_sub_nonneg_nat hW_adp hW_int fun k ↦ ?_
    have hset : MeasurableSet[ℱ k] {ω | Y k ω ≤ 0} :=
      measurableSet_le (hY_adp k).measurable measurable_const
    have hdiff : W k - W (k + 1) =
        {ω | Y k ω ≤ 0}.indicator (fun ω ↦ Z k ω - Z (k + 1) ω) := by
      ext ω
      simp only [W, Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> ring
    have hZ_sub : (0 : Ω → ℝ) ≤ᵐ[μ] μ[Z k - Z (k + 1) | ℱ k] := by
      have hce_sub := condExp_sub (hZ.integrable k) (hZ.integrable (k + 1)) (ℱ k)
      have hZk : μ[Z k | ℱ k] = Z k :=
        condExp_of_stronglyMeasurable (ℱ.le k) (hZ.stronglyMeasurable k) (hZ.integrable k)
      filter_upwards [hce_sub, hZ.condExp_ae_le (Nat.le_succ k)] with ω hs hle
      change 0 ≤ μ[Z k - Z (k + 1) | ℱ k] ω
      rw [hs, Pi.sub_apply, hZk]
      linarith
    rw [hdiff]
    have hind := condExp_indicator ((hZ.integrable k).sub (hZ.integrable (k + 1))) hset
    filter_upwards [hind, hZ_sub] with ω h1 h2
    change 0 ≤ μ[{ω | Y k ω ≤ 0}.indicator (Z k - Z (k + 1)) | ℱ k] ω
    rw [h1]
    by_cases hω : Y k ω ≤ 0
    · have hω' : ω ∈ {ω | Y k ω ≤ 0} := hω
      simpa [Set.indicator_of_mem hω'] using h2
    · have hω' : ω ∉ {ω | Y k ω ≤ 0} := hω
      simp [Set.indicator_of_notMem hω']
  have hW_bdd : ∀ k < t, ∀ᵐ ω ∂μ, |W (k + 1) ω - W k ω| ≤ c := fun k _ ↦ by
    filter_upwards [hbad k] with ω hω
    have hdiff : W (k + 1) ω - W k ω = if Y k ω ≤ 0 then Z (k + 1) ω - Z k ω else 0 := by
      simp [W]
    rw [hdiff]
    split_ifs with hle
    · by_contra hgt
      push Not at hgt
      exact absurd (hω hgt) (not_lt.mpr hle)
    · simpa using hc
  have hgood : ∀ n ω, (∀ j < n, Y j ω ≤ 0) → W n ω - W 0 ω = Z n ω - Z 0 ω := fun n ω hn ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := hn k (Nat.lt_succ_self k)
      have hprev := ih fun j hj ↦ hn j (hj.trans (Nat.lt_succ_self k))
      have hsucc : W (k + 1) ω = W k ω + (Z (k + 1) ω - Z k ω) := by
        simp [W, hk]
      linarith
  have hsub : {ω | z ≤ Z t ω} ⊆ {ω | Z 0 ω ≠ 0} ∪ {ω | z ≤ W t ω - W 0 ω} ∪
      ⋃ j ∈ Finset.range t, {ω | 0 < Y j ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      exists_prop]
    by_cases hz0 : Z 0 ω = 0
    · by_cases hall : ∀ j < t, Y j ω ≤ 0
      · left; right
        have heq := hgood t ω hall
        rw [hz0, sub_zero] at heq
        simp only [Set.mem_ofPred_eq] at hω
        linarith
      · push Not at hall
        right; exact hall
    · left; left; exact hz0
  have hnull : μ.real {ω | Z 0 ω ≠ 0} = 0 := by
    have hset : {ω | Z 0 ω ≠ 0} = {ω | ¬ Z 0 ω = (0 : Ω → ℝ) ω} := rfl
    rw [measureReal_def, hset, ae_iff.mp hZ₀, ENNReal.toReal_zero]
  have hunion := measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
  have h1 := hunion.trans (measureReal_union_le _ _)
  have h2 := measureReal_union_le (μ := μ) {ω | Z 0 ω ≠ 0} {ω | z ≤ W t ω - W 0 ω}
  have hbi : μ.real (⋃ j ∈ Finset.range t, {ω | 0 < Y j ω}) ≤
      ∑ j ∈ Finset.range t, μ.real {ω | 0 < Y j ω} := by
    clear h1 h2 hunion hsub hgood hW_bdd hW_sup hW_int hW_adp hnull
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert,
        Finset.sum_insert Finset.notMem_range_self]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
  have hazuma := hW_sup.measureReal_sub_ge_le_exp_const hc t hW_bdd hz
  linarith

end BadEventAzuma

end MeasureTheory

namespace ProbabilityTheory

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def lightTailCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureLightTailCoin :
    IsProbabilityMeasure lightTailCoinMeasure := by
  dsimp only [lightTailCoinMeasure]; infer_instance

private def lightTailCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]

private lemma lightTailCoinFiltration_succ (k : ℕ) :
    lightTailCoinFiltration (k + 1) = (inferInstance : MeasurableSpace Bool) := by
  change (if k + 1 = 0 then ⊥ else (inferInstance : MeasurableSpace Bool)) =
    (inferInstance : MeasurableSpace Bool)
  simp

/-- Non-vacuity witness on `Bool` realizing Lan's light-tail martingale-difference bound
`measureReal_sum_range_ge_mul_sqrt_le_exp_of_lightTail` for a non-constant Rademacher variable. -/
theorem exists_nontrivial_lightTail_condExp_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (D : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      D 0 true ≠ D 0 false ∧
      (∀ k < 1, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧
      (∀ k < 1, Integrable (D k) μ) ∧
      (∀ k < 1, μ[D k | ℱ k] =ᵐ[μ] 0) ∧
      (∀ k < 1, Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / 1 ^ 2)) μ) ∧
      (∀ k < 1, μ[fun ω ↦ Real.exp (D k ω ^ 2 / 1 ^ 2) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp 1) ∧
      0 < μ.real {ω | 1 * 1 * Real.sqrt (1 : ℝ) ≤ ∑ k ∈ Finset.range 1, D k ω} ∧
      μ.real {ω | 1 * 1 * Real.sqrt (1 : ℝ) ≤ ∑ k ∈ Finset.range 1, D k ω} ≤
        Real.exp (-(1 : ℝ) ^ 2 / 3) := by
  let D : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then (if b then 1 else -1) else 0
  have hD_meas : ∀ k < 1, StronglyMeasurable[lightTailCoinFiltration (k + 1)] (D k) :=
    fun k _ ↦ by
      rw [lightTailCoinFiltration_succ]
      exact (measurable_of_finite (D k)).stronglyMeasurable
  have hD_int : ∀ k < 1, Integrable (D k) lightTailCoinMeasure := fun _ _ ↦
    integrable_bernoulliMeasure _ _ _ _
  have hD_zero : ∀ k < 1,
      lightTailCoinMeasure[D k | lightTailCoinFiltration k] =ᵐ[lightTailCoinMeasure] 0 := by
    intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    change lightTailCoinMeasure[D 0 | ⊥] =ᵐ[lightTailCoinMeasure] 0
    have hbot : lightTailCoinMeasure[D 0 | ⊥] = fun _ ↦ ∫ ω, D 0 ω ∂lightTailCoinMeasure := by
      simp [condExp_bot]
    rw [hbot]
    have hval : ∫ ω, D 0 ω ∂lightTailCoinMeasure = 0 := by
      simp only [D, ↓reduceIte]
      dsimp only [lightTailCoinMeasure]
      rw [integral_bernoulliMeasure]; norm_num
    rw [hval]
    exact EventuallyEq.rfl
  have hD_exp : ∀ k < 1,
      Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / 1 ^ 2)) lightTailCoinMeasure := fun _ _ ↦
    integrable_bernoulliMeasure _ _ _ _
  have hD_lt : ∀ k < 1, lightTailCoinMeasure[fun ω ↦ Real.exp (D k ω ^ 2 / 1 ^ 2) |
      lightTailCoinFiltration k] ≤ᵐ[lightTailCoinMeasure] fun _ ↦ Real.exp 1 := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    have h1 : (fun ω ↦ Real.exp (D 0 ω ^ 2 / 1 ^ 2)) = fun _ ↦ Real.exp 1 := by
      ext b; cases b <;> simp [D]
    rw [h1, condExp_const (lightTailCoinFiltration.le 0)]
  have hset : {ω : Bool | 1 * 1 * Real.sqrt (1 : ℝ) ≤ ∑ k ∈ Finset.range 1, D k ω} = {true} := by
    ext b; cases b <;> simp [D]
  have hprob : lightTailCoinMeasure.real
      {ω | 1 * 1 * Real.sqrt (1 : ℝ) ≤ ∑ k ∈ Finset.range 1, D k ω} = 1 / 2 := by
    rw [hset]
    dsimp only [lightTailCoinMeasure]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]
  refine ⟨lightTailCoinMeasure, lightTailCoinFiltration, D, inferInstance, by norm_num [D],
    hD_meas, hD_int, hD_zero, hD_exp, hD_lt, ?_, ?_⟩
  · rw [hprob]; norm_num
  · simpa using measureReal_sum_range_ge_mul_sqrt_le_exp_of_lightTail 1 le_rfl zero_lt_one
      zero_le_one hD_meas hD_int hD_zero hD_exp hD_lt

/-- Sharpness witness showing the constant `9 / 16` in
`Real.exp_le_add_exp_nine_div_sixteen_mul_sq` cannot be replaced by `1 / 2`. -/
theorem exists_not_exp_le_add_exp_half_sq_sharpness :
    ∃ x : ℝ, x + Real.exp (1 / 2 * x ^ 2) < Real.exp x := by
  refine ⟨1, ?_⟩
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hlt1 : Real.exp 1 < (1.65 : ℝ) ^ 2 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlt_half : Real.exp (1 / 2 : ℝ) < 1.65 := by nlinarith
  have hgt1 := Real.exp_one_gt_d9
  norm_num; linarith

private def piecewiseWitnessZ (t : ℕ) (b : Bool) : ℝ :=
  if t % 2 = 0 then 0 else if b then 1 else 0

/-- Non-vacuity witness on `Bool` realizing `integral_le_of_piecewise_drift` and
`measureReal_ge_le_of_piecewise_drift` with non-constant `Z 1 true ≠ Z 1 false`. -/
theorem exists_nontrivial_piecewise_drift_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Z 1 true ≠ Z 1 false ∧
      StronglyAdapted ℱ Z ∧
      Z 0 =ᵐ[μ] 0 ∧
      (∀ t, ∀ᵐ ω ∂μ, |Z (t + 1) ω - Z t ω| ≤ (1 : ℝ)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (1 : ℝ) ≤ Z t ω →
        μ[fun ω' ↦ Z (t + 1) ω' - Z t ω' | ℱ t] ω ≤ -(1 : ℝ) * (1 / 2)) ∧
      (∀ t, ∫ ω, Z t ω ∂μ ≤ 1 + (1 : ℝ) * 1 +
        (1 : ℝ) * (4 * 1 ^ 2 / (1 / 2)) * Real.log (8 * 1 ^ 2 / (1 / 2) ^ 2)) := by
  have hadp : StronglyAdapted lightTailCoinFiltration piecewiseWitnessZ := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[⊥] (piecewiseWitnessZ 0)
      have h0 : piecewiseWitnessZ 0 = fun _ ↦ (0 : ℝ) := by ext b; simp [piecewiseWitnessZ]
      rw [h0]; exact stronglyMeasurable_const
    | succ k => rw [lightTailCoinFiltration_succ]
                exact (measurable_of_finite (piecewiseWitnessZ (k + 1))).stronglyMeasurable
  have hZ0 : piecewiseWitnessZ 0 =ᵐ[lightTailCoinMeasure] 0 :=
    ae_of_all _ fun b ↦ by simp [piecewiseWitnessZ]
  have hstep : ∀ t, ∀ᵐ ω ∂lightTailCoinMeasure,
      |piecewiseWitnessZ (t + 1) ω - piecewiseWitnessZ t ω| ≤ (1 : ℝ) := fun t ↦
    ae_of_all _ fun b ↦ by
      by_cases ht : t % 2 = 0
      · have ht1 : (t + 1) % 2 ≠ 0 := by omega
        simp only [piecewiseWitnessZ, ht, ht1, ↓reduceIte]
        cases b <;> norm_num
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp only [piecewiseWitnessZ, ht, ht1, ↓reduceIte]
        cases b <;> norm_num
  have hdrift : ∀ t, ∀ᵐ ω ∂lightTailCoinMeasure, (1 : ℝ) ≤ piecewiseWitnessZ t ω →
      lightTailCoinMeasure[fun ω' ↦ piecewiseWitnessZ (t + 1) ω' - piecewiseWitnessZ t ω' |
        lightTailCoinFiltration t] ω ≤ -(1 : ℝ) * (1 / 2) := fun t ↦ by
    cases t with
    | zero =>
      refine ae_of_all _ fun b hb ↦ ?_
      norm_num [piecewiseWitnessZ] at hb
    | succ k =>
      have hmeas : StronglyMeasurable[lightTailCoinFiltration (k + 1)]
          (fun ω' ↦ piecewiseWitnessZ (k + 1 + 1) ω' - piecewiseWitnessZ (k + 1) ω') := by
        rw [lightTailCoinFiltration_succ]
        exact (measurable_of_finite _).stronglyMeasurable
      have hint : Integrable
          (fun ω' ↦ piecewiseWitnessZ (k + 1 + 1) ω' - piecewiseWitnessZ (k + 1) ω')
          lightTailCoinMeasure :=
        integrable_bernoulliMeasure _ _ _ _
      rw [condExp_of_stronglyMeasurable (lightTailCoinFiltration.le (k + 1)) hmeas hint]
      refine ae_of_all _ fun b hb ↦ ?_
      change piecewiseWitnessZ (k + 1 + 1) b - piecewiseWitnessZ (k + 1) b ≤ -(1 : ℝ) * (1 / 2)
      by_cases ht : (k + 1) % 2 = 0
      · simp only [piecewiseWitnessZ, ht, ↓reduceIte] at hb
        norm_num at hb
      · have ht1 : (k + 1 + 1) % 2 = 0 := by omega
        simp only [piecewiseWitnessZ, ht, ht1, ↓reduceIte] at hb ⊢
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          norm_num at hb
        · simp only [↓reduceIte]
          norm_num
  have hdrift' : ∀ t, ∀ᵐ ω ∂lightTailCoinMeasure, (1 : ℝ) ≤ piecewiseWitnessZ t ω →
      lightTailCoinMeasure[fun ω' ↦ piecewiseWitnessZ (t + (1 : ℕ)) ω' - piecewiseWitnessZ t ω' |
        lightTailCoinFiltration t] ω ≤ -((1 : ℕ) : ℝ) * (1 / 2) := by
    simpa only [Nat.cast_one] using hdrift
  refine ⟨lightTailCoinMeasure, lightTailCoinFiltration, piecewiseWitnessZ, inferInstance,
    by norm_num [piecewiseWitnessZ], hadp, hZ0, hstep, hdrift, fun t ↦ ?_⟩
  have hbd := ProbabilityTheory.integral_le_of_piecewise_drift (t₀ := 1) (θ := 1) (δmax := 1)
    (ζ := 1 / 2) le_rfl zero_le_one zero_lt_one (by norm_num) (by norm_num)
    hadp hZ0 hstep hdrift' t
  simpa only [Nat.cast_one] using hbd

/-- Sharpness witness on `Bool` showing that relaxing `0 ≤ t` (`∀ t : ℕ`) to `1 ≤ t` in
`integral_le_of_piecewise_drift` and `measureReal_ge_le_of_piecewise_drift` falsifies both the
expectation and tail bounds at `t = 1`. -/
theorem exists_nontrivial_one_le_piecewise_drift_counterexample :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ Z ∧
      Z 0 =ᵐ[μ] 0 ∧
      Z 1 true ≠ Z 1 false ∧
      (∀ t ≥ 1, ∀ᵐ ω ∂μ, |Z (t + 1) ω - Z t ω| ≤ (1 : ℝ)) ∧
      (∀ t ≥ 1, ∀ᵐ ω ∂μ, (1 : ℝ) ≤ Z t ω →
        μ[fun ω' ↦ Z (t + 1) ω' - Z t ω' | ℱ t] ω ≤ -(1 : ℝ) * 1) ∧
      (1 : ℝ) + 1 * 1 + 1 * (4 * 1 ^ 2 / 1) * Real.log (8 * 1 ^ 2 / 1 ^ 2) <
        ∫ ω, Z 1 ω ∂μ ∧
      (1 / 2 : ℝ) < μ.real {ω | 1 + 1 * 1 + 1 * (4 * 1 ^ 2 / 1) * Real.log (8 * 1 ^ 2 / 1 ^ 2) +
        1 * (4 * 1 ^ 2 / 1) * Real.log (1 / (1 / 2)) ≤ Z 1 ω} := by
  let Z : ℕ → Bool → ℝ := Nat.rec (fun _ ↦ 0) fun t prev b ↦
    if t = 0 then (if b then 100 else 101) else max (prev b - 1) 0
  have hadp : StronglyAdapted lightTailCoinFiltration Z := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[⊥] (Z 0)
      have h0 : Z 0 = fun _ ↦ (0 : ℝ) := rfl
      rw [h0]; exact stronglyMeasurable_const
    | succ k => rw [lightTailCoinFiltration_succ]
                exact (measurable_of_finite (Z (k + 1))).stronglyMeasurable
  have hZ0 : Z 0 =ᵐ[lightTailCoinMeasure] 0 := ae_of_all _ fun _ ↦ rfl
  have hstep : ∀ t ≥ 1, ∀ᵐ ω ∂lightTailCoinMeasure, |Z (t + 1) ω - Z t ω| ≤ (1 : ℝ) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    refine ae_of_all _ fun b ↦ ?_
    have hrec : Z (k + 1 + 1) b = max (Z (k + 1) b - 1) 0 := by simp [Z]
    rw [hrec, abs_le]
    constructor
    · exact le_sub_iff_add_le'.mpr (by linarith [le_max_left (Z (k + 1) b - 1) 0])
    · have hnn : 0 ≤ Z (k + 1) b := by
        induction k with
        | zero => cases b <;> norm_num [Z]
        | succ m _ => simp [Z]
      exact sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith))
  have hdrift : ∀ t ≥ 1, ∀ᵐ ω ∂lightTailCoinMeasure, (1 : ℝ) ≤ Z t ω →
      lightTailCoinMeasure[fun ω' ↦ Z (t + 1) ω' - Z t ω' | lightTailCoinFiltration t] ω ≤
        -(1 : ℝ) * 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hmeas : StronglyMeasurable[lightTailCoinFiltration (k + 1)]
        (fun ω' ↦ Z (k + 1 + 1) ω' - Z (k + 1) ω') := by
      rw [lightTailCoinFiltration_succ]
      exact (measurable_of_finite _).stronglyMeasurable
    have hint : Integrable (fun ω' ↦ Z (k + 1 + 1) ω' - Z (k + 1) ω') lightTailCoinMeasure :=
      integrable_bernoulliMeasure _ _ _ _
    rw [condExp_of_stronglyMeasurable (lightTailCoinFiltration.le (k + 1)) hmeas hint]
    refine ae_of_all _ fun b hb ↦ ?_
    change Z (k + 1 + 1) b - Z (k + 1) b ≤ -(1 : ℝ) * 1
    have hrec : Z (k + 1 + 1) b = max (Z (k + 1) b - 1) 0 := by simp [Z]
    rw [hrec, max_eq_left (by linarith)]
    linarith
  have hlog8 : Real.log (8 : ℝ) < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [← h3]
    calc (8 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := by gcongr; exact h1.trans' (by norm_num)
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact Real.exp_one_gt_d9.trans' (by norm_num)
  have hint1 : ∫ ω, Z 1 ω ∂lightTailCoinMeasure = 100.5 := by
    have hZ1 : Z 1 = fun b ↦ if b then 100 else 101 := by ext b; simp [Z]
    rw [hZ1]
    dsimp only [lightTailCoinMeasure]
    rw [integral_bernoulliMeasure]; norm_num
  have hset1 : {ω : Bool | 1 + 1 * 1 + 1 * (4 * 1 ^ 2 / 1) * Real.log (8 * 1 ^ 2 / 1 ^ 2) +
      1 * (4 * 1 ^ 2 / 1) * Real.log (1 / (1 / 2)) ≤ Z 1 ω} = Set.univ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hZ1 : 100 ≤ Z 1 b := by cases b <;> norm_num [Z]
    have h8 : Real.log (8 * 1 ^ 2 / 1 ^ 2) = Real.log 8 := by norm_num
    have h2 : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
    rw [h8, h2]; linarith
  refine ⟨lightTailCoinMeasure, lightTailCoinFiltration, Z, inferInstance, hadp, hZ0,
    by norm_num [Z], hstep, hdrift, ?_, ?_⟩
  · rw [hint1]
    have h8 : Real.log (8 * 1 ^ 2 / 1 ^ 2) = Real.log 8 := by norm_num
    rw [h8]; linarith
  · rw [hset1, probReal_univ]; norm_num

/-- Non-vacuity witness on `Bool` realizing `Supermartingale.measureReal_ge_le_exp_add_sum_bad`. -/
theorem exists_nontrivial_supermartingale_bad_event_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z Y : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Supermartingale Z ℱ μ ∧
      Z 0 =ᵐ[μ] 0 ∧
      Z 1 true ≠ Z 1 false ∧
      Y 1 true ≠ Y 1 false ∧
      StronglyAdapted ℱ Y ∧
      (∀ t, ∀ᵐ ω ∂μ, (1 : ℝ) < |Z (t + 1) ω - Z t ω| → 0 < Y t ω) ∧
      μ.real {ω | (1 : ℝ) ≤ Z 2 ω} ≤
        Real.exp (-(1 : ℝ) ^ 2 / (2 * (2 : ℝ) * 1 ^ 2)) +
          ∑ j ∈ Finset.range 2, μ.real {ω | 0 < Y j ω} := by
  let Z : ℕ → Bool → ℝ := fun t b ↦
    if t = 0 then 0 else if t = 1 then (if b then 1 else -1)
    else if b then 1 else -3
  let Y : ℕ → Bool → ℝ := fun t b ↦ if t = 1 then (if b then 0 else 1) else 0
  have hZ_adp : StronglyAdapted lightTailCoinFiltration Z := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[⊥] (Z 0)
      have h0 : Z 0 = fun _ ↦ (0 : ℝ) := by ext b; simp [Z]
      rw [h0]; exact stronglyMeasurable_const
    | succ k => rw [lightTailCoinFiltration_succ]
                exact (measurable_of_finite (Z (k + 1))).stronglyMeasurable
  have hZ_int : ∀ n, Integrable (Z n) lightTailCoinMeasure := fun _ ↦
    integrable_bernoulliMeasure _ _ _ _
  have hZ_sup : Supermartingale Z lightTailCoinFiltration lightTailCoinMeasure := by
    refine supermartingale_of_condExp_sub_nonneg_nat hZ_adp hZ_int fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[lightTailCoinMeasure]
        lightTailCoinMeasure[fun ω ↦ Z 0 ω - Z 1 ω | ⊥]
      have hconst : lightTailCoinMeasure[fun ω ↦ Z 0 ω - Z 1 ω | ⊥] =
          fun _ ↦ ∫ ω, (Z 0 ω - Z 1 ω) ∂lightTailCoinMeasure := by
        simp [condExp_bot]
      rw [hconst]
      refine ae_of_all _ fun _ ↦ ?_
      have hval : ∫ ω, (Z 0 ω - Z 1 ω) ∂lightTailCoinMeasure = 0 := by
        simp only [Z, ↓reduceIte, one_ne_zero, zero_sub]
        dsimp only [lightTailCoinMeasure]
        rw [integral_bernoulliMeasure]; norm_num
      change 0 ≤ ∫ ω, (Z 0 ω - Z 1 ω) ∂lightTailCoinMeasure
      linarith
    | succ k =>
      have hmeas : StronglyMeasurable[lightTailCoinFiltration (k + 1)]
          (fun ω ↦ Z (k + 1) ω - Z (k + 1 + 1) ω) := by
        rw [lightTailCoinFiltration_succ]
        exact (measurable_of_finite _).stronglyMeasurable
      have hint : Integrable (fun ω ↦ Z (k + 1) ω - Z (k + 1 + 1) ω) lightTailCoinMeasure :=
        integrable_bernoulliMeasure _ _ _ _
      change (0 : Bool → ℝ) ≤ᵐ[lightTailCoinMeasure]
        lightTailCoinMeasure[fun ω ↦ Z (k + 1) ω - Z (k + 1 + 1) ω |
          lightTailCoinFiltration (k + 1)]
      rw [condExp_of_stronglyMeasurable (lightTailCoinFiltration.le (k + 1)) hmeas hint]
      refine ae_of_all _ fun b ↦ ?_
      cases k with
      | zero => cases b <;> norm_num [Z]
      | succ m => cases b <;> norm_num [Z]
  have hZ0 : Z 0 =ᵐ[lightTailCoinMeasure] 0 := ae_of_all _ fun _ ↦ rfl
  have hY_adp : StronglyAdapted lightTailCoinFiltration Y := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[⊥] (Y 0)
      have h0 : Y 0 = fun _ ↦ (0 : ℝ) := by ext b; simp [Y]
      rw [h0]; exact stronglyMeasurable_const
    | succ k => rw [lightTailCoinFiltration_succ]
                exact (measurable_of_finite (Y (k + 1))).stronglyMeasurable
  have hbad : ∀ t, ∀ᵐ ω ∂lightTailCoinMeasure, (1 : ℝ) < |Z (t + 1) ω - Z t ω| → 0 < Y t ω :=
    fun t ↦ ae_of_all _ fun b hb ↦ by
      rcases t with _ | _ | _
      · cases b <;> norm_num [Z] at hb
      · cases b
        · simp only [Z, Y, ↓reduceIte, Bool.false_eq_true] at hb ⊢
          norm_num
        · norm_num [Z] at hb
      · norm_num [Z] at hb
  refine ⟨lightTailCoinMeasure, lightTailCoinFiltration, Z, Y, inferInstance, hZ_sup, hZ0,
    by norm_num [Z], by norm_num [Y], hY_adp, hbad, ?_⟩
  simpa only [Nat.cast_ofNat] using
    hZ_sup.measureReal_ge_le_exp_add_sum_bad hZ0 hY_adp zero_le_one hbad 2 zero_le_one

end Witnesses

end ProbabilityTheory
