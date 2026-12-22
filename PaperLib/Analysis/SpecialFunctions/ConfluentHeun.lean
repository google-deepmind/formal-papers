module

public import PaperLib.Analysis.QDifference.HeunODE
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Confluent Heun Function and Normal-Form Power Gauge

This module develops the Frobenius power-series solution
$\mathrm{HeunC}(q, \alpha, \gamma, \delta, \epsilon; z)$ around the regular singular point
$z = 0$ for the canonical confluent Heun differential equation
$$z(z - 1) w''(z) + \bigl[\gamma(z - 1) + \delta z + \epsilon z(z - 1)\bigr] w'(z)
  + (\alpha z - q) w(z) = 0,$$
convergence on the open unit disk $B(0, 1) \subset \mathbb{C}$, termwise differentiation and
verification of the confluent Heun and reduced confluent Heun differential equations when
$\gamma \notin -\mathbb{N}$, and the complex power gauge equivalence to the normal-form equation
$$Y''(z) + \left(\frac{\alpha}{z} + \frac{\beta}{z - 1} + \frac{\gamma}{z^2}
  + \frac{\delta}{(z - 1)^2}\right) Y(z) = 0.$$

## Main declarations

* `SpecialFunctions.confluentHeunCoeff`, `_zero`, `_one`, `_add_two`, `_succ_succ`: three-term
  Frobenius recurrence for $\mathrm{HeunC}$.
* `SpecialFunctions.confluentHeunSeries`, `_def`, `_apply_eq`, `SpecialFunctions.confluentHeunC`,
  `_def`, `_eq_tsum`, `_zero`: formal multilinear series and sum on $\mathbb{C}$.
* `SpecialFunctions.exists_bound_norm_confluentHeunCoeff_mul_pow`,
  `SpecialFunctions.one_le_confluentHeunSeries_radius`,
  `SpecialFunctions.hasFPowerSeriesOnBall_confluentHeunC`,
  `SpecialFunctions.analyticOnNhd_confluentHeunC`,
  `SpecialFunctions.differentiableOn_confluentHeunC`,
  `SpecialFunctions.hasDerivAt_confluentHeunC_zero`: unit-disk convergence and regularity.
* `SpecialFunctions.hasSum_confluentHeunC`, `SpecialFunctions.hasSum_deriv_confluentHeunC`,
  `SpecialFunctions.deriv_confluentHeunC_eq_tsum`, `SpecialFunctions.hasDerivAt_confluentHeunC`,
  `SpecialFunctions.hasSum_deriv_deriv_confluentHeunC`,
  `SpecialFunctions.deriv_deriv_confluentHeunC_eq_tsum`,
  `SpecialFunctions.hasDerivAt_deriv_confluentHeunC`: termwise derivatives on $B(0, 1)$.
* `SpecialFunctions.confluentHeunC_poly_ode`,
  `SpecialFunctions.isConfluentHeunODESolOn_confluentHeunC`,
  `SpecialFunctions.isReducedConfluentHeunODESolOn_confluentHeunC`: CHE and reduced CHE ODEs.
* `SpecialFunctions.IsHeunNormalFormSolOn`, `_def`, `_iff`, `.mono`, `.congr`, `.zero`, `.add`,
  `.neg`, `.sub`, `.smul`, `SpecialFunctions.isHeunNormalFormSolOn_cpow_gauge_iff`,
  `SpecialFunctions.isHeunNormalFormSolOn_cpow_one_sub_gauge_iff`,
  `SpecialFunctions.confluentHeunC_normalForm_branch_sol`,
  `SpecialFunctions.confluentHeunC_normalForm_one_sub_branch_sol`,
  `SpecialFunctions.confluentHeunC_normalForm_sol`,
  `SpecialFunctions.confluentHeunC_normalForm_one_sub_sol`,
  `SpecialFunctions.mem_ball_inter_one_sub_slitPlane_of_Ioo`: normal-form gauge and solutions.
* `SpecialFunctions.confluentHeunC_zero_params`,
  `SpecialFunctions.not_isReducedConfluentHeunODESolOn_const_one`: base-case and sharpness.

## References

* Harpreet Singh, Malay K. Nandy, *Trapped string states in AdS$_5$ black hole geometry: A path
  toward Hawking radiation*, arXiv:2507.07690 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter FormalMultilinearSeries Set
open scoped ENNReal NNReal Topology

namespace SpecialFunctions

/-! ### Confluent Heun Frobenius Coefficients -/

section Coefficients

/-- Frobenius power-series coefficients $(c_n)_{n \ge 0}$ of the confluent Heun function
$\mathrm{HeunC}(q, \alpha, \gamma, \delta, \epsilon; z)$, defined recursively by $c_0 = 1$,
$c_1 = -q / \gamma$, and
$$c_{n+2} = \frac{\bigl((n + 1)(n + \gamma + \delta - \epsilon) - q\bigr) c_{n+1}
  + (\epsilon n + \alpha) c_n}{(n + 2)(n + 1 + \gamma)}.$$ -/
def confluentHeunCoeff (q α γ δ ε : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -q / γ
  | n + 2 =>
    ((((n : ℂ) + 1) * ((n : ℂ) + γ + δ - ε) - q) *
        confluentHeunCoeff q α γ δ ε (n + 1) +
      (ε * (n : ℂ) + α) * confluentHeunCoeff q α γ δ ε n) /
    (((n : ℂ) + 2) * ((n : ℂ) + 1 + γ))

@[simp]
theorem confluentHeunCoeff_zero (q α γ δ ε : ℂ) :
    confluentHeunCoeff q α γ δ ε 0 = 1 := by
  rfl

@[simp]
theorem confluentHeunCoeff_one (q α γ δ ε : ℂ) :
    confluentHeunCoeff q α γ δ ε 1 = -q / γ := by
  rfl

theorem confluentHeunCoeff_add_two (q α γ δ ε : ℂ) (n : ℕ) :
    confluentHeunCoeff q α γ δ ε (n + 2) =
      ((((n : ℂ) + 1) * ((n : ℂ) + γ + δ - ε) - q) *
          confluentHeunCoeff q α γ δ ε (n + 1) +
        (ε * (n : ℂ) + α) * confluentHeunCoeff q α γ δ ε n) /
      (((n : ℂ) + 2) * ((n : ℂ) + 1 + γ)) := by
  rfl

/-- Cleared-denominator form of the three-term confluent Heun recurrence for `n + 2`. -/
theorem confluentHeunCoeff_succ_succ (q α γ δ ε : ℂ) {n : ℕ}
    (hγ : (n : ℂ) + 1 + γ ≠ 0) :
    ((n : ℂ) + 2) * ((n : ℂ) + 1 + γ) * confluentHeunCoeff q α γ δ ε (n + 2) =
      (((n : ℂ) + 1) * ((n : ℂ) + γ + δ - ε) - q) *
        confluentHeunCoeff q α γ δ ε (n + 1) +
      (ε * (n : ℂ) + α) * confluentHeunCoeff q α γ δ ε n := by
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [confluentHeunCoeff_add_two, mul_div_cancel₀ _ (mul_ne_zero hn2 hγ)]

private lemma gamma_mul_confluentHeunCoeff_one_add (q α γ δ ε : ℂ) (hγ : γ ≠ 0) :
    γ * confluentHeunCoeff q α γ δ ε 1 + q * confluentHeunCoeff q α γ δ ε 0 = 0 := by
  rw [confluentHeunCoeff_one, confluentHeunCoeff_zero]
  field_simp [hγ]
  ring

end Coefficients

/-! ### Power Series and Unit-Disk Convergence -/

section SeriesAndConvergence

/-- The formal multilinear series associated with `confluentHeunCoeff q α γ δ ε`. -/
def confluentHeunSeries (q α γ δ ε : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (confluentHeunCoeff q α γ δ ε)

theorem confluentHeunSeries_def (q α γ δ ε : ℂ) :
    confluentHeunSeries q α γ δ ε = ofScalars ℂ (confluentHeunCoeff q α γ δ ε) := by
  rfl

theorem confluentHeunSeries_apply_eq (q α γ δ ε z : ℂ) (n : ℕ) :
    confluentHeunSeries q α γ δ ε n (fun _ ↦ z) = confluentHeunCoeff q α γ δ ε n * z ^ n := by
  rw [confluentHeunSeries_def, ofScalars_apply_eq, smul_eq_mul]

/-- The confluent Heun function $\mathrm{HeunC}(q, \alpha, \gamma, \delta, \epsilon; z)$, defined
as the sum of its Frobenius power series around $z = 0$. -/
def confluentHeunC (q α γ δ ε z : ℂ) : ℂ :=
  (confluentHeunSeries q α γ δ ε).sum z

theorem confluentHeunC_def (q α γ δ ε z : ℂ) :
    confluentHeunC q α γ δ ε z = (confluentHeunSeries q α γ δ ε).sum z := by
  rfl

theorem confluentHeunC_eq_tsum (q α γ δ ε z : ℂ) :
    confluentHeunC q α γ δ ε z = ∑' n : ℕ, confluentHeunCoeff q α γ δ ε n * z ^ n := by
  rw [confluentHeunC_def, FormalMultilinearSeries.sum]
  exact tsum_congr (confluentHeunSeries_apply_eq q α γ δ ε z)

@[simp]
theorem confluentHeunC_zero (q α γ δ ε : ℂ) :
    confluentHeunC q α γ δ ε 0 = 1 := by
  rw [confluentHeunC_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private lemma tendsto_const_div_nat_sq_nhds_zero (c : ℂ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℂ) ^ 2) atTop (𝓝 0) := by
  have hmul := (tendsto_const_div_atTop_nhds_zero_nat c).mul
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))
  simpa using hmul.congr fun n ↦ by rw [div_mul_div_comm, mul_one, sq]

private lemma tendsto_confluentHeun_ratio_one (q γ δ ε : ℂ) :
    Tendsto (fun n : ℕ ↦
      (((n : ℂ) + 1) * ((n : ℂ) + γ + δ - ε) - q) /
        (((n : ℂ) + 2) * ((n : ℂ) + 1 + γ))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦
      ((1 + 1 / (n : ℂ)) * (1 + (γ + δ - ε) / (n : ℂ)) - q / (n : ℂ) ^ 2) /
        ((1 + 2 / (n : ℂ)) * (1 + (1 + γ) / (n : ℂ)))) atTop
      (𝓝 (((1 + 0) * (1 + 0) - 0) / ((1 + 0) * (1 + 0)))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · refine ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)).mul
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (γ + δ - ε)))).sub
        (tendsto_const_div_nat_sq_nhds_zero q)
    · refine (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)).mul
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 + γ)))
  rw [show (((1 + (0 : ℂ)) * (1 + 0) - 0) / ((1 + 0) * (1 + 0))) = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring

private lemma tendsto_confluentHeun_ratio_two (α γ ε : ℂ) :
    Tendsto (fun n : ℕ ↦
      (ε * (n : ℂ) + α) / (((n : ℂ) + 2) * ((n : ℂ) + 1 + γ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (ε / (n : ℂ) + α / (n : ℂ) ^ 2) /
        ((1 + 2 / (n : ℂ)) * (1 + (1 + γ) / (n : ℂ)))) atTop
      (𝓝 ((0 + 0) / ((1 + 0) * (1 + 0)))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact (tendsto_const_div_atTop_nhds_zero_nat ε).add
        (tendsto_const_div_nat_sq_nhds_zero α)
    · refine (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)).mul
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 + γ)))
  rw [show ((0 + (0 : ℂ)) / ((1 + 0) * (1 + 0))) = 0 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring

/-- For every `r : ℝ≥0` with `r < 1` and `∀ n : ℕ, (n : ℂ) + γ ≠ 0`, the scaled Frobenius
coefficients `‖confluentHeunCoeff q α γ δ ε n‖ * (r : ℝ) ^ n` are uniformly bounded. -/
theorem exists_bound_norm_confluentHeunCoeff_mul_pow
    (q α γ δ ε : ℂ) (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) {r : ℝ≥0} (hr : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖confluentHeunCoeff q α γ δ ε n‖ * (r : ℝ) ^ n ≤ C := by
  let A : ℕ → ℂ := fun n ↦
    (((n : ℂ) + 1) * ((n : ℂ) + γ + δ - ε) - q) / (((n : ℂ) + 2) * ((n : ℂ) + 1 + γ))
  let B : ℕ → ℂ := fun n ↦ (ε * (n : ℂ) + α) / (((n : ℂ) + 2) * ((n : ℂ) + 1 + γ))
  have h1 : Tendsto (fun n : ℕ ↦ ‖A n‖ * (r : ℝ)) atTop (𝓝 (‖(1 : ℂ)‖ * (r : ℝ))) :=
    (tendsto_confluentHeun_ratio_one q γ δ ε).norm.mul tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ ‖B n‖ * (r : ℝ) ^ 2) atTop (𝓝 (‖(0 : ℂ)‖ * (r : ℝ) ^ 2)) :=
    (tendsto_confluentHeun_ratio_two α γ ε).norm.mul tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ ↦ ‖A n‖ * (r : ℝ) + ‖B n‖ * (r : ℝ) ^ 2)
      atTop (𝓝 (r : ℝ)) := by
    simpa [norm_one, norm_zero] using h1.add h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (by exact_mod_cast hr)))
  let C : ℝ := 1 + ∑ k ∈ Finset.range (N + 2), ‖confluentHeunCoeff q α γ δ ε k‖ * (r : ℝ) ^ k
  have hsum_nn :
      0 ≤ ∑ k ∈ Finset.range (N + 2), ‖confluentHeunCoeff q α γ δ ε k‖ * (r : ℝ) ^ k :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, by linarith, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N + 2
    · have hle := Finset.single_le_sum (f := fun k ↦ ‖confluentHeunCoeff q α γ δ ε k‖ *
          (r : ℝ) ^ k) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hn)
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hmN : N ≤ m := by omega
      have hγm : (m : ℂ) + 1 + γ ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hγ (m + 1)
      have hm20 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hrec : confluentHeunCoeff q α γ δ ε (m + 2) =
          A m * confluentHeunCoeff q α γ δ ε (m + 1) +
            B m * confluentHeunCoeff q α γ δ ε m := by
        have hsucc := confluentHeunCoeff_succ_succ q α γ δ ε hγm
        dsimp [A, B]
        field_simp [hm20, hγm]
        linear_combination hsucc
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hbound : ‖A m‖ * (r : ℝ) + ‖B m‖ * (r : ℝ) ^ 2 ≤ 1 := (hN m hmN).le
      calc
        ‖confluentHeunCoeff q α γ δ ε (m + 2)‖ * (r : ℝ) ^ (m + 2)
            ≤ (‖A m‖ * ‖confluentHeunCoeff q α γ δ ε (m + 1)‖ +
                ‖B m‖ * ‖confluentHeunCoeff q α γ δ ε m‖) * (r : ℝ) ^ (m + 2) := by
              gcongr; rw [hrec]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ = (‖A m‖ * (r : ℝ)) * (‖confluentHeunCoeff q α γ δ ε (m + 1)‖ * (r : ℝ) ^ (m + 1)) +
              (‖B m‖ * (r : ℝ) ^ 2) * (‖confluentHeunCoeff q α γ δ ε m‖ * (r : ℝ) ^ m) := by ring
        _ ≤ (‖A m‖ * (r : ℝ)) * C + (‖B m‖ * (r : ℝ) ^ 2) * C := by gcongr
        _ = (‖A m‖ * (r : ℝ) + ‖B m‖ * (r : ℝ) ^ 2) * C := by ring
        _ ≤ 1 * C := by gcongr
        _ = C := one_mul C

/-- The Frobenius power series of `confluentHeunC` has radius of convergence at least `1` when
`∀ n : ℕ, (n : ℂ) + γ ≠ 0`. -/
theorem one_le_confluentHeunSeries_radius (q α γ δ ε : ℂ)
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    (1 : ℝ≥0∞) ≤ (confluentHeunSeries q α γ δ ε).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr' : r < 1 := by exact_mod_cast hr
  obtain ⟨C, -, hC⟩ := exists_bound_norm_confluentHeunCoeff_mul_pow q α γ δ ε hγ hr'
  refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
  rw [confluentHeunSeries_def, ofScalars_norm]
  exact hC n

theorem hasFPowerSeriesOnBall_confluentHeunC (q α γ δ ε : ℂ)
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    HasFPowerSeriesOnBall (confluentHeunC q α γ δ ε) (confluentHeunSeries q α γ δ ε) 0 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ (confluentHeunSeries q α γ δ ε).radius :=
    one_le_confluentHeunSeries_radius q α γ δ ε hγ
  have hpos : 0 < (confluentHeunSeries q α γ δ ε).radius := lt_of_lt_of_le zero_lt_one h1
  have hps := (confluentHeunSeries q α γ δ ε).hasFPowerSeriesOnBall hpos
  change HasFPowerSeriesOnBall (confluentHeunC q α γ δ ε) (confluentHeunSeries q α γ δ ε) 0 1
  exact hps.mono zero_lt_one h1

theorem analyticOnNhd_confluentHeunC (q α γ δ ε : ℂ)
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    AnalyticOnNhd ℂ (confluentHeunC q α γ δ ε) (Metric.ball 0 1) := by
  intro z hz
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist]
    exact ENNReal.ofReal_lt_one.mpr (by simpa [Metric.mem_ball] using hz)
  exact (hasFPowerSeriesOnBall_confluentHeunC q α γ δ ε hγ).analyticAt_of_mem hz'

theorem differentiableOn_confluentHeunC (q α γ δ ε : ℂ)
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    DifferentiableOn ℂ (confluentHeunC q α γ δ ε) (Metric.ball 0 1) :=
  (analyticOnNhd_confluentHeunC q α γ δ ε hγ).differentiableOn

theorem hasDerivAt_confluentHeunC_zero (q α γ δ ε : ℂ)
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    HasDerivAt (confluentHeunC q α γ δ ε) (-q / γ) 0 := by
  have h := (hasFPowerSeriesOnBall_confluentHeunC q α γ δ ε hγ).hasFPowerSeriesAt.hasDerivAt
  simpa [confluentHeunSeries_def] using h

theorem hasSum_confluentHeunC {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ confluentHeunCoeff q α γ δ ε n * z ^ n)
      (confluentHeunC q α γ δ ε z) := by
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist]
    exact ENNReal.ofReal_lt_one.mpr (by simpa [Metric.mem_ball] using hz)
  have h := (hasFPowerSeriesOnBall_confluentHeunC q α γ δ ε hγ).hasSum hz'
  simpa [confluentHeunSeries_def, mul_comm] using h

theorem hasSum_deriv_confluentHeunC {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * confluentHeunCoeff q α γ δ ε (n + 1) * z ^ n)
      (deriv (confluentHeunC q α γ δ ε) z) := by
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hzR : ‖z‖ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hRpos : 0 < R := (norm_nonneg z).trans_lt hzR
  let rR : ℝ≥0 := ⟨R, hRpos.le⟩
  have hrR_lt : (rR : ℝ≥0∞) < (confluentHeunSeries q α γ δ ε).radius :=
    lt_of_lt_of_le (by exact_mod_cast hR1) (one_le_confluentHeunSeries_radius q α γ δ ε hγ)
  have hsum_u : Summable (fun n : ℕ ↦ ‖confluentHeunCoeff q α γ δ ε n‖ * R ^ n) := by
    have hs := (confluentHeunSeries q α γ δ ε).summable_norm_mul_pow hrR_lt
    simpa [confluentHeunSeries_def, ofScalars_norm, show (rR : ℝ) = R from rfl] using hs
  have hfun : confluentHeunC q α γ δ ε =
      fun w ↦ ∑' n : ℕ, confluentHeunCoeff q α γ δ ε n * w ^ n :=
    funext (confluentHeunC_eq_tsum q α γ δ ε)
  have hd := Complex.hasSum_deriv_of_summable_norm hsum_u
    (F := fun n w ↦ confluentHeunCoeff q α γ δ ε n * w ^ n) (U := Metric.ball 0 R)
    (fun n ↦ ((differentiable_pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n w hw ↦ by
      have hwR : ‖w‖ ≤ R := (by simpa [Metric.mem_ball] using hw : ‖w‖ < R).le
      rw [norm_mul, norm_pow]; gcongr)
    (z := z) (by simpa [Metric.mem_ball] using hzR)
  rw [hfun]
  convert (hasSum_nat_add_iff' 1).mpr hd using 1
  · ext n
    simp only [deriv_const_mul_field', deriv_pow_field, add_tsub_cancel_right]
    push_cast
    ring
  · simp

theorem deriv_confluentHeunC_eq_tsum {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (confluentHeunC q α γ δ ε) z =
      ∑' n : ℕ, ((n : ℂ) + 1) * confluentHeunCoeff q α γ δ ε (n + 1) * z ^ n :=
  (hasSum_deriv_confluentHeunC hγ hz).tsum_eq.symm

theorem hasDerivAt_confluentHeunC {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (confluentHeunC q α γ δ ε)
      (∑' n : ℕ, ((n : ℂ) + 1) * confluentHeunCoeff q α γ δ ε (n + 1) * z ^ n) z := by
  rw [← deriv_confluentHeunC_eq_tsum hγ hz]
  exact ((analyticOnNhd_confluentHeunC q α γ δ ε hγ z hz).differentiableAt).hasDerivAt

theorem hasSum_deriv_deriv_confluentHeunC {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦ ((n : ℂ) + 2) * ((n : ℂ) + 1) * confluentHeunCoeff q α γ δ ε (n + 2) * z ^ n)
      (deriv (deriv (confluentHeunC q α γ δ ε)) z) := by
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  let R : ℝ := (‖z‖ + 1) / 2
  let R' : ℝ := (R + 1) / 2
  have hzR : ‖z‖ < R := by dsimp [R]; linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by rwa [Metric.mem_ball, dist_zero_right]
  have hRR' : R < R' := by dsimp [R, R']; linarith
  have hR'1 : R' < 1 := by dsimp [R, R']; linarith
  have hRpos : 0 < R := (norm_nonneg z).trans_lt hzR
  have hR'pos : 0 < R' := hRpos.trans hRR'
  obtain ⟨C, hCpos, hC⟩ := exists_bound_norm_confluentHeunCoeff_mul_pow q α γ δ ε hγ
    (r := ⟨R', hR'pos.le⟩) (by exact_mod_cast hR'1)
  let ρ : ℝ := R / R'
  have hρ_nn : 0 ≤ ρ := div_nonneg hRpos.le hR'pos.le
  have hρ_lt : ρ < 1 := (div_lt_one hR'pos).mpr hRR'
  have hρ_norm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ_nn]
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hρ_norm
  have hs0 : Summable (fun n : ℕ ↦ ρ ^ n) := summable_geometric_of_lt_one hρ_nn hρ_lt
  have hsum_u : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * (C / R') * ρ ^ n) :=
    ((hs1.add hs0).mul_left (C / R')).congr fun n ↦ by ring
  let F : ℕ → ℂ → ℂ := fun n w ↦
    ((n : ℂ) + 1) * confluentHeunCoeff q α γ δ ε (n + 1) * w ^ n
  have hd := Complex.hasSum_deriv_of_summable_norm hsum_u (F := F) (U := Metric.ball 0 R)
    (fun n ↦ (differentiable_const _ |>.mul (differentiable_pow n)).differentiableOn)
    Metric.isOpen_ball
    (fun n w hw ↦ by
      have hwR : ‖w‖ ≤ R := (by simpa [Metric.mem_ball] using hw : ‖w‖ < R).le
      have hcn : ‖confluentHeunCoeff q α γ δ ε (n + 1)‖ ≤ C / R' ^ (n + 1) :=
        (le_div_iff₀ (pow_pos hR'pos (n + 1))).mpr (hC (n + 1))
      have hn1_norm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
      have hcalc : ((n : ℝ) + 1) * (C / R' ^ (n + 1)) * R ^ n =
          ((n : ℝ) + 1) * (C / R') * ρ ^ n := by
        dsimp only [ρ]
        rw [pow_succ', div_mul_eq_div_div, div_pow R R' n]
        ring
      calc
        ‖F n w‖ = ((n : ℝ) + 1) * ‖confluentHeunCoeff q α γ δ ε (n + 1)‖ * ‖w‖ ^ n := by
          simp only [F, norm_mul, norm_pow, hn1_norm]
        _ ≤ ((n : ℝ) + 1) * (C / R' ^ (n + 1)) * R ^ n := by gcongr
        _ = ((n : ℝ) + 1) * (C / R') * ρ ^ n := hcalc)
    (z := z) hz_ball
  have hev : deriv (confluentHeunC q α γ δ ε) =ᶠ[𝓝 z] fun w ↦ ∑' n : ℕ, F n w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by
      have hwR : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
      simpa [Metric.mem_ball] using hwR.trans (hRR'.trans hR'1)
    exact deriv_confluentHeunC_eq_tsum hγ hw1
  rw [hev.deriv_eq]
  convert (hasSum_nat_add_iff' 1).mpr hd using 1
  · ext n
    simp only [F, deriv_const_mul_field', deriv_pow_field, add_tsub_cancel_right]
    push_cast
    ring
  · simp [F]

theorem deriv_deriv_confluentHeunC_eq_tsum {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv (confluentHeunC q α γ δ ε)) z =
      ∑' n : ℕ,
        ((n : ℂ) + 2) * ((n : ℂ) + 1) * confluentHeunCoeff q α γ δ ε (n + 2) * z ^ n :=
  (hasSum_deriv_deriv_confluentHeunC hγ hz).tsum_eq.symm

theorem hasDerivAt_deriv_confluentHeunC {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (deriv (confluentHeunC q α γ δ ε))
      (∑' n : ℕ,
        ((n : ℂ) + 2) * ((n : ℂ) + 1) * confluentHeunCoeff q α γ δ ε (n + 2) * z ^ n) z := by
  rw [← deriv_deriv_confluentHeunC_eq_tsum hγ hz]
  have han : AnalyticAt ℂ (deriv (confluentHeunC q α γ δ ε)) z :=
    ((analyticOnNhd_confluentHeunC q α γ δ ε hγ).deriv_of_isOpen Metric.isOpen_ball) z hz
  exact han.differentiableAt.hasDerivAt

end SeriesAndConvergence

/-! ### Confluent Heun Differential Equation -/

section DifferentialEquation

/-- On the open unit disk `Metric.ball 0 1`, whenever `∀ n : ℕ, (n : ℂ) + γ ≠ 0`,
`confluentHeunC q α γ δ ε` satisfies the canonical confluent Heun ODE in polynomial form. -/
theorem confluentHeunC_poly_ode {q α γ δ ε z : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * (z - 1) * deriv (deriv (confluentHeunC q α γ δ ε)) z +
      (γ * (z - 1) + δ * z + ε * z * (z - 1)) * deriv (confluentHeunC q α γ δ ε) z +
      (α * z - q) * confluentHeunC q α γ δ ε z = 0 := by
  set c := confluentHeunCoeff q α γ δ ε
  set w := confluentHeunC q α γ δ ε
  have h0 : HasSum (fun n : ℕ ↦ c n * z ^ n) (w z) := hasSum_confluentHeunC hγ hz
  have h1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * c (n + 1) * z ^ n) (deriv w z) :=
    hasSum_deriv_confluentHeunC hγ hz
  have h2 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 2) * ((n : ℂ) + 1) * c (n + 2) * z ^ n)
      (deriv (deriv w) z) := hasSum_deriv_deriv_confluentHeunC hγ hz
  have s1 : HasSum (fun m : ℕ ↦ ((m : ℂ) + 1) * (m : ℂ) * c (m + 1) * z ^ (m + 1))
      (z ^ 2 * deriv (deriv w) z) := by
    have hmul : HasSum
        (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) + 1) * ((n + 1 : ℕ) : ℂ) * c (n + 1 + 1) *
          z ^ (n + 1 + 1)) (z ^ 2 * deriv (deriv w) z) := by
      refine (h2.mul_left (z ^ 2)).congr_fun fun n ↦ ?_
      rw [pow_add]; push_cast; ring
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa using hmul
  have s2 : HasSum (fun m : ℕ ↦ -(((m : ℂ) + 2) * ((m : ℂ) + 1) * c (m + 2)) * z ^ (m + 1))
      (-z * deriv (deriv w) z) :=
    (h2.mul_left (-z)).congr_fun fun m ↦ by rw [pow_succ]; ring
  have s3 : HasSum (fun m : ℕ ↦ -γ * ((m : ℂ) + 2) * c (m + 2) * z ^ (m + 1))
      (-γ * deriv w z - (-γ * c 1)) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr (h1.mul_left (-γ))
    simpa [Finset.sum_range_one] using hshift.congr_fun fun m ↦ by
      rw [pow_succ]; push_cast; ring
  have s4 : HasSum (fun m : ℕ ↦ (γ + δ - ε) * (((m : ℂ) + 1) * c (m + 1)) * z ^ (m + 1))
      ((γ + δ - ε) * z * deriv w z) :=
    (h1.mul_left ((γ + δ - ε) * z)).congr_fun fun m ↦ by rw [pow_succ]; ring
  have s5 : HasSum (fun m : ℕ ↦ ε * (m : ℂ) * c m * z ^ (m + 1)) (ε * z ^ 2 * deriv w z) := by
    have hmul : HasSum
        (fun n : ℕ ↦ ε * ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ (n + 1 + 1))
        (ε * z ^ 2 * deriv w z) := by
      refine (h1.mul_left (ε * z ^ 2)).congr_fun fun n ↦ ?_
      rw [pow_add]; push_cast; ring
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa using hmul
  have s6 : HasSum (fun m : ℕ ↦ -q * c (m + 1) * z ^ (m + 1)) (-q * w z - (-q * c 0)) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr (h0.mul_left (-q))
    simpa [Finset.sum_range_one] using hshift.congr_fun fun m ↦ by rw [pow_succ]; ring
  have s7 : HasSum (fun m : ℕ ↦ α * c m * z ^ (m + 1)) (α * z * w z) :=
    (h0.mul_left (α * z)).congr_fun fun m ↦ by rw [pow_succ]; ring
  have hsum_all := (((((s1.add s2).add s3).add s4).add s5).add s6).add s7
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ))
      (z ^ 2 * deriv (deriv w) z + -z * deriv (deriv w) z + (-γ * deriv w z - (-γ * c 1)) +
        (γ + δ - ε) * z * deriv w z + ε * z ^ 2 * deriv w z +
        (-q * w z - (-q * c 0)) + α * z * w z) := by
    refine hsum_all.congr_fun fun m ↦ ?_
    have hγm : (m : ℂ) + 1 + γ ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hγ (m + 1)
    have hrec := confluentHeunCoeff_succ_succ q α γ δ ε hγm
    have hterm :
        ((m : ℂ) + 1) * (m : ℂ) * c (m + 1) + -(((m : ℂ) + 2) * ((m : ℂ) + 1) * c (m + 2)) +
          -γ * ((m : ℂ) + 2) * c (m + 2) + (γ + δ - ε) * (((m : ℂ) + 1) * c (m + 1)) +
          ε * (m : ℂ) * c m + -q * c (m + 1) + α * c m = 0 := by
      linear_combination -hrec
    symm
    calc
      ((m : ℂ) + 1) * (m : ℂ) * c (m + 1) * z ^ (m + 1) +
            -(((m : ℂ) + 2) * ((m : ℂ) + 1) * c (m + 2)) * z ^ (m + 1) +
            -γ * ((m : ℂ) + 2) * c (m + 2) * z ^ (m + 1) +
            (γ + δ - ε) * (((m : ℂ) + 1) * c (m + 1)) * z ^ (m + 1) +
            ε * (m : ℂ) * c m * z ^ (m + 1) + -q * c (m + 1) * z ^ (m + 1) +
            α * c m * z ^ (m + 1)
          = (((m : ℂ) + 1) * (m : ℂ) * c (m + 1) +
              -(((m : ℂ) + 2) * ((m : ℂ) + 1) * c (m + 2)) + -γ * ((m : ℂ) + 2) * c (m + 2) +
              (γ + δ - ε) * (((m : ℂ) + 1) * c (m + 1)) +
              ε * (m : ℂ) * c m + -q * c (m + 1) + α * c m) * z ^ (m + 1) := by ring
      _ = 0 := by rw [hterm, zero_mul]
  have hsum_eq := hzero.unique hasSum_zero
  have hγ0 : γ ≠ 0 := by simpa using hγ 0
  have hinit := gamma_mul_confluentHeunCoeff_one_add q α γ δ ε hγ0
  linear_combination hsum_eq - hinit

/-- `fun z ↦ confluentHeunC q (-α * β) γ δ (-β) z` solves the confluent Heun ODE
`ODE.IsConfluentHeunODESolOn α β γ δ (-q)` on `Metric.ball 0 1` whenever
`∀ n : ℕ, (n : ℂ) + γ ≠ 0`. -/
theorem isConfluentHeunODESolOn_confluentHeunC {q α β γ δ : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    ODE.IsConfluentHeunODESolOn α β γ δ (-q)
      (confluentHeunC q (-α * β) γ δ (-β)) (Metric.ball 0 1) := by
  intro z hz
  set w := confluentHeunC q (-α * β) γ δ (-β)
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (by simp [h])
  refine ⟨(hasDerivAt_confluentHeunC hγ hz.1).differentiableAt,
    (hasDerivAt_deriv_confluentHeunC hγ hz.1).differentiableAt, ?_⟩
  have hode := confluentHeunC_poly_ode (q := q) (α := -α * β) (γ := γ) (δ := δ) (ε := -β)
    hγ hz.1
  change z * (z - 1) * deriv (deriv w) z +
    (γ * (z - 1) + δ * z + -β * z * (z - 1)) * deriv w z + (-α * β * z - q) * w z = 0 at hode
  have hnz : z * (z - 1) ≠ 0 := mul_ne_zero hz0 hz1
  refine (mul_eq_zero.mp ?_).resolve_left hnz
  change z * (z - 1) * (1 * deriv (deriv w) z + (γ / z + δ / (z - 1) - β) * deriv w z +
    ((-α * β * z + -q) / (z * (z - 1))) * w z) = 0
  field_simp [hz0, hz1]
  linear_combination hode

/-- `confluentHeunC q α γ δ 0` solves the reduced confluent Heun ODE
`ODE.IsReducedConfluentHeunODESolOn γ δ α (-q)` on `Metric.ball 0 1` whenever
`∀ n : ℕ, (n : ℂ) + γ ≠ 0`. -/
theorem isReducedConfluentHeunODESolOn_confluentHeunC {q α γ δ : ℂ}
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    ODE.IsReducedConfluentHeunODESolOn γ δ α (-q)
      (confluentHeunC q α γ δ 0) (Metric.ball 0 1) := by
  intro z hz
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (by simp [h])
  refine ⟨(hasDerivAt_confluentHeunC hγ hz.1).differentiableAt,
    (hasDerivAt_deriv_confluentHeunC hγ hz.1).differentiableAt, ?_⟩
  have hode := confluentHeunC_poly_ode (q := q) (α := α) (γ := γ) (δ := δ) (ε := 0) hγ hz.1
  have hnz : z * (z - 1) ≠ 0 := mul_ne_zero hz0 hz1
  refine (mul_eq_zero.mp ?_).resolve_left hnz
  field_simp [hz0, hz1]
  linear_combination hode

end DifferentialEquation

/-! ### Normal-Form Power Gauge Transformation -/

section NormalForm

/-- Solution predicate for the confluent Heun equation in normal (Schrödinger) form:
$$Y''(z) + \left(\frac{\alpha}{z} + \frac{\beta}{z - 1} + \frac{\gamma}{z^2}
  + \frac{\delta}{(z - 1)^2}\right) Y(z) = 0$$
on $S \setminus \{0, 1\}$. -/
def IsHeunNormalFormSolOn (α β γ δ : ℂ) (Y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
    (fun z ↦ α / z + β / (z - 1) + γ / z ^ 2 + δ / (z - 1) ^ 2) Y (S \ {0, 1})

theorem isHeunNormalFormSolOn_def (α β γ δ : ℂ) (Y : ℂ → ℂ) (S : Set ℂ) :
    IsHeunNormalFormSolOn α β γ δ Y S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
        (fun z ↦ α / z + β / (z - 1) + γ / z ^ 2 + δ / (z - 1) ^ 2) Y (S \ {0, 1}) := by
  rfl

theorem isHeunNormalFormSolOn_iff (α β γ δ : ℂ) (Y : ℂ → ℂ) (S : Set ℂ) :
    IsHeunNormalFormSolOn α β γ δ Y S ↔
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
        (fun z ↦ α / z + β / (z - 1) + γ / z ^ 2 + δ / (z - 1) ^ 2) Y (S \ {0, 1}) :=
  Iff.rfl

theorem IsHeunNormalFormSolOn.mono {α β γ δ : ℂ} {Y : ℂ → ℂ} {S T : Set ℂ}
    (hY : IsHeunNormalFormSolOn α β γ δ Y T) (hST : S ⊆ T) :
    IsHeunNormalFormSolOn α β γ δ Y S :=
  ODE.IsSecondOrderLinearODESolOn.mono hY (Set.sdiff_subset_sdiff_left hST)

theorem IsHeunNormalFormSolOn.congr {α β γ δ : ℂ} {Y₁ Y₂ : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hY : IsHeunNormalFormSolOn α β γ δ Y₁ S) (heq : Set.EqOn Y₁ Y₂ S) :
    IsHeunNormalFormSolOn α β γ δ Y₂ S :=
  ODE.IsSecondOrderLinearODESolOn.congr
    (hS.sdiff ({0, 1} : Set ℂ).toFinite.isClosed) hY (heq.mono Set.sdiff_subset)

theorem IsHeunNormalFormSolOn.zero (α β γ δ : ℂ) (S : Set ℂ) :
    IsHeunNormalFormSolOn α β γ δ 0 S :=
  ODE.IsSecondOrderLinearODESolOn.zero _ _ _ _

theorem IsHeunNormalFormSolOn.add {α β γ δ : ℂ} {Y₁ Y₂ : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (h₁ : IsHeunNormalFormSolOn α β γ δ Y₁ S)
    (h₂ : IsHeunNormalFormSolOn α β γ δ Y₂ S) :
    IsHeunNormalFormSolOn α β γ δ (Y₁ + Y₂) S :=
  ODE.IsSecondOrderLinearODESolOn.add (hS.sdiff ({0, 1} : Set ℂ).toFinite.isClosed) h₁ h₂

theorem IsHeunNormalFormSolOn.neg {α β γ δ : ℂ} {Y : ℂ → ℂ} {S : Set ℂ}
    (hY : IsHeunNormalFormSolOn α β γ δ Y S) :
    IsHeunNormalFormSolOn α β γ δ (-Y) S :=
  ODE.IsSecondOrderLinearODESolOn.neg hY

theorem IsHeunNormalFormSolOn.sub {α β γ δ : ℂ} {Y₁ Y₂ : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (h₁ : IsHeunNormalFormSolOn α β γ δ Y₁ S)
    (h₂ : IsHeunNormalFormSolOn α β γ δ Y₂ S) :
    IsHeunNormalFormSolOn α β γ δ (Y₁ - Y₂) S :=
  ODE.IsSecondOrderLinearODESolOn.sub (hS.sdiff ({0, 1} : Set ℂ).toFinite.isClosed) h₁ h₂

theorem IsHeunNormalFormSolOn.smul {α β γ δ : ℂ} {Y : ℂ → ℂ} {S : Set ℂ}
    (hY : IsHeunNormalFormSolOn α β γ δ Y S) (c : ℂ) :
    IsHeunNormalFormSolOn α β γ δ (c • Y) S :=
  ODE.IsSecondOrderLinearODESolOn.smul hY c

private lemma isSecondOrderLinearODESolOn_mul_logDeriv_gauge
    {S : Set ℂ} (hS : IsOpen S) (h0 : (0 : ℂ) ∉ S) (h1 : (1 : ℂ) ∉ S)
    {a b : ℂ} {M : ℂ → ℂ}
    (hM : ∀ z ∈ S, HasDerivAt M ((a / z + b / (z - 1)) * M z) z)
    {p₁ p₀ q₁ q₀ : ℂ → ℂ}
    (hp₁ : ∀ z ∈ S, q₁ z = p₁ z + 2 * (a / z + b / (z - 1)))
    (hp₀ : ∀ z ∈ S,
      q₀ z = p₀ z + p₁ z * (a / z + b / (z - 1)) +
        (-a / z ^ 2 - b / (z - 1) ^ 2) + (a / z + b / (z - 1)) ^ 2)
    {f : ℂ → ℂ} (hf : ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) q₁ q₀ f (S \ {0, 1})) :
    ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) p₁ p₀ (fun z ↦ M z * f z) (S \ {0, 1}) := by
  let P : ℂ → ℂ := fun t ↦ a / t + b / (t - 1)
  intro z hz
  have hzS : z ∈ S := hz.1
  have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hzS)
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1 (h ▸ hzS)
  obtain ⟨hf1, hf2, hfeq⟩ := hf z hz
  have hMz := hM z hzS
  have hmul : HasDerivAt (fun t ↦ M t * f t)
      (P z * M z * f z + M z * deriv f z) z := hMz.mul hf1.hasDerivAt
  have hev : (fun t ↦ M t * (P t * f t + deriv f t)) =ᶠ[𝓝 z] deriv (fun t ↦ M t * f t) := by
    filter_upwards [hS.mem_nhds hzS] with t ht
    have ht_diff : DifferentiableAt ℂ f t :=
      (hf t ⟨ht, fun hm ↦ by rcases hm with rfl | rfl <;> contradiction⟩).1
    have hd : deriv (fun u ↦ M u * f u) t = (a / t + b / (t - 1)) * M t * f t + M t * deriv f t :=
      ((hM t ht).mul ht_diff.hasDerivAt).deriv
    rw [hd]
    dsimp only [P]
    ring
  have hdP : HasDerivAt P (-a / z ^ 2 - b / (z - 1) ^ 2) z := by
    have ha : HasDerivAt (fun t : ℂ ↦ a / t) (-a / z ^ 2) z :=
      ((hasDerivAt_const z a).div (hasDerivAt_id' z) hz0).congr_deriv (by ring)
    have hb : HasDerivAt (fun t : ℂ ↦ b / (t - 1)) (-b / (z - 1) ^ 2) z :=
      ((hasDerivAt_const z b).div ((hasDerivAt_id' z).sub_const 1) hz1).congr_deriv (by ring)
    exact (ha.add hb).congr_deriv (by ring)
  have hinner : HasDerivAt (fun t ↦ P t * f t + deriv f t)
      ((-a / z ^ 2 - b / (z - 1) ^ 2) * f z + P z * deriv f z + deriv (deriv f) z) z :=
    (hdP.mul hf1.hasDerivAt).add hf2.hasDerivAt
  have hd2 : HasDerivAt (fun t ↦ M t * (P t * f t + deriv f t))
      (P z * M z * (P z * f z + deriv f z) +
        M z * ((-a / z ^ 2 - b / (z - 1) ^ 2) * f z + P z * deriv f z + deriv (deriv f) z)) z :=
    hMz.mul hinner
  have hd2' : HasDerivAt (deriv (fun t ↦ M t * f t))
      (M z * (deriv (deriv f) z + 2 * P z * deriv f z +
        ((-a / z ^ 2 - b / (z - 1) ^ 2) + P z ^ 2) * f z)) z := by
    refine (hd2.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    ring
  refine ⟨hmul.differentiableAt, hd2'.differentiableAt, ?_⟩
  rw [hmul.deriv, hd2'.deriv]
  dsimp only at hfeq ⊢
  rw [hp₁ z hzS, hp₀ z hzS] at hfeq
  dsimp only [P] at hfeq ⊢
  linear_combination M z * hfeq

private lemma isHeunNormalFormSolOn_iff_of_logDeriv
    {α β γ δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 - 4 * γ) (hs₂ : s₂ ^ 2 = 1 - 4 * δ)
    {w A : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (h0 : (0 : ℂ) ∉ S) (h1 : (1 : ℂ) ∉ S)
    (hA : ∀ z ∈ S, A z ≠ 0 ∧
      HasDerivAt A ((((1 + s₁) / 2) / z + ((1 + s₂) / 2) / (z - 1)) * A z) z) :
    ODE.IsReducedConfluentHeunODESolOn (1 + s₁) (1 + s₂) (α + β)
        (-(α - (1 + s₁) * (1 + s₂) / 2)) w S ↔
      IsHeunNormalFormSolOn α β γ δ (fun z ↦ A z * w z) S := by
  let a : ℂ := (1 + s₁) / 2
  let b : ℂ := (1 + s₂) / 2
  have ha_sq : a * (a - 1) = -γ := by dsimp [a]; linear_combination (1 / 4 : ℂ) * hs₁
  have hb_sq : b * (b - 1) = -δ := by dsimp [b]; linear_combination (1 / 4 : ℂ) * hs₂
  have hq0_eq : ∀ z ∈ S,
      ((α + β) * z + -(α - (1 + s₁) * (1 + s₂) / 2)) / (z * (z - 1)) =
        (α / z + β / (z - 1) + γ / z ^ 2 + δ / (z - 1) ^ 2) +
          0 * (a / z + b / (z - 1)) + (-a / z ^ 2 - b / (z - 1) ^ 2) +
          (a / z + b / (z - 1)) ^ 2 := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1 (h ▸ hz)
    have hrhs :
        (α / z + β / (z - 1) + γ / z ^ 2 + δ / (z - 1) ^ 2) +
          0 * (a / z + b / (z - 1)) + (-a / z ^ 2 - b / (z - 1) ^ 2) +
          (a / z + b / (z - 1)) ^ 2 =
        (α / z + β / (z - 1) + (γ + a * (a - 1)) / z ^ 2 +
          (δ + b * (b - 1)) / (z - 1) ^ 2 + 2 * a * b / (z * (z - 1))) := by
      field_simp [hz0, hz1]
      ring
    rw [hrhs, ha_sq, hb_sq, add_neg_cancel, add_neg_cancel, zero_div, zero_div]
    dsimp [a, b]
    field_simp [hz0, hz1]
    ring
  constructor
  · intro hw
    rw [isHeunNormalFormSolOn_iff]
    exact isSecondOrderLinearODESolOn_mul_logDeriv_gauge hS h0 h1 (fun z hz ↦ (hA z hz).2)
      (fun z _ ↦ by ring) hq0_eq hw
  · intro hY
    rw [isHeunNormalFormSolOn_iff] at hY
    have hAinv : ∀ z ∈ S, HasDerivAt (fun t ↦ (A t)⁻¹)
        ((-a / z + -b / (z - 1)) * (A z)⁻¹) z := by
      intro z hz
      obtain ⟨hAnz, hAd⟩ := hA z hz
      refine (hAd.inv hAnz).congr_deriv ?_
      dsimp [a, b]
      field_simp [hAnz]
      ring
    have hsol : ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ (1 + s₁) / z + (1 + s₂) / (z - 1))
        (fun z ↦ ((α + β) * z + -(α - (1 + s₁) * (1 + s₂) / 2)) / (z * (z - 1)))
        (fun z ↦ (A z)⁻¹ * (A z * w z)) (S \ {0, 1}) :=
      isSecondOrderLinearODESolOn_mul_logDeriv_gauge hS h0 h1 hAinv
        (fun z _ ↦ by dsimp [a, b]; ring)
        (fun z hz ↦ by
          have hq := hq0_eq z hz
          have hadd : (1 + s₁) / z + (1 + s₂) / (z - 1) = 2 * (a / z + b / (z - 1)) := by
            dsimp [a, b]; ring
          rw [hq, hadd]
          ring)
        hY
    refine ODE.IsSecondOrderLinearODESolOn.congr
      (hS.sdiff ({0, 1} : Set ℂ).toFinite.isClosed) hsol fun z hz ↦ ?_
    have hAnz := (hA z hz.1).1
    rw [← mul_assoc, inv_mul_cancel₀ hAnz, one_mul]

private lemma hasDerivAt_cpow_logDeriv (ρ : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ ↦ t ^ ρ) ((ρ / z) * z ^ ρ) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  refine (Complex.hasStrictDerivAt_cpow_const hz).hasDerivAt.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  field_simp [hz0]

private lemma hasDerivAt_sub_one_cpow_logDeriv (ρ : ℂ) {z : ℂ}
    (hz : z - 1 ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ ↦ (t - 1) ^ ρ) ((ρ / (z - 1)) * (z - 1) ^ ρ) z := by
  have hz1 : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hz
  have hc := ((Complex.hasStrictDerivAt_cpow_const (c := ρ) hz).hasDerivAt).comp z
    ((hasDerivAt_id z).sub_const 1)
  refine hc.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hz1, Complex.cpow_one]
  field_simp [hz1]

private lemma hasDerivAt_one_sub_cpow_logDeriv (ρ : ℂ) {z : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ ↦ (1 - t) ^ ρ) ((ρ / (z - 1)) * (1 - z) ^ ρ) z := by
  have hz1' : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz1 : z - 1 ≠ 0 := fun h ↦ hz1' (by linear_combination -h)
  have hc := ((Complex.hasStrictDerivAt_cpow_const (c := ρ) hz).hasDerivAt).comp z
    ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
  refine hc.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hz1', Complex.cpow_one]
  field_simp [hz1, hz1']
  ring

/-- Complex power gauge equivalence between the reduced confluent Heun equation and the normal-form
confluent Heun equation on open subsets of `{z | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}`
under $Y(z) = z^{(1 + s_1)/2} (z - 1)^{(1 + s_2)/2} w(z)$. -/
theorem isHeunNormalFormSolOn_cpow_gauge_iff
    {α β γ δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 - 4 * γ) (hs₂ : s₂ ^ 2 = 1 - 4 * δ)
    {w : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hSlit : S ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}) :
    ODE.IsReducedConfluentHeunODESolOn (1 + s₁) (1 + s₂) (α + β)
        (-(α - (1 + s₁) * (1 + s₂) / 2)) w S ↔
      IsHeunNormalFormSolOn α β γ δ
        (fun z ↦ z ^ ((1 + s₁) / 2) * (z - 1) ^ ((1 + s₂) / 2) * w z) S := by
  have h0 : (0 : ℂ) ∉ S := fun h ↦ Complex.slitPlane_ne_zero (hSlit h).1 rfl
  have h1 : (1 : ℂ) ∉ S := fun h ↦ by
    have hne := Complex.slitPlane_ne_zero (hSlit h).2
    simp at hne
  refine isHeunNormalFormSolOn_iff_of_logDeriv hs₁ hs₂ hS h0 h1 fun z hz ↦ ?_
  obtain ⟨hz0s, hz1s⟩ := hSlit hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz0s
  have hz1 : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hz1s
  refine ⟨mul_ne_zero ((Complex.cpow_ne_zero_iff).mpr (Or.inl hz0))
      ((Complex.cpow_ne_zero_iff).mpr (Or.inl hz1)), ?_⟩
  have hd := (hasDerivAt_cpow_logDeriv ((1 + s₁) / 2) hz0s).mul
    (hasDerivAt_sub_one_cpow_logDeriv ((1 + s₂) / 2) hz1s)
  exact hd.congr_deriv (by ring)

/-- Sibling `(1 - z)` branch complex power gauge equivalence on open subsets of
`{z | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}` (which contains `(0, 1) ⊂ ℝ`) under
$Y(z) = z^{(1 + s_1)/2} (1 - z)^{(1 + s_2)/2} w(z)$. -/
theorem isHeunNormalFormSolOn_cpow_one_sub_gauge_iff
    {α β γ δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 - 4 * γ) (hs₂ : s₂ ^ 2 = 1 - 4 * δ)
    {w : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hSlit : S ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}) :
    ODE.IsReducedConfluentHeunODESolOn (1 + s₁) (1 + s₂) (α + β)
        (-(α - (1 + s₁) * (1 + s₂) / 2)) w S ↔
      IsHeunNormalFormSolOn α β γ δ
        (fun z ↦ z ^ ((1 + s₁) / 2) * (1 - z) ^ ((1 + s₂) / 2) * w z) S := by
  have h0 : (0 : ℂ) ∉ S := fun h ↦ Complex.slitPlane_ne_zero (hSlit h).1 rfl
  have h1 : (1 : ℂ) ∉ S := fun h ↦ by
    have hne := Complex.slitPlane_ne_zero (hSlit h).2
    simp at hne
  refine isHeunNormalFormSolOn_iff_of_logDeriv hs₁ hs₂ hS h0 h1 fun z hz ↦ ?_
  obtain ⟨hz0s, hz1s⟩ := hSlit hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz0s
  have hz1 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz1s
  refine ⟨mul_ne_zero ((Complex.cpow_ne_zero_iff).mpr (Or.inl hz0))
      ((Complex.cpow_ne_zero_iff).mpr (Or.inl hz1)), ?_⟩
  have hd := (hasDerivAt_cpow_logDeriv ((1 + s₁) / 2) hz0s).mul
    (hasDerivAt_one_sub_cpow_logDeriv ((1 + s₂) / 2) hz1s)
  exact hd.congr_deriv (by ring)

private lemma isOpen_slitPlane_sub_one :
    IsOpen {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))

private lemma isOpen_slitPlane_one_sub :
    IsOpen {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

/-- Every real `x ∈ (0, 1)` belongs to
`Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}`. -/
theorem mem_ball_inter_one_sub_slitPlane_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : ℂ) ∈ Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane} := by
  refine ⟨?_, Complex.ofReal_mem_slitPlane.mpr hx0, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  · rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hx1)

/-- Single Frobenius branch solution of the normal-form confluent Heun ODE on
`Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}`. -/
theorem confluentHeunC_normalForm_branch_sol
    {α β γ δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 - 4 * γ) (hs₂ : s₂ ^ 2 = 1 - 4 * δ)
    (hγ : ∀ n : ℕ, (n : ℂ) + (1 + s₁) ≠ 0) :
    IsHeunNormalFormSolOn α β γ δ
      (fun z ↦ z ^ ((1 + s₁) / 2) * (z - 1) ^ ((1 + s₂) / 2) *
        confluentHeunC (α - (1 + s₁) * (1 + s₂) / 2) (α + β) (1 + s₁) (1 + s₂) 0 z)
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}) := by
  have hS : IsOpen
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}) :=
    Metric.isOpen_ball.inter isOpen_slitPlane_sub_one
  refine (isHeunNormalFormSolOn_cpow_gauge_iff hs₁ hs₂ hS inter_subset_right).mp ?_
  exact (isReducedConfluentHeunODESolOn_confluentHeunC hγ).mono
    (Set.sdiff_subset_sdiff_left inter_subset_left)

/-- Single `(1 - z)`-branch Frobenius solution of the normal-form confluent Heun ODE on
`Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}`. -/
theorem confluentHeunC_normalForm_one_sub_branch_sol
    {α β γ δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 - 4 * γ) (hs₂ : s₂ ^ 2 = 1 - 4 * δ)
    (hγ : ∀ n : ℕ, (n : ℂ) + (1 + s₁) ≠ 0) :
    IsHeunNormalFormSolOn α β γ δ
      (fun z ↦ z ^ ((1 + s₁) / 2) * (1 - z) ^ ((1 + s₂) / 2) *
        confluentHeunC (α - (1 + s₁) * (1 + s₂) / 2) (α + β) (1 + s₁) (1 + s₂) 0 z)
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}) := by
  have hS : IsOpen
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}) :=
    Metric.isOpen_ball.inter isOpen_slitPlane_one_sub
  refine (isHeunNormalFormSolOn_cpow_one_sub_gauge_iff hs₁ hs₂ hS inter_subset_right).mp ?_
  exact (isReducedConfluentHeunODESolOn_confluentHeunC hγ).mono
    (Set.sdiff_subset_sdiff_left inter_subset_left)

/-- Explicit two-branch general solution of the normal-form confluent Heun ODE on
`Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}` whenever
$1 \pm s_1 \notin -\mathbb{N}$. -/
theorem confluentHeunC_normalForm_sol
    {α β γ δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 - 4 * γ) (hs₂ : s₂ ^ 2 = 1 - 4 * δ)
    (hγ₁ : ∀ n : ℕ, (n : ℂ) + (1 + s₁) ≠ 0)
    (hγ₂ : ∀ n : ℕ, (n : ℂ) + (1 - s₁) ≠ 0) (c₁ c₂ : ℂ) :
    IsHeunNormalFormSolOn α β γ δ
      (fun z ↦
        c₁ * (z ^ ((1 + s₁) / 2) * (z - 1) ^ ((1 + s₂) / 2) *
          confluentHeunC (α - (1 + s₁) * (1 + s₂) / 2) (α + β) (1 + s₁) (1 + s₂) 0 z) +
        c₂ * (z ^ ((1 - s₁) / 2) * (z - 1) ^ ((1 + s₂) / 2) *
          confluentHeunC (α - (1 - s₁) * (1 + s₂) / 2) (α + β) (1 - s₁) (1 + s₂) 0 z))
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}) := by
  have hS : IsOpen
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}) :=
    Metric.isOpen_ball.inter isOpen_slitPlane_sub_one
  have hb₁ := (confluentHeunC_normalForm_branch_sol (α := α) (β := β) hs₁ hs₂ hγ₁).smul c₁
  have hs₁_neg : (-s₁) ^ 2 = 1 - 4 * γ := by rw [neg_sq]; exact hs₁
  have hγ₂' : ∀ n : ℕ, (n : ℂ) + (1 + -s₁) ≠ 0 := by simpa [sub_eq_add_neg] using hγ₂
  have hb₂ := (confluentHeunC_normalForm_branch_sol (α := α) (β := β) hs₁_neg hs₂ hγ₂').smul c₂
  refine (hb₁.add hS hb₂).congr hS fun z _ ↦ ?_
  simp [sub_eq_add_neg, smul_eq_mul]

/-- Explicit two-branch `(1 - z)` general solution of the normal-form confluent Heun ODE on
`Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}` (covering
the real interval `(0, 1)`) whenever $1 \pm s_1 \notin -\mathbb{N}$. -/
theorem confluentHeunC_normalForm_one_sub_sol
    {α β γ δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 - 4 * γ) (hs₂ : s₂ ^ 2 = 1 - 4 * δ)
    (hγ₁ : ∀ n : ℕ, (n : ℂ) + (1 + s₁) ≠ 0)
    (hγ₂ : ∀ n : ℕ, (n : ℂ) + (1 - s₁) ≠ 0) (c₁ c₂ : ℂ) :
    IsHeunNormalFormSolOn α β γ δ
      (fun z ↦
        c₁ * (z ^ ((1 + s₁) / 2) * (1 - z) ^ ((1 + s₂) / 2) *
          confluentHeunC (α - (1 + s₁) * (1 + s₂) / 2) (α + β) (1 + s₁) (1 + s₂) 0 z) +
        c₂ * (z ^ ((1 - s₁) / 2) * (1 - z) ^ ((1 + s₂) / 2) *
          confluentHeunC (α - (1 - s₁) * (1 + s₂) / 2) (α + β) (1 - s₁) (1 + s₂) 0 z))
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}) := by
  have hS : IsOpen
      (Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}) :=
    Metric.isOpen_ball.inter isOpen_slitPlane_one_sub
  have hb₁ :=
    (confluentHeunC_normalForm_one_sub_branch_sol (α := α) (β := β) hs₁ hs₂ hγ₁).smul c₁
  have hs₁_neg : (-s₁) ^ 2 = 1 - 4 * γ := by rw [neg_sq]; exact hs₁
  have hγ₂' : ∀ n : ℕ, (n : ℂ) + (1 + -s₁) ≠ 0 := by simpa [sub_eq_add_neg] using hγ₂
  have hb₂ :=
    (confluentHeunC_normalForm_one_sub_branch_sol (α := α) (β := β) hs₁_neg hs₂ hγ₂').smul c₂
  refine (hb₁.add hS hb₂).congr hS fun z _ ↦ ?_
  simp [sub_eq_add_neg, smul_eq_mul]

end NormalForm

/-! ### Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Constant base case: $\mathrm{HeunC}(0, 0, \gamma, \delta, 0; z) = 1$ whenever
$\gamma \notin -\mathbb{N}$. -/
theorem confluentHeunC_zero_params (γ δ z : ℂ) (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) :
    confluentHeunC 0 0 γ δ 0 z = 1 := by
  have hcoeff : ∀ n : ℕ, 1 ≤ n → confluentHeunCoeff 0 0 γ δ 0 n = 0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · omega
      · have hγ0 : γ ≠ 0 := by simpa using hγ 0
        have h1 := gamma_mul_confluentHeunCoeff_one_add 0 0 γ δ 0 hγ0
        simp only [confluentHeunCoeff_zero, zero_mul, add_zero, mul_eq_zero, hγ0, false_or] at h1
        exact h1
      · have hγk : (k : ℂ) + 1 + γ ≠ 0 := by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hγ (k + 1)
        have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
        have hrec := confluentHeunCoeff_succ_succ 0 0 γ δ 0 hγk
        rw [ih (k + 1) (by omega) (by omega)] at hrec
        simp only [sub_zero, mul_zero, zero_mul, add_zero] at hrec
        rw [mul_eq_zero] at hrec
        exact hrec.resolve_left (mul_ne_zero hk2 hγk)
  rw [confluentHeunC_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [hcoeff n (Nat.pos_of_ne_zero hn), zero_mul]

/-- Sharpness witness: the constant function `1` does not solve
`ODE.IsReducedConfluentHeunODESolOn 1 1 1 0 _ (Metric.ball 0 1)`. -/
theorem not_isReducedConfluentHeunODESolOn_const_one :
    ¬ ODE.IsReducedConfluentHeunODESolOn 1 1 1 0 (fun _ : ℂ ↦ 1) (Metric.ball 0 1) := by
  intro h
  have hmem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0, 1} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      norm_num
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      norm_num
  obtain ⟨_, _, heq⟩ := h (1 / 2) hmem
  have hd : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := by ext w; exact deriv_const w (1 : ℂ)
  rw [hd, deriv_const] at heq
  norm_num at heq

end Witnesses

end SpecialFunctions
