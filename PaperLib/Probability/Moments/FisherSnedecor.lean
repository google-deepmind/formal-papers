module

public import TauCeti.Probability.Distributions.BetaPrime.Moments
public import TauCeti.Probability.Distributions.FisherSnedecor.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.BetaPrime.Basic

/-!
# Real-Power Moments and Pole Non-Integrability of the Fisher--Snedecor Distribution

Real-power integrability thresholds, Gamma/Beta moment evaluations, half-integer moment formulas,
random-variable `HasLaw` pushforward transfers, and pole non-integrability at `1 = c * √x` for the
Fisher--Snedecor law `TauCeti.Probability.fisherSnedecorMeasure m n`:

- `ProbabilityTheory.fisherSnedecorMomentFactor` packages the Gamma ratio
  `(n / m) ^ q * (Real.Gamma (m / 2 + q) * Real.Gamma (n / 2 - q)) /
    (Real.Gamma (m / 2) * Real.Gamma (n / 2))`,
  with `_def`, `@[simp, grind =]` `_apply`, unit normalization at `q = 0`, positivity on
  `-(m / 2) < q < n / 2`, Beta-function form, and half-integer form at `q = (j : ℝ) / 2`.
- Real-power integrability and moments of `fisherSnedecorMeasure m n`, derived by rescaling
  `TauCeti.Probability.betaPrimeMeasure (m / 2) (n / 2)`: `x ^ q` is integrable iff
  `-(m / 2) < q ∧ q < n / 2`, with expectation `fisherSnedecorMomentFactor m n q`, specializing
  to `x ^ ((j : ℝ) / 2)` iff `(j : ℝ) < n`.
- Random-variable `HasLaw` transfers for `F ~ F(m, n)`, scaled square roots `c * √(F ω)`, and
  nonnegative `R` whose square has law `(fisherSnedecorMeasure m n).map (c ^ 2 * ·)`.
- Pole non-integrability of `(1 - c * √x)⁻¹` under `fisherSnedecorMeasure m n` for `m, n, c > 0`
  (and `lintegral` divergence to `⊤`), transferred to `HasLaw` random variables and `R` with
  `R ^ 2 ~ c ^ 2 * F(m, n)`.
- Concrete `Nontrivial` witnesses on `ℝ` using `fisherSnedecorMeasure 2 2`: exact half-moment
  evaluation `∫ x, x ^ (1 / 2 : ℝ) ∂fisherSnedecorMeasure 2 2 = Real.pi / 2` together with
  first-moment and pole non-integrability sharpness witnesses.

## Main declarations

- `ProbabilityTheory.fisherSnedecorMomentFactor`,
  `ProbabilityTheory.fisherSnedecorMomentFactor_def`,
  `ProbabilityTheory.fisherSnedecorMomentFactor_apply`,
  `ProbabilityTheory.fisherSnedecorMomentFactor_zero`,
  `ProbabilityTheory.fisherSnedecorMomentFactor_pos`,
  `ProbabilityTheory.fisherSnedecorMomentFactor_eq_beta`,
  `ProbabilityTheory.fisherSnedecorMomentFactor_half_nat`.
- `ProbabilityTheory.integrable_rpow_fisherSnedecorMeasure_iff`,
  `ProbabilityTheory.integral_rpow_fisherSnedecorMeasure_eq_beta`,
  `ProbabilityTheory.integral_rpow_fisherSnedecorMeasure`,
  `ProbabilityTheory.integrable_rpow_half_fisherSnedecorMeasure_iff`,
  `ProbabilityTheory.integral_rpow_half_fisherSnedecorMeasure`.
- `ProbabilityTheory.HasLaw.integrable_rpow_iff_of_fisherSnedecor`,
  `ProbabilityTheory.HasLaw.integral_rpow_of_fisherSnedecor`,
  `ProbabilityTheory.HasLaw.integrable_mul_sqrt_pow_iff_of_fisherSnedecor`,
  `ProbabilityTheory.HasLaw.integrable_mul_sqrt_pow_of_fisherSnedecor`,
  `ProbabilityTheory.HasLaw.integral_mul_sqrt_pow_of_fisherSnedecor`,
  `ProbabilityTheory.integrable_pow_iff_of_sq_hasLaw_fisherSnedecor`,
  `ProbabilityTheory.integral_pow_of_sq_hasLaw_fisherSnedecor`.
- `ProbabilityTheory.not_integrable_inv_one_sub_mul_sqrt_fisherSnedecorMeasure`,
  `ProbabilityTheory.lintegral_abs_inv_one_sub_mul_sqrt_fisherSnedecorMeasure`,
  `ProbabilityTheory.HasLaw.not_integrable_inv_one_sub_mul_sqrt_of_fisherSnedecor`,
  `ProbabilityTheory.not_integrable_inv_one_sub_of_sq_hasLaw_fisherSnedecor`.
- `ProbabilityTheory.fisherSnedecorMeasure_two_two_half_moment_witness`,
  `ProbabilityTheory.fisherSnedecorMeasure_two_two_sharpness_witness`,
  `ProbabilityTheory.exists_nontrivial_fisherSnedecor_witness`.

## References

* Elena Kulinskaya, David C. Hoaglin, *Point and interval estimators of a changepoint in
  stochastical dominance between two distributions*, arXiv:2512.08823 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal Interval

namespace ProbabilityTheory

/-! ### The Fisher--Snedecor moment factor -/

section MomentFactor

/-- The Gamma-function moment factor `(n / m) ^ q * Γ(m / 2 + q) * Γ(n / 2 - q) /
(Γ(m / 2) * Γ(n / 2))` representing the `q`-th real-power moment of a Fisher--Snedecor law with
`(m, n)` degrees of freedom when `0 < m`, `0 < n`, and `-(m / 2) < q < n / 2`. -/
def fisherSnedecorMomentFactor (m n q : ℝ) : ℝ :=
  (n / m) ^ q * (Real.Gamma (m / 2 + q) * Real.Gamma (n / 2 - q)) /
    (Real.Gamma (m / 2) * Real.Gamma (n / 2))

/-- Definitional unfolding of `ProbabilityTheory.fisherSnedecorMomentFactor`. -/
theorem fisherSnedecorMomentFactor_def (m n q : ℝ) :
    fisherSnedecorMomentFactor m n q =
      (n / m) ^ q * (Real.Gamma (m / 2 + q) * Real.Gamma (n / 2 - q)) /
        (Real.Gamma (m / 2) * Real.Gamma (n / 2)) := rfl

@[simp, grind =]
theorem fisherSnedecorMomentFactor_apply (m n q : ℝ) :
    fisherSnedecorMomentFactor m n q =
      (n / m) ^ q * (Real.Gamma (m / 2 + q) * Real.Gamma (n / 2 - q)) /
        (Real.Gamma (m / 2) * Real.Gamma (n / 2)) := rfl

/-- At order `q = 0` with positive degrees of freedom, `fisherSnedecorMomentFactor` equals `1`. -/
theorem fisherSnedecorMomentFactor_zero {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    fisherSnedecorMomentFactor m n 0 = 1 := by
  have hm2 : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hn2 : Real.Gamma (n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp [fisherSnedecorMomentFactor_apply, hm2, hn2]

/-- On the integrability strip `-(m / 2) < q < n / 2` for `0 < m` and `0 < n`,
`fisherSnedecorMomentFactor m n q` is strictly positive. -/
theorem fisherSnedecorMomentFactor_pos {m n q : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hqm : -(m / 2) < q) (hqn : q < n / 2) :
    0 < fisherSnedecorMomentFactor m n q := by
  rw [fisherSnedecorMomentFactor_apply]
  have h1 : 0 < Real.Gamma (m / 2 + q) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (n / 2 - q) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (n / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Beta-function expression of `fisherSnedecorMomentFactor` for positive degrees of freedom. -/
theorem fisherSnedecorMomentFactor_eq_beta {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (q : ℝ) :
    fisherSnedecorMomentFactor m n q =
      (n / m) ^ q * beta (m / 2 + q) (n / 2 - q) / beta (m / 2) (n / 2) := by
  have hΓ : Real.Gamma (m / 2 + n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hm2 : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hn2 : Real.Gamma (n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsum : m / 2 + q + (n / 2 - q) = m / 2 + n / 2 := by ring
  rw [fisherSnedecorMomentFactor_apply, ProbabilityTheory.beta, ProbabilityTheory.beta, hsum]
  field_simp [hΓ, hm2, hn2]

/-- Half-integer specialization of `fisherSnedecorMomentFactor` at `q = (j : ℝ) / 2`. -/
theorem fisherSnedecorMomentFactor_half_nat (m n : ℝ) (j : ℕ) :
    fisherSnedecorMomentFactor m n ((j : ℝ) / 2) =
      (n / m) ^ ((j : ℝ) / 2) * (Real.Gamma ((m + j) / 2) * Real.Gamma ((n - j) / 2)) /
        (Real.Gamma (m / 2) * Real.Gamma (n / 2)) := by
  have hm : m / 2 + (j : ℝ) / 2 = (m + j) / 2 := by ring
  have hn : n / 2 - (j : ℝ) / 2 = (n - j) / 2 := by ring
  rw [fisherSnedecorMomentFactor_apply, hm, hn]

end MomentFactor

/-! ### Real-power integrability and moments of `fisherSnedecorMeasure` -/

section MeasureMoments

private lemma betaPrimeMeasure_half_eq_map (m n : ℝ) :
    betaPrimeMeasure (m / 2) (n / 2) =
      (fisherSnedecorMeasure m n).map (fun y ↦ (m / n) * y) := by
  have h := betaPrimeMeasure_eq_map_fisherSnedecorMeasure (a := m / 2) (b := n / 2)
  have hm2 : 2 * (m / 2) = m := by ring
  have hn2 : 2 * (n / 2) = n := by ring
  have hdiv : (m / 2) / (n / 2) = m / n := by ring
  simpa only [hm2, hn2, hdiv] using h

/-- A real power `x ↦ x ^ q` is integrable under `fisherSnedecorMeasure m n` (with `0 < m` and
`0 < n`) if and only if `-(m / 2) < q ∧ q < n / 2`. -/
theorem integrable_rpow_fisherSnedecorMeasure_iff {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (fisherSnedecorMeasure m n) ↔ -(m / 2) < q ∧ q < n / 2 := by
  have hbp := integrable_rpow_betaPrimeMeasure_iff
    (a := m / 2) (b := n / 2) (by linarith) (by linarith) q
  rw [betaPrimeMeasure_half_eq_map m n,
    integrable_map_measure (by fun_prop) (by fun_prop)] at hbp
  have hae : ((fun x : ℝ ↦ x ^ q) ∘ fun y : ℝ ↦ (m / n) * y) =ᵐ[fisherSnedecorMeasure m n]
      fun y : ℝ ↦ (m / n) ^ q * y ^ q := by
    filter_upwards [ae_mem_Ioi_fisherSnedecorMeasure m n] with y hy
    simp only [Function.comp_apply]
    exact Real.mul_rpow (div_pos hm hn).le hy.le
  have hunit : IsUnit ((m / n) ^ q) :=
    isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos (div_pos hm hn) q).ne'
  rw [integrable_congr hae, integrable_const_mul_iff hunit] at hbp
  exact hbp

/-- For `0 < m`, `0 < n`, and `-(m / 2) < q < n / 2`, the `q`-th real-power moment of
`fisherSnedecorMeasure m n` in Beta-function form. -/
theorem integral_rpow_fisherSnedecorMeasure_eq_beta {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {q : ℝ}
    (hqm : -(m / 2) < q) (hqn : q < n / 2) :
    ∫ x, x ^ q ∂fisherSnedecorMeasure m n =
      (n / m) ^ q * beta (m / 2 + q) (n / 2 - q) / beta (m / 2) (n / 2) := by
  have hbp := integral_rpow_betaPrimeMeasure
    (a := m / 2) (b := n / 2) (by linarith) (by linarith) hqm hqn
  rw [betaPrimeMeasure_half_eq_map m n,
    integral_map (by fun_prop) (by fun_prop)] at hbp
  have hae : (fun y : ℝ ↦ ((m / n) * y) ^ q) =ᵐ[fisherSnedecorMeasure m n]
      fun y : ℝ ↦ (m / n) ^ q * y ^ q := by
    filter_upwards [ae_mem_Ioi_fisherSnedecorMeasure m n] with y hy
    exact Real.mul_rpow (div_pos hm hn).le hy.le
  rw [integral_congr_ae hae, integral_const_mul] at hbp
  have hpow_ne : (m / n) ^ q ≠ 0 := (Real.rpow_pos_of_pos (div_pos hm hn) q).ne'
  have hinv : ((m / n) ^ q)⁻¹ = (n / m) ^ q := by
    rw [← Real.inv_rpow (div_pos hm hn).le, inv_div]
  calc
    ∫ x, x ^ q ∂fisherSnedecorMeasure m n
        = ((m / n) ^ q)⁻¹ * ((m / n) ^ q * ∫ x, x ^ q ∂fisherSnedecorMeasure m n) := by
          rw [inv_mul_cancel_left₀ hpow_ne]
    _ = (n / m) ^ q * (beta (m / 2 + q) (n / 2 - q) / beta (m / 2) (n / 2)) := by
          rw [hbp, hinv]
    _ = (n / m) ^ q * beta (m / 2 + q) (n / 2 - q) / beta (m / 2) (n / 2) := by ring

/-- For `0 < m`, `0 < n`, and `-(m / 2) < q < n / 2`, the `q`-th real-power moment of
`fisherSnedecorMeasure m n` equals `fisherSnedecorMomentFactor m n q`. -/
theorem integral_rpow_fisherSnedecorMeasure {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {q : ℝ}
    (hqm : -(m / 2) < q) (hqn : q < n / 2) :
    ∫ x, x ^ q ∂fisherSnedecorMeasure m n = fisherSnedecorMomentFactor m n q := by
  rw [integral_rpow_fisherSnedecorMeasure_eq_beta hm hn hqm hqn,
    fisherSnedecorMomentFactor_eq_beta hm hn]

/-- For `0 < m`, `0 < n`, and `j : ℕ`, the half-integer power `x ^ ((j : ℝ) / 2)` is integrable
under `fisherSnedecorMeasure m n` if and only if `(j : ℝ) < n`. -/
theorem integrable_rpow_half_fisherSnedecorMeasure_iff {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (j : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ ((j : ℝ) / 2)) (fisherSnedecorMeasure m n) ↔ (j : ℝ) < n := by
  rw [integrable_rpow_fisherSnedecorMeasure_iff hm hn ((j : ℝ) / 2)]
  have hj : -(m / 2) < (j : ℝ) / 2 := by
    have hj_nn : 0 ≤ (j : ℝ) / 2 := by positivity
    linarith
  constructor
  · intro h
    linarith [h.2]
  · intro h
    exact ⟨hj, by linarith⟩

/-- For `0 < m`, `0 < n`, and `j : ℕ` with `(j : ℝ) < n`, the half-integer moment
`∫ x, x ^ ((j : ℝ) / 2) ∂fisherSnedecorMeasure m n` equals
`fisherSnedecorMomentFactor m n ((j : ℝ) / 2)`. -/
theorem integral_rpow_half_fisherSnedecorMeasure {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (j : ℕ) (hj : (j : ℝ) < n) :
    ∫ x, x ^ ((j : ℝ) / 2) ∂fisherSnedecorMeasure m n =
      fisherSnedecorMomentFactor m n ((j : ℝ) / 2) := by
  have hj_nn : 0 ≤ (j : ℝ) / 2 := by positivity
  exact integral_rpow_fisherSnedecorMeasure hm hn (by linarith) (by linarith)

end MeasureMoments

/-! ### Random-variable `HasLaw` transfers -/

section HasLawTransfers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Ω → ℝ} {m n : ℝ}

/-- Real-power integrability criterion for a random variable `F` with law
`fisherSnedecorMeasure m n`. -/
theorem HasLaw.integrable_rpow_iff_of_fisherSnedecor
    (hF : HasLaw F (fisherSnedecorMeasure m n) P) (hm : 0 < m) (hn : 0 < n) (q : ℝ) :
    Integrable (fun ω ↦ F ω ^ q) P ↔ -(m / 2) < q ∧ q < n / 2 := by
  rw [← integrable_rpow_fisherSnedecorMeasure_iff hm hn q, ← hF.map_eq,
    integrable_map_measure (by fun_prop) hF.aemeasurable]
  rfl

/-- Real-power expectation of a random variable `F` with law `fisherSnedecorMeasure m n`. -/
theorem HasLaw.integral_rpow_of_fisherSnedecor
    (hF : HasLaw F (fisherSnedecorMeasure m n) P) (hm : 0 < m) (hn : 0 < n) {q : ℝ}
    (hqm : -(m / 2) < q) (hqn : q < n / 2) :
    ∫ ω, F ω ^ q ∂P = fisherSnedecorMomentFactor m n q := by
  calc
    ∫ ω, F ω ^ q ∂P = ∫ x, x ^ q ∂fisherSnedecorMeasure m n :=
      hF.integral_comp (f := fun x : ℝ ↦ x ^ q) (by fun_prop)
    _ = fisherSnedecorMomentFactor m n q :=
      integral_rpow_fisherSnedecorMeasure hm hn hqm hqn

private lemma ae_mul_sqrt_pow_eq_rpow {c : ℝ} (hF : HasLaw F (fisherSnedecorMeasure m n) P)
    (j : ℕ) :
    (fun ω ↦ (c * √(F ω)) ^ j) =ᵐ[P] fun ω ↦ c ^ j * F ω ^ ((j : ℝ) / 2) := by
  have hpos : ∀ᵐ ω ∂P, 0 < F ω :=
    (hF.ae_iff (measurableSet_Ioi.mem : Measurable fun x : ℝ ↦ x ∈ Ioi 0)).mpr
      (ae_mem_Ioi_fisherSnedecorMeasure m n)
  filter_upwards [hpos] with ω hω
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (F ω ^ (1 / 2 : ℝ)) j,
    ← Real.rpow_mul hω.le]
  congr 2
  ring

/-- For `F ~ F(m, n)` (`0 < m`, `0 < n`) and `0 < c`, `(c * √(F ω)) ^ j` is integrable if and
only if `(j : ℝ) < n`. -/
theorem HasLaw.integrable_mul_sqrt_pow_iff_of_fisherSnedecor
    (hF : HasLaw F (fisherSnedecorMeasure m n) P) (hm : 0 < m) (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Integrable (fun ω ↦ (c * √(F ω)) ^ j) P ↔ (j : ℝ) < n := by
  have hunit : IsUnit (c ^ j) := isUnit_iff_ne_zero.mpr (pow_ne_zero j hc.ne')
  rw [integrable_congr (ae_mul_sqrt_pow_eq_rpow hF j), integrable_const_mul_iff hunit,
    hF.integrable_rpow_iff_of_fisherSnedecor hm hn ((j : ℝ) / 2)]
  have hj : -(m / 2) < (j : ℝ) / 2 := by
    have hj_nn : 0 ≤ (j : ℝ) / 2 := by positivity
    linarith
  constructor
  · intro h
    linarith [h.2]
  · intro h
    exact ⟨hj, by linarith⟩

/-- For `F ~ F(m, n)` (`0 < m`, `0 < n`), `0 ≤ c`, and `(j : ℝ) < n`, `(c * √(F ω)) ^ j` is
integrable. -/
theorem HasLaw.integrable_mul_sqrt_pow_of_fisherSnedecor
    (hF : HasLaw F (fisherSnedecorMeasure m n) P) (hm : 0 < m) (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (hj : (j : ℝ) < n) :
    Integrable (fun ω ↦ (c * √(F ω)) ^ j) P := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · let _ : IsProbabilityMeasure (fisherSnedecorMeasure m n) :=
      isProbabilityMeasure_fisherSnedecorMeasure hm hn
    let _ : IsProbabilityMeasure P := hF.isProbabilityMeasure
    simpa only [zero_mul] using integrable_const ((0 : ℝ) ^ j)
  · exact (hF.integrable_mul_sqrt_pow_iff_of_fisherSnedecor hm hn hc_pos j).mpr hj

/-- For `F ~ F(m, n)` (`0 < m`, `0 < n`), `0 ≤ c`, and `(j : ℝ) < n`,
`∫ ω, (c * √(F ω)) ^ j ∂P = c ^ j * fisherSnedecorMomentFactor m n ((j : ℝ) / 2)`. -/
theorem HasLaw.integral_mul_sqrt_pow_of_fisherSnedecor
    (hF : HasLaw F (fisherSnedecorMeasure m n) P) (hm : 0 < m) (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (hj : (j : ℝ) < n) :
    ∫ ω, (c * √(F ω)) ^ j ∂P = c ^ j * fisherSnedecorMomentFactor m n ((j : ℝ) / 2) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · let _ : IsProbabilityMeasure (fisherSnedecorMeasure m n) :=
      isProbabilityMeasure_fisherSnedecorMeasure hm hn
    let _ : IsProbabilityMeasure P := hF.isProbabilityMeasure
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [pow_zero, zero_mul, Nat.cast_zero, zero_div, integral_const, probReal_univ,
        smul_eq_mul, mul_one, fisherSnedecorMomentFactor_zero hm hn]
    · simp [zero_pow hj_pos.ne']
  · have hj_nn : 0 ≤ (j : ℝ) / 2 := by positivity
    rw [integral_congr_ae (ae_mul_sqrt_pow_eq_rpow hF j), integral_const_mul,
      hF.integral_rpow_of_fisherSnedecor hm hn (by linarith) (by linarith)]

private lemma hasLaw_sq_div_sq_of_sq_hasLaw_fisherSnedecor {R : Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hR : HasLaw (fun ω ↦ R ω ^ 2) ((fisherSnedecorMeasure m n).map (fun x ↦ c ^ 2 * x)) P) :
    HasLaw (fun ω ↦ R ω ^ 2 / c ^ 2) (fisherSnedecorMeasure m n) P where
  aemeasurable := hR.aemeasurable.div_const (c ^ 2)
  map_eq := by
    have hcomp : ((fun y : ℝ ↦ y / c ^ 2) ∘ fun ω ↦ R ω ^ 2) = fun ω ↦ R ω ^ 2 / c ^ 2 := rfl
    have hid : ((fun y : ℝ ↦ y / c ^ 2) ∘ fun x ↦ c ^ 2 * x) = id := by
      funext x
      simp [hc]
    rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hR.aemeasurable, hR.map_eq,
      Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]

private lemma ae_eq_mul_sqrt_of_sq_hasLaw {R : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hR_nonneg : ∀ᵐ ω ∂P, 0 ≤ R ω) :
    ∀ᵐ ω ∂P, R ω = c * √(R ω ^ 2 / c ^ 2) := by
  filter_upwards [hR_nonneg] with ω hω
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hω, Real.sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne']

/-- If `R ≥ 0` a.e., `0 < c`, and `R ^ 2` has law `(fisherSnedecorMeasure m n).map (c ^ 2 * ·)`
(`0 < m`, `0 < n`), then `R ^ j` is integrable if and only if `(j : ℝ) < n`. -/
theorem integrable_pow_iff_of_sq_hasLaw_fisherSnedecor {R : Ω → ℝ} {c : ℝ}
    (hR_nonneg : ∀ᵐ ω ∂P, 0 ≤ R ω) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c)
    (hR : HasLaw (fun ω ↦ R ω ^ 2) ((fisherSnedecorMeasure m n).map (fun x ↦ c ^ 2 * x)) P)
    (j : ℕ) :
    Integrable (fun ω ↦ R ω ^ j) P ↔ (j : ℝ) < n := by
  have hF := hasLaw_sq_div_sq_of_sq_hasLaw_fisherSnedecor hc.ne' hR
  have hae : (fun ω ↦ R ω ^ j) =ᵐ[P] fun ω ↦ (c * √(R ω ^ 2 / c ^ 2)) ^ j := by
    filter_upwards [ae_eq_mul_sqrt_of_sq_hasLaw hc hR_nonneg] with ω hω
    conv_lhs => rw [hω]
  rw [integrable_congr hae]
  exact hF.integrable_mul_sqrt_pow_iff_of_fisherSnedecor hm hn hc j

/-- If `R ≥ 0` a.e., `0 < c`, and `R ^ 2` has law `(fisherSnedecorMeasure m n).map (c ^ 2 * ·)`
(`0 < m`, `0 < n`), then for `(j : ℝ) < n`,
`∫ ω, R ω ^ j ∂P = c ^ j * fisherSnedecorMomentFactor m n ((j : ℝ) / 2)`. -/
theorem integral_pow_of_sq_hasLaw_fisherSnedecor {R : Ω → ℝ} {c : ℝ}
    (hR_nonneg : ∀ᵐ ω ∂P, 0 ≤ R ω) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c)
    (hR : HasLaw (fun ω ↦ R ω ^ 2) ((fisherSnedecorMeasure m n).map (fun x ↦ c ^ 2 * x)) P)
    (j : ℕ) (hj : (j : ℝ) < n) :
    ∫ ω, R ω ^ j ∂P = c ^ j * fisherSnedecorMomentFactor m n ((j : ℝ) / 2) := by
  have hF := hasLaw_sq_div_sq_of_sq_hasLaw_fisherSnedecor hc.ne' hR
  have hae : (fun ω ↦ R ω ^ j) =ᵐ[P] fun ω ↦ (c * √(R ω ^ 2 / c ^ 2)) ^ j := by
    filter_upwards [ae_eq_mul_sqrt_of_sq_hasLaw hc hR_nonneg] with ω hω
    conv_lhs => rw [hω]
  rw [integral_congr_ae hae]
  exact hF.integral_mul_sqrt_pow_of_fisherSnedecor hm hn hc.le j hj

end HasLawTransfers

/-! ### Pole non-integrability at `1 = c * √x` -/

section PoleNonIntegrability

/-- For `0 < m`, `0 < n`, and `0 < c`, the pole function `x ↦ (1 - c * √x)⁻¹` is not integrable
under `fisherSnedecorMeasure m n`. -/
theorem not_integrable_inv_one_sub_mul_sqrt_fisherSnedecorMeasure {m n c : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) :
    ¬ Integrable (fun x : ℝ ↦ (1 - c * √x)⁻¹) (fisherSnedecorMeasure m n) := by
  intro hint
  rw [integrable_fisherSnedecorMeasure_iff] at hint
  simp_rw [smul_eq_mul] at hint
  let x₀ : ℝ := (c ^ 2)⁻¹
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hsqrt_x₀ : √x₀ = c⁻¹ := by
    dsimp [x₀]
    rw [Real.sqrt_inv, Real.sqrt_sq hc.le]
  let K : Set ℝ := Icc (x₀ / 2) (2 * x₀)
  let g : ℝ → ℝ := fun x ↦
    Real.Gamma ((m + n) / 2) / (Real.Gamma (m / 2) * Real.Gamma (n / 2)) *
      (m / n) ^ (m / 2) * x ^ (m / 2 - 1) * (1 + m * x / n) ^ (-((m + n) / 2))
  have hcont_g : ContinuousOn g K := by
    refine (((continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by change x ≠ 0; linarith [hx.1]))).mul
      ((continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const n)).rpow_const
        fun x hx ↦ Or.inl ?_)))
    have hx_pos : 0 < x := by linarith [hx.1]
    change 1 + m * x / n ≠ 0
    positivity
  have hcont_pdf : ContinuousOn (fisherSnedecorPDFReal m n) K :=
    hcont_g.congr fun x hx ↦ fisherSnedecorPDFReal_of_pos hm hn (by linarith [hx.1])
  obtain ⟨y, hy_mem, hy_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) hcont_pdf
  let δ : ℝ := fisherSnedecorPDFReal m n y
  have hy_pos : 0 < y := by linarith [hy_mem.1]
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [fisherSnedecorPDFReal_of_pos hm hn hy_pos]
    have h1 : 0 < Real.Gamma ((m + n) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.Gamma (n / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hK_nhds : K ∈ 𝓝[≠] x₀ :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  have hbigO : (fun x : ℝ ↦ (x - x₀)⁻¹) =O[𝓝[≠] x₀]
      (fun x : ℝ ↦ fisherSnedecorPDFReal m n x * (1 - c * √x)⁻¹) := by
    refine IsBigO.of_bound (c ^ 2 / δ) ?_
    filter_upwards [hK_nhds, self_mem_nhdsWithin] with x hxK hxne
    have hx_pos : 0 < x := by linarith [hxK.1]
    have hsqrt_ne : √x ≠ √x₀ := by
      intro hsq
      exact hxne ((Real.sqrt_inj hx_pos.le hx₀_pos.le).mp hsq)
    have hden_ne : 1 - c * √x ≠ 0 := by
      intro hzero
      apply hsqrt_ne
      have : c * √x = c * √x₀ := by rw [hsqrt_x₀, mul_inv_cancel₀ hc.ne']; linarith
      exact mul_left_cancel₀ hc.ne' this
    have hdiff_id : (1 - c * √x) * (√x₀ + √x) = c * (x₀ - x) := by
      calc
        (1 - c * √x) * (√x₀ + √x) = (c * √x₀ - c * √x) * (√x₀ + √x) := by
          rw [hsqrt_x₀, mul_inv_cancel₀ hc.ne']
        _ = c * (√x₀ ^ 2 - √x ^ 2) := by ring
        _ = c * (x₀ - x) := by rw [Real.sq_sqrt hx₀_pos.le, Real.sq_sqrt hx_pos.le]
    have hsum_ge : c⁻¹ ≤ √x₀ + √x := by
      rw [← hsqrt_x₀]
      linarith [Real.sqrt_nonneg x]
    have hlin : |1 - c * √x| ≤ c ^ 2 * |x - x₀| := by
      have h1 : |1 - c * √x| * c⁻¹ ≤ |1 - c * √x| * (√x₀ + √x) :=
        mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      have h2 : |1 - c * √x| * (√x₀ + √x) = c * |x - x₀| := by
        rw [← abs_of_pos (by positivity : 0 < √x₀ + √x), ← abs_mul, hdiff_id, abs_mul,
          abs_of_pos hc, abs_sub_comm]
      have h3 : |1 - c * √x| * c⁻¹ ≤ c * |x - x₀| := h1.trans_eq h2
      calc
        |1 - c * √x| = (|1 - c * √x| * c⁻¹) * c := by
          rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
        _ ≤ (c * |x - x₀|) * c := mul_le_mul_of_nonneg_right h3 hc.le
        _ = c ^ 2 * |x - x₀| := by ring
    have hinv_le : |x - x₀|⁻¹ ≤ c ^ 2 * |1 - c * √x|⁻¹ := by
      have hne_sub : x - x₀ ≠ 0 := sub_ne_zero.mpr hxne
      have h1 : |x - x₀|⁻¹ * |1 - c * √x| ≤ c ^ 2 := by
        calc
          |x - x₀|⁻¹ * |1 - c * √x| ≤ |x - x₀|⁻¹ * (c ^ 2 * |x - x₀|) :=
            mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (abs_nonneg _))
          _ = c ^ 2 := by
            rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hne_sub), mul_one]
      calc
        |x - x₀|⁻¹ = (|x - x₀|⁻¹ * |1 - c * √x|) * |1 - c * √x|⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hden_ne), mul_one]
        _ ≤ c ^ 2 * |1 - c * √x|⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (abs_nonneg _))
    have hpdf_ge : δ ≤ fisherSnedecorPDFReal m n x := hy_min hxK
    have hpdf_nonneg : 0 ≤ fisherSnedecorPDFReal m n x := le_trans hδ_pos.le hpdf_ge
    rw [Real.norm_eq_abs, abs_inv, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg hpdf_nonneg]
    calc
      |x - x₀|⁻¹ ≤ c ^ 2 * |1 - c * √x|⁻¹ := hinv_le
      _ = (c ^ 2 / δ) * (δ * |1 - c * √x|⁻¹) := by
        field_simp [hδ_pos.ne']
      _ ≤ (c ^ 2 / δ) * (fisherSnedecorPDFReal m n x * |1 - c * √x|⁻¹) := by
        gcongr
  have hnot : ¬ IntervalIntegrable (fun x : ℝ ↦ fisherSnedecorPDFReal m n x * (1 - c * √x)⁻¹)
      volume (x₀ / 2) (2 * x₀) :=
    not_intervalIntegrable_of_sub_inv_isBigO_punctured hbigO (by linarith)
      (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)
  exact hnot hint.intervalIntegrable

/-- For `0 < m`, `0 < n`, and `0 < c`, the extended-real integral of `|(1 - c * √x)⁻¹|` under
`fisherSnedecorMeasure m n` diverges to `⊤`. -/
theorem lintegral_abs_inv_one_sub_mul_sqrt_fisherSnedecorMeasure {m n c : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal |(1 - c * √x)⁻¹| ∂fisherSnedecorMeasure m n = ⊤ := by
  by_contra hne
  apply not_integrable_inv_one_sub_mul_sqrt_fisherSnedecorMeasure hm hn hc
  refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ (1 - c * √x)⁻¹).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [Real.eNorm_eq_ofReal_abs] using lt_top_iff_ne_top.mpr hne

/-- If `F` has law `fisherSnedecorMeasure m n` (`0 < m`, `0 < n`) and `0 < c`, then
`(1 - c * √(F ω))⁻¹` is not integrable. -/
theorem HasLaw.not_integrable_inv_one_sub_mul_sqrt_of_fisherSnedecor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Ω → ℝ} {m n c : ℝ}
    (hF : HasLaw F (fisherSnedecorMeasure m n) P) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) :
    ¬ Integrable (fun ω ↦ (1 - c * √(F ω))⁻¹) P := by
  intro hint
  apply not_integrable_inv_one_sub_mul_sqrt_fisherSnedecorMeasure hm hn hc
  rw [← hF.map_eq, integrable_map_measure (by fun_prop) hF.aemeasurable]
  exact hint

/-- If `R ≥ 0` a.e., `0 < c`, and `R ^ 2` has law `(fisherSnedecorMeasure m n).map (c ^ 2 * ·)`
(`0 < m`, `0 < n`), then `(1 - R ω)⁻¹` is not integrable. -/
theorem not_integrable_inv_one_sub_of_sq_hasLaw_fisherSnedecor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {R : Ω → ℝ} {m n c : ℝ}
    (hR_nonneg : ∀ᵐ ω ∂P, 0 ≤ R ω) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c)
    (hR : HasLaw (fun ω ↦ R ω ^ 2) ((fisherSnedecorMeasure m n).map (fun x ↦ c ^ 2 * x)) P) :
    ¬ Integrable (fun ω ↦ (1 - R ω)⁻¹) P := by
  have hF := hasLaw_sq_div_sq_of_sq_hasLaw_fisherSnedecor hc.ne' hR
  have hae : (fun ω ↦ (1 - R ω)⁻¹) =ᵐ[P] fun ω ↦ (1 - c * √(R ω ^ 2 / c ^ 2))⁻¹ := by
    filter_upwards [ae_eq_mul_sqrt_of_sq_hasLaw hc hR_nonneg] with ω hω
    conv_lhs => rw [hω]
  rw [integrable_congr hae]
  exact hF.not_integrable_inv_one_sub_mul_sqrt_of_fisherSnedecor hm hn hc

end PoleNonIntegrability

/-! ### Concrete `F(2, 2)` evaluation and sharpness witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: under `fisherSnedecorMeasure 2 2`, `x ^ (1 / 2)` is integrable and
has exact expectation `π / 2`. -/
theorem fisherSnedecorMeasure_two_two_half_moment_witness :
    Integrable (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (fisherSnedecorMeasure 2 2) ∧
      ∫ x, x ^ (1 / 2 : ℝ) ∂fisherSnedecorMeasure 2 2 = Real.pi / 2 := by
  have hint : Integrable (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (fisherSnedecorMeasure 2 2) :=
    (integrable_rpow_fisherSnedecorMeasure_iff (m := 2) (n := 2) two_pos two_pos (1 / 2)).mpr
      (by norm_num)
  have heval : ∫ x, x ^ (1 / 2 : ℝ) ∂fisherSnedecorMeasure 2 2 = Real.pi / 2 := by
    rw [integral_rpow_fisherSnedecorMeasure (m := 2) (n := 2) two_pos two_pos
      (by norm_num) (by norm_num), fisherSnedecorMomentFactor_apply]
    norm_num [Real.Gamma_one]
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    ring
  exact ⟨hint, heval⟩

/-- Sharpness witness on `ℝ`: under `fisherSnedecorMeasure 2 2`, neither the boundary power
`x ^ 1` nor the pole function `(1 - √x)⁻¹` is integrable. -/
theorem fisherSnedecorMeasure_two_two_sharpness_witness :
    ¬ Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) (fisherSnedecorMeasure 2 2) ∧
      ¬ Integrable (fun x : ℝ ↦ (1 - √x)⁻¹) (fisherSnedecorMeasure 2 2) := by
  refine ⟨?_, ?_⟩
  · rw [integrable_rpow_fisherSnedecorMeasure_iff two_pos two_pos 1]
    norm_num
  · simpa only [one_mul] using
      not_integrable_inv_one_sub_mul_sqrt_fisherSnedecorMeasure
        (m := 2) (n := 2) (c := 1) two_pos two_pos one_pos

/-- Concrete `[Nontrivial]` probability-space witness realizing `fisherSnedecorMeasure 2 2` on
`ℝ` with finite half-moment `π / 2` and divergence of both the first moment and `(1 - √F)⁻¹`. -/
theorem exists_nontrivial_fisherSnedecor_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (F : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧
        HasLaw F (fisherSnedecorMeasure 2 2) P ∧
        Integrable (fun ω ↦ √(F ω)) P ∧
        ∫ ω, √(F ω) ∂P = Real.pi / 2 ∧
        ¬ Integrable F P ∧
        ¬ Integrable (fun ω ↦ (1 - √(F ω))⁻¹) P := by
  let _ : IsProbabilityMeasure (fisherSnedecorMeasure 2 2) :=
    isProbabilityMeasure_fisherSnedecorMeasure two_pos two_pos
  have hid : HasLaw (id : ℝ → ℝ) (fisherSnedecorMeasure 2 2) (fisherSnedecorMeasure 2 2) :=
    HasLaw.id
  have hpos := fisherSnedecorMeasure_two_two_half_moment_witness
  have hneg := fisherSnedecorMeasure_two_two_sharpness_witness
  have hsqrt_ae : (fun x : ℝ ↦ √x) =ᵐ[fisherSnedecorMeasure 2 2] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_mem_Ioi_fisherSnedecorMeasure 2 2] with x hx
    exact Real.sqrt_eq_rpow x
  refine ⟨ℝ, inferInstance, fisherSnedecorMeasure 2 2, id, inferInstance, inferInstance, hid,
    hpos.1.congr hsqrt_ae.symm, ?_, ?_, hneg.2⟩
  · simpa only [id_eq] using (integral_congr_ae hsqrt_ae).trans hpos.2
  · intro hint
    exact hneg.1 (hint.congr (ae_of_all _ fun x ↦ (Real.rpow_one x).symm))

end Witnesses

end ProbabilityTheory
