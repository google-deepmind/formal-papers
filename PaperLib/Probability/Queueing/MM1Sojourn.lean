module

public import PaperLib.Probability.Queueing.MM1Waiting
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.AtomMixture

/-!
# Stationary Sojourn-Time Distribution of the $M/M/1$ Queue

This module defines the stationary sojourn-time (total system response-time) distribution of a
single-server FIFO $M/M/1$ queue with arrival rate $\lambda$ and service rate $\mu$, computes
the characteristic function of the Pollaczek–Khinchine waiting-time distribution, and proves via
characteristic functions that in the subcritical regime $0 \le \lambda < \mu$ the stationary
sojourn time $T = W + S$ is exponentially distributed with rate $\mu - \lambda$:

1. **Stationary sojourn-time measure**: `ProbabilityTheory.mm1SojournMeasure`, defined on
   $0 \le \lambda < \mu$ as the pushforward of the product measure
   `(mm1WaitingMeasure lam mu).prod (expMeasure mu)` under addition `(w, s) ↦ w + s`, and `0`
   otherwise, together with boundary vanishing outside $0 \le \lambda < \mu$.
2. **Waiting-time characteristic function**: `ProbabilityTheory.charFun_mm1WaitingMeasure`,
   evaluating $\mathbb{E}[e^{itW}] = (1 - \lambda/\mu) + (\lambda/\mu)\frac{\mu - \lambda}
   {\mu - \lambda - it}$ for $0 \le \lambda < \mu$.
3. **Exponential sojourn-time theorem**: `ProbabilityTheory.mm1SojournMeasure_eq_expMeasure`,
   proving `mm1SojournMeasure lam mu = expMeasure (mu - lam)` for $0 \le \lambda < \mu$ by
   multiplicativity of characteristic functions for independent sums and uniqueness of finite
   measures via characteristic functions.
4. **Probability normalization, independent sums, and delay expectations**:
   `ProbabilityTheory.isProbabilityMeasure_mm1SojournMeasure`,
   `ProbabilityTheory.hasLaw_add_mm1SojournMeasure`, closed-form mean, linear-cost expectation,
   moment-generating function, Laplace transform, and concrete benchmark evaluations at
   $(\lambda, \mu) = (1/2, 1)$ and critical boundary $(\lambda, \mu) = (1, 1)$.

## Main declarations

- `ProbabilityTheory.mm1SojournMeasure`, `ProbabilityTheory.mm1SojournMeasure_def`,
  `ProbabilityTheory.mm1SojournMeasure_of_nonneg_of_lt`,
  `ProbabilityTheory.mm1SojournMeasure_of_neg`, `ProbabilityTheory.mm1SojournMeasure_of_le`,
  `ProbabilityTheory.isProbabilityMeasure_mm1SojournMeasure`.
- `ProbabilityTheory.charFun_mm1WaitingMeasure`,
  `ProbabilityTheory.mm1SojournMeasure_eq_expMeasure`,
  `ProbabilityTheory.hasLaw_add_mm1SojournMeasure`.
- `ProbabilityTheory.integral_id_mm1SojournMeasure`,
  `ProbabilityTheory.integral_const_mul_mm1SojournMeasure`,
  `ProbabilityTheory.mgf_id_mm1SojournMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_mm1SojournMeasure`,
  `ProbabilityTheory.mm1SojournMeasure_half_one_stats`,
  `ProbabilityTheory.mm1SojournMeasure_critical_one_one`.

## References

* Abdoulaye Ndiaye, *Parallel Execution Fee Mechanisms*, arXiv:2410.09555 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Stationary Sojourn-Time Measure -/

section MeasureDefinition

/-- The stationary sojourn-time (waiting plus service time) measure of an $M/M/1$ queue with
arrival rate `lam` and service rate `mu`: for `0 ≤ lam < mu`, the convolution pushforward of
`(mm1WaitingMeasure lam mu).prod (expMeasure mu)` under `(w, s) ↦ w + s`, and `0` otherwise. -/
@[expose] def mm1SojournMeasure (lam mu : ℝ) : Measure ℝ :=
  if 0 ≤ lam ∧ lam < mu then
    ((mm1WaitingMeasure lam mu).prod (expMeasure mu)).map (fun p ↦ p.1 + p.2)
  else 0

/-- Definitional formula for `ProbabilityTheory.mm1SojournMeasure`. -/
theorem mm1SojournMeasure_def (lam mu : ℝ) :
    mm1SojournMeasure lam mu =
      if 0 ≤ lam ∧ lam < mu then
        ((mm1WaitingMeasure lam mu).prod (expMeasure mu)).map (fun p ↦ p.1 + p.2)
      else 0 := rfl

/-- Evaluation of `mm1SojournMeasure` in the subcritical regime `0 ≤ lam < mu`. -/
theorem mm1SojournMeasure_of_nonneg_of_lt {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    mm1SojournMeasure lam mu =
      ((mm1WaitingMeasure lam mu).prod (expMeasure mu)).map (fun p ↦ p.1 + p.2) := by
  rw [mm1SojournMeasure_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hlam, hmu⟩))]

/-- Outside the nonnegativity region `0 ≤ lam`, `mm1SojournMeasure lam mu` vanishes. -/
@[simp, grind =]
theorem mm1SojournMeasure_of_neg {lam : ℝ} (hlam : lam < 0) (mu : ℝ) :
    mm1SojournMeasure lam mu = 0 := by
  rw [mm1SojournMeasure_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hlam h.1))]

/-- In the critical and overloaded regime `mu ≤ lam`, `mm1SojournMeasure lam mu` vanishes. -/
@[simp, grind =]
theorem mm1SojournMeasure_of_le {lam mu : ℝ} (hmu : mu ≤ lam) :
    mm1SojournMeasure lam mu = 0 := by
  rw [mm1SojournMeasure_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge hmu h.2))]

end MeasureDefinition

/-! ### 2. Characteristic Function and Exponential Identification -/

section CharacteristicFunctionAndLaw

/-- Characteristic function of the Pollaczek–Khinchine stationary waiting-time measure
`mm1WaitingMeasure lam mu` in the subcritical regime `0 ≤ lam < mu`. -/
theorem charFun_mm1WaitingMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) (t : ℝ) :
    charFun (mm1WaitingMeasure lam mu) t =
      ((1 - lam / mu : ℝ) : ℂ) +
        ((lam / mu : ℝ) : ℂ) *
          (((mu - lam : ℝ) : ℂ) / (((mu - lam : ℝ) : ℂ) - Complex.I * t)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam hmu, Measure.charFun_atomMixture,
    coe_mm1IdleWeight_of_nonneg_of_le hlam hmu.le, charFun_expMeasure hsub t]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  congr 1
  push_cast
  ring

private lemma complex_sub_I_mul_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (r : ℂ) - Complex.I * t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.zero_re] at hre
  exact hr hre

/-- **Exponential Sojourn-Time Theorem**: in the subcritical regime `0 ≤ lam < mu`, the
stationary sojourn-time measure `mm1SojournMeasure lam mu` equals `expMeasure (mu - lam)`. -/
theorem mm1SojournMeasure_eq_expMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    mm1SojournMeasure lam mu = expMeasure (mu - lam) := by
  have hmu_pos : 0 < mu := lt_of_le_of_lt hlam hmu
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam hmu
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu_pos
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  have _ : IsProbabilityMeasure
      (((mm1WaitingMeasure lam mu).prod (expMeasure mu)).map (fun p ↦ p.1 + p.2)) :=
    inferInstance
  rw [mm1SojournMeasure_of_nonneg_of_lt hlam hmu]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_mm1WaitingMeasure hlam hmu t,
    charFun_expMeasure hmu_pos t, charFun_expMeasure hsub t]
  have hmu_ne : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu_pos.ne'
  have hd1 : ((mu - lam : ℝ) : ℂ) - Complex.I * t ≠ 0 :=
    complex_sub_I_mul_ne_zero hsub.ne' t
  have hd2 : (mu : ℂ) - Complex.I * t ≠ 0 :=
    complex_sub_I_mul_ne_zero hmu_pos.ne' t
  push_cast at hd1 ⊢
  field_simp [hmu_ne, hd1, hd2]
  ring

/-- In the subcritical regime `0 ≤ lam < mu`, `mm1SojournMeasure lam mu` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_mm1SojournMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    IsProbabilityMeasure (mm1SojournMeasure lam mu) := by
  rw [mm1SojournMeasure_eq_expMeasure hlam hmu]
  exact isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)

/-- If `W` and `S` are independent real-valued random variables with laws
`mm1WaitingMeasure lam mu` and `expMeasure mu` respectively (`0 ≤ lam < mu`), then the total
sojourn time `W + S` has law `expMeasure (mu - lam)`. -/
theorem hasLaw_add_mm1SojournMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {lam mu : ℝ} {W S : Ω → ℝ}
    (hWS : IndepFun W S P) (hW : HasLaw W (mm1WaitingMeasure lam mu) P)
    (hS : HasLaw S (expMeasure mu) P) (hlam : 0 ≤ lam) (hmu : lam < mu) :
    HasLaw (fun ω ↦ W ω + S ω) (expMeasure (mu - lam)) P := by
  have hmap : HasLaw (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (((mm1WaitingMeasure lam mu).prod (expMeasure mu)).map (fun p ↦ p.1 + p.2))
      ((mm1WaitingMeasure lam mu).prod (expMeasure mu)) :=
    hasLaw_map (measurable_fst.add measurable_snd).aemeasurable
  have hadd : HasLaw (fun ω ↦ W ω + S ω)
      (((mm1WaitingMeasure lam mu).prod (expMeasure mu)).map (fun p ↦ p.1 + p.2)) P :=
    hmap.fun_comp (hWS.hasLaw_prod hW hS)
  rwa [← mm1SojournMeasure_of_nonneg_of_lt hlam hmu,
    mm1SojournMeasure_eq_expMeasure hlam hmu] at hadd

end CharacteristicFunctionAndLaw

/-! ### 3. Closed-Form Delay Expectations and Concrete Witnesses -/

section DelayExpectationsAndWitnesses

/-- Mean stationary sojourn time of an $M/M/1$ queue in the subcritical regime `0 ≤ lam < mu`:
`∫ x, x ∂mm1SojournMeasure lam mu = (mu - lam)⁻¹`. -/
theorem integral_id_mm1SojournMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    ∫ x, x ∂mm1SojournMeasure lam mu = (mu - lam)⁻¹ := by
  rw [mm1SojournMeasure_eq_expMeasure hlam hmu, integral_id_expMeasure (sub_pos.mpr hmu)]

/-- Expected linear delay cost `c * T` under `mm1SojournMeasure lam mu` (`0 ≤ lam < mu`):
`∫ x, c * x ∂mm1SojournMeasure lam mu = c / (mu - lam)`. -/
theorem integral_const_mul_mm1SojournMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu)
    (c : ℝ) :
    ∫ x, c * x ∂mm1SojournMeasure lam mu = c / (mu - lam) := by
  rw [integral_const_mul, integral_id_mm1SojournMeasure hlam hmu, div_eq_mul_inv]

/-- Moment-generating function of `mm1SojournMeasure lam mu` for `0 ≤ lam < mu` and
`t < mu - lam`: `mgf id (mm1SojournMeasure lam mu) t = (mu - lam) / (mu - lam - t)`. -/
theorem mgf_id_mm1SojournMeasure {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu)
    (ht : t < mu - lam) :
    mgf id (mm1SojournMeasure lam mu) t = (mu - lam) / (mu - lam - t) := by
  rw [mm1SojournMeasure_eq_expMeasure hlam hmu, mgf_id_expMeasure (sub_pos.mpr hmu) ht]

/-- Laplace transform `∫ x, exp (-d * x) ∂mm1SojournMeasure lam mu` for `0 ≤ lam < mu` and
nonnegative decay rate `0 ≤ d`. -/
theorem integral_exp_neg_mul_mm1SojournMeasure {lam mu d : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu)
    (hd : 0 ≤ d) :
    ∫ x, Real.exp (-d * x) ∂mm1SojournMeasure lam mu = (mu - lam) / (mu - lam + d) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hlt : -d < mu - lam := by linarith
  have hmgf := mgf_id_mm1SojournMeasure hlam hmu hlt
  change ∫ x, Real.exp (-d * x) ∂mm1SojournMeasure lam mu = (mu - lam) / (mu - lam - -d) at hmgf
  simpa only [sub_neg_eq_add] using hmgf

/-- Concrete benchmark evaluation at `(lam, mu) = (1 / 2, 1)`, `c = 2`, `d = 3`: mean sojourn
time `2`, linear delay expectation `4`, moment-generating function at `t = 1 / 4` equal to `2`,
and Laplace transform at `d = 3` equal to `1 / 7`. -/
theorem mm1SojournMeasure_half_one_stats :
    (∫ x, x ∂mm1SojournMeasure (1 / 2) 1) = 2 ∧
      (∫ x, 2 * x ∂mm1SojournMeasure (1 / 2) 1) = 4 ∧
      mgf id (mm1SojournMeasure (1 / 2) 1) (1 / 4) = 2 ∧
      (∫ x, Real.exp (-3 * x) ∂mm1SojournMeasure (1 / 2) 1) = 1 / 7 := by
  have hlam : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_id_mm1SojournMeasure hlam hmu]; norm_num
  · rw [integral_const_mul_mm1SojournMeasure hlam hmu 2]; norm_num
  · rw [mgf_id_mm1SojournMeasure hlam hmu (by norm_num : (1 / 4 : ℝ) < 1 - 1 / 2)]; norm_num
  · rw [integral_exp_neg_mul_mm1SojournMeasure hlam hmu (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- Hypothesis-sharpness check at the critical boundary `lam = mu = 1`: `mm1SojournMeasure 1 1`
degenerates to `0` and is not a probability measure. -/
theorem mm1SojournMeasure_critical_one_one :
    mm1SojournMeasure 1 1 = 0 ∧ ¬ IsProbabilityMeasure (mm1SojournMeasure 1 1) := by
  refine ⟨mm1SojournMeasure_of_le le_rfl, fun h ↦ ?_⟩
  have huniv := h.measure_univ
  rw [mm1SojournMeasure_of_le le_rfl] at huniv
  simp at huniv

end DelayExpectationsAndWitnesses

end ProbabilityTheory

end
