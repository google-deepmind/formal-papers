module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.SpecialFunctions.GammaLogMoments.Mellin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Logarithmic Score Moments and Fisher-Score Covariance of the Gamma Distribution

This module develops higher logarithmic moments, `Lᵖ` membership of `Real.log`, logarithmic
variance (`Var[log X] = ψ^{(1)}(a)`), tilted polynomial–logarithmic moment identities via shape
shifting `a ↦ a + k`, and the exact first-order Fisher-score cross covariance
`E[(X - a / r) * (log X - (ψ(a) - log r))] = 1 / r` for the Gamma distribution `gammaMeasure a r`
(`a > 0`, `r > 0`), proved under standard Lean axioms.

## Main results

- `PaperLib.Real.integrableOn_log_pow_mul_rpow_mul_exp_neg_mul_Ioi`,
  `PaperLib.Real.integral_log_sq_mul_rpow_mul_exp_neg_mul_Ioi`: scaled polynomial–logarithmic
  Euler integrability for every exponent `n : ℕ` and closed-form second logarithmic Euler integral
  on `(0, ∞)`.
- `PaperLib.ProbabilityTheory.integrable_log_pow_gammaMeasure`,
  `PaperLib.ProbabilityTheory.memLp_log_nat_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_log_sq_gammaMeasure`,
  `PaperLib.ProbabilityTheory.variance_log_gammaMeasure_eq_polygamma`: integrability of
  `(log x) ^ n`, `Lⁿ` membership of `Real.log`, second logarithmic moment, and logarithmic
  variance under `gammaMeasure a r`.
- `PaperLib.ProbabilityTheory.integrable_pow_mul_gammaMeasure_iff`,
  `PaperLib.ProbabilityTheory.integral_pow_mul_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_pow_mul_log_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_pow_mul_log_sq_gammaMeasure`: shape-shifted polynomial
  tilting transfers and explicit polynomial–logarithmic moments under `gammaMeasure a r`.
- `PaperLib.ProbabilityTheory.integrable_id_mul_log_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_id_mul_log_gammaMeasure`,
  `PaperLib.ProbabilityTheory.integral_id_sub_mul_log_sub_gammaMeasure`: first-order cross moment
  `E[X * log X]` and centered Fisher-score covariance `1 / r`.

## References

- Milton Abramowitz and Irene A. Stegun, *Handbook of Mathematical Functions with Formulas,
  Graphs, and Mathematical Tables*, National Bureau of Standards, 1972, §6.4.
- Norman L. Johnson, Samuel Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*,
  Vol. 1, 2nd ed., Wiley, 1994, Ch. 17.
- Erich L. Lehmann and George Casella, *Theory of Point Estimation*, 2nd ed., Springer, 1998.
* Jean-Pierre Delmas, Habti Abeida, *The Gaussian data assumption does not always lead to the
  largest Cramér-Rao bound*, arXiv:2604.06974 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace PaperLib

/-! ### Scaled polynomial–logarithmic Euler integrals -/

section ScaledEuler

private lemma scaled_log_pow_gamma_kernel_eq (n : ℕ) {a b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    b ^ (1 - a) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-Real.log b) ^ (n - k) *
            ((b * s) ^ (a - 1) * Real.log (b * s) ^ k * Real.exp (-(b * s))) =
      Real.log s ^ n * s ^ (a - 1) * Real.exp (-(b * s)) := by
  have hlog : Real.log s = Real.log (b * s) + (-Real.log b) := by
    rw [Real.log_mul hb.ne' hs.ne']
    ring
  have hpow : b ^ (1 - a) * (b * s) ^ (a - 1) = s ^ (a - 1) := by
    rw [Real.mul_rpow hb.le hs.le, ← mul_assoc, ← Real.rpow_add hb,
      show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have hbinom :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-Real.log b) ^ (n - k) * Real.log (b * s) ^ k =
        Real.log s ^ n := by
    rw [hlog, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  calc
    b ^ (1 - a) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-Real.log b) ^ (n - k) *
            ((b * s) ^ (a - 1) * Real.log (b * s) ^ k * Real.exp (-(b * s)))
      = (b ^ (1 - a) * (b * s) ^ (a - 1)) *
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (-Real.log b) ^ (n - k) * Real.log (b * s) ^ k) *
          Real.exp (-(b * s)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = Real.log s ^ n * s ^ (a - 1) * Real.exp (-(b * s)) := by
        rw [hpow, hbinom, mul_comm (s ^ (a - 1))]

/-- For every `n : ℕ`, `a > 0`, and `b > 0`, the scaled logarithmic Euler integrand
`s ↦ log s ^ n * s ^ (a - 1) * exp (-(b * s))` is Lebesgue integrable on `(0, ∞)`. -/
theorem Real.integrableOn_log_pow_mul_rpow_mul_exp_neg_mul_Ioi (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ Real.log s ^ n * s ^ (a - 1) * Real.exp (-(b * s)))
      (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦
    b ^ (1 - a) *
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-Real.log b) ^ (n - k) *
          (t ^ (a - 1) * Real.log t ^ k * Real.exp (-t))
  have hg_int : IntegrableOn g (Ioi (b * 0)) := by
    rw [mul_zero]
    have hsum : IntegrableOn
        (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-Real.log b) ^ (n - k) *
            (t ^ (a - 1) * Real.log t ^ k * Real.exp (-t)))
        (Ioi 0) := by
      refine integrable_finsetSum (Finset.range (n + 1)) fun k _ ↦ ?_
      exact (Real.integrableOn_rpow_mul_log_pow_exp_neg_Ioi k ha).const_mul _
    exact hsum.const_mul (b ^ (1 - a))
  exact ((integrableOn_Ioi_comp_mul_left_iff g 0 hb).mpr hg_int).congr_fun
    (fun s (hs : 0 < s) ↦ scaled_log_pow_gamma_kernel_eq n hb hs) measurableSet_Ioi

private lemma integrableOn_rpow_mul_log_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (Real.log t * Real.exp (-t))) (Set.Ioi 0) := by
  refine (Real.integrableOn_rpow_mul_log_pow_exp_neg_Ioi 1 ha).congr_fun (fun t _ ↦ ?_)
    measurableSet_Ioi
  simp [mul_assoc]

private lemma integral_rpow_mul_log_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * (Real.log t * Real.exp (-t))) =
      Real.Gamma a * Real.digamma a := by
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * (Real.log t * Real.exp (-t))) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.log t ^ 1 * Real.exp (-t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [mul_assoc]
  rw [hcongr, ← Real.mellin_iteratedDeriv_Gamma_eq_integral 1 ha,
    Real.iteratedDeriv_one_Gamma_of_pos ha, Real.polygamma_zero]

private lemma integral_rpow_mul_log_sq_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.log u ^ 2 * Real.exp (-u)) =
      Real.Gamma a * (Real.digamma a ^ 2 + Real.polygamma 1 a) := by
  rw [← Real.mellin_iteratedDeriv_Gamma_eq_integral 2 ha,
    Real.iteratedDeriv_two_Gamma_of_pos ha, Real.polygamma_zero]

private lemma scaled_log_sq_gamma_kernel_eq {a b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    b ^ (1 - a) *
        ((b * s) ^ (a - 1) * Real.log (b * s) ^ 2 * Real.exp (-(b * s)) -
          2 * Real.log b * ((b * s) ^ (a - 1) * (Real.log (b * s) * Real.exp (-(b * s)))) +
          Real.log b ^ 2 * ((b * s) ^ (a - 1) * Real.exp (-(b * s)))) =
      Real.log s ^ 2 * s ^ (a - 1) * Real.exp (-(b * s)) := by
  have hlog : Real.log (b * s) - Real.log b = Real.log s := by
    rw [Real.log_mul hb.ne' hs.ne']
    ring
  have hpow : b ^ (1 - a) * (b * s) ^ (a - 1) = s ^ (a - 1) := by
    rw [Real.mul_rpow hb.le hs.le, ← mul_assoc, ← Real.rpow_add hb,
      show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero, one_mul]
  calc
    b ^ (1 - a) *
        ((b * s) ^ (a - 1) * Real.log (b * s) ^ 2 * Real.exp (-(b * s)) -
          2 * Real.log b * ((b * s) ^ (a - 1) * (Real.log (b * s) * Real.exp (-(b * s)))) +
          Real.log b ^ 2 * ((b * s) ^ (a - 1) * Real.exp (-(b * s))))
      = (b ^ (1 - a) * (b * s) ^ (a - 1)) * (Real.log (b * s) - Real.log b) ^ 2 *
          Real.exp (-(b * s)) := by ring
    _ = Real.log s ^ 2 * s ^ (a - 1) * Real.exp (-(b * s)) := by
        rw [hpow, hlog, mul_comm (s ^ (a - 1))]

/-- **Scaled second logarithmic Euler Gamma integral**: for `a > 0` and `b > 0`,
`∫_{s > 0} (log s)^2 * s^(a - 1) * exp (-(b * s)) ds =
Γ(a) / b^a * ((ψ(a) - log b)^2 + ψ^{(1)}(a))`. -/
theorem Real.integral_log_sq_mul_rpow_mul_exp_neg_mul_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Set.Ioi (0 : ℝ), Real.log s ^ 2 * s ^ (a - 1) * Real.exp (-(b * s))) =
      Real.Gamma a / b ^ a * ((Real.digamma a - Real.log b) ^ 2 + Real.polygamma 1 a) := by
  let g : ℝ → ℝ := fun t ↦ b ^ (1 - a) *
    (t ^ (a - 1) * Real.log t ^ 2 * Real.exp (-t) -
      2 * Real.log b * (t ^ (a - 1) * (Real.log t * Real.exp (-t))) +
      Real.log b ^ 2 * (t ^ (a - 1) * Real.exp (-t)))
  have hcongr : (∫ s in Ioi (0 : ℝ), Real.log s ^ 2 * s ^ (a - 1) * Real.exp (-(b * s))) =
      ∫ s in Ioi (0 : ℝ), g (b * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦
      (scaled_log_sq_gamma_kernel_eq hb hs).symm
  have h2_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.log t ^ 2 * Real.exp (-t))
      (Ioi 0) :=
    Real.integrableOn_rpow_mul_log_pow_exp_neg_Ioi 2 ha
  have h1_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (Real.log t * Real.exp (-t)))
      (Ioi 0) :=
    integrableOn_rpow_mul_log_mul_exp_neg_Ioi ha
  have h0_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  have h0_val : (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t)) = Real.Gamma a := by
    simpa using Real.integral_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one
  have h_sub :
      (∫ t in Ioi (0 : ℝ),
        (t ^ (a - 1) * Real.log t ^ 2 * Real.exp (-t) -
          2 * Real.log b * (t ^ (a - 1) * (Real.log t * Real.exp (-t))))) =
      Real.Gamma a * (Real.digamma a ^ 2 + Real.polygamma 1 a) -
        2 * Real.log b * (Real.Gamma a * Real.digamma a) := by
    rw [integral_sub h2_int (h1_int.const_mul (2 * Real.log b)), integral_const_mul,
      integral_rpow_mul_log_sq_mul_exp_neg_Ioi ha, integral_rpow_mul_log_mul_exp_neg_Ioi ha]
  have h_add :
      (∫ t in Ioi (0 : ℝ),
        (t ^ (a - 1) * Real.log t ^ 2 * Real.exp (-t) -
          2 * Real.log b * (t ^ (a - 1) * (Real.log t * Real.exp (-t))) +
          Real.log b ^ 2 * (t ^ (a - 1) * Real.exp (-t)))) =
      Real.Gamma a * (Real.digamma a ^ 2 + Real.polygamma 1 a) -
        2 * Real.log b * (Real.Gamma a * Real.digamma a) +
        Real.log b ^ 2 * Real.Gamma a := by
    have h21_int : IntegrableOn
        (fun t : ℝ ↦ t ^ (a - 1) * Real.log t ^ 2 * Real.exp (-t) -
          2 * Real.log b * (t ^ (a - 1) * (Real.log t * Real.exp (-t)))) (Ioi 0) :=
      h2_int.sub (h1_int.const_mul (2 * Real.log b))
    rw [integral_add h21_int (h0_int.const_mul (Real.log b ^ 2)), h_sub, integral_const_mul,
      h0_val]
  rw [hcongr, integral_comp_mul_left_Ioi g 0 hb, mul_zero, smul_eq_mul]
  dsimp only [g]
  rw [integral_const_mul, h_add]
  have hbpow : b⁻¹ * b ^ (1 - a) = (b ^ a)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hb, show -1 + (1 - a) = -a by ring,
      Real.rpow_neg hb.le]
  calc
    b⁻¹ * (b ^ (1 - a) *
        (Real.Gamma a * (Real.digamma a ^ 2 + Real.polygamma 1 a) -
          2 * Real.log b * (Real.Gamma a * Real.digamma a) +
          Real.log b ^ 2 * Real.Gamma a))
      = (b⁻¹ * b ^ (1 - a)) *
          (Real.Gamma a * ((Real.digamma a - Real.log b) ^ 2 + Real.polygamma 1 a)) := by ring
    _ = Real.Gamma a / b ^ a * ((Real.digamma a - Real.log b) ^ 2 + Real.polygamma 1 a) := by
        rw [hbpow, div_eq_mul_inv]
        ring

private lemma scaled_log_gamma_kernel_eq {a b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    b ^ (1 - a) *
        ((b * s) ^ (a - 1) * (Real.log (b * s) * Real.exp (-(b * s))) -
          Real.log b * ((b * s) ^ (a - 1) * Real.exp (-(b * s)))) =
      Real.log s * s ^ (a - 1) * Real.exp (-(b * s)) := by
  have hlog : Real.log (b * s) - Real.log b = Real.log s := by
    rw [Real.log_mul hb.ne' hs.ne']
    ring
  have hpow : b ^ (1 - a) * (b * s) ^ (a - 1) = s ^ (a - 1) := by
    rw [Real.mul_rpow hb.le hs.le, ← mul_assoc, ← Real.rpow_add hb,
      show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero, one_mul]
  calc
    b ^ (1 - a) *
        ((b * s) ^ (a - 1) * (Real.log (b * s) * Real.exp (-(b * s))) -
          Real.log b * ((b * s) ^ (a - 1) * Real.exp (-(b * s))))
      = (b ^ (1 - a) * (b * s) ^ (a - 1)) * (Real.log (b * s) - Real.log b) *
          Real.exp (-(b * s)) := by ring
    _ = Real.log s * s ^ (a - 1) * Real.exp (-(b * s)) := by
        rw [hpow, hlog, mul_comm (s ^ (a - 1))]

private lemma integral_log_mul_rpow_mul_exp_neg_mul_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Set.Ioi (0 : ℝ), Real.log s * s ^ (a - 1) * Real.exp (-(b * s))) =
      Real.Gamma a / b ^ a * (Real.digamma a - Real.log b) := by
  let g : ℝ → ℝ := fun t ↦ b ^ (1 - a) *
    (t ^ (a - 1) * (Real.log t * Real.exp (-t)) -
      Real.log b * (t ^ (a - 1) * Real.exp (-t)))
  have hcongr : (∫ s in Ioi (0 : ℝ), Real.log s * s ^ (a - 1) * Real.exp (-(b * s))) =
      ∫ s in Ioi (0 : ℝ), g (b * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦
      (scaled_log_gamma_kernel_eq hb hs).symm
  have h1_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (Real.log t * Real.exp (-t)))
      (Ioi 0) :=
    integrableOn_rpow_mul_log_mul_exp_neg_Ioi ha
  have h0_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  have h0_val : (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t)) = Real.Gamma a := by
    simpa using Real.integral_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one
  have h_sub :
      (∫ t in Ioi (0 : ℝ),
        (t ^ (a - 1) * (Real.log t * Real.exp (-t)) -
          Real.log b * (t ^ (a - 1) * Real.exp (-t)))) =
      Real.Gamma a * Real.digamma a - Real.log b * Real.Gamma a := by
    rw [integral_sub h1_int (h0_int.const_mul (Real.log b)), integral_const_mul,
      integral_rpow_mul_log_mul_exp_neg_Ioi ha, h0_val]
  rw [hcongr, integral_comp_mul_left_Ioi g 0 hb, mul_zero, smul_eq_mul]
  dsimp only [g]
  rw [integral_const_mul, h_sub]
  have hbpow : b⁻¹ * b ^ (1 - a) = (b ^ a)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hb, show -1 + (1 - a) = -a by ring,
      Real.rpow_neg hb.le]
  calc
    b⁻¹ * (b ^ (1 - a) * (Real.Gamma a * Real.digamma a - Real.log b * Real.Gamma a))
      = (b⁻¹ * b ^ (1 - a)) * (Real.Gamma a * (Real.digamma a - Real.log b)) := by ring
    _ = Real.Gamma a / b ^ a * (Real.digamma a - Real.log b) := by
        rw [hbpow, div_eq_mul_inv]
        ring

end ScaledEuler

/-! ### Logarithmic power moments, `Lⁿ` membership, and variance under `gammaMeasure` -/

namespace ProbabilityTheory

/-- For `a > 0`, `r > 0`, and `n : ℕ`, `x ↦ (log x) ^ n` is integrable under
`gammaMeasure a r`. -/
theorem integrable_log_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ Real.log x ^ n) (gammaMeasure a r) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
  have hc : IntegrableOn
      (fun x : ℝ ↦
        (r ^ a / Real.Gamma a) * (Real.log x ^ n * x ^ (a - 1) * Real.exp (-(r * x))))
      (Ioi 0) :=
    (Real.integrableOn_log_pow_mul_rpow_mul_exp_neg_mul_Ioi n ha hr).const_mul
      (r ^ a / Real.Gamma a)
  refine hc.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  ring

/-- For `a > 0`, `r > 0`, and `n : ℕ`, `Real.log` belongs to `Lⁿ(gammaMeasure a r)`. -/
theorem memLp_log_nat_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    MemLp Real.log n (gammaMeasure a r) := by
  have hmeas : AEStronglyMeasurable Real.log (gammaMeasure a r) :=
    Real.measurable_log.aestronglyMeasurable
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
    simpa using memLp_zero_iff.mpr ⟨hmeas, measure_lt_top _ _⟩
  · refine (integrable_norm_rpow_iff hmeas (Nat.cast_ne_zero.mpr hn)
      (ENNReal.natCast_ne_top n)).mp ?_
    refine (integrable_log_pow_gammaMeasure ha hr n).norm.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast]

/-- **Second logarithmic moment of the Gamma distribution**: for `a > 0` and `r > 0`,
`∫ x, (log x) ^ 2 ∂(gammaMeasure a r) = (ψ(a) - log r) ^ 2 + ψ^{(1)}(a)`. -/
theorem integral_log_sq_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, Real.log x ^ 2 ∂gammaMeasure a r) =
      (Real.digamma a - Real.log r) ^ 2 + Real.polygamma 1 a := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr]
  have hcongr : (∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • Real.log x ^ 2) =
      ∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a) * (Real.log x ^ 2 * x ^ (a - 1) * Real.exp (-(r * x))) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [smul_eq_mul]
      ring
  rw [hcongr, integral_const_mul, Real.integral_log_sq_mul_rpow_mul_exp_neg_mul_Ioi ha hr]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr a).ne']

private lemma integrable_log_gammaMeasure' {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (gammaMeasure a r) := by
  simpa using integrable_log_pow_gammaMeasure ha hr 1

private lemma integral_log_gammaMeasure' {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, Real.log x ∂gammaMeasure a r) = Real.digamma a - Real.log r := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr]
  have hcongr : (∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • Real.log x) =
      ∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a) * (Real.log x * x ^ (a - 1) * Real.exp (-(r * x))) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [smul_eq_mul]
      ring
  rw [hcongr, integral_const_mul, integral_log_mul_rpow_mul_exp_neg_mul_Ioi ha hr]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr a).ne']

/-- **Logarithmic variance of the Gamma distribution**: for `a > 0` and `r > 0`,
`Var[log; gammaMeasure a r] = ψ^{(1)}(a)`. -/
theorem variance_log_gammaMeasure_eq_polygamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    variance Real.log (gammaMeasure a r) = Real.polygamma 1 a := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [variance_eq_sub (by simpa using memLp_log_nat_gammaMeasure ha hr 2)]
  simp only [Pi.pow_apply]
  rw [integral_log_sq_gammaMeasure ha hr, integral_log_gammaMeasure' ha hr]
  ring

/-! ### Shape-shifted polynomial tilting and cross moments -/

private lemma gammaWeight_mul_pow_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) {x : ℝ}
    (hx : 0 < x) (f : ℝ → ℝ) :
    (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • (x ^ k * f x) =
      (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) *
        ((r ^ (a + k) / Real.Gamma (a + k) * x ^ (a + k - 1) * Real.exp (-(r * x))) • f x) := by
  have hak : 0 < a + (k : ℝ) := by positivity
  have hxpow : x ^ (a - 1) * x ^ k = x ^ (a + k - 1) := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]
    congr 1
    ring
  have hrpow : r ^ (a + (k : ℝ)) = r ^ a * r ^ k := by
    rw [Real.rpow_add hr, Real.rpow_natCast]
  have hGk : Real.Gamma (a + k) ≠ 0 := (Real.Gamma_pos_of_pos hak).ne'
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hrk : r ^ k ≠ 0 := (pow_pos hr k).ne'
  simp only [smul_eq_mul]
  calc
    r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * (x ^ k * f x)
      = r ^ a / Real.Gamma a * (x ^ (a - 1) * x ^ k) * Real.exp (-(r * x)) * f x := by ring
    _ = r ^ a / Real.Gamma a * x ^ (a + k - 1) * Real.exp (-(r * x)) * f x := by rw [hxpow]
    _ = (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) *
          (r ^ (a + k) / Real.Gamma (a + k) * x ^ (a + k - 1) * Real.exp (-(r * x)) * f x) := by
        rw [hrpow]
        field_simp [hGk, hGa, hrk]

/-- **Polynomial-tilted integrability transfer**: for `a > 0`, `r > 0`, and `k : ℕ`,
`x ↦ x ^ k * f x` is integrable under `gammaMeasure a r` iff `f` is integrable under the
shape-shifted law `gammaMeasure (a + k) r`. -/
theorem integrable_pow_mul_gammaMeasure_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ)
    (f : ℝ → ℝ) :
    Integrable (fun x ↦ x ^ k * f x) (gammaMeasure a r) ↔
      Integrable f (gammaMeasure (a + k) r) := by
  have hak : 0 < a + (k : ℝ) := by positivity
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr,
    TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hak hr]
  have hc_pos : 0 < Real.Gamma (a + k) / (Real.Gamma a * r ^ k) :=
    div_pos (Real.Gamma_pos_of_pos hak) (mul_pos (Real.Gamma_pos_of_pos ha) (pow_pos hr k))
  have heq : IntegrableOn
      (fun x : ℝ ↦ (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • (x ^ k * f x))
      (Ioi 0) ↔
      IntegrableOn
        (fun x : ℝ ↦ (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) *
          ((r ^ (a + k) / Real.Gamma (a + k) * x ^ (a + k - 1) * Real.exp (-(r * x))) • f x))
        (Ioi 0) :=
    integrableOn_congr_fun
      (fun x (hx : 0 < x) ↦ gammaWeight_mul_pow_eq ha hr k hx f) measurableSet_Ioi
  rw [heq]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_pos.ne') _

/-- **Polynomial-tilted integral transfer**: for `a > 0`, `r > 0`, and `k : ℕ`,
`∫ x, x ^ k * f x ∂(gammaMeasure a r)` equals
`(Γ(a + k) / (Γ(a) * r ^ k)) * ∫ x, f x ∂(gammaMeasure (a + k) r)`. -/
theorem integral_pow_mul_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) (f : ℝ → ℝ) :
    (∫ x, x ^ k * f x ∂gammaMeasure a r) =
      (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) *
        ∫ x, f x ∂gammaMeasure (a + k) r := by
  have hak : 0 < a + (k : ℝ) := by positivity
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hak hr]
  have hcongr : (∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • (x ^ k * f x)) =
      ∫ x in Ioi (0 : ℝ), (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) *
        ((r ^ (a + k) / Real.Gamma (a + k) * x ^ (a + k - 1) * Real.exp (-(r * x))) • f x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
      gammaWeight_mul_pow_eq ha hr k hx f
  rw [hcongr, integral_const_mul]

/-- For `a > 0`, `r > 0`, and `k, m : ℕ`, `x ↦ x ^ k * (log x) ^ m` is integrable under
`gammaMeasure a r`. -/
theorem integrable_pow_mul_log_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.log x ^ m) (gammaMeasure a r) :=
  (integrable_pow_mul_gammaMeasure_iff ha hr k (fun x ↦ Real.log x ^ m)).mpr
    (integrable_log_pow_gammaMeasure (by positivity) hr m)

/-- For `a > 0`, `r > 0`, and `k : ℕ`,
`∫ x, x ^ k * log x ∂(gammaMeasure a r) = (Γ(a + k) / (Γ(a) * r ^ k)) * (ψ(a + k) - log r)`. -/
theorem integral_pow_mul_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    (∫ x, x ^ k * Real.log x ∂gammaMeasure a r) =
      (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) * (Real.digamma (a + k) - Real.log r) := by
  rw [integral_pow_mul_gammaMeasure ha hr k Real.log,
    integral_log_gammaMeasure' (by positivity) hr]

/-- For `a > 0`, `r > 0`, and `k : ℕ`, `∫ x, x ^ k * (log x) ^ 2 ∂(gammaMeasure a r)` equals
`(Γ(a + k) / (Γ(a) * r ^ k)) * ((ψ(a + k) - log r) ^ 2 + ψ^{(1)}(a + k))`. -/
theorem integral_pow_mul_log_sq_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    (∫ x, x ^ k * Real.log x ^ 2 ∂gammaMeasure a r) =
      (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) *
        ((Real.digamma (a + k) - Real.log r) ^ 2 + Real.polygamma 1 (a + k)) := by
  rw [integral_pow_mul_gammaMeasure ha hr k (fun x ↦ Real.log x ^ 2),
    integral_log_sq_gammaMeasure (by positivity) hr]

/-! ### First-order cross moment and Fisher-score covariance -/

/-- For `a > 0` and `r > 0`, `x ↦ x * log x` is integrable under `gammaMeasure a r`. -/
theorem integrable_id_mul_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ x * Real.log x) (gammaMeasure a r) := by
  simpa using integrable_pow_mul_log_pow_gammaMeasure ha hr 1 1

/-- **First-order cross moment of the Gamma distribution**: for `a > 0` and `r > 0`,
`∫ x, x * log x ∂(gammaMeasure a r) = (a / r) * (ψ(a + 1) - log r)`. -/
theorem integral_id_mul_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x * Real.log x ∂gammaMeasure a r) = (a / r) * (Real.digamma (a + 1) - Real.log r) := by
  have h := integral_pow_mul_log_gammaMeasure ha hr 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h, Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne', hr.ne']

/-- **Centered Fisher-score covariance of the Gamma distribution**: for `a > 0` and `r > 0`,
`∫ x, (x - a / r) * (log x - (ψ(a) - log r)) ∂(gammaMeasure a r) = 1 / r`. -/
theorem integral_id_sub_mul_log_sub_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, (x - a / r) * (Real.log x - (Real.digamma a - Real.log r)) ∂gammaMeasure a r) =
      1 / r := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  let m : ℝ := a / r
  let ell : ℝ := Real.digamma a - Real.log r
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  have h1 : Integrable (fun x : ℝ ↦ x * Real.log x) (gammaMeasure a r) :=
    integrable_id_mul_log_gammaMeasure ha hr
  have h2 : Integrable (fun x : ℝ ↦ m * Real.log x) (gammaMeasure a r) :=
    (integrable_log_gammaMeasure' ha hr).const_mul m
  have h3 : Integrable (fun x : ℝ ↦ ell * x) (gammaMeasure a r) := hid.const_mul ell
  have h4 : Integrable (fun _ : ℝ ↦ m * ell) (gammaMeasure a r) := integrable_const _
  have h12_int : Integrable (fun x : ℝ ↦ x * Real.log x - m * Real.log x) (gammaMeasure a r) :=
    h1.sub h2
  have h123_int :
      Integrable (fun x : ℝ ↦ x * Real.log x - m * Real.log x - ell * x) (gammaMeasure a r) :=
    h12_int.sub h3
  have h12 : (∫ x, (x * Real.log x - m * Real.log x) ∂gammaMeasure a r) =
      (a / r) * (Real.digamma (a + 1) - Real.log r) - m * (Real.digamma a - Real.log r) := by
    rw [integral_sub h1 h2, integral_const_mul, integral_id_mul_log_gammaMeasure ha hr,
      integral_log_gammaMeasure' ha hr]
  have h123 : (∫ x, (x * Real.log x - m * Real.log x - ell * x) ∂gammaMeasure a r) =
      (a / r) * (Real.digamma (a + 1) - Real.log r) - m * (Real.digamma a - Real.log r) -
        ell * (a / r) := by
    rw [integral_sub h12_int h3, h12, integral_const_mul,
      TauCeti.Probability.integral_id_gammaMeasure ha hr]
  have hcongr : (fun x : ℝ ↦ (x - m) * (Real.log x - ell)) =
      fun x : ℝ ↦ (x * Real.log x - m * Real.log x - ell * x) + m * ell := by
    ext x
    ring
  rw [hcongr, integral_add h123_int h4, h123, integral_const, probReal_univ,
    smul_eq_mul, one_mul,
    Real.digamma_apply_add_one fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]]
  dsimp [m, ell]
  field_simp [ha.ne', hr.ne']
  ring

end ProbabilityTheory

end PaperLib
