/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.Rayleigh
public import PaperLib.Probability.MarcumQ.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.NoncentralChi.PDF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice
import TauCeti.Probability.Distributions.NoncentralChi.Gaussian
import TauCeti.Probability.Distributions.NoncentralChi.Moments

/-!
# The Rice Distribution and Half-Order Laguerre Function

This module develops the two-parameter Rice distribution `ProbabilityTheory.riceMeasure ν σ`
on `ℝ` with noncentrality parameter `ν ≥ 0` and scale parameter `σ > 0`, together with the
order-`1/2` Laguerre function `Real.laguerreHalf` governing its first moment, and connects its
upper-tail survival probability and cumulative distribution function to the canonical first-order
Marcum Q-function `ProbabilityTheory.marcumQ1` from `PaperLib.Probability.MarcumQ.Basic`.

For `0 ≤ ν` and `0 < σ`, `riceMeasure ν σ` has Lebesgue density
`(x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / (2 * σ ^ 2)) * besselI 0 (x * ν / σ ^ 2)` on `(0, ∞)`
and zero on `(-∞, 0]`; invalid parameters (`ν < 0` or `σ ≤ 0`) yield the zero measure. At valid
parameters, `ricePDFReal ν σ` vanishes from the right at `x = 0` and is continuous on all of `ℝ`.

We establish exact identifications of `riceMeasure ν σ` with the two-degree noncentral chi law
`TauCeti.Probability.noncentralChiMeasure 2 (ν.toNNReal / σ.toNNReal) σ`, with `rayleighMeasure σ`
at `ν = 0`, with the Euclidean norm of a spherical planar Gaussian vector, and with the coordinate
modulus of `TauCeti.Probability.properComplexGaussianMeasure`. We then prove probability
normalization, cumulative distribution and survival formulas in terms of
`ProbabilityTheory.marcumQ1`, the Poisson-Gamma series identity expressing the Rice mean via
`Real.laguerreHalf`, raw second moment and variance formulas, sharp two-sided mean and `L²`
concentration bounds, unit-second-moment asymptotic concentration as the shape parameter tends to
infinity, and parameter sharpness witnesses.

## Main declarations

* `Real.laguerreHalf`: order-`1/2` Laguerre function
  `L_{1/2}(x) = exp (x / 2) * ((1 - x) * besselI 0 (-x / 2) - x * besselI 1 (-x / 2))`, with
  `laguerreHalf_def`, `laguerreHalf_zero`, `laguerreHalf_neg`, `laguerreHalf_pos_of_nonpos`,
  `continuous_laguerreHalf`, `hasSum_poisson_gamma_three_halves`,
  `tsum_poisson_gamma_three_halves`, `sqrt_le_mul_laguerreHalf_neg`,
  `mul_laguerreHalf_neg_le_sqrt_add_one`, and `tendsto_sqrt_div_mul_laguerreHalf_neg_atTop`.
* `ProbabilityTheory.ricePDFReal`, `ProbabilityTheory.ricePDF`, `ProbabilityTheory.riceMeasure`,
  `ProbabilityTheory.riceProbabilityMeasure`: real and `ℝ≥0∞`-valued Rice densities, Borel
  measure, and bundled `ProbabilityMeasure ℝ`, together with continuity, measurability, and
  density transfer.
* `ProbabilityTheory.riceMeasure_eq_noncentralChiMeasure`,
  `ProbabilityTheory.riceMeasure_zero_noncentrality`,
  `ProbabilityTheory.riceMeasure_map_const_mul`,
  `ProbabilityTheory.map_norm_multivariateGaussian_eq_riceMeasure`,
  `ProbabilityTheory.map_norm_eval_properComplexGaussianMeasure_eq_riceMeasure`: exact bridges to
  noncentral chi, Rayleigh, planar Gaussian, and proper complex Gaussian laws.
* `ProbabilityTheory.isProbabilityMeasure_riceMeasure`,
  `ProbabilityTheory.measureReal_Ioi_riceMeasure`, `ProbabilityTheory.cdf_riceMeasure`,
  `ProbabilityTheory.integral_id_riceMeasure`, `ProbabilityTheory.integral_sq_riceMeasure`,
  `ProbabilityTheory.variance_id_riceMeasure`, `ProbabilityTheory.le_integral_id_riceMeasure`,
  `ProbabilityTheory.integral_sub_noncentrality_sq_riceMeasure_le`,
  `ProbabilityTheory.tendsto_integral_sub_one_sq_riceMeasure_unitSecondMoment`: probability
  normalization, Marcum CDF, Laguerre mean, variance, and `L²` concentration.

## Formalization notes

None.

## References

* Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, et
  al., *Reconfigurable Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices*,
  arXiv:2203.08184 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Order-`1/2` Laguerre function -/

namespace Real

/-- The order-`1/2` Laguerre function
`L_{1/2}(x) = exp (x / 2) * ((1 - x) * I₀(-x / 2) - x * I₁(-x / 2))`. -/
def laguerreHalf (x : ℝ) : ℝ :=
  exp (x / 2) * ((1 - x) * besselI 0 (-x / 2) - x * besselI 1 (-x / 2))

/-- Unfolding formula for `Real.laguerreHalf`. -/
theorem laguerreHalf_def (x : ℝ) :
    laguerreHalf x =
      exp (x / 2) * ((1 - x) * besselI 0 (-x / 2) - x * besselI 1 (-x / 2)) := by rfl

/-- At `x = 0`, the order-`1/2` Laguerre function equals `1`. -/
@[simp, grind =]
theorem laguerreHalf_zero : laguerreHalf 0 = 1 := by
  simp [laguerreHalf]

/-- Evaluation of `Real.laguerreHalf` at a negated argument `-κ`, displaying all positive Bessel
terms when `0 ≤ κ`. -/
theorem laguerreHalf_neg (κ : ℝ) :
    laguerreHalf (-κ) =
      exp (-κ / 2) * ((1 + κ) * besselI 0 (κ / 2) + κ * besselI 1 (κ / 2)) := by
  rw [laguerreHalf_def]
  have h1 : - -κ / 2 = κ / 2 := by ring
  have h2 : (-κ) / 2 = -κ / 2 := by ring
  rw [h1, h2]
  ring

/-- For every `x ≤ 0`, `Real.laguerreHalf x` is strictly positive. -/
theorem laguerreHalf_pos_of_nonpos {x : ℝ} (hx : x ≤ 0) : 0 < laguerreHalf x := by
  set κ := -x
  have hκ : 0 ≤ κ := neg_nonneg.mpr hx
  have hx_eq : x = -κ := (neg_neg x).symm
  rw [hx_eq, laguerreHalf_neg]
  have hI0 : 0 < besselI 0 (κ / 2) := besselI_zero_left_pos (κ / 2)
  have hI1 : 0 ≤ κ * besselI 1 (κ / 2) := by
    rcases hκ.eq_or_lt with h0 | hκ_pos
    · rw [← h0]; simp
    · exact mul_nonneg hκ_pos.le (besselI_pos (by norm_num) (half_pos hκ_pos)).le
  have hsum : 0 < (1 + κ) * besselI 0 (κ / 2) + κ * besselI 1 (κ / 2) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) hI0) hI1
  exact mul_pos (exp_pos _) hsum

/-- `Real.laguerreHalf` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_laguerreHalf : Continuous laguerreHalf := by
  rw [show laguerreHalf = fun x ↦
      exp (x / 2) * ((1 - x) * besselI 0 (-x / 2) - x * besselI 1 (-x / 2)) from
    funext laguerreHalf_def]
  have h0 : Continuous (besselI (0 : ℕ)) := continuous_besselI_natCast 0
  have h1 : Continuous (besselI (1 : ℕ)) := continuous_besselI_natCast 1
  simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
  fun_prop

private theorem integral_cos_pow_two_mul_neg_half_pi_half_pi (j : ℕ) :
    (∫ φ in (-π / 2)..(π / 2), cos φ ^ (2 * j)) =
      √π * Gamma ((j : ℝ) + 1 / 2) / (j.factorial : ℝ) := by
  induction j with
  | zero =>
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      Nat.cast_zero, zero_add, Gamma_one_half_eq, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [mul_self_sqrt pi_nonneg]
    ring
  | succ j ih =>
    have hpow : 2 * (j + 1) = 2 * j + 2 := by omega
    have hcos : cos (-π / 2) = 0 := by rw [neg_div, cos_neg, cos_pi_div_two]
    rw [hpow, integral_cos_pow, cos_pi_div_two, hcos, zero_pow (by omega), zero_mul, zero_mul,
      sub_self, zero_div, zero_add, ih]
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
    have hgam : Gamma ((↑(j + 1) : ℝ) + 1 / 2) =
        ((j : ℝ) + 1 / 2) * Gamma ((j : ℝ) + 1 / 2) := by
      have harg : (↑(j + 1) : ℝ) + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [harg, Gamma_add_one hj_pos.ne']
    rw [hgam, Nat.factorial_succ]
    push_cast
    field_simp

private theorem hasSum_two_mul_add_one_mul_pow_div_factorial (z : ℝ) :
    HasSum (fun j : ℕ ↦ (2 * (j : ℝ) + 1) * z ^ j / (j.factorial : ℝ))
      ((1 + 2 * z) * exp z) := by
  have hexp : HasSum (fun j : ℕ ↦ z ^ j / (j.factorial : ℝ)) (exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hshift : HasSum (fun j : ℕ ↦ 2 * (j : ℝ) * z ^ j / (j.factorial : ℝ))
      (2 * z * exp z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
      zero_div, sub_zero]
    refine (hexp.mul_left (2 * z)).congr_fun fun j ↦ ?_
    rw [Nat.factorial_succ]
    push_cast
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj1]
    ring
  have hsum : HasSum (fun j : ℕ ↦ (2 * (j : ℝ) + 1) * z ^ j / (j.factorial : ℝ))
      (exp z + 2 * z * exp z) := (hexp.add hshift).congr_fun fun j ↦ by ring
  rwa [show exp z + 2 * z * exp z = (1 + 2 * z) * exp z by ring] at hsum

private theorem laguerreHalf_neg_eq_intervalIntegral (u : ℝ) :
    π * laguerreHalf (-u) =
      exp (-u) * ∫ φ in (-π / 2)..(π / 2),
        (1 + 2 * u * cos φ ^ 2) * exp (u * cos φ ^ 2) := by
  have hI0 := integral_exp_mul_cos_mul_cos (u / 2) 0
  have hI1 := integral_exp_mul_cos_mul_cos (u / 2) 1
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one, Nat.cast_one, one_mul] at hI0 hI1
  have hcomb : 2 * π * ((1 + u) * besselI 0 (u / 2) + u * besselI 1 (u / 2)) =
      ∫ θ in -π..π, exp (u / 2 * cos θ) * (1 + u + u * cos θ) := by
    have hcont0 : IntervalIntegrable (fun θ ↦ exp (u / 2 * cos θ)) volume (-π) π :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hcont1 : IntervalIntegrable (fun θ ↦ exp (u / 2 * cos θ) * cos θ) volume (-π) π :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin : (∫ θ in -π..π, exp (u / 2 * cos θ) * (1 + u + u * cos θ)) =
        (1 + u) * (∫ θ in -π..π, exp (u / 2 * cos θ)) +
          u * (∫ θ in -π..π, exp (u / 2 * cos θ) * cos θ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hcont0.const_mul _) (hcont1.const_mul _)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    rw [hlin, hI0, hI1]
    ring
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun φ ↦ (1 + 2 * u * cos φ ^ 2) * exp (u * cos φ ^ 2))
    (a := -π) (b := π) (by norm_num : (2⁻¹ : ℝ) ≠ 0)
  have hrew : (∫ θ in -π..π,
      (1 + 2 * u * cos (2⁻¹ * θ) ^ 2) * exp (u * cos (2⁻¹ * θ) ^ 2)) =
      exp (u / 2) * ∫ θ in -π..π, exp (u / 2 * cos θ) * (1 + u + u * cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcos : cos θ = 2 * cos (2⁻¹ * θ) ^ 2 - 1 := by
      have h2 : θ = 2 * (2⁻¹ * θ) := by ring
      conv_lhs => rw [h2, cos_two_mul]
    have hexp_eq : exp (u * cos (2⁻¹ * θ) ^ 2) =
        exp (u / 2) * exp (u / 2 * cos θ) := by
      rw [← exp_add, hcos]
      congr 1
      ring
    rw [hexp_eq, hcos]
    ring
  have ha : 2⁻¹ * -π = -π / 2 := by ring
  have hb : 2⁻¹ * π = π / 2 := by ring
  rw [hrew, hcomb.symm, smul_eq_mul, inv_inv, ha, hb] at hsub
  have hhalf : (∫ φ in (-π / 2)..(π / 2), (1 + 2 * u * cos φ ^ 2) * exp (u * cos φ ^ 2)) =
      exp (u / 2) * (π * ((1 + u) * besselI 0 (u / 2) + u * besselI 1 (u / 2))) := by
    linarith [hsub]
  rw [laguerreHalf_neg, hhalf]
  have hexp_prod : exp (-u) * exp (u / 2) = exp (-u / 2) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    π * (exp (-u / 2) * ((1 + u) * besselI 0 (u / 2) + u * besselI 1 (u / 2)))
        = exp (-u / 2) * (π * ((1 + u) * besselI 0 (u / 2) + u * besselI 1 (u / 2))) := by ring
    _ = (exp (-u) * exp (u / 2)) *
          (π * ((1 + u) * besselI 0 (u / 2) + u * besselI 1 (u / 2))) := by rw [hexp_prod]
    _ = exp (-u) *
          (exp (u / 2) * (π * ((1 + u) * besselI 0 (u / 2) + u * besselI 1 (u / 2)))) := by ring

/-- **Poisson-Gamma series for `Real.laguerreHalf`.** For every `u : ℝ`, the Poisson-weighted
half-integer Gamma ratio series sums to `(√π / 2) * laguerreHalf (-u)`. -/
theorem hasSum_poisson_gamma_three_halves (u : ℝ) :
    HasSum (fun j : ℕ ↦ (exp (-u) * u ^ j / (j.factorial : ℝ)) *
      (Gamma ((j : ℝ) + 3 / 2) / Gamma ((j : ℝ) + 1)))
      (√π / 2 * laguerreHalf (-u)) := by
  let F : ℕ → C(ℝ, ℝ) := fun j ↦
    ⟨fun φ ↦ (2 * (j : ℝ) + 1) * (u * cos φ ^ 2) ^ j / (j.factorial : ℝ), by fun_prop⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨uIcc (-π / 2) (π / 2), isCompact_uIcc⟩
  have hMaj : Summable fun j : ℕ ↦ (2 * (j : ℝ) + 1) * |u| ^ j / (j.factorial : ℝ) :=
    (hasSum_two_mul_add_one_mul_pow_div_factorial |u|).summable
  have hNorm : Summable fun j : ℕ ↦ ‖(F j).restrict K‖ := by
    refine Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) (fun j ↦ ?_) hMaj
    refine ContinuousMap.norm_le _ (by positivity) |>.mpr fun x ↦ ?_
    simp only [ContinuousMap.restrict_apply, F, ContinuousMap.coe_mk, Real.norm_eq_abs,
      abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have h2j : |2 * (j : ℝ) + 1| = 2 * (j : ℝ) + 1 := abs_of_pos (by positivity)
    have hcos : |cos (x : ℝ)| ^ 2 ≤ 1 := by
      rw [sq_abs]
      exact Real.cos_sq_le_one (x : ℝ)
    have hpow : (|u| * |cos (x : ℝ)| ^ 2) ^ j ≤ |u| ^ j := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg u) j)
        (pow_le_one₀ (sq_nonneg _) hcos)
    rw [h2j]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
  have hInt := intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    (a := -π / 2) (b := π / 2) hNorm
  have hRHS : (∫ φ in (-π / 2)..(π / 2), ∑' j : ℕ, F j φ) =
      ∫ φ in (-π / 2)..(π / 2), (1 + 2 * u * cos φ ^ 2) * exp (u * cos φ ^ 2) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hsum := (hasSum_two_mul_add_one_mul_pow_div_factorial (u * cos φ ^ 2)).tsum_eq
    simpa [F, mul_assoc] using hsum
  rw [hRHS] at hInt
  have hInt' := hInt.mul_left (exp (-u) / (2 * √π))
  have hval : exp (-u) / (2 * √π) *
      (∫ φ in (-π / 2)..(π / 2), (1 + 2 * u * cos φ ^ 2) * exp (u * cos φ ^ 2)) =
      √π / 2 * laguerreHalf (-u) := by
    have hsqrt_ne : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    calc
      exp (-u) / (2 * √π) *
          ∫ φ in (-π / 2)..(π / 2), (1 + 2 * u * cos φ ^ 2) * exp (u * cos φ ^ 2)
          = (exp (-u) * ∫ φ in (-π / 2)..(π / 2),
              (1 + 2 * u * cos φ ^ 2) * exp (u * cos φ ^ 2)) / (2 * √π) := by ring
      _ = (π * laguerreHalf (-u)) / (2 * √π) := by rw [← laguerreHalf_neg_eq_intervalIntegral]
      _ = ((√π * √π) * laguerreHalf (-u)) / (2 * √π) := by rw [mul_self_sqrt pi_nonneg]
      _ = √π / 2 * laguerreHalf (-u) := by field_simp [hsqrt_ne]
  rw [hval] at hInt'
  refine hInt'.congr_fun fun j ↦ ?_
  have hFj : (∫ φ in (-π / 2)..(π / 2), F j φ) =
      (2 * (j : ℝ) + 1) * u ^ j / (j.factorial : ℝ) *
        (√π * Gamma ((j : ℝ) + 1 / 2) / (j.factorial : ℝ)) := by
    have hrew : (fun φ ↦ F j φ) = fun φ ↦
        ((2 * (j : ℝ) + 1) * u ^ j / (j.factorial : ℝ)) * cos φ ^ (2 * j) := by
      funext φ
      simp only [F, ContinuousMap.coe_mk, mul_pow, ← pow_mul]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_neg_half_pi_half_pi]
  rw [hFj]
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
  have hgam32 : Gamma ((j : ℝ) + 3 / 2) = ((j : ℝ) + 1 / 2) * Gamma ((j : ℝ) + 1 / 2) := by
    have harg : (j : ℝ) + 3 / 2 = ((j : ℝ) + 1 / 2) + 1 := by ring
    rw [harg, Gamma_add_one hj_pos.ne']
  have hgam1 : Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := Gamma_nat_eq_factorial j
  have hsqrt_ne : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hgam32, hgam1]
  field_simp [hsqrt_ne, hfac_ne]

/-- Closed-form sum of the Poisson-Gamma `3/2` series in terms of `Real.laguerreHalf`. -/
theorem tsum_poisson_gamma_three_halves (u : ℝ) :
    (∑' j : ℕ, (exp (-u) * u ^ j / (j.factorial : ℝ)) *
      (Gamma ((j : ℝ) + 3 / 2) / Gamma ((j : ℝ) + 1))) =
      √π / 2 * laguerreHalf (-u) :=
  (hasSum_poisson_gamma_three_halves u).tsum_eq

end Real

/-! ### 2. Rice density, Borel measure, and global continuity -/

namespace ProbabilityTheory

open Real

variable {ν σ c x : ℝ}

/-- The real-valued Rice probability density function with noncentrality parameter `ν` and scale
parameter `σ`: equal to `(x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / (2 * σ ^ 2)) * I₀(x * ν / σ ^ 2)`
for `0 ≤ ν`, `0 < σ`, and `0 < x`, and `0` otherwise. -/
def ricePDFReal (ν σ x : ℝ) : ℝ :=
  if 0 ≤ ν ∧ 0 < σ ∧ 0 < x then
    (x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / (2 * σ ^ 2)) * besselI 0 (x * ν / σ ^ 2)
  else 0

/-- The `ℝ≥0∞`-valued Rice density with noncentrality `ν` and scale `σ`. -/
def ricePDF (ν σ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ricePDFReal ν σ x)

/-- The Rice Borel measure on `ℝ` with noncentrality `ν` and scale `σ`. -/
def riceMeasure (ν σ : ℝ) : Measure ℝ :=
  volume.withDensity (ricePDF ν σ)

/-- Unfolding formula for `ricePDFReal`. -/
theorem ricePDFReal_def (ν σ x : ℝ) :
    ricePDFReal ν σ x =
      if 0 ≤ ν ∧ 0 < σ ∧ 0 < x then
        (x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / (2 * σ ^ 2)) * besselI 0 (x * ν / σ ^ 2)
      else 0 := by rfl

/-- `ricePDF` is `ENNReal.ofReal` of `ricePDFReal`. -/
theorem ricePDF_eq_ofReal (ν σ x : ℝ) :
    ricePDF ν σ x = ENNReal.ofReal (ricePDFReal ν σ x) := by rfl

/-- Unfolding formula expressing `riceMeasure ν σ` as Lebesgue measure weighted by
`ricePDF ν σ`. -/
theorem riceMeasure_def (ν σ : ℝ) :
    riceMeasure ν σ = volume.withDensity (ricePDF ν σ) := by rfl

@[simp, grind =]
theorem ricePDFReal_of_pos (hν : 0 ≤ ν) (hσ : 0 < σ) (hx : 0 < x) :
    ricePDFReal ν σ x =
      (x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / (2 * σ ^ 2)) * besselI 0 (x * ν / σ ^ 2) := by
  simp [ricePDFReal, hν, hσ, hx]

@[simp, grind =]
theorem ricePDFReal_of_nonpos (hx : x ≤ 0) : ricePDFReal ν σ x = 0 := by
  simp [ricePDFReal, not_lt.mpr hx]

@[simp, grind =]
theorem ricePDFReal_of_scale_nonpos (hσ : σ ≤ 0) : ricePDFReal ν σ x = 0 := by
  simp [ricePDFReal, not_lt.mpr hσ]

@[simp, grind =]
theorem ricePDFReal_of_neg_noncentrality (hν : ν < 0) : ricePDFReal ν σ x = 0 := by
  simp [ricePDFReal, not_le.mpr hν]

@[simp, grind =]
theorem ricePDF_of_pos (hν : 0 ≤ ν) (hσ : 0 < σ) (hx : 0 < x) :
    ricePDF ν σ x = ENNReal.ofReal
      ((x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / (2 * σ ^ 2)) * besselI 0 (x * ν / σ ^ 2)) := by
  rw [ricePDF_eq_ofReal, ricePDFReal_of_pos hν hσ hx]

@[simp, grind =]
theorem ricePDF_of_nonpos (hx : x ≤ 0) : ricePDF ν σ x = 0 := by
  rw [ricePDF_eq_ofReal, ricePDFReal_of_nonpos hx, ENNReal.ofReal_zero]

@[simp, grind =]
theorem ricePDF_of_scale_nonpos (hσ : σ ≤ 0) : ricePDF ν σ x = 0 := by
  rw [ricePDF_eq_ofReal, ricePDFReal_of_scale_nonpos hσ, ENNReal.ofReal_zero]

@[simp, grind =]
theorem ricePDF_of_neg_noncentrality (hν : ν < 0) : ricePDF ν σ x = 0 := by
  rw [ricePDF_eq_ofReal, ricePDFReal_of_neg_noncentrality hν, ENNReal.ofReal_zero]

@[simp, grind =]
theorem riceMeasure_of_scale_nonpos (hσ : σ ≤ 0) : riceMeasure ν σ = 0 := by
  have hpdf : ricePDF ν σ = 0 := funext fun y ↦ ricePDF_of_scale_nonpos hσ
  rw [riceMeasure_def, hpdf, withDensity_zero]

@[simp, grind =]
theorem riceMeasure_of_neg_noncentrality (hν : ν < 0) : riceMeasure ν σ = 0 := by
  have hpdf : ricePDF ν σ = 0 := funext fun y ↦ ricePDF_of_neg_noncentrality hν
  rw [riceMeasure_def, hpdf, withDensity_zero]

/-- The real-valued Rice density is everywhere nonnegative. -/
theorem ricePDFReal_nonneg (ν σ x : ℝ) : 0 ≤ ricePDFReal ν σ x := by
  rw [ricePDFReal_def]
  split_ifs with h
  · obtain ⟨_, hσ, hx⟩ := h
    have hI : 0 < besselI 0 (x * ν / σ ^ 2) := besselI_zero_left_pos _
    positivity
  · exact le_rfl

/-- At valid parameters `0 ≤ ν` and `0 < σ`, `ricePDFReal ν σ x > 0` holds iff `0 < x`. -/
theorem ricePDFReal_pos_iff (hν : 0 ≤ ν) (hσ : 0 < σ) :
    0 < ricePDFReal ν σ x ↔ 0 < x := by
  constructor
  · contrapose!; intro hx; rw [ricePDFReal_of_nonpos hx]
  · intro hx
    rw [ricePDFReal_of_pos hν hσ hx]
    have hI : 0 < besselI 0 (x * ν / σ ^ 2) := besselI_zero_left_pos _
    positivity

@[simp, grind =]
theorem toReal_ricePDF (ν σ x : ℝ) : (ricePDF ν σ x).toReal = ricePDFReal ν σ x :=
  ENNReal.toReal_ofReal (ricePDFReal_nonneg ν σ x)

/-- `ricePDFReal` is jointly Borel measurable on `ℝ × ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_ricePDFReal :
    Measurable fun p : ℝ × ℝ × ℝ ↦ ricePDFReal p.1 p.2.1 p.2.2 := by
  simp_rw [ricePDFReal_def]
  have hI0 : Continuous (besselI (0 : ℕ)) := continuous_besselI_natCast 0
  simp only [Nat.cast_zero] at hI0
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_Ici.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage (measurable_fst.comp measurable_snd)).inter
        (measurableSet_Ioi.preimage (measurable_snd.comp measurable_snd)))
  · exact ((by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦
      (p.2.2 / p.2.1 ^ 2) * exp (-(p.2.2 ^ 2 + p.1 ^ 2) / (2 * p.2.1 ^ 2)))).mul
      (hI0.measurable.comp (by fun_prop))

/-- `ricePDFReal ν σ` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_ricePDFReal (ν σ : ℝ) : Measurable (ricePDFReal ν σ) :=
  measurable_uncurry_ricePDFReal.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

@[fun_prop]
theorem measurable_uncurry_ricePDF :
    Measurable fun p : ℝ × ℝ × ℝ ↦ ricePDF p.1 p.2.1 p.2.2 :=
  measurable_uncurry_ricePDFReal.ennreal_ofReal

/-- `ricePDF ν σ` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_ricePDF (ν σ : ℝ) : Measurable (ricePDF ν σ) :=
  (measurable_ricePDFReal ν σ).ennreal_ofReal

/-- For all `ν σ : ℝ`, `ricePDFReal ν σ` is continuous on the entire real line `ℝ` (including
across `x = 0`). -/
@[fun_prop]
theorem continuous_ricePDFReal (ν σ : ℝ) : Continuous (ricePDFReal ν σ) := by
  by_cases hparam : 0 ≤ ν ∧ 0 < σ
  · obtain ⟨hν, hσ⟩ := hparam
    have hI0 : Continuous (besselI (0 : ℕ)) := continuous_besselI_natCast 0
    simp only [Nat.cast_zero] at hI0
    have hEq : ricePDFReal ν σ = fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else
        (x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / (2 * σ ^ 2)) * besselI 0 (x * ν / σ ^ 2) := by
      ext x
      rcases le_or_gt x 0 with hx | hx
      · simp [hx]
      · simp [not_le.mpr hx, ricePDFReal_of_pos hν hσ hx]
    rw [hEq]
    refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    simp [hx]
  · have hEq : ricePDFReal ν σ = fun _ ↦ 0 := by
      ext x
      rw [ricePDFReal_def, ite_eq_right]
      exact fun h ↦ hparam ⟨h.1, h.2.1⟩
    rw [hEq]
    exact continuous_const

/-- The Rice measure family `(ν, σ) ↦ riceMeasure ν σ` is Giry measurable. -/
@[fun_prop]
theorem measurable_riceMeasure : Measurable fun p : ℝ × ℝ ↦ riceMeasure p.1 p.2 := by
  refine measurable_withDensity (μ := volume) ?_
  exact measurable_uncurry_ricePDF.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is Bochner integrable under `riceMeasure ν σ` iff its
product with `ricePDFReal ν σ` is Lebesgue integrable. -/
theorem integrable_riceMeasure_iff (ν σ : ℝ) {g : ℝ → E} :
    Integrable g (riceMeasure ν σ) ↔ Integrable (fun x ↦ ricePDFReal ν σ x • g x) := by
  rw [riceMeasure_def, funext (ricePDF_eq_ofReal ν σ)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_ricePDFReal ν σ).aemeasurable (ae_of_all _ (ricePDFReal_nonneg ν σ))

/-- **Integral transfer.** Integration against `riceMeasure ν σ` equals Lebesgue integration
weighted by `ricePDFReal ν σ`. -/
theorem integral_riceMeasure_eq (ν σ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂riceMeasure ν σ = ∫ x, ricePDFReal ν σ x • g x := by
  rw [riceMeasure_def, funext (ricePDF_eq_ofReal ν σ)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_ricePDFReal ν σ).aemeasurable (ae_of_all _ (ricePDFReal_nonneg ν σ)) g

end Transfer

section HasPDF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with law `riceMeasure ν σ` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_riceMeasure (hX : HasLaw X (riceMeasure ν σ) P) :
    HasPDF X P volume := by
  rw [riceMeasure_def] at hX
  exact hX.hasPDF (measurable_ricePDF ν σ).aemeasurable

/-- The Lebesgue density of a random variable with law `riceMeasure ν σ` agrees a.e. with
`ricePDF ν σ`. -/
theorem pdf_eq_ricePDF_of_hasLaw_riceMeasure (hX : HasLaw X (riceMeasure ν σ) P) :
    pdf X P volume =ᵐ[volume] ricePDF ν σ := by
  rw [riceMeasure_def] at hX
  exact hX.pdf_eq (measurable_ricePDF ν σ).aemeasurable

/-- The Radon-Nikodym derivative of `riceMeasure ν σ` with respect to Lebesgue measure agrees a.e.
with `ricePDF ν σ`. -/
theorem rnDeriv_riceMeasure (ν σ : ℝ) :
    (riceMeasure ν σ).rnDeriv volume =ᵐ[volume] ricePDF ν σ := by
  rw [riceMeasure_def]
  exact Measure.rnDeriv_withDensity volume (measurable_ricePDF ν σ)

end HasPDF

/-! ### 3. Bridges to noncentral chi, Rayleigh, planar Gaussian, and proper complex Gaussian -/

/-- For `0 ≤ ν`, `ricePDFReal ν σ` coincides pointwise on `ℝ` with the two-degree noncentral chi
density `TauCeti.Probability.noncentralChiPDFReal 2 (ν.toNNReal / σ.toNNReal) σ`. -/
theorem ricePDFReal_eq_noncentralChiPDFReal {ν : ℝ} (hν : 0 ≤ ν) (σ x : ℝ) :
    ricePDFReal ν σ x =
      TauCeti.Probability.noncentralChiPDFReal 2 (ν.toNNReal / σ.toNNReal) σ x := by
  by_cases hσ : 0 < σ
  · rcases le_or_gt x 0 with hx | hx
    · rw [ricePDFReal_of_nonpos hx, TauCeti.Probability.noncentralChiPDFReal_of_nonpos hx]
    · rw [ricePDFReal_of_pos hν hσ hx,
        TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI ν.toNNReal hσ hx,
        Real.coe_toNNReal ν hν]
  · rw [ricePDFReal_of_scale_nonpos (not_lt.mp hσ),
      TauCeti.Probability.noncentralChiPDFReal_of_scale_nonpos (not_lt.mp hσ)]

/-- **Noncentral chi identification.** For `0 ≤ ν` and every `σ : ℝ`, `riceMeasure ν σ` equals
`TauCeti.Probability.noncentralChiMeasure 2 (ν.toNNReal / σ.toNNReal) σ`. -/
theorem riceMeasure_eq_noncentralChiMeasure {ν : ℝ} (hν : 0 ≤ ν) (σ : ℝ) :
    riceMeasure ν σ =
      TauCeti.Probability.noncentralChiMeasure 2 (ν.toNNReal / σ.toNNReal) σ := by
  by_cases hσ : 0 < σ
  · rw [riceMeasure_def, TauCeti.Probability.noncentralChiMeasure_eq_withDensity two_pos hσ]
    congr 1
    funext x
    rw [ricePDF_eq_ofReal, TauCeti.Probability.noncentralChiPDF_eq_ofReal,
      ricePDFReal_eq_noncentralChiPDFReal hν σ x]
  · rw [riceMeasure_of_scale_nonpos (not_lt.mp hσ),
      TauCeti.Probability.noncentralChiMeasure_of_scale_nonpos (not_lt.mp hσ)]

/-- At zero noncentrality `ν = 0`, `ricePDFReal 0 σ` reduces to `rayleighPDFReal σ`. -/
@[simp]
theorem ricePDFReal_zero_noncentrality (σ x : ℝ) :
    ricePDFReal 0 σ x = rayleighPDFReal σ x := by
  by_cases hσ : 0 < σ
  · rcases le_or_gt x 0 with hx | hx
    · simp [hx]
    · simp [ricePDFReal_of_pos le_rfl hσ hx, rayleighPDFReal_of_pos hσ hx]
  · simp [not_lt.mp hσ]

@[simp]
theorem ricePDF_zero_noncentrality (σ x : ℝ) : ricePDF 0 σ x = rayleighPDF σ x := by
  rw [ricePDF_eq_ofReal, rayleighPDF_eq_ofReal, ricePDFReal_zero_noncentrality]

/-- **Rayleigh specialization.** At `ν = 0`, `riceMeasure 0 σ` equals `rayleighMeasure σ` for all
`σ : ℝ`. -/
@[simp]
theorem riceMeasure_zero_noncentrality (σ : ℝ) : riceMeasure 0 σ = rayleighMeasure σ := by
  rw [riceMeasure_def, rayleighMeasure_def, funext (ricePDF_zero_noncentrality σ)]

/-- Positive scaling multiplies both the Rice noncentrality and scale parameters by `c > 0`. -/
@[simp]
theorem riceMeasure_map_const_mul (hc : 0 < c) (ν σ : ℝ) :
    (riceMeasure ν σ).map (fun x ↦ c * x) = riceMeasure (c * ν) (c * σ) := by
  rcases lt_or_ge ν 0 with hν | hν
  · rw [riceMeasure_of_neg_noncentrality hν,
      riceMeasure_of_neg_noncentrality (mul_neg_of_pos_of_neg hc hν), Measure.map_zero]
  · by_cases hσ : 0 < σ
    · have hcν : 0 ≤ c * ν := mul_nonneg hc.le hν
      rw [riceMeasure_eq_noncentralChiMeasure hν σ,
        riceMeasure_eq_noncentralChiMeasure hcν (c * σ),
        TauCeti.Probability.noncentralChiMeasure_map_const_mul hc]
      refine congr_arg (fun δ ↦ TauCeti.Probability.noncentralChiMeasure 2 δ (c * σ)) ?_
      apply NNReal.eq
      simp [Real.coe_toNNReal _ hν, Real.coe_toNNReal _ hσ.le, Real.coe_toNNReal _ hcν,
        Real.coe_toNNReal _ (mul_pos hc hσ).le, mul_div_mul_left _ _ hc.ne']
    · rw [riceMeasure_of_scale_nonpos (not_lt.mp hσ),
        riceMeasure_of_scale_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hσ)),
        Measure.map_zero]

/-- **Planar spherical Gaussian radial law.** The Euclidean norm of a planar Gaussian vector with
mean `m : EuclideanSpace ℝ (Fin 2)` and covariance `σ ^ 2 • 1` (`0 < σ`) has law
`riceMeasure ‖m‖ σ`. -/
theorem map_norm_multivariateGaussian_eq_riceMeasure (m : EuclideanSpace ℝ (Fin 2))
    {σ : ℝ} (hσ : 0 < σ) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map (fun z ↦ ‖z‖) =
      riceMeasure ‖m‖ σ := by
  rw [TauCeti.Probability.map_norm_multivariateGaussian_noncentral_of_scale m hσ,
    riceMeasure_eq_noncentralChiMeasure (norm_nonneg m) σ,
    show ‖m‖.toNNReal = ‖m‖₊ from NNReal.eq (Real.coe_toNNReal _ (norm_nonneg m)),
    Fintype.card_fin, Nat.cast_ofNat]

/-- Random-variable form of `map_norm_multivariateGaussian_eq_riceMeasure`. -/
theorem HasLaw.norm_multivariateGaussian_riceMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {m : EuclideanSpace ℝ (Fin 2)}
    {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P) :
    HasLaw (fun ω ↦ ‖X ω‖) (riceMeasure ‖m‖ σ) P :=
  (HasLaw.mk (by fun_prop) (map_norm_multivariateGaussian_eq_riceMeasure m hσ)).fun_comp hX

section ProperComplex

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Proper complex Gaussian coordinate modulus.** Under a positive-semidefinite covariance `C`
with `0 < (C i i).re`, the `i`th coordinate modulus of `properComplexGaussianMeasure m C` has law
`riceMeasure ‖m i‖ √((C i i).re / 2)`. -/
theorem map_norm_eval_properComplexGaussianMeasure_eq_riceMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) (hi : 0 < (C i i).re) :
    (TauCeti.Probability.properComplexGaussianMeasure m C).map (fun z ↦ ‖z i‖) =
      riceMeasure ‖m i‖ √((C i i).re / 2) := by
  rw [TauCeti.Probability.map_norm_eval_properComplexGaussianMeasure m hC i hi,
    riceMeasure_eq_noncentralChiMeasure (norm_nonneg (m i)),
    show ‖m i‖.toNNReal = ‖m i‖₊ from NNReal.eq (Real.coe_toNNReal _ (norm_nonneg (m i)))]

/-- Random-variable form of `map_norm_eval_properComplexGaussianMeasure_eq_riceMeasure`. -/
theorem HasLaw.norm_eval_properComplexGaussianMeasure_riceMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure m C) P)
    (hC : C.PosSemidef) (i : ι) (hi : 0 < (C i i).re) :
    HasLaw (fun ω ↦ ‖Z ω i‖) (riceMeasure ‖m i‖ √((C i i).re / 2)) P :=
  (HasLaw.mk (by fun_prop : Measurable fun z : ι → ℂ ↦ ‖z i‖).aemeasurable
    (map_norm_eval_properComplexGaussianMeasure_eq_riceMeasure m hC i hi)).fun_comp hZ

end ProperComplex

/-! ### 4. Probability normalization, support, and CDF via `ProbabilityTheory.marcumQ1` -/

/-- For `0 ≤ ν` and `0 < σ`, `riceMeasure ν σ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    IsProbabilityMeasure (riceMeasure ν σ) := by
  rw [riceMeasure_eq_noncentralChiMeasure hν σ]
  exact TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure two_pos.le hσ

/-- `riceMeasure ν σ` is a Borel probability measure iff `0 ≤ ν` and `0 < σ`. -/
@[simp, grind =]
theorem isProbabilityMeasure_riceMeasure_iff {ν σ : ℝ} :
    IsProbabilityMeasure (riceMeasure ν σ) ↔ 0 ≤ ν ∧ 0 < σ := by
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · by_contra hν
      rw [riceMeasure_of_neg_noncentrality (not_le.mp hν)] at hp
      exact not_isProbabilityMeasure_zero hp
    · by_contra hσ
      rw [riceMeasure_of_scale_nonpos (not_lt.mp hσ)] at hp
      exact not_isProbabilityMeasure_zero hp
  · rintro ⟨hν, hσ⟩
    exact isProbabilityMeasure_riceMeasure hν hσ

/-- Every Rice measure is finite (including the zero measure at invalid parameters). -/
instance instIsFiniteMeasureRiceMeasure (ν σ : ℝ) : IsFiniteMeasure (riceMeasure ν σ) := by
  rcases lt_or_ge ν 0 with hν | hν
  · rw [riceMeasure_of_neg_noncentrality hν]; infer_instance
  · by_cases hσ : 0 < σ
    · let _ := isProbabilityMeasure_riceMeasure hν hσ; infer_instance
    · rw [riceMeasure_of_scale_nonpos (not_lt.mp hσ)]; infer_instance

/-- Every Rice measure is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_riceMeasure (ν σ : ℝ) : NullSingletonClass (riceMeasure ν σ) := by
  rw [riceMeasure_def]
  infer_instance

/-- Every Rice measure assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem riceMeasure_Iic_zero (ν σ : ℝ) : riceMeasure ν σ (Iic 0) = 0 := by
  rw [riceMeasure_def, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ricePDF_of_nonpos hx

/-- Every Rice measure `riceMeasure ν σ` is concentrated on `(0, ∞)` (including the zero
measure at invalid parameters). -/
theorem ae_pos_riceMeasure (ν σ : ℝ) :
    ∀ᵐ x ∂riceMeasure ν σ, 0 < x := by
  rw [ae_iff, show {a : ℝ | ¬0 < a} = Iic 0 from Set.ext fun _ ↦ not_lt]
  exact riceMeasure_Iic_zero ν σ

/-- Bundled Rice probability measure on `ℝ` for `0 ≤ ν` and `0 < σ`. -/
def riceProbabilityMeasure (ν σ : ℝ) (hν : 0 ≤ ν) (hσ : 0 < σ) : ProbabilityMeasure ℝ :=
  ⟨riceMeasure ν σ, isProbabilityMeasure_riceMeasure hν hσ⟩

/-- Unfolding formula for `riceProbabilityMeasure`. -/
theorem riceProbabilityMeasure_def (ν σ : ℝ) (hν : 0 ≤ ν) (hσ : 0 < σ) :
    riceProbabilityMeasure ν σ hν hσ =
      ⟨riceMeasure ν σ, isProbabilityMeasure_riceMeasure hν hσ⟩ := by rfl

@[simp, grind =]
theorem coe_riceProbabilityMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    ((riceProbabilityMeasure ν σ hν hσ : ProbabilityMeasure ℝ) : Measure ℝ) =
      riceMeasure ν σ := by rfl

/-- `ricePDFReal ν σ` is Lebesgue integrable for all `ν σ : ℝ`. -/
theorem integrable_ricePDFReal (ν σ : ℝ) : Integrable (ricePDFReal ν σ) := by
  simpa [smul_eq_mul, mul_one] using
    (integrable_riceMeasure_iff ν σ (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)

/-- At valid parameters `0 ≤ ν` and `0 < σ`, `ricePDFReal ν σ` integrates to `1` over `ℝ`. -/
theorem integral_ricePDFReal {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    ∫ x, ricePDFReal ν σ x = 1 := by
  let _ := isProbabilityMeasure_riceMeasure hν hσ
  have h := (integral_riceMeasure_eq ν σ (fun _ : ℝ ↦ (1 : ℝ))).symm
  simpa [smul_eq_mul, mul_one] using h

private theorem setIntegral_ricePDFReal (ν σ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, ricePDFReal ν σ x = (riceMeasure ν σ).real s := by
  rw [← integral_indicator hs, ← integral_indicator_one hs, integral_riceMeasure_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx]

private theorem marcumQ1_of_nonpos_aux {a b : ℝ} (hb : b ≤ 0) :
    ProbabilityTheory.marcumQ1 a b = 1 := by
  rcases lt_or_eq_of_le hb with h | rfl
  · exact ProbabilityTheory.marcumQ1_of_neg h
  · exact ProbabilityTheory.marcumQ1_zero_right a

/-- **Upper-tail survival formula.** For `0 ≤ ν`, `0 < σ`, and every `x : ℝ`,
`(riceMeasure ν σ).real (Ioi x) = ProbabilityTheory.marcumQ1 (ν / σ) (x / σ)`. -/
theorem measureReal_Ioi_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) (x : ℝ) :
    (riceMeasure ν σ).real (Ioi x) = ProbabilityTheory.marcumQ1 (ν / σ) (x / σ) := by
  let _ := isProbabilityMeasure_riceMeasure hν hσ
  rcases le_or_gt x 0 with hx | hx
  · have hxσ : x / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hσ.le
    rw [marcumQ1_of_nonpos_aux hxσ, ← compl_Iic, measureReal_compl measurableSet_Iic]
    have hsub : Iic x ⊆ Iic 0 := Iic_subset_Iic.mpr hx
    have hzero : riceMeasure ν σ (Iic x) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (riceMeasure_Iic_zero ν σ).le)
    simp [measureReal_def, hzero]
  · have hxσ : 0 < x / σ := div_pos hx hσ
    have hνσ : 0 ≤ ν / σ := div_nonneg hν hσ.le
    have hmap : riceMeasure ν σ = (riceMeasure (ν / σ) 1).map (fun t ↦ σ * t) := by
      rw [riceMeasure_map_const_mul hσ, mul_div_cancel₀ ν hσ.ne', mul_one]
    have hpre : (fun t : ℝ ↦ σ * t) ⁻¹' Ioi x = Ioi (x / σ) := by
      ext t; simp [div_lt_iff₀' hσ]
    rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre,
      ← setIntegral_ricePDFReal (ν / σ) 1 measurableSet_Ioi,
      ProbabilityTheory.marcumQ1_eq_integral_besselI0_of_nonneg hνσ hxσ.le]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := hxσ.trans ht
    rw [ricePDFReal_of_pos hνσ zero_lt_one ht_pos]
    simp only [one_pow, div_one, mul_one]
    congr 1
    · congr 1
      · ring
    · rw [mul_comm]

/-- **Cumulative distribution function via `ProbabilityTheory.marcumQ1`.** For `0 ≤ ν`, `0 < σ`,
and every `x : ℝ`, `cdf (riceMeasure ν σ) x = 1 - ProbabilityTheory.marcumQ1 (ν / σ) (x / σ)`. -/
theorem cdf_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) (x : ℝ) :
    cdf (riceMeasure ν σ) x = 1 - ProbabilityTheory.marcumQ1 (ν / σ) (x / σ) := by
  let _ := isProbabilityMeasure_riceMeasure hν hσ
  rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    measureReal_Ioi_riceMeasure hν hσ x]

/-- For `0 ≤ ν`, `0 < σ`, and `x ≤ 0`, the Rice cumulative distribution function vanishes. -/
@[simp]
theorem cdf_riceMeasure_of_nonpos {ν σ x : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) (hx : x ≤ 0) :
    cdf (riceMeasure ν σ) x = 0 := by
  rw [cdf_riceMeasure hν hσ x,
    marcumQ1_of_nonpos_aux (div_nonpos_of_nonpos_of_nonneg hx hσ.le), sub_self]

/-- For `0 ≤ ν`, `0 < σ`, and `x < 0`, the Rice cumulative distribution function vanishes. -/
theorem cdf_riceMeasure_of_neg {ν σ x : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) (hx : x < 0) :
    cdf (riceMeasure ν σ) x = 0 :=
  cdf_riceMeasure_of_nonpos hν hσ hx.le

/-- For `0 ≤ ν` and `0 < σ`, the Rice cumulative distribution function is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_cdf_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    Continuous (cdf (riceMeasure ν σ)) := by
  let _ := isProbabilityMeasure_riceMeasure hν hσ
  exact Measure.continuous_cdf_of_noAtoms (riceMeasure ν σ)

end ProbabilityTheory

/-! ### 5. Moments, Laguerre mean, variance, and `L²` concentration -/

namespace ProbabilityTheory

open Real

/-- Every natural power `x ↦ x ^ n` is integrable under `riceMeasure ν σ` for all `ν σ : ℝ`. -/
theorem integrable_pow_riceMeasure (ν σ : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (riceMeasure ν σ) := by
  rcases lt_or_ge ν 0 with hν | hν
  · simp [riceMeasure_of_neg_noncentrality hν]
  · rw [riceMeasure_eq_noncentralChiMeasure hν σ]
    exact TauCeti.Probability.integrable_pow_noncentralChiMeasure 2 _ σ n

/-- Every exponential function `x ↦ exp (t * x)` is integrable under `riceMeasure ν σ`. -/
theorem integrable_exp_mul_id_riceMeasure (ν σ t : ℝ) :
    Integrable (fun x : ℝ ↦ exp (t * x)) (riceMeasure ν σ) := by
  rcases lt_or_ge ν 0 with hν | hν
  · simp [riceMeasure_of_neg_noncentrality hν]
  · rw [riceMeasure_eq_noncentralChiMeasure hν σ]
    exact TauCeti.Probability.integrable_exp_mul_id_noncentralChiMeasure 2 _ σ t

/-- **First moment of the Rice distribution.** For `0 ≤ ν` and `0 < σ`,
`∫ x, x ∂riceMeasure ν σ = σ * √(π / 2) * Real.laguerreHalf (-ν ^ 2 / (2 * σ ^ 2))`. -/
theorem integral_id_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    ∫ x, x ∂riceMeasure ν σ = σ * √(π / 2) * laguerreHalf (-ν ^ 2 / (2 * σ ^ 2)) := by
  rw [riceMeasure_eq_noncentralChiMeasure hν σ,
    TauCeti.Probability.integral_id_noncentralChiMeasure two_pos.le hσ]
  set u := ν ^ 2 / (2 * σ ^ 2)
  have hδ : ((ν.toNNReal / σ.toNNReal : ℝ≥0) : ℝ) ^ 2 / 2 = u := by
    simp only [NNReal.coe_div, Real.coe_toNNReal _ hν, Real.coe_toNNReal _ hσ.le, u]
    field_simp [hσ.ne']
  have hterm : (fun j : ℕ ↦ (exp (-((ν.toNNReal / σ.toNNReal : ℝ≥0) : ℝ) ^ 2 / 2) *
      (((ν.toNNReal / σ.toNNReal : ℝ≥0) : ℝ) ^ 2 / 2) ^ j / (j.factorial : ℝ)) *
      (σ * √2 * Gamma ((2 + 2 * (j : ℝ) + 1) / 2) / Gamma ((2 + 2 * (j : ℝ)) / 2))) =
      fun j : ℕ ↦ (σ * √2) * ((exp (-u) * u ^ j / (j.factorial : ℝ)) *
        (Gamma ((j : ℝ) + 3 / 2) / Gamma ((j : ℝ) + 1))) := by
    funext j
    have hneg : -((ν.toNNReal / σ.toNNReal : ℝ≥0) : ℝ) ^ 2 / 2 = -u := by linarith [hδ]
    have ha1 : (2 + 2 * (j : ℝ) + 1) / 2 = (j : ℝ) + 3 / 2 := by ring
    have ha2 : (2 + 2 * (j : ℝ)) / 2 = (j : ℝ) + 1 := by ring
    rw [hneg, hδ, ha1, ha2]
    ring
  rw [hterm, tsum_mul_left, tsum_poisson_gamma_three_halves u]
  have hsqrt : √2 * (√π / 2) = √(π / 2) := by
    rw [sqrt_div pi_nonneg]
    have hsq2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
    field_simp [(sqrt_pos.2 two_pos).ne']
    nlinarith [hsq2, sqrt_nonneg π]
  have hu_neg : -u = -ν ^ 2 / (2 * σ ^ 2) := by simp [u, neg_div]
  rw [hu_neg]
  calc
    σ * √2 * (√π / 2 * laguerreHalf (-ν ^ 2 / (2 * σ ^ 2)))
        = σ * (√2 * (√π / 2)) * laguerreHalf (-ν ^ 2 / (2 * σ ^ 2)) := by ring
    _ = σ * √(π / 2) * laguerreHalf (-ν ^ 2 / (2 * σ ^ 2)) := by rw [hsqrt]

/-- **Second moment of the Rice distribution.** For `0 ≤ ν` and `0 < σ`,
`∫ x, x ^ 2 ∂riceMeasure ν σ = ν ^ 2 + 2 * σ ^ 2`. -/
theorem integral_sq_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    ∫ x, x ^ 2 ∂riceMeasure ν σ = ν ^ 2 + 2 * σ ^ 2 := by
  rw [riceMeasure_eq_noncentralChiMeasure hν σ,
    TauCeti.Probability.integral_sq_noncentralChiMeasure two_pos.le hσ]
  simp only [NNReal.coe_div, Real.coe_toNNReal _ hν, Real.coe_toNNReal _ hσ.le]
  field_simp [hσ.ne']
  ring

/-- **Variance of the Rice distribution.** For `0 ≤ ν` and `0 < σ`,
`variance id (riceMeasure ν σ) = ν ^ 2 + 2 * σ ^ 2 -`
`π / 2 * σ ^ 2 * laguerreHalf (-ν ^ 2 / (2 * σ ^ 2)) ^ 2`. -/
theorem variance_id_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    variance id (riceMeasure ν σ) =
      ν ^ 2 + 2 * σ ^ 2 - π / 2 * σ ^ 2 * laguerreHalf (-ν ^ 2 / (2 * σ ^ 2)) ^ 2 := by
  let _ := isProbabilityMeasure_riceMeasure hν hσ
  have hLp : MemLp id 2 (riceMeasure ν σ) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_pow_riceMeasure ν σ 2)
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, id_eq, integral_sq_riceMeasure hν hσ, integral_id_riceMeasure hν hσ]
  rw [mul_pow, mul_pow, sq_sqrt (div_nonneg pi_nonneg two_pos.le)]
  ring

/-- **Mean lower bound (`ν ≤ E[R]`).** For `0 ≤ ν` and `0 < σ`, the mean of `riceMeasure ν σ` is
at least `ν`. -/
theorem le_integral_id_riceMeasure {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    ν ≤ ∫ x, x ∂riceMeasure ν σ := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ν, 0]
  have hm_norm : ‖m‖ = ν := by
    rw [EuclideanSpace.norm_eq]
    simp [m, Fin.sum_univ_two, sqrt_sq hν]
  let μ := multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hmap : μ.map (fun z ↦ ‖z‖) = riceMeasure ν σ := by
    rw [← hm_norm]
    exact map_norm_multivariateGaussian_eq_riceMeasure m hσ
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hmean : ∫ z, L z ∂μ = ν := by
    calc
      ∫ z, L z ∂μ = ∫ z, L (id z) ∂μ := rfl
      _ = L (∫ z, id z ∂μ) := L.integral_comp_comm IsGaussian.integrable_id
      _ = L (∫ z, z ∂μ) := rfl
      _ = L m := by rw [integral_id_multivariateGaussian]
      _ = ν := by simp [L, m]
  rw [← hmean]
  refine integral_mono (L.integrable_comp IsGaussian.integrable_id) IsGaussian.integrable_id.norm
    fun z ↦ ?_
  calc
    L z ≤ ‖L z‖ := le_abs_self (L z)
    _ = ‖z.ofLp 0‖ := rfl
    _ ≤ ‖z‖ := PiLp.norm_apply_le z 0

/-- **Mean upper bound (`E[R] ≤ √(ν ^ 2 + 2 * σ ^ 2)`).** Cauchy-Schwarz / Jensen upper bound on
the Rice mean. -/
theorem integral_id_riceMeasure_le_sqrt {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    ∫ x, x ∂riceMeasure ν σ ≤ √(ν ^ 2 + 2 * σ ^ 2) := by
  let _ := isProbabilityMeasure_riceMeasure hν hσ
  have hLp : MemLp id 2 (riceMeasure ν σ) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_pow_riceMeasure ν σ 2)
  have hvar : 0 ≤ variance id (riceMeasure ν σ) := variance_nonneg id (riceMeasure ν σ)
  rw [variance_eq_sub hLp] at hvar
  simp only [Pi.pow_apply, id_eq, integral_sq_riceMeasure hν hσ] at hvar
  exact le_sqrt_of_sq_le (by linarith)

/-- **`L²` concentration around the noncentrality parameter.** For `0 ≤ ν` and `0 < σ`,
`∫ x, (x - ν) ^ 2 ∂riceMeasure ν σ ≤ 2 * σ ^ 2`. -/
theorem integral_sub_noncentrality_sq_riceMeasure_le {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) :
    ∫ x, (x - ν) ^ 2 ∂riceMeasure ν σ ≤ 2 * σ ^ 2 := by
  let _ := isProbabilityMeasure_riceMeasure hν hσ
  have hint2 := integrable_pow_riceMeasure ν σ 2
  have hint1 := integrable_pow_riceMeasure ν σ 1
  simp only [pow_one] at hint1
  have hsub_int : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * ν * x) (riceMeasure ν σ) :=
    hint2.sub (hint1.const_mul (2 * ν))
  have hint_sub : ∫ x, x ^ 2 - 2 * ν * x ∂riceMeasure ν σ =
      ∫ x, x ^ 2 ∂riceMeasure ν σ - ∫ x, 2 * ν * x ∂riceMeasure ν σ :=
    integral_sub hint2 (hint1.const_mul (2 * ν))
  have hexp : (fun x : ℝ ↦ (x - ν) ^ 2) =
      fun x : ℝ ↦ (x ^ 2 - 2 * ν * x) + ν ^ 2 := by ext x; ring
  rw [hexp, integral_add hsub_int (integrable_const _), hint_sub, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_sq_riceMeasure hν hσ]
  nlinarith [le_integral_id_riceMeasure hν hσ]

end ProbabilityTheory

namespace Real

open ProbabilityTheory

/-- Lower bound `√u ≤ (√π / 2) * laguerreHalf (-u)` for every `0 ≤ u`. -/
theorem sqrt_le_mul_laguerreHalf_neg {u : ℝ} (hu : 0 ≤ u) :
    √u ≤ √π / 2 * laguerreHalf (-u) := by
  have h := le_integral_id_riceMeasure (ν := √(2 * u)) (σ := 1) (sqrt_nonneg _) zero_lt_one
  rw [integral_id_riceMeasure (sqrt_nonneg _) zero_lt_one, one_mul, sq_sqrt (by positivity)] at h
  have hu_eq : -(2 * u) / (2 * 1 ^ 2) = -u := by ring
  rw [hu_eq, sqrt_mul two_pos.le u, sqrt_div pi_nonneg] at h
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have hmul := mul_le_mul_of_nonneg_left h h2.le
  have hsq2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
  have hdiv : √2 * (√π / √2) = √π := mul_div_cancel₀ √π h2.ne'
  rw [← mul_assoc, hsq2, ← mul_assoc, hdiv] at hmul
  linarith

/-- Upper bound `(√π / 2) * laguerreHalf (-u) ≤ √(u + 1)` for every `0 ≤ u`. -/
theorem mul_laguerreHalf_neg_le_sqrt_add_one {u : ℝ} (hu : 0 ≤ u) :
    √π / 2 * laguerreHalf (-u) ≤ √(u + 1) := by
  have h := integral_id_riceMeasure_le_sqrt (ν := √(2 * u)) (σ := 1) (sqrt_nonneg _) zero_lt_one
  rw [integral_id_riceMeasure (sqrt_nonneg _) zero_lt_one, one_mul, sq_sqrt (by positivity)] at h
  have hu_eq : -(2 * u) / (2 * 1 ^ 2) = -u := by ring
  have hrhs : √(2 * u + 2 * 1 ^ 2) = √2 * √(u + 1) := by
    have h2u : 2 * u + 2 * (1 : ℝ) ^ 2 = 2 * (u + 1) := by ring
    rw [h2u, sqrt_mul two_pos.le]
  rw [hu_eq, hrhs, sqrt_div pi_nonneg] at h
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have hmul := mul_le_mul_of_nonneg_left h h2.le
  have hsq2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
  have hdiv : √2 * (√π / √2) = √π := mul_div_cancel₀ √π h2.ne'
  rw [← mul_assoc, hdiv, ← mul_assoc, hsq2] at hmul
  linarith

/-- Large-argument asymptotic `√(π / (4 * (1 + κ))) * laguerreHalf (-κ) → 1` as `κ → ∞`. -/
theorem tendsto_sqrt_div_mul_laguerreHalf_neg_atTop :
    Tendsto (fun κ : ℝ ↦ √(π / (4 * (1 + κ))) * laguerreHalf (-κ)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun κ : ℝ ↦ √(κ / (1 + κ))) atTop (𝓝 1) := by
    have hrat : Tendsto (fun κ : ℝ ↦ (1 + κ⁻¹)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      ((tendsto_const_nhds.add tendsto_inv_atTop_zero)).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at hrat
    have hrat' : Tendsto (fun κ : ℝ ↦ κ / (1 + κ)) atTop (𝓝 1) := by
      refine hrat.congr' (eventually_gt_atTop 0 |>.mono fun κ hκ ↦ ?_)
      field_simp [hκ.ne', (by linarith : 1 + κ ≠ 0)]
      ring
    simpa [Function.comp_def] using (continuous_sqrt.tendsto 1).comp hrat'
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine (eventually_ge_atTop 0).mono fun κ hκ ↦ ?_
    have hrew : √(π / (4 * (1 + κ))) * laguerreHalf (-κ) =
        (√π / 2 * laguerreHalf (-κ)) / √(1 + κ) := by
      rw [sqrt_div pi_nonneg, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      ring
    rw [hrew, sqrt_div hκ]
    exact div_le_div_of_nonneg_right (sqrt_le_mul_laguerreHalf_neg hκ) (sqrt_nonneg _)
  · refine (eventually_ge_atTop 0).mono fun κ hκ ↦ ?_
    have hrew : √(π / (4 * (1 + κ))) * laguerreHalf (-κ) =
        (√π / 2 * laguerreHalf (-κ)) / √(1 + κ) := by
      rw [sqrt_div pi_nonneg, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      ring
    rw [hrew, add_comm 1 κ]
    exact (div_le_one (sqrt_pos.2 (by linarith))).mpr (mul_laguerreHalf_neg_le_sqrt_add_one hκ)

end Real

namespace ProbabilityTheory

open Real

/-- Unit second moment of the normalized Rice family with shape parameter `0 ≤ κ`, noncentrality
`√(κ / (1 + κ))`, and scale `√(1 / (2 * (1 + κ)))`. -/
theorem integral_sq_riceMeasure_unitSecondMoment {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x, x ^ 2 ∂riceMeasure √(κ / (1 + κ)) √(1 / (2 * (1 + κ))) = 1 := by
  have h1 : 0 < 1 + κ := by linarith
  have hσ : 0 < √(1 / (2 * (1 + κ))) := sqrt_pos.2 (by positivity)
  rw [integral_sq_riceMeasure (sqrt_nonneg _) hσ, sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  field_simp [h1.ne']
  ring

/-- Exact `L²` deviation identity around `1` for the unit-second-moment Rice family. -/
theorem integral_sub_one_sq_riceMeasure_unitSecondMoment {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x, (x - 1) ^ 2 ∂riceMeasure √(κ / (1 + κ)) √(1 / (2 * (1 + κ))) =
      2 - 2 * ∫ x, x ∂riceMeasure √(κ / (1 + κ)) √(1 / (2 * (1 + κ))) := by
  have hσ : 0 < √(1 / (2 * (1 + κ))) := sqrt_pos.2 (by positivity)
  let μ := riceMeasure √(κ / (1 + κ)) √(1 / (2 * (1 + κ)))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_riceMeasure (sqrt_nonneg _) hσ
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_pow_riceMeasure _ _ 2
  have hint1 : Integrable (fun x : ℝ ↦ x) μ := by
    simpa only [pow_one] using integrable_pow_riceMeasure _ _ 1
  have hsub_int : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * x) μ :=
    hint2.sub (hint1.const_mul 2)
  have hint_sub : ∫ x, x ^ 2 - 2 * x ∂μ = ∫ x, x ^ 2 ∂μ - ∫ x, 2 * x ∂μ :=
    integral_sub hint2 (hint1.const_mul 2)
  have hexp : (fun x : ℝ ↦ (x - 1) ^ 2) = fun x : ℝ ↦ (x ^ 2 - 2 * x) + 1 := by ext x; ring
  rw [hexp, integral_add hsub_int (integrable_const 1), hint_sub, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_sq_riceMeasure_unitSecondMoment hκ]
  ring

/-- Quantitative `O((1 + κ)⁻¹)` `L²` concentration bound around `1` for the unit-second-moment
Rice family. -/
theorem integral_sub_one_sq_riceMeasure_unitSecondMoment_le {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x, (x - 1) ^ 2 ∂riceMeasure √(κ / (1 + κ)) √(1 / (2 * (1 + κ))) ≤ 2 / (1 + κ) := by
  have h1 : 0 < 1 + κ := by linarith
  have hσ : 0 < √(1 / (2 * (1 + κ))) := sqrt_pos.2 (by positivity)
  set r := √(κ / (1 + κ))
  rw [integral_sub_one_sq_riceMeasure_unitSecondMoment hκ]
  have hmean := le_integral_id_riceMeasure (ν := r)
    (σ := √(1 / (2 * (1 + κ)))) (sqrt_nonneg _) hσ
  have hr_nonneg : 0 ≤ r := sqrt_nonneg _
  have hr_sq : r ^ 2 = κ / (1 + κ) := sq_sqrt (div_nonneg hκ h1.le)
  have hprod : (1 - r) * (1 + r) = 1 / (1 + κ) := by
    calc
      (1 - r) * (1 + r) = 1 - r ^ 2 := by ring
      _ = 1 - κ / (1 + κ) := by rw [hr_sq]
      _ = 1 / (1 + κ) := by field_simp [h1.ne']; ring
  have hr1 : 1 ≤ 1 + r := by linarith
  have hsub_nonneg : 0 ≤ 1 - r := by
    have hpos : 0 ≤ (1 - r) * (1 + r) := by rw [hprod]; positivity
    exact nonneg_of_mul_nonneg_left hpos (by linarith)
  have hsub : 1 - r ≤ 1 / (1 + κ) := by
    rw [← hprod]
    exact le_mul_of_one_le_right hsub_nonneg hr1
  have h2div : 2 * (1 / (1 + κ)) = 2 / (1 + κ) := by ring
  change 2 - 2 * ∫ x, x ∂riceMeasure r √(1 / (2 * (1 + κ))) ≤ 2 / (1 + κ)
  linarith [hmean, hsub, h2div]

/-- As the shape parameter `κ → ∞`, the unit-second-moment Rice family concentrates in `L²` around
`1`: `∫ x, (x - 1) ^ 2 ∂riceMeasure √(κ / (1 + κ)) √(1 / (2 * (1 + κ))) → 0`. -/
theorem tendsto_integral_sub_one_sq_riceMeasure_unitSecondMoment :
    Tendsto (fun κ : ℝ ↦ ∫ x, (x - 1) ^ 2 ∂riceMeasure √(κ / (1 + κ)) √(1 / (2 * (1 + κ))))
      atTop (𝓝 0) := by
  have hmaj : Tendsto (fun κ : ℝ ↦ 2 / (1 + κ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · exact Eventually.of_forall fun κ ↦ integral_nonneg fun x ↦ sq_nonneg (x - 1)
  · exact (eventually_ge_atTop 0).mono fun κ hκ ↦
      integral_sub_one_sq_riceMeasure_unitSecondMoment_le hκ

/-- Non-vacuity witness: there exist `0 < ν` and `σ : ℝ` (namely `ν = 1`, `σ = 1`) for which
`riceMeasure ν σ` is a genuine noncentral probability measure. -/
theorem exists_isProbabilityMeasure_riceMeasure :
    ∃ ν σ : ℝ, 0 < ν ∧ IsProbabilityMeasure (riceMeasure ν σ) :=
  ⟨1, 1, zero_lt_one, isProbabilityMeasure_riceMeasure zero_le_one zero_lt_one⟩

/-- Sharpness witness: at zero scale `σ = 0`, `riceMeasure ν 0` is not a probability measure. -/
theorem not_isProbabilityMeasure_riceMeasure_zero_scale (ν : ℝ) :
    ¬ IsProbabilityMeasure (riceMeasure ν 0) := by
  simp

/-- Sharpness witness: at negative noncentrality `ν < 0`, `riceMeasure ν σ` is not a probability
measure for any scale `σ : ℝ`. -/
theorem not_isProbabilityMeasure_riceMeasure_neg_noncentrality {ν : ℝ} (hν : ν < 0) (σ : ℝ) :
    ¬ IsProbabilityMeasure (riceMeasure ν σ) := by
  simp [not_le.mpr hν]

end ProbabilityTheory
