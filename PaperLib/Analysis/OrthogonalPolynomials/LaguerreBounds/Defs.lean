/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Normalized Laguerre Polynomials, Weighted Measures, Differentiation, and Wendel Bounds

Develops the unweighted-Gamma `L²` Laguerre infrastructure on `(0, ∞)` with weight
`w(t) = t ^ α * exp (-t)` (`-1 < α`):

* `MeasureTheory.laguerreWeight` and `MeasureTheory.laguerreMeasure`: the Laguerre weight and
  sigma-finite weighted Lebesgue measure on `(0, ∞)`, bridged to `gammaMeasure (α + 1) 1`.
* `Polynomial.unitLaguerrePoly` and `Real.laguerreFun`: the `L²(laguerreMeasure α)`-orthonormal
  Laguerre polynomials `ℓ_k^{(α)}(t) = √(k! / Γ(k + α + 1)) * L_k^{(α)}(t)` and Laguerre
  functions `φ_k^{(α)}(t) = ℓ_k^{(α)}(t) * t ^ (α / 2) * exp (-t / 2)`.
* `Polynomial.unitLaguerreHilbertBasis`: complete orthonormal Hilbert basis of
  `Lp ℝ 2 (laguerreMeasure α)` for `-1 < α`.
* `Polynomial.iterate_derivative_unitLaguerrePoly` and
  `Real.iteratedDeriv_unitLaguerrePoly_mul_sqrt_laguerreWeight`: exact iterated derivative shift
  and weighted reduction identity `(ℓ_k^{(α)})^{(r)}(t) * √w(t) = (-1)^r √(k!/(k-r)!) t^{-r/2}
  φ_{k-r}^{(α+r)}(t)`.
* `Real.laguerreFun_sturmLiouville_ode`: Sturm–Liouville ODE `(t * φ'(t))' + A(t) φ(t) = 0`.
* `Real.rpow_le_Gamma_add_div_factorial` and `Real.Gamma_add_div_factorial_le_rpow`: Wendel's
  two-sided Gamma–factorial power bounds `m ^ β ≤ Γ(m + β + 1) / m! ≤ (m + β + 1) ^ β`.

## Main declarations

* `MeasureTheory.laguerreWeight`, `MeasureTheory.laguerreWeight_def`,
  `MeasureTheory.laguerreMeasure`, `MeasureTheory.laguerreMeasure_def`,
  `MeasureTheory.laguerreMeasure_eq_smul_gammaMeasure`,
  `MeasureTheory.ae_pos_laguerreMeasure`,
  `MeasureTheory.integral_laguerreMeasure_eq_setIntegral_Ioi`.
* `Polynomial.unitLaguerrePoly`, `Polynomial.unitLaguerrePoly_def`,
  `Polynomial.unitLaguerrePoly_zero`, `Polynomial.degree_unitLaguerrePoly`,
  `Polynomial.natDegree_unitLaguerrePoly`, `Polynomial.unitLaguerrePoly_ne_zero`,
  `Polynomial.unitLaguerreHilbertBasis`, `Polynomial.coeFn_unitLaguerreHilbertBasis`,
  `Polynomial.integral_unitLaguerrePoly_mul_laguerreMeasure`.
* `Real.laguerreFun`, `Real.laguerreFun_def`, `Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight`,
  `Real.continuousOn_laguerreFun`, `Real.hasDerivAt_laguerreFun`,
  `Real.laguerreFun_sturmLiouville_ode`.
* `Polynomial.derivative_unitLaguerrePoly_succ`,
  `Polynomial.iterate_derivative_unitLaguerrePoly`,
  `Real.iteratedDeriv_unitLaguerrePoly_mul_sqrt_laguerreWeight`.
* `Real.rpow_le_Gamma_add_div_factorial`, `Real.Gamma_add_div_factorial_le_rpow`,
  `Real.choose_add_div_choose_le`.

## References

* S. G. Solodky, Y. A. Volynets, *Numerical differentiation of functions on the half-line in a
  weighted uniform metric*, arXiv:2609.23833 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Real Topology

/-! ### 1. Laguerre Weight and Weighted Lebesgue Measure -/

namespace MeasureTheory

/-- The classical Laguerre weight `w_α(t) = t ^ α * Real.exp (-t)` on `(0, ∞)`. -/
@[expose] def laguerreWeight (α t : ℝ) : ℝ :=
  t ^ α * Real.exp (-t)

/-- Definitional unfolding of `MeasureTheory.laguerreWeight`. -/
theorem laguerreWeight_def (α t : ℝ) :
    laguerreWeight α t = t ^ α * Real.exp (-t) :=
  rfl

/-- Strict positivity of `laguerreWeight α t` for `0 < t`. -/
theorem laguerreWeight_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < laguerreWeight α t :=
  mul_pos (Real.rpow_pos_of_pos ht α) (Real.exp_pos (-t))

/-- Nonnegativity of `laguerreWeight α t` for `0 ≤ t`. -/
theorem laguerreWeight_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ laguerreWeight α t :=
  mul_nonneg (Real.rpow_nonneg ht α) (Real.exp_pos (-t)).le

/-- Measurability of `laguerreWeight α`. -/
@[fun_prop]
theorem measurable_laguerreWeight (α : ℝ) : Measurable (laguerreWeight α) :=
  (measurable_id.pow_const α).mul (Real.continuous_exp.comp continuous_neg).measurable

/-- Continuity of `laguerreWeight α` on `(0, ∞)`. -/
theorem continuousOn_laguerreWeight (α : ℝ) : ContinuousOn (laguerreWeight α) (Ioi 0) :=
  (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

/-- Exact square root `√(t ^ α * exp (-t)) = t ^ (α / 2) * exp (-t / 2)` for `0 < t`. -/
theorem sqrt_laguerreWeight (α : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (laguerreWeight α t) = t ^ (α / 2) * Real.exp (-t / 2) := by
  rw [laguerreWeight_def, Real.sqrt_mul (Real.rpow_nonneg ht.le α), Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 2 <;> ring

/-- The weighted Lebesgue measure `t ^ α * exp (-t) dt` on `(0, ∞)`. -/
@[expose] def laguerreMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (laguerreWeight α t)

/-- Definitional unfolding of `MeasureTheory.laguerreMeasure`. -/
theorem laguerreMeasure_def (α : ℝ) :
    laguerreMeasure α =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (laguerreWeight α t) :=
  rfl

/-- Bridge to `ProbabilityTheory.gammaMeasure (α + 1) 1`: for `-1 < α`,
`laguerreMeasure α = ENNReal.ofReal (Real.Gamma (α + 1)) • gammaMeasure (α + 1) 1`. -/
theorem laguerreMeasure_eq_smul_gammaMeasure {α : ℝ} (hα : -1 < α) :
    laguerreMeasure α = ENNReal.ofReal (Real.Gamma (α + 1)) • gammaMeasure (α + 1) 1 := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [laguerreMeasure_def, TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    ← withDensity_smul _ (TauCeti.Probability.measurable_gammaPDF (α + 1) 1)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg ht0.le,
    ← ENNReal.ofReal_mul hΓ.le, laguerreWeight_def]
  congr 1
  rw [Real.one_rpow, add_sub_cancel_right]
  field_simp [hΓ.ne']

/-- `laguerreMeasure α` is almost everywhere supported on `(0, ∞)`. -/
theorem ae_pos_laguerreMeasure {α : ℝ} (hα : -1 < α) :
    ∀ᵐ t ∂laguerreMeasure α, 0 < t := by
  rw [laguerreMeasure_eq_smul_gammaMeasure hα]
  exact Measure.ae_smul_measure (TauCeti.Probability.ae_pos_gammaMeasure (α + 1) 1) _

/-- `laguerreMeasure α` is sigma-finite for all `α : ℝ`. -/
instance instSigmaFiniteLaguerreMeasure (α : ℝ) :
    SigmaFinite (laguerreMeasure α) := by
  rw [laguerreMeasure_def]
  infer_instance

/-- Any `Set.Ioi 0` integral of a positive multiple is finite: `laguerreMeasure α` has finite
total mass `Γ(α + 1)` for `-1 < α`. -/
theorem isFiniteMeasure_laguerreMeasure {α : ℝ} (hα : -1 < α) :
    IsFiniteMeasure (laguerreMeasure α) := by
  have _ : IsProbabilityMeasure (gammaMeasure (α + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by linarith) one_pos
  refine ⟨?_⟩
  rw [laguerreMeasure_eq_smul_gammaMeasure hα, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

/-- Integrability against `laguerreMeasure α` transfers to Lebesgue integrability on `(0, ∞)`
weighted by `laguerreWeight α`. -/
theorem integrable_laguerreMeasure_iff {α : ℝ} (hα : -1 < α) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} :
    Integrable f (laguerreMeasure α) ↔
      IntegrableOn (fun t ↦ laguerreWeight α t • f t) (Ioi 0) := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [laguerreMeasure_eq_smul_gammaMeasure hα,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr hΓ).ne' ENNReal.ofReal_ne_top,
    TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi (by linarith) one_pos]
  constructor
  · intro h
    refine IntegrableOn.congr_fun (h.smul (Real.Gamma (α + 1))) (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Real.one_rpow, one_div, add_sub_cancel_right, one_mul, laguerreWeight_def,
      Pi.smul_apply]
    rw [smul_smul]
    congr 1
    field_simp [hΓ.ne']
  · intro h
    refine IntegrableOn.congr_fun (h.smul (Real.Gamma (α + 1))⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Real.one_rpow, one_div, add_sub_cancel_right, one_mul, laguerreWeight_def,
      Pi.smul_apply]
    rw [smul_smul]
    congr 1
    ring

/-- Integral against `laguerreMeasure α` equals the Lebesgue integral over `(0, ∞)` against
`laguerreWeight α`. -/
theorem integral_laguerreMeasure_eq_setIntegral_Ioi {α : ℝ} (hα : -1 < α) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t, f t ∂laguerreMeasure α =
      ∫ t in Ioi (0 : ℝ), laguerreWeight α t • f t := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [laguerreMeasure_eq_smul_gammaMeasure hα, integral_smul_measure,
    ENNReal.toReal_ofReal hΓ.le,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (by linarith) one_pos,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Real.one_rpow, one_div, add_sub_cancel_right, one_mul, laguerreWeight_def]
  rw [smul_smul]
  congr 1
  field_simp [hΓ.ne']

end MeasureTheory

/-! ### 2. Unit-Normalized Laguerre Polynomials and Hilbert Basis -/

namespace Polynomial

/-- The `k`-th `L²(laguerreMeasure α)`-orthonormal Laguerre polynomial
`ℓ_k^{(α)}(X) = √(k! / Γ(k + α + 1)) * L_k^{(α)}(X)`. -/
@[expose] def unitLaguerrePoly (α : ℝ) (k : ℕ) : ℝ[X] :=
  C (Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1))) * genLaguerre ℝ α k

/-- Definitional unfolding of `Polynomial.unitLaguerrePoly`. -/
theorem unitLaguerrePoly_def (α : ℝ) (k : ℕ) :
    unitLaguerrePoly α k =
      C (Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1))) * genLaguerre ℝ α k :=
  rfl

/-- Degree-`0` orthonormal Laguerre polynomial is `C (1 / √Γ(α + 1))`. -/
@[simp]
theorem unitLaguerrePoly_zero (α : ℝ) :
    unitLaguerrePoly α 0 = C (Real.sqrt (1 / Real.Gamma (α + 1))) := by
  simp [unitLaguerrePoly_def]

/-- Exact relation to `orthonormalLaguerrePoly (α + 1) 1 k` for `-1 < α`. -/
theorem unitLaguerrePoly_eq_smul_orthonormalLaguerrePoly {α : ℝ} (hα : -1 < α) (k : ℕ) :
    unitLaguerrePoly α k =
      C ((-1 : ℝ) ^ k / Real.sqrt (Real.Gamma (α + 1))) *
        orthonormalLaguerrePoly (α + 1) 1 k := by
  have hΓ1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hch : 0 < Ring.choose ((k : ℝ) + (α + 1) - 1) k :=
    ring_choose_add_sub_one_pos (by linarith) k
  have hnorm : Real.Gamma (α + k + 1) / (k ! : ℝ) =
      Real.Gamma (α + 1) * Ring.choose (α + k) k :=
    Gamma_add_nat_add_one_div_factorial hα k
  rw [unitLaguerrePoly_def, orthonormalLaguerrePoly_def]
  simp only [map_one, one_mul, comp_X, add_sub_cancel_right]
  rw [← mul_assoc, ← map_mul]
  congr 2
  have hsq1 : Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1)) =
      1 / Real.sqrt (Real.Gamma (α + 1) * Ring.choose (α + k) k) := by
    rw [show (k : ℝ) + α + 1 = α + k + 1 by ring, ← inv_div, hnorm, Real.sqrt_inv, one_div]
  rw [hsq1, show (k : ℝ) + (α + 1) - 1 = α + k by ring, Real.sqrt_mul hΓ1.le]
  have hΓrt : Real.sqrt (Real.Gamma (α + 1)) ≠ 0 := (Real.sqrt_pos.mpr hΓ1).ne'
  have hchrt : Real.sqrt (Ring.choose (α + k) k) ≠ 0 := by
    rw [show α + (k : ℝ) = (k : ℝ) + (α + 1) - 1 by ring]
    exact (Real.sqrt_pos.mpr hch).ne'
  field_simp [hΓrt, hchrt]
  rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]

/-- Exact degree of `unitLaguerrePoly α k` in `WithBot ℕ` for `-1 < α`. -/
theorem degree_unitLaguerrePoly {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (unitLaguerrePoly α k).degree = k := by
  have hΓ : 0 < Real.Gamma (k + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hc : Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr k.factorial_pos) hΓ)).ne'
  rw [unitLaguerrePoly_def, degree_C_mul hc, degree_genLaguerre]

/-- Exact natural degree of `unitLaguerrePoly α k` for `-1 < α`. -/
@[simp]
theorem natDegree_unitLaguerrePoly {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (unitLaguerrePoly α k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_unitLaguerrePoly hα k)

/-- Nonvanishing of `unitLaguerrePoly α k` for `-1 < α`. -/
theorem unitLaguerrePoly_ne_zero {α : ℝ} (hα : -1 < α) (k : ℕ) :
    unitLaguerrePoly α k ≠ 0 :=
  (unitLaguerrePoly α k).degree_ne_bot.mp (by rw [degree_unitLaguerrePoly hα k]; simp)

/-- Explicit Gamma-ratio formula for `genLaguerre ℝ α k` when `-1 < α`. -/
theorem genLaguerre_eval_eq_sum_gamma {α : ℝ} (hα : -1 < α) (k : ℕ) (t : ℝ) :
    (genLaguerre ℝ α k).eval t =
      ∑ m ∈ range (k + 1),
        Real.Gamma (k + α + 1) / (Real.Gamma (m + α + 1) * ((k - m)! : ℝ)) *
          ((-t) ^ m / (m ! : ℝ)) := by
  rw [genLaguerre_def, eval_finsetSum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hΓm : Real.Gamma (m + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hch : Real.Gamma (k + α + 1) / ((k - m)! : ℝ) =
      Real.Gamma (m + α + 1) * Ring.choose (α + k) (k - m) := by
    have h := Gamma_add_nat_add_one_div_factorial (α := α + m)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (k - m)
    rw [show α + m + ((k - m : ℕ) : ℝ) + 1 = k + α + 1 by
        rw [Nat.cast_sub hmk]; ring,
      show α + m + 1 = m + α + 1 by ring,
      show α + m + ((k - m : ℕ) : ℝ) = α + k by
        rw [Nat.cast_sub hmk]; ring] at h
    exact h
  have hfac_km : ((k - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - m).factorial_ne_zero
  have hfac_m : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hchoose : Ring.choose (α + k) (k - m) =
      Real.Gamma (k + α + 1) / (Real.Gamma (m + α + 1) * ((k - m)! : ℝ)) := by
    have hch' : Real.Gamma (k + α + 1) =
        (Real.Gamma (m + α + 1) * Ring.choose (α + k) (k - m)) * ((k - m)! : ℝ) :=
      (div_eq_iff hfac_km).mp hch
    rw [eq_div_iff (mul_ne_zero hΓm hfac_km)]
    linear_combination -hch'
  simp only [eval_mul, eval_C, eval_pow, eval_X, hchoose, neg_pow t m]
  field_simp [hΓm, hfac_km, hfac_m]

/-- Orthonormality of `unitLaguerrePoly α` against `laguerreMeasure α` for `-1 < α`. -/
theorem integral_unitLaguerrePoly_mul_laguerreMeasure {α : ℝ} (hα : -1 < α) (j k : ℕ) :
    ∫ t, (unitLaguerrePoly α j).eval t * (unitLaguerrePoly α k).eval t ∂laguerreMeasure α =
      if j = k then 1 else 0 := by
  have hΓ1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [integral_laguerreMeasure_eq_setIntegral_Ioi hα]
  have heq : (fun t ↦ laguerreWeight α t •
      ((unitLaguerrePoly α j).eval t * (unitLaguerrePoly α k).eval t)) =
      fun t ↦ (Real.sqrt ((j ! : ℝ) / Real.Gamma (j + α + 1)) *
          Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1))) *
        ((genLaguerre ℝ α j).eval t * (genLaguerre ℝ α k).eval t *
          (t ^ α * Real.exp (-t))) := by
    ext t
    simp only [smul_eq_mul, laguerreWeight_def, unitLaguerrePoly_def, eval_mul, eval_C]
    ring
  rw [heq, integral_const_mul, integral_genLaguerre_mul hα j k]
  by_cases hjk : j = k
  · subst hjk
    have hΓk : 0 < Real.Gamma (j + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    rw [ite_eq_left rfl, ite_eq_left rfl, ← sq, Real.sq_sqrt (by positivity),
      show α + (j : ℝ) + 1 = (j : ℝ) + α + 1 by ring]
    field_simp [hΓk.ne', Nat.cast_ne_zero.mpr j.factorial_ne_zero]
  · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]

/-- `unitLaguerrePoly α k` belongs to `L²(laguerreMeasure α)` for `-1 < α`. -/
theorem memLp_unitLaguerrePoly {α : ℝ} (hα : -1 < α) (k : ℕ) :
    MemLp (fun t ↦ (unitLaguerrePoly α k).eval t) 2 (laguerreMeasure α) := by
  have hcont : Continuous fun t ↦ (unitLaguerrePoly α k).eval t := (unitLaguerrePoly α k).continuous
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable, integrable_laguerreMeasure_iff hα]
  have hint := integrableOn_poly_mul_laguerreWeight hα
    (unitLaguerrePoly α k * unitLaguerrePoly α k)
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [eval_mul, smul_eq_mul, laguerreWeight_def]
  ring

/-- Canonical `L²(laguerreMeasure α)` element representing `unitLaguerrePoly α k`. -/
def unitLaguerreLp {α : ℝ} (hα : -1 < α) (k : ℕ) : Lp ℝ 2 (laguerreMeasure α) :=
  (memLp_unitLaguerrePoly hα k).toLp _

/-- Almost-everywhere evaluation of `unitLaguerreLp`. -/
theorem coeFn_unitLaguerreLp {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ⇑(unitLaguerreLp hα k) =ᵐ[laguerreMeasure α] fun t ↦ (unitLaguerrePoly α k).eval t :=
  (memLp_unitLaguerrePoly hα k).coeFn_toLp

private lemma inner_unitLaguerreLp_eq {α : ℝ} (hα : -1 < α) (j k : ℕ) :
    inner ℝ (unitLaguerreLp hα j) (unitLaguerreLp hα k) = if j = k then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun t ↦ inner ℝ (unitLaguerreLp hα j t) (unitLaguerreLp hα k t)) =ᵐ[laguerreMeasure α]
      fun t ↦ (unitLaguerrePoly α j).eval t * (unitLaguerrePoly α k).eval t := by
    filter_upwards [coeFn_unitLaguerreLp hα j, coeFn_unitLaguerreLp hα k] with t hj hk
    rw [hj, hk, Real.inner_apply]
  rw [integral_congr_ae hae, integral_unitLaguerrePoly_mul_laguerreMeasure hα j k]

private lemma orthonormal_unitLaguerreLp {α : ℝ} (hα : -1 < α) :
    Orthonormal ℝ (unitLaguerreLp hα) := by
  rw [orthonormal_iff_ite]
  intro j k
  simpa using inner_unitLaguerreLp_eq hα j k

private lemma orthogonal_span_range_unitLaguerreLp_eq_bot {α : ℝ} (hα : -1 < α) :
    (Submodule.span ℝ (Set.range (unitLaguerreLp hα)))ᗮ = ⊥ := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ k : ℕ, inner ℝ (unitLaguerreLp hα k) f = 0 := fun k ↦
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hf
  have hle : gammaMeasure (α + 1) 1 ≤
      ENNReal.ofReal (Real.Gamma (α + 1))⁻¹ • laguerreMeasure α := by
    rw [laguerreMeasure_eq_smul_gammaMeasure hα, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le), inv_mul_cancel₀ hΓ.ne',
      ENNReal.ofReal_one, one_smul]
  have hf_mem_gam : MemLp (f : ℝ → ℝ) 2 (gammaMeasure (α + 1) 1) :=
    (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top hle
  let g : Lp ℝ 2 (gammaMeasure (α + 1) 1) := hf_mem_gam.toLp f
  have hbg : ∀ k : ℕ,
      inner ℝ (laguerreHilbertBasis ℝ (r := α + 1) (by linarith) one_pos k) g = 0 := by
    intro k
    have hk := horth k
    rw [L2.inner_def] at hk ⊢
    have h1 : (fun t ↦
          inner ℝ ((laguerreHilbertBasis ℝ (r := α + 1) (by linarith) one_pos k) t) (g t))
        =ᵐ[gammaMeasure (α + 1) 1]
        fun t ↦ (orthonormalLaguerrePoly (α + 1) 1 k).eval t * f t := by
      filter_upwards [coeFn_laguerreHilbertBasis ℝ (r := α + 1) (by linarith) one_pos k,
        hf_mem_gam.coeFn_toLp] with t hbt hgt
      dsimp only [g]
      rw [hbt, hgt, Real.inner_apply]
      rfl
    have h2 : (fun t ↦ inner ℝ ((unitLaguerreLp hα k) t) (f t)) =ᵐ[laguerreMeasure α]
        fun t ↦ (unitLaguerrePoly α k).eval t * f t := by
      filter_upwards [coeFn_unitLaguerreLp hα k] with t hkt
      rw [hkt, Real.inner_apply]
    rw [integral_congr_ae h2] at hk
    have hk_gam : ∫ t, (unitLaguerrePoly α k).eval t * f t
        ∂(ENNReal.ofReal (Real.Gamma (α + 1)) • gammaMeasure (α + 1) 1) = 0 := by
      rw [← laguerreMeasure_eq_smul_gammaMeasure hα]
      exact hk
    rw [integral_smul_measure, ENNReal.toReal_ofReal hΓ.le] at hk_gam
    have hk0 : ∫ t, (unitLaguerrePoly α k).eval t * f t ∂gammaMeasure (α + 1) 1 = 0 :=
      (mul_eq_zero.mp hk_gam).resolve_left hΓ.ne'
    have hrel : (fun t ↦ (unitLaguerrePoly α k).eval t * f t) =
        fun t ↦ ((-1 : ℝ) ^ k / Real.sqrt (Real.Gamma (α + 1))) *
          ((orthonormalLaguerrePoly (α + 1) 1 k).eval t * f t) := by
      ext t
      rw [unitLaguerrePoly_eq_smul_orthonormalLaguerrePoly hα k, eval_mul, eval_C]
      ring
    rw [hrel, integral_const_mul] at hk0
    have hcoef_ne : (-1 : ℝ) ^ k / Real.sqrt (Real.Gamma (α + 1)) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (by norm_num)) (Real.sqrt_pos.mpr hΓ).ne'
    rw [integral_congr_ae h1]
    exact (mul_eq_zero.mp hk0).resolve_left hcoef_ne
  have hg0 : g = 0 := by
    have hrepr : (laguerreHilbertBasis ℝ (r := α + 1) (by linarith) one_pos).repr g = 0 := by
      ext k
      rw [HilbertBasis.repr_apply_apply, hbg k]
      rfl
    exact (laguerreHilbertBasis ℝ (r := α + 1) (by linarith) one_pos).repr.injective
      (by simp [hrepr])
  have hg_ae : (g : ℝ → ℝ) =ᵐ[gammaMeasure (α + 1) 1] 0 := by
    rw [hg0]
    exact Lp.coeFn_zero ℝ 2 _
  have hf_ae_gam : (f : ℝ → ℝ) =ᵐ[gammaMeasure (α + 1) 1] 0 :=
    hf_mem_gam.coeFn_toLp.symm.trans hg_ae
  have hf_ae_lag : (f : ℝ → ℝ) =ᵐ[laguerreMeasure α] 0 :=
    hf_ae_gam.filter_mono (by
      rw [laguerreMeasure_eq_smul_gammaMeasure hα]
      exact Measure.ae_smul_measure_le _)
  exact Lp.ext (hf_ae_lag.trans (Lp.coeFn_zero ℝ 2 (laguerreMeasure α)).symm)

/-- **Complete orthonormal Hilbert basis of `L²(laguerreMeasure α)`** formed by the
unit-normalized generalized Laguerre polynomials `ℓ_k^{(α)}` for `-1 < α`. -/
def unitLaguerreHilbertBasis (α : ℝ) (hα : -1 < α) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (laguerreMeasure α)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_unitLaguerreLp hα)
    (orthogonal_span_range_unitLaguerreLp_eq_bot hα)

/-- Element-level characterization of `unitLaguerreHilbertBasis`. -/
theorem coeFn_unitLaguerreHilbertBasis {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ⇑(unitLaguerreHilbertBasis α hα k) =ᵐ[laguerreMeasure α]
      fun t ↦ (unitLaguerrePoly α k).eval t := by
  have h : unitLaguerreHilbertBasis α hα k = unitLaguerreLp hα k := by
    rw [unitLaguerreHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [h]
  exact coeFn_unitLaguerreLp hα k

/-- Inner product of `f ∈ L²(laguerreMeasure α)` against `unitLaguerreHilbertBasis α hα k`
expressed as a Lebesgue integral on `(0, ∞)`. -/
theorem inner_unitLaguerreHilbertBasis_eq_integral {α : ℝ} (hα : -1 < α)
    (f : Lp ℝ 2 (laguerreMeasure α)) (k : ℕ) :
    inner ℝ (unitLaguerreHilbertBasis α hα k) f =
      ∫ t in Ioi (0 : ℝ), laguerreWeight α t * ((unitLaguerrePoly α k).eval t * f t) := by
  rw [L2.inner_def]
  have hae : (fun t ↦ inner ℝ ((unitLaguerreHilbertBasis α hα k) t) (f t)) =ᵐ[laguerreMeasure α]
      fun t ↦ (unitLaguerrePoly α k).eval t * f t := by
    filter_upwards [coeFn_unitLaguerreHilbertBasis hα k] with t ht
    rw [ht, Real.inner_apply]
  rw [integral_congr_ae hae, integral_laguerreMeasure_eq_setIntegral_Ioi hα]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ rfl

end Polynomial

/-! ### 3. Differentiation Formulas and Laguerre Functions -/

namespace Polynomial

/-- First-order derivative shift for orthonormal Laguerre polynomials:
`(ℓ_{k+1}^{(α)})' = -√(k + 1) * ℓ_k^{(α + 1)}` for all real `α`. -/
theorem derivative_unitLaguerrePoly_succ (α : ℝ) (k : ℕ) :
    (unitLaguerrePoly α (k + 1)).derivative =
      -C (Real.sqrt ((k : ℝ) + 1)) * unitLaguerrePoly (α + 1) k := by
  rw [unitLaguerrePoly_def, unitLaguerrePoly_def, derivative_C_mul, derivative_genLaguerre_succ]
  have hk1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have harg : ((k + 1 : ℕ) : ℝ) + α + 1 = (k : ℝ) + (α + 1) + 1 := by push_cast; ring
  have hsqrt : Real.sqrt (((k + 1)! : ℝ) / Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1)) =
      Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k ! : ℝ) / Real.Gamma ((k : ℝ) + (α + 1) + 1)) := by
    rw [hk1, harg, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [hsqrt, map_mul]
  ring

/-- Higher-order derivative formula for orthonormal Laguerre polynomials for all real `α`:
`(d/dt)^r ℓ_k^{(α)} = (-1)^r √(k! / (k - r)!) ℓ_{k - r}^{(α + r)}` for `r ≤ k`, and `0`
for `k < r`. -/
theorem iterate_derivative_unitLaguerrePoly (α : ℝ) (r k : ℕ) :
    (Polynomial.derivative^[r]) (unitLaguerrePoly α k) =
      if r ≤ k then
        C ((-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / ((k - r)! : ℝ))) *
          unitLaguerrePoly (α + r) (k - r)
      else 0 := by
  induction r generalizing α k with
  | zero => simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    by_cases hle : r + 1 ≤ k
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hle
      have hr : r ≤ m + r := Nat.le_add_left r m
      have hsub2 : m + r + 1 - (r + 1) = m := by omega
      have hsub3 : m + r - r = m := Nat.add_sub_cancel m r
      rw [ite_eq_left hle, show m + (r + 1) = (m + r) + 1 by ring,
        derivative_unitLaguerrePoly_succ α (m + r), neg_mul, iterate_derivative_neg,
        iterate_derivative_C_mul, ih (α + 1) (m + r), ite_eq_left hr, hsub3, hsub2]
      have hfac : ((m + r + 1)! : ℝ) / (m ! : ℝ) =
          (((m + r : ℕ) : ℝ) + 1) * (((m + r)! : ℝ) / (m ! : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add (m + r) 1, Nat.cast_one]
        ring
      have hsq : Real.sqrt (((m + r + 1)! : ℝ) / (m ! : ℝ)) =
          Real.sqrt (((m + r : ℕ) : ℝ) + 1) * Real.sqrt (((m + r)! : ℝ) / (m ! : ℝ)) := by
        rw [hfac, Real.sqrt_mul (by positivity)]
      rw [hsq, show α + 1 + (r : ℝ) = α + ((r + 1 : ℕ) : ℝ) by push_cast; ring,
        ← mul_assoc, ← neg_mul, ← map_mul, ← map_neg]
      congr 2
      push_cast
      ring
    · rw [ite_eq_right hle]
      cases k with
      | zero =>
        rw [unitLaguerrePoly_zero, derivative_C]
        exact Function.iterate_fixed derivative_zero r
      | succ n =>
        have hlt : ¬ r ≤ n := by omega
        rw [derivative_unitLaguerrePoly_succ α n, neg_mul, iterate_derivative_neg,
          iterate_derivative_C_mul, ih (α + 1) n, ite_eq_right hlt, mul_zero, neg_zero]

/-- Pointwise `iteratedDeriv` of `t ↦ (unitLaguerrePoly α k).eval t` equals polynomial evaluation
of `(derivative^[r]) (unitLaguerrePoly α k)`. -/
theorem iteratedDeriv_eval_unitLaguerrePoly (α : ℝ) (r k : ℕ) (t : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ (unitLaguerrePoly α k).eval x) t =
      ((Polynomial.derivative^[r]) (unitLaguerrePoly α k)).eval t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have heq : iteratedDeriv r (fun x : ℝ ↦ (unitLaguerrePoly α k).eval x) =
        fun x : ℝ ↦ ((Polynomial.derivative^[r]) (unitLaguerrePoly α k)).eval x := by
      ext y
      exact ih y
    rw [heq, Polynomial.deriv]

end Polynomial

namespace Real

/-- Normalized Laguerre function `φ_k^{(α)}(t) = ℓ_k^{(α)}(t) * t ^ (α / 2) * exp (-t / 2)`
for `t > 0` (totalized via `Real.rpow` at `t ≤ 0`). -/
@[expose] def laguerreFun (α : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (Polynomial.unitLaguerrePoly α k).eval t * t ^ (α / 2) * Real.exp (-t / 2)

/-- Definitional unfolding of `Real.laguerreFun`. -/
theorem laguerreFun_def (α : ℝ) (k : ℕ) (t : ℝ) :
    laguerreFun α k t =
      (Polynomial.unitLaguerrePoly α k).eval t * t ^ (α / 2) * Real.exp (-t / 2) :=
  rfl

/-- Weight factorization `laguerreFun α k t = (unitLaguerrePoly α k).eval t * √w(t)` for `0 < t`. -/
theorem laguerreFun_eq_eval_mul_sqrt_laguerreWeight (α : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    laguerreFun α k t =
      (Polynomial.unitLaguerrePoly α k).eval t * Real.sqrt (MeasureTheory.laguerreWeight α t) := by
  rw [laguerreFun_def, MeasureTheory.sqrt_laguerreWeight α ht, mul_assoc]

/-- Continuity of `laguerreFun α k` on `(0, ∞)` (and on `[0, ∞)` when `0 ≤ α`). -/
theorem continuousOn_laguerreFun (α : ℝ) (k : ℕ) :
    ContinuousOn (laguerreFun α k) (Ioi 0) :=
  (((Polynomial.unitLaguerrePoly α k).continuous.continuousOn).mul
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne')).mul
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn

/-- Continuity of `laguerreFun α k` on `[0, ∞)` when `0 ≤ α`. -/
theorem continuousOn_laguerreFun_Ici {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    ContinuousOn (laguerreFun α k) (Ici 0) :=
  (((Polynomial.unitLaguerrePoly α k).continuous.continuousOn).mul
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))).mul
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn

/-- Limit `laguerreFun α k t → 0` as `t → +∞`. -/
theorem tendsto_laguerreFun_atTop (α : ℝ) (k : ℕ) :
    Tendsto (laguerreFun α k) atTop (𝓝 0) := by
  have heq : laguerreFun α k =ᶠ[atTop] fun t ↦
      ∑ j ∈ range (k + 1),
        (Polynomial.unitLaguerrePoly α k).coeff j *
          (t ^ (α / 2 + j) * Real.exp (-(1 / 2 : ℝ) * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [laguerreFun_def]
    have hdeg : (Polynomial.unitLaguerrePoly α k).natDegree < k + 1 := by
      have := Polynomial.natDegree_C_mul_le
        (Real.sqrt ((k ! : ℝ) / Real.Gamma (k + α + 1))) (Polynomial.genLaguerre ℝ α k)
      rw [Polynomial.unitLaguerrePoly_def]
      exact (this.trans (Polynomial.natDegree_genLaguerre ℝ α k).le).trans_lt (Nat.lt_succ_self k)
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add ht, Real.rpow_natCast, show -t / 2 = -(1 / 2 : ℝ) * t by ring]
    ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _j ∈ range (k + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (α / 2 + (j : ℝ)) (1 / 2) (by norm_num)).const_mul _

/-- Weighted derivative reduction formula (`\eqref{reduction}`):
for `r ≤ k` and `0 < t`,
`(ℓ_k^{(α)})^{(r)}(t) * √w(t) = (-1)^r √(k! / (k - r)!) t^{-r / 2} φ_{k - r}^{(α + r)}(t)`. -/
theorem iteratedDeriv_unitLaguerrePoly_mul_sqrt_laguerreWeight (α : ℝ)
    {r k : ℕ} (hrk : r ≤ k) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t *
        Real.sqrt (MeasureTheory.laguerreWeight α t) =
      (-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / ((k - r)! : ℝ)) *
        t ^ (-(r : ℝ) / 2) * laguerreFun (α + r) (k - r) t := by
  rw [Polynomial.iteratedDeriv_eval_unitLaguerrePoly,
    Polynomial.iterate_derivative_unitLaguerrePoly α r k, ite_eq_left hrk,
    Polynomial.eval_mul, Polynomial.eval_C,
    MeasureTheory.sqrt_laguerreWeight α ht, laguerreFun_def]
  have hpow : t ^ (-(r : ℝ) / 2) * t ^ ((α + (r : ℝ)) / 2) = t ^ (α / 2) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  calc (-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / ((k - r)! : ℝ)) *
        (Polynomial.unitLaguerrePoly (α + r) (k - r)).eval t *
        (t ^ (α / 2) * Real.exp (-t / 2))
      = (-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / ((k - r)! : ℝ)) *
          (Polynomial.unitLaguerrePoly (α + r) (k - r)).eval t *
          ((t ^ (-(r : ℝ) / 2) * t ^ ((α + (r : ℝ)) / 2)) * Real.exp (-t / 2)) := by
        rw [hpow]
    _ = _ := by ring

/-- Derivative of `laguerreFun α k` at `0 < t`:
`φ'(t) = (α / (2t) - 1/2) φ(t) + (ℓ_k^{(α)})'(t) t^{α/2} exp (-t/2)`. -/
theorem hasDerivAt_laguerreFun (α : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laguerreFun α k)
      ((α / (2 * t) - 1 / 2) * laguerreFun α k t +
        (Polynomial.unitLaguerrePoly α k).derivative.eval t * t ^ (α / 2) * Real.exp (-t / 2))
      t := by
  have hpoly : HasDerivAt (fun x ↦ (Polynomial.unitLaguerrePoly α k).eval x)
      ((Polynomial.unitLaguerrePoly α k).derivative.eval t) t :=
    (Polynomial.unitLaguerrePoly α k).hasDerivAt t
  have hrpow : HasDerivAt (fun x ↦ x ^ (α / 2)) ((α / 2) * t ^ (α / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hexp : HasDerivAt (fun x ↦ Real.exp (-x / 2)) (Real.exp (-t / 2) * (-1 / 2)) t := by
    simpa [neg_div] using ((hasDerivAt_id t).neg.div_const 2).exp
  have hprod := (hpoly.mul hrpow).mul hexp
  refine hprod.congr_deriv ?_
  have hpow1 : t ^ (α / 2 - 1) = t⁻¹ * t ^ (α / 2) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, mul_comm]
  simp only [laguerreFun_def, Pi.mul_apply]
  rw [hpow1]
  field_simp [ht.ne']
  ring

/-- **Sturm–Liouville ODE for the Laguerre functions** `φ = laguerreFun β m`:
for `β : ℝ` and `0 < t`, letting `ν = 4 * m + 2 * β + 2`,
`(t * φ'(t))' + (ν / 4 - t / 4 - β ^ 2 / (4 * t)) * φ(t) = 0`. -/
theorem laguerreFun_sturmLiouville_ode (β : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let P := Polynomial.unitLaguerrePoly β m
    let φ' : ℝ → ℝ := fun x ↦
      (β / (2 * x) - 1 / 2) * laguerreFun β m x +
        P.derivative.eval x * x ^ (β / 2) * Real.exp (-x / 2)
    HasDerivAt (fun x ↦ x * φ' x)
      (-((4 * (m : ℝ) + 2 * β + 2) / 4 - t / 4 - β ^ 2 / (4 * t)) * laguerreFun β m t) t := by
  intro P φ'
  let W : ℝ → ℝ := fun x ↦ x ^ (β / 2) * Real.exp (-x / 2)
  have hW_deriv : ∀ x > 0, HasDerivAt W ((β / (2 * x) - 1 / 2) * W x) x := by
    intro x hx
    have hr : HasDerivAt (fun y ↦ y ^ (β / 2)) ((β / 2) * x ^ (β / 2 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have he : HasDerivAt (fun y ↦ Real.exp (-y / 2)) (Real.exp (-x / 2) * (-1 / 2)) x := by
      simpa [neg_div] using ((hasDerivAt_id x).neg.div_const 2).exp
    refine (hr.mul he).congr_deriv ?_
    have hpow1 : x ^ (β / 2 - 1) = x⁻¹ * x ^ (β / 2) := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, mul_comm]
    dsimp [W]
    rw [hpow1]
    field_simp [hx.ne']
    ring
  have hprod_ev : (fun x ↦ x * φ' x) =ᶠ[𝓝 t] fun x ↦
      ((β / 2 - x / 2) * P.eval x + x * P.derivative.eval x) * W x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    dsimp [φ', W]
    rw [laguerreFun_def]
    field_simp [hx0]
    ring
  have hpoly_deriv : HasDerivAt
      (fun x ↦ (β / 2 - x / 2) * P.eval x + x * P.derivative.eval x)
      ((-1 / 2) * P.eval t + (β / 2 - t / 2) * P.derivative.eval t +
        (1 * P.derivative.eval t + t * P.derivative.derivative.eval t)) t := by
    have hlin : HasDerivAt (fun x ↦ β / 2 - x / 2) (-1 / 2) t :=
      ((hasDerivAt_const t (β / 2)).sub ((hasDerivAt_id t).div_const 2)).congr_deriv (by norm_num)
    have hP : HasDerivAt (fun x ↦ P.eval x) (P.derivative.eval t) t := P.hasDerivAt t
    have hP' : HasDerivAt (fun x ↦ P.derivative.eval x) (P.derivative.derivative.eval t) t :=
      P.derivative.hasDerivAt t
    exact (hlin.mul hP).add ((hasDerivAt_id t).mul hP')
  have hode_poly : t * P.derivative.derivative.eval t +
      (β + 1 - t) * P.derivative.eval t + (m : ℝ) * P.eval t = 0 := by
    have hgen := congrArg (Polynomial.eval t) (Polynomial.genLaguerre_ode ℝ β m)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero] at hgen
    have hP_def : P = Polynomial.C (Real.sqrt ((m ! : ℝ) / Real.Gamma (m + β + 1))) *
        Polynomial.genLaguerre ℝ β m := rfl
    rw [hP_def, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination Real.sqrt ((m ! : ℝ) / Real.Gamma (m + β + 1)) * hgen
  have hcoeff_eq : (-1 / 2) * P.eval t + (β / 2 - t / 2) * P.derivative.eval t +
        (1 * P.derivative.eval t + t * P.derivative.derivative.eval t) +
      ((β / 2 - t / 2) * P.eval t + t * P.derivative.eval t) * (β / (2 * t) - 1 / 2) =
      -((4 * (m : ℝ) + 2 * β + 2) / 4 - t / 4 - β ^ 2 / (4 * t)) * P.eval t := by
    field_simp [ht.ne']
    linear_combination 16 * t * hode_poly
  have htot := (hpoly_deriv.mul (hW_deriv t ht)).congr_of_eventuallyEq hprod_ev
  refine htot.congr_deriv ?_
  dsimp [W]
  rw [laguerreFun_def]
  linear_combination (t ^ (β / 2) * Real.exp (-t / 2)) * hcoeff_eq

/-! ### 4. Wendel Gamma–Factorial Power Bounds -/

private lemma Gamma_add_nat_eq_prod_mul {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.Gamma (y + n) = (∏ i ∈ range n, (y + i)) * Real.Gamma y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : y + (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hyn, ih, prod_range_succ]
    ring

private lemma rpow_le_add_mul_rpow {m n : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (m : ℝ) ^ s * ((m : ℝ) + n + 1 + s) ^ (1 - s) ≤ (m : ℝ) + n + 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : (0 : ℝ) < (m : ℝ) + n + 1 + s := by positivity
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · simp; linarith
  have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt
  have hy := Real.geom_mean_le_arith_mean2_weighted hs0 h1ms.le hm0.le hx0.le
    (by ring : s + (1 - s) = 1)
  have hbound : s * (m : ℝ) + (1 - s) * ((m : ℝ) + n + 1 + s) ≤ (m : ℝ) + n + 1 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact hy.trans hbound

/-- **Lower Wendel Gamma–factorial power bound**: for `0 ≤ β` and `1 ≤ m`,
`(m : ℝ) ^ β ≤ Real.Gamma (m + β + 1) / (m ! : ℝ)`. -/
theorem rpow_le_Gamma_add_div_factorial {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ β ≤ Real.Gamma (m + β + 1) / (m ! : ℝ) := by
  set n : ℕ := ⌊β⌋₊
  set s : ℝ := β - n
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hβ)
  have hs1 : s ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one β)).le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmx1 : (0 : ℝ) < (m : ℝ) + n + 1 := by positivity
  have hwendel := Real.mul_rpow_le_Gamma_add_div_Gamma hmx1 ⟨hs0, hs1⟩
  have hbase : (m : ℝ) ^ s ≤ ((m : ℝ) + n + 1) * ((m : ℝ) + n + 1 + s) ^ (s - 1) := by
    have hxpos : 0 < (m : ℝ) + n + 1 + s := by positivity
    have h1 : (m : ℝ) ^ s * ((m : ℝ) + n + 1 + s) ^ (1 - s) ≤ (m : ℝ) + n + 1 :=
      rpow_le_add_mul_rpow hm hs0 hs1
    have h2 : (m : ℝ) ^ s ≤ ((m : ℝ) + n + 1) * (((m : ℝ) + n + 1 + s) ^ (1 - s))⁻¹ :=
      (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hxpos _)).mpr h1
    rwa [← Real.rpow_neg hxpos.le, neg_sub] at h2
  have hfrac : (m : ℝ) ^ s ≤ Real.Gamma ((m : ℝ) + n + 1 + s) / Real.Gamma ((m : ℝ) + n + 1) :=
    hbase.trans hwendel
  have hprod : (m : ℝ) ^ n ≤ ∏ i ∈ range n, ((m : ℝ) + 1 + i) := by
    have hconst : (m : ℝ) ^ n = ∏ _i ∈ range n, (m : ℝ) := by
      rw [prod_const, card_range]
    rw [hconst]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hm0.le) fun i _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) i]
  have hGprod : Real.Gamma ((m : ℝ) + n + 1) / (m ! : ℝ) = ∏ i ∈ range n, ((m : ℝ) + 1 + i) := by
    have h1 : (m : ℝ) + n + 1 = ((m : ℝ) + 1) + n := by ring
    rw [h1, Gamma_add_nat_eq_prod_mul (by positivity : (0 : ℝ) < (m : ℝ) + 1) n,
      Real.Gamma_nat_eq_factorial]
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [mul_div_cancel_right₀ _ hmfac]
  have hmul := mul_le_mul hprod hfrac (Real.rpow_nonneg hm0.le s) (by positivity)
  have hG_ne : Real.Gamma ((m : ℝ) + n + 1) ≠ 0 := (Real.Gamma_pos_of_pos hmx1).ne'
  rw [← hGprod, mul_comm (Real.Gamma ((m : ℝ) + n + 1) / _), div_mul_div_cancel₀ hG_ne,
    show (m : ℝ) + n + 1 + s = (m : ℝ) + β + 1 by dsimp [s]; ring] at hmul
  have hpow : (m : ℝ) ^ n * (m : ℝ) ^ s = (m : ℝ) ^ β := by
    rw [← Real.rpow_natCast (m : ℝ) n, ← Real.rpow_add hm0]
    congr 1
    dsimp [s]; ring
  rwa [hpow] at hmul

/-- **Upper Wendel Gamma–factorial power bound**: for `0 ≤ β` and `m : ℕ`,
`Real.Gamma (m + β + 1) / (m ! : ℝ) ≤ (m + β + 1) ^ β`. -/
theorem Gamma_add_div_factorial_le_rpow {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    Real.Gamma (m + β + 1) / (m ! : ℝ) ≤ (m + β + 1) ^ β := by
  set n : ℕ := ⌊β⌋₊
  set s : ℝ := β - n
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hβ)
  have hs1 : s ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one β)).le
  have hmx1 : (0 : ℝ) < (m : ℝ) + n + 1 := by positivity
  have hwendel : Real.Gamma ((m : ℝ) + n + 1 + s) / Real.Gamma ((m : ℝ) + n + 1) ≤
      ((m : ℝ) + β + 1) ^ s := by
    have h1 := Real.Gamma_add_div_Gamma_le_rpow hmx1 ⟨hs0, hs1⟩
    have hnβ : (n : ℝ) ≤ β := Nat.floor_le hβ
    have h2 : ((m : ℝ) + n + 1) ^ s ≤ ((m : ℝ) + β + 1) ^ s :=
      Real.rpow_le_rpow hmx1.le (by linarith) hs0
    exact h1.trans h2
  have hprod : ∏ i ∈ range n, ((m : ℝ) + 1 + i) ≤ ((m : ℝ) + β + 1) ^ n := by
    have hconst : ((m : ℝ) + β + 1) ^ n = ∏ _i ∈ range n, ((m : ℝ) + β + 1) := by
      rw [prod_const, card_range]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
    have hnβ : (n : ℝ) ≤ β := Nat.floor_le hβ
    linarith
  have hGprod : Real.Gamma ((m : ℝ) + n + 1) / (m ! : ℝ) = ∏ i ∈ range n, ((m : ℝ) + 1 + i) := by
    have h1 : (m : ℝ) + n + 1 = ((m : ℝ) + 1) + n := by ring
    rw [h1, Gamma_add_nat_eq_prod_mul (by positivity : (0 : ℝ) < (m : ℝ) + 1) n,
      Real.Gamma_nat_eq_factorial]
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [mul_div_cancel_right₀ _ hmfac]
  have hG_ne : Real.Gamma ((m : ℝ) + n + 1) ≠ 0 := (Real.Gamma_pos_of_pos hmx1).ne'
  have hmul := mul_le_mul hprod hwendel
    (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos hmx1).le)
    (by positivity)
  rw [← hGprod, mul_comm (Real.Gamma ((m : ℝ) + n + 1) / _), div_mul_div_cancel₀ hG_ne,
    show (m : ℝ) + n + 1 + s = (m : ℝ) + β + 1 by dsimp [s]; ring] at hmul
  have hpow : ((m : ℝ) + β + 1) ^ n * ((m : ℝ) + β + 1) ^ s = ((m : ℝ) + β + 1) ^ β := by
    rw [← Real.rpow_natCast ((m : ℝ) + β + 1) n, ← Real.rpow_add (by positivity)]
    congr 1
    dsimp [s]; ring
  rwa [hpow] at hmul

/-- Generalized binomial ratio bound for `0 ≤ β` and `j ≤ m`:
`Ring.choose (m + β) (m - j) / Ring.choose (m + β) m ≤ m ^ j / j!`. -/
theorem choose_add_div_choose_le {β : ℝ} (hβ : 0 ≤ β) {m j : ℕ} (hjm : j ≤ m) :
    Ring.choose ((m : ℝ) + β) (m - j) / Ring.choose ((m : ℝ) + β) m ≤
      (m : ℝ) ^ j / (j ! : ℝ) := by
  have hch_pos : 0 < Ring.choose ((m : ℝ) + β) m := by
    have h := Polynomial.ring_choose_add_sub_one_pos (by linarith : 0 < β + 1) m
    rwa [show (m : ℝ) + (β + 1) - 1 = (m : ℝ) + β by ring] at h
  have hpoch : (j ! : ℝ) ≤ (ascPochhammer ℝ j).eval (β + 1) := by
    have heq : (j ! : ℝ) = (ascPochhammer ℝ j).eval 1 := (ascPochhammer_eval_one ℝ j).symm
    rw [heq]
    clear heq hjm
    induction j with
    | zero => simp
    | succ k ih =>
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
      have hk : 0 ≤ (ascPochhammer ℝ k).eval 1 := by
        rw [ascPochhammer_eval_one]
        positivity
      exact mul_le_mul ih (by linarith) (by positivity) (by linarith)
  have hmul : (ascPochhammer ℝ j).eval (β + 1) *
      (((m - j)! : ℝ) * Ring.choose ((m : ℝ) + β) (m - j)) =
      (m ! : ℝ) * Ring.choose ((m : ℝ) + β) m := by
    have hfact : ∀ (r : ℝ) (n : ℕ),
        (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
      intro r n
      have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
        simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
      rwa [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h1
    rw [show (m : ℝ) + β = (β + 1) + m - 1 by ring, hfact (β + 1) m,
      show (β + 1) + m - 1 = (β + 1 + j) + ((m - j : ℕ) : ℝ) - 1 by
        rw [Nat.cast_sub hjm]; ring,
      hfact (β + 1 + j) (m - j)]
    have hm_mul := congrArg (Polynomial.eval (β + 1)) (ascPochhammer_mul ℝ j (m - j))
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.add_sub_of_le hjm] at hm_mul
    exact hm_mul
  have hdesc : (m ! : ℝ) / ((m - j)! : ℝ) ≤ (m : ℝ) ^ j := by
    have hprod : (m ! : ℝ) / ((m - j)! : ℝ) = ∏ i ∈ range j, ((m : ℝ) - i) := by
      have hni : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
      rw [div_eq_iff hni, mul_comm]
      clear hni hmul hpoch hch_pos
      induction j with
      | zero => simp
      | succ k ih =>
        have hk : k ≤ m := Nat.le_of_succ_le hjm
        have hstep : m - k = (m - (k + 1)) + 1 := by omega
        rw [ih hk, hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub hjm, prod_range_succ]
        push_cast
        ring
    rw [hprod]
    have hconst : (m : ℝ) ^ j = ∏ _i ∈ range j, (m : ℝ) := by
      rw [prod_const, card_range]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hij : i ≤ m := (mem_range.mp hi).le.trans hjm
      linarith [show (i : ℝ) ≤ m from by exact_mod_cast hij]
    · linarith [Nat.cast_nonneg (α := ℝ) i]
  have hmj_ne : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have hpoch_pos : 0 < (ascPochhammer ℝ j).eval (β + 1) := by
    have : 0 < (j ! : ℝ) := Nat.cast_pos.mpr j.factorial_pos
    linarith
  have hratio : Ring.choose ((m : ℝ) + β) (m - j) / Ring.choose ((m : ℝ) + β) m =
      ((m ! : ℝ) / ((m - j)! : ℝ)) / (ascPochhammer ℝ j).eval (β + 1) := by
    field_simp [hch_pos.ne', hmj_ne, hpoch_pos.ne']
    linear_combination hmul
  rw [hratio]
  have hle1 : ((m ! : ℝ) / ((m - j)! : ℝ)) / (ascPochhammer ℝ j).eval (β + 1) ≤
      ((m ! : ℝ) / ((m - j)! : ℝ)) / (j ! : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpoch
  exact hle1.trans (div_le_div_of_nonneg_right hdesc (by positivity))

end Real
