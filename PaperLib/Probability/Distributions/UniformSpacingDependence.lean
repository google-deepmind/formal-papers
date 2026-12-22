module

public import PaperLib.Probability.Distributions.UniformDifference
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dependence Structure of Consecutive Uniform Spacings

This module develops the exact joint second-moment, covariance, Pearson correlation, and
2-dependence structure of consecutive absolute spacings `R_k = |X_{k+1} - X_k|` formed by
independent standard uniform random variables `X_i ~ U(0, 1)`, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.conditional_abs_sub_unitInterval`: exact evaluation
  `∫ y in 0..1, |x - y| = (1 / 2) * (x ^ 2 + (1 - x) ^ 2)` for `x ∈ [0, 1]`.
- `ProbabilityTheory.conditional_abs_sub_sq_poly` and
  `ProbabilityTheory.integral_conditional_abs_sub_sq_poly`: polynomial expansion and unit-interval
  integral `∫ x in 0..1, ((1 / 2) * (x ^ 2 + (1 - x) ^ 2)) ^ 2 = 7 / 60`.
- `ProbabilityTheory.expectation_consecutive_uniform_spacings_mul`: joint cross-moment
  `E[|X_{k+1} - X_k| * |X_k - X_{k-1}|] = 7 / 60` for `1 ≤ k`.
- `ProbabilityTheory.covariance_consecutive_uniform_spacings` and
  `ProbabilityTheory.pearsonCorr_consecutive_uniform_spacings`: exact consecutive covariance
  `1 / 180` and Pearson linear correlation `1 / 10`.
- `ProbabilityTheory.indepFun_nonadjacent_uniform_spacings`: 2-dependence (independence of
  `R_j` and `R_k` whenever `j + 2 ≤ k`).
- `ProbabilityTheory.expectation_sum_uniform_spacings`: linearity of expectation
  `E[∑ k < M, |X_{k+1} - X_k|] = M / 3`.
- `ProbabilityTheory.uniformSpacing_three_coord_witness`: concrete realization on the 3-fold
  product `Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)`.

## References

* Zheng Cao, Benjamin Lu Davis, Wanchaloem Wunkaew, Xinyu Chang, *Elevator Optimization:
  Application of Spatial Process and Gibbs Random Field Approaches for Dumbwaiter Modeling and
  Multi-Dumbwaiter Systems*, arXiv:2209.12401 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Interval

namespace ProbabilityTheory

/-! ### Conditional First Moment and Second Cross-Moment Integrals -/

/-- For `x ∈ [0, 1]`, the conditional expected absolute distance `∫ y in 0..1, |x - y|` to an
independent `U(0, 1)` variable equals `(1 / 2) * (x ^ 2 + (1 - x) ^ 2)`. -/
theorem conditional_abs_sub_unitInterval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y in (0 : ℝ)..1, |x - y|) = (1 / 2 : ℝ) * (x ^ 2 + (1 - x) ^ 2) := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ |x - y|) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hxmem : x ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨hx0, hx1⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left hxmem))
    (hint.mono_set (Set.uIcc_subset_uIcc_right hxmem))]
  have hleft : (∫ y in (0 : ℝ)..x, |x - y|) = (1 / 2 : ℝ) * x ^ 2 := by
    have hcongr : ∀ y ∈ Set.uIoc 0 x, |x - y| = x - y := by
      intro y hy
      rw [Set.uIoc_of_le hx0] at hy
      exact abs_of_nonneg (sub_nonneg.mpr hy.2)
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ x * t - (1 / 2 : ℝ) * t ^ 2) (x - y) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ x * t) (x * 1) y := (hasDerivAt_id y).const_mul x
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
          ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * y ^ (2 - 1))) y := (hasDerivAt_pow 2 y).const_mul _
      convert h1.sub h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 x)]
    ring
  have hright : (∫ y in x..1, |x - y|) = (1 / 2 : ℝ) * (1 - x) ^ 2 := by
    have hcongr : ∀ y ∈ Set.uIoc x 1, |x - y| = y - x := by
      intro y hy
      rw [Set.uIoc_of_le hx1] at hy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.1))]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
    have hderiv : ∀ y ∈ Set.uIcc x 1,
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - x * t) (y - x) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
          ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * y ^ (2 - 1))) y := (hasDerivAt_pow 2 y).const_mul _
      have h2 : HasDerivAt (fun t : ℝ ↦ x * t) (x * 1) y := (hasDerivAt_id y).const_mul x
      convert h1.sub h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) x 1)]
    ring
  rw [hleft, hright]
  ring

/-- Expanded polynomial form of the squared conditional expectation of `|x - U|` on `[0, 1]`. -/
theorem conditional_abs_sub_sq_poly (x : ℝ) :
    ((1 / 2 : ℝ) * (x ^ 2 + (1 - x) ^ 2)) ^ 2 = x ^ 4 - 2 * x ^ 3 + 2 * x ^ 2 - x + 1 / 4 := by
  ring

/-- Unit-interval integral of the squared conditional expectation polynomial equals `7 / 60`. -/
theorem integral_conditional_abs_sub_sq_poly :
    (∫ x in (0 : ℝ)..1, (x ^ 4 - 2 * x ^ 3 + 2 * x ^ 2 - x + 1 / 4)) = 7 / 60 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦ (1 / 5 : ℝ) * t ^ 5 - (1 / 2 : ℝ) * t ^ 4 + (2 / 3 : ℝ) * t ^ 3 -
          (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t)
        (x ^ 4 - 2 * x ^ 3 + 2 * x ^ 2 - x + 1 / 4) x := by
    intro x _
    have h5 : HasDerivAt (fun t : ℝ ↦ (1 / 5 : ℝ) * t ^ 5)
        ((1 / 5 : ℝ) * (((5 : ℕ) : ℝ) * x ^ (5 - 1))) x := (hasDerivAt_pow 5 x).const_mul _
    have h4 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4)
        ((1 / 2 : ℝ) * (((4 : ℕ) : ℝ) * x ^ (4 - 1))) x := (hasDerivAt_pow 4 x).const_mul _
    have h3 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 3)
        ((2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * x ^ (3 - 1))) x := (hasDerivAt_pow 3 x).const_mul _
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
        ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * x ^ (2 - 1))) x := (hasDerivAt_pow 2 x).const_mul _
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t) ((1 / 4 : ℝ) * 1) x :=
      (hasDerivAt_id x).const_mul _
    convert (((h5.sub h4).add h3).sub h2).add h1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-! ### Three-Variable Consecutive Spacing Helpers -/

private theorem expectation_uniform_spacings_mul_three {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin 3 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun Y P)
    (hunif : ∀ i : Fin 3, pdf.IsUniform (Y i) (Set.Icc (0 : ℝ) 1) P) :
    P[fun ω ↦ |Y 2 ω - Y 1 ω| * |Y 1 ω - Y 0 ω|] = 7 / 60 := by
  let Y' : Fin 3 → Ω → ℝ := fun i ↦ (hunif i).aemeasurable.mk (Y i)
  have hY'_meas : ∀ i : Fin 3, Measurable (Y' i) :=
    fun i ↦ (hunif i).aemeasurable.measurable_mk
  have hY'_ae : ∀ i : Fin 3, Y i =ᵐ[P] Y' i :=
    fun i ↦ (hunif i).aemeasurable.ae_eq_mk
  have hint_congr : P[fun ω ↦ |Y 2 ω - Y 1 ω| * |Y 1 ω - Y 0 ω|] =
      P[fun ω ↦ |Y' 2 ω - Y' 1 ω| * |Y' 1 ω - Y' 0 ω|] := by
    refine integral_congr_ae ?_
    filter_upwards [hY'_ae 0, hY'_ae 1, hY'_ae 2] with ω h0 h1 h2
    rw [h0, h1, h2]
  rw [hint_congr]
  have hindep' : iIndepFun Y' P := hindep.congr hY'_ae
  let μ₀ := TauCeti.Probability.uniformMeasure 0 1
  have hlaw' : ∀ i : Fin 3, HasLaw (Y' i) μ₀ P :=
    fun i ↦ (isUniform_Icc_zero_one_iff_hasLaw_uniformMeasure.mp (hunif i)).congr (hY'_ae i).symm
  have hind_pair : Y' 0 ⟂ᵢ[P] Y' 2 := hindep'.indepFun (by decide : (0 : Fin 3) ≠ 2)
  have hlaw_pair : HasLaw (fun ω ↦ (Y' 0 ω, Y' 2 ω)) (μ₀.prod μ₀) P :=
    hind_pair.hasLaw_prod (hlaw' 0) (hlaw' 2)
  have hind_triple : Y' 1 ⟂ᵢ[P] (fun ω ↦ (Y' 0 ω, Y' 2 ω)) :=
    (hindep'.indepFun_prodMk hY'_meas 0 2 1 (by decide) (by decide)).symm
  have hlaw_triple : HasLaw (fun ω ↦ (Y' 1 ω, (Y' 0 ω, Y' 2 ω))) (μ₀.prod (μ₀.prod μ₀)) P :=
    hind_triple.hasLaw_prod (hlaw' 1) hlaw_pair
  let g : ℝ × (ℝ × ℝ) → ℝ := fun t ↦ |t.2.2 - t.1| * |t.1 - t.2.1|
  have hg_meas : Measurable g := by fun_prop
  rw [show (fun ω ↦ |Y' 2 ω - Y' 1 ω| * |Y' 1 ω - Y' 0 ω|) =
      g ∘ (fun ω ↦ (Y' 1 ω, (Y' 0 ω, Y' 2 ω))) from rfl,
    hlaw_triple.integral_comp hg_meas.aestronglyMeasurable]
  have hg_int : Integrable g (μ₀.prod (μ₀.prod μ₀)) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have h1 : ∀ᵐ x ∂μ₀, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [show μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1) from
        uniformMeasure_zero_one_eq_restrict_Icc_zero_one, ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ fun _ hx ↦ hx
    have h2 : ∀ᵐ p ∂(μ₀.prod μ₀), p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)]
      filter_upwards [h1] with y hy
      filter_upwards [h1] with z hz
      exact ⟨hy, hz⟩
    have hae_bound : ∀ᵐ t ∂(μ₀.prod (μ₀.prod μ₀)), ‖g t‖ₑ ≤ 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hg_meas.eNorm measurable_const)]
      filter_upwards [h1] with x hx
      filter_upwards [h2] with p hp
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      have hb1 : |p.2 - x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hp.2.1, hp.2.2]
      have hb2 : |x - p.1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hp.1.1, hp.1.2]
      have hmul : |p.2 - x| * |x - p.1| ≤ 1 := by
        nlinarith [abs_nonneg (p.2 - x), abs_nonneg (x - p.1)]
      exact (ENNReal.ofReal_le_ofReal hmul).trans_eq ENNReal.ofReal_one
    calc
      ∫⁻ t, ‖g t‖ₑ ∂(μ₀.prod (μ₀.prod μ₀))
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(μ₀.prod (μ₀.prod μ₀)) := lintegral_mono_ae hae_bound
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  rw [MeasureTheory.integral_prod g hg_int]
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ p : ℝ × ℝ, g (x, p) ∂(μ₀.prod μ₀)) = ((1 / 2 : ℝ) * (x ^ 2 + (1 - x) ^ 2)) ^ 2 := by
    intro x hx
    have hprod_fact : (∫ p : ℝ × ℝ, |p.2 - x| * |x - p.1| ∂(μ₀.prod μ₀)) =
        (∫ y : ℝ, |x - y| ∂μ₀) * (∫ z : ℝ, |z - x| ∂μ₀) := by
      have hswap : (∫ p : ℝ × ℝ, |p.2 - x| * |x - p.1| ∂(μ₀.prod μ₀)) =
          ∫ p : ℝ × ℝ, |x - p.1| * |p.2 - x| ∂(μ₀.prod μ₀) := by
        congr 1 with p; ring
      rw [hswap]
      exact MeasureTheory.integral_prod_mul
        (f := fun y : ℝ ↦ |x - y|) (g := fun z : ℝ ↦ |z - x|)
    rw [hprod_fact]
    have h1 : (∫ y : ℝ, |x - y| ∂μ₀) = (1 / 2 : ℝ) * (x ^ 2 + (1 - x) ^ 2) := by
      rw [show μ₀ = TauCeti.Probability.uniformMeasure 0 1 from rfl,
        TauCeti.Probability.integral_uniformMeasure zero_le_one (fun y : ℝ ↦ |x - y|)]
      simp [conditional_abs_sub_unitInterval hx.1 hx.2]
    have h2 : (∫ z : ℝ, |z - x| ∂μ₀) = (1 / 2 : ℝ) * (x ^ 2 + (1 - x) ^ 2) := by
      simp_rw [abs_sub_comm _ x]
      exact h1
    rw [h1, h2]
    ring
  have houter := setIntegral_congr_fun (μ := volume) measurableSet_Icc hinner
  rw [← uniformMeasure_zero_one_eq_restrict_Icc_zero_one] at houter
  rw [houter, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp_rw [conditional_abs_sub_sq_poly, integral_conditional_abs_sub_sq_poly]
  norm_num

private theorem covariance_uniform_spacings_three {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin 3 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun Y P)
    (hunif : ∀ i : Fin 3, pdf.IsUniform (Y i) (Set.Icc (0 : ℝ) 1) P) :
    cov[fun ω ↦ |Y 2 ω - Y 1 ω|, fun ω ↦ |Y 1 ω - Y 0 ω|; P] = 1 / 180 := by
  have hlaw21 : HasLaw (fun ω ↦ |Y 2 ω - Y 1 ω|) triangularSpacingMeasure P :=
    hasLaw_abs_sub_uniform_triangularSpacing (hunif 1) (hunif 2)
      (hindep.indepFun (by decide : (1 : Fin 3) ≠ 2))
  have hlaw10 : HasLaw (fun ω ↦ |Y 1 ω - Y 0 ω|) triangularSpacingMeasure P :=
    hasLaw_abs_sub_uniform_triangularSpacing (hunif 0) (hunif 1)
      (hindep.indepFun (by decide : (0 : Fin 3) ≠ 1))
  have hmem21 : MemLp (fun ω ↦ |Y 2 ω - Y 1 ω|) 2 P :=
    hlaw21.memLp memLp_two_id_triangularSpacingMeasure
  have hmem10 : MemLp (fun ω ↦ |Y 1 ω - Y 0 ω|) 2 P :=
    hlaw10.memLp memLp_two_id_triangularSpacingMeasure
  rw [covariance_eq_sub hmem21 hmem10]
  simp only [Pi.mul_apply]
  rw [expectation_uniform_spacings_mul_three hindep hunif,
    expectation_abs_sub_uniform (hunif 1) (hunif 2)
      (hindep.indepFun (by decide : (1 : Fin 3) ≠ 2)),
    expectation_abs_sub_uniform (hunif 0) (hunif 1)
      (hindep.indepFun (by decide : (0 : Fin 3) ≠ 1))]
  norm_num

private theorem pearsonCorr_uniform_spacings_three {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin 3 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun Y P)
    (hunif : ∀ i : Fin 3, pdf.IsUniform (Y i) (Set.Icc (0 : ℝ) 1) P) :
    pearsonCorr (fun ω ↦ |Y 2 ω - Y 1 ω|) (fun ω ↦ |Y 1 ω - Y 0 ω|) P = 1 / 10 := by
  rw [pearsonCorr_def, covariance_uniform_spacings_three hindep hunif,
    variance_abs_sub_uniform (hunif 1) (hunif 2)
      (hindep.indepFun (by decide : (1 : Fin 3) ≠ 2)),
    variance_abs_sub_uniform (hunif 0) (hunif 1)
      (hindep.indepFun (by decide : (0 : Fin 3) ≠ 1))]
  have hsqrt : √(1 / 18 : ℝ) * √(1 / 18 : ℝ) = 1 / 18 := Real.mul_self_sqrt (by norm_num)
  rw [hsqrt]
  norm_num

private lemma fin3_triple_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun i : Fin 3 ↦ match i with
      | 0 => k - 1
      | 1 => k
      | 2 => k + 1) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega

/-! ### Main Theorems for Consecutive and Non-Adjacent Uniform Spacings -/

/-- Joint cross-moment of consecutive absolute spacings `|X_{k+1} - X_k|` and `|X_k - X_{k-1}|`
for independent `U(0, 1)` random variables (`1 ≤ k`) equals `7 / 60`. -/
theorem expectation_consecutive_uniform_spacings_mul {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ |X (k + 1) ω - X k ω| * |X k ω - X (k - 1) ω|] = 7 / 60 :=
  expectation_uniform_spacings_mul_three
    (hindep.precomp (fin3_triple_injective hk)) (fun _ ↦ hunif _)

/-- Covariance between consecutive absolute spacings `|X_{k+1} - X_k|` and `|X_k - X_{k-1}|`
for independent `U(0, 1)` random variables (`1 ≤ k`) equals `1 / 180`. -/
theorem covariance_consecutive_uniform_spacings {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {k : ℕ} (hk : 1 ≤ k) :
    cov[fun ω ↦ |X (k + 1) ω - X k ω|, fun ω ↦ |X k ω - X (k - 1) ω|; P] = 1 / 180 :=
  covariance_uniform_spacings_three
    (hindep.precomp (fin3_triple_injective hk)) (fun _ ↦ hunif _)

/-- Pearson linear correlation between consecutive absolute spacings `|X_{k+1} - X_k|` and
`|X_k - X_{k-1}|` for independent `U(0, 1)` random variables (`1 ≤ k`) equals `1 / 10`. -/
theorem pearsonCorr_consecutive_uniform_spacings {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {k : ℕ} (hk : 1 ≤ k) :
    pearsonCorr (fun ω ↦ |X (k + 1) ω - X k ω|)
      (fun ω ↦ |X k ω - X (k - 1) ω|) P = 1 / 10 :=
  pearsonCorr_uniform_spacings_three
    (hindep.precomp (fin3_triple_injective hk)) (fun _ ↦ hunif _)

/-- Non-adjacent absolute spacings `|X_{j+1} - X_j|` and `|X_{k+1} - X_k|` (`j + 2 ≤ k`) depend on
disjoint coordinate pairs and are therefore independent. -/
theorem indepFun_nonadjacent_uniform_spacings {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {j k : ℕ} (hjk : j + 2 ≤ k) :
    (fun ω ↦ |X (j + 1) ω - X j ω|) ⟂ᵢ[P] (fun ω ↦ |X (k + 1) ω - X k ω|) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ |p.2 - p.1|) := by fun_prop
  exact (hindep.indepFun_prodMk_prodMk₀ (fun i ↦ (hunif i).aemeasurable) j (j + 1) k (k + 1)
    (by omega) (by omega) (by omega) (by omega)).comp hmeas hmeas

/-- Expected total spacing `E[∑ k < M, |X_{k+1} - X_k|]` over `M` successive steps of
independent `U(0, 1)` random variables equals `M / 3`. -/
theorem expectation_sum_uniform_spacings {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    (M : ℕ) :
    P[fun ω ↦ ∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|] = (M : ℝ) / 3 := by
  have hint : ∀ k : ℕ, Integrable (fun ω ↦ |X (k + 1) ω - X k ω|) P := by
    intro k
    have hlaw := hasLaw_abs_sub_uniform_triangularSpacing (hunif k) (hunif (k + 1))
      (hindep.indepFun (by omega : k ≠ k + 1))
    exact hlaw.integrable (memLp_two_id_triangularSpacingMeasure.integrable one_le_two)
  have hterm : ∀ k : ℕ, P[fun ω ↦ |X (k + 1) ω - X k ω|] = 1 / 3 := fun k ↦
    expectation_abs_sub_uniform (hunif k) (hunif (k + 1)) (hindep.indepFun (by omega : k ≠ k + 1))
  have hsum_int : ∀ m : ℕ,
      Integrable (fun ω ↦ ∑ k ∈ Finset.range m, |X (k + 1) ω - X k ω|) P := by
    intro m
    induction m with
    | zero => simp
    | succ n ihn =>
      simp_rw [Finset.sum_range_succ]
      exact ihn.add (hint n)
  induction M with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (hsum_int m) (hint m), ih, hterm m]
    push_cast
    ring

/-! ### Concrete Three-Coordinate Witness -/

/-- Concrete 3-coordinate product-measure realization on `(Fin 3 → ℝ, ⨂ᵢ U(0, 1))` witnessing
consecutive spacing covariance `1 / 180` and Pearson correlation `1 / 10`. -/
theorem uniformSpacing_three_coord_witness :
    cov[fun ω : Fin 3 → ℝ ↦ |ω 2 - ω 1|, fun ω : Fin 3 → ℝ ↦ |ω 1 - ω 0|;
      Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)] = 1 / 180 ∧
      pearsonCorr (fun ω : Fin 3 → ℝ ↦ |ω 2 - ω 1|) (fun ω : Fin 3 → ℝ ↦ |ω 1 - ω 0|)
        (Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)) = 1 / 10 := by
  let P : Measure (Fin 3 → ℝ) :=
    Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1
  have hindep : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hunif : ∀ i : Fin 3, pdf.IsUniform (fun ω : Fin 3 → ℝ ↦ ω i) (Set.Icc (0 : ℝ) 1) P :=
    fun i ↦ isUniform_Icc_zero_one_iff_hasLaw_uniformMeasure.mpr
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw
  exact ⟨covariance_uniform_spacings_three hindep hunif,
    pearsonCorr_uniform_spacings_three hindep hunif⟩

end ProbabilityTheory
