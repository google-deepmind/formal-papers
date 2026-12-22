module

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import TauCeti.Probability.Distributions.Geometric.Cdf
import TauCeti.Probability.Distributions.Poisson.StochasticOrder

/-!
# Compound Poisson, Geometric, and Poisson Stochastic Dominance

This module establishes first-order stochastic dominance (`IsStochasticallyDominated`) and
likelihood-ratio dominance (`IsLikelihoodRatioDominated`) for compound Poisson, geometric, and
Poisson distributions, building on the real-line stochastic-order calculus in
`PaperLib.Probability.Coupling.StochasticOrder` and the distribution measures in `TauCeti`.

## Main declarations

* `ProbabilityTheory.isStochasticallyDominated_convolutionPower`: convolution powers preserve
  first-order stochastic dominance on `ℝ`.
* `ProbabilityTheory.convolutionPower_apply_Iio_zero_eq_zero`,
  `ProbabilityTheory.compoundPoissonMeasure_Iio_zero_eq_zero`: preservation of support on
  `[0, ∞)` (`μ (Set.Iio 0) = 0`) under convolution powers and compound Poisson mixtures.
* `ProbabilityTheory.isStochasticallyDominated_compoundPoissonMeasure_right`,
  `ProbabilityTheory.isStochasticallyDominated_compoundPoissonMeasure_left`,
  `ProbabilityTheory.isStochasticallyDominated_compoundPoissonMeasure`,
  `ProbabilityTheory.isStochasticallyDominated_compoundPoissonMeasure_of_Iio_zero_left`,
  `ProbabilityTheory.isStochasticallyDominated_map_natCast_compoundPoissonMeasure`: monotonicity of
  compound Poisson laws in both the jump distribution and the Poisson intensity rate (under
  nonnegativity of the jumps), including the `ℕ`-valued jump pushforward specialization.
* `ProbabilityTheory.isLikelihoodRatioDominated_geometricMeasure_real_singleton`,
  `ProbabilityTheory.isStochasticallyDominated_map_natCast_geometricMeasure`: likelihood-ratio and
  first-order stochastic dominance for geometric distributions (`0 < p₂ ≤ p₁`).
* `ProbabilityTheory.isLikelihoodRatioDominated_poissonMeasure_real_singleton`,
  `ProbabilityTheory.isStochasticallyDominated_map_natCast_poissonMeasure`: likelihood-ratio and
  first-order stochastic dominance for Poisson distributions (`r₁ ≤ r₂`).
* `ProbabilityTheory.isStochasticallyDominated_compoundPoisson_geometric_witness`,
  `ProbabilityTheory.not_isStochasticallyDominated_map_natCast_geometricMeasure_zero`,
  `ProbabilityTheory.not_isStochasticallyDominated_compoundPoissonMeasure_dirac_neg_one`:
  nontrivial positive and hypothesis-sharpness witnesses.

## References

* Peter Verleijsdonk, Collin Drent, Stella Kapodistria, Willem van Jaarsveld, *Maintenance
  Optimization for Asset Networks with Unknown Degradation Parameters*, arXiv:2410.18246 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Convolution Powers and Nonnegative Support -/

section ConvolutionPowers

private lemma conv_Iio_zero_eq_zero {ν η : Measure ℝ}
    (hν : ν (Iio 0) = 0) (hη : η (Iio 0) = 0) : (ν ∗ η) (Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
  refine le_antisymm ?_ zero_le
  calc (ν.prod η) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio 0)
      ≤ ∫⁻ x, η (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio 0)) ∂ν :=
        Measure.prod_apply_le (measurable_add measurableSet_Iio)
    _ = 0 := by
        have hae : ∀ᵐ x ∂ν, 0 ≤ x := by
          rw [ae_iff]
          convert hν using 2
          ext x
          simp
        rw [← lintegral_zero (μ := ν)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        refine measure_mono_null (fun y hy ↦ ?_) hη
        simp only [mem_preimage, mem_Iio] at hy ⊢
        linarith

/-- Convolution powers preserve first-order stochastic dominance for Borel probability measures
on `ℝ`. -/
theorem isStochasticallyDominated_convolutionPower {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (h : IsStochasticallyDominated μ₁ μ₂) (n : ℕ) :
    IsStochasticallyDominated (μ₁.convolutionPower n) (μ₂.convolutionPower n) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero]
    exact IsStochasticallyDominated.refl (Measure.dirac 0)
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ]
    exact ih.conv h

/-- Every convolution power of a Borel measure on `ℝ` assigning zero mass to `(-∞, 0)` also
assigns zero mass to `(-∞, 0)`. -/
theorem convolutionPower_apply_Iio_zero_eq_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) (n : ℕ) :
    (μ.convolutionPower n) (Iio 0) = 0 := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem (by simp)]
  | succ n ih =>
    rw [Measure.convolutionPower_succ]
    exact conv_Iio_zero_eq_zero ih hμ

/-- A compound Poisson law whose jump measure assigns zero mass to `(-∞, 0)` assigns zero mass
to `(-∞, 0)`. -/
theorem compoundPoissonMeasure_Iio_zero_eq_zero (r : ℝ≥0) {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) :
    (TauCeti.Probability.compoundPoissonMeasure r μ) (Iio 0) = 0 := by
  rw [TauCeti.Probability.compoundPoissonMeasure_apply]
  simp_rw [convolutionPower_apply_Iio_zero_eq_zero hμ]
  simp

end ConvolutionPowers

/-! ### Compound Poisson First-Order Stochastic Dominance -/

section CompoundPoissonOrder

/-- Increasing the jump law in first-order stochastic dominance increases the compound Poisson
law in first-order stochastic dominance at any fixed rate. -/
theorem isStochasticallyDominated_compoundPoissonMeasure_right (r : ℝ≥0)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] (hμ : IsStochasticallyDominated μ₁ μ₂) :
    IsStochasticallyDominated (TauCeti.Probability.compoundPoissonMeasure r μ₁)
      (TauCeti.Probability.compoundPoissonMeasure r μ₂) := by
  let _ : IsProbabilityMeasure μ₂ := hμ.isProbabilityMeasure_right
  refine isStochasticallyDominated_iff.2 ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rw [TauCeti.Probability.compoundPoissonMeasure_apply,
    TauCeti.Probability.compoundPoissonMeasure_apply]
  exact lintegral_mono fun n ↦
    (isStochasticallyDominated_convolutionPower hμ n).measure_upperSet_le hU_meas hU_upper

/-- Increasing the Poisson jump rate increases a compound Poisson law in first-order stochastic
dominance whenever the probability jump law is supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`). -/
theorem isStochasticallyDominated_compoundPoissonMeasure_left {r₁ r₂ : ℝ≥0} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hr : r₁ ≤ r₂) :
    IsStochasticallyDominated (TauCeti.Probability.compoundPoissonMeasure r₁ μ)
      (TauCeti.Probability.compoundPoissonMeasure r₂ μ) := by
  have hadd : r₁ + (r₂ - r₁) = r₂ := add_tsub_cancel_of_le hr
  rw [← hadd,
    ← TauCeti.Probability.compoundPoissonMeasure_conv_compoundPoissonMeasure r₁ (r₂ - r₁) μ]
  have h0 : (TauCeti.Probability.compoundPoissonMeasure (r₂ - r₁) μ) (Iio 0) = 0 :=
    compoundPoissonMeasure_Iio_zero_eq_zero (r₂ - r₁) hμ
  have hdom : IsStochasticallyDominated (Measure.dirac (0 : ℝ))
      (TauCeti.Probability.compoundPoissonMeasure (r₂ - r₁) μ) :=
    isStochasticallyDominated_dirac_zero_of_Iio_zero h0
  simpa only [Measure.conv_dirac_zero] using
    (IsStochasticallyDominated.refl (TauCeti.Probability.compoundPoissonMeasure r₁ μ)).conv hdom

/-- Joint monotonicity of compound Poisson laws in rate and jump distribution: if `r₁ ≤ r₂`,
`IsStochasticallyDominated μ₁ μ₂`, and `μ₂ (Set.Iio 0) = 0` with `μ₁` a probability measure, then
`compoundPoissonMeasure r₁ μ₁` is stochastically dominated by `compoundPoissonMeasure r₂ μ₂`. -/
theorem isStochasticallyDominated_compoundPoissonMeasure {r₁ r₂ : ℝ≥0} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hr : r₁ ≤ r₂) (hμ : IsStochasticallyDominated μ₁ μ₂)
    (hμ₂ : μ₂ (Iio 0) = 0) :
    IsStochasticallyDominated (TauCeti.Probability.compoundPoissonMeasure r₁ μ₁)
      (TauCeti.Probability.compoundPoissonMeasure r₂ μ₂) := by
  let _ : IsProbabilityMeasure μ₂ := hμ.isProbabilityMeasure_right
  exact (isStochasticallyDominated_compoundPoissonMeasure_right r₁ hμ).trans
    (isStochasticallyDominated_compoundPoissonMeasure_left hμ₂ hr)

/-- Joint monotonicity of compound Poisson laws when the dominated jump probability measure `μ₁`
is supported on `[0, ∞)` (`μ₁ (Set.Iio 0) = 0`), which together with
`IsStochasticallyDominated μ₁ μ₂` forces `μ₂ (Set.Iio 0) = 0`. -/
theorem isStochasticallyDominated_compoundPoissonMeasure_of_Iio_zero_left
    {r₁ r₂ : ℝ≥0} {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] (hr : r₁ ≤ r₂)
    (hμ : IsStochasticallyDominated μ₁ μ₂) (hμ₁ : μ₁ (Iio 0) = 0) :
    IsStochasticallyDominated (TauCeti.Probability.compoundPoissonMeasure r₁ μ₁)
      (TauCeti.Probability.compoundPoissonMeasure r₂ μ₂) := by
  let _ : IsProbabilityMeasure μ₂ := hμ.isProbabilityMeasure_right
  have hμ₂ : μ₂ (Iio 0) = 0 := le_antisymm
    ((hμ.measure_lowerSet_le measurableSet_Iio (IsLowerSet.Iio (0 : ℝ))).trans_eq hμ₁) zero_le
  exact isStochasticallyDominated_compoundPoissonMeasure hr hμ hμ₂

/-- Joint monotonicity of real-cast compound Poisson laws with `ℕ`-valued jumps: if `r₁ ≤ r₂` and
`IsStochasticallyDominated (μ₁.map Nat.cast) (μ₂.map Nat.cast)` for a probability measure `μ₁` on
`ℕ`, then the real pushforward of `compoundPoissonMeasure r₁ μ₁` is stochastically dominated by
that of `compoundPoissonMeasure r₂ μ₂`. -/
theorem isStochasticallyDominated_map_natCast_compoundPoissonMeasure
    {r₁ r₂ : ℝ≥0} {μ₁ μ₂ : Measure ℕ} [IsProbabilityMeasure μ₁] (hr : r₁ ≤ r₂)
    (hμ : IsStochasticallyDominated (μ₁.map (Nat.cast : ℕ → ℝ)) (μ₂.map (Nat.cast : ℕ → ℝ))) :
    IsStochasticallyDominated
      ((TauCeti.Probability.compoundPoissonMeasure r₁ μ₁).map (Nat.cast : ℕ → ℝ))
      ((TauCeti.Probability.compoundPoissonMeasure r₂ μ₂).map (Nat.cast : ℕ → ℝ)) := by
  let _ : IsProbabilityMeasure (μ₁.map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (μ₂.map (Nat.cast : ℕ → ℝ)) := hμ.isProbabilityMeasure_right
  let _ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff
      (f := (Nat.cast : ℕ → ℝ)) Measurable.of_discrete.aemeasurable).1 inferInstance
  have hμ₂_Iio : (μ₂.map (Nat.cast : ℕ → ℝ)) (Iio 0) = 0 := by
    rw [Measure.map_apply Measurable.of_discrete measurableSet_Iio]
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
      ext n
      simp
    rw [hpre, measure_empty]
  have h_eq₁ :
      (TauCeti.Probability.compoundPoissonMeasure r₁ μ₁).map (Nat.cast : ℕ → ℝ) =
        TauCeti.Probability.compoundPoissonMeasure r₁ (μ₁.map (Nat.cast : ℕ → ℝ)) := by
    simpa only [Nat.coe_castAddMonoidHom] using
      TauCeti.Probability.map_compoundPoissonMeasure r₁ μ₁ (Nat.castAddMonoidHom ℝ)
        Measurable.of_discrete
  have h_eq₂ :
      (TauCeti.Probability.compoundPoissonMeasure r₂ μ₂).map (Nat.cast : ℕ → ℝ) =
        TauCeti.Probability.compoundPoissonMeasure r₂ (μ₂.map (Nat.cast : ℕ → ℝ)) := by
    simpa only [Nat.coe_castAddMonoidHom] using
      TauCeti.Probability.map_compoundPoissonMeasure r₂ μ₂ (Nat.castAddMonoidHom ℝ)
        Measurable.of_discrete
  rw [h_eq₁, h_eq₂]
  exact isStochasticallyDominated_compoundPoissonMeasure hr hμ hμ₂_Iio

end CompoundPoissonOrder

/-! ### Geometric and Poisson Likelihood-Ratio and Stochastic Dominance -/

section GeometricAndPoisson

private lemma count_withDensity_real_singleton_eq (μ : Measure ℕ) [IsFiniteMeasure μ] :
    (Measure.count : Measure ℕ).withDensity (fun k ↦ ENNReal.ofReal (μ.real {k})) = μ := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton k), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, Measure.count_singleton, one_smul,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {k})]

/-- For positive success probabilities `0 < p₂ ≤ p₁ ≤ 1`, the geometric probability mass function
with parameter `p₁` is likelihood-ratio dominated by that with parameter `p₂`. -/
theorem isLikelihoodRatioDominated_geometricMeasure_real_singleton {p₁ p₂ : unitInterval}
    (hp₂ : 0 < (p₂ : ℝ)) (hle : p₂ ≤ p₁) :
    IsLikelihoodRatioDominated (fun k ↦ (geometricMeasure p₁).real {k})
      (fun k ↦ (geometricMeasure p₂).real {k}) := by
  have hp₂_ne : p₂ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hp₂)
  have hp₁_ne : p₁ ≠ 0 :=
    unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp (hp₂.trans_le hle))
  refine isLikelihoodRatioDominated_iff.2
    ⟨fun _ ↦ measureReal_nonneg, fun _ ↦ measureReal_nonneg, fun x y hxy ↦ ?_⟩
  rw [geometricMeasure_real_singleton hp₁_ne y, geometricMeasure_real_singleton hp₂_ne x,
    geometricMeasure_real_singleton hp₁_ne x, geometricMeasure_real_singleton hp₂_ne y]
  have hy_eq : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
  rw [hy_eq, pow_add, pow_add]
  have hbase_le : 1 - (p₁ : ℝ) ≤ 1 - (p₂ : ℝ) := sub_le_sub_left (Subtype.coe_le_coe.mpr hle) 1
  have hpow_le : (1 - (p₁ : ℝ)) ^ (y - x) ≤ (1 - (p₂ : ℝ)) ^ (y - x) :=
    pow_le_pow_left₀ (sub_nonneg.mpr p₁.property.2) hbase_le (y - x)
  have hpre_nn : 0 ≤ (1 - (p₁ : ℝ)) ^ x * (1 - (p₂ : ℝ)) ^ x * (p₁ : ℝ) * (p₂ : ℝ) := by
    have h1 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.property.2
    have h2 : 0 ≤ 1 - (p₂ : ℝ) := sub_nonneg.mpr p₂.property.2
    have hp₁0 : 0 ≤ (p₁ : ℝ) := p₁.property.1
    have hp₂0 : 0 ≤ (p₂ : ℝ) := p₂.property.1
    positivity
  calc (1 - (p₁ : ℝ)) ^ x * (1 - (p₁ : ℝ)) ^ (y - x) * (p₁ : ℝ) *
        ((1 - (p₂ : ℝ)) ^ x * (p₂ : ℝ))
      = ((1 - (p₁ : ℝ)) ^ x * (1 - (p₂ : ℝ)) ^ x * (p₁ : ℝ) * (p₂ : ℝ)) *
          (1 - (p₁ : ℝ)) ^ (y - x) := by ring
    _ ≤ ((1 - (p₁ : ℝ)) ^ x * (1 - (p₂ : ℝ)) ^ x * (p₁ : ℝ) * (p₂ : ℝ)) *
          (1 - (p₂ : ℝ)) ^ (y - x) := mul_le_mul_of_nonneg_left hpow_le hpre_nn
    _ = (1 - (p₁ : ℝ)) ^ x * (p₁ : ℝ) *
          ((1 - (p₂ : ℝ)) ^ x * (1 - (p₂ : ℝ)) ^ (y - x) * (p₂ : ℝ)) := by ring

/-- For positive success probabilities `0 < p₂ ≤ p₁ ≤ 1`, the real pushforward of
`geometricMeasure p₁` is stochastically dominated by that of `geometricMeasure p₂`. -/
theorem isStochasticallyDominated_map_natCast_geometricMeasure {p₁ p₂ : unitInterval}
    (hp₂ : 0 < (p₂ : ℝ)) (hle : p₂ ≤ p₁) :
    IsStochasticallyDominated ((geometricMeasure p₁).map (Nat.cast : ℕ → ℝ))
      ((geometricMeasure p₂).map (Nat.cast : ℕ → ℝ)) := by
  have hp₂_ne : p₂ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hp₂)
  have hp₁_ne : p₁ ≠ 0 :=
    unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp (hp₂.trans_le hle))
  have hsum₁ : HasSum (fun k ↦ (geometricMeasure p₁).real {k}) 1 := by
    simpa only [geometricMeasure_real_singleton hp₁_ne] using hasSum_one_geometricMeasure hp₁_ne
  have hsum₂ : HasSum (fun k ↦ (geometricMeasure p₂).real {k}) 1 := by
    simpa only [geometricMeasure_real_singleton hp₂_ne] using hasSum_one_geometricMeasure hp₂_ne
  have hdom := isStochasticallyDominated_map_cast_of_pmf_lr hsum₁ hsum₂
    (isLikelihoodRatioDominated_geometricMeasure_real_singleton hp₂ hle)
  rwa [count_withDensity_real_singleton_eq, count_withDensity_real_singleton_eq] at hdom

/-- For nonnegative Poisson rates `r₁ ≤ r₂`, the Poisson probability mass function with rate `r₁`
is likelihood-ratio dominated by that with rate `r₂`. -/
theorem isLikelihoodRatioDominated_poissonMeasure_real_singleton {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂) :
    IsLikelihoodRatioDominated (fun k ↦ (poissonMeasure r₁).real {k})
      (fun k ↦ (poissonMeasure r₂).real {k}) := by
  refine isLikelihoodRatioDominated_iff.2
    ⟨fun _ ↦ measureReal_nonneg, fun _ ↦ measureReal_nonneg, fun x y hxy ↦ ?_⟩
  rw [poissonMeasure_real_singleton r₁ y, poissonMeasure_real_singleton r₂ x,
    poissonMeasure_real_singleton r₁ x, poissonMeasure_real_singleton r₂ y]
  have hy_eq : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
  rw [hy_eq, pow_add, pow_add]
  have hpow_le : (r₁ : ℝ) ^ (y - x) ≤ (r₂ : ℝ) ^ (y - x) :=
    pow_le_pow_left₀ r₁.val_nonneg (NNReal.coe_le_coe.mpr hr) (y - x)
  have hpre_nn : 0 ≤ (Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) /
      (((x ! : ℕ) : ℝ) * (((x + (y - x)) ! : ℕ) : ℝ))) * (r₁ : ℝ) ^ x * (r₂ : ℝ) ^ x := by
    positivity
  calc (Real.exp (-(r₁ : ℝ)) * ((r₁ : ℝ) ^ x * (r₁ : ℝ) ^ (y - x)) /
          (((x + (y - x)) ! : ℕ) : ℝ)) *
        (Real.exp (-(r₂ : ℝ)) * (r₂ : ℝ) ^ x / ((x ! : ℕ) : ℝ))
      = ((Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) /
            (((x ! : ℕ) : ℝ) * (((x + (y - x)) ! : ℕ) : ℝ))) *
          (r₁ : ℝ) ^ x * (r₂ : ℝ) ^ x) * (r₁ : ℝ) ^ (y - x) := by ring
    _ ≤ ((Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) /
            (((x ! : ℕ) : ℝ) * (((x + (y - x)) ! : ℕ) : ℝ))) *
          (r₁ : ℝ) ^ x * (r₂ : ℝ) ^ x) * (r₂ : ℝ) ^ (y - x) :=
        mul_le_mul_of_nonneg_left hpow_le hpre_nn
    _ = (Real.exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ x / ((x ! : ℕ) : ℝ)) *
          (Real.exp (-(r₂ : ℝ)) * ((r₂ : ℝ) ^ x * (r₂ : ℝ) ^ (y - x)) /
            (((x + (y - x)) ! : ℕ) : ℝ)) := by ring

/-- Increasing the Poisson rate increases the real-cast Poisson law in first-order stochastic
dominance. -/
theorem isStochasticallyDominated_map_natCast_poissonMeasure {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂) :
    IsStochasticallyDominated ((poissonMeasure r₁).map (Nat.cast : ℕ → ℝ))
      ((poissonMeasure r₂).map (Nat.cast : ℕ → ℝ)) :=
  (isStochasticallyDominated_iff_cdf_le _ _).2
    (TauCeti.Probability.cdf_map_cast_poissonMeasure_le hr)

end GeometricAndPoisson

/-! ### Nontrivial Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma convolutionPower_nat_zero_eq (μ : Measure ℕ) (n : ℕ) :
    (μ.convolutionPower n) {0} = (μ {0}) ^ n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.dirac_apply_of_mem (mem_singleton 0), pow_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
    have hpre : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {0} = ({0} : Set ℕ) ×ˢ ({0} : Set ℕ) := by
      ext p
      simp [Nat.add_eq_zero_iff, Prod.ext_iff]
    rw [hpre, Measure.prod_prod, ih, pow_succ]

/-- **Concrete positive witness.** At rates `r₁ = 1 ≤ 2 = r₂` and geometric jump parameters
`p₁ = 2 / 3 ≥ 1 / 3 = p₂ > 0`, the real-cast compound Poisson law with parameters `(1, p₁)` is
distinct from and stochastically dominated by the compound Poisson law with parameters `(2, p₂)`. -/
theorem isStochasticallyDominated_compoundPoisson_geometric_witness :
    IsStochasticallyDominated
        ((TauCeti.Probability.compoundPoissonMeasure 1
          (geometricMeasure ⟨2 / 3, by norm_num⟩)).map (Nat.cast : ℕ → ℝ))
        ((TauCeti.Probability.compoundPoissonMeasure 2
          (geometricMeasure ⟨1 / 3, by norm_num⟩)).map (Nat.cast : ℕ → ℝ)) ∧
      ((TauCeti.Probability.compoundPoissonMeasure 1
          (geometricMeasure ⟨2 / 3, by norm_num⟩)).map (Nat.cast : ℕ → ℝ)) ≠
        ((TauCeti.Probability.compoundPoissonMeasure 2
          (geometricMeasure ⟨1 / 3, by norm_num⟩)).map (Nat.cast : ℕ → ℝ)) := by
  let p₁ : unitInterval := ⟨2 / 3, by norm_num⟩
  let p₂ : unitInterval := ⟨1 / 3, by norm_num⟩
  have hgeom : IsStochasticallyDominated ((geometricMeasure p₁).map (Nat.cast : ℕ → ℝ))
      ((geometricMeasure p₂).map (Nat.cast : ℕ → ℝ)) :=
    isStochasticallyDominated_map_natCast_geometricMeasure (by norm_num [p₂])
      (Subtype.coe_le_coe.mp (by norm_num [p₁, p₂]))
  refine ⟨isStochasticallyDominated_map_natCast_compoundPoissonMeasure (by norm_num) hgeom, ?_⟩
  intro heq
  have hzero := congrArg (fun m : Measure ℝ ↦ m.real {0}) heq
  have hmap_zero : ∀ μ : Measure ℕ, (μ.map (Nat.cast : ℕ → ℝ)).real {0} = μ.real {0} := fun μ ↦ by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (0 : ℝ))]
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(0 : ℝ)} = {0} := by
      ext n
      simp
    rw [hpre]
  rw [hmap_zero, hmap_zero] at hzero
  have hlow : Real.exp (-1) ≤
      (TauCeti.Probability.compoundPoissonMeasure 1 (geometricMeasure p₁)).real {0} := by
    simpa using TauCeti.Probability.exp_neg_le_compoundPoissonMeasure_real_singleton_zero 1
      (geometricMeasure p₁)
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    have hv := congrArg Subtype.val h0
    norm_num [p₂] at hv
  have hp₂_zero : (geometricMeasure p₂).real {0} = 1 / 3 := by
    rw [geometricMeasure_real_singleton hp₂_ne]
    norm_num [p₂]
  have hrhs_sum : HasSum
      (fun n : ℕ ↦ (Real.exp (-(2 : ℝ)) * (2 : ℝ) ^ n / n !) *
        ((geometricMeasure p₂).convolutionPower n).real {0})
      (Real.exp (-4 / 3)) := by
    have hexp : HasSum (fun n : ℕ ↦ Real.exp (-2) * ((2 / 3 : ℝ) ^ n / n !))
        (Real.exp (-2) * Real.exp (2 / 3)) := by
      simpa [← Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp (2 / 3 : ℝ)).mul_left (Real.exp (-2))
    rw [← Real.exp_add] at hexp
    have hadd : (-2 : ℝ) + 2 / 3 = -4 / 3 := by norm_num
    rw [hadd] at hexp
    convert hexp using 1
    funext n
    rw [measureReal_def, convolutionPower_nat_zero_eq, ENNReal.toReal_pow, ← measureReal_def,
      hp₂_zero, show (2 / 3 : ℝ) ^ n = 2 ^ n * (1 / 3 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    ring
  have hrhs_eq :
      (TauCeti.Probability.compoundPoissonMeasure 2 (geometricMeasure p₂)).real {0} =
        Real.exp (-4 / 3) := by
    rw [TauCeti.Probability.compoundPoissonMeasure_real_singleton]
    exact hrhs_sum.tsum_eq
  rw [hzero, hrhs_eq] at hlow
  have hlt : Real.exp (-4 / 3) < Real.exp (-1) := Real.exp_lt_exp.2 (by norm_num)
  linarith

/-- **Sharpness witness (`0 < p₂` essential).** Dropping positivity of the second success
probability invalidates geometric stochastic dominance: Mathlib totalizes `geometricMeasure 0` as
`Measure.dirac 0`, which is strictly dominated by `geometricMeasure (1 / 2)` rather than
dominating it. -/
theorem not_isStochasticallyDominated_map_natCast_geometricMeasure_zero :
    ¬ IsStochasticallyDominated
        ((geometricMeasure ⟨1 / 2, by norm_num⟩).map (Nat.cast : ℕ → ℝ))
        ((geometricMeasure 0).map (Nat.cast : ℕ → ℝ)) := by
  intro hdom
  have hcdf := (isStochasticallyDominated_iff_cdf_le _ _).1 hdom 0
  have hp₁ : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h0
    have hval := congrArg Subtype.val h0
    norm_num at hval
  rw [TauCeti.Probability.cdf_map_cast_geometricMeasure hp₁ le_rfl,
    TauCeti.Probability.cdf_map_cast_geometricMeasure_zero] at hcdf
  norm_num at hcdf

/-- **Sharpness witness (`μ₂ (Set.Iio 0) = 0` essential).** Nonnegative jump support is essential
for rate monotonicity of compound Poisson laws: for unit downward jumps `δ_{-1}` and rates
`0 ≤ 1`, `compoundPoissonMeasure 0 (Measure.dirac (-1)) = Measure.dirac 0` puts mass `1` on
`[0, ∞)`, whereas `compoundPoissonMeasure 1 (Measure.dirac (-1))` puts mass `exp (-1) < 1` on
`[0, ∞)`. -/
theorem not_isStochasticallyDominated_compoundPoissonMeasure_dirac_neg_one :
    ¬ IsStochasticallyDominated
        (TauCeti.Probability.compoundPoissonMeasure 0 (Measure.dirac (-1 : ℝ)))
        (TauCeti.Probability.compoundPoissonMeasure 1 (Measure.dirac (-1 : ℝ))) := by
  intro hdom
  have hle := hdom.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (0 : ℝ))
  rw [TauCeti.Probability.compoundPoissonMeasure_zero,
    TauCeti.Probability.compoundPoissonMeasure_dirac,
    Measure.dirac_apply_of_mem (mem_Ici.2 le_rfl),
    Measure.map_apply Measurable.of_discrete measurableSet_Ici] at hle
  have hpre : (fun n : ℕ ↦ n • (-1 : ℝ)) ⁻¹' Ici 0 = {0} := by
    ext n
    simp only [mem_preimage, mem_Ici, nsmul_eq_mul, mul_neg, mul_one,
      Left.nonneg_neg_iff, Nat.cast_nonpos, mem_singleton_iff]
  rw [hpre, poissonMeasure_singleton] at hle
  have hlt : ENNReal.ofReal (Real.exp (-(1 : ℝ≥0)) * (1 : ℝ≥0) ^ 0 / (0 ! : ℕ)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    simp [Real.exp_lt_one_iff]
  exact hlt.not_ge (by simpa using hle)

end Witnesses

end ProbabilityTheory
