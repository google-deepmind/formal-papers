module

public import PaperLib.Probability.ConvexOrder.Increasing
public import PaperLib.Statistics.Survival.GiniMeanDiff
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lorenz Curve, Lorenz Stochastic Order, Gini Index, and Pietra Index

This module develops the one-dimensional Lorenz curve `ProbabilityTheory.lorenzCurve`, the Lorenz
stochastic order `ProbabilityTheory.LorenzOrder`, the scale-normalized equivalence with
`ProbabilityTheory.ConvexOrder`, zero-atom monotonicity, and the Gini and Pietra (Hoover /
Robin Hood) inequality indices on `Measure ℝ`:

1. **Lorenz curve (`ProbabilityTheory.lorenzCurve`)**: endpoint values at `0` and `1`,
   monotonicity and `[0, 1]`-range for nonnegative laws with positive mean, continuity on
   `[0, 1]`, the majorant bound `lorenzCurve ν u ≤ u`, and exact evaluation on Dirac masses.
2. **Lorenz stochastic order (`ProbabilityTheory.LorenzOrder`)**: preorder reflexivity and
   transitivity on nonnegative finite-first-moment laws with strictly positive mean.
3. **Lorenz–Convex order equivalence**: scale invariance of `ProbabilityTheory.ConvexOrder` under
   positive division (`ProbabilityTheory.convexOrder_map_div_iff`), exact equivalence between
   `LorenzOrder μ ν` and `ConvexOrder` of mean-normalized pushforwards
   (`ProbabilityTheory.lorenzOrder_iff_convexOrder_map_div`), equal-mean equivalence
   (`ProbabilityTheory.lorenzOrder_iff_convexOrder_of_integral_eq`), and implication
   `ProbabilityTheory.ConvexOrder.lorenzOrder`.
4. **Zero-atom monotonicity (`ProbabilityTheory.LorenzOrder.measureReal_singleton_zero_le`)**:
   `LorenzOrder μ ν → μ.real {0} ≤ ν.real {0}`.
5. **Gini and Pietra indices (`ProbabilityTheory.giniIndex`, `ProbabilityTheory.pietraIndex`)**:
   complement-area representation `giniIndex_eq_one_sub`, `[0, 1]` bounds, Dirac vanishing,
   Gini mean-difference formula `giniIndex_eq_integral_abs_sub_prod`, Pietra stop-loss and
   mean-absolute-deviation formulas (`pietraIndex_eq_callPriceMeasure_div`,
   `pietraIndex_eq_integral_abs_sub`), the universal bound `giniIndex_le_two_mul_pietraIndex`, and
   order monotonicity under `LorenzOrder`.
6. **Non-vacuity and sharpness witnesses**: concrete positive and negative witnesses comparing
   `Measure.dirac 1` against `(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2`.

## Main declarations

* `ProbabilityTheory.lorenzCurve`, `ProbabilityTheory.lorenzCurve_def`,
  `ProbabilityTheory.lorenzCurve_apply`, `ProbabilityTheory.lorenzCurve_zero`,
  `ProbabilityTheory.lorenzCurve_one`, `ProbabilityTheory.monotoneOn_lorenzCurve`,
  `ProbabilityTheory.continuousOn_lorenzCurve`, `ProbabilityTheory.lorenzCurve_mem_Icc`,
  `ProbabilityTheory.lorenzCurve_le_id`, `ProbabilityTheory.lorenzCurve_dirac`: Lorenz curve
  definition and analytic/order properties on `[0, 1]`.
* `ProbabilityTheory.LorenzOrder`, `ProbabilityTheory.lorenzOrder_def`,
  `ProbabilityTheory.lorenzOrder_iff`, `ProbabilityTheory.LorenzOrder.refl`,
  `ProbabilityTheory.LorenzOrder.trans`: Lorenz stochastic order and preorder laws.
* `ProbabilityTheory.convexOrder_map_div_iff`,
  `ProbabilityTheory.lorenzOrder_iff_convexOrder_map_div`,
  `ProbabilityTheory.lorenzOrder_iff_convexOrder_of_integral_eq`,
  `ProbabilityTheory.ConvexOrder.lorenzOrder`: Lorenz–Convex stochastic order bridge.
* `ProbabilityTheory.LorenzOrder.measureReal_singleton_zero_le`: monotonicity of point mass at `0`.
* `ProbabilityTheory.giniIndex_eq_integral_abs_sub_prod`,
  `ProbabilityTheory.giniIndex_eq_lorenzCurve`, `ProbabilityTheory.giniIndex_eq_one_sub`,
  `ProbabilityTheory.giniIndex_nonneg`, `ProbabilityTheory.giniIndex_le_one`,
  `ProbabilityTheory.giniIndex_dirac`, `ProbabilityTheory.LorenzOrder.giniIndex_le`: Gini index
  and mean-difference representation reusing `ProbabilityTheory.giniIndex` from
  `PaperLib.Statistics.Survival.GiniMeanDiff`.
* `ProbabilityTheory.pietraIndex`, `ProbabilityTheory.pietraIndex_def`,
  `ProbabilityTheory.pietraIndex_nonneg`, `ProbabilityTheory.pietraIndex_le_one`,
  `ProbabilityTheory.pietraIndex_dirac`, `ProbabilityTheory.pietraIndex_eq_callPriceMeasure_div`,
  `ProbabilityTheory.pietraIndex_eq_integral_abs_sub`, `ProbabilityTheory.pietraIndex_le_giniIndex`,
  `ProbabilityTheory.giniIndex_le_two_mul_pietraIndex`,
  `ProbabilityTheory.LorenzOrder.pietraIndex_le`: Pietra index, stop-loss/MAD identities, and
  Gini–Pietra inequalities.
* `ProbabilityTheory.lorenzOrder_dirac_one_twoPoint`,
  `ProbabilityTheory.giniIndex_twoPoint_zero_two`,
  `ProbabilityTheory.pietraIndex_twoPoint_zero_two`,
  `ProbabilityTheory.giniIndex_dirac_one_lt_twoPoint`,
  `ProbabilityTheory.pietraIndex_dirac_one_lt_twoPoint`,
  `ProbabilityTheory.not_lorenzOrder_twoPoint_dirac_one`,
  `ProbabilityTheory.exists_ne_lorenzOrder`, `ProbabilityTheory.exists_not_lorenzOrder`:
  non-vacuity and sharpness witnesses.

## References

* Madison Carlton, Ross McVinish, *Lorenz and convex ordering of parasite burden distributions
  with density-dependent deaths*, arXiv:2607.21931 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. The Lorenz curve and its analytic and order properties -/

section LorenzCurve

/-- The **Lorenz curve** `L_ν(u)` of a real measure `ν` at level `u : ℝ`, defined as the
normalized cumulative quantile integral `(∫ y in Set.Ioo 0 u, ν.quantile y) / ∫ x, x ∂ν`. -/
noncomputable def lorenzCurve (ν : Measure ℝ) (u : ℝ) : ℝ :=
  (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) / ∫ x, x ∂ν

/-- Definitional unfolding of `ProbabilityTheory.lorenzCurve`. -/
lemma lorenzCurve_def (ν : Measure ℝ) :
    lorenzCurve ν = fun u ↦ (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) / ∫ x, x ∂ν := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.lorenzCurve`. -/
@[simp, grind =]
lemma lorenzCurve_apply (ν : Measure ℝ) (u : ℝ) :
    lorenzCurve ν u = (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) / ∫ x, x ∂ν := by
  rfl

/-- At `u = 0`, the Lorenz curve vanishes: `lorenzCurve ν 0 = 0`. -/
theorem lorenzCurve_zero (ν : Measure ℝ) : lorenzCurve ν 0 = 0 := by
  simp [lorenzCurve_apply]

/-- At `u = 1`, for a probability measure `ν` with finite first moment and nonzero mean,
`lorenzCurve ν 1 = 1`. -/
theorem lorenzCurve_one {ν : Measure ℝ}
    (hν : HasFiniteFirstMoment ν) (hmean : ∫ x, x ∂ν ≠ 0) :
    lorenzCurve ν 1 = 1 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [lorenzCurve_apply, Measure.setIntegral_quantile_eq_integral ν, div_self hmean]

private lemma integrable_id_of_integral_ne_zero {ν : Measure ℝ}
    (hmean : ∫ x, x ∂ν ≠ 0) : Integrable (id : ℝ → ℝ) ν := by
  by_contra hni
  exact hmean (integral_undef hni)

private lemma quantile_nonneg_of_ae_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 ≤ ν.quantile y :=
  ordConnected_Ici.quantile_mem hnonneg hy0 hy1

/-- For a nonnegative probability measure `ν` on `ℝ` with strictly positive mean,
`lorenzCurve ν` is monotone on `Set.Icc 0 1`. -/
theorem monotoneOn_lorenzCurve {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hmean : 0 < ∫ x, x ∂ν) :
    MonotoneOn (lorenzCurve ν) (Set.Icc (0 : ℝ) 1) := by
  have hq_int : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff ν).mpr (integrable_id_of_integral_ne_zero hmean.ne')
  intro u hu v hv huv
  rw [lorenzCurve_apply, lorenzCurve_apply]
  refine div_le_div_of_nonneg_right ?_ hmean.le
  refine setIntegral_mono_set (hq_int.mono_set (Set.Ioo_subset_Ioo_right hv.2)) ?_
    (Eventually.of_forall (Set.Ioo_subset_Ioo_right huv))
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy ↦ ?_)
  exact quantile_nonneg_of_ae_nonneg hnonneg hy.1 (hy.2.trans_le hv.2)

private lemma setIntegral_quantile_Ioo_continuousOn {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : HasFiniteFirstMoment ν) :
    ContinuousOn (fun u ↦ ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) (Set.Icc (0 : ℝ) 1) := by
  have hq_int : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff ν).mpr hν.integrable_id
  have hq_icc : IntegrableOn ν.quantile (Set.Icc (0 : ℝ) 1) :=
    hq_int.congr_set_ae Ioo_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun u ↦ ∫ y in Set.Ioc (0 : ℝ) u, ν.quantile y) (Set.Icc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive hq_icc
  refine hprim.congr fun u _ ↦ ?_
  dsimp only
  exact integral_Ioc_eq_integral_Ioo.symm

/-- For any probability measure `ν` with finite first moment, `lorenzCurve ν` is continuous on
`Set.Icc 0 1`. -/
theorem continuousOn_lorenzCurve {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν) :
    ContinuousOn (lorenzCurve ν) (Set.Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [lorenzCurve_def]
  exact (setIntegral_quantile_Ioo_continuousOn hν).div_const _

/-- For a nonnegative probability measure `ν` with finite first moment and strictly positive mean,
`lorenzCurve ν u ∈ Set.Icc 0 1` for all `u ∈ Set.Icc 0 1`. -/
theorem lorenzCurve_mem_Icc {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hmean : 0 < ∫ x, x ∂ν)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    lorenzCurve ν u ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hmono := monotoneOn_lorenzCurve hnonneg hmean
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = lorenzCurve ν 0 := (lorenzCurve_zero ν).symm
      _ ≤ lorenzCurve ν u := hmono ⟨le_rfl, zero_le_one⟩ hu hu.1
  · calc lorenzCurve ν u ≤ lorenzCurve ν 1 := hmono hu ⟨zero_le_one, le_rfl⟩ hu.2
      _ = 1 := lorenzCurve_one hν hmean.ne'

/-- For any probability measure `ν` with finite first moment and strictly positive mean,
`lorenzCurve ν u ≤ u` for all `u ∈ Set.Icc 0 1`. -/
theorem lorenzCurve_le_id {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hmean : 0 < ∫ x, x ∂ν) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    lorenzCurve ν u ≤ u := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [lorenzCurve_zero]
  rcases hu.2.eq_or_lt with rfl | hu1
  · rw [lorenzCurve_one hν hmean.ne']
  have hq_int : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff ν).mpr hν.integrable_id
  have hsub1 : Set.Ioo (0 : ℝ) u ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hu1.le
  have hsub2 : Set.Ico u 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hy ↦ ⟨hu0.trans_le hy.1, hy.2⟩
  have hleft : ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y ≤ u * ν.quantile u := by
    have hle : ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y ≤ ∫ _ in Set.Ioo (0 : ℝ) u, ν.quantile u :=
      setIntegral_mono_on (hq_int.mono_set hsub1) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo fun y hy ↦
        ν.monotoneOn_quantile ⟨hy.1, hy.2.trans hu1⟩ ⟨hu0, hu1⟩ hy.2.le
    simpa [Real.volume_real_Ioo_of_le hu0.le] using hle
  have hright : (1 - u) * ν.quantile u ≤ ∫ y in Set.Ico u 1, ν.quantile y := by
    have hle : ∫ _ in Set.Ico u 1, ν.quantile u ≤ ∫ y in Set.Ico u 1, ν.quantile y :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
        (hq_int.mono_set hsub2) measurableSet_Ico fun y hy ↦
        ν.monotoneOn_quantile ⟨hu0, hu1⟩ ⟨hu0.trans_le hy.1, hy.2⟩ hy.1
    simpa [Real.volume_real_Ico_of_le hu1.le] using hle
  have hsplit : ∫ x, x ∂ν =
      (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) + ∫ y in Set.Ico u 1, ν.quantile y := by
    rw [← Measure.setIntegral_quantile_eq_integral ν, ← Set.Ioo_union_Ico_eq_Ioo hu0 hu1.le]
    exact setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioo.mp h1).2.not_ge (Set.mem_Ico.mp h2).1)
      measurableSet_Ico (hq_int.mono_set hsub1) (hq_int.mono_set hsub2)
  have hprod : (1 - u) * (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) ≤
      u * (∫ y in Set.Ico u 1, ν.quantile y) := by
    calc (1 - u) * (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y)
        ≤ (1 - u) * (u * ν.quantile u) :=
          mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hu1.le)
      _ = u * ((1 - u) * ν.quantile u) := by ring
      _ ≤ u * (∫ y in Set.Ico u 1, ν.quantile y) :=
          mul_le_mul_of_nonneg_left hright hu0.le
  have hle_mul : ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y ≤ u * ∫ x, x ∂ν := by
    calc ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y
        = (1 - u) * (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) +
            u * (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) := by ring
      _ ≤ u * (∫ y in Set.Ico u 1, ν.quantile y) +
            u * (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) := add_le_add hprod le_rfl
      _ = u * ((∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) +
            ∫ y in Set.Ico u 1, ν.quantile y) := by ring
      _ = u * ∫ x, x ∂ν := by rw [← hsplit]
  rw [lorenzCurve_apply, div_le_iff₀ hmean]
  exact hle_mul

private lemma quantile_dirac {c y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (Measure.dirac c).quantile y = c := by
  refine le_antisymm ?_ (le_of_forall_lt fun x hx ↦ ?_)
  · rw [Measure.quantile_le_iff (Measure.dirac c) hy0 hy1, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' c measurableSet_Iic]
    simp [hy1.le]
  · rw [Measure.lt_quantile_iff (Measure.dirac c) hy0 hy1, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' c measurableSet_Iic]
    simpa [Set.indicator_apply, hx.not_ge] using hy0

/-- For `0 < c`, the Lorenz curve of `Measure.dirac c` is the identity on `Set.Icc 0 1`. -/
theorem lorenzCurve_dirac {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    lorenzCurve (Measure.dirac c) u = u := by
  rw [lorenzCurve_apply, integral_dirac]
  have hq : ∫ y in Set.Ioo (0 : ℝ) u, (Measure.dirac c).quantile y = u * c := by
    calc ∫ y in Set.Ioo (0 : ℝ) u, (Measure.dirac c).quantile y
        = ∫ _ in Set.Ioo (0 : ℝ) u, c :=
          setIntegral_congr_fun measurableSet_Ioo fun y hy ↦
            quantile_dirac hy.1 (hy.2.trans_le hu.2)
      _ = u * c := by simp [Real.volume_real_Ioo_of_le hu.1]
  rw [hq, mul_div_cancel_right₀ u hc.ne']

end LorenzCurve

/-! ### 2. The Lorenz stochastic order -/

section LorenzOrder

/-- Two real measures `μ` and `ν` stand in the **Lorenz stochastic order** (`LorenzOrder μ ν`,
meaning `μ` exhibits less inequality than `ν`) if both are nonnegative probability measures with
finite first moments and strictly positive means, and `lorenzCurve ν u ≤ lorenzCurve μ u` for all
`u ∈ Set.Icc 0 1`. -/
def LorenzOrder (μ ν : Measure ℝ) : Prop :=
  HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
    (∀ᵐ x ∂μ, 0 ≤ x) ∧ (∀ᵐ y ∂ν, 0 ≤ y) ∧
    0 < (∫ x, x ∂μ) ∧ 0 < (∫ y, y ∂ν) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, lorenzCurve ν u ≤ lorenzCurve μ u

/-- Definitional unfolding of `ProbabilityTheory.LorenzOrder`. -/
lemma lorenzOrder_def (μ ν : Measure ℝ) :
    LorenzOrder μ ν =
      (HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        (∀ᵐ x ∂μ, 0 ≤ x) ∧ (∀ᵐ y ∂ν, 0 ≤ y) ∧
        0 < (∫ x, x ∂μ) ∧ 0 < (∫ y, y ∂ν) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, lorenzCurve ν u ≤ lorenzCurve μ u) := by
  rfl

/-- Characterization of `ProbabilityTheory.LorenzOrder`. -/
@[simp, grind =]
lemma lorenzOrder_iff {μ ν : Measure ℝ} :
    LorenzOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        (∀ᵐ x ∂μ, 0 ≤ x) ∧ (∀ᵐ y ∂ν, 0 ≤ y) ∧
        0 < (∫ x, x ∂μ) ∧ 0 < (∫ y, y ∂ν) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, lorenzCurve ν u ≤ lorenzCurve μ u := by
  rfl

/-- The left measure in `LorenzOrder μ ν` has a finite first moment. -/
lemma LorenzOrder.hasFiniteFirstMoment_left {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    HasFiniteFirstMoment μ :=
  h.1

/-- The right measure in `LorenzOrder μ ν` has a finite first moment. -/
lemma LorenzOrder.hasFiniteFirstMoment_right {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    HasFiniteFirstMoment ν :=
  h.2.1

/-- The left measure in `LorenzOrder μ ν` is almost everywhere nonnegative. -/
lemma LorenzOrder.ae_nonneg_left {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  h.2.2.1

/-- The right measure in `LorenzOrder μ ν` is almost everywhere nonnegative. -/
lemma LorenzOrder.ae_nonneg_right {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    ∀ᵐ y ∂ν, 0 ≤ y :=
  h.2.2.2.1

/-- The left measure in `LorenzOrder μ ν` has strictly positive mean. -/
lemma LorenzOrder.integral_pos_left {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    0 < ∫ x, x ∂μ :=
  h.2.2.2.2.1

/-- The right measure in `LorenzOrder μ ν` has strictly positive mean. -/
lemma LorenzOrder.integral_pos_right {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    0 < ∫ y, y ∂ν :=
  h.2.2.2.2.2.1

/-- Pointwise Lorenz curve dominance under `ProbabilityTheory.LorenzOrder`. -/
lemma LorenzOrder.lorenzCurve_le {μ ν : Measure ℝ} (h : LorenzOrder μ ν)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    lorenzCurve ν u ≤ lorenzCurve μ u :=
  h.2.2.2.2.2.2 u hu

/-- Reflexivity of `ProbabilityTheory.LorenzOrder` on nonnegative probability measures with
finite first moment and strictly positive mean. -/
theorem LorenzOrder.refl {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hmean : 0 < ∫ x, x ∂μ) : LorenzOrder μ μ :=
  ⟨hμ, hμ, hnonneg, hnonneg, hmean, hmean, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `ProbabilityTheory.LorenzOrder`. -/
theorem LorenzOrder.trans {μ ν η : Measure ℝ}
    (hμν : LorenzOrder μ ν) (hνη : LorenzOrder ν η) : LorenzOrder μ η :=
  ⟨hμν.hasFiniteFirstMoment_left, hνη.hasFiniteFirstMoment_right,
    hμν.ae_nonneg_left, hνη.ae_nonneg_right,
    hμν.integral_pos_left, hνη.integral_pos_right,
    fun _ hu ↦ (hνη.lorenzCurve_le hu).trans (hμν.lorenzCurve_le hu)⟩

end LorenzOrder

/-! ### 3. Equivalence between Lorenz order and ConvexOrder -/

section LorenzConvexEquivalence

private lemma hasFiniteFirstMoment_map_div_iff {μ : Measure ℝ} {c : ℝ} (hc : c ≠ 0) :
    HasFiniteFirstMoment (μ.map (· / c)) ↔ HasFiniteFirstMoment μ := by
  have hmeas : Measurable (fun x : ℝ ↦ x / c) := measurable_id.div_const c
  rw [hasFiniteFirstMoment_iff, hasFiniteFirstMoment_iff,
    Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable,
    integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ (h.mul_const c).congr (ae_of_all _ fun x ↦ ?_),
    fun h ↦ h.div_const c⟩
  simp [div_mul_cancel₀ x hc]

/-- Positive rescaling `x ↦ x / c` (`c > 0`) preserves and reflects `ProbabilityTheory.ConvexOrder`
on `Measure ℝ`. -/
theorem convexOrder_map_div_iff {μ ν : Measure ℝ} {c : ℝ} (hc : 0 < c) :
    ConvexOrder (μ.map (· / c)) (ν.map (· / c)) ↔ ConvexOrder μ ν := by
  have hmeas : Measurable (fun x : ℝ ↦ x / c) := measurable_id.div_const c
  have hcont : Continuous (fun x : ℝ ↦ x / c) := continuous_id.div_const c
  rw [convexOrder_iff, convexOrder_iff,
    hasFiniteFirstMoment_map_div_iff hc.ne', hasFiniteFirstMoment_map_div_iff hc.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h f hf hfc hfμ hfν ↦ ?_,
    fun h f hf hfc hfμ hfν ↦ ?_⟩
  · let g : ℝ → ℝ := fun y ↦ f (c * y)
    have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [g, smul_eq_mul]
      rw [show c * (a * x + b * y) = a * (c * x) + b * (c * y) by ring]
      exact hf.2 trivial trivial ha hb hab⟩
    have hg_cont : Continuous g := hfc.comp (continuous_const.mul continuous_id)
    have hgf : (fun x ↦ g (x / c)) = f := funext fun x ↦ by simp [g, mul_div_cancel₀ x hc.ne']
    have hgf' : g ∘ (fun x ↦ x / c) = f := hgf
    have hgμ : Integrable g (μ.map (· / c)) :=
      (integrable_map_measure hg_cont.aestronglyMeasurable hmeas.aemeasurable).mpr
        (by rw [hgf']; exact hfμ)
    have hgν : Integrable g (ν.map (· / c)) :=
      (integrable_map_measure hg_cont.aestronglyMeasurable hmeas.aemeasurable).mpr
        (by rw [hgf']; exact hfν)
    have hle := h g hg_conv hg_cont hgμ hgν
    rwa [integral_map hmeas.aemeasurable hg_cont.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hg_cont.aestronglyMeasurable, hgf] at hle
  · let g : ℝ → ℝ := fun x ↦ f (x / c)
    have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [g, smul_eq_mul]
      rw [show (a * x + b * y) / c = a * (x / c) + b * (y / c) by ring]
      exact hf.2 trivial trivial ha hb hab⟩
    have hg_cont : Continuous g := hfc.comp hcont
    have hgμ : Integrable g μ :=
      (integrable_map_measure hfc.aestronglyMeasurable hmeas.aemeasurable).mp hfμ
    have hgν : Integrable g ν :=
      (integrable_map_measure hfc.aestronglyMeasurable hmeas.aemeasurable).mp hfν
    rw [integral_map hmeas.aemeasurable hfc.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hfc.aestronglyMeasurable]
    exact h g hg_conv hg_cont hgμ hgν

private lemma quantile_map_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m : ℝ} (hm : 0 < m) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (μ.map (· / m)).quantile y = μ.quantile y / m := by
  have hmeas : Measurable (fun x : ℝ ↦ x / m) := measurable_id.div_const m
  have : IsProbabilityMeasure (μ.map (· / m)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hcdf (x : ℝ) : cdf (μ.map (· / m)) x = cdf μ (x * m) := by
    rw [Measure.cdf_map μ (· / m) hmeas.aemeasurable x, cdf_eq_real]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic]
    exact div_le_iff₀ hm
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff (μ.map (· / m)) hy0 hy1, hcdf, div_mul_cancel₀ _ hm.ne']
    exact Measure.le_cdf_quantile μ hy1
  · rw [div_le_iff₀ hm, Measure.quantile_le_iff μ hy0 hy1, ← hcdf]
    exact Measure.le_cdf_quantile (μ.map (· / m)) hy1

private lemma setIntegral_quantile_map_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m : ℝ} (hm : 0 < m) {u : ℝ} (hu1 : u ≤ 1) :
    ∫ y in Set.Ioo (0 : ℝ) u, (μ.map (· / m)).quantile y =
      (∫ y in Set.Ioo (0 : ℝ) u, μ.quantile y) / m := by
  rw [← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  exact quantile_map_div hm hy.1 (hy.2.trans_le hu1)

private lemma setIntegral_quantile_Ioo_add_Ioo {ξ : Measure ℝ} [IsProbabilityMeasure ξ]
    (hξ : Integrable (id : ℝ → ℝ) ξ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∫ y in Set.Ioo (0 : ℝ) u, ξ.quantile y) + ∫ y in Set.Ioo u 1, ξ.quantile y =
      ∫ x, x ∂ξ := by
  have hq_int : IntegrableOn ξ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff ξ).mpr hξ
  rw [← Measure.setIntegral_quantile_eq_integral ξ, ← Set.Ioo_union_Ico_eq_Ioo hu0 hu1.le,
    setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioo.mp h1).2.not_ge (Set.mem_Ico.mp h2).1)
      measurableSet_Ico (hq_int.mono_set (Set.Ioo_subset_Ioo_right hu1.le))
      (hq_int.mono_set fun _ hy ↦ ⟨hu0.trans_le hy.1, hy.2⟩),
    integral_Ico_eq_integral_Ioo]

private lemma setIntegral_survivalQuantile_Ioo_eq_sub_quantile {ξ : Measure ℝ}
    [IsProbabilityMeasure ξ] (hξ : Integrable (id : ℝ → ℝ) ξ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ v in Set.Ioo (0 : ℝ) p, survivalQuantile ξ v =
      (∫ x, x ∂ξ) - ∫ y in Set.Ioo (0 : ℝ) (1 - p), ξ.quantile y := by
  have hchg : ∫ v in Set.Ioo (0 : ℝ) p, survivalQuantile ξ v =
      ∫ y in Set.Ioo (1 - p) 1, ξ.quantile y := by
    simp_rw [survivalQuantile_apply]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp0.le,
      intervalIntegral.integral_comp_sub_left ξ.quantile 1, sub_zero,
      intervalIntegral.integral_of_le (sub_le_self 1 hp0.le), integral_Ioc_eq_integral_Ioo]
  have hadd := setIntegral_quantile_Ioo_add_Ioo hξ (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  linarith

private lemma hasFiniteFirstMoment_map_div_mean {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    (hm : 0 < ∫ x, x ∂μ) :
    HasFiniteFirstMoment (μ.map (fun x ↦ x / ∫ z, z ∂μ)) ∧
      ∫ x, x ∂(μ.map (fun x ↦ x / ∫ z, z ∂μ)) = 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ x / ∫ z, z ∂μ) := measurable_id.div_const _
  refine ⟨(hasFiniteFirstMoment_map_div_iff hm.ne').mpr hμ, ?_⟩
  rw [integral_map hmeas.aemeasurable (f := fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable,
    integral_div, div_self hm.ne']

/-- **Lorenz–Convex order equivalence (scale-normalized form)**: for nonnegative probability
measures `μ` and `ν` with finite first moments and strictly positive means, `LorenzOrder μ ν`
holds if and only if the mean-normalized pushforwards stand in `ProbabilityTheory.ConvexOrder`. -/
theorem lorenzOrder_iff_convexOrder_map_div {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμ_nonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nonneg : ∀ᵐ y ∂ν, 0 ≤ y)
    (hμ_pos : 0 < ∫ x, x ∂μ) (hν_pos : 0 < ∫ y, y ∂ν) :
    LorenzOrder μ ν ↔
      ConvexOrder (μ.map (fun x ↦ x / ∫ z, z ∂μ)) (ν.map (fun y ↦ y / ∫ z, z ∂ν)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨hμ'_fm, hμ'_mean⟩ := hasFiniteFirstMoment_map_div_mean hμ hμ_pos
  obtain ⟨hν'_fm, hν'_mean⟩ := hasFiniteFirstMoment_map_div_mean hν hν_pos
  have : IsProbabilityMeasure (μ.map (fun x ↦ x / ∫ z, z ∂μ)) := hμ'_fm.isProbabilityMeasure
  have : IsProbabilityMeasure (ν.map (fun y ↦ y / ∫ z, z ∂ν)) := hν'_fm.isProbabilityMeasure
  have hsurv (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (hξ : HasFiniteFirstMoment ξ)
      (hξ_pos : 0 < ∫ z, z ∂ξ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
      ∫ v in Set.Ioo (0 : ℝ) p, survivalQuantile (ξ.map (fun x ↦ x / ∫ z, z ∂ξ)) v =
        1 - lorenzCurve ξ (1 - p) := by
    obtain ⟨hξ'_fm, hξ'_mean⟩ := hasFiniteFirstMoment_map_div_mean hξ hξ_pos
    have : IsProbabilityMeasure (ξ.map (fun x ↦ x / ∫ z, z ∂ξ)) := hξ'_fm.isProbabilityMeasure
    rw [setIntegral_survivalQuantile_Ioo_eq_sub_quantile hξ'_fm.integrable_id hp0 hp1, hξ'_mean,
      setIntegral_quantile_map_div hξ_pos (sub_le_self 1 hp0.le), lorenzCurve_apply]
  have hicx :
      (∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∫ v in Set.Ioo (0 : ℝ) p, survivalQuantile (μ.map (fun x ↦ x / ∫ z, z ∂μ)) v ≤
          ∫ v in Set.Ioo (0 : ℝ) p, survivalQuantile (ν.map (fun y ↦ y / ∫ z, z ∂ν)) v) ↔
      ConvexOrder (μ.map (fun x ↦ x / ∫ z, z ∂μ)) (ν.map (fun y ↦ y / ∫ z, z ∂ν)) := by
    have htfae :=
      (tfae_isIncreasingConvexOrder_real hμ'_fm.integrable_id hν'_fm.integrable_id).out 5 1
    rw [htfae, ← isIncreasingConvexOrder_and_integral_eq_iff_convexOrder,
      hμ'_mean, hν'_mean]
    simp
  rw [lorenzOrder_iff, ← hicx]
  simp only [hμ, hν, hμ_nonneg, hν_nonneg, hμ_pos, hν_pos, true_and]
  constructor
  · intro h p hp
    rw [hsurv μ hμ hμ_pos hp.1 hp.2, hsurv ν hν hν_pos hp.1 hp.2]
    exact sub_le_sub_left (h (1 - p) ⟨sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) 1
  · intro h u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [lorenzCurve_zero, lorenzCurve_zero]
    rcases hu.2.eq_or_lt with rfl | hu1
    · rw [lorenzCurve_one hμ hμ_pos.ne', lorenzCurve_one hν hν_pos.ne']
    have hp0 : 0 < 1 - u := sub_pos.mpr hu1
    have hp1 : 1 - u < 1 := sub_lt_self 1 hu0
    have hle := h (1 - u) ⟨hp0, hp1⟩
    rw [hsurv μ hμ hμ_pos hp0 hp1, hsurv ν hν hν_pos hp0 hp1, sub_sub_cancel] at hle
    linarith

/-- **Equal-mean Lorenz–Convex order equivalence**: when `μ` and `ν` are nonnegative with
strictly positive equal means, `LorenzOrder μ ν ↔ ConvexOrder μ ν`. -/
theorem lorenzOrder_iff_convexOrder_of_integral_eq {μ ν : Measure ℝ}
    (hμ_nonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nonneg : ∀ᵐ y ∂ν, 0 ≤ y)
    (hmean_pos : 0 < ∫ x, x ∂μ) (hmean_eq : ∫ x, x ∂μ = ∫ y, y ∂ν) :
    LorenzOrder μ ν ↔ ConvexOrder μ ν := by
  have hν_pos : 0 < ∫ y, y ∂ν := hmean_eq ▸ hmean_pos
  constructor
  · intro h
    rw [lorenzOrder_iff_convexOrder_map_div h.hasFiniteFirstMoment_left
      h.hasFiniteFirstMoment_right hμ_nonneg hν_nonneg hmean_pos hν_pos, ← hmean_eq] at h
    exact (convexOrder_map_div_iff hmean_pos).mp h
  · intro h
    rw [lorenzOrder_iff_convexOrder_map_div h.hasFiniteFirstMoment_left
      h.hasFiniteFirstMoment_right hμ_nonneg hν_nonneg hmean_pos hν_pos, ← hmean_eq]
    exact (convexOrder_map_div_iff hmean_pos).mpr h

/-- **Convex order implies Lorenz order**: if `ConvexOrder μ ν` holds for nonnegative measures
with strictly positive mean, then `LorenzOrder μ ν`. -/
theorem ConvexOrder.lorenzOrder {μ ν : Measure ℝ} (h : ConvexOrder μ ν)
    (hμ_nonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nonneg : ∀ᵐ y ∂ν, 0 ≤ y)
    (hmean_pos : 0 < ∫ x, x ∂μ) : LorenzOrder μ ν :=
  (lorenzOrder_iff_convexOrder_of_integral_eq hμ_nonneg hν_nonneg hmean_pos h.integral_id_eq).mpr h

end LorenzConvexEquivalence

/-! ### 4. Zero-atom monotonicity under Lorenz order -/

section ZeroAtomMonotonicity

private lemma cdf_zero_eq_measureReal_singleton {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) : cdf ν 0 = ν.real ({0} : Set ℝ) := by
  rw [cdf_eq_real]
  refine measureReal_congr (hnonneg.mono fun x hx ↦ ?_)
  simp only [Set.mem_Iic, Set.mem_singleton_iff]
  exact ⟨fun h ↦ le_antisymm h hx, fun h ↦ h.le⟩

private lemma lorenzCurve_eq_zero_of_le_measureReal_singleton {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x)
    {u : ℝ} (hu : u ≤ μ.real ({0} : Set ℝ)) :
    lorenzCurve μ u = 0 := by
  rw [lorenzCurve_apply]
  have hzero : ∫ y in Set.Ioo (0 : ℝ) u, μ.quantile y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy1 : y < 1 :=
      (hy.2.trans_le hu).trans_le (measureReal_le_one (μ := μ) (s := ({0} : Set ℝ)))
    refine le_antisymm ?_ (quantile_nonneg_of_ae_nonneg hnonneg hy.1 hy1)
    rw [Measure.quantile_le_iff μ hy.1 hy1, cdf_zero_eq_measureReal_singleton hnonneg]
    exact hy.2.le.trans hu
  rw [hzero, zero_div]

private lemma lorenzCurve_pos_of_measureReal_singleton_lt {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ y ∂ν, 0 ≤ y) (hmean : 0 < ∫ y, y ∂ν)
    {u : ℝ} (hlu : ν.real ({0} : Set ℝ) < u) (hu1 : u ≤ 1) :
    0 < lorenzCurve ν u := by
  have hq_int : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff ν).mpr (integrable_id_of_integral_ne_zero hmean.ne')
  set v : ℝ := (ν.real ({0} : Set ℝ) + u) / 2
  have hv0 : 0 < v := by
    have h0 : 0 ≤ ν.real ({0} : Set ℝ) := measureReal_nonneg
    dsimp [v]; linarith
  have hvu : v < u := by dsimp [v]; linarith
  have hv1 : v < 1 := hvu.trans_le hu1
  have hqv_pos : 0 < ν.quantile v := by
    rw [Measure.lt_quantile_iff ν hv0 hv1, cdf_zero_eq_measureReal_singleton hnonneg]
    dsimp [v]; linarith
  have hsub1 : Set.Ioo (0 : ℝ) v ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hv1.le
  have hsub2 : Set.Ico v u ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hy ↦
    ⟨hv0.trans_le hy.1, hy.2.trans_le hu1⟩
  have hleft : 0 ≤ ∫ y in Set.Ioo (0 : ℝ) v, ν.quantile y := by
    refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
    exact quantile_nonneg_of_ae_nonneg hnonneg hy.1 (hy.2.trans hv1)
  have hright : (u - v) * ν.quantile v ≤ ∫ y in Set.Ico v u, ν.quantile y := by
    have hle : ∫ _ in Set.Ico v u, ν.quantile v ≤ ∫ y in Set.Ico v u, ν.quantile y :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
        (hq_int.mono_set hsub2) measurableSet_Ico fun y hy ↦
        ν.monotoneOn_quantile ⟨hv0, hv1⟩ ⟨hv0.trans_le hy.1, hy.2.trans_le hu1⟩ hy.1
    simpa [Real.volume_real_Ico_of_le hvu.le] using hle
  have hsplit : ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y =
      (∫ y in Set.Ioo (0 : ℝ) v, ν.quantile y) + ∫ y in Set.Ico v u, ν.quantile y := by
    rw [← Set.Ioo_union_Ico_eq_Ioo hv0 hvu.le]
    exact setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioo.mp h1).2.not_ge (Set.mem_Ico.mp h2).1)
      measurableSet_Ico (hq_int.mono_set hsub1) (hq_int.mono_set hsub2)
  have hpos_num : 0 < ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y := by
    have hprod : 0 < (u - v) * ν.quantile v := mul_pos (sub_pos.mpr hvu) hqv_pos
    linarith
  rw [lorenzCurve_apply]
  exact div_pos hpos_num hmean

/-- **Zero-atom monotonicity under Lorenz order**: if `LorenzOrder μ ν`, then the point mass at `0`
under `μ` cannot exceed that under `ν`: `μ.real {0} ≤ ν.real {0}`. -/
theorem LorenzOrder.measureReal_singleton_zero_le {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    μ.real ({0} : Set ℝ) ≤ ν.real ({0} : Set ℝ) := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  by_contra hlt
  push Not at hlt
  set u : ℝ := μ.real ({0} : Set ℝ)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hμ0 : lorenzCurve μ u = 0 :=
    lorenzCurve_eq_zero_of_le_measureReal_singleton h.ae_nonneg_left le_rfl
  have hν_pos : 0 < lorenzCurve ν u :=
    lorenzCurve_pos_of_measureReal_singleton_lt h.ae_nonneg_right h.integral_pos_right hlt hu_mem.2
  linarith [h.lorenzCurve_le hu_mem]

end ZeroAtomMonotonicity

/-! ### 5. Gini index and Pietra index -/

section GiniAndPietra

private lemma integrableOn_lorenzCurve_Ioo {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν) :
    IntegrableOn (lorenzCurve ν) (Set.Ioo (0 : ℝ) 1) :=
  (continuousOn_lorenzCurve hν).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma setIntegral_id_Ioo_zero_one :
    ∫ u in Set.Ioo (0 : ℝ) 1, (u : ℝ) = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma integral_comp_of_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := hf.map_eq ▸ hg
  rw [← integral_map hf.aemeasurable hg', hf.map_eq]

private lemma setIntegral_quantile_Ioo_pair {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (id : ℝ → ℝ) ν) :
    ∫ q : ℝ × ℝ, |ν.quantile q.1 - ν.quantile q.2|
      ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) =
      2 * (∫ x, x ∂ν) - 4 * ∫ u in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hq_int : Integrable ν.quantile U := (Measure.integrableOn_quantile_iff ν).mpr hν
  let S : Set (ℝ × ℝ) := {q | q.2 < q.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let g₁ : ℝ × ℝ → ℝ := S.indicator fun q ↦ ν.quantile q.1
  let g₂ : ℝ × ℝ → ℝ := S.indicator fun q ↦ ν.quantile q.2
  have hg₁ : Integrable g₁ (U.prod U) := (hq_int.comp_fst U).indicator hS
  have hg₂ : Integrable g₂ (U.prod U) := (hq_int.comp_snd U).indicator hS
  have hg₁_eq : ∫ q, g₁ q ∂(U.prod U) =
      (∫ x, x ∂ν) - ∫ y in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo (0 : ℝ) y, ν.quantile u := by
    rw [integral_prod_symm g₁ hg₁]
    have hinner : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u, g₁ (u, y) ∂U) = (∫ x, x ∂ν) - ∫ u in Set.Ioo (0 : ℝ) y, ν.quantile u := by
      intro y hy
      have hset : (fun u ↦ g₁ (u, y)) = (Set.Ioi y).indicator ν.quantile := by
        ext u; by_cases huy : y < u <;> simp [g₁, S, huy]
      rw [hset, setIntegral_indicator measurableSet_Ioi, Set.inter_comm,
        show Set.Ioi y ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo y 1 from by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.1.trans h1, h2⟩⟩]
      linarith [setIntegral_quantile_Ioo_add_Ioo hν hy.1 hy.2]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner]
    have hprim_int : IntegrableOn (fun y ↦ ∫ u in Set.Ioo (0 : ℝ) y, ν.quantile u)
        (Set.Ioo (0 : ℝ) 1) :=
      (setIntegral_quantile_Ioo_continuousOn
        (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν⟩)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hprim_int]
    simp
  have hg₂_eq : ∫ q, g₂ q ∂(U.prod U) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y := by
    rw [integral_prod g₂ hg₂]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hset : (fun y ↦ g₂ (u, y)) = (Set.Iio u).indicator ν.quantile := by
      ext y; by_cases hyu : y < u <;> simp [g₂, S, hyu]
    rw [hset, setIntegral_indicator measurableSet_Iio,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Iio u = Set.Ioo (0 : ℝ) u from by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hu.2⟩, h2⟩⟩]
  have hprod_mem : ∀ᵐ q ∂(U.prod U), q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ q : ℝ × ℝ ∂(U.prod U), q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    have h2 : ∀ᵐ q : ℝ × ℝ ∂(U.prod U), q.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioo)
    exact h1.and h2
  have hae_abs : (fun q : ℝ × ℝ ↦ |ν.quantile q.1 - ν.quantile q.2|) =ᵐ[U.prod U]
      fun q ↦ (g₁ q - g₂ q) + (g₁ (Prod.swap q) - g₂ (Prod.swap q)) := by
    filter_upwards [hprod_mem] with q ⟨hq1, hq2⟩
    rcases lt_trichotomy q.2 q.1 with hlt | heq | hgt
    · have hle : ν.quantile q.2 ≤ ν.quantile q.1 := ν.monotoneOn_quantile hq2 hq1 hlt.le
      have h1 : g₁ q - g₂ q = ν.quantile q.1 - ν.quantile q.2 := by simp [g₁, g₂, S, hlt]
      have h2 : g₁ (Prod.swap q) - g₂ (Prod.swap q) = 0 := by simp [g₁, g₂, S, hlt.not_gt]
      rw [h1, h2, add_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
    · simp [g₁, g₂, S, heq]
    · have hle : ν.quantile q.1 ≤ ν.quantile q.2 := ν.monotoneOn_quantile hq1 hq2 hgt.le
      have h1 : g₁ q - g₂ q = 0 := by simp [g₁, g₂, S, hgt.not_gt]
      have h2 : g₁ (Prod.swap q) - g₂ (Prod.swap q) = ν.quantile q.2 - ν.quantile q.1 := by
        simp [g₁, g₂, S, hgt]
      rw [h1, h2, zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hswap : ∫ q, (g₁ (Prod.swap q) - g₂ (Prod.swap q)) ∂(U.prod U) =
      ∫ q, (g₁ q - g₂ q) ∂(U.prod U) :=
    integral_comp_of_measurePreserving Measure.measurePreserving_swap
      (hg₁.sub hg₂).aestronglyMeasurable
  have hadd_int :
      ∫ q, ((g₁ q - g₂ q) + (g₁ (Prod.swap q) - g₂ (Prod.swap q))) ∂(U.prod U) =
        (∫ q, (g₁ q - g₂ q) ∂(U.prod U)) +
          ∫ q, (g₁ (Prod.swap q) - g₂ (Prod.swap q)) ∂(U.prod U) :=
    integral_add (hg₁.sub hg₂)
      (Measure.measurePreserving_swap.integrable_comp_of_integrable (hg₁.sub hg₂))
  rw [integral_congr_ae hae_abs, hadd_int, hswap, integral_sub hg₁ hg₂, hg₁_eq, hg₂_eq]
  ring

/-- **Gini mean-difference formula**: for any probability measure `ν` with finite first moment,
`giniIndex ν = (∫ p, |p.1 - p.2| ∂(ν.prod ν)) / (2 * ∫ x, x ∂ν)`. -/
theorem giniIndex_eq_integral_abs_sub_prod {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν) :
    giniIndex ν = (∫ p, |p.1 - p.2| ∂(ν.prod ν)) / (2 * ∫ x, x ∂ν) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [giniIndex_def, integral_abs_sub_prod_self]

/-- **Lorenz-curve representation of the Gini index**: for any probability measure `ν` with finite
first moment and strictly positive mean,
`giniIndex ν = 2 * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u)`. -/
theorem giniIndex_eq_lorenzCurve {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hmean : 0 < ∫ x, x ∂ν) :
    giniIndex ν = 2 * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hmp : MeasurePreserving (Prod.map ν.quantile ν.quantile) (U.prod U) (ν.prod ν) :=
    (Measure.measurePreserving_quantile ν).prod (Measure.measurePreserving_quantile ν)
  have habs_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (ν.prod ν) :=
    ((hν.integrable_id.comp_fst ν).sub (hν.integrable_id.comp_snd ν)).abs
  have hprod_eq : ∫ p, |p.1 - p.2| ∂(ν.prod ν) =
      2 * (∫ x, x ∂ν) - 4 * ∫ u in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y := by
    rw [← integral_comp_of_measurePreserving hmp habs_int.aestronglyMeasurable]
    exact setIntegral_quantile_Ioo_pair hν.integrable_id
  have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hlor_eq : 2 * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) =
      1 - 2 * ((∫ u in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) /
        ∫ x, x ∂ν) := by
    rw [integral_sub hid (integrableOn_lorenzCurve_Ioo hν), setIntegral_id_Ioo_zero_one]
    simp_rw [lorenzCurve_apply, integral_div]
    ring
  rw [giniIndex_eq_integral_abs_sub_prod hν, hprod_eq, hlor_eq]
  have hm_ne : ∫ x, x ∂ν ≠ 0 := hmean.ne'
  field_simp
  ring

/-- Complement-area representation of the Gini index:
`giniIndex ν = 1 - 2 * ∫ u in Set.Ioo 0 1, lorenzCurve ν u`. -/
theorem giniIndex_eq_one_sub {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hmean : 0 < ∫ x, x ∂ν) :
    giniIndex ν = 1 - 2 * ∫ u in Set.Ioo (0 : ℝ) 1, lorenzCurve ν u := by
  have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [giniIndex_eq_lorenzCurve hν hmean, integral_sub hid (integrableOn_lorenzCurve_Ioo hν),
    setIntegral_id_Ioo_zero_one]
  ring

/-- Nonnegativity of the Gini index for any probability measure with finite first moment and
strictly positive mean. -/
theorem giniIndex_nonneg {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν) (hmean : 0 < ∫ x, x ∂ν) :
    0 ≤ giniIndex ν := by
  rw [giniIndex_eq_lorenzCurve hν hmean]
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_)
  exact sub_nonneg.mpr (lorenzCurve_le_id hν hmean (Set.Ioo_subset_Icc_self hu))

/-- Upper bound `giniIndex ν ≤ 1` for nonnegative probability measures with finite first moment and
strictly positive mean. -/
theorem giniIndex_le_one {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hmean : 0 < ∫ x, x ∂ν) :
    giniIndex ν ≤ 1 := by
  rw [giniIndex_eq_one_sub hν hmean]
  have hnn : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) 1, lorenzCurve ν u :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      (lorenzCurve_mem_Icc hν hnonneg hmean (Set.Ioo_subset_Icc_self hu)).1
  linarith

/-- For any `c : ℝ`, the Gini index of `Measure.dirac c` vanishes. -/
theorem giniIndex_dirac (c : ℝ) : giniIndex (Measure.dirac c) = 0 := by
  rw [giniIndex_def, giniMeanDiff_dirac, zero_div]

/-- Monotonicity of the Gini index under `ProbabilityTheory.LorenzOrder`:
`LorenzOrder μ ν → giniIndex μ ≤ giniIndex ν`. -/
theorem LorenzOrder.giniIndex_le {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    giniIndex μ ≤ giniIndex ν := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [giniIndex_eq_lorenzCurve h.hasFiniteFirstMoment_left h.integral_pos_left,
    giniIndex_eq_lorenzCurve h.hasFiniteFirstMoment_right h.integral_pos_right]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine setIntegral_mono_on (hid.sub (integrableOn_lorenzCurve_Ioo h.hasFiniteFirstMoment_left))
    (hid.sub (integrableOn_lorenzCurve_Ioo h.hasFiniteFirstMoment_right)) measurableSet_Ioo
    fun u hu ↦ ?_
  exact sub_le_sub_left (h.lorenzCurve_le (Set.Ioo_subset_Icc_self hu)) u

/-- The **Pietra index** (also known as the Hoover or Robin Hood index) of a real measure `ν`,
defined as the supremum vertical deviation `sup_{u ∈ [0, 1]} (u - lorenzCurve ν u)`. -/
noncomputable def pietraIndex (ν : Measure ℝ) : ℝ :=
  sSup ((fun u ↦ u - lorenzCurve ν u) '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `ProbabilityTheory.pietraIndex`. -/
lemma pietraIndex_def (ν : Measure ℝ) :
    pietraIndex ν = sSup ((fun u ↦ u - lorenzCurve ν u) '' Set.Icc (0 : ℝ) 1) := by
  rfl

private lemma bddAbove_image_sub_lorenzCurve {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν) :
    BddAbove ((fun u ↦ u - lorenzCurve ν u) '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.sub (continuousOn_lorenzCurve hν))).bddAbove

private lemma zero_mem_image_sub_lorenzCurve (ν : Measure ℝ) :
    (0 : ℝ) ∈ (fun u ↦ u - lorenzCurve ν u) '' Set.Icc (0 : ℝ) 1 :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- Nonnegativity of the Pietra index for any probability measure with finite first moment. -/
theorem pietraIndex_nonneg {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν) :
    0 ≤ pietraIndex ν := by
  rw [pietraIndex_def]
  exact le_csSup (bddAbove_image_sub_lorenzCurve hν) (zero_mem_image_sub_lorenzCurve ν)

/-- Upper bound `pietraIndex ν ≤ 1` for nonnegative probability measures with finite first moment
and strictly positive mean. -/
theorem pietraIndex_le_one {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hmean : 0 < ∫ x, x ∂ν) :
    pietraIndex ν ≤ 1 := by
  rw [pietraIndex_def]
  refine csSup_le ⟨0, zero_mem_image_sub_lorenzCurve ν⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hnn : 0 ≤ lorenzCurve ν u := (lorenzCurve_mem_Icc hν hnonneg hmean hu).1
  linarith [hu.2]

/-- For `0 < c`, the Pietra index of `Measure.dirac c` vanishes. -/
theorem pietraIndex_dirac {c : ℝ} (hc : 0 < c) : pietraIndex (Measure.dirac c) = 0 := by
  rw [pietraIndex_def]
  have himg : (fun u ↦ u - lorenzCurve (Measure.dirac c) u) '' Set.Icc (0 : ℝ) 1 = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [lorenzCurve_dirac hc hu, sub_self]
    · rintro rfl
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  rw [himg, csSup_singleton]

private lemma callPriceMeasure_eq_sub_survivalQuantile {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (id : ℝ → ℝ) ν) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : survivalFun ν x = p) :
    callPriceMeasure ν x = (∫ v in Set.Ioo (0 : ℝ) p, survivalQuantile ν v) - p * x := by
  have hcall_int : IntegrableOn (fun v ↦ callPayoff x (survivalQuantile ν v)) (Set.Ioo (0 : ℝ) 1) :=
    (measurePreserving_survivalQuantile ν).integrable_comp_of_integrable
      (integrable_callPayoff_of_integrable_id hν x)
  have hsub₁ : Set.Ioo (0 : ℝ) p ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hp1.le
  have hsub₂ : Set.Ico p 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hv ↦ ⟨hp0.trans_le hv.1, hv.2⟩
  have hge : ∀ v ∈ Set.Ioo (0 : ℝ) p, x ≤ survivalQuantile ν v := fun _ hv ↦
    ((lt_survivalQuantile_iff hv.1 (hv.2.trans hp1)).mpr (hp ▸ hv.2)).le
  have hle : ∀ v ∈ Set.Ico p 1, survivalQuantile ν v ≤ x := fun _ hv ↦
    (survivalQuantile_le_iff (hp0.trans_le hv.1) hv.2).mpr (hp ▸ hv.1)
  rw [callPriceMeasure_eq_setIntegral_survivalQuantile ν x,
    ← Set.Ioo_union_Ico_eq_Ioo (a := (0 : ℝ)) hp0 hp1.le,
    setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioo.mp h1).2.not_ge (Set.mem_Ico.mp h2).1)
      measurableSet_Ico (hcall_int.mono_set hsub₁) (hcall_int.mono_set hsub₂),
    setIntegral_eq_zero_of_forall_eq_zero (fun v hv ↦ callPayoff_of_le (hle v hv)), add_zero,
    setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ callPayoff_of_ge (hge v hv)),
    integral_sub (((integrableOn_survivalQuantile_iff ν).mpr hν).mono_set hsub₁)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp0.le, sub_zero]

/-- **Pietra index stop-loss formula**: for any probability measure `ν` with finite first moment and
strictly positive mean `m = ∫ x, x ∂ν`,
`pietraIndex ν = callPriceMeasure ν (∫ x, x ∂ν) / ∫ x, x ∂ν`. -/
theorem pietraIndex_eq_callPriceMeasure_div {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hmean : 0 < ∫ x, x ∂ν) :
    pietraIndex ν = callPriceMeasure ν (∫ x, x ∂ν) / ∫ x, x ∂ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  set m : ℝ := ∫ x, x ∂ν
  have hm_ne : m ≠ 0 := hmean.ne'
  have hle : pietraIndex ν ≤ callPriceMeasure ν m / m := by
    rw [pietraIndex_def]
    refine csSup_le ⟨0, zero_mem_image_sub_lorenzCurve ν⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [lorenzCurve_zero, sub_zero]
      exact div_nonneg (callPriceMeasure_nonneg ν m) hmean.le
    rcases hu.2.eq_or_lt with rfl | hu1
    · rw [lorenzCurve_one hν hm_ne, sub_self]
      exact div_nonneg (callPriceMeasure_nonneg ν m) hmean.le
    have hp0 : 0 < 1 - u := sub_pos.mpr hu1
    have hp1 : 1 - u < 1 := sub_lt_self 1 hu0
    have hsub : ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y =
        m - ∫ v in Set.Ioo (0 : ℝ) (1 - u), survivalQuantile ν v := by
      have hsq := setIntegral_survivalQuantile_Ioo_eq_sub_quantile hν.integrable_id hp0 hp1
      rw [sub_sub_cancel] at hsq
      linarith
    have hnum : u * m - ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y ≤ callPriceMeasure ν m := by
      have hbound := setIntegral_survivalQuantile_Ioo_le hν.integrable_id hp0 hp1 m
      linarith
    have hdiv : u - lorenzCurve ν u =
        (u * m - ∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) / m := by
      change u - (∫ y in Set.Ioo (0 : ℝ) u, ν.quantile y) / m = _
      field_simp
    rw [hdiv]
    exact div_le_div_of_nonneg_right hnum hmean.le
  have hge : callPriceMeasure ν m / m ≤ pietraIndex ν := by
    rw [pietraIndex_def]
    refine le_csSup (bddAbove_image_sub_lorenzCurve hν)
      ⟨cdf ν m, ⟨cdf_nonneg ν m, cdf_le_one ν m⟩, ?_⟩
    dsimp only
    set p₀ : ℝ := survivalFun ν m
    have hp₀_def : p₀ = 1 - cdf ν m := survivalFun_def ν m
    rcases (survivalFun_nonneg ν m).eq_or_lt with hp₀_zero | hp₀_pos
    · have hcdf1 : cdf ν m = 1 := by linarith
      have hIoi : ν (Set.Ioi m) = 0 := by
        rw [← measureReal_eq_zero_iff, ← survivalFun_eq_measureReal_Ioi]
        exact hp₀_zero.symm
      have hae : ∀ᵐ y ∂ν, y ≤ m := by
        rw [ae_iff]
        convert hIoi using 2
        ext y
        simp
      have hcall0 : callPriceMeasure ν m = 0 := by
        rw [callPriceMeasure_apply]
        exact integral_eq_zero_of_ae (hae.mono fun y hy ↦ callPayoff_of_le hy)
      rw [hcdf1, lorenzCurve_one hν hm_ne, sub_self, hcall0, zero_div]
    rcases (survivalFun_le_one ν m).eq_or_lt with hp₀_one | hp₀_lt
    · have hcdf0 : cdf ν m = 0 := by linarith
      have hIic : ν (Set.Iic m) = 0 := by
        rw [← measureReal_eq_zero_iff, ← cdf_eq_real]
        exact hcdf0
      have hae : ∀ᵐ y ∂ν, m < y := by
        rw [ae_iff]
        convert hIic using 2
        ext y
        simp
      have hcall0 : callPriceMeasure ν m = 0 := by
        rw [callPriceMeasure_apply,
          integral_congr_ae (hae.mono fun y hy ↦ callPayoff_of_ge hy.le),
          integral_sub (f := fun y : ℝ ↦ y) (g := fun _ ↦ m) hν.integrable_id
            (integrable_const m)]
        simp [m]
      rw [hcdf0, lorenzCurve_zero, sub_zero, hcall0, zero_div]
    · have hcall := callPriceMeasure_eq_sub_survivalQuantile hν.integrable_id hp₀_pos hp₀_lt rfl
      have hsq := setIntegral_survivalQuantile_Ioo_eq_sub_quantile hν.integrable_id hp₀_pos hp₀_lt
      have h1p : 1 - p₀ = cdf ν m := by linarith
      rw [h1p] at hsq
      have hdiv : cdf ν m - lorenzCurve ν (cdf ν m) =
          (cdf ν m * m - ∫ y in Set.Ioo (0 : ℝ) (cdf ν m), ν.quantile y) / m := by
        change cdf ν m - (∫ y in Set.Ioo (0 : ℝ) (cdf ν m), ν.quantile y) / m = _
        field_simp
      rw [hdiv]
      congr 1
      have hm_def : ∫ x, x ∂ν = m := rfl
      have hp₀_eq : survivalFun ν m = p₀ := rfl
      rw [hp₀_eq] at hcall hsq
      rw [hcall, hsq, hm_def, ← h1p]
      ring
  exact le_antisymm hle hge

/-- **Pietra index mean-absolute-deviation formula**: for any probability measure `ν` with finite
first moment and strictly positive mean,
`pietraIndex ν = (∫ x, |x - ∫ y, y ∂ν| ∂ν) / (2 * ∫ y, y ∂ν)`. -/
theorem pietraIndex_eq_integral_abs_sub {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hmean : 0 < ∫ y, y ∂ν) :
    pietraIndex ν = (∫ x, |x - ∫ y, y ∂ν| ∂ν) / (2 * ∫ y, y ∂ν) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [pietraIndex_eq_callPriceMeasure_div hν hmean]
  have hpot := measurePotential_eq_add_two_mul_callPriceMeasure hν.integrable_id (∫ y, y ∂ν)
  rw [measurePotential_apply, sub_self, zero_add] at hpot
  rw [hpot]
  have hm_ne : ∫ y, y ∂ν ≠ 0 := hmean.ne'
  field_simp

/-- **Pietra–Gini lower inequality**: for any probability measure `ν` with finite first moment
and strictly positive mean, `pietraIndex ν ≤ giniIndex ν`. -/
theorem pietraIndex_le_giniIndex {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν)
    (hmean : 0 < ∫ y, y ∂ν) :
    pietraIndex ν ≤ giniIndex ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [pietraIndex_eq_integral_abs_sub hν hmean, giniIndex_eq_integral_abs_sub_prod hν]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hint_x : Integrable (fun x : ℝ ↦ |x - ∫ y, y ∂ν|) ν :=
    (hν.integrable_id.sub (integrable_const _)).abs
  have habs_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (ν.prod ν) :=
    ((hν.integrable_id.comp_fst ν).sub (hν.integrable_id.comp_snd ν)).abs
  have hint_prod : Integrable (fun x : ℝ ↦ ∫ y : ℝ, |x - y| ∂ν) ν := habs_int.integral_prod_left
  rw [integral_prod _ habs_int]
  refine integral_mono hint_x hint_prod fun x ↦ ?_
  have hsub : ∫ y : ℝ, (x - y) ∂ν = x - ∫ y : ℝ, y ∂ν := by
    change ∫ y : ℝ, (x - id y) ∂ν = x - ∫ y : ℝ, id y ∂ν
    rw [integral_sub (integrable_const x) hν.integrable_id, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  simpa only [hsub, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := ν) (fun y : ℝ ↦ x - y)

/-- **Gini–Pietra inequality**: for any probability measure `ν` with finite first moment,
`giniIndex ν ≤ 2 * pietraIndex ν`. -/
theorem giniIndex_le_two_mul_pietraIndex {ν : Measure ℝ} (hν : HasFiniteFirstMoment ν) :
    giniIndex ν ≤ 2 * pietraIndex ν := by
  rcases le_or_gt (∫ x, x ∂ν) 0 with hmean | hmean
  · have hgini_nonpos : giniIndex ν ≤ 0 := by
      rw [giniIndex_def]
      exact div_nonpos_of_nonneg_of_nonpos (giniMeanDiff_nonneg ν) (by linarith)
    exact hgini_nonpos.trans (mul_nonneg (by norm_num) (pietraIndex_nonneg hν))
  · have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [giniIndex_eq_lorenzCurve hν hmean]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hmono : ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) ≤
        ∫ _ in Set.Ioo (0 : ℝ) 1, pietraIndex ν :=
      setIntegral_mono_on (hid.sub (integrableOn_lorenzCurve_Ioo hν))
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun u hu ↦
        le_csSup (bddAbove_image_sub_lorenzCurve hν)
          ⟨u, Set.Ioo_subset_Icc_self hu, rfl⟩
    simpa [Real.volume_real_Ioo_of_le zero_le_one] using hmono

/-- Monotonicity of the Pietra index under `ProbabilityTheory.LorenzOrder`:
`LorenzOrder μ ν → pietraIndex μ ≤ pietraIndex ν`. -/
theorem LorenzOrder.pietraIndex_le {μ ν : Measure ℝ} (h : LorenzOrder μ ν) :
    pietraIndex μ ≤ pietraIndex ν := by
  rw [pietraIndex_def, pietraIndex_def]
  refine csSup_le ⟨0, zero_mem_image_sub_lorenzCurve μ⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (sub_le_sub_left (h.lorenzCurve_le hu) u).trans
    (le_csSup (bddAbove_image_sub_lorenzCurve h.hasFiniteFirstMoment_right)
      ⟨u, hu, rfl⟩)

end GiniAndPietra

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def twoPointZeroTwoMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private lemma isProbabilityMeasure_twoPointZeroTwo :
    IsProbabilityMeasure twoPointZeroTwoMeasure := by
  refine ⟨?_⟩
  simp only [twoPointZeroTwoMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

private lemma integrable_twoPointZeroTwo (f : ℝ → ℝ) :
    Integrable f twoPointZeroTwoMeasure := by
  rw [twoPointZeroTwoMeasure]
  exact ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))

private lemma integral_twoPointZeroTwo (f : ℝ → ℝ) :
    ∫ x, f x ∂twoPointZeroTwoMeasure = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 2 := by
  have h0 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [twoPointZeroTwoMeasure, integral_add_measure h0 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private lemma hasFiniteFirstMoment_twoPointZeroTwo :
    HasFiniteFirstMoment twoPointZeroTwoMeasure :=
  hasFiniteFirstMoment_iff.mpr ⟨isProbabilityMeasure_twoPointZeroTwo, integrable_twoPointZeroTwo id⟩

private lemma ae_nonneg_twoPointZeroTwo :
    ∀ᵐ y ∂twoPointZeroTwoMeasure, 0 ≤ y := by
  rw [ae_iff]
  simp [twoPointZeroTwoMeasure]

/-- Positive Lorenz-order witness: `Measure.dirac 1` strictly dominates the equal-mean two-point
mixture `(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2` in `LorenzOrder`. -/
theorem lorenzOrder_dirac_one_twoPoint :
    LorenzOrder (Measure.dirac 1)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) := by
  change LorenzOrder (Measure.dirac 1) twoPointZeroTwoMeasure
  have hmean : ∫ y, y ∂twoPointZeroTwoMeasure = 1 := by
    rw [integral_twoPointZeroTwo]; norm_num
  have hcx : ConvexOrder (Measure.dirac 1) twoPointZeroTwoMeasure :=
    convexOrder_dirac_of_integral_id_eq hasFiniteFirstMoment_twoPointZeroTwo hmean
  have hdirac_nn : ∀ᵐ x ∂(Measure.dirac (1 : ℝ)), 0 ≤ x := by
    rw [ae_iff]
    simp
  exact hcx.lorenzOrder hdirac_nn ae_nonneg_twoPointZeroTwo
    (by simp only [integral_dirac]; norm_num)

/-- Exact Gini index of `(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2`
equals `1 / 2`. -/
theorem giniIndex_twoPoint_zero_two :
    giniIndex ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) = 1 / 2 := by
  change giniIndex twoPointZeroTwoMeasure = 1 / 2
  have : IsProbabilityMeasure twoPointZeroTwoMeasure := isProbabilityMeasure_twoPointZeroTwo
  have hmean : ∫ x, x ∂twoPointZeroTwoMeasure = 1 := by
    rw [integral_twoPointZeroTwo]; norm_num
  rw [giniIndex_eq_integral_abs_sub_prod hasFiniteFirstMoment_twoPointZeroTwo, hmean]
  have habs_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      (twoPointZeroTwoMeasure.prod twoPointZeroTwoMeasure) :=
    (((integrable_twoPointZeroTwo id).comp_fst twoPointZeroTwoMeasure).sub
      ((integrable_twoPointZeroTwo id).comp_snd twoPointZeroTwoMeasure)).abs
  rw [integral_prod _ habs_int]
  have hinner (x : ℝ) : ∫ y, |x - y| ∂twoPointZeroTwoMeasure =
      (1 / 2 : ℝ) * |x - 0| + (1 / 2 : ℝ) * |x - 2| :=
    integral_twoPointZeroTwo (fun y ↦ |x - y|)
  simp_rw [hinner]
  rw [integral_twoPointZeroTwo]
  norm_num

/-- Exact Pietra index of `(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2`
equals `1 / 2`. -/
theorem pietraIndex_twoPoint_zero_two :
    pietraIndex ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) = 1 / 2 := by
  change pietraIndex twoPointZeroTwoMeasure = 1 / 2
  have hmean : ∫ x, x ∂twoPointZeroTwoMeasure = 1 := by
    rw [integral_twoPointZeroTwo]; norm_num
  rw [pietraIndex_eq_integral_abs_sub hasFiniteFirstMoment_twoPointZeroTwo
    (hmean.symm ▸ zero_lt_one), hmean, integral_twoPointZeroTwo]
  norm_num

/-- Strict Gini inequality between `Measure.dirac 1` and
`(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2`. -/
theorem giniIndex_dirac_one_lt_twoPoint :
    giniIndex (Measure.dirac 1) <
      giniIndex ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) := by
  rw [giniIndex_dirac 1, giniIndex_twoPoint_zero_two]
  norm_num

/-- Strict Pietra inequality between `Measure.dirac 1` and
`(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2`. -/
theorem pietraIndex_dirac_one_lt_twoPoint :
    pietraIndex (Measure.dirac 1) <
      pietraIndex ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) := by
  rw [pietraIndex_dirac zero_lt_one, pietraIndex_twoPoint_zero_two]
  norm_num

/-- Negative Lorenz-order witness: the reverse comparison from
`(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2` to `Measure.dirac 1` fails.
-/
theorem not_lorenzOrder_twoPoint_dirac_one :
    ¬ LorenzOrder ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2)
      (Measure.dirac 1) := by
  intro h
  have hle := h.giniIndex_le
  linarith [giniIndex_dirac_one_lt_twoPoint]

/-- Existential non-vacuity witness for `ProbabilityTheory.LorenzOrder` on distinct measures. -/
theorem exists_ne_lorenzOrder : ∃ μ ν : Measure ℝ, μ ≠ ν ∧ LorenzOrder μ ν := by
  refine ⟨Measure.dirac 1,
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2, ?_,
    lorenzOrder_dirac_one_twoPoint⟩
  intro heq
  have hval := congrArg (fun m : Measure ℝ ↦ m.real ({0} : Set ℝ)) heq
  simp [measureReal_def] at hval

/-- Existential non-tautology witness for `ProbabilityTheory.LorenzOrder`. -/
theorem exists_not_lorenzOrder : ∃ μ ν : Measure ℝ, ¬ LorenzOrder μ ν :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2,
    Measure.dirac 1, not_lorenzOrder_twoPoint_dirac_one⟩

end Witnesses

end ProbabilityTheory
