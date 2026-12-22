module

public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Real

/-!
# Bivariate Copula Measures, Conditional CDF Kernels, and Distributional Transforms

This module constructs the canonical bivariate Borel probability measure `Copula.measure`
associated with any bivariate copula `C : ProbabilityTheory.Copula` on `ℝ × ℝ`, together with the
unit uniform law `unitUniformMeasure`, unit-interval distribution functions `IsUnitCdf`, their left
limits `unitCdfLeft` and generalized inverses `unitQuantile`, regular conditional CDF kernels
`IsCopulaKernel` (canonically realized by `Copula.condCdf`), and Rüschendorf's randomized
distributional transform `distributionalTransform`.

## Main declarations

* `ProbabilityTheory.unitUniformMeasure`: Lebesgue measure restricted to `[0, 1]`, with probability
  and atomless instances, CDF evaluation, and interval integral bridge.
* `ProbabilityTheory.IsUnitCdf`, `ProbabilityTheory.unitCdfLeft`,
  `ProbabilityTheory.unitQuantile`: unit-interval CDFs, rational-supremum left limits, generalized
  inverses with Galois connections, and joint measurability for parameterized kernels.
* `ProbabilityTheory.IsCopulaKernel`, `ProbabilityTheory.Copula.condCdf`,
  `ProbabilityTheory.Copula.isCopulaKernel_condCdf`, `ProbabilityTheory.Copula.condQuantile`,
  `ProbabilityTheory.jointCdf_map_condQuantile_of_isCopulaKernel`: regular conditional CDF kernels,
  canonical right-continuous derivative realization, and conditional-quantile construction.
* `ProbabilityTheory.Copula.measure`, `ProbabilityTheory.Copula.jointCdf_measure`,
  `ProbabilityTheory.Copula.isCoupling_measure`, `ProbabilityTheory.Copula.sklarCopula_measure`,
  `ProbabilityTheory.Copula.measure_injective`, `ProbabilityTheory.Copula.eq_measure_iff_jointCdf`,
  `ProbabilityTheory.Copula.measure_indep`, `ProbabilityTheory.Copula.measure_frechetUpper`,
  `ProbabilityTheory.Copula.measure_frechetLower`: canonical bivariate copula measure and exact
  identifications for `indep`, `frechetUpper`, and `frechetLower`.
* `ProbabilityTheory.distributionalTransform`,
  `ProbabilityTheory.distributionalTransform_measureReal_le`,
  `ProbabilityTheory.map_distributionalTransform_eq_unitUniformMeasure`,
  `ProbabilityTheory.jointCdf_map_distributionalTransform`,
  `ProbabilityTheory.ae_unitQuantile_distributionalTransform_eq`: Rüschendorf's randomized
  distributional transform, uniformity, comonotone joint CDF, and almost-sure quantile recovery.

## References

* Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient
  Followup in Censored Survival Data*, arXiv:2109.02817 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

private lemma toReal_ofReal_eq_max_zero (x : ℝ) : (ENNReal.ofReal x).toReal = max 0 x := by
  rcases le_total 0 x with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, max_eq_left h]

/-! ### 1. Unit Uniform Probability Measure -/

/-- The standard **unit uniform probability measure** on `ℝ`, defined as Lebesgue measure
restricted to the closed unit interval `[0, 1]`. -/
def unitUniformMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `ProbabilityTheory.unitUniformMeasure`. -/
theorem unitUniformMeasure_def : unitUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := (rfl)

/-- The unit uniform measure on `[0, 1]` is a probability measure. -/
instance instIsProbabilityMeasureUnitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by simp [unitUniformMeasure_def]

/-- Restricting Lebesgue measure to `[0, 1]` agrees with restricting to `(0, 1)`. -/
theorem unitUniformMeasure_eq_Ioo : unitUniformMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
  unitUniformMeasure_def ▸ Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

/-- Almost every point under `unitUniformMeasure` lies in `[0, 1]`. -/
theorem ae_mem_Icc_unitUniformMeasure : ∀ᵐ x ∂unitUniformMeasure, x ∈ Set.Icc (0 : ℝ) 1 :=
  unitUniformMeasure_def ▸ ae_restrict_mem measurableSet_Icc

/-- Almost every point under `unitUniformMeasure` lies in `(0, 1)`. -/
theorem ae_mem_Ioo_unitUniformMeasure : ∀ᵐ x ∂unitUniformMeasure, x ∈ Set.Ioo (0 : ℝ) 1 :=
  unitUniformMeasure_eq_Ioo ▸ ae_restrict_mem measurableSet_Ioo

/-- The unit uniform measure is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassUnitUniformMeasure : NullSingletonClass unitUniformMeasure where
  measure_singleton x := by
    rw [unitUniformMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)

/-- Real measure of `Set.Iic x` under `unitUniformMeasure` equals `max 0 (min x 1)`. -/
@[simp]
theorem measureReal_Iic_unitUniformMeasure (x : ℝ) :
    unitUniformMeasure.real (Set.Iic x) = max 0 (min x 1) := by
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min x 1) := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [hinter, Real.volume_Icc, sub_zero, toReal_ofReal_eq_max_zero]

/-- For `x ∈ [0, 1]`, `unitUniformMeasure.real (Set.Iic x) = x`. -/
theorem measureReal_Iic_unitUniformMeasure_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitUniformMeasure.real (Set.Iic x) = x := by
  rw [measureReal_Iic_unitUniformMeasure, min_eq_left hx.2, max_eq_right hx.1]

/-- The cumulative distribution function of `unitUniformMeasure` is `x ↦ max 0 (min x 1)`. -/
@[simp]
theorem cdf_unitUniformMeasure (x : ℝ) : cdf unitUniformMeasure x = max 0 (min x 1) := by
  rw [cdf_eq_real, measureReal_Iic_unitUniformMeasure]

/-- The unit-interval CDF `cdfUnit unitUniformMeasure` equals clamping via `Set.projIcc`. -/
@[simp]
theorem cdfUnit_unitUniformMeasure (x : ℝ) :
    cdfUnit unitUniformMeasure x = Set.projIcc 0 1 zero_le_one x := by
  ext; rw [coe_cdfUnit, cdf_unitUniformMeasure, Set.coe_projIcc, min_comm]

/-- Integration against `unitUniformMeasure` agrees with the interval integral over `0..1`. -/
theorem integral_unitUniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ x, f x ∂unitUniformMeasure = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitUniformMeasure_def, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

/-! ### 2. Unit-Interval CDFs, Left Limits, and Generalized Inverses -/

/-- Predicate asserting that `F : ℝ → ℝ` is a cumulative distribution function supported on
`[0, 1]`: monotone nondecreasing, right-continuous everywhere, vanishing on `(-∞, 0)`, and
identically `1` on `[1, ∞)`. -/
def IsUnitCdf (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
    (∀ x < 0, F x = 0) ∧ (∀ x ≥ 1, F x = 1)

/-- Definitional unfolding of `ProbabilityTheory.IsUnitCdf`. -/
theorem isUnitCdf_def {F : ℝ → ℝ} :
    IsUnitCdf F ↔ Monotone F ∧ (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
      (∀ x < 0, F x = 0) ∧ (∀ x ≥ 1, F x = 1) := Iff.rfl

@[simp, grind =]
theorem isUnitCdf_iff {F : ℝ → ℝ} :
    IsUnitCdf F ↔ Monotone F ∧ (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
      (∀ x < 0, F x = 0) ∧ (∀ x ≥ 1, F x = 1) := Iff.rfl

namespace IsUnitCdf

/-- A unit-interval CDF is monotone nondecreasing on `ℝ`. -/
theorem monotone {F : ℝ → ℝ} (hF : IsUnitCdf F) : Monotone F := hF.1

/-- A unit-interval CDF is right-continuous at every real point. -/
theorem continuousWithinAt {F : ℝ → ℝ} (hF : IsUnitCdf F) (x : ℝ) :
    ContinuousWithinAt F (Set.Ici x) x := hF.2.1 x

/-- A unit-interval CDF vanishes strictly below `0`. -/
theorem eq_zero_of_lt_zero {F : ℝ → ℝ} (hF : IsUnitCdf F) {x : ℝ} (hx : x < 0) :
    F x = 0 := hF.2.2.1 x hx

/-- A unit-interval CDF equals `1` at and above `1`. -/
theorem eq_one_of_one_le {F : ℝ → ℝ} (hF : IsUnitCdf F) {x : ℝ} (hx : 1 ≤ x) :
    F x = 1 := hF.2.2.2 x hx

/-- Every value of a unit-interval CDF lies in `[0, 1]`. -/
theorem mem_Icc {F : ℝ → ℝ} (hF : IsUnitCdf F) (x : ℝ) : F x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge x 0 with hx | hx
    · rw [hF.eq_zero_of_lt_zero hx]
    · rw [← hF.eq_zero_of_lt_zero (by norm_num : (-1 : ℝ) < 0)]; exact hF.monotone (by linarith)
  · rcases le_or_gt 1 x with hx | hx
    · rw [hF.eq_one_of_one_le hx]
    · rw [← hF.eq_one_of_one_le le_rfl]; exact hF.monotone hx.le

/-- Every unit-interval CDF is Borel measurable. -/
theorem measurable {F : ℝ → ℝ} (hF : IsUnitCdf F) : Measurable F := hF.monotone.measurable

end IsUnitCdf

/-- The **left-limit version** `F⁻(y)` of a unit-interval CDF `F`, defined via a countable
rational supremum on `(0, 1]` and clamped to `0` on `(-∞, 0]` and `1` on `(1, ∞)`. -/
def unitCdfLeft (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else if 1 < y then 1 else ⨆ q : {q : ℚ // (q : ℝ) < y}, F q

/-- Definitional unfolding of `ProbabilityTheory.unitCdfLeft`. -/
theorem unitCdfLeft_def (F : ℝ → ℝ) (y : ℝ) :
    unitCdfLeft F y =
      if y ≤ 0 then 0 else if 1 < y then 1 else ⨆ q : {q : ℚ // (q : ℝ) < y}, F q := (rfl)

/-- For `y ≤ 0`, `unitCdfLeft F y = 0`. -/
theorem unitCdfLeft_of_nonpos (F : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) : unitCdfLeft F y = 0 := by
  simp [unitCdfLeft_def, hy]

@[simp]
theorem unitCdfLeft_zero (F : ℝ → ℝ) : unitCdfLeft F 0 = 0 := unitCdfLeft_of_nonpos F le_rfl

/-- For `1 < y`, `unitCdfLeft F y = 1`. -/
theorem unitCdfLeft_of_one_lt (F : ℝ → ℝ) {y : ℝ} (hy : 1 < y) : unitCdfLeft F y = 1 := by
  simp [unitCdfLeft_def, (by linarith : ¬ y ≤ 0), hy]

private lemma nonempty_rat_lt (y : ℝ) : Nonempty {q : ℚ // (q : ℝ) < y} := by
  obtain ⟨q, _, hq⟩ := exists_rat_btwn (sub_one_lt y); exact ⟨⟨q, hq⟩⟩

private lemma bddAbove_range_rat_lt {F : ℝ → ℝ} (hF : IsUnitCdf F) (y : ℝ) :
    BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) < y} ↦ F q) :=
  ⟨1, fun _ ⟨q, hq⟩ ↦ hq ▸ (hF.mem_Icc q).2⟩

/-- For any unit-interval CDF `F`, `unitCdfLeft F y ≤ F y` everywhere. -/
theorem unitCdfLeft_le_self {F : ℝ → ℝ} (hF : IsUnitCdf F) (y : ℝ) : unitCdfLeft F y ≤ F y := by
  rw [unitCdfLeft_def]
  split_ifs with hy0 hy1
  · exact (hF.mem_Icc y).1
  · rw [hF.eq_one_of_one_le hy1.le]
  · have := nonempty_rat_lt y; exact ciSup_le fun q ↦ hF.monotone q.property.le

/-- For any unit-interval CDF `F` and `x < y`, `F x ≤ unitCdfLeft F y`. -/
theorem le_unitCdfLeft_of_lt {F : ℝ → ℝ} (hF : IsUnitCdf F) {x y : ℝ} (hxy : x < y) :
    F x ≤ unitCdfLeft F y := by
  rw [unitCdfLeft_def]
  split_ifs with hy0 hy1
  · rw [hF.eq_zero_of_lt_zero (hxy.trans_le hy0)]
  · exact (hF.mem_Icc x).2
  · obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    exact (hF.monotone hxq.le).trans (le_ciSup (bddAbove_range_rat_lt hF y) ⟨q, hqy⟩)

/-- For any unit-interval CDF `F`, `unitCdfLeft F` is monotone nondecreasing. -/
theorem monotone_unitCdfLeft {F : ℝ → ℝ} (hF : IsUnitCdf F) : Monotone (unitCdfLeft F) := by
  intro y₁ y₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (unitCdfLeft_le_self hF y₁).trans (le_unitCdfLeft_of_lt hF hlt)

/-- For any unit-interval CDF `F`, `unitCdfLeft F y ∈ [0, 1]` for all `y : ℝ`. -/
theorem unitCdfLeft_mem_Icc {F : ℝ → ℝ} (hF : IsUnitCdf F) (y : ℝ) :
    unitCdfLeft F y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (unitCdfLeft_le_self hF y).trans (hF.mem_Icc y).2⟩
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [unitCdfLeft_of_nonpos F hy0]
  · rw [← unitCdfLeft_zero F]; exact monotone_unitCdfLeft hF hy0.le

/-- For any unit-interval CDF `F` and `y : ℝ`, `unitCdfLeft F y = sSup (F '' Set.Iio y)`. -/
theorem unitCdfLeft_eq_sSup_Iio {F : ℝ → ℝ} (hF : IsUnitCdf F) (y : ℝ) :
    unitCdfLeft F y = sSup (F '' Set.Iio y) := by
  have hne : (F '' Set.Iio y).Nonempty := ⟨F (y - 1), y - 1, sub_one_lt y, rfl⟩
  have hbdd : BddAbove (F '' Set.Iio y) := ⟨1, fun _ ⟨x, _, hx⟩ ↦ hx ▸ (hF.mem_Icc x).2⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ le_unitCdfLeft_of_lt hF hx)
  rw [unitCdfLeft_def]
  split_ifs with hy0 hy1
  · exact (hF.mem_Icc (y - 1)).1.trans (le_csSup hbdd ⟨y - 1, sub_one_lt y, rfl⟩)
  · rw [← hF.eq_one_of_one_le le_rfl]; exact le_csSup hbdd ⟨1, hy1, rfl⟩
  · have := nonempty_rat_lt y; exact ciSup_le fun q ↦ le_csSup hbdd ⟨(q : ℝ), q.property, rfl⟩

/-- Every unit-interval CDF left limit is Borel measurable. -/
theorem measurable_unitCdfLeft {F : ℝ → ℝ} (hF : IsUnitCdf F) : Measurable (unitCdfLeft F) :=
  (monotone_unitCdfLeft hF).measurable

/-- Joint measurability of `(a, y) ↦ unitCdfLeft (K a) y` for any measurable family of
unit-interval CDFs `K : α → ℝ → ℝ`. -/
theorem measurable_unitCdfLeft_uncurry {α : Type*} [MeasurableSpace α] {K : α → ℝ → ℝ}
    (hK_cdf : ∀ a, IsUnitCdf (K a)) (hK_meas : ∀ v, Measurable (fun a ↦ K a v)) :
    Measurable (fun p : α × ℝ ↦ unitCdfLeft (K p.1) p.2) := by
  have hrew : (fun p : α × ℝ ↦ unitCdfLeft (K p.1) p.2) =
      fun p ↦ if p.2 ≤ 0 then 0 else if 1 < p.2 then 1 else
        ⨆ q : ℚ, if (q : ℝ) < p.2 then K p.1 q else 0 := by
    ext ⟨a, y⟩
    rw [unitCdfLeft_def]
    split_ifs with hy0 hy1
    · rfl
    · rfl
    · have hbdd1 : BddAbove (Set.range fun q : ℚ ↦ if (q : ℝ) < y then K a q else 0) := by
        refine ⟨1, fun _ ⟨q, hq⟩ ↦ hq ▸ ?_⟩
        dsimp only; split_ifs
        · exact ((hK_cdf a).mem_Icc q).2
        · exact zero_le_one
      have hbdd2 := bddAbove_range_rat_lt (hK_cdf a) y
      have := nonempty_rat_lt y
      refine le_antisymm (ciSup_le fun q ↦ ?_) (ciSup_le fun q ↦ ?_)
      · calc K a q = (if (q.val : ℝ) < y then K a q.val else 0) := by simp [q.property]
          _ ≤ ⨆ r : ℚ, if (r : ℝ) < y then K a r else 0 := le_ciSup hbdd1 q.val
      · split_ifs with hq
        · exact le_ciSup hbdd2 ⟨q, hq⟩
        · exact ((hK_cdf a).mem_Icc (0 : ℚ)).1.trans
            (le_ciSup hbdd2 ⟨0, by exact_mod_cast lt_of_not_ge hy0⟩)
  rw [hrew]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
      (Measurable.iSup fun q ↦ Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        ((hK_meas q).comp measurable_fst) measurable_const))

/-- The **unit-interval generalized inverse** (quantile function) of `F : ℝ → ℝ`:
`unitQuantile F t = sInf {y ∈ [0, 1] | t ≤ F y}`. -/
def unitQuantile (F : ℝ → ℝ) (t : ℝ) : ℝ := sInf {y ∈ Set.Icc (0 : ℝ) 1 | t ≤ F y}

/-- Definitional unfolding of `ProbabilityTheory.unitQuantile`. -/
theorem unitQuantile_def (F : ℝ → ℝ) (t : ℝ) :
    unitQuantile F t = sInf {y ∈ Set.Icc (0 : ℝ) 1 | t ≤ F y} := (rfl)

/-- For `t ≤ 0`, `unitQuantile F t = 0`. -/
theorem unitQuantile_of_nonpos {F : ℝ → ℝ} (hF : IsUnitCdf F) {t : ℝ} (ht : t ≤ 0) :
    unitQuantile F t = 0 := by
  have hset : {y ∈ Set.Icc (0 : ℝ) 1 | t ≤ F y} = Set.Icc (0 : ℝ) 1 :=
    Set.ext fun y ↦ ⟨And.left, fun hy ↦ ⟨hy, ht.trans (hF.mem_Icc y).1⟩⟩
  rw [unitQuantile_def, hset, csInf_Icc zero_le_one]

/-- For `1 < t`, `unitQuantile F t = 0` (the empty-infimum default in `ℝ`). -/
theorem unitQuantile_of_one_lt {F : ℝ → ℝ} (hF : IsUnitCdf F) {t : ℝ} (ht : 1 < t) :
    unitQuantile F t = 0 := by
  have hset : {y ∈ Set.Icc (0 : ℝ) 1 | t ≤ F y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ (hy.2.trans (hF.mem_Icc y).2).not_gt ht
  rw [unitQuantile_def, hset, Real.sInf_empty]

/-- For any unit-interval CDF `F` and any `t : ℝ`, `unitQuantile F t ∈ [0, 1]`. -/
theorem unitQuantile_mem_Icc {F : ℝ → ℝ} (hF : IsUnitCdf F) (t : ℝ) :
    unitQuantile F t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : (1 : ℝ) ∈ {y ∈ Set.Icc (0 : ℝ) 1 | t ≤ F y} :=
      ⟨⟨zero_le_one, le_rfl⟩, ht1.trans_eq (hF.eq_one_of_one_le le_rfl).symm⟩
    rw [unitQuantile_def]
    exact ⟨le_csInf ⟨1, h1⟩ fun _ hy ↦ hy.1.1, csInf_le ⟨0, fun _ hy ↦ hy.1.1⟩ h1⟩
  · rw [unitQuantile_of_one_lt hF ht1]; exact ⟨le_rfl, zero_le_one⟩

/-- **Galois connection for `unitQuantile`** on `[0, 1]`: for `t ≤ 1` and `y ∈ [0, 1]`,
`unitQuantile F t ≤ y ↔ t ≤ F y`. -/
theorem unitQuantile_le_iff {F : ℝ → ℝ} (hF : IsUnitCdf F) {t y : ℝ}
    (ht : t ≤ 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) : unitQuantile F t ≤ y ↔ t ≤ F y := by
  have hne : {z ∈ Set.Icc (0 : ℝ) 1 | t ≤ F z}.Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, ht.trans_eq (hF.eq_one_of_one_le le_rfl).symm⟩
  refine ⟨fun hle ↦ ?_, fun hty ↦ csInf_le ⟨0, fun _ hz ↦ hz.1.1⟩ ⟨hy, hty⟩⟩
  have hlim : Tendsto F (𝓝[>] y) (𝓝 (F y)) :=
    (hF.continuousWithinAt y).tendsto.mono_left (nhdsWithin_mono y Ioi_subset_Ici_self)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  obtain ⟨z, hz, hzr⟩ := exists_lt_of_csInf_lt hne (hle.trans_lt hr)
  exact hz.2.trans (hF.monotone hzr.le)

/-- **Real-line Galois connection for `unitQuantile`**: for `0 < t ≤ 1` and any `y : ℝ`,
`unitQuantile F t ≤ y ↔ t ≤ F y`. -/
theorem unitQuantile_le_iff_of_real {F : ℝ → ℝ} (hF : IsUnitCdf F) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (y : ℝ) : unitQuantile F t ≤ y ↔ t ≤ F y := by
  rcases lt_or_ge y 0 with hy0 | hy0
  · rw [hF.eq_zero_of_lt_zero hy0]
    exact ⟨fun h ↦ absurd (h.trans_lt hy0) (not_lt_of_ge (unitQuantile_mem_Icc hF t).1),
      fun h ↦ absurd (ht0.trans_le h) (lt_irrefl 0)⟩
  · rcases le_or_gt y 1 with hy1 | hy1
    · exact unitQuantile_le_iff hF ht1 ⟨hy0, hy1⟩
    · rw [hF.eq_one_of_one_le hy1.le]
      exact ⟨fun _ ↦ ht1, fun _ ↦ (unitQuantile_mem_Icc hF t).2.trans hy1.le⟩

/-- Monotonicity of `unitQuantile F` on `Set.Iic 1`. -/
theorem monotoneOn_unitQuantile {F : ℝ → ℝ} (hF : IsUnitCdf F) :
    MonotoneOn (unitQuantile F) (Set.Iic 1) := fun _ ht₁ _ ht₂ h12 ↦
  (unitQuantile_le_iff hF ht₁ (unitQuantile_mem_Icc hF _)).mpr
    (h12.trans ((unitQuantile_le_iff hF ht₂ (unitQuantile_mem_Icc hF _)).mp le_rfl))

/-- Monotonicity of `unitQuantile F` for levels `t₁ ≤ t₂ ≤ 1`. -/
theorem unitQuantile_mono {F : ℝ → ℝ} (hF : IsUnitCdf F) {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) : unitQuantile F t₁ ≤ unitQuantile F t₂ :=
  monotoneOn_unitQuantile hF (h12.trans ht₂) ht₂ h12

/-- At every level `t ≤ 1`, `F` attains at least `t` at `unitQuantile F t`. -/
theorem le_apply_unitQuantile {F : ℝ → ℝ} (hF : IsUnitCdf F) {t : ℝ} (ht : t ≤ 1) :
    t ≤ F (unitQuantile F t) :=
  (unitQuantile_le_iff hF ht (unitQuantile_mem_Icc hF t)).mp le_rfl

/-- At every level `t ∈ [0, 1]`, the left limit at `unitQuantile F t` is at most `t`. -/
theorem unitCdfLeft_unitQuantile_le {F : ℝ → ℝ} (hF : IsUnitCdf F) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : unitCdfLeft F (unitQuantile F t) ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rw [unitQuantile_of_nonpos hF le_rfl, unitCdfLeft_zero]
  · rw [unitCdfLeft_eq_sSup_Iio hF]
    refine csSup_le ⟨F (unitQuantile F t - 1), unitQuantile F t - 1, sub_one_lt _, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_contra hgt; push Not at hgt
    exact hx.not_ge ((unitQuantile_le_iff_of_real hF ht0' ht1 x).mpr hgt.le)

/-- Joint measurability of `(a, t) ↦ unitQuantile (K a) t` for any measurable family of
unit-interval CDFs `K : α → ℝ → ℝ`. -/
theorem measurable_unitQuantile_uncurry {α : Type*} [MeasurableSpace α] {K : α → ℝ → ℝ}
    (hK_cdf : ∀ a, IsUnitCdf (K a)) (hK_meas : ∀ v, Measurable (fun a ↦ K a v)) :
    Measurable (fun p : α × ℝ ↦ unitQuantile (K p.1) p.2) := by
  refine measurable_of_Iic fun y ↦ ?_
  rcases lt_or_ge y 0 with hy0 | hy0
  · have hemp : (fun p : α × ℝ ↦ unitQuantile (K p.1) p.2) ⁻¹' Set.Iic y = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦
        (hy0.trans_le (unitQuantile_mem_Icc (hK_cdf p.1) p.2).1).not_ge hp
    rw [hemp]; exact MeasurableSet.empty
  · rcases le_or_gt y 1 with hy1 | hy1
    · have heq : (fun p : α × ℝ ↦ unitQuantile (K p.1) p.2) ⁻¹' Set.Iic y =
          {p : α × ℝ | 1 < p.2} ∪ ({p : α × ℝ | p.2 ≤ 1} ∩ {p : α × ℝ | p.2 ≤ K p.1 y}) := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
        rcases lt_or_ge 1 p.2 with hp2 | hp2
        · simp [unitQuantile_of_one_lt (hK_cdf p.1) hp2, hy0, hp2]
        · simp only [not_lt.mpr hp2, false_or, hp2, true_and]
          exact unitQuantile_le_iff (hK_cdf p.1) hp2 ⟨hy0, hy1⟩
      rw [heq]
      exact (measurableSet_lt measurable_const measurable_snd).union
        ((measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le measurable_snd ((hK_meas y).comp measurable_fst)))
    · have huniv : (fun p : α × ℝ ↦ unitQuantile (K p.1) p.2) ⁻¹' Set.Iic y = Set.univ :=
        Set.eq_univ_of_forall fun p ↦ (unitQuantile_mem_Icc (hK_cdf p.1) p.2).2.trans hy1.le
      rw [huniv]; exact MeasurableSet.univ

/-! ### 3. Regular Conditional CDF Kernels of a Bivariate Copula -/

/-- A function `K : ℝ → ℝ → ℝ` is a **regular conditional CDF kernel** for a bivariate copula `C`
if `K u` is a unit-interval CDF for each `u ∈ [0, 1]`, `u ↦ K u v` is Borel measurable for every
`v : ℝ`, and `∫ x in 0..u, K x v = C.cdf u v` for all `u, v ∈ [0, 1]`. -/
def IsCopulaKernel (C : Copula) (K : ℝ → ℝ → ℝ) : Prop :=
  (∀ u ∈ Set.Icc (0 : ℝ) 1, IsUnitCdf (K u)) ∧
  (∀ v : ℝ, Measurable (fun u ↦ K u v)) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, (∫ x in (0 : ℝ)..u, K x v) = C.cdf u v)

/-- Definitional unfolding of `ProbabilityTheory.IsCopulaKernel`. -/
theorem isCopulaKernel_def {C : Copula} {K : ℝ → ℝ → ℝ} :
    IsCopulaKernel C K ↔
      (∀ u ∈ Set.Icc (0 : ℝ) 1, IsUnitCdf (K u)) ∧ (∀ v : ℝ, Measurable (fun u ↦ K u v)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..u, K x v) = C.cdf u v) := Iff.rfl

@[simp, grind =]
theorem isCopulaKernel_iff {C : Copula} {K : ℝ → ℝ → ℝ} :
    IsCopulaKernel C K ↔
      (∀ u ∈ Set.Icc (0 : ℝ) 1, IsUnitCdf (K u)) ∧ (∀ v : ℝ, Measurable (fun u ↦ K u v)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..u, K x v) = C.cdf u v) := Iff.rfl

namespace IsCopulaKernel

/-- Every slice `K u` for `u ∈ [0, 1]` of a copula kernel is a unit-interval CDF. -/
theorem isUnitCdf {C : Copula} {K : ℝ → ℝ → ℝ} (hK : IsCopulaKernel C K)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : IsUnitCdf (K u) := hK.1 u hu

/-- Every first-coordinate section `u ↦ K u v` of a copula kernel is measurable. -/
theorem measurable_left {C : Copula} {K : ℝ → ℝ → ℝ} (hK : IsCopulaKernel C K) (v : ℝ) :
    Measurable (fun u ↦ K u v) := hK.2.1 v

/-- Integrating a copula kernel over `[0, u]` recovers `C.cdf u v` for `u, v ∈ [0, 1]`. -/
theorem integral_eq {C : Copula} {K : ℝ → ℝ → ℝ} (hK : IsCopulaKernel C K)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..u, K x v) = C.cdf u v := hK.2.2 u hu v hv

/-- Integrating a copula kernel over `[0, 1]` yields the uniform marginal `v` for `v ∈ [0, 1]`. -/
theorem integral_eq_self {C : Copula} {K : ℝ → ℝ → ℝ} (hK : IsCopulaKernel C K)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) : (∫ x in (0 : ℝ)..1, K x v) = v := by
  rw [hK.integral_eq ⟨zero_le_one, le_rfl⟩ hv, C.cdf_of_one_le_left le_rfl,
    Set.projIcc_of_mem zero_le_one hv]

/-- Integrating a copula kernel over `[0, u]` recovers `C.cdf u v` for `u ∈ [0, 1]` and all
`v : ℝ`. -/
theorem integral_eq_of_real {C : Copula} {K : ℝ → ℝ → ℝ} (hK : IsCopulaKernel C K)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) : (∫ x in (0 : ℝ)..u, K x v) = C.cdf u v := by
  rcases lt_or_ge v 0 with hv0 | hv0
  · rw [C.cdf_of_nonpos_right u hv0.le]
    have hzero : EqOn (fun x ↦ K x v) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 u) := fun x hx ↦ by
      rw [uIcc_of_le hu.1] at hx
      exact (hK.isUnitCdf ⟨hx.1, hx.2.trans hu.2⟩).eq_zero_of_lt_zero hv0
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  · rcases le_or_gt v 1 with hv1 | hv1
    · exact hK.integral_eq hu ⟨hv0, hv1⟩
    · rw [C.cdf_of_one_le_right u hv1.le, Set.projIcc_of_mem zero_le_one hu]
      have hone : EqOn (fun x ↦ K x v) (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 u) := fun x hx ↦ by
        rw [uIcc_of_le hu.1] at hx
        exact (hK.isUnitCdf ⟨hx.1, hx.2.trans hu.2⟩).eq_one_of_one_le hv1.le
      rw [intervalIntegral.integral_congr hone]; simp

end IsCopulaKernel

namespace Copula

/-- Canonical right-continuous **regular conditional CDF kernel** `C.condCdf u v` of a bivariate
copula `C`, obtained as the right-regularized rational infimum of the clamped partial derivative
`∂₁ C(u, q)` over rationals `q ∈ (v, 1]`. -/
def condCdf (C : Copula) (u v : ℝ) : ℝ :=
  if v < 0 then 0
  else if 1 ≤ v then 1
  else ⨅ q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1},
    max 0 (min (deriv (fun x ↦ C.cdf x (q : ℝ)) u) 1)

/-- Definitional unfolding of `ProbabilityTheory.Copula.condCdf`. -/
theorem condCdf_def (C : Copula) (u v : ℝ) :
    C.condCdf u v =
      if v < 0 then 0
      else if 1 ≤ v then 1
      else ⨅ q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1},
        max 0 (min (deriv (fun x ↦ C.cdf x (q : ℝ)) u) 1) := (rfl)

/-- For `v < 0`, `C.condCdf u v = 0`. -/
theorem condCdf_of_neg (C : Copula) (u : ℝ) {v : ℝ} (hv : v < 0) : C.condCdf u v = 0 := by
  simp [condCdf_def, hv]

/-- For `1 ≤ v`, `C.condCdf u v = 1`. -/
theorem condCdf_of_one_le (C : Copula) (u : ℝ) {v : ℝ} (hv : 1 ≤ v) : C.condCdf u v = 1 := by
  simp [condCdf_def, (by linarith : ¬ v < 0), hv]

@[simp]
theorem condCdf_one (C : Copula) (u : ℝ) : C.condCdf u 1 = 1 := C.condCdf_of_one_le u le_rfl

private lemma copula_cdf_lipschitz_left (C : Copula) (v : ℝ) :
    LipschitzWith 1 (fun x ↦ C.cdf x v) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  simpa only [sub_self, abs_zero, add_zero] using C.abs_sub_cdf_le x₂ x₁ v v

private lemma copula_cdf_mono_left (C : Copula) (v : ℝ) : Monotone (fun x ↦ C.cdf x v) := by
  intro x₁ x₂ h12; dsimp only; rw [C.cdf_def, C.cdf_def]
  exact C.mono_left (Set.monotone_projIcc zero_le_one h12) _

private lemma copula_cdf_sub_mono_left (C : Copula) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    Monotone (fun x ↦ C.cdf x v₂ - C.cdf x v₁) := by
  intro x₁ x₂ h12; dsimp only
  have hrect := C.rectVol_nonneg (Set.monotone_projIcc zero_le_one h12)
    (Set.monotone_projIcc zero_le_one hv)
  rw [Copula.rectVol_def, ← C.cdf_def, ← C.cdf_def, ← C.cdf_def, ← C.cdf_def] at hrect
  linarith

private lemma tendsto_slope_right {f : ℝ → ℝ} {x : ℝ} (hdiff : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ ↦ (f (x + h) - f x) / h) (𝓝[>] 0) (𝓝 (deriv f x)) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  simpa only [smul_eq_mul, div_eq_inv_mul] using h1

private lemma deriv_nonneg_of_mono {f : ℝ → ℝ} (hmono : Monotone f)
    {x : ℝ} (hdiff : DifferentiableAt ℝ f x) : 0 ≤ deriv f x :=
  ge_of_tendsto (tendsto_slope_right hdiff) (eventually_nhdsWithin_of_forall fun h hh ↦
    div_nonneg (sub_nonneg.mpr (hmono (by linarith [mem_Ioi.mp hh]))) (mem_Ioi.mp hh).le)

private lemma deriv_mem_Icc_of_mono_lipschitz {f : ℝ → ℝ} (hmono : Monotone f)
    (hlip : LipschitzWith 1 f) {x : ℝ} (hdiff : DifferentiableAt ℝ f x) :
    deriv f x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨deriv_nonneg_of_mono hmono hdiff,
    le_of_tendsto (tendsto_slope_right hdiff) (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)⟩
  have hh' : 0 < h := mem_Ioi.mp hh
  rw [div_le_one hh']
  have hdist := hlip.dist_le_mul (x + h) x
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left] at hdist
  exact (le_abs_self _).trans (hdist.trans_eq (abs_of_pos hh'))

private lemma bddBelow_clamp_rat (C : Copula) (u v : ℝ) :
    BddBelow (Set.range fun q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} ↦
      max 0 (min (deriv (fun x ↦ C.cdf x (q : ℝ)) u) 1)) :=
  ⟨0, fun _ ⟨_, hq⟩ ↦ hq ▸ le_max_left 0 _⟩

private lemma condCdf_mem_Icc_aux (C : Copula) (u v : ℝ) :
    C.condCdf u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [condCdf_def]
  split_ifs with hv0 hv1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have h1 : v < ((1 : ℚ) : ℝ) ∧ ((1 : ℚ) : ℝ) ≤ 1 :=
      ⟨by exact_mod_cast lt_of_not_ge hv1, by norm_num⟩
    have : Nonempty {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} := ⟨⟨1, h1⟩⟩
    exact ⟨le_ciInf fun _ ↦ le_max_left 0 _,
      (ciInf_le (bddBelow_clamp_rat C u v) ⟨1, h1⟩).trans (max_le zero_le_one (min_le_right _ 1))⟩

private lemma monotone_condCdf_right (C : Copula) (u : ℝ) : Monotone (C.condCdf u) := by
  intro v₁ v₂ h12
  rcases lt_or_ge v₁ 0 with hv1 | hv1
  · rw [C.condCdf_of_neg u hv1]; exact (condCdf_mem_Icc_aux C u v₂).1
  · rcases le_or_gt 1 v₂ with hv2 | hv2
    · rw [C.condCdf_of_one_le u hv2]; exact (condCdf_mem_Icc_aux C u v₁).2
    · simp only [condCdf_def, not_lt.mpr hv1, not_le.mpr (h12.trans_lt hv2),
        not_lt.mpr (hv1.trans h12), not_le.mpr hv2, ↓reduceIte]
      have : Nonempty {q : ℚ // v₂ < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
        ⟨⟨1, by exact_mod_cast hv2, by norm_num⟩⟩
      exact le_ciInf fun q ↦ ciInf_le
          (bddBelow_clamp_rat C u v₁) ⟨q.val, h12.trans_lt q.property.1, q.property.2⟩

/-- For every `u : ℝ`, the conditional CDF slice `C.condCdf u` satisfies `IsUnitCdf`. -/
theorem isUnitCdf_condCdf (C : Copula) (u : ℝ) : IsUnitCdf (C.condCdf u) := by
  refine ⟨monotone_condCdf_right C u, fun v ↦ ?_,
    fun _ hv ↦ C.condCdf_of_neg u hv, fun _ hv ↦ C.condCdf_of_one_le u hv⟩
  rcases lt_or_ge v 0 with hv0 | hv0
  · exact (continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds hv0)
      fun y hy ↦ (C.condCdf_of_neg u hy).symm)).continuousWithinAt
  · rcases le_or_gt 1 v with hv1 | hv1
    · exact continuousWithinAt_const.congr
        (fun y hy ↦ C.condCdf_of_one_le u (hv1.trans hy)) (C.condCdf_of_one_le u hv1)
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have : Nonempty {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
        ⟨⟨1, by exact_mod_cast hv1, by norm_num⟩⟩
      have hlt : (⨅ q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1},
          max 0 (min (deriv (fun x ↦ C.cdf x (q : ℝ)) u) 1)) < C.condCdf u v + ε := by
        simp only [condCdf_def, not_lt.mpr hv0, not_le.mpr hv1, ↓reduceIte]
        exact lt_add_of_pos_right _ hε
      obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt hlt
      refine ⟨(q : ℝ) - v, sub_pos.mpr q.property.1, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hdist
      have hyq : y < (q : ℝ) := by linarith
      have hmono : C.condCdf u v ≤ C.condCdf u y := monotone_condCdf_right C u hy
      have hupper : C.condCdf u y ≤ max 0 (min (deriv (fun x ↦ C.cdf x (q : ℝ)) u) 1) := by
        simp only [condCdf_def, not_lt.mpr (hv0.trans hy), not_le.mpr (hyq.trans_le q.property.2),
          ↓reduceIte]
        exact ciInf_le (bddBelow_clamp_rat C u y) ⟨q.val, hyq, q.property.2⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)]; linarith

/-- For every `v : ℝ`, the map `u ↦ C.condCdf u v` is Borel measurable. -/
theorem measurable_condCdf_left (C : Copula) (v : ℝ) : Measurable (fun u ↦ C.condCdf u v) := by
  by_cases hv0 : v < 0
  · simp [condCdf_of_neg C _ hv0]
  · by_cases hv1 : 1 ≤ v
    · simp [condCdf_of_one_le C _ hv1]
    · have heq : (fun u ↦ C.condCdf u v) = fun u ↦
          ⨅ q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1},
            max 0 (min (deriv (fun x ↦ C.cdf x (q : ℝ)) u) 1) := by
        ext u; simp [condCdf_def, hv0, hv1]
      rw [heq]
      exact Measurable.iInf fun q ↦
        measurable_const.max ((measurable_deriv (fun x ↦ C.cdf x (q : ℝ))).min measurable_const)

/-- **Existence of canonical conditional CDF kernels**: for every bivariate copula `C`,
`C.condCdf` satisfies `IsCopulaKernel C C.condCdf`. -/
theorem isCopulaKernel_condCdf (C : Copula) : IsCopulaKernel C C.condCdf := by
  refine ⟨fun u _ ↦ C.isUnitCdf_condCdf u, C.measurable_condCdf_left, fun u hu v hv ↦ ?_⟩
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [C.cdf_of_one_le_right u le_rfl, Set.projIcc_of_mem zero_le_one hu]; simp [C.condCdf_one]
  · have hq_ex : ∀ n : ℕ, ∃ q : ℚ, v < (q : ℝ) ∧ (q : ℝ) < min 1 (v + 1 / ((n : ℝ) + 1)) :=
      fun n ↦ exists_rat_btwn (lt_min hv1 (lt_add_of_pos_right v (div_pos one_pos (by positivity))))
    choose q hqv hqlt using hq_ex
    have hq1 : ∀ n : ℕ, (q n : ℝ) ≤ 1 := fun n ↦ (hqlt n).le.trans (min_le_left _ _)
    have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 v) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ (hqv n).le) (fun n ↦ (hqlt n).le.trans (min_le_right _ _))
    have hae_diff : ∀ᵐ x ∂volume, ∀ r : ℚ, DifferentiableAt ℝ (fun t ↦ C.cdf t (r : ℝ)) x :=
      ae_all_iff.mpr fun r ↦ (copula_cdf_lipschitz_left C r).ae_differentiableAt
    let g : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min (deriv (fun t ↦ C.cdf t (q n : ℝ)) x) 1)
    have hg_int : ∀ n : ℕ, (∫ x in Set.Ioc (0 : ℝ) u, g n x) = C.cdf u (q n : ℝ) := by
      intro n
      have hcongr : (fun x ↦ g n x) =ᵐ[volume] fun x ↦ deriv (fun t ↦ C.cdf t (q n : ℝ)) x := by
        filter_upwards [hae_diff] with x hx
        have hm := deriv_mem_Icc_of_mono_lipschitz (copula_cdf_mono_left C (q n))
          (copula_cdf_lipschitz_left C (q n)) (hx (q n))
        simp [g, min_eq_left hm.2, max_eq_right hm.1]
      have hac : AbsolutelyContinuousOnInterval (fun t ↦ C.cdf t (q n : ℝ)) 0 u :=
        (copula_cdf_lipschitz_left C (q n)).lipschitzOnWith.absolutelyContinuousOnInterval
      rw [← intervalIntegral.integral_of_le hu.1,
        intervalIntegral.integral_congr_ae (hcongr.mono fun x hx _ ↦ hx),
        hac.integral_deriv_eq_sub, C.cdf_of_nonpos_left le_rfl, sub_zero]
    have hg_tendsto : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) u)),
        Tendsto (fun n ↦ g n x) atTop (𝓝 (C.condCdf x v)) := by
      filter_upwards [ae_restrict_of_ae hae_diff] with x hx
      have hmono_q : ∀ {r₁ r₂ : ℚ}, (r₁ : ℝ) ≤ r₂ →
          max 0 (min (deriv (fun t ↦ C.cdf t (r₁ : ℝ)) x) 1) ≤
            max 0 (min (deriv (fun t ↦ C.cdf t (r₂ : ℝ)) x) 1) := by
        intro r₁ r₂ hr
        have h1 := deriv_mem_Icc_of_mono_lipschitz (copula_cdf_mono_left C r₁)
          (copula_cdf_lipschitz_left C r₁) (hx r₁)
        have h2 := deriv_mem_Icc_of_mono_lipschitz (copula_cdf_mono_left C r₂)
          (copula_cdf_lipschitz_left C r₂) (hx r₂)
        rw [min_eq_left h1.2, max_eq_right h1.1, min_eq_left h2.2, max_eq_right h2.1]
        have hsub := deriv_nonneg_of_mono (copula_cdf_sub_mono_left C hr) ((hx r₂).sub (hx r₁))
        rw [deriv_fun_sub (hx r₂) (hx r₁)] at hsub; linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      have : Nonempty {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1} :=
        ⟨⟨1, by exact_mod_cast hv1, by norm_num⟩⟩
      have hlt : (⨅ r : {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1},
          max 0 (min (deriv (fun t ↦ C.cdf t (r : ℝ)) x) 1)) < C.condCdf x v + ε := by
        simp only [condCdf_def, not_lt.mpr hv.1, not_le.mpr hv1, ↓reduceIte]
        exact lt_add_of_pos_right _ hε
      obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt hlt
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hq_lim.eventually (gt_mem_nhds r.property.1))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle_gn : C.condCdf x v ≤ g n x := by
        simp only [condCdf_def, not_lt.mpr hv.1, not_le.mpr hv1, ↓reduceIte]
        exact ciInf_le (bddBelow_clamp_rat C x v) ⟨q n, hqv n, hq1 n⟩
      have hgn_le := hmono_q (hN n hn).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_gn)]; linarith
    have hdom := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) u)) (F := g) (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.max
        ((measurable_deriv (fun t ↦ C.cdf t (q n : ℝ))).min measurable_const)).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (min_le_right _ 1))
      hg_tendsto
    have hcont : Continuous (fun y ↦ C.cdf u y) :=
      C.continuous_uncurry_cdf.comp (continuous_const.prodMk continuous_id)
    have hlim_rhs : Tendsto (fun n ↦ C.cdf u (q n : ℝ)) atTop (𝓝 (C.cdf u v)) :=
      hcont.continuousAt.tendsto.comp hq_lim
    simp_rw [hg_int] at hdom
    rw [intervalIntegral.integral_of_le hu.1]
    exact tendsto_nhds_unique hdom hlim_rhs

/-- The canonical **conditional quantile** `C.condQuantile u t = unitQuantile (C.condCdf u) t`
associated with a bivariate copula `C`. -/
def condQuantile (C : Copula) (u t : ℝ) : ℝ := unitQuantile (C.condCdf u) t

/-- Definitional unfolding of `ProbabilityTheory.Copula.condQuantile`. -/
theorem condQuantile_def (C : Copula) (u t : ℝ) :
    C.condQuantile u t = unitQuantile (C.condCdf u) t := (rfl)

/-- The canonical conditional quantile `(u, t) ↦ C.condQuantile u t` is jointly measurable. -/
theorem measurable_condQuantile (C : Copula) : Measurable (Function.uncurry C.condQuantile) :=
  measurable_unitQuantile_uncurry C.isUnitCdf_condCdf C.measurable_condCdf_left

end Copula

/-- **Conditional quantile construction of a copula law**: pushing `unitUniformMeasure.prod
unitUniformMeasure` forward along `(u, t) ↦ (u, unitQuantile (K u) t)` for any regular
conditional CDF kernel `K` of `C` produces a bivariate probability measure with joint CDF
`C.cdf`. -/
theorem jointCdf_map_condQuantile_of_isCopulaKernel {C : Copula} {K : ℝ → ℝ → ℝ}
    (hK : IsCopulaKernel C K) (x y : ℝ) :
    jointCdf ((unitUniformMeasure.prod unitUniformMeasure).map
        fun p : ℝ × ℝ ↦ (p.1, unitQuantile (K p.1) p.2)) x y = C.cdf x y := by
  let K' : ℝ → ℝ → ℝ := fun u v ↦ K (Set.projIcc 0 1 zero_le_one u) v
  have hK'_cdf : ∀ u, IsUnitCdf (K' u) :=
      fun u ↦ hK.isUnitCdf (Set.projIcc 0 1 zero_le_one u).property
  have hK'_meas : ∀ v, Measurable (fun u ↦ K' u v) :=
    fun v ↦ (hK.measurable_left v).comp (continuous_subtypeVal.comp continuous_projIcc).measurable
  let Φ' : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, unitQuantile (K' p.1) p.2)
  have hΦ'_meas : Measurable Φ' :=
    measurable_fst.prodMk (measurable_unitQuantile_uncurry hK'_cdf hK'_meas)
  have hΦ_ae : (fun p : ℝ × ℝ ↦ (p.1, unitQuantile (K p.1) p.2)) =ᵐ[
      unitUniformMeasure.prod unitUniformMeasure] Φ' := by
    have hfst : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_Icc_unitUniformMeasure
    filter_upwards [hfst] with p hp
    simp only [Φ', K', Set.projIcc_of_mem zero_le_one hp]
  rw [Measure.map_congr hΦ_ae, jointCdf_def,
    map_measureReal_apply hΦ'_meas (measurableSet_Iic.prod measurableSet_Iic),
    measureReal_def, Measure.prod_apply
      ((measurableSet_Iic.prod measurableSet_Iic).preimage hΦ'_meas)]
  have hinner : (fun u ↦ unitUniformMeasure (Prod.mk u ⁻¹'
        (Φ' ⁻¹' (Set.Iic x ×ˢ Set.Iic y)))) =ᵐ[unitUniformMeasure]
      fun u ↦ if u ≤ x then ENNReal.ofReal (K' u y) else 0 := by
    filter_upwards [ae_mem_Icc_unitUniformMeasure] with u _
    by_cases hux : u ≤ x
    · simp only [hux, ↓reduceIte]
      have hset : (Prod.mk u ⁻¹' (Φ' ⁻¹' (Set.Iic x ×ˢ Set.Iic y))) =ᵐ[unitUniformMeasure]
          Set.Iic (K' u y) := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure] with t ht
        simp only [mem_preimage, mem_prod, mem_Iic, Φ', hux, true_and]
        exact unitQuantile_le_iff_of_real (hK'_cdf u) ht.1 ht.2.le y
      rw [measure_congr hset, ← ofReal_measureReal,
        measureReal_Iic_unitUniformMeasure_of_mem_Icc ((hK'_cdf u).mem_Icc y)]
    · simp only [hux, ↓reduceIte]
      have hemp : Prod.mk u ⁻¹' (Φ' ⁻¹' (Set.Iic x ×ˢ Set.Iic y)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun t ht ↦ hux ht.1
      rw [hemp, measure_empty]
  rw [lintegral_congr_ae hinner]
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hzero : (fun u ↦ if u ≤ x then ENNReal.ofReal (K' u y) else 0) =ᵐ[unitUniformMeasure]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
      simp [not_le.mpr (hx0.trans_le hu.1)]
    rw [lintegral_congr_ae hzero, lintegral_zero, ENNReal.toReal_zero, C.cdf_of_nonpos_left hx0.le]
  · let u₀ : ℝ := min x 1
    have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hx0 zero_le_one, min_le_right x 1⟩
    have hind : (fun u ↦ if u ≤ x then ENNReal.ofReal (K' u y) else 0) =ᵐ[unitUniformMeasure]
        Set.indicator (Set.Iic u₀) (fun u ↦ ENNReal.ofReal (K' u y)) := by
      filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
      simp only [Set.indicator, mem_Iic, u₀, le_min_iff, hu.2, and_true]
    have hint : Integrable (fun u ↦ K' u y) (unitUniformMeasure.restrict (Set.Iic u₀)) :=
      Integrable.of_bound (hK'_meas y).aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hK'_cdf u).mem_Icc y).1]
        exact ((hK'_cdf u).mem_Icc y).2)
    rw [lintegral_congr_ae hind, lintegral_indicator measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun u ↦ ((hK'_cdf u).mem_Icc y).1),
      ENNReal.toReal_ofReal (integral_nonneg fun u ↦ ((hK'_cdf u).mem_Icc y).1)]
    have hrest : unitUniformMeasure.restrict (Set.Iic u₀) =
        volume.restrict (Set.Icc (0 : ℝ) u₀) := by
      rw [unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Iic]
      congr 1; ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu₀.2⟩⟩
    rw [hrest, ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hu₀.1]
    have hcongrK : EqOn (fun u ↦ K' u y) (fun u ↦ K u y) (Set.uIcc 0 u₀) := fun u hu ↦ by
      rw [uIcc_of_le hu₀.1] at hu
      simp only [K', Set.projIcc_of_mem zero_le_one ⟨hu.1, hu.2.trans hu₀.2⟩]
    rw [intervalIntegral.integral_congr hcongrK, hK.integral_eq_of_real hu₀ y,
      C.cdf_def, C.cdf_def]
    congr 1; ext
    simp only [Set.coe_projIcc, u₀, min_comm 1 x, min_comm 1 (min x 1), min_assoc, min_self]

/-! ### 4. Canonical Bivariate Copula Measure `Copula.measure` -/

namespace Copula

/-- The canonical **bivariate copula probability measure** `C.measure` on `ℝ × ℝ`, defined as the
pushforward of `unitUniformMeasure.prod unitUniformMeasure` under
`(u, t) ↦ (u, C.condQuantile u t)`. -/
def measure (C : Copula) : Measure (ℝ × ℝ) :=
  (unitUniformMeasure.prod unitUniformMeasure).map fun p : ℝ × ℝ ↦ (p.1, C.condQuantile p.1 p.2)

/-- Definitional unfolding of `ProbabilityTheory.Copula.measure`. -/
theorem measure_def (C : Copula) :
    C.measure = (unitUniformMeasure.prod unitUniformMeasure).map
      fun p : ℝ × ℝ ↦ (p.1, C.condQuantile p.1 p.2) := (rfl)

/-- Every canonical copula measure `C.measure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureMeasure (C : Copula) : IsProbabilityMeasure C.measure := by
  rw [measure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk C.measurable_condQuantile).aemeasurable).mpr inferInstance

/-- The bivariate CDF of `C.measure` equals `C.cdf` everywhere on `ℝ × ℝ`. -/
@[simp]
theorem jointCdf_measure (C : Copula) (x y : ℝ) : jointCdf C.measure x y = C.cdf x y :=
  C.measure_def ▸ jointCdf_map_condQuantile_of_isCopulaKernel C.isCopulaKernel_condCdf x y

/-- The first marginal of `C.measure` is `unitUniformMeasure`. -/
@[simp]
theorem fst_measure (C : Copula) : C.measure.fst = unitUniformMeasure := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1, C.condQuantile p.1 p.2)) :=
    measurable_fst.prodMk C.measurable_condQuantile
  rw [Measure.fst, measure_def, Measure.map_map measurable_fst hmeas]
  exact Measure.fst_prod

/-- The second marginal of `C.measure` is `unitUniformMeasure`. -/
@[simp]
theorem snd_measure (C : Copula) : C.measure.snd = unitUniformMeasure := by
  refine Measure.ext_of_Iic C.measure.snd unitUniformMeasure fun y ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iic]
  have hfst : ∀ᵐ p ∂C.measure, p.1 ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mp ?_
    change ∀ᵐ x ∂C.measure.fst, x ∈ Set.Icc (0 : ℝ) 1
    rw [C.fst_measure]; exact ae_mem_Icc_unitUniformMeasure
  have hae : (Prod.snd ⁻¹' Set.Iic y : Set (ℝ × ℝ)) =ᵐ[C.measure] Set.Iic (1 : ℝ) ×ˢ Set.Iic y := by
    filter_upwards [hfst] with p hp; exact ⟨fun hy ↦ ⟨hp.2, hy⟩, And.right⟩
  rw [measureReal_congr hae, ← jointCdf_def, C.jointCdf_measure, C.cdf_of_one_le_left le_rfl,
    measureReal_Iic_unitUniformMeasure, Set.coe_projIcc, min_comm]

/-- `C.measure` is a coupling (`TauCeti.IsCoupling`) of `unitUniformMeasure` with itself. -/
theorem isCoupling_measure (C : Copula) :
    TauCeti.IsCoupling C.measure unitUniformMeasure unitUniformMeasure :=
  ⟨C.fst_measure, C.snd_measure⟩

/-- The first marginal of `C.measure` is atomless. -/
instance instNullSingletonClassFstMeasure (C : Copula) : NullSingletonClass C.measure.fst := by
  rw [C.fst_measure]; infer_instance

/-- The second marginal of `C.measure` is atomless. -/
instance instNullSingletonClassSndMeasure (C : Copula) : NullSingletonClass C.measure.snd := by
  rw [C.snd_measure]; infer_instance

/-- Extracting Sklar's copula from `C.measure` recovers `C`. -/
@[simp]
theorem sklarCopula_measure (C : Copula) : sklarCopula C.measure = C :=
  (eq_sklarCopula_of_jointCdf_eq C.measure fun x y ↦ by
    rw [C.jointCdf_measure, C.cdf_def, C.fst_measure, C.snd_measure,
      cdfUnit_unitUniformMeasure, cdfUnit_unitUniformMeasure]).symm

/-- The canonical map `Copula.measure : Copula → Measure (ℝ × ℝ)` is injective. -/
theorem measure_injective : Function.Injective Copula.measure := by
  intro C₁ C₂ h; ext u v
  rw [← C₁.cdf_coe, ← C₂.cdf_coe, ← C₁.jointCdf_measure, ← C₂.jointCdf_measure, h]

/-- Almost every point under `C.measure` lies in `[0, 1] × [0, 1]`. -/
theorem ae_mem_Icc_measure (C : Copula) :
    ∀ᵐ p ∂C.measure, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ p ∂C.measure, p.1 ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mp ?_
    change ∀ᵐ x ∂C.measure.fst, x ∈ Set.Icc (0 : ℝ) 1
    rw [C.fst_measure]; exact ae_mem_Icc_unitUniformMeasure
  have h2 : ∀ᵐ p ∂C.measure, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mp ?_
    change ∀ᵐ x ∂C.measure.snd, x ∈ Set.Icc (0 : ℝ) 1
    rw [C.snd_measure]; exact ae_mem_Icc_unitUniformMeasure
  exact h1.and h2

/-- A probability measure `π` on `ℝ × ℝ` equals `C.measure` iff its bivariate CDF equals `C.cdf`. -/
theorem eq_measure_iff_jointCdf {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] {C : Copula} :
    π = C.measure ↔ ∀ x y : ℝ, jointCdf π x y = C.cdf x y :=
  ⟨fun h x y ↦ h ▸ C.jointCdf_measure x y,
    fun h ↦ eq_of_jointCdf_eq fun x y ↦ (h x y).trans (C.jointCdf_measure x y).symm⟩

/-- The canonical measure of the independence copula is `unitUniformMeasure.prod
unitUniformMeasure`. -/
@[simp]
theorem measure_indep : Copula.indep.measure = unitUniformMeasure.prod unitUniformMeasure := by
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_prod, cdf_unitUniformMeasure, cdf_unitUniformMeasure, Copula.cdf_def,
    Copula.indep_apply, Set.coe_projIcc, Set.coe_projIcc, min_comm 1 x, min_comm 1 y]

/-- The canonical measure of `Copula.frechetUpper` is the diagonal pushforward
`unitUniformMeasure.map (fun u ↦ (u, u))`. -/
theorem measure_frechetUpper :
    Copula.frechetUpper.measure = unitUniformMeasure.map (fun u : ℝ ↦ (u, u)) := by
  have hmeas : Measurable (fun u : ℝ ↦ (u, u)) := measurable_id.prodMk measurable_id
  have : IsProbabilityMeasure (unitUniformMeasure.map (fun u : ℝ ↦ (u, u))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_def, map_measureReal_apply hmeas (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun u : ℝ ↦ (u, u)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic (min x y) := by
    ext u; simp [le_min_iff]
  rw [hpre, measureReal_Iic_unitUniformMeasure, Copula.cdf_def, Copula.frechetUpper_apply,
    Set.coe_projIcc, Set.coe_projIcc, min_comm 1 x, min_comm 1 y]
  grind

/-- The canonical measure of `Copula.frechetUpper` equals the monotone quantile coupling
`unitUniformMeasure.quantileCoupling unitUniformMeasure`. -/
theorem measure_frechetUpper_eq_quantileCoupling :
    Copula.frechetUpper.measure = unitUniformMeasure.quantileCoupling unitUniformMeasure := by
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_quantileCoupling, cdf_unitUniformMeasure, cdf_unitUniformMeasure, Copula.cdf_def,
    Copula.frechetUpper_apply, Set.coe_projIcc, Set.coe_projIcc, min_comm 1 x, min_comm 1 y]

/-- The canonical measure of `Copula.frechetLower` is the anti-diagonal pushforward
`unitUniformMeasure.map (fun u ↦ (u, 1 - u))`. -/
theorem measure_frechetLower :
    Copula.frechetLower.measure = unitUniformMeasure.map (fun u : ℝ ↦ (u, 1 - u)) := by
  have hmeas : Measurable (fun u : ℝ ↦ (u, 1 - u)) :=
    measurable_id.prodMk (measurable_const.sub measurable_id)
  have : IsProbabilityMeasure (unitUniformMeasure.map (fun u : ℝ ↦ (u, 1 - u))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_def, map_measureReal_apply hmeas (measurableSet_Iic.prod measurableSet_Iic),
    measureReal_def, unitUniformMeasure_def, Measure.restrict_apply
      ((measurableSet_Iic.prod measurableSet_Iic).preimage hmeas)]
  have hset : (fun u : ℝ ↦ (u, 1 - u)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc (max 0 (1 - y)) (min x 1) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, Set.mem_Icc, max_le_iff,
      le_min_iff]
    exact ⟨fun ⟨⟨hux, huy⟩, h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, hux, h1⟩,
      fun ⟨⟨h0, huy⟩, hux, h1⟩ ↦ ⟨⟨hux, by linarith⟩, h0, h1⟩⟩
  rw [hset, Real.volume_Icc, toReal_ofReal_eq_max_zero, Copula.cdf_def,
    Copula.frechetLower_apply, Set.coe_projIcc, Set.coe_projIcc, min_comm 1 x, min_comm 1 y]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total x 1 with hx1 | hx1 <;>
    rcases le_total y 0 with hy0 | hy0 <;> rcases le_total y 1 with hy1 | hy1 <;>
    grind

/-- The canonical measure of `Copula.frechetLower` equals the antithetic quantile coupling
`unitUniformMeasure.antitheticCoupling unitUniformMeasure`. -/
theorem measure_frechetLower_eq_antitheticCoupling :
    Copula.frechetLower.measure = unitUniformMeasure.antitheticCoupling unitUniformMeasure := by
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_antitheticCoupling, cdf_unitUniformMeasure, cdf_unitUniformMeasure, Copula.cdf_def,
    Copula.frechetLower_apply, Set.coe_projIcc, Set.coe_projIcc, min_comm 1 x, min_comm 1 y]

end Copula

/-! ### 5. Rüschendorf's Randomized Distributional Transform -/

/-- **Rüschendorf's randomized distributional transform** of a unit-interval CDF `F`:
`distributionalTransform F y θ = F⁻(y) + θ * (F(y) - F⁻(y))`. -/
def distributionalTransform (F : ℝ → ℝ) (y θ : ℝ) : ℝ :=
  unitCdfLeft F y + θ * (F y - unitCdfLeft F y)

/-- Definitional unfolding of `ProbabilityTheory.distributionalTransform`. -/
theorem distributionalTransform_def (F : ℝ → ℝ) (y θ : ℝ) :
    distributionalTransform F y θ = unitCdfLeft F y + θ * (F y - unitCdfLeft F y) := (rfl)

/-- For any unit-interval CDF `F` and `θ ∈ [0, 1]`, `distributionalTransform F y θ ∈ [0, 1]`. -/
theorem distributionalTransform_mem_Icc {F : ℝ → ℝ} (hF : IsUnitCdf F) (y : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    distributionalTransform F y θ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [distributionalTransform_def]
  have hle := unitCdfLeft_le_self hF y
  exact ⟨by nlinarith [(unitCdfLeft_mem_Icc hF y).1, hθ.1],
    by nlinarith [(hF.mem_Icc y).2, hθ.2]⟩

/-- For any unit-interval CDF `F`, `(y, θ) ↦ distributionalTransform F y θ` is jointly
measurable. -/
theorem measurable_distributionalTransform {F : ℝ → ℝ} (hF : IsUnitCdf F) :
    Measurable (fun p : ℝ × ℝ ↦ distributionalTransform F p.1 p.2) := by
  unfold distributionalTransform
  exact ((measurable_unitCdfLeft hF).comp measurable_fst).add
    (measurable_snd.mul ((hF.measurable.comp measurable_fst).sub
      ((measurable_unitCdfLeft hF).comp measurable_fst)))

section Ruschendorf

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma cdf_map_eq_of_measureReal_le {F : ℝ → ℝ} {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y) (y : ℝ) :
    cdf (μ.map Y) y = F y := by
  rw [cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]; exact hY_cdf y

private lemma measureReal_lt_eq_unitCdfLeft {F : ℝ → ℝ} (hF : IsUnitCdf F) {Y : Ω → ℝ}
    (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y) (y : ℝ) :
    μ.real {ω | Y ω < y} = unitCdfLeft F y := by
  let S : ℕ → Set Ω := fun n ↦ {ω | Y ω ≤ y - 1 / ((n : ℝ) + 1)}
  have hS_mono : Monotone S := fun m n hmn ω hω ↦ by
    change Y ω ≤ y - 1 / ((m : ℝ) + 1) at hω
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    change Y ω ≤ y - 1 / ((n : ℝ) + 1); linarith
  have hS_union : (⋃ n, S n) = {ω | Y ω < y} := by
    ext ω; simp only [mem_iUnion, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨n, hn⟩ ↦ hn.trans_lt (sub_lt_self y (by positivity)), fun hlt ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨n, by linarith⟩
  have hlim_m : Tendsto (fun n ↦ μ.real (S n)) atTop (𝓝 (μ.real {ω | Y ω < y})) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hS_mono; rw [hS_union] at h1
    simpa only [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
  have hlim_F : Tendsto (fun n : ℕ ↦ F (y - 1 / ((n : ℝ) + 1))) atTop (𝓝 (unitCdfLeft F y)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rw [unitCdfLeft_eq_sSup_Iio hF]
    have hne : (F '' Set.Iio y).Nonempty := ⟨F (y - 1), y - 1, sub_one_lt y, rfl⟩
    obtain ⟨_, ⟨x, hxy, rfl⟩, hxε⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hxy)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hle1 : F x ≤ F (y - 1 / ((n : ℝ) + 1)) := hF.monotone (by linarith)
    have hle2 : F (y - 1 / ((n : ℝ) + 1)) ≤ sSup (F '' Set.Iio y) := by
      rw [← unitCdfLeft_eq_sSup_Iio hF]
      exact le_unitCdfLeft_of_lt hF (sub_lt_self y (by positivity))
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle2)]; linarith
  rw [show (fun n ↦ μ.real (S n)) = fun n : ℕ ↦ F (y - 1 / ((n : ℝ) + 1)) from
    funext fun n ↦ hY_cdf _] at hlim_m
  exact tendsto_nhds_unique hlim_m hlim_F

private lemma measureReal_eq_eq_sub_unitCdfLeft {F : ℝ → ℝ} (hF : IsUnitCdf F) {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y) (y : ℝ) :
    μ.real {ω | Y ω = y} = F y - unitCdfLeft F y := by
  have hsplit : {ω | Y ω ≤ y} = {ω | Y ω < y} ∪ {ω | Y ω = y} := by
    ext ω; simp only [mem_union, Set.mem_ofPred_eq]; exact le_iff_lt_or_eq
  have hdisj : Disjoint {ω | Y ω < y} {ω | Y ω = y} :=
    disjoint_left.mpr fun _ hlt heq ↦ ne_of_lt hlt heq
  have hunion := measureReal_union (μ := μ) hdisj (measurableSet_eq_fun hY measurable_const)
  rw [← hsplit, hY_cdf y, measureReal_lt_eq_unitCdfLeft hF hY_cdf y] at hunion; linarith

private lemma measure_plateau_Y_eq_zero {F : ℝ → ℝ} {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y) (x : ℝ) :
    μ {ω | x < Y ω ∧ F x = F (Y ω)} = 0 := by
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hset : {ω | x < Y ω ∧ F x = F (Y ω)} =
      Y ⁻¹' {z : ℝ | x < z ∧ cdf (μ.map Y) x = cdf (μ.map Y) z} := by
    ext ω; simp [cdf_map_eq_of_measureReal_le hY hY_cdf]
  have hmeas : MeasurableSet {z : ℝ | x < z ∧ cdf (μ.map Y) x = cdf (μ.map Y) z} :=
    measurableSet_Ioi.inter (measurableSet_eq_fun measurable_const (monotone_cdf _).measurable)
  rw [hset, ← Measure.map_apply hY hmeas]
  exact Measure.measure_plateau_eq_zero

omit [IsProbabilityMeasure μ] in
private lemma ae_mem_Ioo_of_map_unitUniform {Θ : Ω → ℝ} (hΘ : Measurable Θ)
    (hΘ_law : μ.map Θ = unitUniformMeasure) : ∀ᵐ ω ∂μ, Θ ω ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_map_iff hΘ.aemeasurable measurableSet_Ioo).mp (hΘ_law ▸ ae_mem_Ioo_unitUniformMeasure)

private lemma ae_mem_Icc_of_isUnitCdf {F : ℝ → ℝ} (hF : IsUnitCdf F) {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y) :
    ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : μ {ω | Y ω < 0} = 0 := by
    rw [← ofReal_measureReal, measureReal_lt_eq_unitCdfLeft hF hY_cdf 0, unitCdfLeft_zero,
      ENNReal.ofReal_zero]
  have h1 : μ {ω | 1 < Y ω} = 0 := by
    have hcompl : {ω | 1 < Y ω} = {ω | Y ω ≤ 1}ᶜ := by ext ω; simp
    rw [← ofReal_measureReal, hcompl,
      probReal_compl_eq_one_sub (measurableSet_le hY measurable_const),
      hY_cdf 1, hF.eq_one_of_one_le le_rfl, sub_self, ENNReal.ofReal_zero]
  rw [ae_iff, show {ω | ¬ (Y ω ∈ Set.Icc (0 : ℝ) 1)} = {ω | Y ω < 0} ∪ {ω | 1 < Y ω} by
    ext ω; simp only [Set.mem_ofPred_eq, mem_Icc, not_and_or, not_le, mem_union]]
  exact measure_union_null h0 h1

private lemma eq_of_distributionalTransform_le {F : ℝ → ℝ} (hF : IsUnitCdf F)
    {y θ c : ℝ} (hθ : 0 < θ) (hc : c ≤ unitCdfLeft F y)
    (hT : distributionalTransform F y θ ≤ c) : F y = c := by
  rw [distributionalTransform_def] at hT
  have hle := unitCdfLeft_le_self hF y
  have hmul0 : θ * (F y - unitCdfLeft F y) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul0 with h0 | hsub
  · exact absurd h0 hθ.ne'
  · linarith

/-- **Joint CDF of `(Y, distributionalTransform F Y Θ)` (Rüschendorf comonotonicity)**:
for a random variable `Y` with unit-interval CDF `F` and an independent `unitUniformMeasure`
random variable `Θ`, `μ.real {ω | Y ω ≤ y ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v} =
min (F y) v` for all `y : ℝ` and `v ∈ [0, 1]`. -/
theorem jointCdf_map_distributionalTransform {F : ℝ → ℝ} (hF : IsUnitCdf F)
    {Y Θ : Ω → ℝ} (hY : Measurable Y) (hΘ : Measurable Θ)
    (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y)
    (hΘ_law : μ.map Θ = unitUniformMeasure) (hindep : IndepFun Y Θ μ)
    (y : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | Y ω ≤ y ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v} = min (F y) v := by
  have haeΘ : ∀ᵐ ω ∂μ, Θ ω ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_map_unitUniform hΘ hΘ_law
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [min_eq_right (hF.mem_Icc y).1]
    have hsub : {ω | Y ω ≤ y ∧ distributionalTransform F (Y ω) (Θ ω) ≤ 0} ⊆
        {ω | Θ ω ∉ Set.Ioo (0 : ℝ) 1} ∪
          ({ω | Y ω ≤ -1} ∪ {ω | -1 < Y ω ∧ F (-1) = F (Y ω)}) := by
      intro ω ⟨_, hT⟩
      by_cases hθ : Θ ω ∈ Set.Ioo (0 : ℝ) 1
      · right
        have hFY0 := eq_of_distributionalTransform_le hF hθ.1 (unitCdfLeft_mem_Icc hF (Y ω)).1 hT
        rcases le_or_gt (Y ω) (-1) with hle | hgt
        · exact Or.inl hle
        · exact Or.inr ⟨hgt, by rw [hF.eq_zero_of_lt_zero (by norm_num), hFY0]⟩
      · exact Or.inl hθ
    have hnull : μ {ω | Y ω ≤ y ∧ distributionalTransform F (Y ω) (Θ ω) ≤ 0} = 0 :=
      measure_mono_null hsub (measure_union_null (ae_iff.mp haeΘ) (measure_union_null
        (by rw [← ofReal_measureReal, hY_cdf (-1), hF.eq_zero_of_lt_zero (by norm_num),
          ENNReal.ofReal_zero])
        (measure_plateau_Y_eq_zero hY hY_cdf (-1))))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  · rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · rw [min_eq_left (hF.mem_Icc y).2]
      have hae : ({ω | Y ω ≤ y ∧ distributionalTransform F (Y ω) (Θ ω) ≤ 1} : Set Ω) =ᵐ[μ]
          {ω | Y ω ≤ y} := by
        filter_upwards [haeΘ] with ω hθ
        exact ⟨And.left, fun hy ↦
          ⟨hy, (distributionalTransform_mem_Icc hF (Y ω) ⟨hθ.1.le, hθ.2.le⟩).2⟩⟩
      rw [measureReal_congr hae, hY_cdf y]
    · let q : ℝ := unitQuantile F v
      have hT_lt : ∀ ω, Θ ω ∈ Set.Ioo (0 : ℝ) 1 → Y ω < q →
          distributionalTransform F (Y ω) (Θ ω) ≤ v := by
        intro ω hθ hlt
        have hFy : F (Y ω) < v := by
          by_contra hge; push Not at hge
          exact hlt.not_ge ((unitQuantile_le_iff_of_real hF hv0 hv.2 (Y ω)).mpr hge)
        rw [distributionalTransform_def]; nlinarith [unitCdfLeft_le_self hF (Y ω), hθ.2]
      rcases lt_or_ge y q with hyq | hqy
      · have hFyv : F y ≤ v := by
          by_contra hgt; push Not at hgt
          exact hyq.not_ge ((unitQuantile_le_iff_of_real hF hv0 hv.2 y).mpr hgt.le)
        have hae : ({ω | Y ω ≤ y ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v} : Set Ω) =ᵐ[μ]
            {ω | Y ω ≤ y} := by
          filter_upwards [haeΘ] with ω hθ
          exact ⟨And.left, fun hy ↦ ⟨hy, hT_lt ω hθ (hy.trans_lt hyq)⟩⟩
        rw [measureReal_congr hae, hY_cdf y, min_eq_left hFyv]
      · rw [min_eq_right ((unitQuantile_le_iff_of_real hF hv0 hv.2 y).mp hqy)]
        have hgt_null : μ {ω | q < Y ω ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v} = 0 := by
          have hsub : {ω | q < Y ω ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v} ⊆
              {ω | Θ ω ∉ Set.Ioo (0 : ℝ) 1} ∪ {ω | q < Y ω ∧ F q = F (Y ω)} := by
            intro ω ⟨hgt, hT⟩
            by_cases hθ : Θ ω ∈ Set.Ioo (0 : ℝ) 1
            · right
              have hvFq : v ≤ F q := le_apply_unitQuantile hF hv.2
              have hFYv := eq_of_distributionalTransform_le hF hθ.1
                (hvFq.trans (le_unitCdfLeft_of_lt hF hgt)) hT
              exact ⟨hgt, le_antisymm (hF.monotone hgt.le) (hFYv ▸ hvFq)⟩
            · exact Or.inl hθ
          exact measure_mono_null hsub
            (measure_union_null (ae_iff.mp haeΘ) (measure_plateau_Y_eq_zero hY hY_cdf q))
        have hae_notgt : ∀ᵐ ω ∂μ, ¬ (q < Y ω ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v) :=
          ae_iff.mpr (by simpa using hgt_null)
        have hdecomp : ({ω | Y ω ≤ y ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v} : Set Ω) =ᵐ[μ]
            {ω | Y ω < q} ∪ {ω | Y ω = q ∧ distributionalTransform F q (Θ ω) ≤ v} := by
          filter_upwards [haeΘ, hae_notgt] with ω hθ hnotgt
          refine ⟨fun ⟨_, hT⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases lt_trichotomy (Y ω) q with hlt | heq | hgt
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, heq ▸ hT⟩
            · exact absurd ⟨hgt, hT⟩ hnotgt
          · rcases h with hlt | ⟨heq, hT⟩
            · exact ⟨hlt.le.trans hqy, hT_lt ω hθ hlt⟩
            · exact ⟨heq.le.trans hqy, heq.symm ▸ hT⟩
        have hdisj : Disjoint {ω | Y ω < q}
            {ω | Y ω = q ∧ distributionalTransform F q (Θ ω) ≤ v} :=
          disjoint_left.mpr fun _ hlt ⟨heq, _⟩ ↦ ne_of_lt hlt heq
        have hmeas_eqT : MeasurableSet {ω | Y ω = q ∧ distributionalTransform F q (Θ ω) ≤ v} :=
          (measurableSet_eq_fun hY measurable_const).inter
            (measurableSet_le ((measurable_distributionalTransform hF).comp
              (measurable_const.prodMk hΘ)) measurable_const)
        rw [measureReal_congr hdecomp, measureReal_union hdisj hmeas_eqT,
          measureReal_lt_eq_unitCdfLeft hF hY_cdf q]
        have hLq : unitCdfLeft F q ≤ v := unitCdfLeft_unitQuantile_le hF hv.1 hv.2
        have hvFq : v ≤ F q := le_apply_unitQuantile hF hv.2
        have h_atom : μ.real {ω | Y ω = q ∧ distributionalTransform F q (Θ ω) ≤ v} =
            v - unitCdfLeft F q := by
          rcases eq_or_lt_of_le (unitCdfLeft_le_self hF q) with hjump | hjump
          · have hzero : μ.real {ω | Y ω = q} = 0 := by
              rw [measureReal_eq_eq_sub_unitCdfLeft hF hY hY_cdf q, hjump, sub_self]
            have hle : μ.real {ω | Y ω = q ∧ distributionalTransform F q (Θ ω) ≤ v} ≤
                μ.real {ω | Y ω = q} := measureReal_mono fun _ h ↦ h.1
            linarith [measureReal_nonneg (μ := μ)
              (s := {ω | Y ω = q ∧ distributionalTransform F q (Θ ω) ≤ v})]
          · let p : ℝ := (v - unitCdfLeft F q) / (F q - unitCdfLeft F q)
            have hpos : 0 < F q - unitCdfLeft F q := sub_pos.mpr hjump
            have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (sub_nonneg.mpr hLq) hpos.le,
                (div_le_one hpos).mpr (sub_le_sub_right hvFq _)⟩
            have hset_eq : {ω | Y ω = q ∧ distributionalTransform F q (Θ ω) ≤ v} =
                Y ⁻¹' {q} ∩ Θ ⁻¹' Set.Iic p := by
              ext ω
              simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
                mem_Iic, distributionalTransform_def, p, and_congr_right_iff]
              intro _; rw [le_div_iff₀ hpos]; constructor <;> intro h <;> linarith
            rw [hset_eq, measureReal_def,
              hindep.measure_inter_preimage_eq_mul {q} (Set.Iic p)
                (measurableSet_singleton q) measurableSet_Iic,
              ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
              show μ.real (Y ⁻¹' {q}) = F q - unitCdfLeft F q from
                measureReal_eq_eq_sub_unitCdfLeft hF hY hY_cdf q,
              ← map_measureReal_apply hΘ measurableSet_Iic, hΘ_law,
              measureReal_Iic_unitUniformMeasure_of_mem_Icc hp_mem]
            exact mul_div_cancel₀ _ hpos.ne'
        linarith

/-- **Uniformity of Rüschendorf's distributional transform (CDF form)**: for every `v ∈ [0, 1]`,
`μ.real {ω | distributionalTransform F (Y ω) (Θ ω) ≤ v} = v`. -/
theorem distributionalTransform_measureReal_le {F : ℝ → ℝ} (hF : IsUnitCdf F)
    {Y Θ : Ω → ℝ} (hY : Measurable Y) (hΘ : Measurable Θ)
    (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y)
    (hΘ_law : μ.map Θ = unitUniformMeasure) (hindep : IndepFun Y Θ μ)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | distributionalTransform F (Y ω) (Θ ω) ≤ v} = v := by
  have hae : ({ω | distributionalTransform F (Y ω) (Θ ω) ≤ v} : Set Ω) =ᵐ[μ]
      {ω | Y ω ≤ 1 ∧ distributionalTransform F (Y ω) (Θ ω) ≤ v} := by
    filter_upwards [ae_mem_Icc_of_isUnitCdf hF hY hY_cdf] with ω hω
    exact ⟨fun hT ↦ ⟨hω.2, hT⟩, And.right⟩
  rw [measureReal_congr hae,
    jointCdf_map_distributionalTransform hF hY hΘ hY_cdf hΘ_law hindep 1 hv,
    hF.eq_one_of_one_le le_rfl, min_eq_right hv.2]

/-- **Uniformity of Rüschendorf's distributional transform (law form)**: the pushforward of `μ`
under `ω ↦ distributionalTransform F (Y ω) (Θ ω)` is `unitUniformMeasure`. -/
theorem map_distributionalTransform_eq_unitUniformMeasure {F : ℝ → ℝ} (hF : IsUnitCdf F)
    {Y Θ : Ω → ℝ} (hY : Measurable Y) (hΘ : Measurable Θ)
    (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y)
    (hΘ_law : μ.map Θ = unitUniformMeasure) (hindep : IndepFun Y Θ μ) :
    μ.map (fun ω ↦ distributionalTransform F (Y ω) (Θ ω)) = unitUniformMeasure := by
  have hT_meas : Measurable (fun ω ↦ distributionalTransform F (Y ω) (Θ ω)) :=
    (measurable_distributionalTransform hF).comp (hY.prodMk hΘ)
  have : IsProbabilityMeasure (μ.map (fun ω ↦ distributionalTransform F (Y ω) (Θ ω))) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have haeΘ : ∀ᵐ ω ∂μ, Θ ω ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_map_unitUniform hΘ hΘ_law
  refine Measure.ext_of_Iic _ _ fun v ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply hT_meas measurableSet_Iic, measureReal_Iic_unitUniformMeasure]
  rcases lt_or_ge v 0 with hv0 | hv0
  · rw [min_eq_left (hv0.le.trans zero_le_one), max_eq_left hv0.le]
    have hae : ((fun ω ↦ distributionalTransform F (Y ω) (Θ ω)) ⁻¹' Set.Iic v : Set Ω) =ᵐ[μ] ∅ := by
      filter_upwards [haeΘ] with ω hθ
      exact ⟨fun hT ↦
        (hv0.trans_le (distributionalTransform_mem_Icc hF (Y ω) ⟨hθ.1.le, hθ.2.le⟩).1).not_ge hT,
        False.elim⟩
    rw [measureReal_congr hae, measureReal_empty]
  · rcases le_or_gt v 1 with hv1 | hv1
    · rw [min_eq_left hv1, max_eq_right hv0]
      exact distributionalTransform_measureReal_le hF hY hΘ hY_cdf hΘ_law hindep ⟨hv0, hv1⟩
    · rw [min_eq_right hv1.le, max_eq_right zero_le_one]
      have hae : ((fun ω ↦ distributionalTransform F (Y ω) (Θ ω)) ⁻¹' Set.Iic v : Set Ω) =ᵐ[μ]
          Set.univ := by
        filter_upwards [haeΘ] with ω hθ
        exact ⟨fun _ ↦ trivial, fun _ ↦
          (distributionalTransform_mem_Icc hF (Y ω) ⟨hθ.1.le, hθ.2.le⟩).2.trans hv1.le⟩
      rw [measureReal_congr hae, probReal_univ]

/-- **Almost-sure quantile recovery**: `unitQuantile F (distributionalTransform F (Y ω) (Θ ω)) =
Y ω` for `μ`-almost every `ω`. -/
theorem ae_unitQuantile_distributionalTransform_eq {F : ℝ → ℝ} (hF : IsUnitCdf F)
    {Y Θ : Ω → ℝ} (hY : Measurable Y) (hΘ : Measurable Θ)
    (hY_cdf : ∀ y : ℝ, μ.real {ω | Y ω ≤ y} = F y)
    (hΘ_law : μ.map Θ = unitUniformMeasure) :
    ∀ᵐ ω ∂μ, unitQuantile F (distributionalTransform F (Y ω) (Θ ω)) = Y ω := by
  have hae_no_plateau : ∀ᵐ ω ∂μ, ∀ r : ℚ, ¬ ((r : ℝ) < Y ω ∧ F r = F (Y ω)) :=
    ae_all_iff.mpr fun r ↦ ae_iff.mpr (by simpa using measure_plateau_Y_eq_zero hY hY_cdf r)
  filter_upwards [ae_mem_Ioo_of_map_unitUniform hΘ hΘ_law,
    ae_mem_Icc_of_isUnitCdf hF hY hY_cdf, hae_no_plateau] with ω hθ hYmem hnoplat
  let t : ℝ := distributionalTransform F (Y ω) (Θ ω)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    distributionalTransform_mem_Icc hF (Y ω) ⟨hθ.1.le, hθ.2.le⟩
  have ht_le_FY : t ≤ F (Y ω) := by
    dsimp [t, distributionalTransform]; nlinarith [unitCdfLeft_le_self hF (Y ω), hθ.2]
  refine le_antisymm ((unitQuantile_le_iff hF ht_mem.2 hYmem).mpr ht_le_FY) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  have hr_mem : (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(unitQuantile_mem_Icc hF t).1.trans hr1.le, hr2.le.trans hYmem.2⟩
  have ht_le_Fr : t ≤ F r := (unitQuantile_le_iff hF ht_mem.2 hr_mem).mp hr1.le
  exact hnoplat r ⟨hr2,
    (eq_of_distributionalTransform_le hF hθ.1 (le_unitCdfLeft_of_lt hF hr2) ht_le_Fr).symm⟩

end Ruschendorf

/-! ### 6. Non-Vacuity and Negative Witnesses -/

/-- Non-vacuity witness: `cdf unitUniformMeasure` satisfies `ProbabilityTheory.IsUnitCdf`. -/
theorem isUnitCdf_cdf_unitUniformMeasure : IsUnitCdf (cdf unitUniformMeasure) := by
  refine ⟨monotone_cdf unitUniformMeasure, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hcont : Continuous (cdf unitUniformMeasure) := by
      rw [show cdf unitUniformMeasure = fun t : ℝ ↦ max 0 (min t 1) from
        funext cdf_unitUniformMeasure]
      exact continuous_const.max (continuous_id.min continuous_const)
    exact hcont.continuousWithinAt
  · rw [cdf_unitUniformMeasure, min_eq_left (hx.le.trans zero_le_one), max_eq_left hx.le]
  · rw [cdf_unitUniformMeasure, min_eq_right hx, max_eq_right zero_le_one]

/-- Non-vacuity witness: there exists a function `F : ℝ → ℝ` satisfying `IsUnitCdf F`. -/
theorem exists_isUnitCdf : ∃ F : ℝ → ℝ, IsUnitCdf F :=
  ⟨cdf unitUniformMeasure, isUnitCdf_cdf_unitUniformMeasure⟩

/-- Non-tautology witness: there exists a monotone `[0, 1]`-valued function vanishing below `0`
and equal to `1` above `1` that fails right-continuity and hence does not satisfy `IsUnitCdf`. -/
theorem exists_not_isUnitCdf :
    ∃ F : ℝ → ℝ, Monotone F ∧ (∀ x < 0, F x = 0) ∧ (∀ x ≥ 1, F x = 1) ∧ ¬ IsUnitCdf F := by
  let F : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  refine ⟨F, fun x y hxy ↦ by dsimp [F]; split_ifs <;> linarith,
    fun x hx ↦ by simp [F, hx.not_gt],
    fun x hx ↦ by simp [F, zero_lt_one.trans_le hx], fun hF ↦ ?_⟩
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF.continuousWithinAt 0).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h1 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun x hx ↦ by simp [F, mem_Ioi.mp hx])
  have h01 : F 0 = 1 := tendsto_nhds_unique hlim h1
  simp [F] at h01

/-- Non-vacuity witness: every bivariate copula `C` admits a regular conditional CDF kernel. -/
theorem exists_isCopulaKernel (C : Copula) : ∃ K : ℝ → ℝ → ℝ, IsCopulaKernel C K :=
  ⟨C.condCdf, C.isCopulaKernel_condCdf⟩

/-- Non-tautology witness: for every bivariate copula `C`, there exists a measurable family of
unit-interval CDFs that fails the integral condition and is not a copula kernel for `C`. -/
theorem exists_not_isCopulaKernel (C : Copula) :
    ∃ K : ℝ → ℝ → ℝ, (∀ u ∈ Set.Icc (0 : ℝ) 1, IsUnitCdf (K u)) ∧
      (∀ v : ℝ, Measurable (fun u ↦ K u v)) ∧ ¬ IsCopulaKernel C K := by
  let K : ℝ → ℝ → ℝ := fun _ v ↦ if v < 0 then 0 else 1
  have hunit : IsUnitCdf (fun v : ℝ ↦ if v < 0 then 0 else 1) := by
    refine ⟨fun x y hxy ↦ by dsimp only; split_ifs <;> linarith, fun x ↦ ?_,
      fun _ hx ↦ by simp [hx], fun x hx ↦ by simp [not_lt.mpr (zero_le_one.trans hx)]⟩
    rcases lt_or_ge x 0 with hx | hx
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx)
          fun y hy ↦ by simp [mem_Iio.mp hy])).continuousWithinAt
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun y hy ↦ by simp [not_lt.mpr (hx.trans hy)]) (by simp [not_lt.mpr hx])
  refine ⟨K, fun _ _ ↦ hunit, fun _ ↦ measurable_const, fun hK ↦ ?_⟩
  have hval := hK.integral_eq_self (v := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hconst : (fun x : ℝ ↦ K x (1 / 2)) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by dsimp [K]; simp
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul] at hval
  norm_num at hval

end ProbabilityTheory
