module

public import PaperLib.Analysis.RadonTransform.AbelBetaKernel
public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Unit-Disk Domain, Arcsine Weight Measure, and Sinogram Product Measure

This module defines the ambient geometric domains and finite measures for the singular value
decomposition of the planar Radon transform on the open unit disk $\mathbb{D} = B(0, 1) \subset
\mathbb{R}^2$:
1. The open unit disk `MeasureTheory.unitDiskSet` and its restricted Lebesgue measure
   `MeasureTheory.diskMeasure` ($\mathrm{vol}(\mathbb{D}) = \pi$), together with
   `MeasureTheory.volume_sphere_zero`.
2. The chord half-length weight `MeasureTheory.radonDiskWeight` ($w(s) = \sqrt{1 - s^2}$) and the
   $1$-dimensional arcsine weight measure `MeasureTheory.radonWeightMeasure1D`
   ($(1 - s^2)^{-1/2}\,ds$ on $(-1, 1)$ with total mass $\pi$).
3. The finite product sinogram measure `MeasureTheory.radonDiskMeasure` on
   $\mathbb{S}^1 \times \mathbb{R}$ with total mass $2\pi^2$.

## Main declarations

- `MeasureTheory.unitDiskSet`, `MeasureTheory.unitDiskSet_def`,
  `MeasureTheory.mem_unitDiskSet_iff`, `MeasureTheory.diskMeasure`,
  `MeasureTheory.diskMeasure_def`, `MeasureTheory.diskMeasure_univ`,
  `MeasureTheory.diskMeasure_real_univ`, `MeasureTheory.volume_sphere_zero`.
- `MeasureTheory.radonDiskWeight`, `MeasureTheory.radonDiskWeight_def`,
  `MeasureTheory.radonDiskWeight_apply`, `MeasureTheory.radonDiskWeight_nonneg`,
  `MeasureTheory.radonDiskWeight_pos_of_mem_Ioo`,
  `MeasureTheory.radonDiskWeight_eq_zero_of_one_le_abs`,
  `MeasureTheory.continuous_radonDiskWeight`.
- `MeasureTheory.radonWeightMeasure1D`, `MeasureTheory.radonWeightMeasure1D_def`,
  `MeasureTheory.radonWeightMeasure1D_univ`, `MeasureTheory.radonWeightMeasure1D_compl_Ioo`,
  `MeasureTheory.radonWeightMeasure1D_compl_Icc`, `MeasureTheory.integral_radonWeightMeasure1D`,
  `MeasureTheory.integral_radonWeightMeasure1D_eq_intervalIntegral`.
- `MeasureTheory.radonDiskMeasure`, `MeasureTheory.radonDiskMeasure_def`,
  `MeasureTheory.radonDiskMeasure_univ`, `MeasureTheory.radonDiskMeasure_compl_Ioo`,
  `MeasureTheory.radonDiskMeasure_compl_Icc`.

## References

* Andrea Aspri, Leon Frischauf, Otmar Scherzer, *Spectral Function Space Learning and Numerical
  Linear Algebra Networks for Solving Linear Inverse Problems*, arXiv:2408.10690 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal InnerProductSpace

section SpacesAndMeasures

/-- The open unit disk $B(0, 1)$ in $\mathbb{R}^2$. -/
noncomputable def unitDiskSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- Definitional unfolding of `MeasureTheory.unitDiskSet`. -/
lemma unitDiskSet_def : unitDiskSet = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Membership characterization for `MeasureTheory.unitDiskSet`. -/
@[simp, grind =]
theorem mem_unitDiskSet_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ unitDiskSet ↔ ‖x‖ < 1 := by
  rw [unitDiskSet_def, Metric.mem_ball, dist_zero_right]

/-- Lebesgue measure restricted to the open unit disk $B(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def diskMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (Metric.ball 0 1)

/-- Definitional unfolding of `MeasureTheory.diskMeasure`. -/
lemma diskMeasure_def :
    diskMeasure = volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := rfl

/-- `diskMeasure` is a finite measure on $\mathbb{R}^2$. -/
instance instIsFiniteMeasureDiskMeasure : IsFiniteMeasure diskMeasure := by
  rw [diskMeasure_def]; exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

/-- The total `diskMeasure` mass of the open unit disk is $\pi$. -/
theorem diskMeasure_univ : diskMeasure Set.univ = ENNReal.ofReal Real.pi := by
  rw [diskMeasure_def, Measure.restrict_apply_univ, EuclideanSpace.volume_ball, Fintype.card_fin]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, one_mul]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat, hgam,
    Real.sq_sqrt Real.pi_pos.le, div_one]

/-- The real-valued `diskMeasure` mass of the open unit disk is $\pi$. -/
theorem diskMeasure_real_univ : diskMeasure.real Set.univ = Real.pi := by
  rw [Measure.real_def, diskMeasure_univ, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- The unit circle $\mathbb{S}^1 \subset \mathbb{R}^2$ has planar Lebesgue measure zero. -/
theorem volume_sphere_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 :=
  Measure.addHaar_sphere volume 0 1

/-- The chord half-length weight $w(s) = \sqrt{1 - s^2}$ on $\mathbb{R}$. -/
noncomputable def radonDiskWeight (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

/-- Function-level unfolding of `MeasureTheory.radonDiskWeight`. -/
lemma radonDiskWeight_def : radonDiskWeight = fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) := rfl

/-- Pointwise evaluation of `MeasureTheory.radonDiskWeight`. -/
@[simp, grind =]
theorem radonDiskWeight_apply (s : ℝ) : radonDiskWeight s = Real.sqrt (1 - s ^ 2) := rfl

/-- `radonDiskWeight` is everywhere nonnegative. -/
theorem radonDiskWeight_nonneg (s : ℝ) : 0 ≤ radonDiskWeight s := Real.sqrt_nonneg _

/-- `radonDiskWeight s` is strictly positive for $s \in (-1, 1)$. -/
theorem radonDiskWeight_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < radonDiskWeight s := by
  rw [radonDiskWeight_apply, Real.sqrt_pos]; nlinarith [hs.1, hs.2]

/-- `radonDiskWeight s` vanishes whenever $|s| \ge 1$. -/
theorem radonDiskWeight_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) :
    radonDiskWeight s = 0 := by
  rw [radonDiskWeight_apply]; refine Real.sqrt_eq_zero_of_nonpos ?_
  have hsq : 1 ≤ |s| ^ 2 := by nlinarith
  rw [sq_abs] at hsq; linarith

/-- `radonDiskWeight` is continuous on $\mathbb{R}$. -/
theorem continuous_radonDiskWeight : Continuous radonDiskWeight := by
  rw [radonDiskWeight_def]; fun_prop

/-- The weighted $1$-dimensional Radon offset measure $(1 - s^2)^{-1/2}\,ds$ supported on
$(-1, 1)$. -/
noncomputable def radonWeightMeasure1D : Measure ℝ :=
  volume.withDensity ((Set.Ioo (-1 : ℝ) 1).indicator fun s ↦
    ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))))

/-- Definitional unfolding of `MeasureTheory.radonWeightMeasure1D`. -/
lemma radonWeightMeasure1D_def :
    radonWeightMeasure1D =
      volume.withDensity ((Set.Ioo (-1 : ℝ) 1).indicator fun s ↦
        ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) := rfl

private lemma measurable_radonWeightDensity :
    Measurable ((Set.Ioo (-1 : ℝ) 1).indicator
      fun s : ℝ ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) :=
  (ENNReal.measurable_ofReal.comp
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).indicator measurableSet_Ioo

private lemma radonWeightDensity_lt_top (s : ℝ) :
    ((Set.Ioo (-1 : ℝ) 1).indicator
      fun s : ℝ ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) s < ⊤ := by
  by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hs, ENNReal.ofReal_lt_top]

/-- Total mass of `radonWeightMeasure1D`: $\int_{-1}^1 (1 - s^2)^{-1/2}\,ds = \pi$. -/
theorem radonWeightMeasure1D_univ : radonWeightMeasure1D Set.univ = ENNReal.ofReal Real.pi := by
  rw [radonWeightMeasure1D_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Ioo]
  have heq : (fun s : ℝ ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) =
      fun s : ℝ ↦ ENNReal.ofReal (abelBetaKernel 1 s) := by ext s; simp [abelBetaKernel_apply]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_symm_abelBetaKernel zero_lt_one)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
      rw [abelBetaKernel_apply]; exact Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _),
    integral_Ioo_symm_abelBetaKernel zero_lt_one]

/-- `radonWeightMeasure1D` is a finite measure on $\mathbb{R}$. -/
instance instIsFiniteMeasureRadonWeightMeasure1D : IsFiniteMeasure radonWeightMeasure1D :=
  ⟨by rw [radonWeightMeasure1D_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `radonWeightMeasure1D` assigns measure zero to $(-1, 1)^c$. -/
theorem radonWeightMeasure1D_compl_Ioo : radonWeightMeasure1D (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
  rw [radonWeightMeasure1D_def, withDensity_apply _ measurableSet_Ioo.compl]
  exact (lintegral_eq_zero_iff measurable_radonWeightDensity).mpr
    (ae_restrict_of_forall_mem measurableSet_Ioo.compl fun s hs ↦ Set.indicator_of_notMem hs _)

/-- `radonWeightMeasure1D` assigns measure zero to $[-1, 1]^c$. -/
theorem radonWeightMeasure1D_compl_Icc : radonWeightMeasure1D (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr Set.Ioo_subset_Icc_self)
    radonWeightMeasure1D_compl_Ioo

/-- Integration against `radonWeightMeasure1D` reduces to the weighted Lebesgue set integral over
$(-1, 1)$. -/
theorem integral_radonWeightMeasure1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ s, f s ∂radonWeightMeasure1D =
      ∫ s in Set.Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) • f s := by
  rw [radonWeightMeasure1D_def,
    integral_withDensity_eq_integral_toReal_smul measurable_radonWeightDensity
      (.of_forall radonWeightDensity_lt_top), ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only
  by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem hs]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)]
  · simp [hs]

/-- Integration against `radonWeightMeasure1D` equals the weighted interval integral over
$[-1, 1]$. -/
theorem integral_radonWeightMeasure1D_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ s, f s ∂radonWeightMeasure1D =
      ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) • f s := by
  rw [integral_radonWeightMeasure1D, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)]

/-- Canonical weighted product measure $\sigma \otimes (1 - s^2)^{-1/2}\,ds$ on
$\mathbb{S}^1 \times \mathbb{R}$ for the unit-disk Radon transform. -/
noncomputable def radonDiskMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) :=
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod radonWeightMeasure1D

/-- Definitional unfolding of `MeasureTheory.radonDiskMeasure`. -/
lemma radonDiskMeasure_def :
    radonDiskMeasure =
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        radonWeightMeasure1D := rfl

/-- `radonDiskMeasure` is a finite measure on $\mathbb{S}^1 \times \mathbb{R}$. -/
instance instIsFiniteMeasureRadonDiskMeasure : IsFiniteMeasure radonDiskMeasure := by
  rw [radonDiskMeasure_def]; infer_instance

/-- Total `radonDiskMeasure` mass of $\mathbb{S}^1 \times \mathbb{R}$ is $2\pi^2$. -/
theorem radonDiskMeasure_univ :
    radonDiskMeasure Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  rw [radonDiskMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod, toSphere_volume_two_univ,
    radonWeightMeasure1D_univ, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  congr 1; ring

/-- `radonDiskMeasure` assigns measure zero to $(\mathbb{S}^1 \times (-1, 1))^c$. -/
theorem radonDiskMeasure_compl_Ioo :
    radonDiskMeasure (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
  have hcompl : (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ))ᶜ =
      Set.univ ×ˢ (Set.Ioo (-1 : ℝ) 1)ᶜ := by ext p; simp
  rw [hcompl, radonDiskMeasure_def, Measure.prod_prod, radonWeightMeasure1D_compl_Ioo, mul_zero]

/-- `radonDiskMeasure` assigns measure zero to $(\mathbb{S}^1 \times [-1, 1])^c$. -/
theorem radonDiskMeasure_compl_Icc :
    radonDiskMeasure (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null
    (Set.compl_subset_compl.mpr (Set.prod_mono Set.Subset.rfl Set.Ioo_subset_Icc_self))
    radonDiskMeasure_compl_Ioo

end SpacesAndMeasures

end MeasureTheory
