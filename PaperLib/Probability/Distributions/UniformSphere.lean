module

public import PaperLib.MeasureTheory.Measure.Atomless
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Continuous CDFs, Interval Uniform Laws, and Archimedes' Theorem on the Unit Sphere

This module develops three tightly linked probability-distribution interfaces on top of `Mathlib`
and `TauCeti`:

1. **Continuous cumulative distribution functions and the probability integral transform**: the
   predicate class `ProbabilityTheory.HasContinuousCDF X P` asserting `AEMeasurable X P` and
   `Continuous (cdf (P.map X))`, its equivalence with `NullSingletonClass (P.map X)` under
   `[IsProbabilityMeasure P]` (`ProbabilityTheory.hasContinuousCDF_iff_nullSingletonClass`),
   almost-everywhere congruence (`ProbabilityTheory.HasContinuousCDF.congr_ae`), and the
   probability integral transform (`ProbabilityTheory.HasContinuousCDF.isUniform_cdf_comp`).
2. **Interval uniform laws, `TauCeti` bridges, affine rescalings, and moments**: exact equality
   between `TauCeti.Probability.uniformMeasure a b` and
   `ProbabilityTheory.cond volume (Set.Icc a b)` for `a < b`, the bridge
   `ProbabilityTheory.isUniform_Icc_iff_hasLaw_uniformMeasure`, atomlessness
   (`ProbabilityTheory.isAtomless_uniformMeasure`), CDF characterization
   (`ProbabilityTheory.isUniform_Icc_iff_cdf_eq`), general nonzero affine transport
   (`ProbabilityTheory.isUniform_Icc_affine`) together with the canonical rescalings between
   `U[0, 1]`, `U[-1, 1]`, and `U[-√3, √3]`, `Lᵖ` membership and power integrability, and exact
   mean, variance, second moment, and fourth moment formulas on `[-√3, √3]` and `[-1, 1]`.
3. **Archimedes' theorem on 3D Euclidean unit spheres and sharpness witnesses**: the intrinsic
   theorem that every unit-norm linear functional on the unit sphere of any 3-dimensional real inner
   product space has law `U[-1, 1]`
   (`ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three`,
   `ProbabilityTheory.isUniform_inner_uniformSphereMeasure_of_finrank_eq_three`), the coordinate
   form on `EuclideanSpace ℝ (Fin 3)` (`ProbabilityTheory.unitSphereUniformMeasure3`,
   `ProbabilityTheory.unitSphereCoordVec3`,
   `ProbabilityTheory.isUniform_dotProduct_uniformSphereMeasure3`,
   `ProbabilityTheory.isUniform_mulVec_unitSphere3`,
   `ProbabilityTheory.isUniform_mulVec_uniformSphere3_neg_sqrt_three`) with exact isotropic second
   moments and atomlessness, dimension-sharpness counterexamples in dimensions `2` and `1`, and
   positive/negative witnesses for `HasContinuousCDF`.

## Main declarations

- `ProbabilityTheory.HasContinuousCDF`, `ProbabilityTheory.hasContinuousCDF_iff`,
  `ProbabilityTheory.HasContinuousCDF.nullSingletonClass_map`,
  `ProbabilityTheory.hasContinuousCDF_iff_nullSingletonClass`,
  `ProbabilityTheory.HasContinuousCDF.congr_ae`,
  `ProbabilityTheory.HasContinuousCDF.isUniform_cdf_comp`: continuous CDF class, null-singleton
  equivalence, and probability integral transform.
- `ProbabilityTheory.uniformMeasure_eq_cond_Icc`,
  `ProbabilityTheory.isUniform_Icc_iff_hasLaw_uniformMeasure`,
  `ProbabilityTheory.isAtomless_uniformMeasure`,
  `ProbabilityTheory.isUniform_Icc_iff_cdf_eq`,
  `ProbabilityTheory.isUniform_Icc_affine`,
  `ProbabilityTheory.isUniform_Icc_neg_one_one_of_unitInterval_iff`,
  `ProbabilityTheory.isUniform_Icc_neg_sqrt_three_iff`,
  `ProbabilityTheory.isUniform_Icc_neg_sqrt_three_of_neg_one_one_iff`,
  `ProbabilityTheory.integral_eq_zero_of_Icc_neg_sqrt_three`,
  `ProbabilityTheory.variance_eq_one_of_Icc_neg_sqrt_three`,
  `ProbabilityTheory.integral_sq_eq_one_of_Icc_neg_sqrt_three`,
  `ProbabilityTheory.integral_pow_four_eq_of_Icc_neg_sqrt_three`,
  `ProbabilityTheory.integral_pow_four_eq_of_Icc_neg_one_one`: interval uniform bridges, affine
  equivalences, and exact moments.
- `ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three`,
  `ProbabilityTheory.isUniform_inner_uniformSphereMeasure_of_finrank_eq_three`,
  `ProbabilityTheory.unitSphereUniformMeasure3`, `ProbabilityTheory.unitSphereCoordVec3`,
  `ProbabilityTheory.isAtomless_unitSphereUniformMeasure3`,
  `ProbabilityTheory.isUniform_dotProduct_uniformSphereMeasure3`,
  `ProbabilityTheory.isUniform_mulVec_unitSphere3`,
  `ProbabilityTheory.isUniform_mulVec_uniformSphere3_neg_sqrt_three`: intrinsic and coordinate
  forms of Archimedes' theorem on 3D unit spheres.
- `ProbabilityTheory.integral_pow_four_inner_uniformSphereMeasure_of_finrank_eq_two`,
  `ProbabilityTheory.not_isUniform_inner_uniformSphereMeasure_of_finrank_eq_two`,
  `ProbabilityTheory.not_hasContinuousCDF_inner_uniformSphereMeasure_of_finrank_eq_one`,
  `ProbabilityTheory.hasContinuousCDF_id_uniformMeasure_zero_one`,
  `ProbabilityTheory.not_hasContinuousCDF_const_dirac_zero`: dimension sharpness for Archimedes'
  theorem and positive/negative witnesses for `HasContinuousCDF`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### 1. Continuous CDFs and the Probability Integral Transform -/

section ContinuousCDF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- A real-valued random variable `X` under a measure `P` has a continuous cumulative distribution
function if `X` is `P`-a.e. measurable and `cdf (P.map X)` is continuous on `ℝ`. -/
class HasContinuousCDF (X : Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Almost-everywhere measurability of `X` with respect to `P`. -/
  aemeasurable : AEMeasurable X P
  /-- Continuity of the pushforward cumulative distribution function `cdf (P.map X)`. -/
  continuous_cdf : Continuous (cdf (P.map X))

/-- Characterization of `ProbabilityTheory.HasContinuousCDF`. -/
@[simp, grind =]
theorem hasContinuousCDF_iff :
    HasContinuousCDF X P ↔ AEMeasurable X P ∧ Continuous (cdf (P.map X)) :=
  ⟨fun h ↦ ⟨h.aemeasurable, h.continuous_cdf⟩, fun ⟨hm, hc⟩ ↦ ⟨hm, hc⟩⟩

/-- Under a probability measure, a random variable with a continuous CDF has a law that vanishes
on every singleton (`NullSingletonClass (P.map X)`). -/
theorem HasContinuousCDF.nullSingletonClass_map [IsProbabilityMeasure P]
    (hX : HasContinuousCDF X P) : NullSingletonClass (P.map X) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff (P.map X) x).mp hX.continuous_cdf.continuousAt⟩

/-- Under a probability measure, `X` has a continuous CDF if and only if `X` is a.e. measurable
and its pushforward law `P.map X` vanishes on singletons (`NullSingletonClass (P.map X)`). -/
theorem hasContinuousCDF_iff_nullSingletonClass [IsProbabilityMeasure P] :
    HasContinuousCDF X P ↔ AEMeasurable X P ∧ NullSingletonClass (P.map X) := by
  refine ⟨fun h ↦ ⟨h.aemeasurable, h.nullSingletonClass_map⟩, fun ⟨hm, hns⟩ ↦ ⟨hm, ?_⟩⟩
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  exact Measure.continuous_cdf_of_noAtoms (P.map X)

/-- Almost-everywhere equality preserves `ProbabilityTheory.HasContinuousCDF`. -/
theorem HasContinuousCDF.congr_ae (hX : HasContinuousCDF X P) (hXY : X =ᵐ[P] Y) :
    HasContinuousCDF Y P := by
  refine ⟨hX.aemeasurable.congr hXY, ?_⟩
  rw [← Measure.map_congr hXY]
  exact hX.continuous_cdf

/-- **Probability integral transform**: if `X` has a continuous CDF under a probability measure
`P`, then `cdf (P.map X) ∘ X` is uniformly distributed on `Set.Icc 0 1`. -/
theorem HasContinuousCDF.isUniform_cdf_comp [IsProbabilityMeasure P]
    (hX : HasContinuousCDF X P) :
    pdf.IsUniform (fun ω ↦ cdf (P.map X) (X ω)) (Set.Icc (0 : ℝ) 1) P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : NullSingletonClass (P.map X) := hX.nullSingletonClass_map
  have hmeas : AEMeasurable (fun ω ↦ cdf (P.map X) (X ω)) P :=
    (monotone_cdf (P.map X)).measurable.comp_aemeasurable hX.aemeasurable
  refine ⟨hmeas, ?_⟩
  have hcomp : (fun ω ↦ cdf (P.map X) (X ω)) = cdf (P.map X) ∘ X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (monotone_cdf (P.map X)).measurable.aemeasurable hX.aemeasurable,
    Measure.cdf_map_eq_volume_restrict (P.map X)]
  rw [ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

end ContinuousCDF

/-! ### 2. Interval Uniform Laws, `TauCeti` Bridges, Affine Rescalings, and Moments -/

section IntervalUniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- `TauCeti.Probability.uniformMeasure a b` agrees with Lebesgue measure conditioned on the closed
interval `Set.Icc a b` (both equal the zero measure when `b ≤ a`). -/
theorem uniformMeasure_eq_cond_Icc (a b : ℝ) :
    TauCeti.Probability.uniformMeasure a b =
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc a b) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Mathlib's `pdf.IsUniform X (Set.Icc a b) P` is equivalent to
`HasLaw X (TauCeti.Probability.uniformMeasure a b) P`. -/
theorem isUniform_Icc_iff_hasLaw_uniformMeasure (a b : ℝ) :
    pdf.IsUniform X (Set.Icc a b) P ↔
      HasLaw X (TauCeti.Probability.uniformMeasure a b) P := by
  rw [uniformMeasure_eq_cond_Icc]
  rfl

/-- For `a < b`, `TauCeti.Probability.uniformMeasure a b` is atomless
(`MeasureTheory.IsAtomless`). -/
theorem isAtomless_uniformMeasure {a b : ℝ} (hab : a < b) :
    MeasureTheory.IsAtomless (TauCeti.Probability.uniformMeasure a b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [MeasureTheory.isAtomless_iff_nullSingletonClass]
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : ({x} : Set ℝ) ∩ Set.Ioc a b ⊆ {x} := Set.inter_subset_left
  have hzero : volume (({x} : Set ℝ) ∩ Set.Ioc a b) = 0 :=
    measure_mono_null hinter (measure_singleton x)
  rw [hzero, mul_zero]

/-- A measure admitting a `U[a, b]` random variable with `a < b` is a probability measure. -/
theorem _root_.MeasureTheory.pdf.IsUniform.isProbabilityMeasure_of_Icc {a b : ℝ}
    (hX : pdf.IsUniform X (Set.Icc a b) P) (hab : a < b) : IsProbabilityMeasure P := by
  have hpos : (volume : Measure ℝ) (Set.Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hfin : (volume : Measure ℝ) (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact hX.isProbabilityMeasure hpos hfin

/-- A `U[a, b]` random variable takes values in `Set.Icc a b` almost everywhere. -/
theorem _root_.MeasureTheory.pdf.IsUniform.ae_mem_Icc {a b : ℝ}
    (hX : pdf.IsUniform X (Set.Icc a b) P) : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b := by
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure a b) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure a b).mp hX
  have hmem : ∀ᵐ x ∂(P.map X), x ∈ Set.Icc a b := by
    rw [hlaw.map_eq]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx
  exact ae_of_ae_map hlaw.aemeasurable hmem

/-- Every `U[a, b]` random variable with `a < b` has a continuous CDF. -/
theorem _root_.MeasureTheory.pdf.IsUniform.hasContinuousCDF_of_Icc {a b : ℝ}
    (hX : pdf.IsUniform X (Set.Icc a b) P) (hab : a < b) : HasContinuousCDF X P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_of_Icc hab
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure a b) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure a b).mp hX
  have : MeasureTheory.IsAtomless (TauCeti.Probability.uniformMeasure a b) :=
    isAtomless_uniformMeasure hab
  rw [hasContinuousCDF_iff_nullSingletonClass]
  refine ⟨hlaw.aemeasurable, ?_⟩
  rw [hlaw.map_eq]
  infer_instance

/-- Under a probability measure, `X ∼ U[a, b]` (`a < b`) holds if and only if `X` is a.e.
measurable and its pushforward CDF matches the piecewise-linear `U[a, b]` CDF everywhere. -/
theorem isUniform_Icc_iff_cdf_eq [IsProbabilityMeasure P] {a b : ℝ} (hab : a < b) :
    pdf.IsUniform X (Set.Icc a b) P ↔
      AEMeasurable X P ∧
        ∀ x : ℝ, cdf (P.map X) x =
          if x ≤ a then 0 else if b ≤ x then 1 else (x - a) / (b - a) := by
  rw [isUniform_Icc_iff_hasLaw_uniformMeasure a b]
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  refine ⟨fun h ↦ ⟨h.aemeasurable, fun x ↦ ?_⟩, fun ⟨hm, hcdf⟩ ↦ ⟨hm, ?_⟩⟩
  · rw [h.map_eq, TauCeti.Probability.cdf_uniformMeasure hab x]
  · have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
    apply Measure.eq_of_cdf
    ext x
    rw [hcdf x, TauCeti.Probability.cdf_uniformMeasure hab x]

/-- Pushing `uniformMeasure a b` forward by a nonconstant affine map `x ↦ d + c * x` yields the
uniform measure on `[min (d + c * a) (d + c * b), max (d + c * a) (d + c * b)]`. -/
private lemma map_uniformMeasure_affine_general {a b c d : ℝ} (hab : a < b) (hc : c ≠ 0) :
    (TauCeti.Probability.uniformMeasure a b).map (fun x ↦ d + c * x) =
      TauCeti.Probability.uniformMeasure (min (d + c * a) (d + c * b))
        (max (d + c * a) (d + c * b)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hlt : min (d + c * a) (d + c * b) < max (d + c * a) (d + c * b) := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
      nlinarith
    · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
      nlinarith
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (min (d + c * a) (d + c * b))
        (max (d + c * a) (d + c * b))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt
  have hmeas : Measurable (fun x : ℝ ↦ d + c * x) := by fun_prop
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure a b).map (fun x ↦ d + c * x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext x
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hmin : min (d + c * a) (d + c * b) = d + c * b := min_eq_right (by nlinarith)
    have hmax : max (d + c * a) (d + c * b) = d + c * a := max_eq_left (by nlinarith)
    rw [hmin, hmax, TauCeti.Probability.cdf_map_affine_of_neg hc_neg,
      TauCeti.Probability.cdf_uniformMeasure (by nlinarith : d + c * b < d + c * a)]
    have hba : 0 < b - a := sub_pos.mpr hab
    by_cases h1 : x ≤ d + c * b
    · have hge : b ≤ (x - d) / c := (le_div_iff_of_neg hc_neg).mpr (by linarith)
      have hreal : (TauCeti.Probability.uniformMeasure a b).real (Set.Iio ((x - d) / c)) = 1 := by
        have hfull : (TauCeti.Probability.uniformMeasure a b) (Set.Iio ((x - d) / c)) = 1 := by
          have : MeasureTheory.IsAtomless (TauCeti.Probability.uniformMeasure a b) :=
            isAtomless_uniformMeasure hab
          have hmem : ∀ᵐ y ∂(TauCeti.Probability.uniformMeasure a b),
              y ∈ Set.Iio ((x - d) / c) := by
            filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure,
              (TauCeti.Probability.uniformMeasure a b).ae_ne b] with y hy hne
            exact (lt_of_le_of_ne hy.2 hne).trans_le hge
          have heq := (ae_mem_iff_measure_eq measurableSet_Iio.nullMeasurableSet).mp hmem
          exact heq.trans measure_univ
        rw [Measure.real, hfull, ENNReal.toReal_one]
      rw [ite_eq_left h1, hreal, sub_self]
    · push Not at h1
      have hlt_b : (x - d) / c < b := (div_lt_iff_of_neg hc_neg).mpr (by linarith)
      rw [ite_eq_right (not_le.mpr h1), Measure.real,
        TauCeti.Probability.uniformMeasure_Iio hab hlt_b.le]
      by_cases h2 : d + c * a ≤ x
      · have hle_a : (x - d) / c ≤ a := (div_le_iff_of_neg hc_neg).mpr (by linarith)
        have hzero : ENNReal.ofReal (((x - d) / c - a) / (b - a)) = 0 :=
          ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_a) hba.le)
        rw [ite_eq_left h2, hzero, ENNReal.toReal_zero, sub_zero]
      · push Not at h2
        have hgt_a : a < (x - d) / c := (lt_div_iff_of_neg hc_neg).mpr (by linarith)
        rw [ite_eq_right (not_le.mpr h2),
          ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hgt_a.le) hba.le)]
        have hc0 : c ≠ 0 := hc_neg.ne
        have hba0 : b - a ≠ 0 := hba.ne'
        have hca0 : d + c * a - (d + c * b) ≠ 0 := by nlinarith
        field_simp [hc0, hba0, hca0]
        ring
  · have hmin : min (d + c * a) (d + c * b) = d + c * a := min_eq_left (by nlinarith)
    have hmax : max (d + c * a) (d + c * b) = d + c * b := max_eq_right (by nlinarith)
    rw [hmin, hmax, TauCeti.Probability.cdf_map_affine_of_pos hc_pos,
      TauCeti.Probability.cdf_uniformMeasure hab,
      TauCeti.Probability.cdf_uniformMeasure (by nlinarith : d + c * a < d + c * b)]
    have hle_iff : (x - d) / c ≤ a ↔ x ≤ d + c * a := by
      rw [div_le_iff₀ hc_pos]; constructor <;> intro h <;> linarith
    have hge_iff : b ≤ (x - d) / c ↔ d + c * b ≤ x := by
      rw [le_div_iff₀ hc_pos]; constructor <;> intro h <;> linarith
    by_cases h1 : x ≤ d + c * a
    · rw [ite_eq_left (hle_iff.mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (mt hle_iff.mp h1), ite_eq_right h1]
      by_cases h2 : d + c * b ≤ x
      · rw [ite_eq_left (hge_iff.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (mt hge_iff.mp h2), ite_eq_right h2]
        have hc0 : c ≠ 0 := hc_pos.ne'
        have hba0 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
        have hcb0 : d + c * b - (d + c * a) ≠ 0 := by nlinarith
        field_simp [hc0, hba0, hcb0]
        ring

/-- Nonzero affine transport of an interval uniform law: if `X ∼ U[a, b]` with `a < b` and
`c ≠ 0`, then `c * X + d` is uniform on
`[min (c * a + d) (c * b + d), max (c * a + d) (c * b + d)]`. -/
theorem isUniform_Icc_affine {a b : ℝ} (hab : a < b) {c : ℝ} (hc : c ≠ 0) (d : ℝ)
    (hX : pdf.IsUniform X (Set.Icc a b) P) :
    pdf.IsUniform (fun ω ↦ c * X ω + d)
      (Set.Icc (min (c * a + d) (c * b + d)) (max (c * a + d) (c * b + d))) P := by
  rw [isUniform_Icc_iff_hasLaw_uniformMeasure]
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure a b) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure a b).mp hX
  have hfun : (fun ω ↦ c * X ω + d) = (fun x ↦ d + c * x) ∘ X := by
    ext ω; simp [Function.comp_apply, add_comm]
  have hmin : min (c * a + d) (c * b + d) = min (d + c * a) (d + c * b) := by
    simp only [add_comm]
  have hmax : max (c * a + d) (c * b + d) = max (d + c * a) (d + c * b) := by
    simp only [add_comm]
  rw [hfun, hmin, hmax]
  have hmap := map_uniformMeasure_affine_general (d := d) hab hc
  exact (HasLaw.mk (by fun_prop) hmap).comp hlaw

/-- Helper equivalence for positive affine rescalings of interval uniform laws. -/
private lemma isUniform_Icc_affine_pos_iff {a b c d : ℝ} (hab : a < b) (hc : 0 < c) :
    pdf.IsUniform (fun ω ↦ c * X ω + d) (Set.Icc (c * a + d) (c * b + d)) P ↔
      pdf.IsUniform X (Set.Icc a b) P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : c * a + d < c * b + d := by nlinarith
    have hinv := isUniform_Icc_affine hlt (inv_ne_zero hc.ne') (-d / c) h
    have heq_fn : (fun ω ↦ c⁻¹ * (c * X ω + d) + -d / c) = X := by
      ext ω; field_simp [hc.ne']; ring
    have heq_a : c⁻¹ * (c * a + d) + -d / c = a := by field_simp [hc.ne']; ring
    have heq_b : c⁻¹ * (c * b + d) + -d / c = b := by field_simp [hc.ne']; ring
    rw [heq_fn, heq_a, heq_b, min_eq_left hab.le, max_eq_right hab.le] at hinv
    exact hinv
  · have haff := isUniform_Icc_affine hab hc.ne' d h
    rwa [min_eq_left (by nlinarith), max_eq_right (by nlinarith)] at haff

/-- Strict inequality `-√3 < √3`. -/
theorem neg_sqrt_three_lt_sqrt_three : -Real.sqrt 3 < Real.sqrt 3 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Rescaling between `U[0, 1]` and `U[-1, 1]`: `2 * X - 1 ∼ U[-1, 1] ↔ X ∼ U[0, 1]`. -/
theorem isUniform_Icc_neg_one_one_of_unitInterval_iff :
    pdf.IsUniform (fun ω ↦ 2 * X ω - 1) (Set.Icc (-1 : ℝ) 1) P ↔
      pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P := by
  have h := isUniform_Icc_affine_pos_iff (X := X) (P := P) (a := 0) (b := 1) (c := 2) (d := -1)
    zero_lt_one two_pos
  simpa only [sub_eq_add_neg, mul_zero, zero_add, mul_one,
    show (2 : ℝ) + -1 = 1 by norm_num] using h

/-- Rescaling between `U[-1, 1]` and `U[-√3, √3]`: `√3 * X ∼ U[-√3, √3] ↔ X ∼ U[-1, 1]`. -/
theorem isUniform_Icc_neg_sqrt_three_of_neg_one_one_iff :
    pdf.IsUniform (fun ω ↦ Real.sqrt 3 * X ω) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P ↔
      pdf.IsUniform X (Set.Icc (-1 : ℝ) 1) P := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h := isUniform_Icc_affine_pos_iff (X := X) (P := P) (a := -1) (b := 1)
    (c := Real.sqrt 3) (d := 0) (by norm_num) hpos
  simpa only [add_zero, mul_neg_one, mul_one] using h

/-- Rescaling between `U[0, 1]` and `U[-√3, √3]`:
`√3 * (2 * X - 1) ∼ U[-√3, √3] ↔ X ∼ U[0, 1]`. -/
theorem isUniform_Icc_neg_sqrt_three_iff :
    pdf.IsUniform (fun ω ↦ Real.sqrt 3 * (2 * X ω - 1))
      (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P ↔
      pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P := by
  rw [isUniform_Icc_neg_sqrt_three_of_neg_one_one_iff (X := fun ω ↦ 2 * X ω - 1),
    isUniform_Icc_neg_one_one_of_unitInterval_iff]

/-- If `X ∼ U[0, 1]`, then `cdf (P.map X) (X ω) = X ω` for `P`-almost every `ω`. -/
theorem _root_.MeasureTheory.pdf.IsUniform.cdf_comp_ae_eq_self_of_Icc_zero_one
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) :
    (fun ω ↦ cdf (P.map X) (X ω)) =ᵐ[P] X := by
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mp hX
  filter_upwards [hX.ae_mem_Icc] with ω hω
  rw [hlaw.map_eq, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  by_cases h0 : X ω ≤ 0
  · have hx0 : X ω = 0 := le_antisymm h0 hω.1
    rw [ite_eq_left h0, hx0]
  · rw [ite_eq_right h0]
    by_cases h1 : 1 ≤ X ω
    · have hx1 : X ω = 1 := le_antisymm hω.2 h1
      rw [ite_eq_left h1, hx1]
    · rw [ite_eq_right h1]
      ring

/-- Every `U[a, b]` random variable (`a < b`) belongs to `Lᵖ(P)` for every `p : ℝ≥0∞`. -/
theorem _root_.MeasureTheory.pdf.IsUniform.memLp_of_Icc {a b : ℝ}
    (hX : pdf.IsUniform X (Set.Icc a b) P) (hab : a < b) (p : ℝ≥0∞) : MemLp X p P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_of_Icc hab
  exact memLp_of_bounded hX.ae_mem_Icc hX.aemeasurable.aestronglyMeasurable p

/-- Every natural power `X ^ n` of a `U[a, b]` random variable is integrable. -/
theorem _root_.MeasureTheory.pdf.IsUniform.integrable_pow_of_Icc {a b : ℝ}
    (hX : pdf.IsUniform X (Set.Icc a b) P) (n : ℕ) : Integrable (fun ω ↦ X ω ^ n) P := by
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure a b) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure a b).mp hX
  have hcont : Continuous (fun x : ℝ ↦ x ^ n) := by fun_prop
  have hint_u : Integrable (fun x : ℝ ↦ x ^ n) (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.integrable_uniformMeasure
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [← hlaw.map_eq] at hint_u
  exact (integrable_map_measure hcont.aestronglyMeasurable hlaw.aemeasurable).mp hint_u

/-- Raw power moment of `U[a, b]` (`a < b`): `∫ x, x ^ n ∂uniformMeasure a b`. -/
private lemma integral_pow_uniformMeasure {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∫ x, x ^ n ∂TauCeti.Probability.uniformMeasure a b =
      (b ^ (n + 1) - a ^ (n + 1)) / ((b - a) * (n + 1)) := by
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, integral_pow, smul_eq_mul]
  field_simp [(sub_pos.mpr hab).ne', (Nat.cast_add_one_pos n).ne']

/-- Expectation of a `U[-√3, √3]` random variable is `0`. -/
theorem integral_eq_zero_of_Icc_neg_sqrt_three
    (hX : pdf.IsUniform X (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :
    ∫ ω, X ω ∂P = 0 := by
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)).mp hX
  have hm := integral_map (f := fun x : ℝ ↦ x) hlaw.aemeasurable (by fun_prop)
  rw [hlaw.map_eq, TauCeti.Probability.integral_id_uniformMeasure neg_sqrt_three_lt_sqrt_three]
    at hm
  simpa using hm.symm

/-- Variance of a `U[-√3, √3]` random variable is `1`. -/
theorem variance_eq_one_of_Icc_neg_sqrt_three
    (hX : pdf.IsUniform X (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :
    Var[X; P] = 1 := by
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)).mp hX
  rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq,
    TauCeti.Probability.variance_id_uniformMeasure neg_sqrt_three_lt_sqrt_three.le]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Second moment of a `U[-√3, √3]` random variable is `1`. -/
theorem integral_sq_eq_one_of_Icc_neg_sqrt_three
    (hX : pdf.IsUniform X (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :
    ∫ ω, X ω ^ 2 ∂P = 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_of_Icc neg_sqrt_three_lt_sqrt_three
  have hLp : MemLp X 2 P := hX.memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2
  have hvar := variance_eq_one_of_Icc_neg_sqrt_three hX
  rw [variance_eq_sub hLp, integral_eq_zero_of_Icc_neg_sqrt_three hX] at hvar
  simpa [Pi.pow_apply] using hvar

/-- Fourth moment of a `U[-1, 1]` random variable is `1 / 5`. -/
theorem integral_pow_four_eq_of_Icc_neg_one_one
    (hX : pdf.IsUniform X (Set.Icc (-1 : ℝ) 1) P) :
    ∫ ω, X ω ^ 4 ∂P = 1 / 5 := by
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure (-1) 1) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure (-1) 1).mp hX
  have hm := integral_map (f := fun x : ℝ ↦ x ^ 4) hlaw.aemeasurable (by fun_prop)
  rw [hlaw.map_eq, integral_pow_uniformMeasure (by norm_num : (-1 : ℝ) < 1) 4] at hm
  rw [← hm]
  norm_num

/-- Fourth moment of a `U[-√3, √3]` random variable is `9 / 5`. -/
theorem integral_pow_four_eq_of_Icc_neg_sqrt_three
    (hX : pdf.IsUniform X (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :
    ∫ ω, X ω ^ 4 ∂P = 9 / 5 := by
  have hlaw : HasLaw X (TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)).mp hX
  have hm := integral_map (f := fun x : ℝ ↦ x ^ 4) hlaw.aemeasurable (by fun_prop)
  rw [hlaw.map_eq, integral_pow_uniformMeasure neg_sqrt_three_lt_sqrt_three 4] at hm
  rw [← hm]
  have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 5 = (Real.sqrt 3 ^ 2) ^ 2 * Real.sqrt 3 := by ring
      _ = 9 * Real.sqrt 3 := by rw [hsq]; ring
  have hneg5 : (-Real.sqrt 3) ^ 5 = -(9 * Real.sqrt 3) := by
    rw [Odd.neg_pow (by decide : Odd 5), hpow5]
  norm_num only [Nat.cast_ofNat]
  rw [hpow5, hneg5]
  field_simp [hpos]

end IntervalUniform

/-! ### 3. Archimedes' Theorem on 3D Euclidean Unit Spheres and Coordinate Forms -/

section ArchimedesSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Archimedes' theorem (intrinsic measure form)**: in any `3`-dimensional real inner product
space `E`, the projection `u ↦ ⟪v, u⟫` of the uniform sphere law onto any unit vector `v` is
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem map_inner_uniformSphereMeasure_of_finrank_eq_three
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
  have hd : 2 ≤ Module.finrank ℝ E := by omega
  rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd v, hdim, hv]
  have hfun : (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) =
      fun x : ℝ ↦ (-1 : ℝ) + (1 - (-1 : ℝ)) * x := by ext x; ring
  norm_num only [Nat.cast_ofNat]
  rw [TauCeti.Probability.betaMeasure_one_one, hfun]
  exact TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1)

/-- **Archimedes' theorem (intrinsic `IsUniform` form)**: in any `3`-dimensional real inner
product space `E`, the projection `u ↦ ⟪v, u⟫` of a uniform unit-sphere vector onto any unit
vector `v` is uniformly distributed on `Set.Icc (-1) 1`. -/
theorem isUniform_inner_uniformSphereMeasure_of_finrank_eq_three
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) :
    pdf.IsUniform (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) (Set.Icc (-1 : ℝ) 1)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  rw [isUniform_Icc_iff_hasLaw_uniformMeasure (-1) 1]
  exact ⟨by fun_prop, map_inner_uniformSphereMeasure_of_finrank_eq_three hdim hv⟩

/-- Canonical uniform probability measure on the unit sphere of `EuclideanSpace ℝ (Fin 3)`. -/
def unitSphereUniformMeasure3 : Measure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-- Definitional unfolding of `ProbabilityTheory.unitSphereUniformMeasure3`. -/
theorem unitSphereUniformMeasure3_def :
    unitSphereUniformMeasure3 =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := (rfl)

/-- Coordinate vector `Fin 3 → ℝ` of a point on the unit sphere in `EuclideanSpace ℝ (Fin 3)`. -/
def unitSphereCoordVec3 (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : Fin 3) : ℝ :=
  (u : EuclideanSpace ℝ (Fin 3)) s

/-- Definitional unfolding of `ProbabilityTheory.unitSphereCoordVec3`. -/
theorem unitSphereCoordVec3_def (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    unitSphereCoordVec3 u = fun s ↦ (u : EuclideanSpace ℝ (Fin 3)) s := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.unitSphereCoordVec3`. -/
@[simp, grind =]
theorem unitSphereCoordVec3_apply (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : Fin 3) :
    unitSphereCoordVec3 u s = (u : EuclideanSpace ℝ (Fin 3)) s := (rfl)

/-- `unitSphereUniformMeasure3` is a probability measure. -/
instance isProbabilityMeasure_unitSphereUniformMeasure3 :
    IsProbabilityMeasure unitSphereUniformMeasure3 := by
  rw [unitSphereUniformMeasure3_def]
  infer_instance

/-- The uniform measure on the unit sphere of any Euclidean space of dimension at least `2`
is atomless (`MeasureTheory.IsAtomless`). -/
private lemma isAtomless_uniformSphereMeasure_of_two_le (hd : 2 ≤ Module.finrank ℝ E) :
    MeasureTheory.IsAtomless (TauCeti.Probability.uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hd)
  rw [MeasureTheory.isAtomless_iff_nullSingletonClass]
  refine ⟨fun u ↦ ?_⟩
  have hsub : ({u} : Set (sphere (0 : E) 1)) ⊆
      (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫_ℝ) ⁻¹' {1} := by
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp [Set.mem_preimage, norm_eq_of_mem_sphere]
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd (u : E)
  have hmeas : Measurable (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫_ℝ) := by fun_prop
  have hle : TauCeti.Probability.uniformSphereMeasure E {u} ≤
      ((TauCeti.Probability.uniformSphereMeasure E).map
        (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫_ℝ)) {1} := by
    rw [Measure.map_apply hmeas (measurableSet_singleton 1)]
    exact measure_mono hsub
  rw [hmap, norm_eq_of_mem_sphere u] at hle
  have hpre : (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) ⁻¹' {1} = {1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro hx <;> linarith
  have hzero : (betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
      (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) {1} = 0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1), hpre,
      TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton 1), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)

/-- `unitSphereUniformMeasure3` is atomless (`MeasureTheory.IsAtomless`). -/
theorem isAtomless_unitSphereUniformMeasure3 :
    MeasureTheory.IsAtomless unitSphereUniformMeasure3 := by
  rw [unitSphereUniformMeasure3_def]
  exact isAtomless_uniformSphereMeasure_of_two_le (by simp)

/-- For any unit vector `a : Fin 3 → ℝ`, `u ↦ a ⬝ᵥ unitSphereCoordVec3 u` is `U[-1, 1]` under
`unitSphereUniformMeasure3`. -/
theorem isUniform_dotProduct_uniformSphereMeasure3 {a : Fin 3 → ℝ}
    (ha : ∑ s : Fin 3, (a s) ^ 2 = 1) :
    pdf.IsUniform (fun u ↦ a ⬝ᵥ unitSphereCoordVec3 u) (Set.Icc (-1 : ℝ) 1)
      unitSphereUniformMeasure3 := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 a
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [v, Real.norm_eq_abs, sq_abs, ha, Real.sqrt_one]
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ a ⬝ᵥ unitSphereCoordVec3 u) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    ext u
    simp only [v, dotProduct, unitSphereCoordVec3_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hfun, unitSphereUniformMeasure3_def]
  exact isUniform_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) hv

/-- Coordinate-matrix form of Archimedes' theorem: for any `A : Matrix (Fin d) (Fin 3) ℝ` whose
`i`-th row has unit Euclidean norm, the `i`-th entry of `A *ᵥ unitSphereCoordVec3 u` is
`U[-1, 1]` under `unitSphereUniformMeasure3`. -/
theorem isUniform_mulVec_unitSphere3 {d : ℕ} (A : Matrix (Fin d) (Fin 3) ℝ) (i : Fin d)
    (hi : ∑ s : Fin 3, (A i s) ^ 2 = 1) :
    pdf.IsUniform (fun u ↦ (A *ᵥ unitSphereCoordVec3 u) i) (Set.Icc (-1 : ℝ) 1)
      unitSphereUniformMeasure3 := by
  simpa only [Matrix.mulVec] using isUniform_dotProduct_uniformSphereMeasure3 hi

/-- Every coordinate of `unitSphereCoordVec3` has mean `0`. -/
theorem integral_unitSphereCoordVec3 (s : Fin 3) :
    ∫ u, unitSphereCoordVec3 u s ∂unitSphereUniformMeasure3 = 0 := by
  have hcoord : (fun u ↦ unitSphereCoordVec3 u s) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪EuclideanSpace.single s (1 : ℝ), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    ext u
    simp [EuclideanSpace.inner_single_left]
  rw [hcoord, unitSphereUniformMeasure3_def,
    integral_inner ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right]

/-- Mixed second moments of `unitSphereCoordVec3`: `E[u_s u_t] = (1 / 3) δ_{s t}`. -/
theorem integral_mul_unitSphereCoordVec3 (s t : Fin 3) :
    ∫ u, unitSphereCoordVec3 u s * unitSphereCoordVec3 u t ∂unitSphereUniformMeasure3 =
      if s = t then (1 / 3 : ℝ) else 0 := by
  have hcoord (r : Fin 3) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      unitSphereCoordVec3 u r =
        ⟪EuclideanSpace.single r (1 : ℝ), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  simp_rw [hcoord]
  rw [unitSphereUniformMeasure3_def,
    TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure]
  simp only [EuclideanSpace.inner_single_left, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    conj_trivial, one_mul, EuclideanSpace.single, PiLp.single_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · rw [ite_eq_right hst, ite_eq_right hst, zero_div]

/-- Scaled Archimedes' theorem: for any `A : Matrix (Fin d) (Fin 3) ℝ` whose `i`-th row has unit
Euclidean norm, the `i`-th entry of `A *ᵥ (√3 • unitSphereCoordVec3 u)` is `U[-√3, √3]` under
`unitSphereUniformMeasure3`. -/
theorem isUniform_mulVec_uniformSphere3_neg_sqrt_three {d : ℕ} (A : Matrix (Fin d) (Fin 3) ℝ)
    (i : Fin d) (hi : ∑ s : Fin 3, (A i s) ^ 2 = 1) :
    pdf.IsUniform (fun u ↦ (A *ᵥ (Real.sqrt 3 • unitSphereCoordVec3 u)) i)
      (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) unitSphereUniformMeasure3 := by
  have hfun : (fun u ↦ (A *ᵥ (Real.sqrt 3 • unitSphereCoordVec3 u)) i) =
      fun u ↦ Real.sqrt 3 * (A *ᵥ unitSphereCoordVec3 u) i := by
    ext u
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfun, isUniform_Icc_neg_sqrt_three_of_neg_one_one_iff]
  exact isUniform_mulVec_unitSphere3 A i hi

/-- Every coordinate of `√3 • unitSphereCoordVec3` has mean `0`. -/
theorem integral_sqrt_three_smul_unitSphereCoordVec3 (s : Fin 3) :
    ∫ u, (Real.sqrt 3 • unitSphereCoordVec3 u) s ∂unitSphereUniformMeasure3 = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_unitSphereCoordVec3,
    mul_zero]

/-- The scaled 3D unit-sphere vector `√3 • unitSphereCoordVec3` is isotropic with identity
covariance matrix: `E[(√3 u_s)(√3 u_t)] = δ_{s t}`. -/
theorem integral_mul_sqrt_three_smul_unitSphereCoordVec3 (s t : Fin 3) :
    ∫ u, (Real.sqrt 3 • unitSphereCoordVec3 u) s * (Real.sqrt 3 • unitSphereCoordVec3 u) t
      ∂unitSphereUniformMeasure3 = if s = t then 1 else 0 := by
  have hfun : (fun u ↦ (Real.sqrt 3 • unitSphereCoordVec3 u) s *
      (Real.sqrt 3 • unitSphereCoordVec3 u) t) =
      fun u ↦ 3 * (unitSphereCoordVec3 u s * unitSphereCoordVec3 u t) := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 3 * unitSphereCoordVec3 u s * (Real.sqrt 3 * unitSphereCoordVec3 u t)
        = (Real.sqrt 3 * Real.sqrt 3) * (unitSphereCoordVec3 u s * unitSphereCoordVec3 u t) := by
          ring
      _ = 3 * (unitSphereCoordVec3 u s * unitSphereCoordVec3 u t) := by rw [hsq]
  rw [hfun, integral_const_mul, integral_mul_unitSphereCoordVec3]
  split_ifs <;> norm_num

end ArchimedesSphere

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `2`, the fourth moment of a unit-vector projection of `uniformSphereMeasure E`
equals `3 / 8` (distinct from the `U[-1, 1]` fourth moment `1 / 5`). -/
theorem integral_pow_four_inner_uniformSphereMeasure_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {v : E} (hv : ‖v‖ = 1) :
    ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E =
      3 / 8 := by
  have hd : 2 ≤ Module.finrank ℝ E := by omega
  have hsq_map := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd v
  have hm := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure E)
    (φ := fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ 2)
    (f := fun y : ℝ ↦ y ^ 2) (by fun_prop) (by fun_prop)
  have hpow : (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ 4) =
      fun u : sphere (0 : E) 1 ↦ (⟪v, (u : E)⟫_ℝ ^ 2) ^ 2 := by
    ext u; ring
  rw [hpow, ← hm, hsq_map, hdim, hv]
  have hone : (fun x : ℝ ↦ (1 : ℝ) * x) = id := by ext x; simp
  norm_num only [Nat.cast_ofNat]
  rw [hone, Measure.map_id,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) (by norm_num) 2]
  simp [Finset.prod_range_succ]
  norm_num

/-- **Dimension-2 sharpness of Archimedes' theorem**: in any `2`-dimensional real inner product
space `E`, no unit-vector projection of `uniformSphereMeasure E` is `U[-1, 1]`. -/
theorem not_isUniform_inner_uniformSphereMeasure_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {v : E} (hv : ‖v‖ = 1) :
    ¬ pdf.IsUniform (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) (Set.Icc (-1 : ℝ) 1)
        (TauCeti.Probability.uniformSphereMeasure E) := by
  intro hunif
  have h1 := integral_pow_four_eq_of_Icc_neg_one_one hunif
  have h2 := integral_pow_four_inner_uniformSphereMeasure_of_finrank_eq_two hdim hv
  linarith

/-- **Dimension-1 sharpness**: in a `1`-dimensional real inner product space `E`, no unit-vector
projection of `uniformSphereMeasure E` has a continuous CDF (its law is Rademacher, with atoms
of mass `1 / 2` at `±1`). -/
theorem not_hasContinuousCDF_inner_uniformSphereMeasure_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1) (e : sphere (0 : E) 1) :
    ¬ HasContinuousCDF (fun u : sphere (0 : E) 1 ↦ ⟪(e : E), (u : E)⟫_ℝ)
        (TauCeti.Probability.uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (hdim.symm ▸ zero_lt_one)
  intro hcont
  have hns : NullSingletonClass ((TauCeti.Probability.uniformSphereMeasure E).map
      (fun u : sphere (0 : E) 1 ↦ ⟪(e : E), (u : E)⟫_ℝ)) := hcont.nullSingletonClass_map
  have hrad := TauCeti.Probability.map_inner_uniformSphereMeasure_of_finrank_eq_one hdim e
  have hzero : TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = 0 := by
    rw [← hrad]
    exact measure_singleton (1 : ℝ)
  rw [TauCeti.Probability.rademacherMeasure_singleton] at hzero
  norm_num at hzero

/-- Positive non-vacuity witness for `ProbabilityTheory.HasContinuousCDF`: the identity on `ℝ`
under `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasContinuousCDF_id_uniformMeasure_zero_one :
    HasContinuousCDF (id : ℝ → ℝ) (TauCeti.Probability.uniformMeasure 0 1) := by
  have hunif : pdf.IsUniform (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mpr HasLaw.id
  exact hunif.hasContinuousCDF_of_Icc zero_lt_one

/-- Negative non-tautology witness for `ProbabilityTheory.HasContinuousCDF`: the constant `0`
map under `Measure.dirac 0` has an atom of mass `1` at `0` and fails `HasContinuousCDF`. -/
theorem not_hasContinuousCDF_const_dirac_zero :
    ¬ HasContinuousCDF (fun _ : ℝ ↦ (0 : ℝ)) (Measure.dirac (0 : ℝ)) := by
  intro hcont
  have hns : NullSingletonClass ((Measure.dirac (0 : ℝ)).map (fun _ : ℝ ↦ (0 : ℝ))) :=
    hcont.nullSingletonClass_map
  have hzero : ((Measure.dirac (0 : ℝ)).map (fun _ : ℝ ↦ (0 : ℝ))) {(0 : ℝ)} = 0 :=
    measure_singleton (0 : ℝ)
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem (Set.mem_singleton 0)]
    at hzero
  exact one_ne_zero hzero

/-- Positive existence witness for `ProbabilityTheory.HasContinuousCDF` on the nontrivial carrier
`ℝ`. -/
theorem exists_hasContinuousCDF : ∃ (X : ℝ → ℝ) (P : Measure ℝ), HasContinuousCDF X P :=
  ⟨id, TauCeti.Probability.uniformMeasure 0 1, hasContinuousCDF_id_uniformMeasure_zero_one⟩

/-- Negative existence witness for `ProbabilityTheory.HasContinuousCDF` on the nontrivial carrier
`ℝ`. -/
theorem exists_not_hasContinuousCDF : ∃ (X : ℝ → ℝ) (P : Measure ℝ), ¬ HasContinuousCDF X P :=
  ⟨fun _ ↦ 0, Measure.dirac 0, not_hasContinuousCDF_const_dirac_zero⟩

end Witnesses

end ProbabilityTheory
