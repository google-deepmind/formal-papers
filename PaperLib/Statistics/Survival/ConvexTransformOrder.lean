module

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.MonotoneHazard
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.LogLogistic.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Distributions.Weibull.Quantile

/-!
# Convex Transform Order and Strict Jensen Inequality on Open Intervals

Van Zwet's convex transform order (`ConvexTransformLe`) on the interior support
`openSupportIoo μ = {x | 0 < cdf μ x ∧ cdf μ x < 1}`, together with automatic strict monotonicity
of both CDFs, concave inverse duality, positive-affine invariance and antisymmetry
(`SamePosAffineType`), a strict Jensen inequality on open intervals for full-support probability
measures, the Van Zwet mean-quantile inequality, the IFR equivalence against `expMeasure 1`, and
shape-monotone parametric families (Weibull, log-logistic, uniform vs. exponential).

## Main declarations

- `ProbabilityTheory.openSupportIoo`, `ProbabilityTheory.isOpen_openSupportIoo`,
  `ProbabilityTheory.convex_openSupportIoo`, `ProbabilityTheory.nonempty_openSupportIoo`,
  `ProbabilityTheory.image_cdf_openSupportIoo`, `ProbabilityTheory.quantile_mem_openSupportIoo`.
- `ProbabilityTheory.ConvexTransformLe`, `ProbabilityTheory.convexTransformLe_def`,
  `ProbabilityTheory.convexTransformLe_iff`.
- `ProbabilityTheory.strictMonoOn_cdf_of_convexTransformLe`,
  `ProbabilityTheory.strictMonoOn_cdf_right_of_convexTransformLe`,
  `ProbabilityTheory.convexTransformLe_refl`, `ProbabilityTheory.convexTransformLe_trans`,
  `ProbabilityTheory.convexTransformLe_iff_concaveOn_quantile_comp_cdf`.
- `ProbabilityTheory.convexTransformLe_of_samePosAffineType`,
  `ProbabilityTheory.ConvexTransformLe.congr_left`,
  `ProbabilityTheory.ConvexTransformLe.congr_right`,
  `ProbabilityTheory.samePosAffineType_of_exists_affine_quantile_comp_cdf`,
  `ProbabilityTheory.samePosAffineType_of_convexTransformLe_and_convexTransformLe`,
  `ProbabilityTheory.convexTransformLe_and_convexTransformLe_iff_samePosAffineType`.
- `ConvexOn.map_integral_le_of_open`, `ConvexOn.map_integral_lt_of_open`,
  `ProbabilityTheory.quantile_cdf_integral_lt_integral_of_convexTransformLe`,
  `ProbabilityTheory.cdf_integral_lt_cdf_integral_of_convexTransformLe`.
- `ProbabilityTheory.convexTransformLe_expMeasure_iff_isIFR`,
  `ProbabilityTheory.convexTransformLe_weibullMeasure`,
  `ProbabilityTheory.not_convexTransformLe_weibullMeasure_of_lt`,
  `ProbabilityTheory.not_samePosAffineType_weibullMeasure_of_lt`,
  `ProbabilityTheory.convexTransformLe_logLogisticMeasure`,
  `ProbabilityTheory.not_convexTransformLe_logLogisticMeasure_of_lt`,
  `ProbabilityTheory.not_samePosAffineType_logLogisticMeasure_of_lt`,
  `ProbabilityTheory.convexTransformLe_uniformMeasure_expMeasure`,
  `ProbabilityTheory.not_samePosAffineType_uniformMeasure_expMeasure`.

## References

* Tommaso Lando, Mohammed Es-Salih Benjrada, *A new class of tests for convex-ordered families
  based on expected order statistics*, arXiv:2501.14075 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

/-! ### Open interior support and the convex transform order -/

section OpenSupportAndDef

/-- The open interior support `{x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}` of a measure `μ` on `ℝ`. -/
def openSupportIoo (μ : Measure ℝ) : Set ℝ := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}

/-- Definitional expansion of `openSupportIoo`. -/
theorem openSupportIoo_def (μ : Measure ℝ) :
    openSupportIoo μ = {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1} := by rfl

/-- Membership characterization of `openSupportIoo μ`. -/
@[simp, grind =]
theorem mem_openSupportIoo_iff {μ : Measure ℝ} {x : ℝ} :
    x ∈ openSupportIoo μ ↔ 0 < cdf μ x ∧ cdf μ x < 1 := Iff.rfl

/-- `openSupportIoo μ` coincides with the preimage `cdf μ ⁻¹' Set.Ioo 0 1`. -/
theorem openSupportIoo_eq_preimage_Ioo (μ : Measure ℝ) :
    openSupportIoo μ = cdf μ ⁻¹' Set.Ioo 0 1 := by rfl

/-- When `cdf μ` is continuous, `openSupportIoo μ` is an open subset of `ℝ`. -/
theorem isOpen_openSupportIoo {μ : Measure ℝ} (hμ : Continuous (cdf μ)) :
    IsOpen (openSupportIoo μ) := isOpen_Ioo.preimage hμ

/-- For every Borel measure `μ` on `ℝ`, `openSupportIoo μ` is convex (order-connected). -/
theorem convex_openSupportIoo (μ : Measure ℝ) : Convex ℝ (openSupportIoo μ) :=
  Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le (monotone_cdf μ hz.1), (monotone_cdf μ hz.2).trans_lt hy.2⟩⟩

/-- For a continuous CDF, every interior quantile `μ.quantile u` (`u ∈ Ioo 0 1`) lies in
`openSupportIoo μ`. -/
theorem quantile_mem_openSupportIoo {μ : Measure ℝ} (hμ : Continuous (cdf μ)) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) : μ.quantile u ∈ openSupportIoo μ := by
  rw [mem_openSupportIoo_iff, Measure.cdf_quantile μ hμ hu.1 hu.2]; exact hu

/-- For a measure with continuous CDF, `openSupportIoo μ` is nonempty. -/
theorem nonempty_openSupportIoo {μ : Measure ℝ} (hμ : Continuous (cdf μ)) :
    (openSupportIoo μ).Nonempty :=
  ⟨μ.quantile (1 / 2), quantile_mem_openSupportIoo hμ ⟨by norm_num, by norm_num⟩⟩

/-- For a measure with continuous CDF, `cdf μ` maps `openSupportIoo μ` onto `Set.Ioo 0 1`. -/
theorem image_cdf_openSupportIoo {μ : Measure ℝ} (hμ : Continuous (cdf μ)) :
    cdf μ '' openSupportIoo μ = Set.Ioo 0 1 := by
  ext u
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx,
    fun hu ↦ ⟨μ.quantile u, quantile_mem_openSupportIoo hμ hu, Measure.cdf_quantile μ hμ hu.1 hu.2⟩⟩

/-- A probability measure with continuous CDF is concentrated a.e. on `openSupportIoo μ`. -/
theorem ae_mem_openSupportIoo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) : ∀ᵐ x ∂μ, x ∈ openSupportIoo μ := by
  let _ : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hμ.continuousAt⟩
  rw [ae_iff, show {x | x ∉ openSupportIoo μ} = cdf μ ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
    ← Measure.map_apply (monotone_cdf μ).measurable measurableSet_Ioo.compl,
    Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_apply measurableSet_Ioo.compl]
  refine measure_mono_null (t := ({0, 1} : Set ℝ)) (fun u hu ↦ ?_)
    (((Set.countable_singleton (1 : ℝ)).insert 0).measure_zero volume)
  rcases hu.2.1.eq_or_lt with rfl | h0
  · exact Or.inl rfl
  · rcases hu.2.2.eq_or_lt with rfl | h1
    · exact Or.inr rfl
    · exact absurd ⟨h0, h1⟩ hu.1

/-- If `cdf μ` is strictly increasing on `openSupportIoo μ`, then every nonempty open subinterval
`Set.Ioo a b ⊆ openSupportIoo μ` has strictly positive `μ`-measure. -/
theorem measure_Ioo_pos_of_strictMonoOn_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmono : StrictMonoOn (cdf μ) (openSupportIoo μ)) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ openSupportIoo μ) : 0 < μ (Set.Ioo a b) := by
  set a' : ℝ := (2 * a + b) / 3 with ha'_def
  set b' : ℝ := (a + 2 * b) / 3 with hb'_def
  have ha' : a' ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hb' : b' ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hab' : a' < b' := by linarith
  have hpos_real : 0 < μ.real (Set.Ioc a' b') := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub μ hab'.le]
    exact sub_pos.mpr (hmono (hsub ha') (hsub hb') hab')
  exact (ENNReal.toReal_pos_iff.mp hpos_real).1.trans_le
    (measure_mono fun _ hx ↦ ⟨ha'.1.trans hx.1, hx.2.trans_lt hb'.2⟩)

/-- Van Zwet's convex transform order `μ ≤_c ν`: convexity of `ν.quantile ∘ cdf μ` on
`openSupportIoo μ`. -/
def ConvexTransformLe (μ ν : Measure ℝ) : Prop :=
  ConvexOn ℝ (openSupportIoo μ) (fun x ↦ ν.quantile (cdf μ x))

/-- Definitional expansion of `ConvexTransformLe`. -/
theorem convexTransformLe_def {μ ν : Measure ℝ} :
    ConvexTransformLe μ ν ↔ ConvexOn ℝ (openSupportIoo μ) (fun x ↦ ν.quantile (cdf μ x)) := Iff.rfl

/-- Characterization of `ConvexTransformLe μ ν` by convexity of `ν.quantile ∘ cdf μ`. -/
@[simp, grind =]
theorem convexTransformLe_iff {μ ν : Measure ℝ} :
    ConvexTransformLe μ ν ↔ ConvexOn ℝ (openSupportIoo μ) (fun x ↦ ν.quantile (cdf μ x)) := Iff.rfl

end OpenSupportAndDef

/-! ### Strict monotonicity, preorder properties, duality, and positive-affine invariance -/

section BasicProperties

private theorem monotoneOn_quantile_comp_cdf (μ ν : Measure ℝ) :
    MonotoneOn (fun x ↦ ν.quantile (cdf μ x)) (openSupportIoo μ) :=
  fun _ hx _ hy hxy ↦ Measure.monotoneOn_quantile ν hx hy (monotone_cdf μ hxy)

/-- If `cdf μ` is continuous and strictly increasing on `openSupportIoo μ` and
`ν.quantile ∘ cdf μ` is continuous on `openSupportIoo μ`, then `cdf ν` is strictly increasing on
`openSupportIoo ν`. -/
private theorem strictMonoOn_cdf_of_continuousOn_quantile_comp_cdf {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hmono_μ : StrictMonoOn (cdf μ) (openSupportIoo μ))
    (hcont : ContinuousOn (fun x ↦ ν.quantile (cdf μ x)) (openSupportIoo μ)) :
    StrictMonoOn (cdf ν) (openSupportIoo ν) := by
  have hopen : IsOpen (openSupportIoo μ) := isOpen_openSupportIoo hμ
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  refine lt_of_le_of_ne (monotone_cdf ν hy₁₂.le) fun heq ↦ ?_
  set x : ℝ := μ.quantile (cdf ν y₁)
  have hx : x ∈ openSupportIoo μ := quantile_mem_openSupportIoo hμ hy₁
  have hcdf_x : cdf μ x = cdf ν y₁ := Measure.cdf_quantile μ hμ hy₁.1 hy₁.2
  have hcont_x : ContinuousAt (fun t ↦ ν.quantile (cdf μ t)) x :=
    hcont.continuousAt (hopen.mem_nhds hx)
  have hle_left : ν.quantile (cdf μ x) ≤ y₁ := by
    refine le_of_tendsto (hcont_x.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x))) ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hx), self_mem_nhdsWithin] with t ht htx
    exact (Measure.quantile_le_iff ν ht.1 ht.2).mpr ((hmono_μ ht hx htx).trans_eq hcdf_x).le
  have hge_right : y₂ ≤ ν.quantile (cdf μ x) := by
    refine ge_of_tendsto (hcont_x.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))) ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hx), self_mem_nhdsWithin] with t ht hxt
    have hlt : cdf ν y₂ < cdf μ t := by rw [← heq, ← hcdf_x]; exact hmono_μ hx ht hxt
    exact ((Measure.lt_quantile_iff ν ht.1 ht.2).mpr hlt).le
  linarith

/-- Under `ConvexTransformLe μ ν` for continuous CDFs, `cdf μ` is strictly increasing on
`openSupportIoo μ`. -/
theorem strictMonoOn_cdf_of_convexTransformLe {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν) :
    StrictMonoOn (cdf μ) (openSupportIoo μ) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (monotone_cdf μ hxy.le) fun heq ↦ ?_
  have hu₁ : cdf μ x / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hx.1, (half_lt_self hx.1).trans hx.2⟩
  set z : ℝ := μ.quantile (cdf μ x / 2)
  have hz : z ∈ openSupportIoo μ := quantile_mem_openSupportIoo hμ hu₁
  have hcdf_lt : cdf μ z < cdf μ x := by
    rw [Measure.cdf_quantile μ hμ hu₁.1 hu₁.2]; exact half_lt_self hx.1
  have hzx : z < x := lt_of_not_ge fun hxz ↦ (monotone_cdf μ hxz).not_gt hcdf_lt
  have hq_lt := Measure.strictMonoOn_quantile ν hν hz hx hcdf_lt
  have hslope := h.slope_mono_adjacent hz hy hzx hxy
  rw [show (ν.quantile (cdf μ y) - ν.quantile (cdf μ x)) / (y - x) = 0 by
    rw [heq, sub_self, zero_div]] at hslope
  have hle := (div_nonpos_iff.mp hslope).elim
    (fun h1 ↦ absurd (sub_pos.mpr hzx) h1.2.not_gt) (·.1)
  linarith

/-- Under `ConvexTransformLe μ ν` for continuous CDFs, `cdf ν` is strictly increasing on
`openSupportIoo ν`. -/
theorem strictMonoOn_cdf_right_of_convexTransformLe {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν) :
    StrictMonoOn (cdf ν) (openSupportIoo ν) :=
  strictMonoOn_cdf_of_continuousOn_quantile_comp_cdf hμ
    (strictMonoOn_cdf_of_convexTransformLe hμ hν h) (h.continuousOn (isOpen_openSupportIoo hμ))

/-- Under `ConvexTransformLe μ ν` for continuous CDFs, `μ.quantile` is continuous on `Ioo 0 1`. -/
theorem continuousOn_quantile_of_convexTransformLe {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν) :
    ContinuousOn μ.quantile (Set.Ioo 0 1) :=
  Measure.continuousOn_quantile μ (strictMonoOn_cdf_of_convexTransformLe hμ hν h)

/-- Under `ConvexTransformLe μ ν` for continuous CDFs, `ν.quantile` is continuous on `Ioo 0 1`. -/
theorem continuousOn_quantile_right_of_convexTransformLe {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν) :
    ContinuousOn ν.quantile (Set.Ioo 0 1) :=
  Measure.continuousOn_quantile ν (strictMonoOn_cdf_right_of_convexTransformLe hμ hν h)

/-- Under `ConvexTransformLe μ ν` for continuous CDFs, `μ.quantile (cdf μ x) = x` on
`openSupportIoo μ`. -/
theorem quantile_cdf_of_convexTransformLe {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν) {x : ℝ}
    (hx : x ∈ openSupportIoo μ) : μ.quantile (cdf μ x) = x :=
  Measure.quantile_cdf μ (strictMonoOn_cdf_of_convexTransformLe hμ hν h) hx

/-- Under `ConvexTransformLe μ ν` for continuous CDFs, `ν.quantile (cdf ν y) = y` on
`openSupportIoo ν`. -/
theorem quantile_cdf_right_of_convexTransformLe {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν) {y : ℝ}
    (hy : y ∈ openSupportIoo ν) : ν.quantile (cdf ν y) = y :=
  Measure.quantile_cdf ν (strictMonoOn_cdf_right_of_convexTransformLe hμ hν h) hy

/-- Reflexivity of `ConvexTransformLe` when `cdf μ` is strictly increasing on `openSupportIoo μ`. -/
theorem convexTransformLe_refl {μ : Measure ℝ}
    (hmono : StrictMonoOn (cdf μ) (openSupportIoo μ)) : ConvexTransformLe μ μ :=
  (convexOn_id (convex_openSupportIoo μ)).congr fun _ hx ↦ (Measure.quantile_cdf μ hmono hx).symm

/-- Transitivity of `ConvexTransformLe` across an intermediate law with continuous CDF. -/
theorem convexTransformLe_trans {μ ν ρ : Measure ℝ} (hν : Continuous (cdf ν))
    (h₁ : ConvexTransformLe μ ν) (h₂ : ConvexTransformLe ν ρ) : ConvexTransformLe μ ρ := by
  refine ⟨convex_openSupportIoo μ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ openSupportIoo μ := (convex_openSupportIoo μ) hx hy ha hb hab
  have hfx := quantile_mem_openSupportIoo hν hx
  have hfy := quantile_mem_openSupportIoo hν hy
  have hstep := (monotoneOn_quantile_comp_cdf ν ρ (quantile_mem_openSupportIoo hν hxy)
    ((convex_openSupportIoo ν) hfx hfy ha hb hab) (h₁.2 hx hy ha hb hab)).trans
    (h₂.2 hfx hfy ha hb hab)
  dsimp only at hstep ⊢
  rwa [Measure.cdf_quantile ν hν hxy.1 hxy.2, Measure.cdf_quantile ν hν hx.1 hx.2,
    Measure.cdf_quantile ν hν hy.1 hy.2] at hstep

private theorem strictMonoOn_cdf_of_concaveOn_quantile_comp_cdf {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν))
    (h : ConcaveOn ℝ (openSupportIoo ν) (fun y ↦ μ.quantile (cdf ν y))) :
    StrictMonoOn (cdf ν) (openSupportIoo ν) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  refine lt_of_le_of_ne (monotone_cdf ν hy₁₂.le) fun heq ↦ ?_
  have hu₁ : (cdf ν y₂ + 1) / 2 ∈ Set.Ioo 0 1 := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
  set z : ℝ := ν.quantile ((cdf ν y₂ + 1) / 2)
  have hz : z ∈ openSupportIoo ν := quantile_mem_openSupportIoo hν hu₁
  have hcdf_lt : cdf ν y₂ < cdf ν z := by
    rw [Measure.cdf_quantile ν hν hu₁.1 hu₁.2]; linarith [hy₂.2]
  have hy₂z : y₂ < z := lt_of_not_ge fun hzy ↦ (monotone_cdf ν hzy).not_gt hcdf_lt
  have hq_lt := Measure.strictMonoOn_quantile μ hμ hy₂ hz hcdf_lt
  have hslope := h.slope_anti_adjacent hy₁ hz hy₁₂ hy₂z
  rw [show (μ.quantile (cdf ν y₂) - μ.quantile (cdf ν y₁)) / (y₂ - y₁) = 0 by
    rw [heq, sub_self, zero_div]] at hslope
  have hle := (div_nonpos_iff.mp hslope).elim
    (fun h1 ↦ absurd (sub_pos.mpr hy₂z) h1.2.not_gt) (·.1)
  linarith

/-- Inverse concavity duality: for continuous CDFs, `ConvexTransformLe μ ν` holds if and only if
the inverse transform `y ↦ μ.quantile (cdf ν y)` is concave on `openSupportIoo ν`. -/
theorem convexTransformLe_iff_concaveOn_quantile_comp_cdf {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) :
    ConvexTransformLe μ ν ↔
      ConcaveOn ℝ (openSupportIoo ν) (fun y ↦ μ.quantile (cdf ν y)) := by
  constructor
  · intro h
    have hmono_μ := strictMonoOn_cdf_of_convexTransformLe hμ hν h
    have hmono_ν := strictMonoOn_cdf_right_of_convexTransformLe hμ hν h
    refine ⟨convex_openSupportIoo ν, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    have hx₁ := quantile_mem_openSupportIoo hμ hy₁
    have hx₂ := quantile_mem_openSupportIoo hμ hy₂
    have hcomb_x := (convex_openSupportIoo μ) hx₁ hx₂ ha hb hab
    have hconv := h.2 hx₁ hx₂ ha hb hab
    dsimp only at hconv ⊢
    rw [Measure.cdf_quantile μ hμ hy₁.1 hy₁.2, Measure.cdf_quantile μ hμ hy₂.1 hy₂.2,
      Measure.quantile_cdf ν hmono_ν hy₁, Measure.quantile_cdf ν hmono_ν hy₂] at hconv
    have hstep := monotoneOn_quantile_comp_cdf ν μ (quantile_mem_openSupportIoo hν hcomb_x)
      ((convex_openSupportIoo ν) hy₁ hy₂ ha hb hab) hconv
    dsimp only at hstep
    rwa [Measure.cdf_quantile ν hν hcomb_x.1 hcomb_x.2,
      Measure.quantile_cdf μ hmono_μ hcomb_x] at hstep
  · intro h
    have hmono_ν := strictMonoOn_cdf_of_concaveOn_quantile_comp_cdf hμ hν h
    have hmono_μ := strictMonoOn_cdf_of_continuousOn_quantile_comp_cdf hν hmono_ν
      (h.continuousOn (isOpen_openSupportIoo hν))
    refine ⟨convex_openSupportIoo μ, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hy₁ := quantile_mem_openSupportIoo hν hx₁
    have hy₂ := quantile_mem_openSupportIoo hν hx₂
    have hcomb_y := (convex_openSupportIoo ν) hy₁ hy₂ ha hb hab
    have hconc := h.2 hy₁ hy₂ ha hb hab
    dsimp only at hconc ⊢
    rw [Measure.cdf_quantile ν hν hx₁.1 hx₁.2, Measure.cdf_quantile ν hν hx₂.1 hx₂.2,
      Measure.quantile_cdf μ hmono_μ hx₁, Measure.quantile_cdf μ hmono_μ hx₂] at hconc
    have hstep := monotoneOn_quantile_comp_cdf μ ν ((convex_openSupportIoo μ) hx₁ hx₂ ha hb hab)
      (quantile_mem_openSupportIoo hμ hcomb_y) hconc
    dsimp only at hstep
    rwa [Measure.cdf_quantile μ hμ hcomb_y.1 hcomb_y.2,
      Measure.quantile_cdf ν hmono_ν hcomb_y] at hstep

private theorem strictMonoOn_cdf_of_samePosAffineType {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h : SamePosAffineType μ ν) (hmono : StrictMonoOn (cdf μ) (openSupportIoo μ)) :
    StrictMonoOn (cdf ν) (openSupportIoo ν) := by
  obtain ⟨a, ha, b, rfl⟩ := samePosAffineType_iff.mp h
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  rw [mem_openSupportIoo_iff, cdf_map_affine_of_pos ha] at hy₁ hy₂
  rw [cdf_map_affine_of_pos ha, cdf_map_affine_of_pos ha]
  exact hmono hy₁ hy₂ (div_lt_div_of_pos_right (sub_lt_sub_right hy₁₂ b) ha)

/-- Positive-affine equivalent probability measures are convex-transform ordered when `cdf ν` is
strictly increasing on `openSupportIoo ν`. -/
theorem convexTransformLe_of_samePosAffineType {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h : SamePosAffineType μ ν) (hmono : StrictMonoOn (cdf ν) (openSupportIoo ν)) :
    ConvexTransformLe μ ν := by
  let _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hmono_μ := strictMonoOn_cdf_of_samePosAffineType h.symm hmono
  obtain ⟨a, ha, b, rfl⟩ := samePosAffineType_iff.mp h
  refine ⟨convex_openSupportIoo μ, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  have hxy := (convex_openSupportIoo μ) hx hy hc hd hcd
  dsimp only
  rw [quantile_map_affine_pos ha hxy.1 hxy.2, quantile_map_affine_pos ha hx.1 hx.2,
    quantile_map_affine_pos ha hy.1 hy.2, Measure.quantile_cdf μ hmono_μ hxy,
    Measure.quantile_cdf μ hmono_μ hx, Measure.quantile_cdf μ hmono_μ hy]
  simp only [smul_eq_mul]
  have hb : b = (c + d) * b := by rw [hcd, one_mul]
  linarith

/-- Left invariance of `ConvexTransformLe` under `SamePosAffineType`. -/
theorem ConvexTransformLe.congr_left {μ μ' ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ConvexTransformLe μ ν) (hμμ' : SamePosAffineType μ μ') : ConvexTransformLe μ' ν := by
  obtain ⟨a, ha, b, rfl⟩ := samePosAffineType_iff.mp hμμ'
  refine ⟨convex_openSupportIoo _, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  rw [mem_openSupportIoo_iff, cdf_map_affine_of_pos ha] at hx hy
  have harg : (c • x + d • y - b) / a = c • ((x - b) / a) + d • ((y - b) / a) := by
    simp only [smul_eq_mul]
    calc (c * x + d * y - b) / a = (c * x + d * y - (c + d) * b) / a := by rw [hcd, one_mul]
      _ = c * ((x - b) / a) + d * ((y - b) / a) := by ring
  dsimp only
  rw [cdf_map_affine_of_pos ha, cdf_map_affine_of_pos ha, cdf_map_affine_of_pos ha, harg]
  exact h.2 hx hy hc hd hcd

/-- Right invariance of `ConvexTransformLe` under `SamePosAffineType`. -/
theorem ConvexTransformLe.congr_right {μ ν ν' : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ConvexTransformLe μ ν) (hνν' : SamePosAffineType ν ν') : ConvexTransformLe μ ν' := by
  obtain ⟨a, ha, b, rfl⟩ := samePosAffineType_iff.mp hνν'
  refine ⟨convex_openSupportIoo μ, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  have hxy := (convex_openSupportIoo μ) hx hy hc hd hcd
  dsimp only
  rw [quantile_map_affine_pos ha hxy.1 hxy.2, quantile_map_affine_pos ha hx.1 hx.2,
    quantile_map_affine_pos ha hy.1 hy.2]
  have hstep := h.2 hx hy hc hd hcd
  simp only [smul_eq_mul] at hstep ⊢
  have hmul := mul_le_mul_of_nonneg_left hstep ha.le
  have hb : b = (c + d) * b := by rw [hcd, one_mul]
  linarith

/-- Left congruence equivalence for `ConvexTransformLe` under `SamePosAffineType`. -/
theorem convexTransformLe_congr_left_iff {μ μ' ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hμμ' : SamePosAffineType μ μ') : ConvexTransformLe μ ν ↔ ConvexTransformLe μ' ν :=
  have _ : IsProbabilityMeasure μ' := hμμ'.isProbabilityMeasure
  ⟨fun h ↦ h.congr_left hμμ', fun h ↦ h.congr_left hμμ'.symm⟩

/-- Right congruence equivalence for `ConvexTransformLe` under `SamePosAffineType`. -/
theorem convexTransformLe_congr_right_iff {μ ν ν' : Measure ℝ} [IsProbabilityMeasure ν]
    (hνν' : SamePosAffineType ν ν') : ConvexTransformLe μ ν ↔ ConvexTransformLe μ ν' :=
  have _ : IsProbabilityMeasure ν' := hνν'.isProbabilityMeasure
  ⟨fun h ↦ h.congr_right hνν', fun h ↦ h.congr_right hνν'.symm⟩

/-- If `μ` and `ν` are continuous probability measures such that `ν.quantile ∘ cdf μ` is affine
on `openSupportIoo μ`, then `μ` and `ν` have the same positive-affine type. -/
theorem samePosAffineType_of_exists_affine_quantile_comp_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν))
    (haff : ∃ a b : ℝ, ∀ x ∈ openSupportIoo μ, ν.quantile (cdf μ x) = a * x + b) :
    SamePosAffineType μ ν := by
  obtain ⟨a, b, haff⟩ := haff
  have hu₁ : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hu₂ : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set x₁ : ℝ := μ.quantile (1 / 3)
  set x₂ : ℝ := μ.quantile (2 / 3)
  have hx₁₂ : x₁ < x₂ := Measure.strictMonoOn_quantile μ hμ hu₁ hu₂ (by norm_num)
  have hq₁₂ : ν.quantile (1 / 3) < ν.quantile (2 / 3) :=
    Measure.strictMonoOn_quantile ν hν hu₁ hu₂ (by norm_num)
  have haff₁ : ν.quantile (1 / 3) = a * x₁ + b :=
    Measure.cdf_quantile μ hμ hu₁.1 hu₁.2 ▸ haff x₁ (quantile_mem_openSupportIoo hμ hu₁)
  have haff₂ : ν.quantile (2 / 3) = a * x₂ + b :=
    Measure.cdf_quantile μ hμ hu₂.1 hu₂.2 ▸ haff x₂ (quantile_mem_openSupportIoo hμ hu₂)
  have ha : 0 < a := by nlinarith
  refine samePosAffineType_iff.mpr ⟨a, ha, b, Measure.eq_of_cdf _ _ ?_⟩
  have hq_eq : ∀ u : ℝ, 0 < u → u < 1 → (μ.map fun x ↦ b + a * x).quantile u = ν.quantile u := by
    intro u hu0 hu1
    rw [quantile_map_affine_pos ha hu0 hu1]
    have hval := haff (μ.quantile u) (quantile_mem_openSupportIoo hμ ⟨hu0, hu1⟩)
    rw [Measure.cdf_quantile μ hμ hu0 hu1] at hval; linarith
  ext y
  exact le_antisymm
    ((Measure.cdf_le_iff_quantile_le ν _).mpr (fun u hu0 hu1 ↦ (hq_eq u hu0 hu1).symm.le) y)
    ((Measure.cdf_le_iff_quantile_le _ ν).mpr (fun u hu0 hu1 ↦ (hq_eq u hu0 hu1).le) y)

/-- Under `ConvexTransformLe μ ν` for continuous probability laws, `SamePosAffineType μ ν` holds if
and only if `ν.quantile ∘ cdf μ` is affine on `openSupportIoo μ`. -/
theorem ConvexTransformLe.samePosAffineType_iff_exists_affine {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν) :
    SamePosAffineType μ ν ↔
      ∃ a b : ℝ, ∀ x ∈ openSupportIoo μ, ν.quantile (cdf μ x) = a * x + b := by
  refine ⟨fun haff ↦ ?_, samePosAffineType_of_exists_affine_quantile_comp_cdf hμ hν⟩
  have hmono_μ := strictMonoOn_cdf_of_convexTransformLe hμ hν h
  obtain ⟨a, ha, b, rfl⟩ := samePosAffineType_iff.mp haff
  exact ⟨a, b, fun x hx ↦ by
    rw [quantile_map_affine_pos ha hx.1 hx.2, Measure.quantile_cdf μ hmono_μ hx, add_comm]⟩

private theorem exists_affine_of_convexOn_of_concaveOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ I φ) (hconc : ConcaveOn ℝ I φ) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I)
    (hx₁₂ : x₁ < x₂) : ∃ a b : ℝ, ∀ x ∈ I, φ x = a * x + b := by
  set a : ℝ := (φ x₂ - φ x₁) / (x₂ - x₁)
  refine ⟨a, φ x₁ - a * x₁, fun x hx ↦ ?_⟩
  rcases eq_or_ne x x₁ with rfl | hne
  · ring
  · have hsub : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≠ x₁ → v ≠ x₁ → u ≤ v →
        (φ u - φ x₁) / (u - x₁) = (φ v - φ x₁) / (v - x₁) := fun u v hu hv hu1 hv1 huv ↦ by
      refine le_antisymm (hconv.secant_mono hx₁ hu hv hu1 hv1 huv) ?_
      have hneg := hconc.neg.secant_mono hx₁ hu hv hu1 hv1 huv
      simp only [Pi.neg_apply] at hneg
      linarith [show (-φ u - -φ x₁) / (u - x₁) = -((φ u - φ x₁) / (u - x₁)) by ring,
        show (-φ v - -φ x₁) / (v - x₁) = -((φ v - φ x₁) / (v - x₁)) by ring]
    have hsec : (φ x - φ x₁) / (x - x₁) = a := (le_total x x₂).elim
      (hsub x x₂ hx hx₂ hne hx₁₂.ne') (fun hge ↦ (hsub x₂ x hx₂ hx hx₁₂.ne' hne hge).symm)
    linarith [(div_eq_iff (sub_ne_zero.mpr hne)).mp hsec]

/-- Antisymmetry of `ConvexTransformLe` up to positive-affine type for continuous probability
measures: `μ ≤_c ν` and `ν ≤_c μ` together imply `SamePosAffineType μ ν`. -/
theorem samePosAffineType_of_convexTransformLe_and_convexTransformLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν))
    (h₁ : ConvexTransformLe μ ν) (h₂ : ConvexTransformLe ν μ) : SamePosAffineType μ ν := by
  have hconc := (convexTransformLe_iff_concaveOn_quantile_comp_cdf hν hμ).mp h₂
  have hu₁ : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hu₂ : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  exact samePosAffineType_of_exists_affine_quantile_comp_cdf hμ hν
    (exists_affine_of_convexOn_of_concaveOn h₁ hconc
      (quantile_mem_openSupportIoo hμ hu₁) (quantile_mem_openSupportIoo hμ hu₂)
      (Measure.strictMonoOn_quantile μ hμ hu₁ hu₂ (by norm_num)))

/-- Mutual convex-transform ordering equivalence: for continuous probability measures with
`StrictMonoOn (cdf μ) (openSupportIoo μ)`, `ConvexTransformLe μ ν ∧ ConvexTransformLe ν μ` holds
if and only if `SamePosAffineType μ ν`. -/
theorem convexTransformLe_and_convexTransformLe_iff_samePosAffineType {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν))
    (hmono : StrictMonoOn (cdf μ) (openSupportIoo μ)) :
    (ConvexTransformLe μ ν ∧ ConvexTransformLe ν μ) ↔ SamePosAffineType μ ν :=
  ⟨fun ⟨h₁, h₂⟩ ↦ samePosAffineType_of_convexTransformLe_and_convexTransformLe hμ hν h₁ h₂,
    fun h ↦ ⟨convexTransformLe_of_samePosAffineType h
      (strictMonoOn_cdf_of_samePosAffineType h hmono),
      convexTransformLe_of_samePosAffineType h.symm hmono⟩⟩

end BasicProperties

/-! ### Strict Jensen inequality on open intervals and Van Zwet mean-quantile inequality -/

section StrictJensen

private theorem not_ae_pos_of_integral_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {g : ℝ → ℝ}
    (hg : Integrable g ρ) (hpos : ∀ᵐ x ∂ρ, 0 < g x) (hzero : ∫ x, g x ∂ρ = 0) : False := by
  have hsupp : Function.support g =ᵐ[ρ] Set.univ :=
    hpos.mono fun x hx ↦ by simp [Function.mem_support, hx.ne']
  have hlt : 0 < ∫ x, g x ∂ρ :=
    (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hg).mpr <| by
      rw [measure_congr hsupp, measure_univ]; exact zero_lt_one
  linarith

private theorem integral_id_mem_of_convex {I : Set ℝ} (hI : Convex ℝ I) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρI : ∀ᵐ x ∂ρ, x ∈ I) (hid : Integrable id ρ) :
    (∫ x, x ∂ρ) ∈ I := by
  by_contra hm
  have hid' : Integrable (fun x : ℝ ↦ x) ρ := hid
  set m : ℝ := ∫ x, x ∂ρ
  obtain ⟨x₀, hx₀⟩ := hρI.exists
  rcases lt_or_gt_of_ne (fun h : x₀ = m ↦ hm (h ▸ hx₀)) with hx₀m | hmx₀
  · have hlt : ∀ x ∈ I, x < m := fun x hx ↦ lt_of_not_ge fun hmx ↦
      hm (hI.ordConnected.out hx₀ hx ⟨hx₀m.le, hmx⟩)
    refine not_ae_pos_of_integral_zero ((integrable_const m).sub hid')
      (hρI.mono fun x hx ↦ sub_pos.mpr (hlt x hx)) ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const m) hid', integral_const, probReal_univ, one_smul]
    exact sub_self m
  · have hlt : ∀ x ∈ I, m < x := fun x hx ↦ lt_of_not_ge fun hxm ↦
      hm (hI.ordConnected.out hx hx₀ ⟨hxm, hmx₀.le⟩)
    refine not_ae_pos_of_integral_zero (hid'.sub (integrable_const m))
      (hρI.mono fun x hx ↦ sub_pos.mpr (hlt x hx)) ?_
    simp only [Pi.sub_apply]
    rw [integral_sub hid' (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m

private theorem exists_supporting_slope_of_convexOn_open {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) (hI : IsOpen I) {m : ℝ} (hm : m ∈ I) :
    ∃ s : ℝ, ∀ x ∈ I, φ m + s * (x - m) ≤ φ x := by
  obtain ⟨a, b, ⟨ham, hmb⟩, habI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hm)
  set u₀ : ℝ := (a + m) / 2 with hu₀_def
  set v₀ : ℝ := (m + b) / 2 with hv₀_def
  set S : Set ℝ := {r : ℝ | ∃ u ∈ I, u < m ∧ r = (φ m - φ u) / (m - u)}
  have hSne : S.Nonempty := ⟨_, u₀, habI ⟨by linarith, by linarith⟩, by linarith, rfl⟩
  have hS_le : ∀ v ∈ I, m < v → ∀ r ∈ S, r ≤ (φ v - φ m) / (v - m) := by
    rintro v hv hmv _ ⟨u, hu, hum, rfl⟩; exact hφ.slope_mono_adjacent hu hv hum hmv
  have hSbdd : BddAbove S := ⟨_, hS_le v₀ (habI ⟨by linarith, by linarith⟩) (by linarith)⟩
  refine ⟨sSup S, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x m with hxm | rfl | hmx
  · have hmul := (div_le_iff₀ (sub_pos.mpr hxm)).mp (le_csSup hSbdd ⟨x, hx, hxm, rfl⟩); linarith
  · simp
  · have hmul := (le_div_iff₀ (sub_pos.mpr hmx)).mp (csSup_le hSne (hS_le x hx hmx)); linarith

private theorem integral_affine_centered {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hid : Integrable id ρ) (c s : ℝ) :
    ∫ x, (c + s * (x - ∫ y, y ∂ρ)) ∂ρ = c := by
  have hid' : Integrable (fun x : ℝ ↦ x) ρ := hid
  set m : ℝ := ∫ y, y ∂ρ
  have hsub : Integrable (fun x : ℝ ↦ x - m) ρ := hid'.sub (integrable_const m)
  rw [integral_add (integrable_const c) (hsub.const_mul s),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub hid' (integrable_const m), integral_const, probReal_univ, one_smul]
  simp [m]

/-- Non-strict Jensen inequality on an open convex set `I ⊆ ℝ`: for a convex function `φ : ℝ → ℝ`
on an open convex set `I` and an integrable probability measure `ρ` carried a.e. by `I` with
`Integrable φ ρ`, the expectation `∫ x, x ∂ρ` lies in `I` and `φ (∫ x, x ∂ρ) ≤ ∫ x, φ x ∂ρ`. -/
theorem _root_.ConvexOn.map_integral_le_of_open {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) (hI : IsOpen I) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρI : ∀ᵐ x ∂ρ, x ∈ I) (hid : Integrable id ρ) (hφi : Integrable φ ρ) :
    (∫ x, x ∂ρ) ∈ I ∧ φ (∫ x, x ∂ρ) ≤ ∫ x, φ x ∂ρ := by
  set m : ℝ := ∫ x, x ∂ρ
  have hm : m ∈ I := integral_id_mem_of_convex hφ.1 hρI hid
  obtain ⟨s, hs⟩ := exists_supporting_slope_of_convexOn_open hφ hI hm
  have hLi : Integrable (fun x ↦ φ m + s * (x - m)) ρ :=
    (integrable_const (φ m)).add ((hid.sub (integrable_const m)).const_mul s)
  exact ⟨hm, integral_affine_centered hid (φ m) s ▸
    integral_mono_ae hLi hφi (hρI.mono fun x hx ↦ hs x hx)⟩

/-- Strict Jensen inequality on an open convex set `I ⊆ ℝ`: under the hypotheses of
`ConvexOn.map_integral_le_of_open`, if every nonempty open subinterval `Set.Ioo a b ⊆ I` has
strictly positive `ρ`-measure and `φ` is not affine on `I`, then strictly
`φ (∫ x, x ∂ρ) < ∫ x, φ x ∂ρ`. -/
theorem _root_.ConvexOn.map_integral_lt_of_open {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) (hI : IsOpen I) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρI : ∀ᵐ x ∂ρ, x ∈ I) (hid : Integrable id ρ) (hφi : Integrable φ ρ)
    (hsupp : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ I → 0 < ρ (Set.Ioo a b))
    (hnot_aff : ¬ ∃ s c : ℝ, ∀ x ∈ I, φ x = s * x + c) :
    φ (∫ x, x ∂ρ) < ∫ x, φ x ∂ρ := by
  set m : ℝ := ∫ x, x ∂ρ
  have hm : m ∈ I := integral_id_mem_of_convex hφ.1 hρI hid
  obtain ⟨s, hs⟩ := exists_supporting_slope_of_convexOn_open hφ hI hm
  set L : ℝ → ℝ := fun x ↦ φ m + s * (x - m)
  set d : ℝ → ℝ := fun x ↦ φ x - L x
  have hLi : Integrable L ρ :=
    (integrable_const (φ m)).add ((hid.sub (integrable_const m)).const_mul s)
  have hdi : Integrable d ρ := hφi.sub hLi
  have hd_nonneg_on : ∀ x ∈ I, 0 ≤ d x := fun x hx ↦ sub_nonneg.mpr (hs x hx)
  obtain ⟨x₀, hx₀, hd₀⟩ : ∃ x₀ ∈ I, 0 < d x₀ := by
    by_contra hnone; push Not at hnone
    refine hnot_aff ⟨s, φ m - s * m, fun x hx ↦ ?_⟩
    have h0 : d x = 0 := le_antisymm (hnone x hx) (hd_nonneg_on x hx)
    dsimp only [d, L] at h0; linarith
  have hcont_d : ContinuousAt d x₀ :=
    ((hφ.continuousOn hI).continuousAt (hI.mem_nhds hx₀)).sub (by dsimp only [L]; fun_prop)
  have hnhds : {x : ℝ | d x₀ / 2 < d x} ∩ I ∈ 𝓝 x₀ :=
    Filter.inter_mem (hcont_d.eventually (Ioi_mem_nhds (half_lt_self hd₀))) (hI.mem_nhds hx₀)
  obtain ⟨a, b, ⟨hax₀, hx₀b⟩, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  have hρ_pos : 0 < ρ.real (Set.Ioo a b) :=
    ENNReal.toReal_pos (hsupp a b (hax₀.trans hx₀b) fun _ hx ↦ (hab_sub hx).2).ne'
      (measure_ne_top ρ _)
  have h1 : ρ.real (Set.Ioo a b) * (d x₀ / 2) ≤ ∫ x in Set.Ioo a b, d x ∂ρ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ρ _)) hdi.integrableOn
      measurableSet_Ioo (fun _ hx ↦ (hab_sub hx).1.le)
  have h2 : ∫ x in Set.Ioo a b, d x ∂ρ ≤ ∫ x, d x ∂ρ :=
    setIntegral_le_integral hdi (hρI.mono hd_nonneg_on)
  have h3 : ∫ x, d x ∂ρ = (∫ x, φ x ∂ρ) - φ m := by
    rw [integral_sub hφi hLi, integral_affine_centered hid (φ m) s]
  linarith [mul_pos hρ_pos (half_pos hd₀)]

/-- Probability-integral quantile transport: for probability measures `μ, ν` with
`Continuous (cdf μ)`, the map `x ↦ ν.quantile (cdf μ x)` pushes `μ` forward to `ν`. -/
theorem map_quantile_comp_cdf {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) : μ.map (fun x ↦ ν.quantile (cdf μ x)) = ν := by
  let _ : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hμ.continuousAt⟩
  change μ.map (ν.quantile ∘ cdf μ) = ν
  rw [← Measure.map_map (Measure.measurable_quantile ν) (monotone_cdf μ).measurable,
    Measure.cdf_map_eq_volume_restrict μ, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo ν]

private theorem integrable_and_integral_quantile_comp_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hνi : Integrable id ν) :
    Integrable (fun x ↦ ν.quantile (cdf μ x)) μ ∧ ∫ x, ν.quantile (cdf μ x) ∂μ = ∫ y, y ∂ν := by
  have hmeas : AEMeasurable (fun x ↦ ν.quantile (cdf μ x)) μ :=
    ((Measure.measurable_quantile ν).comp (monotone_cdf μ).measurable).aemeasurable
  have hmap : μ.map (fun x ↦ ν.quantile (cdf μ x)) = ν := map_quantile_comp_cdf hμ
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hmeas).mp (hmap.symm ▸ hνi), ?_⟩
  calc ∫ x, ν.quantile (cdf μ x) ∂μ
      = ∫ y, y ∂(μ.map fun x ↦ ν.quantile (cdf μ x)) :=
        (integral_map hmeas aestronglyMeasurable_id).symm
    _ = ∫ y, y ∂ν := by rw [hmap]

/-- Non-strict Van Zwet mean-quantile inequality: under `ConvexTransformLe μ ν` for integrable
continuous probability measures, `ν.quantile (cdf μ (∫ x, x ∂μ)) ≤ ∫ y, y ∂ν`. -/
theorem quantile_cdf_integral_le_integral_of_convexTransformLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (h : ConvexTransformLe μ ν)
    (hμi : Integrable id μ) (hνi : Integrable id ν) :
    ν.quantile (cdf μ (∫ x, x ∂μ)) ≤ ∫ y, y ∂ν := by
  obtain ⟨hφi, hint_eq⟩ := integrable_and_integral_quantile_comp_cdf hμ hνi
  exact hint_eq ▸ (h.map_integral_le_of_open (isOpen_openSupportIoo hμ)
    (ae_mem_openSupportIoo hμ) hμi hφi).2

/-- Strict Van Zwet mean-quantile inequality: under `ConvexTransformLe μ ν` for integrable
continuous probability measures not of the same positive-affine type, strictly
`ν.quantile (cdf μ (∫ x, x ∂μ)) < ∫ y, y ∂ν`. -/
theorem quantile_cdf_integral_lt_integral_of_convexTransformLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν)
    (hμi : Integrable id μ) (hνi : Integrable id ν) (hne : ¬ SamePosAffineType μ ν) :
    ν.quantile (cdf μ (∫ x, x ∂μ)) < ∫ y, y ∂ν := by
  obtain ⟨hφi, hint_eq⟩ := integrable_and_integral_quantile_comp_cdf hμ hνi
  have hmono_μ := strictMonoOn_cdf_of_convexTransformLe hμ hν h
  have hnot_aff : ¬ ∃ s c : ℝ, ∀ x ∈ openSupportIoo μ, ν.quantile (cdf μ x) = s * x + c :=
    fun haff ↦ hne (samePosAffineType_of_exists_affine_quantile_comp_cdf hμ hν haff)
  exact hint_eq ▸ h.map_integral_lt_of_open (isOpen_openSupportIoo hμ) (ae_mem_openSupportIoo hμ)
    hμi hφi (fun _ _ hab hsub ↦ measure_Ioo_pos_of_strictMonoOn_cdf hmono_μ hab hsub) hnot_aff

/-- Non-strict Van Zwet CDF-at-mean inequality: under `ConvexTransformLe μ ν` for integrable
continuous probability measures, `cdf μ (∫ x, x ∂μ) ≤ cdf ν (∫ y, y ∂ν)`. -/
theorem cdf_integral_le_cdf_integral_of_convexTransformLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν)
    (hμi : Integrable id μ) (hνi : Integrable id ν) :
    cdf μ (∫ x, x ∂μ) ≤ cdf ν (∫ y, y ∂ν) := by
  have hm := integral_id_mem_of_convex (convex_openSupportIoo μ) (ae_mem_openSupportIoo hμ) hμi
  exact Measure.cdf_quantile ν hν hm.1 hm.2 ▸
    monotone_cdf ν (quantile_cdf_integral_le_integral_of_convexTransformLe hμ h hμi hνi)

/-- Strict Van Zwet CDF-at-mean inequality: under `ConvexTransformLe μ ν` for integrable continuous
probability measures not of the same positive-affine type, strictly
`cdf μ (∫ x, x ∂μ) < cdf ν (∫ y, y ∂ν)`. -/
theorem cdf_integral_lt_cdf_integral_of_convexTransformLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Continuous (cdf μ)) (hν : Continuous (cdf ν)) (h : ConvexTransformLe μ ν)
    (hμi : Integrable id μ) (hνi : Integrable id ν) (hne : ¬ SamePosAffineType μ ν) :
    cdf μ (∫ x, x ∂μ) < cdf ν (∫ y, y ∂ν) := by
  have hm_μ := integral_id_mem_of_convex (convex_openSupportIoo μ) (ae_mem_openSupportIoo hμ) hμi
  have hm_ν := integral_id_mem_of_convex (convex_openSupportIoo ν) (ae_mem_openSupportIoo hν) hνi
  exact Measure.cdf_quantile ν hν hm_μ.1 hm_μ.2 ▸
    strictMonoOn_cdf_right_of_convexTransformLe hμ hν h (quantile_mem_openSupportIoo hν hm_μ) hm_ν
      (quantile_cdf_integral_lt_integral_of_convexTransformLe hμ hν h hμi hνi hne)

end StrictJensen

/-! ### IFR equivalence and concrete convex-ordered parametric families -/

section Families

/-- Equivalence between convex-transform dominance by `expMeasure 1` and `IsIFR`: for a continuous
probability measure `μ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`),
`ConvexTransformLe μ (expMeasure 1) ↔ IsIFR μ`. -/
theorem convexTransformLe_expMeasure_iff_isIFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) (h0 : μ (Set.Iio 0) = 0) :
    ConvexTransformLe μ (expMeasure 1) ↔ IsIFR μ := by
  let _ : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hμ.continuousAt⟩
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0
  have hq_eq : ∀ x ∈ openSupportIoo μ, (expMeasure 1).quantile (cdf μ x) = cumHazardFun μ x :=
    fun x hx ↦ by rw [quantile_expMeasure one_pos hx, div_one, cumHazardFun_def, survivalFun_def]
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  have hI_sub_D : openSupportIoo μ ⊆ D := fun t ht ↦
    ⟨le_of_not_gt fun hlt ↦ by linarith [hcdf0 ▸ monotone_cdf μ hlt.le, ht.1],
      survivalFun_pos_iff_cdf_lt_one.mpr ht.2⟩
  rw [isIFR_iff_convexOn_cumHazardFun, convexTransformLe_iff]
  refine ⟨fun hconv ↦ ?_, fun hconv ↦
    (hconv.subset hI_sub_D (convex_openSupportIoo μ)).congr fun x hx ↦ (hq_eq x hx).symm⟩
  have hconv_Λ : ConvexOn ℝ (openSupportIoo μ) (cumHazardFun μ) := hconv.congr hq_eq
  have hD_conv : Convex ℝ D := Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  set Z : Set ℝ := {t : ℝ | cdf μ t = 0}
  have hZ_bdd : BddAbove Z := by
    obtain ⟨M, hM⟩ :=
      ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (zero_lt_one' ℝ))).exists
    exact ⟨M, fun t ht ↦ le_of_not_gt fun hMt ↦ by linarith [ht ▸ monotone_cdf μ hMt.le]⟩
  set a : ℝ := sSup Z
  have ha_cdf : cdf μ a = 0 := (isClosed_singleton.preimage hμ).csSup_mem ⟨0, hcdf0⟩ hZ_bdd
  have ha_zero_le : 0 ≤ a := le_csSup hZ_bdd hcdf0
  have hle_a_zero : ∀ t ≤ a, cumHazardFun μ t = 0 := fun t hta ↦
    cumHazardFun_of_survivalFun_eq_one <| by
      rw [survivalFun_def, le_antisymm (ha_cdf ▸ monotone_cdf μ hta) (cdf_nonneg μ t), sub_zero]
  have hgt_a_mem : ∀ t ∈ D, a < t → t ∈ openSupportIoo μ := fun t ht hat ↦
    ⟨lt_of_le_of_ne (cdf_nonneg μ t) (Ne.symm fun h0' ↦ hat.not_ge (le_csSup hZ_bdd h0')),
      survivalFun_pos_iff_cdf_lt_one.mp ht.2⟩
  have hcont_a : ContinuousAt (cumHazardFun μ) a := by
    rw [show cumHazardFun μ = fun t ↦ -Real.log (survivalFun μ t) from funext (cumHazardFun_def μ)]
    exact ((continuous_survivalFun_of_noAtoms μ).continuousAt.log
      (by rw [survivalFun_def, ha_cdf, sub_zero]; norm_num)).neg
  refine convexOn_of_slope_mono_adjacent hD_conv fun {x y z} hx hz hxy hyz ↦ ?_
  have hy : y ∈ D := hD_conv.ordConnected.out hx hz ⟨hxy.le, hyz.le⟩
  by_cases hya : y ≤ a
  · rw [hle_a_zero x (hxy.le.trans hya), hle_a_zero y hya, sub_self, zero_div, sub_zero]
    exact div_nonneg (cumHazardFun_nonneg μ z) (sub_pos.mpr hyz).le
  · push Not at hya
    have hzI : z ∈ openSupportIoo μ := hgt_a_mem z hz (hya.trans hyz)
    by_cases hxa : a < x
    · exact hconv_Λ.slope_mono_adjacent (hgt_a_mem x hx hxa) hzI hxy hyz
    · push Not at hxa
      have hlim_slope :
          (cumHazardFun μ y - cumHazardFun μ a) / (y - a) ≤
            (cumHazardFun μ z - cumHazardFun μ y) / (z - y) := by
        have htend : Tendsto (fun t ↦ (cumHazardFun μ y - cumHazardFun μ t) / (y - t))
            (𝓝[>] a) (𝓝 ((cumHazardFun μ y - cumHazardFun μ a) / (y - a))) :=
          (tendsto_const_nhds.sub (hcont_a.tendsto.mono_left nhdsWithin_le_nhds)).div
            (tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))
            (sub_pos.mpr hya).ne'
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT hya] with t ht
        exact hconv_Λ.slope_mono_adjacent
          (hgt_a_mem t ⟨ha_zero_le.trans ht.1.le,
            hy.2.trans_le (antitone_survivalFun μ ht.2.le)⟩ ht.1) hzI ht.2 hyz
      rw [hle_a_zero a le_rfl, sub_zero] at hlim_slope
      rw [hle_a_zero x hxa, sub_zero]
      exact (div_le_div_of_nonneg_left (cumHazardFun_nonneg μ y) (sub_pos.mpr hya)
        (by linarith)).trans hlim_slope

private theorem convexTransformLe_of_rpow_Ioi {μ ν : Measure ℝ} {c p : ℝ}
    (hsupp : openSupportIoo μ = Set.Ioi 0) (hc : 0 < c) (hp : 1 ≤ p)
    (heq : ∀ x > 0, ν.quantile (cdf μ x) = c * x ^ p) : ConvexTransformLe μ ν := by
  rw [convexTransformLe_iff, hsupp]
  exact (((convexOn_rpow hp).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).smul hc.le).congr
    fun x hx ↦ (heq x hx).symm

private theorem not_convexTransformLe_of_rpow_Ioi {μ ν : Measure ℝ} {c p : ℝ}
    (hsupp : openSupportIoo μ = Set.Ioi 0) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    (heq : ∀ x > 0, ν.quantile (cdf μ x) = c * x ^ p) : ¬ ConvexTransformLe μ ν := by
  intro hconv
  rw [convexTransformLe_iff, hsupp] at hconv
  have hpow := hconv.congr fun x hx ↦ heq x hx
  have hcv := hpow.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsc := (Real.strictConcaveOn_rpow hp0 hp1).2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ≠ 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcv hsc; nlinarith

/-- The interior support of `weibullMeasure a b` (`0 < a`, `0 < b`) is `Set.Ioi 0`. -/
@[simp]
theorem openSupportIoo_weibullMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    openSupportIoo (weibullMeasure a b) = Set.Ioi 0 := by
  ext x
  rw [mem_openSupportIoo_iff, Set.mem_Ioi, cdf_weibullMeasure_eq ha hb]
  by_cases hx : x ≤ 0
  · simp [hx]
  · have hxpos : 0 < x := lt_of_not_ge hx
    rw [ite_eq_right hx]
    have h1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos (div_pos hxpos hb) a))
    exact ⟨fun _ ↦ hxpos, fun _ ↦ ⟨by linarith, by linarith [Real.exp_pos (-(x / b) ^ a)]⟩⟩

private theorem quantile_weibull_comp_cdf_weibull {a a' b b' x : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b') (hx : 0 < x) :
    (weibullMeasure a' b').quantile (cdf (weibullMeasure a b) x) =
      (b' / b ^ (a / a')) * x ^ (a / a') := by
  have hxmem : x ∈ openSupportIoo (weibullMeasure a b) := by
    rw [openSupportIoo_weibullMeasure ha hb]; exact hx
  rw [quantile_weibullMeasure ha' hb' hxmem, cdf_weibullMeasure_eq ha hb, ite_eq_right hx.not_ge,
    sub_sub_cancel, Real.log_exp, neg_neg, ← Real.rpow_mul (div_pos hx hb).le, mul_one_div,
    Real.div_rpow hx.le hb.le]
  ring

/-- Weibull shape monotonicity in the convex transform order: for `0 < a' ≤ a` and `0 < b, b'`,
`ConvexTransformLe (weibullMeasure a b) (weibullMeasure a' b')`. -/
theorem convexTransformLe_weibullMeasure {a a' b b' : ℝ} (ha' : 0 < a') (haa' : a' ≤ a)
    (hb : 0 < b) (hb' : 0 < b') :
    ConvexTransformLe (weibullMeasure a b) (weibullMeasure a' b') :=
  convexTransformLe_of_rpow_Ioi (openSupportIoo_weibullMeasure (ha'.trans_le haa') hb)
    (div_pos hb' (Real.rpow_pos_of_pos hb _)) ((one_le_div ha').mpr haa')
    (fun _ hx ↦ quantile_weibull_comp_cdf_weibull (ha'.trans_le haa') ha' hb hb' hx)

/-- Non-reversibility of Weibull convex-transform ordering: when `0 < a' < a` and `0 < b, b'`,
`¬ ConvexTransformLe (weibullMeasure a' b') (weibullMeasure a b)`. -/
theorem not_convexTransformLe_weibullMeasure_of_lt {a a' b b' : ℝ} (ha' : 0 < a') (haa' : a' < a)
    (hb : 0 < b) (hb' : 0 < b') :
    ¬ ConvexTransformLe (weibullMeasure a' b') (weibullMeasure a b) :=
  not_convexTransformLe_of_rpow_Ioi (openSupportIoo_weibullMeasure ha' hb')
    (div_pos hb (Real.rpow_pos_of_pos hb' _)) (div_pos ha' (ha'.trans haa'))
    ((div_lt_one (ha'.trans haa')).mpr haa')
    (fun _ hx ↦ quantile_weibull_comp_cdf_weibull ha' (ha'.trans haa') hb' hb hx)

/-- Weibull laws with strictly different shapes do not have the same positive-affine type. -/
theorem not_samePosAffineType_weibullMeasure_of_lt {a a' b b' : ℝ} (ha' : 0 < a') (haa' : a' < a)
    (hb : 0 < b) (hb' : 0 < b') :
    ¬ SamePosAffineType (weibullMeasure a b) (weibullMeasure a' b') := by
  let _ : IsProbabilityMeasure (weibullMeasure a' b') := isProbabilityMeasure_weibullMeasure ha' hb'
  exact fun haff ↦ not_convexTransformLe_weibullMeasure_of_lt ha' haa' hb hb'
    ((convexTransformLe_weibullMeasure ha' le_rfl hb' hb').congr_right haff.symm)

/-- The interior support of `logLogisticMeasure b a` (scale `b > 0`, shape `a > 0`) is `Set.Ioi 0`.
-/
@[simp]
theorem openSupportIoo_logLogisticMeasure {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    openSupportIoo (logLogisticMeasure b a) = Set.Ioi 0 := by
  ext x
  rw [mem_openSupportIoo_iff, Set.mem_Ioi, cdf_logLogisticMeasure_eq hb ha]
  by_cases hx : x ≤ 0
  · simp [hx]
  · have hxpos : 0 < x := lt_of_not_ge hx
    rw [ite_eq_right hx]
    have hpow := Real.rpow_pos_of_pos (div_pos hxpos hb) (-a)
    exact ⟨fun _ ↦ hxpos, fun _ ↦ ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩⟩

private theorem quantile_logLogistic_comp_cdf_logLogistic {a a' b b' x : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b') (hx : 0 < x) :
    (logLogisticMeasure b' a').quantile (cdf (logLogisticMeasure b a) x) =
      (b' / b ^ (a / a')) * x ^ (a / a') := by
  have hxmem : x ∈ openSupportIoo (logLogisticMeasure b a) := by
    rw [openSupportIoo_logLogisticMeasure hb ha]; exact hx
  have hpos : 0 < (x / b) ^ a := Real.rpow_pos_of_pos (div_pos hx hb) a
  have hodds : cdf (logLogisticMeasure b a) x / (1 - cdf (logLogisticMeasure b a) x) =
      (x / b) ^ a := by
    rw [one_sub_cdf_logLogisticMeasure hb ha hx.le, cdf_logLogisticMeasure_eq hb ha,
      ite_eq_right hx.not_ge, Real.rpow_neg (div_pos hx hb).le]
    field_simp; ring
  rw [quantile_logLogisticMeasure hb' ha' hxmem, hodds, ← Real.rpow_mul (div_pos hx hb).le,
    ← div_eq_mul_inv, Real.div_rpow hx.le hb.le]
  ring

/-- Log-logistic shape monotonicity in the convex transform order: for `0 < a' ≤ a` and `0 < b, b'`,
`ConvexTransformLe (logLogisticMeasure b a) (logLogisticMeasure b' a')` (where the first parameter
is the scale and the second is the shape). -/
theorem convexTransformLe_logLogisticMeasure {a a' b b' : ℝ} (ha' : 0 < a') (haa' : a' ≤ a)
    (hb : 0 < b) (hb' : 0 < b') :
    ConvexTransformLe (logLogisticMeasure b a) (logLogisticMeasure b' a') :=
  convexTransformLe_of_rpow_Ioi (openSupportIoo_logLogisticMeasure hb (ha'.trans_le haa'))
    (div_pos hb' (Real.rpow_pos_of_pos hb _)) ((one_le_div ha').mpr haa')
    (fun _ hx ↦ quantile_logLogistic_comp_cdf_logLogistic (ha'.trans_le haa') ha' hb hb' hx)

/-- Non-reversibility of log-logistic convex-transform ordering: when `0 < a' < a` and `0 < b, b'`,
`¬ ConvexTransformLe (logLogisticMeasure b' a') (logLogisticMeasure b a)`. -/
theorem not_convexTransformLe_logLogisticMeasure_of_lt {a a' b b' : ℝ} (ha' : 0 < a')
    (haa' : a' < a) (hb : 0 < b) (hb' : 0 < b') :
    ¬ ConvexTransformLe (logLogisticMeasure b' a') (logLogisticMeasure b a) :=
  not_convexTransformLe_of_rpow_Ioi (openSupportIoo_logLogisticMeasure hb' ha')
    (div_pos hb (Real.rpow_pos_of_pos hb' _)) (div_pos ha' (ha'.trans haa'))
    ((div_lt_one (ha'.trans haa')).mpr haa')
    (fun _ hx ↦ quantile_logLogistic_comp_cdf_logLogistic ha' (ha'.trans haa') hb' hb hx)

/-- Log-logistic laws with strictly different shapes do not share the same positive-affine type. -/
theorem not_samePosAffineType_logLogisticMeasure_of_lt {a a' b b' : ℝ} (ha' : 0 < a')
    (haa' : a' < a) (hb : 0 < b) (hb' : 0 < b') :
    ¬ SamePosAffineType (logLogisticMeasure b a) (logLogisticMeasure b' a') := by
  let _ : IsProbabilityMeasure (logLogisticMeasure b' a') :=
    isProbabilityMeasure_logLogisticMeasure hb' ha'
  exact fun haff ↦ not_convexTransformLe_logLogisticMeasure_of_lt ha' haa' hb hb'
    ((convexTransformLe_logLogisticMeasure ha' le_rfl hb' hb').congr_right haff.symm)

/-- The interior support of `uniformMeasure a b` (`a < b`) is `Set.Ioo a b`. -/
@[simp]
theorem openSupportIoo_uniformMeasure {a b : ℝ} (hab : a < b) :
    openSupportIoo (uniformMeasure a b) = Set.Ioo a b := by
  ext x
  rw [mem_openSupportIoo_iff, Set.mem_Ioo, cdf_uniformMeasure hab]
  by_cases hxa : x ≤ a
  · simp [hxa, not_lt.mpr hxa]
  · by_cases hbx : b ≤ x
    · simp [hxa, hbx, not_lt.mpr hbx]
    · have h1 : a < x := lt_of_not_ge hxa
      have h2 : x < b := lt_of_not_ge hbx
      rw [ite_eq_right hxa, ite_eq_right hbx]
      exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦
        ⟨div_pos (sub_pos.mpr h1) (sub_pos.mpr hab),
          (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)⟩⟩

/-- The interior support of `expMeasure r` (`0 < r`) is `Set.Ioi 0`. -/
@[simp]
theorem openSupportIoo_expMeasure {r : ℝ} (hr : 0 < r) :
    openSupportIoo (expMeasure r) = Set.Ioi 0 := by
  ext x
  rw [mem_openSupportIoo_iff, Set.mem_Ioi, cdf_expMeasure_eq hr]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    rcases hx.eq_or_lt with rfl | hxpos
    · simp
    · have h1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hr hxpos))
      exact ⟨fun _ ↦ hxpos, fun _ ↦ ⟨by linarith, by linarith [Real.exp_pos (-(r * x))]⟩⟩
  · simp [hx, (lt_of_not_ge hx).not_gt]

/-- Standard uniform law is strictly dominated by the unit exponential in the convex transform
order: `ConvexTransformLe (uniformMeasure 0 1) (expMeasure 1)`. -/
theorem convexTransformLe_uniformMeasure_expMeasure :
    ConvexTransformLe (uniformMeasure 0 1) (expMeasure 1) := by
  rw [convexTransformLe_iff, openSupportIoo_uniformMeasure zero_lt_one]
  refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy := (convex_Ioo 0 1) hx hy ha hb hab
  have hcdf (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : cdf (uniformMeasure 0 1) t = t := by
    rw [cdf_uniformMeasure zero_lt_one, ite_eq_right ht.1.not_ge, ite_eq_right ht.2.not_ge]; ring
  dsimp only
  rw [hcdf _ hxy, hcdf x hx, hcdf y hy, quantile_expMeasure one_pos hxy,
    quantile_expMeasure one_pos hx, quantile_expMeasure one_pos hy, div_one, div_one, div_one]
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
  simp only [smul_eq_mul] at hconc ⊢
  have harg : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  rw [harg] at hconc
  linarith

/-- `uniformMeasure 0 1` and `expMeasure 1` do not have the same positive-affine type. -/
theorem not_samePosAffineType_uniformMeasure_expMeasure :
    ¬ SamePosAffineType (uniformMeasure 0 1) (expMeasure 1) := by
  intro h
  obtain ⟨a, ha, b, heq⟩ := samePosAffineType_iff.mp h
  have h1 : cdf ((uniformMeasure 0 1).map fun x ↦ b + a * x) (b + a) = 1 := by
    rw [cdf_map_affine_of_pos ha, show (b + a - b) / a = 1 by field_simp [ha.ne']; ring,
      cdf_uniformMeasure zero_lt_one]
    norm_num
  linarith [heq ▸ h1, cdf_expMeasure_lt_one one_pos (b + a)]

/-- `expMeasure 1` is not convex-transform dominated by `uniformMeasure 0 1`. -/
theorem not_convexTransformLe_expMeasure_uniformMeasure :
    ¬ ConvexTransformLe (expMeasure 1) (uniformMeasure 0 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  exact fun h ↦ not_samePosAffineType_uniformMeasure_expMeasure
    (samePosAffineType_of_convexTransformLe_and_convexTransformLe
      (Measure.continuous_cdf_of_noAtoms _) (Measure.continuous_cdf_of_noAtoms _)
      convexTransformLe_uniformMeasure_expMeasure h)

end Families

end ProbabilityTheory
