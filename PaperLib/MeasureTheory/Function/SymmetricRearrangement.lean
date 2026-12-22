module

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Symmetric Decreasing and Symmetric Increasing Rearrangements on Finite-Measure Domains

This module develops symmetric decreasing and symmetric increasing rearrangements on a subset
`Ω ⊆ E` of a real normed space `E` equipped with a measure `μ` (in particular an additive Haar
measure on a finite-dimensional real normed space), built directly on top of
`TauCeti.schwarzRearrangement`, `MeasureTheory.Measure.decreasingRearrangement`, and
`MeasureTheory.Equimeasurable`:

1. **Symmetrized ball (`MeasureTheory.symmetrizedBall`)**:
   `symmetrizedBall μ Ω = {x | μ (Metric.ball (0 : E) ‖x‖) < μ Ω}` is measurable, open for an
   additive Haar measure on a finite-dimensional space, monotone in `Ω`, and has measure `μ Ω`
   (matching `Metric.ball 0 R` when `μ (Metric.ball 0 R) = μ Ω`, and `Set.univ` when `μ Ω = ∞`).
2. **Symmetric decreasing rearrangement (`MeasureTheory.symmDecreasingRearr`)**: Defined on `Ω` as
   `TauCeti.schwarzRearrangement μ (Ω.indicator f)`. It is radial, radially nonincreasing, Borel
   measurable, vanishes outside `symmetrizedBall μ Ω`, depends only on the `μ.restrict Ω`-a.e.
   class of `f`, is equimeasurable on `symmetrizedBall μ Ω` with `f` on `Ω`, and preserves `Lᵖ`
   seminorms, `p`-th power lower integrals, and real-valued `L¹`/`L²` Bochner integrals.
3. **Symmetric increasing rearrangement (`MeasureTheory.symmIncreasingRearr`)**: Reverses the radial
   volume profile inside `symmetrizedBall μ Ω` via
   `μ Ω - μ (Metric.ball 0 ‖z‖) < μ.restrict Ω {y | t < f y}` and vanishes outside. It is radial,
   radially nondecreasing on `symmetrizedBall μ Ω`, measurable, preserves constants a.e., and is
   equimeasurable on `symmetrizedBall μ Ω` with `f` on `Ω` for `[Nontrivial E]` and `μ Ω ≠ ∞`.
4. **General layer-cake / Cavalieri pushforward invariance**: Equimeasurable a.e.-measurable
   functions on equal-finite-measure spaces share identical pushforward measures on `ℝ≥0∞`,
   preserving `∫⁻ Φ ∘ f` and `∫ Φ ∘ f` for arbitrary measurable `Φ`; for possibly infinite
   measures with finite positive-threshold superlevel measures, `∫⁻ Φ ∘ f = ∫⁻ Φ ∘ g` when
   `Φ 0 = 0`.
5. **Lower Hardy–Littlewood rearrangement inequality**: On a finite-measure null-measurable domain
   `Ω` in a nontrivial finite-dimensional real normed space with additive Haar measure `μ`,
   `∫⁻ x in symmetrizedBall μ Ω, symmIncreasingRearr μ Ω f x * symmDecreasingRearr μ Ω g x ∂μ
     ≤ ∫⁻ x in Ω, f x * g x ∂μ`, together with its real-valued Bochner-integral corollary.
6. **Non-vacuity and sharpness witnesses**: Explicit step functions on `Set.Ioo (0 : ℝ) 2`
   witness equimeasurability, strict inequality, and positive equality in lower Hardy–Littlewood.

## Main declarations

* Symmetrized ball: `MeasureTheory.symmetrizedBall`, `MeasureTheory.isOpen_symmetrizedBall`,
  `MeasureTheory.measure_symmetrizedBall`,
  `MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq`,
  `MeasureTheory.symmetrizedBall_eq_univ_of_measure_eq_top`.
* Symmetric decreasing rearrangement: `MeasureTheory.symmDecreasingRearr`,
  `MeasureTheory.lt_symmDecreasingRearr_iff`, `MeasureTheory.equimeasurable_symmDecreasingRearr`,
  `MeasureTheory.eLpNorm_restrict_symmDecreasingRearr`,
  `MeasureTheory.setIntegral_toReal_symmDecreasingRearr`,
  `MeasureTheory.setIntegral_sq_toReal_symmDecreasingRearr`.
* Symmetric increasing rearrangement: `MeasureTheory.symmIncreasingRearr`,
  `MeasureTheory.lt_symmIncreasingRearr_iff`, `MeasureTheory.equimeasurable_symmIncreasingRearr`,
  `MeasureTheory.symmIncreasingRearr_const_ae`.
* Pushforward / Cavalieri invariance: `MeasureTheory.Equimeasurable.map_eq_of_measure_univ_eq`,
  `MeasureTheory.Equimeasurable.lintegral_comp_eq_of_measure_univ_eq`,
  `MeasureTheory.Equimeasurable.integral_comp_eq_of_measure_univ_eq`,
  `MeasureTheory.Equimeasurable.lintegral_comp_eq_of_map_zero`, and rearrangement corollaries.
* Lower Hardy–Littlewood inequality and witnesses:
  `MeasureTheory.setLIntegral_symmIncreasingRearr_mul_symmDecreasingRearr_le`,
  `MeasureTheory.setIntegral_symmIncreasingRearr_mul_symmDecreasingRearr_le`,
  `MeasureTheory.exists_symmIncreasingRearr_mul_symmDecreasingRearr_lt`,
  `MeasureTheory.exists_symmIncreasingRearr_mul_symmDecreasingRearr_eq`.
-/

public noncomputable section

open Filter Metric Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Symmetrized Ball -/

section SymmetrizedBall

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The **symmetrized ball** `Ω*` associated to a subset `Ω : Set E` and a measure `μ` on a
normed space `E`: `{x | μ (Metric.ball (0 : E) ‖x‖) < μ Ω}`. For an additive Haar measure on a
nontrivial finite-dimensional real normed space, this is the centered open ball of `μ`-measure
`μ Ω` when `μ Ω ≠ ∞` and `Set.univ` when `μ Ω = ∞`. -/
def symmetrizedBall (μ : Measure E) (Ω : Set E) : Set E :=
  {x | μ (ball (0 : E) ‖x‖) < μ Ω}

/-- Definitional unfolding of `MeasureTheory.symmetrizedBall`. -/
theorem symmetrizedBall_def (μ : Measure E) (Ω : Set E) :
    symmetrizedBall μ Ω = {x | μ (ball (0 : E) ‖x‖) < μ Ω} :=
  (rfl)

/-- Membership characterization for `MeasureTheory.symmetrizedBall`. -/
@[simp, grind =]
theorem mem_symmetrizedBall_iff {μ : Measure E} {Ω : Set E} {x : E} :
    x ∈ symmetrizedBall μ Ω ↔ μ (ball (0 : E) ‖x‖) < μ Ω :=
  Iff.rfl

/-- The symmetrized ball of the empty set is empty. -/
@[simp]
theorem symmetrizedBall_empty (μ : Measure E) : symmetrizedBall μ ∅ = ∅ := by
  ext x; simp

/-- Monotonicity of `symmetrizedBall` with respect to set inclusion. -/
theorem symmetrizedBall_mono (μ : Measure E) {Ω₁ Ω₂ : Set E} (h : Ω₁ ⊆ Ω₂) :
    symmetrizedBall μ Ω₁ ⊆ symmetrizedBall μ Ω₂ :=
  fun _ hx ↦ lt_of_lt_of_le hx (measure_mono h)

/-- The symmetrized ball is always measurable when open sets are measurable. -/
@[measurability]
theorem measurableSet_symmetrizedBall [OpensMeasurableSpace E] (μ : Measure E) (Ω : Set E) :
    MeasurableSet (symmetrizedBall μ Ω) := by
  have hball : Monotone fun r : ℝ ↦ μ (ball (0 : E) r) :=
    fun _ _ hrs ↦ measure_mono (ball_subset_ball hrs)
  exact (hball.measurable.comp measurable_norm) measurableSet_Iio

/-- When `E` is proper and `μ` is finite on compact sets, any set of infinite measure has
symmetrized ball equal to `Set.univ`. -/
theorem symmetrizedBall_eq_univ_of_measure_eq_top [ProperSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {Ω : Set E} (hΩ : μ Ω = ∞) :
    symmetrizedBall μ Ω = univ := by
  rw [symmetrizedBall_def, hΩ]
  ext x
  simp [measure_ball_lt_top]

section AddHaar

variable [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- If `μ (ball 0 R) = μ Ω` for an additive Haar measure on a finite-dimensional real normed space,
then `symmetrizedBall μ Ω = ball 0 R`. -/
theorem symmetrizedBall_eq_ball_of_measure_ball_eq {Ω : Set E} {R : ℝ}
    (hR : μ (ball (0 : E) R) = μ Ω) :
    symmetrizedBall μ Ω = ball (0 : E) R := by
  rw [symmetrizedBall_def, ← hR]
  exact μ.setOf_addHaar_ball_norm_lt_addHaar_ball R

/-- For an additive Haar measure on a finite-dimensional real normed space, `symmetrizedBall μ Ω`
is open. -/
theorem isOpen_symmetrizedBall (Ω : Set E) : IsOpen (symmetrizedBall μ Ω) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact isOpen_discrete _
  · rcases eq_or_ne (μ Ω) ∞ with htop | hfin
    · rw [symmetrizedBall_eq_univ_of_measure_eq_top μ htop]; exact isOpen_univ
    · obtain ⟨R, _, hR⟩ := μ.exists_nonneg_addHaar_ball_eq hfin
      rw [symmetrizedBall_eq_ball_of_measure_ball_eq μ hR]; exact isOpen_ball

/-- For an additive Haar measure on a finite-dimensional real normed space, `symmetrizedBall μ Ω`
has the same `μ`-measure as `Ω`. -/
@[simp]
theorem measure_symmetrizedBall (Ω : Set E) : μ (symmetrizedBall μ Ω) = μ Ω := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [symmetrizedBall_def]
    congr 1; ext x
    simp only [norm_of_subsingleton, ball_zero, measure_empty, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero h.ne'
      rwa [Subsingleton.elim x y]
    · rw [Subsingleton.eq_univ_of_nonempty (s := Ω) ⟨x, hx⟩]
      exact isOpen_univ.measure_pos μ univ_nonempty
  · exact μ.addHaar_setOf_addHaar_ball_norm_lt (μ Ω)

end AddHaar

end SymmetrizedBall

/-! ### Symmetric Decreasing Rearrangement on a Domain -/

section SymmDecreasingRearr

private theorem setOf_lt_indicator_eq {α : Type*} (Ω : Set α) (f : α → ℝ≥0∞) (t : ℝ≥0∞) :
    {y | t < Ω.indicator f y} = {y | t < f y} ∩ Ω := by
  ext y; by_cases hy : y ∈ Ω <;> simp [hy]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The **symmetric decreasing rearrangement** `f*` of `f : E → ℝ≥0∞` on a domain `Ω : Set E`
with respect to `μ`, defined as `TauCeti.schwarzRearrangement μ (Ω.indicator f)`. -/
def symmDecreasingRearr (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞) : E → ℝ≥0∞ :=
  TauCeti.schwarzRearrangement μ (Ω.indicator f)

/-- Definitional unfolding of `MeasureTheory.symmDecreasingRearr`. -/
theorem symmDecreasingRearr_def (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞) :
    symmDecreasingRearr μ Ω f = TauCeti.schwarzRearrangement μ (Ω.indicator f) :=
  (rfl)

/-- Strict superlevel set characterization of `symmDecreasingRearr`. -/
theorem lt_symmDecreasingRearr_iff (μ : Measure E) (Ω : Set E) {f : E → ℝ≥0∞} {x : E}
    {t : ℝ≥0∞} :
    t < symmDecreasingRearr μ Ω f x ↔ μ (ball (0 : E) ‖x‖) < μ ({y | t < f y} ∩ Ω) := by
  rw [symmDecreasingRearr_def, TauCeti.lt_schwarzRearrangement_iff, setOf_lt_indicator_eq]

/-- For a null-measurable domain `Ω`, the strict superlevel set characterization of
`symmDecreasingRearr` via `μ.restrict Ω`. -/
theorem lt_symmDecreasingRearr_iff_restrict (μ : Measure E) {Ω : Set E}
    (hΩ : NullMeasurableSet Ω μ) {f : E → ℝ≥0∞} {x : E} {t : ℝ≥0∞} :
    t < symmDecreasingRearr μ Ω f x ↔ μ (ball (0 : E) ‖x‖) < μ.restrict Ω {y | t < f y} := by
  rw [lt_symmDecreasingRearr_iff, Measure.restrict_apply₀' hΩ]

/-- The symmetric decreasing rearrangement is always measurable. -/
@[fun_prop]
theorem measurable_symmDecreasingRearr [OpensMeasurableSpace E] (μ : Measure E) (Ω : Set E)
    (f : E → ℝ≥0∞) : Measurable (symmDecreasingRearr μ Ω f) :=
  TauCeti.measurable_schwarzRearrangement μ (Ω.indicator f)

/-- Outside `symmetrizedBall μ Ω`, `symmDecreasingRearr μ Ω f` vanishes identically. -/
theorem symmDecreasingRearr_eq_zero_of_notMem (μ : Measure E) {Ω : Set E} (f : E → ℝ≥0∞)
    {x : E} (hx : x ∉ symmetrizedBall μ Ω) :
    symmDecreasingRearr μ Ω f x = 0 := by
  rw [mem_symmetrizedBall_iff, not_lt] at hx
  refine nonpos_iff_eq_zero.1 (le_of_not_gt fun hpos ↦ ?_)
  rw [lt_symmDecreasingRearr_iff] at hpos
  exact hpos.not_ge ((measure_mono inter_subset_right).trans hx)

/-- `symmDecreasingRearr μ Ω f` is radially nonincreasing. -/
theorem symmDecreasingRearr_le_of_norm_le (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞)
    {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    symmDecreasingRearr μ Ω f y ≤ symmDecreasingRearr μ Ω f x :=
  TauCeti.schwarzRearrangement_le_of_norm_le μ (Ω.indicator f) h

/-- `symmDecreasingRearr μ Ω f` is radial. -/
theorem symmDecreasingRearr_eq_of_norm_eq (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞)
    {x y : E} (h : ‖x‖ = ‖y‖) :
    symmDecreasingRearr μ Ω f x = symmDecreasingRearr μ Ω f y :=
  TauCeti.schwarzRearrangement_eq_of_norm_eq μ (Ω.indicator f) h

/-- `symmDecreasingRearr` of a constant `c` on `Ω` is the indicator of `symmetrizedBall μ Ω`. -/
@[simp]
theorem symmDecreasingRearr_indicator_eq (μ : Measure E) (Ω : Set E) (c : ℝ≥0∞) :
    symmDecreasingRearr μ Ω (fun _ ↦ c) = (symmetrizedBall μ Ω).indicator (fun _ ↦ c) :=
  TauCeti.schwarzRearrangement_indicator μ Ω c

/-- Order preservation of `symmDecreasingRearr` under `μ.restrict Ω`-a.e. inequality. -/
theorem symmDecreasingRearr_mono_ae_restrict (μ : Measure E) {Ω : Set E}
    (hΩ : NullMeasurableSet Ω μ) {f g : E → ℝ≥0∞} (h : f ≤ᵐ[μ.restrict Ω] g) :
    symmDecreasingRearr μ Ω f ≤ symmDecreasingRearr μ Ω g := by
  refine TauCeti.schwarzRearrangement_mono_ae μ ?_
  filter_upwards [(ae_restrict_iff'₀ hΩ).1 h] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp [hxΩ, hx hxΩ]
  · simp [hxΩ]

/-- `symmDecreasingRearr` depends only on the `μ.restrict Ω`-a.e. equivalence class of `f`. -/
theorem symmDecreasingRearr_congr_ae_restrict (μ : Measure E) {Ω : Set E}
    (hΩ : NullMeasurableSet Ω μ) {f g : E → ℝ≥0∞} (h : f =ᵐ[μ.restrict Ω] g) :
    symmDecreasingRearr μ Ω f = symmDecreasingRearr μ Ω g :=
  le_antisymm (symmDecreasingRearr_mono_ae_restrict μ hΩ h.le)
    (symmDecreasingRearr_mono_ae_restrict μ hΩ h.symm.le)

section AddHaar

variable [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Equimeasurability of `symmDecreasingRearr`.** For an additive Haar measure `μ` and a
null-measurable domain `Ω`, `symmDecreasingRearr μ Ω f` on `symmetrizedBall μ Ω` is equimeasurable
with `f` on `Ω`. -/
theorem equimeasurable_symmDecreasingRearr {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    (f : E → ℝ≥0∞) :
    Equimeasurable (symmDecreasingRearr μ Ω f) (μ.restrict (symmetrizedBall μ Ω))
      f (μ.restrict Ω) := by
  rw [equimeasurable_iff]; intro t
  have hsub : {x | t < symmDecreasingRearr μ Ω f x} ⊆ symmetrizedBall μ Ω := fun x hx ↦ by
    rw [mem_ofPred_eq, lt_symmDecreasingRearr_iff] at hx
    exact hx.trans_le (measure_mono inter_subset_right)
  rw [Measure.restrict_apply' (measurableSet_symmetrizedBall μ Ω), inter_eq_left.2 hsub,
    symmDecreasingRearr_def, TauCeti.addHaar_setOf_lt_schwarzRearrangement,
    setOf_lt_indicator_eq, Measure.restrict_apply₀' hΩ]

/-- For `0 < p`, the `p`-th power lower integral of `symmDecreasingRearr μ Ω f` over
`symmetrizedBall μ Ω` equals that of `f` over `Ω`. -/
theorem setLIntegral_rpow_symmDecreasingRearr {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω)) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x in symmetrizedBall μ Ω, symmDecreasingRearr μ Ω f x ^ p ∂μ =
      ∫⁻ x in Ω, f x ^ p ∂μ :=
  (equimeasurable_symmDecreasingRearr μ hΩ f).lintegral_rpow_eq
    (measurable_symmDecreasingRearr μ Ω f).aemeasurable hf hp

/-- The lower integral of `symmDecreasingRearr μ Ω f` over `symmetrizedBall μ Ω` equals that of
`f` over `Ω`. -/
theorem setLIntegral_symmDecreasingRearr {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω)) :
    ∫⁻ x in symmetrizedBall μ Ω, symmDecreasingRearr μ Ω f x ∂μ = ∫⁻ x in Ω, f x ∂μ :=
  (equimeasurable_symmDecreasingRearr μ hΩ f).lintegral_eq
    (measurable_symmDecreasingRearr μ Ω f).aemeasurable hf

/-- For every `p ∈ [0, ∞]`, the `Lᵖ` seminorm of `symmDecreasingRearr μ Ω f` on
`symmetrizedBall μ Ω` equals that of `f` on `Ω`. -/
theorem eLpNorm_restrict_symmDecreasingRearr {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω)) (p : ℝ≥0∞) :
    eLpNorm (symmDecreasingRearr μ Ω f) p (μ.restrict (symmetrizedBall μ Ω)) =
      eLpNorm f p (μ.restrict Ω) :=
  (equimeasurable_symmDecreasingRearr μ hΩ f).eLpNorm_eq
    (measurable_symmDecreasingRearr μ Ω f).aemeasurable hf p

/-- Real-valued Bochner `L¹` integral preservation for `symmDecreasingRearr` when `f` has finite
lower integral over `Ω`. -/
theorem setIntegral_toReal_symmDecreasingRearr {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω)) (hfin : (∫⁻ x in Ω, f x ∂μ) ≠ ∞) :
    ∫ x in symmetrizedBall μ Ω, (symmDecreasingRearr μ Ω f x).toReal ∂μ =
      ∫ x in Ω, (f x).toReal ∂μ := by
  have hlt_s : ∀ᵐ x ∂μ.restrict (symmetrizedBall μ Ω), symmDecreasingRearr μ Ω f x < ∞ :=
    ae_lt_top (measurable_symmDecreasingRearr μ Ω f)
      (by rwa [setLIntegral_symmDecreasingRearr μ hΩ hf])
  rw [integral_toReal (measurable_symmDecreasingRearr μ Ω f).aemeasurable hlt_s,
    integral_toReal hf (ae_lt_top' hf hfin), setLIntegral_symmDecreasingRearr μ hΩ hf]

/-- Real-valued Bochner `L²` integral preservation for `symmDecreasingRearr` when
`∫⁻ x in Ω, f x ^ (2 : ℝ) ∂μ ≠ ∞`. -/
theorem setIntegral_sq_toReal_symmDecreasingRearr {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω))
    (hfin : (∫⁻ x in Ω, f x ^ (2 : ℝ) ∂μ) ≠ ∞) :
    ∫ x in symmetrizedBall μ Ω, (symmDecreasingRearr μ Ω f x).toReal ^ 2 ∂μ =
      ∫ x in Ω, (f x).toReal ^ 2 ∂μ := by
  have hsq : ∀ u : ℝ≥0∞, u.toReal ^ 2 = (u ^ (2 : ℝ)).toReal := fun u ↦ by
    rw [← Real.rpow_two, ENNReal.toReal_rpow]
  simp_rw [hsq]
  have hlt_s : ∀ᵐ x ∂μ.restrict (symmetrizedBall μ Ω),
      symmDecreasingRearr μ Ω f x ^ (2 : ℝ) < ∞ :=
    ae_lt_top ((measurable_symmDecreasingRearr μ Ω f).pow_const 2)
      (by rwa [setLIntegral_rpow_symmDecreasingRearr μ hΩ hf two_pos])
  rw [integral_toReal ((measurable_symmDecreasingRearr μ Ω f).pow_const 2).aemeasurable hlt_s,
    integral_toReal (hf.pow_const 2) (ae_lt_top' (hf.pow_const 2) hfin),
    setLIntegral_rpow_symmDecreasingRearr μ hΩ hf two_pos]

end AddHaar

end SymmDecreasingRearr

/-! ### Symmetric Increasing Rearrangement on a Finite-Measure Domain -/

section SymmIncreasingRearr

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The **symmetric increasing rearrangement** `f_*` of `f : E → ℝ≥0∞` on a domain `Ω : Set E`
with respect to `μ`, reversing the radial volume profile inside `symmetrizedBall μ Ω` and
vanishing outside. -/
def symmIncreasingRearr (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  (symmetrizedBall μ Ω).indicator
    (fun z ↦ ⨆ (t : ℝ≥0∞) (_ : μ Ω - μ (ball (0 : E) ‖z‖) < μ.restrict Ω {y | t < f y}), t) x

/-- Definitional unfolding of `MeasureTheory.symmIncreasingRearr`. -/
theorem symmIncreasingRearr_def (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞) (x : E) :
    symmIncreasingRearr μ Ω f x =
      (symmetrizedBall μ Ω).indicator
        (fun z ↦ ⨆ (t : ℝ≥0∞) (_ : μ Ω - μ (ball (0 : E) ‖z‖) < μ.restrict Ω {y | t < f y}), t)
        x :=
  (rfl)

/-- Outside `symmetrizedBall μ Ω`, `symmIncreasingRearr μ Ω f` vanishes identically. -/
theorem symmIncreasingRearr_eq_zero_of_notMem (μ : Measure E) {Ω : Set E} (f : E → ℝ≥0∞)
    {x : E} (hx : x ∉ symmetrizedBall μ Ω) :
    symmIncreasingRearr μ Ω f x = 0 :=
  indicator_of_notMem hx _

/-- Strict superlevel characterization of `symmIncreasingRearr`. -/
theorem lt_symmIncreasingRearr_iff (μ : Measure E) (Ω : Set E) {f : E → ℝ≥0∞} {x : E}
    {t : ℝ≥0∞} :
    t < symmIncreasingRearr μ Ω f x ↔
      x ∈ symmetrizedBall μ Ω ∧ μ Ω - μ (ball (0 : E) ‖x‖) < μ.restrict Ω {y | t < f y} := by
  by_cases hx : x ∈ symmetrizedBall μ Ω
  · rw [symmIncreasingRearr_def, indicator_of_mem hx, lt_iSup_iff]
    simp only [hx, true_and]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [lt_iSup_iff] at hs
      exact hs.1.trans_le (measure_mono fun _ hy ↦ hs.2.trans hy)
    · obtain ⟨s, hts, hs⟩ := (μ.restrict Ω).exists_lt_lt_measure_setOf_lt h
      exact ⟨s, lt_iSup_iff.2 ⟨hs, hts⟩⟩
  · simp [symmIncreasingRearr_eq_zero_of_notMem μ f hx, hx]

/-- On `symmetrizedBall μ Ω`, `symmIncreasingRearr μ Ω f` is radially nondecreasing. -/
theorem symmIncreasingRearr_le_of_norm_le (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞)
    {x y : E} (hy : y ∈ symmetrizedBall μ Ω) (h : ‖x‖ ≤ ‖y‖) :
    symmIncreasingRearr μ Ω f x ≤ symmIncreasingRearr μ Ω f y := by
  refine le_of_forall_lt fun t ht ↦ ?_
  rw [lt_symmIncreasingRearr_iff] at ht ⊢
  exact ⟨hy, (tsub_le_tsub_left (measure_mono (ball_subset_ball h)) (μ Ω)).trans_lt ht.2⟩

/-- `symmIncreasingRearr μ Ω f` is radial. -/
theorem symmIncreasingRearr_eq_of_norm_eq (μ : Measure E) (Ω : Set E) (f : E → ℝ≥0∞)
    {x y : E} (h : ‖x‖ = ‖y‖) :
    symmIncreasingRearr μ Ω f x = symmIncreasingRearr μ Ω f y := by
  have hmem : x ∈ symmetrizedBall μ Ω ↔ y ∈ symmetrizedBall μ Ω := by
    simp [symmetrizedBall_def, h]
  by_cases hx : x ∈ symmetrizedBall μ Ω
  · exact le_antisymm (symmIncreasingRearr_le_of_norm_le μ Ω f (hmem.1 hx) h.le)
      (symmIncreasingRearr_le_of_norm_le μ Ω f hx h.ge)
  · rw [symmIncreasingRearr_eq_zero_of_notMem μ f hx,
      symmIncreasingRearr_eq_zero_of_notMem μ f (mt hmem.2 hx)]

/-- The symmetric increasing rearrangement is always measurable. -/
@[fun_prop]
theorem measurable_symmIncreasingRearr [OpensMeasurableSpace E] (μ : Measure E) (Ω : Set E)
    (f : E → ℝ≥0∞) : Measurable (symmIncreasingRearr μ Ω f) := by
  refine measurable_of_Ioi fun t ↦ ?_
  have hset : symmIncreasingRearr μ Ω f ⁻¹' Ioi t =
      symmetrizedBall μ Ω ∩
        (fun x : E ↦ μ Ω - μ (ball (0 : E) ‖x‖)) ⁻¹' Iio (μ.restrict Ω {y | t < f y}) := by
    ext x; exact lt_symmIncreasingRearr_iff μ Ω
  rw [hset]
  have hanti : Antitone fun r : ℝ ↦ μ Ω - μ (ball (0 : E) r) :=
    fun _ _ hrs ↦ tsub_le_tsub_left (measure_mono (ball_subset_ball hrs)) (μ Ω)
  exact (measurableSet_symmetrizedBall μ Ω).inter
    ((hanti.measurable.comp measurable_norm) measurableSet_Iio)

/-- Order preservation of `symmIncreasingRearr` under `μ.restrict Ω`-a.e. inequality. -/
theorem symmIncreasingRearr_mono_ae_restrict (μ : Measure E) (Ω : Set E)
    {f g : E → ℝ≥0∞} (h : f ≤ᵐ[μ.restrict Ω] g) :
    symmIncreasingRearr μ Ω f ≤ symmIncreasingRearr μ Ω g := fun x ↦
  le_of_forall_lt fun t ht ↦ by
    rw [lt_symmIncreasingRearr_iff] at ht ⊢
    exact ⟨ht.1, ht.2.trans_le (measure_mono_ae (h.mono fun _ hy hty ↦ hty.trans_le hy))⟩

/-- `symmIncreasingRearr` depends only on the `μ.restrict Ω`-a.e. equivalence class of `f`. -/
theorem symmIncreasingRearr_congr_ae_restrict (μ : Measure E) (Ω : Set E)
    {f g : E → ℝ≥0∞} (h : f =ᵐ[μ.restrict Ω] g) :
    symmIncreasingRearr μ Ω f = symmIncreasingRearr μ Ω g :=
  le_antisymm (symmIncreasingRearr_mono_ae_restrict μ Ω h.le)
    (symmIncreasingRearr_mono_ae_restrict μ Ω h.symm.le)

section AddHaar

variable [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem addHaar_annulus_ball_norm_measure {m M : ℝ≥0∞} (hM : M ≠ ∞) (hmM : m ≤ M) :
    μ {x : E | m ≤ μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < M} = M - m := by
  have hdiff : {x : E | m ≤ μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < M} =
      {x : E | μ (ball (0 : E) ‖x‖) < M} \ {x : E | μ (ball (0 : E) ‖x‖) < m} := by
    ext x; simp [and_comm]
  have hball_meas : Measurable fun x : E ↦ μ (ball (0 : E) ‖x‖) :=
    (Monotone.measurable fun _ _ hrs ↦ measure_mono (ball_subset_ball hrs)).comp measurable_norm
  have hm_fin : μ {x : E | μ (ball (0 : E) ‖x‖) < m} ≠ ∞ := by
    rw [μ.addHaar_setOf_addHaar_ball_norm_lt]; exact ne_top_of_le_ne_top hM hmM
  rw [hdiff, measure_sdiff (fun _ hx ↦ lt_of_lt_of_le hx hmM)
      (measurableSet_lt hball_meas measurable_const).nullMeasurableSet hm_fin,
    μ.addHaar_setOf_addHaar_ball_norm_lt, μ.addHaar_setOf_addHaar_ball_norm_lt]

private theorem addHaar_setOf_ball_norm_eq_zero {m : ℝ≥0∞} (hm : m ≠ ∞) :
    μ {x : E | μ (ball (0 : E) ‖x‖) = m} = 0 := by
  obtain ⟨r, hr, hrm⟩ := μ.exists_nonneg_addHaar_ball_eq hm
  refine measure_mono_null (t := closedBall (0 : E) r \ ball (0 : E) r) (fun x hx ↦ ?_) ?_
  · rw [mem_ofPred_eq, ← hrm] at hx
    refine ⟨?_, fun hlt ↦ lt_irrefl _
      (((μ.addHaar_ball_lt_addHaar_ball_iff 0 (norm_nonneg x)).2
        (mem_ball_zero_iff.1 hlt)).trans_eq hx.symm)⟩
    rw [mem_closedBall_zero_iff]; by_contra hlt; push Not at hlt
    exact lt_irrefl _ (((μ.addHaar_ball_lt_addHaar_ball_iff 0 hr).2 hlt).trans_eq hx)
  · rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, μ.addHaar_closedBall_eq_addHaar_ball, tsub_self]

private theorem addHaar_setOf_sub_ball_norm_lt {M a : ℝ≥0∞} (hM : M ≠ ∞) (haM : a ≤ M) :
    μ {x : E | μ (ball (0 : E) ‖x‖) < M ∧ M - μ (ball (0 : E) ‖x‖) < a} = a := by
  have ha_fin : a ≠ ∞ := ne_top_of_le_ne_top hM haM
  have h1 : {x : E | μ (ball (0 : E) ‖x‖) < M ∧ M - μ (ball (0 : E) ‖x‖) < a} =
      {x : E | M - a < μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < M} := by
    ext x; simp only [mem_ofPred_eq]
    refine ⟨fun ⟨hxM, hsub⟩ ↦ ⟨?_, hxM⟩, fun ⟨hgt, hxM⟩ ↦ ⟨hxM, ?_⟩⟩
    · have hxfin : μ (ball (0 : E) ‖x‖) ≠ ∞ := ne_top_of_lt (hxM.trans_le hM.lt_top.le)
      exact (ENNReal.sub_lt_iff_lt_right ha_fin haM).2
        (by rw [add_comm]; exact (ENNReal.sub_lt_iff_lt_right hxfin hxM.le).1 hsub)
    · have hxfin : μ (ball (0 : E) ‖x‖) ≠ ∞ := ne_top_of_lt (hxM.trans_le hM.lt_top.le)
      exact (ENNReal.sub_lt_iff_lt_right hxfin hxM.le).2
        (by rw [add_comm]; exact (ENNReal.sub_lt_iff_lt_right ha_fin haM).1 hgt)
  rw [h1]
  have h_ae : {x : E | M - a < μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < M} =ᵐ[μ]
      {x : E | M - a ≤ μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < M} := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun _ hx ↦ hx.2 ⟨hx.1.1.le, hx.1.2⟩) measure_empty,
      measure_mono_null (fun _ ⟨⟨hle, hxM⟩, hnot⟩ ↦ ?_)
        (addHaar_setOf_ball_norm_eq_zero μ (m := M - a) (ne_top_of_le_ne_top hM tsub_le_self))⟩
    simp only [mem_ofPred_eq, not_and, not_lt] at hnot
    exact le_antisymm (le_of_not_gt fun hlt ↦ (hnot hlt).not_gt hxM) hle
  rw [measure_congr h_ae, addHaar_annulus_ball_norm_measure μ hM tsub_le_self,
    ENNReal.sub_sub_cancel hM haM]

/-- **Equimeasurability of `symmIncreasingRearr`.** For a nontrivial finite-dimensional real
normed space with additive Haar measure `μ` and a finite-measure domain `Ω` (`μ Ω ≠ ∞`),
`symmIncreasingRearr μ Ω f` on `symmetrizedBall μ Ω` is equimeasurable with `f` on `Ω`. -/
theorem equimeasurable_symmIncreasingRearr {Ω : Set E} (hΩ : μ Ω ≠ ∞) (f : E → ℝ≥0∞) :
    Equimeasurable (symmIncreasingRearr μ Ω f) (μ.restrict (symmetrizedBall μ Ω))
      f (μ.restrict Ω) := by
  rw [equimeasurable_iff]; intro t
  rw [Measure.restrict_apply' (measurableSet_symmetrizedBall μ Ω),
    inter_eq_left.2 (fun _ hx ↦ ((lt_symmIncreasingRearr_iff μ Ω).1 hx).1),
    show {x | t < symmIncreasingRearr μ Ω f x} = {x : E | μ (ball (0 : E) ‖x‖) < μ Ω ∧
      μ Ω - μ (ball (0 : E) ‖x‖) < μ.restrict Ω {y | t < f y}} from
      Set.ext fun _ ↦ lt_symmIncreasingRearr_iff μ Ω]
  exact addHaar_setOf_sub_ball_norm_lt μ hΩ
    ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ Ω))

/-- On a finite-measure domain `Ω` in a nontrivial finite-dimensional real normed space,
`symmIncreasingRearr μ Ω (fun _ ↦ c)` agrees with `c` almost everywhere on `symmetrizedBall μ Ω`. -/
theorem symmIncreasingRearr_const_ae {Ω : Set E} (hΩ : μ Ω ≠ ∞) (c : ℝ≥0∞) :
    symmIncreasingRearr μ Ω (fun _ ↦ c) =ᵐ[μ.restrict (symmetrizedBall μ Ω)] fun _ ↦ c := by
  have h0 : μ.restrict (symmetrizedBall μ Ω) {0} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton (0 : E))) zero_le
  filter_upwards [ae_restrict_mem (measurableSet_symmetrizedBall μ Ω),
    measure_eq_zero_iff_ae_notMem.1 h0] with x hxΩ hx0
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_symmIncreasingRearr_iff]; simp only [hxΩ, true_and]
  by_cases htc : t < c
  · rw [show {y : E | t < c} = univ from eq_univ_of_forall fun _ ↦ htc, Measure.restrict_apply_univ]
    exact iff_of_true (ENNReal.sub_lt_self hΩ (lt_of_le_of_lt zero_le hxΩ).ne'
      (measure_ball_pos μ 0 (norm_pos_iff.2 hx0)).ne') htc
  · rw [show {y : E | t < c} = ∅ from eq_empty_iff_forall_notMem.2 fun _ ↦ htc, measure_empty]
    simp [htc]

end AddHaar

end SymmIncreasingRearr

/-! ### Pushforward and Cavalieri / Layer-Cake Invariance for Equimeasurable Functions -/

section PushforwardInvariance

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Two equimeasurable a.e.-measurable functions on spaces of equal finite total measure induce
identical pushforward measures on `ℝ≥0∞`. -/
theorem Equimeasurable.map_eq_of_measure_univ_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (huniv : μ univ = ν univ) (hfin : μ univ ≠ ∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    Measure.map f μ = Measure.map g ν := by
  have _ : IsFiniteMeasure μ := ⟨hfin.lt_top⟩
  have _ : IsFiniteMeasure (Measure.map f μ) := Measure.isFiniteMeasure_map μ f
  refine ext_of_generate_finite (range Ioi)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ≥0∞)) isPiSystem_Ioi ?_ ?_
  · rintro _ ⟨c, rfl⟩
    rw [Measure.map_apply_of_aemeasurable hf measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable hg measurableSet_Ioi]
    exact h.measure_setOf_lt_eq c
  · rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable hg MeasurableSet.univ,
      preimage_univ, preimage_univ, huniv]

/-- **General Cavalieri / pushforward invariance (`∫⁻`).** Equimeasurable a.e.-measurable functions
on equal-finite-measure spaces satisfy `∫⁻ x, Φ (f x) ∂μ = ∫⁻ y, Φ (g y) ∂ν` for every measurable
`Φ : ℝ≥0∞ → ℝ≥0∞`. -/
theorem Equimeasurable.lintegral_comp_eq_of_measure_univ_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (huniv : μ univ = ν univ) (hfin : μ univ ≠ ∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ (f x) ∂μ = ∫⁻ y, Φ (g y) ∂ν := by
  rw [← lintegral_map' hΦ.aemeasurable hf, ← lintegral_map' hΦ.aemeasurable hg,
    h.map_eq_of_measure_univ_eq huniv hfin hf hg]

/-- **General Cavalieri / pushforward invariance (`∫`).** Equimeasurable a.e.-measurable functions
on equal-finite-measure spaces satisfy `∫ x, Φ (f x) ∂μ = ∫ y, Φ (g y) ∂ν` for every measurable
`Φ : ℝ≥0∞ → ℝ`. -/
theorem Equimeasurable.integral_comp_eq_of_measure_univ_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (huniv : μ univ = ν univ) (hfin : μ univ ≠ ∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) {Φ : ℝ≥0∞ → ℝ} (hΦ : Measurable Φ) :
    ∫ x, Φ (f x) ∂μ = ∫ y, Φ (g y) ∂ν := by
  rw [← integral_map hf hΦ.aestronglyMeasurable, ← integral_map hg hΦ.aestronglyMeasurable,
    h.map_eq_of_measure_univ_eq huniv hfin hf hg]

/-- **Pushforward invariance for possibly infinite measures when `Φ 0 = 0`.** If `f` on `(α, μ)`
and `g` on `(β, ν)` are equimeasurable a.e.-measurable functions with finite positive-threshold
superlevel measures (`∀ c > 0, μ {x | c < f x} ≠ ∞`), then for every measurable `Φ : ℝ≥0∞ → ℝ≥0∞`
with `Φ 0 = 0`, `∫⁻ x, Φ (f x) ∂μ = ∫⁻ y, Φ (g y) ∂ν`. -/
theorem Equimeasurable.lintegral_comp_eq_of_map_zero {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hfin_pos : ∀ c : ℝ≥0∞, 0 < c → μ {x | c < f x} ≠ ∞)
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) (hΦ0 : Φ 0 = 0) :
    ∫⁻ x, Φ (f x) ∂μ = ∫⁻ y, Φ (g y) ∂ν := by
  have hmap_restrict : (Measure.map f μ).restrict (Ioi 0) = (Measure.map g ν).restrict (Ioi 0) := by
    let B : ℕ → Set ℝ≥0∞ := fun n ↦ Ioi ((n + 1 : ℝ≥0∞)⁻¹)
    have hC_eq : (inferInstance : MeasurableSpace ℝ≥0∞) =
        MeasurableSpace.generateFrom (range Ioi) :=
      BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ≥0∞)
    have hne_top : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≠ ∞ := fun n ↦
      ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
    have hcov : (⋃ n : ℕ, B n) = Ioi (0 : ℝ≥0∞) := by
      ext x; simp only [B, mem_iUnion, mem_Ioi]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_trans (ENNReal.inv_pos.2 (hne_top n)) hn, fun hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx.ne'
      rcases n with _ | k
      · simp at hn
      · exact ⟨k + 1, lt_of_le_of_lt (ENNReal.inv_le_inv.2 (by norm_cast; omega)) hn⟩
    ext S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
      show S ∩ Ioi (0 : ℝ≥0∞) = ⋃ n : ℕ, S ∩ B n by rw [← inter_iUnion, hcov]]
    have hmono : Monotone fun n : ℕ ↦ S ∩ B n := fun _ _ hmn ↦
      inter_subset_inter_right S fun _ hx ↦ lt_of_le_of_lt
        (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)) hx
    rw [hmono.measure_iUnion, hmono.measure_iUnion]; congr 1; ext n
    have hBn_eq : (Measure.map f μ).restrict (B n) = (Measure.map g ν).restrict (B n) := by
      have hBn_fin : (Measure.map f μ) (B n) ≠ ∞ := by
        rw [Measure.map_apply_of_aemeasurable hf measurableSet_Ioi]
        exact hfin_pos _ (ENNReal.inv_pos.2 (hne_top n))
      have _ : IsFiniteMeasure ((Measure.map f μ).restrict (B n)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hBn_fin.lt_top⟩
      refine ext_of_generate_finite (range Ioi) hC_eq isPiSystem_Ioi ?_ ?_
      · rintro _ ⟨c, rfl⟩
        have hinter : Ioi c ∩ B n = Ioi (max c ((n : ℝ≥0∞) + 1)⁻¹) := by ext x; simp [B]
        rw [Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
          hinter, Measure.map_apply_of_aemeasurable hf measurableSet_Ioi,
          Measure.map_apply_of_aemeasurable hg measurableSet_Ioi]
        exact h.measure_setOf_lt_eq _
      · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
          Measure.map_apply_of_aemeasurable hf measurableSet_Ioi,
          Measure.map_apply_of_aemeasurable hg measurableSet_Ioi]
        exact h.measure_setOf_lt_eq _
    simpa only [Measure.restrict_apply hS] using congrFun (congrArg DFunLike.coe hBn_eq) S
  have hΦ_eq : Φ = (Ioi 0).indicator Φ := by
    ext x; rcases eq_or_ne x 0 with rfl | hx
    · simp [hΦ0]
    · simp [pos_iff_ne_zero.2 hx]
  calc ∫⁻ x, Φ (f x) ∂μ
      = ∫⁻ t, Φ t ∂Measure.map f μ := (lintegral_map' hΦ.aemeasurable hf).symm
    _ = ∫⁻ t in Ioi 0, Φ t ∂Measure.map f μ := by
          rw [← lintegral_indicator measurableSet_Ioi Φ, ← hΦ_eq]
    _ = ∫⁻ t in Ioi 0, Φ t ∂Measure.map g ν := by rw [hmap_restrict]
    _ = ∫⁻ t, Φ t ∂Measure.map g ν := by
          rw [← lintegral_indicator measurableSet_Ioi Φ, ← hΦ_eq]
    _ = ∫⁻ y, Φ (g y) ∂ν := lintegral_map' hΦ.aemeasurable hg

section SymmetricCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Extended Lebesgue integral invariance of an arbitrary measurable `Φ : ℝ≥0∞ → ℝ≥0∞` under
`symmDecreasingRearr` on a finite-measure null-measurable domain `Ω`. -/
theorem setLIntegral_comp_symmDecreasingRearr_eq {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    (hΩ_fin : μ Ω ≠ ∞) {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω))
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x in symmetrizedBall μ Ω, Φ (symmDecreasingRearr μ Ω f x) ∂μ =
      ∫⁻ x in Ω, Φ (f x) ∂μ :=
  (equimeasurable_symmDecreasingRearr μ hΩ f).lintegral_comp_eq_of_measure_univ_eq
    (by simp) (by simpa using hΩ_fin)
    (measurable_symmDecreasingRearr μ Ω f).aemeasurable hf hΦ

/-- Extended Lebesgue integral invariance of an arbitrary measurable `Φ : ℝ≥0∞ → ℝ≥0∞` under
`symmIncreasingRearr` on a finite-measure domain `Ω` in a nontrivial space. -/
theorem setLIntegral_comp_symmIncreasingRearr_eq [Nontrivial E] {Ω : Set E} (hΩ_fin : μ Ω ≠ ∞)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω))
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x in symmetrizedBall μ Ω, Φ (symmIncreasingRearr μ Ω f x) ∂μ =
      ∫⁻ x in Ω, Φ (f x) ∂μ :=
  (equimeasurable_symmIncreasingRearr μ hΩ_fin f).lintegral_comp_eq_of_measure_univ_eq
    (by simp) (by simpa using hΩ_fin)
    (measurable_symmIncreasingRearr μ Ω f).aemeasurable hf hΦ

/-- Bochner integral invariance of an arbitrary measurable `Φ : ℝ≥0∞ → ℝ` under
`symmDecreasingRearr` on a finite-measure null-measurable domain `Ω`. -/
theorem setIntegral_comp_symmDecreasingRearr_eq {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    (hΩ_fin : μ Ω ≠ ∞) {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω))
    {Φ : ℝ≥0∞ → ℝ} (hΦ : Measurable Φ) :
    ∫ x in symmetrizedBall μ Ω, Φ (symmDecreasingRearr μ Ω f x) ∂μ =
      ∫ x in Ω, Φ (f x) ∂μ :=
  (equimeasurable_symmDecreasingRearr μ hΩ f).integral_comp_eq_of_measure_univ_eq
    (by simp) (by simpa using hΩ_fin)
    (measurable_symmDecreasingRearr μ Ω f).aemeasurable hf hΦ

/-- Bochner integral invariance of an arbitrary measurable `Φ : ℝ≥0∞ → ℝ` under
`symmIncreasingRearr` on a finite-measure domain `Ω` in a nontrivial space. -/
theorem setIntegral_comp_symmIncreasingRearr_eq [Nontrivial E] {Ω : Set E} (hΩ_fin : μ Ω ≠ ∞)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω))
    {Φ : ℝ≥0∞ → ℝ} (hΦ : Measurable Φ) :
    ∫ x in symmetrizedBall μ Ω, Φ (symmIncreasingRearr μ Ω f x) ∂μ =
      ∫ x in Ω, Φ (f x) ∂μ :=
  (equimeasurable_symmIncreasingRearr μ hΩ_fin f).integral_comp_eq_of_measure_univ_eq
    (by simp) (by simpa using hΩ_fin)
    (measurable_symmIncreasingRearr μ Ω f).aemeasurable hf hΦ

end SymmetricCorollaries

end PushforwardInvariance

/-! ### Lower Hardy–Littlewood Rearrangement Inequality -/

section LowerHardyLittlewood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem addHaar_inter_setOf_lt_symmIncreasingRearr_symmDecreasingRearr_le
    {Ω : Set E} (hΩ : NullMeasurableSet Ω μ) (hΩ_fin : μ Ω ≠ ∞)
    {f g : E → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict Ω)) (s t : ℝ≥0∞) :
    μ.restrict (symmetrizedBall μ Ω)
        ({x | s < symmIncreasingRearr μ Ω f x} ∩ {x | t < symmDecreasingRearr μ Ω g x}) ≤
      μ.restrict Ω ({y | s < f y} ∩ {y | t < g y}) := by
  set M := μ Ω
  set a := μ.restrict Ω {y | s < f y}
  set b := μ.restrict Ω {y | t < g y}
  have haM : a ≤ M := (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ Ω)
  have hbM : b ≤ M := (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ Ω)
  have ha_fin : a ≠ ∞ := ne_top_of_le_ne_top hΩ_fin haM
  have hb_fin : b ≠ ∞ := ne_top_of_le_ne_top hΩ_fin hbM
  have hsub : {x | s < symmIncreasingRearr μ Ω f x} ∩ {x | t < symmDecreasingRearr μ Ω g x} ⊆
      symmetrizedBall μ Ω := fun _ hx ↦ ((lt_symmIncreasingRearr_iff μ Ω).1 hx.1).1
  rw [Measure.restrict_apply' (measurableSet_symmetrizedBall μ Ω), inter_eq_left.2 hsub]
  have hinter_eq :
      {x | s < symmIncreasingRearr μ Ω f x} ∩ {x | t < symmDecreasingRearr μ Ω g x} =
        {x : E | M - a < μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < b} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, lt_symmIncreasingRearr_iff,
      lt_symmDecreasingRearr_iff_restrict μ hΩ, mem_symmetrizedBall_iff]
    refine ⟨fun ⟨⟨hxM, hxa⟩, hxb⟩ ↦ ⟨?_, hxb⟩, fun ⟨hgt, hxb⟩ ↦ ⟨⟨lt_of_lt_of_le hxb hbM, ?_⟩, hxb⟩⟩
    · have hxfin : μ (ball (0 : E) ‖x‖) ≠ ∞ := ne_top_of_lt (hxM.trans_le hΩ_fin.lt_top.le)
      exact (ENNReal.sub_lt_iff_lt_right ha_fin haM).2
        (by rw [add_comm]; exact (ENNReal.sub_lt_iff_lt_right hxfin hxM.le).1 hxa)
    · have hxM : μ (ball (0 : E) ‖x‖) < M := lt_of_lt_of_le hxb hbM
      have hxfin : μ (ball (0 : E) ‖x‖) ≠ ∞ := ne_top_of_lt (hxM.trans_le hΩ_fin.lt_top.le)
      exact (ENNReal.sub_lt_iff_lt_right hxfin hxM.le).2
        (by rw [add_comm]; exact (ENNReal.sub_lt_iff_lt_right ha_fin haM).1 hgt)
  rw [hinter_eq]
  have hlhs_le : μ {x : E | M - a < μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < b} ≤
      a + b - M := by
    rcases le_or_gt b (M - a) with hle | hlt
    · have hempty : {x : E | M - a < μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < b} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun _ ⟨h1, h2⟩ ↦ (h1.trans h2).not_ge hle
      rw [hempty, measure_empty]; exact zero_le
    · have hsub_ann :
          {x : E | M - a < μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < b} ⊆
            {x : E | M - a ≤ μ (ball (0 : E) ‖x‖) ∧ μ (ball (0 : E) ‖x‖) < b} :=
        fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩
      refine (measure_mono hsub_ann).trans ?_
      rw [addHaar_annulus_ball_norm_measure μ hb_fin hlt.le]
      have hM_le : M ≤ a + b := by
        have hlt' := (ENNReal.sub_lt_iff_lt_right ha_fin haM).1 hlt
        rw [add_comm] at hlt'; exact hlt'.le
      refine (ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top hΩ_fin tsub_le_self) ?_).le
      have h1 : a + (a + b - M + (M - a)) = a + b := by
        calc a + (a + b - M + (M - a)) = a + b - M + (M - a + a) := by ac_rfl
          _ = a + b - M + M := by rw [tsub_add_cancel_of_le haM]
          _ = a + b := tsub_add_cancel_of_le hM_le
      exact (ENNReal.add_right_inj ha_fin).1 h1.symm
  refine hlhs_le.trans (tsub_le_iff_right.2 ?_)
  have h1 : μ.restrict Ω ({y | s < f y} ∪ {y | t < g y}) +
      μ.restrict Ω ({y | s < f y} ∩ {y | t < g y}) = a + b :=
    measure_union_add_inter₀ {y | s < f y} (hg.nullMeasurable measurableSet_Ioi)
  have h2 : μ.restrict Ω ({y | s < f y} ∪ {y | t < g y}) ≤ M :=
    (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ Ω)
  calc a + b = μ.restrict Ω ({y | s < f y} ∩ {y | t < g y}) +
          μ.restrict Ω ({y | s < f y} ∪ {y | t < g y}) := by rw [← h1, add_comm]
    _ ≤ μ.restrict Ω ({y | s < f y} ∩ {y | t < g y}) + M := by gcongr

/-- **Lower Hardy–Littlewood rearrangement inequality (`∫⁻`).** On a finite-measure null-measurable
domain `Ω` in a nontrivial finite-dimensional real normed space with additive Haar measure `μ`,
pairing the symmetric increasing rearrangement `f_*` with the symmetric decreasing rearrangement
`g*` minimizes the product integral:
`∫⁻ x in symmetrizedBall μ Ω, symmIncreasingRearr μ Ω f x * symmDecreasingRearr μ Ω g x ∂μ
  ≤ ∫⁻ x in Ω, f x * g x ∂μ`. -/
theorem setLIntegral_symmIncreasingRearr_mul_symmDecreasingRearr_le
    {Ω : Set E} (hΩ : NullMeasurableSet Ω μ) (hΩ_fin : μ Ω ≠ ∞)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω)) (hg : AEMeasurable g (μ.restrict Ω)) :
    ∫⁻ x in symmetrizedBall μ Ω,
        symmIncreasingRearr μ Ω f x * symmDecreasingRearr μ Ω g x ∂μ ≤
      ∫⁻ x in Ω, f x * g x ∂μ := by
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter
      (μ.restrict (symmetrizedBall μ Ω))
      (measurable_symmIncreasingRearr μ Ω f).aemeasurable
      (measurable_symmDecreasingRearr μ Ω g).aemeasurable,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter (μ.restrict Ω) hf hg]
  refine lintegral_mono fun s ↦ lintegral_mono fun t ↦ ?_
  exact addHaar_inter_setOf_lt_symmIncreasingRearr_symmDecreasingRearr_le μ hΩ hΩ_fin hg _ _

/-- **Lower Hardy–Littlewood rearrangement inequality (Bochner integral form).** For nonnegative
real-valued functions `u, v : E → ℝ` on a finite-measure null-measurable domain `Ω` whose product
`u * v` is integrable on `Ω`,
`∫ x in symmetrizedBall μ Ω, (symmIncreasingRearr μ Ω (ENNReal.ofReal ∘ u) x).toReal *
    (symmDecreasingRearr μ Ω (ENNReal.ofReal ∘ v) x).toReal ∂μ ≤ ∫ x in Ω, u x * v x ∂μ`. -/
theorem setIntegral_symmIncreasingRearr_mul_symmDecreasingRearr_le
    {Ω : Set E} (hΩ : NullMeasurableSet Ω μ) (hΩ_fin : μ Ω ≠ ∞)
    {u v : E → ℝ} (hu : AEMeasurable u (μ.restrict Ω)) (hv : AEMeasurable v (μ.restrict Ω))
    (hu_nn : 0 ≤ᵐ[μ.restrict Ω] u) (hv_nn : 0 ≤ᵐ[μ.restrict Ω] v)
    (huv : IntegrableOn (fun x ↦ u x * v x) Ω μ) :
    ∫ x in symmetrizedBall μ Ω,
        (symmIncreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (u y)) x).toReal *
          (symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (v y)) x).toReal ∂μ ≤
      ∫ x in Ω, u x * v x ∂μ := by
  have hle := setLIntegral_symmIncreasingRearr_mul_symmDecreasingRearr_le μ hΩ hΩ_fin
    hu.ennreal_ofReal hv.ennreal_ofReal
  have hprod_eq : (∫⁻ x in Ω, ENNReal.ofReal (u x) * ENNReal.ofReal (v x) ∂μ) =
      ∫⁻ x in Ω, ENNReal.ofReal (u x * v x) ∂μ :=
    lintegral_congr_ae <| by
      filter_upwards [hu_nn, hv_nn] with x hux _; exact (ENNReal.ofReal_mul hux).symm
  have hnn : 0 ≤ᵐ[μ.restrict Ω] fun x ↦ u x * v x :=
    (hu_nn.and hv_nn).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1 h2
  have hprod_fin : (∫⁻ x in Ω, ENNReal.ofReal (u x * v x) ∂μ) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable huv.aestronglyMeasurable hnn).2 huv
  have hlhs_fin : (∫⁻ x in symmetrizedBall μ Ω,
      symmIncreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (u y)) x *
        symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (v y)) x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (hprod_eq ▸ hprod_fin) hle
  have hmeas_prod : Measurable fun x ↦
      symmIncreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (u y)) x *
        symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (v y)) x :=
    (measurable_symmIncreasingRearr μ Ω _).mul (measurable_symmDecreasingRearr μ Ω _)
  simp_rw [← ENNReal.toReal_mul]
  rw [integral_toReal hmeas_prod.aemeasurable (ae_lt_top hmeas_prod hlhs_fin),
    integral_eq_lintegral_of_nonneg_ae hnn huv.aestronglyMeasurable]
  exact ENNReal.toReal_mono hprod_fin (hprod_eq ▸ hle)

end LowerHardyLittlewood

/-! ### Non-Vacuity and Sharpness Witnesses on `(ℝ, volume)` -/

section Witnesses

/-- **Strict-inequality witness for the lower Hardy–Littlewood rearrangement inequality.**
On `Ω = Ioo (0 : ℝ) 2`, taking `f = g = (Ioo 0 1).indicator 1` gives `f * g = (Ioo 0 1).indicator 1`
with integral `1`, whereas `f_*` and `g*` have disjoint supports on `Ω* = Ioo (-1) 1`, yielding
`0 < 1` alongside equimeasurability of `f_*` with `f`. -/
theorem exists_symmIncreasingRearr_mul_symmDecreasingRearr_lt :
    ∃ (Ω : Set ℝ) (f g : ℝ → ℝ≥0∞),
      MeasurableSet Ω ∧ volume Ω ≠ ∞ ∧ Measurable f ∧ Measurable g ∧
      Equimeasurable (symmIncreasingRearr volume Ω f) (volume.restrict (symmetrizedBall volume Ω))
        f (volume.restrict Ω) ∧
      (∫⁻ x in symmetrizedBall volume Ω,
        symmIncreasingRearr volume Ω f x * symmDecreasingRearr volume Ω g x) = 0 ∧
      (∫⁻ x in Ω, f x * g x) = 1 ∧
      (∫⁻ x in symmetrizedBall volume Ω,
        symmIncreasingRearr volume Ω f x * symmDecreasingRearr volume Ω g x) <
        ∫⁻ x in Ω, f x * g x := by
  let Ω : Set ℝ := Ioo 0 2
  let f : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator 1
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ioo
  have hΩ_vol : volume Ω = 2 := by rw [Real.volume_Ioo]; norm_num
  have hΩ_fin : volume Ω ≠ ∞ := by rw [hΩ_vol]; exact ENNReal.ofNat_ne_top
  have hsub_Ioo : Ioo (0 : ℝ) 1 ⊆ Ω := Ioo_subset_Ioo_right (by norm_num)
  have hf_level0 : volume.restrict Ω {y | 0 < f y} = 1 := by
    have hset : {y : ℝ | 0 < f y} = Ioo 0 1 := by
      ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [f, hy]
    rw [hset, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub_Ioo, Real.volume_Ioo]
    norm_num
  have hprod_zero : ∀ x : ℝ,
      symmIncreasingRearr volume Ω f x * symmDecreasingRearr volume Ω f x = 0 := fun x ↦ by
    have hball : volume (ball (0 : ℝ) ‖x‖) = ENNReal.ofReal (2 * |x|) := by
      rw [Real.volume_ball, Real.norm_eq_abs]
    by_cases hx : 2 * |x| < 1
    · have hinc : symmIncreasingRearr volume Ω f x = 0 :=
        nonpos_iff_eq_zero.1 (le_of_not_gt fun hpos ↦ by
          have hval := ((lt_symmIncreasingRearr_iff volume Ω).1 hpos).2
          rw [hΩ_vol, hball, hf_level0, ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_one] at hval
          linarith [(ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hval])
      rw [hinc, zero_mul]
    · have hdec : symmDecreasingRearr volume Ω f x = 0 :=
        nonpos_iff_eq_zero.1 (le_of_not_gt fun hpos ↦ by
          rw [lt_symmDecreasingRearr_iff_restrict volume hΩ_meas.nullMeasurableSet,
            hball, hf_level0, ← ENNReal.ofReal_one] at hpos
          linarith [(ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hpos])
      rw [hdec, mul_zero]
  have hlhs : (∫⁻ x in symmetrizedBall volume Ω,
      symmIncreasingRearr volume Ω f x * symmDecreasingRearr volume Ω f x) = 0 := by
    simp [hprod_zero]
  have hrhs : (∫⁻ x in Ω, f x * f x) = 1 := by
    have hmul : (fun x ↦ f x * f x) = f := by
      ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [f, hx]
    rw [hmul, lintegral_indicator_one measurableSet_Ioo,
      Measure.restrict_apply' hΩ_meas, inter_eq_left.2 hsub_Ioo, Real.volume_Ioo]
    norm_num
  refine ⟨Ω, f, f, hΩ_meas, hΩ_fin, measurable_const.indicator measurableSet_Ioo,
    measurable_const.indicator measurableSet_Ioo,
    equimeasurable_symmIncreasingRearr volume hΩ_fin f, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; exact zero_lt_one

/-- **Equality witness for the lower Hardy–Littlewood rearrangement inequality.**
On `Ω = Ioo (0 : ℝ) 2`, taking `f = 1` and `g = (Ioo 0 1).indicator 1` achieves positive equality
`1 = 1` between `∫⁻ x in Ω*, f_* x * g* x` and `∫⁻ x in Ω, f x * g x`. -/
theorem exists_symmIncreasingRearr_mul_symmDecreasingRearr_eq :
    ∃ (Ω : Set ℝ) (f g : ℝ → ℝ≥0∞),
      MeasurableSet Ω ∧ volume Ω ≠ ∞ ∧ Measurable f ∧ Measurable g ∧
      0 < (∫⁻ x in Ω, f x * g x) ∧
      (∫⁻ x in symmetrizedBall volume Ω,
        symmIncreasingRearr volume Ω f x * symmDecreasingRearr volume Ω g x) =
        ∫⁻ x in Ω, f x * g x := by
  let Ω : Set ℝ := Ioo 0 2
  let f : ℝ → ℝ≥0∞ := fun _ ↦ 1
  let g : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator 1
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ioo
  have hΩ_vol : volume Ω = 2 := by rw [Real.volume_Ioo]; norm_num
  have hΩ_fin : volume Ω ≠ ∞ := by rw [hΩ_vol]; exact ENNReal.ofNat_ne_top
  have hsub_Ioo : Ioo (0 : ℝ) 1 ⊆ Ω := Ioo_subset_Ioo_right (by norm_num)
  have hlhs : (∫⁻ x in symmetrizedBall volume Ω,
      symmIncreasingRearr volume Ω f x * symmDecreasingRearr volume Ω g x) =
      ∫⁻ x in Ω, f x * g x := by
    calc ∫⁻ x in symmetrizedBall volume Ω,
            symmIncreasingRearr volume Ω f x * symmDecreasingRearr volume Ω g x
        = ∫⁻ x in symmetrizedBall volume Ω, symmDecreasingRearr volume Ω g x := by
          refine lintegral_congr_ae ?_
          filter_upwards [symmIncreasingRearr_const_ae volume hΩ_fin 1] with x hx
          rw [hx, one_mul]
      _ = ∫⁻ x in Ω, g x := setLIntegral_symmDecreasingRearr volume hΩ_meas.nullMeasurableSet
          (measurable_const.indicator measurableSet_Ioo).aemeasurable
      _ = ∫⁻ x in Ω, f x * g x := by simp [f]
  have hrhs : (∫⁻ x in Ω, f x * g x) = 1 := by
    simp only [f, one_mul, g]
    rw [lintegral_indicator_one measurableSet_Ioo,
      Measure.restrict_apply' hΩ_meas, inter_eq_left.2 hsub_Ioo, Real.volume_Ioo]
    norm_num
  refine ⟨Ω, f, g, hΩ_meas, hΩ_fin, measurable_const,
    measurable_const.indicator measurableSet_Ioo, by rw [hrhs]; exact zero_lt_one, hlhs⟩

end Witnesses

end MeasureTheory
