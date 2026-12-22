module

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Pareto Exponent Measures and Upper-Ray Vague Convergence on `(0, ∞]`

This module characterizes compact subsets and local finiteness on `Set.Ioi (0 : ℝ≥0∞)`, constructs
compactly supported trapezoid cutoffs and squared-radius weightings, introduces the Pareto exponent
measure `paretoRayMeasure α` (`paretoRayLFMeasure α hα`) with exact tail and second-moment
formulas, and proves an upper-ray criterion for vague convergence along arbitrary filters.

## Main declarations

* `MeasureTheory.isCompact_Ici_Ioi_ennreal`, `MeasureTheory.isCompact_Icc_real_to_Ioi_ennreal`,
  `MeasureTheory.isLocallyFiniteMeasure_Ioi_ennreal_iff`: compact intervals and local finiteness.
* `MeasureTheory.realToIoiENNReal`, `MeasureTheory.rayTrapezoid`, `MeasureTheory.raySqMul`:
  positive-real embedding, trapezoid cutoffs, and squared-radius weightings on `(0, ∞]`.
* `MeasureTheory.paretoRayMeasure`, `MeasureTheory.paretoRayLFMeasure`,
  `MeasureTheory.paretoRayMeasure_singleton`, `MeasureTheory.paretoRayMeasure_Ici`,
  `MeasureTheory.paretoRayMeasure_Ioi`, `MeasureTheory.isLocallyFiniteMeasure_paretoRayMeasure`,
  `MeasureTheory.setIntegral_sq_paretoRayMeasure_Icc`,
  `MeasureTheory.setLIntegral_sq_paretoRayMeasure_Icc`,
  `MeasureTheory.setIntegral_sq_paretoRayMeasure_Ici`,
  `MeasureTheory.setLIntegral_sq_paretoRayMeasure_Ici`: Pareto exponent measures and moments.
* `MeasureTheory.LocallyFiniteMeasure.exists_Ioo_realToIoiENNReal_measure_eq_zero`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_Ioi_ennreal_of_forall_Ici`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_Ioi_ennreal_of_forall_measure_Ici`: upper-ray vague
  convergence criterion on `(0, ∞]`.

## References

* Mihyun Kim, Piotr Kokoszka, *Extremal correlation coefficient for functional data*,
  arXiv:2405.17318 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

section PositiveRay

private abbrev Ray : Type := Set.Ioi (0 : ℝ≥0∞)

local instance instLocallyCompactSpaceIoiENNReal : LocallyCompactSpace (Set.Ioi (0 : ℝ≥0∞)) :=
  isOpen_Ioi.locallyCompactSpace

/-! ### 1. Compact subsets, local finiteness, and cutoffs on `(0, ∞]` -/

/-- Any upper closed ray `{x : Set.Ioi (0 : ℝ≥0∞) | a ≤ x}` is compact in `Set.Ioi (0 : ℝ≥0∞)`. -/
theorem isCompact_Ici_Ioi_ennreal (a : Set.Ioi (0 : ℝ≥0∞)) :
    IsCompact {x : Set.Ioi (0 : ℝ≥0∞) | a ≤ x} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have him : ((↑) : Ray → ℝ≥0∞) '' {x : Ray | a ≤ x} = Set.Icc a.val (⊤ : ℝ≥0∞) := by
    ext y; simp only [mem_image, mem_ofPred_eq, mem_Icc, Subtype.exists]
    exact ⟨fun ⟨_, _, hax, h⟩ ↦ h ▸ ⟨hax, le_top⟩,
      fun ⟨hay, _⟩ ↦ ⟨y, lt_of_lt_of_le a.property hay, hay, rfl⟩⟩
  exact him ▸ isCompact_Icc

/-- Every closed bounded real interval `[a, b]` with `0 < a` embeds as a compact subset of
`Set.Ioi (0 : ℝ≥0∞)`. -/
theorem isCompact_Icc_real_to_Ioi_ennreal {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCompact {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have him : ((↑) : Ray → ℝ≥0∞) '' {x : Ray | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b} =
      Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b) := by
    ext y; simp only [mem_image, mem_ofPred_eq, mem_Icc, Subtype.exists]
    exact ⟨fun ⟨_, _, hxy, h⟩ ↦ h ▸ hxy,
      fun ⟨hay, hyb⟩ ↦ ⟨y, (ENNReal.ofReal_pos.mpr ha).trans_le hay, ⟨hay, hyb⟩, rfl⟩⟩
  exact him ▸ isCompact_Icc

/-- A measure on `Set.Ioi (0 : ℝ≥0∞)` is locally finite iff every upper ray `{x | a ≤ x}` has
finite measure. -/
theorem isLocallyFiniteMeasure_Ioi_ennreal_iff {μ : Measure (Set.Ioi (0 : ℝ≥0∞))} :
    IsLocallyFiniteMeasure μ ↔ ∀ a : Set.Ioi (0 : ℝ≥0∞), μ {x | a ≤ x} < ∞ := by
  refine ⟨fun _ a ↦ (isCompact_Ici_Ioi_ennreal a).measure_lt_top, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  have ha_pos : 0 < min (1 : ℝ≥0∞) (x.val / 2) := lt_min one_pos (ENNReal.half_pos x.property.ne')
  have ha_lt : min (1 : ℝ≥0∞) (x.val / 2) < x.val := by
    rcases eq_or_ne x.val ∞ with hx_top | hx_ne
    · exact hx_top ▸ (min_le_left _ _).trans_lt ENNReal.one_lt_top
    · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self x.property.ne' hx_ne)
  let a : Ray := ⟨min (1 : ℝ≥0∞) (x.val / 2), ha_pos⟩
  have hsub : {y : Ray | a < y} ⊆ {y : Ray | a ≤ y} := fun _ (hy : a < _) ↦ le_of_lt hy
  exact ⟨{y : Ray | a < y}, (isOpen_lt continuous_const continuous_id).mem_nhds ha_lt,
    (measure_mono hsub).trans_lt (h a)⟩

/-- Measurable embedding of positive reals into `Set.Ioi (0 : ℝ≥0∞)` sending `r ≤ 0` to `∞`. -/
def realToIoiENNReal (r : ℝ) : Set.Ioi (0 : ℝ≥0∞) :=
  if hr : 0 < r then ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr⟩ else ⟨⊤, WithTop.top_pos⟩

/-- Definitional unfolding of `MeasureTheory.realToIoiENNReal`. -/
theorem realToIoiENNReal_def (r : ℝ) : realToIoiENNReal r =
    if hr : 0 < r then ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr⟩
    else ⟨⊤, WithTop.top_pos⟩ := by rfl

/-- Evaluation of `MeasureTheory.realToIoiENNReal` on a positive real number. -/
@[simp, grind =]
theorem realToIoiENNReal_of_pos {r : ℝ} (hr : 0 < r) :
    realToIoiENNReal r = ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr⟩ := by
  rw [realToIoiENNReal_def]; split_ifs; rfl

/-- Evaluation of `MeasureTheory.realToIoiENNReal` on a nonpositive real number. -/
@[simp, grind =]
theorem realToIoiENNReal_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    realToIoiENNReal r = ⟨⊤, WithTop.top_pos⟩ := by
  rw [realToIoiENNReal_def]; split_ifs with h
  · exact absurd h (not_lt.mpr hr)
  · rfl

/-- Recovering a positive real number via `ENNReal.toReal` from `MeasureTheory.realToIoiENNReal`. -/
@[grind =]
theorem toReal_val_realToIoiENNReal_of_pos {r : ℝ} (hr : 0 < r) :
    (realToIoiENNReal r).val.toReal = r := by
  rw [realToIoiENNReal_of_pos hr, ENNReal.toReal_ofReal hr.le]

/-- `MeasureTheory.realToIoiENNReal` is measurable. -/
@[fun_prop]
theorem measurable_realToIoiENNReal : Measurable realToIoiENNReal := by
  refine Measurable.subtype_mk ?_
  have hval : (fun r : ℝ ↦ (realToIoiENNReal r).val) = fun r ↦ if 0 < r then .ofReal r else ⊤ := by
    ext r; by_cases hr : 0 < r <;> simp [hr, not_lt.mp]
  change Measurable (fun r : ℝ ↦ (realToIoiENNReal r).val)
  exact hval ▸ Measurable.ite measurableSet_Ioi ENNReal.continuous_ofReal.measurable
    measurable_const

private lemma rayTrapezoid_raw_eq_zero {l₀ l₁ u₁ u₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁)
    (hlu : l₁ ≤ u₁) (hu : u₁ < u₀) {x : Ray}
    (hx : ¬ (ENNReal.ofReal l₀ ≤ x.val ∧ x.val ≤ ENNReal.ofReal u₀)) :
    max 0 (min 1 (min
      ((ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val - l₀) / (l₁ - l₀))
      ((u₀ - ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val) / (u₀ - u₁)))) = 0 := by
  rcases not_and_or.mp hx with hx_lt | hx_gt
  · have hx_le : x.val ≤ ENNReal.ofReal l₀ := (not_le.mp hx_lt).le
    have hle : x.val ≤ ENNReal.ofReal (u₀ + 1) :=
        hx_le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    rw [ENNReal.truncateToReal_eq_toReal ENNReal.ofReal_ne_top hle]
    have hx_le_l0 : x.val.toReal ≤ l₀ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx_le).trans_eq (ENNReal.toReal_ofReal hl₀.le)
    have hneg : (x.val.toReal - l₀) / (l₁ - l₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx_le_l0) (sub_nonneg.mpr hl.le)
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hneg))
  · have hx_ge : ENNReal.ofReal u₀ ≤ x.val := (not_le.mp hx_gt).le
    have hu0_le : u₀ ≤ ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val := by
      by_cases hle : x.val ≤ ENNReal.ofReal (u₀ + 1)
      · rw [ENNReal.truncateToReal_eq_toReal ENNReal.ofReal_ne_top hle,
          ← ENNReal.toReal_ofReal (by linarith : 0 ≤ u₀)]
        exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) hx_ge
      · rw [ENNReal.truncateToReal, min_eq_left (not_le.mp hle).le,
          ENNReal.toReal_ofReal (by linarith)]; linarith
    have hneg : (u₀ - ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val) / (u₀ - u₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu0_le) (sub_nonneg.mpr hu.le)
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hneg))

/-- Compactly supported piecewise-linear trapezoid cutoff on `Set.Ioi (0 : ℝ≥0∞)` supported in
`[l₀, u₀]` and equal to `1` on `[l₁, u₁]` when `0 < l₀ < l₁ ≤ u₁ < u₀`. -/
def rayTrapezoid (l₀ l₁ u₁ u₀ : ℝ) (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hlu : l₁ ≤ u₁) (hu : u₁ < u₀) :
    C_c(Set.Ioi (0 : ℝ≥0∞), ℝ) :=
  ⟨⟨fun x ↦ max 0 (min 1 (min
      ((ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val - l₀) / (l₁ - l₀))
      ((u₀ - ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val) / (u₀ - u₁)))), by
    have ht : Continuous (fun x : Ray ↦ ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val) :=
      (ENNReal.continuous_truncateToReal ENNReal.ofReal_ne_top).comp continuous_subtypeVal
    exact continuous_const.max (continuous_const.min
      (((ht.sub continuous_const).div_const _).min ((continuous_const.sub ht).div_const _)))⟩, by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc_real_to_Ioi_ennreal hl₀ u₀) fun x hx ↦ ?_
    by_contra hxS; exact hx (rayTrapezoid_raw_eq_zero hl₀ hl hlu hu hxS)⟩

/-- Definitional unfolding of `MeasureTheory.rayTrapezoid`. -/
theorem rayTrapezoid_def (l₀ l₁ u₁ u₀ : ℝ) (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hlu : l₁ ≤ u₁)
    (hu : u₁ < u₀) : (rayTrapezoid l₀ l₁ u₁ u₀ hl₀ hl hlu hu : Set.Ioi (0 : ℝ≥0∞) → ℝ) = fun x ↦
      max 0 (min 1 (min ((ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val - l₀) / (l₁ - l₀))
        ((u₀ - ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val) / (u₀ - u₁)))) := by rfl

/-- Pointwise evaluation of `MeasureTheory.rayTrapezoid`. -/
theorem rayTrapezoid_apply (l₀ l₁ u₁ u₀ : ℝ) (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hlu : l₁ ≤ u₁)
    (hu : u₁ < u₀) (x : Set.Ioi (0 : ℝ≥0∞)) : rayTrapezoid l₀ l₁ u₁ u₀ hl₀ hl hlu hu x =
      max 0 (min 1 (min ((ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val - l₀) / (l₁ - l₀))
        ((u₀ - ENNReal.truncateToReal (ENNReal.ofReal (u₀ + 1)) x.val) / (u₀ - u₁)))) := by rfl

/-- `MeasureTheory.rayTrapezoid` is everywhere nonnegative. -/
theorem rayTrapezoid_nonneg {l₀ l₁ u₁ u₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hlu : l₁ ≤ u₁)
    (hu : u₁ < u₀) (x : Set.Ioi (0 : ℝ≥0∞)) : 0 ≤ rayTrapezoid l₀ l₁ u₁ u₀ hl₀ hl hlu hu x := by
  rw [rayTrapezoid_apply]; exact le_max_left _ _

/-- `MeasureTheory.rayTrapezoid` is everywhere bounded above by `1`. -/
theorem rayTrapezoid_le_one {l₀ l₁ u₁ u₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hlu : l₁ ≤ u₁)
    (hu : u₁ < u₀) (x : Set.Ioi (0 : ℝ≥0∞)) : rayTrapezoid l₀ l₁ u₁ u₀ hl₀ hl hlu hu x ≤ 1 := by
  rw [rayTrapezoid_apply]; exact max_le zero_le_one (min_le_left _ _)

/-- `MeasureTheory.rayTrapezoid` equals `1` on `[l₁, u₁]`. -/
theorem rayTrapezoid_eq_one {l₀ l₁ u₁ u₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hlu : l₁ ≤ u₁)
    (hu : u₁ < u₀) {x : Set.Ioi (0 : ℝ≥0∞)} (hx₁ : ENNReal.ofReal l₁ ≤ x.val)
    (hx₂ : x.val ≤ ENNReal.ofReal u₁) : rayTrapezoid l₀ l₁ u₁ u₀ hl₀ hl hlu hu x = 1 := by
  have hle : x.val ≤ ENNReal.ofReal (u₀ + 1) := hx₂.trans (ENNReal.ofReal_le_ofReal (by linarith))
  rw [rayTrapezoid_apply, ENNReal.truncateToReal_eq_toReal ENNReal.ofReal_ne_top hle]
  have hx_ne : x.val ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx₂
  have hl1_le : l₁ ≤ x.val.toReal := by
    rw [← ENNReal.toReal_ofReal (hl₀.trans hl).le]; exact ENNReal.toReal_mono hx_ne hx₁
  have hu1_ge : x.val.toReal ≤ u₁ := by
    rw [← ENNReal.toReal_ofReal (hl₀.trans hl |>.trans_le hlu).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx₂
  have hL : 1 ≤ (x.val.toReal - l₀) / (l₁ - l₀) := (one_le_div (sub_pos.mpr hl)).mpr (by linarith)
  have hR : 1 ≤ (u₀ - x.val.toReal) / (u₀ - u₁) := (one_le_div (sub_pos.mpr hu)).mpr (by linarith)
  rw [min_eq_left (le_min hL hR), max_eq_right zero_le_one]

/-- The topological support of `MeasureTheory.rayTrapezoid` is contained in `[l₀, u₀]`. -/
theorem tsupport_rayTrapezoid_subset {l₀ l₁ u₁ u₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁)
    (hlu : l₁ ≤ u₁) (hu : u₁ < u₀) : tsupport (rayTrapezoid l₀ l₁ u₁ u₀ hl₀ hl hlu hu) ⊆
      {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal l₀ ≤ x.val ∧ x.val ≤ ENNReal.ofReal u₀} := by
  refine closure_minimal (fun x hx ↦ ?_)
    ((isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const))
  by_contra hxS; rw [Function.mem_support, rayTrapezoid_apply] at hx
  exact hx (rayTrapezoid_raw_eq_zero hl₀ hl hlu hu hxS)

/-- Weighting a compactly supported cutoff `χ` on `Set.Ioi (0 : ℝ≥0∞)` supported in `[a₀, b₀]` by
`r ↦ r.1.toReal ^ 2` yields a compactly supported continuous function. -/
def raySqMul (χ : C_c(Set.Ioi (0 : ℝ≥0∞), ℝ)) {a₀ b₀ : ℝ}
    (hsupp : tsupport χ ⊆
      {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a₀ ≤ x.val ∧ x.val ≤ ENNReal.ofReal b₀}) :
    C_c(Set.Ioi (0 : ℝ≥0∞), ℝ) :=
  ⟨⟨fun x ↦ x.val.toReal ^ 2 * χ x, by
    have heq : (fun x : Ray ↦ x.val.toReal ^ 2 * χ x) =
        fun x ↦ (ENNReal.truncateToReal (ENNReal.ofReal b₀) x.val) ^ 2 * χ x := by
      ext x; by_cases hx : x ∈ tsupport χ
      · rw [ENNReal.truncateToReal_eq_toReal ENNReal.ofReal_ne_top (hsupp hx).2]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [heq]
    exact (((ENNReal.continuous_truncateToReal ENNReal.ofReal_ne_top).comp
      continuous_subtypeVal).pow 2).mul χ.continuous⟩, χ.hasCompactSupport.mul_left⟩

/-- Definitional unfolding of `MeasureTheory.raySqMul`. -/
theorem raySqMul_def (χ : C_c(Set.Ioi (0 : ℝ≥0∞), ℝ)) {a₀ b₀ : ℝ}
    (hsupp : tsupport χ ⊆
      {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a₀ ≤ x.val ∧ x.val ≤ ENNReal.ofReal b₀}) :
    (raySqMul χ hsupp : Set.Ioi (0 : ℝ≥0∞) → ℝ) = fun x ↦ x.val.toReal ^ 2 * χ x := by rfl

/-- Pointwise evaluation of `MeasureTheory.raySqMul`. -/
@[simp, grind =]
theorem raySqMul_apply (χ : C_c(Set.Ioi (0 : ℝ≥0∞), ℝ)) {a₀ b₀ : ℝ}
    (hsupp : tsupport χ ⊆
      {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a₀ ≤ x.val ∧ x.val ≤ ENNReal.ofReal b₀})
    (x : Set.Ioi (0 : ℝ≥0∞)) : raySqMul χ hsupp x = x.val.toReal ^ 2 * χ x := by rfl

/-! ### 2. Pareto exponent measure on `(0, ∞]` -/

/-- Pareto exponent measure of tail index `α` on `(0, ∞]`, obtained as the pushforward of
`(volume.restrict (Set.Ioi 0)).withDensity (fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1)))` along
`MeasureTheory.realToIoiENNReal`. -/
def paretoRayMeasure (α : ℝ) : Measure (Set.Ioi (0 : ℝ≥0∞)) :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1)))).map realToIoiENNReal

/-- Definitional unfolding of `MeasureTheory.paretoRayMeasure`. -/
theorem paretoRayMeasure_def (α : ℝ) : paretoRayMeasure α =
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1)))).map realToIoiENNReal := by rfl

/-- Every singleton `{x}` in `Set.Ioi (0 : ℝ≥0∞)` (including `⟨⊤, _⟩`) has zero
`paretoRayMeasure`. -/
theorem paretoRayMeasure_singleton {α : ℝ} (x : Set.Ioi (0 : ℝ≥0∞)) :
    paretoRayMeasure α {x} = 0 := by
  rw [paretoRayMeasure_def, Measure.map_apply measurable_realToIoiENNReal
    (MeasurableSet.singleton x), withDensity_apply _
    (measurable_realToIoiENNReal (MeasurableSet.singleton x)),
    Measure.restrict_restrict (measurable_realToIoiENNReal (MeasurableSet.singleton x))]
  have hnull : volume (realToIoiENNReal ⁻¹' {x} ∩ Set.Ioi (0 : ℝ)) = 0 := by
    rcases eq_or_ne x.val ⊤ with hx_top | hx_ne
    · have hemp : realToIoiENNReal ⁻¹' {x} ∩ Set.Ioi (0 : ℝ) = ∅ := by
        ext r; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioi,
          mem_empty_iff_false, iff_false, not_and]
        intro hrx hr
        have hval := congrArg Subtype.val hrx
        rw [realToIoiENNReal_of_pos hr, hx_top] at hval; exact ENNReal.ofReal_ne_top hval
      rw [hemp, measure_empty]
    · refine measure_mono_null (fun r ⟨hrx, hr⟩ ↦ ?_) (measure_singleton x.val.toReal)
      have hval := congrArg Subtype.val hrx
      rw [realToIoiENNReal_of_pos hr] at hval
      simp only [mem_singleton_iff]; rw [← hval, ENNReal.toReal_ofReal hr.le]
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]

/-- Restriction of `paretoRayMeasure α` to `[a, ∞]` (`0 < a`) is `a ^ (-α)` times the pushforward
of `ProbabilityTheory.paretoMeasure a α`. -/
theorem paretoRayMeasure_Ioi_eq_smul_paretoMeasure {α a : ℝ} (ha : 0 < a) :
    (paretoRayMeasure α).restrict {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val} =
      ENNReal.ofReal (a ^ (-α)) • (paretoMeasure a α).map realToIoiENNReal := by
  let S : Set Ray := {x | ENNReal.ofReal a ≤ x.val}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_subtypeVal).measurableSet
  have hmem_S {r : ℝ} (hr : 0 < r) : realToIoiENNReal r ∈ S ↔ a ≤ r := by
    dsimp only [S, mem_ofPred_eq]
    exact (realToIoiENNReal_of_pos hr) ▸ ENNReal.ofReal_le_ofReal_iff hr.le
  ext T hT
  rw [Measure.restrict_apply hT, paretoRayMeasure_def,
    Measure.map_apply measurable_realToIoiENNReal (hT.inter hS_meas),
    withDensity_apply _ (measurable_realToIoiENNReal (hT.inter hS_meas)),
    Measure.restrict_restrict (measurable_realToIoiENNReal (hT.inter hS_meas)),
    smul_apply, smul_eq_mul, Measure.map_apply measurable_realToIoiENNReal hT,
    paretoMeasure, withDensity_apply _ (measurable_realToIoiENNReal hT),
    ← lintegral_const_mul _ (TauCeti.Probability.measurable_paretoPDF a α),
    ← lintegral_indicator ((measurable_realToIoiENNReal (hT.inter hS_meas)).inter
      measurableSet_Ioi), ← lintegral_indicator (measurable_realToIoiENNReal hT)]
  refine lintegral_congr fun r ↦ ?_
  by_cases hrT : r ∈ realToIoiENNReal ⁻¹' T <;> by_cases har : a ≤ r
  · have hr : 0 < r := ha.trans_le har
    have hmem_inter : r ∈ realToIoiENNReal ⁻¹' (T ∩ S) ∩ Set.Ioi (0 : ℝ) :=
      ⟨⟨hrT, (hmem_S hr).mpr har⟩, hr⟩
    rw [indicator_of_mem hmem_inter, indicator_of_mem hrT, paretoPDF_of_le har,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    have haa : a ^ (-α) * a ^ α = 1 := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have hpow : r ^ (-(α + 1)) = r ^ (-α - 1) := by ring_nf
    calc α * r ^ (-α - 1) = α * (a ^ (-α) * a ^ α) * r ^ (-α - 1) := by rw [haa, mul_one]
      _ = a ^ (-α) * (α * a ^ α * r ^ (-(α + 1))) := by rw [hpow]; ring
  · have hnot : r ∉ realToIoiENNReal ⁻¹' (T ∩ S) ∩ Set.Ioi (0 : ℝ) :=
      fun ⟨⟨_, hrS⟩, hr⟩ ↦ har ((hmem_S hr).mp hrS)
    rw [indicator_of_notMem hnot, indicator_of_mem hrT, paretoPDF_of_lt (not_le.mp har), mul_zero]
  · rw [indicator_of_notMem
        (fun h : r ∈ realToIoiENNReal ⁻¹' (T ∩ S) ∩ Set.Ioi (0 : ℝ) ↦ hrT h.1.1),
      indicator_of_notMem hrT]
  · rw [indicator_of_notMem
        (fun h : r ∈ realToIoiENNReal ⁻¹' (T ∩ S) ∩ Set.Ioi (0 : ℝ) ↦ hrT h.1.1),
      indicator_of_notMem hrT]

/-- Exact tail measure of `{x | ENNReal.ofReal a ≤ x.1}` under `paretoRayMeasure α` (`0 < α, a`). -/
theorem paretoRayMeasure_Ici {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    paretoRayMeasure α {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val} =
        .ofReal (a ^ (-α)) := by
  have h1 := congrArg (fun μ : Measure Ray ↦ μ Set.univ)
    (paretoRayMeasure_Ioi_eq_smul_paretoMeasure (α := α) ha)
  rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_realToIoiENNReal MeasurableSet.univ, preimage_univ] at h1
  have : IsProbabilityMeasure (paretoMeasure a α) := isProbabilityMeasure_paretoMeasure ha hα
  simpa using h1

/-- Exact open tail measure of `{x | ENNReal.ofReal a < x.1}` under `paretoRayMeasure α`. -/
theorem paretoRayMeasure_Ioi {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    paretoRayMeasure α {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a < x.val} =
        .ofReal (a ^ (-α)) := by
  let pt : Ray := ⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr ha⟩
  have heq : {x : Ray | ENNReal.ofReal a ≤ x.val} =
      {x : Ray | ENNReal.ofReal a < x.val} ∪ {pt} := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, Subtype.ext_iff, pt]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hnull : paretoRayMeasure α {x : Ray | ENNReal.ofReal a ≤ x.val} =
      paretoRayMeasure α {x : Ray | ENNReal.ofReal a < x.val} := by
    rw [heq]; refine le_antisymm ((measure_union_le _ _).trans_eq ?_)
      (measure_mono subset_union_left)
    rw [paretoRayMeasure_singleton pt, add_zero]
  rw [← hnull, paretoRayMeasure_Ici hα ha]

/-- For `0 < α`, `paretoRayMeasure α` is locally finite on `Set.Ioi (0 : ℝ≥0∞)`. -/
theorem isLocallyFiniteMeasure_paretoRayMeasure {α : ℝ} (hα : 0 < α) :
    IsLocallyFiniteMeasure (paretoRayMeasure α) := by
  rw [isLocallyFiniteMeasure_Ioi_ennreal_iff]; intro a
  rcases eq_or_ne a.val ⊤ with ha_top | ha_ne
  · have hset : {x : Ray | a ≤ x} = {a} := by
      ext x; simp only [mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff]
      rw [← Subtype.coe_le_coe, ha_top, top_le_iff]
    rw [hset, paretoRayMeasure_singleton]; exact ENNReal.zero_lt_top
  · have ha_pos : 0 < a.val.toReal := ENNReal.toReal_pos a.property.ne' ha_ne
    have hset : {x : Ray | a ≤ x} = {x : Ray | ENNReal.ofReal a.val.toReal ≤ x.val} := by
      ext x; simp only [mem_ofPred_eq, Subtype.coe_le_coe, ENNReal.ofReal_toReal ha_ne]
    rw [hset, paretoRayMeasure_Ici hα ha_pos]; exact ENNReal.ofReal_lt_top

/-- Bundled locally finite Pareto exponent measure on `(0, ∞]` for `0 < α`. -/
def paretoRayLFMeasure (α : ℝ) (hα : 0 < α) : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) :=
  ⟨paretoRayMeasure α, isLocallyFiniteMeasure_paretoRayMeasure hα⟩

/-- Definitional unfolding of `MeasureTheory.paretoRayLFMeasure`. -/
theorem paretoRayLFMeasure_def (α : ℝ) (hα : 0 < α) :
    paretoRayLFMeasure α hα = ⟨paretoRayMeasure α, isLocallyFiniteMeasure_paretoRayMeasure hα⟩ := by
  rfl

/-- Coercion of `MeasureTheory.paretoRayLFMeasure` to `Measure` equals `paretoRayMeasure`. -/
@[simp, norm_cast, grind =]
theorem paretoRayLFMeasure_toMeasure (α : ℝ) (hα : 0 < α) :
    (paretoRayLFMeasure α hα : Measure (Set.Ioi (0 : ℝ≥0∞))) = paretoRayMeasure α := by rfl

/-- On any compact interval `[a, b]` (`0 < a ≤ b`), `r ↦ r.1.toReal ^ 2` is integrable against
`paretoRayMeasure α` for every `α : ℝ`. -/
theorem integrableOn_sq_paretoRayMeasure_Icc {α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun x : Set.Ioi (0 : ℝ≥0∞) ↦ x.val.toReal ^ 2)
      {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b}
      (paretoRayMeasure α) := by
  let S : Set Ray := {x | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b}
  have hS_meas : MeasurableSet S :=
    ((isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const)).measurableSet
  have hmeas_sq : Measurable (fun x : Ray ↦ x.val.toReal ^ 2) := by fun_prop
  have hfin_S : paretoRayMeasure α S < ∞ := by
    by_cases hα : 0 < α
    · have := isLocallyFiniteMeasure_paretoRayMeasure hα
      exact (isCompact_Icc_real_to_Ioi_ennreal ha b).measure_lt_top
    · rw [paretoRayMeasure_def, Measure.map_apply measurable_realToIoiENNReal hS_meas,
        withDensity_apply _ (measurable_realToIoiENNReal hS_meas),
        Measure.restrict_restrict (measurable_realToIoiENNReal hS_meas)]
      have hzero : ∫⁻ r in realToIoiENNReal ⁻¹' S ∩ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (α * r ^ (-α - 1)) = 0 :=
        (setLIntegral_congr_fun ((measurable_realToIoiENNReal hS_meas).inter measurableSet_Ioi)
          fun r hr ↦ ENNReal.ofReal_eq_zero.mpr
            (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hα) (Real.rpow_nonneg hr.2.le _))).trans
          lintegral_zero
      rw [hzero]; exact ENNReal.zero_lt_top
  refine ⟨hmeas_sq.aestronglyMeasurable.restrict, ?_⟩
  rw [HasFiniteIntegral]
  have hle : (∫⁻ x in S, ‖x.val.toReal ^ 2‖ₑ ∂paretoRayMeasure α) ≤
      ENNReal.ofReal (b ^ 2) * paretoRayMeasure α S := by
    calc ∫⁻ x in S, ‖x.val.toReal ^ 2‖ₑ ∂paretoRayMeasure α
        = ∫⁻ x in S, ENNReal.ofReal (x.val.toReal ^ 2) ∂paretoRayMeasure α :=
          setLIntegral_congr_fun hS_meas fun x _ ↦ by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal (b ^ 2) ∂paretoRayMeasure α := by
          refine setLIntegral_mono_ae' hS_meas (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
          have hxb : x.val.toReal ≤ b := by
            rw [← ENNReal.toReal_ofReal (ha.trans_le hab).le]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.2
          exact sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := x.val)]) hxb
      _ = ENNReal.ofReal (b ^ 2) * paretoRayMeasure α S := setLIntegral_const _ _
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_S)

/-- On `[a, ∞]` (`0 < a`, `2 < α`), `r ↦ r.1.toReal ^ 2` is integrable against
`paretoRayMeasure α`. -/
theorem integrableOn_sq_paretoRayMeasure_Ici {α a : ℝ} (hα : 2 < α) (ha : 0 < a) :
    IntegrableOn (fun x : Set.Ioi (0 : ℝ≥0∞) ↦ x.val.toReal ^ 2)
      {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val} (paretoRayMeasure α) := by
  rw [IntegrableOn, paretoRayMeasure_Ioi_eq_smul_paretoMeasure ha]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_lt_top.ne
  have hmeas : Measurable (fun x : Ray ↦ x.val.toReal ^ 2) := by fun_prop
  rw [integrable_map_measure hmeas.aestronglyMeasurable measurable_realToIoiENNReal.aemeasurable]
  refine ((TauCeti.Probability.integrable_sq_paretoMeasure_iff ha (by linarith)).mpr hα).congr ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici a α] with r hr
  dsimp only [Function.comp_apply]; rw [toReal_val_realToIoiENNReal_of_pos (ha.trans_le hr)]

/-- Exact second-moment Bochner integral of `paretoRayMeasure α` on `[a, ∞]` (`2 < α`, `0 < a`). -/
theorem setIntegral_sq_paretoRayMeasure_Ici {α a : ℝ} (hα : 2 < α) (ha : 0 < a) :
    ∫ x in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤
        x.val}, x.val.toReal ^ 2 ∂paretoRayMeasure α =
      α / (α - 2) * a ^ (2 - α) := by
  have hmeas : Measurable (fun x : Ray ↦ x.val.toReal ^ 2) := by fun_prop
  rw [paretoRayMeasure_Ioi_eq_smul_paretoMeasure ha, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le _), smul_eq_mul,
    integral_map measurable_realToIoiENNReal.aemeasurable hmeas.aestronglyMeasurable]
  have hcongr : ∫ r : ℝ, (realToIoiENNReal r).val.toReal ^ 2 ∂paretoMeasure a α =
      ∫ r : ℝ, r ^ 2 ∂paretoMeasure a α := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici a α] with r hr
    rw [toReal_val_realToIoiENNReal_of_pos (ha.trans_le hr)]
  rw [hcongr, TauCeti.Probability.integral_pow_paretoMeasure ha (n := 2) (by exact_mod_cast hα),
    Nat.cast_ofNat]
  have hpow : a ^ (-α) * a ^ (2 : ℕ) = a ^ (2 - α) := by
    rw [show a ^ (2 : ℕ) = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_add ha]; congr 1; ring
  calc a ^ (-α) * (α * a ^ 2 / (α - 2)) = α / (α - 2) * (a ^ (-α) * a ^ (2 : ℕ)) := by ring
    _ = α / (α - 2) * a ^ (2 - α) := by rw [hpow]

/-- Exact second-moment `lintegral` of `paretoRayMeasure α` on `[a, ∞]` for `2 < α` and `0 < a`. -/
theorem setLIntegral_sq_paretoRayMeasure_Ici {α a : ℝ} (hα : 2 < α) (ha : 0 < a) :
    ∫⁻ x in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val},
        ENNReal.ofReal (x.val.toReal ^ 2) ∂paretoRayMeasure α =
      ENNReal.ofReal (α / (α - 2) * a ^ (2 - α)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_paretoRayMeasure_Ici hα ha)
    (ae_of_all _ fun _ ↦ sq_nonneg _), setIntegral_sq_paretoRayMeasure_Ici hα ha]

/-- Exact second-moment Bochner integral of `paretoRayMeasure α` on `[a, b]` (`2 < α`, `0 < a`). -/
theorem setIntegral_sq_paretoRayMeasure_Icc {α a b : ℝ} (hα : 2 < α) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
        x.val.toReal ^ 2 ∂paretoRayMeasure α =
      α / (α - 2) * (a ^ (2 - α) - b ^ (2 - α)) := by
  have hb : 0 < b := ha.trans_le hab
  let f : Ray → ℝ := fun x ↦ x.val.toReal ^ 2
  let S : Set Ray := {x | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b}
  let B : Set Ray := {x | ENNReal.ofReal b < x.val}
  let B' : Set Ray := {x | ENNReal.ofReal b ≤ x.val}
  let A : Set Ray := {x | ENNReal.ofReal a ≤ x.val}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt continuous_const continuous_subtypeVal).measurableSet
  have hint_B' : IntegrableOn f B' (paretoRayMeasure α) :=
    integrableOn_sq_paretoRayMeasure_Ici hα hb
  have hint_B : IntegrableOn f B (paretoRayMeasure α) :=
    hint_B'.mono_set fun _ (hx : ENNReal.ofReal b < _) ↦ le_of_lt hx
  have hA_eq : S ∪ B = A := by
    ext x; simp only [S, B, A, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left fun hlt ↦ (ENNReal.ofReal_le_ofReal hab).trans hlt.le,
      fun hax ↦ (le_or_gt x.val (ENNReal.ofReal b)).imp (fun hxb ↦ ⟨hax, hxb⟩) id⟩
  have hB'_eq : B ∪ {realToIoiENNReal b} = B' := by
    ext x; simp only [B, B', mem_union, mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff,
      realToIoiENNReal_of_pos hb]
    exact (or_congr_right eq_comm).trans le_iff_lt_or_eq.symm
  have hdisj_SB : Disjoint S B := Set.disjoint_left.mpr fun _ hx hxb ↦ hx.2.not_gt hxb
  have h1 : ∫ x in A, f x ∂paretoRayMeasure α =
      (∫ x in S, f x ∂paretoRayMeasure α) + ∫ x in B, f x ∂paretoRayMeasure α := by
    rw [← hA_eq, setIntegral_union hdisj_SB hB_meas (integrableOn_sq_paretoRayMeasure_Icc ha hab)
      hint_B]
  have hpt_mem : realToIoiENNReal b ∈ B' := by simp [B', realToIoiENNReal_of_pos hb]
  have hdisj_Bb : Disjoint B {realToIoiENNReal b} :=
    Set.disjoint_singleton_right.mpr fun h ↦ by simp [B, realToIoiENNReal_of_pos hb] at h
  have h2 : ∫ x in B', f x ∂paretoRayMeasure α = ∫ x in B, f x ∂paretoRayMeasure α := by
    rw [← hB'_eq, setIntegral_union hdisj_Bb (MeasurableSet.singleton _) hint_B
      (hint_B'.mono_set (Set.singleton_subset_iff.mpr hpt_mem)),
      setIntegral_measure_zero f (paretoRayMeasure_singleton _), add_zero]
  rw [← h2, setIntegral_sq_paretoRayMeasure_Ici hα ha,
    setIntegral_sq_paretoRayMeasure_Ici hα hb] at h1
  linarith

/-- Exact second-moment `lintegral` of `paretoRayMeasure α` on `[a, b]` (`2 < α`, `0 < a ≤ b`). -/
theorem setLIntegral_sq_paretoRayMeasure_Icc {α a b : ℝ} (hα : 2 < α) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ x in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
        ENNReal.ofReal (x.val.toReal ^ 2) ∂paretoRayMeasure α =
      ENNReal.ofReal (α / (α - 2) * (a ^ (2 - α) - b ^ (2 - α))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_paretoRayMeasure_Icc ha hab)
    (ae_of_all _ fun _ ↦ sq_nonneg _), setIntegral_sq_paretoRayMeasure_Icc hα ha hab]

/-- Specialization of `setLIntegral_sq_paretoRayMeasure_Ici` at `α = 3`, `a = 1`. -/
theorem setLIntegral_sq_paretoRayMeasure_Ici_three_one :
    ∫⁻ x in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val},
        ENNReal.ofReal (x.val.toReal ^ 2) ∂paretoRayMeasure 3 = 3 := by
  have h := setLIntegral_sq_paretoRayMeasure_Ici (α := 3) (a := 1) (by norm_num) one_pos
  rw [ENNReal.ofReal_one] at h; rw [h]; norm_num

/-- Specialization of `setIntegral_sq_paretoRayMeasure_Ici` at `α = 3`, `a = 1`. -/
theorem setIntegral_sq_paretoRayMeasure_Ici_three_one :
    ∫ x in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val},
        x.val.toReal ^ 2 ∂paretoRayMeasure 3 = 3 := by
  have h := setIntegral_sq_paretoRayMeasure_Ici (α := 3) (a := 1) (by norm_num) one_pos
  rw [ENNReal.ofReal_one] at h; rw [h]; norm_num

/-! ### 3. Upper-ray criterion for vague convergence on `(0, ∞]` -/

namespace LocallyFiniteMeasure

section UpperRayVague

/-- Every nonempty open real interval `(a, b)` with `0 ≤ a < b` contains a threshold `r` whose
singleton `realToIoiENNReal r` has zero measure under `γ`. -/
theorem exists_Ioo_realToIoiENNReal_measure_eq_zero
    (γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) {realToIoiENNReal r} = 0 := by
  let a₁ : ℝ := (a + b) / 2
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith
  have ha₁_lt : a₁ < b := by dsimp only [a₁]; linarith
  have ha_lt_a₁ : a < a₁ := by dsimp only [a₁]; linarith
  let S : Set Ray := {x | realToIoiENNReal a₁ ≤ x}
  let ν : Measure Ray := (γ : Measure Ray).restrict S
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Ici_Ioi_ennreal _).measure_lt_top⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun r : Set.Ioo a₁ b ↦
      ({realToIoiENNReal r.val} : Set Ray)) := fun r₁ r₂ hne ↦
    Set.disjoint_singleton.mpr fun heq ↦ hne <| Subtype.ext <| by
      have hval := congrArg (fun x : Ray ↦ x.val.toReal) heq
      simpa [toReal_val_realToIoiENNReal_of_pos (ha₁_pos.trans r₁.property.1),
        toReal_val_realToIoiENNReal_of_pos (ha₁_pos.trans r₂.property.1)] using hval
  have hcnt_sub : {r : Set.Ioo a₁ b | 0 < ν {realToIoiENNReal r.val}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ MeasurableSet.singleton _) hdisj
  by_contra hnot; push Not at hnot
  have himg : Subtype.val '' {r : Set.Ioo a₁ b | 0 < ν {realToIoiENNReal r.val}} =
      Set.Ioo a₁ b := by
    ext r; simp only [mem_image, mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨_, hr, _, h⟩ ↦ h ▸ hr, fun hr ↦ ⟨r, hr, ?_, rfl⟩⟩
    have hmem : realToIoiENNReal r ∈ S := by
      dsimp only [S, mem_ofPred_eq]
      rw [← Subtype.coe_le_coe, realToIoiENNReal_of_pos ha₁_pos,
        realToIoiENNReal_of_pos (ha₁_pos.trans hr.1)]
      exact ENNReal.ofReal_le_ofReal hr.1.le
    rw [Measure.restrict_apply (MeasurableSet.singleton _),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hmem), pos_iff_ne_zero]
    exact hnot r ⟨ha_lt_a₁.trans hr.1, hr.2⟩
  exact (Cardinal.Real.Ioo_countable_iff.mp (himg ▸ hcnt_sub.image Subtype.val)).not_gt ha₁_lt

private lemma exists_pos_lower_bound_of_compactlySupported (f : C_c(Ray, ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Ray, x.val < ENNReal.ofReal a → f x = 0 := by
  let K : Set ℝ≥0∞ := Subtype.val '' tsupport f
  have hK_comp : IsCompact K := f.hasCompactSupport.image continuous_subtypeVal
  by_cases hKne : K.Nonempty
  · obtain ⟨_, ⟨x₀, _, rfl⟩, hm_lb⟩ := hK_comp.exists_isLeast hKne
    rcases eq_or_ne x₀.val ⊤ with htop | hne
    · refine ⟨1, one_pos, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
      have hle : x₀.val ≤ x.val := hm_lb ⟨x, hmem, rfl⟩
      rw [htop, top_le_iff] at hle; rw [hle] at hx; exact not_top_lt hx
    · have hm_pos : 0 < x₀.val.toReal := ENNReal.toReal_pos x₀.property.ne' hne
      refine ⟨x₀.val.toReal / 2, half_pos hm_pos,
        fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
      have hlt : ENNReal.ofReal (x₀.val.toReal / 2) < x₀.val := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (half_lt_self hm_pos)
      exact not_lt_of_ge (hm_lb ⟨x, hmem, rfl⟩) (hx.trans hlt)
  · exact ⟨1, one_pos, fun x _ ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
      hKne ⟨x.val, x, hmem, rfl⟩⟩

private lemma exists_threshold_near_top (f : C_c(Ray, ℝ)) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ M₀ : ℝ, a < M₀ ∧ 0 < M₀ ∧ ∀ x : Ray, ENNReal.ofReal M₀ ≤ x.val →
      |f x - f ⟨⊤, WithTop.top_pos⟩| < ε := by
  have hcont : {x : Ray | |f x - f ⟨⊤, WithTop.top_pos⟩| < ε} ∈ 𝓝 (⟨⊤, WithTop.top_pos⟩ : Ray) :=
    Filter.mem_of_superset (f.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (f ⟨⊤, WithTop.top_pos⟩) hε)) fun _ hx ↦ by
      simpa [Real.dist_eq] using Metric.mem_ball.mp hx
  rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hcont
  obtain ⟨V, hV_top, hV_sub⟩ := hcont
  obtain ⟨b, hb_lt, hb_sub⟩ := ENNReal.nhds_top_basis.mem_iff.mp hV_top
  let M₀ : ℝ := max (max 1 (a + 1)) (b.toReal + 1)
  have hM₀_gt_a : a < M₀ :=
    lt_of_lt_of_le (lt_add_one a) ((le_max_right 1 (a + 1)).trans (le_max_left _ _))
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le one_pos ((le_max_left 1 (a + 1)).trans (le_max_left _ _))
  refine ⟨M₀, hM₀_gt_a, hM₀_pos, fun x hx ↦ hV_sub (hb_sub ?_)⟩
  rw [← ENNReal.ofReal_toReal hb_lt.ne]
  exact ((ENNReal.ofReal_lt_ofReal_iff hM₀_pos).mpr
    (lt_of_lt_of_le (lt_add_one b.toReal) (le_max_right _ _))).trans_le hx

private lemma exists_subinterval_index {r : ℕ → ℝ} (hr_mono : ∀ j, r j < r (j + 1)) :
    ∀ m : ℕ, ∀ x : Ray, ENNReal.ofReal (r 0) ≤ x.val → x.val < ENNReal.ofReal (r m) →
      ∃ j < m, ENNReal.ofReal (r j) ≤ x.val ∧ x.val < ENNReal.ofReal (r (j + 1))
  | 0, _, h0, hm => absurd (h0.trans_lt hm) (lt_irrefl _)
  | k + 1, x, h0, hm => by
    by_cases hxk : x.val < ENNReal.ofReal (r k)
    · obtain ⟨j, hj, h1, h2⟩ := exists_subinterval_index hr_mono k x h0 hxk
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · exact ⟨k, Nat.lt_succ_self k, not_lt.mp hxk, hm⟩

private lemma integrable_and_integral_range_sum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℝ) : ∀ m : ℕ, (∀ j < m, Integrable (F j) μ) →
      Integrable (fun x ↦ ∑ j ∈ Finset.range m, F j x) μ ∧
        ∫ x, (∑ j ∈ Finset.range m, F j x) ∂μ = ∑ j ∈ Finset.range m, ∫ x, F j x ∂μ
  | 0, _ => ⟨by simp, by simp⟩
  | k + 1, hF => by
    obtain ⟨hint, heq⟩ :=
      integrable_and_integral_range_sum μ F k (fun j hj ↦ hF j (Nat.lt_succ_of_lt hj))
    have hk := hF k (Nat.lt_succ_self k)
    simp_rw [Finset.sum_range_succ]; exact ⟨hint.add hk, by rw [integral_add hint hk, heq]⟩

private lemma tendsto_range_sum {ι : Type*} {l : Filter ι} (φ : ℕ → ι → ℝ) (L : ℕ → ℝ) :
    ∀ m : ℕ, (∀ j < m, Tendsto (φ j) l (𝓝 (L j))) →
      Tendsto (fun i ↦ ∑ j ∈ Finset.range m, φ j i) l (𝓝 (∑ j ∈ Finset.range m, L j))
  | 0, _ => by simp [tendsto_const_nhds]
  | k + 1, hφ => by
    simp_rw [Finset.sum_range_succ]
    exact (tendsto_range_sum φ L k (fun j hj ↦ hφ j (Nat.lt_succ_of_lt hj))).add
      (hφ k (Nat.lt_succ_self k))

private lemma exists_null_grid (γ : LocallyFiniteMeasure Ray) {a M₀ δ : ℝ}
    (ha : 0 < a) (hM₀ : a < M₀) (hδ : 0 < δ) :
    ∃ (m : ℕ) (r : ℕ → ℝ), a / 2 < r 0 ∧ r 0 < a ∧ M₀ < r m ∧ r m < M₀ + 2 ∧
      StrictMono r ∧ (∀ j, r (j + 1) - r j < δ) ∧
      (∀ j, (γ : Measure Ray) {realToIoiENNReal (r j)} = 0) := by
  let h : ℝ := min (a / 4) (min (1 / 2) (δ / 3))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hh_a : h ≤ a / 4 := min_le_left _ _
  have hh_half : h ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_δ : h ≤ δ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hcell (j : ℕ) :
      ∃ t ∈ Set.Ioo (a / 2 + ((j : ℝ) + 1) * h - h / 3) (a / 2 + ((j : ℝ) + 1) * h + h / 3),
        (γ : Measure Ray) {realToIoiENNReal t} = 0 :=
    exists_Ioo_realToIoiENNReal_measure_eq_zero γ
      (by have := mul_nonneg (Nat.cast_nonneg j) hh_pos.le; linarith) (by linarith)
  let r : ℕ → ℝ := fun j ↦ (hcell j).choose
  have hr_spec (j : ℕ) :
      r j ∈ Set.Ioo (a / 2 + ((j : ℝ) + 1) * h - h / 3) (a / 2 + ((j : ℝ) + 1) * h + h / 3) ∧
        (γ : Measure Ray) {realToIoiENNReal (r j)} = 0 := (hcell j).choose_spec
  have hr_step (j : ℕ) : r j < r (j + 1) := by
    have h1 := (hr_spec j).1.2; have h2 := (hr_spec (j + 1)).1.1; push_cast at h2; linarith
  have hr_mesh (j : ℕ) : r (j + 1) - r j < δ := by
    have h1 := (hr_spec j).1.1; have h2 := (hr_spec (j + 1)).1.2; push_cast at h2; linarith
  let m : ℕ := Nat.floor ((M₀ - a / 2) / h) + 1
  have hm_lo : (M₀ - a / 2) / h < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  have hm_hi : (m : ℝ) ≤ (M₀ - a / 2) / h + 1 := by
    dsimp [m]; push_cast
    linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ M₀ - a / 2) hh_pos.le)]
  have hmh_lo : M₀ - a / 2 < (m : ℝ) * h := (div_lt_iff₀ hh_pos).mp hm_lo
  have hmh_hi : (m : ℝ) * h ≤ M₀ - a / 2 + h := by
    have := mul_le_mul_of_nonneg_right hm_hi hh_pos.le
    rwa [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
  have hr0 := (hr_spec 0).1; have hrm := (hr_spec m).1; push_cast at hr0
  exact ⟨m, r, by linarith [hr0.1], by linarith [hr0.2], by linarith [hrm.1],
    by linarith [hrm.2], strictMono_nat_of_lt_succ hr_step, hr_mesh, fun j ↦ (hr_spec j).2⟩

private lemma exists_step_approx_of_compactlySupported
    (γ : LocallyFiniteMeasure Ray) (f : C_c(Ray, ℝ)) {a a₀ ε' : ℝ} (ha_pos : 0 < a)
    (ha₀_pos : 0 < a₀) (ha₀_hi : a₀ < a / 2)
    (hf_zero : ∀ x : Ray, x.val < ENNReal.ofReal a → f x = 0) (hε'_pos : 0 < ε') :
    ∃ (m : ℕ) (r : ℕ → ℝ) (g : Ray → ℝ),
      (∀ j, 0 < r j ∧ (γ : Measure Ray) {realToIoiENNReal (r j)} = 0) ∧
      (∀ μ : LocallyFiniteMeasure Ray,
        |∫ x, f x ∂(μ : Measure Ray) - ∫ x, g x ∂(μ : Measure Ray)| ≤
          (μ : Measure Ray).real {x : Ray | ENNReal.ofReal a₀ ≤ x.val} * ε') ∧
      (∀ μ : LocallyFiniteMeasure Ray,
        ∫ x, g x ∂(μ : Measure Ray) =
          (μ : Measure Ray).real {x : Ray | ENNReal.ofReal (r 0) ≤ x.val} * f ⟨⊤, WithTop.top_pos⟩ +
            ∑ j ∈ Finset.range m,
              ((μ : Measure Ray).real {x : Ray | ENNReal.ofReal (r j) ≤ x.val} -
                (μ : Measure Ray).real {x : Ray | ENNReal.ofReal (r (j + 1)) ≤ x.val}) *
                (f (realToIoiENNReal (r j)) - f ⟨⊤, WithTop.top_pos⟩)) := by
  let U : ℝ → Set Ray := fun t ↦ {x | ENNReal.ofReal t ≤ x.val}
  have hU_comp {t : ℝ} (ht : 0 < t) : IsCompact (U t) := by
    have heq : U t = {x : Ray | realToIoiENNReal t ≤ x} := by
      ext x; simp [U, realToIoiENNReal_of_pos ht, ← Subtype.coe_le_coe]
    exact heq ▸ isCompact_Ici_Ioi_ennreal (realToIoiENNReal t)
  have hU_meas {t : ℝ} (ht : 0 < t) : MeasurableSet (U t) := (hU_comp ht).isClosed.measurableSet
  let topPt : Ray := ⟨⊤, WithTop.top_pos⟩
  obtain ⟨M₀, hM₀_gt_a, _, hf_top⟩ := exists_threshold_near_top f hε'_pos a
  have hcont_on : ContinuousOn (fun t : ℝ ↦ f (realToIoiENNReal t)) (Set.Icc (a / 2) (M₀ + 2)) := by
    refine f.continuous.comp_continuousOn ?_
    have heq : Set.EqOn realToIoiENNReal
        (fun t : ℝ ↦ (⟨ENNReal.ofReal (max (a / 2) t),
          ENNReal.ofReal_pos.mpr ((half_pos ha_pos).trans_le (le_max_left _ _))⟩ : Ray))
        (Set.Icc (a / 2) (M₀ + 2)) := fun t ht ↦ by
      simp [realToIoiENNReal_of_pos ((half_pos ha_pos).trans_le ht.1), max_eq_right ht.1]
    exact (Continuous.subtype_mk (ENNReal.continuous_ofReal.comp
      (continuous_const.max continuous_id)) _).continuousOn.congr heq
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont_on) ε' hε'_pos
  obtain ⟨m, r, hr0_lo, hr0_hi, hrm_lo, hrm_hi, hr_mono, hr_mesh, hr_null⟩ :=
    exists_null_grid γ ha_pos hM₀_gt_a hδ_pos
  have hr_pos (j : ℕ) : 0 < r j :=
    ((half_pos ha_pos).trans hr0_lo).trans_le (hr_mono.monotone (Nat.zero_le j))
  let F : ℕ → Ray → ℝ := fun j x ↦
    (U (r j) \ U (r (j + 1))).indicator (fun _ ↦ f (realToIoiENNReal (r j)) - f topPt) x
  let g : Ray → ℝ := fun x ↦ (U (r 0)).indicator (fun _ ↦ f topPt) x + ∑ j ∈ Finset.range m, F j x
  have hg_int (μ : LocallyFiniteMeasure Ray) :
      Integrable g (μ : Measure Ray) ∧ ∫ x, g x ∂(μ : Measure Ray) =
        (μ : Measure Ray).real (U (r 0)) * f topPt + ∑ j ∈ Finset.range m,
          ((μ : Measure Ray).real (U (r j)) - (μ : Measure Ray).real (U (r (j + 1)))) *
            (f (realToIoiENNReal (r j)) - f topPt) := by
    have hint0 : Integrable ((U (r 0)).indicator fun _ ↦ f topPt) (μ : Measure Ray) :=
      (integrableOn_const (hs := (hU_comp (hr_pos 0)).measure_lt_top.ne)).integrable_indicator
        (hU_meas (hr_pos 0))
    have hintF (j : ℕ) (_ : j < m) : Integrable (F j) (μ : Measure Ray) :=
      (integrableOn_const (hs := ((measure_mono Set.sdiff_subset).trans_lt
        (hU_comp (hr_pos j)).measure_lt_top).ne)).integrable_indicator
        ((hU_meas (hr_pos j)).diff (hU_meas (hr_pos (j + 1))))
    obtain ⟨hint_sum, heq_sum⟩ := integrable_and_integral_range_sum _ F m hintF
    refine ⟨hint0.add hint_sum, ?_⟩
    rw [integral_add hint0 hint_sum, integral_indicator_const _ (hU_meas (hr_pos 0)),
      smul_eq_mul, heq_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub_U : U (r (j + 1)) ⊆ U (r j) := fun _ hx ↦
      (ENNReal.ofReal_le_ofReal (hr_mono (Nat.lt_succ_self j)).le).trans hx
    have : (μ : Measure Ray) (U (r j)) ≠ ∞ := (hU_comp (hr_pos j)).measure_lt_top.ne
    rw [integral_indicator_const _ ((hU_meas (hr_pos j)).diff (hU_meas (hr_pos (j + 1)))),
      smul_eq_mul, measureReal_sdiff hsub_U (hU_meas (hr_pos (j + 1)))]
  have hfg_pw (x : Ray) : ‖f x - g x‖ ≤ (U (r 0)).indicator (fun _ ↦ ε') x := by
    rw [Real.norm_eq_abs]
    by_cases hx0 : x ∈ U (r 0)
    · rw [indicator_of_mem hx0]
      by_cases hxm : x ∈ U (r m)
      · have hsum_zero : ∑ j ∈ Finset.range m, F j x = 0 := Finset.sum_eq_zero fun j hj ↦ by
          dsimp only [F]; rw [indicator_of_notMem]; intro hmem
          exact hmem.2 ((ENNReal.ofReal_le_ofReal
            (hr_mono.monotone (Finset.mem_range.mp hj))).trans hxm)
        have hg_eq : g x = f topPt := by dsimp [g]; rw [indicator_of_mem hx0, hsum_zero, add_zero]
        exact hg_eq ▸ (hf_top x ((ENNReal.ofReal_le_ofReal hrm_lo.le).trans hxm)).le
      · obtain ⟨j₀, hj₀_lt, hxj₀_lo, hxj₀_hi⟩ := exists_subinterval_index
          (fun j ↦ hr_mono (Nat.lt_succ_self j)) m x hx0 (not_le.mp hxm)
        have hsum_eq : ∑ j ∈ Finset.range m, F j x = f (realToIoiENNReal (r j₀)) - f topPt := by
          rw [Finset.sum_eq_single j₀]
          · dsimp only [F]
            have hmem₀ : x ∈ U (r j₀) \ U (r (j₀ + 1)) := ⟨hxj₀_lo, not_le.mpr hxj₀_hi⟩
            rw [indicator_of_mem hmem₀]
          · intro j _ hj_ne; dsimp only [F]; rw [indicator_of_notMem]; intro hmem
            rcases lt_trichotomy j j₀ with hlt | rfl | hgt
            · exact hmem.2 ((ENNReal.ofReal_le_ofReal (hr_mono.monotone hlt)).trans hxj₀_lo)
            · exact hj_ne rfl
            · exact not_lt_of_ge
                ((ENNReal.ofReal_le_ofReal (hr_mono.monotone hgt)).trans hmem.1) hxj₀_hi
          · exact fun hnot ↦ absurd (Finset.mem_range.mpr hj₀_lt) hnot
        have hg_eq : g x = f (realToIoiENNReal (r j₀)) := by
          dsimp only [g]; rw [indicator_of_mem hx0, hsum_eq]; ring
        rw [hg_eq]
        have hx_ne : x.val ≠ ⊤ := ((not_le.mp hxm).trans_le le_top).ne_top
        have hx_eq : realToIoiENNReal x.val.toReal = x := Subtype.ext <| by
          rw [realToIoiENNReal_of_pos (ENNReal.toReal_pos x.property.ne' hx_ne)]
          exact ENNReal.ofReal_toReal hx_ne
        have hlo_t : r j₀ ≤ x.val.toReal := by
          rw [← ENNReal.toReal_ofReal (hr_pos j₀).le]; exact ENNReal.toReal_mono hx_ne hxj₀_lo
        have hhi_t : x.val.toReal < r (j₀ + 1) := by
          rw [← ENNReal.toReal_ofReal (hr_pos (j₀ + 1)).le]
          exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hxj₀_hi
        have hrj₀_mem : r j₀ ∈ Set.Icc (a / 2) (M₀ + 2) :=
          ⟨hr0_lo.le.trans (hr_mono.monotone (Nat.zero_le j₀)),
            (hr_mono.monotone hj₀_lt.le).trans hrm_hi.le⟩
        have ht_mem : x.val.toReal ∈ Set.Icc (a / 2) (M₀ + 2) :=
          ⟨hrj₀_mem.1.trans hlo_t, hhi_t.le.trans ((hr_mono.monotone hj₀_lt).trans hrm_hi.le)⟩
        have hdist : dist x.val.toReal (r j₀) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo_t)]
          exact (sub_lt_sub_right hhi_t _).trans (hr_mesh j₀)
        rw [← hx_eq]; exact (Real.dist_eq _ _ ▸ huc x.val.toReal ht_mem (r j₀) hrj₀_mem hdist).le
    · rw [indicator_of_notMem hx0]
      have hx_lt_a : x.val < ENNReal.ofReal a :=
        (not_le.mp hx0).trans_le (ENNReal.ofReal_le_ofReal hr0_hi.le)
      have hg_zero : g x = 0 := by
        dsimp only [g]; rw [indicator_of_notMem hx0, zero_add]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp only [F]; rw [indicator_of_notMem]
        exact fun hmem ↦ hx0
          ((ENNReal.ofReal_le_ofReal (hr_mono.monotone (Nat.zero_le j))).trans hmem.1)
      rw [hf_zero x hx_lt_a, hg_zero, sub_self, abs_zero]
  refine ⟨m, r, g, fun j ↦ ⟨hr_pos j, hr_null j⟩, fun μ ↦ ?_, fun μ ↦ (hg_int μ).2⟩
  have hsub_a0 : U (r 0) ⊆ U a₀ := fun _ hx ↦
    (ENNReal.ofReal_le_ofReal (ha₀_hi.trans hr0_lo).le).trans hx
  have hmass_le : (μ : Measure Ray).real (U (r 0)) ≤ (μ : Measure Ray).real (U a₀) :=
    measureReal_mono hsub_a0 (hU_comp ha₀_pos).measure_lt_top.ne
  have hind_int : Integrable ((U (r 0)).indicator fun _ ↦ ε') (μ : Measure Ray) :=
    (integrableOn_const (hs := (hU_comp (hr_pos 0)).measure_lt_top.ne)).integrable_indicator
      (hU_meas (hr_pos 0))
  calc |∫ x, f x ∂(μ : Measure Ray) - ∫ x, g x ∂(μ : Measure Ray)|
      = ‖∫ x, (f x - g x) ∂(μ : Measure Ray)‖ := by
        rw [integral_sub f.integrable (hg_int μ).1, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x - g x‖ ∂(μ : Measure Ray) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (U (r 0)).indicator (fun _ ↦ ε') x ∂(μ : Measure Ray) :=
        integral_mono (f.integrable.sub (hg_int μ).1).norm hind_int hfg_pw
    _ = (μ : Measure Ray).real (U (r 0)) * ε' := by
        rw [integral_indicator_const _ (hU_meas (hr_pos 0)), smul_eq_mul]
    _ ≤ (μ : Measure Ray).real (U a₀) * ε' := mul_le_mul_of_nonneg_right hmass_le hε'_pos.le

/-- **Upper-ray criterion for vague convergence on `(0, ∞]`**: if a family `γs` of locally finite
measures on `Set.Ioi (0 : ℝ≥0∞)` satisfies `(γs i).real [r, ∞] → γ.real [r, ∞]` along a filter `l`
at every positive real threshold `r > 0` where `γ {r} = 0`, then `γs` converges vaguely to `γ`
along `l`. -/
theorem tendsto_Ioi_ennreal_of_forall_Ici {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    (h_Ici : ∀ r : ℝ, 0 < r → (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) {realToIoiENNReal r} = 0 →
      Tendsto (fun i ↦ (γs i : Measure (Set.Ioi (0 : ℝ≥0∞))).real
        {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal r ≤ x.val}) l
        (𝓝 ((γ : Measure (Set.Ioi (0 : ℝ≥0∞))).real
          {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal r ≤ x.val}))) :
    Tendsto γs l (𝓝 γ) := by
  rw [tendsto_iff_forall_integral_tendsto]; intro f
  obtain ⟨a, ha_pos, hf_zero⟩ := exists_pos_lower_bound_of_compactlySupported f
  obtain ⟨a₀, ⟨ha₀_lo, ha₀_hi⟩, hγ_a₀⟩ :=
    exists_Ioo_realToIoiENNReal_measure_eq_zero γ (a := a / 4) (b := a / 2)
      (by positivity) (by linarith)
  have ha₀_pos : 0 < a₀ := (by positivity : 0 < a / 4).trans ha₀_lo
  let U₀ : Set Ray := {x | ENNReal.ofReal a₀ ≤ x.val}
  let C : ℝ := (γ : Measure Ray).real U₀ + 1
  have hC_pos : 0 < C := by
    dsimp only [C]; linarith [measureReal_nonneg (μ := (γ : Measure Ray)) (s := U₀)]
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' : ℝ := ε / (4 * C)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨m, r, g, hr_info, hint_err, hg_eval⟩ :=
    exists_step_approx_of_compactlySupported γ f ha_pos ha₀_pos ha₀_hi hf_zero hε'_pos
  have hg_tendsto :
      Tendsto (fun i ↦ ∫ x, g x ∂(γs i : Measure Ray)) l (𝓝 (∫ x, g x ∂(γ : Measure Ray))) := by
    simp_rw [fun i ↦ hg_eval (γs i), hg_eval γ]
    refine ((h_Ici (r 0) (hr_info 0).1 (hr_info 0).2).mul_const _).add ?_
    exact tendsto_range_sum _ _ m fun j _ ↦
      ((h_Ici (r j) (hr_info j).1 (hr_info j).2).sub
        (h_Ici (r (j + 1)) (hr_info (j + 1)).1 (hr_info (j + 1)).2)).mul_const _
  have hev_mass : ∀ᶠ i in l, (γs i : Measure Ray).real U₀ < C :=
    (h_Ici a₀ ha₀_pos hγ_a₀).eventually (Iio_mem_nhds (by dsimp only [C]; linarith))
  have hev_g : ∀ᶠ i in l,
      |∫ x, g x ∂(γs i : Measure Ray) - ∫ x, g x ∂(γ : Measure Ray)| < ε / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hg_tendsto (ε / 2) (half_pos hε)
  have hC_lt : (γ : Measure Ray).real U₀ * ε' < ε / 4 :=
    (mul_lt_mul_of_pos_right (by dsimp only [C]; linarith : (γ : Measure Ray).real U₀ < C)
      hε'_pos).trans_eq (by dsimp only [ε']; field_simp [hC_pos.ne'])
  have herr_γ : |∫ x, f x ∂(γ : Measure Ray) - ∫ x, g x ∂(γ : Measure Ray)| < ε / 4 :=
    (hint_err γ).trans_lt hC_lt
  filter_upwards [hev_mass, hev_g] with i hi_mass hi_g
  have herr_i : |∫ x, f x ∂(γs i : Measure Ray) - ∫ x, g x ∂(γs i : Measure Ray)| < ε / 4 :=
    (hint_err (γs i)).trans_lt ((mul_lt_mul_of_pos_right hi_mass hε'_pos).trans_eq
      (by dsimp only [ε']; field_simp [hC_pos.ne']))
  let If_i := ∫ x, f x ∂(γs i : Measure Ray); let Ig_i := ∫ x, g x ∂(γs i : Measure Ray)
  let If := ∫ x, f x ∂(γ : Measure Ray); let Ig := ∫ x, g x ∂(γ : Measure Ray)
  calc dist If_i If
      = |(If_i - Ig_i) + (Ig_i - Ig) - (If - Ig)| := by rw [Real.dist_eq]; congr 1; ring
    _ ≤ |(If_i - Ig_i) + (Ig_i - Ig)| + |If - Ig| := abs_sub _ _
    _ ≤ |If_i - Ig_i| + |Ig_i - Ig| + |If - Ig| := by
        linarith [abs_add_le (If_i - Ig_i) (Ig_i - Ig)]
    _ < ε := by linarith [herr_i, hi_g, herr_γ]

/-- `ℝ≥0∞`-measure version of `tendsto_Ioi_ennreal_of_forall_Ici`: convergence of `(γs i) [r, ∞]`
to `γ [r, ∞]` in `ℝ≥0∞` at every `γ`-null threshold `r > 0` implies vague convergence on `(0, ∞]`.
-/
theorem tendsto_Ioi_ennreal_of_forall_measure_Ici {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    (h_Ici : ∀ r : ℝ, 0 < r → (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) {realToIoiENNReal r} = 0 →
      Tendsto (fun i ↦ (γs i : Measure (Set.Ioi (0 : ℝ≥0∞)))
        {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal r ≤ x.val}) l
        (𝓝 ((γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
          {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal r ≤ x.val}))) :
    Tendsto γs l (𝓝 γ) := by
  refine tendsto_Ioi_ennreal_of_forall_Ici fun r hr hγr ↦ ?_
  have heq : {x : Ray | ENNReal.ofReal r ≤ x.val} = {x : Ray | realToIoiENNReal r ≤ x} := by
    ext x; simp [realToIoiENNReal_of_pos hr, ← Subtype.coe_le_coe]
  have hfin : (γ : Measure Ray) {x : Ray | ENNReal.ofReal r ≤ x.val} ≠ ∞ :=
    heq ▸ (isCompact_Ici_Ioi_ennreal (realToIoiENNReal r)).measure_lt_top.ne
  exact (ENNReal.tendsto_toReal hfin).comp (h_Ici r hr hγr)

end UpperRayVague
end LocallyFiniteMeasure
end PositiveRay
end MeasureTheory
end
end
