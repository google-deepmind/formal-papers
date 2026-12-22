module

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.ReproducingKernel

import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
import PaperLib.Analysis.MetricMeasure.DoublingMeasure
import PaperLib.Analysis.MetricMeasure.MaximalFunction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Half-Plane Carleson Measures and the $\mathcal{H}^2(\mathbb{C}_+)$ Carleson Embedding Theorem

Defines closed half-plane Carleson squares `Complex.halfPlaneCarlesonSquare`, half-plane Carleson
measures (`Complex.IsHalfPlaneCarlesonMeasureWith`, `Complex.IsHalfPlaneCarlesonMeasure`) on
`ℂ` supported on `Complex.closedRightHalfPlane`, proves the forward Carleson `H²` embedding
inequality by splitting into the boundary measure on `Complex.imagAxisSet` and the interior
measure on `Complex.openRightHalfPlane` via Poisson majorization and the doubling-space Carleson
embedding theorem, establishes the converse via Cauchy reproducing kernels, packages the bounded
linear operator `Complex.HalfPlaneH2Space.carlesonEmbedding`, and provides positive and negative
witnesses.

## Main declarations

- Carleson squares & measures:
  `Complex.halfPlaneCarlesonSquare`, `Complex.halfPlaneCarlesonSquare_def`,
  `Complex.mem_halfPlaneCarlesonSquare_iff`, `Complex.isClosed_halfPlaneCarlesonSquare`,
  `Complex.measurableSet_halfPlaneCarlesonSquare`, `Complex.isCompact_halfPlaneCarlesonSquare`,
  `Complex.halfPlaneCarlesonSquare_subset_closedRightHalfPlane`,
  `Complex.IsHalfPlaneCarlesonMeasureWith`, `Complex.isHalfPlaneCarlesonMeasureWith_def`,
  `Complex.isHalfPlaneCarlesonMeasureWith_iff`, `Complex.IsHalfPlaneCarlesonMeasure`,
  `Complex.isHalfPlaneCarlesonMeasure_def`, `Complex.isHalfPlaneCarlesonMeasure_iff`,
  `Complex.IsHalfPlaneCarlesonMeasureWith.measure_closedBall_lt_top`,
  `Complex.IsHalfPlaneCarlesonMeasureWith.isFiniteMeasure_restrict_halfPlaneCarlesonSquare`.
- Carleson `H²` embedding theorem & operator:
  `Complex.IsHalfPlaneCarlesonMeasureWith.restrict_imagAxisSet_le`,
  `Complex.IsHalfPlaneCarlesonMeasureWith.lintegral_canonicalExt_sq_le`,
  `Complex.isHalfPlaneCarlesonMeasureWith_of_lintegral_canonicalExt_sq_le`,
  `Complex.isHalfPlaneCarlesonMeasure_iff_exists_lintegral_le`,
  `Complex.HalfPlaneH2Space.memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure`,
  `Complex.HalfPlaneH2Space.carlesonEmbedding`,
  `Complex.HalfPlaneH2Space.carlesonEmbedding_def`,
  `Complex.HalfPlaneH2Space.carlesonEmbedding_coeFn_ae`,
  `Complex.HalfPlaneH2Space.norm_carlesonEmbedding_sq_eq_integral`,
  `Complex.HalfPlaneH2Space.isHalfPlaneCarlesonMeasureWith_of_carlesonEmbedding`,
  `Complex.HalfPlaneH2Space.isHalfPlaneCarlesonMeasure_iff_exists_carlesonEmbedding`.
- Concrete witnesses:
  `Complex.isHalfPlaneCarlesonMeasureWith_one_dirac_one`,
  `Complex.isHalfPlaneCarlesonMeasureWith_imagAxisMeasure`,
  `Complex.exists_isHalfPlaneCarlesonMeasure`,
  `Complex.not_isHalfPlaneCarlesonMeasureWith_volume_restrict`,
  `Complex.not_isHalfPlaneCarlesonMeasure_volume_restrict`,
  `Complex.exists_not_isHalfPlaneCarlesonMeasure`.

## References

* I. Chalendar, J.R. Partington, *Boundedness and compactness of weighted composition operators
  and monomial operators*, arXiv:2212.02172 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Complex

/-! ### 1. Half-Plane Carleson Squares and Measures (`def:hpc-ce-carleson-measure`) -/

section CarlesonSquare

/-- The closed half-plane Carleson square
`Q_{t, L} = {s ∈ ℂ | 0 ≤ s.re ≤ 2 * L ∧ t - L ≤ s.im ≤ t + L}` centered on the imaginary-axis
interval `i[t - L, t + L]`. -/
def halfPlaneCarlesonSquare (t L : ℝ) : Set ℂ :=
  {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 2 * L ∧ t - L ≤ s.im ∧ s.im ≤ t + L}

/-- Definitional unfolding of `Complex.halfPlaneCarlesonSquare`. -/
theorem halfPlaneCarlesonSquare_def (t L : ℝ) :
    halfPlaneCarlesonSquare t L =
      {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 2 * L ∧ t - L ≤ s.im ∧ s.im ≤ t + L} := by
  rw [halfPlaneCarlesonSquare]

@[simp, grind =]
theorem mem_halfPlaneCarlesonSquare_iff {t L : ℝ} {s : ℂ} :
    s ∈ halfPlaneCarlesonSquare t L ↔
      0 ≤ s.re ∧ s.re ≤ 2 * L ∧ t - L ≤ s.im ∧ s.im ≤ t + L :=
  Iff.rfl

/-- Every half-plane Carleson square is empty when `L < 0`. -/
theorem halfPlaneCarlesonSquare_eq_empty_of_neg {t L : ℝ} (hL : L < 0) :
    halfPlaneCarlesonSquare t L = ∅ := by
  ext s
  simp only [mem_halfPlaneCarlesonSquare_iff, mem_empty_iff_false, iff_false, not_and]
  intro hre0 hre2 _ _
  linarith

/-- Every half-plane Carleson square is contained in `closedRightHalfPlane`. -/
theorem halfPlaneCarlesonSquare_subset_closedRightHalfPlane (t L : ℝ) :
    halfPlaneCarlesonSquare t L ⊆ closedRightHalfPlane :=
  fun _ hs ↦ (mem_closedRightHalfPlane_iff).mpr (mem_halfPlaneCarlesonSquare_iff.mp hs).1

/-- Every half-plane Carleson square is closed in `ℂ`. -/
theorem isClosed_halfPlaneCarlesonSquare (t L : ℝ) :
    IsClosed (halfPlaneCarlesonSquare t L) := by
  have heq : halfPlaneCarlesonSquare t L =
      (Complex.re ⁻¹' Icc 0 (2 * L)) ∩ (Complex.im ⁻¹' Icc (t - L) (t + L)) := by
    ext s
    simp [mem_halfPlaneCarlesonSquare_iff, mem_Icc, and_assoc]
  rw [heq]
  exact (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)

/-- Every half-plane Carleson square is Borel measurable in `ℂ`. -/
theorem measurableSet_halfPlaneCarlesonSquare (t L : ℝ) :
    MeasurableSet (halfPlaneCarlesonSquare t L) :=
  (isClosed_halfPlaneCarlesonSquare t L).measurableSet

/-- Every half-plane Carleson square is compact in `ℂ`. -/
theorem isCompact_halfPlaneCarlesonSquare (t L : ℝ) :
    IsCompact (halfPlaneCarlesonSquare t L) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : ℂ) (max 0 (2 * L) + (|t| + |L|)))
    (isClosed_halfPlaneCarlesonSquare t L) fun s hs ↦ ?_
  rcases mem_halfPlaneCarlesonSquare_iff.mp hs with ⟨hre0, hre2, him1, him2⟩
  rw [mem_closedBall, dist_zero_right]
  have hre_abs : |s.re| ≤ max 0 (2 * L) :=
    abs_le.mpr ⟨by linarith [le_max_left 0 (2 * L)], hre2.trans (le_max_right _ _)⟩
  have him_abs : |s.im| ≤ |t| + |L| :=
    abs_le.mpr ⟨by linarith [neg_abs_le t, le_abs_self L],
      by linarith [le_abs_self t, le_abs_self L]⟩
  exact (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hre_abs him_abs)

end CarlesonSquare

section CarlesonPredicate

/-- A Borel measure `μ` on `ℂ` is a *half-plane Carleson measure with constant `C`* (`C : ℝ≥0`) if
it vanishes outside `closedRightHalfPlane` and satisfies
`μ (halfPlaneCarlesonSquare t L) ≤ C * ENNReal.ofReal (2 * L)` for all `t : ℝ` and `0 < L`. -/
def IsHalfPlaneCarlesonMeasureWith (C : ℝ≥0) (μ : Measure ℂ) : Prop :=
  μ closedRightHalfPlaneᶜ = 0 ∧
    ∀ (t : ℝ) {L : ℝ}, 0 < L → μ (halfPlaneCarlesonSquare t L) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * L)

/-- Definitional unfolding of `Complex.IsHalfPlaneCarlesonMeasureWith`. -/
theorem isHalfPlaneCarlesonMeasureWith_def (C : ℝ≥0) (μ : Measure ℂ) :
    IsHalfPlaneCarlesonMeasureWith C μ =
      (μ closedRightHalfPlaneᶜ = 0 ∧
        ∀ (t : ℝ) {L : ℝ}, 0 < L →
          μ (halfPlaneCarlesonSquare t L) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * L)) := by
  rw [IsHalfPlaneCarlesonMeasureWith]

@[simp, grind =]
theorem isHalfPlaneCarlesonMeasureWith_iff {C : ℝ≥0} {μ : Measure ℂ} :
    IsHalfPlaneCarlesonMeasureWith C μ ↔
      μ closedRightHalfPlaneᶜ = 0 ∧
        ∀ (t : ℝ) {L : ℝ}, 0 < L →
          μ (halfPlaneCarlesonSquare t L) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * L) :=
  Iff.rfl

/-- The zero measure on `ℂ` is a half-plane Carleson measure with any constant `C : ℝ≥0`. -/
theorem isHalfPlaneCarlesonMeasureWith_zero (C : ℝ≥0) :
    IsHalfPlaneCarlesonMeasureWith C (0 : Measure ℂ) :=
  ⟨by simp, fun _ _ _ ↦ by simp⟩

/-- Monotonicity of `IsHalfPlaneCarlesonMeasureWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsHalfPlaneCarlesonMeasureWith.mono {C₁ C₂ : ℝ≥0} {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasureWith C₁ μ) (hC : C₁ ≤ C₂) :
    IsHalfPlaneCarlesonMeasureWith C₂ μ :=
  ⟨h.1, fun t _ hL ↦ (h.2 t hL).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)⟩

/-- Monotonicity of `IsHalfPlaneCarlesonMeasureWith` under measure domination (`μ₁ ≤ μ₂`). -/
theorem IsHalfPlaneCarlesonMeasureWith.mono_measure {C : ℝ≥0} {μ₁ μ₂ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasureWith C μ₂) (hle : μ₁ ≤ μ₂) :
    IsHalfPlaneCarlesonMeasureWith C μ₁ :=
  ⟨nonpos_iff_eq_zero.mp ((hle _).trans_eq h.1), fun t _ hL ↦ (hle _).trans (h.2 t hL)⟩

/-- Scaling `μ` by `a : ℝ≥0` scales the half-plane Carleson constant by `a`. -/
theorem IsHalfPlaneCarlesonMeasureWith.smul {C : ℝ≥0} {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasureWith C μ) (a : ℝ≥0) :
    IsHalfPlaneCarlesonMeasureWith (a * C) (a • μ) := by
  refine ⟨by simp [h.1], fun t L hL ↦ ?_⟩
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h.2 t hL) (a : ℝ≥0∞)

/-- The sum of two half-plane Carleson measures with constants `C₁` and `C₂` has constant
`C₁ + C₂`. -/
theorem IsHalfPlaneCarlesonMeasureWith.add {C₁ C₂ : ℝ≥0} {μ₁ μ₂ : Measure ℂ}
    (h₁ : IsHalfPlaneCarlesonMeasureWith C₁ μ₁) (h₂ : IsHalfPlaneCarlesonMeasureWith C₂ μ₂) :
    IsHalfPlaneCarlesonMeasureWith (C₁ + C₂) (μ₁ + μ₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun t L hL ↦ ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, ENNReal.coe_add, add_mul]
  exact add_le_add (h₁.2 t hL) (h₂.2 t hL)

/-- Every half-plane Carleson square has finite `μ`-measure under
`IsHalfPlaneCarlesonMeasureWith C μ`. -/
theorem IsHalfPlaneCarlesonMeasureWith.measure_halfPlaneCarlesonSquare_lt_top {C : ℝ≥0}
    {μ : Measure ℂ} (h : IsHalfPlaneCarlesonMeasureWith C μ) (t L : ℝ) :
    μ (halfPlaneCarlesonSquare t L) < ⊤ := by
  let L' : ℝ := max L 1
  have hL' : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hsub : halfPlaneCarlesonSquare t L ⊆ halfPlaneCarlesonSquare t L' := by
    intro s hs
    rcases mem_halfPlaneCarlesonSquare_iff.mp hs with ⟨h0, h1, h2, h3⟩
    have hLL' : L ≤ L' := le_max_left L 1
    exact mem_halfPlaneCarlesonSquare_iff.mpr ⟨h0, by linarith, by linarith, by linarith⟩
  exact (measure_mono hsub).trans_lt ((h.2 t hL').trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

/-- Restricting a half-plane Carleson measure to any Carleson square yields a finite measure. -/
theorem IsHalfPlaneCarlesonMeasureWith.isFiniteMeasure_restrict_halfPlaneCarlesonSquare {C : ℝ≥0}
    {μ : Measure ℂ} (h : IsHalfPlaneCarlesonMeasureWith C μ) (t L : ℝ) :
    IsFiniteMeasure (μ.restrict (halfPlaneCarlesonSquare t L)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_halfPlaneCarlesonSquare_lt_top t L⟩

/-- Every closed ball in `ℂ` has finite `μ`-measure under `IsHalfPlaneCarlesonMeasureWith C μ`. -/
theorem IsHalfPlaneCarlesonMeasureWith.measure_closedBall_lt_top {C : ℝ≥0} {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasureWith C μ) (z : ℂ) (r : ℝ) :
    μ (closedBall z r) < ⊤ := by
  let L : ℝ := max ((|z.re| + |r|) / 2 + 1) (|r| + 1)
  have hL : 0 < L := by positivity
  have hsub : closedBall z r ⊆ closedRightHalfPlaneᶜ ∪ halfPlaneCarlesonSquare z.im L := by
    intro s hs
    by_cases hre : 0 ≤ s.re
    · right
      rw [mem_closedBall, Complex.dist_eq] at hs
      have hre_sub : |s.re - z.re| ≤ |r| :=
        ((Complex.abs_re_le_norm (s - z)).trans hs).trans (le_abs_self r)
      have him_sub : |s.im - z.im| ≤ |r| :=
        ((Complex.abs_im_le_norm (s - z)).trans hs).trans (le_abs_self r)
      have hre_le : s.re ≤ 2 * L := by
        have h1 : (|z.re| + |r|) / 2 + 1 ≤ L := le_max_left _ _
        linarith [(abs_le.mp hre_sub).2, le_abs_self z.re]
      have him_ge : z.im - L ≤ s.im := by
        have h2 : |r| + 1 ≤ L := le_max_right _ _
        linarith [(abs_le.mp him_sub).1]
      have him_le : s.im ≤ z.im + L := by
        have h2 : |r| + 1 ≤ L := le_max_right _ _
        linarith [(abs_le.mp him_sub).2]
      exact mem_halfPlaneCarlesonSquare_iff.mpr ⟨hre, hre_le, him_ge, him_le⟩
    · left; simpa [mem_closedRightHalfPlane_iff] using hre
  have hbound : μ (closedBall z r) ≤ μ closedRightHalfPlaneᶜ + μ (halfPlaneCarlesonSquare z.im L) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [h.1, zero_add] at hbound
  exact hbound.trans_lt (h.measure_halfPlaneCarlesonSquare_lt_top z.im L)

/-- Every `IsHalfPlaneCarlesonMeasureWith C μ` measure is locally finite on `ℂ`. -/
theorem IsHalfPlaneCarlesonMeasureWith.isLocallyFiniteMeasure {C : ℝ≥0} {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasureWith C μ) : IsLocallyFiniteMeasure μ :=
  ⟨fun z ↦ ⟨closedBall z 1, closedBall_mem_nhds z zero_lt_one, h.measure_closedBall_lt_top z 1⟩⟩

/-- A Borel measure `μ` on `ℂ` is a *half-plane Carleson measure* if it satisfies
`IsHalfPlaneCarlesonMeasureWith C μ` for some constant `C : ℝ≥0`. -/
def IsHalfPlaneCarlesonMeasure (μ : Measure ℂ) : Prop :=
  ∃ C : ℝ≥0, IsHalfPlaneCarlesonMeasureWith C μ

/-- Definitional unfolding of `Complex.IsHalfPlaneCarlesonMeasure`. -/
theorem isHalfPlaneCarlesonMeasure_def (μ : Measure ℂ) :
    IsHalfPlaneCarlesonMeasure μ = ∃ C : ℝ≥0, IsHalfPlaneCarlesonMeasureWith C μ := by
  rw [IsHalfPlaneCarlesonMeasure]

@[simp, grind =]
theorem isHalfPlaneCarlesonMeasure_iff {μ : Measure ℂ} :
    IsHalfPlaneCarlesonMeasure μ ↔ ∃ C : ℝ≥0, IsHalfPlaneCarlesonMeasureWith C μ :=
  Iff.rfl

/-- Every measure satisfying `IsHalfPlaneCarlesonMeasureWith C μ` satisfies
`IsHalfPlaneCarlesonMeasure μ`. -/
theorem IsHalfPlaneCarlesonMeasureWith.isHalfPlaneCarlesonMeasure {C : ℝ≥0} {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasureWith C μ) : IsHalfPlaneCarlesonMeasure μ :=
  ⟨C, h⟩

/-- The zero measure on `ℂ` is a half-plane Carleson measure. -/
theorem isHalfPlaneCarlesonMeasure_zero : IsHalfPlaneCarlesonMeasure (0 : Measure ℂ) :=
  (isHalfPlaneCarlesonMeasureWith_zero 0).isHalfPlaneCarlesonMeasure

/-- Any half-plane Carleson measure vanishes outside `closedRightHalfPlane`. -/
theorem IsHalfPlaneCarlesonMeasure.support_compl_eq_zero {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasure μ) : μ closedRightHalfPlaneᶜ = 0 :=
  let ⟨_, hC⟩ := h; hC.1

/-- Monotonicity of `IsHalfPlaneCarlesonMeasure` under measure domination (`μ₁ ≤ μ₂`). -/
theorem IsHalfPlaneCarlesonMeasure.mono_measure {μ₁ μ₂ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasure μ₂) (hle : μ₁ ≤ μ₂) :
    IsHalfPlaneCarlesonMeasure μ₁ :=
  let ⟨C, hC⟩ := h; ⟨C, hC.mono_measure hle⟩

/-- Scaling a half-plane Carleson measure by `a : ℝ≥0` preserves `IsHalfPlaneCarlesonMeasure`. -/
theorem IsHalfPlaneCarlesonMeasure.smul {μ : Measure ℂ} (h : IsHalfPlaneCarlesonMeasure μ)
    (a : ℝ≥0) : IsHalfPlaneCarlesonMeasure (a • μ) :=
  let ⟨C, hC⟩ := h; ⟨a * C, hC.smul a⟩

/-- The sum of two half-plane Carleson measures is a half-plane Carleson measure. -/
theorem IsHalfPlaneCarlesonMeasure.add {μ₁ μ₂ : Measure ℂ} (h₁ : IsHalfPlaneCarlesonMeasure μ₁)
    (h₂ : IsHalfPlaneCarlesonMeasure μ₂) : IsHalfPlaneCarlesonMeasure (μ₁ + μ₂) :=
  let ⟨C₁, hC₁⟩ := h₁; let ⟨C₂, hC₂⟩ := h₂; ⟨C₁ + C₂, hC₁.add hC₂⟩

/-- Every closed ball in `ℂ` has finite measure under any half-plane Carleson measure. -/
theorem IsHalfPlaneCarlesonMeasure.measure_closedBall_lt_top {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasure μ) (z : ℂ) (r : ℝ) : μ (closedBall z r) < ⊤ :=
  let ⟨_, hC⟩ := h; hC.measure_closedBall_lt_top z r

/-- Every half-plane Carleson measure is locally finite on `ℂ`. -/
theorem IsHalfPlaneCarlesonMeasure.isLocallyFiniteMeasure {μ : Measure ℂ}
    (h : IsHalfPlaneCarlesonMeasure μ) : IsLocallyFiniteMeasure μ :=
  let ⟨_, hC⟩ := h; hC.isLocallyFiniteMeasure

end CarlesonPredicate

/-! ### 2. Boundary and Interior Forward Carleson Estimates (`thm:hpc-ce-carleson-embedding`) -/

section ForwardHelpers

private lemma imagAxisParam_image_Icc_subset_square {a b : ℝ} (hab : a < b) :
    imagAxisParam '' Icc a b ⊆ halfPlaneCarlesonSquare ((a + b) / 2) ((b - a) / 2) := by
  rintro _ ⟨ω, hω, rfl⟩
  rw [mem_halfPlaneCarlesonSquare_iff, imagAxisParam_re, imagAxisParam_im]
  exact ⟨le_rfl, by linarith, by linarith [hω.1], by linarith [hω.2]⟩

private lemma comap_restrict_imagAxisSet_Icc_le {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) {a b : ℝ} (hab : a < b) :
    ((μ.restrict imagAxisSet).comap imagAxisParam) (Icc a b) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  rw [Measure.comap_apply imagAxisParam measurableEmbedding_imagAxisParam.injective
      (fun _ hs ↦ measurableEmbedding_imagAxisParam.measurableSet_image.mpr hs)
      (μ.restrict imagAxisSet) measurableSet_Icc]
  have h1 : (μ.restrict imagAxisSet) (imagAxisParam '' Icc a b) ≤ μ (imagAxisParam '' Icc a b) :=
    Measure.restrict_le_self _
  have h2 : μ (imagAxisParam '' Icc a b) ≤
      μ (halfPlaneCarlesonSquare ((a + b) / 2) ((b - a) / 2)) :=
    measure_mono (imagAxisParam_image_Icc_subset_square hab)
  have h3 := hμ.2 ((a + b) / 2) (by linarith : 0 < (b - a) / 2)
  rw [show 2 * ((b - a) / 2) = b - a by ring] at h3
  exact (h1.trans h2).trans h3

private lemma isOpen_connectedComponentIn_real {U : Set ℝ} (hU : IsOpen U) (x : ℝ) :
    IsOpen (connectedComponentIn U x) := by
  rw [Metric.isOpen_iff]
  intro y hy
  have hyU : y ∈ U := connectedComponentIn_subset U x hy
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU y hyU
  refine ⟨r, hr0, fun z hz ↦ ?_⟩
  have hconn : IsPreconnected (ball y r) := (convex_ball y r).isPreconnected
  have hsub : ball y r ⊆ connectedComponentIn U y :=
    hconn.subset_connectedComponentIn (mem_ball_self hr0) hrU
  rw [connectedComponentIn_eq hy]
  exact hsub hz

private lemma measure_le_of_isPreconnected_isOpen {C : ℝ≥0} {ν : Measure ℝ}
    (hIcc : ∀ a b : ℝ, a < b → ν (Icc a b) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a))
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J) :
    ν J ≤ (C : ℝ≥0∞) * volume J := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let S : Set (ℚ × ℚ) := {p : ℚ × ℚ | (p.1 : ℝ) < p.2 ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ J}
  have hS_ne : S.Nonempty := by
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hJ_open x₀ hx₀
    obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (sub_lt_self x₀ hr0)
    obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (lt_add_of_pos_right x₀ hr0)
    refine ⟨(q₁, q₂), hq₁.trans hq₂, fun z hz ↦ hrU (mem_ball.mpr ?_)⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat S
  have hne : ∀ k : ℕ, (Finset.range (k + 1)).Nonempty :=
    fun k ↦ ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  let a : ℕ → ℝ := fun k ↦ (Finset.range (k + 1)).inf' (hne k) (fun i ↦ ((f i).val.1 : ℝ))
  let b : ℕ → ℝ := fun k ↦ (Finset.range (k + 1)).sup' (hne k) (fun i ↦ ((f i).val.2 : ℝ))
  have ha_mem : ∀ k : ℕ, a k ∈ J := fun k ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (hne k) (fun i ↦ ((f i).val.1 : ℝ))
    dsimp only [a]; rw [hi]; exact (f i).property.2 ⟨le_rfl, (f i).property.1.le⟩
  have hb_mem : ∀ k : ℕ, b k ∈ J := fun k ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (hne k) (fun i ↦ ((f i).val.2 : ℝ))
    dsimp only [b]; rw [hi]; exact (f i).property.2 ⟨(f i).property.1.le, le_rfl⟩
  have hab_lt : ∀ k : ℕ, a k < b k := fun k ↦ by
    have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    exact (Finset.inf'_le (fun i ↦ ((f i).val.1 : ℝ)) h0).trans_lt
      ((f 0).property.1.trans_le (Finset.le_sup' (fun i ↦ ((f i).val.2 : ℝ)) h0))
  have hIcc_sub : ∀ k : ℕ, Icc (a k) (b k) ⊆ J := fun k ↦
    (isPreconnected_iff_ordConnected.mp hJ_conn).out (ha_mem k) (hb_mem k)
  have hmono : Monotone (fun k ↦ Icc (a k) (b k)) := fun m n hmn _ hz ↦ by
    have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hmn)
    exact ⟨(Finset.inf'_mono (fun i ↦ ((f i).val.1 : ℝ)) hsub (hne m)).trans hz.1,
      hz.2.trans (Finset.sup'_mono (fun i ↦ ((f i).val.2 : ℝ)) hsub (hne m))⟩
  have hcov : J = ⋃ k : ℕ, Icc (a k) (b k) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset hIcc_sub)
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hJ_open x hx
    obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (sub_lt_self x hr0)
    obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hr0)
    have hpS : (q₁, q₂) ∈ S := ⟨hq₁.trans hq₂, fun z hz ↦ hrU (mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))⟩
    obtain ⟨k, hk⟩ := hf ⟨(q₁, q₂), hpS⟩
    have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have ha_le : a k ≤ (q₁ : ℝ) := by
      have := Finset.inf'_le (fun i ↦ ((f i).val.1 : ℝ)) hk_mem
      rwa [show ((f k).val.1 : ℝ) = (q₁ : ℝ) from congrArg (fun p : S ↦ (p.val.1 : ℝ)) hk] at this
    have hb_ge : (q₂ : ℝ) ≤ b k := by
      have := Finset.le_sup' (fun i ↦ ((f i).val.2 : ℝ)) hk_mem
      rwa [show ((f k).val.2 : ℝ) = (q₂ : ℝ) from congrArg (fun p : S ↦ (p.val.2 : ℝ)) hk] at this
    exact mem_iUnion.mpr ⟨k, ha_le.trans hq₁.le, hq₂.le.trans hb_ge⟩
  conv_lhs => rw [hcov, hmono.measure_iUnion]
  refine iSup_le fun k ↦ (hIcc (a k) (b k) (hab_lt k)).trans ?_
  rw [← Real.volume_Icc (a := a k) (b := b k)]
  exact mul_le_mul_right (measure_mono (hIcc_sub k)) _

private lemma measure_le_of_isOpen {C : ℝ≥0} {ν : Measure ℝ}
    (hIcc : ∀ a b : ℝ, a < b → ν (Icc a b) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a))
    {U : Set ℝ} (hU : IsOpen U) : ν U ≤ (C : ℝ≥0∞) * volume U := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let V : ℕ → Set ℝ := fun n ↦ if (e n : ℝ) ∈ U then connectedComponentIn U (e n : ℝ) else ∅
  let W : ℕ → Set ℝ := fun n ↦ if ∀ m < n, V m ≠ V n then V n else ∅
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦ by
    dsimp only [W, V]; split_ifs
    · exact isOpen_connectedComponentIn_real hU _
    all_goals exact isOpen_empty
  have hW_conn : ∀ n : ℕ, IsPreconnected (W n) := fun n ↦ by
    dsimp only [W, V]; split_ifs
    · exact isPreconnected_connectedComponentIn
    all_goals exact isPreconnected_empty
  have hW_disj : Pairwise fun m n ↦ Disjoint (W m) (W n) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    dsimp only [W]; split_ifs with hm hn
    · have hne : V m ≠ V n := hn m hlt
      dsimp only [V] at hne ⊢
      split_ifs with hmU hnU
      · simp only [hmU, hnU, ↓reduceIte] at hne
        exact Set.disjoint_left.mpr fun z hzm hzn ↦
          hne ((connectedComponentIn_eq hzm).trans (connectedComponentIn_eq hzn).symm)
      all_goals simp
    all_goals simp
  have hcov : U = ⋃ n : ℕ, W n := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun n ↦ ?_)
    · obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x hr0)
      have hqU : (q : ℝ) ∈ connectedComponentIn U x :=
        (convex_ball x r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr0) hrU
          (mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
      have hq_eq : connectedComponentIn U (q : ℝ) = connectedComponentIn U x :=
        (connectedComponentIn_eq hqU).symm
      obtain ⟨n₀, hn₀⟩ := he q
      have hex : ∃ n : ℕ, V n = connectedComponentIn U x := by
        have hq_in : (q : ℝ) ∈ U := connectedComponentIn_subset U x hqU
        exact ⟨n₀, by simp only [V, hn₀, hq_in, ↓reduceIte, hq_eq]⟩
      let n := Nat.find hex
      have hn_eq : V n = connectedComponentIn U x := Nat.find_spec hex
      have hWn : W n = V n := ite_eq_left_iff.mpr fun hnot ↦ False.elim <| by
        push Not at hnot; obtain ⟨m, hm, hVm⟩ := hnot
        exact Nat.find_min hex hm (hVm.trans hn_eq)
      exact mem_iUnion.mpr ⟨n, by rw [hWn, hn_eq]; exact mem_connectedComponentIn hx⟩
    · dsimp only [W, V]; split_ifs
      · exact connectedComponentIn_subset U _
      all_goals exact empty_subset _
  rw [hcov, measure_iUnion hW_disj (fun n ↦ (hW_open n).measurableSet),
    measure_iUnion hW_disj (fun n ↦ (hW_open n).measurableSet), ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n ↦ measure_le_of_isPreconnected_isOpen hIcc (hW_open n) (hW_conn n)

private lemma measure_le_mul_volume_of_Icc_le {C : ℝ≥0} {ν : Measure ℝ}
    (hIcc : ∀ a b : ℝ, a < b → ν (Icc a b) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a)) :
    ν ≤ (C : ℝ≥0∞) • (volume : Measure ℝ) := by
  intro s
  rw [smul_apply, smul_eq_mul]
  rcases eq_or_ne C 0 with rfl | hC0
  · simp only [ENNReal.coe_zero, zero_mul] at hIcc ⊢
    have hcov : (univ : Set ℝ) = ⋃ n : ℕ, Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_Icc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have h0 : ν univ = 0 := by
      rw [hcov]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hIcc _ _ (by linarith))
    exact nonpos_iff_eq_zero.mpr (measure_mono_null (subset_univ s) h0)
  · have hc0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hC0
    have hctop : (C : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    rw [Set.measure_eq_iInf_isOpen s (volume : Measure ℝ), ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun U ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun hsU ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun hU ↦ ?_
    exact (measure_mono hsU).trans (measure_le_of_isOpen hIcc hU)

private lemma range_imagAxisParam_eq : range imagAxisParam = imagAxisSet := by
  ext s
  simp only [mem_range, mem_imagAxisSet_iff, imagAxisParam_def]
  refine ⟨?_, fun hs ↦ ⟨s.im, Complex.ext (by simp [hs]) (by simp)⟩⟩
  rintro ⟨ω, rfl⟩
  simp

private lemma map_comap_restrict_imagAxisSet (μ : Measure ℂ) :
    ((μ.restrict imagAxisSet).comap imagAxisParam).map imagAxisParam = μ.restrict imagAxisSet := by
  ext E hE
  rw [Measure.map_apply measurableEmbedding_imagAxisParam.measurable hE,
    Measure.comap_apply imagAxisParam measurableEmbedding_imagAxisParam.injective
      (fun _ hs ↦ measurableEmbedding_imagAxisParam.measurableSet_image.mpr hs)
      (μ.restrict imagAxisSet) (hE.preimage measurableEmbedding_imagAxisParam.measurable),
    image_preimage_eq_inter_range, range_imagAxisParam_eq,
    Measure.restrict_apply (hE.inter isClosed_imagAxisSet.measurableSet),
    inter_assoc, inter_self, ← Measure.restrict_apply hE]

end ForwardHelpers

/-- Boundary domination of a half-plane Carleson measure along the imaginary axis:
`μ.restrict imagAxisSet ≤ (ENNReal.ofReal (2 * Real.pi) * C) • imagAxisMeasure`. -/
theorem IsHalfPlaneCarlesonMeasureWith.restrict_imagAxisSet_le {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) :
    μ.restrict imagAxisSet ≤ (ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞)) • imagAxisMeasure := by
  have hν₀ : (μ.restrict imagAxisSet).comap imagAxisParam ≤ (C : ℝ≥0∞) • (volume : Measure ℝ) :=
    measure_le_mul_volume_of_Icc_le fun _ _ hab ↦ comap_restrict_imagAxisSet_Icc_le hμ hab
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [← map_comap_restrict_imagAxisSet μ,
    Measure.map_apply measurableEmbedding_imagAxisParam.measurable hE]
  calc ((μ.restrict imagAxisSet).comap imagAxisParam) (imagAxisParam ⁻¹' E)
      ≤ ((C : ℝ≥0∞) • (volume : Measure ℝ)) (imagAxisParam ⁻¹' E) := hν₀ _
    _ = (C : ℝ≥0∞) * (Measure.map imagAxisParam (volume : Measure ℝ)) E := by
        rw [smul_apply, smul_eq_mul,
          Measure.map_apply measurableEmbedding_imagAxisParam.measurable hE]
    _ = (ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞)) * imagAxisMeasure E := by
        rw [imagAxisMeasure_def, smul_apply, smul_eq_mul]
        calc (C : ℝ≥0∞) * (Measure.map imagAxisParam volume) E
            = (C : ℝ≥0∞) * ((ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi)⁻¹) *
                (Measure.map imagAxisParam volume) E) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ Real.two_pi_pos.ne',
                ENNReal.ofReal_one, one_mul]
          _ = (ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞)) *
                (ENNReal.ofReal (2 * Real.pi)⁻¹ * (Measure.map imagAxisParam volume) E) := by ring
    _ = ((ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞)) • imagAxisMeasure) E := by
        rw [smul_apply, smul_eq_mul]

section ForwardBoundaryAndInterior

private lemma lintegral_canonicalExt_sq_imagAxisMeasure (F : HalfPlaneH2Space) :
    ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂imagAxisMeasure =
      ENNReal.ofReal (‖F‖ ^ 2) := by
  have hme : Measurable (fun s : ℂ ↦ ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ (2 : ℕ)) :=
    (HalfPlaneH2Space.measurable_canonicalExt F).eNorm.pow_const 2
  have hsmul : ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂imagAxisMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2
          ∂(Measure.map imagAxisParam volume) := by
    rw [imagAxisMeasure_def, lintegral_smul_measure]; rfl
  rw [hsmul, lintegral_map hme measurableEmbedding_imagAxisParam.measurable]
  have hint := HalfPlaneH2Space.integrable_norm_canonicalExt_sq F
  have hreal : ENNReal.ofReal (∫ ω : ℝ, ‖HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ))‖ ^ 2) =
      ∫⁻ ω : ℝ, ‖HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ))‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [imagAxisParam_def] at hreal ⊢
  rw [← hreal, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    ← HalfPlaneH2Space.norm_sq_eq_integral_canonicalExt F]

private lemma lintegral_canonicalExt_sq_imagAxisSet_le {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) (F : HalfPlaneH2Space) :
    ∫⁻ s in imagAxisSet, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
  calc ∫⁻ s in imagAxisSet, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2
          ∂((ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞)) • imagAxisMeasure) :=
        lintegral_mono' hμ.restrict_imagAxisSet_le le_rfl
    _ = ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞) *
          ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂imagAxisMeasure := by
        rw [lintegral_smul_measure]; rfl
    _ = ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
        rw [lintegral_canonicalExt_sq_imagAxisMeasure]

private def swapReImHomeomorph : ℂ ≃ₜ ℝ × ℝ where
  toFun s := (s.im, s.re)
  invFun p := (p.2 : ℂ) + I * (p.1 : ℂ)
  left_inv s := by apply Complex.ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := Complex.continuous_im.prodMk Complex.continuous_re
  continuous_invFun := (Complex.continuous_ofReal.comp continuous_snd).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))

private lemma preimage_swapReIm_carlesonTent_subset (c r : ℝ) :
    swapReImHomeomorph ⁻¹' carlesonTent c r ⊆ halfPlaneCarlesonSquare c r := by
  intro s hs
  rw [mem_preimage, mem_carlesonTent_iff] at hs
  rcases hs with ⟨hdist, hre0, hre_r⟩
  change dist s.im c < r at hdist
  rw [Real.dist_eq, abs_lt] at hdist
  exact mem_halfPlaneCarlesonSquare_iff.mpr
    ⟨hre0.le, hre_r.le.trans (by linarith), by linarith [hdist.1], by linarith [hdist.2]⟩

private lemma isCarlesonMeasureWith_map_swapReIm {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) :
    IsCarlesonMeasureWith C (volume : Measure ℝ)
      ((μ.restrict openRightHalfPlane).map swapReImHomeomorph) := by
  refine ⟨?_, fun c r hr ↦ ?_⟩
  · rw [Measure.map_apply swapReImHomeomorph.continuous.measurable
      (MeasurableSet.univ.prod measurableSet_Iic)]
    have hempty : (swapReImHomeomorph ⁻¹' (Set.univ ×ˢ Iic (0 : ℝ))) ∩ openRightHalfPlane = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, mem_Iic, true_and,
        mem_openRightHalfPlane_iff, mem_empty_iff_false, iff_false, not_and]
      intro hs1 hs2
      change s.re ≤ 0 at hs1
      linarith
    rw [Measure.restrict_apply ((MeasurableSet.univ.prod measurableSet_Iic).preimage
      swapReImHomeomorph.continuous.measurable), hempty, measure_empty]
  · rw [Measure.map_apply swapReImHomeomorph.continuous.measurable
      (measurableSet_carlesonTent c r)]
    have h1 : (μ.restrict openRightHalfPlane) (swapReImHomeomorph ⁻¹' carlesonTent c r) ≤
        μ (swapReImHomeomorph ⁻¹' carlesonTent c r) := Measure.restrict_le_self _
    have h2 : μ (swapReImHomeomorph ⁻¹' carlesonTent c r) ≤ μ (halfPlaneCarlesonSquare c r) :=
      measure_mono (preimage_swapReIm_carlesonTent_subset c r)
    have h3 := hμ.2 c hr
    rw [← Real.volume_ball c r] at h3
    exact (h1.trans h2).trans h3

private lemma poisson_integral_enorm_le (F : HalfPlaneH2Space) (ξ : ℝ) {y x : ℝ}
    (hx : 0 < x) (hyξ : dist y ξ < x) :
    ‖HalfPlaneH2Space.eval F ((x : ℂ) + I * (y : ℂ))‖ₑ ≤
      ENNReal.ofReal (10 / Real.pi) *
        TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
          (fun ω : ℝ ↦ HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ))) ξ := by
  let f : ℝ → ℂ := fun ω ↦ HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ))
  have hf_meas : Measurable (fun ω : ℝ ↦ ‖f ω‖ₑ) :=
    ((HalfPlaneH2Space.measurable_canonicalExt F).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).eNorm
  rw [HalfPlaneH2Space.eval_eq_poisson_integral_canonicalExt F hx, eNorm_mul]
  have hpi_norm : ‖((Real.pi⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal Real.pi⁻¹ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have hint_le : ‖∫ ω : ℝ, ((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) * f ω‖ₑ ≤
      ∫⁻ ω : ℝ, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω ↦ ?_)
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hx.le (by positivity))]
  let B₀ : Set ℝ := ball y x
  let S : ℕ → Set ℝ := fun k ↦ ball y ((2 : ℝ) ^ (k + 1) * x) \ ball y ((2 : ℝ) ^ k * x)
  have hcov : (univ : Set ℝ) = B₀ ∪ ⋃ k : ℕ, S k := by
    ext ω
    simp only [mem_univ, mem_union, mem_iUnion, Set.mem_sdiff, mem_ball, true_iff, B₀, S]
    by_cases h0 : dist ω y < x
    · exact Or.inl h0
    · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (dist ω y / x) one_lt_two
      have hex : ∃ n : ℕ, dist ω y < (2 : ℝ) ^ n * x := ⟨N, (div_lt_iff₀ hx).mp hN⟩
      set m := Nat.find hex
      have hm_spec : dist ω y < (2 : ℝ) ^ m * x := Nat.find_spec hex
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ h0 (by simpa [hm0] using hm_spec)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hspec : dist ω y < (2 : ℝ) ^ (k + 1) * x := by
        rw [← Nat.succ_eq_add_one, ← hk]; exact hm_spec
      have hmin : ¬ dist ω y < (2 : ℝ) ^ k * x :=
        Nat.find_min hex (show k < Nat.find hex by omega)
      exact Or.inr ⟨k, hspec, hmin⟩
  have hsplit : ∫⁻ ω : ℝ, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ ≤
      (∫⁻ ω in B₀, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ) +
        ∑' k : ℕ, ∫⁻ ω in S k, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ := by
    rw [← setLIntegral_univ, hcov]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_iUnion_le _ _))
  let hM := TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) f ξ
  have hB₀_mem : ξ ∈ ball y x := by rwa [mem_ball, dist_comm]
  have hB₀_le : ∫⁻ ω in B₀, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ ≤ 2 * hM := by
    have hpt : ∀ ω ∈ B₀, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ ≤
        ENNReal.ofReal x⁻¹ * ‖f ω‖ₑ := fun ω _ ↦ by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [div_le_iff₀ (by positivity)]
      calc x = x⁻¹ * x ^ 2 := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
        _ ≤ x⁻¹ * (x ^ 2 + (y - ω) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (inv_nonneg.mpr hx.le)
    calc ∫⁻ ω in B₀, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ
        ≤ ∫⁻ ω in B₀, ENNReal.ofReal x⁻¹ * ‖f ω‖ₑ := setLIntegral_mono_ae' measurableSet_ball
          (ae_of_all _ hpt)
      _ = ENNReal.ofReal x⁻¹ * ∫⁻ ω in B₀, ‖f ω‖ₑ := lintegral_const_mul _ hf_meas
      _ = ENNReal.ofReal x⁻¹ * (volume B₀ * ⨍⁻ ω in B₀, ‖f ω‖ₑ) := by
          rw [setLAverage_eq, ENNReal.mul_div_cancel (by rw [Real.volume_ball]; positivity)
            (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)]
      _ = (ENNReal.ofReal x⁻¹ * ENNReal.ofReal (2 * x)) * ⨍⁻ ω in B₀, ‖f ω‖ₑ := by
          rw [Real.volume_ball, mul_assoc]
      _ = 2 * ⨍⁻ ω in B₀, ‖f ω‖ₑ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),
            show x⁻¹ * (2 * x) = 2 by field_simp [hx.ne'], ENNReal.ofReal_ofNat]
      _ ≤ 2 * hM :=
          mul_le_mul_right (TauCeti.setLAverage_le_uncenteredMaximalFunction _ _ hB₀_mem) _
  have hS_le : ∀ k : ℕ, ∫⁻ ω in S k, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ ≤
      4 * (2⁻¹ : ℝ≥0∞) ^ k * hM := fun k ↦ by
    let R := (2 : ℝ) ^ (k + 1) * x
    have hSk_sub : S k ⊆ ball y R := sdiff_subset
    have hξ_mem : ξ ∈ ball y R := by
      rw [mem_ball, dist_comm]
      have h1 : x ≤ R := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      exact hyξ.trans_le h1
    have hpt : ∀ ω ∈ S k, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ ≤
        ENNReal.ofReal ((4 ^ k * x)⁻¹) * ‖f ω‖ₑ := fun ω hω ↦ by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hnot : (2 : ℝ) ^ k * x ≤ |y - ω| := by
        have := hω.2
        rw [mem_ball, not_lt, Real.dist_eq, abs_sub_comm] at this
        exact this
      have hden_le : (4 : ℝ) ^ k * x ^ 2 ≤ x ^ 2 + (y - ω) ^ 2 := by
        have hsq : ((2 : ℝ) ^ k * x) ^ 2 ≤ (y - ω) ^ 2 := by
          rw [← sq_abs (y - ω)]
          exact pow_le_pow_left₀ (by positivity) hnot 2
        have h4 : (4 : ℝ) ^ k * x ^ 2 = ((2 : ℝ) ^ k * x) ^ 2 := by
          rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k]
        linarith [sq_nonneg x]
      rw [div_le_iff₀ (by positivity)]
      calc x = ((4 : ℝ) ^ k * x)⁻¹ * ((4 : ℝ) ^ k * x ^ 2) := by
            field_simp [hx.ne', (pow_pos (by norm_num : (0 : ℝ) < 4) k).ne']
        _ ≤ ((4 : ℝ) ^ k * x)⁻¹ * (x ^ 2 + (y - ω) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
    calc ∫⁻ ω in S k, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ
        ≤ ∫⁻ ω in S k, ENNReal.ofReal ((4 ^ k * x)⁻¹) * ‖f ω‖ₑ :=
          setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball) (ae_of_all _ hpt)
      _ ≤ ∫⁻ ω in ball y R, ENNReal.ofReal ((4 ^ k * x)⁻¹) * ‖f ω‖ₑ :=
          lintegral_mono_set hSk_sub
      _ = ENNReal.ofReal ((4 ^ k * x)⁻¹) * ∫⁻ ω in ball y R, ‖f ω‖ₑ :=
          lintegral_const_mul _ hf_meas
      _ = ENNReal.ofReal ((4 ^ k * x)⁻¹) * (volume (ball y R) * ⨍⁻ ω in ball y R, ‖f ω‖ₑ) := by
          rw [setLAverage_eq, ENNReal.mul_div_cancel (by rw [Real.volume_ball]; positivity)
            (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)]
      _ = (ENNReal.ofReal ((4 ^ k * x)⁻¹) * ENNReal.ofReal (2 * R)) *
            ⨍⁻ ω in ball y R, ‖f ω‖ₑ := by rw [Real.volume_ball, mul_assoc]
      _ = 4 * (2⁻¹ : ℝ≥0∞) ^ k * ⨍⁻ ω in ball y R, ‖f ω‖ₑ := by
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity)]
          have halg : (4 ^ k * x)⁻¹ * (2 * R) = 4 * (2⁻¹ : ℝ) ^ k := by
            dsimp only [R]
            rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]]
            rw [pow_succ', inv_pow]
            have h2k : (2 : ℝ) ^ k ≠ 0 := (pow_pos zero_lt_two k).ne'
            field_simp [hx.ne', h2k]
            ring
          rw [halg, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]
      _ ≤ 4 * (2⁻¹ : ℝ≥0∞) ^ k * hM := mul_le_mul_right
          (TauCeti.setLAverage_le_uncenteredMaximalFunction _ _ hξ_mem) _
  have htsum_le : ∑' k : ℕ, ∫⁻ ω in S k, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ ≤
      8 * hM := by
    calc ∑' k : ℕ, ∫⁻ ω in S k, ENNReal.ofReal (x / (x ^ 2 + (y - ω) ^ 2)) * ‖f ω‖ₑ
        ≤ ∑' k : ℕ, (4 * hM) * (2⁻¹ : ℝ≥0∞) ^ k :=
          tsum_le_tsum fun k ↦ (hS_le k).trans_eq (by ring)
      _ = (4 * hM) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = 8 * hM := by rw [ENNReal.tsum_geometric_two]; ring
  calc ‖((Real.pi⁻¹ : ℝ) : ℂ)‖ₑ * ‖∫ ω : ℝ, ((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) * f ω‖ₑ
      ≤ ENNReal.ofReal Real.pi⁻¹ * (2 * hM + 8 * hM) := by
        rw [hpi_norm]
        exact mul_le_mul_right (hint_le.trans (hsplit.trans (add_le_add hB₀_le htsum_le))) _
    _ = ENNReal.ofReal (10 / Real.pi) * hM := by
        rw [show (2 : ℝ≥0∞) * hM + 8 * hM = 10 * hM by ring, ← mul_assoc,
          ← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
          mul_comm Real.pi⁻¹ 10, div_eq_mul_inv]

private lemma lintegral_canonicalExt_sq_openRightHalfPlane_le {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) (F : HalfPlaneH2Space) :
    ∫⁻ s in openRightHalfPlane, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (6553600 / Real.pi) * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
  let u : ℝ × ℝ → ℂ := fun p ↦
    if 0 < p.2 then HalfPlaneH2Space.eval F ((p.2 : ℂ) + I * (p.1 : ℂ)) else 0
  let f : ℝ → ℂ := fun ω ↦ HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ))
  have hu_meas : Measurable u := by
    have heval : ContinuousOn
        (fun p : ℝ × ℝ ↦ HalfPlaneH2Space.eval F (swapReImHomeomorph.symm p))
        {p : ℝ × ℝ | 0 < p.2} :=
      (HalfPlaneH2Space.differentiableOn_eval F).continuousOn.comp
        swapReImHomeomorph.symm.continuous.continuousOn fun p hp ↦ by
          rw [mem_openRightHalfPlane_iff]; simpa [swapReImHomeomorph] using hp
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    rw [show u = {p : ℝ × ℝ | 0 < p.2}.piecewise
        (fun p : ℝ × ℝ ↦ HalfPlaneH2Space.eval F (swapReImHomeomorph.symm p)) 0 from rfl]
    exact heval.measurable_piecewise continuousOn_const hopen.measurableSet
  have hf_meas : Measurable f := (HalfPlaneH2Space.measurable_canonicalExt F).comp
    (continuous_const.mul Complex.continuous_ofReal).measurable
  let νp := (μ.restrict openRightHalfPlane).map swapReImHomeomorph
  have hνp := isCarlesonMeasureWith_map_swapReIm hμ
  have hmap_eq : ∫⁻ s in openRightHalfPlane, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ =
      ∫⁻ p : ℝ × ℝ, ‖u p‖ₑ ^ (2 : ℝ) ∂νp := by
    have hmeas_l : Measurable (fun p : ℝ × ℝ ↦ ‖u p‖ₑ ^ (2 : ℝ)) := hu_meas.eNorm.pow_const 2
    rw [lintegral_map hmeas_l swapReImHomeomorph.continuous.measurable]
    refine setLIntegral_congr_fun isOpen_openRightHalfPlane.measurableSet fun s hs ↦ ?_
    have hsre : 0 < (swapReImHomeomorph s).2 := (mem_openRightHalfPlane_iff).mp hs
    have hsymm : ((swapReImHomeomorph s).2 : ℂ) + I * ((swapReImHomeomorph s).1 : ℂ) = s := by
      apply Complex.ext <;> simp [swapReImHomeomorph]
    simp only [u, hsre, ↓reduceIte, hsymm,
      HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane F hs, ENNReal.rpow_two]
  have hN_le : ∀ ξ : ℝ, nontangentialMaximalFunction 1 u ξ ≤
      ENNReal.ofReal (10 / Real.pi) * TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) f ξ :=
    fun ξ ↦ nontangentialMaximalFunction_le fun p hp ↦ by
      rw [mem_nontangentialCone_iff, one_mul] at hp
      simpa only [u, hp.1, ↓reduceIte] using poisson_integral_enorm_le F ξ hp.1 hp.2
  have hcar : ∫⁻ p : ℝ × ℝ, ‖u p‖ₑ ^ (2 : ℝ) ∂νp ≤
      (C : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 * ∫⁻ ξ : ℝ, nontangentialMaximalFunction 1 u ξ ^ (2 : ℝ) :=
    lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one
      isDoublingMeasureWith_two_volume_real hνp hu_meas.eNorm.aemeasurable (by norm_num)
  have hmax : ∫⁻ ξ : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) f ξ ^ (2 : ℝ) ≤
      ENNReal.ofReal 8 * (2 : ℝ≥0∞) ^ 6 * ∫⁻ ω : ℝ, ‖f ω‖ₑ ^ (2 : ℝ) := by
    have h0 :=
      isDoublingMeasureWith_two_volume_real.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
        hf_meas.eNorm.aemeasurable (by norm_num : (1 : ℝ) < 2)
    rw [TauCeti.uncenteredMaximalFunction_enorm] at h0
    simpa only [show (2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1) = 8 by norm_num, ENNReal.coe_ofNat] using h0
  have hf_int : ∫⁻ ω : ℝ, ‖f ω‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖F‖ ^ 2) := by
    have hint := HalfPlaneH2Space.integrable_norm_canonicalExt_sq F
    have hr : ∫⁻ ω : ℝ, ‖f ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ ω : ℝ, ‖f ω‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
    have hnorm : ∫ ω : ℝ, ‖f ω‖ ^ 2 = 2 * Real.pi * ‖F‖ ^ 2 := by
      dsimp only [f]
      rw [HalfPlaneH2Space.norm_sq_eq_integral_canonicalExt F]
      field_simp [Real.two_pi_pos.ne']
    rw [hr, hnorm, ENNReal.ofReal_mul (by positivity)]
  have hN_int : ∫⁻ ξ : ℝ, nontangentialMaximalFunction 1 u ξ ^ (2 : ℝ) ≤
      ENNReal.ofReal (10 / Real.pi) ^ (2 : ℝ) *
        ∫⁻ ξ : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) f ξ ^ (2 : ℝ) := by
    calc ∫⁻ ξ : ℝ, nontangentialMaximalFunction 1 u ξ ^ (2 : ℝ)
        ≤ ∫⁻ ξ : ℝ, (ENNReal.ofReal (10 / Real.pi) *
            TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) f ξ) ^ (2 : ℝ) :=
          lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow (hN_le ξ) (by norm_num)
      _ = ∫⁻ ξ : ℝ, ENNReal.ofReal (10 / Real.pi) ^ (2 : ℝ) *
            TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) f ξ ^ (2 : ℝ) :=
          lintegral_congr_ae (ae_of_all _ fun ξ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
      _ = ENNReal.ofReal (10 / Real.pi) ^ (2 : ℝ) *
            ∫⁻ ξ : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) f ξ ^ (2 : ℝ) :=
          lintegral_const_mul _ ((TauCeti.measurable_uncenteredMaximalFunction _ _).pow_const 2)
  have hconst : (C : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
      (ENNReal.ofReal (10 / Real.pi) ^ (2 : ℝ) *
        (ENNReal.ofReal 8 * (2 : ℝ≥0∞) ^ 6 * ENNReal.ofReal (2 * Real.pi))) =
      ENNReal.ofReal (6553600 / Real.pi) * (C : ℝ≥0∞) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
      show (2 : ℝ≥0∞) ^ 6 = ENNReal.ofReal (2 ^ 6) by rw [ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]]
    have hpi : ENNReal.ofReal ((10 / Real.pi) ^ 2) *
        (ENNReal.ofReal 8 * ENNReal.ofReal (2 ^ 6) * ENNReal.ofReal (2 * Real.pi)) *
        ENNReal.ofReal (2 ^ 6) = ENNReal.ofReal (6553600 / Real.pi) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [Real.pi_pos.ne']
      norm_num
    calc (C : ℝ≥0∞) * ENNReal.ofReal (2 ^ 6) * (ENNReal.ofReal ((10 / Real.pi) ^ 2) *
            (ENNReal.ofReal 8 * ENNReal.ofReal (2 ^ 6) * ENNReal.ofReal (2 * Real.pi)))
        = (ENNReal.ofReal ((10 / Real.pi) ^ 2) *
            (ENNReal.ofReal 8 * ENNReal.ofReal (2 ^ 6) * ENNReal.ofReal (2 * Real.pi)) *
            ENNReal.ofReal (2 ^ 6)) * (C : ℝ≥0∞) := by ring
      _ = ENNReal.ofReal (6553600 / Real.pi) * (C : ℝ≥0∞) := by rw [hpi]
  calc ∫⁻ s in openRightHalfPlane, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ
      = ∫⁻ p : ℝ × ℝ, ‖u p‖ₑ ^ (2 : ℝ) ∂νp := hmap_eq
    _ ≤ (C : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 * ∫⁻ ξ : ℝ, nontangentialMaximalFunction 1 u ξ ^ (2 : ℝ) := hcar
    _ ≤ (C : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          (ENNReal.ofReal (10 / Real.pi) ^ (2 : ℝ) *
            (ENNReal.ofReal 8 * (2 : ℝ≥0∞) ^ 6 *
              (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖F‖ ^ 2)))) :=
        mul_le_mul_right (hN_int.trans (mul_le_mul_right (hmax.trans_eq (by rw [hf_int])) _)) _
    _ = (C : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          (ENNReal.ofReal (10 / Real.pi) ^ (2 : ℝ) *
            (ENNReal.ofReal 8 * (2 : ℝ≥0∞) ^ 6 * ENNReal.ofReal (2 * Real.pi))) *
          ENNReal.ofReal (‖F‖ ^ 2) := by ring
    _ = ENNReal.ofReal (6553600 / Real.pi) * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
        rw [hconst]

end ForwardBoundaryAndInterior

/-- **Quantitative Half-Plane Carleson `H²` Embedding Inequality**: if
`IsHalfPlaneCarlesonMeasureWith C μ`, then for every `F : HalfPlaneH2Space`,
`∫⁻ s, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ ≤ 2 ^ 22 * C * ENNReal.ofReal (‖F‖ ^ 2)`. -/
theorem IsHalfPlaneCarlesonMeasureWith.lintegral_canonicalExt_sq_le {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) (F : HalfPlaneH2Space) :
    ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ ≤
      (2 : ℝ≥0∞) ^ 22 * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
  have hsplit1 : ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ =
      ∫⁻ s in closedRightHalfPlane, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ +
        ∫⁻ s in closedRightHalfPlaneᶜ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ :=
    (lintegral_add_compl _ isClosed_closedRightHalfPlane.measurableSet).symm
  have hcompl : ∫⁻ s in closedRightHalfPlaneᶜ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ = 0 :=
    setLIntegral_measure_zero _ _ hμ.1
  have hclosed : closedRightHalfPlane = imagAxisSet ∪ openRightHalfPlane := by
    ext s
    simp only [mem_closedRightHalfPlane_iff, mem_union, mem_imagAxisSet_iff,
      mem_openRightHalfPlane_iff]
    exact le_iff_eq_or_lt.trans (by simp [eq_comm])
  have hsplit2 : ∫⁻ s in closedRightHalfPlane, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ ≤
      ∫⁻ s in imagAxisSet, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ +
        ∫⁻ s in openRightHalfPlane, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ := by
    rw [hclosed]
    exact lintegral_union_le _ _ _
  have hbdry := lintegral_canonicalExt_sq_imagAxisSet_le hμ F
  have hint := lintegral_canonicalExt_sq_openRightHalfPlane_le hμ F
  have hconst_le : ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (6553600 / Real.pi) ≤
      (2 : ℝ≥0∞) ^ 22 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) ^ 22 = ENNReal.ofReal (2 ^ 22) by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hdiv : 6553600 / Real.pi < 6553600 / 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi3
    linarith
  calc ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ s in imagAxisSet, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ +
          ∫⁻ s in openRightHalfPlane, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ := by
        rw [hsplit1, hcompl, add_zero]; exact hsplit2
    _ ≤ ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) +
          ENNReal.ofReal (6553600 / Real.pi) * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) :=
        add_le_add hbdry hint
    _ = (ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (6553600 / Real.pi)) *
          (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by ring
    _ ≤ (2 : ℝ≥0∞) ^ 22 * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) :=
        mul_le_mul_left (mul_le_mul_left hconst_le _) _

/-! ### 3. Converse via Cauchy Reproducing Kernels and Equivalence -/

/-- **Converse Carleson square estimate from an `H²` embedding bound**: if
`μ closedRightHalfPlaneᶜ = 0` and
`∫⁻ s, ‖canonicalExt F s‖ₑ ^ 2 ∂μ ≤ K * ENNReal.ofReal (‖F‖ ^ 2)` for all `F`, then
`IsHalfPlaneCarlesonMeasureWith ((17 / 8 : ℝ≥0) * K) μ`. -/
theorem isHalfPlaneCarlesonMeasureWith_of_lintegral_canonicalExt_sq_le {μ : Measure ℂ}
    (hμ_supp : μ closedRightHalfPlaneᶜ = 0) {K : ℝ≥0}
    (hK : ∀ F : HalfPlaneH2Space,
      ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ ≤
        (K : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2)) :
    IsHalfPlaneCarlesonMeasureWith ((17 / 8 : ℝ≥0) * K) μ := by
  refine ⟨hμ_supp, fun t L hL ↦ ?_⟩
  let w : ℂ := ((2 * L : ℝ) : ℂ) + I * (t : ℂ)
  have hw : w ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; simp [w, hL]
  let F := HalfPlaneH2Space.reproducingKernel w
  have hnorm_F : ‖F‖ ^ 2 = (4 * L)⁻¹ := by
    rw [HalfPlaneH2Space.norm_reproducingKernel_sq hw]
    simp only [w, add_re, ofReal_re, mul_re, I_re, ofReal_im, zero_mul, sub_zero, I_im, one_mul,
      add_zero]
    ring_nf
  have hlower : ∀ s ∈ halfPlaneCarlesonSquare t L,
      ENNReal.ofReal ((17 * L ^ 2)⁻¹) ≤ ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 := by
    intro s hs
    have hs_closed : s ∈ closedRightHalfPlane :=
      halfPlaneCarlesonSquare_subset_closedRightHalfPlane t L hs
    rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hw hs_closed]
    rcases mem_halfPlaneCarlesonSquare_iff.mp hs with ⟨hre0, hre2, him1, him2⟩
    have hre_bound : 0 ≤ (s + star w).re ∧ (s + star w).re ≤ 4 * L := by
      simp only [w, add_re, Complex.star_def, conj_re, ofReal_re, mul_re, I_re, ofReal_im,
        zero_mul, sub_zero, I_im, one_mul, add_zero]
      exact ⟨by linarith, by linarith⟩
    have him_bound : |(s + star w).im| ≤ L := by
      simp only [w, add_im, Complex.star_def, conj_im, ofReal_im, mul_im, I_re, ofReal_re,
        zero_mul, I_im, one_mul, add_zero, neg_add_rev, neg_zero, add_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnsq_le : Complex.normSq (s + star w) ≤ 17 * L ^ 2 := by
      rw [Complex.normSq_apply]
      have h1 : (s + star w).re * (s + star w).re ≤ (4 * L) ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ hre_bound.1 hre_bound.2 2
      have h2 : (s + star w).im * (s + star w).im ≤ L ^ 2 := by
        rw [← sq, ← sq_abs (s + star w).im]; exact pow_le_pow_left₀ (abs_nonneg _) him_bound 2
      linarith
    have hnsq_pos : 0 < Complex.normSq (s + star w) := by
      rw [Complex.normSq_pos]
      intro h0
      have hre0' := congrArg Complex.re h0
      simp only [w, add_re, Complex.star_def, conj_re, ofReal_re, mul_re, I_re, ofReal_im,
        zero_mul, sub_zero, I_im, one_mul, add_zero, zero_re] at hre0'
      linarith
    have hnorm_sq : ‖(s + star w)⁻¹‖ ^ 2 = (Complex.normSq (s + star w))⁻¹ := by
      rw [norm_inv, inv_pow, Complex.sq_norm]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm_sq]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hnsq_pos hnsq_le)
  have hint_lower : ENNReal.ofReal ((17 * L ^ 2)⁻¹) * μ (halfPlaneCarlesonSquare t L) ≤
      (K : ℝ≥0∞) * ENNReal.ofReal ((4 * L)⁻¹) := by
    calc ENNReal.ofReal ((17 * L ^ 2)⁻¹) * μ (halfPlaneCarlesonSquare t L)
        = ∫⁻ _ in halfPlaneCarlesonSquare t L, ENNReal.ofReal ((17 * L ^ 2)⁻¹) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ s in halfPlaneCarlesonSquare t L, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ :=
          setLIntegral_mono_ae' (measurableSet_halfPlaneCarlesonSquare t L) (ae_of_all _ hlower)
      _ ≤ ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ :=
          setLIntegral_le_lintegral _ _
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := hK F
      _ = (K : ℝ≥0∞) * ENNReal.ofReal ((4 * L)⁻¹) := by rw [hnorm_F]
  have hmul := mul_le_mul_right hint_lower (ENNReal.ofReal (17 * L ^ 2))
  have h17_pos : (0 : ℝ) < 17 * L ^ 2 := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul h17_pos.le, mul_inv_cancel₀ h17_pos.ne',
    ENNReal.ofReal_one, one_mul] at hmul
  calc μ (halfPlaneCarlesonSquare t L)
      ≤ ENNReal.ofReal (17 * L ^ 2) * ((K : ℝ≥0∞) * ENNReal.ofReal ((4 * L)⁻¹)) := hmul
    _ = (K : ℝ≥0∞) * (ENNReal.ofReal (17 * L ^ 2) * ENNReal.ofReal ((4 * L)⁻¹)) := by ring
    _ = (K : ℝ≥0∞) * ENNReal.ofReal ((17 * L ^ 2) * (4 * L)⁻¹) := by
        rw [← ENNReal.ofReal_mul h17_pos.le]
    _ = (K : ℝ≥0∞) * ENNReal.ofReal ((17 / 8 : ℝ) * (2 * L)) := by
        rw [show (17 * L ^ 2) * (4 * L)⁻¹ = (17 / 8 : ℝ) * (2 * L) by field_simp [hL.ne']; ring]
    _ = ((17 / 8 : ℝ≥0) * K : ℝ≥0) * ENNReal.ofReal (2 * L) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal (17 / 8 : ℝ) = ((17 / 8 : ℝ≥0) : ℝ≥0∞) by
            rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl,
          ENNReal.coe_mul]
        ring

/-- **Half-Plane Carleson `H²` Embedding Equivalence**: a Borel measure `μ` vanishing outside
`closedRightHalfPlane` is a half-plane Carleson measure if and only if
`∫⁻ s, ‖canonicalExt F s‖ₑ ^ 2 ∂μ ≤ K * ENNReal.ofReal (‖F‖ ^ 2)` for some `K : ℝ≥0` and all
`F : HalfPlaneH2Space`. -/
theorem isHalfPlaneCarlesonMeasure_iff_exists_lintegral_le {μ : Measure ℂ}
    (hμ_supp : μ closedRightHalfPlaneᶜ = 0) :
    IsHalfPlaneCarlesonMeasure μ ↔
      ∃ K : ℝ≥0, ∀ F : HalfPlaneH2Space,
        ∫⁻ s : ℂ, ‖HalfPlaneH2Space.canonicalExt F s‖ₑ ^ 2 ∂μ ≤
          (K : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨(2 : ℝ≥0) ^ 22 * C, fun F ↦ ?_⟩,
    fun ⟨K, hK⟩ ↦ (isHalfPlaneCarlesonMeasureWith_of_lintegral_canonicalExt_sq_le hμ_supp hK)
      |>.isHalfPlaneCarlesonMeasure⟩
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    hC.lintegral_canonicalExt_sq_le F

/-! ### 4. Bundled Carleson Embedding Operator `HalfPlaneH2Space.carlesonEmbedding` -/

namespace HalfPlaneH2Space

/-- For every half-plane Carleson measure `μ` and `F : HalfPlaneH2Space`, `canonicalExt F`
belongs to `L²(μ)`. -/
theorem memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ) (F : HalfPlaneH2Space) :
    MemLp (canonicalExt F) 2 μ := by
  obtain ⟨C, hC⟩ := hμ
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (measurable_canonicalExt F).stronglyMeasurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact (hC.lintegral_canonicalExt_sq_le F).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.coe_lt_top)
      ENNReal.ofReal_lt_top)

/-- For every half-plane Carleson measure `μ` and `F : HalfPlaneH2Space`,
`s ↦ ‖canonicalExt F s‖ ^ 2` is `μ`-integrable. -/
theorem integrable_canonicalExt_sq_of_isHalfPlaneCarlesonMeasure {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ) (F : HalfPlaneH2Space) :
    Integrable (fun s : ℂ ↦ ‖canonicalExt F s‖ ^ 2) μ := by
  have hmem := memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

/-- Real-valued `L²(μ)` Carleson embedding inequality for `IsHalfPlaneCarlesonMeasureWith C μ`. -/
theorem integral_canonicalExt_sq_le_of_isHalfPlaneCarlesonMeasureWith {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) (F : HalfPlaneH2Space) :
    ∫ s : ℂ, ‖canonicalExt F s‖ ^ 2 ∂μ ≤ (2 : ℝ) ^ 22 * C * ‖F‖ ^ 2 := by
  have hint := integrable_canonicalExt_sq_of_isHalfPlaneCarlesonMeasure
    hμ.isHalfPlaneCarlesonMeasure F
  have heq : ENNReal.ofReal (∫ s : ℂ, ‖canonicalExt F s‖ ^ 2 ∂μ) =
      ∫⁻ s : ℂ, ‖canonicalExt F s‖ₑ ^ 2 ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hle := heq.le.trans (hμ.lintegral_canonicalExt_sq_le F)
  have hrhs : (2 : ℝ≥0∞) ^ 22 * (C : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) =
      ENNReal.ofReal ((2 : ℝ) ^ 22 * C * ‖F‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  rw [hrhs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma ae_eq_of_eqOn_openRightHalfPlane_of_ae_imagAxisMeasure {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ) {f g : ℂ → ℂ}
    (hopen : ∀ s ∈ openRightHalfPlane, f s = g s) (him : f =ᵐ[imagAxisMeasure] g) :
    f =ᵐ[μ] g := by
  obtain ⟨C, hC⟩ := hμ
  rw [EventuallyEq, ae_iff] at him ⊢
  obtain ⟨T, hT_sub, hT_meas, hT_null⟩ := exists_measurable_superset_of_null him
  have hsub : {s : ℂ | ¬ f s = g s} ⊆ closedRightHalfPlaneᶜ ∪ (imagAxisSet ∩ T) := by
    intro s hs
    by_cases hs_closed : s ∈ closedRightHalfPlane
    · right
      have hs_im : s ∈ imagAxisSet := by
        rw [mem_imagAxisSet_iff]
        by_contra hne
        have hs_open : s ∈ openRightHalfPlane := by
          rw [mem_openRightHalfPlane_iff]
          exact lt_of_le_of_ne ((mem_closedRightHalfPlane_iff).mp hs_closed) (Ne.symm hne)
        exact hs (hopen s hs_open)
      exact ⟨hs_im, hT_sub hs⟩
    · exact Or.inl hs_closed
  have hnull_im : μ (imagAxisSet ∩ T) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply hT_meas]
    have hle : (μ.restrict imagAxisSet) T ≤
        (ENNReal.ofReal (2 * Real.pi) * (C : ℝ≥0∞)) * imagAxisMeasure T :=
      hC.restrict_imagAxisSet_le T
    rw [hT_null, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  exact measure_mono_null hsub (measure_union_null hC.1 hnull_im)

/-- Almost-everywhere additivity of `canonicalExt` with respect to any half-plane Carleson
measure `μ`. -/
theorem canonicalExt_add_ae_of_isHalfPlaneCarlesonMeasure {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ) (F G : HalfPlaneH2Space) :
    canonicalExt (F + G) =ᵐ[μ] fun s ↦ canonicalExt F s + canonicalExt G s :=
  ae_eq_of_eqOn_openRightHalfPlane_of_ae_imagAxisMeasure hμ
    (fun s hs ↦ by simp [canonicalExt_of_mem_openRightHalfPlane, eval_add, hs])
    (canonicalExt_add_ae F G)

/-- Almost-everywhere `ℂ`-scalar homogeneity of `canonicalExt` with respect to any half-plane
Carleson measure `μ`. -/
theorem canonicalExt_smul_ae_of_isHalfPlaneCarlesonMeasure {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ) (c : ℂ) (F : HalfPlaneH2Space) :
    canonicalExt (c • F) =ᵐ[μ] fun s ↦ c * canonicalExt F s :=
  ae_eq_of_eqOn_openRightHalfPlane_of_ae_imagAxisMeasure hμ
    (fun s hs ↦ by simp [canonicalExt_of_mem_openRightHalfPlane, eval_smul, hs])
    (canonicalExt_smul_ae c F)

private lemma integral_norm_sq_Lp_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun a : α ↦ ⟪f a, f a⟫_ℂ) =
      fun a : α ↦ ((‖f a‖ ^ 2 : ℝ) : ℂ) by ext a; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

/-- The bounded `ℂ`-linear Carleson embedding operator `HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ`
sending `F` to the `L²(μ)` class of `canonicalExt F`. -/
def carlesonEmbedding {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ) :
    HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ :=
  let hC := Classical.choose_spec (isHalfPlaneCarlesonMeasure_iff.mp hμ)
  let C : ℝ≥0 := Classical.choose (isHalfPlaneCarlesonMeasure_iff.mp hμ)
  LinearMap.mkContinuous
    { toFun := fun F ↦ (memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).toLp (canonicalExt F)
      map_add' := fun F G ↦ by
        ext1
        filter_upwards [(memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ (F + G)).coeFn_toLp,
          Lp.coeFn_add ((memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).toLp _)
            ((memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ G).toLp _),
          (memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).coeFn_toLp,
          (memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ G).coeFn_toLp,
          canonicalExt_add_ae_of_isHalfPlaneCarlesonMeasure hμ F G] with s h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c F ↦ by
        ext1
        rw [RingHom.id_apply]
        filter_upwards [(memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ (c • F)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).toLp _),
          (memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).coeFn_toLp,
          canonicalExt_smul_ae_of_isHalfPlaneCarlesonMeasure hμ c F] with s h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4] }
    ((2 : ℝ) ^ 11 * Real.sqrt C) fun F ↦ by
      have hsq : ‖(memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).toLp
          (canonicalExt F)‖ ^ 2 ≤ (((2 : ℝ) ^ 11 * Real.sqrt C) * ‖F‖) ^ 2 := by
        rw [← integral_norm_sq_Lp_eq]
        have heq : ∫ s : ℂ, ‖((memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).toLp
            (canonicalExt F)) s‖ ^ 2 ∂μ = ∫ s : ℂ, ‖canonicalExt F s‖ ^ 2 ∂μ :=
          integral_congr_ae ((memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).coeFn_toLp.mono
            fun _ h ↦ by dsimp only; rw [h])
        rw [heq]
        calc ∫ s : ℂ, ‖canonicalExt F s‖ ^ 2 ∂μ
            ≤ (2 : ℝ) ^ 22 * (C : ℝ) * ‖F‖ ^ 2 :=
              integral_canonicalExt_sq_le_of_isHalfPlaneCarlesonMeasureWith hC F
          _ = (((2 : ℝ) ^ 11 * Real.sqrt C) * ‖F‖) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt C.coe_nonneg]; ring
      exact Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (by positivity))

/-- Definitional coercion formula for `Complex.HalfPlaneH2Space.carlesonEmbedding`. -/
theorem carlesonEmbedding_def {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ) :
    (carlesonEmbedding hμ : HalfPlaneH2Space → Lp ℂ 2 μ) =
      fun F ↦ (memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).toLp (canonicalExt F) := by
  rw [carlesonEmbedding]; rfl

/-- Evaluates `carlesonEmbedding hμ F` as the `toLp` class of `canonicalExt F`. -/
theorem carlesonEmbedding_eq_toLp {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ)
    (F : HalfPlaneH2Space) :
    carlesonEmbedding hμ F =
      (memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).toLp (canonicalExt F) := by
  rw [carlesonEmbedding, LinearMap.mkContinuous_apply]
  rfl

@[simp]
theorem carlesonEmbedding_coeFn_ae {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ)
    (F : HalfPlaneH2Space) :
    ((carlesonEmbedding hμ F : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] canonicalExt F := by
  rw [carlesonEmbedding_eq_toLp]
  exact (memLp_canonicalExt_of_isHalfPlaneCarlesonMeasure hμ F).coeFn_toLp

/-- Exact `L²(μ)` norm-squared identity for `carlesonEmbedding hμ F`. -/
theorem norm_carlesonEmbedding_sq_eq_integral {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ)
    (F : HalfPlaneH2Space) :
    ‖carlesonEmbedding hμ F‖ ^ 2 = ∫ s : ℂ, ‖canonicalExt F s‖ ^ 2 ∂μ := by
  rw [← integral_norm_sq_Lp_eq (carlesonEmbedding hμ F)]
  exact integral_congr_ae ((carlesonEmbedding_coeFn_ae hμ F).mono fun _ h ↦ by dsimp only; rw [h])

/-- Operator-apply norm bound for `carlesonEmbedding` in terms of `C : ℝ≥0`. -/
theorem norm_carlesonEmbedding_apply_le {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) (F : HalfPlaneH2Space) :
    ‖carlesonEmbedding hμ.isHalfPlaneCarlesonMeasure F‖ ≤ (2 : ℝ) ^ 11 * Real.sqrt C * ‖F‖ := by
  have hsq : ‖carlesonEmbedding hμ.isHalfPlaneCarlesonMeasure F‖ ^ 2 ≤
      ((2 : ℝ) ^ 11 * Real.sqrt C * ‖F‖) ^ 2 := by
    rw [norm_carlesonEmbedding_sq_eq_integral]
    calc ∫ s : ℂ, ‖canonicalExt F s‖ ^ 2 ∂μ
        ≤ (2 : ℝ) ^ 22 * (C : ℝ) * ‖F‖ ^ 2 :=
          integral_canonicalExt_sq_le_of_isHalfPlaneCarlesonMeasureWith hμ F
      _ = ((2 : ℝ) ^ 11 * Real.sqrt C * ‖F‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt C.coe_nonneg]; ring
  calc ‖carlesonEmbedding hμ.isHalfPlaneCarlesonMeasure F‖
      = Real.sqrt (‖carlesonEmbedding hμ.isHalfPlaneCarlesonMeasure F‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((2 : ℝ) ^ 11 * Real.sqrt C * ‖F‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (2 : ℝ) ^ 11 * Real.sqrt C * ‖F‖ := Real.sqrt_sq (by positivity)

/-- Operator norm bound `‖carlesonEmbedding hμ‖ ≤ 2 ^ 11 * √C`. -/
theorem norm_carlesonEmbedding_le {C : ℝ≥0} {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasureWith C μ) :
    ‖carlesonEmbedding hμ.isHalfPlaneCarlesonMeasure‖ ≤ (2 : ℝ) ^ 11 * Real.sqrt C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_carlesonEmbedding_apply_le hμ)

/-- **Converse Carleson constant from a bounded linear canonical-extension operator**: if
`μ closedRightHalfPlaneᶜ = 0` and `J : HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ` represents
`canonicalExt F` `μ`-a.e., then `IsHalfPlaneCarlesonMeasureWith ((17 / 8 : ℝ≥0) * ‖J‖₊ ^ 2) μ`. -/
theorem isHalfPlaneCarlesonMeasureWith_of_carlesonEmbedding {μ : Measure ℂ}
    (hμ_supp : μ closedRightHalfPlaneᶜ = 0) (J : HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ)
    (hJ : ∀ F : HalfPlaneH2Space, ((J F : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] canonicalExt F) :
    IsHalfPlaneCarlesonMeasureWith ((17 / 8 : ℝ≥0) * ‖J‖₊ ^ 2) μ := by
  refine isHalfPlaneCarlesonMeasureWith_of_lintegral_canonicalExt_sq_le hμ_supp fun F ↦ ?_
  have hint_ae : ∫⁻ s : ℂ, ‖canonicalExt F s‖ₑ ^ 2 ∂μ =
      ∫⁻ s : ℂ, ‖(J F : Lp ℂ 2 μ) s‖ₑ ^ 2 ∂μ :=
    lintegral_congr_ae ((hJ F).symm.mono fun _ h ↦ by dsimp only; rw [h])
  have hint_sq : Integrable (fun s : ℂ ↦ ‖(J F : Lp ℂ 2 μ) s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (J F)).aestronglyMeasurable).mp (Lp.memLp (J F))
  have hint_real : ∫⁻ s : ℂ, ‖(J F : Lp ℂ 2 μ) s‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ s : ℂ, ‖(J F : Lp ℂ 2 μ) s‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint_ae, hint_real, integral_norm_sq_Lp_eq (J F)]
  have hnorm : ‖J F‖ ^ 2 ≤ (‖J‖₊ : ℝ) ^ 2 * ‖F‖ ^ 2 := by
    have hle := J.le_opNorm F
    rw [← coe_nnNorm] at hle
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ _)
  calc ENNReal.ofReal (‖J F‖ ^ 2)
      ≤ ENNReal.ofReal ((‖J‖₊ : ℝ) ^ 2 * ‖F‖ ^ 2) := ENNReal.ofReal_le_ofReal hnorm
    _ = ((‖J‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.coe_pow,
          ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- Characterization of half-plane Carleson measures via existence of a bounded linear
`canonicalExt` embedding `HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ`. -/
theorem isHalfPlaneCarlesonMeasure_iff_exists_carlesonEmbedding {μ : Measure ℂ}
    (hμ_supp : μ closedRightHalfPlaneᶜ = 0) :
    IsHalfPlaneCarlesonMeasure μ ↔
      ∃ J : HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ,
        ∀ F : HalfPlaneH2Space, ((J F : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] canonicalExt F :=
  ⟨fun h ↦ ⟨carlesonEmbedding h, carlesonEmbedding_coeFn_ae h⟩,
    fun ⟨J, hJ⟩ ↦ (isHalfPlaneCarlesonMeasureWith_of_carlesonEmbedding hμ_supp J hJ)
      |>.isHalfPlaneCarlesonMeasure⟩

/-- Uniqueness of the bundled Carleson embedding operator. -/
theorem eq_carlesonEmbedding_of_coeFn_ae {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ)
    (J : HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ)
    (hJ : ∀ F : HalfPlaneH2Space, ((J F : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] canonicalExt F) :
    J = carlesonEmbedding hμ := by
  ext1 F
  ext1
  exact (hJ F).trans (carlesonEmbedding_coeFn_ae hμ F).symm

end HalfPlaneH2Space

/-! ### 5. Positive and Negative Witnesses (`ex:hpc-ce-witnesses`) -/

section Witnesses

/-- Every Dirac point mass at `w ∈ openRightHalfPlane` is a half-plane Carleson measure with
constant `(w.re)⁻¹`. -/
theorem isHalfPlaneCarlesonMeasureWith_dirac_of_mem_openRightHalfPlane {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    IsHalfPlaneCarlesonMeasureWith
      ⟨(w.re)⁻¹, inv_nonneg.mpr (mem_openRightHalfPlane_iff.mp hw).le⟩
      (Measure.dirac w) := by
  have hw_re : 0 < w.re := mem_openRightHalfPlane_iff.mp hw
  refine ⟨?_, fun t L hL ↦ ?_⟩
  · rw [Measure.dirac_apply' _ isClosed_closedRightHalfPlane.isOpen_compl.measurableSet,
      indicator_of_notMem (by simp [mem_closedRightHalfPlane_iff, hw_re.le])]
  · rw [Measure.dirac_apply' _ (measurableSet_halfPlaneCarlesonSquare t L)]
    by_cases hwQ : w ∈ halfPlaneCarlesonSquare t L
    · rw [indicator_of_mem hwQ, Pi.one_apply]
      have hone : (1 : ℝ) ≤ (w.re)⁻¹ * (2 * L) := by
        rw [← div_eq_inv_mul, one_le_div hw_re]
        exact (mem_halfPlaneCarlesonSquare_iff.mp hwQ).2.1
      let c : ℝ≥0 := ⟨(w.re)⁻¹, inv_nonneg.mpr hw_re.le⟩
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ((w.re)⁻¹ * (2 * L)) := ENNReal.ofReal_le_ofReal hone
        _ = (c : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            change ENNReal.ofReal (c : ℝ) * ENNReal.ofReal (2 * L) = _
            rw [ENNReal.ofReal_coe_nnreal]
    · simp [indicator_of_notMem hwQ]

/-- Positive atomic witness: `Measure.dirac (1 : ℂ)` is a half-plane Carleson measure with
constant `1`. -/
theorem isHalfPlaneCarlesonMeasureWith_one_dirac_one :
    IsHalfPlaneCarlesonMeasureWith 1 (Measure.dirac (1 : ℂ)) := by
  have h := isHalfPlaneCarlesonMeasureWith_dirac_of_mem_openRightHalfPlane
    (show (1 : ℂ) ∈ openRightHalfPlane by simp [mem_openRightHalfPlane_iff])
  have hc : (⟨((1 : ℂ).re)⁻¹,
      inv_nonneg.mpr (mem_openRightHalfPlane_iff.mp
        (show (1 : ℂ) ∈ openRightHalfPlane by
          simp [mem_openRightHalfPlane_iff])).le⟩ : ℝ≥0) = 1 := by
    ext; simp
  rwa [hc] at h

/-- Positive boundary witness: `imagAxisMeasure` is a half-plane Carleson measure with constant `1`.
-/
theorem isHalfPlaneCarlesonMeasureWith_imagAxisMeasure :
    IsHalfPlaneCarlesonMeasureWith 1 imagAxisMeasure := by
  refine ⟨?_, fun t L hL ↦ ?_⟩
  · exact ae_iff.mp (ae_mem_imagAxisSet.mono fun _ hs ↦ imagAxisSet_subset_closedRightHalfPlane hs)
  · rw [imagAxisMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurableEmbedding_imagAxisParam.measurable
        (measurableSet_halfPlaneCarlesonSquare t L)]
    have hpre : imagAxisParam ⁻¹' halfPlaneCarlesonSquare t L = Icc (t - L) (t + L) := by
      ext ω
      simp [mem_halfPlaneCarlesonSquare_iff, imagAxisParam_re, imagAxisParam_im, hL.le]
    rw [hpre, Real.volume_Icc, show (t + L) - (t - L) = 2 * L by ring, ENNReal.coe_one, one_mul]
    have hinv_le : ENNReal.ofReal (2 * Real.pi)⁻¹ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ?_)
      linarith [Real.pi_gt_three]
    calc ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * L)
        ≤ 1 * ENNReal.ofReal (2 * L) := mul_le_mul_left hinv_le _
      _ = ENNReal.ofReal (2 * L) := one_mul _

/-- Positive boundary witness: `imagAxisMeasure` is a half-plane Carleson measure. -/
theorem isHalfPlaneCarlesonMeasure_imagAxisMeasure :
    IsHalfPlaneCarlesonMeasure imagAxisMeasure :=
  isHalfPlaneCarlesonMeasureWith_imagAxisMeasure.isHalfPlaneCarlesonMeasure

/-- Nontrivial positive witness: there exists a nonzero half-plane Carleson measure on `ℂ`. -/
theorem exists_isHalfPlaneCarlesonMeasure :
    ∃ μ : Measure ℂ, μ ≠ 0 ∧ IsHalfPlaneCarlesonMeasure μ :=
  ⟨Measure.dirac (1 : ℂ), by
    intro h0
    have := congrArg (fun m : Measure ℂ ↦ m univ) h0
    simp at this,
    isHalfPlaneCarlesonMeasureWith_one_dirac_one.isHalfPlaneCarlesonMeasure⟩

/-- Area measure restricted to `closedRightHalfPlane` fails `IsHalfPlaneCarlesonMeasureWith C` for
every `C : ℝ≥0`, since `volume (Q_{0, L}) = 4 L²` grows quadratically in `L`. -/
theorem not_isHalfPlaneCarlesonMeasureWith_volume_restrict (C : ℝ≥0) :
    ¬ IsHalfPlaneCarlesonMeasureWith C ((volume : Measure ℂ).restrict closedRightHalfPlane) := by
  rintro ⟨_, hC⟩
  let L : ℝ := (C : ℝ) + 1
  have hL : 0 < L := by positivity
  have hstep := hC 0 hL
  rw [Measure.restrict_apply (measurableSet_halfPlaneCarlesonSquare 0 L),
    inter_eq_left.mpr (halfPlaneCarlesonSquare_subset_closedRightHalfPlane 0 L)] at hstep
  have hvol : (volume : Measure ℂ) (halfPlaneCarlesonSquare 0 L) =
      ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L) := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Icc 0 (2 * L) ×ˢ Icc (0 - L) (0 + L)) =
        halfPlaneCarlesonSquare 0 L := by
      ext s
      simp [Complex.measurableEquivRealProd_apply]
      tauto
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      show (0 + L) - (0 - L) = 2 * L by ring]
  rw [hvol] at hstep
  have h2L_pos : ENNReal.ofReal (2 * L) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h2L_top : ENNReal.ofReal (2 * L) ≠ ∞ := ENNReal.ofReal_ne_top
  have hle : ENNReal.ofReal (2 * L) ≤ (C : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_left h2L_pos h2L_top).mp hstep
  rw [← ENNReal.ofReal_coe_nnreal] at hle
  have hle' : 2 * L ≤ (C : ℝ) := (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp hle
  linarith [show L = (C : ℝ) + 1 from rfl, C.coe_nonneg]

/-- Area measure restricted to `closedRightHalfPlane` is not a half-plane Carleson measure. -/
theorem not_isHalfPlaneCarlesonMeasure_volume_restrict :
    ¬ IsHalfPlaneCarlesonMeasure ((volume : Measure ℂ).restrict closedRightHalfPlane) := by
  rintro ⟨C, hC⟩
  exact not_isHalfPlaneCarlesonMeasureWith_volume_restrict C hC

/-- Nontrivial negative witness: there exists a nonzero Borel measure `μ` on `ℂ` supported on
`closedRightHalfPlane` that is not a half-plane Carleson measure. -/
theorem exists_not_isHalfPlaneCarlesonMeasure :
    ∃ μ : Measure ℂ, μ ≠ 0 ∧ μ closedRightHalfPlaneᶜ = 0 ∧ ¬ IsHalfPlaneCarlesonMeasure μ := by
  let μ : Measure ℂ := (volume : Measure ℂ).restrict closedRightHalfPlane
  refine ⟨μ, ?_, ?_, not_isHalfPlaneCarlesonMeasure_volume_restrict⟩
  · intro h0
    have happ := congrArg (fun m : Measure ℂ ↦ m (halfPlaneCarlesonSquare 0 1)) h0
    rw [Measure.restrict_apply (measurableSet_halfPlaneCarlesonSquare 0 1),
      inter_eq_left.mpr (halfPlaneCarlesonSquare_subset_closedRightHalfPlane 0 1)] at happ
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Icc 0 (2 * 1) ×ˢ Icc (0 - 1) (0 + 1)) =
        halfPlaneCarlesonSquare 0 1 := by
      ext s
      simp [Complex.measurableEquivRealProd_apply]
      tauto
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at happ
    norm_num at happ
  · rw [Measure.restrict_apply isClosed_closedRightHalfPlane.isOpen_compl.measurableSet]
    simp

end Witnesses

end Complex

end
