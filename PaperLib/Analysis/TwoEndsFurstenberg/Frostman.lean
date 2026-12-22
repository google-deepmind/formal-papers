module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Frostman Measures, Mass Distribution Principle, and Riesz Energy Bounds

A measure `μ` on an extended pseudo-metric measurable space `X` is an `(s, C, r₀)`-Frostman
measure (`MeasureTheory.IsFrostmanMeasure`) if `0 < r₀`, `C ≠ ⊤`, and every metric closed ball
`Metric.closedEBall x r` of radius `r ≤ r₀` satisfies
`μ (Metric.closedEBall x r) ≤ C * r ^ s`.

This module develops the basic closure API for Frostman measures, proves the mass distribution
principle comparing a Frostman measure against `s`-dimensional Hausdorff measure `μH[s]` and
deriving lower bounds on Hausdorff dimension `dimH` and external/internal covering numbers, proves
the Riesz `s`-energy lower bound on Hausdorff measure and Hausdorff dimension on general Borel
extended metric spaces without ambient second-countability assumptions, and exhibits
domain-authentic nontrivial positive and negative Frostman witnesses on `ℝ`.

## Main declarations

- `MeasureTheory.IsFrostmanMeasure`: predicate asserting that `μ` satisfies the `(s, C, r₀)`
  ball-growth bound `μ (Metric.closedEBall x r) ≤ C * r ^ s` for all `x: X` and `r ≤ r₀`
  with `0 < r₀` and `C ≠ ⊤`.
- `MeasureTheory.isFrostmanMeasure_zero`, `MeasureTheory.IsFrostmanMeasure.mono_const`,
  `MeasureTheory.IsFrostmanMeasure.anti_radius`, `MeasureTheory.IsFrostmanMeasure.restrict`,
  `MeasureTheory.IsFrostmanMeasure.smul`, `MeasureTheory.isFrostmanMeasure_of_closedBall_le`:
  closure properties and metric-space `Metric.closedBall` constructor for Frostman measures.
- `MeasureTheory.IsFrostmanMeasure.ediam_bound`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_mul_hausdorffMeasure`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_mul_hausdorffMeasure_of_secondCountable`,
  `MeasureTheory.IsFrostmanMeasure.hausdorffMeasure_ne_zero`,
  `MeasureTheory.IsFrostmanMeasure.ofReal_le_dimH`: diameter bound, mass distribution inequalities,
  and resulting Hausdorff measure non-vanishing and Hausdorff dimension lower bounds.
- `MeasureTheory.IsFrostmanMeasure.measure_le_externalCoveringNumber_mul`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_coveringNumber_mul`: covering-number lower bounds for
  sets carrying Frostman mass.
- `MeasureTheory.hausdorffMeasure_ne_zero_of_lintegral_edist_rpow_lt_top`,
  `MeasureTheory.ofReal_le_dimH_of_lintegral_edist_rpow_lt_top`: Riesz `s`-energy criteria ensuring
  positive `s`-dimensional Hausdorff measure and `ENNReal.ofReal s ≤ dimH F` on general Borel
  extended metric spaces.
- `MeasureTheory.isFrostmanMeasure_volume_restrict_Icc`,
  `MeasureTheory.volume_restrict_Icc_ne_zero`,
  `MeasureTheory.not_isFrostmanMeasure_dirac_one`,
  `MeasureTheory.exists_isFrostmanMeasure_real`,
  `MeasureTheory.exists_not_isFrostmanMeasure_real`: nontrivial positive and negative Frostman
  measure witnesses on `ℝ`.

## Source correspondence

-
  `MeasureTheory.IsFrostmanMeasure`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_mul_hausdorffMeasure`,
  `MeasureTheory.IsFrostmanMeasure.ofReal_le_dimH`,
  `MeasureTheory.hausdorffMeasure_ne_zero_of_lintegral_edist_rpow_lt_top`,
  `MeasureTheory.ofReal_le_dimH_of_lintegral_edist_rpow_lt_top`
-
  `MeasureTheory.IsFrostmanMeasure`,
  `MeasureTheory.isFrostmanMeasure_def`,
  `MeasureTheory.isFrostmanMeasure_iff`,
  `MeasureTheory.IsFrostmanMeasure.r₀_pos`,
  `MeasureTheory.IsFrostmanMeasure.const_ne_top`,
  `MeasureTheory.IsFrostmanMeasure.measure_closedEBall_le`,
  `MeasureTheory.isFrostmanMeasure_zero`,
  `MeasureTheory.IsFrostmanMeasure.mono_const`,
  `MeasureTheory.IsFrostmanMeasure.anti_radius`,
  `MeasureTheory.IsFrostmanMeasure.restrict`,
  `MeasureTheory.IsFrostmanMeasure.smul`,
  `MeasureTheory.isFrostmanMeasure_of_closedBall_le`
-
  `MeasureTheory.IsFrostmanMeasure.ediam_bound`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_mul_hausdorffMeasure`,
  `MeasureTheory.IsFrostmanMeasure.measure_eq_zero_of_isSeparable_of_eq_zero`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_mul_hausdorffMeasure_of_secondCountable`,
  `MeasureTheory.IsFrostmanMeasure.hausdorffMeasure_ne_zero`,
  `MeasureTheory.IsFrostmanMeasure.ofReal_le_dimH`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_externalCoveringNumber_mul`,
  `MeasureTheory.IsFrostmanMeasure.measure_le_coveringNumber_mul`
-
  `MeasureTheory.hausdorffMeasure_ne_zero_of_lintegral_edist_rpow_lt_top`,
  `MeasureTheory.ofReal_le_dimH_of_lintegral_edist_rpow_lt_top`
-
  `MeasureTheory.isFrostmanMeasure_volume_restrict_Icc`,
  `MeasureTheory.volume_restrict_Icc_ne_zero`,
  `MeasureTheory.not_isFrostmanMeasure_dirac_one`,
  `MeasureTheory.exists_isFrostmanMeasure_real`,
  `MeasureTheory.exists_not_isFrostmanMeasure_real`
-/

@[expose] public section

open Set
open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on an extended pseudo-metric measurable space `X` is an `(s, C, r₀)`-Frostman
measure if `0 < r₀`, `C ≠ ⊤`, and `μ (Metric.closedEBall x r) ≤ C * r ^ s` for every center
`x : X` and radius `r ≤ r₀`. -/
def IsFrostmanMeasure (μ : Measure X) (s : ℝ) (C r₀ : ℝ≥0∞) : Prop :=
  0 < r₀ ∧ C ≠ ⊤ ∧
    ∀ x : X, ∀ r : ℝ≥0∞, r ≤ r₀ → μ (Metric.closedEBall x r) ≤ C * r ^ s

/-- Definitional equality unfolding `MeasureTheory.IsFrostmanMeasure`. -/
lemma isFrostmanMeasure_def (μ : Measure X) (s : ℝ) (C r₀ : ℝ≥0∞) :
    IsFrostmanMeasure μ s C r₀ =
      (0 < r₀ ∧ C ≠ ⊤ ∧
        ∀ x : X, ∀ r : ℝ≥0∞, r ≤ r₀ → μ (Metric.closedEBall x r) ≤ C * r ^ s) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsFrostmanMeasure` by positivity of `r₀`,
finiteness of `C`, and closed extended metric ball bounds up to `r₀`. -/
@[simp, grind =]
lemma isFrostmanMeasure_iff {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞} :
    IsFrostmanMeasure μ s C r₀ ↔
      0 < r₀ ∧ C ≠ ⊤ ∧
        ∀ x : X, ∀ r : ℝ≥0∞, r ≤ r₀ → μ (Metric.closedEBall x r) ≤ C * r ^ s :=
  Iff.rfl

/-- The cutoff radius `r₀` of a Frostman measure is strictly positive. -/
lemma IsFrostmanMeasure.r₀_pos {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) : 0 < r₀ :=
  hμ.1

/-- The multiplicative constant `C` of a Frostman measure is finite (`C ≠ ⊤`). -/
lemma IsFrostmanMeasure.const_ne_top {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) : C ≠ ⊤ :=
  hμ.2.1

/-- An `(s, C, r₀)`-Frostman measure assigns mass at most `C * r ^ s` to every closed extended
metric ball of radius `r ≤ r₀`. -/
lemma IsFrostmanMeasure.measure_closedEBall_le {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) (x : X) {r : ℝ≥0∞} (hr : r ≤ r₀) :
    μ (Metric.closedEBall x r) ≤ C * r ^ s :=
  hμ.2.2 x r hr

/-- The zero measure on `X` is an `(s, C, r₀)`-Frostman measure whenever `0 < r₀` and
`C ≠ ⊤`. -/
theorem isFrostmanMeasure_zero (s : ℝ) {C r₀ : ℝ≥0∞} (hr₀ : 0 < r₀) (hC : C ≠ ⊤) :
    IsFrostmanMeasure (0 : Measure X) s C r₀ :=
  ⟨hr₀, hC, fun _ _ _ ↦ by simp⟩

/-- Enlarging the finite multiplicative constant preserves `MeasureTheory.IsFrostmanMeasure`. -/
theorem IsFrostmanMeasure.mono_const {μ : Measure X} {s : ℝ} {C C' r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) (hCC' : C ≤ C') (hC' : C' ≠ ⊤) :
    IsFrostmanMeasure μ s C' r₀ :=
  ⟨hμ.r₀_pos, hC', fun x r hr ↦
    (hμ.measure_closedEBall_le x hr).trans (mul_le_mul_left hCC' (r ^ s))⟩

/-- Shrinking the positive cutoff radius preserves `MeasureTheory.IsFrostmanMeasure`. -/
theorem IsFrostmanMeasure.anti_radius {μ : Measure X} {s : ℝ} {C r₀ r₀' : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) (hr₀' : 0 < r₀') (hrr : r₀' ≤ r₀) :
    IsFrostmanMeasure μ s C r₀' :=
  ⟨hr₀', hμ.const_ne_top, fun x _ hr ↦ hμ.measure_closedEBall_le x (hr.trans hrr)⟩

/-- Restricting an `(s, C, r₀)`-Frostman measure to any subset `E` yields an
`(s, C, r₀)`-Frostman measure. -/
theorem IsFrostmanMeasure.restrict {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) (E : Set X) :
    IsFrostmanMeasure (μ.restrict E) s C r₀ :=
  ⟨hμ.r₀_pos, hμ.const_ne_top, fun x _ hr ↦
    (Measure.restrict_apply_le _ _).trans (hμ.measure_closedEBall_le x hr)⟩

/-- Scaling an `(s, C, r₀)`-Frostman measure by a finite scalar `a ≠ ⊤` yields an
`(s, a * C, r₀)`-Frostman measure. -/
theorem IsFrostmanMeasure.smul {μ : Measure X} {s : ℝ} {C r₀ a : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) (ha : a ≠ ⊤) :
    IsFrostmanMeasure (a • μ) s (a * C) r₀ := by
  refine ⟨hμ.r₀_pos, ENNReal.mul_ne_top ha hμ.const_ne_top, fun x r hr ↦ ?_⟩
  calc (a • μ) (Metric.closedEBall x r)
      = a * μ (Metric.closedEBall x r) := by simp
    _ ≤ a * (C * r ^ s) := mul_le_mul_right (hμ.measure_closedEBall_le x hr) a
    _ = (a * C) * r ^ s := (mul_assoc a C (r ^ s)).symm

/-- Every set `A` of extended metric diameter `Metric.ediam A ≤ r₀` has `μ`-measure at most
`C * Metric.ediam A ^ s` under an `(s, C, r₀)`-Frostman measure `μ`. -/
theorem IsFrostmanMeasure.ediam_bound {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) {A : Set X} (hA : Metric.ediam A ≤ r₀) :
    μ A ≤ C * Metric.ediam A ^ s := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hsub : A ⊆ Metric.closedEBall x (Metric.ediam A) := fun y hy ↦
      Metric.edist_le_ediam_of_mem hy hx
    exact (measure_mono hsub).trans (hμ.measure_closedEBall_le x hA)

/-- If `μ` is an `(s, 0, r₀)`-Frostman measure with zero constant, then every separable set `F`
has `μ`-measure zero. -/
theorem IsFrostmanMeasure.measure_eq_zero_of_isSeparable_of_eq_zero {μ : Measure X} {s : ℝ}
    {r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ s 0 r₀) {F : Set X}
    (hF : TopologicalSpace.IsSeparable F) :
    μ F = 0 := by
  obtain ⟨D, hD_cnt, hF_sub⟩ := hF
  have hcover : F ⊆ ⋃ x ∈ D, Metric.closedEBall x r₀ := by
    intro y hy
    have hy_cl : y ∈ closure D := hF_sub hy
    rw [EMetric.mem_closure_iff] at hy_cl
    obtain ⟨x, hxD, hyx⟩ := hy_cl r₀ hμ.r₀_pos
    exact mem_iUnion₂.mpr ⟨x, hxD, hyx.le⟩
  have hnull : ∀ x ∈ D, μ (Metric.closedEBall x r₀) = 0 := by
    intro x _
    simpa using hμ.measure_closedEBall_le x le_rfl
  exact measure_mono_null hcover ((measure_biUnion_null_iff hD_cnt).mpr hnull)

/-- Under an `(s, C, r₀)`-Frostman measure with `C ≠ 0`, at every scale `δ : ℝ≥0` with `0 < δ`
and `(δ : ℝ≥0∞) ≤ r₀`, the mass `μ F` is bounded above by the external covering number
`Metric.externalCoveringNumber δ F` times `C * (δ : ℝ≥0∞) ^ s`. -/
theorem IsFrostmanMeasure.measure_le_externalCoveringNumber_mul {μ : Measure X} {s : ℝ}
    {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ s C r₀) (hC : C ≠ 0) {δ : ℝ≥0}
    (hδ0 : 0 < δ) (hδ : (δ : ℝ≥0∞) ≤ r₀) (F : Set X) :
    μ F ≤ (Metric.externalCoveringNumber δ F : ℝ≥0∞) * (C * (δ : ℝ≥0∞) ^ s) := by
  by_cases htop : Metric.externalCoveringNumber δ F = ⊤
  · rw [htop, ENat.toENNReal_top]
    have hδ_pos : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.mpr hδ0
    have hrpow_ne : (δ : ℝ≥0∞) ^ s ≠ 0 := (ENNReal.rpow_pos hδ_pos ENNReal.coe_ne_top).ne'
    rw [ENNReal.top_mul (mul_ne_zero hC hrpow_ne)]
    exact le_top
  · have h_ex :
        ∃ N : Set X, Metric.IsCover δ F N ∧ N.encard = Metric.externalCoveringNumber δ F := by
      have : Nonempty {N : Set X // Metric.IsCover δ F N} :=
        ⟨⟨F, Metric.IsCover.refl δ F⟩⟩
      obtain ⟨⟨N, hN⟩, hN_eq⟩ :=
        ENat.exists_eq_iInf
          (fun N : {N : Set X // Metric.IsCover δ F N} ↦ (N : Set X).encard)
      refine ⟨N, hN, ?_⟩
      rw [hN_eq, Metric.externalCoveringNumber, iInf_subtype]
    obtain ⟨N, hN_cov, hN_card⟩ := h_ex
    have hN_fin : N.Finite := Set.encard_ne_top_iff.mp (hN_card.symm ▸ htop)
    lift N to Finset X using hN_fin
    rw [← hN_card, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    have hsub : F ⊆ ⋃ y ∈ (N : Set X), Metric.closedEBall y δ :=
      Metric.isCover_iff_subset_iUnion_closedEBall.mp hN_cov
    calc μ F ≤ μ (⋃ y ∈ N, Metric.closedEBall y δ) := measure_mono hsub
      _ ≤ ∑ y ∈ N, μ (Metric.closedEBall y δ) := measure_biUnion_finset_le N _
      _ ≤ ∑ _y ∈ N, C * (δ : ℝ≥0∞) ^ s :=
          Finset.sum_le_sum fun y _ ↦ hμ.measure_closedEBall_le y hδ
      _ = (N.card : ℝ≥0∞) * (C * (δ : ℝ≥0∞) ^ s) := by simp

/-- Under an `(s, C, r₀)`-Frostman measure with `C ≠ 0`, at every scale `δ : ℝ≥0` with `0 < δ`
and `(δ : ℝ≥0∞) ≤ r₀`, the mass `μ F` is bounded above by the internal covering number
`Metric.coveringNumber δ F` times `C * (δ : ℝ≥0∞) ^ s`. -/
theorem IsFrostmanMeasure.measure_le_coveringNumber_mul {μ : Measure X} {s : ℝ}
    {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ s C r₀) (hC : C ≠ 0) {δ : ℝ≥0}
    (hδ0 : 0 < δ) (hδ : (δ : ℝ≥0∞) ≤ r₀) (F : Set X) :
    μ F ≤ (Metric.coveringNumber δ F : ℝ≥0∞) * (C * (δ : ℝ≥0∞) ^ s) :=
  (hμ.measure_le_externalCoveringNumber_mul hC hδ0 hδ F).trans <|
    mul_le_mul_left (ENat.toENNReal_mono (Metric.externalCoveringNumber_le_coveringNumber δ F)) _

end PseudoEMetricSpace

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Metric-space constructor for `MeasureTheory.IsFrostmanMeasure` from upper bounds on
closed metric balls `Metric.closedBall x r` for finite radii `r : ℝ≥0` up to `r₀ : ℝ≥0`. -/
theorem isFrostmanMeasure_of_closedBall_le {μ : Measure X} {s : ℝ} {C : ℝ≥0∞}
    {r₀ : ℝ≥0} (hr₀ : 0 < r₀) (hC : C ≠ ⊤)
    (h : ∀ x : X, ∀ r : ℝ≥0, r ≤ r₀ →
      μ (Metric.closedBall x r) ≤ C * (r : ℝ≥0∞) ^ s) :
    IsFrostmanMeasure μ s C r₀ := by
  refine ⟨ENNReal.coe_pos.mpr hr₀, hC, fun x r hr ↦ ?_⟩
  lift r to ℝ≥0 using (hr.trans_lt ENNReal.coe_lt_top).ne
  rw [Metric.closedEBall_coe]
  exact h x r (ENNReal.coe_le_coe.mp hr)

end PseudoMetricSpace

section EMetricSpace

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Mass distribution principle**: if `μ` is an `(s, C, r₀)`-Frostman measure on a Borel
extended metric space `X` with `C ≠ 0`, then `μ F ≤ C * μH[s] F` for every `F : Set X`. -/
theorem IsFrostmanMeasure.measure_le_mul_hausdorffMeasure {μ : Measure X} {s : ℝ}
    {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ s C r₀) (hC : C ≠ 0) (F : Set X) :
    μ F ≤ C * μH[s] F := by
  have hle : C⁻¹ • μ ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s (C⁻¹ • μ) r₀ hμ.r₀_pos fun A hA ↦ ?_
    calc (C⁻¹ • μ) A = C⁻¹ * μ A := by simp
      _ ≤ C⁻¹ * (C * Metric.ediam A ^ s) := mul_le_mul_right (hμ.ediam_bound hA) C⁻¹
      _ = (C⁻¹ * C) * Metric.ediam A ^ s := (mul_assoc _ _ _).symm
      _ = Metric.ediam A ^ s := by rw [ENNReal.inv_mul_cancel hC hμ.const_ne_top, one_mul]
  calc μ F = (C * C⁻¹) * μ F := by rw [ENNReal.mul_inv_cancel hC hμ.const_ne_top, one_mul]
    _ = C * ((C⁻¹ • μ) F) := by simp [mul_assoc]
    _ ≤ C * μH[s] F := mul_le_mul_right (hle F) C

/-- **Mass distribution principle on second-countable spaces**: if `X` has second-countable
topology, then `μ F ≤ C * μH[s] F` holds for every `(s, C, r₀)`-Frostman measure `μ`,
including when `C = 0`. -/
theorem IsFrostmanMeasure.measure_le_mul_hausdorffMeasure_of_secondCountable
    [SecondCountableTopology X] {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) (F : Set X) :
    μ F ≤ C * μH[s] F := by
  rcases eq_or_ne C 0 with rfl | hC
  · simp [hμ.measure_eq_zero_of_isSeparable_of_eq_zero
      (TopologicalSpace.IsSeparable.of_separableSpace F)]
  · exact hμ.measure_le_mul_hausdorffMeasure hC F

/-- If an `(s, C, r₀)`-Frostman measure `μ` on a Borel extended metric space assigns nonzero mass
`μ F ≠ 0` to a set `F`, then the `s`-dimensional Hausdorff measure `μH[s] F` is nonzero (without
assuming `C ≠ 0` or ambient second-countability). -/
theorem IsFrostmanMeasure.hausdorffMeasure_ne_zero {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) {F : Set X} (hμF : μ F ≠ 0) :
    μH[s] F ≠ 0 := by
  by_cases htop : μH[s] F = ⊤
  · rw [htop]
    exact ENNReal.top_ne_zero
  have hC : C ≠ 0 := by
    rintro rfl
    exact hμF (hμ.measure_eq_zero_of_isSeparable_of_eq_zero
      (Measure.isSeparable_of_hausdorffMeasure_ne_top htop))
  intro hH0
  have hle := hμ.measure_le_mul_hausdorffMeasure hC F
  rw [hH0, mul_zero, nonpos_iff_eq_zero] at hle
  exact hμF hle

/-- If an `(s, C, r₀)`-Frostman measure `μ` on a Borel extended metric space assigns nonzero mass
`μ F ≠ 0` to a set `F`, then `ENNReal.ofReal s ≤ dimH F`. -/
theorem IsFrostmanMeasure.ofReal_le_dimH {μ : Measure X} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C r₀) {F : Set X} (hμF : μ F ≠ 0) :
    ENNReal.ofReal s ≤ dimH F := by
  by_cases hs : 0 ≤ s
  · lift s to ℝ≥0 using hs
    simpa using le_dimH_of_hausdorffMeasure_ne_zero (hμ.hausdorffMeasure_ne_zero hμF)
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hs)]

private lemma exists_sublevel_measure_ne_zero {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (hν0 : ν univ ≠ 0) {φ : Y → ℝ≥0∞} (hI : ∫⁻ x, φ x ∂ν < ⊤) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ν {x : Y | φ x ≤ M} ≠ 0 := by
  by_contra! hall
  have h_ae_top : ∀ᵐ x ∂ν, φ x = ⊤ := by
    have h_union : {x : Y | φ x < ⊤} = ⋃ n : ℕ, {x : Y | φ x ≤ (n : ℝ≥0∞)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        exact hn.trans_lt (ENNReal.natCast_lt_top n)
    rw [ae_iff]
    have hsub : {x : Y | ¬φ x = ⊤} = {x : Y | φ x < ⊤} := by
      ext x
      simp [lt_top_iff_ne_top]
    rw [hsub, h_union]
    exact measure_iUnion_null fun n ↦ hall (n : ℝ≥0∞) (ENNReal.natCast_ne_top n)
  have h_int_top : ∫⁻ x, φ x ∂ν = ⊤ := by
    calc ∫⁻ x, φ x ∂ν
        = ∫⁻ _ : Y, (⊤ : ℝ≥0∞) ∂ν := lintegral_congr_ae h_ae_top
      _ = ⊤ * ν univ := lintegral_const ⊤
      _ = ⊤ := ENNReal.top_mul hν0
  exact hI.ne h_int_top

/-- **Riesz `s`-energy lower bound on Hausdorff measure**: if `0 ≤ s` and a Borel measurable set
`F` in a Borel extended metric space `X` satisfies `0 < μ F < ⊤` and has finite Riesz `s`-energy
`∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-s) ∂μ ∂μ < ⊤`, then `μH[s] F ≠ 0`. -/
theorem hausdorffMeasure_ne_zero_of_lintegral_edist_rpow_lt_top {μ : Measure X} {s : ℝ}
    (hs : 0 ≤ s) {F : Set X} (hF : MeasurableSet F) (hμ0 : μ F ≠ 0) (hμtop : μ F ≠ ⊤)
    (hI : ∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-s) ∂μ ∂μ < ⊤) :
    μH[s] F ≠ 0 := by
  by_cases hHtop : μH[s] F = ⊤
  · rw [hHtop]
    exact ENNReal.top_ne_zero
  have hsep : TopologicalSpace.IsSeparable F :=
    Measure.isSeparable_of_hausdorffMeasure_ne_top hHtop
  have : TopologicalSpace.SeparableSpace ↥F := hsep.separableSpace
  have : SecondCountableTopology ↥F := UniformSpace.secondCountable_of_separable ↥F
  let ν : Measure ↥F := μ.comap Subtype.val
  have hν_univ : ν univ = μ F := by
    simpa using comap_subtypeVal_apply hF μ univ
  have hν0 : ν univ ≠ 0 := hν_univ.symm ▸ hμ0
  have hνtop : ν univ ≠ ⊤ := hν_univ.symm ▸ hμtop
  have : IsFiniteMeasure ν := ⟨hνtop.lt_top⟩
  let φ : ↥F → ℝ≥0∞ := fun x ↦ ∫⁻ y : ↥F, edist (x : X) (y : X) ^ (-s) ∂ν
  have hK_meas : Measurable (fun p : ↥F × ↥F ↦ edist (p.1 : X) (p.2 : X) ^ (-s)) :=
    (ENNReal.continuous_rpow_const (y := -s)).measurable.comp (measurable_edist (α := ↥F))
  have hφ_meas : Measurable φ := hK_meas.lintegral_prod_right'
  have hI_ν : ∫⁻ x : ↥F, φ x ∂ν < ⊤ := by
    have h1 : ∀ x : ↥F, φ x = ∫⁻ y in F, edist (x : X) y ^ (-s) ∂μ := fun x ↦
      lintegral_subtype_comap hF (fun y ↦ edist (x : X) y ^ (-s))
    simp_rw [h1]
    rw [lintegral_subtype_comap hF (fun x ↦ ∫⁻ y in F, edist x y ^ (-s) ∂μ)]
    exact hI
  obtain ⟨M, hM_top, hM_pos⟩ := exists_sublevel_measure_ne_zero hν0 hI_ν
  let E_sub : Set ↥F := {x : ↥F | φ x ≤ M}
  have hE_sub_meas : MeasurableSet E_sub := hφ_meas measurableSet_Iic
  let E : Set X := Subtype.val '' E_sub
  have hE_sub_F : E ⊆ F := Subtype.coe_image_subset F E_sub
  have hE_meas : MeasurableSet E :=
    (MeasurableEmbedding.subtypeVal hF).measurableSet_image.mpr hE_sub_meas
  have hμE_ne_zero : μ E ≠ 0 := (comap_subtypeVal_apply hF μ E_sub).symm ▸ hM_pos
  let μ' : Measure X := μ.restrict E
  have hμ'_F : μ' F ≠ 0 := by
    rw [Measure.restrict_apply' hE_meas, inter_eq_right.mpr hE_sub_F]
    exact hμE_ne_zero
  have h2s_top : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofNat_ne_top
  have hFrost : IsFrostmanMeasure μ' s (M * (2 : ℝ≥0∞) ^ s) 1 := by
    refine ⟨zero_lt_one, ENNReal.mul_ne_top hM_top h2s_top, fun z r hr1 ↦ ?_⟩
    have hr_top : r ≠ ⊤ := (hr1.trans_lt ENNReal.one_lt_top).ne
    by_cases hne : (E ∩ Metric.closedEBall z r).Nonempty
    · obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hx₀B⟩ := hne
      have hu₀E : (u₀ : X) ∈ E := ⟨u₀, hu₀, rfl⟩
      rcases eq_or_ne r 0 with rfl | hr0
      · have hz : (u₀ : X) = z := by simpa using hx₀B
        have hsingleton : μ' (Metric.closedEBall z 0) ≤ ν {u₀} := by
          rw [Metric.closedEBall_zero, Measure.restrict_apply (measurableSet_singleton z), ← hz]
          have hinter : {(u₀ : X)} ∩ E = Subtype.val '' ({u₀} : Set ↥F) := by
            rw [image_singleton, inter_eq_left.mpr (singleton_subset_iff.mpr hu₀E)]
          rw [hinter, comap_subtypeVal_apply hF μ]
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · simp only [ENNReal.rpow_zero, mul_one]
          refine hsingleton.trans ((?_ : ν {u₀} ≤ φ u₀).trans hu₀)
          calc ν {u₀} = ∫⁻ _ in ({u₀} : Set ↥F), (1 : ℝ≥0∞) ∂ν := by simp
            _ ≤ ∫⁻ y in ({u₀} : Set ↥F),
                  edist (u₀ : X) (y : X) ^ (-(0 : ℝ)) ∂ν := by
                refine setLIntegral_mono' (measurableSet_singleton u₀) fun y _ ↦ ?_
                simp
            _ ≤ φ u₀ := setLIntegral_le_lintegral _ _
        · simp only [ENNReal.zero_rpow_of_pos hs_pos, mul_zero, nonpos_iff_eq_zero]
          suffices ν {u₀} = 0 from le_bot_iff.mp (hsingleton.trans_eq this)
          by_contra hν_u0
          have hphi_top : φ u₀ = ⊤ := by
            have h1 : ⊤ * ν {u₀} ≤ φ u₀ := by
              calc ⊤ * ν {u₀} = ∫⁻ _ in ({u₀} : Set ↥F), (⊤ : ℝ≥0∞) ∂ν :=
                    (setLIntegral_const {u₀} ⊤).symm
                _ = ∫⁻ y in ({u₀} : Set ↥F), edist (u₀ : X) (y : X) ^ (-s) ∂ν := by
                    refine setLIntegral_congr_fun (measurableSet_singleton u₀) fun y hy ↦ ?_
                    rw [mem_singleton_iff.mp hy, edist_self,
                      ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs_pos)]
                _ ≤ φ u₀ := setLIntegral_le_lintegral _ _
            rwa [ENNReal.top_mul hν_u0, top_le_iff] at h1
          exact hM_top (top_unique (hphi_top ▸ hu₀))
      · let B_sub : Set ↥F := E_sub ∩ (Subtype.val ⁻¹' Metric.closedEBall z r)
        have hB_sub_meas : MeasurableSet B_sub :=
          hE_sub_meas.inter (measurable_subtypeVal Metric.isClosed_closedEBall.measurableSet)
        have hμ'_eq : μ' (Metric.closedEBall z r) = ν B_sub := by
          rw [Measure.restrict_apply Metric.isClosed_closedEBall.measurableSet,
            comap_subtypeVal_apply hF μ B_sub]
          congr 1
          ext y
          simp only [B_sub, E, mem_inter_iff, mem_image, mem_preimage]
          exact ⟨fun ⟨hyB, u, huE, hyu⟩ ↦ ⟨u, ⟨huE, hyu.symm ▸ hyB⟩, hyu⟩,
            fun ⟨u, ⟨huE, huB⟩, hyu⟩ ↦ ⟨hyu ▸ huB, u, huE, hyu⟩⟩
        rw [hμ'_eq]
        have h2r0 : (2 : ℝ≥0∞) * r ≠ 0 := mul_ne_zero two_ne_zero hr0
        have h2r_top : (2 : ℝ≥0∞) * r ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top hr_top
        have hineq : ((2 * r) ^ (-s)) * ν B_sub ≤ M := by
          calc ((2 * r) ^ (-s)) * ν B_sub
              = ∫⁻ _ in B_sub, (2 * r) ^ (-s) ∂ν := (setLIntegral_const B_sub _).symm
            _ ≤ ∫⁻ y in B_sub, edist (u₀ : X) (y : X) ^ (-s) ∂ν := by
                refine setLIntegral_mono' hB_sub_meas fun y hy ↦ ?_
                have hdist : edist (u₀ : X) (y : X) ≤ 2 * r := by
                  calc edist (u₀ : X) (y : X)
                      ≤ edist (u₀ : X) z + edist z (y : X) := edist_triangle _ _ _
                    _ = edist (u₀ : X) z + edist (y : X) z := by rw [edist_comm z]
                    _ ≤ r + r := add_le_add hx₀B hy.2
                    _ = 2 * r := (two_mul r).symm
                rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
                exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hdist hs)
            _ ≤ φ u₀ := setLIntegral_le_lintegral _ _
            _ ≤ M := hu₀
        calc ν B_sub
            = ((2 * r) ^ s * (2 * r) ^ (-s)) * ν B_sub := by
                rw [← ENNReal.rpow_add _ _ h2r0 h2r_top, add_neg_cancel,
                  ENNReal.rpow_zero, one_mul]
          _ = (2 * r) ^ s * (((2 * r) ^ (-s)) * ν B_sub) := mul_assoc _ _ _
          _ ≤ (2 * r) ^ s * M := mul_le_mul_right hineq _
          _ = (M * (2 : ℝ≥0∞) ^ s) * r ^ s := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hs, mul_comm _ M, mul_assoc]
    · have h0 : μ' (Metric.closedEBall z r) = 0 := by
        rw [Measure.restrict_apply Metric.isClosed_closedEBall.measurableSet,
          inter_comm, not_nonempty_iff_eq_empty.mp hne, measure_empty]
      rw [h0]
      exact zero_le
  exact hFrost.hausdorffMeasure_ne_zero hμ'_F

/-- **Riesz `s`-energy lower bound on Hausdorff dimension**: if `0 ≤ s` and a Borel measurable
set `F` in a Borel extended metric space `X` satisfies `0 < μ F < ⊤` and has finite Riesz
`s`-energy `∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-s) ∂μ ∂μ < ⊤`, then
`ENNReal.ofReal s ≤ dimH F`. -/
theorem ofReal_le_dimH_of_lintegral_edist_rpow_lt_top {μ : Measure X} {s : ℝ}
    (hs : 0 ≤ s) {F : Set X} (hF : MeasurableSet F) (hμ0 : μ F ≠ 0) (hμtop : μ F ≠ ⊤)
    (hI : ∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-s) ∂μ ∂μ < ⊤) :
    ENNReal.ofReal s ≤ dimH F := by
  have hH : μH[s] F ≠ 0 :=
    hausdorffMeasure_ne_zero_of_lintegral_edist_rpow_lt_top hs hF hμ0 hμtop hI
  lift s to ℝ≥0 using hs
  simpa using le_dimH_of_hausdorffMeasure_ne_zero hH

end EMetricSpace

section RealWitnesses

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ` is a `(1, 2, 1)`-Frostman measure. -/
theorem isFrostmanMeasure_volume_restrict_Icc :
    IsFrostmanMeasure (volume.restrict (Icc (0 : ℝ) 1)) 1 2 1 := by
  refine isFrostmanMeasure_of_closedBall_le (r₀ := 1) zero_lt_one ENNReal.ofNat_ne_top
    fun x r _ ↦ ?_
  calc (volume.restrict (Icc (0 : ℝ) 1)) (Metric.closedBall x r)
      ≤ volume (Metric.closedBall x r) := Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (2 * (r : ℝ)) := Real.volume_closedBall x r
    _ = 2 * (r : ℝ≥0∞) ^ (1 : ℝ) := by
        rw [ENNReal.rpow_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_coe_nnreal]

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ` is a nonzero measure. -/
theorem volume_restrict_Icc_ne_zero :
    (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ) ≠ 0 := by
  intro h0
  have h1 : (volume.restrict (Icc (0 : ℝ) 1)) univ = 0 := by simp [h0]
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at h1
  simp at h1

/-- A Dirac point mass `Measure.dirac x` on `ℝ` is never a `(1, C, r₀)`-Frostman measure for
any constants `C, r₀ : ℝ≥0∞`. -/
theorem not_isFrostmanMeasure_dirac_one (x : ℝ) {C r₀ : ℝ≥0∞} :
    ¬ IsFrostmanMeasure (Measure.dirac x) 1 C r₀ := by
  rintro ⟨_, _, hball⟩
  have hle := hball x 0 zero_le
  simp [Metric.closedEBall_zero] at hle

/-- Nontrivial positive witness on `ℝ`: there exists a nonzero `(1, 2, 1)`-Frostman measure on
`ℝ`. -/
theorem exists_isFrostmanMeasure_real :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧ IsFrostmanMeasure μ 1 2 1 :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), volume_restrict_Icc_ne_zero,
    isFrostmanMeasure_volume_restrict_Icc⟩

/-- Nontrivial negative witness on `ℝ`: there exists a nonzero measure on `ℝ` that is not a
`(1, C, r₀)`-Frostman measure for any `C, r₀ : ℝ≥0∞`. -/
theorem exists_not_isFrostmanMeasure_real :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧ ∀ C r₀ : ℝ≥0∞, ¬ IsFrostmanMeasure μ 1 C r₀ :=
  ⟨Measure.dirac 0, Measure.dirac_ne_zero, fun _ _ ↦ not_isFrostmanMeasure_dirac_one 0⟩

end RealWitnesses

end MeasureTheory
