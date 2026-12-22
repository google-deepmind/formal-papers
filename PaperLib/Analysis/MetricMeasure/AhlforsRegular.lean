module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman

import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Ahlfors–David Regularity, Hausdorff Measure Equivalence, and Dimension Coincidence

This module formalizes upper, lower, and two-sided Ahlfors–David $Q$-regularity
(`MeasureTheory.IsUpperAhlforsRegularWith`, `MeasureTheory.IsLowerAhlforsRegularWith`,
`MeasureTheory.IsAhlforsRegularWith`, and typeclasses `MeasureTheory.IsUpperAhlforsRegular`,
`MeasureTheory.IsLowerAhlforsRegular`, `MeasureTheory.IsAhlforsRegular`) on pseudometric and metric
measure spaces, the Frostman measure bridge and bounded-set finiteness, unconditional global volume
doubling across bounded and unbounded regimes, sharp two-sided equivalence with $Q$-dimensional
Hausdorff measure $\mathcal{H}^Q$, exact coincidence
$\dim_{\mathrm{H}}(X) = \dim_{\mathrm{A}}(X) = Q$, and domain-authentic positive and negative
witnesses on $\mathbb{R}$.

## Main declarations

* `MeasureTheory.IsUpperAhlforsRegularWith`, `MeasureTheory.isUpperAhlforsRegularWith_def`,
  `MeasureTheory.isUpperAhlforsRegularWith_iff`, `MeasureTheory.IsUpperAhlforsRegular`,
  `MeasureTheory.isUpperAhlforsRegular_iff`,
  `MeasureTheory.IsUpperAhlforsRegularWith.isUpperAhlforsRegular`,
  `MeasureTheory.upperAhlforsRegularConstant`,
  `MeasureTheory.isUpperAhlforsRegularWith_upperAhlforsRegularConstant`: upper Ahlfors $Q$-regular
  predicate, typeclass, chosen constant, monotonicity, restriction, and scalar scaling.
* `MeasureTheory.IsLowerAhlforsRegularWith`, `MeasureTheory.isLowerAhlforsRegularWith_def`,
  `MeasureTheory.isLowerAhlforsRegularWith_iff`, `MeasureTheory.IsLowerAhlforsRegular`,
  `MeasureTheory.isLowerAhlforsRegular_iff`,
  `MeasureTheory.IsLowerAhlforsRegularWith.isLowerAhlforsRegular`,
  `MeasureTheory.lowerAhlforsRegularConstant`,
  `MeasureTheory.isLowerAhlforsRegularWith_lowerAhlforsRegularConstant`: diameter-guarded lower
  Ahlfors $Q$-regular predicate, typeclass, chosen constant, antitonicity, and scalar scaling.
* `MeasureTheory.IsAhlforsRegularWith`, `MeasureTheory.isAhlforsRegularWith_def`,
  `MeasureTheory.isAhlforsRegularWith_iff`, `MeasureTheory.IsAhlforsRegular`,
  `MeasureTheory.isAhlforsRegular_iff`, `MeasureTheory.IsAhlforsRegularWith.isAhlforsRegular`,
  `MeasureTheory.isAhlforsRegularWith_constants`: two-sided Ahlfors–David $Q$-regular predicate and
  typeclass.
* `MeasureTheory.IsUpperAhlforsRegularWith.isFrostmanMeasure`,
  `MeasureTheory.IsUpperAhlforsRegularWith.isFrostmanMeasure_of_ne_top`,
  `MeasureTheory.IsUpperAhlforsRegularWith.measure_lt_top_of_isBounded`,
  `MeasureTheory.IsUpperAhlforsRegular.measure_lt_top_of_isBounded`,
  `MeasureTheory.IsUpperAhlforsRegularWith.isLocallyFiniteMeasure`,
  `MeasureTheory.IsUpperAhlforsRegular.isLocallyFiniteMeasure`: Frostman bridge, finiteness on
  bounded sets, and local finiteness.
* `MeasureTheory.IsAhlforsRegularWith.isDoublingMeasureWith`,
  `MeasureTheory.IsAhlforsRegularWith.isDoublingMeasure`,
  `MeasureTheory.IsAhlforsRegular.isDoublingMeasure`: unconditional global volume doubling with
  explicit constant $\max(1, 2^Q C_2 / C_1)$ across bounded, unbounded, and zero-diameter spaces.
* `MeasureTheory.IsUpperAhlforsRegularWith.measure_le_mul_hausdorffMeasure`,
  `MeasureTheory.IsLowerAhlforsRegularWith.mul_hausdorffMeasure_le_measure`,
  `MeasureTheory.IsLowerAhlforsRegularWith.mul_hausdorffMeasure_le_measure_of_ediam_pos`,
  `MeasureTheory.IsAhlforsRegularWith.hausdorffMeasure_bounds`,
  `MeasureTheory.IsAhlforsRegularWith.hausdorffMeasure_bounds_of_ediam_pos`,
  `MeasureTheory.IsAhlforsRegularWith.measure_eq_zero_iff_hausdorffMeasure_eq_zero`: sharp upper,
  lower, and two-sided comparison with $\mathcal{H}^Q$.
* `MeasureTheory.IsAhlforsRegularWith.isAssouadHomogeneous_univ`,
  `MeasureTheory.IsAhlforsRegularWith.assouadDim_univ_le`,
  `MeasureTheory.IsAhlforsRegular.assouadDim_univ_le`,
  `MeasureTheory.IsAhlforsRegular.dimH_univ_eq`,
  `MeasureTheory.IsAhlforsRegular.assouadDim_univ_eq`,
  `MeasureTheory.IsAhlforsRegular.dimH_univ_eq_and_assouadDim_univ_eq`: quantitative Assouad
  homogeneity and exact dimension coincidence $\dim_{\mathrm{H}}(X) = \dim_{\mathrm{A}}(X) = Q$.
* `MeasureTheory.isAhlforsRegularWith_one_volume_real`, `Real.instIsAhlforsRegularOneVolume`,
  `MeasureTheory.not_isUpperAhlforsRegular_two_volume_real`,
  `MeasureTheory.not_isLowerAhlforsRegular_two_volume_real`,
  `MeasureTheory.not_isAhlforsRegular_two_volume_real`,
  `MeasureTheory.exists_isAhlforsRegular_real`, `MeasureTheory.exists_not_isAhlforsRegular_real`:
  nontrivial positive and negative witnesses on $\mathbb{R}$.

## References

* Claudio A. DiMarco, *Zygmund graphs are thin for doubling measures*, arXiv:2306.12852 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definitions and Foundational API (`def:mm-ahlfors-regular`) -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` is *upper Ahlfors `Q`-regular with constant `C₂`*
(`C₂ : ℝ≥0`) if `0 < C₂` and `μ (closedBall x r) ≤ C₂ * ENNReal.ofReal r ^ Q` for all `x : X` and
`0 < r`. -/
def IsUpperAhlforsRegularWith (Q : ℝ) (C₂ : ℝ≥0) (μ : Measure X) : Prop :=
  0 < C₂ ∧ ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ Q

/-- Definitional unfolding of `MeasureTheory.IsUpperAhlforsRegularWith`. -/
theorem isUpperAhlforsRegularWith_def (Q : ℝ) (C₂ : ℝ≥0) (μ : Measure X) :
    IsUpperAhlforsRegularWith Q C₂ μ = (0 < C₂ ∧
      ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ Q) := rfl

/-- Logical characterization of `MeasureTheory.IsUpperAhlforsRegularWith`. -/
@[grind =]
theorem isUpperAhlforsRegularWith_iff {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X} :
    IsUpperAhlforsRegularWith Q C₂ μ ↔ 0 < C₂ ∧
      ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ Q := Iff.rfl

/-- Strict positivity of `C₂` in `IsUpperAhlforsRegularWith Q C₂ μ`. -/
theorem IsUpperAhlforsRegularWith.pos {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) : 0 < C₂ := h.1

/-- Closed-ball upper power bound for `IsUpperAhlforsRegularWith`. -/
theorem IsUpperAhlforsRegularWith.measure_closedBall_le {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x r) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ Q := h.2 x hr

/-- Open-ball upper power bound for `IsUpperAhlforsRegularWith`. -/
theorem IsUpperAhlforsRegularWith.measure_ball_le {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (ball x r) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ Q :=
  (measure_mono ball_subset_closedBall).trans (h.measure_closedBall_le x hr)

/-- Monotonicity of `IsUpperAhlforsRegularWith` in the upper constant (`C₂ ≤ C₂'`). -/
theorem IsUpperAhlforsRegularWith.mono {Q : ℝ} {C₂ C₂' : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (hC : C₂ ≤ C₂') : IsUpperAhlforsRegularWith Q C₂' μ :=
  ⟨h.pos.trans_le hC, fun x _ hr ↦
    (h.measure_closedBall_le x hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)⟩

/-- Restriction stability of `IsUpperAhlforsRegularWith` to any subset `s : Set X`. -/
theorem IsUpperAhlforsRegularWith.restrict {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (s : Set X) :
    IsUpperAhlforsRegularWith Q C₂ (μ.restrict s) :=
  ⟨h.pos, fun x _ hr ↦ (Measure.restrict_apply_le _ _).trans (h.measure_closedBall_le x hr)⟩

/-- Positive `ℝ≥0` scalar multiplication of an upper Ahlfors `Q`-regular measure. -/
theorem IsUpperAhlforsRegularWith.smul {Q : ℝ} {C₂ c : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (hc : 0 < c) :
    IsUpperAhlforsRegularWith Q (c * C₂) (c • μ) := by
  refine ⟨mul_pos hc h.pos, fun x r hr ↦ ?_⟩
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h.measure_closedBall_le x hr) _

/-- Typeclass asserting that `μ` is upper Ahlfors `Q`-regular for some positive constant `C₂`. -/
class IsUpperAhlforsRegular (Q : ℝ) (μ : Measure X) : Prop where
  /-- Existence of an upper Ahlfors `Q`-regularity constant `C₂ : ℝ≥0`. -/
  exists_isUpperAhlforsRegularWith : ∃ C₂ : ℝ≥0, IsUpperAhlforsRegularWith Q C₂ μ

/-- Logical characterization of `MeasureTheory.IsUpperAhlforsRegular`. -/
theorem isUpperAhlforsRegular_iff {Q : ℝ} {μ : Measure X} :
    IsUpperAhlforsRegular Q μ ↔ ∃ C₂ : ℝ≥0, IsUpperAhlforsRegularWith Q C₂ μ :=
  ⟨fun h ↦ h.exists_isUpperAhlforsRegularWith, fun h ↦ ⟨h⟩⟩

/-- Constructor of `IsUpperAhlforsRegular Q μ` from `IsUpperAhlforsRegularWith Q C₂ μ`. -/
theorem IsUpperAhlforsRegularWith.isUpperAhlforsRegular {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) : IsUpperAhlforsRegular Q μ := ⟨⟨C₂, h⟩⟩

/-- Chosen upper Ahlfors `Q`-regularity constant of `[IsUpperAhlforsRegular Q μ]`. -/
noncomputable def upperAhlforsRegularConstant (Q : ℝ) (μ : Measure X)
    [IsUpperAhlforsRegular Q μ] : ℝ≥0 :=
  (IsUpperAhlforsRegular.exists_isUpperAhlforsRegularWith (Q := Q) (μ := μ)).choose

/-- Specification of `upperAhlforsRegularConstant`. -/
theorem isUpperAhlforsRegularWith_upperAhlforsRegularConstant (Q : ℝ) (μ : Measure X)
    [IsUpperAhlforsRegular Q μ] :
    IsUpperAhlforsRegularWith Q (upperAhlforsRegularConstant Q μ) μ :=
  (IsUpperAhlforsRegular.exists_isUpperAhlforsRegularWith (Q := Q) (μ := μ)).choose_spec

/-- Strict positivity of `upperAhlforsRegularConstant Q μ`. -/
theorem upperAhlforsRegularConstant_pos (Q : ℝ) (μ : Measure X) [IsUpperAhlforsRegular Q μ] :
    0 < upperAhlforsRegularConstant Q μ :=
  (isUpperAhlforsRegularWith_upperAhlforsRegularConstant Q μ).pos

/-- Restriction stability of `IsUpperAhlforsRegular`. -/
theorem IsUpperAhlforsRegular.restrict {Q : ℝ} {μ : Measure X} [IsUpperAhlforsRegular Q μ]
    (s : Set X) : IsUpperAhlforsRegular Q (μ.restrict s) :=
  ((isUpperAhlforsRegularWith_upperAhlforsRegularConstant Q μ).restrict s).isUpperAhlforsRegular

/-- Rescaling by `c : ℝ≥0` (`0 < c`) preserves `IsUpperAhlforsRegular`. -/
theorem IsUpperAhlforsRegular.smul {Q : ℝ} {μ : Measure X} [IsUpperAhlforsRegular Q μ]
    {c : ℝ≥0} (hc : 0 < c) : IsUpperAhlforsRegular Q (c • μ) :=
  ((isUpperAhlforsRegularWith_upperAhlforsRegularConstant Q μ).smul hc).isUpperAhlforsRegular

/-- A measure `μ` on a pseudometric space `X` is *lower Ahlfors `Q`-regular with constant `C₁`*
(`C₁ : ℝ≥0`) if `0 < C₁` and `C₁ * ENNReal.ofReal r ^ Q ≤ μ (closedBall x r)` for all `x : X` and
`0 < r` with `ENNReal.ofReal r < ediam (Set.univ : Set X)`. -/
def IsLowerAhlforsRegularWith (Q : ℝ) (C₁ : ℝ≥0) (μ : Measure X) : Prop :=
  0 < C₁ ∧ ∀ (x : X) {r : ℝ}, 0 < r → ENNReal.ofReal r < ediam (univ : Set X) →
    (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (closedBall x r)

/-- Definitional unfolding of `MeasureTheory.IsLowerAhlforsRegularWith`. -/
theorem isLowerAhlforsRegularWith_def (Q : ℝ) (C₁ : ℝ≥0) (μ : Measure X) :
    IsLowerAhlforsRegularWith Q C₁ μ = (0 < C₁ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal r < ediam (univ : Set X) →
        (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (closedBall x r)) := rfl

/-- Logical characterization of `MeasureTheory.IsLowerAhlforsRegularWith`. -/
@[grind =]
theorem isLowerAhlforsRegularWith_iff {Q : ℝ} {C₁ : ℝ≥0} {μ : Measure X} :
    IsLowerAhlforsRegularWith Q C₁ μ ↔ 0 < C₁ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal r < ediam (univ : Set X) →
        (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (closedBall x r) := Iff.rfl

/-- Strict positivity of `C₁` in `IsLowerAhlforsRegularWith Q C₁ μ`. -/
theorem IsLowerAhlforsRegularWith.pos {Q : ℝ} {C₁ : ℝ≥0} {μ : Measure X}
    (h : IsLowerAhlforsRegularWith Q C₁ μ) : 0 < C₁ := h.1

/-- Closed-ball lower power bound at scales below `ediam (Set.univ : Set X)`. -/
theorem IsLowerAhlforsRegularWith.le_measure_closedBall {Q : ℝ} {C₁ : ℝ≥0} {μ : Measure X}
    (h : IsLowerAhlforsRegularWith Q C₁ μ) (x : X) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r < ediam (univ : Set X)) :
    (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (closedBall x r) := h.2 x hr hdiam

/-- Antitonicity of `IsLowerAhlforsRegularWith` in the positive lower constant (`0 < C₁' ≤ C₁`). -/
theorem IsLowerAhlforsRegularWith.anti {Q : ℝ} {C₁ C₁' : ℝ≥0} {μ : Measure X}
    (h : IsLowerAhlforsRegularWith Q C₁ μ) (hC' : 0 < C₁') (hC : C₁' ≤ C₁) :
    IsLowerAhlforsRegularWith Q C₁' μ :=
  ⟨hC', fun x _ hr hdiam ↦
    (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _).trans (h.le_measure_closedBall x hr hdiam)⟩

/-- Positive `ℝ≥0` scalar multiplication of a lower Ahlfors `Q`-regular measure. -/
theorem IsLowerAhlforsRegularWith.smul {Q : ℝ} {C₁ c : ℝ≥0} {μ : Measure X}
    (h : IsLowerAhlforsRegularWith Q C₁ μ) (hc : 0 < c) :
    IsLowerAhlforsRegularWith Q (c * C₁) (c • μ) := by
  refine ⟨mul_pos hc h.pos, fun x r hr hdiam ↦ ?_⟩
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h.le_measure_closedBall x hr hdiam) _

/-- Typeclass asserting that `μ` is lower Ahlfors `Q`-regular for some positive constant `C₁`. -/
class IsLowerAhlforsRegular (Q : ℝ) (μ : Measure X) : Prop where
  /-- Existence of a lower Ahlfors `Q`-regularity constant `C₁ : ℝ≥0`. -/
  exists_isLowerAhlforsRegularWith : ∃ C₁ : ℝ≥0, IsLowerAhlforsRegularWith Q C₁ μ

/-- Logical characterization of `MeasureTheory.IsLowerAhlforsRegular`. -/
theorem isLowerAhlforsRegular_iff {Q : ℝ} {μ : Measure X} :
    IsLowerAhlforsRegular Q μ ↔ ∃ C₁ : ℝ≥0, IsLowerAhlforsRegularWith Q C₁ μ :=
  ⟨fun h ↦ h.exists_isLowerAhlforsRegularWith, fun h ↦ ⟨h⟩⟩

/-- Constructor of `IsLowerAhlforsRegular Q μ` from `IsLowerAhlforsRegularWith Q C₁ μ`. -/
theorem IsLowerAhlforsRegularWith.isLowerAhlforsRegular {Q : ℝ} {C₁ : ℝ≥0} {μ : Measure X}
    (h : IsLowerAhlforsRegularWith Q C₁ μ) : IsLowerAhlforsRegular Q μ := ⟨⟨C₁, h⟩⟩

/-- Chosen lower Ahlfors `Q`-regularity constant of `[IsLowerAhlforsRegular Q μ]`. -/
noncomputable def lowerAhlforsRegularConstant (Q : ℝ) (μ : Measure X)
    [IsLowerAhlforsRegular Q μ] : ℝ≥0 :=
  (IsLowerAhlforsRegular.exists_isLowerAhlforsRegularWith (Q := Q) (μ := μ)).choose

/-- Specification of `lowerAhlforsRegularConstant`. -/
theorem isLowerAhlforsRegularWith_lowerAhlforsRegularConstant (Q : ℝ) (μ : Measure X)
    [IsLowerAhlforsRegular Q μ] :
    IsLowerAhlforsRegularWith Q (lowerAhlforsRegularConstant Q μ) μ :=
  (IsLowerAhlforsRegular.exists_isLowerAhlforsRegularWith (Q := Q) (μ := μ)).choose_spec

/-- Strict positivity of `lowerAhlforsRegularConstant Q μ`. -/
theorem lowerAhlforsRegularConstant_pos (Q : ℝ) (μ : Measure X) [IsLowerAhlforsRegular Q μ] :
    0 < lowerAhlforsRegularConstant Q μ :=
  (isLowerAhlforsRegularWith_lowerAhlforsRegularConstant Q μ).pos

/-- Rescaling by `c : ℝ≥0` (`0 < c`) preserves `IsLowerAhlforsRegular`. -/
theorem IsLowerAhlforsRegular.smul {Q : ℝ} {μ : Measure X} [IsLowerAhlforsRegular Q μ]
    {c : ℝ≥0} (hc : 0 < c) : IsLowerAhlforsRegular Q (c • μ) :=
  ((isLowerAhlforsRegularWith_lowerAhlforsRegularConstant Q μ).smul hc).isLowerAhlforsRegular

/-- A measure `μ` on a pseudometric space `X` is *Ahlfors–David `Q`-regular with constants `C₁` and
`C₂`* if it is both lower Ahlfors `Q`-regular with `C₁` and upper Ahlfors `Q`-regular with `C₂`. -/
def IsAhlforsRegularWith (Q : ℝ) (C₁ C₂ : ℝ≥0) (μ : Measure X) : Prop :=
  IsLowerAhlforsRegularWith Q C₁ μ ∧ IsUpperAhlforsRegularWith Q C₂ μ

/-- Definitional unfolding of `MeasureTheory.IsAhlforsRegularWith`. -/
theorem isAhlforsRegularWith_def (Q : ℝ) (C₁ C₂ : ℝ≥0) (μ : Measure X) :
    IsAhlforsRegularWith Q C₁ C₂ μ =
      (IsLowerAhlforsRegularWith Q C₁ μ ∧ IsUpperAhlforsRegularWith Q C₂ μ) := rfl

/-- Logical characterization of `MeasureTheory.IsAhlforsRegularWith`. -/
@[simp, grind =]
theorem isAhlforsRegularWith_iff {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X} :
    IsAhlforsRegularWith Q C₁ C₂ μ ↔
      IsLowerAhlforsRegularWith Q C₁ μ ∧ IsUpperAhlforsRegularWith Q C₂ μ := Iff.rfl

/-- Lower Ahlfors `Q`-regularity projection of `IsAhlforsRegularWith`. -/
theorem IsAhlforsRegularWith.isLowerAhlforsRegularWith {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) : IsLowerAhlforsRegularWith Q C₁ μ := h.1

/-- Upper Ahlfors `Q`-regularity projection of `IsAhlforsRegularWith`. -/
theorem IsAhlforsRegularWith.isUpperAhlforsRegularWith {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) : IsUpperAhlforsRegularWith Q C₂ μ := h.2

/-- Strict positivity of `C₁` in `IsAhlforsRegularWith Q C₁ C₂ μ`. -/
theorem IsAhlforsRegularWith.left_pos {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) : 0 < C₁ := h.1.pos

/-- Strict positivity of `C₂` in `IsAhlforsRegularWith Q C₁ C₂ μ`. -/
theorem IsAhlforsRegularWith.right_pos {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) : 0 < C₂ := h.2.pos

/-- Closed-ball lower power bound for `IsAhlforsRegularWith` at scales below `ediam univ`. -/
theorem IsAhlforsRegularWith.le_measure_closedBall {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (x : X) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r < ediam (univ : Set X)) :
    (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (closedBall x r) := h.1.le_measure_closedBall x hr hdiam

/-- Closed-ball upper power bound for `IsAhlforsRegularWith`. -/
theorem IsAhlforsRegularWith.measure_closedBall_le {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x r) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ Q := h.2.measure_closedBall_le x hr

/-- Open-ball upper power bound for `IsAhlforsRegularWith`. -/
theorem IsAhlforsRegularWith.measure_ball_le {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (ball x r) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ Q := h.2.measure_ball_le x hr

/-- Weakening `C₁` (`0 < C₁' ≤ C₁`) and enlarging `C₂` preserves `IsAhlforsRegularWith`. -/
theorem IsAhlforsRegularWith.mono {Q : ℝ} {C₁ C₁' C₂ C₂' : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hC₁' : 0 < C₁') (hC₁ : C₁' ≤ C₁) (hC₂ : C₂ ≤ C₂') :
    IsAhlforsRegularWith Q C₁' C₂' μ := ⟨h.1.anti hC₁' hC₁, h.2.mono hC₂⟩

/-- Positive `ℝ≥0` scalar multiplication of an Ahlfors `Q`-regular measure. -/
theorem IsAhlforsRegularWith.smul {Q : ℝ} {C₁ C₂ c : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hc : 0 < c) :
    IsAhlforsRegularWith Q (c * C₁) (c * C₂) (c • μ) := ⟨h.1.smul hc, h.2.smul hc⟩

/-- Typeclass asserting that `μ` is Ahlfors–David `Q`-regular (both lower and upper). -/
class IsAhlforsRegular (Q : ℝ) (μ : Measure X) : Prop extends
    IsLowerAhlforsRegular Q μ, IsUpperAhlforsRegular Q μ

/-- Logical characterization of `MeasureTheory.IsAhlforsRegular`. -/
theorem isAhlforsRegular_iff {Q : ℝ} {μ : Measure X} :
    IsAhlforsRegular Q μ ↔
      ∃ C₁ C₂ : ℝ≥0, IsLowerAhlforsRegularWith Q C₁ μ ∧ IsUpperAhlforsRegularWith Q C₂ μ :=
  ⟨fun h ↦ let ⟨C₁, hC₁⟩ := h.exists_isLowerAhlforsRegularWith
    let ⟨C₂, hC₂⟩ := h.exists_isUpperAhlforsRegularWith; ⟨C₁, C₂, hC₁, hC₂⟩,
    fun ⟨C₁, C₂, hC₁, hC₂⟩ ↦
      { toIsLowerAhlforsRegular := ⟨⟨C₁, hC₁⟩⟩, toIsUpperAhlforsRegular := ⟨⟨C₂, hC₂⟩⟩ }⟩

/-- Constructor of `IsAhlforsRegular Q μ` from `IsAhlforsRegularWith Q C₁ C₂ μ`. -/
theorem IsAhlforsRegularWith.isAhlforsRegular {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) : IsAhlforsRegular Q μ :=
  { toIsLowerAhlforsRegular := h.1.isLowerAhlforsRegular,
    toIsUpperAhlforsRegular := h.2.isUpperAhlforsRegular }

/-- Chosen two-sided constants witness `IsAhlforsRegularWith` whenever `[IsAhlforsRegular Q μ]`. -/
theorem isAhlforsRegularWith_constants (Q : ℝ) (μ : Measure X) [IsAhlforsRegular Q μ] :
    IsAhlforsRegularWith Q (lowerAhlforsRegularConstant Q μ) (upperAhlforsRegularConstant Q μ) μ :=
  ⟨isLowerAhlforsRegularWith_lowerAhlforsRegularConstant Q μ,
    isUpperAhlforsRegularWith_upperAhlforsRegularConstant Q μ⟩

/-- Rescaling by `c : ℝ≥0` (`0 < c`) preserves `IsAhlforsRegular`. -/
theorem IsAhlforsRegular.smul {Q : ℝ} {μ : Measure X} [IsAhlforsRegular Q μ]
    {c : ℝ≥0} (hc : 0 < c) : IsAhlforsRegular Q (c • μ) :=
  ((isAhlforsRegularWith_constants Q μ).smul hc).isAhlforsRegular

end Definitions

/-! ### 2. Frostman Bridge and Global Doubling (`prop:mm-ahlfors-doubling-frostman`) -/

section FrostmanAndDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Multiplicative scaling of `ENNReal.ofReal ((k : ℝ) * r) ^ Q` for `0 < k` (`k : ℝ≥0`). -/
private lemma ofReal_coe_mul_rpow {k : ℝ≥0} (hk : 0 < k) (r Q : ℝ) :
    ENNReal.ofReal ((k : ℝ) * r) ^ Q = ((k ^ Q : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
  rw [ENNReal.ofReal_mul k.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.coe_rpow_of_ne_zero hk.ne']

/-- Every upper Ahlfors `Q`-regular measure with constant `C₂` is a `(Q, C₂, r₀)`-Frostman measure
for every positive finite scale `r₀ : ℝ≥0`. -/
theorem IsUpperAhlforsRegularWith.isFrostmanMeasure {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) {r₀ : ℝ≥0} (hr₀ : 0 < r₀) :
    IsFrostmanMeasure μ Q C₂ r₀ := by
  refine isFrostmanMeasure_of_closedBall_le hr₀ ENNReal.coe_ne_top fun x r _ ↦ ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with rfl | hr_pos
  · rw [NNReal.coe_zero, ENNReal.coe_zero]
    rcases lt_trichotomy Q 0 with hQ_neg | rfl | hQ_pos
    · rw [ENNReal.zero_rpow_of_neg hQ_neg, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr h.pos.ne')]
      exact le_top
    · rw [ENNReal.rpow_zero, mul_one]
      exact (measure_mono (closedBall_subset_closedBall zero_le_one)).trans
        ((h.measure_closedBall_le x zero_lt_one).trans_eq (by simp))
    · rw [ENNReal.zero_rpow_of_pos hQ_pos, mul_zero]
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have htend_real : Tendsto (fun n : ℕ ↦ (C₂ : ℝ) * (((n : ℝ) + 1) ^ (-Q))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hQ_pos).comp h1).const_mul _
      have htend_enn :
          Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((C₂ : ℝ) * (((n : ℝ) + 1) ^ (-Q))))
            atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal htend_real
      refine ge_of_tendsto' htend_enn fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hrn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn_pos
      calc μ (closedBall x 0)
        _ ≤ μ (closedBall x (((n : ℝ) + 1)⁻¹)) :=
          measure_mono (closedBall_subset_closedBall hrn_pos.le)
        _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ^ Q :=
          h.measure_closedBall_le x hrn_pos
        _ = ENNReal.ofReal ((C₂ : ℝ) * (((n : ℝ) + 1) ^ (-Q))) := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hrn_pos,
            ← ENNReal.ofReal_mul C₂.coe_nonneg, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  · have hr_real : (0 : ℝ) < r := hr_pos
    simpa [ENNReal.ofReal_coe_nnreal] using h.measure_closedBall_le x hr_real

/-- Extended-scale Frostman bridge: if `0 < r₀` and `r₀ ≠ ⊤` (`r₀ : ℝ≥0∞`), an upper Ahlfors
`Q`-regular measure with constant `C₂` satisfies `IsFrostmanMeasure μ Q C₂ r₀`. -/
theorem IsUpperAhlforsRegularWith.isFrostmanMeasure_of_ne_top {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) {r₀ : ℝ≥0∞} (hr₀ : 0 < r₀) (hr₀_top : r₀ ≠ ⊤) :
    IsFrostmanMeasure μ Q C₂ r₀ := by
  lift r₀ to ℝ≥0 using hr₀_top
  exact h.isFrostmanMeasure (ENNReal.coe_pos.mp hr₀)

/-- Every closed ball of positive radius has finite measure under `IsUpperAhlforsRegularWith`. -/
theorem IsUpperAhlforsRegularWith.measure_closedBall_lt_top {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x r) < ⊤ :=
  (h.measure_closedBall_le x hr).trans_lt <|
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).lt_top

/-- Metrically bounded sets have finite measure under `IsUpperAhlforsRegularWith`. -/
theorem IsUpperAhlforsRegularWith.measure_lt_top_of_isBounded {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) {E : Set X} (hE : Bornology.IsBounded E) :
    μ E < ⊤ := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · obtain ⟨R, hsub⟩ := hE.subset_closedBall x₀
    exact (measure_mono (hsub.trans (closedBall_subset_closedBall (le_max_left R 1)))).trans_lt
      (h.measure_closedBall_lt_top x₀ (zero_lt_one.trans_le (le_max_right R 1)))

/-- Metrically bounded sets have finite measure under `[IsUpperAhlforsRegular Q μ]`. -/
theorem IsUpperAhlforsRegular.measure_lt_top_of_isBounded (Q : ℝ) {μ : Measure X}
    [IsUpperAhlforsRegular Q μ] {E : Set X} (hE : Bornology.IsBounded E) : μ E < ⊤ :=
  (isUpperAhlforsRegularWith_upperAhlforsRegularConstant Q μ).measure_lt_top_of_isBounded hE

/-- Every upper Ahlfors `Q`-regular measure (`IsUpperAhlforsRegularWith`) is locally finite. -/
theorem IsUpperAhlforsRegularWith.isLocallyFiniteMeasure {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) : IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one,
    h.measure_closedBall_lt_top x zero_lt_one⟩⟩

/-- Every measure satisfying `[IsUpperAhlforsRegular Q μ]` is locally finite. -/
theorem IsUpperAhlforsRegular.isLocallyFiniteMeasure (Q : ℝ) {μ : Measure X}
    [IsUpperAhlforsRegular Q μ] : IsLocallyFiniteMeasure μ :=
  (isUpperAhlforsRegularWith_upperAhlforsRegularConstant Q μ).isLocallyFiniteMeasure

/-- Unconditional global volume doubling: every Ahlfors `Q`-regular measure with constants `C₁, C₂`
on a pseudometric space `X` (whether `X` is bounded or unbounded, and whether `ediam univ` is zero
or positive) is globally doubling with constant `max 1 (2 ^ Q * C₂ / C₁)`. -/
theorem IsAhlforsRegularWith.isDoublingMeasureWith {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) :
    IsDoublingMeasureWith (max 1 ((2 : ℝ≥0) ^ Q * C₂ / C₁)) μ := by
  let K : ℝ≥0 := max 1 ((2 : ℝ≥0) ^ Q * C₂ / C₁)
  intro x r hr
  by_cases hdiam : ENNReal.ofReal r < ediam (univ : Set X)
  · have hfactor : (2 : ℝ≥0) ^ Q * C₂ ≤ K * C₁ := calc
      (2 : ℝ≥0) ^ Q * C₂ = ((2 : ℝ≥0) ^ Q * C₂ / C₁) * C₁ :=
        (div_mul_cancel₀ _ h.left_pos.ne').symm
      _ ≤ K * C₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
    calc μ (closedBall x (2 * r))
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ≥0) : ℝ) * r) ^ Q :=
        h.measure_closedBall_le x (by positivity)
      _ = (((2 : ℝ≥0) ^ Q * C₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
        rw [ofReal_coe_mul_rpow two_pos r Q, ENNReal.coe_mul]; ring
      _ ≤ ((K * C₁ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q :=
        mul_le_mul_left (ENNReal.coe_le_coe.mpr hfactor) _
      _ = (K : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q) := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ (K : ℝ≥0∞) * μ (closedBall x r) :=
        mul_le_mul_right (h.le_measure_closedBall x hr hdiam) _
  · have hsub : closedBall x (2 * r) ⊆ closedBall x r := fun y _ ↦ by
      rw [mem_closedBall, dist_edist]
      exact ENNReal.toReal_le_of_le_ofReal hr.le
        ((edist_le_ediam_of_mem (mem_univ y) (mem_univ x)).trans (not_lt.mp hdiam))
    calc μ (closedBall x (2 * r))
      _ ≤ 1 * μ (closedBall x r) := by rw [one_mul]; exact measure_mono hsub
      _ ≤ (K : ℝ≥0∞) * μ (closedBall x r) :=
        mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _

/-- Every measure satisfying `IsAhlforsRegularWith Q C₁ C₂ μ` is globally doubling. -/
theorem IsAhlforsRegularWith.isDoublingMeasure {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) : IsDoublingMeasure μ :=
  h.isDoublingMeasureWith.isDoublingMeasure

/-- Every Ahlfors `Q`-regular measure (`[IsAhlforsRegular Q μ]`) is globally doubling. -/
theorem IsAhlforsRegular.isDoublingMeasure (Q : ℝ) {μ : Measure X} [IsAhlforsRegular Q μ] :
    IsDoublingMeasure μ :=
  (isAhlforsRegularWith_constants Q μ).isDoublingMeasure

end FrostmanAndDoubling

/-! ### 3. Hausdorff Measure Equivalence and Dimension Coincidence (`thm:mm-ahlfors-hausdorff`) -/

section AssouadHomogeneity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Quantitative Assouad homogeneity of an Ahlfors `Q`-regular pseudometric measure space (`0 ≤ Q`):
if `μ` is opens-measurable and satisfies `IsAhlforsRegularWith Q C₁ C₂ μ`, then `Set.univ : Set X`
is `(max 1 (4 ^ Q * C₂ / C₁), Real.toNNReal Q)`-Assouad homogeneous. -/
theorem IsAhlforsRegularWith.isAssouadHomogeneous_univ {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 ≤ Q) :
    Metric.IsAssouadHomogeneous (max 1 ((4 : ℝ≥0) ^ Q * C₂ / C₁)) (Real.toNNReal Q)
      (univ : Set X) := by
  let K : ℝ≥0 := max 1 ((4 : ℝ≥0) ^ Q * C₂ / C₁)
  let s : ℝ≥0 := Real.toNNReal Q
  have hs : (s : ℝ) = Q := Real.coe_toNNReal Q hQ
  intro x _ r R hr hrR
  rw [univ_inter]
  by_cases hdiam : ENNReal.ofReal ((r : ℝ) / 2) < ediam (univ : Set X)
  · have hr_real : (0 : ℝ) < r := hr
    have hr2_pos : 0 < r / 2 := half_pos hr
    let m_nn : ℝ≥0 := C₁ * (r / 2) ^ Q
    have hm_pos : 0 < m_nn := mul_pos h.left_pos (NNReal.rpow_pos hr2_pos)
    have hm_coe : ((m_nn : ℝ≥0) : ℝ≥0∞) = (C₁ : ℝ≥0∞) * ENNReal.ofReal ((r : ℝ) / 2) ^ Q := by
      dsimp [m_nn]
      rw [ENNReal.coe_rpow_of_ne_zero hr2_pos.ne', ← NNReal.coe_ofNat, ← NNReal.coe_div,
        ENNReal.ofReal_coe_nnreal]
    have hpack_mul := TauCeti.packingNumber_mul_le_measure_cthickening (μ := μ)
      (A := closedBall x R) (ε := r) (m := (m_nn : ℝ≥0∞)) fun y _ ↦ by
        rw [hm_coe]; exact h.le_measure_closedBall y (half_pos hr_real) hdiam
    have hcthick_sub : cthickening ((r : ℝ) / 2) (closedBall x R) ⊆ closedBall x (2 * (R : ℝ)) :=
      (cthickening_subset_iUnion_closedBall_of_lt (closedBall x R) hr_real
        (half_lt_self hr_real)).trans <| iUnion₂_subset fun y hy z hz ↦ by
          rw [mem_closedBall] at hy hz ⊢
          have hrR' : (r : ℝ) ≤ R := hrR
          linarith [dist_triangle z y x]
    have h2R_pos : 0 < 2 * R := mul_pos two_pos (hr.trans_le hrR)
    have h2R_real : (0 : ℝ) < 2 * (R : ℝ) := by exact_mod_cast h2R_pos
    have h2R_coe : ENNReal.ofReal (2 * (R : ℝ)) = ((2 * R : ℝ≥0) : ℝ≥0∞) := by
      rw [← NNReal.coe_ofNat, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    have hupper_coe :
        (C₂ : ℝ≥0∞) * ENNReal.ofReal (2 * (R : ℝ)) ^ Q = ((C₂ * (2 * R) ^ Q : ℝ≥0) : ℝ≥0∞) := by
      rw [h2R_coe, ← ENNReal.coe_rpow_of_ne_zero h2R_pos.ne', ← ENNReal.coe_mul]
    have halg : C₂ * (2 * R) ^ Q ≤ (K * (R / r) ^ (s : ℝ)) * m_nn := by
      have h2R_eq : (2 * R : ℝ≥0) = 4 * (R / r) * (r / 2) := by
        ext; push_cast; field_simp [hr_real.ne']; ring
      have h1 : C₂ * (2 * R) ^ Q = (((4 : ℝ≥0) ^ Q * C₂ / C₁) * (R / r) ^ Q) * m_nn := by
        dsimp [m_nn]
        rw [h2R_eq, NNReal.mul_rpow, NNReal.mul_rpow]
        have hC₂_eq : C₂ = (C₂ / C₁) * C₁ := (div_mul_cancel₀ C₂ h.left_pos.ne').symm
        nth_rw 1 [hC₂_eq]; ring
      rw [h1, hs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le) zero_le
    have hmul_bound :
        (packingNumber r (closedBall x R) : ℝ≥0∞) * (m_nn : ℝ≥0∞) ≤
          ((K * (R / r) ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) * (m_nn : ℝ≥0∞) :=
      calc (packingNumber r (closedBall x R) : ℝ≥0∞) * (m_nn : ℝ≥0∞)
        _ ≤ μ (cthickening ((r : ℝ) / 2) (closedBall x R)) := hpack_mul
        _ ≤ μ (closedBall x (2 * (R : ℝ))) := measure_mono hcthick_sub
        _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (2 * (R : ℝ)) ^ Q := h.measure_closedBall_le x h2R_real
        _ = ((C₂ * (2 * R) ^ Q : ℝ≥0) : ℝ≥0∞) := hupper_coe
        _ ≤ (((K * (R / r) ^ (s : ℝ)) * m_nn : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr halg
        _ = ((K * (R / r) ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) * (m_nn : ℝ≥0∞) := ENNReal.coe_mul _ _
    have hpack_le : (packingNumber r (closedBall x R) : ℝ≥0∞) ≤ ↑(K * (R / r) ^ (s : ℝ)) :=
      (ENNReal.mul_le_mul_iff_left (ENNReal.coe_ne_zero.mpr hm_pos.ne') ENNReal.coe_ne_top).mp
        hmul_bound
    exact (ENat.toENNReal_mono ((externalCoveringNumber_le_coveringNumber r _).trans
      (coveringNumber_le_packingNumber r _))).trans hpack_le
  · have hed : ediam (closedBall x R) ≤ (r : ℝ≥0∞) :=
      (ediam_mono (subset_univ _)).trans <| (not_lt.mp hdiam).trans <|
        (ENNReal.ofReal_le_ofReal (half_le_self r.coe_nonneg)).trans_eq ENNReal.ofReal_coe_nnreal
    have hext_one : (externalCoveringNumber r (closedBall x R) : ℝ≥0∞) ≤ 1 := by
      simpa using ENat.toENNReal_mono (externalCoveringNumber_le_one_of_ediam_le hed)
    have hone_le : (1 : ℝ≥0) ≤ K * (R / r) ^ (s : ℝ) :=
      (mul_one (1 : ℝ≥0)).symm.trans_le <|
        mul_le_mul' (le_max_left _ _) (NNReal.one_le_rpow ((one_le_div hr).mpr hrR) s.coe_nonneg)
    exact hext_one.trans (by exact_mod_cast hone_le)

/-- Global Assouad dimension upper bound from `IsAhlforsRegularWith` (`0 ≤ Q`). -/
theorem IsAhlforsRegularWith.assouadDim_univ_le {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 ≤ Q) :
    Metric.assouadDim (univ : Set X) ≤ ENNReal.ofReal Q := by
  simpa [ENNReal.ofReal] using
    Metric.assouadDim_le_of_isAssouadHomogeneous (h.isAssouadHomogeneous_univ hQ)

/-- Global Assouad dimension upper bound from `[IsAhlforsRegular Q μ]` (`0 ≤ Q`). -/
theorem IsAhlforsRegular.assouadDim_univ_le (μ : Measure X) {Q : ℝ} (hQ : 0 ≤ Q)
    [IsAhlforsRegular Q μ] : Metric.assouadDim (univ : Set X) ≤ ENNReal.ofReal Q :=
  (isAhlforsRegularWith_constants Q μ).assouadDim_univ_le hQ

/-- Metric doubling of any pseudometric space carrying an opens-measurable Ahlfors `Q`-regular
measure (`0 ≤ Q`). -/
theorem IsAhlforsRegular.isDoubling (μ : Measure X) {Q : ℝ} (hQ : 0 ≤ Q)
    [IsAhlforsRegular Q μ] : Metric.IsDoubling X :=
  Metric.isDoubling_iff_assouadDim_univ_lt_top.mpr
    ((IsAhlforsRegular.assouadDim_univ_le μ hQ).trans_lt ENNReal.ofReal_lt_top)

end AssouadHomogeneity

section HausdorffEquivalence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Upper Ahlfors `Q`-regularity implies upper domination by `Q`-dimensional Hausdorff measure:
`μ A ≤ C₂ * μH[Q] A` for every subset `A : Set X`. -/
theorem IsUpperAhlforsRegularWith.measure_le_mul_hausdorffMeasure {Q : ℝ} {C₂ : ℝ≥0}
    {μ : Measure X} (h : IsUpperAhlforsRegularWith Q C₂ μ) (A : Set X) :
    μ A ≤ (C₂ : ℝ≥0∞) * μH[Q] A :=
  (h.isFrostmanMeasure (r₀ := 1) one_pos).measure_le_mul_hausdorffMeasure
    (ENNReal.coe_ne_zero.mpr h.pos.ne') A

/-- Lower counting-measure domination helper when `C₁ ≤ μ {x}` for every `x : X`. -/
private lemma mul_count_le_measure_of_forall_le_singleton {C₁ : ℝ≥0} {μ : Measure X}
    (hC₁ : 0 < C₁) (hsing : ∀ x : X, (C₁ : ℝ≥0∞) ≤ μ {x}) (A : Set X) :
    (C₁ : ℝ≥0∞) * Measure.count A ≤ μ A := by
  have hc0 : (C₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hC₁.ne'
  rcases A.finite_or_infinite with hfin | hinf
  · rw [Measure.count_apply_finite A hfin]
    have hdisj : (hfin.toFinset : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
      fun _ _ _ _ hxy ↦ disjoint_singleton.mpr hxy
    have hunion : (⋃ x ∈ hfin.toFinset, ({x} : Set X)) = A := by ext y; simp
    calc (C₁ : ℝ≥0∞) * (hfin.toFinset.card : ℝ≥0∞)
      _ = ∑ _x ∈ hfin.toFinset, (C₁ : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ hfin.toFinset, μ {x} := Finset.sum_le_sum fun x _ ↦ hsing x
      _ = μ A := (measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton x).symm.trans
        (congrArg μ hunion)
  · rw [Measure.count_apply_infinite hinf, ENNReal.mul_top hc0]
    have htend0 := ENNReal.Tendsto.const_mul (a := (C₁ : ℝ≥0∞)) ENNReal.tendsto_nat_nhds_top
      (Or.inr (ENNReal.coe_ne_top (r := C₁)))
    rw [ENNReal.mul_top hc0] at htend0
    refine le_of_tendsto' htend0 fun n ↦ ?_
    obtain ⟨F, hFA, hFcard⟩ := hinf.exists_subset_card_eq n
    have hdisj : (F : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
      fun _ _ _ _ hxy ↦ disjoint_singleton.mpr hxy
    have hunion : (⋃ x ∈ F, ({x} : Set X)) = (F : Set X) := by ext y; simp
    calc (C₁ : ℝ≥0∞) * (n : ℝ≥0∞)
      _ = ∑ _x ∈ F, (C₁ : ℝ≥0∞) := by rw [← hFcard, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ F, μ {x} := Finset.sum_le_sum fun x _ ↦ hsing x
      _ = μ (F : Set X) :=
        (measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton x).symm.trans
          (congrArg μ hunion)
      _ ≤ μ A := measure_mono hFA

/-- Lower Ahlfors `Q`-regularity (`0 ≤ Q`) of an outer-regular Borel measure `μ` implies lower
domination `2 ^ (-Q) * C₁ * μH[Q] A ≤ μ A` for every subset `A : Set X`, provided either
`0 < ediam (Set.univ : Set X)` or `Q = 0` with `C₁ ≤ μ {x}` for all `x : X`. -/
theorem IsLowerAhlforsRegularWith.mul_hausdorffMeasure_le_measure {Q : ℝ} {C₁ : ℝ≥0}
    {μ : Measure X} [μ.OuterRegular] (h : IsLowerAhlforsRegularWith Q C₁ μ) (hQ : 0 ≤ Q)
    (hdiam : 0 < ediam (univ : Set X) ∨ (Q = 0 ∧ ∀ x : X, (C₁ : ℝ≥0∞) ≤ μ {x})) (A : Set X) :
    (2 : ℝ≥0∞) ^ (-Q) * (C₁ : ℝ≥0∞) * μH[Q] A ≤ μ A := by
  rcases hdiam with hdiam_pos | ⟨rfl, hsing⟩
  · refine Measure.mul_hausdorffMeasure_le_measure μ fun x _ ↦ ?_
    have hev_diam : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r < ediam (univ : Set X) := by
      have h0 : ENNReal.ofReal (0 : ℝ) < ediam (univ : Set X) := by simpa using hdiam_pos
      exact eventually_nhdsWithin_of_eventually_nhds
        (ENNReal.continuous_ofReal.tendsto 0 (Iio_mem_nhds h0))
    refine (eventually_mem_nhdsWithin.and hev_diam).frequently.mono fun r ⟨hr, hr_diam⟩ ↦ ?_
    calc (2 : ℝ≥0∞) ^ (-Q) * (C₁ : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ Q
      _ = ((2 : ℝ≥0∞) ^ (-Q) * (2 : ℝ≥0∞) ^ Q) * ((C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ hQ]; ring
      _ = (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
        rw [← ENNReal.rpow_add (-Q) Q two_ne_zero ENNReal.ofNat_ne_top, neg_add_cancel,
          ENNReal.rpow_zero, one_mul]
      _ ≤ μ (closedBall x r) := h.le_measure_closedBall x hr hr_diam
  · rw [neg_zero, ENNReal.rpow_zero, one_mul, TauCeti.hausdorffMeasure_zero_eq_count]
    exact mul_count_le_measure_of_forall_le_singleton h.pos hsing A

/-- Positive-diameter specialization of lower Hausdorff domination (`0 ≤ Q`). -/
theorem IsLowerAhlforsRegularWith.mul_hausdorffMeasure_le_measure_of_ediam_pos {Q : ℝ}
    {C₁ : ℝ≥0} {μ : Measure X} [μ.OuterRegular] (h : IsLowerAhlforsRegularWith Q C₁ μ)
    (hQ : 0 ≤ Q) (hdiam : 0 < ediam (univ : Set X)) (A : Set X) :
    (2 : ℝ≥0∞) ^ (-Q) * (C₁ : ℝ≥0∞) * μH[Q] A ≤ μ A :=
  h.mul_hausdorffMeasure_le_measure hQ (Or.inl hdiam) A

/-- Sharp two-sided equivalence between an outer-regular Ahlfors `Q`-regular Borel measure and
`μH[Q]`: `2 ^ (-Q) * C₁ * μH[Q] A ≤ μ A ∧ μ A ≤ C₂ * μH[Q] A`. -/
theorem IsAhlforsRegularWith.hausdorffMeasure_bounds {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    [μ.OuterRegular] (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 ≤ Q)
    (hdiam : 0 < ediam (univ : Set X) ∨ (Q = 0 ∧ ∀ x : X, (C₁ : ℝ≥0∞) ≤ μ {x})) (A : Set X) :
    (2 : ℝ≥0∞) ^ (-Q) * (C₁ : ℝ≥0∞) * μH[Q] A ≤ μ A ∧ μ A ≤ (C₂ : ℝ≥0∞) * μH[Q] A :=
  ⟨h.1.mul_hausdorffMeasure_le_measure hQ hdiam A, h.2.measure_le_mul_hausdorffMeasure A⟩

/-- Positive-diameter specialization of the two-sided equivalence with `μH[Q]`. -/
theorem IsAhlforsRegularWith.hausdorffMeasure_bounds_of_ediam_pos {Q : ℝ} {C₁ C₂ : ℝ≥0}
    {μ : Measure X} [μ.OuterRegular] (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 ≤ Q)
    (hdiam : 0 < ediam (univ : Set X)) (A : Set X) :
    (2 : ℝ≥0∞) ^ (-Q) * (C₁ : ℝ≥0∞) * μH[Q] A ≤ μ A ∧ μ A ≤ (C₂ : ℝ≥0∞) * μH[Q] A :=
  h.hausdorffMeasure_bounds hQ (Or.inl hdiam) A

/-- Null-set equivalence (`μ A = 0 ↔ μH[Q] A = 0`) under outer-regular Ahlfors regularity. -/
theorem IsAhlforsRegularWith.measure_eq_zero_iff_hausdorffMeasure_eq_zero {Q : ℝ} {C₁ C₂ : ℝ≥0}
    {μ : Measure X} [μ.OuterRegular] (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 ≤ Q)
    (hdiam : 0 < ediam (univ : Set X) ∨ (Q = 0 ∧ ∀ x : X, (C₁ : ℝ≥0∞) ≤ μ {x})) {A : Set X} :
    μ A = 0 ↔ μH[Q] A = 0 := by
  obtain ⟨hlow, hupp⟩ := h.hausdorffMeasure_bounds hQ hdiam A
  have hc_ne_zero : (2 : ℝ≥0∞) ^ (-Q) * (C₁ : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
      (ENNReal.coe_ne_zero.mpr h.left_pos.ne')
  refine ⟨fun hμ0 ↦ ?_, fun hH0 ↦ ?_⟩
  · rw [hμ0, nonpos_iff_eq_zero, mul_eq_zero] at hlow; exact hlow.resolve_left hc_ne_zero
  · rw [hH0, mul_zero, nonpos_iff_eq_zero] at hupp; exact hupp

end HausdorffEquivalence

section DimensionCoincidence

variable {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- Exact Hausdorff dimension of a nonempty Borel Ahlfors `Q`-regular metric space (`0 ≤ Q`,
`0 < ediam (Set.univ : Set X) ∨ Q = 0`): `dimH (Set.univ : Set X) = ENNReal.ofReal Q`. -/
theorem IsAhlforsRegular.dimH_univ_eq (μ : Measure X) {Q : ℝ} (hQ : 0 ≤ Q)
    [IsAhlforsRegular Q μ] (hdiam : 0 < ediam (univ : Set X) ∨ Q = 0) :
    dimH (univ : Set X) = ENNReal.ofReal Q := by
  have h := isAhlforsRegularWith_constants Q μ
  have hupper : dimH (univ : Set X) ≤ ENNReal.ofReal Q :=
    (Metric.dimH_le_assouadDim univ).trans (h.assouadDim_univ_le hQ)
  refine le_antisymm hupper ?_
  rcases hdiam with hdiam_pos | rfl
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨r₀, hr₀_pos, hr₀_diam⟩ :
        ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < ediam (univ : Set X) := by
      by_cases htop : ediam (univ : Set X) = ⊤
      · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hd_pos : 0 < (ediam (univ : Set X)).toReal := ENNReal.toReal_pos hdiam_pos.ne' htop
        refine ⟨(ediam (univ : Set X)).toReal / 2, half_pos hd_pos, ?_⟩
        nth_rw 2 [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (half_lt_self hd_pos)
    have hball_pos : 0 < μ (closedBall x₀ r₀) :=
      (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr h.left_pos.ne')
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr₀_pos) ENNReal.ofReal_ne_top).ne').trans_le
        (h.le_measure_closedBall x₀ hr₀_pos hr₀_diam)
    have huniv_ne : μ univ ≠ 0 := (hball_pos.trans_le (measure_mono (subset_univ _))).ne'
    exact (h.2.isFrostmanMeasure (r₀ := 1) one_pos).ofReal_le_dimH huniv_ne
  · simp

/-- Exact Assouad dimension `assouadDim (Set.univ : Set X) = ENNReal.ofReal Q` of a nonempty Borel
Ahlfors `Q`-regular metric space (`0 ≤ Q`, `0 < ediam (Set.univ : Set X) ∨ Q = 0`). -/
theorem IsAhlforsRegular.assouadDim_univ_eq (μ : Measure X) {Q : ℝ} (hQ : 0 ≤ Q)
    [IsAhlforsRegular Q μ] (hdiam : 0 < ediam (univ : Set X) ∨ Q = 0) :
    Metric.assouadDim (univ : Set X) = ENNReal.ofReal Q :=
  le_antisymm (IsAhlforsRegular.assouadDim_univ_le μ hQ)
    ((IsAhlforsRegular.dimH_univ_eq μ hQ hdiam) ▸ Metric.dimH_le_assouadDim univ)

/-- Combined coincidence `dimH univ = ENNReal.ofReal Q ∧ assouadDim univ = ENNReal.ofReal Q` on a
nonempty Borel Ahlfors `Q`-regular metric space. -/
theorem IsAhlforsRegular.dimH_univ_eq_and_assouadDim_univ_eq (μ : Measure X) {Q : ℝ}
    (hQ : 0 ≤ Q) [IsAhlforsRegular Q μ] (hdiam : 0 < ediam (univ : Set X) ∨ Q = 0) :
    dimH (univ : Set X) = ENNReal.ofReal Q ∧
      Metric.assouadDim (univ : Set X) = ENNReal.ofReal Q :=
  ⟨IsAhlforsRegular.dimH_univ_eq μ hQ hdiam, IsAhlforsRegular.assouadDim_univ_eq μ hQ hdiam⟩

/-- Explicit-constants version of Hausdorff dimension coincidence (`IsAhlforsRegularWith`). -/
theorem IsAhlforsRegularWith.dimH_univ_eq {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 ≤ Q) (hdiam : 0 < ediam (univ : Set X) ∨ Q = 0) :
    dimH (univ : Set X) = ENNReal.ofReal Q := by
  have := h.isAhlforsRegular; exact IsAhlforsRegular.dimH_univ_eq μ hQ hdiam

/-- Explicit-constants version of Assouad dimension coincidence (`IsAhlforsRegularWith`). -/
theorem IsAhlforsRegularWith.assouadDim_univ_eq {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 ≤ Q) (hdiam : 0 < ediam (univ : Set X) ∨ Q = 0) :
    Metric.assouadDim (univ : Set X) = ENNReal.ofReal Q := by
  have := h.isAhlforsRegular; exact IsAhlforsRegular.assouadDim_univ_eq μ hQ hdiam

end DimensionCoincidence

/-! ### 4. Domain-Authentic Nontrivial Witnesses on `ℝ` (`ex:mm-ahlfors-witnesses`) -/

section RealWitnesses

/-- Lebesgue measure `volume : Measure ℝ` is Ahlfors `1`-regular with `C₁ = C₂ = 2`. -/
theorem isAhlforsRegularWith_one_volume_real :
    IsAhlforsRegularWith 1 2 2 (volume : Measure ℝ) := by
  have heq : ∀ (x : ℝ) {r : ℝ}, 0 < r →
      (volume : Measure ℝ) (closedBall x r) = (2 : ℝ≥0∞) * ENNReal.ofReal r ^ (1 : ℝ) := by
    intro x r _
    rw [Real.volume_closedBall, ENNReal.rpow_one, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
  exact ⟨⟨two_pos, fun x _ hr _ ↦ (heq x hr).symm.le⟩, ⟨two_pos, fun x _ hr ↦ (heq x hr).le⟩⟩

/-- One-dimensional Lebesgue measure `volume : Measure ℝ` is Ahlfors `1`-regular. -/
instance _root_.Real.instIsAhlforsRegularOneVolume : IsAhlforsRegular 1 (volume : Measure ℝ) :=
  isAhlforsRegularWith_one_volume_real.isAhlforsRegular

/-- `volume : Measure ℝ` is not upper Ahlfors `2`-regular with any constant `C₂ : ℝ≥0`. -/
theorem not_isUpperAhlforsRegularWith_two_volume_real (C₂ : ℝ≥0) :
    ¬ IsUpperAhlforsRegularWith 2 C₂ (volume : Measure ℝ) := by
  intro h
  let r : ℝ := 1 / ((C₂ : ℝ) + 1)
  have hden_pos : (0 : ℝ) < (C₂ : ℝ) + 1 := by positivity
  have hr : 0 < r := div_pos zero_lt_one hden_pos
  have hle := h.measure_closedBall_le 0 hr
  rw [Real.volume_closedBall, ENNReal.ofReal_rpow_of_pos hr,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₂.coe_nonneg] at hle
  have hreal : 2 * r ≤ (C₂ : ℝ) * r ^ (2 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  rw [Real.rpow_two, sq, ← mul_assoc] at hreal
  have h2le : (2 : ℝ) ≤ (C₂ : ℝ) * r := le_of_mul_le_mul_right hreal hr
  have hlt1 : (C₂ : ℝ) * r < 1 := by dsimp [r]; rw [mul_one_div, div_lt_one hden_pos]; linarith
  linarith

/-- `volume : Measure ℝ` is not upper Ahlfors `2`-regular. -/
theorem not_isUpperAhlforsRegular_two_volume_real :
    ¬ IsUpperAhlforsRegular 2 (volume : Measure ℝ) :=
  fun ⟨C₂, hC₂⟩ ↦ not_isUpperAhlforsRegularWith_two_volume_real C₂ hC₂

/-- `volume : Measure ℝ` is not lower Ahlfors `2`-regular with any constant `C₁ : ℝ≥0`. -/
theorem not_isLowerAhlforsRegularWith_two_volume_real (C₁ : ℝ≥0) :
    ¬ IsLowerAhlforsRegularWith 2 C₁ (volume : Measure ℝ) := by
  intro h
  have hC₁_pos : (0 : ℝ) < C₁ := h.pos
  let r : ℝ := 3 / (C₁ : ℝ)
  have hr : 0 < r := div_pos zero_lt_three hC₁_pos
  have hdiam : ENNReal.ofReal r < ediam (univ : Set ℝ) := calc
    ENNReal.ofReal r < ENNReal.ofReal (r + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_one r)
    _ = edist (r + 1) (0 : ℝ) := by
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    _ ≤ ediam (univ : Set ℝ) := edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  have hle := h.le_measure_closedBall 0 hr hdiam
  rw [Real.volume_closedBall, ENNReal.ofReal_rpow_of_pos hr,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₁.coe_nonneg] at hle
  have hreal : (C₁ : ℝ) * r ^ (2 : ℝ) ≤ 2 * r :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  rw [Real.rpow_two, sq, ← mul_assoc] at hreal
  have hCr : (C₁ : ℝ) * r = 3 := by dsimp [r]; exact mul_div_cancel₀ 3 hC₁_pos.ne'
  rw [hCr] at hreal; linarith

/-- `volume : Measure ℝ` is not lower Ahlfors `2`-regular. -/
theorem not_isLowerAhlforsRegular_two_volume_real :
    ¬ IsLowerAhlforsRegular 2 (volume : Measure ℝ) :=
  fun ⟨C₁, hC₁⟩ ↦ not_isLowerAhlforsRegularWith_two_volume_real C₁ hC₁

/-- `volume : Measure ℝ` is not Ahlfors `2`-regular. -/
theorem not_isAhlforsRegular_two_volume_real :
    ¬ IsAhlforsRegular 2 (volume : Measure ℝ) :=
  fun h ↦ not_isUpperAhlforsRegular_two_volume_real h.toIsUpperAhlforsRegular

/-- Nontrivial positive witness: `volume` is a nonzero Ahlfors `1`-regular measure on `ℝ`. -/
theorem exists_isAhlforsRegular_real : ∃ μ : Measure ℝ, μ ≠ 0 ∧ IsAhlforsRegular 1 μ :=
  ⟨volume, Measure.measure_univ_ne_zero.mp (by simp), inferInstance⟩

/-- Nontrivial negative witness: `volume` is a nonzero measure on `ℝ` failing `2`-regularity. -/
theorem exists_not_isAhlforsRegular_real : ∃ μ : Measure ℝ, μ ≠ 0 ∧ ¬ IsAhlforsRegular 2 μ :=
  ⟨volume, Measure.measure_univ_ne_zero.mp (by simp), not_isAhlforsRegular_two_volume_real⟩

end RealWitnesses

end MeasureTheory

end
