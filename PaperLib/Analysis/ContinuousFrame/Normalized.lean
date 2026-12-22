module

public import PaperLib.Analysis.ContinuousFrame.Measurable
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous Bessel Families and Continuous Frames

Domain-agnostic foundations for continuous Bessel families and continuous frames over `𝕜`
(`[RCLike 𝕜]`) indexed by a measure space `(Ω, μ)` (Ali--Antoine--Gazeau, Kaiser), together with
extended Lebesgue-integral and `L²(Ω, μ)` characterizations, scaling and equivalence transport,
finite-dimensional strong measurability, squared-norm integrability, finiteness of measure for
normalized families, synthesis Bochner integrability, discrete counting-measure bridges to
`FiniteFrame`, and explicit separation witnesses on `([0, 2π], volume)` in `ℝ²`.

## Main declarations

* Core predicates (`InnerProductSpace`):
  `IsContinuousBesselWith`, `IsContinuousBesselFamily`, `IsContinuousFrameWith`,
  `IsWeaklyMeasurableContinuousFrame`, `IsTightContinuousFrameWith`,
    `IsWeaklyMeasurableTightContinuousFrame`,
  `IsWeaklyMeasurableParsevalContinuousFrame`, `IsNormalizedFamily`.
* Characterizations & symmetries (`InnerProductSpace`):
  `isContinuousBesselWith_iff_lintegral`, `isContinuousBesselWith_iff_memLp`,
  `isContinuousFrameWith_iff_lintegral`, `isContinuousFrameWith_iff_memLp`,
  `isTightContinuousFrameWith_iff_eq`, `isWeaklyMeasurableParsevalContinuousFrame_iff_eq`,
  `isContinuousFrameWith_smul_iff`, `isContinuousFrameWith_map_linearIsometryEquiv_iff`,
  `isContinuousFrameWith_comp_measurePreserving_iff`.
* Finite-dimensional measurability, norm integrability & synthesis (`InnerProductSpace`):
  `stronglyMeasurable_of_measurable_inner`, `aestronglyMeasurable_of_measurable_inner`,
  `measurable_of_measurable_inner`, `IsContinuousBesselWith.integrable_norm_sq`,
  `IsContinuousBesselWith.integral_norm_sq_le`, `IsContinuousBesselWith.isFiniteMeasure`,
  `IsContinuousBesselWith.measure_univ_lt_top`, `IsContinuousBesselWith.measureReal_univ_le`,
  `IsContinuousBesselWith.measure_univ_le`, `IsNormalizedFamily.finrank_pos`,
  `IsWeaklyMeasurableContinuousFrame.measure_ne_zero`,
    `IsWeaklyMeasurableContinuousFrame.measureReal_univ_pos`,
  `IsContinuousBesselFamily.integrable_smul`, `IsContinuousBesselFamily.integrable_inner_smul`.
* Counting-measure bridges (`InnerProductSpace`):
  `isContinuousBesselWith_count_iff`, `isContinuousFrameWith_count_iff_hasBounds`,
  `isWeaklyMeasurableContinuousFrame_count_iff_isFrame`,
    `isTightContinuousFrameWith_count_iff_isTight`,
  `isWeaklyMeasurableParsevalContinuousFrame_count_iff_isParseval`.
* Explicit continuous-measure witnesses (`InnerProductSpace`):
  `circleContinuousFrame`, `parsevalCircleContinuousFrame`, `ellipticContinuousFrame`,
  `rankOneContinuousBessel`.

## References

* K. Mahesh Krishna, *Continuous Welch bounds with Applications*, arXiv:2109.09296 (2021)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace InnerProductSpace

/-! ### Core Predicates and Equivalent Formulations -/

section Defs

variable (𝕜 : Type*) [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

/-- An `Ω`-indexed family `τ : Ω → H` over `𝕜` is a continuous Bessel family with bound `b` on
`(Ω, μ)` if `0 < b` and `τ` is a measurable continuous `b`-Bessel family
(`PaperLib.InnerProductSpace.IsMeasurableContinuousBesselWithBound 𝕜 τ μ b`). -/
@[expose]
def IsContinuousBesselWith (μ : Measure Ω) (b : ℝ) (τ : Ω → H) : Prop :=
  0 < b ∧ PaperLib.InnerProductSpace.IsMeasurableContinuousBesselWithBound 𝕜 τ μ b

/-- Definitional equation for `InnerProductSpace.IsContinuousBesselWith`. -/
theorem isContinuousBesselWith_def (μ : Measure Ω) (b : ℝ) (τ : Ω → H) :
    IsContinuousBesselWith 𝕜 μ b τ =
      (0 < b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ) ∧
        (∀ h : H, ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2)) := by
  refine propext ?_
  rw [IsContinuousBesselWith,
    PaperLib.InnerProductSpace.isMeasurableContinuousBesselWithBound_iff]
  exact ⟨fun ⟨hb, _, hmeas, hv⟩ ↦ ⟨hb, hmeas, fun h ↦ (hv h).1, fun h ↦ (hv h).2⟩,
    fun ⟨hb, hmeas, hint, hle⟩ ↦ ⟨hb, hb.le, hmeas, fun h ↦ ⟨hint h, hle h⟩⟩⟩

/-- An `Ω`-indexed family `τ : Ω → H` is a continuous Bessel family over `𝕜` on `(Ω, μ)` if it
admits some positive Bessel bound `b`. -/
@[expose]
def IsContinuousBesselFamily (μ : Measure Ω) (τ : Ω → H) : Prop :=
  ∃ b, IsContinuousBesselWith 𝕜 μ b τ

/-- Definitional equation for `InnerProductSpace.IsContinuousBesselFamily`. -/
theorem isContinuousBesselFamily_def (μ : Measure Ω) (τ : Ω → H) :
    IsContinuousBesselFamily 𝕜 μ τ = (∃ b, IsContinuousBesselWith 𝕜 μ b τ) := rfl

/-- An `Ω`-indexed family `τ : Ω → H` over `𝕜` is a continuous frame with bounds `(a, b)` on
`(Ω, μ)` if it is a measurable continuous `(a, b)`-frame
(`PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds 𝕜 τ μ a b`). -/
@[expose]
def IsContinuousFrameWith (μ : Measure Ω) (a b : ℝ) (τ : Ω → H) : Prop :=
  PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds 𝕜 τ μ a b

/-- Definitional equation for `InnerProductSpace.IsContinuousFrameWith`. -/
theorem isContinuousFrameWith_def (μ : Measure Ω) (a b : ℝ) (τ : Ω → H) :
    IsContinuousFrameWith 𝕜 μ a b τ =
      (0 < a ∧ a ≤ b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ) ∧
        (∀ h : H, a * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ∧
          ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2)) := by
  refine propext ?_
  rw [IsContinuousFrameWith,
    PaperLib.InnerProductSpace.isMeasurableContinuousFrameWithBounds_iff]
  exact ⟨fun ⟨ha, hab, hmeas, hv⟩ ↦
      ⟨ha, hab, hmeas, fun h ↦ (hv h).1, fun h ↦ (hv h).2⟩,
    fun ⟨ha, hab, hmeas, hint, hbd⟩ ↦
      ⟨ha, hab, hmeas, fun h ↦ ⟨hint h, hbd h⟩⟩⟩

/-- An `Ω`-indexed family `τ : Ω → H` is a continuous frame over `𝕜` on `(Ω, μ)` if it admits
frame bounds `(a, b)` with `0 < a ≤ b`. -/
@[expose]
def IsWeaklyMeasurableContinuousFrame (μ : Measure Ω) (τ : Ω → H) : Prop :=
  ∃ a b, IsContinuousFrameWith 𝕜 μ a b τ

/-- Definitional equation for `InnerProductSpace.IsWeaklyMeasurableContinuousFrame`. -/
theorem isWeaklyMeasurableContinuousFrame_def (μ : Measure Ω) (τ : Ω → H) :
    IsWeaklyMeasurableContinuousFrame 𝕜 μ τ = (∃ a b, IsContinuousFrameWith 𝕜 μ a b τ) := rfl

/-- An `Ω`-indexed family `τ : Ω → H` is an `a`-tight continuous frame over `𝕜` on `(Ω, μ)` if it
is a continuous frame with equal bounds `(a, a)`. -/
@[expose]
def IsTightContinuousFrameWith (μ : Measure Ω) (a : ℝ) (τ : Ω → H) : Prop :=
  IsContinuousFrameWith 𝕜 μ a a τ

/-- Definitional equation for `InnerProductSpace.IsTightContinuousFrameWith`. -/
theorem isTightContinuousFrameWith_def (μ : Measure Ω) (a : ℝ) (τ : Ω → H) :
    IsTightContinuousFrameWith 𝕜 μ a τ = IsContinuousFrameWith 𝕜 μ a a τ := rfl

/-- An `Ω`-indexed family `τ : Ω → H` is a tight continuous frame over `𝕜` on `(Ω, μ)` if it is an
`a`-tight continuous frame for some `a > 0`. -/
@[expose]
def IsWeaklyMeasurableTightContinuousFrame (μ : Measure Ω) (τ : Ω → H) : Prop :=
  ∃ a, IsTightContinuousFrameWith 𝕜 μ a τ

/-- Definitional equation for `InnerProductSpace.IsWeaklyMeasurableTightContinuousFrame`. -/
theorem isWeaklyMeasurableTightContinuousFrame_def (μ : Measure Ω) (τ : Ω → H) :
    IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ = (∃ a, IsTightContinuousFrameWith 𝕜 μ a τ) := rfl

/-- An `Ω`-indexed family `τ : Ω → H` is a Parseval continuous frame over `𝕜` on `(Ω, μ)` if it is
a `1`-tight continuous frame. -/
@[expose]
def IsWeaklyMeasurableParsevalContinuousFrame (μ : Measure Ω) (τ : Ω → H) : Prop :=
  IsTightContinuousFrameWith 𝕜 μ 1 τ

/-- Definitional equation for `InnerProductSpace.IsWeaklyMeasurableParsevalContinuousFrame`. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_def (μ : Measure Ω) (τ : Ω → H) :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ = IsTightContinuousFrameWith 𝕜 μ 1 τ := rfl

end Defs

/-- An `Ω`-indexed family `τ : Ω → H` in a normed group is normalized if `‖τ α‖ = 1` for all
`α : Ω`. -/
@[expose]
def IsNormalizedFamily {H Ω : Type*} [NormedAddCommGroup H] (τ : Ω → H) : Prop :=
  ∀ α, ‖τ α‖ = 1

/-- Definitional equation for `InnerProductSpace.IsNormalizedFamily`. -/
theorem isNormalizedFamily_def {H Ω : Type*} [NormedAddCommGroup H] (τ : Ω → H) :
    IsNormalizedFamily τ = (∀ α, ‖τ α‖ = 1) := rfl

section ProjectionsAndEquivalences

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] {μ : Measure Ω}

@[simp, grind =]
theorem isContinuousBesselWith_iff {b : ℝ} {τ : Ω → H} :
    IsContinuousBesselWith 𝕜 μ b τ ↔
      0 < b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ) ∧
        (∀ h : H, ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2) :=
  iff_of_eq (isContinuousBesselWith_def 𝕜 μ b τ)

@[simp, grind =]
theorem isContinuousBesselFamily_iff {τ : Ω → H} :
    IsContinuousBesselFamily 𝕜 μ τ ↔ ∃ b, IsContinuousBesselWith 𝕜 μ b τ := Iff.rfl

@[simp, grind =]
theorem isContinuousFrameWith_iff {a b : ℝ} {τ : Ω → H} :
    IsContinuousFrameWith 𝕜 μ a b τ ↔
      0 < a ∧ a ≤ b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ) ∧
        (∀ h : H, a * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ∧
          ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2) :=
  iff_of_eq (isContinuousFrameWith_def 𝕜 μ a b τ)

@[simp, grind =]
theorem isWeaklyMeasurableContinuousFrame_iff {τ : Ω → H} :
    IsWeaklyMeasurableContinuousFrame 𝕜 μ τ ↔ ∃ a b, IsContinuousFrameWith 𝕜 μ a b τ := Iff.rfl

@[simp, grind =]
theorem isTightContinuousFrameWith_iff {a : ℝ} {τ : Ω → H} :
    IsTightContinuousFrameWith 𝕜 μ a τ ↔ IsContinuousFrameWith 𝕜 μ a a τ := Iff.rfl

@[simp, grind =]
theorem isWeaklyMeasurableTightContinuousFrame_iff {τ : Ω → H} :
    IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ
      ↔ ∃ a, IsTightContinuousFrameWith 𝕜 μ a τ := Iff.rfl

@[simp, grind =]
theorem isWeaklyMeasurableParsevalContinuousFrame_iff {τ : Ω → H} :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ ↔ IsTightContinuousFrameWith 𝕜 μ 1 τ := Iff.rfl

/-- Strict positivity `0 < b` of the Bessel bound. -/
theorem IsContinuousBesselWith.pos {b : ℝ} {τ : Ω → H} (hb : IsContinuousBesselWith 𝕜 μ b τ) :
    0 < b := hb.1

/-- Nonnegativity `0 ≤ b` of the Bessel bound. -/
theorem IsContinuousBesselWith.nonneg {b : ℝ} {τ : Ω → H} (hb : IsContinuousBesselWith 𝕜 μ b τ) :
    0 ≤ b := hb.2.nonneg

/-- Measurability of `α ↦ ⟪τ α, h⟫_𝕜` for a continuous Bessel family. -/
theorem IsContinuousBesselWith.measurable_inner {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : Measurable fun α ↦ ⟪τ α, h⟫_𝕜 :=
  hb.2.measurable h

/-- Measurability of `α ↦ ⟪h, τ α⟫_𝕜` for a continuous Bessel family. -/
theorem IsContinuousBesselWith.measurable_inner_symm {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : Measurable fun α ↦ ⟪h, τ α⟫_𝕜 :=
  hb.2.1 h

/-- Integrability of `α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2` for a continuous Bessel family. -/
theorem IsContinuousBesselWith.integrable_norm_inner_sq {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ :=
  hb.2.integrable h

/-- Integrability of `α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2` for a continuous Bessel family. -/
theorem IsContinuousBesselWith.integrable_norm_inner_symm_sq {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ := by
  simpa only [norm_inner_symm h] using hb.integrable_norm_inner_sq h

/-- Upper integral bound `∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2`. -/
theorem IsContinuousBesselWith.integral_norm_inner_sq_le {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) :
    ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2 := hb.2.integral_le h

/-- Symmetric upper integral bound `∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2`. -/
theorem IsContinuousBesselWith.integral_norm_inner_symm_sq_le {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) :
    ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2 := by
  simpa only [norm_inner_symm h] using hb.integral_norm_inner_sq_le h

/-- Membership of `α ↦ ⟪τ α, h⟫_𝕜` in `L²(Ω, μ)` for a continuous Bessel family. -/
theorem IsContinuousBesselWith.memLp_inner {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : MemLp (fun α ↦ ⟪τ α, h⟫_𝕜) 2 μ :=
  hb.2.memLp h

/-- Membership of `α ↦ ⟪h, τ α⟫_𝕜` in `L²(Ω, μ)` for a continuous Bessel family. -/
theorem IsContinuousBesselWith.memLp_inner_symm {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : MemLp (fun α ↦ ⟪h, τ α⟫_𝕜) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (hb.measurable_inner_symm h).aestronglyMeasurable).mpr
    (hb.integrable_norm_inner_symm_sq h)

/-- Monotonicity of `IsContinuousBesselWith` in the upper Bessel bound `b ≤ b'`. -/
theorem IsContinuousBesselWith.mono {b b' : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hbb' : b ≤ b') : IsContinuousBesselWith 𝕜 μ b' τ :=
  ⟨hb.pos.trans_le hbb', hb.2.mono hbb'⟩

/-- Every family with Bessel bound `b` is a continuous Bessel family. -/
theorem IsContinuousBesselWith.isContinuousBesselFamily {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) : IsContinuousBesselFamily 𝕜 μ τ := ⟨b, hb⟩

/-- Measurability of `α ↦ ⟪τ α, h⟫_𝕜` for a continuous Bessel family. -/
theorem IsContinuousBesselFamily.measurable_inner {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (h : H) : Measurable fun α ↦ ⟪τ α, h⟫_𝕜 :=
  let ⟨_, h⟩ := hb; h.measurable_inner _

/-- Membership of `α ↦ ⟪τ α, h⟫_𝕜` in `L²(Ω, μ)` for a continuous Bessel family. -/
theorem IsContinuousBesselFamily.memLp_inner {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (h : H) : MemLp (fun α ↦ ⟪τ α, h⟫_𝕜) 2 μ :=
  let ⟨_, h⟩ := hb; h.memLp_inner _

/-- Membership of `α ↦ ⟪h, τ α⟫_𝕜` in `L²(Ω, μ)` for a continuous Bessel family. -/
theorem IsContinuousBesselFamily.memLp_inner_symm {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (h : H) : MemLp (fun α ↦ ⟪h, τ α⟫_𝕜) 2 μ :=
  let ⟨_, h⟩ := hb; h.memLp_inner_symm _

/-- Characterization of `IsContinuousBesselWith` via extended `[0, ∞]` Lebesgue integrals. -/
theorem isContinuousBesselWith_iff_lintegral {b : ℝ} {τ : Ω → H} :
    IsContinuousBesselWith 𝕜 μ b τ ↔
      0 < b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, ∫⁻ α, ENNReal.ofReal (‖⟪τ α, h⟫_𝕜‖ ^ 2) ∂μ ≤ ENNReal.ofReal (b * ‖h‖ ^ 2)) := by
  rw [IsContinuousBesselWith,
    PaperLib.InnerProductSpace.isMeasurableContinuousBesselWithBound_iff_lintegral]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact ⟨fun ⟨hb, _, hmeas, hle⟩ ↦ ⟨hb, hmeas, hle⟩,
    fun ⟨hb, hmeas, hle⟩ ↦ ⟨hb, hb.le, hmeas, hle⟩⟩

/-- Characterization of `IsContinuousBesselWith` via `MemLp` `L²(Ω, μ)` membership. -/
theorem isContinuousBesselWith_iff_memLp {b : ℝ} {τ : Ω → H} :
    IsContinuousBesselWith 𝕜 μ b τ ↔
      0 < b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, MemLp (fun α ↦ ⟪τ α, h⟫_𝕜) 2 μ) ∧
        (∀ h : H, ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2) :=
  ⟨fun hb ↦ ⟨hb.pos, hb.measurable_inner, hb.memLp_inner, hb.integral_norm_inner_sq_le⟩,
    fun ⟨hb, hmeas, hlp, hle⟩ ↦ isContinuousBesselWith_iff.mpr ⟨hb, hmeas, fun h ↦
      (memLp_two_iff_integrable_sq_norm (hmeas h).aestronglyMeasurable).mp (hlp h), hle⟩⟩

/-- Strict positivity `0 < a` of the lower continuous frame bound. -/
theorem IsContinuousFrameWith.pos_lower {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) : 0 < a := hf.2.lower_pos

/-- Ordering `a ≤ b` of the continuous frame bounds. -/
theorem IsContinuousFrameWith.lower_le_upper {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) : a ≤ b := hf.2.le

/-- Strict positivity `0 < b` of the upper continuous frame bound. -/
theorem IsContinuousFrameWith.pos_upper {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) : 0 < b := hf.2.upper_pos

/-- Measurability of `α ↦ ⟪τ α, h⟫_𝕜` for a continuous frame. -/
theorem IsContinuousFrameWith.measurable_inner {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) (h : H) : Measurable fun α ↦ ⟪τ α, h⟫_𝕜 :=
  isWeaklyMeasurableInner_iff_inner_left.mp hf.1 h

/-- Integrability of `α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2` for a continuous frame. -/
theorem IsContinuousFrameWith.integrable_norm_inner_sq {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) (h : H) : Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ :=
  hf.2.integrable h

/-- Lower continuous frame inequality `a * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsContinuousFrameWith.le_integral_norm_inner_sq {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) (h : H) :
    a * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ := hf.2.lower_le h

/-- Upper continuous frame inequality `∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2`. -/
theorem IsContinuousFrameWith.integral_norm_inner_sq_le {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) (h : H) :
    ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2 := hf.2.le_upper h

/-- Every continuous frame with bounds `(a, b)` is a continuous Bessel family with bound `b`. -/
theorem IsContinuousFrameWith.toIsContinuousBesselWith {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) : IsContinuousBesselWith 𝕜 μ b τ :=
  ⟨hf.pos_upper, hf.1, hf.2.isContinuousBesselWithBound⟩

/-- Monotonicity of continuous frame bounds under widening `[a, b] ⊆ [a', b']` with `0 < a'`. -/
theorem IsContinuousFrameWith.mono {a b a' b' : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) (ha' : 0 < a') (haa' : a' ≤ a) (hbb' : b ≤ b') :
    IsContinuousFrameWith 𝕜 μ a' b' τ :=
  ⟨hf.1, hf.2.mono ha' haa' hbb'⟩

/-- Every continuous frame with bounds `(a, b)` is a continuous frame. -/
theorem IsContinuousFrameWith.isWeaklyMeasurableContinuousFrame {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ := ⟨a, b, hf⟩

/-- Every continuous frame is a continuous Bessel family. -/
theorem IsWeaklyMeasurableContinuousFrame.isContinuousBesselFamily {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) : IsContinuousBesselFamily 𝕜 μ τ :=
  let ⟨_, _, h⟩ := hf; h.toIsContinuousBesselWith.isContinuousBesselFamily

/-- Totality of a continuous frame: if `⟪τ α, h⟫_𝕜 = 0` `μ`-almost everywhere, then `h = 0`. -/
theorem IsContinuousFrameWith.eq_zero_of_ae_inner_eq_zero {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) {h : H} (hzero : ∀ᵐ α ∂μ, ⟪τ α, h⟫_𝕜 = 0) :
    h = 0 :=
  hf.2.eq_zero_of_ae_inner_eq_zero hzero

/-- Totality of a continuous frame under `μ`-almost everywhere vanishing inner products. -/
theorem IsWeaklyMeasurableContinuousFrame.eq_zero_of_ae_inner_eq_zero {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) {h : H} (hzero : ∀ᵐ α ∂μ, ⟪τ α, h⟫_𝕜 = 0)
      : h = 0 :=
  let ⟨_, _, h⟩ := hf; h.eq_zero_of_ae_inner_eq_zero hzero

/-- Totality of a continuous frame under pointwise vanishing inner products. -/
theorem IsWeaklyMeasurableContinuousFrame.eq_zero_of_forall_inner_eq_zero {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) {h : H} (hzero : ∀ α, ⟪τ α, h⟫_𝕜 = 0) : h = 0 :=
  hf.eq_zero_of_ae_inner_eq_zero (ae_of_all _ hzero)

/-- Characterization of `IsContinuousFrameWith` as `IsContinuousBesselWith` plus the lower bound. -/
theorem isContinuousFrameWith_iff_bessel {a b : ℝ} {τ : Ω → H} :
    IsContinuousFrameWith 𝕜 μ a b τ ↔
      0 < a ∧ a ≤ b ∧ IsContinuousBesselWith 𝕜 μ b τ ∧
        ∀ h : H, a * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ :=
  ⟨fun hf ↦ ⟨hf.pos_lower, hf.lower_le_upper, hf.toIsContinuousBesselWith,
    hf.le_integral_norm_inner_sq⟩,
   fun ⟨ha, hab, hb, hlow⟩ ↦ isContinuousFrameWith_iff.mpr
    ⟨ha, hab, hb.measurable_inner, hb.integrable_norm_inner_sq,
      fun h ↦ ⟨hlow h, hb.integral_norm_inner_sq_le h⟩⟩⟩

/-- Characterization of `IsContinuousFrameWith` via extended `[0, ∞]` Lebesgue integrals. -/
theorem isContinuousFrameWith_iff_lintegral {a b : ℝ} {τ : Ω → H} :
    IsContinuousFrameWith 𝕜 μ a b τ ↔
      0 < a ∧ a ≤ b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H,
          ENNReal.ofReal (a * ‖h‖ ^ 2) ≤ ∫⁻ α, ENNReal.ofReal (‖⟪τ α, h⟫_𝕜‖ ^ 2) ∂μ ∧
          ∫⁻ α, ENNReal.ofReal (‖⟪τ α, h⟫_𝕜‖ ^ 2) ∂μ ≤ ENNReal.ofReal (b * ‖h‖ ^ 2)) := by
  rw [IsContinuousFrameWith,
    PaperLib.InnerProductSpace.isMeasurableContinuousFrameWithBounds_iff_lintegral]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Characterization of `IsContinuousFrameWith` via `MemLp` `L²(Ω, μ)` membership. -/
theorem isContinuousFrameWith_iff_memLp {a b : ℝ} {τ : Ω → H} :
    IsContinuousFrameWith 𝕜 μ a b τ ↔
      0 < a ∧ a ≤ b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, MemLp (fun α ↦ ⟪τ α, h⟫_𝕜) 2 μ) ∧
        (∀ h : H, a * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ∧
          ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2) :=
  ⟨fun hf ↦ ⟨hf.pos_lower, hf.lower_le_upper, hf.measurable_inner,
    hf.toIsContinuousBesselWith.memLp_inner,
    fun h ↦ ⟨hf.le_integral_norm_inner_sq h, hf.integral_norm_inner_sq_le h⟩⟩,
   fun ⟨ha, hab, hmeas, hlp, hlu⟩ ↦ isContinuousFrameWith_iff.mpr ⟨ha, hab, hmeas, fun h ↦
    (memLp_two_iff_integrable_sq_norm (hmeas h).aestronglyMeasurable).mp (hlp h), hlu⟩⟩

/-- Equality characterization of an `a`-tight continuous frame. -/
theorem isTightContinuousFrameWith_iff_eq {a : ℝ} {τ : Ω → H} :
    IsTightContinuousFrameWith 𝕜 μ a τ ↔
      0 < a ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ) ∧
        (∀ h : H, ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ = a * ‖h‖ ^ 2) :=
  ⟨fun ht ↦ ⟨ht.pos_lower, ht.measurable_inner, ht.integrable_norm_inner_sq, fun h ↦
    le_antisymm (ht.integral_norm_inner_sq_le h) (ht.le_integral_norm_inner_sq h)⟩,
   fun ⟨ha, hmeas, hint, heq⟩ ↦ isContinuousFrameWith_iff.mpr
    ⟨ha, le_rfl, hmeas, hint, fun h ↦ ⟨(heq h).ge, (heq h).le⟩⟩⟩

/-- Strict positivity `0 < a` of the tight continuous frame bound. -/
theorem IsTightContinuousFrameWith.pos {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) : 0 < a := ht.pos_lower

/-- View an `a`-tight continuous frame as a continuous frame with bounds `(a, a)`. -/
theorem IsTightContinuousFrameWith.toIsContinuousFrameWith {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) : IsContinuousFrameWith 𝕜 μ a a τ := ht

/-- View an `a`-tight continuous frame as a continuous Bessel family with bound `a`. -/
theorem IsTightContinuousFrameWith.toIsContinuousBesselWith {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) : IsContinuousBesselWith 𝕜 μ a τ :=
  ht.toIsContinuousFrameWith.toIsContinuousBesselWith

/-- Quadratic integral identity `∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ = a * ‖h‖ ^ 2` for an `a`-tight frame. -/
theorem IsTightContinuousFrameWith.integral_norm_inner_sq {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) (h : H) :
    ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ = a * ‖h‖ ^ 2 :=
  IsTightContinuousFrameWithBound.integral_eq ht.2 h

/-- Every `a`-tight continuous frame is a tight continuous frame. -/
theorem IsTightContinuousFrameWith.isWeaklyMeasurableTightContinuousFrame {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) : IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ
      := ⟨a, ht⟩

/-- Every `a`-tight continuous frame is a continuous frame. -/
theorem IsTightContinuousFrameWith.isWeaklyMeasurableContinuousFrame {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ :=
  ht.toIsContinuousFrameWith.isWeaklyMeasurableContinuousFrame

/-- Every tight continuous frame is a continuous frame. -/
theorem IsWeaklyMeasurableTightContinuousFrame.isWeaklyMeasurableContinuousFrame {τ : Ω → H}
    (ht : IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ) : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ :=
  let ⟨_, h⟩ := ht; h.isWeaklyMeasurableContinuousFrame

/-- Every tight continuous frame is a continuous Bessel family. -/
theorem IsWeaklyMeasurableTightContinuousFrame.isContinuousBesselFamily {τ : Ω → H}
    (ht : IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ) : IsContinuousBesselFamily 𝕜 μ τ :=
  ht.isWeaklyMeasurableContinuousFrame.isContinuousBesselFamily

/-- Equality characterization of a Parseval continuous frame. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_iff_eq {τ : Ω → H} :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ ↔
      (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        (∀ h : H, Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ) ∧
        (∀ h : H, ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ = ‖h‖ ^ 2) := by
  rw [isWeaklyMeasurableParsevalContinuousFrame_iff, isTightContinuousFrameWith_iff_eq]; simp

/-- Every Parseval continuous frame is a tight continuous frame. -/
theorem IsWeaklyMeasurableParsevalContinuousFrame.isWeaklyMeasurableTightContinuousFrame {τ : Ω → H}
    (hp : IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ)
      : IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ := ⟨1, hp⟩

/-- Every Parseval continuous frame is a continuous frame. -/
theorem IsWeaklyMeasurableParsevalContinuousFrame.isWeaklyMeasurableContinuousFrame {τ : Ω → H}
    (hp : IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ)
      : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ :=
  IsTightContinuousFrameWith.isWeaklyMeasurableContinuousFrame hp

/-- View a Parseval continuous frame as a continuous Bessel family with bound `1`. -/
theorem IsWeaklyMeasurableParsevalContinuousFrame.toIsContinuousBesselWith {τ : Ω → H}
    (hp : IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ) : IsContinuousBesselWith 𝕜 μ 1 τ :=
  IsTightContinuousFrameWith.toIsContinuousBesselWith hp

/-- Parseval identity `∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ = ‖h‖ ^ 2` for a Parseval continuous frame. -/
theorem IsWeaklyMeasurableParsevalContinuousFrame.integral_norm_inner_sq {τ : Ω → H}
    (hp : IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ) (h : H)
      : ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ = ‖h‖ ^ 2 :=
  IsParsevalContinuousFrame.integral_eq hp.2 h

end ProjectionsAndEquivalences

section Normalized

variable {𝕜 H H' Ω Ω' : Type*} [NormedAddCommGroup H] [NormedAddCommGroup H']

@[simp, grind =]
theorem isNormalizedFamily_iff {τ : Ω → H} : IsNormalizedFamily τ ↔ ∀ α, ‖τ α‖ = 1 := Iff.rfl

/-- Every member of a normalized family has norm `1`. -/
theorem IsNormalizedFamily.norm_eq_one {τ : Ω → H} (h : IsNormalizedFamily τ) (α : Ω) :
    ‖τ α‖ = 1 := h α

/-- Every power `‖τ α‖ ^ n` of a normalized family equals `1`. -/
theorem IsNormalizedFamily.norm_pow_eq_one {τ : Ω → H} (h : IsNormalizedFamily τ) (n : ℕ)
    (α : Ω) : ‖τ α‖ ^ n = 1 := by rw [h α, one_pow]

/-- Every member of a normalized family is nonzero. -/
theorem IsNormalizedFamily.ne_zero {τ : Ω → H} (h : IsNormalizedFamily τ) (α : Ω) : τ α ≠ 0 :=
  fun h0 ↦ by simpa [h0] using h α

/-- For a normalized family in an inner product space, `⟪τ α, τ α⟫_𝕜 = 1`. -/
theorem IsNormalizedFamily.inner_self_eq_one [RCLike 𝕜] [InnerProductSpace 𝕜 H] {τ : Ω → H}
    (h : IsNormalizedFamily τ) (α : Ω) : ⟪τ α, τ α⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h α]; simp

/-- Invariance of `IsNormalizedFamily` under a `LinearIsometryEquiv` on `H`. -/
theorem isNormalizedFamily_map_linearIsometryEquiv_iff [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    [InnerProductSpace 𝕜 H'] {τ : Ω → H} (U : H ≃ₗᵢ[𝕜] H') :
    IsNormalizedFamily (fun α ↦ U (τ α)) ↔ IsNormalizedFamily τ := by simp [isNormalizedFamily_iff]

/-- Invariance of `IsNormalizedFamily` under reindexing by an equivalence `e : Ω' ≃ Ω`. -/
theorem isNormalizedFamily_comp_equiv_iff {τ : Ω → H} (e : Ω' ≃ Ω) :
    IsNormalizedFamily (τ ∘ e) ↔ IsNormalizedFamily τ :=
  ⟨fun h α ↦ by simpa using h (e.symm α), fun h ω' ↦ h (e ω')⟩

end Normalized

section NormalizedFinrank

variable (𝕜 : Type*) [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] [Nonempty Ω]

/-- If `Ω` is nonempty and `τ : Ω → H` is normalized, then `0 < finrank 𝕜 H`. -/
theorem IsNormalizedFamily.finrank_pos {τ : Ω → H} (hnorm : IsNormalizedFamily τ) :
    0 < Module.finrank 𝕜 H := by
  obtain ⟨α₀⟩ := ‹Nonempty Ω›
  have : Nontrivial H := ⟨⟨τ α₀, 0, hnorm.ne_zero α₀⟩⟩
  exact Module.finrank_pos

end NormalizedFinrank

/-! ### Scaling, Algebraic Closure, and Equivalence Transport -/

section Symmetries

variable {𝕜 H H' Ω Ω' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The identically zero family is a continuous Bessel family for every positive bound `b > 0`. -/
theorem isContinuousBesselWith_zero (μ : Measure Ω) {b : ℝ} (hb : 0 < b) :
    IsContinuousBesselWith 𝕜 μ b (0 : Ω → H) := by
  refine isContinuousBesselWith_iff.mpr ⟨hb, fun _ ↦ by simp [measurable_const], fun _ ↦ by simp,
    fun h ↦ ?_⟩
  simp only [Pi.zero_apply, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero]
  exact mul_nonneg hb.le (sq_nonneg ‖h‖)

/-- Nonzero scalar multiplication scales the continuous Bessel bound by `‖c‖ ^ 2`. -/
theorem IsContinuousBesselWith.smul {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) {c : 𝕜} (hc : c ≠ 0) :
    IsContinuousBesselWith 𝕜 μ (‖c‖ ^ 2 * b) (fun α ↦ c • τ α) := by
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have hnorm : ∀ (h : H) (α : Ω), ‖⟪c • τ α, h⟫_𝕜‖ ^ 2 = ‖c‖ ^ 2 * ‖⟪τ α, h⟫_𝕜‖ ^ 2 := fun h α ↦ by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
  refine isContinuousBesselWith_iff.mpr ⟨mul_pos hc2 hb.pos, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [inner_smul_left] using (hb.measurable_inner h).const_mul _
  · simpa only [hnorm h] using (hb.integrable_norm_inner_sq h).const_mul (‖c‖ ^ 2)
  · simp_rw [hnorm h, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb.integral_norm_inner_sq_le h) hc2.le

/-- Continuous Bessel families are closed under arbitrary scalar multiplication. -/
theorem IsContinuousBesselFamily.smul {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (c : 𝕜) :
    IsContinuousBesselFamily 𝕜 μ (fun α ↦ c • τ α) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using
      (isContinuousBesselWith_zero (𝕜 := 𝕜) (H := H) μ zero_lt_one).isContinuousBesselFamily
  · obtain ⟨b, hb⟩ := hb; exact ⟨‖c‖ ^ 2 * b, hb.smul hc⟩

/-- The sum of two continuous Bessel families with bounds `b₁, b₂` has Bessel bound
`2 * (b₁ + b₂)`. -/
theorem IsContinuousBesselWith.add {μ : Measure Ω} {b₁ b₂ : ℝ} {τ₁ τ₂ : Ω → H}
    (h₁ : IsContinuousBesselWith 𝕜 μ b₁ τ₁) (h₂ : IsContinuousBesselWith 𝕜 μ b₂ τ₂) :
    IsContinuousBesselWith 𝕜 μ (2 * (b₁ + b₂)) (fun α ↦ τ₁ α + τ₂ α) := by
  have hpoint : ∀ (h : H) (α : Ω),
      ‖⟪τ₁ α + τ₂ α, h⟫_𝕜‖ ^ 2 ≤ 2 * ‖⟪τ₁ α, h⟫_𝕜‖ ^ 2 + 2 * ‖⟪τ₂ α, h⟫_𝕜‖ ^ 2 := fun h α ↦ by
    have htri : ‖⟪τ₁ α + τ₂ α, h⟫_𝕜‖ ≤ ‖⟪τ₁ α, h⟫_𝕜‖ + ‖⟪τ₂ α, h⟫_𝕜‖ := by
      rw [inner_add_left]; exact norm_add_le _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (by nlinarith [sq_nonneg (‖⟪τ₁ α, h⟫_𝕜‖ - ‖⟪τ₂ α, h⟫_𝕜‖)])
  have hmeas : ∀ h : H, Measurable fun α ↦ ⟪τ₁ α + τ₂ α, h⟫_𝕜 := fun h ↦ by
    simp_rw [inner_add_left]
    exact continuous_add.measurable.comp ((h₁.measurable_inner h).prodMk (h₂.measurable_inner h))
  have hint : ∀ h : H, Integrable (fun α ↦ ‖⟪τ₁ α + τ₂ α, h⟫_𝕜‖ ^ 2) μ := fun h ↦ by
    refine (((h₁.integrable_norm_inner_sq h).const_mul 2).add
      ((h₂.integrable_norm_inner_sq h).const_mul 2)).mono'
      ((hmeas h).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with α; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint h α
  refine isContinuousBesselWith_iff.mpr ⟨by linarith [h₁.pos, h₂.pos], hmeas, hint, fun h ↦ ?_⟩
  calc ∫ α, ‖⟪τ₁ α + τ₂ α, h⟫_𝕜‖ ^ 2 ∂μ
      ≤ ∫ α, (2 * ‖⟪τ₁ α, h⟫_𝕜‖ ^ 2 + 2 * ‖⟪τ₂ α, h⟫_𝕜‖ ^ 2) ∂μ :=
        integral_mono (hint h) (((h₁.integrable_norm_inner_sq h).const_mul 2).add
          ((h₂.integrable_norm_inner_sq h).const_mul 2)) (hpoint h)
    _ = 2 * (∫ α, ‖⟪τ₁ α, h⟫_𝕜‖ ^ 2 ∂μ) + 2 * (∫ α, ‖⟪τ₂ α, h⟫_𝕜‖ ^ 2 ∂μ) := by
        rw [integral_add ((h₁.integrable_norm_inner_sq h).const_mul 2)
          ((h₂.integrable_norm_inner_sq h).const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (b₁ * ‖h‖ ^ 2) + 2 * (b₂ * ‖h‖ ^ 2) := by
        gcongr
        · exact h₁.integral_norm_inner_sq_le h
        · exact h₂.integral_norm_inner_sq_le h
    _ = 2 * (b₁ + b₂) * ‖h‖ ^ 2 := by ring

/-- Continuous Bessel families are closed under pointwise addition. -/
theorem IsContinuousBesselFamily.add {μ : Measure Ω} {τ₁ τ₂ : Ω → H}
    (h₁ : IsContinuousBesselFamily 𝕜 μ τ₁) (h₂ : IsContinuousBesselFamily 𝕜 μ τ₂) :
    IsContinuousBesselFamily 𝕜 μ (fun α ↦ τ₁ α + τ₂ α) :=
  let ⟨b₁, h₁⟩ := h₁; let ⟨b₂, h₂⟩ := h₂; ⟨2 * (b₁ + b₂), h₁.add h₂⟩

/-- Continuous Bessel families are closed under pointwise subtraction. -/
theorem IsContinuousBesselFamily.sub {μ : Measure Ω} {τ₁ τ₂ : Ω → H}
    (h₁ : IsContinuousBesselFamily 𝕜 μ τ₁) (h₂ : IsContinuousBesselFamily 𝕜 μ τ₂) :
    IsContinuousBesselFamily 𝕜 μ (fun α ↦ τ₁ α - τ₂ α) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h₁.add (h₂.smul (-1 : 𝕜))

/-- Pushing forward a continuous Bessel family along a bounded linear operator between complete
Hilbert spaces preserves the continuous Bessel property. -/
theorem IsContinuousBesselWith.map_continuousLinearMap [CompleteSpace H] [CompleteSpace H']
    {μ : Measure Ω} {b : ℝ} {τ : Ω → H} (hb : IsContinuousBesselWith 𝕜 μ b τ)
    (T : H →L[𝕜] H') :
    IsContinuousBesselWith 𝕜 μ (max (b * ‖T‖ ^ 2) 1) (fun α ↦ T (τ α)) := by
  have hadj : ∀ (y : H') (α : Ω), ⟪T (τ α), y⟫_𝕜 = ⟪τ α, T.adjoint y⟫_𝕜 := fun y α ↦
    (ContinuousLinearMap.adjoint_inner_right T (τ α) y).symm
  refine isContinuousBesselWith_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · simpa only [hadj y] using hb.measurable_inner (T.adjoint y)
  · simpa only [hadj y] using hb.integrable_norm_inner_sq (T.adjoint y)
  · simp_rw [hadj y]
    calc ∫ α, ‖⟪τ α, T.adjoint y⟫_𝕜‖ ^ 2 ∂μ
        ≤ b * ‖T.adjoint y‖ ^ 2 := hb.integral_norm_inner_sq_le (T.adjoint y)
      _ ≤ b * (‖T.adjoint‖ * ‖y‖) ^ 2 := by
          gcongr
          · exact hb.nonneg
          · exact T.adjoint.le_opNorm y
      _ = (b * ‖T‖ ^ 2) * ‖y‖ ^ 2 := by
          rw [ContinuousLinearMap.adjoint.norm_map, mul_pow, mul_assoc]
      _ ≤ max (b * ‖T‖ ^ 2) 1 * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖y‖)

/-- Continuous Bessel families push forward along bounded linear operators between complete
Hilbert spaces. -/
theorem IsContinuousBesselFamily.map_continuousLinearMap [CompleteSpace H] [CompleteSpace H']
    {μ : Measure Ω} {τ : Ω → H} (hb : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H') :
    IsContinuousBesselFamily 𝕜 μ (fun α ↦ T (τ α)) :=
  let ⟨b, hb⟩ := hb; ⟨max (b * ‖T‖ ^ 2) 1, hb.map_continuousLinearMap T⟩

/-- Nonzero scalar multiplication scales continuous frame bounds `(a, b)` by `‖c‖ ^ 2`. -/
theorem IsContinuousFrameWith.smul {μ : Measure Ω} {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) {c : 𝕜} (hc : c ≠ 0) :
    IsContinuousFrameWith 𝕜 μ (‖c‖ ^ 2 * a) (‖c‖ ^ 2 * b) (fun α ↦ c • τ α) := by
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  refine isContinuousFrameWith_iff_bessel.mpr ⟨mul_pos hc2 hf.pos_lower,
    mul_le_mul_of_nonneg_left hf.lower_le_upper hc2.le, hf.toIsContinuousBesselWith.smul hc,
    fun h ↦ ?_⟩
  have hnorm : ∀ α : Ω, ‖⟪c • τ α, h⟫_𝕜‖ ^ 2 = ‖c‖ ^ 2 * ‖⟪τ α, h⟫_𝕜‖ ^ 2 := fun α ↦ by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
  simp_rw [hnorm, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.le_integral_norm_inner_sq h) hc2.le

/-- Equivalence of `IsContinuousFrameWith` under scaling by `c ≠ 0`. -/
theorem isContinuousFrameWith_smul_iff {μ : Measure Ω} {a b : ℝ} {τ : Ω → H} {c : 𝕜}
    (hc : c ≠ 0) :
    IsContinuousFrameWith 𝕜 μ (‖c‖ ^ 2 * a) (‖c‖ ^ 2 * b) (fun α ↦ c • τ α) ↔
      IsContinuousFrameWith 𝕜 μ a b τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc⟩
  have hinv := h.smul (inv_ne_zero hc)
  have hcnz : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have ha : ‖c⁻¹‖ ^ 2 * (‖c‖ ^ 2 * a) = a := by
    rw [norm_inv, inv_pow, ← mul_assoc, inv_mul_cancel₀ hcnz, one_mul]
  have hb : ‖c⁻¹‖ ^ 2 * (‖c‖ ^ 2 * b) = b := by
    rw [norm_inv, inv_pow, ← mul_assoc, inv_mul_cancel₀ hcnz, one_mul]
  simpa only [ha, hb, inv_smul_smul₀ hc] using hinv

/-- Nonzero scalar multiplication scales the tight continuous frame bound by `‖c‖ ^ 2`. -/
theorem IsTightContinuousFrameWith.smul {μ : Measure Ω} {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) {c : 𝕜} (hc : c ≠ 0) :
    IsTightContinuousFrameWith 𝕜 μ (‖c‖ ^ 2 * a) (fun α ↦ c • τ α) :=
  ht.toIsContinuousFrameWith.smul hc

/-- Rescaling an `a`-tight continuous frame by `(1 / √a : 𝕜)` produces a Parseval continuous
frame. -/
theorem IsTightContinuousFrameWith.inv_sqrt_smul_isParseval {μ : Measure Ω} {a : ℝ} {τ : Ω → H}
    (ht : IsTightContinuousFrameWith 𝕜 μ a τ) :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ (fun α ↦ ((1 / √a : ℝ) : 𝕜) • τ α) := by
  have hpos : 0 < √a := Real.sqrt_pos_of_pos ht.pos
  have hc : ((1 / √a : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast one_div_ne_zero hpos.ne'
  have hsc := ht.smul hc
  have hnorm : ‖((1 / √a : ℝ) : 𝕜)‖ ^ 2 * a = 1 := by
    rw [RCLike.norm_ofReal, abs_of_pos (one_div_pos.mpr hpos), div_pow, one_pow,
      Real.sq_sqrt ht.pos.le, one_div_mul_cancel ht.pos.ne']
  rw [isWeaklyMeasurableParsevalContinuousFrame_def]
  convert hsc using 2
  exact hnorm.symm

/-- Transport of `IsContinuousBesselWith` along a `LinearIsometryEquiv` on `H`. -/
theorem IsContinuousBesselWith.map_linearIsometryEquiv {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (U : H ≃ₗᵢ[𝕜] H') :
    IsContinuousBesselWith 𝕜 μ b (fun α ↦ U (τ α)) := by
  have hadj : ∀ (y : H') (α : Ω), ⟪U (τ α), y⟫_𝕜 = ⟪τ α, U.symm y⟫_𝕜 := fun y α ↦ by
    rw [← U.inner_map_map (τ α) (U.symm y), U.apply_symm_apply]
  refine isContinuousBesselWith_iff.mpr ⟨hb.pos, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · simpa only [hadj y] using hb.measurable_inner (U.symm y)
  · simpa only [hadj y] using hb.integrable_norm_inner_sq (U.symm y)
  · simpa only [hadj y, U.symm.norm_map] using hb.integral_norm_inner_sq_le (U.symm y)

/-- Invariance of `IsContinuousBesselWith` under a `LinearIsometryEquiv` on `H`. -/
theorem isContinuousBesselWith_map_linearIsometryEquiv_iff {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (U : H ≃ₗᵢ[𝕜] H') :
    IsContinuousBesselWith 𝕜 μ b (fun α ↦ U (τ α)) ↔ IsContinuousBesselWith 𝕜 μ b τ :=
  ⟨fun h ↦ by simpa using h.map_linearIsometryEquiv U.symm, fun h ↦ h.map_linearIsometryEquiv U⟩

/-- Transport of `IsContinuousFrameWith` along a `LinearIsometryEquiv` on `H`. -/
theorem IsContinuousFrameWith.map_linearIsometryEquiv {μ : Measure Ω} {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) (U : H ≃ₗᵢ[𝕜] H') :
    IsContinuousFrameWith 𝕜 μ a b (fun α ↦ U (τ α)) := by
  have hadj : ∀ (y : H') (α : Ω), ⟪U (τ α), y⟫_𝕜 = ⟪τ α, U.symm y⟫_𝕜 := fun y α ↦ by
    rw [← U.inner_map_map (τ α) (U.symm y), U.apply_symm_apply]
  refine isContinuousFrameWith_iff_bessel.mpr
    ⟨hf.pos_lower, hf.lower_le_upper, hf.toIsContinuousBesselWith.map_linearIsometryEquiv U,
      fun y ↦ ?_⟩
  simpa only [hadj y, U.symm.norm_map] using hf.le_integral_norm_inner_sq (U.symm y)

/-- Invariance of `IsContinuousFrameWith` under a `LinearIsometryEquiv` on `H`. -/
theorem isContinuousFrameWith_map_linearIsometryEquiv_iff {μ : Measure Ω} {a b : ℝ} {τ : Ω → H}
    (U : H ≃ₗᵢ[𝕜] H') :
    IsContinuousFrameWith 𝕜 μ a b (fun α ↦ U (τ α)) ↔ IsContinuousFrameWith 𝕜 μ a b τ :=
  ⟨fun h ↦ by simpa using h.map_linearIsometryEquiv U.symm, fun h ↦ h.map_linearIsometryEquiv U⟩

/-- Invariance of `IsWeaklyMeasurableContinuousFrame` under a `LinearIsometryEquiv` on `H`. -/
theorem isWeaklyMeasurableContinuousFrame_map_linearIsometryEquiv_iff {μ : Measure Ω} {τ : Ω → H}
    (U : H ≃ₗᵢ[𝕜] H') :
    IsWeaklyMeasurableContinuousFrame 𝕜 μ (fun α ↦ U (τ α))
      ↔ IsWeaklyMeasurableContinuousFrame 𝕜 μ τ := by
  simp_rw [isWeaklyMeasurableContinuousFrame_iff, isContinuousFrameWith_map_linearIsometryEquiv_iff]

/-- Invariance of `IsTightContinuousFrameWith` under a `LinearIsometryEquiv` on `H`. -/
theorem isTightContinuousFrameWith_map_linearIsometryEquiv_iff {μ : Measure Ω} {a : ℝ} {τ : Ω → H}
    (U : H ≃ₗᵢ[𝕜] H') :
    IsTightContinuousFrameWith 𝕜 μ a (fun α ↦ U (τ α)) ↔ IsTightContinuousFrameWith 𝕜 μ a τ := by
  simp_rw [isTightContinuousFrameWith_iff, isContinuousFrameWith_map_linearIsometryEquiv_iff]

/-- Invariance of `IsWeaklyMeasurableParsevalContinuousFrame` under a `LinearIsometryEquiv` on
  `H`. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_map_linearIsometryEquiv_iff {μ : Measure Ω} {τ
  : Ω → H}
    (U : H ≃ₗᵢ[𝕜] H') :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ (fun α ↦ U (τ α))
      ↔ IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ := by
  simp_rw [isWeaklyMeasurableParsevalContinuousFrame_iff,
    isTightContinuousFrameWith_map_linearIsometryEquiv_iff]

/-- Pullback of `IsContinuousBesselWith` along a `MeasurePreserving` `MeasurableEquiv`. -/
theorem IsContinuousBesselWith.comp_measurePreserving {μ : Measure Ω} {ν : Measure Ω'} {b : ℝ}
    {τ : Ω → H} (hb : IsContinuousBesselWith 𝕜 μ b τ) {e : Ω' ≃ᵐ Ω}
    (he : MeasurePreserving e ν μ) : IsContinuousBesselWith 𝕜 ν b (τ ∘ e) := by
  rw [isContinuousBesselWith_iff_lintegral] at hb ⊢
  refine ⟨hb.1, fun h ↦ (hb.2.1 h).comp e.measurable, fun h ↦ ?_⟩
  simpa only [Function.comp_apply,
    he.lintegral_comp_emb e.measurableEmbedding fun α ↦ ENNReal.ofReal (‖⟪τ α, h⟫_𝕜‖ ^ 2)]
    using hb.2.2 h

/-- Equivalence of `IsContinuousBesselWith` under a `MeasurePreserving` `MeasurableEquiv`. -/
theorem isContinuousBesselWith_comp_measurePreserving_iff {μ : Measure Ω} {ν : Measure Ω'} {b : ℝ}
    {τ : Ω → H} {e : Ω' ≃ᵐ Ω} (he : MeasurePreserving e ν μ) :
    IsContinuousBesselWith 𝕜 ν b (τ ∘ e) ↔ IsContinuousBesselWith 𝕜 μ b τ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_measurePreserving he.symm,
    fun h ↦ h.comp_measurePreserving he⟩

/-- Pullback of `IsContinuousFrameWith` along a `MeasurePreserving` `MeasurableEquiv`. -/
theorem IsContinuousFrameWith.comp_measurePreserving {μ : Measure Ω} {ν : Measure Ω'} {a b : ℝ}
    {τ : Ω → H} (hf : IsContinuousFrameWith 𝕜 μ a b τ) {e : Ω' ≃ᵐ Ω}
    (he : MeasurePreserving e ν μ) : IsContinuousFrameWith 𝕜 ν a b (τ ∘ e) := by
  rw [isContinuousFrameWith_iff_lintegral] at hf ⊢
  refine ⟨hf.1, hf.2.1, fun h ↦ (hf.2.2.1 h).comp e.measurable, fun h ↦ ?_⟩
  simpa only [Function.comp_apply,
    he.lintegral_comp_emb e.measurableEmbedding fun α ↦ ENNReal.ofReal (‖⟪τ α, h⟫_𝕜‖ ^ 2)]
    using hf.2.2.2 h

/-- Equivalence of `IsContinuousFrameWith` under a `MeasurePreserving` `MeasurableEquiv`. -/
theorem isContinuousFrameWith_comp_measurePreserving_iff {μ : Measure Ω} {ν : Measure Ω'} {a b : ℝ}
    {τ : Ω → H} {e : Ω' ≃ᵐ Ω} (he : MeasurePreserving e ν μ) :
    IsContinuousFrameWith 𝕜 ν a b (τ ∘ e) ↔ IsContinuousFrameWith 𝕜 μ a b τ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_measurePreserving he.symm,
    fun h ↦ h.comp_measurePreserving he⟩

/-- Equivalence of `IsWeaklyMeasurableContinuousFrame` under a `MeasurePreserving`
  `MeasurableEquiv`. -/
theorem isWeaklyMeasurableContinuousFrame_comp_measurePreserving_iff {μ : Measure Ω} {ν
  : Measure Ω'} {τ : Ω → H}
    {e : Ω' ≃ᵐ Ω} (he : MeasurePreserving e ν μ) :
    IsWeaklyMeasurableContinuousFrame 𝕜 ν (τ ∘ e) ↔ IsWeaklyMeasurableContinuousFrame 𝕜 μ τ := by
  simp_rw [isWeaklyMeasurableContinuousFrame_iff,
    isContinuousFrameWith_comp_measurePreserving_iff he]

/-- Equivalence of `IsTightContinuousFrameWith` under a `MeasurePreserving` `MeasurableEquiv`. -/
theorem isTightContinuousFrameWith_comp_measurePreserving_iff {μ : Measure Ω} {ν : Measure Ω'}
    {a : ℝ} {τ : Ω → H} {e : Ω' ≃ᵐ Ω} (he : MeasurePreserving e ν μ) :
    IsTightContinuousFrameWith 𝕜 ν a (τ ∘ e) ↔ IsTightContinuousFrameWith 𝕜 μ a τ := by
  simp_rw [isTightContinuousFrameWith_iff, isContinuousFrameWith_comp_measurePreserving_iff he]

/-- Equivalence of `IsWeaklyMeasurableParsevalContinuousFrame` under a `MeasurePreserving`
  `MeasurableEquiv`. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_comp_measurePreserving_iff {μ : Measure Ω} {ν
  : Measure Ω'}
    {τ : Ω → H} {e : Ω' ≃ᵐ Ω} (he : MeasurePreserving e ν μ) :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 ν (τ ∘ e)
      ↔ IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ := by
  simp_rw [isWeaklyMeasurableParsevalContinuousFrame_iff,
    isTightContinuousFrameWith_comp_measurePreserving_iff he]

end Symmetries

/-! ### Finite-Dimensional Measurability, Squared-Norm Integrability, and Synthesis -/

section FiniteDimensional

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

variable (𝕜) in
/-- In a finite-dimensional inner product space `H` over `𝕜`, weak measurability
`∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜` implies strong measurability of `τ : Ω → H`. -/
theorem stronglyMeasurable_of_measurable_inner {τ : Ω → H}
    (hmeas : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) : StronglyMeasurable τ := by
  let e := stdOrthonormalBasis 𝕜 H
  have hrepr : τ = fun α ↦ ∑ i, (star ⟪τ α, e i⟫_𝕜) • e i := by
    ext α; simpa only [RCLike.star_def, inner_conj_symm] using (e.sum_repr' (τ α)).symm
  rw [hrepr]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    ((continuous_star.measurable.comp (hmeas (e i))).stronglyMeasurable).smul_const (e i)

variable (𝕜) in
/-- In a finite-dimensional inner product space `H` over `𝕜`, weak measurability
`∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜` implies `AEStronglyMeasurable τ μ`. -/
theorem aestronglyMeasurable_of_measurable_inner (μ : Measure Ω) {τ : Ω → H}
    (hmeas : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) : AEStronglyMeasurable τ μ :=
  (stronglyMeasurable_of_measurable_inner 𝕜 hmeas).aestronglyMeasurable

variable (𝕜) in
/-- In a finite-dimensional inner product space `H` over `𝕜` equipped with its Borel σ-algebra,
weak measurability of inner products implies `Measurable τ`. -/
theorem measurable_of_measurable_inner [MeasurableSpace H] [BorelSpace H] {τ : Ω → H}
    (hmeas : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) : Measurable τ :=
  (stronglyMeasurable_of_measurable_inner 𝕜 hmeas).measurable

/-- In finite dimensions, any continuous Bessel family with bound `b` is strongly measurable. -/
theorem IsContinuousBesselWith.stronglyMeasurable {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) : StronglyMeasurable τ :=
  stronglyMeasurable_of_measurable_inner 𝕜 hb.measurable_inner

/-- In finite dimensions, any continuous Bessel family with bound `b` is `AEStronglyMeasurable`. -/
theorem IsContinuousBesselWith.aestronglyMeasurable {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) : AEStronglyMeasurable τ μ :=
  hb.stronglyMeasurable.aestronglyMeasurable

/-- In finite dimensions with `[BorelSpace H]`, any continuous Bessel family with bound `b` is
`Measurable`. -/
theorem IsContinuousBesselWith.measurable [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} {b : ℝ} {τ : Ω → H} (hb : IsContinuousBesselWith 𝕜 μ b τ) : Measurable τ :=
  hb.stronglyMeasurable.measurable

/-- In finite dimensions, any continuous Bessel family is `AEStronglyMeasurable`. -/
theorem IsContinuousBesselFamily.aestronglyMeasurable {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) : AEStronglyMeasurable τ μ :=
  (stronglyMeasurable_of_measurable_inner 𝕜 hb.measurable_inner).aestronglyMeasurable

/-- In finite dimensions, `α ↦ ‖τ α‖ ^ 2` is integrable for any continuous Bessel family with
bound `b`. -/
theorem IsContinuousBesselWith.integrable_norm_sq {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) : Integrable (fun α ↦ ‖τ α‖ ^ 2) μ := by
  let e := stdOrthonormalBasis 𝕜 H
  have hparseval : (fun α ↦ ‖τ α‖ ^ 2) = fun α ↦ ∑ i, ‖⟪τ α, e i⟫_𝕜‖ ^ 2 := by
    ext α; exact (e.sum_sq_norm_inner_left (τ α)).symm
  rw [hparseval]
  exact integrable_finsetSum Finset.univ fun i _ ↦ hb.integrable_norm_inner_sq (e i)

/-- In finite dimensions, `τ` belongs to `L²(Ω, μ; H)` for any continuous Bessel family with bound
`b`. -/
theorem IsContinuousBesselWith.memLp {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) : MemLp τ 2 μ :=
  (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mpr hb.integrable_norm_sq

/-- In finite dimensions, `∫ α, ‖τ α‖ ^ 2 ∂μ ≤ b * finrank 𝕜 H` for any continuous Bessel family
with bound `b`. -/
theorem IsContinuousBesselWith.integral_norm_sq_le {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) :
    ∫ α, ‖τ α‖ ^ 2 ∂μ ≤ b * (Module.finrank 𝕜 H : ℝ) := by
  let e := stdOrthonormalBasis 𝕜 H
  have hparseval : (fun α ↦ ‖τ α‖ ^ 2) = fun α ↦ ∑ i, ‖⟪τ α, e i⟫_𝕜‖ ^ 2 := by
    ext α; exact (e.sum_sq_norm_inner_left (τ α)).symm
  rw [hparseval, integral_finsetSum Finset.univ fun i _ ↦ hb.integrable_norm_inner_sq (e i)]
  calc ∑ i : Fin (Module.finrank 𝕜 H), ∫ α, ‖⟪τ α, e i⟫_𝕜‖ ^ 2 ∂μ
      ≤ ∑ i : Fin (Module.finrank 𝕜 H), b * ‖e i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hb.integral_norm_inner_sq_le (e i)
    _ = ∑ _i : Fin (Module.finrank 𝕜 H), b :=
        Finset.sum_congr rfl fun i _ ↦ by rw [e.orthonormal.1 i, one_pow, mul_one]
    _ = b * (Module.finrank 𝕜 H : ℝ) := by simp [mul_comm]

/-- In finite dimensions, `α ↦ ‖τ α‖ ^ 2` is integrable for any continuous Bessel family. -/
theorem IsContinuousBesselFamily.integrable_norm_sq {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) : Integrable (fun α ↦ ‖τ α‖ ^ 2) μ :=
  let ⟨_, h⟩ := hb; h.integrable_norm_sq

/-- If `τ` is a normalized continuous Bessel family with bound `b` in finite-dimensional `H`, then
`(Ω, μ)` is a finite measure space (`IsFiniteMeasure μ`). -/
theorem IsContinuousBesselWith.isFiniteMeasure {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hnorm : IsNormalizedFamily τ) : IsFiniteMeasure μ := by
  have hint1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := by
    simpa only [hnorm.norm_pow_eq_one 2] using hb.integrable_norm_sq
  exact (integrable_const_iff.mp hint1).resolve_left one_ne_zero

/-- If `τ` is a normalized continuous Bessel family with bound `b` in finite-dimensional `H`, then
`μ Set.univ < ⊤`. -/
theorem IsContinuousBesselWith.measure_univ_lt_top {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hnorm : IsNormalizedFamily τ) : μ Set.univ < ⊤ := by
  have := hb.isFiniteMeasure hnorm
  exact measure_lt_top μ Set.univ

/-- If `τ` is a normalized continuous Bessel family with bound `b` in finite-dimensional `H`, then
`μ.real Set.univ ≤ b * finrank 𝕜 H`. -/
theorem IsContinuousBesselWith.measureReal_univ_le {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hnorm : IsNormalizedFamily τ) :
    μ.real Set.univ ≤ b * (Module.finrank 𝕜 H : ℝ) := by
  simpa only [hnorm.norm_pow_eq_one 2, integral_const, smul_eq_mul, mul_one]
    using hb.integral_norm_sq_le

/-- If `τ` is a normalized continuous Bessel family with bound `b` in finite-dimensional `H`, then
`μ Set.univ ≤ ENNReal.ofReal (b * finrank 𝕜 H)`. -/
theorem IsContinuousBesselWith.measure_univ_le {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hnorm : IsNormalizedFamily τ) :
    μ Set.univ ≤ ENNReal.ofReal (b * (Module.finrank 𝕜 H : ℝ)) := by
  rw [← ENNReal.ofReal_toReal (hb.measure_univ_lt_top hnorm).ne]
  exact ENNReal.ofReal_le_ofReal (hb.measureReal_univ_le hnorm)

/-- If `τ` is a normalized continuous Bessel family in finite-dimensional `H`, then
`IsFiniteMeasure μ`. -/
theorem IsContinuousBesselFamily.isFiniteMeasure {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ) : IsFiniteMeasure μ :=
  let ⟨_, h⟩ := hb; h.isFiniteMeasure hnorm

/-- If `τ` is a normalized continuous Bessel family in finite-dimensional `H`, then
`μ Set.univ < ⊤`. -/
theorem IsContinuousBesselFamily.measure_univ_lt_top {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ) : μ Set.univ < ⊤ :=
  let ⟨_, h⟩ := hb; h.measure_univ_lt_top hnorm

/-- Synthesis Bochner integrability: in finite dimensions, for any continuous Bessel family `τ`
with bound `b` and any `g ∈ L²(Ω, μ; 𝕜)`, `α ↦ g α • τ α` is Bochner integrable. -/
theorem IsContinuousBesselWith.integrable_smul {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) {g : Ω → 𝕜} (hg : MemLp g 2 μ) :
    Integrable (fun α ↦ g α • τ α) μ := by
  have htau_norm : MemLp (fun α ↦ ‖τ α‖) 2 μ :=
    (memLp_two_iff_integrable_sq hb.aestronglyMeasurable.norm).mpr hb.integrable_norm_sq
  refine (hg.norm.integrable_mul htau_norm).mono'
    (hg.aestronglyMeasurable.smul hb.aestronglyMeasurable) ?_
  filter_upwards with α
  rw [norm_smul]
  exact le_rfl

/-- Synthesis Bochner integrability: in finite dimensions, for any continuous Bessel family `τ`
and any `g ∈ L²(Ω, μ; 𝕜)`, `α ↦ g α • τ α` is Bochner integrable. -/
theorem IsContinuousBesselFamily.integrable_smul {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) {g : Ω → 𝕜} (hg : MemLp g 2 μ) :
    Integrable (fun α ↦ g α • τ α) μ :=
  let ⟨_, h⟩ := hb; h.integrable_smul hg

/-- In finite dimensions, `α ↦ ⟪τ α, h⟫_𝕜 • τ α` is Bochner integrable for any continuous Bessel
family with bound `b`. -/
theorem IsContinuousBesselWith.integrable_inner_smul {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : Integrable (fun α ↦ ⟪τ α, h⟫_𝕜 • τ α) μ :=
  hb.integrable_smul (hb.memLp_inner h)

/-- In finite dimensions, `α ↦ ⟪h, τ α⟫_𝕜 • τ α` is Bochner integrable for any continuous Bessel
family with bound `b`. -/
theorem IsContinuousBesselWith.integrable_inner_symm_smul {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) : Integrable (fun α ↦ ⟪h, τ α⟫_𝕜 • τ α) μ :=
  hb.integrable_smul (hb.memLp_inner_symm h)

/-- In finite dimensions, `α ↦ ⟪τ α, h⟫_𝕜 • τ α` is Bochner integrable for any continuous Bessel
family. -/
theorem IsContinuousBesselFamily.integrable_inner_smul {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (h : H) : Integrable (fun α ↦ ⟪τ α, h⟫_𝕜 • τ α) μ :=
  hb.integrable_smul (hb.memLp_inner h)

/-- In finite dimensions, `α ↦ ⟪h, τ α⟫_𝕜 • τ α` is Bochner integrable for any continuous Bessel
family. -/
theorem IsContinuousBesselFamily.integrable_inner_symm_smul {μ : Measure Ω} {τ : Ω → H}
    (hb : IsContinuousBesselFamily 𝕜 μ τ) (h : H) : Integrable (fun α ↦ ⟪h, τ α⟫_𝕜 • τ α) μ :=
  hb.integrable_smul (hb.memLp_inner_symm h)

end FiniteDimensional

section MeasurePositivity

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] {μ : Measure Ω} {τ : Ω → H}

/-- A continuous frame on a nontrivial inner product space forces `μ ≠ 0`. -/
theorem IsWeaklyMeasurableContinuousFrame.measure_ne_zero [Nontrivial H] (hf
  : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    μ ≠ 0 := by
  obtain ⟨a, _, hf⟩ := hf
  obtain ⟨h, hh⟩ := exists_ne (0 : H)
  intro hμ0
  have hle := hf.le_integral_norm_inner_sq h
  rw [hμ0, integral_zero_measure] at hle
  exact (mul_pos hf.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hh))).not_ge hle

/-- A continuous frame on a nontrivial inner product space forces `0 < μ Set.univ`. -/
theorem IsWeaklyMeasurableContinuousFrame.measure_univ_pos [Nontrivial H] (hf
  : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    0 < μ Set.univ := Measure.measure_univ_pos.mpr hf.measure_ne_zero

/-- On a finite measure space, a continuous frame for a nontrivial inner product space forces
`0 < μ.real Set.univ`. -/
theorem IsWeaklyMeasurableContinuousFrame.measureReal_univ_pos [IsFiniteMeasure μ] [Nontrivial H]
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hf.measure_ne_zero) (measure_ne_top μ _)

/-- If `τ` is a continuous frame for `H` with `0 < finrank 𝕜 H`, then `μ ≠ 0`. -/
theorem IsWeaklyMeasurableContinuousFrame.measure_ne_zero_of_finrank_pos
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H) : μ ≠ 0 := by
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hd; exact hf.measure_ne_zero

/-- If `τ` is a continuous frame for `H` with `0 < finrank 𝕜 H`, then `0 < μ Set.univ`. -/
theorem IsWeaklyMeasurableContinuousFrame.measure_univ_pos_of_finrank_pos
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H) : 0 < μ Set.univ :=
  Measure.measure_univ_pos.mpr (hf.measure_ne_zero_of_finrank_pos hd)

/-- On a finite measure space, a continuous frame for `H` with `0 < finrank 𝕜 H` forces
`0 < μ.real Set.univ`. -/
theorem IsWeaklyMeasurableContinuousFrame.measureReal_univ_pos_of_finrank_pos
    [IsFiniteMeasure μ] (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hd
      : 0 < Module.finrank 𝕜 H) :
    0 < μ.real Set.univ := by
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hd; exact hf.measureReal_univ_pos

/-- If `τ` is a normalized continuous frame for finite-dimensional `H` with `0 < finrank 𝕜 H`,
then `0 < μ.real Set.univ` (since normalization and the Bessel bound force `IsFiniteMeasure μ`). -/
theorem IsWeaklyMeasurableContinuousFrame.measureReal_univ_pos_of_isNormalizedFamily
  [FiniteDimensional 𝕜 H]
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) : 0 < μ.real Set.univ := by
  have : IsFiniteMeasure μ := hf.isContinuousBesselFamily.isFiniteMeasure hnorm
  exact hf.measureReal_univ_pos_of_finrank_pos hd

end MeasurePositivity

/-! ### Counting-Measure Bridges to Discrete Finite Frames -/

section CountingMeasure

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Under counting measure on a finite type `ι` with measurable singletons,
`IsContinuousBesselWith` reduces to `0 < b` and the finite sum inequality
`∑ i, ‖⟪τ i, h⟫_𝕜‖ ^ 2 ≤ b * ‖h‖ ^ 2`. -/
theorem isContinuousBesselWith_count_iff {b : ℝ} {τ : ι → H} :
    IsContinuousBesselWith 𝕜 (Measure.count : Measure ι) b τ ↔
      0 < b ∧ ∀ h : H, ∑ i, ‖⟪τ i, h⟫_𝕜‖ ^ 2 ≤ b * ‖h‖ ^ 2 := by
  refine ⟨fun hb ↦ ⟨hb.pos, fun h ↦ ?_⟩, fun ⟨hb, hsum⟩ ↦
    isContinuousBesselWith_iff.mpr
      ⟨hb, fun _ ↦ measurable_of_countable _, fun _ ↦ Integrable.of_finite, fun h ↦ ?_⟩⟩
  · simpa only [integral_fintype Integrable.of_finite, Measure.real_def,
      Measure.count_singleton, ENNReal.toReal_one, one_smul] using hb.integral_norm_inner_sq_le h
  · simpa only [integral_fintype Integrable.of_finite, Measure.real_def,
      Measure.count_singleton, ENNReal.toReal_one, one_smul] using hsum h

/-- Under counting measure on a finite type `ι` with measurable singletons,
`IsContinuousFrameWith` coincides with `FiniteFrame.HasBounds`. -/
theorem isContinuousFrameWith_count_iff_hasBounds {a b : ℝ} {τ : ι → H} :
    IsContinuousFrameWith 𝕜 (Measure.count : Measure ι) a b τ ↔
      FiniteFrame.HasBounds 𝕜 a b τ := by
  rw [isContinuousFrameWith_iff_bessel, isContinuousBesselWith_count_iff,
    FiniteFrame.hasBounds_iff]
  refine ⟨fun ⟨ha, hab, ⟨_, hup⟩, hlow⟩ ↦ ⟨ha, hab, fun h ↦ ⟨?_, hup h⟩⟩,
    fun ⟨ha, hab, hlu⟩ ↦ ⟨ha, hab, ⟨ha.trans_le hab, fun h ↦ (hlu h).2⟩, fun h ↦ ?_⟩⟩
  · simpa only [integral_fintype Integrable.of_finite, Measure.real_def,
      Measure.count_singleton, ENNReal.toReal_one, one_smul] using hlow h
  · simpa only [integral_fintype Integrable.of_finite, Measure.real_def,
      Measure.count_singleton, ENNReal.toReal_one, one_smul] using (hlu h).1

/-- Under counting measure on a finite type `ι` with measurable singletons,
`IsWeaklyMeasurableContinuousFrame` coincides with `FiniteFrame.IsFrame`. -/
theorem isWeaklyMeasurableContinuousFrame_count_iff_isFrame {τ : ι → H} :
    IsWeaklyMeasurableContinuousFrame 𝕜 (Measure.count : Measure ι) τ
      ↔ FiniteFrame.IsFrame 𝕜 τ := by
  simp_rw [isWeaklyMeasurableContinuousFrame_iff, FiniteFrame.isFrame_iff,
    isContinuousFrameWith_count_iff_hasBounds]

/-- Under counting measure on a finite type `ι` with measurable singletons,
`IsTightContinuousFrameWith` coincides with `FiniteFrame.IsTight`. -/
theorem isTightContinuousFrameWith_count_iff_isTight {a : ℝ} {τ : ι → H} :
    IsTightContinuousFrameWith 𝕜 (Measure.count : Measure ι) a τ ↔
      FiniteFrame.IsTight 𝕜 a τ := by
  rw [isTightContinuousFrameWith_iff, isContinuousFrameWith_count_iff_hasBounds,
    FiniteFrame.isTight_iff_hasBounds_self]

/-- Under counting measure on a finite type `ι` with measurable singletons,
`IsWeaklyMeasurableParsevalContinuousFrame` coincides with `FiniteFrame.IsParseval`. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_count_iff_isParseval {τ : ι → H} :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 (Measure.count : Measure ι) τ ↔
      FiniteFrame.IsParseval 𝕜 τ := by
  rw [isWeaklyMeasurableParsevalContinuousFrame_iff, isTightContinuousFrameWith_count_iff_isTight,
    FiniteFrame.isParseval_iff_isTight_one]

end CountingMeasure

/-! ### Explicit Circle Tight Continuous Frame and Separation Witnesses in `ℝ²` -/

section Witnesses

attribute [local instance] Measure.Subtype.measureSpace

/-- The normalized circle continuous frame `α ↦ (cos α, sin α)` on `[0, 2π]` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def circleContinuousFrame (α : Set.Icc (0 : ℝ) (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos α.val, Real.sin α.val]

/-- Definitional equation for `InnerProductSpace.circleContinuousFrame`. -/
theorem circleContinuousFrame_def (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    circleContinuousFrame α = WithLp.toLp 2 ![Real.cos α.val, Real.sin α.val] := rfl

@[simp, grind =]
theorem circleContinuousFrame_apply (α : Set.Icc (0 : ℝ) (2 * Real.pi)) (i : Fin 2) :
    circleContinuousFrame α i = (![Real.cos α.val, Real.sin α.val] : Fin 2 → ℝ) i := rfl

private lemma inner_circleContinuousFrame (α : Set.Icc (0 : ℝ) (2 * Real.pi))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪circleContinuousFrame α, x⟫_ℝ = x 0 * Real.cos α.val + x 1 * Real.sin α.val := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [circleContinuousFrame_apply, mul_comm]

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma continuous_inner_circleContinuousFrame (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun α : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ ⟪circleContinuousFrame α, x⟫_ℝ := by
  simp_rw [inner_circleContinuousFrame]; fun_prop

/-- Every vector of `circleContinuousFrame` has unit Euclidean norm. -/
theorem isNormalizedFamily_circleContinuousFrame : IsNormalizedFamily circleContinuousFrame := by
  intro α
  have hsq : ‖circleContinuousFrame α‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]; simp [circleContinuousFrame_apply, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (circleContinuousFrame α)]

/-- Exact quadratic energy integral
`∫ α, ‖⟪circleContinuousFrame α, x⟫_ℝ‖ ^ 2 ∂volume = π * ‖x‖ ^ 2` on `[0, 2π]`. -/
theorem integral_norm_inner_circleContinuousFrame_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ α, ‖⟪circleContinuousFrame α, x⟫_ℝ‖ ^ 2
      ∂(volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi))) = Real.pi * ‖x‖ ^ 2 := by
  have hsub := integral_subtype (s := Set.Icc (0 : ℝ) (2 * Real.pi)) measurableSet_Icc
    (fun t : ℝ ↦ (x 0 * Real.cos t + x 1 * Real.sin t) ^ 2)
  have hlhs :
      (∫ α : Set.Icc (0 : ℝ) (2 * Real.pi), ‖⟪circleContinuousFrame α, x⟫_ℝ‖ ^ 2) =
      ∫ α : Set.Icc (0 : ℝ) (2 * Real.pi), (x 0 * Real.cos α.val + x 1 * Real.sin α.val) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs, inner_circleContinuousFrame]
  rw [hlhs, hsub, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hexp :
      (fun t : ℝ ↦ (x 0 * Real.cos t + x 1 * Real.sin t) ^ 2) =
      fun t : ℝ ↦
        (x 0 ^ 2 * Real.cos t ^ 2 + x 1 ^ 2 * Real.sin t ^ 2) +
          2 * x 0 * x 1 * (Real.sin t * Real.cos t) := by ext t; ring
  have hcos : IntervalIntegrable (fun t ↦ x 0 ^ 2 * Real.cos t ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hsin : IntervalIntegrable (fun t ↦ x 1 ^ 2 * Real.sin t ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hsc :
      IntervalIntegrable (fun t ↦ 2 * x 0 * x 1 * (Real.sin t * Real.cos t)) volume 0
        (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [hexp, intervalIntegral.integral_add (hcos.add hsin) hsc,
    intervalIntegral.integral_add hcos hsin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, zero_mul, sub_zero, zero_add, sub_self,
    zero_div]
  rw [norm_sq_fin_two]; ring

/-- `circleContinuousFrame` is a `π`-tight continuous frame on `([0, 2π], volume)` in `ℝ²`. -/
theorem isTightContinuousFrameWith_circleContinuousFrame :
    IsTightContinuousFrameWith ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      Real.pi circleContinuousFrame := by
  refine isTightContinuousFrameWith_iff_eq.mpr
    ⟨Real.pi_pos, fun x ↦ (continuous_inner_circleContinuousFrame x).measurable, fun x ↦ ?_,
      integral_norm_inner_circleContinuousFrame_sq⟩
  have : IsFiniteMeasure (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
    constructor
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact (((continuous_inner_circleContinuousFrame x).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- `circleContinuousFrame` is a tight continuous frame on `([0, 2π], volume)` in `ℝ²`. -/
theorem isWeaklyMeasurableTightContinuousFrame_circleContinuousFrame :
    IsWeaklyMeasurableTightContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      circleContinuousFrame :=
  isTightContinuousFrameWith_circleContinuousFrame.isWeaklyMeasurableTightContinuousFrame

/-- `circleContinuousFrame` is a continuous frame on `([0, 2π], volume)` in `ℝ²`. -/
theorem isWeaklyMeasurableContinuousFrame_circleContinuousFrame :
    IsWeaklyMeasurableContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      circleContinuousFrame :=
  isTightContinuousFrameWith_circleContinuousFrame.isWeaklyMeasurableContinuousFrame

/-- `circleContinuousFrame` is not a Parseval continuous frame (its tight constant is `π ≠ 1`). -/
theorem not_isParsevalContinuousFrame_circleContinuousFrame :
    ¬ IsWeaklyMeasurableParsevalContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      circleContinuousFrame := by
  intro hp
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heq := hp.integral_norm_inner_sq e₀
  have hn : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_fin_two]; simp [e₀]
  rw [integral_norm_inner_circleContinuousFrame_sq, hn, mul_one] at heq
  linarith [Real.two_le_pi]

/-- Rescaled circle family `α ↦ (1 / √π) • circleContinuousFrame α` on `[0, 2π]`. -/
@[expose]
def parsevalCircleContinuousFrame (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / √Real.pi) • circleContinuousFrame α

/-- Definitional equation for `InnerProductSpace.parsevalCircleContinuousFrame`. -/
theorem parsevalCircleContinuousFrame_def (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    parsevalCircleContinuousFrame α = (1 / √Real.pi) • circleContinuousFrame α := rfl

@[simp, grind =]
theorem parsevalCircleContinuousFrame_apply (α : Set.Icc (0 : ℝ) (2 * Real.pi)) (i : Fin 2) :
    parsevalCircleContinuousFrame α i = (1 / √Real.pi) * circleContinuousFrame α i := rfl

/-- `parsevalCircleContinuousFrame` is a Parseval continuous frame on `([0, 2π], volume)`. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_parsevalCircleContinuousFrame :
    IsWeaklyMeasurableParsevalContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      parsevalCircleContinuousFrame :=
  isTightContinuousFrameWith_circleContinuousFrame.inv_sqrt_smul_isParseval

/-- Anisotropic elliptic continuous frame `α ↦ (2 cos α, sin α)` on `[0, 2π]` in `ℝ²`, separating
`IsWeaklyMeasurableContinuousFrame` from `IsWeaklyMeasurableTightContinuousFrame`. -/
@[expose]
def ellipticContinuousFrame (α : Set.Icc (0 : ℝ) (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.cos α.val, Real.sin α.val]

/-- Definitional equation for `InnerProductSpace.ellipticContinuousFrame`. -/
theorem ellipticContinuousFrame_def (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    ellipticContinuousFrame α = WithLp.toLp 2 ![2 * Real.cos α.val, Real.sin α.val] := rfl

@[simp, grind =]
theorem ellipticContinuousFrame_apply (α : Set.Icc (0 : ℝ) (2 * Real.pi)) (i : Fin 2) :
    ellipticContinuousFrame α i = (![2 * Real.cos α.val, Real.sin α.val] : Fin 2 → ℝ) i := rfl

private lemma inner_ellipticContinuousFrame_eq (α : Set.Icc (0 : ℝ) (2 * Real.pi))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipticContinuousFrame α, x⟫_ℝ =
      ⟪circleContinuousFrame α, WithLp.toLp 2 ![2 * x 0, x 1]⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, inner_circleContinuousFrame, dotProduct,
    Fin.sum_univ_two]
  simp [ellipticContinuousFrame_apply]; ring

/-- Quadratic energy integral `∫ α, ‖⟪ellipticContinuousFrame α, x⟫_ℝ‖ ^ 2 ∂volume =
π * (4 * x 0 ^ 2 + x 1 ^ 2)` on `[0, 2π]`. -/
theorem integral_norm_inner_ellipticContinuousFrame_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ α, ‖⟪ellipticContinuousFrame α, x⟫_ℝ‖ ^ 2
      ∂(volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi))) =
      Real.pi * (4 * x 0 ^ 2 + x 1 ^ 2) := by
  let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * x 0, x 1]
  simp_rw [inner_ellipticContinuousFrame_eq]
  rw [integral_norm_inner_circleContinuousFrame_sq x', norm_sq_fin_two]; simp [x']; ring

/-- `ellipticContinuousFrame` is a continuous frame on `([0, 2π], volume)` with bounds
`(π, 4π)`. -/
theorem isContinuousFrameWith_ellipticContinuousFrame :
    IsContinuousFrameWith ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      Real.pi (4 * Real.pi) ellipticContinuousFrame := by
  have hc := isTightContinuousFrameWith_circleContinuousFrame
  refine isContinuousFrameWith_iff.mpr
    ⟨Real.pi_pos, by linarith [Real.pi_pos], fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp_rw [inner_ellipticContinuousFrame_eq]; exact hc.measurable_inner _
  · simp_rw [inner_ellipticContinuousFrame_eq]; exact hc.integrable_norm_inner_sq _
  · rw [integral_norm_inner_ellipticContinuousFrame_sq, norm_sq_fin_two]
    constructor <;> nlinarith [Real.pi_pos, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `ellipticContinuousFrame` is a continuous frame on `([0, 2π], volume)`. -/
theorem isWeaklyMeasurableContinuousFrame_ellipticContinuousFrame :
    IsWeaklyMeasurableContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      ellipticContinuousFrame :=
  isContinuousFrameWith_ellipticContinuousFrame.isWeaklyMeasurableContinuousFrame

/-- `ellipticContinuousFrame` is not a tight continuous frame on `([0, 2π], volume)`. -/
theorem not_isTightContinuousFrame_ellipticContinuousFrame :
    ¬ IsWeaklyMeasurableTightContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      ellipticContinuousFrame := by
  rintro ⟨a, ha⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 := ha.integral_norm_inner_sq e₀
  have h1 := ha.integral_norm_inner_sq e₁
  rw [integral_norm_inner_ellipticContinuousFrame_sq, norm_sq_fin_two] at h0 h1
  simp [e₀, e₁] at h0 h1
  linarith [Real.pi_pos]

/-- Constant rank-one normalized family `α ↦ (1, 0)` on `[0, 2π]` in `ℝ²`, separating
`IsContinuousBesselFamily` (even when normalized) from `IsWeaklyMeasurableContinuousFrame`. -/
@[expose]
def rankOneContinuousBessel : Set.Icc (0 : ℝ) (2 * Real.pi) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

/-- Definitional equation for `InnerProductSpace.rankOneContinuousBessel`. -/
theorem rankOneContinuousBessel_def (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    rankOneContinuousBessel α = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
theorem rankOneContinuousBessel_apply (α : Set.Icc (0 : ℝ) (2 * Real.pi)) (i : Fin 2) :
    rankOneContinuousBessel α i = (![1, 0] : Fin 2 → ℝ) i := rfl

/-- `rankOneContinuousBessel` is a normalized family. -/
theorem isNormalizedFamily_rankOneContinuousBessel :
    IsNormalizedFamily rankOneContinuousBessel := by
  intro α
  have hsq : ‖rankOneContinuousBessel α‖ ^ 2 = 1 := by rw [norm_sq_fin_two]; simp
  nlinarith [norm_nonneg (rankOneContinuousBessel α)]

/-- `rankOneContinuousBessel` is a continuous Bessel family on `([0, 2π], volume)` with bound
`2 * π`. -/
theorem isContinuousBesselWith_rankOneContinuousBessel :
    IsContinuousBesselWith ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      (2 * Real.pi) rankOneContinuousBessel := by
  have hmeas_univ :
      (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi))) Set.univ =
        ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc, sub_zero]
  have hfin : IsFiniteMeasure (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi))) :=
    ⟨hmeas_univ ▸ ENNReal.ofReal_lt_top⟩
  have hinner : ∀ (x : EuclideanSpace ℝ (Fin 2)) (α : Set.Icc (0 : ℝ) (2 * Real.pi)),
      ⟪rankOneContinuousBessel α, x⟫_ℝ = x 0 := fun x α ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
  refine isContinuousBesselWith_iff.mpr ⟨by positivity, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp_rw [hinner x]; exact measurable_const
  · simp_rw [hinner x]; exact integrable_const _
  · simp_rw [hinner x, Real.norm_eq_abs, sq_abs, integral_const, smul_eq_mul,
      Measure.real_def, hmeas_univ, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
    rw [norm_sq_fin_two]
    nlinarith [Real.pi_pos, sq_nonneg (x 1)]

/-- `rankOneContinuousBessel` is a continuous Bessel family on `([0, 2π], volume)`. -/
theorem isContinuousBesselFamily_rankOneContinuousBessel :
    IsContinuousBesselFamily ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      rankOneContinuousBessel :=
  isContinuousBesselWith_rankOneContinuousBessel.isContinuousBesselFamily

/-- `rankOneContinuousBessel` is not a continuous frame on `([0, 2π], volume)` in `ℝ²`. -/
theorem not_isContinuousFrame_rankOneContinuousBessel :
    ¬ IsWeaklyMeasurableContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
      rankOneContinuousBessel := by
  intro hf
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he0 : e₁ = 0 := hf.eq_zero_of_forall_inner_eq_zero fun α ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁]
  have h1 : e₁ 1 = 0 := by simp [he0]
  simp [e₁] at h1

end Witnesses

section FrameDefsBridge

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] {μ : Measure Ω}

/-- Equivalence between `IsContinuousBesselWith` and weak measurability plus
`IsContinuousBesselWithBound`. -/
theorem isContinuousBesselWith_iff_isContinuousBesselWithBound {b : ℝ} {τ : Ω → H} :
    IsContinuousBesselWith 𝕜 μ b τ ↔
      0 < b ∧ (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        IsContinuousBesselWithBound 𝕜 μ τ b :=
  ⟨fun ⟨hb, hm, hB⟩ ↦ ⟨hb, isWeaklyMeasurableInner_iff_inner_left.mp hm, hB⟩,
    fun ⟨hb, hm, hB⟩ ↦ ⟨hb, isWeaklyMeasurableInner_iff_inner_left.mpr hm, hB⟩⟩

/-- Projection from `IsContinuousBesselWith` to `IsContinuousBesselWithBound`. -/
theorem IsContinuousBesselWith.isContinuousBesselWithBound {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) : IsContinuousBesselWithBound 𝕜 μ τ b :=
  hb.2.2

/-- Projection from `IsContinuousBesselFamily` to `IsContinuousBessel`. -/
theorem IsContinuousBesselFamily.isContinuousBessel {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) : IsContinuousBessel 𝕜 μ τ :=
  let ⟨b, hb⟩ := hτ
  ⟨b, hb.isContinuousBesselWithBound⟩

/-- Equivalence between `IsContinuousFrameWith` and weak measurability plus
`IsContinuousFrameWithBounds`. -/
theorem isContinuousFrameWith_iff_isContinuousFrameWithBounds {a b : ℝ} {τ : Ω → H} :
    IsContinuousFrameWith 𝕜 μ a b τ ↔
      (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧
        IsContinuousFrameWithBounds 𝕜 μ τ a b :=
  ⟨fun ⟨hm, hF⟩ ↦ ⟨isWeaklyMeasurableInner_iff_inner_left.mp hm, hF⟩,
    fun ⟨hm, hF⟩ ↦ ⟨isWeaklyMeasurableInner_iff_inner_left.mpr hm, hF⟩⟩

/-- Projection from `IsContinuousFrameWith` to `IsContinuousFrameWithBounds`. -/
theorem IsContinuousFrameWith.isContinuousFrameWithBounds {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) : IsContinuousFrameWithBounds 𝕜 μ τ a b :=
  hf.2

/-- Projection from `IsWeaklyMeasurableContinuousFrame` to `IsContinuousFrame`. -/
theorem IsWeaklyMeasurableContinuousFrame.isContinuousFrame {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) : IsContinuousFrame 𝕜 μ τ :=
  let ⟨a, b, hab⟩ := hf
  ⟨a, b, hab.isContinuousFrameWithBounds⟩

/-- Equivalence between `IsWeaklyMeasurableContinuousFrame` and weak measurability plus
`IsContinuousFrame`. -/
theorem isWeaklyMeasurableContinuousFrame_iff_isContinuousFrame {τ : Ω → H} :
    IsWeaklyMeasurableContinuousFrame 𝕜 μ τ ↔
      (∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) ∧ IsContinuousFrame 𝕜 μ τ := by
  constructor
  · intro hf
    let ⟨a, b, hab⟩ := hf
    exact ⟨hab.measurable_inner, hf.isContinuousFrame⟩
  · rintro ⟨hmeas, a, b, hab⟩
    exact ⟨a, b, isContinuousFrameWith_iff_isContinuousFrameWithBounds.mpr ⟨hmeas, hab⟩⟩

/-- Projection from `IsWeaklyMeasurableTightContinuousFrame` to `IsTightContinuousFrame`. -/
theorem IsWeaklyMeasurableTightContinuousFrame.isTightContinuousFrame {τ : Ω → H}
    (ht : IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ) : IsTightContinuousFrame 𝕜 μ τ :=
  let ⟨a, ha⟩ := ht
  ⟨a, ha.isContinuousFrameWithBounds⟩

/-- Projection from `IsWeaklyMeasurableParsevalContinuousFrame` to `IsParsevalContinuousFrame`. -/
theorem IsWeaklyMeasurableParsevalContinuousFrame.isParsevalContinuousFrame {τ : Ω → H}
    (hp : IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ) : IsParsevalContinuousFrame 𝕜 μ τ :=
  hp.isContinuousFrameWithBounds

end FrameDefsBridge

end InnerProductSpace
