module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Continuous Frames and Continuous Fusion Frames: Definitions and Measurability

Foundational predicates, elementary stability, isometric invariance, discrete counting-measure
specialization, strong measurability calculus, separable Pettis reduction, and one-dimensional
fusion embeddings for continuous frames and continuous fusion frames over `RCLike` scalar fields
`𝕜` and arbitrary measure spaces `(Ω, μ)`.

## Main declarations

- Continuous frame predicates (`InnerProductSpace`): `WeaklyMeasurable`,
  `IsWeakContinuousBesselWithBound`, `IsWeakContinuousBessel`, `IsWeakContinuousFrameWithBounds`,
  `IsWeakContinuousFrame`, `IsTightWeakContinuousFrameWithBound`, `IsTightWeakContinuousFrame`,
  `IsParsevalWeakContinuousFrame`, `IsMuComplete`.
- Stability, isometric invariance & discrete specialization (`InnerProductSpace`):
  `IsWeakContinuousBesselWithBound.mono`, `IsWeakContinuousFrameWithBounds.mono`,
  `IsWeakContinuousFrameWithBounds.isMuComplete`, `weaklyMeasurable_map_linearIsometryEquiv_iff`,
  `isWeakContinuousBesselWithBound_map_linearIsometryEquiv_iff`,
  `isWeakContinuousFrameWithBounds_map_linearIsometryEquiv_iff`, `weaklyMeasurable_of_discrete`,
  `weaklyMeasurable_of_countable`, `weaklyMeasurable_of_top`,
  `isWeakContinuousBesselWithBound_count_iff`, `isWeakContinuousBessel_count_iff`,
  `isWeakContinuousFrameWithBounds_count_iff`, `isWeakContinuousFrame_count_iff`,
  `isTightWeakContinuousFrameWithBound_count_iff`, `isTightWeakContinuousFrame_count_iff`,
  `isParsevalWeakContinuousFrame_count_iff`, `isMuComplete_count_iff`,
  `isWeakContinuousBesselWithBound_top_count_iff`, `isWeakContinuousBessel_top_count_iff`,
  `isWeakContinuousFrameWithBounds_top_count_iff`, `isWeakContinuousFrame_top_count_iff`,
  `isTightWeakContinuousFrameWithBound_top_count_iff`, `isTightWeakContinuousFrame_top_count_iff`,
  `isParsevalWeakContinuousFrame_top_count_iff`, `isMuComplete_top_count_iff`.
- Continuous fusion frame predicates (`InnerProductSpace`): `StronglyMeasurableSubspace`,
  `IsContinuousFusionBesselWithBound`, `IsContinuousFusionBessel`,
  `IsContinuousFusionFrameWithBounds`, `IsContinuousFusionFrame`,
  `IsTightContinuousFusionFrameWithBound`, `IsTightContinuousFusionFrame`,
  `IsParsevalContinuousFusionFrame`, `IsFusionMuComplete`,
  `IsContinuousFusionFrameWithBounds.isFusionMuComplete`.
- Strong measurability calculus, Pettis reduction & 1D fusion embedding (`InnerProductSpace`):
  `StronglyMeasurable.weaklyMeasurable`,
  `Orthonormal.countable_of_separableSpace`,
  `stronglyMeasurable_iff_weaklyMeasurable_of_separableSpace`, `spanSingletonClosed`,
  `stronglyMeasurableSubspace_spanSingletonClosed`,
  `isContinuousFusionBesselWithBound_spanSingletonClosed_iff`,
  `isContinuousFusionFrameWithBounds_spanSingletonClosed_iff`.

## References

* Fakhr-dine Nhari, Mohamed Rossafi, *Continuous relay fusion frame in Hilbert spaces*,
  arXiv:2212.14708 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace InnerProductSpace

/-! ### Weak measurability, continuous Bessel families, and continuous frames -/

section ContinuousFrameDefs

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]
variable {F G : Ω → H} {μ : Measure Ω} {A B A' B' : ℝ}

variable (𝕜) in
/-- `F : Ω → H` is weakly measurable over `𝕜` if `ω ↦ ⟪F ω, f⟫_𝕜` is measurable for all `f`. -/
def WeaklyMeasurable (F : Ω → H) : Prop := ∀ f : H, Measurable (fun ω ↦ ⟪F ω, f⟫_𝕜)

variable (𝕜) in
theorem weaklyMeasurable_def (F : Ω → H) :
    WeaklyMeasurable 𝕜 F = ∀ f : H, Measurable (fun ω ↦ ⟪F ω, f⟫_𝕜) := by rfl

theorem weaklyMeasurable_iff :
    WeaklyMeasurable 𝕜 F ↔ ∀ f : H, Measurable (fun ω ↦ ⟪F ω, f⟫_𝕜) := by rfl

theorem WeaklyMeasurable.measurable (hF : WeaklyMeasurable 𝕜 F) (f : H) :
    Measurable (fun ω ↦ ⟪F ω, f⟫_𝕜) := hF f

theorem WeaklyMeasurable.aemeasurable (hF : WeaklyMeasurable 𝕜 F) (μ : Measure Ω) (f : H) :
    AEMeasurable (fun ω ↦ ⟪F ω, f⟫_𝕜) μ := (hF f).aemeasurable

theorem WeaklyMeasurable.aestronglyMeasurable (hF : WeaklyMeasurable 𝕜 F) (μ : Measure Ω)
    (f : H) : AEStronglyMeasurable (fun ω ↦ ⟪F ω, f⟫_𝕜) μ :=
  (hF f).stronglyMeasurable.aestronglyMeasurable

/-- Measurability of `ω ↦ ⟪f, F ω⟫_𝕜` for weakly measurable `F`. -/
theorem WeaklyMeasurable.measurable_inner_right (hF : WeaklyMeasurable 𝕜 F) (f : H) :
    Measurable (fun ω ↦ ⟪f, F ω⟫_𝕜) := by
  have heq : (fun ω ↦ ⟪f, F ω⟫_𝕜) = fun ω ↦ starRingEnd 𝕜 ⟪F ω, f⟫_𝕜 := by
    ext ω; exact (inner_conj_symm (𝕜 := 𝕜) f (F ω)).symm
  rw [heq]; exact RCLike.continuous_conj.measurable.comp (hF f)

/-- Equivalence between left and right inner-product weak measurability. -/
theorem weaklyMeasurable_iff_inner_right :
    WeaklyMeasurable 𝕜 F ↔ ∀ f : H, Measurable (fun ω ↦ ⟪f, F ω⟫_𝕜) := by
  refine ⟨fun hF f ↦ hF.measurable_inner_right f, fun hF f ↦ ?_⟩
  have heq : (fun ω ↦ ⟪F ω, f⟫_𝕜) = fun ω ↦ starRingEnd 𝕜 ⟪f, F ω⟫_𝕜 := by
    ext ω; exact (inner_conj_symm (𝕜 := 𝕜) (F ω) f).symm
  rw [heq]; exact RCLike.continuous_conj.measurable.comp (hF f)

theorem WeaklyMeasurable.measurable_norm_inner (hF : WeaklyMeasurable 𝕜 F) (f : H) :
    Measurable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖) := continuous_norm.measurable.comp (hF f)

theorem WeaklyMeasurable.measurable_norm_inner_sq (hF : WeaklyMeasurable 𝕜 F) (f : H) :
    Measurable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) := (hF.measurable_norm_inner f).pow_const 2

theorem WeaklyMeasurable.aestronglyMeasurable_norm_inner_sq (hF : WeaklyMeasurable 𝕜 F)
    (μ : Measure Ω) (f : H) : AEStronglyMeasurable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ :=
  (hF.measurable_norm_inner_sq f).stronglyMeasurable.aestronglyMeasurable

theorem weaklyMeasurable_const (v : H) : WeaklyMeasurable 𝕜 (fun _ : Ω ↦ v) :=
  fun _ ↦ measurable_const

theorem weaklyMeasurable_zero : WeaklyMeasurable 𝕜 (0 : Ω → H) := weaklyMeasurable_const 0

theorem WeaklyMeasurable.add (hF : WeaklyMeasurable 𝕜 F) (hG : WeaklyMeasurable 𝕜 G) :
    WeaklyMeasurable 𝕜 (F + G) := fun f ↦ by
  simp_rw [Pi.add_apply, inner_add_left]; exact (hF f).add (hG f)

theorem WeaklyMeasurable.smul {φ : Ω → 𝕜} (hφ : Measurable φ) (hF : WeaklyMeasurable 𝕜 F) :
    WeaklyMeasurable 𝕜 (fun ω ↦ φ ω • F ω) := fun f ↦ by
  simp_rw [inner_smul_left]; exact (continuous_star.measurable.comp hφ).mul (hF f)

variable (𝕜) in
/-- `F : Ω → H` is a continuous `B`-Bessel family w.r.t. `μ` if weakly measurable, `0 ≤ B`,
and `ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2` is `μ`-integrable with integral at most `B * ‖f‖ ^ 2`. -/
def IsWeakContinuousBesselWithBound (F : Ω → H) (μ : Measure Ω) (B : ℝ) : Prop :=
  WeaklyMeasurable 𝕜 F ∧ 0 ≤ B ∧ ∀ f : H,
    Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ ∧ (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2

variable (𝕜) in
theorem isWeakContinuousBesselWithBound_def (F : Ω → H) (μ : Measure Ω) (B : ℝ) :
    IsWeakContinuousBesselWithBound 𝕜 F μ B = (WeaklyMeasurable 𝕜 F ∧ 0 ≤ B ∧ ∀ f : H,
      Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ ∧
        (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2) := by rfl

theorem isWeakContinuousBesselWithBound_iff :
    IsWeakContinuousBesselWithBound 𝕜 F μ B ↔ WeaklyMeasurable 𝕜 F ∧ 0 ≤ B ∧ ∀ f : H,
      Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ ∧
        (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := by rfl

theorem IsWeakContinuousBesselWithBound.weaklyMeasurable
    (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B) :
    WeaklyMeasurable 𝕜 F := hF.1

theorem IsWeakContinuousBesselWithBound.measurable (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B)
    (f : H) : Measurable (fun ω ↦ ⟪F ω, f⟫_𝕜) := hF.weaklyMeasurable.measurable f

theorem IsWeakContinuousBesselWithBound.aemeasurable (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B)
    (f : H) : AEMeasurable (fun ω ↦ ⟪F ω, f⟫_𝕜) μ := hF.weaklyMeasurable.aemeasurable μ f

theorem IsWeakContinuousBesselWithBound.nonneg (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B) :
    0 ≤ B := hF.2.1

theorem IsWeakContinuousBesselWithBound.integrable (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B)
    (f : H) : Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ := (hF.2.2 f).1

theorem IsWeakContinuousBesselWithBound.integral_le (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B)
    (f : H) : (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := (hF.2.2 f).2

/-- Membership of `ω ↦ ⟪F ω, f⟫_𝕜` in `L²(μ; 𝕜)` for a continuous `B`-Bessel family. -/
theorem IsWeakContinuousBesselWithBound.memLp (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B)
    (f : H) :
    MemLp (fun ω ↦ ⟪F ω, f⟫_𝕜) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (hF.weaklyMeasurable.aestronglyMeasurable μ f)).mpr
    (hF.integrable f)

/-- Extended Lebesgue integral bound for a continuous `B`-Bessel family. -/
theorem IsWeakContinuousBesselWithBound.lintegral_le (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B)
    (f : H) : (∫⁻ ω, ENNReal.ofReal (‖⟪F ω, f⟫_𝕜‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (B * ‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hF.integrable f)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hF.integral_le f)

/-- Extended `[0, ∞]` Lebesgue-integral characterization of `IsWeakContinuousBesselWithBound`. -/
theorem isWeakContinuousBesselWithBound_iff_lintegral :
    IsWeakContinuousBesselWithBound 𝕜 F μ B ↔
      WeaklyMeasurable 𝕜 F ∧ 0 ≤ B ∧ ∀ f : H,
        (∫⁻ ω, ENNReal.ofReal (‖⟪F ω, f⟫_𝕜‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (B * ‖f‖ ^ 2) := by
  refine ⟨fun hF ↦ ⟨hF.weaklyMeasurable, hF.nonneg, hF.lintegral_le⟩,
    fun ⟨hw, hB, hlin⟩ ↦ ⟨hw, hB, fun f ↦ ?_⟩⟩
  have hfin : (∫⁻ ω, ‖‖⟪F ω, f⟫_𝕜‖ ^ 2‖ₑ ∂μ) < ⊤ := by
    have heq : (fun ω ↦ ‖‖⟪F ω, f⟫_𝕜‖ ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal (‖⟪F ω, f⟫_𝕜‖ ^ 2) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]; exact (hlin f).trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ :=
    ⟨hw.aestronglyMeasurable_norm_inner_sq μ f, hfin⟩
  have hle := hlin f
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hle
  exact ⟨hint, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (sq_nonneg ‖f‖)) |>.mp hle⟩

/-- Monotonicity of the continuous Bessel bound `B`. -/
theorem IsWeakContinuousBesselWithBound.mono (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B)
    (hBB' : B ≤ B') : IsWeakContinuousBesselWithBound 𝕜 F μ B' :=
  ⟨hF.weaklyMeasurable, hF.nonneg.trans hBB', fun f ↦
    ⟨hF.integrable f,
      (hF.integral_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

variable (𝕜) in
/-- `F : Ω → H` is a continuous Bessel family w.r.t. `μ` if `B`-Bessel for some `B ≥ 0`. -/
def IsWeakContinuousBessel (F : Ω → H) (μ : Measure Ω) : Prop :=
  ∃ B, IsWeakContinuousBesselWithBound 𝕜 F μ B

variable (𝕜) in
theorem isWeakContinuousBessel_def (F : Ω → H) (μ : Measure Ω) :
    IsWeakContinuousBessel 𝕜 F μ = ∃ B, IsWeakContinuousBesselWithBound 𝕜 F μ B := by rfl

theorem isWeakContinuousBessel_iff :
    IsWeakContinuousBessel 𝕜 F μ ↔ ∃ B, IsWeakContinuousBesselWithBound 𝕜 F μ B := by rfl

theorem IsWeakContinuousBesselWithBound.isWeakContinuousBessel
    (hF : IsWeakContinuousBesselWithBound 𝕜 F μ B) :
    IsWeakContinuousBessel 𝕜 F μ := ⟨B, hF⟩

theorem IsWeakContinuousBessel.weaklyMeasurable (hF : IsWeakContinuousBessel 𝕜 F μ) :
    WeaklyMeasurable 𝕜 F := let ⟨_, h⟩ := hF; h.weaklyMeasurable

theorem IsWeakContinuousBessel.integrable (hF : IsWeakContinuousBessel 𝕜 F μ) (f : H) :
    Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ := let ⟨_, h⟩ := hF; h.integrable f

theorem IsWeakContinuousBessel.memLp (hF : IsWeakContinuousBessel 𝕜 F μ) (f : H) :
    MemLp (fun ω ↦ ⟪F ω, f⟫_𝕜) 2 μ := let ⟨_, h⟩ := hF; h.memLp f

variable (𝕜) in
/-- `F : Ω → H` is a continuous `(A, B)`-frame w.r.t. `μ` if weakly measurable, `0 < A ≤ B`,
and `A * ‖f‖ ^ 2 ≤ ∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2` for all `f : H`. -/
def IsWeakContinuousFrameWithBounds (F : Ω → H) (μ : Measure Ω) (A B : ℝ) : Prop :=
  WeaklyMeasurable 𝕜 F ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ ∧
      A * ‖f‖ ^ 2 ≤ (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ∧
      (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2

variable (𝕜) in
theorem isWeakContinuousFrameWithBounds_def (F : Ω → H) (μ : Measure Ω) (A B : ℝ) :
    IsWeakContinuousFrameWithBounds 𝕜 F μ A B = (WeaklyMeasurable 𝕜 F ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
      Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ ∧
        A * ‖f‖ ^ 2 ≤ (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ∧
        (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2) := by rfl

theorem isWeakContinuousFrameWithBounds_iff :
    IsWeakContinuousFrameWithBounds 𝕜 F μ A B ↔
      WeaklyMeasurable 𝕜 F ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ ∧
          A * ‖f‖ ^ 2 ≤ (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ∧
          (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := by rfl

theorem IsWeakContinuousFrameWithBounds.weaklyMeasurable
    (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) : WeaklyMeasurable 𝕜 F := hF.1

theorem IsWeakContinuousFrameWithBounds.measurable (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B)
    (f : H) : Measurable (fun ω ↦ ⟪F ω, f⟫_𝕜) := hF.weaklyMeasurable.measurable f

theorem IsWeakContinuousFrameWithBounds.aemeasurable
    (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B)
    (f : H) : AEMeasurable (fun ω ↦ ⟪F ω, f⟫_𝕜) μ := hF.weaklyMeasurable.aemeasurable μ f

theorem IsWeakContinuousFrameWithBounds.lower_pos (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) :
    0 < A := hF.2.1

theorem IsWeakContinuousFrameWithBounds.le (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) :
    A ≤ B := hF.2.2.1

theorem IsWeakContinuousFrameWithBounds.upper_pos (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) :
    0 < B := hF.lower_pos.trans_le hF.le

theorem IsWeakContinuousFrameWithBounds.integrable (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B)
    (f : H) : Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ := (hF.2.2.2 f).1

theorem IsWeakContinuousFrameWithBounds.lower_le (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B)
    (f : H) : A * ‖f‖ ^ 2 ≤ ∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ := (hF.2.2.2 f).2.1

theorem IsWeakContinuousFrameWithBounds.le_upper (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B)
    (f : H) : (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := (hF.2.2.2 f).2.2

theorem IsWeakContinuousFrameWithBounds.memLp (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B)
    (f : H) :
    MemLp (fun ω ↦ ⟪F ω, f⟫_𝕜) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (hF.weaklyMeasurable.aestronglyMeasurable μ f)).mpr
    (hF.integrable f)

/-- Every continuous `(A, B)`-frame is a continuous `B`-Bessel family. -/
theorem IsWeakContinuousFrameWithBounds.isWeakContinuousBesselWithBound
    (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) : IsWeakContinuousBesselWithBound 𝕜 F μ B :=
  ⟨hF.weaklyMeasurable, hF.upper_pos.le, fun f ↦ ⟨hF.integrable f, hF.le_upper f⟩⟩

theorem IsWeakContinuousFrameWithBounds.isWeakContinuousBessel
    (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) : IsWeakContinuousBessel 𝕜 F μ :=
  hF.isWeakContinuousBesselWithBound.isWeakContinuousBessel

/-- Widening the bounds of a continuous `(A, B)`-frame to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsWeakContinuousFrameWithBounds.mono (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B)
    (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    IsWeakContinuousFrameWithBounds 𝕜 F μ A' B' :=
  ⟨hF.weaklyMeasurable, hA', hAA'.trans (hF.le.trans hBB'), fun f ↦
    ⟨hF.integrable f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖f‖)).trans (hF.lower_le f),
      (hF.le_upper f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- Extended `[0, ∞]` Lebesgue-integral characterization of `IsWeakContinuousFrameWithBounds`. -/
theorem isWeakContinuousFrameWithBounds_iff_lintegral :
    IsWeakContinuousFrameWithBounds 𝕜 F μ A B ↔
      WeaklyMeasurable 𝕜 F ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
        ENNReal.ofReal (A * ‖f‖ ^ 2) ≤ (∫⁻ ω, ENNReal.ofReal (‖⟪F ω, f⟫_𝕜‖ ^ 2) ∂μ) ∧
        (∫⁻ ω, ENNReal.ofReal (‖⟪F ω, f⟫_𝕜‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (B * ‖f‖ ^ 2) := by
  refine ⟨fun hF ↦ ⟨hF.weaklyMeasurable, hF.lower_pos, hF.le, fun f ↦ ?_⟩,
    fun ⟨hw, hA, hAB, hlin⟩ ↦ ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (hF.integrable f)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ⟨ENNReal.ofReal_le_ofReal (hF.lower_le f), ENNReal.ofReal_le_ofReal (hF.le_upper f)⟩
  · have hB : IsWeakContinuousBesselWithBound 𝕜 F μ B :=
      isWeakContinuousBesselWithBound_iff_lintegral.mpr
        ⟨hw, (hA.trans_le hAB).le, fun f ↦ (hlin f).2⟩
    refine ⟨hw, hA, hAB, fun f ↦ ⟨hB.integrable f, ?_, hB.integral_le f⟩⟩
    have hlow := (hlin f).1
    rw [← ofReal_integral_eq_lintegral_ofReal (hB.integrable f)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlow
    exact ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) |>.mp hlow

variable (𝕜) in
/-- `F : Ω → H` is a continuous frame w.r.t. `μ` if `(A, B)`-frame for some `0 < A ≤ B`. -/
def IsWeakContinuousFrame (F : Ω → H) (μ : Measure Ω) : Prop :=
  ∃ A B, IsWeakContinuousFrameWithBounds 𝕜 F μ A B

variable (𝕜) in
theorem isWeakContinuousFrame_def (F : Ω → H) (μ : Measure Ω) :
    IsWeakContinuousFrame 𝕜 F μ = ∃ A B, IsWeakContinuousFrameWithBounds 𝕜 F μ A B := by rfl

theorem isWeakContinuousFrame_iff :
    IsWeakContinuousFrame 𝕜 F μ ↔ ∃ A B, IsWeakContinuousFrameWithBounds 𝕜 F μ A B := by rfl

theorem IsWeakContinuousFrameWithBounds.isWeakContinuousFrame
    (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) : IsWeakContinuousFrame 𝕜 F μ := ⟨A, B, hF⟩

theorem IsWeakContinuousFrame.weaklyMeasurable (hF : IsWeakContinuousFrame 𝕜 F μ) :
    WeaklyMeasurable 𝕜 F := let ⟨_, _, h⟩ := hF; h.weaklyMeasurable

theorem IsWeakContinuousFrame.isWeakContinuousBessel (hF : IsWeakContinuousFrame 𝕜 F μ) :
    IsWeakContinuousBessel 𝕜 F μ := let ⟨_, _, h⟩ := hF; h.isWeakContinuousBessel

variable (𝕜) in
/-- An `A`-tight continuous frame is a continuous `(A, A)`-frame. -/
def IsTightWeakContinuousFrameWithBound (F : Ω → H) (μ : Measure Ω) (A : ℝ) : Prop :=
  IsWeakContinuousFrameWithBounds 𝕜 F μ A A

variable (𝕜) in
theorem isTightWeakContinuousFrameWithBound_def (F : Ω → H) (μ : Measure Ω) (A : ℝ) :
    IsTightWeakContinuousFrameWithBound 𝕜 F μ A =
      IsWeakContinuousFrameWithBounds 𝕜 F μ A A := by rfl

theorem isTightWeakContinuousFrameWithBound_iff :
    IsTightWeakContinuousFrameWithBound 𝕜 F μ A ↔
      IsWeakContinuousFrameWithBounds 𝕜 F μ A A := by rfl

/-- Exact integral-equality characterization of an `A`-tight continuous frame. -/
theorem isTightWeakContinuousFrameWithBound_iff_integral_eq :
    IsTightWeakContinuousFrameWithBound 𝕜 F μ A ↔
      WeaklyMeasurable 𝕜 F ∧ 0 < A ∧ ∀ f : H,
        Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ ∧
          (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) = A * ‖f‖ ^ 2 := by
  simp only [isTightWeakContinuousFrameWithBound_iff, isWeakContinuousFrameWithBounds_iff]
  refine ⟨fun ⟨hw, hA, _, hf⟩ ↦ ⟨hw, hA, fun f ↦ ⟨(hf f).1, le_antisymm (hf f).2.2 (hf f).2.1⟩⟩,
    fun ⟨hw, hA, hf⟩ ↦ ⟨hw, hA, le_rfl, fun f ↦ ⟨(hf f).1, (hf f).2.ge, (hf f).2.le⟩⟩⟩

theorem IsTightWeakContinuousFrameWithBound.pos (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) :
    0 < A := IsWeakContinuousFrameWithBounds.lower_pos hF

theorem IsTightWeakContinuousFrameWithBound.weaklyMeasurable
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) : WeaklyMeasurable 𝕜 F :=
  IsWeakContinuousFrameWithBounds.weaklyMeasurable hF

theorem IsTightWeakContinuousFrameWithBound.integrable
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) (f : H) :
    Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ := IsWeakContinuousFrameWithBounds.integrable hF f

theorem IsTightWeakContinuousFrameWithBound.memLp
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) (f : H) : MemLp (fun ω ↦ ⟪F ω, f⟫_𝕜) 2 μ :=
  IsWeakContinuousFrameWithBounds.memLp hF f

theorem IsTightWeakContinuousFrameWithBound.integral_eq
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) (f : H) :
    (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) = A * ‖f‖ ^ 2 :=
  (isTightWeakContinuousFrameWithBound_iff_integral_eq.mp hF).2.2 f |>.2

theorem IsTightWeakContinuousFrameWithBound.isWeakContinuousBesselWithBound
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) : IsWeakContinuousBesselWithBound 𝕜 F μ A :=
  IsWeakContinuousFrameWithBounds.isWeakContinuousBesselWithBound hF

theorem IsTightWeakContinuousFrameWithBound.isWeakContinuousFrame
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) : IsWeakContinuousFrame 𝕜 F μ :=
  IsWeakContinuousFrameWithBounds.isWeakContinuousFrame hF

variable (𝕜) in
/-- `F : Ω → H` is a tight continuous frame if `A`-tight for some `A > 0`. -/
def IsTightWeakContinuousFrame (F : Ω → H) (μ : Measure Ω) : Prop :=
  ∃ A, IsTightWeakContinuousFrameWithBound 𝕜 F μ A

variable (𝕜) in
theorem isTightWeakContinuousFrame_def (F : Ω → H) (μ : Measure Ω) :
    IsTightWeakContinuousFrame 𝕜 F μ = ∃ A, IsTightWeakContinuousFrameWithBound 𝕜 F μ A := by rfl

theorem isTightWeakContinuousFrame_iff :
    IsTightWeakContinuousFrame 𝕜 F μ ↔ ∃ A, IsTightWeakContinuousFrameWithBound 𝕜 F μ A := by rfl

theorem IsTightWeakContinuousFrameWithBound.isTightWeakContinuousFrame
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) : IsTightWeakContinuousFrame 𝕜 F μ := ⟨A, hF⟩

theorem IsTightWeakContinuousFrame.isWeakContinuousFrame (hF : IsTightWeakContinuousFrame 𝕜 F μ) :
    IsWeakContinuousFrame 𝕜 F μ :=
  let ⟨_, h⟩ := hF; IsWeakContinuousFrameWithBounds.isWeakContinuousFrame h

theorem IsTightWeakContinuousFrame.isWeakContinuousBessel (hF : IsTightWeakContinuousFrame 𝕜 F μ) :
    IsWeakContinuousBessel 𝕜 F μ := hF.isWeakContinuousFrame.isWeakContinuousBessel

variable (𝕜) in
/-- A Parseval continuous frame is a `1`-tight continuous frame. -/
def IsParsevalWeakContinuousFrame (F : Ω → H) (μ : Measure Ω) : Prop :=
  IsWeakContinuousFrameWithBounds 𝕜 F μ 1 1

variable (𝕜) in
theorem isParsevalWeakContinuousFrame_def (F : Ω → H) (μ : Measure Ω) :
    IsParsevalWeakContinuousFrame 𝕜 F μ = IsWeakContinuousFrameWithBounds 𝕜 F μ 1 1 := by rfl

theorem isParsevalWeakContinuousFrame_iff :
    IsParsevalWeakContinuousFrame 𝕜 F μ ↔ IsWeakContinuousFrameWithBounds 𝕜 F μ 1 1 := by rfl

theorem IsParsevalWeakContinuousFrame.integral_eq
    (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) (f : H) :
    (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simpa using IsTightWeakContinuousFrameWithBound.integral_eq hF f

theorem IsParsevalWeakContinuousFrame.weaklyMeasurable (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) :
    WeaklyMeasurable 𝕜 F := IsWeakContinuousFrameWithBounds.weaklyMeasurable hF

theorem IsParsevalWeakContinuousFrame.integrable
    (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) (f : H) :
    Integrable (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) μ := IsWeakContinuousFrameWithBounds.integrable hF f

theorem IsParsevalWeakContinuousFrame.memLp (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) (f : H) :
    MemLp (fun ω ↦ ⟪F ω, f⟫_𝕜) 2 μ := IsWeakContinuousFrameWithBounds.memLp hF f

theorem IsParsevalWeakContinuousFrame.isTightWeakContinuousFrameWithBound
    (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) : IsTightWeakContinuousFrameWithBound 𝕜 F μ 1 := hF

theorem IsParsevalWeakContinuousFrame.isTightWeakContinuousFrame
    (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) :
    IsTightWeakContinuousFrame 𝕜 F μ := ⟨1, hF⟩

theorem IsParsevalWeakContinuousFrame.isWeakContinuousBesselWithBound
    (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) : IsWeakContinuousBesselWithBound 𝕜 F μ 1 :=
  IsWeakContinuousFrameWithBounds.isWeakContinuousBesselWithBound hF

theorem IsParsevalWeakContinuousFrame.isWeakContinuousFrame
    (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) :
    IsWeakContinuousFrame 𝕜 F μ := IsWeakContinuousFrameWithBounds.isWeakContinuousFrame hF

variable (𝕜) in
/-- `F : Ω → H` is `μ`-complete if `⟪F ω, f⟫_𝕜 = 0` for `μ`-a.e. `ω` forces `f = 0`. -/
def IsMuComplete (F : Ω → H) (μ : Measure Ω) : Prop :=
  ∀ f : H, (∀ᵐ ω ∂μ, ⟪F ω, f⟫_𝕜 = 0) → f = 0

variable (𝕜) in
theorem isMuComplete_def (F : Ω → H) (μ : Measure Ω) :
    IsMuComplete 𝕜 F μ = ∀ f : H, (∀ᵐ ω ∂μ, ⟪F ω, f⟫_𝕜 = 0) → f = 0 := by rfl

theorem isMuComplete_iff :
    IsMuComplete 𝕜 F μ ↔ ∀ f : H, (∀ᵐ ω ∂μ, ⟪F ω, f⟫_𝕜 = 0) → f = 0 := by rfl

/-- Characterization of `μ`-completeness via the `μ`-a.e. orthogonal kernel `{0}`. -/
theorem isMuComplete_iff_setOf_eq_singleton :
    IsMuComplete 𝕜 F μ ↔ {f : H | ∀ᵐ ω ∂μ, ⟪F ω, f⟫_𝕜 = 0} = {0} := by
  simp only [isMuComplete_iff, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h f ↦ ⟨h f, fun hf ↦ ?_⟩, fun h f hf ↦ (h f).mp hf⟩
  rw [hf]; exact ae_of_all μ fun _ ↦ inner_zero_right _

/-- Every continuous `(A, B)`-frame is `μ`-complete. -/
theorem IsWeakContinuousFrameWithBounds.isMuComplete
    (hF : IsWeakContinuousFrameWithBounds 𝕜 F μ A B) :
    IsMuComplete 𝕜 F μ := by
  intro f hf
  have hzero : (∫ ω, ‖⟪F ω, f⟫_𝕜‖ ^ 2 ∂μ) = 0 := by
    have hae : (fun ω ↦ ‖⟪F ω, f⟫_𝕜‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hf.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae, integral_zero]
  have hle := hF.lower_le f
  rw [hzero] at hle
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hF.lower_pos) (sq_nonneg _)))

theorem IsWeakContinuousFrame.isMuComplete
    (hF : IsWeakContinuousFrame 𝕜 F μ) : IsMuComplete 𝕜 F μ :=
  let ⟨_, _, h⟩ := hF; h.isMuComplete

theorem IsTightWeakContinuousFrameWithBound.isMuComplete
    (hF : IsTightWeakContinuousFrameWithBound 𝕜 F μ A) : IsMuComplete 𝕜 F μ :=
  IsWeakContinuousFrameWithBounds.isMuComplete hF

theorem IsTightWeakContinuousFrame.isMuComplete (hF : IsTightWeakContinuousFrame 𝕜 F μ) :
    IsMuComplete 𝕜 F μ := hF.isWeakContinuousFrame.isMuComplete

theorem IsParsevalWeakContinuousFrame.isMuComplete (hF : IsParsevalWeakContinuousFrame 𝕜 F μ) :
    IsMuComplete 𝕜 F μ := IsWeakContinuousFrameWithBounds.isMuComplete hF

end ContinuousFrameDefs

/-! ### Isometric invariance and discrete counting-measure specialization -/

section IsometricInvariance

variable {𝕜 H H' Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [MeasurableSpace Ω]
variable {F : Ω → H} {μ : Measure Ω} {A B : ℝ}

private lemma inner_linearIsometryEquiv_left (U : H ≃ₗᵢ[𝕜] H') (x : H) (y : H') :
    ⟪U x, y⟫_𝕜 = ⟪x, U.symm y⟫_𝕜 := by simpa using U.inner_map_map x (U.symm y)

theorem weaklyMeasurable_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    WeaklyMeasurable 𝕜 (fun ω ↦ U (F ω)) ↔ WeaklyMeasurable 𝕜 F := by
  simp only [weaklyMeasurable_iff, inner_linearIsometryEquiv_left]
  exact ⟨fun h x ↦ by simpa using h (U x), fun h y ↦ h (U.symm y)⟩

theorem isWeakContinuousBesselWithBound_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsWeakContinuousBesselWithBound 𝕜 (fun ω ↦ U (F ω)) μ B ↔
      IsWeakContinuousBesselWithBound 𝕜 F μ B := by
  simp only [isWeakContinuousBesselWithBound_iff, weaklyMeasurable_map_linearIsometryEquiv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [inner_linearIsometryEquiv_left]
  exact ⟨fun h x ↦ by simpa [U.norm_map] using h (U x),
    fun h y ↦ by simpa [U.symm.norm_map] using h (U.symm y)⟩

theorem isWeakContinuousBessel_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsWeakContinuousBessel 𝕜 (fun ω ↦ U (F ω)) μ ↔ IsWeakContinuousBessel 𝕜 F μ :=
  exists_congr fun _ ↦ isWeakContinuousBesselWithBound_map_linearIsometryEquiv_iff U

theorem isWeakContinuousFrameWithBounds_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsWeakContinuousFrameWithBounds 𝕜 (fun ω ↦ U (F ω)) μ A B ↔
      IsWeakContinuousFrameWithBounds 𝕜 F μ A B := by
  simp only [isWeakContinuousFrameWithBounds_iff, weaklyMeasurable_map_linearIsometryEquiv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [inner_linearIsometryEquiv_left]
  exact ⟨fun h x ↦ by simpa [U.norm_map] using h (U x),
    fun h y ↦ by simpa [U.symm.norm_map] using h (U.symm y)⟩

theorem isWeakContinuousFrame_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsWeakContinuousFrame 𝕜 (fun ω ↦ U (F ω)) μ ↔ IsWeakContinuousFrame 𝕜 F μ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦
    isWeakContinuousFrameWithBounds_map_linearIsometryEquiv_iff U

theorem isTightWeakContinuousFrameWithBound_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsTightWeakContinuousFrameWithBound 𝕜 (fun ω ↦ U (F ω)) μ A ↔
      IsTightWeakContinuousFrameWithBound 𝕜 F μ A :=
  isWeakContinuousFrameWithBounds_map_linearIsometryEquiv_iff U

theorem isTightWeakContinuousFrame_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsTightWeakContinuousFrame 𝕜 (fun ω ↦ U (F ω)) μ ↔ IsTightWeakContinuousFrame 𝕜 F μ :=
  exists_congr fun _ ↦ isTightWeakContinuousFrameWithBound_map_linearIsometryEquiv_iff U

theorem isParsevalWeakContinuousFrame_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsParsevalWeakContinuousFrame 𝕜 (fun ω ↦ U (F ω)) μ ↔ IsParsevalWeakContinuousFrame 𝕜 F μ :=
  isWeakContinuousFrameWithBounds_map_linearIsometryEquiv_iff U

theorem isMuComplete_map_linearIsometryEquiv_iff (U : H ≃ₗᵢ[𝕜] H') :
    IsMuComplete 𝕜 (fun ω ↦ U (F ω)) μ ↔ IsMuComplete 𝕜 F μ := by
  simp only [isMuComplete_iff, inner_linearIsometryEquiv_left]
  refine ⟨fun h x hx ↦ U.injective ?_, fun h y hy ↦ ?_⟩
  · rw [map_zero]; exact h (U x) (by simpa using hx)
  · have hy0 : U.symm y = 0 := h (U.symm y) hy; simpa using congrArg U hy0

end IsometricInvariance

section DiscreteSpecialization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every map on a discrete measurable space is weakly measurable. -/
theorem weaklyMeasurable_of_discrete [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (F : ι → H) : WeaklyMeasurable 𝕜 F := fun _ ↦ Measurable.of_discrete

/-- Every map on a countable measurable space with measurable singletons is weakly measurable. -/
theorem weaklyMeasurable_of_countable [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (F : ι → H) : WeaklyMeasurable 𝕜 F :=
  weaklyMeasurable_of_discrete F

/-- Every map from an arbitrary type `ι` equipped with `⊤ : MeasurableSpace ι` is weakly
measurable. -/
theorem weaklyMeasurable_of_top (F : ι → H) : @WeaklyMeasurable 𝕜 H ι _ _ _ ⊤ F :=
  @weaklyMeasurable_of_discrete 𝕜 H ι _ _ _ ⊤ _ F

private lemma integrable_count_nonneg_iff [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) : Integrable g Measure.count ↔ Summable g := by
  rw [integrable_count_iff]; simp only [Real.norm_of_nonneg (hg _)]

private lemma integral_count_eq_tsum_of_nonneg [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (hint : Integrable g Measure.count) :
    (∫ i, g i ∂Measure.count) = ∑' i, g i := by
  have hsum : Summable g := (integrable_count_nonneg_iff hg).mp hint
  let nn : ι → ℝ≥0 := fun i ↦ ⟨g i, hg i⟩
  have hnn : Summable nn := NNReal.summable_coe.mp hsum
  have hof : ENNReal.ofReal (∫ i, g i ∂Measure.count) = ENNReal.ofReal (∑' i, g i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg), lintegral_count]
    have heq1 : (fun i ↦ ENNReal.ofReal (g i)) = fun i ↦ (nn i : ℝ≥0∞) :=
      funext fun i ↦ ENNReal.ofReal_eq_coe_nnreal (hg i)
    rw [heq1, ENNReal.tsum_coe_eq hnn.hasSum, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_tsum]
    rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg) (tsum_nonneg hg)).mp hof

/-- Counting-measure equivalence for continuous `B`-Bessel families on a discrete measurable
space. -/
theorem isWeakContinuousBesselWithBound_count_iff [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : ι → H} {B : ℝ} :
    IsWeakContinuousBesselWithBound 𝕜 F Measure.count B ↔ IsBesselFamily 𝕜 F B := by
  rw [isWeakContinuousBesselWithBound_iff, isBesselFamily_iff]
  refine ⟨fun ⟨_, hB, h⟩ ↦ ⟨hB, fun x ↦ ?_⟩,
    fun ⟨hB, h⟩ ↦ ⟨weaklyMeasurable_of_discrete F, hB, fun x ↦ ?_⟩⟩
  · have hint := (h x).1
    have hsum := (integrable_count_nonneg_iff (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖)).mp hint
    have heq := integral_count_eq_tsum_of_nonneg (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖) hint
    exact ⟨hsum, heq ▸ (h x).2⟩
  · have hint := (integrable_count_nonneg_iff (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖)).mpr (h x).1
    have heq := integral_count_eq_tsum_of_nonneg (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖) hint
    exact ⟨hint, heq.symm ▸ (h x).2⟩

theorem isWeakContinuousBessel_count_iff [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : ι → H} : IsWeakContinuousBessel 𝕜 F Measure.count ↔ ∃ B, IsBesselFamily 𝕜 F B :=
  exists_congr fun _ ↦ isWeakContinuousBesselWithBound_count_iff

/-- Counting-measure equivalence for continuous `(A, B)`-frames on a discrete measurable space. -/
theorem isWeakContinuousFrameWithBounds_count_iff [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : ι → H} {A B : ℝ} :
    IsWeakContinuousFrameWithBounds 𝕜 F Measure.count A B ↔ IsHilbertFrame 𝕜 F A B := by
  rw [isWeakContinuousFrameWithBounds_iff, isHilbertFrame_iff]
  refine ⟨fun ⟨_, hA, hAB, h⟩ ↦ ⟨hA, hAB, fun x ↦ ?_⟩,
    fun ⟨hA, hAB, h⟩ ↦ ⟨weaklyMeasurable_of_discrete F, hA, hAB, fun x ↦ ?_⟩⟩
  · have hint := (h x).1
    have hsum := (integrable_count_nonneg_iff (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖)).mp hint
    have heq := integral_count_eq_tsum_of_nonneg (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖) hint
    exact ⟨hsum, heq ▸ (h x).2.1, heq ▸ (h x).2.2⟩
  · have hint := (integrable_count_nonneg_iff (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖)).mpr (h x).1
    have heq := integral_count_eq_tsum_of_nonneg (fun i ↦ sq_nonneg ‖⟪F i, x⟫_𝕜‖) hint
    exact ⟨hint, heq.symm ▸ (h x).2.1, heq.symm ▸ (h x).2.2⟩

theorem isWeakContinuousFrame_count_iff [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : ι → H} : IsWeakContinuousFrame 𝕜 F Measure.count ↔ ∃ A B, IsHilbertFrame 𝕜 F A B :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ isWeakContinuousFrameWithBounds_count_iff

/-- Counting-measure equivalence for `A`-tight continuous frames on a discrete measurable space. -/
theorem isTightWeakContinuousFrameWithBound_count_iff [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι]
    {F : ι → H} {A : ℝ} :
    IsTightWeakContinuousFrameWithBound 𝕜 F Measure.count A ↔ IsTightFrame 𝕜 F A := by
  rw [isTightWeakContinuousFrameWithBound_iff, isTightFrame_iff,
    isWeakContinuousFrameWithBounds_count_iff]

theorem isTightWeakContinuousFrame_count_iff [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : ι → H} : IsTightWeakContinuousFrame 𝕜 F Measure.count ↔ ∃ A, IsTightFrame 𝕜 F A :=
  exists_congr fun _ ↦ isTightWeakContinuousFrameWithBound_count_iff

/-- Counting-measure equivalence for Parseval continuous frames on a discrete measurable space. -/
theorem isParsevalWeakContinuousFrame_count_iff [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : ι → H} : IsParsevalWeakContinuousFrame 𝕜 F Measure.count ↔ IsParsevalFrame 𝕜 F := by
  rw [isParsevalWeakContinuousFrame_iff, isParsevalFrame_iff,
    isWeakContinuousFrameWithBounds_count_iff]

theorem isMuComplete_count_iff [MeasurableSpace ι] {F : ι → H} :
    IsMuComplete 𝕜 F Measure.count ↔ ∀ x : H, (∀ i : ι, ⟪F i, x⟫_𝕜 = 0) → x = 0 := by
  simp only [isMuComplete_iff, Measure.ae_count_iff]

/-- Counting-measure equivalence for continuous `B`-Bessel families on `(ι, ⊤)`. -/
theorem isWeakContinuousBesselWithBound_top_count_iff {F : ι → H} {B : ℝ} :
    @IsWeakContinuousBesselWithBound 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) B ↔
      IsBesselFamily 𝕜 F B :=
  @isWeakContinuousBesselWithBound_count_iff 𝕜 H ι _ _ _ ⊤ _ F B

theorem isWeakContinuousBessel_top_count_iff {F : ι → H} :
    @IsWeakContinuousBessel 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) ↔ ∃ B, IsBesselFamily 𝕜 F B :=
  @isWeakContinuousBessel_count_iff 𝕜 H ι _ _ _ ⊤ _ F

/-- Counting-measure equivalence for continuous `(A, B)`-frames on `(ι, ⊤)`. -/
theorem isWeakContinuousFrameWithBounds_top_count_iff {F : ι → H} {A B : ℝ} :
    @IsWeakContinuousFrameWithBounds 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) A B ↔
      IsHilbertFrame 𝕜 F A B :=
  @isWeakContinuousFrameWithBounds_count_iff 𝕜 H ι _ _ _ ⊤ _ F A B

theorem isWeakContinuousFrame_top_count_iff {F : ι → H} :
    @IsWeakContinuousFrame 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) ↔
      ∃ A B, IsHilbertFrame 𝕜 F A B :=
  @isWeakContinuousFrame_count_iff 𝕜 H ι _ _ _ ⊤ _ F

/-- Counting-measure equivalence for `A`-tight continuous frames on `(ι, ⊤)`. -/
theorem isTightWeakContinuousFrameWithBound_top_count_iff {F : ι → H} {A : ℝ} :
    @IsTightWeakContinuousFrameWithBound 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) A ↔
      IsTightFrame 𝕜 F A :=
  @isTightWeakContinuousFrameWithBound_count_iff 𝕜 H ι _ _ _ ⊤ _ F A

theorem isTightWeakContinuousFrame_top_count_iff {F : ι → H} :
    @IsTightWeakContinuousFrame 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) ↔
      ∃ A, IsTightFrame 𝕜 F A :=
  @isTightWeakContinuousFrame_count_iff 𝕜 H ι _ _ _ ⊤ _ F

/-- Counting-measure equivalence for Parseval continuous frames on `(ι, ⊤)`. -/
theorem isParsevalWeakContinuousFrame_top_count_iff {F : ι → H} :
    @IsParsevalWeakContinuousFrame 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) ↔ IsParsevalFrame 𝕜 F :=
  @isParsevalWeakContinuousFrame_count_iff 𝕜 H ι _ _ _ ⊤ _ F

theorem isMuComplete_top_count_iff {F : ι → H} :
    @IsMuComplete 𝕜 H ι _ _ _ ⊤ F (@Measure.count ι ⊤) ↔
      ∀ x : H, (∀ i : ι, ⟪F i, x⟫_𝕜 = 0) → x = 0 :=
  @isMuComplete_count_iff 𝕜 H ι _ _ _ ⊤ F

end DiscreteSpecialization

/-! ### Continuous fusion Bessel families and continuous fusion frames -/

section ContinuousFusionDefs

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]
variable {W : Ω → ClosedSubmodule 𝕜 H} {ν : Ω → ℝ} {μ : Measure Ω} {C D C' D' : ℝ}

/-- `W : Ω → ClosedSubmodule 𝕜 H` is strongly measurable if
`ω ↦ (W ω : Submodule 𝕜 H).starProjection f` is strongly measurable for every `f : H`. -/
def StronglyMeasurableSubspace (W : Ω → ClosedSubmodule 𝕜 H) : Prop :=
  ∀ f : H, StronglyMeasurable (fun ω ↦ (W ω : Submodule 𝕜 H).starProjection f)

theorem stronglyMeasurableSubspace_def (W : Ω → ClosedSubmodule 𝕜 H) :
    StronglyMeasurableSubspace W =
      ∀ f : H, StronglyMeasurable (fun ω ↦ (W ω : Submodule 𝕜 H).starProjection f) := by rfl

theorem stronglyMeasurableSubspace_iff :
    StronglyMeasurableSubspace W ↔
      ∀ f : H, StronglyMeasurable (fun ω ↦ (W ω : Submodule 𝕜 H).starProjection f) := by rfl

theorem StronglyMeasurableSubspace.stronglyMeasurable (hW : StronglyMeasurableSubspace W)
    (f : H) : StronglyMeasurable (fun ω ↦ (W ω : Submodule 𝕜 H).starProjection f) := hW f

theorem StronglyMeasurableSubspace.measurable_norm (hW : StronglyMeasurableSubspace W) (f : H) :
    Measurable (fun ω ↦ ‖(W ω : Submodule 𝕜 H).starProjection f‖) := (hW f).norm.measurable

theorem StronglyMeasurableSubspace.measurable_weight_sq_mul_norm_sq
    (hW : StronglyMeasurableSubspace W) (hν : Measurable ν) (f : H) :
    Measurable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) :=
  (hν.pow_const 2).mul ((hW.measurable_norm f).pow_const 2)

/-- `(W, ν)` is a continuous fusion `D`-Bessel family w.r.t. `μ` if `W` is strongly measurable,
`ν` is measurable and positive everywhere, `0 ≤ D`, and
`∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ ≤ D * ‖f‖ ^ 2`. -/
def IsContinuousFusionBesselWithBound (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) (D : ℝ) : Prop :=
  StronglyMeasurableSubspace W ∧ Measurable ν ∧ (∀ ω, 0 < ν ω) ∧ 0 ≤ D ∧ ∀ f : H,
    Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ ∧
      (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2

theorem isContinuousFusionBesselWithBound_def (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) (D : ℝ) :
    IsContinuousFusionBesselWithBound W ν μ D =
      (StronglyMeasurableSubspace W ∧ Measurable ν ∧ (∀ ω, 0 < ν ω) ∧ 0 ≤ D ∧ ∀ f : H,
        Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ ∧
          (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2) := by
  rfl

theorem isContinuousFusionBesselWithBound_iff :
    IsContinuousFusionBesselWithBound W ν μ D ↔
      StronglyMeasurableSubspace W ∧ Measurable ν ∧ (∀ ω, 0 < ν ω) ∧ 0 ≤ D ∧ ∀ f : H,
        Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ ∧
          (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2 := by
  rfl

theorem IsContinuousFusionBesselWithBound.stronglyMeasurableSubspace
    (hW : IsContinuousFusionBesselWithBound W ν μ D) : StronglyMeasurableSubspace W := hW.1

theorem IsContinuousFusionBesselWithBound.measurable_weight
    (hW : IsContinuousFusionBesselWithBound W ν μ D) : Measurable ν := hW.2.1

theorem IsContinuousFusionBesselWithBound.weight_pos
    (hW : IsContinuousFusionBesselWithBound W ν μ D) (ω : Ω) : 0 < ν ω := hW.2.2.1 ω

theorem IsContinuousFusionBesselWithBound.nonneg
    (hW : IsContinuousFusionBesselWithBound W ν μ D) : 0 ≤ D := hW.2.2.2.1

theorem IsContinuousFusionBesselWithBound.integrable
    (hW : IsContinuousFusionBesselWithBound W ν μ D) (f : H) :
    Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ :=
  (hW.2.2.2.2 f).1

theorem IsContinuousFusionBesselWithBound.integral_le
    (hW : IsContinuousFusionBesselWithBound W ν μ D) (f : H) :
    (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2 :=
  (hW.2.2.2.2 f).2

/-- Membership of `ω ↦ (ν ω : 𝕜) • (W ω : Submodule 𝕜 H).starProjection f` in `L²(μ; H)`. -/
theorem IsContinuousFusionBesselWithBound.memLp_ofReal
    (hW : IsContinuousFusionBesselWithBound W ν μ D) (f : H) :
    MemLp (fun ω ↦ (ν ω : 𝕜) • (W ω : Submodule 𝕜 H).starProjection f) 2 μ := by
  have hsm : StronglyMeasurable
      (fun ω ↦ (ν ω : 𝕜) • (W ω : Submodule 𝕜 H).starProjection f) :=
    (RCLike.continuous_ofReal.measurable.comp hW.measurable_weight).stronglyMeasurable.smul
      (hW.stronglyMeasurableSubspace f)
  refine (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr ?_
  simpa [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs] using hW.integrable f

/-- Extended Lebesgue integral bound for a continuous fusion `D`-Bessel family. -/
theorem IsContinuousFusionBesselWithBound.lintegral_le
    (hW : IsContinuousFusionBesselWithBound W ν μ D) (f : H) :
    (∫⁻ ω, ENNReal.ofReal (ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (D * ‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable f)
    (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hW.integral_le f)

/-- Extended `[0, ∞]` Lebesgue-integral characterization of `IsContinuousFusionBesselWithBound`. -/
theorem isContinuousFusionBesselWithBound_iff_lintegral :
    IsContinuousFusionBesselWithBound W ν μ D ↔
      StronglyMeasurableSubspace W ∧ Measurable ν ∧ (∀ ω, 0 < ν ω) ∧ 0 ≤ D ∧ ∀ f : H,
        (∫⁻ ω, ENNReal.ofReal (ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal (D * ‖f‖ ^ 2) := by
  refine ⟨fun hW ↦ ⟨hW.stronglyMeasurableSubspace, hW.measurable_weight, hW.weight_pos,
      hW.nonneg, hW.lintegral_le⟩,
    fun ⟨hsw, hν, hpos, hD, hlin⟩ ↦ ⟨hsw, hν, hpos, hD, fun f ↦ ?_⟩⟩
  have hfin :
      (∫⁻ ω, ‖ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2‖ₑ ∂μ) < ⊤ := by
    have heq :
        (fun ω ↦ ‖ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2‖ₑ) =
          fun ω ↦ ENNReal.ofReal (ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [heq]; exact (hlin f).trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ :=
    ⟨(hsw.measurable_weight_sq_mul_norm_sq hν f).stronglyMeasurable.aestronglyMeasurable, hfin⟩
  have hle := hlin f
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hle
  exact ⟨hint, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (sq_nonneg ‖f‖)) |>.mp hle⟩

/-- Monotonicity of the continuous fusion Bessel bound `D`. -/
theorem IsContinuousFusionBesselWithBound.mono
    (hW : IsContinuousFusionBesselWithBound W ν μ D) (hDD' : D ≤ D') :
    IsContinuousFusionBesselWithBound W ν μ D' :=
  ⟨hW.stronglyMeasurableSubspace, hW.measurable_weight, hW.weight_pos, hW.nonneg.trans hDD',
    fun f ↦ ⟨hW.integrable f,
      (hW.integral_le f).trans (mul_le_mul_of_nonneg_right hDD' (sq_nonneg ‖f‖))⟩⟩

/-- `(W, ν)` is a continuous fusion Bessel family if `D`-Bessel for some `D ≥ 0`. -/
def IsContinuousFusionBessel (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ D, IsContinuousFusionBesselWithBound W ν μ D

theorem isContinuousFusionBessel_def (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ) (μ : Measure Ω) :
    IsContinuousFusionBessel W ν μ = ∃ D, IsContinuousFusionBesselWithBound W ν μ D := by rfl

theorem isContinuousFusionBessel_iff :
    IsContinuousFusionBessel W ν μ ↔ ∃ D, IsContinuousFusionBesselWithBound W ν μ D := by rfl

theorem IsContinuousFusionBesselWithBound.isContinuousFusionBessel
    (hW : IsContinuousFusionBesselWithBound W ν μ D) : IsContinuousFusionBessel W ν μ := ⟨D, hW⟩

/-- `(W, ν)` is a continuous `(C, D)`-fusion frame w.r.t. `μ` if `W` is strongly measurable, `ν`
is measurable and positive everywhere, `0 < C ≤ D`, and
`C * ‖f‖ ^ 2 ≤ ∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ ≤ D * ‖f‖ ^ 2`. -/
def IsContinuousFusionFrameWithBounds (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) (C D : ℝ) : Prop :=
  StronglyMeasurableSubspace W ∧ Measurable ν ∧ (∀ ω, 0 < ν ω) ∧ 0 < C ∧ C ≤ D ∧ ∀ f : H,
    Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ ∧
      C * ‖f‖ ^ 2 ≤ (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ∧
      (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2

theorem isContinuousFusionFrameWithBounds_def (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) (C D : ℝ) :
    IsContinuousFusionFrameWithBounds W ν μ C D =
      (StronglyMeasurableSubspace W ∧ Measurable ν ∧ (∀ ω, 0 < ν ω) ∧ 0 < C ∧ C ≤ D ∧
        ∀ f : H,
          Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ ∧
            C * ‖f‖ ^ 2 ≤ (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ∧
            (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2) := by
  rfl

theorem isContinuousFusionFrameWithBounds_iff :
    IsContinuousFusionFrameWithBounds W ν μ C D ↔
      StronglyMeasurableSubspace W ∧ Measurable ν ∧ (∀ ω, 0 < ν ω) ∧ 0 < C ∧ C ≤ D ∧
        ∀ f : H,
          Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ ∧
            C * ‖f‖ ^ 2 ≤ (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ∧
            (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2 := by
  rfl

theorem IsContinuousFusionFrameWithBounds.stronglyMeasurableSubspace
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) : StronglyMeasurableSubspace W := hW.1

theorem IsContinuousFusionFrameWithBounds.measurable_weight
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) : Measurable ν := hW.2.1

theorem IsContinuousFusionFrameWithBounds.weight_pos
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) (ω : Ω) : 0 < ν ω := hW.2.2.1 ω

theorem IsContinuousFusionFrameWithBounds.lower_pos
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) : 0 < C := hW.2.2.2.1

theorem IsContinuousFusionFrameWithBounds.le
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) : C ≤ D := hW.2.2.2.2.1

theorem IsContinuousFusionFrameWithBounds.upper_pos
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) : 0 < D := hW.lower_pos.trans_le hW.le

theorem IsContinuousFusionFrameWithBounds.integrable
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) (f : H) :
    Integrable (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) μ :=
  (hW.2.2.2.2.2 f).1

theorem IsContinuousFusionFrameWithBounds.lower_le
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) (f : H) :
    C * ‖f‖ ^ 2 ≤ ∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ :=
  (hW.2.2.2.2.2 f).2.1

theorem IsContinuousFusionFrameWithBounds.le_upper
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) (f : H) :
    (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) ≤ D * ‖f‖ ^ 2 :=
  (hW.2.2.2.2.2 f).2.2

/-- Every continuous `(C, D)`-fusion frame is a continuous fusion `D`-Bessel family. -/
theorem IsContinuousFusionFrameWithBounds.isContinuousFusionBesselWithBound
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) :
    IsContinuousFusionBesselWithBound W ν μ D :=
  ⟨hW.stronglyMeasurableSubspace, hW.measurable_weight, hW.weight_pos, hW.upper_pos.le,
    fun f ↦ ⟨hW.integrable f, hW.le_upper f⟩⟩

/-- Widening the bounds of a continuous `(C, D)`-fusion frame to `0 < C' ≤ C` and `D ≤ D'`. -/
theorem IsContinuousFusionFrameWithBounds.mono
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) (hC' : 0 < C') (hCC' : C' ≤ C)
    (hDD' : D ≤ D') : IsContinuousFusionFrameWithBounds W ν μ C' D' :=
  ⟨hW.stronglyMeasurableSubspace, hW.measurable_weight, hW.weight_pos, hC',
    hCC'.trans (hW.le.trans hDD'), fun f ↦
      ⟨hW.integrable f,
        (mul_le_mul_of_nonneg_right hCC' (sq_nonneg ‖f‖)).trans (hW.lower_le f),
        (hW.le_upper f).trans (mul_le_mul_of_nonneg_right hDD' (sq_nonneg ‖f‖))⟩⟩

/-- `(W, ν)` is a continuous fusion frame if `(C, D)`-fusion frame for some `0 < C ≤ D`. -/
def IsContinuousFusionFrame (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ C D, IsContinuousFusionFrameWithBounds W ν μ C D

theorem isContinuousFusionFrame_def (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ) (μ : Measure Ω) :
    IsContinuousFusionFrame W ν μ = ∃ C D, IsContinuousFusionFrameWithBounds W ν μ C D := by rfl

theorem isContinuousFusionFrame_iff :
    IsContinuousFusionFrame W ν μ ↔ ∃ C D, IsContinuousFusionFrameWithBounds W ν μ C D := by rfl

theorem IsContinuousFusionFrameWithBounds.isContinuousFusionFrame
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) : IsContinuousFusionFrame W ν μ :=
  ⟨C, D, hW⟩

theorem IsContinuousFusionFrame.isContinuousFusionBessel (hW : IsContinuousFusionFrame W ν μ) :
    IsContinuousFusionBessel W ν μ :=
  let ⟨_, _, h⟩ := hW; h.isContinuousFusionBesselWithBound.isContinuousFusionBessel

/-- A `C`-tight continuous fusion frame is a continuous `(C, C)`-fusion frame. -/
def IsTightContinuousFusionFrameWithBound (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) (C : ℝ) : Prop :=
  IsContinuousFusionFrameWithBounds W ν μ C C

theorem isTightContinuousFusionFrameWithBound_def (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) (C : ℝ) :
    IsTightContinuousFusionFrameWithBound W ν μ C =
      IsContinuousFusionFrameWithBounds W ν μ C C := by rfl

theorem isTightContinuousFusionFrameWithBound_iff :
    IsTightContinuousFusionFrameWithBound W ν μ C ↔
      IsContinuousFusionFrameWithBounds W ν μ C C := by rfl

theorem IsTightContinuousFusionFrameWithBound.integral_eq
    (hW : IsTightContinuousFusionFrameWithBound W ν μ C) (f : H) :
    (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) = C * ‖f‖ ^ 2 :=
  le_antisymm (IsContinuousFusionFrameWithBounds.le_upper hW f)
    (IsContinuousFusionFrameWithBounds.lower_le hW f)

theorem IsTightContinuousFusionFrameWithBound.pos
    (hW : IsTightContinuousFusionFrameWithBound W ν μ C) : 0 < C :=
  IsContinuousFusionFrameWithBounds.lower_pos hW

theorem IsTightContinuousFusionFrameWithBound.isContinuousFusionBesselWithBound
    (hW : IsTightContinuousFusionFrameWithBound W ν μ C) :
    IsContinuousFusionBesselWithBound W ν μ C :=
  IsContinuousFusionFrameWithBounds.isContinuousFusionBesselWithBound hW

/-- `(W, ν)` is a tight continuous fusion frame if `C`-tight for some `C > 0`. -/
def IsTightContinuousFusionFrame (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  ∃ C, IsTightContinuousFusionFrameWithBound W ν μ C

theorem isTightContinuousFusionFrame_def (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) :
    IsTightContinuousFusionFrame W ν μ =
      ∃ C, IsTightContinuousFusionFrameWithBound W ν μ C := by rfl

theorem isTightContinuousFusionFrame_iff :
    IsTightContinuousFusionFrame W ν μ ↔
      ∃ C, IsTightContinuousFusionFrameWithBound W ν μ C := by rfl

theorem IsTightContinuousFusionFrameWithBound.isTightContinuousFusionFrame
    (hW : IsTightContinuousFusionFrameWithBound W ν μ C) : IsTightContinuousFusionFrame W ν μ :=
  ⟨C, hW⟩

theorem IsTightContinuousFusionFrame.isContinuousFusionFrame
    (hW : IsTightContinuousFusionFrame W ν μ) : IsContinuousFusionFrame W ν μ :=
  let ⟨_, h⟩ := hW; IsContinuousFusionFrameWithBounds.isContinuousFusionFrame h

theorem IsTightContinuousFusionFrame.isContinuousFusionBessel
    (hW : IsTightContinuousFusionFrame W ν μ) : IsContinuousFusionBessel W ν μ :=
  hW.isContinuousFusionFrame.isContinuousFusionBessel

/-- A Parseval continuous fusion frame is a `1`-tight continuous fusion frame. -/
def IsParsevalContinuousFusionFrame (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  IsContinuousFusionFrameWithBounds W ν μ 1 1

theorem isParsevalContinuousFusionFrame_def (W : Ω → ClosedSubmodule 𝕜 H) (ν : Ω → ℝ)
    (μ : Measure Ω) :
    IsParsevalContinuousFusionFrame W ν μ = IsContinuousFusionFrameWithBounds W ν μ 1 1 := by rfl

theorem isParsevalContinuousFusionFrame_iff :
    IsParsevalContinuousFusionFrame W ν μ ↔ IsContinuousFusionFrameWithBounds W ν μ 1 1 := by rfl

theorem IsParsevalContinuousFusionFrame.integral_eq
    (hW : IsParsevalContinuousFusionFrame W ν μ) (f : H) :
    (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simpa using IsTightContinuousFusionFrameWithBound.integral_eq hW f

theorem IsParsevalContinuousFusionFrame.isTightContinuousFusionFrameWithBound
    (hW : IsParsevalContinuousFusionFrame W ν μ) :
    IsTightContinuousFusionFrameWithBound W ν μ 1 := hW

theorem IsParsevalContinuousFusionFrame.isTightContinuousFusionFrame
    (hW : IsParsevalContinuousFusionFrame W ν μ) : IsTightContinuousFusionFrame W ν μ := ⟨1, hW⟩

theorem IsParsevalContinuousFusionFrame.isContinuousFusionBesselWithBound
    (hW : IsParsevalContinuousFusionFrame W ν μ) : IsContinuousFusionBesselWithBound W ν μ 1 :=
  IsContinuousFusionFrameWithBounds.isContinuousFusionBesselWithBound hW

theorem IsParsevalContinuousFusionFrame.isContinuousFusionFrame
    (hW : IsParsevalContinuousFusionFrame W ν μ) : IsContinuousFusionFrame W ν μ :=
  IsContinuousFusionFrameWithBounds.isContinuousFusionFrame hW

/-- `W : Ω → ClosedSubmodule 𝕜 H` is `μ`-complete if
`(W ω : Submodule 𝕜 H).starProjection f = 0` for `μ`-a.e. `ω` forces `f = 0`. -/
def IsFusionMuComplete (W : Ω → ClosedSubmodule 𝕜 H) (μ : Measure Ω) : Prop :=
  ∀ f : H, (∀ᵐ ω ∂μ, (W ω : Submodule 𝕜 H).starProjection f = 0) → f = 0

theorem isFusionMuComplete_def (W : Ω → ClosedSubmodule 𝕜 H) (μ : Measure Ω) :
    IsFusionMuComplete W μ =
      ∀ f : H, (∀ᵐ ω ∂μ, (W ω : Submodule 𝕜 H).starProjection f = 0) → f = 0 := by rfl

@[simp, grind =] theorem isFusionMuComplete_iff :
    IsFusionMuComplete W μ ↔
      ∀ f : H, (∀ᵐ ω ∂μ, (W ω : Submodule 𝕜 H).starProjection f = 0) → f = 0 := by rfl

/-- Characterization of fusion `μ`-completeness via the `μ`-a.e. orthogonal kernel `{0}`. -/
theorem isFusionMuComplete_iff_setOf_eq_singleton :
    IsFusionMuComplete W μ ↔
      {f : H | ∀ᵐ ω ∂μ, (W ω : Submodule 𝕜 H).starProjection f = 0} = {0} := by
  simp only [isFusionMuComplete_iff, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h f ↦ ⟨h f, fun hf ↦ ?_⟩, fun h f hf ↦ (h f).mp hf⟩
  rw [hf]; exact ae_of_all μ fun _ ↦ map_zero _

/-- Every continuous `(C, D)`-fusion frame is `μ`-complete. -/
theorem IsContinuousFusionFrameWithBounds.isFusionMuComplete
    (hW : IsContinuousFusionFrameWithBounds W ν μ C D) : IsFusionMuComplete W μ := by
  intro f hf
  have hzero : (∫ ω, ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2 ∂μ) = 0 := by
    have hae : (fun ω ↦ ν ω ^ 2 * ‖(W ω : Submodule 𝕜 H).starProjection f‖ ^ 2) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := hf.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae, integral_zero]
  have hle := hW.lower_le f
  rw [hzero] at hle
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hW.lower_pos) (sq_nonneg _)))

theorem IsContinuousFusionFrame.isFusionMuComplete (hW : IsContinuousFusionFrame W ν μ) :
    IsFusionMuComplete W μ := let ⟨_, _, h⟩ := hW; h.isFusionMuComplete

theorem IsTightContinuousFusionFrameWithBound.isFusionMuComplete
    (hW : IsTightContinuousFusionFrameWithBound W ν μ C) : IsFusionMuComplete W μ :=
  IsContinuousFusionFrameWithBounds.isFusionMuComplete hW

theorem IsTightContinuousFusionFrame.isFusionMuComplete
    (hW : IsTightContinuousFusionFrame W ν μ) : IsFusionMuComplete W μ :=
  hW.isContinuousFusionFrame.isFusionMuComplete

theorem IsParsevalContinuousFusionFrame.isFusionMuComplete
    (hW : IsParsevalContinuousFusionFrame W ν μ) : IsFusionMuComplete W μ :=
  IsContinuousFusionFrameWithBounds.isFusionMuComplete hW

end ContinuousFusionDefs

end InnerProductSpace

/-! ### Strong measurability bridge, countable orthonormal sets, and 1D fusion embedding -/

namespace MeasureTheory

section StronglyMeasurableWeak

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

/-- Every strongly measurable map `u : Ω → H` is weakly measurable over `𝕜`. -/
theorem StronglyMeasurable.weaklyMeasurable {u : Ω → H}
    (hu : StronglyMeasurable u) : InnerProductSpace.WeaklyMeasurable 𝕜 u := fun f ↦ by
  have hcont : Continuous fun x : H ↦ ⟪x, f⟫_𝕜 := continuous_id.inner continuous_const
  exact (hcont.comp_stronglyMeasurable hu).measurable

end StronglyMeasurableWeak

end MeasureTheory

namespace Orthonormal

/-- Every orthonormal family in a separable inner product space is countable. -/
private theorem countable_of_separableSpace {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {ι : Type*} [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal 𝕜 v) : Countable ι := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hpick : ∀ i : ι, ∃ y ∈ s, dist (v i) y < 1 / 2 := fun i ↦
    Metric.mem_closure_iff.mp (hs_dense (v i)) (1 / 2) (by norm_num)
  classical
  let f : ι → s := fun i ↦ ⟨(hpick i).choose, (hpick i).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_sub_left, inner_sub_right, inner_sub_right,
        hv.2 hne, hv.2 (Ne.symm hne)]
      simp only [sub_zero, zero_sub, sub_neg_eq_add, map_add, inner_self_eq_norm_sq, hv.1, one_pow]
      norm_num
    have hdist_ij : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have h1 : dist (v i) (f i : H) < 1 / 2 := (hpick i).choose_spec.2
    have h2 : dist (v j) (f j : H) < 1 / 2 := (hpick j).choose_spec.2
    have hfeq : (f i : H) = (f j : H) := congrArg Subtype.val hij
    have hlt : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) (f i : H) + dist (f i : H) (v j) := dist_triangle _ _ _
        _ = dist (v i) (f i : H) + dist (v j) (f j : H) := by rw [hfeq, dist_comm (f j : H) (v j)]
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hgt : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have : Countable s := hs_count.to_subtype
  exact hfinj.countable

end Orthonormal

namespace InnerProductSpace

section SpanSingletonClosed

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Closed one-dimensional (or zero) span `Submodule.span 𝕜 {v}` as a `ClosedSubmodule 𝕜 H`. -/
def spanSingletonClosed (v : H) : ClosedSubmodule 𝕜 H where
  toSubmodule := Submodule.span 𝕜 {v}
  isClosed' := (Submodule.span 𝕜 ({v} : Set H)).isClosed_of_finiteDimensional

variable (𝕜) in
theorem spanSingletonClosed_def (v : H) :
    (spanSingletonClosed 𝕜 v).toSubmodule = Submodule.span 𝕜 {v} := by rfl

@[simp, grind =] theorem toSubmodule_spanSingletonClosed (v : H) :
    (spanSingletonClosed 𝕜 v).toSubmodule = Submodule.span 𝕜 {v} := by rfl

@[simp, grind =] theorem mem_spanSingletonClosed {v x : H} :
    x ∈ spanSingletonClosed 𝕜 v ↔ x ∈ Submodule.span 𝕜 {v} := Iff.rfl

/-- Dimension `1` of `spanSingletonClosed 𝕜 v` when `v ≠ 0`. -/
theorem finrank_spanSingletonClosed {v : H} (hv : v ≠ 0) :
    Module.finrank 𝕜 (spanSingletonClosed 𝕜 v) = 1 := finrank_span_singleton hv

end SpanSingletonClosed

section PettisAndFusionEmbedding

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

/-- **Separable Pettis reduction**: in a separable Hilbert space, a map `u : Ω → H` is strongly
measurable iff it is weakly measurable. -/
theorem stronglyMeasurable_iff_weaklyMeasurable_of_separableSpace
    [TopologicalSpace.SeparableSpace H] {u : Ω → H} :
    StronglyMeasurable u ↔ WeaklyMeasurable 𝕜 u := by
  refine ⟨fun hu ↦ hu.weaklyMeasurable, fun hu ↦ ?_⟩
  obtain ⟨w, b, hbw⟩ := exists_hilbertBasis 𝕜 H
  have hw_count : Countable w := by
    have horth : Orthonormal 𝕜 ((↑) : w → H) := by simpa [hbw] using b.orthonormal
    exact horth.countable_of_separableSpace
  cases isEmpty_or_nonempty w with
  | inl hempty =>
    have hsub : Subsingleton H := by
      refine ⟨fun x y ↦ b.repr.injective ?_⟩
      ext i; exact IsEmpty.elim hempty i
    exact StronglyMeasurable.of_subsingleton_cod
  | inr hne =>
    classical
    obtain ⟨e, he⟩ := exists_surjective_nat w
    let S : ℕ → Finset w := fun n ↦ (Finset.range n).image e
    let uSeq : ℕ → Ω → H := fun n ω ↦ ∑ i ∈ S n, ⟪(i : H), u ω⟫_𝕜 • (i : H)
    have huSeq : ∀ n : ℕ, StronglyMeasurable (uSeq n) := fun n ↦ by
      refine Finset.stronglyMeasurable_fun_sum (S n) fun i _ ↦ ?_
      exact (hu.measurable_inner_right (i : H)).stronglyMeasurable.smul_const (i : H)
    have hS_top : Tendsto S atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro F
      induction F using Finset.induction_on with
      | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
      | @insert a F ha ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨k, hk⟩ := he a
        refine ⟨max N (k + 1), fun n hn ↦ Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
            (lt_of_lt_of_le (Nat.lt_succ_self k) (le_of_max_le_right hn)), hk⟩
        · exact hN n (le_of_max_le_left hn)
    refine stronglyMeasurable_of_tendsto atTop huSeq (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have hhas := b.hasSum_repr (u ω)
    have hrew : (fun i : w ↦ b.repr (u ω) i • b i) = fun i : w ↦ ⟪(i : H), u ω⟫_𝕜 • (i : H) := by
      ext i; rw [b.repr_apply_apply, hbw]
    rw [hrew] at hhas
    exact hhas.comp hS_top

/-- Subspace-family Pettis reduction in a separable Hilbert space. -/
theorem stronglyMeasurableSubspace_iff_weaklyMeasurable_of_separableSpace
    [TopologicalSpace.SeparableSpace H] {W : Ω → ClosedSubmodule 𝕜 H} :
    StronglyMeasurableSubspace W ↔
      ∀ f : H, WeaklyMeasurable 𝕜 (fun ω ↦ (W ω : Submodule 𝕜 H).starProjection f) := by
  rw [stronglyMeasurableSubspace_iff]
  exact forall_congr' fun _ ↦ stronglyMeasurable_iff_weaklyMeasurable_of_separableSpace

/-- Explicit formula for the orthogonal projection onto `spanSingletonClosed 𝕜 v`. -/
theorem starProjection_spanSingletonClosed (v f : H) :
    (spanSingletonClosed 𝕜 v : Submodule 𝕜 H).starProjection f =
      (⟪v, f⟫_𝕜 / ((‖v‖ ^ 2 : ℝ) : 𝕜)) • v :=
  Submodule.starProjection_singleton 𝕜 f

/-- Exact norm identity `‖v‖ ^ 2 * ‖π_{𝕜 v} f‖ ^ 2 = ‖⟪v, f⟫_𝕜‖ ^ 2`. -/
theorem norm_starProjection_spanSingletonClosed_sq (v f : H) :
    ‖v‖ ^ 2 * ‖(spanSingletonClosed 𝕜 v : Submodule 𝕜 H).starProjection f‖ ^ 2 =
      ‖⟪v, f⟫_𝕜‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [starProjection_spanSingletonClosed, norm_smul, norm_div, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg ‖v‖)]
  field_simp [hvnorm]

/-- Strong measurability of `ω ↦ spanSingletonClosed 𝕜 (F ω)` for strongly measurable `F`. -/
theorem stronglyMeasurableSubspace_spanSingletonClosed {F : Ω → H} (hF : StronglyMeasurable F) :
    StronglyMeasurableSubspace (fun ω ↦ spanSingletonClosed 𝕜 (F ω)) := by
  intro f
  have heq : (fun ω ↦ (spanSingletonClosed 𝕜 (F ω) : Submodule 𝕜 H).starProjection f) =
      fun ω ↦ (⟪F ω, f⟫_𝕜 / ((‖F ω‖ ^ 2 : ℝ) : 𝕜)) • F ω := by
    ext ω; exact starProjection_spanSingletonClosed (F ω) f
  rw [heq]
  have hcoeff : Measurable (fun ω ↦ ⟪F ω, f⟫_𝕜 / ((‖F ω‖ ^ 2 : ℝ) : 𝕜)) :=
    ((hF.weaklyMeasurable (𝕜 := 𝕜)).measurable f).div
      (RCLike.continuous_ofReal.measurable.comp (hF.norm.measurable.pow_const 2))
  exact hcoeff.stronglyMeasurable.smul hF

/-- One-dimensional fusion Bessel equivalence for strongly measurable nonvanishing `F : Ω → H`. -/
theorem isContinuousFusionBesselWithBound_spanSingletonClosed_iff {F : Ω → H} {μ : Measure Ω}
    {B : ℝ} (hF : StronglyMeasurable F) (hF₀ : ∀ ω, F ω ≠ 0) :
    IsContinuousFusionBesselWithBound (fun ω ↦ spanSingletonClosed 𝕜 (F ω)) (fun ω ↦ ‖F ω‖) μ B ↔
      IsWeakContinuousBesselWithBound 𝕜 F μ B := by
  simp only [isContinuousFusionBesselWithBound_iff, isWeakContinuousBesselWithBound_iff,
    norm_starProjection_spanSingletonClosed_sq]
  refine ⟨fun ⟨_, _, _, hB, hf⟩ ↦ ⟨hF.weaklyMeasurable, hB, hf⟩,
    fun ⟨_, hB, hf⟩ ↦ ⟨stronglyMeasurableSubspace_spanSingletonClosed hF, hF.norm.measurable,
      fun ω ↦ norm_pos_iff.mpr (hF₀ ω), hB, hf⟩⟩

theorem isContinuousFusionBessel_spanSingletonClosed_iff {F : Ω → H} {μ : Measure Ω}
    (hF : StronglyMeasurable F) (hF₀ : ∀ ω, F ω ≠ 0) :
    IsContinuousFusionBessel (fun ω ↦ spanSingletonClosed 𝕜 (F ω)) (fun ω ↦ ‖F ω‖) μ ↔
      IsWeakContinuousBessel 𝕜 F μ :=
  exists_congr fun _ ↦ isContinuousFusionBesselWithBound_spanSingletonClosed_iff hF hF₀

/-- One-dimensional fusion frame equivalence for strongly measurable nonvanishing `F : Ω → H`. -/
theorem isContinuousFusionFrameWithBounds_spanSingletonClosed_iff {F : Ω → H} {μ : Measure Ω}
    {A B : ℝ} (hF : StronglyMeasurable F) (hF₀ : ∀ ω, F ω ≠ 0) :
    IsContinuousFusionFrameWithBounds (fun ω ↦ spanSingletonClosed 𝕜 (F ω))
        (fun ω ↦ ‖F ω‖) μ A B ↔
      IsWeakContinuousFrameWithBounds 𝕜 F μ A B := by
  simp only [isContinuousFusionFrameWithBounds_iff, isWeakContinuousFrameWithBounds_iff,
    norm_starProjection_spanSingletonClosed_sq]
  refine ⟨fun ⟨_, _, _, hA, hAB, hf⟩ ↦ ⟨hF.weaklyMeasurable, hA, hAB, hf⟩,
    fun ⟨_, hA, hAB, hf⟩ ↦ ⟨stronglyMeasurableSubspace_spanSingletonClosed hF, hF.norm.measurable,
      fun ω ↦ norm_pos_iff.mpr (hF₀ ω), hA, hAB, hf⟩⟩

theorem isContinuousFusionFrame_spanSingletonClosed_iff {F : Ω → H} {μ : Measure Ω}
    (hF : StronglyMeasurable F) (hF₀ : ∀ ω, F ω ≠ 0) :
    IsContinuousFusionFrame (fun ω ↦ spanSingletonClosed 𝕜 (F ω)) (fun ω ↦ ‖F ω‖) μ ↔
      IsWeakContinuousFrame 𝕜 F μ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦
    isContinuousFusionFrameWithBounds_spanSingletonClosed_iff hF hF₀

/-- One-dimensional tight fusion frame equivalence. -/
theorem isTightContinuousFusionFrameWithBound_spanSingletonClosed_iff {F : Ω → H}
    {μ : Measure Ω} {A : ℝ} (hF : StronglyMeasurable F) (hF₀ : ∀ ω, F ω ≠ 0) :
    IsTightContinuousFusionFrameWithBound (fun ω ↦ spanSingletonClosed 𝕜 (F ω))
        (fun ω ↦ ‖F ω‖) μ A ↔
      IsTightWeakContinuousFrameWithBound 𝕜 F μ A :=
  isContinuousFusionFrameWithBounds_spanSingletonClosed_iff hF hF₀

theorem isTightContinuousFusionFrame_spanSingletonClosed_iff {F : Ω → H} {μ : Measure Ω}
    (hF : StronglyMeasurable F) (hF₀ : ∀ ω, F ω ≠ 0) :
    IsTightContinuousFusionFrame (fun ω ↦ spanSingletonClosed 𝕜 (F ω)) (fun ω ↦ ‖F ω‖) μ ↔
      IsTightWeakContinuousFrame 𝕜 F μ :=
  exists_congr fun _ ↦ isTightContinuousFusionFrameWithBound_spanSingletonClosed_iff hF hF₀

/-- One-dimensional Parseval fusion frame equivalence. -/
theorem isParsevalContinuousFusionFrame_spanSingletonClosed_iff {F : Ω → H} {μ : Measure Ω}
    (hF : StronglyMeasurable F) (hF₀ : ∀ ω, F ω ≠ 0) :
    IsParsevalContinuousFusionFrame (fun ω ↦ spanSingletonClosed 𝕜 (F ω))
        (fun ω ↦ ‖F ω‖) μ ↔
      IsParsevalWeakContinuousFrame 𝕜 F μ :=
  isContinuousFusionFrameWithBounds_spanSingletonClosed_iff hF hF₀

/-- One-dimensional fusion `μ`-completeness equivalence when `∀ ω, F ω ≠ 0`. -/
theorem isFusionMuComplete_spanSingletonClosed_iff {F : Ω → H} {μ : Measure Ω}
    (hF₀ : ∀ ω, F ω ≠ 0) :
    IsFusionMuComplete (fun ω ↦ spanSingletonClosed 𝕜 (F ω)) μ ↔ IsMuComplete 𝕜 F μ := by
  simp only [isFusionMuComplete_iff, isMuComplete_iff]
  refine forall_congr' fun f ↦ imp_congr_left (eventually_congr (Eventually.of_forall fun ω ↦ ?_))
  have hsq : ‖F ω‖ ^ 2 * ‖(spanSingletonClosed 𝕜 (F ω) : Submodule 𝕜 H).starProjection f‖ ^ 2 =
      ‖⟪F ω, f⟫_𝕜‖ ^ 2 :=
    norm_starProjection_spanSingletonClosed_sq (F ω) f
  have hF_pos : ‖F ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hF₀ ω))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, norm_zero, zero_pow two_ne_zero, mul_zero] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)
  · rw [h, norm_zero, zero_pow two_ne_zero] at hsq
    rcases mul_eq_zero.mp hsq with h0 | hnorm
    · exact (hF_pos h0).elim
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end PettisAndFusionEmbedding

/-! ### Domain-authentic non-vacuity and separation witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Non-tight continuous `(1, 4)`-frame on `EuclideanSpace 𝕜 (Fin 2)` with respect to counting
measure, together with its embedded one-dimensional continuous `(1, 4)`-fusion frame. -/
theorem exists_weakContinuous_frame_and_fusion_witness_euclideanFinTwo :
    ∃ (F : Fin 2 → EuclideanSpace 𝕜 (Fin 2)),
      IsWeakContinuousFrameWithBounds 𝕜 F Measure.count 1 4 ∧
        ¬ IsTightWeakContinuousFrame 𝕜 F Measure.count ∧
        IsContinuousFusionFrameWithBounds (fun i ↦ spanSingletonClosed 𝕜 (F i))
          (fun i ↦ ‖F i‖) Measure.count 1 4 := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.basisFun (Fin 2) 𝕜 0
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.basisFun (Fin 2) 𝕜 1
  let F : Fin 2 → EuclideanSpace 𝕜 (Fin 2) := ![e₀, (2 : 𝕜) • e₁]
  have horth := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal.1 0
  have he₁ : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal.1 1
  have hF₀ : ∀ i : Fin 2, F i ≠ 0 := by
    intro i h; fin_cases i
    · have h0 : ‖e₀‖ = 0 := by simpa [F] using congrArg norm h
      linarith
    · have hnorm : ‖(2 : 𝕜) • e₁‖ = 2 := by rw [norm_smul, he₁, mul_one, RCLike.norm_ofNat]
      have h1 : ‖(2 : 𝕜) • e₁‖ = 0 := by simpa [F] using congrArg norm h
      linarith
  have hF_frame : IsHilbertFrame 𝕜 F 1 4 := by
    refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    have hsum : (∑' i : Fin 2, ‖⟪F i, x⟫_𝕜‖ ^ 2) = ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      have h0 : ⟪F 0, x⟫_𝕜 = x 0 := by
        change ⟪e₀, x⟫_𝕜 = x 0; exact EuclideanSpace.basisFun_inner (Fin 2) 𝕜 x 0
      have h1 : ⟪F 1, x⟫_𝕜 = 2 * x 1 := by
        change ⟪(2 : 𝕜) • e₁, x⟫_𝕜 = 2 * x 1
        rw [inner_smul_left, EuclideanSpace.basisFun_inner (Fin 2) 𝕜 x 1]; simp [map_ofNat]
      rw [h0, h1, norm_mul, RCLike.norm_ofNat, mul_pow]; norm_num
    have hnx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [hsum, hnx]
    exact ⟨by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖],
      by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩
  have hF_cont : IsWeakContinuousFrameWithBounds 𝕜 F Measure.count 1 4 :=
    isWeakContinuousFrameWithBounds_count_iff.mpr hF_frame
  have hF_nontight : ¬ IsTightWeakContinuousFrame 𝕜 F Measure.count := by
    rintro ⟨A, hA⟩
    rw [isTightWeakContinuousFrameWithBound_count_iff, isTightFrame_iff, isHilbertFrame_iff] at hA
    have h0 := (hA.2.2 e₀).2; have h1 := (hA.2.2 e₁).2
    have hs0 : (∑' i : Fin 2, ‖⟪F i, e₀⟫_𝕜‖ ^ 2) = 1 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      have ha : ⟪F 0, e₀⟫_𝕜 = 1 := horth 0 0
      have hb : ⟪F 1, e₀⟫_𝕜 = 0 := by
        change ⟪(2 : 𝕜) • e₁, e₀⟫_𝕜 = 0; rw [inner_smul_left, horth 1 0]; simp
      rw [ha, hb]; norm_num
    have hs1 : (∑' i : Fin 2, ‖⟪F i, e₁⟫_𝕜‖ ^ 2) = 4 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      have ha : ⟪F 0, e₁⟫_𝕜 = 0 := horth 0 1
      have hb : ⟪F 1, e₁⟫_𝕜 = 2 := by
        change ⟪(2 : 𝕜) • e₁, e₁⟫_𝕜 = 2; rw [inner_smul_left, horth 1 1]; simp [map_ofNat]
      rw [ha, hb, RCLike.norm_ofNat]; norm_num
    rw [hs0, he₀] at h0; rw [hs1, he₁] at h1; linarith
  have hF_sm : StronglyMeasurable F := StronglyMeasurable.of_discrete
  exact ⟨F, hF_cont, hF_nontight,
    (isContinuousFusionFrameWithBounds_spanSingletonClosed_iff hF_sm hF₀).mpr hF_cont⟩

/-- Constant nonzero family `ℕ → EuclideanSpace 𝕜 (Fin 2)` fails `IsWeakContinuousBessel` for
`Measure.count`. -/
theorem not_isWeakContinuousBessel_const_nat :
    ¬ IsWeakContinuousBessel 𝕜 (fun _ : ℕ ↦ EuclideanSpace.basisFun (Fin 2) 𝕜 0) Measure.count := by
  rintro ⟨B, hB⟩
  have hbf : IsBesselFamily 𝕜 (fun _ : ℕ ↦ EuclideanSpace.basisFun (Fin 2) 𝕜 0) B :=
    isWeakContinuousBesselWithBound_count_iff.mp hB
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.basisFun (Fin 2) 𝕜 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal.1 0
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [e₀, inner_self_eq_norm_sq, he₀] using hbf.summable e₀
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Parseval witness `(e₀, e₁)` and non-complete `1`-Bessel witness `(e₀, 0)` on
`EuclideanSpace 𝕜 (Fin 2)` with `Measure.count`. -/
theorem exists_parseval_and_noncomplete_weakContinuousBessel_witness_euclideanFinTwo :
    IsParsevalWeakContinuousFrame 𝕜 (EuclideanSpace.basisFun (Fin 2) 𝕜) Measure.count ∧
      IsWeakContinuousBesselWithBound 𝕜
          ![EuclideanSpace.basisFun (Fin 2) 𝕜 0, (0 : EuclideanSpace 𝕜 (Fin 2))]
          Measure.count 1 ∧
        ¬ IsMuComplete 𝕜
          ![EuclideanSpace.basisFun (Fin 2) 𝕜 0, (0 : EuclideanSpace 𝕜 (Fin 2))]
          Measure.count := by
  let b := EuclideanSpace.basisFun (Fin 2) 𝕜
  have hb_pars : IsParsevalWeakContinuousFrame 𝕜 b Measure.count := by
    rw [isParsevalWeakContinuousFrame_count_iff]
    simpa [b.coe_toHilbertBasis] using b.toHilbertBasis.isParsevalFrame
  let F₀ : Fin 2 → EuclideanSpace 𝕜 (Fin 2) := ![b 0, 0]
  have hF₀_bes : IsWeakContinuousBesselWithBound 𝕜 F₀ Measure.count 1 := by
    rw [isWeakContinuousBesselWithBound_count_iff, isBesselFamily_iff]
    refine ⟨zero_le_one, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_two]
    have h0 : ⟪F₀ 0, x⟫_𝕜 = x 0 := EuclideanSpace.basisFun_inner (Fin 2) 𝕜 x 0
    have h1 : ⟪F₀ 1, x⟫_𝕜 = 0 := by change ⟪(0 : EuclideanSpace 𝕜 (Fin 2)), x⟫_𝕜 = 0; simp
    have hnx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [h0, h1, hnx, norm_zero, zero_pow two_ne_zero, add_zero, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg ‖x 1‖)
  have hF₀_ncomp : ¬ IsMuComplete 𝕜 F₀ Measure.count := by
    rw [isMuComplete_count_iff]
    intro h
    have hb1 : b 1 = 0 := h (b 1) fun i ↦ by
      fin_cases i
      · exact (orthonormal_iff_ite.mp b.orthonormal) 0 1
      · change ⟪(0 : EuclideanSpace 𝕜 (Fin 2)), b 1⟫_𝕜 = 0; simp
    have hn : ‖b 1‖ = 1 := b.orthonormal.1 1
    rw [hb1, norm_zero] at hn; exact zero_ne_one hn
  exact ⟨hb_pars, hF₀_bes, hF₀_ncomp⟩

end Witnesses

end InnerProductSpace
