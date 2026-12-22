module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.ContinuousFrame.DirectIntegral
public import PaperLib.Analysis.GeneralizedFrame.Defs
public import PaperLib.Analysis.GeneralizedFrame.Shift

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Continuous Frames, Continuous $L$-Frames, and Continuous Generalized Frames

Definitions, structural bridges, and domain-authentic infinite-dimensional witnesses for weak
measurability (`IsWeaklyMeasurableInner`), continuous Bessel families, continuous frames, tight and
Parseval continuous frames, continuous $L$-frames, continuous $g$-Bessel families, continuous
$g$-frames, tight and Parseval continuous $g$-frames, continuous $L$-$g$-frames, and Dixmier weakly
measurable operator families over an `RCLike` scalar field `𝕜`.

## Main declarations

- Weak measurability (`InnerProductSpace`):
  `IsWeaklyMeasurableInner`, `isWeaklyMeasurableInner_def`, `isWeaklyMeasurableInner_iff`,
  `isWeaklyMeasurableInner_iff_inner_left`,
  `IsWeaklyMeasurableInner.aestronglyMeasurable_inner_right`,
  `IsWeaklyMeasurableInner.aestronglyMeasurable_inner_left`,
  `IsWeaklyMeasurableInner.comp_clm`.
- Classical continuous frames & continuous $L$-frames (`InnerProductSpace`):
  `IsContinuousBesselWithBound`, `IsContinuousBessel`, `IsContinuousFrameWithBounds`,
  `IsContinuousFrame`, `IsTightContinuousFrameWithBound`, `IsTightContinuousFrame`,
  `IsParsevalContinuousFrame`, `IsContinuousLFrameWithBounds`, `IsContinuousLFrame`.
- Continuous $g$-frames, continuous $L$-$g$-frames & measurability (`InnerProductSpace`):
  `IsContinuousGBesselWithBound`, `IsContinuousGBessel`, `IsContinuousGFrameWithBounds`,
  `IsContinuousGFrame`, `IsTightContinuousGFrameWithBound`, `IsTightContinuousGFrame`,
  `IsParsevalContinuousGFrame`, `IsContinuousLGFrameWithBounds`, `IsContinuousLGFrame`,
  `IsMeasurableGFamily`, `IsMeasurableContinuousGBessel`,
  `IsMeasurableGFamily.isSquareIntegrableFiberSection_apply`.
- Scalar, counting-measure, and operator bridges (`InnerProductSpace`):
  `isContinuousGBesselWithBound_scalarGFamily_iff`,
  `isContinuousGFrameWithBounds_scalarGFamily_iff`,
  `isContinuousLGFrameWithBounds_scalarGFamily_iff`,
  `isContinuousGBesselWithBound_count_iff`, `isContinuousGFrameWithBounds_count_iff`,
  `isTightContinuousGFrameWithBound_count_iff`, `isParsevalContinuousGFrame_count_iff`,
  `IsContinuousGFrameWithBounds.isContinuousLGFrameWithBounds_id`,
  `isContinuousLGFrameWithBounds_id_iff`,
  `IsContinuousLGFrameWithBounds.isContinuousGFrameWithBounds_of_bound_below`,
  `IsContinuousLGFrameWithBounds.isContinuousGFrameWithBounds_of_isUnit`.
- Non-degenerate infinite-dimensional continuous witness & negative witness (`InnerProductSpace`):
  `lpTailProj`, `isClosed_range_lpTailProj`, `not_isUnit_lpTailProj`,
  `exists_measurable_isContinuousLGFrameWithBounds_lp_Icc`, `not_isContinuousGFrame_zero`.

## References

* Hafida Massit, Mohamed Rossafi, Choonkil Park, *Weaving continuous generalized frames for
  operators*, arXiv:2401.00969 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Weak measurability -/

section WeakMeasurability

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

variable (𝕜) in
/-- `X : Ω → H` is weakly measurable over `𝕜` if `ω ↦ ⟪f, X ω⟫_𝕜` is measurable for all `f`. -/
@[expose]
def IsWeaklyMeasurableInner (X : Ω → H) : Prop := ∀ f : H, Measurable (fun ω ↦ ⟪f, X ω⟫_𝕜)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsWeaklyMeasurableInner`. -/
theorem isWeaklyMeasurableInner_def (X : Ω → H) :
    IsWeaklyMeasurableInner 𝕜 X = (∀ f : H, Measurable (fun ω ↦ ⟪f, X ω⟫_𝕜)) := rfl

/-- Characterization of `InnerProductSpace.IsWeaklyMeasurableInner`. -/
@[simp, grind =] theorem isWeaklyMeasurableInner_iff {X : Ω → H} :
    IsWeaklyMeasurableInner 𝕜 X ↔ ∀ f : H, Measurable (fun ω ↦ ⟪f, X ω⟫_𝕜) := Iff.rfl

/-- Weak measurability in the right slot is equivalent to measurability of `ω ↦ ⟪X ω, f⟫_𝕜`. -/
theorem isWeaklyMeasurableInner_iff_inner_left {X : Ω → H} :
    IsWeaklyMeasurableInner 𝕜 X ↔ ∀ f : H, Measurable (fun ω ↦ ⟪X ω, f⟫_𝕜) := by
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · have he : (fun ω ↦ ⟪X ω, f⟫_𝕜) = fun ω ↦ starRingEnd 𝕜 ⟪f, X ω⟫_𝕜 := by
      ext; rw [inner_conj_symm]
    exact he ▸ RCLike.continuous_conj.measurable.comp (h f)
  · have he : (fun ω ↦ ⟪f, X ω⟫_𝕜) = fun ω ↦ starRingEnd 𝕜 ⟪X ω, f⟫_𝕜 := by
      ext; rw [inner_conj_symm]
    exact he ▸ RCLike.continuous_conj.measurable.comp (h f)

/-- Almost-everywhere strong measurability of `ω ↦ ⟪f, X ω⟫_𝕜` from weak measurability. -/
theorem IsWeaklyMeasurableInner.aestronglyMeasurable_inner_right {X : Ω → H}
    (hX : IsWeaklyMeasurableInner 𝕜 X) (μ : Measure Ω) (f : H) :
    AEStronglyMeasurable (fun ω ↦ ⟪f, X ω⟫_𝕜) μ := (hX f).aestronglyMeasurable

/-- Almost-everywhere strong measurability of `ω ↦ ⟪X ω, f⟫_𝕜` from weak measurability. -/
theorem IsWeaklyMeasurableInner.aestronglyMeasurable_inner_left {X : Ω → H}
    (hX : IsWeaklyMeasurableInner 𝕜 X) (μ : Measure Ω) (f : H) :
    AEStronglyMeasurable (fun ω ↦ ⟪X ω, f⟫_𝕜) μ :=
  (isWeaklyMeasurableInner_iff_inner_left.mp hX f).aestronglyMeasurable

/-- Postcomposing a weakly measurable family with a CLM preserves weak measurability. -/
theorem IsWeaklyMeasurableInner.comp_clm {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace 𝕜 H₂] {X : Ω → H} (hX : IsWeaklyMeasurableInner 𝕜 X) (T : H →L[𝕜] H₂) :
    IsWeaklyMeasurableInner 𝕜 (fun ω ↦ T (X ω)) := by
  intro g; let phi : H →L[𝕜] 𝕜 := (_root_.innerSL 𝕜 g).comp T
  let yhat : UniformSpace.Completion H :=
    (InnerProductSpace.toDual 𝕜 (UniformSpace.Completion H)).symm phi.fromCompletion
  have hcl : yhat ∈ closure (Set.range ((↑) : H → UniformSpace.Completion H)) :=
    (UniformSpace.Completion.denseRange_coe (α := H)).closure_range ▸ Set.mem_univ _
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl; choose y hy using hu_mem
  have hy_lim : Tendsto (fun n ↦ (y n : UniformSpace.Completion H)) atTop (𝓝 yhat) := by
    simpa [hy] using hu_lim
  refine measurable_of_tendsto_metrizable (fun n ↦ hX (y n)) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hlim : Tendsto (fun n ↦ ⟪(y n : UniformSpace.Completion H),
      (X ω : UniformSpace.Completion H)⟫_𝕜) atTop (𝓝 ⟪yhat, (X ω : UniformSpace.Completion H)⟫_𝕜) :=
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hy_lim
  have hval : ⟪yhat, (X ω : UniformSpace.Completion H)⟫_𝕜 = ⟪g, T (X ω)⟫_𝕜 := by simp [yhat, phi]
  simpa [UniformSpace.Completion.inner_coe, hval] using hlim

end WeakMeasurability

/-! ### Classical continuous Bessel families, continuous frames, and continuous $L$-frames -/

section ContinuousVectorFrames

variable (𝕜 : Type*) [RCLike 𝕜]
variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [MeasurableSpace A]

/-- A vector family `F : A → H` is a **continuous `B`-Bessel family** over `(A, μ)` if `0 ≤ B` and,
for all `f : H`, `ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2` is `μ`-integrable with integral at most `B * ‖f‖ ^ 2`. -/
@[expose]
def IsContinuousBesselWithBound (μ : Measure A) (F : A → H) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
    (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsContinuousBesselWithBound`. -/
theorem isContinuousBesselWithBound_def (μ : Measure A) (F : A → H) (B : ℝ) :
    IsContinuousBesselWithBound 𝕜 μ F B =
      (0 ≤ B ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
        (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

variable {𝕜}

/-- Characterization of `InnerProductSpace.IsContinuousBesselWithBound`. -/
@[simp, grind =]
theorem isContinuousBesselWithBound_iff {μ : Measure A} {F : A → H} {B : ℝ} :
    IsContinuousBesselWithBound 𝕜 μ F B ↔
      0 ≤ B ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
        (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Nonnegativity of the upper bound `B` for a continuous `B`-Bessel family. -/
theorem IsContinuousBesselWithBound.nonneg {μ : Measure A} {F : A → H} {B : ℝ}
    (hF : IsContinuousBesselWithBound 𝕜 μ F B) : 0 ≤ B := hF.1

/-- Integrability of `ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2` for a continuous `B`-Bessel family. -/
theorem IsContinuousBesselWithBound.integrable {μ : Measure A} {F : A → H} {B : ℝ}
    (hF : IsContinuousBesselWithBound 𝕜 μ F B) (f : H) :
    Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ := (hF.2 f).1

/-- Upper Bessel inequality `(∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2`. -/
theorem IsContinuousBesselWithBound.integral_le {μ : Measure A} {F : A → H} {B : ℝ}
    (hF : IsContinuousBesselWithBound 𝕜 μ F B) (f : H) :
    (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := (hF.2 f).2

/-- Monotonicity in the Bessel bound `B ≤ B'`. -/
theorem IsContinuousBesselWithBound.mono {μ : Measure A} {F : A → H} {B B' : ℝ}
    (hF : IsContinuousBesselWithBound 𝕜 μ F B) (hBB' : B ≤ B') :
    IsContinuousBesselWithBound 𝕜 μ F B' :=
  ⟨hF.nonneg.trans hBB', fun f ↦
    ⟨hF.integrable f,
      (hF.integral_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

variable (𝕜) in
/-- A vector family `F : A → H` is a **continuous Bessel family** over `(A, μ)` if it admits some
Bessel bound `B ≥ 0`. -/
@[expose]
def IsContinuousBessel (μ : Measure A) (F : A → H) : Prop :=
  ∃ B, IsContinuousBesselWithBound 𝕜 μ F B

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsContinuousBessel`. -/
theorem isContinuousBessel_def (μ : Measure A) (F : A → H) :
    IsContinuousBessel 𝕜 μ F = ∃ B, IsContinuousBesselWithBound 𝕜 μ F B := rfl

/-- Characterization of `InnerProductSpace.IsContinuousBessel`. -/
@[simp, grind =]
theorem isContinuousBessel_iff {μ : Measure A} {F : A → H} :
    IsContinuousBessel 𝕜 μ F ↔ ∃ B, IsContinuousBesselWithBound 𝕜 μ F B := Iff.rfl

/-- Every continuous `B`-Bessel family is a continuous Bessel family. -/
theorem IsContinuousBesselWithBound.isContinuousBessel {μ : Measure A} {F : A → H} {B : ℝ}
    (hF : IsContinuousBesselWithBound 𝕜 μ F B) :
    IsContinuousBessel 𝕜 μ F := ⟨B, hF⟩

/-- Integrability of `ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2` for any continuous Bessel family. -/
theorem IsContinuousBessel.integrable {μ : Measure A} {F : A → H}
    (hF : IsContinuousBessel 𝕜 μ F) (f : H) : Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ :=
  let ⟨_, hB⟩ := hF; hB.integrable f

variable (𝕜) in
/-- A vector family `F : A → H` is a **continuous `(a, b)`-frame** over `(A, μ)` if `0 < a ≤ b` and,
for all `f : H`, `ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2` is `μ`-integrable with integral in
`[a * ‖f‖ ^ 2, b * ‖f‖ ^ 2]`. -/
@[expose]
def IsContinuousFrameWithBounds (μ : Measure A) (F : A → H) (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
    a * ‖f‖ ^ 2 ≤ (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ∧ (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsContinuousFrameWithBounds`. -/
theorem isContinuousFrameWithBounds_def (μ : Measure A) (F : A → H) (a b : ℝ) :
    IsContinuousFrameWithBounds 𝕜 μ F a b =
      (0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
        a * ‖f‖ ^ 2 ≤ (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ∧
          (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2) := rfl

/-- Characterization of `InnerProductSpace.IsContinuousFrameWithBounds`. -/
@[simp, grind =]
theorem isContinuousFrameWithBounds_iff {μ : Measure A} {F : A → H} {a b : ℝ} :
    IsContinuousFrameWithBounds 𝕜 μ F a b ↔
      0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
        a * ‖f‖ ^ 2 ≤ (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ∧
          (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := Iff.rfl

/-- Positivity of the lower bound `a` for a continuous `(a, b)`-frame. -/
theorem IsContinuousFrameWithBounds.lower_pos {μ : Measure A} {F : A → H} {a b : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) : 0 < a := hF.1

/-- Ordering `a ≤ b` of continuous frame bounds. -/
theorem IsContinuousFrameWithBounds.le {μ : Measure A} {F : A → H} {a b : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) : a ≤ b := hF.2.1

/-- Positivity of the upper bound `b` for a continuous `(a, b)`-frame. -/
theorem IsContinuousFrameWithBounds.upper_pos {μ : Measure A} {F : A → H} {a b : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) : 0 < b := hF.1.trans_le hF.2.1

/-- Integrability of `ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2` for a continuous `(a, b)`-frame. -/
theorem IsContinuousFrameWithBounds.integrable {μ : Measure A} {F : A → H} {a b : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) (f : H) :
    Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ := (hF.2.2 f).1

/-- Lower frame inequality `a * ‖f‖ ^ 2 ≤ ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsContinuousFrameWithBounds.lower_le {μ : Measure A} {F : A → H} {a b : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) (f : H) :
    a * ‖f‖ ^ 2 ≤ ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ := (hF.2.2 f).2.1

/-- Upper frame inequality `(∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2`. -/
theorem IsContinuousFrameWithBounds.le_upper {μ : Measure A} {F : A → H} {a b : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) (f : H) :
    (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := (hF.2.2 f).2.2

/-- Every continuous `(a, b)`-frame is a continuous `b`-Bessel family. -/
theorem IsContinuousFrameWithBounds.isContinuousBesselWithBound {μ : Measure A} {F : A → H}
    {a b : ℝ} (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) :
    IsContinuousBesselWithBound 𝕜 μ F b :=
  ⟨hF.upper_pos.le, fun f ↦ ⟨hF.integrable f, hF.le_upper f⟩⟩

/-- Widening continuous frame bounds to `0 < a' ≤ a` and `b ≤ b'`. -/
theorem IsContinuousFrameWithBounds.mono {μ : Measure A} {F : A → H} {a b a' b' : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) (ha' : 0 < a') (haa' : a' ≤ a) (hbb' : b ≤ b') :
    IsContinuousFrameWithBounds 𝕜 μ F a' b' :=
  ⟨ha', haa'.trans (hF.le.trans hbb'), fun f ↦
    ⟨hF.integrable f,
      (mul_le_mul_of_nonneg_right haa' (sq_nonneg ‖f‖)).trans (hF.lower_le f),
      (hF.le_upper f).trans (mul_le_mul_of_nonneg_right hbb' (sq_nonneg ‖f‖))⟩⟩

/-- Almost-everywhere totality: if `⟪F ς, f⟫_𝕜 = 0` for `μ`-a.e. `ς`, then `f = 0`. -/
theorem IsContinuousFrameWithBounds.eq_zero_of_ae_inner_eq_zero {μ : Measure A} {F : A → H}
    {a b : ℝ} (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) {f : H}
    (hf : ∀ᵐ ς ∂μ, ⟪F ς, f⟫_𝕜 = 0) : f = 0 := by
  have hzero : ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ = 0 := by
    calc ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ
        = ∫ _ς, (0 : ℝ) ∂μ := integral_congr_ae (hf.mono fun ς hς ↦ by simp [hς])
      _ = 0 := integral_zero _ _
  have hle : a * ‖f‖ ^ 2 ≤ 0 := hzero ▸ hF.lower_le f
  have hsq : ‖f‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hF.lower_pos
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖f‖)))

variable (𝕜) in
/-- A vector family `F : A → H` is a **continuous frame** over `(A, μ)` if it admits frame bounds
`0 < a ≤ b`. -/
@[expose]
def IsContinuousFrame (μ : Measure A) (F : A → H) : Prop :=
  ∃ a b, IsContinuousFrameWithBounds 𝕜 μ F a b

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsContinuousFrame`. -/
theorem isContinuousFrame_def (μ : Measure A) (F : A → H) :
    IsContinuousFrame 𝕜 μ F = ∃ a b, IsContinuousFrameWithBounds 𝕜 μ F a b := rfl

/-- Characterization of `InnerProductSpace.IsContinuousFrame`. -/
@[simp, grind =]
theorem isContinuousFrame_iff {μ : Measure A} {F : A → H} :
    IsContinuousFrame 𝕜 μ F ↔ ∃ a b, IsContinuousFrameWithBounds 𝕜 μ F a b := Iff.rfl

/-- Every continuous `(a, b)`-frame is a continuous frame. -/
theorem IsContinuousFrameWithBounds.isContinuousFrame {μ : Measure A} {F : A → H} {a b : ℝ}
    (hF : IsContinuousFrameWithBounds 𝕜 μ F a b) :
    IsContinuousFrame 𝕜 μ F := ⟨a, b, hF⟩

/-- Every continuous frame is a continuous Bessel family. -/
theorem IsContinuousFrame.isContinuousBessel {μ : Measure A} {F : A → H}
    (hF : IsContinuousFrame 𝕜 μ F) : IsContinuousBessel 𝕜 μ F :=
  let ⟨_, _, hab⟩ := hF; hab.isContinuousBesselWithBound.isContinuousBessel

variable (𝕜) in
/-- An `a`-tight continuous frame is a continuous `(a, a)`-frame. -/
@[expose]
def IsTightContinuousFrameWithBound (μ : Measure A) (F : A → H) (a : ℝ) : Prop :=
  IsContinuousFrameWithBounds 𝕜 μ F a a

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsTightContinuousFrameWithBound`. -/
theorem isTightContinuousFrameWithBound_def (μ : Measure A) (F : A → H) (a : ℝ) :
    IsTightContinuousFrameWithBound 𝕜 μ F a = IsContinuousFrameWithBounds 𝕜 μ F a a := rfl

/-- Characterization of `InnerProductSpace.IsTightContinuousFrameWithBound`. -/
@[simp, grind =]
theorem isTightContinuousFrameWithBound_iff {μ : Measure A} {F : A → H} {a : ℝ} :
    IsTightContinuousFrameWithBound 𝕜 μ F a ↔ IsContinuousFrameWithBounds 𝕜 μ F a a := Iff.rfl

/-- Exact energy identity `(∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) = a * ‖f‖ ^ 2` for an `a`-tight continuous
frame. -/
theorem IsTightContinuousFrameWithBound.integral_eq {μ : Measure A} {F : A → H} {a : ℝ}
    (hF : IsTightContinuousFrameWithBound 𝕜 μ F a) (f : H) :
    (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) = a * ‖f‖ ^ 2 :=
  le_antisymm (hF.le_upper f) (hF.lower_le f)

variable (𝕜) in
/-- A vector family `F : A → H` is a **tight continuous frame** if it is `a`-tight for some
`a > 0`. -/
@[expose]
def IsTightContinuousFrame (μ : Measure A) (F : A → H) : Prop :=
  ∃ a, IsTightContinuousFrameWithBound 𝕜 μ F a

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsTightContinuousFrame`. -/
theorem isTightContinuousFrame_def (μ : Measure A) (F : A → H) :
    IsTightContinuousFrame 𝕜 μ F = ∃ a, IsTightContinuousFrameWithBound 𝕜 μ F a := rfl

/-- Characterization of `InnerProductSpace.IsTightContinuousFrame`. -/
@[simp, grind =]
theorem isTightContinuousFrame_iff {μ : Measure A} {F : A → H} :
    IsTightContinuousFrame 𝕜 μ F ↔ ∃ a, IsTightContinuousFrameWithBound 𝕜 μ F a := Iff.rfl

variable (𝕜) in
/-- A **Parseval continuous frame** is a continuous `(1, 1)`-frame. -/
@[expose]
def IsParsevalContinuousFrame (μ : Measure A) (F : A → H) : Prop :=
  IsContinuousFrameWithBounds 𝕜 μ F 1 1

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsParsevalContinuousFrame`. -/
theorem isParsevalContinuousFrame_def (μ : Measure A) (F : A → H) :
    IsParsevalContinuousFrame 𝕜 μ F = IsContinuousFrameWithBounds 𝕜 μ F 1 1 := rfl

/-- Characterization of `InnerProductSpace.IsParsevalContinuousFrame`. -/
@[simp, grind =]
theorem isParsevalContinuousFrame_iff {μ : Measure A} {F : A → H} :
    IsParsevalContinuousFrame 𝕜 μ F ↔ IsContinuousFrameWithBounds 𝕜 μ F 1 1 := Iff.rfl

/-- Parseval identity `(∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) = ‖f‖ ^ 2` for a Parseval continuous frame. -/
theorem IsParsevalContinuousFrame.integral_eq {μ : Measure A} {F : A → H}
    (hF : IsParsevalContinuousFrame 𝕜 μ F) (f : H) :
    (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simpa using IsTightContinuousFrameWithBound.integral_eq hF f

section ContinuousLFrames

variable [CompleteSpace H]

variable (𝕜) in
/-- Given `L : H →L[𝕜] H` on a Hilbert space `H`, `F : A → H` is a **continuous `(a, b)`-`L`-frame**
over `(A, μ)` if `0 < a ≤ b` and, for every `f : H`, `ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2` is `μ`-integrable with
`a * ‖L.adjoint f‖ ^ 2 ≤ ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖f‖ ^ 2`. -/
@[expose]
def IsContinuousLFrameWithBounds (μ : Measure A) (L : H →L[𝕜] H) (F : A → H) (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
    a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ∧
      (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsContinuousLFrameWithBounds`. -/
theorem isContinuousLFrameWithBounds_def (μ : Measure A) (L : H →L[𝕜] H) (F : A → H) (a b : ℝ) :
    IsContinuousLFrameWithBounds 𝕜 μ L F a b =
      (0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
        a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ∧
          (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2) := rfl

/-- Characterization of `InnerProductSpace.IsContinuousLFrameWithBounds`. -/
@[simp, grind =]
theorem isContinuousLFrameWithBounds_iff {μ : Measure A} {L : H →L[𝕜] H} {F : A → H} {a b : ℝ} :
    IsContinuousLFrameWithBounds 𝕜 μ L F a b ↔
      0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ ∧
        a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ∧
          (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := Iff.rfl

/-- Positivity of the lower bound `a` for a continuous `(a, b)`-`L`-frame. -/
theorem IsContinuousLFrameWithBounds.lower_pos {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    {a b : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) : 0 < a := hF.1

/-- Ordering `a ≤ b` for a continuous `(a, b)`-`L`-frame. -/
theorem IsContinuousLFrameWithBounds.le {μ : Measure A} {L : H →L[𝕜] H} {F : A → H} {a b : ℝ}
    (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) : a ≤ b := hF.2.1

/-- Positivity of the upper bound `b` for a continuous `(a, b)`-`L`-frame. -/
theorem IsContinuousLFrameWithBounds.upper_pos {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    {a b : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) : 0 < b := hF.1.trans_le hF.2.1

/-- Integrability of `ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2` for a continuous `(a, b)`-`L`-frame. -/
theorem IsContinuousLFrameWithBounds.integrable {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    {a b : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) (f : H) :
    Integrable (fun ς ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ := (hF.2.2 f).1

/-- Lower `L`-frame inequality `a * ‖L.adjoint f‖ ^ 2 ≤ ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsContinuousLFrameWithBounds.lower_le {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    {a b : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) (f : H) :
    a * ‖L.adjoint f‖ ^ 2 ≤ ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ := (hF.2.2 f).2.1

/-- Upper `L`-frame inequality `(∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2`. -/
theorem IsContinuousLFrameWithBounds.le_upper {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    {a b : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) (f : H) :
    (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := (hF.2.2 f).2.2

/-- Every continuous `(a, b)`-`L`-frame is a continuous `b`-Bessel family. -/
theorem IsContinuousLFrameWithBounds.isContinuousBesselWithBound {μ : Measure A} {L : H →L[𝕜] H}
    {F : A → H} {a b : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) :
    IsContinuousBesselWithBound 𝕜 μ F b :=
  ⟨hF.upper_pos.le, fun f ↦ ⟨hF.integrable f, hF.le_upper f⟩⟩

/-- Widening continuous `L`-frame bounds to `0 < a' ≤ a` and `b ≤ b'`. -/
theorem IsContinuousLFrameWithBounds.mono {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    {a b a' b' : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b)
    (ha' : 0 < a') (haa' : a' ≤ a) (hbb' : b ≤ b') :
    IsContinuousLFrameWithBounds 𝕜 μ L F a' b' :=
  ⟨ha', haa'.trans (hF.le.trans hbb'), fun f ↦
    ⟨hF.integrable f,
      (mul_le_mul_of_nonneg_right haa' (sq_nonneg _)).trans (hF.lower_le f),
      (hF.le_upper f).trans (mul_le_mul_of_nonneg_right hbb' (sq_nonneg _))⟩⟩

variable (𝕜) in
/-- `F : A → H` is a **continuous `L`-frame** over `(A, μ)` if it admits bounds `0 < a ≤ b`. -/
@[expose]
def IsContinuousLFrame (μ : Measure A) (L : H →L[𝕜] H) (F : A → H) : Prop :=
  ∃ a b, IsContinuousLFrameWithBounds 𝕜 μ L F a b

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsContinuousLFrame`. -/
theorem isContinuousLFrame_def (μ : Measure A) (L : H →L[𝕜] H) (F : A → H) :
    IsContinuousLFrame 𝕜 μ L F = ∃ a b, IsContinuousLFrameWithBounds 𝕜 μ L F a b := rfl

/-- Characterization of `InnerProductSpace.IsContinuousLFrame`. -/
@[simp, grind =]
theorem isContinuousLFrame_iff {μ : Measure A} {L : H →L[𝕜] H} {F : A → H} :
    IsContinuousLFrame 𝕜 μ L F ↔ ∃ a b, IsContinuousLFrameWithBounds 𝕜 μ L F a b := Iff.rfl

/-- Every continuous `(a, b)`-`L`-frame is a continuous `L`-frame. -/
theorem IsContinuousLFrameWithBounds.isContinuousLFrame {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    {a b : ℝ} (hF : IsContinuousLFrameWithBounds 𝕜 μ L F a b) :
    IsContinuousLFrame 𝕜 μ L F := ⟨a, b, hF⟩

/-- Every continuous `L`-frame is a continuous Bessel family. -/
theorem IsContinuousLFrame.isContinuousBessel {μ : Measure A} {L : H →L[𝕜] H} {F : A → H}
    (hF : IsContinuousLFrame 𝕜 μ L F) : IsContinuousBessel 𝕜 μ F :=
  let ⟨_, _, hab⟩ := hF; hab.isContinuousBesselWithBound.isContinuousBessel

end ContinuousLFrames

end ContinuousVectorFrames

/-! ### Continuous $g$-Bessel families, continuous $g$-frames, and continuous $L$-$g$-frames -/

section ContinuousGFrames

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- An operator family `χ : ∀ ς : A, H →L[𝕜] K ς` is a **continuous `B`-$g$-Bessel family** over
`(A, μ)` if `0 ≤ B` and, for every `f : H`, `ς ↦ ‖χ ς f‖ ^ 2` is `μ`-integrable with integral at
most `B * ‖f‖ ^ 2`. -/
@[expose]
def IsContinuousGBesselWithBound (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsContinuousGBesselWithBound`. -/
theorem isContinuousGBesselWithBound_def (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) (B : ℝ) :
    IsContinuousGBesselWithBound μ χ B =
      (0 ≤ B ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
        (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

/-- Characterization of `InnerProductSpace.IsContinuousGBesselWithBound`. -/
@[simp, grind =]
theorem isContinuousGBesselWithBound_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ} :
    IsContinuousGBesselWithBound μ χ B ↔
      0 ≤ B ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
        (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Nonnegativity of the upper bound `B` for a continuous `B`-$g$-Bessel family. -/
theorem IsContinuousGBesselWithBound.nonneg {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hχ : IsContinuousGBesselWithBound μ χ B) : 0 ≤ B := hχ.1

/-- Integrability of `ς ↦ ‖χ ς f‖ ^ 2` for a continuous `B`-$g$-Bessel family. -/
theorem IsContinuousGBesselWithBound.integrable {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hχ : IsContinuousGBesselWithBound μ χ B) (f : H) :
    Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ := (hχ.2 f).1

/-- Upper Bessel inequality `(∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2`. -/
theorem IsContinuousGBesselWithBound.integral_le {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hχ : IsContinuousGBesselWithBound μ χ B) (f : H) :
    (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := (hχ.2 f).2

/-- Monotonicity in the Bessel bound `B ≤ B'`. -/
theorem IsContinuousGBesselWithBound.mono {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B B' : ℝ}
    (hχ : IsContinuousGBesselWithBound μ χ B) (hBB' : B ≤ B') :
    IsContinuousGBesselWithBound μ χ B' :=
  ⟨hχ.nonneg.trans hBB', fun f ↦
    ⟨hχ.integrable f,
      (hχ.integral_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- Restriction of a continuous `B`-$g$-Bessel family to a subset `J : Set A`. -/
theorem IsContinuousGBesselWithBound.restrict {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hχ : IsContinuousGBesselWithBound μ χ B) (J : Set A) :
    IsContinuousGBesselWithBound (μ.restrict J) χ B := by
  refine ⟨hχ.nonneg, fun f ↦ ⟨(hχ.integrable f).integrableOn, ?_⟩⟩
  exact (setIntegral_le_integral (hχ.integrable f)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans (hχ.integral_le f)

/-- An operator family `χ` is a **continuous $g$-Bessel family** if it admits some bound `B ≥ 0`. -/
@[expose]
def IsContinuousGBessel (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∃ B, IsContinuousGBesselWithBound μ χ B

/-- Definitional equation for `InnerProductSpace.IsContinuousGBessel`. -/
theorem isContinuousGBessel_def (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsContinuousGBessel μ χ = ∃ B, IsContinuousGBesselWithBound μ χ B := rfl

/-- Characterization of `InnerProductSpace.IsContinuousGBessel`. -/
@[simp, grind =]
theorem isContinuousGBessel_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsContinuousGBessel μ χ ↔ ∃ B, IsContinuousGBesselWithBound μ χ B := Iff.rfl

/-- Every continuous `B`-$g$-Bessel family is a continuous $g$-Bessel family. -/
theorem IsContinuousGBesselWithBound.isContinuousGBessel {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ} (hχ : IsContinuousGBesselWithBound μ χ B) :
    IsContinuousGBessel μ χ := ⟨B, hχ⟩

/-- Integrability of `ς ↦ ‖χ ς f‖ ^ 2` for any continuous $g$-Bessel family. -/
theorem IsContinuousGBessel.integrable {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    (hχ : IsContinuousGBessel μ χ) (f : H) : Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ :=
  let ⟨_, hB⟩ := hχ; hB.integrable f

/-- An operator family `χ : ∀ ς : A, H →L[𝕜] K ς` is a **continuous `(a, b)`-$g$-frame** over
`(A, μ)` if `0 < a ≤ b` and, for every `f : H`, `ς ↦ ‖χ ς f‖ ^ 2` is `μ`-integrable with integral
in `[a * ‖f‖ ^ 2, b * ‖f‖ ^ 2]`. -/
@[expose]
def IsContinuousGFrameWithBounds (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
    a * ‖f‖ ^ 2 ≤ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ∧ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsContinuousGFrameWithBounds`. -/
theorem isContinuousGFrameWithBounds_def (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) (a b : ℝ) :
    IsContinuousGFrameWithBounds μ χ a b =
      (0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
        a * ‖f‖ ^ 2 ≤ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ∧ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2) := rfl

/-- Characterization of `InnerProductSpace.IsContinuousGFrameWithBounds`. -/
@[simp, grind =]
theorem isContinuousGFrameWithBounds_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} :
    IsContinuousGFrameWithBounds μ χ a b ↔
      0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
        a * ‖f‖ ^ 2 ≤ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ∧ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := Iff.rfl

/-- Positivity of the lower bound `a` for a continuous `(a, b)`-$g$-frame. -/
theorem IsContinuousGFrameWithBounds.lower_pos {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) : 0 < a := hχ.1

/-- Ordering `a ≤ b` of continuous $g$-frame bounds. -/
theorem IsContinuousGFrameWithBounds.le {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) : a ≤ b := hχ.2.1

/-- Positivity of the upper bound `b` for a continuous `(a, b)`-$g$-frame. -/
theorem IsContinuousGFrameWithBounds.upper_pos {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) : 0 < b := hχ.1.trans_le hχ.2.1

/-- Integrability of `ς ↦ ‖χ ς f‖ ^ 2` for a continuous `(a, b)`-$g$-frame. -/
theorem IsContinuousGFrameWithBounds.integrable {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) (f : H) :
    Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ := (hχ.2.2 f).1

/-- Lower bound `a * ‖f‖ ^ 2 ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ` for a continuous `(a, b)`-$g$-frame. -/
theorem IsContinuousGFrameWithBounds.lower_le {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) (f : H) :
    a * ‖f‖ ^ 2 ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := (hχ.2.2 f).2.1

/-- Upper bound `(∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2` for a continuous `(a, b)`-$g$-frame. -/
theorem IsContinuousGFrameWithBounds.le_upper {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) (f : H) :
    (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := (hχ.2.2 f).2.2

/-- Every continuous `(a, b)`-$g$-frame is a continuous `b`-$g$-Bessel family. -/
theorem IsContinuousGFrameWithBounds.isContinuousGBesselWithBound {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) :
    IsContinuousGBesselWithBound μ χ b :=
  ⟨hχ.upper_pos.le, fun f ↦ ⟨hχ.integrable f, hχ.le_upper f⟩⟩

/-- Widening continuous $g$-frame bounds to `0 < a' ≤ a` and `b ≤ b'`. -/
theorem IsContinuousGFrameWithBounds.mono {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b a' b' : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b)
    (ha' : 0 < a') (haa' : a' ≤ a) (hbb' : b ≤ b') :
    IsContinuousGFrameWithBounds μ χ a' b' :=
  ⟨ha', haa'.trans (hχ.le.trans hbb'), fun f ↦
    ⟨hχ.integrable f,
      (mul_le_mul_of_nonneg_right haa' (sq_nonneg ‖f‖)).trans (hχ.lower_le f),
      (hχ.le_upper f).trans (mul_le_mul_of_nonneg_right hbb' (sq_nonneg ‖f‖))⟩⟩

/-- An operator family `χ` is a **continuous $g$-frame** over `(A, μ)` if it admits bounds
`0 < a ≤ b`. -/
@[expose]
def IsContinuousGFrame (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∃ a b, IsContinuousGFrameWithBounds μ χ a b

/-- Definitional equation for `InnerProductSpace.IsContinuousGFrame`. -/
theorem isContinuousGFrame_def (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsContinuousGFrame μ χ = ∃ a b, IsContinuousGFrameWithBounds μ χ a b := rfl

/-- Characterization of `InnerProductSpace.IsContinuousGFrame`. -/
@[simp, grind =]
theorem isContinuousGFrame_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsContinuousGFrame μ χ ↔ ∃ a b, IsContinuousGFrameWithBounds μ χ a b := Iff.rfl

/-- Every continuous `(a, b)`-$g$-frame is a continuous $g$-frame. -/
theorem IsContinuousGFrameWithBounds.isContinuousGFrame {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) :
    IsContinuousGFrame μ χ := ⟨a, b, hχ⟩

/-- Every continuous $g$-frame is a continuous $g$-Bessel family. -/
theorem IsContinuousGFrame.isContinuousGBessel {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    (hχ : IsContinuousGFrame μ χ) : IsContinuousGBessel μ χ :=
  let ⟨_, _, hab⟩ := hχ; hab.isContinuousGBesselWithBound.isContinuousGBessel

/-- An `a`-tight continuous $g$-frame is a continuous `(a, a)`-$g$-frame. -/
@[expose]
def IsTightContinuousGFrameWithBound (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) (a : ℝ) : Prop :=
  IsContinuousGFrameWithBounds μ χ a a

/-- Definitional equation for `InnerProductSpace.IsTightContinuousGFrameWithBound`. -/
theorem isTightContinuousGFrameWithBound_def (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) (a : ℝ) :
    IsTightContinuousGFrameWithBound μ χ a = IsContinuousGFrameWithBounds μ χ a a := rfl

/-- Characterization of `InnerProductSpace.IsTightContinuousGFrameWithBound`. -/
@[simp, grind =]
theorem isTightContinuousGFrameWithBound_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {a : ℝ} :
    IsTightContinuousGFrameWithBound μ χ a ↔ IsContinuousGFrameWithBounds μ χ a a := Iff.rfl

/-- Exact energy identity `(∫ ς, ‖χ ς f‖ ^ 2 ∂μ) = a * ‖f‖ ^ 2` for an `a`-tight continuous
$g$-frame. -/
theorem IsTightContinuousGFrameWithBound.integral_eq {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a : ℝ} (hχ : IsTightContinuousGFrameWithBound μ χ a) (f : H) :
    (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) = a * ‖f‖ ^ 2 :=
  le_antisymm (hχ.le_upper f) (hχ.lower_le f)

/-- A **tight continuous $g$-frame** is an `a`-tight continuous $g$-frame for some `a > 0`. -/
@[expose]
def IsTightContinuousGFrame (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∃ a, IsTightContinuousGFrameWithBound μ χ a

/-- Definitional equation for `InnerProductSpace.IsTightContinuousGFrame`. -/
theorem isTightContinuousGFrame_def (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsTightContinuousGFrame μ χ = ∃ a, IsTightContinuousGFrameWithBound μ χ a := rfl

/-- Characterization of `InnerProductSpace.IsTightContinuousGFrame`. -/
@[simp, grind =]
theorem isTightContinuousGFrame_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsTightContinuousGFrame μ χ ↔ ∃ a, IsTightContinuousGFrameWithBound μ χ a := Iff.rfl

/-- A **Parseval continuous $g$-frame** is a continuous `(1, 1)`-$g$-frame. -/
@[expose]
def IsParsevalContinuousGFrame (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  IsContinuousGFrameWithBounds μ χ 1 1

/-- Definitional equation for `InnerProductSpace.IsParsevalContinuousGFrame`. -/
theorem isParsevalContinuousGFrame_def (μ : Measure A) (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsParsevalContinuousGFrame μ χ = IsContinuousGFrameWithBounds μ χ 1 1 := rfl

/-- Characterization of `InnerProductSpace.IsParsevalContinuousGFrame`. -/
@[simp, grind =]
theorem isParsevalContinuousGFrame_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsParsevalContinuousGFrame μ χ ↔ IsContinuousGFrameWithBounds μ χ 1 1 := Iff.rfl

/-- Parseval identity `(∫ ς, ‖χ ς f‖ ^ 2 ∂μ) = ‖f‖ ^ 2` for a Parseval continuous $g$-frame. -/
theorem IsParsevalContinuousGFrame.integral_eq {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    (hχ : IsParsevalContinuousGFrame μ χ) (f : H) :
    (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simpa using IsTightContinuousGFrameWithBound.integral_eq hχ f

section ContinuousLGFrames

variable [CompleteSpace H]

/-- Given `L : H →L[𝕜] H` on a Hilbert space `H`, an operator family `χ : ∀ ς : A, H →L[𝕜] K ς`
is a **continuous `(a, b)`-`L`-$g$-frame** over `(A, μ)` if `0 < a ≤ b` and, for every `f : H`,
`ς ↦ ‖χ ς f‖ ^ 2` is `μ`-integrable with
`a * ‖L.adjoint f‖ ^ 2 ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ ≤ b * ‖f‖ ^ 2`. -/
@[expose]
def IsContinuousLGFrameWithBounds (μ : Measure A) (L : H →L[𝕜] H) (χ : ∀ ς : A, H →L[𝕜] K ς)
    (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
    a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ∧ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsContinuousLGFrameWithBounds`. -/
theorem isContinuousLGFrameWithBounds_def (μ : Measure A) (L : H →L[𝕜] H)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (a b : ℝ) :
    IsContinuousLGFrameWithBounds μ L χ a b =
      (0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
        a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ∧
          (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2) := rfl

/-- Characterization of `InnerProductSpace.IsContinuousLGFrameWithBounds`. -/
@[simp, grind =]
theorem isContinuousLGFrameWithBounds_iff {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} :
    IsContinuousLGFrameWithBounds μ L χ a b ↔
      0 < a ∧ a ≤ b ∧ ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ ∧
        a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ∧
          (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := Iff.rfl

/-- Positivity of the lower bound `a` for a continuous `(a, b)`-`L`-$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.lower_pos {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b) :
    0 < a := hχ.1

/-- Ordering `a ≤ b` for a continuous `(a, b)`-`L`-$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.le {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b) :
    a ≤ b := hχ.2.1

/-- Positivity of the upper bound `b` for a continuous `(a, b)`-`L`-$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.upper_pos {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b) :
    0 < b := hχ.1.trans_le hχ.2.1

/-- Integrability of `ς ↦ ‖χ ς f‖ ^ 2` for a continuous `(a, b)`-`L`-$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.integrable {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b) (f : H) :
    Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ := (hχ.2.2 f).1

/-- Lower `L`-$g$-frame inequality `a * ‖L.adjoint f‖ ^ 2 ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ`. -/
theorem IsContinuousLGFrameWithBounds.lower_le {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b) (f : H) :
    a * ‖L.adjoint f‖ ^ 2 ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := (hχ.2.2 f).2.1

/-- Upper `L`-$g$-frame inequality `(∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2`. -/
theorem IsContinuousLGFrameWithBounds.le_upper {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b) (f : H) :
    (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := (hχ.2.2 f).2.2

/-- Every continuous `(a, b)`-`L`-$g$-frame is a continuous `b`-$g$-Bessel family. -/
theorem IsContinuousLGFrameWithBounds.isContinuousGBesselWithBound {μ : Measure A}
    {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hχ : IsContinuousLGFrameWithBounds μ L χ a b) :
    IsContinuousGBesselWithBound μ χ b :=
  ⟨hχ.upper_pos.le, fun f ↦ ⟨hχ.integrable f, hχ.le_upper f⟩⟩

/-- Widening continuous `L`-$g$-frame bounds to `0 < a' ≤ a` and `b ≤ b'`. -/
theorem IsContinuousLGFrameWithBounds.mono {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b a' b' : ℝ}
    (hχ : IsContinuousLGFrameWithBounds μ L χ a b)
    (ha' : 0 < a') (haa' : a' ≤ a) (hbb' : b ≤ b') :
    IsContinuousLGFrameWithBounds μ L χ a' b' :=
  ⟨ha', haa'.trans (hχ.le.trans hbb'), fun f ↦
    ⟨hχ.integrable f,
      (mul_le_mul_of_nonneg_right haa' (sq_nonneg _)).trans (hχ.lower_le f),
      (hχ.le_upper f).trans (mul_le_mul_of_nonneg_right hbb' (sq_nonneg _))⟩⟩

/-- An operator family `χ` is a **continuous `L`-$g$-frame** over `(A, μ)` if it admits bounds
`0 < a ≤ b`. -/
@[expose]
def IsContinuousLGFrame (μ : Measure A) (L : H →L[𝕜] H) (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∃ a b, IsContinuousLGFrameWithBounds μ L χ a b

/-- Definitional equation for `InnerProductSpace.IsContinuousLGFrame`. -/
theorem isContinuousLGFrame_def (μ : Measure A) (L : H →L[𝕜] H) (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsContinuousLGFrame μ L χ = ∃ a b, IsContinuousLGFrameWithBounds μ L χ a b := rfl

/-- Characterization of `InnerProductSpace.IsContinuousLGFrame`. -/
@[simp, grind =]
theorem isContinuousLGFrame_iff {μ : Measure A} {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsContinuousLGFrame μ L χ ↔ ∃ a b, IsContinuousLGFrameWithBounds μ L χ a b := Iff.rfl

/-- Every continuous `(a, b)`-`L`-$g$-frame is a continuous `L`-$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.isContinuousLGFrame {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b) :
    IsContinuousLGFrame μ L χ := ⟨a, b, hχ⟩

/-- Every continuous `L`-$g$-frame is a continuous $g$-Bessel family. -/
theorem IsContinuousLGFrame.isContinuousGBessel {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hχ : IsContinuousLGFrame μ L χ) :
    IsContinuousGBessel μ χ :=
  let ⟨_, _, hab⟩ := hχ; hab.isContinuousGBesselWithBound.isContinuousGBessel

end ContinuousLGFrames

/-! ### Weakly measurable operator families -/

/-- An operator family `χ : ∀ ς : A, H →L[𝕜] K ς` is **`(e, μ)`-weakly measurable** if for every
`f : H` the fiberwise evaluation `ς ↦ χ ς f` is an `e`-a.e.-measurable section. -/
@[expose]
def IsMeasurableGFamily (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∀ f : H, IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ χ ς f)

/-- Definitional equation for `InnerProductSpace.IsMeasurableGFamily`. -/
theorem isMeasurableGFamily_def (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsMeasurableGFamily e μ χ = ∀ f : H, IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ χ ς f) := rfl

/-- Characterization of `InnerProductSpace.IsMeasurableGFamily`. -/
@[simp, grind =]
theorem isMeasurableGFamily_iff {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsMeasurableGFamily e μ χ ↔
      ∀ f : H, IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ χ ς f) := Iff.rfl

/-- Pointwise sum of two `(e, μ)`-weakly measurable operator families is `(e, μ)`-weakly
measurable. -/
theorem IsMeasurableGFamily.add {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} (hχ : IsMeasurableGFamily e μ χ)
    (hξ : IsMeasurableGFamily e μ ξ) :
    IsMeasurableGFamily e μ (fun ς ↦ χ ς + ξ ς) := fun f ↦
  (hχ f).add (hξ f)

/-- Pointwise difference of two `(e, μ)`-weakly measurable operator families is `(e, μ)`-weakly
measurable. -/
theorem IsMeasurableGFamily.sub {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} (hχ : IsMeasurableGFamily e μ χ)
    (hξ : IsMeasurableGFamily e μ ξ) :
    IsMeasurableGFamily e μ (fun ς ↦ χ ς - ξ ς) := fun f ↦
  (hχ f).sub (hξ f)

/-- Precomposing an `(e, μ)`-weakly measurable operator family with a bounded linear operator
`T : H' →L[𝕜] H` preserves `(e, μ)`-weak measurability. -/
theorem IsMeasurableGFamily.comp_right {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hχ : IsMeasurableGFamily e μ χ) (T : H' →L[𝕜] H) :
    IsMeasurableGFamily e μ (fun ς ↦ (χ ς).comp T) := fun f ↦ hχ (T f)

/-- Restriction of an `(e, μ)`-weakly measurable operator family to `μ.restrict J`. -/
theorem IsMeasurableGFamily.restrict {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hχ : IsMeasurableGFamily e μ χ) (J : Set A) :
    IsMeasurableGFamily e (μ.restrict J) χ := fun f ↦ (hχ f).restrict J

/-- Combining `(e, μ)`-weak measurability with the continuous $g$-Bessel condition. -/
@[expose]
def IsMeasurableContinuousGBessel (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ

/-- Definitional equation for `InnerProductSpace.IsMeasurableContinuousGBessel`. -/
theorem isMeasurableContinuousGBessel_def (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsMeasurableContinuousGBessel e μ χ =
      (IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ) := rfl

/-- Characterization of `InnerProductSpace.IsMeasurableContinuousGBessel`. -/
@[simp, grind =]
theorem isMeasurableContinuousGBessel_iff {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsMeasurableContinuousGBessel e μ χ ↔
      IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ := Iff.rfl

/-- For an `(e, μ)`-weakly measurable continuous $g$-Bessel family `χ`, every evaluation
`ς ↦ χ ς f` is a square-integrable fiber section. -/
theorem IsMeasurableGFamily.isSquareIntegrableFiberSection_apply
    {e : ℕ → ∀ ς : A, K ς} {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    (hmeas : IsMeasurableGFamily e μ χ) (hbess : IsContinuousGBessel μ χ) (f : H) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ χ ς f) :=
  ⟨hmeas f, hbess.integrable f⟩

end ContinuousGFrames

/-! ### Scalar, counting-measure, and operator-composition bridges -/

section Bridges

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace A]

/-- `scalarGFamily 𝕜 F` is a continuous `B`-$g$-Bessel family if and only if `F` is a continuous
`B`-Bessel family. -/
theorem isContinuousGBesselWithBound_scalarGFamily_iff {μ : Measure A} {F : A → H} {B : ℝ} :
    IsContinuousGBesselWithBound μ (scalarGFamily 𝕜 F) B ↔
      IsContinuousBesselWithBound 𝕜 μ F B := by
  simp only [isContinuousGBesselWithBound_iff, isContinuousBesselWithBound_iff,
    scalarGFamily_apply]

/-- `scalarGFamily 𝕜 F` is a continuous `(a, b)`-$g$-frame if and only if `F` is a continuous
`(a, b)`-frame. -/
theorem isContinuousGFrameWithBounds_scalarGFamily_iff {μ : Measure A} {F : A → H} {a b : ℝ} :
    IsContinuousGFrameWithBounds μ (scalarGFamily 𝕜 F) a b ↔
      IsContinuousFrameWithBounds 𝕜 μ F a b := by
  simp only [isContinuousGFrameWithBounds_iff, isContinuousFrameWithBounds_iff,
    scalarGFamily_apply]

/-- On a Hilbert space, `scalarGFamily 𝕜 F` is a continuous `(a, b)`-`L`-$g$-frame if and only if
`F` is a continuous `(a, b)`-`L`-frame. -/
theorem isContinuousLGFrameWithBounds_scalarGFamily_iff [CompleteSpace H] {μ : Measure A}
    {L : H →L[𝕜] H} {F : A → H} {a b : ℝ} :
    IsContinuousLGFrameWithBounds μ L (scalarGFamily 𝕜 F) a b ↔
      IsContinuousLFrameWithBounds 𝕜 μ L F a b := by
  simp only [isContinuousLGFrameWithBounds_iff, isContinuousLFrameWithBounds_iff,
    scalarGFamily_apply]

section CountingMeasureBridge

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

private lemma integrable_count_nonneg_iff {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) :
    Integrable g Measure.count ↔ Summable g := by
  rw [integrable_count_iff]
  exact summable_congr fun i ↦ Real.norm_of_nonneg (hg i)

private lemma integral_count_eq_tsum_of_nonneg {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : Summable g) :
    (∫ i, g i ∂Measure.count) = ∑' i, g i := by
  have hint : Integrable g Measure.count := (integrable_count_nonneg_iff hg0).mpr hg
  rw [Measure.count] at hint ⊢
  rw [integral_sum_measure hint]
  congr 1 with i
  exact integral_dirac g i

/-- Under the counting measure on a measurable-singleton index type `ι`, continuous `B`-$g$-Bessel
families coincide with discrete `B`-$g$-Bessel families (`IsGBesselWithBound`). -/
theorem isContinuousGBesselWithBound_count_iff {Λ : ∀ i : ι, H →L[𝕜] K i} {B : ℝ} :
    IsContinuousGBesselWithBound Measure.count Λ B ↔ IsGBesselWithBound Λ B := by
  rw [isContinuousGBesselWithBound_iff, isGBesselWithBound_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  have hnn : ∀ i, 0 ≤ ‖Λ i f‖ ^ 2 := fun _ ↦ sq_nonneg _
  refine ⟨fun ⟨hint, hle⟩ ↦ ?_, fun ⟨hsum, hle⟩ ↦ ?_⟩
  · have hsum := (integrable_count_nonneg_iff hnn).mp hint
    exact ⟨hsum, (integral_count_eq_tsum_of_nonneg hnn hsum).symm ▸ hle⟩
  · exact ⟨(integrable_count_nonneg_iff hnn).mpr hsum,
      (integral_count_eq_tsum_of_nonneg hnn hsum).symm ▸ hle⟩

/-- Under the counting measure, continuous `(a, b)`-$g$-frames coincide with discrete
`(a, b)`-$g$-frames (`IsGFrameWithBounds`). -/
theorem isContinuousGFrameWithBounds_count_iff {Λ : ∀ i : ι, H →L[𝕜] K i} {a b : ℝ} :
    IsContinuousGFrameWithBounds Measure.count Λ a b ↔ IsGFrameWithBounds Λ a b := by
  rw [isContinuousGFrameWithBounds_iff, isGFrameWithBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  have hnn : ∀ i, 0 ≤ ‖Λ i f‖ ^ 2 := fun _ ↦ sq_nonneg _
  refine ⟨fun ⟨hint, hlo, hhi⟩ ↦ ?_, fun ⟨hsum, hlo, hhi⟩ ↦ ?_⟩
  · have hsum := (integrable_count_nonneg_iff hnn).mp hint
    have heq := integral_count_eq_tsum_of_nonneg hnn hsum
    exact ⟨hsum, heq ▸ hlo, heq ▸ hhi⟩
  · have heq := integral_count_eq_tsum_of_nonneg hnn hsum
    exact ⟨(integrable_count_nonneg_iff hnn).mpr hsum, heq.symm ▸ hlo, heq.symm ▸ hhi⟩

/-- Under the counting measure, `a`-tight continuous $g$-frames coincide with discrete `a`-tight
$g$-frames. -/
theorem isTightContinuousGFrameWithBound_count_iff {Λ : ∀ i : ι, H →L[𝕜] K i} {a : ℝ} :
    IsTightContinuousGFrameWithBound Measure.count Λ a ↔ IsTightGFrameWithBound Λ a := by
  rw [isTightContinuousGFrameWithBound_iff, isTightGFrameWithBound_iff]
  exact isContinuousGFrameWithBounds_count_iff

/-- Under the counting measure, Parseval continuous $g$-frames coincide with discrete Parseval
$g$-frames. -/
theorem isParsevalContinuousGFrame_count_iff {Λ : ∀ i : ι, H →L[𝕜] K i} :
    IsParsevalContinuousGFrame Measure.count Λ ↔ IsParsevalGFrame Λ := by
  rw [isParsevalContinuousGFrame_iff, isParsevalGFrame_iff]
  exact isContinuousGFrameWithBounds_count_iff

end CountingMeasureBridge

section OperatorBridges

variable [CompleteSpace H] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- Every continuous `(a, b)`-$g$-frame is a continuous `(a, b)`-`id`-$g$-frame. -/
theorem IsContinuousGFrameWithBounds.isContinuousLGFrameWithBounds_id {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} (hχ : IsContinuousGFrameWithBounds μ χ a b) :
    IsContinuousLGFrameWithBounds μ (ContinuousLinearMap.id 𝕜 H) χ a b := by
  simpa only [isContinuousLGFrameWithBounds_iff, isContinuousGFrameWithBounds_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hχ

/-- Continuous `(a, b)`-`id`-$g$-frames coincide with continuous `(a, b)`-$g$-frames. -/
theorem isContinuousLGFrameWithBounds_id_iff {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} :
    IsContinuousLGFrameWithBounds μ (ContinuousLinearMap.id 𝕜 H) χ a b ↔
      IsContinuousGFrameWithBounds μ χ a b := by
  simp only [isContinuousLGFrameWithBounds_iff, isContinuousGFrameWithBounds_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- If `χ` is a continuous `(a, b)`-`L`-$g$-frame and `L.adjoint` is bounded below by `c > 0`
(`c * ‖f‖ ≤ ‖L.adjoint f‖`), then `χ` is a continuous `(c ^ 2 * a, max b (c ^ 2 * a))`-$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.isContinuousGFrameWithBounds_of_bound_below
    {μ : Measure A} {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b c : ℝ}
    (hχ : IsContinuousLGFrameWithBounds μ L χ a b) (hc : 0 < c)
    (hL : ∀ f : H, c * ‖f‖ ≤ ‖L.adjoint f‖) :
    IsContinuousGFrameWithBounds μ χ (c ^ 2 * a) (max b (c ^ 2 * a)) := by
  have hca_pos : 0 < c ^ 2 * a := mul_pos (sq_pos_of_pos hc) hχ.lower_pos
  refine ⟨hca_pos, le_max_right _ _, fun f ↦ ⟨hχ.integrable f, ?_, ?_⟩⟩
  · have hsq : c ^ 2 * ‖f‖ ^ 2 ≤ ‖L.adjoint f‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (hL f) 2
    calc c ^ 2 * a * ‖f‖ ^ 2 = a * (c ^ 2 * ‖f‖ ^ 2) := by ring
      _ ≤ a * ‖L.adjoint f‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hχ.lower_pos.le
      _ ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := hχ.lower_le f
  · exact (hχ.le_upper f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖f‖))

/-- On a nontrivial Hilbert space, if `χ` is a continuous `(a, b)`-`L`-$g$-frame and `L.adjoint`
is bounded below by `c > 0`, then `c ^ 2 * a ≤ b` holds automatically and `χ` is a continuous
`(c ^ 2 * a, b)`-$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.isContinuousGFrameWithBounds_of_bound_below_of_nontrivial
    [Nontrivial H] {μ : Measure A} {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b c : ℝ}
    (hχ : IsContinuousLGFrameWithBounds μ L χ a b) (hc : 0 < c)
    (hL : ∀ f : H, c * ‖f‖ ≤ ‖L.adjoint f‖) :
    IsContinuousGFrameWithBounds μ χ (c ^ 2 * a) b := by
  have h := hχ.isContinuousGFrameWithBounds_of_bound_below hc hL
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  have hf₀_pos : 0 < ‖f₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf₀)
  have hle : c ^ 2 * a ≤ b :=
    le_of_mul_le_mul_right ((h.lower_le f₀).trans (hχ.le_upper f₀)) hf₀_pos
  rwa [max_eq_left hle] at h

/-- If `L : H →L[𝕜] H` is invertible (`IsUnit L`), any continuous `L`-$g$-frame is a continuous
$g$-frame. -/
theorem IsContinuousLGFrameWithBounds.isContinuousGFrameWithBounds_of_isUnit
    {μ : Measure A} {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hχ : IsContinuousLGFrameWithBounds μ L χ a b) (hL : IsUnit L) :
    IsContinuousGFrame μ χ := by
  by_cases hH : Nontrivial H
  · obtain ⟨u, rfl⟩ := hL
    let uinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
    have huinv_ne : uinv ≠ 0 := by
      intro h0
      have h10 : (1 : H →L[𝕜] H) = 0 := by
        calc (1 : H →L[𝕜] H) = ((u * u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by simp
          _ = (u : H →L[𝕜] H) * uinv := rfl
          _ = 0 := by rw [h0, mul_zero]
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      exact hx (by simpa using DFunLike.congr_fun h10 x)
    have hpos : 0 < ‖uinv‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr huinv_ne)
    refine (hχ.isContinuousGFrameWithBounds_of_bound_below hpos fun f ↦ ?_).isContinuousGFrame
    have hf_eq : uinv.adjoint ((u : H →L[𝕜] H).adjoint f) = f := by
      have hcomp : uinv.adjoint.comp (u : H →L[𝕜] H).adjoint = 1 := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have hmul : ((u : H →L[𝕜] H).comp uinv) = 1 := u.mul_inv
        rw [hmul, ContinuousLinearMap.adjoint_one]
      exact DFunLike.congr_fun hcomp f
    have hnorm_le : ‖f‖ ≤ ‖uinv‖ * ‖(u : H →L[𝕜] H).adjoint f‖ := by
      calc ‖f‖ = ‖uinv.adjoint ((u : H →L[𝕜] H).adjoint f)‖ := by rw [hf_eq]
        _ ≤ ‖uinv.adjoint‖ * ‖(u : H →L[𝕜] H).adjoint f‖ := uinv.adjoint.le_opNorm _
        _ = ‖uinv‖ * ‖(u : H →L[𝕜] H).adjoint f‖ := by rw [LinearIsometryEquiv.norm_map]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr huinv_ne)).mpr hnorm_le
  · rw [not_nontrivial_iff_subsingleton] at hH
    refine ⟨1, 1, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    rw [Subsingleton.elim f 0]
    simp

end OperatorBridges

end Bridges

/-! ### Non-degenerate infinite-dimensional continuous witness and negative witness -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The standard unit coordinate vectors `n ↦ lp.single 2 n 1` form a constant measurable fiber
sequence on `lp (fun _ : ℕ ↦ 𝕜) 2` over any measurable base `A`. -/
theorem isMeasurableFiberSeq_lp_single {A : Type*} [MeasurableSpace A] :
    IsMeasurableFiberSeq 𝕜
      (fun (n : ℕ) (_ : A) ↦ (lp.single 2 n (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  refine ⟨fun _ x ↦ ?_, fun _ _ ↦ measurable_const⟩
  have hsum := lp.hasSum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top x
  refine mem_closure_of_tendsto hsum ?_
  filter_upwards with s
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  have hsmul : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (x n) =
      x n • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜) := by
    ext k
    by_cases hkn : k = n <;> simp [lp.single_apply, hkn]
  rw [hsmul]
  exact Submodule.smul_mem _ (x n) (Submodule.subset_span ⟨n, rfl⟩)

variable (𝕜) in
/-- Coordinate tail projection `L := lpRightShift ∘ lpLeftShift` on `lp (fun _ : ℕ ↦ 𝕜) 2`,
zeroing the `0`-th coordinate and fixing all higher coordinates. -/
@[expose]
noncomputable def lpTailProj : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  (lpRightShift 𝕜 𝕜).comp (lpLeftShift 𝕜 𝕜)

/-- Definitional equation for `InnerProductSpace.lpTailProj`. -/
theorem lpTailProj_def :
    lpTailProj 𝕜 = (lpRightShift 𝕜 𝕜).comp (lpLeftShift 𝕜 𝕜) := rfl

/-- `lpTailProj 𝕜` is self-adjoint (`(lpTailProj 𝕜).adjoint = lpTailProj 𝕜`). -/
@[simp]
theorem adjoint_lpTailProj : (lpTailProj 𝕜).adjoint = lpTailProj 𝕜 := by
  rw [lpTailProj_def, ContinuousLinearMap.adjoint_comp, adjoint_lpLeftShift, adjoint_lpRightShift]

/-- `lpTailProj 𝕜` is idempotent (`(lpTailProj 𝕜).comp (lpTailProj 𝕜) = lpTailProj 𝕜`). -/
@[simp]
theorem lpTailProj_comp_self : (lpTailProj 𝕜).comp (lpTailProj 𝕜) = lpTailProj 𝕜 := by
  ext c n
  cases n <;> simp [lpTailProj_def]

/-- Norm contraction `‖lpTailProj 𝕜 c‖ ≤ ‖c‖` for all `c`. -/
theorem norm_lpTailProj_apply_le (c : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖lpTailProj 𝕜 c‖ ≤ ‖c‖ := by
  rw [lpTailProj_def, ContinuousLinearMap.comp_apply, norm_lpRightShift_apply]
  exact norm_lpLeftShift_apply_le c

/-- The range of `lpTailProj 𝕜` equals the closed range of `lpRightShift 𝕜 𝕜` (`{c | c 0 = 0}`). -/
theorem range_lpTailProj_eq :
    LinearMap.range (lpTailProj 𝕜 : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) =
      LinearMap.range (lpRightShift 𝕜 𝕜 : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨lpLeftShift 𝕜 𝕜 x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨lpRightShift 𝕜 𝕜 y, ?_⟩
    simp [lpTailProj_def]

/-- `lpTailProj 𝕜` has closed range in `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem isClosed_range_lpTailProj :
    IsClosed (LinearMap.range
      (lpTailProj 𝕜 : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) :
        Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  rw [range_lpTailProj_eq]
  have hset : (LinearMap.range
      (lpRightShift 𝕜 𝕜 : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) :
        Set (lp (fun _ : ℕ ↦ 𝕜) 2)) = Set.range (lpRightShift 𝕜 𝕜) := by
    ext c; simp
  rw [hset]
  exact isClosed_range_lpRightShift

/-- `lpTailProj 𝕜` is non-invertible (`¬ IsUnit (lpTailProj 𝕜)`), since `lp.single 2 0 1` lies in
its kernel. -/
theorem not_isUnit_lpTailProj : ¬ IsUnit (lpTailProj 𝕜) := by
  rintro ⟨u, hu⟩
  have hker : lpTailProj 𝕜 (lp.single 2 0 (1 : 𝕜)) = 0 := by
    ext n; cases n <;> simp [lpTailProj_def]
  have h1 : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜) = 0 := by
    calc lp.single 2 0 (1 : 𝕜)
        = (((u⁻¹ * u : (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)ˣ) :
            lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)) (lp.single 2 0 (1 : 𝕜)) := by simp
      _ = ((u⁻¹ : (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)ˣ) :
            lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
            (lpTailProj 𝕜 (lp.single 2 0 (1 : 𝕜))) := by rw [← hu]; rfl
      _ = 0 := by rw [hker, map_zero]
  have h0 := congr_arg (fun c : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ c 0) h1
  simp only [lp.single_apply_self, FunLike.coe_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

private lemma integral_one_add_sq_Icc :
    (∫ ς in Icc (0 : ℝ) 1, (1 + ς) ^ 2) = (7 / 3 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hfun : (fun x : ℝ ↦ (1 + x) ^ 2) = fun x ↦ 1 + 2 * x + x ^ 2 := by ext x; ring
  rw [hfun]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

/-- **Infinite-dimensional continuous witness**: on `H = lp (fun _ : ℕ ↦ ℝ) 2` over `[0, 1]` with
restricted Lebesgue measure `volume.restrict (Icc 0 1)` and closed-range non-invertible operator
`L = lpTailProj ℝ`, the non-constant family `χ ς := (1 + ς) • (lpTailProj ℝ).adjoint` is weakly
measurable and a continuous `(7 / 3, 7 / 3)`-`L`-$g$-frame. -/
theorem exists_measurable_isContinuousLGFrameWithBounds_lp_Icc :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let μ := (MeasureTheory.volume : Measure ℝ).restrict (Icc 0 1)
    let L := lpTailProj ℝ
    let e : ℕ → ℝ → H := fun n _ ↦ lp.single 2 n (1 : ℝ)
    let χ : ℝ → H →L[ℝ] H := fun ς ↦ (1 + ς) • L.adjoint
    IsClosed (LinearMap.range (L : H →ₗ[ℝ] H) : Set H) ∧
      ¬ IsUnit L ∧
      IsMeasurableFiberSeq ℝ e ∧
      IsMeasurableGFamily e μ χ ∧
      IsContinuousLGFrameWithBounds μ L χ (7 / 3) (7 / 3) := by
  refine ⟨isClosed_range_lpTailProj, not_isUnit_lpTailProj, isMeasurableFiberSeq_lp_single,
    fun f n ↦ ?_, by norm_num, le_rfl, fun f ↦ ?_⟩
  · have hfun : (fun ς : ℝ ↦ ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1,
        ((1 + ς) • (lpTailProj ℝ).adjoint) f⟫_ℝ) =
        fun ς ↦ (1 + ς) * ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1, (lpTailProj ℝ).adjoint f⟫_ℝ := by
      ext ς
      simp [inner_smul_right]
    rw [hfun]
    exact ((continuous_const.add continuous_id).mul continuous_const).aestronglyMeasurable
  · have hint_w : Integrable (fun ς : ℝ ↦ (1 + ς) ^ 2)
        ((MeasureTheory.volume : Measure ℝ).restrict (Icc 0 1)) :=
      ((continuous_const.add continuous_id).pow 2).continuousOn.integrableOn_Icc
    have hnorm_eq : (fun ς : ℝ ↦ ‖((1 + ς) • (lpTailProj ℝ).adjoint) f‖ ^ 2) =
        fun ς ↦ (1 + ς) ^ 2 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 := by
      ext ς
      rw [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq]
    refine ⟨hint_w.mul_const _, ?_, ?_⟩
    · rw [integral_mul_const, integral_one_add_sq_Icc]
    · rw [integral_mul_const, integral_one_add_sq_Icc, adjoint_lpTailProj]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_lpTailProj_apply_le f) 2) (by positivity)

/-- On any nontrivial inner product space `H`, the zero operator family is never a continuous
$g$-frame over any measure `μ`. -/
theorem not_isContinuousGFrame_zero {H A : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Nontrivial H] [MeasurableSpace A]
    {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)] [∀ ς, InnerProductSpace 𝕜 (K ς)]
    (μ : Measure A) :
    ¬ IsContinuousGFrame μ (0 : ∀ ς : A, H →L[𝕜] K ς) := by
  rintro ⟨a, b, hab⟩
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  have hlow := hab.lower_le f₀
  simp only [Pi.zero_apply, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero] at hlow
  have hpos : 0 < a * ‖f₀‖ ^ 2 := mul_pos hab.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hf₀))
  linarith

end Witnesses

end InnerProductSpace

