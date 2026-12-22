module

public import PaperLib.Analysis.ContinuousFrame.Normalized
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Continuous Frame Operators, Loewner Bounds, and Spectral Trace Formulas

Bounded analysis (`continuousAnalysisCLM`), synthesis (`continuousSynthesisCLM`), and continuous
frame operators (`continuousFrameOp`) on `MeasureTheory.Lp 𝕜 2 μ` for continuous Bessel families
and continuous frames over `𝕜` (`[RCLike 𝕜]`), finite-dimensional Bochner integral
representations, Loewner-order characterizations, invertibility (`continuousFrameEquiv`,
`Ring.inverse`) and inverse bounds, counting-measure bridges to `FiniteFrame.frameOp`, and
finite-dimensional spectral trace identities and Jensen trace power bounds.

## References

* K. Mahesh Krishna, *Continuous Welch bounds with Applications*, arXiv:2109.09296 (2021)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace InnerProductSpace

/-! ### Analysis, Synthesis, and Continuous Frame Operators -/

section AnalysisAndSynthesis

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

private lemma integrable_inner_mul_inner_of_memLp {μ : Measure Ω} {f g : Ω → 𝕜}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun α ↦ star (f α) * g α) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with α hα1 hα2
  simp only [hα1, hα2, RCLike.inner_apply, RCLike.star_def]
  exact mul_comm _ _

private lemma inner_toLp_eq_integral {μ : Measure Ω} {f g : Ω → 𝕜}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_𝕜 = ∫ α, star (f α) * g α ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with α hα1 hα2
  simp only [hα1, hα2, RCLike.inner_apply, RCLike.star_def]
  exact mul_comm _ _

variable (𝕜) in
/-- The bounded linear analysis operator `θ_τ : H →L[𝕜] L²(Ω, μ; 𝕜)` mapping `h` to the `L²`
equivalence class of `α ↦ ⟪τ α, h⟫_𝕜`. -/
def continuousAnalysisCLM (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) : H →L[𝕜] MeasureTheory.Lp 𝕜 2 μ :=
  (Classical.choose_spec hτ).2.analysisCLM

variable (𝕜) in
/-- Definitional characterization of `InnerProductSpace.continuousAnalysisCLM`. -/
theorem continuousAnalysisCLM_def (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    continuousAnalysisCLM 𝕜 μ τ hτ h = (hτ.memLp_inner h).toLp (fun α ↦ ⟪τ α, h⟫_𝕜) :=
  MeasureTheory.Lp.ext <|
    ((Classical.choose_spec hτ).2.coeFn_analysisCLM h).trans
      (hτ.memLp_inner h).coeFn_toLp.symm

@[simp, grind =]
theorem continuousAnalysisCLM_apply (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    continuousAnalysisCLM 𝕜 μ τ hτ h = (hτ.memLp_inner h).toLp (fun α ↦ ⟪τ α, h⟫_𝕜) :=
  continuousAnalysisCLM_def 𝕜 μ τ hτ h

/-- Almost-everywhere pointwise representative of `continuousAnalysisCLM 𝕜 μ τ hτ h`. -/
theorem continuousAnalysisCLM_apply_ae (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    ⇑(continuousAnalysisCLM 𝕜 μ τ hτ h) =ᵐ[μ] fun α ↦ ⟪τ α, h⟫_𝕜 :=
  (Classical.choose_spec hτ).2.coeFn_analysisCLM h

/-- The squared `L²` norm of `continuousAnalysisCLM 𝕜 μ τ hτ h` equals
`∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem norm_continuousAnalysisCLM_apply_sq (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    ‖continuousAnalysisCLM 𝕜 μ τ hτ h‖ ^ 2 = ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ :=
  (Classical.choose_spec hτ).2.norm_analysisCLM_apply_sq h

private lemma continuousAnalysisCLM_eq_analysisCLM {μ : Measure Ω} {τ : Ω → H} {B : ℝ}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ)
    (hu : PaperLib.InnerProductSpace.IsMeasurableContinuousBesselWithBound 𝕜 τ μ B) :
    continuousAnalysisCLM 𝕜 μ τ hτ = hu.analysisCLM :=
  ContinuousLinearMap.ext fun h ↦ MeasureTheory.Lp.ext <|
    ((Classical.choose_spec hτ).2.coeFn_analysisCLM h).trans
      (hu.coeFn_analysisCLM h).symm

/-- Subtraction of continuous Bessel families subtracts their analysis operators:
`θ_{τ₁ - τ₂} = θ_{τ₁} - θ_{τ₂}`. -/
theorem continuousAnalysisCLM_sub (μ : Measure Ω) {τ₁ τ₂ : Ω → H}
    (h₁ : IsContinuousBesselFamily 𝕜 μ τ₁) (h₂ : IsContinuousBesselFamily 𝕜 μ τ₂) :
    continuousAnalysisCLM 𝕜 μ (fun α ↦ τ₁ α - τ₂ α) (h₁.sub h₂) =
      continuousAnalysisCLM 𝕜 μ τ₁ h₁ - continuousAnalysisCLM 𝕜 μ τ₂ h₂ := by
  ext1 h
  apply MeasureTheory.Lp.ext
  filter_upwards [continuousAnalysisCLM_apply_ae μ _ (h₁.sub h₂) h,
    MeasureTheory.Lp.coeFn_sub (continuousAnalysisCLM 𝕜 μ τ₁ h₁ h)
      (continuousAnalysisCLM 𝕜 μ τ₂ h₂ h),
    continuousAnalysisCLM_apply_ae μ τ₁ h₁ h,
    continuousAnalysisCLM_apply_ae μ τ₂ h₂ h] with α h1 h2 h3 h4
  rw [h1, sub_apply, h2, Pi.sub_apply, h3, h4, inner_sub_left]

/-- Operator norm bound `‖continuousAnalysisCLM 𝕜 μ τ hτ‖ ≤ √b` for a `b`-Bessel family. -/
theorem norm_continuousAnalysisCLM_le {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) :
    ‖continuousAnalysisCLM 𝕜 μ τ hb.isContinuousBesselFamily‖ ≤ √b := by
  rw [continuousAnalysisCLM_eq_analysisCLM hb.isContinuousBesselFamily hb.2]
  exact hb.2.norm_analysisCLM_le

/-- `α ↦ ⟪u, ω α⟫_𝕜 * ⟪τ α, v⟫_𝕜` is `μ`-integrable for any continuous Bessel families `ω, τ`. -/
theorem integrable_inner_mul_inner (μ : Measure Ω) {ω τ : Ω → H}
    (hω : IsContinuousBesselFamily 𝕜 μ ω) (hτ : IsContinuousBesselFamily 𝕜 μ τ) (u v : H) :
    Integrable (fun α ↦ ⟪u, ω α⟫_𝕜 * ⟪τ α, v⟫_𝕜) μ := by
  refine (integrable_inner_mul_inner_of_memLp (hω.memLp_inner u) (hτ.memLp_inner v)).congr
    (ae_of_all _ fun α ↦ ?_)
  dsimp only
  rw [RCLike.star_def, inner_conj_symm]

/-- Inner product in `L²(Ω, μ; 𝕜)` of two analysis images:
`⟪θ_ω u, θ_τ v⟫_𝕜 = ∫ α, ⟪u, ω α⟫_𝕜 * ⟪τ α, v⟫_𝕜 ∂μ`. -/
theorem inner_continuousAnalysisCLM (μ : Measure Ω) {ω τ : Ω → H}
    (hω : IsContinuousBesselFamily 𝕜 μ ω) (hτ : IsContinuousBesselFamily 𝕜 μ τ) (u v : H) :
    ⟪continuousAnalysisCLM 𝕜 μ ω hω u, continuousAnalysisCLM 𝕜 μ τ hτ v⟫_𝕜 =
      ∫ α, ⟪u, ω α⟫_𝕜 * ⟪τ α, v⟫_𝕜 ∂μ := by
  rw [continuousAnalysisCLM_def, continuousAnalysisCLM_def,
    inner_toLp_eq_integral (hω.memLp_inner u) (hτ.memLp_inner v)]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only
  rw [RCLike.star_def, inner_conj_symm]

section Complete

variable [CompleteSpace H]

variable (𝕜) in
/-- The bounded linear synthesis operator `θ_τ^* : L²(Ω, μ; 𝕜) →L[𝕜] H`, defined as the
Hilbert-space adjoint of `continuousAnalysisCLM`. -/
def continuousSynthesisCLM (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) : MeasureTheory.Lp 𝕜 2 μ →L[𝕜] H :=
  (Classical.choose_spec hτ).2.synthesisCLM

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.continuousSynthesisCLM`. -/
theorem continuousSynthesisCLM_def (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    continuousSynthesisCLM 𝕜 μ τ hτ = (continuousAnalysisCLM 𝕜 μ τ hτ).adjoint :=
  (Classical.choose_spec hτ).2.synthesisCLM_def

/-- The adjoint of `continuousSynthesisCLM` is `continuousAnalysisCLM`. -/
@[simp]
theorem adjoint_continuousSynthesisCLM (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    (continuousSynthesisCLM 𝕜 μ τ hτ).adjoint = continuousAnalysisCLM 𝕜 μ τ hτ :=
  (Classical.choose_spec hτ).2.adjoint_synthesisCLM

/-- Adjointness relation `⟪θ_τ^* f, h⟫_𝕜 = ⟪f, θ_τ h⟫_𝕜`. -/
theorem inner_continuousSynthesisCLM_left (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (f : MeasureTheory.Lp 𝕜 2 μ) (h : H) :
    ⟪continuousSynthesisCLM 𝕜 μ τ hτ f, h⟫_𝕜 = ⟪f, continuousAnalysisCLM 𝕜 μ τ hτ h⟫_𝕜 :=
  (Classical.choose_spec hτ).2.inner_synthesisCLM_left f h

/-- Weak (Pettis) integral characterization of the synthesis operator:
`⟪θ_τ^* f, h⟫_𝕜 = ∫ α, star (f α) * ⟪τ α, h⟫_𝕜 ∂μ`. -/
theorem inner_continuousSynthesisCLM_left_eq_integral (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (f : MeasureTheory.Lp 𝕜 2 μ) (h : H) :
    ⟪continuousSynthesisCLM 𝕜 μ τ hτ f, h⟫_𝕜 = ∫ α, star (f α) * ⟪τ α, h⟫_𝕜 ∂μ := by
  rw [inner_continuousSynthesisCLM_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [continuousAnalysisCLM_apply_ae μ τ hτ h] with α hα
  rw [hα, RCLike.inner_apply', RCLike.star_def]

/-- Operator norm equality `‖continuousSynthesisCLM 𝕜 μ τ hτ‖ = ‖continuousAnalysisCLM 𝕜 μ τ hτ‖`.
-/
theorem norm_continuousSynthesisCLM_eq (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    ‖continuousSynthesisCLM 𝕜 μ τ hτ‖ = ‖continuousAnalysisCLM 𝕜 μ τ hτ‖ :=
  (Classical.choose_spec hτ).2.norm_synthesisCLM_eq

/-- Operator norm bound `‖continuousSynthesisCLM 𝕜 μ τ hτ‖ ≤ √b` for a `b`-Bessel family. -/
theorem norm_continuousSynthesisCLM_le {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) :
    ‖continuousSynthesisCLM 𝕜 μ τ hb.isContinuousBesselFamily‖ ≤ √b :=
  (norm_continuousSynthesisCLM_eq μ τ _).trans_le (norm_continuousAnalysisCLM_le hb)

variable (𝕜) in
/-- The continuous frame operator `S_τ := θ_τ^* ∘L θ_τ : H →L[𝕜] H` of a continuous Bessel family.
-/
def continuousFrameOp (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) : H →L[𝕜] H :=
  (Classical.choose_spec hτ).2.frameCLM

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.continuousFrameOp`. -/
theorem continuousFrameOp_def (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    continuousFrameOp 𝕜 μ τ hτ =
      (continuousSynthesisCLM 𝕜 μ τ hτ).comp (continuousAnalysisCLM 𝕜 μ τ hτ) :=
  (Classical.choose_spec hτ).2.frameCLM_def

@[simp, grind =]
theorem continuousFrameOp_apply (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    continuousFrameOp 𝕜 μ τ hτ h =
      continuousSynthesisCLM 𝕜 μ τ hτ (continuousAnalysisCLM 𝕜 μ τ hτ h) :=
  (Classical.choose_spec hτ).2.frameCLM_apply h

private lemma continuousFrameOp_eq_frameCLM {μ : Measure Ω} {τ : Ω → H} {B : ℝ}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ)
    (hu : PaperLib.InnerProductSpace.IsMeasurableContinuousBesselWithBound 𝕜 τ μ B) :
    continuousFrameOp 𝕜 μ τ hτ = hu.frameCLM := by
  rw [continuousFrameOp_def, continuousSynthesisCLM_def,
    continuousAnalysisCLM_eq_analysisCLM hτ hu, hu.frameCLM_def, hu.synthesisCLM_def]

/-- Sesquilinear form of `continuousFrameOp` with `S_τ` in the left slot:
`⟪S_τ u, v⟫_𝕜 = ∫ α, ⟪u, τ α⟫_𝕜 * ⟪τ α, v⟫_𝕜 ∂μ`. -/
theorem inner_continuousFrameOp_left (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (u v : H) :
    ⟪continuousFrameOp 𝕜 μ τ hτ u, v⟫_𝕜 = ∫ α, ⟪u, τ α⟫_𝕜 * ⟪τ α, v⟫_𝕜 ∂μ := by
  rw [continuousFrameOp_apply, inner_continuousSynthesisCLM_left, inner_continuousAnalysisCLM]

/-- Sesquilinear form of `continuousFrameOp` with `S_τ` in the right slot:
`⟪u, S_τ v⟫_𝕜 = ∫ α, ⟪u, τ α⟫_𝕜 * ⟪τ α, v⟫_𝕜 ∂μ`. -/
theorem inner_continuousFrameOp_right (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (u v : H) :
    ⟪u, continuousFrameOp 𝕜 μ τ hτ v⟫_𝕜 = ∫ α, ⟪u, τ α⟫_𝕜 * ⟪τ α, v⟫_𝕜 ∂μ := by
  rw [continuousFrameOp_apply, continuousSynthesisCLM_def, ContinuousLinearMap.adjoint_inner_right,
    inner_continuousAnalysisCLM]

/-- Scalar quadratic form `⟪h, S_τ h⟫_𝕜 = ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem inner_continuousFrameOp_self (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    ⟪h, continuousFrameOp 𝕜 μ τ hτ h⟫_𝕜 = ((∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  rw [← inner_conj_symm, continuousFrameOp, (Classical.choose_spec hτ).2.inner_frameCLM_self h,
    RCLike.conj_ofReal]

/-- Real quadratic form `RCLike.re ⟪S_τ h, h⟫_𝕜 = ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem re_inner_continuousFrameOp_self (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    RCLike.re ⟪continuousFrameOp 𝕜 μ τ hτ h, h⟫_𝕜 = ∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ :=
  (Classical.choose_spec hτ).2.re_inner_frameCLM_self h

/-- Operator norm identity `‖continuousFrameOp 𝕜 μ τ hτ‖ = ‖continuousAnalysisCLM 𝕜 μ τ hτ‖ ^ 2`.
-/
theorem norm_continuousFrameOp_eq (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    ‖continuousFrameOp 𝕜 μ τ hτ‖ = ‖continuousAnalysisCLM 𝕜 μ τ hτ‖ ^ 2 := by
  rw [continuousFrameOp_def, continuousSynthesisCLM_def,
    ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- Operator norm bound `‖continuousFrameOp 𝕜 μ τ hτ‖ ≤ b` for a `b`-Bessel family. -/
theorem norm_continuousFrameOp_le {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) :
    ‖continuousFrameOp 𝕜 μ τ hb.isContinuousBesselFamily‖ ≤ b := by
  rw [continuousFrameOp_eq_frameCLM hb.isContinuousBesselFamily hb.2]
  exact hb.2.norm_frameCLM_le

/-- `continuousFrameOp 𝕜 μ τ hτ` is self-adjoint. -/
theorem isSelfAdjoint_continuousFrameOp (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    IsSelfAdjoint (continuousFrameOp 𝕜 μ τ hτ) :=
  (Classical.choose_spec hτ).2.isSelfAdjoint_frameCLM

/-- The Hilbert-space adjoint of `continuousFrameOp 𝕜 μ τ hτ` is itself. -/
@[simp, grind =]
theorem adjoint_continuousFrameOp (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    (continuousFrameOp 𝕜 μ τ hτ).adjoint = continuousFrameOp 𝕜 μ τ hτ :=
  (isSelfAdjoint_continuousFrameOp μ τ hτ).adjoint_eq

/-- `continuousFrameOp 𝕜 μ τ hτ` is a positive operator. -/
theorem isPositive_continuousFrameOp (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    (continuousFrameOp 𝕜 μ τ hτ).IsPositive :=
  (Classical.choose_spec hτ).2.isPositive_frameCLM

/-- Functoriality of `continuousAnalysisCLM` under a bounded linear map `T : H →L[𝕜] H'`:
`θ_{T ∘ τ} = θ_τ ∘L T^*`. -/
theorem continuousAnalysisCLM_map_continuousLinearMap {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H') :
    continuousAnalysisCLM 𝕜 μ (fun α ↦ T (τ α)) (hτ.map_continuousLinearMap T) =
      (continuousAnalysisCLM 𝕜 μ τ hτ).comp T.adjoint := by
  ext1 y
  apply MeasureTheory.Lp.ext
  filter_upwards [continuousAnalysisCLM_apply_ae μ _ (hτ.map_continuousLinearMap T) y,
    continuousAnalysisCLM_apply_ae μ τ hτ (T.adjoint y)] with α h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2, T.adjoint_inner_right]

/-- Functoriality of `continuousSynthesisCLM` under `T : H →L[𝕜] H'`:
`θ_{T ∘ τ}^* = T ∘L θ_τ^*`. -/
theorem continuousSynthesisCLM_map_continuousLinearMap {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H') :
    continuousSynthesisCLM 𝕜 μ (fun α ↦ T (τ α)) (hτ.map_continuousLinearMap T) =
      T.comp (continuousSynthesisCLM 𝕜 μ τ hτ) := by
  rw [continuousSynthesisCLM_def, continuousAnalysisCLM_map_continuousLinearMap μ τ hτ T,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    continuousSynthesisCLM_def]

/-- Functoriality of `continuousFrameOp` under `T : H →L[𝕜] H'`:
`S_{T ∘ τ} = T ∘L S_τ ∘L T^*`. -/
theorem continuousFrameOp_map_continuousLinearMap {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H') :
    continuousFrameOp 𝕜 μ (fun α ↦ T (τ α)) (hτ.map_continuousLinearMap T) =
      T ∘L continuousFrameOp 𝕜 μ τ hτ ∘L T.adjoint := by
  rw [continuousFrameOp_def, continuousSynthesisCLM_map_continuousLinearMap μ τ hτ T,
    continuousAnalysisCLM_map_continuousLinearMap μ τ hτ T, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (continuousSynthesisCLM 𝕜 μ τ hτ), ← continuousFrameOp_def]

end Complete

section FiniteDimBochner

variable [FiniteDimensional 𝕜 H] [CompleteSpace H]

/-- In finite dimension, the synthesis operator is given by the Bochner integral
`θ_τ^* f = ∫ α, f α • τ α ∂μ`. -/
theorem continuousSynthesisCLM_eq_integral [NormedSpace ℝ H] (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (f : MeasureTheory.Lp 𝕜 2 μ) :
    continuousSynthesisCLM 𝕜 μ τ hτ f = ∫ α, f α • τ α ∂μ :=
  (Classical.choose_spec hτ).2.synthesisCLM_eq_integral f (hτ.integrable_smul (Lp.memLp f))

/-- In finite dimension, the continuous frame operator is given by the Bochner integral
`S_τ h = ∫ α, ⟪τ α, h⟫_𝕜 • τ α ∂μ`. -/
theorem continuousFrameOp_eq_integral [NormedSpace ℝ H] (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    continuousFrameOp 𝕜 μ τ hτ h = ∫ α, ⟪τ α, h⟫_𝕜 • τ α ∂μ :=
  (Classical.choose_spec hτ).2.frameCLM_eq_integral h (hτ.integrable_inner_smul h)

end FiniteDimBochner

section CountingMeasureBridge

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Every finite family `Φ : ι → H` is a continuous Bessel family with respect to counting measure.
-/
theorem isContinuousBesselFamily_count [Finite ι] (Φ : ι → H) :
    IsContinuousBesselFamily 𝕜 (Measure.count : Measure ι) Φ := by
  cases nonempty_fintype ι
  refine ⟨∑ i, ‖Φ i‖ ^ 2 + 1, isContinuousBesselWith_count_iff.mpr
    ⟨by positivity, fun h ↦ ?_⟩⟩
  calc ∑ i, ‖⟪Φ i, h⟫_𝕜‖ ^ 2
      ≤ ∑ i, (‖Φ i‖ * ‖h‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = (∑ i, ‖Φ i‖ ^ 2) * ‖h‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
    _ ≤ (∑ i, ‖Φ i‖ ^ 2 + 1) * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖h‖)

variable [Fintype ι] [CompleteSpace H]

/-- Under counting measure on a finite type `ι`, `continuousSynthesisCLM` evaluates to the finite
sum `∑ i, f i • Φ i`. -/
theorem continuousSynthesisCLM_count_apply (Φ : ι → H)
    (hΦ : IsContinuousBesselFamily 𝕜 (Measure.count : Measure ι) Φ)
    (f : MeasureTheory.Lp 𝕜 2 (Measure.count : Measure ι)) :
    continuousSynthesisCLM 𝕜 (Measure.count : Measure ι) Φ hΦ f = ∑ i, f i • Φ i := by
  refine ext_inner_right 𝕜 fun h ↦ ?_
  rw [inner_continuousSynthesisCLM_left_eq_integral, integral_fintype Integrable.of_finite,
    sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    inner_smul_left, RCLike.star_def]

/-- Under counting measure on a finite type `ι`, `continuousFrameOp` coincides with
`FiniteFrame.frameOp 𝕜 Φ`. -/
theorem continuousFrameOp_count_eq_frameOp (Φ : ι → H)
    (hΦ : IsContinuousBesselFamily 𝕜 (Measure.count : Measure ι) Φ) :
    continuousFrameOp 𝕜 (Measure.count : Measure ι) Φ hΦ = FiniteFrame.frameOp 𝕜 Φ := by
  ext1 v
  refine ext_inner_left 𝕜 fun u ↦ ?_
  rw [inner_continuousFrameOp_right, FiniteFrame.inner_frameOp_right,
    integral_fintype Integrable.of_finite]
  simp [Measure.real_def]

end CountingMeasureBridge

private lemma integrable_norm_inner_sq_of_bessel {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (h : H) :
    Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ :=
  let ⟨_, hb⟩ := hτ; hb.integrable_norm_inner_sq h

end AnalysisAndSynthesis

/-! ### Loewner Order, Frame Equivalences, and Invertibility -/

section Positivity

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

/-- The continuous frame operator is nonnegative in the Loewner order: `0 ≤ S_τ`. -/
@[simp]
theorem continuousFrameOp_nonneg (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) : 0 ≤ continuousFrameOp 𝕜 μ τ hτ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_continuousFrameOp μ τ hτ)

end Positivity

section FrameEquiv

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

/-- Topological linear isomorphism `H ≃L[𝕜] H` induced by the frame operator `S_τ` of a continuous
frame `τ`. -/
def continuousFrameEquiv (μ : Measure Ω) (τ : Ω → H)
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) : H ≃L[𝕜] H :=
  PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds.frameEquiv
    (Classical.choose_spec (Classical.choose_spec hf))

/-- The underlying continuous linear map of `continuousFrameEquiv` is `continuousFrameOp`. -/
@[simp]
theorem coe_continuousFrameEquiv (μ : Measure Ω) (τ : Ω → H)
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    (continuousFrameEquiv μ τ hf : H →L[𝕜] H) =
      continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily := by
  let hab : PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds 𝕜 τ μ _ _ :=
    Classical.choose_spec (Classical.choose_spec hf)
  exact hab.coe_frameEquiv.trans
    (continuousFrameOp_eq_frameCLM hf.isContinuousBesselFamily
      hab.isMeasurableContinuousBesselWithBound).symm

/-- The inverse of `continuousFrameEquiv` is `Ring.inverse (continuousFrameOp ...)`. -/
@[simp]
theorem coe_continuousFrameEquiv_symm (μ : Measure Ω) (τ : Ω → H)
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    ((continuousFrameEquiv μ τ hf).symm : H →L[𝕜] H) =
      Ring.inverse (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily) := by
  let e := continuousFrameEquiv μ τ hf
  let u : (H →L[𝕜] H)ˣ :=
    ⟨(e : H →L[𝕜] H), (e.symm : H →L[𝕜] H),
      by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩
  have hinv : Ring.inverse (u : H →L[𝕜] H) = (↑u⁻¹ : H →L[𝕜] H) := Ring.inverse_unit u
  change (↑u⁻¹ : H →L[𝕜] H) = _
  rw [← hinv]
  exact congrArg Ring.inverse (coe_continuousFrameEquiv μ τ hf)

private lemma ringInverse_continuousFrameOp_eq_frameEquiv_symm {μ : Measure Ω} {a b : ℝ}
    {τ : Ω → H} (hf : IsContinuousFrameWith 𝕜 μ a b τ) :
    Ring.inverse (continuousFrameOp 𝕜 μ τ hf.toIsContinuousBesselWith.isContinuousBesselFamily) =
      (PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds.frameEquiv hf).symm := by
  let hf' : PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds 𝕜 τ μ a b := hf
  let e := hf'.frameEquiv
  let u : (H →L[𝕜] H)ˣ :=
    ⟨(e : H →L[𝕜] H), (e.symm : H →L[𝕜] H),
      by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩
  have hS : continuousFrameOp 𝕜 μ τ hf.toIsContinuousBesselWith.isContinuousBesselFamily =
      (u : H →L[𝕜] H) :=
    (continuousFrameOp_eq_frameCLM hf.toIsContinuousBesselWith.isContinuousBesselFamily
      hf'.isMeasurableContinuousBesselWithBound).trans hf'.coe_frameEquiv.symm
  rw [hS, Ring.inverse_unit]
  rfl

/-- Operator norm bound `‖Ring.inverse S_τ‖ ≤ a⁻¹` for a continuous frame with lower bound `a`.
-/
theorem IsContinuousFrameWith.norm_ringInverse_continuousFrameOp_le {μ : Measure Ω} {a b : ℝ}
    {τ : Ω → H} (hf : IsContinuousFrameWith 𝕜 μ a b τ) :
    ‖Ring.inverse (continuousFrameOp 𝕜 μ τ
      hf.toIsContinuousBesselWith.isContinuousBesselFamily)‖ ≤ a⁻¹ := by
  rw [ringInverse_continuousFrameOp_eq_frameEquiv_symm hf]
  exact PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds.norm_frameEquiv_symm_le hf

end FrameEquiv

section LoewnerOrder

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
  [MeasurableSpace Ω]

/-- A `b`-Bessel family satisfies `S_τ ≤ b • 1` in the Loewner order. -/
theorem continuousFrameOp_le_smul_one_of_isContinuousBesselWith {μ : Measure Ω} {b : ℝ}
    {τ : Ω → H} (hb : IsContinuousBesselWith 𝕜 μ b τ) :
    continuousFrameOp 𝕜 μ τ hb.isContinuousBesselFamily ≤ b • (1 : H →L[𝕜] H) :=
  (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
    (continuousFrameOp_nonneg μ τ _) hb.nonneg).mp (norm_continuousFrameOp_le hb)

/-- Given a continuous Bessel family `τ`, `τ` has Bessel bound `b` iff `0 < b` and
`S_τ ≤ b • 1`. -/
theorem isContinuousBesselWith_iff_le_smul_one (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) {b : ℝ} :
    IsContinuousBesselWith 𝕜 μ b τ ↔
      0 < b ∧ continuousFrameOp 𝕜 μ τ hτ ≤ b • (1 : H →L[𝕜] H) := by
  refine ⟨fun hb ↦ ⟨hb.pos, continuousFrameOp_le_smul_one_of_isContinuousBesselWith hb⟩,
    fun ⟨hb, hle⟩ ↦ isContinuousBesselWith_iff.mpr
      ⟨hb, hτ.measurable_inner, integrable_norm_inner_sq_of_bessel hτ, fun h ↦ ?_⟩⟩
  have hup := (ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn
    (isSelfAdjoint_continuousFrameOp μ τ hτ)).mp hle
  simpa only [re_inner_continuousFrameOp_self] using
    (ContinuousLinearMap.upperFormBoundOn_iff _ ⊤ _).mp hup h Submodule.mem_top

/-- Loewner-order characterization of continuous frame bounds `(a, b)`: given a continuous Bessel
family `τ`, `IsContinuousFrameWith 𝕜 μ a b τ` holds iff `0 < a ≤ b` and `a • 1 ≤ S_τ ≤ b • 1`. -/
theorem isContinuousFrameWith_iff_loewner (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) {a b : ℝ} :
    IsContinuousFrameWith 𝕜 μ a b τ ↔
      0 < a ∧ a ≤ b ∧ a • (1 : H →L[𝕜] H) ≤ continuousFrameOp 𝕜 μ τ hτ ∧
        continuousFrameOp 𝕜 μ τ hτ ≤ b • (1 : H →L[𝕜] H) := by
  rw [isContinuousFrameWith_iff_bessel, isContinuousBesselWith_iff_le_smul_one μ τ hτ,
    ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn (isSelfAdjoint_continuousFrameOp μ τ hτ),
    ContinuousLinearMap.lowerFormBoundOn_iff]
  simp only [Submodule.mem_top, forall_true_left, re_inner_continuousFrameOp_self]
  exact ⟨fun ⟨ha, hab, ⟨_, hhi⟩, hlo⟩ ↦ ⟨ha, hab, hlo, hhi⟩,
    fun ⟨ha, hab, hlo, hhi⟩ ↦ ⟨ha, hab, ⟨ha.trans_le hab, hhi⟩, hlo⟩⟩

/-- For any continuous frame with bounds `(a, b)`, `a • 1 ≤ S_τ` and `S_τ ≤ b • 1`. -/
theorem IsContinuousFrameWith.loewner_continuousFrameOp {μ : Measure Ω} {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) :
    a • (1 : H →L[𝕜] H) ≤
        continuousFrameOp 𝕜 μ τ hf.toIsContinuousBesselWith.isContinuousBesselFamily ∧
      continuousFrameOp 𝕜 μ τ hf.toIsContinuousBesselWith.isContinuousBesselFamily ≤
        b • (1 : H →L[𝕜] H) :=
  ((isContinuousFrameWith_iff_loewner μ τ _).mp hf).2.2

/-- A continuous Bessel family `τ` is a continuous frame iff `S_τ` is strictly positive. -/
theorem isWeaklyMeasurableContinuousFrame_iff_isStrictlyPositive_continuousFrameOp (μ
  : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    IsWeaklyMeasurableContinuousFrame 𝕜 μ τ ↔ IsStrictlyPositive (continuousFrameOp 𝕜 μ τ hτ) := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun hsp ↦ ?_⟩
  · have hlo := (isContinuousFrameWith_iff_loewner μ τ hτ).mp hab
    exact ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      (isSelfAdjoint_continuousFrameOp μ τ hτ) hlo.1 hlo.2.2.1
  · obtain ⟨_, a, ha, hcoerc⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
    refine ⟨a, max a ‖continuousFrameOp 𝕜 μ τ hτ‖,
      (isContinuousFrameWith_iff_loewner μ τ hτ).mpr ⟨ha, le_max_left _ _, ?_, ?_⟩⟩
    · rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
        (isSelfAdjoint_continuousFrameOp μ τ hτ), ContinuousLinearMap.lowerFormBoundOn_iff]
      intro x _
      rw [inner_re_symm]
      exact hcoerc x
    · exact (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
        (continuousFrameOp_nonneg μ τ hτ) (le_max_of_le_right (norm_nonneg _))).mp
        (le_max_right _ _)

/-- The continuous frame operator of any continuous frame is strictly positive. -/
theorem IsWeaklyMeasurableContinuousFrame.isStrictlyPositive_continuousFrameOp {μ
  : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    IsStrictlyPositive (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily) :=
  (isWeaklyMeasurableContinuousFrame_iff_isStrictlyPositive_continuousFrameOp μ τ _).mp hf

/-- The continuous frame operator of any continuous frame is a unit in `H →L[𝕜] H`. -/
theorem IsWeaklyMeasurableContinuousFrame.isUnit_continuousFrameOp {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    IsUnit (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily) :=
  hf.isStrictlyPositive_continuousFrameOp.isUnit

/-- A continuous Bessel family `τ` is an `a`-tight continuous frame iff `0 < a` and
`S_τ = a • 1`. -/
theorem isTightContinuousFrameWith_iff_continuousFrameOp_eq_smul_one (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) {a : ℝ} :
    IsTightContinuousFrameWith 𝕜 μ a τ ↔
      0 < a ∧ continuousFrameOp 𝕜 μ τ hτ = a • (1 : H →L[𝕜] H) := by
  rw [isTightContinuousFrameWith_iff, isContinuousFrameWith_iff_loewner μ τ hτ]
  exact ⟨fun ⟨ha, _, hle, hge⟩ ↦ ⟨ha, le_antisymm hge hle⟩,
    fun ⟨ha, heq⟩ ↦ ⟨ha, le_rfl, heq.ge, heq.le⟩⟩

/-- A continuous Bessel family `τ` is a Parseval continuous frame iff `S_τ = 1`. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_iff_continuousFrameOp_eq_one (μ
  : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ τ ↔ continuousFrameOp 𝕜 μ τ hτ = 1 := by
  rw [isWeaklyMeasurableParsevalContinuousFrame_iff,
    isTightContinuousFrameWith_iff_continuousFrameOp_eq_smul_one,
    one_smul]
  exact and_iff_right zero_lt_one

/-- `Ring.inverse S_τ` is strictly positive for any continuous frame `τ`. -/
theorem isStrictlyPositive_ringInverse_continuousFrameOp {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    IsStrictlyPositive (Ring.inverse (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily)) :=
  hf.isStrictlyPositive_continuousFrameOp.ringInverse

/-- `Ring.inverse S_τ` is self-adjoint for any continuous frame `τ`. -/
theorem isSelfAdjoint_ringInverse_continuousFrameOp {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    IsSelfAdjoint (Ring.inverse (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily)) :=
  (isStrictlyPositive_ringInverse_continuousFrameOp hf).nonneg.isSelfAdjoint

/-- `Ring.inverse S_τ` is positive in the Loewner order (`0 ≤ S_τ⁻¹`). -/
theorem ringInverse_continuousFrameOp_nonneg {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    0 ≤ Ring.inverse (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily) :=
  (isStrictlyPositive_ringInverse_continuousFrameOp hf).nonneg

/-- Inverse Loewner bounds for a continuous frame with bounds `(a, b)`:
`b⁻¹ • 1 ≤ Ring.inverse S_τ ≤ a⁻¹ • 1`. -/
theorem IsContinuousFrameWith.loewner_ringInverse_continuousFrameOp {μ : Measure Ω} {a b : ℝ}
    {τ : Ω → H} (hf : IsContinuousFrameWith 𝕜 μ a b τ) :
    let S := continuousFrameOp 𝕜 μ τ hf.toIsContinuousBesselWith.isContinuousBesselFamily
    b⁻¹ • (1 : H →L[𝕜] H) ≤ Ring.inverse S ∧ Ring.inverse S ≤ a⁻¹ • (1 : H →L[𝕜] H) := by
  let hf' : PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds 𝕜 τ μ a b := hf
  dsimp only
  rw [ringInverse_continuousFrameOp_eq_frameEquiv_symm hf,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
      hf'.isSelfAdjoint_frameEquiv_symm b⁻¹ a⁻¹,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  exact ⟨fun x _ ↦ (hf'.re_inner_frameEquiv_symm_bounds x).1,
    fun x _ ↦ (hf'.re_inner_frameEquiv_symm_bounds x).2⟩

end LoewnerOrder

/-! ### Finite-Dimensional Spectral Trace Identities and Jensen Power Bounds -/

section TraceFormulas

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω]

/-- In finite dimension, for any continuous Bessel family `τ` and bounded operator `T : H →L[𝕜] H`,
`α ↦ ⟪τ α, T (τ α)⟫_𝕜` is `μ`-integrable. -/
theorem integrable_inner_continuousLinearMap_apply_self (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H) :
    Integrable (fun α ↦ ⟪τ α, T (τ α)⟫_𝕜) μ := by
  let b := stdOrthonormalBasis 𝕜 H
  have hsum : (fun α ↦ ⟪τ α, T (τ α)⟫_𝕜) =
      fun α ↦ ∑ i, ⟪b i, τ α⟫_𝕜 * ⟪τ α, T (b i)⟫_𝕜 := by
    ext α
    rw [← T.adjoint_inner_left, ← b.sum_inner_mul_inner (T.adjoint (τ α)) (τ α)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.adjoint_inner_left, mul_comm]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_inner_mul_inner μ hτ hτ (b i) (T (b i))

/-- In finite dimension, `tr(S_τ ∘L T) = ∫ α, ⟪τ α, T (τ α)⟫_𝕜 ∂μ` for every bounded linear
operator `T : H →L[𝕜] H`. -/
theorem trace_continuousFrameOp_comp (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H) :
    LinearMap.trace 𝕜 H ((continuousFrameOp 𝕜 μ τ hτ).comp T).toLinearMap =
      ∫ α, ⟪τ α, T (τ α)⟫_𝕜 ∂μ := by
  let b := stdOrthonormalBasis 𝕜 H
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
  have hterm : ∀ i, ⟪b i, (continuousFrameOp 𝕜 μ τ hτ ∘L T) (b i)⟫_𝕜 =
      ∫ α, ⟪b i, τ α⟫_𝕜 * ⟪τ α, T (b i)⟫_𝕜 ∂μ := fun i ↦ by
    rw [ContinuousLinearMap.comp_apply, inner_continuousFrameOp_right]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_inner_mul_inner μ hτ hτ (b i) (T (b i))]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only
  rw [← T.adjoint_inner_left, ← b.sum_inner_mul_inner (T.adjoint (τ α)) (τ α)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.adjoint_inner_left, mul_comm]

/-- In finite dimension, `tr(T ∘L S_τ) = ∫ α, ⟪τ α, T (τ α)⟫_𝕜 ∂μ` for every bounded linear
operator `T : H →L[𝕜] H`. -/
theorem trace_comp_continuousFrameOp (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H) :
    LinearMap.trace 𝕜 H (T.comp (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap =
      ∫ α, ⟪τ α, T (τ α)⟫_𝕜 ∂μ := by
  change LinearMap.trace 𝕜 H
      (T.toLinearMap.comp (continuousFrameOp 𝕜 μ τ hτ).toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  exact trace_continuousFrameOp_comp μ hτ T

/-- First trace identity: in finite dimension, `tr(S_τ) = ∫ α, ‖τ α‖ ^ 2 ∂μ` (in `𝕜`). -/
theorem trace_continuousFrameOp (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ).toLinearMap =
      ((∫ α, ‖τ α‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  have h := trace_continuousFrameOp_comp μ hτ 1
  simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    integral_ofReal] at h
  exact h

/-- Real first trace identity: `RCLike.re (tr(S_τ)) = ∫ α, ‖τ α‖ ^ 2 ∂μ`. -/
theorem re_trace_continuousFrameOp (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ).toLinearMap) =
      ∫ α, ‖τ α‖ ^ 2 ∂μ := by
  rw [trace_continuousFrameOp, RCLike.ofReal_re]

/-- In finite dimension, for any two continuous Bessel families `τ, ω`,
`α ↦ ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ` is `μ`-integrable. -/
theorem integrable_integral_norm_inner_sq (μ : Measure Ω) {τ ω : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hω : IsContinuousBesselFamily 𝕜 μ ω) :
    Integrable (fun α ↦ ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ) μ := by
  have heq : (fun α ↦ ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ) =
      fun α ↦ RCLike.re ⟪τ α, continuousFrameOp 𝕜 μ ω hω (τ α)⟫_𝕜 := by
    ext α
    simp_rw [norm_inner_symm (τ α)]
    rw [inner_continuousFrameOp_self, RCLike.ofReal_re]
  rw [heq]
  exact RCLike.reCLM.integrable_comp
    (integrable_inner_continuousLinearMap_apply_self μ hτ (continuousFrameOp 𝕜 μ ω hω))

/-- In finite dimension, `tr(S_τ ∘L S_ω) = ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ` (in `𝕜`). -/
theorem trace_continuousFrameOp_comp_continuousFrameOp (μ : Measure Ω) {τ ω : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hω : IsContinuousBesselFamily 𝕜 μ ω) :
    LinearMap.trace 𝕜 H ((continuousFrameOp 𝕜 μ τ hτ).comp
        (continuousFrameOp 𝕜 μ ω hω)).toLinearMap =
      ((∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ : ℝ) : 𝕜) := by
  rw [trace_continuousFrameOp_comp μ hτ (continuousFrameOp 𝕜 μ ω hω), ← integral_ofReal]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only
  simp_rw [norm_inner_symm (τ α)]
  exact inner_continuousFrameOp_self μ ω hω (τ α)

/-- In finite dimension, the iterated cross-Gram integrals of two continuous Bessel families
commute without assuming `SFinite μ`:
`∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ = ∫ β, ∫ α, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem integral_integral_norm_inner_sq_comm (μ : Measure Ω) {τ ω : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hω : IsContinuousBesselFamily 𝕜 μ ω) :
    ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ = ∫ β, ∫ α, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ := by
  have h1 := congrArg RCLike.re (trace_continuousFrameOp_comp_continuousFrameOp μ hτ hω)
  have h2 := congrArg RCLike.re (trace_continuousFrameOp_comp_continuousFrameOp μ hω hτ)
  rw [RCLike.ofReal_re] at h1 h2
  have hcomm : LinearMap.trace 𝕜 H
      ((continuousFrameOp 𝕜 μ τ hτ).toLinearMap.comp (continuousFrameOp 𝕜 μ ω hω).toLinearMap) =
      LinearMap.trace 𝕜 H
      ((continuousFrameOp 𝕜 μ ω hω).toLinearMap.comp (continuousFrameOp 𝕜 μ τ hτ).toLinearMap) :=
    LinearMap.trace_comp_comm' _ _
  rw [← h1]
  change RCLike.re (LinearMap.trace 𝕜 H
      ((continuousFrameOp 𝕜 μ τ hτ).toLinearMap.comp
        (continuousFrameOp 𝕜 μ ω hω).toLinearMap)) = _
  rw [hcomm]
  change RCLike.re (LinearMap.trace 𝕜 H
      ((continuousFrameOp 𝕜 μ ω hω).comp (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap) = _
  rw [h2]
  simp_rw [norm_inner_symm]

/-- Second trace identity: in finite dimension,
`tr(S_τ ^ 2) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ` (in `𝕜`). -/
theorem trace_continuousFrameOp_sq (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ ^ 2).toLinearMap =
      ((∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ : ℝ) : 𝕜) := by
  rw [sq, ContinuousLinearMap.mul_def]
  exact trace_continuousFrameOp_comp_continuousFrameOp μ hτ hτ

/-- Real second trace identity:
`RCLike.re (tr(S_τ ^ 2)) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem re_trace_continuousFrameOp_sq (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ ^ 2).toLinearMap) =
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ := by
  rw [trace_continuousFrameOp_sq, RCLike.ofReal_re]

/-- Swapping the order of integration in the self-Gram integral:
`∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ = ∫ β, ∫ α, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem integral_integral_norm_inner_self_sq_swap (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ = ∫ β, ∫ α, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ :=
  integral_integral_norm_inner_sq_comm μ hτ hτ

private lemma sum_sq_sub_sq_sum_div {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) :
    ∑ k : Fin d, (lam k - (∑ j : Fin d, lam j) / (d : ℝ)) ^ 2 =
      ∑ k : Fin d, lam k ^ 2 - (∑ k : Fin d, lam k) ^ 2 / (d : ℝ) := by
  set c : ℝ := (∑ j : Fin d, lam j) / (d : ℝ)
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  calc ∑ k : Fin d, (lam k - c) ^ 2
      = ∑ k : Fin d, (lam k ^ 2 - 2 * c * lam k + c ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k : Fin d, lam k ^ 2 - 2 * c * (∑ k : Fin d, lam k) + (d : ℝ) * c ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = ∑ k : Fin d, lam k ^ 2 - (∑ k : Fin d, lam k) ^ 2 / (d : ℝ) := by
          dsimp only [c]; field_simp [hd0]; ring

private lemma re_trace_sq_eq_sum_sq_eigenvalues (S : H →L[𝕜] H) (hS : IsSelfAdjoint S)
    {d : ℕ} (hn : Module.finrank 𝕜 H = d) :
    RCLike.re (LinearMap.trace 𝕜 H (S ^ 2).toLinearMap) =
      ∑ k : Fin d, (hS.isSymmetric.eigenvalues hn k) ^ 2 := by
  set b := hS.isSymmetric.eigenvectorBasis hn
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis (S ^ 2) b, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbi : S (b k) = (hS.isSymmetric.eigenvalues hn k : 𝕜) • b k :=
    hS.isSymmetric.apply_eigenvectorBasis hn k
  have hbk : (S ^ 2) (b k) = ((hS.isSymmetric.eigenvalues hn k ^ 2 : ℝ) : 𝕜) • b k := by
    rw [sq, mul_apply_eq_comp, hbi, map_smul, hbi, smul_smul, ← RCLike.ofReal_mul, ← sq]
  rw [hbk, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one k,
    RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]

omit [FiniteDimensional 𝕜 H] in
private lemma continuousFrameOp_eq_smul_one_iff_isTight (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) {c : ℝ} (hc : 0 < c) :
    continuousFrameOp 𝕜 μ τ hτ = (c : 𝕜) • (1 : H →L[𝕜] H) ↔
      IsTightContinuousFrameWith 𝕜 μ c τ :=
  ((Classical.choose_spec hτ).2.isTightFrameWithBound_iff_frameCLM_eq_smul hc).symm

omit [CompleteSpace H] in
private lemma re_trace_smul_one (c : ℝ) :
    RCLike.re (LinearMap.trace 𝕜 H (((c : 𝕜) • (1 : H →L[𝕜] H))).toLinearMap) =
      (Module.finrank 𝕜 H : ℝ) * c := by
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _
    (stdOrthonormalBasis 𝕜 H), map_sum]
  simp only [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Cauchy--Schwarz trace bound: `(re tr S_τ) ^ 2 / d ≤ re tr (S_τ ^ 2)`. -/
theorem re_trace_continuousFrameOp_sq_ge (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H) :
    RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ).toLinearMap) ^ 2 /
        (Module.finrank 𝕜 H : ℝ) ≤
      RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ ^ 2).toLinearMap) := by
  set S := continuousFrameOp 𝕜 μ τ hτ
  have hsa := isSelfAdjoint_continuousFrameOp μ τ hτ
  have h1 : RCLike.re (LinearMap.trace 𝕜 H S.toLinearMap) =
      ∑ k : Fin (Module.finrank 𝕜 H), hsa.isSymmetric.eigenvalues rfl k := by
    rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues hsa rfl, map_sum]
    simp only [RCLike.ofReal_re]
  have h2 := re_trace_sq_eq_sum_sq_eigenvalues S hsa rfl
  have hid := sum_sq_sub_sq_sum_div hd (hsa.isSymmetric.eigenvalues rfl)
  have hnn : 0 ≤ ∑ k : Fin (Module.finrank 𝕜 H),
      (hsa.isSymmetric.eigenvalues rfl k -
        (∑ j : Fin (Module.finrank 𝕜 H), hsa.isSymmetric.eigenvalues rfl j) /
          (Module.finrank 𝕜 H : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [h1, h2]; linarith

/-- Cauchy--Schwarz higher-order Gram lower bound:
`(∫ α, ‖τ α‖ ^ 2 ∂μ) ^ 2 / d ≤ ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem integral_integral_norm_inner_sq_ge (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H) :
    (∫ α, ‖τ α‖ ^ 2 ∂μ) ^ 2 / (Module.finrank 𝕜 H : ℝ) ≤
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ := by
  rw [← re_trace_continuousFrameOp μ hτ, ← re_trace_continuousFrameOp_sq μ hτ]
  exact re_trace_continuousFrameOp_sq_ge μ hτ hd

/-- Equality in the Cauchy--Schwarz trace bound holds iff `S_τ = ((re tr S_τ) / d) • 1`. -/
theorem re_trace_continuousFrameOp_sq_eq_iff (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H) :
    RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ ^ 2).toLinearMap) =
        RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ).toLinearMap) ^ 2 /
          (Module.finrank 𝕜 H : ℝ) ↔
      continuousFrameOp 𝕜 μ τ hτ =
        (((RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ).toLinearMap) /
          (Module.finrank 𝕜 H : ℝ) : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) := by
  set S := continuousFrameOp 𝕜 μ τ hτ
  have hsa := isSelfAdjoint_continuousFrameOp μ τ hτ
  set trRe := RCLike.re (LinearMap.trace 𝕜 H S.toLinearMap)
  have h1 : trRe = ∑ k : Fin (Module.finrank 𝕜 H), hsa.isSymmetric.eigenvalues rfl k := by
    rw [show trRe = RCLike.re (LinearMap.trace 𝕜 H S.toLinearMap) from rfl,
      ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues hsa rfl, map_sum]
    simp only [RCLike.ofReal_re]
  have h2 := re_trace_sq_eq_sum_sq_eigenvalues S hsa rfl
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hsum0 : ∑ k : Fin (Module.finrank 𝕜 H),
        (hsa.isSymmetric.eigenvalues rfl k - trRe / (Module.finrank 𝕜 H : ℝ)) ^ 2 = 0 := by
      rw [h1, sum_sq_sub_sq_sum_div hd (hsa.isSymmetric.eigenvalues rfl), ← h1, ← h2, heq, sub_self]
    have hlam : ∀ k : Fin (Module.finrank 𝕜 H),
        hsa.isSymmetric.eigenvalues rfl k = trRe / (Module.finrank 𝕜 H : ℝ) := fun k ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k (Finset.mem_univ k)))
    set b := hsa.isSymmetric.eigenvectorBasis (rfl : Module.finrank 𝕜 H = Module.finrank 𝕜 H)
    apply ContinuousLinearMap.coe_inj.mp
    refine b.toBasis.ext fun k ↦ ?_
    have hbi : S (b k) = (hsa.isSymmetric.eigenvalues rfl k : 𝕜) • b k :=
      hsa.isSymmetric.apply_eigenvectorBasis rfl k
    change S (b k) = (((trRe / (Module.finrank 𝕜 H : ℝ) : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) (b k)
    rw [hbi, hlam k, smul_apply, one_apply_eq_self]
  · have hsq : S ^ 2 =
        ((((trRe / (Module.finrank 𝕜 H : ℝ)) ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) := by
      rw [heq, smul_pow, one_pow, ← RCLike.ofReal_pow]
    rw [hsq, re_trace_smul_one]
    have hd0 : (Module.finrank 𝕜 H : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    field_simp [hd0]

/-- Equality in the Cauchy--Schwarz Gram bound holds iff `τ` is a tight continuous frame
(when `0 < ∫ α, ‖τ α‖ ^ 2 ∂μ`). -/
theorem integral_integral_norm_inner_sq_eq_iff_isTightContinuousFrameWith (μ : Measure Ω)
    {τ : Ω → H} (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H)
    (hpos : 0 < ∫ α, ‖τ α‖ ^ 2 ∂μ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ =
        (∫ α, ‖τ α‖ ^ 2 ∂μ) ^ 2 / (Module.finrank 𝕜 H : ℝ) ↔
      IsTightContinuousFrameWith 𝕜 μ ((∫ α, ‖τ α‖ ^ 2 ∂μ) / (Module.finrank 𝕜 H : ℝ)) τ := by
  have hc : 0 < (∫ α, ‖τ α‖ ^ 2 ∂μ) / (Module.finrank 𝕜 H : ℝ) :=
    div_pos hpos (Nat.cast_pos.mpr hd)
  rw [← re_trace_continuousFrameOp_sq μ hτ, ← re_trace_continuousFrameOp μ hτ,
    re_trace_continuousFrameOp_sq_eq_iff μ hτ hd, re_trace_continuousFrameOp μ hτ,
    continuousFrameOp_eq_smul_one_iff_isTight μ hτ hc]

/-- Equality in the Cauchy--Schwarz Gram bound holds iff `τ` is a tight continuous frame
(when `0 < ∫ α, ‖τ α‖ ^ 2 ∂μ`). -/
theorem integral_integral_norm_inner_sq_eq_iff_isTightContinuousFrame (μ : Measure Ω)
    {τ : Ω → H} (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H)
    (hpos : 0 < ∫ α, ‖τ α‖ ^ 2 ∂μ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ =
        (∫ α, ‖τ α‖ ^ 2 ∂μ) ^ 2 / (Module.finrank 𝕜 H : ℝ) ↔
      IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ := by
  rw [integral_integral_norm_inner_sq_eq_iff_isTightContinuousFrameWith μ hτ hd hpos]
  refine ⟨fun ht ↦ ⟨_, ht⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  have hS : continuousFrameOp 𝕜 μ τ hτ = (a : 𝕜) • (1 : H →L[𝕜] H) :=
    (continuousFrameOp_eq_smul_one_iff_isTight μ hτ ha.pos).mpr ha
  have htr : ∫ α, ‖τ α‖ ^ 2 ∂μ = (Module.finrank 𝕜 H : ℝ) * a := by
    rw [← re_trace_continuousFrameOp μ hτ, hS, re_trace_smul_one]
  have haeq : (∫ α, ‖τ α‖ ^ 2 ∂μ) / (Module.finrank 𝕜 H : ℝ) = a := by
    rw [htr, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hd).ne']
  rwa [haeq]

section JensenTraceBounds

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private lemma jensen_trace_rpow_setup (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H)
    (hnorm : IsNormalizedFamily τ) (hμ : 0 < μ Set.univ) (r : ℝ) :
    let d := Module.finrank 𝕜 H
    let hsa := isSelfAdjoint_continuousFrameOp μ τ hτ
    let lam := hsa.isSymmetric.eigenvalues (rfl : Module.finrank 𝕜 H = d)
    0 < μ.real Set.univ ∧ (∀ k : Fin d, 0 ≤ lam k) ∧ ∑ k : Fin d, lam k = μ.real Set.univ ∧
      RCLike.re (LinearMap.trace 𝕜 H
        (cfc (fun t : ℝ ↦ t ^ r) (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap) =
        ∑ k : Fin d, (lam k) ^ r ∧
      ∑ _k : Fin d, (d : ℝ)⁻¹ = 1 ∧
      (μ.real Set.univ / (d : ℝ)) ^ (r - 1) =
        (μ.real Set.univ)⁻¹ * ((d : ℝ) * (μ.real Set.univ / (d : ℝ)) ^ r) := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hμ_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)
  have hd_pos : (0 : ℝ) < (Module.finrank 𝕜 H : ℝ) := Nat.cast_pos.mpr hd
  have hsa := isSelfAdjoint_continuousFrameOp μ τ hτ
  have hlam0 : ∀ k : Fin (Module.finrank 𝕜 H), 0 ≤ hsa.isSymmetric.eigenvalues rfl k := by
    rw [← ContinuousLinearMap.smul_one_le_iff_forall_le_eigenvalues hsa rfl, zero_smul]
    exact continuousFrameOp_nonneg μ τ hτ
  have hsum_lam : ∑ k : Fin (Module.finrank 𝕜 H), hsa.isSymmetric.eigenvalues rfl k =
      μ.real Set.univ := by
    have h1 : RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ).toLinearMap) =
        ∑ k : Fin (Module.finrank 𝕜 H), hsa.isSymmetric.eigenvalues rfl k := by
      rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues hsa rfl, map_sum]
      simp only [RCLike.ofReal_re]
    rw [← h1, re_trace_continuousFrameOp]
    simp only [hnorm.norm_pow_eq_one 2, integral_const, smul_eq_mul, mul_one]
  have htr_cfc : RCLike.re (LinearMap.trace 𝕜 H
      (cfc (fun t : ℝ ↦ t ^ r) (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap) =
      ∑ k : Fin (Module.finrank 𝕜 H), (hsa.isSymmetric.eigenvalues rfl k) ^ r := by
    rw [ContinuousLinearMap.trace_cfc_eq_sum_eigenvalues hsa rfl (fun t : ℝ ↦ t ^ r), map_sum]
    simp only [RCLike.ofReal_re]
  have hw_sum : ∑ _k : Fin (Module.finrank 𝕜 H), ((Module.finrank 𝕜 H : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, mul_inv_cancel₀ hd_pos.ne']
  have hpow : (μ.real Set.univ / (Module.finrank 𝕜 H : ℝ)) ^ (r - 1) =
      (μ.real Set.univ)⁻¹ *
        ((Module.finrank 𝕜 H : ℝ) * (μ.real Set.univ / (Module.finrank 𝕜 H : ℝ)) ^ r) := by
    rw [Real.rpow_sub (div_pos hμ_pos hd_pos) r 1, Real.rpow_one]
    field_simp [hμ_pos.ne', hd_pos.ne']
  exact ⟨hμ_pos, hlam0, hsum_lam, htr_cfc, hw_sum, hpow⟩

/-- Jensen spectral trace power lower bound for `r ≥ 1`: for a normalized continuous Bessel
family on a positive-measure space in dimension `d ≥ 1`,
`(μ(Ω) / d) ^ (r - 1) ≤ (1 / μ(Ω)) * Re tr(cfc (fun t ↦ t ^ r) S_τ)`. -/
theorem re_trace_cfc_rpow_ge_of_one_le (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H)
    (hnorm : IsNormalizedFamily τ) (hμ : 0 < μ Set.univ) {r : ℝ} (hr : 1 ≤ r) :
    (μ.real Set.univ / (Module.finrank 𝕜 H : ℝ)) ^ (r - 1) ≤
      (μ.real Set.univ)⁻¹ * RCLike.re (LinearMap.trace 𝕜 H
        (cfc (fun t : ℝ ↦ t ^ r) (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap) := by
  obtain ⟨hμ_pos, hlam0, hsum_lam, htr_cfc, hw_sum, hpow⟩ :=
    jensen_trace_rpow_setup μ hτ hd hnorm hμ r
  have hd_pos : (0 : ℝ) < (Module.finrank 𝕜 H : ℝ) := Nat.cast_pos.mpr hd
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin (Module.finrank 𝕜 H) ↦ (Module.finrank 𝕜 H : ℝ)⁻¹) _
    (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw_sum (fun k _ ↦ hlam0 k) hr
  simp_rw [← Finset.mul_sum, hsum_lam, ← htr_cfc, inv_mul_eq_div] at hjensen
  rw [hpow]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hd_pos).mp hjensen) (inv_nonneg.mpr hμ_pos.le)

/-- Jensen spectral trace power upper bound for `0 < r < 1`: for a normalized continuous Bessel
family on a positive-measure space in dimension `d ≥ 1`,
`(1 / μ(Ω)) * Re tr(cfc (fun t ↦ t ^ r) S_τ) ≤ (μ(Ω) / d) ^ (r - 1)`. -/
theorem re_trace_cfc_rpow_le_of_lt_one (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H)
    (hnorm : IsNormalizedFamily τ) (hμ : 0 < μ Set.univ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (μ.real Set.univ)⁻¹ * RCLike.re (LinearMap.trace 𝕜 H
        (cfc (fun t : ℝ ↦ t ^ r) (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap) ≤
      (μ.real Set.univ / (Module.finrank 𝕜 H : ℝ)) ^ (r - 1) := by
  obtain ⟨hμ_pos, hlam0, hsum_lam, htr_cfc, hw_sum, hpow⟩ :=
    jensen_trace_rpow_setup μ hτ hd hnorm hμ r
  have hd_pos : (0 : ℝ) < (Module.finrank 𝕜 H : ℝ) := Nat.cast_pos.mpr hd
  have hjensen := (Real.concaveOn_rpow hr0.le hr1.le).le_map_sum
    (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw_sum (fun k _ ↦ hlam0 k)
  simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum_lam, ← htr_cfc, inv_mul_eq_div] at hjensen
  rw [hpow]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hd_pos).mp hjensen) (inv_nonneg.mpr hμ_pos.le)

end JensenTraceBounds

end TraceFormulas

end InnerProductSpace
