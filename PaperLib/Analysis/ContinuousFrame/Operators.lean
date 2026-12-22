module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import PaperLib.Analysis.ContinuousFrame.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Continuous Generalized Frame Operators and Canonical Duals

Operator theory for continuous $g$-Bessel families and continuous $g$-frames on Hilbert spaces over
an `RCLike` scalar field `𝕜`: the continuous $g$-analysis operator `contGAnalysisCLM`, the
continuous $g$-synthesis operator `contGSynthesisCLM` (with weak-integral evaluation and Bochner
integral agreement), the continuous $g$-frame operator `contGFrameCLM`, the mixed continuous
$g$-frame operator `contGMixedFrameCLM` and its measurable-subset restriction
`contGMixedFrameOnCLM`, Loewner-order bounds, frame-operator invertibility, and canonical dual
continuous $g$-frame reconstruction.

## Main declarations

- Analysis & synthesis operators (`InnerProductSpace`):
  `contGAnalysisCLM`, `contGAnalysisCLM_apply`, `contGAnalysisCLM_of_not`,
  `norm_contGAnalysisCLM_apply_sq`, `IsContinuousGBesselWithBound.opNorm_contGAnalysisCLM_le`,
  `contGSynthesisCLM`, `contGSynthesisCLM_def`, `adjoint_contGSynthesisCLM`,
  `inner_contGSynthesisCLM_left`, `inner_contGSynthesisCLM_right`, `inner_contGSynthesisCLM_mk`,
  `inner_contGSynthesisCLM_mk_left`, `contGSynthesisCLM_mk_eq_integral`,
  `IsContinuousGBesselWithBound.opNorm_contGSynthesisCLM_le`, `contGAnalysisCLM_comp_right`,
  `contGSynthesisCLM_comp_adjoint`.
- Frame, mixed frame, and restricted mixed frame operators (`InnerProductSpace`):
  `contGFrameCLM`, `contGFrameCLM_def`, `contGFrameCLM_apply`, `inner_contGFrameCLM_left`,
  `re_inner_contGFrameCLM_self`, `isSelfAdjoint_contGFrameCLM`, `isPositive_contGFrameCLM`,
  `IsContinuousGBesselWithBound.opNorm_contGFrameCLM_le`, `contGMixedFrameCLM`,
  `contGMixedFrameCLM_def`, `contGMixedFrameCLM_apply`, `adjoint_contGMixedFrameCLM`,
  `contGMixedFrameCLM_self`, `inner_contGMixedFrameCLM_left`, `contGMixedFrameCLM_eq_integral`,
  `opNorm_contGMixedFrameCLM_le`, `comp_contGMixedFrameCLM`, `contGMixedFrameOnCLM`,
  `contGMixedFrameOnCLM_def`, `adjoint_contGMixedFrameOnCLM`, `inner_contGMixedFrameOnCLM`,
  `opNorm_contGMixedFrameOnCLM_le`, `re_inner_contGMixedFrameOnCLM_self`.
- Invertibility & canonical dual continuous $g$-frame (`InnerProductSpace`):
  `IsContinuousGFrameWithBounds.smul_id_le_contGFrameCLM`,
  `IsContinuousGFrameWithBounds.contGFrameCLM_le_smul_id`,
  `IsContinuousGFrameWithBounds.mul_norm_le_norm_contGFrameCLM`,
  `isContinuousGFrame_iff_isUnit_contGFrameCLM`, `contGFrameEquiv`, `contGFrameEquiv_apply`,
  `contGFrameEquiv_symm_apply`, `contGFrameCLM_comp_ringInverse`, `ringInverse_comp_contGFrameCLM`,
  `IsContinuousGFrameWithBounds.opNorm_ringInverse_contGFrameCLM_le`,
  `canonicalDualContinuousGFrame`, `IsContinuousGFrameWithBounds.canonicalDualContinuousGFrame`,
  `contGMixedFrameCLM_canonicalDual_right`, `contGMixedFrameCLM_canonicalDual_left`.

## References

* Hafida Massit, Mohamed Rossafi, Choonkil Park, *Weaving continuous generalized frames for
  operators*, arXiv:2401.00969 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace InnerProductSpace

/-! ### Continuous $g$-analysis operator -/

section AnalysisOperator

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)] {e : ℕ → ∀ ς : A, K ς}

/-- **Continuous $g$-analysis operator** `T_χ^* : H →L[𝕜] FiberDirectIntegralL2 he μ`, sending
`f : H` to the direct-integral class of `ς ↦ χ ς f` when `χ` is `(e, μ)`-weakly measurable and
continuous $g$-Bessel, and `0` otherwise. -/
noncomputable def contGAnalysisCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : H →L[𝕜] FiberDirectIntegralL2 he μ := by
  classical
  exact if h : IsMeasurableContinuousGBessel e μ χ then
    LinearMap.mkContinuous
      { toFun := fun f ↦ FiberDirectIntegralL2.mk he μ (fun ς ↦ χ ς f)
          (h.1.isSquareIntegrableFiberSection_apply h.2 f)
        map_add' := fun f g ↦ Quotient.sound <| Eventually.of_forall fun ς ↦ map_add (χ ς) f g
        map_smul' := fun c f ↦ Quotient.sound <| Eventually.of_forall fun ς ↦ map_smul (χ ς) c f }
      (Real.sqrt h.2.choose) fun f ↦ by
        change ‖FiberDirectIntegralL2.mk he μ (fun ς ↦ χ ς f) _‖ ≤ Real.sqrt h.2.choose * ‖f‖
        rw [FiberDirectIntegralL2.norm_mk he,
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt h.2.choose_spec.nonneg]
        exact h.2.choose_spec.integral_le f
  else 0

/-- Evaluation of `contGAnalysisCLM` on `f : H` when `χ` is weakly measurable continuous
$g$-Bessel. -/
theorem contGAnalysisCLM_apply (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (f : H) :
    contGAnalysisCLM he μ χ f =
      FiberDirectIntegralL2.mk he μ (fun ς ↦ χ ς f)
        (hmeas.isSquareIntegrableFiberSection_apply hbess f) := by
  classical
  have h : IsMeasurableContinuousGBessel e μ χ := ⟨hmeas, hbess⟩
  simp only [contGAnalysisCLM, h, ↓reduceDIte]
  rfl

/-- Outside the weakly measurable continuous $g$-Bessel regime, `contGAnalysisCLM` vanishes. -/
theorem contGAnalysisCLM_of_not (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hnot : ¬ IsMeasurableContinuousGBessel e μ χ) :
    contGAnalysisCLM he μ χ = 0 := by
  classical
  simp only [contGAnalysisCLM, hnot, ↓reduceDIte]

/-- Squared direct-integral norm `‖contGAnalysisCLM he μ χ f‖ ^ 2 = ∫ ς, ‖χ ς f‖ ^ 2 ∂μ`. -/
theorem norm_contGAnalysisCLM_apply_sq (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (f : H) :
    ‖contGAnalysisCLM he μ χ f‖ ^ 2 = ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := by
  rw [contGAnalysisCLM_apply he hmeas hbess f, FiberDirectIntegralL2.norm_sq_mk he]

/-- Inner product of two analysis images `⟪contGAnalysisCLM χ f, contGAnalysisCLM ξ g⟫_𝕜`. -/
theorem inner_contGAnalysisCLM_apply (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} (hχ_m : IsMeasurableGFamily e μ χ)
    (hχ_b : IsContinuousGBessel μ χ) (hξ_m : IsMeasurableGFamily e μ ξ)
    (hξ_b : IsContinuousGBessel μ ξ) (f g : H) :
    ⟪contGAnalysisCLM he μ χ f, contGAnalysisCLM he μ ξ g⟫_𝕜 =
      ∫ ς, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ := by
  rw [contGAnalysisCLM_apply he hχ_m hχ_b f, contGAnalysisCLM_apply he hξ_m hξ_b g,
    FiberDirectIntegralL2.inner_mk_mk he]

/-- Operator norm bound `‖contGAnalysisCLM he μ χ‖ ≤ √B` for any `B`-$g$-Bessel family `χ`. -/
theorem IsContinuousGBesselWithBound.opNorm_contGAnalysisCLM_le (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hB : IsContinuousGBesselWithBound μ χ B) :
    ‖contGAnalysisCLM he μ χ‖ ≤ Real.sqrt B := by
  by_cases hm : IsMeasurableGFamily e μ χ
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun f ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (contGAnalysisCLM he μ χ f)),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f))]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_contGAnalysisCLM_apply_sq he hm hB.isContinuousGBessel, mul_pow,
      Real.sq_sqrt hB.nonneg]
    exact hB.integral_le f
  · have hnot : ¬ IsMeasurableContinuousGBessel e μ χ := fun h ↦ hm h.1
    rw [contGAnalysisCLM_of_not he hnot, norm_zero]
    exact Real.sqrt_nonneg B

/-- Precomposition of `χ` with a bounded operator `V : H' →L[𝕜] H` preserves continuous
$g$-Besselness with bound `B * ‖V‖ ^ 2`. -/
theorem IsContinuousGBesselWithBound.comp_right {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hB : IsContinuousGBesselWithBound μ χ B) (V : H' →L[𝕜] H) :
    IsContinuousGBesselWithBound μ (fun ς ↦ (χ ς).comp V) (B * ‖V‖ ^ 2) := by
  refine ⟨mul_nonneg hB.nonneg (sq_nonneg _), fun x ↦ ⟨hB.integrable (V x), ?_⟩⟩
  calc (∫ ς, ‖((χ ς).comp V) x‖ ^ 2 ∂μ) = ∫ ς, ‖χ ς (V x)‖ ^ 2 ∂μ := rfl
    _ ≤ B * ‖V x‖ ^ 2 := hB.integral_le (V x)
    _ ≤ B * (‖V‖ * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm x) 2) hB.nonneg
    _ = B * ‖V‖ ^ 2 * ‖x‖ ^ 2 := by ring

/-- Factorization `contGAnalysisCLM he μ (fun ς ↦ (χ ς).comp V) = (contGAnalysisCLM he μ χ).comp V`
for a weakly measurable continuous $g$-Bessel family `χ`. -/
theorem contGAnalysisCLM_comp_right {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (V : H' →L[𝕜] H) :
    contGAnalysisCLM he μ (fun ς ↦ (χ ς).comp V) = (contGAnalysisCLM he μ χ).comp V := by
  obtain ⟨B, hB⟩ := hbess
  ext x
  rw [ContinuousLinearMap.comp_apply, contGAnalysisCLM_apply he hmeas ⟨B, hB⟩ (V x),
    contGAnalysisCLM_apply he (hmeas.comp_right V) (hB.comp_right V).isContinuousGBessel x]
  rfl

end AnalysisOperator

/-! ### Continuous $g$-synthesis, $g$-frame, and mixed $g$-frame operators -/

section SynthesisFrameMixed

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)] [∀ ς, CompleteSpace (K ς)]
  {e : ℕ → ∀ ς : A, K ς}

/-- **Continuous $g$-synthesis operator** `T_χ : FiberDirectIntegralL2 he μ →L[𝕜] H`, defined as the
Hilbert adjoint of `contGAnalysisCLM he μ χ`. -/
noncomputable def contGSynthesisCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : FiberDirectIntegralL2 he μ →L[𝕜] H :=
  (contGAnalysisCLM he μ χ).adjoint

/-- Definitional equation for `InnerProductSpace.contGSynthesisCLM`. -/
theorem contGSynthesisCLM_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) :
    contGSynthesisCLM he μ χ = (contGAnalysisCLM he μ χ).adjoint := rfl

/-- The adjoint of `contGSynthesisCLM` is `contGAnalysisCLM`. -/
@[simp]
theorem adjoint_contGSynthesisCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) :
    (contGSynthesisCLM he μ χ).adjoint = contGAnalysisCLM he μ χ :=
  (contGAnalysisCLM he μ χ).adjoint_adjoint

/-- Adjointness relation `⟪contGSynthesisCLM he μ χ w, g⟫_𝕜 = ⟪w, contGAnalysisCLM he μ χ g⟫_𝕜`. -/
theorem inner_contGSynthesisCLM_left (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (w : FiberDirectIntegralL2 he μ) (g : H) :
    ⟪contGSynthesisCLM he μ χ w, g⟫_𝕜 = ⟪w, contGAnalysisCLM he μ χ g⟫_𝕜 :=
  (contGAnalysisCLM he μ χ).adjoint_inner_left g w

/-- Right inner-product adjointness
`⟪g, contGSynthesisCLM he μ χ w⟫_𝕜 = ⟪contGAnalysisCLM g, w⟫_𝕜`. -/
theorem inner_contGSynthesisCLM_right (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (g : H) (w : FiberDirectIntegralL2 he μ) :
    ⟪g, contGSynthesisCLM he μ χ w⟫_𝕜 = ⟪contGAnalysisCLM he μ χ g, w⟫_𝕜 :=
  (contGAnalysisCLM he μ χ).adjoint_inner_right g w

/-- Weak-integral representation `⟪g, T_χ [w]⟫_𝕜 = ∫ ς, ⟪χ ς g, w ς⟫_𝕜 ∂μ` for any
square-integrable section `w`. -/
theorem inner_contGSynthesisCLM_mk (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (g : H) (w : ∀ ς : A, K ς)
    (hw : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ w) :
    ⟪g, contGSynthesisCLM he μ χ (FiberDirectIntegralL2.mk he μ w hw)⟫_𝕜 =
      ∫ ς, ⟪χ ς g, w ς⟫_𝕜 ∂μ := by
  rw [inner_contGSynthesisCLM_right, contGAnalysisCLM_apply he hmeas hbess g,
    FiberDirectIntegralL2.inner_mk_mk he]

/-- Conjugate weak-integral representation `⟪T_χ [w], g⟫_𝕜 = ∫ ς, ⟪w ς, χ ς g⟫_𝕜 ∂μ`. -/
theorem inner_contGSynthesisCLM_mk_left (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (w : ∀ ς : A, K ς)
    (hw : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ w) (g : H) :
    ⟪contGSynthesisCLM he μ χ (FiberDirectIntegralL2.mk he μ w hw), g⟫_𝕜 =
      ∫ ς, ⟪w ς, χ ς g⟫_𝕜 ∂μ := by
  rw [inner_contGSynthesisCLM_left, contGAnalysisCLM_apply he hmeas hbess g,
    FiberDirectIntegralL2.inner_mk_mk he]

/-- **Bochner Coincidence**: whenever `ς ↦ (χ ς).adjoint (w ς)` is Bochner `μ`-integrable, the
Pettis/weak synthesis vector `contGSynthesisCLM he μ χ [w]` equals the Bochner integral
`∫ ς, (χ ς).adjoint (w ς) ∂μ`. -/
theorem contGSynthesisCLM_mk_eq_integral [NormedSpace ℝ H] (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (w : ∀ ς : A, K ς)
    (hw : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ w)
    (hint : Integrable (fun ς ↦ (χ ς).adjoint (w ς)) μ) :
    contGSynthesisCLM he μ χ (FiberDirectIntegralL2.mk he μ w hw) =
      ∫ ς, (χ ς).adjoint (w ς) ∂μ := by
  refine ext_inner_left 𝕜 fun g ↦ ?_
  rw [inner_contGSynthesisCLM_mk he hmeas hbess g w hw]
  have hcomm := ((innerSL 𝕜 g).restrictScalars ℝ).integral_comp_comm hint
  change ∫ ς, ⟪g, (χ ς).adjoint (w ς)⟫_𝕜 ∂μ = ⟪g, ∫ ς, (χ ς).adjoint (w ς) ∂μ⟫_𝕜 at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  exact ((χ ς).adjoint_inner_right g (w ς)).symm

/-- Operator norm bound `‖contGSynthesisCLM he μ χ‖ ≤ √B` for any `B`-$g$-Bessel family `χ`. -/
theorem IsContinuousGBesselWithBound.opNorm_contGSynthesisCLM_le (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hB : IsContinuousGBesselWithBound μ χ B) :
    ‖contGSynthesisCLM he μ χ‖ ≤ Real.sqrt B := by
  rw [contGSynthesisCLM_def, LinearIsometryEquiv.norm_map]
  exact hB.opNorm_contGAnalysisCLM_le he

/-- Factorization `contGSynthesisCLM he μ (fun ς ↦ (χ ς).comp U.adjoint) = U ∘ T_χ`. -/
theorem contGSynthesisCLM_comp_adjoint {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (U : H →L[𝕜] H') :
    contGSynthesisCLM he μ (fun ς ↦ (χ ς).comp U.adjoint) =
      U.comp (contGSynthesisCLM he μ χ) := by
  rw [contGSynthesisCLM_def, contGAnalysisCLM_comp_right he hmeas hbess U.adjoint,
    ContinuousLinearMap.adjoint_comp, U.adjoint_adjoint, ← contGSynthesisCLM_def]

/-- **Continuous $g$-frame operator** `S_χ := T_χ ∘ T_χ^* : H →L[𝕜] H`. -/
noncomputable def contGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : H →L[𝕜] H :=
  (contGSynthesisCLM he μ χ).comp (contGAnalysisCLM he μ χ)

/-- Definitional equation for `InnerProductSpace.contGFrameCLM`. -/
theorem contGFrameCLM_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) :
    contGFrameCLM he μ χ = (contGSynthesisCLM he μ χ).comp (contGAnalysisCLM he μ χ) := rfl

/-- Pointwise evaluation `contGFrameCLM he μ χ f = contGSynthesisCLM (contGAnalysisCLM f)`. -/
theorem contGFrameCLM_apply (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (f : H) :
    contGFrameCLM he μ χ f = contGSynthesisCLM he μ χ (contGAnalysisCLM he μ χ f) := rfl

/-- Sesquilinear form
`⟪contGFrameCLM he μ χ f, g⟫_𝕜 = ⟪contGAnalysisCLM f, contGAnalysisCLM g⟫_𝕜`. -/
theorem inner_contGFrameCLM_left (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (f g : H) :
    ⟪contGFrameCLM he μ χ f, g⟫_𝕜 =
      ⟪contGAnalysisCLM he μ χ f, contGAnalysisCLM he μ χ g⟫_𝕜 :=
  inner_contGSynthesisCLM_left he μ χ (contGAnalysisCLM he μ χ f) g

/-- Real quadratic form `RCLike.re ⟪contGFrameCLM he μ χ f, f⟫_𝕜 = ∫ ς, ‖χ ς f‖ ^ 2 ∂μ`. -/
theorem re_inner_contGFrameCLM_self (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hbess : IsContinuousGBessel μ χ) (f : H) :
    RCLike.re ⟪contGFrameCLM he μ χ f, f⟫_𝕜 = ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := by
  rw [inner_contGFrameCLM_left, inner_self_eq_norm_sq,
    norm_contGAnalysisCLM_apply_sq he hmeas hbess]

/-- `contGFrameCLM he μ χ` is self-adjoint. -/
theorem isSelfAdjoint_contGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : IsSelfAdjoint (contGFrameCLM he μ χ) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (contGAnalysisCLM he μ χ)).isSelfAdjoint

/-- `contGFrameCLM he μ χ` is positive in the Loewner order. -/
theorem isPositive_contGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : ContinuousLinearMap.IsPositive (contGFrameCLM he μ χ) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (contGAnalysisCLM he μ χ)

/-- Operator norm bound `‖contGFrameCLM he μ χ‖ ≤ B` for a `B`-$g$-Bessel family `χ`. -/
theorem IsContinuousGBesselWithBound.opNorm_contGFrameCLM_le (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {B : ℝ}
    (hB : IsContinuousGBesselWithBound μ χ B) :
    ‖contGFrameCLM he μ χ‖ ≤ B := by
  rw [contGFrameCLM_def, contGSynthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self]
  exact (mul_le_mul (hB.opNorm_contGAnalysisCLM_le he) (hB.opNorm_contGAnalysisCLM_le he)
    (norm_nonneg _) (Real.sqrt_nonneg B)).trans_eq (Real.mul_self_sqrt hB.nonneg)

/-- **Continuous mixed $g$-frame operator** `S_{ξ, χ} := T_ξ ∘ T_χ^* : H →L[𝕜] H`, whose weak
integral is `⟪S_{ξ, χ} f, g⟫_𝕜 = ∫ ς, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ` (matching `∫ ξ_ς^* χ_ς f dμ`). -/
noncomputable def contGMixedFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (ξ χ : ∀ ς : A, H →L[𝕜] K ς) : H →L[𝕜] H :=
  (contGSynthesisCLM he μ ξ).comp (contGAnalysisCLM he μ χ)

/-- Definitional equation for `InnerProductSpace.contGMixedFrameCLM`. -/
theorem contGMixedFrameCLM_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (ξ χ : ∀ ς : A, H →L[𝕜] K ς) :
    contGMixedFrameCLM he μ ξ χ =
      (contGSynthesisCLM he μ ξ).comp (contGAnalysisCLM he μ χ) := rfl

/-- Pointwise evaluation `contGMixedFrameCLM he μ ξ χ f = T_ξ (T_χ^* f)`. -/
theorem contGMixedFrameCLM_apply (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (ξ χ : ∀ ς : A, H →L[𝕜] K ς) (f : H) :
    contGMixedFrameCLM he μ ξ χ f =
      contGSynthesisCLM he μ ξ (contGAnalysisCLM he μ χ f) := rfl

/-- Taking the Hilbert adjoint swaps the arguments of `contGMixedFrameCLM`:
`(S_{ξ, χ})^* = S_{χ, ξ}`. -/
@[simp]
theorem adjoint_contGMixedFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (ξ χ : ∀ ς : A, H →L[𝕜] K ς) :
    (contGMixedFrameCLM he μ ξ χ).adjoint = contGMixedFrameCLM he μ χ ξ := by
  rw [contGMixedFrameCLM_def, ContinuousLinearMap.adjoint_comp, adjoint_contGSynthesisCLM,
    ← contGSynthesisCLM_def, contGMixedFrameCLM_def]

/-- Diagonal identity `contGMixedFrameCLM he μ ξ ξ = contGFrameCLM he μ ξ`. -/
@[simp]
theorem contGMixedFrameCLM_self (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (ξ : ∀ ς : A, H →L[𝕜] K ς) :
    contGMixedFrameCLM he μ ξ ξ = contGFrameCLM he μ ξ := rfl

/-- Weak-integral formula `⟪S_{ξ, χ} f, g⟫_𝕜 = ∫ ς, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ` for weakly measurable
continuous $g$-Bessel families `ξ, χ`. -/
theorem inner_contGMixedFrameCLM_left (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {ξ χ : ∀ ς : A, H →L[𝕜] K ς} (hξ_m : IsMeasurableGFamily e μ ξ)
    (hξ_b : IsContinuousGBessel μ ξ) (hχ_m : IsMeasurableGFamily e μ χ)
    (hχ_b : IsContinuousGBessel μ χ) (f g : H) :
    ⟪contGMixedFrameCLM he μ ξ χ f, g⟫_𝕜 = ∫ ς, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ := by
  rw [contGMixedFrameCLM_apply, inner_contGSynthesisCLM_left,
    inner_contGAnalysisCLM_apply he hχ_m hχ_b hξ_m hξ_b f g]

/-- Bochner integral representation `S_{ξ, χ} f = ∫ ς, (ξ ς).adjoint (χ ς f) ∂μ` whenever the
integrand is Bochner `μ`-integrable. -/
theorem contGMixedFrameCLM_eq_integral [NormedSpace ℝ H] (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {ξ χ : ∀ ς : A, H →L[𝕜] K ς} (hξ_m : IsMeasurableGFamily e μ ξ)
    (hξ_b : IsContinuousGBessel μ ξ) (hχ_m : IsMeasurableGFamily e μ χ)
    (hχ_b : IsContinuousGBessel μ χ) (f : H)
    (hint : Integrable (fun ς ↦ (ξ ς).adjoint (χ ς f)) μ) :
    contGMixedFrameCLM he μ ξ χ f = ∫ ς, (ξ ς).adjoint (χ ς f) ∂μ := by
  rw [contGMixedFrameCLM_apply, contGAnalysisCLM_apply he hχ_m hχ_b f]
  exact contGSynthesisCLM_mk_eq_integral he hξ_m hξ_b (fun ς ↦ χ ς f)
    (hχ_m.isSquareIntegrableFiberSection_apply hχ_b f) hint

/-- Operator norm bound `‖contGMixedFrameCLM he μ ξ χ‖ ≤ √(B₁ * B₂)` for `B₁`- and `B₂`-$g$-Bessel
families `ξ` and `χ`. -/
theorem opNorm_contGMixedFrameCLM_le (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {ξ χ : ∀ ς : A, H →L[𝕜] K ς} {B₁ B₂ : ℝ}
    (hξ : IsContinuousGBesselWithBound μ ξ B₁) (hχ : IsContinuousGBesselWithBound μ χ B₂) :
    ‖contGMixedFrameCLM he μ ξ χ‖ ≤ Real.sqrt (B₁ * B₂) := by
  rw [contGMixedFrameCLM_def, Real.sqrt_mul hξ.nonneg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hξ.opNorm_contGSynthesisCLM_le he) (hχ.opNorm_contGAnalysisCLM_le he)
      (norm_nonneg _) (Real.sqrt_nonneg B₁))

/-- Postcomposing `S_{ξ, χ}` with `U : H →L[𝕜] H` equals `S_{fun ς ↦ (ξ ς).comp U.adjoint, χ}`. -/
theorem comp_contGMixedFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {ξ χ : ∀ ς : A, H →L[𝕜] K ς} (hξ_m : IsMeasurableGFamily e μ ξ)
    (hξ_b : IsContinuousGBessel μ ξ) (U : H →L[𝕜] H) :
    U.comp (contGMixedFrameCLM he μ ξ χ) =
      contGMixedFrameCLM he μ (fun ς ↦ (ξ ς).comp U.adjoint) χ := by
  rw [contGMixedFrameCLM_def, ← ContinuousLinearMap.comp_assoc,
    ← contGSynthesisCLM_comp_adjoint he hξ_m hξ_b U, contGMixedFrameCLM_def]

/-- **Restricted mixed $g$-frame operator** `S_{ξ, χ}^J := S_{ξ, χ}` with respect to `μ.restrict J`,
whose sesquilinear form is `∫ ς in J, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ`. -/
noncomputable def contGMixedFrameOnCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (J : Set A) (ξ χ : ∀ ς : A, H →L[𝕜] K ς) : H →L[𝕜] H :=
  contGMixedFrameCLM he (μ.restrict J) ξ χ

/-- Definitional equation for `InnerProductSpace.contGMixedFrameOnCLM`. -/
theorem contGMixedFrameOnCLM_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (J : Set A) (ξ χ : ∀ ς : A, H →L[𝕜] K ς) :
    contGMixedFrameOnCLM he μ J ξ χ = contGMixedFrameCLM he (μ.restrict J) ξ χ := rfl

/-- Adjoint symmetry `(S_{ξ, χ}^J)^* = S_{χ, ξ}^J` on any subset `J : Set A`. -/
@[simp]
theorem adjoint_contGMixedFrameOnCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (J : Set A) (ξ χ : ∀ ς : A, H →L[𝕜] K ς) :
    (contGMixedFrameOnCLM he μ J ξ χ).adjoint = contGMixedFrameOnCLM he μ J χ ξ :=
  adjoint_contGMixedFrameCLM he (μ.restrict J) ξ χ

/-- Weak-integral evaluation `⟪S_{ξ, χ}^J f, g⟫_𝕜 = ∫ ς in J, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ`. -/
theorem inner_contGMixedFrameOnCLM (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (J : Set A) {ξ χ : ∀ ς : A, H →L[𝕜] K ς} (hξ_m : IsMeasurableGFamily e μ ξ)
    (hξ_b : IsContinuousGBessel μ ξ) (hχ_m : IsMeasurableGFamily e μ χ)
    (hχ_b : IsContinuousGBessel μ χ) (f g : H) :
    ⟪contGMixedFrameOnCLM he μ J ξ χ f, g⟫_𝕜 = ∫ ς in J, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ := by
  obtain ⟨B₁, hB₁⟩ := hξ_b
  obtain ⟨B₂, hB₂⟩ := hχ_b
  exact inner_contGMixedFrameCLM_left he (hξ_m.restrict J) (hB₁.restrict J).isContinuousGBessel
    (hχ_m.restrict J) (hB₂.restrict J).isContinuousGBessel f g

/-- Real quadratic form `RCLike.re ⟪S_{ξ, ξ}^J f, f⟫_𝕜 = ∫ ς in J, ‖ξ ς f‖ ^ 2 ∂μ`. -/
theorem re_inner_contGMixedFrameOnCLM_self (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (J : Set A) {ξ : ∀ ς : A, H →L[𝕜] K ς} (hξ_m : IsMeasurableGFamily e μ ξ)
    (hξ_b : IsContinuousGBessel μ ξ) (f : H) :
    RCLike.re ⟪contGMixedFrameOnCLM he μ J ξ ξ f, f⟫_𝕜 = ∫ ς in J, ‖ξ ς f‖ ^ 2 ∂μ := by
  obtain ⟨B, hB⟩ := hξ_b
  exact re_inner_contGFrameCLM_self he (hξ_m.restrict J) (hB.restrict J).isContinuousGBessel f

/-- Norm bound `‖S_{ξ, χ}^J f‖ ≤ √B₁ * √(∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ)` when `ξ` is `B₁`-$g$-Bessel
and `χ` is weakly measurable continuous $g$-Bessel. -/
theorem norm_contGMixedFrameOnCLM_apply_le (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (J : Set A) {ξ χ : ∀ ς : A, H →L[𝕜] K ς} {B₁ : ℝ}
    (hξ : IsContinuousGBesselWithBound μ ξ B₁) (hχ_m : IsMeasurableGFamily e μ χ)
    (hχ_b : IsContinuousGBessel μ χ) (f : H) :
    ‖contGMixedFrameOnCLM he μ J ξ χ f‖ ≤
      Real.sqrt B₁ * Real.sqrt (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) := by
  obtain ⟨B₂, hB₂⟩ := hχ_b
  have hnorm_T := (hξ.restrict J).opNorm_contGSynthesisCLM_le he
  have hnorm_an : ‖contGAnalysisCLM he (μ.restrict J) χ f‖ =
      Real.sqrt (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      norm_contGAnalysisCLM_apply_sq he (hχ_m.restrict J) (hB₂.restrict J).isContinuousGBessel f]
  calc ‖contGMixedFrameOnCLM he μ J ξ χ f‖
      = ‖contGSynthesisCLM he (μ.restrict J) ξ (contGAnalysisCLM he (μ.restrict J) χ f)‖ := rfl
    _ ≤ ‖contGSynthesisCLM he (μ.restrict J) ξ‖ *
        ‖contGAnalysisCLM he (μ.restrict J) χ f‖ :=
        (contGSynthesisCLM he (μ.restrict J) ξ).le_opNorm _
    _ ≤ Real.sqrt B₁ * Real.sqrt (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) := by
        rw [hnorm_an]
        exact mul_le_mul_of_nonneg_right hnorm_T (Real.sqrt_nonneg _)

/-- Operator norm bound `‖contGMixedFrameOnCLM he μ J ξ χ‖ ≤ √(B₁ * B₂)`. -/
theorem opNorm_contGMixedFrameOnCLM_le (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (J : Set A) {ξ χ : ∀ ς : A, H →L[𝕜] K ς} {B₁ B₂ : ℝ}
    (hξ : IsContinuousGBesselWithBound μ ξ B₁) (hχ : IsContinuousGBesselWithBound μ χ B₂) :
    ‖contGMixedFrameOnCLM he μ J ξ χ‖ ≤ Real.sqrt (B₁ * B₂) :=
  opNorm_contGMixedFrameCLM_le he (hξ.restrict J) (hχ.restrict J)

/-- When `J` is measurable, `contGMixedFrameOnCLM` agrees with inserting the indicator projection
`FiberDirectIntegralL2.restrictCLM he μ hJ` between `T_ξ` and `T_χ^*`. -/
theorem contGMixedFrameOnCLM_eq_comp_restrictCLM (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {J : Set A} (hJ : MeasurableSet J) {ξ χ : ∀ ς : A, H →L[𝕜] K ς}
    (hξ_m : IsMeasurableGFamily e μ ξ) (hξ_b : IsContinuousGBessel μ ξ)
    (hχ_m : IsMeasurableGFamily e μ χ) (hχ_b : IsContinuousGBessel μ χ) :
    contGMixedFrameOnCLM he μ J ξ χ =
      (contGSynthesisCLM he μ ξ).comp
        ((FiberDirectIntegralL2.restrictCLM he μ hJ).comp (contGAnalysisCLM he μ χ)) := by
  ext f
  refine ext_inner_right 𝕜 fun g ↦ ?_
  rw [inner_contGMixedFrameOnCLM he J hξ_m hξ_b hχ_m hχ_b f g,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_contGSynthesisCLM_left, contGAnalysisCLM_apply he hχ_m hχ_b f,
    contGAnalysisCLM_apply he hξ_m hξ_b g,
    FiberDirectIntegralL2.inner_restrictCLM_mk_left he μ hJ]

end SynthesisFrameMixed

/-! ### Loewner bounds, frame-operator invertibility, and canonical dual continuous $g$-frame -/

section CanonicalDual

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)] [∀ ς, CompleteSpace (K ς)]
  {e : ℕ → ∀ ς : A, K ς}

private lemma isSelfAdjoint_ofReal_smul_id (c : ℝ) :
    IsSelfAdjoint ((c : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
  rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
    RCLike.star_def, RCLike.conj_ofReal]

omit [CompleteSpace H] in
private lemma re_inner_ofReal_smul_self (c : ℝ) (f : H) :
    RCLike.re ⟪(c : 𝕜) • f, f⟫_𝕜 = c * ‖f‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Loewner lower bound `(a : 𝕜) • id ≤ contGFrameCLM he μ χ` for a weakly measurable continuous
`(a, b)`-$g$-frame `χ`. -/
theorem IsContinuousGFrameWithBounds.smul_id_le_contGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hmeas : IsMeasurableGFamily e μ χ) (hχ : IsContinuousGFrameWithBounds μ χ a b) :
    (a : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ contGFrameCLM he μ χ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_contGFrameCLM he μ χ).sub (isSelfAdjoint_ofReal_smul_id a), fun f ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪(contGFrameCLM he μ χ - (a : 𝕜) • ContinuousLinearMap.id 𝕜 H) f, f⟫_𝕜
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, map_sub,
    re_inner_contGFrameCLM_self he hmeas hχ.isContinuousGFrame.isContinuousGBessel,
    re_inner_ofReal_smul_self]
  exact sub_nonneg.mpr (hχ.lower_le f)

/-- Loewner upper bound `contGFrameCLM he μ χ ≤ (b : 𝕜) • id` for a weakly measurable continuous
`(a, b)`-$g$-frame `χ`. -/
theorem IsContinuousGFrameWithBounds.contGFrameCLM_le_smul_id (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hmeas : IsMeasurableGFamily e μ χ) (hχ : IsContinuousGFrameWithBounds μ χ a b) :
    contGFrameCLM he μ χ ≤ (b : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_ofReal_smul_id b).sub (isSelfAdjoint_contGFrameCLM he μ χ), fun f ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪((b : 𝕜) • ContinuousLinearMap.id 𝕜 H - contGFrameCLM he μ χ) f, f⟫_𝕜
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, map_sub,
    re_inner_contGFrameCLM_self he hmeas hχ.isContinuousGFrame.isContinuousGBessel,
    re_inner_ofReal_smul_self]
  exact sub_nonneg.mpr (hχ.le_upper f)

/-- Coercive norm bound `a * ‖f‖ ≤ ‖contGFrameCLM he μ χ f‖` for a weakly measurable continuous
`(a, b)`-$g$-frame `χ`. -/
theorem IsContinuousGFrameWithBounds.mul_norm_le_norm_contGFrameCLM
    (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hmeas : IsMeasurableGFamily e μ χ) (hχ : IsContinuousGFrameWithBounds μ χ a b) (f : H) :
    a * ‖f‖ ≤ ‖contGFrameCLM he μ χ f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  have h1 : a * ‖f‖ * ‖f‖ ≤ ‖contGFrameCLM he μ χ f‖ * ‖f‖ := by
    calc a * ‖f‖ * ‖f‖ = a * ‖f‖ ^ 2 := by ring
      _ ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := hχ.lower_le f
      _ = RCLike.re ⟪contGFrameCLM he μ χ f, f⟫_𝕜 :=
          (re_inner_contGFrameCLM_self he hmeas hχ.isContinuousGFrame.isContinuousGBessel f).symm
      _ ≤ ‖contGFrameCLM he μ χ f‖ * ‖f‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hf)

/-- An `(e, μ)`-weakly measurable family `χ` is a continuous $g$-frame if and only if its
continuous $g$-frame operator `contGFrameCLM he μ χ` is a unit in `H →L[𝕜] H`. -/
theorem isContinuousGFrame_iff_isUnit_contGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ) :
    IsContinuousGFrame μ χ ↔ IsUnit (contGFrameCLM he μ χ) := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun hu ↦ ?_⟩
  · refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (contGFrameCLM he μ χ)
      (c := ⟨a, hab.lower_pos.le⟩) (by exact_mod_cast hab.lower_pos) fun f ↦ ?_
    calc ‖f‖ ^ 2 * (⟨a, hab.lower_pos.le⟩ : ℝ≥0) = a * ‖f‖ ^ 2 := by simp [mul_comm]
      _ ≤ ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := hab.lower_le f
      _ = RCLike.re ⟪contGFrameCLM he μ χ f, f⟫_𝕜 :=
          (re_inner_contGFrameCLM_self he hmeas hab.isContinuousGFrame.isContinuousGBessel f).symm
      _ ≤ ‖⟪contGFrameCLM he μ χ f, f⟫_𝕜‖ := RCLike.re_le_norm _
  · by_cases hH : Nontrivial H
    · have hbess : IsContinuousGBessel μ χ := by
        by_contra hnot
        have hnot' : ¬ IsMeasurableContinuousGBessel e μ χ := fun h ↦ hnot h.2
        have hS0 : contGFrameCLM he μ χ = 0 := by
          rw [contGFrameCLM_def, contGAnalysisCLM_of_not he hnot', ContinuousLinearMap.comp_zero]
        obtain ⟨u, hu'⟩ := hu
        have h01 : (0 : H →L[𝕜] H) = 1 := by
          calc (0 : H →L[𝕜] H) = (u : H →L[𝕜] H) * (u⁻¹ : (H →L[𝕜] H)ˣ) := by
                rw [hu', hS0, zero_mul]
            _ = 1 := u.mul_inv
        obtain ⟨x, hx⟩ := exists_ne (0 : H)
        exact hx (by simpa using DFunLike.congr_fun h01.symm x)
      obtain ⟨B₀, hB₀⟩ := hbess
      let B : ℝ := max B₀ 1
      have hB_ge_one : 1 ≤ B := le_max_right _ _
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
      have hB : IsContinuousGBesselWithBound μ χ B := hB₀.mono (le_max_left _ _)
      obtain ⟨u, hu'⟩ := hu
      let Sinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
      let C : ℝ := max (‖Sinv‖ ^ 2 * B) 1
      have hC_ge_one : 1 ≤ C := le_max_right _ _
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
      refine ⟨C⁻¹, B, inv_pos.mpr hC_pos, (inv_le_one_of_one_le₀ hC_ge_one).trans hB_ge_one,
        fun f ↦ ⟨hB.integrable f, ?_, hB.integral_le f⟩⟩
      have hcomp : Sinv (contGFrameCLM he μ χ f) = f := by
        have hmul : Sinv * contGFrameCLM he μ χ = 1 := by
          rw [← hu']
          exact u.inv_val
        exact DFunLike.congr_fun hmul f
      have hnorm : ‖f‖ ≤ ‖Sinv‖ * (Real.sqrt B * ‖contGAnalysisCLM he μ χ f‖) := by
        calc ‖f‖ = ‖Sinv (contGFrameCLM he μ χ f)‖ := by rw [hcomp]
          _ ≤ ‖Sinv‖ * ‖contGSynthesisCLM he μ χ (contGAnalysisCLM he μ χ f)‖ := Sinv.le_opNorm _
          _ ≤ ‖Sinv‖ * (‖contGSynthesisCLM he μ χ‖ * ‖contGAnalysisCLM he μ χ f‖) :=
            mul_le_mul_of_nonneg_left ((contGSynthesisCLM he μ χ).le_opNorm _) (norm_nonneg _)
          _ ≤ ‖Sinv‖ * (Real.sqrt B * ‖contGAnalysisCLM he μ χ f‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hB.opNorm_contGSynthesisCLM_le he) (norm_nonneg _))
              (norm_nonneg _)
      have hsq : ‖f‖ ^ 2 ≤ C * ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := by
        calc ‖f‖ ^ 2 ≤ (‖Sinv‖ * (Real.sqrt B * ‖contGAnalysisCLM he μ χ f‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg f) hnorm 2
          _ = (‖Sinv‖ ^ 2 * B) * ‖contGAnalysisCLM he μ χ f‖ ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hB_pos.le]; ring
          _ ≤ C * ‖contGAnalysisCLM he μ χ f‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          _ = C * ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := by
              rw [norm_contGAnalysisCLM_apply_sq he hmeas hB.isContinuousGBessel]
      exact (inv_mul_le_iff₀ hC_pos).mpr hsq
    · rw [not_nontrivial_iff_subsingleton] at hH
      refine ⟨1, 1, zero_lt_one, le_rfl, fun f ↦ ?_⟩
      rw [Subsingleton.elim f 0]
      simp

/-- Continuous linear equivalence `H ≃L[𝕜] H` induced by `contGFrameCLM` for a weakly measurable
continuous $g$-frame `χ`. -/
noncomputable def contGFrameEquiv (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hχ : IsContinuousGFrame μ χ) : H ≃L[𝕜] H :=
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp
    ((isContinuousGFrame_iff_isUnit_contGFrameCLM he hmeas).mp hχ)
  ContinuousLinearEquiv.ofBijective (contGFrameCLM he μ χ)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- Pointwise forward evaluation `contGFrameEquiv he hmeas hχ f = contGFrameCLM he μ χ f`. -/
@[simp, grind =]
theorem contGFrameEquiv_apply (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hχ : IsContinuousGFrame μ χ) (f : H) :
    contGFrameEquiv he hmeas hχ f = contGFrameCLM he μ χ f := rfl

/-- Right-inverse identity
`(contGFrameCLM he μ χ).comp (Ring.inverse (contGFrameCLM he μ χ)) = 1`. -/
theorem contGFrameCLM_comp_ringInverse (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hχ : IsContinuousGFrame μ χ) :
    (contGFrameCLM he μ χ).comp (Ring.inverse (contGFrameCLM he μ χ)) = 1 :=
  Ring.mul_inverse_cancel _ ((isContinuousGFrame_iff_isUnit_contGFrameCLM he hmeas).mp hχ)

/-- Left-inverse identity
`(Ring.inverse (contGFrameCLM he μ χ)).comp (contGFrameCLM he μ χ) = 1`. -/
theorem ringInverse_comp_contGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hχ : IsContinuousGFrame μ χ) :
    (Ring.inverse (contGFrameCLM he μ χ)).comp (contGFrameCLM he μ χ) = 1 :=
  Ring.inverse_mul_cancel _ ((isContinuousGFrame_iff_isUnit_contGFrameCLM he hmeas).mp hχ)

/-- Pointwise inverse evaluation
`(contGFrameEquiv he hmeas hχ).symm f = Ring.inverse (contGFrameCLM he μ χ) f`. -/
@[simp, grind =]
theorem contGFrameEquiv_symm_apply (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hχ : IsContinuousGFrame μ χ) (f : H) :
    (contGFrameEquiv he hmeas hχ).symm f = Ring.inverse (contGFrameCLM he μ χ) f := by
  have hy : contGFrameCLM he μ χ ((contGFrameEquiv he hmeas hχ).symm f) = f := by
    rw [← contGFrameEquiv_apply he hmeas hχ]
    exact (contGFrameEquiv he hmeas hχ).apply_symm_apply f
  have hl : (Ring.inverse (contGFrameCLM he μ χ))
      (contGFrameCLM he μ χ ((contGFrameEquiv he hmeas hχ).symm f)) =
      (contGFrameEquiv he hmeas hχ).symm f := by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (ringInverse_comp_contGFrameCLM he hmeas hχ)
        ((contGFrameEquiv he hmeas hχ).symm f)
  calc (contGFrameEquiv he hmeas hχ).symm f
      = Ring.inverse (contGFrameCLM he μ χ)
          (contGFrameCLM he μ χ ((contGFrameEquiv he hmeas hχ).symm f)) := hl.symm
    _ = Ring.inverse (contGFrameCLM he μ χ) f := by rw [hy]

/-- Self-adjointness of `Ring.inverse (contGFrameCLM he μ χ)`. -/
theorem isSelfAdjoint_ringInverse_contGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsSelfAdjoint (Ring.inverse (contGFrameCLM he μ χ)) := by
  by_cases hu : IsUnit (contGFrameCLM he μ χ)
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    set y : H := Ring.inverse (contGFrameCLM he μ χ) f
    set z : H := Ring.inverse (contGFrameCLM he μ χ) g
    have hy : contGFrameCLM he μ χ y = f := by
      have hm : (contGFrameCLM he μ χ).comp (Ring.inverse (contGFrameCLM he μ χ)) = 1 :=
        Ring.mul_inverse_cancel _ hu
      exact DFunLike.congr_fun hm f
    have hz : contGFrameCLM he μ χ z = g := by
      have hm : (contGFrameCLM he μ χ).comp (Ring.inverse (contGFrameCLM he μ χ)) = 1 :=
        Ring.mul_inverse_cancel _ hu
      exact DFunLike.congr_fun hm g
    calc ⟪y, g⟫_𝕜 = ⟪y, contGFrameCLM he μ χ z⟫_𝕜 := by rw [hz]
      _ = ⟪contGFrameCLM he μ χ y, z⟫_𝕜 :=
          ((isSelfAdjoint_contGFrameCLM he μ χ).isSymmetric y z).symm
      _ = ⟪f, z⟫_𝕜 := by rw [hy]
  · rw [Ring.inverse_non_unit _ hu]; exact IsSelfAdjoint.zero _

/-- Operator-norm bound `‖Ring.inverse (contGFrameCLM he μ χ)‖ ≤ a⁻¹` for a weakly measurable
continuous `(a, b)`-$g$-frame `χ`. -/
theorem IsContinuousGFrameWithBounds.opNorm_ringInverse_contGFrameCLM_le
    (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hmeas : IsMeasurableGFamily e μ χ) (hχ : IsContinuousGFrameWithBounds μ χ a b) :
    ‖Ring.inverse (contGFrameCLM he μ χ)‖ ≤ a⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hχ.lower_pos.le) fun f ↦ ?_
  have hmul := hχ.mul_norm_le_norm_contGFrameCLM he hmeas (Ring.inverse (contGFrameCLM he μ χ) f)
  have hid : contGFrameCLM he μ χ (Ring.inverse (contGFrameCLM he μ χ) f) = f :=
    DFunLike.congr_fun (contGFrameCLM_comp_ringInverse he hmeas hχ.isContinuousGFrame) f
  rw [hid] at hmul
  exact (le_inv_mul_iff₀ hχ.lower_pos).mpr hmul

/-- **Canonical dual continuous $g$-frame**
`ς ↦ (χ ς).comp (Ring.inverse (contGFrameCLM he μ χ))`. -/
noncomputable def canonicalDualContinuousGFrame (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (ς : A) : H →L[𝕜] K ς :=
  (χ ς).comp (Ring.inverse (contGFrameCLM he μ χ))

/-- Definitional equation for `InnerProductSpace.canonicalDualContinuousGFrame`. -/
theorem canonicalDualContinuousGFrame_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (ς : A) :
    canonicalDualContinuousGFrame he μ χ ς =
      (χ ς).comp (Ring.inverse (contGFrameCLM he μ χ)) := rfl

/-- Pointwise evaluation of `canonicalDualContinuousGFrame`. -/
@[simp, grind =]
theorem canonicalDualContinuousGFrame_apply (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (χ : ∀ ς : A, H →L[𝕜] K ς) (ς : A) (f : H) :
    canonicalDualContinuousGFrame he μ χ ς f =
      χ ς (Ring.inverse (contGFrameCLM he μ χ) f) := rfl

/-- Weak measurability of `canonicalDualContinuousGFrame`. -/
theorem IsMeasurableGFamily.canonicalDualContinuousGFrame (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ) :
    IsMeasurableGFamily e μ (InnerProductSpace.canonicalDualContinuousGFrame he μ χ) :=
  hmeas.comp_right _

/-- The canonical dual of an `(e, μ)`-weakly measurable continuous `(a, b)`-$g$-frame is a
continuous `(b⁻¹, a⁻¹)`-$g$-frame. -/
theorem IsContinuousGFrameWithBounds.canonicalDualContinuousGFrame
    (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A} {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hmeas : IsMeasurableGFamily e μ χ) (hχ : IsContinuousGFrameWithBounds μ χ a b) :
    IsContinuousGFrameWithBounds μ
      (InnerProductSpace.canonicalDualContinuousGFrame he μ χ) b⁻¹ a⁻¹ := by
  refine ⟨inv_pos.mpr hχ.upper_pos, inv_anti₀ hχ.lower_pos hχ.le, fun f ↦ ?_⟩
  set y : H := Ring.inverse (contGFrameCLM he μ χ) f
  have hy : contGFrameCLM he μ χ y = f :=
    DFunLike.congr_fun (contGFrameCLM_comp_ringInverse he hmeas hχ.isContinuousGFrame) f
  refine ⟨hχ.integrable y, ?_, ?_⟩
  · have hnorm : ‖f‖ ≤ Real.sqrt b * ‖contGAnalysisCLM he μ χ y‖ := by
      calc ‖f‖ = ‖contGSynthesisCLM he μ χ (contGAnalysisCLM he μ χ y)‖ := by
            rw [← contGFrameCLM_apply, hy]
        _ ≤ ‖contGSynthesisCLM he μ χ‖ * ‖contGAnalysisCLM he μ χ y‖ :=
            (contGSynthesisCLM he μ χ).le_opNorm _
        _ ≤ Real.sqrt b * ‖contGAnalysisCLM he μ χ y‖ :=
            mul_le_mul_of_nonneg_right
              (hχ.isContinuousGBesselWithBound.opNorm_contGSynthesisCLM_le he) (norm_nonneg _)
    have hsq : ‖f‖ ^ 2 ≤ b * ∫ ς, ‖χ ς y‖ ^ 2 ∂μ := by
      calc ‖f‖ ^ 2 ≤ (Real.sqrt b * ‖contGAnalysisCLM he μ χ y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg f) hnorm 2
        _ = b * ‖contGAnalysisCLM he μ χ y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hχ.upper_pos.le]
        _ = b * ∫ ς, ‖χ ς y‖ ^ 2 ∂μ := by
            rw [norm_contGAnalysisCLM_apply_sq he hmeas hχ.isContinuousGFrame.isContinuousGBessel]
    exact (inv_mul_le_iff₀ hχ.upper_pos).mpr hsq
  · calc (∫ ς, ‖χ ς y‖ ^ 2 ∂μ) = RCLike.re ⟪contGFrameCLM he μ χ y, y⟫_𝕜 :=
          (re_inner_contGFrameCLM_self he hmeas hχ.isContinuousGFrame.isContinuousGBessel y).symm
      _ = RCLike.re ⟪f, y⟫_𝕜 := by rw [hy]
      _ ≤ ‖f‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm f y)
      _ ≤ ‖f‖ * (‖Ring.inverse (contGFrameCLM he μ χ)‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            ((Ring.inverse (contGFrameCLM he μ χ)).le_opNorm f) (norm_nonneg f)
      _ ≤ ‖f‖ * (a⁻¹ * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (hχ.opNorm_ringInverse_contGFrameCLM_le he hmeas) (norm_nonneg f))
            (norm_nonneg f)
      _ = a⁻¹ * ‖f‖ ^ 2 := by ring

/-- Dual reconstruction `contGMixedFrameCLM he μ χ (canonicalDualContinuousGFrame he μ χ) = 1`. -/
theorem contGMixedFrameCLM_canonicalDual_right (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hχ : IsContinuousGFrame μ χ) :
    contGMixedFrameCLM he μ χ (canonicalDualContinuousGFrame he μ χ) = 1 := by
  have hc : canonicalDualContinuousGFrame he μ χ =
      fun ς ↦ (χ ς).comp (Ring.inverse (contGFrameCLM he μ χ)) := rfl
  rw [contGMixedFrameCLM_def, hc,
    contGAnalysisCLM_comp_right he hmeas hχ.isContinuousGBessel,
    ← ContinuousLinearMap.comp_assoc, ← contGFrameCLM_def]
  exact contGFrameCLM_comp_ringInverse he hmeas hχ

/-- Dual reconstruction `contGMixedFrameCLM he μ (canonicalDualContinuousGFrame he μ χ) χ = 1`. -/
theorem contGMixedFrameCLM_canonicalDual_left (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {χ : ∀ ς : A, H →L[𝕜] K ς} (hmeas : IsMeasurableGFamily e μ χ)
    (hχ : IsContinuousGFrame μ χ) :
    contGMixedFrameCLM he μ (canonicalDualContinuousGFrame he μ χ) χ = 1 := by
  have h := congr_arg ContinuousLinearMap.adjoint
    (contGMixedFrameCLM_canonicalDual_right he hmeas hχ)
  simpa only [adjoint_contGMixedFrameCLM, ContinuousLinearMap.adjoint_one] using h

end CanonicalDual

end InnerProductSpace
