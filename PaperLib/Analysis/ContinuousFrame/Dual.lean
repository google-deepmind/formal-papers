module

public import PaperLib.Analysis.ContinuousFrame.FrameOperator
public import PaperLib.Analysis.ContinuousFrame.SymmetricTensor

/-!
# Dual Continuous Frames, Canonical Duals, Cross-Gram Bounds, and Tensor Lifting

Dual continuous frames, automatic lower frame bounds, canonical dual and canonical Parseval
continuous frames, minimal `L²`-coefficient energy, finite-dimensional operator trace
representation, dual diagonal trace and cross-Gram lower bounds, lifting of continuous Bessel
families to `TensorPower.SymmetricHilbertTensor` with higher-order Gram bounds and tightness
rigidity, and concrete witnesses on `([0, 2π], volume)`.

## Main declarations

* Dual continuous frames (`InnerProductSpace`):
  `IsDualContinuousFrame`, `isDualContinuousFrame_def`, `isDualContinuousFrame_iff`,
  `isDualContinuousFrame_iff_inner`, `IsDualContinuousFrame.symm`, `isDualContinuousFrame_comm`,
  `IsDualContinuousFrame.le_integral_norm_inner_sq`,
  `IsDualContinuousFrame.isContinuousFrameWith_of_bessel`,
  `IsDualContinuousFrame.isWeaklyMeasurableContinuousFrame`.
* Canonical Parseval and canonical dual continuous frames (`InnerProductSpace`):
  `canonicalParsevalContinuousFrame`, `canonicalDualContinuousFrame`,
  `canonicalParsevalContinuousFrame_isContinuousBesselFamily`,
  `continuousAnalysisCLM_canonicalParsevalContinuousFrame`,
  `continuousFrameOp_canonicalParsevalContinuousFrame`,
  `isWeaklyMeasurableParsevalContinuousFrame_canonicalParsevalContinuousFrame`,
  `canonicalDualContinuousFrame_isContinuousBesselFamily`,
  `continuousAnalysisCLM_canonicalDualContinuousFrame`,
  `continuousFrameOp_canonicalDualContinuousFrame`,
  `isDualContinuousFrame_canonicalDualContinuousFrame`,
  `isContinuousFrameWith_canonicalDualContinuousFrame`,
  `canonicalParsevalContinuousFrame_count_eq`, `canonicalDualContinuousFrame_count_eq`.
* Minimal `L²`-energy, trace representation, and cross-Gram (`InnerProductSpace`):
  `integral_norm_inner_sq_eq_canonicalDual_add`,
  `integral_norm_inner_sq_canonicalDual_le`,
  `forall_integral_norm_inner_sq_eq_canonicalDual_iff`, `integrable_inner_canonicalParseval_apply`,
  `trace_eq_integral_canonicalParseval`, `integrable_inner_dual`,
  `integral_inner_dual_eq_finrank`, `integral_inner_dual_symm_eq_finrank`,
  `finrank_le_integral_integral_norm_inner_dual_sq`.
* Symmetric tensor lifting (`TensorPower`):
  `isContinuousBesselWith_pureSymHilbertTensor`, `isContinuousBesselFamily_pureSymHilbertTensor`,
  `integrable_norm_pow_two_mul_of_isNormalizedFamily`,
  `isContinuousBesselFamily_pureSymHilbertTensor_of_isNormalizedFamily`,
  `trace_continuousFrameOp_pureSymHilbertTensor`,
  `re_trace_continuousFrameOp_pureSymHilbertTensor`,
  `trace_continuousFrameOp_pureSymHilbertTensor_sq`,
  `re_trace_continuousFrameOp_pureSymHilbertTensor_sq`,
  `integral_integral_norm_inner_pow_ge`,
  `integral_integral_norm_inner_pow_eq_iff_isTightContinuousFrameWith`,
  `integral_integral_norm_inner_pow_eq_iff_isTightContinuousFrame`,
  `integral_integral_norm_inner_pow_ge_of_isNormalizedFamily`.
* Concrete non-vacuity witnesses (`InnerProductSpace`):
  `continuousFrameOp_circleContinuousFrame`, `trace_continuousFrameOp_circleContinuousFrame`,
  `canonicalParsevalContinuousFrame_circleContinuousFrame`.

## References

* K. Mahesh Krishna, *Continuous Welch bounds with Applications*, arXiv:2109.09296 (2021)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace InnerProductSpace

/-! ### Dual Continuous Frames, Canonical Dual, and Canonical Parseval -/

section DualContinuousFrames

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

variable (𝕜) in
/-- Two families `τ, ω : Ω → H` form a dual continuous frame pair on `(Ω, μ)` over `𝕜` if both
are continuous Bessel families and `θ_ω^* ∘L θ_τ = 1`. -/
@[expose]
def IsDualContinuousFrame (μ : Measure Ω) (τ ω : Ω → H) : Prop :=
  ∃ (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hω : IsContinuousBesselFamily 𝕜 μ ω),
    (continuousSynthesisCLM 𝕜 μ ω hω).comp (continuousAnalysisCLM 𝕜 μ τ hτ) = 1

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsDualContinuousFrame`. -/
theorem isDualContinuousFrame_def (μ : Measure Ω) (τ ω : Ω → H) :
    IsDualContinuousFrame 𝕜 μ τ ω =
      (∃ (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hω : IsContinuousBesselFamily 𝕜 μ ω),
        (continuousSynthesisCLM 𝕜 μ ω hω).comp (continuousAnalysisCLM 𝕜 μ τ hτ) = 1) := rfl

/-- Characterization of `IsDualContinuousFrame` when both continuous Bessel witnesses are given.
-/
@[grind =]
theorem isDualContinuousFrame_iff {μ : Measure Ω} {τ ω : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hω : IsContinuousBesselFamily 𝕜 μ ω) :
    IsDualContinuousFrame 𝕜 μ τ ω ↔
      (continuousSynthesisCLM 𝕜 μ ω hω).comp (continuousAnalysisCLM 𝕜 μ τ hτ) = 1 :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hτ, hω, h⟩⟩

/-- Weak inner-product characterization of `IsDualContinuousFrame`. -/
theorem isDualContinuousFrame_iff_inner (μ : Measure Ω) (τ ω : Ω → H) :
    IsDualContinuousFrame 𝕜 μ τ ω ↔
      IsContinuousBesselFamily 𝕜 μ τ ∧ IsContinuousBesselFamily 𝕜 μ ω ∧
        ∀ u v : H, ∫ α, ⟪u, ω α⟫_𝕜 * ⟪τ α, v⟫_𝕜 ∂μ = ⟪u, v⟫_𝕜 := by
  refine ⟨fun ⟨hτ, hω, hcomp⟩ ↦ ⟨hτ, hω, fun u v ↦ ?_⟩, fun ⟨hτ, hω, hinner⟩ ↦ ⟨hτ, hω, ?_⟩⟩
  · rw [← inner_continuousAnalysisCLM μ hω hτ u v, ← ContinuousLinearMap.adjoint_inner_right,
      ← continuousSynthesisCLM_def, ← ContinuousLinearMap.comp_apply, hcomp, one_apply_eq_self]
  · ext1 v
    refine ext_inner_left 𝕜 fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, continuousSynthesisCLM_def,
      ContinuousLinearMap.adjoint_inner_right, inner_continuousAnalysisCLM, hinner u v,
      one_apply_eq_self]

/-- The first family in a dual continuous frame pair is a continuous Bessel family. -/
theorem IsDualContinuousFrame.isContinuousBesselFamily_left {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) : IsContinuousBesselFamily 𝕜 μ τ :=
  let ⟨hτ, _, _⟩ := hd; hτ

/-- The second family in a dual continuous frame pair is a continuous Bessel family. -/
theorem IsDualContinuousFrame.isContinuousBesselFamily_right {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) : IsContinuousBesselFamily 𝕜 μ ω :=
  let ⟨_, hω, _⟩ := hd; hω

/-- Operator reconstruction `θ_ω^* ∘L θ_τ = 1` for a dual continuous frame pair. -/
theorem IsDualContinuousFrame.synthesis_comp_analysis_eq_one {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) :
    (continuousSynthesisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right).comp
        (continuousAnalysisCLM 𝕜 μ τ hd.isContinuousBesselFamily_left) = 1 :=
  let ⟨_, _, h⟩ := hd; h

/-- Symmetry of dual continuous frames: if `ω` is dual to `τ`, then `τ` is dual to `ω`. -/
theorem IsDualContinuousFrame.symm {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) : IsDualContinuousFrame 𝕜 μ ω τ := by
  refine ⟨hd.isContinuousBesselFamily_right, hd.isContinuousBesselFamily_left, ?_⟩
  have hadj := congrArg ContinuousLinearMap.adjoint hd.synthesis_comp_analysis_eq_one
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_continuousSynthesisCLM,
    ← continuousSynthesisCLM_def, ContinuousLinearMap.adjoint_one] using hadj

/-- Symmetry equivalence `IsDualContinuousFrame 𝕜 μ τ ω ↔ IsDualContinuousFrame 𝕜 μ ω τ`. -/
theorem isDualContinuousFrame_comm (μ : Measure Ω) (τ ω : Ω → H) :
    IsDualContinuousFrame 𝕜 μ τ ω ↔ IsDualContinuousFrame 𝕜 μ ω τ :=
  ⟨IsDualContinuousFrame.symm, IsDualContinuousFrame.symm⟩

/-- Automatic lower frame bound `b⁻¹` for any dual continuous frame `ω` of a `b`-Bessel family
`τ`. -/
theorem IsDualContinuousFrame.le_integral_norm_inner_sq {μ : Measure Ω} {b : ℝ} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) (hb : IsContinuousBesselWith 𝕜 μ b τ) (h : H) :
    b⁻¹ * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪ω α, h⟫_𝕜‖ ^ 2 ∂μ := by
  by_cases hh : h = 0
  · subst hh; simp
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have h1 : ‖h‖ ^ 2 ≤ ‖continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h‖ *
      (√b * ‖h‖) := by
    have hrec : (continuousSynthesisCLM 𝕜 μ τ hb.isContinuousBesselFamily)
        (continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h) = h :=
      DFunLike.congr_fun hd.symm.synthesis_comp_analysis_eq_one h
    calc ‖h‖ ^ 2 = RCLike.re ⟪h, h⟫_𝕜 := (inner_self_eq_norm_sq h).symm
      _ = RCLike.re ⟪(continuousSynthesisCLM 𝕜 μ τ hb.isContinuousBesselFamily)
            (continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h), h⟫_𝕜 := by
          rw [hrec]
      _ = RCLike.re ⟪continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h,
            continuousAnalysisCLM 𝕜 μ τ hb.isContinuousBesselFamily h⟫_𝕜 := by
          rw [inner_continuousSynthesisCLM_left]
      _ ≤ ‖⟪continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h,
            continuousAnalysisCLM 𝕜 μ τ hb.isContinuousBesselFamily h⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h‖ *
            ‖continuousAnalysisCLM 𝕜 μ τ hb.isContinuousBesselFamily h‖ := norm_inner_le_norm _ _
      _ ≤ ‖continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h‖ * (√b * ‖h‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ h).trans
            (mul_le_mul_of_nonneg_right (norm_continuousAnalysisCLM_le hb) (norm_nonneg h))
  have h2 : ‖h‖ ≤ ‖continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h‖ * √b := by
    have hmul : ‖h‖ * ‖h‖ ≤
        (‖continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h‖ * √b) * ‖h‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hh_pos
  have hsq : ‖h‖ ^ 2 ≤
      b * ‖continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right h‖ ^ 2 :=
    (pow_le_pow_left₀ hh_pos.le h2 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hb.nonneg, mul_comm])
  rw [norm_continuousAnalysisCLM_apply_sq] at hsq
  exact (inv_mul_le_iff₀ hb.pos).mpr hsq

/-- Any dual continuous frame `ω` for a `b`-Bessel family `τ` is a continuous frame with lower
bound `b⁻¹`. -/
theorem IsDualContinuousFrame.isContinuousFrameWith_of_bessel {μ : Measure Ω} {b bω : ℝ}
    {τ ω : Ω → H} (hd : IsDualContinuousFrame 𝕜 μ τ ω)
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hbω : IsContinuousBesselWith 𝕜 μ bω ω) :
    IsContinuousFrameWith 𝕜 μ b⁻¹ (max b⁻¹ bω) ω :=
  isContinuousFrameWith_iff_bessel.mpr
    ⟨inv_pos.mpr hb.pos, le_max_left _ _, hbω.mono (le_max_right _ _),
      hd.le_integral_norm_inner_sq hb⟩

/-- Every member of a dual continuous frame pair is automatically a continuous frame. -/
theorem IsDualContinuousFrame.isWeaklyMeasurableContinuousFrame {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) : IsWeaklyMeasurableContinuousFrame 𝕜 μ ω := by
  obtain ⟨b, hb⟩ := hd.isContinuousBesselFamily_left
  obtain ⟨bω, hbω⟩ := hd.isContinuousBesselFamily_right
  exact (hd.isContinuousFrameWith_of_bessel hb hbω).isWeaklyMeasurableContinuousFrame

section Canonical

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

variable (𝕜) in
/-- The canonical Parseval continuous frame `τ̂ α := S_τ⁻¹/² (τ α)` associated to a continuous
Bessel family `τ`. -/
@[expose]
def canonicalParsevalContinuousFrame (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (α : Ω) : H :=
  (continuousFrameOp 𝕜 μ τ hτ).invSqrt (τ α)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.canonicalParsevalContinuousFrame`. -/
theorem canonicalParsevalContinuousFrame_def (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    canonicalParsevalContinuousFrame 𝕜 μ τ hτ =
      fun α ↦ (continuousFrameOp 𝕜 μ τ hτ).invSqrt (τ α) := rfl

@[simp, grind =]
theorem canonicalParsevalContinuousFrame_apply (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (α : Ω) :
    canonicalParsevalContinuousFrame 𝕜 μ τ hτ α =
      (continuousFrameOp 𝕜 μ τ hτ).invSqrt (τ α) := rfl

variable (𝕜) in
/-- The canonical dual continuous frame `τ̃ α := S_τ⁻¹ (τ α) = (S_τ⁻¹/² ∘L S_τ⁻¹/²) (τ α)`
associated to a continuous Bessel family `τ`. -/
@[expose]
def canonicalDualContinuousFrame (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (α : Ω) : H :=
  ((continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L (continuousFrameOp 𝕜 μ τ hτ).invSqrt) (τ α)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.canonicalDualContinuousFrame`. -/
theorem canonicalDualContinuousFrame_def (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    canonicalDualContinuousFrame 𝕜 μ τ hτ =
      fun α ↦ ((continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L
        (continuousFrameOp 𝕜 μ τ hτ).invSqrt) (τ α) := rfl

@[simp, grind =]
theorem canonicalDualContinuousFrame_apply (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (α : Ω) :
    canonicalDualContinuousFrame 𝕜 μ τ hτ α =
      ((continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L
        (continuousFrameOp 𝕜 μ τ hτ).invSqrt) (τ α) := rfl

/-- For a continuous frame `τ`, `canonicalDualContinuousFrame 𝕜 μ τ hτ α = Ring.inverse S_τ (τ α)`.
-/
theorem canonicalDualContinuousFrame_apply_of_isContinuousFrame {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (α : Ω) :
    canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α =
      Ring.inverse (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily) (τ α) := by
  rw [canonicalDualContinuousFrame_apply,
    ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hf.isStrictlyPositive_continuousFrameOp]

/-- The canonical Parseval family of any continuous Bessel family is a continuous Bessel family. -/
theorem canonicalParsevalContinuousFrame_isContinuousBesselFamily (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    IsContinuousBesselFamily 𝕜 μ (canonicalParsevalContinuousFrame 𝕜 μ τ hτ) :=
  hτ.map_continuousLinearMap _

/-- Analysis operator factorization `θ_{τ̂} = θ_τ ∘L S_τ⁻¹/²`. -/
theorem continuousAnalysisCLM_canonicalParsevalContinuousFrame (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    continuousAnalysisCLM 𝕜 μ (canonicalParsevalContinuousFrame 𝕜 μ τ hτ)
        (canonicalParsevalContinuousFrame_isContinuousBesselFamily μ τ hτ) =
      (continuousAnalysisCLM 𝕜 μ τ hτ).comp (continuousFrameOp 𝕜 μ τ hτ).invSqrt := by
  simpa only [canonicalParsevalContinuousFrame_def, ContinuousLinearMap.adjoint_invSqrt] using
    continuousAnalysisCLM_map_continuousLinearMap μ τ hτ (continuousFrameOp 𝕜 μ τ hτ).invSqrt

/-- The continuous frame operator of the canonical Parseval family is `1`. -/
theorem continuousFrameOp_canonicalParsevalContinuousFrame {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    continuousFrameOp 𝕜 μ (canonicalParsevalContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily)
        (canonicalParsevalContinuousFrame_isContinuousBesselFamily μ τ
          hf.isContinuousBesselFamily) = 1 := by
  refine (continuousFrameOp_map_continuousLinearMap μ τ hf.isContinuousBesselFamily
    (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt).trans ?_
  rw [ContinuousLinearMap.adjoint_invSqrt,
    ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hf.isStrictlyPositive_continuousFrameOp]

/-- The canonical Parseval family of any continuous frame `τ` is a Parseval continuous frame. -/
theorem isWeaklyMeasurableParsevalContinuousFrame_canonicalParsevalContinuousFrame {μ
  : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    IsWeaklyMeasurableParsevalContinuousFrame 𝕜 μ
      (canonicalParsevalContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily) :=
  (isWeaklyMeasurableParsevalContinuousFrame_iff_continuousFrameOp_eq_one μ _ _).mpr
    (continuousFrameOp_canonicalParsevalContinuousFrame hf)

/-- The canonical dual family of any continuous Bessel family is a continuous Bessel family. -/
theorem canonicalDualContinuousFrame_isContinuousBesselFamily (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    IsContinuousBesselFamily 𝕜 μ (canonicalDualContinuousFrame 𝕜 μ τ hτ) :=
  hτ.map_continuousLinearMap _

/-- Analysis operator factorization `θ_{τ̃} = θ_τ ∘L (S_τ⁻¹/² ∘L S_τ⁻¹/²)`. -/
theorem continuousAnalysisCLM_canonicalDualContinuousFrame (μ : Measure Ω) (τ : Ω → H)
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    continuousAnalysisCLM 𝕜 μ (canonicalDualContinuousFrame 𝕜 μ τ hτ)
        (canonicalDualContinuousFrame_isContinuousBesselFamily μ τ hτ) =
      (continuousAnalysisCLM 𝕜 μ τ hτ).comp
        ((continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L (continuousFrameOp 𝕜 μ τ hτ).invSqrt) := by
  have hadj :
      ((continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L (continuousFrameOp 𝕜 μ τ hτ).invSqrt).adjoint =
        (continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L (continuousFrameOp 𝕜 μ τ hτ).invSqrt := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
  simpa only [canonicalDualContinuousFrame_def, hadj] using
    continuousAnalysisCLM_map_continuousLinearMap μ τ hτ
      ((continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L (continuousFrameOp 𝕜 μ τ hτ).invSqrt)

/-- The continuous frame operator of the canonical dual family is `Ring.inverse S_τ`. -/
theorem continuousFrameOp_canonicalDualContinuousFrame {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    continuousFrameOp 𝕜 μ (canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily)
        (canonicalDualContinuousFrame_isContinuousBesselFamily μ τ
          hf.isContinuousBesselFamily) =
      Ring.inverse (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily) := by
  have hsp := hf.isStrictlyPositive_continuousFrameOp
  have hadj :
      ((continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt ∘L
        (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt).adjoint =
        (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt ∘L
          (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
  refine (continuousFrameOp_map_continuousLinearMap μ τ hf.isContinuousBesselFamily
    ((continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt ∘L
      (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt)).trans ?_
  rw [hadj, ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    Ring.mul_inverse_cancel _ hsp.isUnit, mul_one]

/-- The canonical dual family of any continuous frame `τ` is a dual continuous frame for `τ`. -/
theorem isDualContinuousFrame_canonicalDualContinuousFrame {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    IsDualContinuousFrame 𝕜 μ τ
      (canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily) := by
  refine ⟨hf.isContinuousBesselFamily,
    canonicalDualContinuousFrame_isContinuousBesselFamily μ τ hf.isContinuousBesselFamily, ?_⟩
  rw [continuousSynthesisCLM_def, continuousAnalysisCLM_canonicalDualContinuousFrame,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_invSqrt, ← continuousSynthesisCLM_def,
    ContinuousLinearMap.comp_assoc ((continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt ∘L
      (continuousFrameOp 𝕜 μ τ hf.isContinuousBesselFamily).invSqrt),
    ← continuousFrameOp_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hf.isStrictlyPositive_continuousFrameOp]

/-- The canonical dual family of an `(a, b)`-continuous frame is a `(b⁻¹, a⁻¹)`-continuous frame.
-/
theorem isContinuousFrameWith_canonicalDualContinuousFrame {μ : Measure Ω} {a b : ℝ} {τ : Ω → H}
    (hf : IsContinuousFrameWith 𝕜 μ a b τ) :
    IsContinuousFrameWith 𝕜 μ b⁻¹ a⁻¹
      (canonicalDualContinuousFrame 𝕜 μ τ
        hf.toIsContinuousBesselWith.isContinuousBesselFamily) := by
  have hlo := hf.loewner_ringInverse_continuousFrameOp
  dsimp only at hlo
  rw [← continuousFrameOp_canonicalDualContinuousFrame hf.isWeaklyMeasurableContinuousFrame] at hlo
  exact (isContinuousFrameWith_iff_loewner μ _ _).mpr
    ⟨inv_pos.mpr hf.pos_upper, inv_anti₀ hf.pos_lower hf.lower_le_upper, hlo.1, hlo.2⟩

/-- Minimal `L²`-energy identity: for any dual continuous frame `ω` of `τ` and any `h : H`,
`∫ ‖⟪ω α, h⟫‖² = ∫ ‖⟪tauDual α, h⟫‖² + ∫ ‖⟪ω α - tauDual α, h⟫‖²`. -/
theorem integral_norm_inner_sq_eq_canonicalDual_add {μ : Measure Ω} {τ ω : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hd : IsDualContinuousFrame 𝕜 μ τ ω) (h : H) :
    ∫ α, ‖⟪ω α, h⟫_𝕜‖ ^ 2 ∂μ =
      ∫ α, ‖⟪canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α, h⟫_𝕜‖ ^ 2 ∂μ +
        ∫ α, ‖⟪ω α - canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α,
          h⟫_𝕜‖ ^ 2 ∂μ := by
  set hτ := hf.isContinuousBesselFamily
  set hω := hd.isContinuousBesselFamily_right
  set tauDual := canonicalDualContinuousFrame 𝕜 μ τ hτ
  set htauDual := canonicalDualContinuousFrame_isContinuousBesselFamily μ τ hτ
  set u := continuousAnalysisCLM 𝕜 μ tauDual htauDual h
  set w := continuousAnalysisCLM 𝕜 μ ω hω h - u
  have hd_tauDual : IsDualContinuousFrame 𝕜 μ τ tauDual :=
    isDualContinuousFrame_canonicalDualContinuousFrame hf
  have hu_eq : u = continuousAnalysisCLM 𝕜 μ τ hτ
      (((continuousFrameOp 𝕜 μ τ hτ).invSqrt ∘L (continuousFrameOp 𝕜 μ τ hτ).invSqrt) h) := by
    dsimp only [u]
    rw [continuousAnalysisCLM_canonicalDualContinuousFrame, ContinuousLinearMap.comp_apply]
  have horth : ⟪u, w⟫_𝕜 = 0 := by
    have h1 : (continuousSynthesisCLM 𝕜 μ τ hτ) (continuousAnalysisCLM 𝕜 μ ω hω h) = h :=
      DFunLike.congr_fun hd.symm.synthesis_comp_analysis_eq_one h
    have h2 : (continuousSynthesisCLM 𝕜 μ τ hτ) u = h :=
      DFunLike.congr_fun hd_tauDual.symm.synthesis_comp_analysis_eq_one h
    rw [hu_eq, ← (continuousAnalysisCLM 𝕜 μ τ hτ).adjoint_inner_right,
      ← continuousSynthesisCLM_def, ContinuousLinearMap.map_sub, h1, h2, sub_self,
      inner_zero_right]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w horth
  rw [add_sub_cancel, ← sq, ← sq, ← sq] at hpyth
  have hw_eq : w = continuousAnalysisCLM 𝕜 μ (fun α ↦ ω α - tauDual α) (hω.sub htauDual) h := by
    rw [continuousAnalysisCLM_sub]
    rfl
  dsimp only [u] at hpyth
  rw [← norm_continuousAnalysisCLM_apply_sq μ ω hω h,
    ← norm_continuousAnalysisCLM_apply_sq μ tauDual htauDual h,
    ← norm_continuousAnalysisCLM_apply_sq μ (fun α ↦ ω α - tauDual α) (hω.sub htauDual) h,
    ← hw_eq, hpyth]

/-- Minimal `L²`-energy inequality: the canonical dual minimizes `∫ ‖⟪ω α, h⟫‖²` among all dual
continuous frames `ω` of `τ`. -/
theorem integral_norm_inner_sq_canonicalDual_le {μ : Measure Ω} {τ ω : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hd : IsDualContinuousFrame 𝕜 μ τ ω) (h : H) :
    ∫ α, ‖⟪canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α, h⟫_𝕜‖ ^ 2 ∂μ ≤
      ∫ α, ‖⟪ω α, h⟫_𝕜‖ ^ 2 ∂μ := by
  rw [integral_norm_inner_sq_eq_canonicalDual_add hf hd h]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Rigidity of minimal `L²`-energy: equality holds for all `h : H` iff `θ_ω = θ_{tauDual}`. -/
theorem forall_integral_norm_inner_sq_eq_canonicalDual_iff {μ : Measure Ω} {τ ω : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hd : IsDualContinuousFrame 𝕜 μ τ ω) :
    (∀ h : H, ∫ α, ‖⟪ω α, h⟫_𝕜‖ ^ 2 ∂μ =
        ∫ α, ‖⟪canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α, h⟫_𝕜‖ ^ 2 ∂μ) ↔
      continuousAnalysisCLM 𝕜 μ ω hd.isContinuousBesselFamily_right =
        continuousAnalysisCLM 𝕜 μ
          (canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily)
          (canonicalDualContinuousFrame_isContinuousBesselFamily μ τ
            hf.isContinuousBesselFamily) := by
  set hτ := hf.isContinuousBesselFamily
  set hω := hd.isContinuousBesselFamily_right
  set tauDual := canonicalDualContinuousFrame 𝕜 μ τ hτ
  set htauDual := canonicalDualContinuousFrame_isContinuousBesselFamily μ τ hτ
  refine ⟨fun heq ↦ ContinuousLinearMap.ext fun h ↦ ?_, fun heq h ↦ ?_⟩
  · have hdiff : ∫ α, ‖⟪ω α - tauDual α, h⟫_𝕜‖ ^ 2 ∂μ = 0 := by
      linarith [integral_norm_inner_sq_eq_canonicalDual_add hf hd h, heq h]
    have hnorm0 : ‖continuousAnalysisCLM 𝕜 μ ω hω h -
        continuousAnalysisCLM 𝕜 μ tauDual htauDual h‖ ^ 2 = 0 := by
      rw [← sub_apply, ← continuousAnalysisCLM_sub μ hω htauDual,
        norm_continuousAnalysisCLM_apply_sq, hdiff]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  · rw [← norm_continuousAnalysisCLM_apply_sq μ ω hω h,
      ← norm_continuousAnalysisCLM_apply_sq μ tauDual htauDual h, heq]

section CountingBridgeCanonical

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Under counting measure on a finite type `ι`, `canonicalParsevalContinuousFrame` coincides with
`FiniteFrame.canonicalParseval`. -/
theorem canonicalParsevalContinuousFrame_count_eq (Φ : ι → H)
    (hΦ : IsContinuousBesselFamily 𝕜 (Measure.count : Measure ι) Φ) :
    canonicalParsevalContinuousFrame 𝕜 (Measure.count : Measure ι) Φ hΦ =
      FiniteFrame.canonicalParseval 𝕜 Φ := by
  funext i
  rw [canonicalParsevalContinuousFrame_apply, FiniteFrame.canonicalParseval_apply,
    continuousFrameOp_count_eq_frameOp]

/-- Under counting measure on a finite type `ι`, `canonicalDualContinuousFrame` coincides with
`FiniteFrame.canonicalDual`. -/
theorem canonicalDualContinuousFrame_count_eq (Φ : ι → H)
    (hΦ : IsContinuousBesselFamily 𝕜 (Measure.count : Measure ι) Φ) :
    canonicalDualContinuousFrame 𝕜 (Measure.count : Measure ι) Φ hΦ =
      FiniteFrame.canonicalDual 𝕜 Φ := by
  funext i
  rw [canonicalDualContinuousFrame_apply, FiniteFrame.canonicalDual_apply,
    continuousFrameOp_count_eq_frameOp]

end CountingBridgeCanonical

section FiniteDimDualTraces

variable [FiniteDimensional 𝕜 H]

/-- Integrability of `α ↦ ⟪S_τ⁻¹/² (τ α), T (S_τ⁻¹/² (τ α))⟫_𝕜` in finite dimension. -/
theorem integrable_inner_canonicalParseval_apply (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (T : H →L[𝕜] H) :
    Integrable (fun α ↦ ⟪canonicalParsevalContinuousFrame 𝕜 μ τ hτ α,
      T (canonicalParsevalContinuousFrame 𝕜 μ τ hτ α)⟫_𝕜) μ :=
  integrable_inner_continuousLinearMap_apply_self μ
    (canonicalParsevalContinuousFrame_isContinuousBesselFamily μ τ hτ) T

/-- Operator trace representation via the canonical Parseval frame:
`tr(T) = ∫ α, ⟪S_τ⁻¹/² (τ α), T (S_τ⁻¹/² (τ α))⟫_𝕜 ∂μ`. -/
theorem trace_eq_integral_canonicalParseval {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (T : H →L[𝕜] H) :
    LinearMap.trace 𝕜 H T.toLinearMap =
      ∫ α, ⟪canonicalParsevalContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α,
        T (canonicalParsevalContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α)⟫_𝕜 ∂μ := by
  have hS := continuousFrameOp_canonicalParsevalContinuousFrame hf
  have htr := trace_continuousFrameOp_comp μ
    (canonicalParsevalContinuousFrame_isContinuousBesselFamily μ τ hf.isContinuousBesselFamily) T
  rwa [hS, ← ContinuousLinearMap.mul_def, one_mul] at htr

omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
/-- For any dual continuous frame pair `(τ, ω)` in finite dimension, `α ↦ ⟪τ α, ω α⟫_𝕜` is
`μ`-integrable. -/
theorem integrable_inner_dual {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) : Integrable (fun α ↦ ⟪τ α, ω α⟫_𝕜) μ := by
  let b := stdOrthonormalBasis 𝕜 H
  have hsum : (fun α ↦ ⟪τ α, ω α⟫_𝕜) = fun α ↦ ∑ j, ⟪τ α, b j⟫_𝕜 * ⟪b j, ω α⟫_𝕜 := by
    ext α; exact (b.sum_inner_mul_inner (τ α) (ω α)).symm
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  simpa only [mul_comm] using integrable_inner_mul_inner μ hd.isContinuousBesselFamily_right
    hd.isContinuousBesselFamily_left (b j) (b j)

omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
/-- Dual diagonal trace identity: `∫ α, ⟪τ α, ω α⟫_𝕜 ∂μ = dim_𝕜 H` for any dual pair `(τ, ω)`.
-/
theorem integral_inner_dual_eq_finrank {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) :
    ∫ α, ⟪τ α, ω α⟫_𝕜 ∂μ = (Module.finrank 𝕜 H : 𝕜) := by
  let b := stdOrthonormalBasis 𝕜 H
  have hsum : (fun α ↦ ⟪τ α, ω α⟫_𝕜) = fun α ↦ ∑ j, ⟪b j, ω α⟫_𝕜 * ⟪τ α, b j⟫_𝕜 := by
    ext α
    rw [← b.sum_inner_mul_inner (τ α) (ω α)]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hint : ∀ j, Integrable (fun α ↦ ⟪b j, ω α⟫_𝕜 * ⟪τ α, b j⟫_𝕜) μ := fun j ↦
    integrable_inner_mul_inner μ hd.isContinuousBesselFamily_right
      hd.isContinuousBesselFamily_left (b j) (b j)
  rw [hsum, integral_finsetSum Finset.univ fun j _ ↦ hint j]
  have hterm : ∀ j, ∫ α, ⟪b j, ω α⟫_𝕜 * ⟪τ α, b j⟫_𝕜 ∂μ = 1 := fun j ↦ by
    rw [← inner_continuousAnalysisCLM μ hd.isContinuousBesselFamily_right
        hd.isContinuousBesselFamily_left (b j) (b j),
      ← inner_continuousSynthesisCLM_left, ← ContinuousLinearMap.comp_apply,
      hd.symm.synthesis_comp_analysis_eq_one, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one j, RCLike.ofReal_one, one_pow]
  simp_rw [hterm]
  simp

omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
/-- Symmetric dual diagonal trace identity: `∫ α, ⟪ω α, τ α⟫_𝕜 ∂μ = dim_𝕜 H`. -/
theorem integral_inner_dual_symm_eq_finrank {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) :
    ∫ α, ⟪ω α, τ α⟫_𝕜 ∂μ = (Module.finrank 𝕜 H : 𝕜) :=
  integral_inner_dual_eq_finrank hd.symm

/-- Dual cross-Gram lower bound: for any dual continuous frame pair `(τ, ω)` in finite dimension,
`dim_𝕜 H ≤ ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem finrank_le_integral_integral_norm_inner_dual_sq {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) :
    (Module.finrank 𝕜 H : ℝ) ≤ ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ := by
  have hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ := hd.symm.isWeaklyMeasurableContinuousFrame
  set hτ := hf.isContinuousBesselFamily
  set hω := hd.isContinuousBesselFamily_right
  set tauHat := canonicalParsevalContinuousFrame 𝕜 μ τ hτ
  set htauHat := canonicalParsevalContinuousFrame_isContinuousBesselFamily μ τ hτ
  have hpoint : ∀ α : Ω,
      ∫ β, ‖⟪tauHat α, tauHat β⟫_𝕜‖ ^ 2 ∂μ ≤ ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ := fun α ↦ by
    have heq1 : (fun β ↦ ‖⟪tauHat α, tauHat β⟫_𝕜‖ ^ 2) =
        fun β ↦ ‖⟪canonicalDualContinuousFrame 𝕜 μ τ hτ β, τ α⟫_𝕜‖ ^ 2 := by
      ext β
      dsimp only [tauHat]
      rw [norm_inner_symm (canonicalParsevalContinuousFrame 𝕜 μ τ hτ α),
        canonicalParsevalContinuousFrame_apply, canonicalParsevalContinuousFrame_apply,
        ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_invSqrt]
      rfl
    have heq2 : (fun β ↦ ‖⟪τ α, ω β⟫_𝕜‖ ^ 2) = fun β ↦ ‖⟪ω β, τ α⟫_𝕜‖ ^ 2 := by
      ext β; rw [norm_inner_symm]
    rw [heq1, heq2]
    exact integral_norm_inner_sq_canonicalDual_le hf hd (τ α)
  have hint_lhs : Integrable (fun α ↦ ∫ β, ‖⟪tauHat α, tauHat β⟫_𝕜‖ ^ 2 ∂μ) μ :=
    integrable_integral_norm_inner_sq μ htauHat htauHat
  have hint_rhs : Integrable (fun α ↦ ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ) μ :=
    integrable_integral_norm_inner_sq μ hτ hω
  have hle : ∫ α, ∫ β, ‖⟪tauHat α, tauHat β⟫_𝕜‖ ^ 2 ∂μ ∂μ ≤
      ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ :=
    integral_mono hint_lhs hint_rhs hpoint
  have htr : ∫ α, ∫ β, ‖⟪tauHat α, tauHat β⟫_𝕜‖ ^ 2 ∂μ ∂μ = (Module.finrank 𝕜 H : ℝ) := by
    rw [← re_trace_continuousFrameOp_sq μ htauHat,
      continuousFrameOp_canonicalParsevalContinuousFrame hf, one_pow,
      ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _
        (stdOrthonormalBasis 𝕜 H)]
    simp
  exact htr ▸ hle

end FiniteDimDualTraces

end Canonical

end DualContinuousFrames

end InnerProductSpace

/-! ### Lifting Continuous Bessel Families to Symmetric Hilbert Tensor Powers -/

namespace TensorPower

open InnerProductSpace

section Lifting

variable {𝕜 : Type} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {Ω : Type*} [MeasurableSpace Ω]

/-- Lifting a family `τ : Ω → H` with measurable inner products and `μ`-integrable `‖τ α‖ ^ (2*m)`
to a continuous Bessel family on `SymmetricHilbertTensor 𝕜 H m` with bound `B`. -/
theorem isContinuousBesselWith_pureSymHilbertTensor (μ : Measure Ω) {m : ℕ} {B : ℝ}
    {τ : Ω → H} (hB : 0 < B) (hτ : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ)
    (hle : ∫ α, ‖τ α‖ ^ (2 * m) ∂μ ≤ B) :
    IsContinuousBesselWith 𝕜 μ B (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) :=
  isContinuousBesselWith_iff.mpr
    ⟨hB, measurable_inner_pureSymHilbertTensor_right hτ,
      integrable_norm_inner_pureSymHilbertTensor_sq μ hτ hint,
      fun W ↦ (integral_norm_inner_pureSymHilbertTensor_sq_le μ hτ hint W).trans
        (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖W‖))⟩

/-- Any weakly measurable family `τ : Ω → H` with `μ`-integrable `‖τ α‖ ^ (2*m)` lifts to a
continuous Bessel family `α ↦ pureSymHilbertTensor 𝕜 m (τ α)` on `SymmetricHilbertTensor 𝕜 H m`.
-/
theorem isContinuousBesselFamily_pureSymHilbertTensor (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτ : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ) :
    IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) :=
  ⟨max (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) 1,
    isContinuousBesselWith_pureSymHilbertTensor μ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      hτ hint (le_max_left _ _)⟩

/-- For a normalized continuous Bessel family `τ` in finite dimension, `α ↦ ‖τ α‖ ^ (2*m)` is
`μ`-integrable for every degree `m : ℕ`. -/
theorem integrable_norm_pow_two_mul_of_isNormalizedFamily [FiniteDimensional 𝕜 H] (μ : Measure Ω)
    {m : ℕ} {τ : Ω → H} (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ) :
    Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  simpa only [hnorm.norm_pow_eq_one (2 * m)] using integrable_const (1 : ℝ)

/-- Every normalized continuous Bessel family in finite dimension lifts to a continuous Bessel
family on `SymmetricHilbertTensor 𝕜 H m`. -/
theorem isContinuousBesselFamily_pureSymHilbertTensor_of_isNormalizedFamily
    [FiniteDimensional 𝕜 H] (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ) :
    IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) :=
  isContinuousBesselFamily_pureSymHilbertTensor μ hτ.measurable_inner
    (integrable_norm_pow_two_mul_of_isNormalizedFamily μ hτ hnorm)

section FiniteDimTensorTraces

variable [FiniteDimensional 𝕜 H]

omit [FiniteDimensional 𝕜 H] in
private lemma integral_norm_pureSymHilbertTensor_sq (μ : Measure Ω) (m : ℕ) (τ : Ω → H) :
    ∫ α, ‖pureSymHilbertTensor 𝕜 m (τ α)‖ ^ 2 ∂μ = ∫ α, ‖τ α‖ ^ (2 * m) ∂μ := by
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only
  rw [norm_pureSymHilbertTensor 𝕜 m (τ α), ← pow_mul, mul_comm m 2]

omit [FiniteDimensional 𝕜 H] in
private lemma integral_integral_norm_inner_pureSymHilbertTensor_sq (μ : Measure Ω) (m : ℕ)
    (τ : Ω → H) :
    ∫ α, ∫ β, ‖⟪pureSymHilbertTensor 𝕜 m (τ α),
        pureSymHilbertTensor 𝕜 m (τ β)⟫_𝕜‖ ^ 2 ∂μ ∂μ =
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ := by
  refine integral_congr_ae (ae_of_all _ fun α ↦ integral_congr_ae (ae_of_all _ fun β ↦ ?_))
  dsimp only
  rw [norm_inner_pureSymHilbertTensor 𝕜 m (τ α) (τ β), ← pow_mul, mul_comm m 2]

/-- First trace identity on `SymmetricHilbertTensor 𝕜 H m`:
`tr(S_{τ^⊗m}) = ∫ α, ‖τ α‖ ^ (2 * m) ∂μ` (in `𝕜`). -/
theorem trace_continuousFrameOp_pureSymHilbertTensor (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτm : IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α))) :
    LinearMap.trace 𝕜 (SymmetricHilbertTensor 𝕜 H m)
        (continuousFrameOp 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) hτm).toLinearMap =
      ((∫ α, ‖τ α‖ ^ (2 * m) ∂μ : ℝ) : 𝕜) := by
  rw [trace_continuousFrameOp μ hτm, integral_norm_pureSymHilbertTensor_sq]

/-- Real first trace identity on `SymmetricHilbertTensor 𝕜 H m`:
`RCLike.re (tr(S_{τ^⊗m})) = ∫ α, ‖τ α‖ ^ (2 * m) ∂μ`. -/
theorem re_trace_continuousFrameOp_pureSymHilbertTensor (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτm : IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α))) :
    RCLike.re (LinearMap.trace 𝕜 (SymmetricHilbertTensor 𝕜 H m)
        (continuousFrameOp 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) hτm).toLinearMap) =
      ∫ α, ‖τ α‖ ^ (2 * m) ∂μ := by
  rw [trace_continuousFrameOp_pureSymHilbertTensor μ hτm, RCLike.ofReal_re]

/-- Second trace identity on `SymmetricHilbertTensor 𝕜 H m`:
`tr(S_{τ^⊗m} ^ 2) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ` (in `𝕜`). -/
theorem trace_continuousFrameOp_pureSymHilbertTensor_sq (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτm : IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α))) :
    LinearMap.trace 𝕜 (SymmetricHilbertTensor 𝕜 H m)
        (continuousFrameOp 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) hτm ^ 2).toLinearMap =
      ((∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ : ℝ) : 𝕜) := by
  rw [trace_continuousFrameOp_sq μ hτm, integral_integral_norm_inner_pureSymHilbertTensor_sq]

/-- Real second trace identity on `SymmetricHilbertTensor 𝕜 H m`:
`RCLike.re (tr(S_{τ^⊗m} ^ 2)) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ`. -/
theorem re_trace_continuousFrameOp_pureSymHilbertTensor_sq (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτm : IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α))) :
    RCLike.re (LinearMap.trace 𝕜 (SymmetricHilbertTensor 𝕜 H m)
        (continuousFrameOp 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) hτm ^ 2).toLinearMap) =
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ := by
  rw [trace_continuousFrameOp_pureSymHilbertTensor_sq μ hτm, RCLike.ofReal_re]

/-- Higher-order Gram lower bound on `SymmetricHilbertTensor 𝕜 H m`:
`(∫ α, ‖τ α‖ ^ (2*m) ∂μ) ^ 2 / choose(d + m - 1, m) ≤ ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2*m) ∂μ ∂μ`.
-/
theorem integral_integral_norm_inner_pow_ge (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτm : IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)))
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m) :
    (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ≤
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ := by
  have hd : 0 < Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 H m) := by
    rwa [finrank_symmetricHilbertTensor]
  have hge := integral_integral_norm_inner_sq_ge μ hτm hd
  rwa [finrank_symmetricHilbertTensor, integral_norm_pureSymHilbertTensor_sq,
    integral_integral_norm_inner_pureSymHilbertTensor_sq] at hge

/-- Equality in the higher-order Gram lower bound holds iff `τ^⊗m` is a tight continuous frame on
`SymmetricHilbertTensor 𝕜 H m` with explicit tight bound `(∫ ‖τ α‖ ^ (2*m)) / choose(d + m - 1, m)`.
-/
theorem integral_integral_norm_inner_pow_eq_iff_isTightContinuousFrameWith (μ : Measure Ω) {m : ℕ}
    {τ : Ω → H} (hτm : IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)))
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m)
    (hint : 0 < ∫ α, ‖τ α‖ ^ (2 * m) ∂μ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ =
        (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ↔
      IsTightContinuousFrameWith 𝕜 μ
        ((∫ α, ‖τ α‖ ^ (2 * m) ∂μ) / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ))
        (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) := by
  have hd : 0 < Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 H m) := by
    rwa [finrank_symmetricHilbertTensor]
  have hint' : 0 < ∫ α, ‖pureSymHilbertTensor 𝕜 m (τ α)‖ ^ 2 ∂μ := by
    rwa [integral_norm_pureSymHilbertTensor_sq]
  have heq := integral_integral_norm_inner_sq_eq_iff_isTightContinuousFrameWith μ hτm hd hint'
  rwa [finrank_symmetricHilbertTensor, integral_norm_pureSymHilbertTensor_sq,
    integral_integral_norm_inner_pureSymHilbertTensor_sq] at heq

/-- Equality in the higher-order Gram lower bound holds iff `τ^⊗m` is a tight continuous frame on
`SymmetricHilbertTensor 𝕜 H m`. -/
theorem integral_integral_norm_inner_pow_eq_iff_isTightContinuousFrame (μ : Measure Ω) {m : ℕ}
    {τ : Ω → H} (hτm : IsContinuousBesselFamily 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)))
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m)
    (hint : 0 < ∫ α, ‖τ α‖ ^ (2 * m) ∂μ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ =
        (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ↔
      IsWeaklyMeasurableTightContinuousFrame 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) := by
  have hd : 0 < Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 H m) := by
    rwa [finrank_symmetricHilbertTensor]
  have hint' : 0 < ∫ α, ‖pureSymHilbertTensor 𝕜 m (τ α)‖ ^ 2 ∂μ := by
    rwa [integral_norm_pureSymHilbertTensor_sq]
  have heq := integral_integral_norm_inner_sq_eq_iff_isTightContinuousFrame μ hτm hd hint'
  rwa [finrank_symmetricHilbertTensor, integral_norm_pureSymHilbertTensor_sq,
    integral_integral_norm_inner_pureSymHilbertTensor_sq] at heq

/-- Higher-order Welch / frame-potential lower bound for a normalized continuous Bessel family
`τ : Ω → H`: `μ(Ω) ^ 2 / choose(d + m - 1, m) ≤ ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2*m) ∂μ ∂μ`. -/
theorem integral_integral_norm_inner_pow_ge_of_isNormalizedFamily (μ : Measure Ω) (m : ℕ)
    {τ : Ω → H} (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m) :
    μ.real Set.univ ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ≤
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hτm :=
    isContinuousBesselFamily_pureSymHilbertTensor_of_isNormalizedFamily (m := m) μ hτ hnorm
  have hge := integral_integral_norm_inner_pow_ge μ hτm hpos
  have hint : ∫ _α, ‖τ _α‖ ^ (2 * m) ∂μ = μ.real Set.univ := by
    simp [hnorm.norm_pow_eq_one (2 * m)]
  rwa [hint] at hge

end FiniteDimTensorTraces

end Lifting

end TensorPower

/-! ### Concrete Non-Vacuity Witnesses -/

namespace InnerProductSpace

section Witnesses

attribute [local instance] Measure.Subtype.measureSpace

/-- The continuous frame operator of `circleContinuousFrame` on `([0, 2π], volume)` equals
`π • 1`. -/
theorem continuousFrameOp_circleContinuousFrame :
    continuousFrameOp ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
        circleContinuousFrame
          isWeaklyMeasurableContinuousFrame_circleContinuousFrame.isContinuousBesselFamily =
      Real.pi • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  ((isTightContinuousFrameWith_iff_continuousFrameOp_eq_smul_one _ _ _).mp
    isTightContinuousFrameWith_circleContinuousFrame).2

/-- First trace of the circle continuous frame operator equals `2π`. -/
theorem trace_continuousFrameOp_circleContinuousFrame :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (continuousFrameOp ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
          circleContinuousFrame
          isWeaklyMeasurableContinuousFrame_circleContinuousFrame.isContinuousBesselFamily
        ).toLinearMap =
      2 * Real.pi := by
  rw [continuousFrameOp_circleContinuousFrame,
    ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)))]
  simp only [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, finrank_euclideanSpace_fin]
  norm_num

/-- The canonical Parseval family of `circleContinuousFrame` coincides with
`parsevalCircleContinuousFrame`. -/
theorem canonicalParsevalContinuousFrame_circleContinuousFrame :
    canonicalParsevalContinuousFrame ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
        circleContinuousFrame
          isWeaklyMeasurableContinuousFrame_circleContinuousFrame.isContinuousBesselFamily =
      parsevalCircleContinuousFrame := by
  have hS := continuousFrameOp_circleContinuousFrame
  have hinv :
      (continuousFrameOp ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
          circleContinuousFrame
          isWeaklyMeasurableContinuousFrame_circleContinuousFrame.isContinuousBesselFamily
        ).invSqrt =
        (1 / √Real.pi) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    have hsp : IsStrictlyPositive
        (continuousFrameOp ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
          circleContinuousFrame
          isWeaklyMeasurableContinuousFrame_circleContinuousFrame.isContinuousBesselFamily) :=
      isWeaklyMeasurableContinuousFrame_circleContinuousFrame.isStrictlyPositive_continuousFrameOp
    refine ((ContinuousLinearMap.eq_invSqrt_iff hsp).mpr ⟨?_, ?_⟩).symm
    · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
          simp [real_inner_smul_left, real_inner_smul_right],
        fun x ↦ by
          simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, smul_apply,
            one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
          positivity⟩
    · rw [hS]
      ext x j
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, PiLp.smul_apply,
        smul_eq_mul]
      have hp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hp]
      rw [Real.sq_sqrt Real.pi_pos.le]
  funext α
  rw [canonicalParsevalContinuousFrame_apply, hinv, smul_apply, one_apply_eq_self,
    parsevalCircleContinuousFrame_def]

end Witnesses

end InnerProductSpace
