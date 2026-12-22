/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.TFAE

/-!
# Continuous Bessel Families, Continuous Frames, and Frame Operators

Foundations of continuous Bessel families, continuous Hilbert frames, continuous tight frames, and
continuous Parseval frames indexed by a measure space `(X, μ)` in an inner product or Hilbert
space `H` over `𝕜` (`RCLike 𝕜`), formalized under standard Lean axioms, including Lebesgue-integral
and counting-measure characterizations, completeness (density of linear span), `μ`-null-set
modification invariance, the continuous analysis, synthesis, and frame operators on `Lp 𝕜 2 μ`,
invertibility of the frame operator, five-way frame characterizations, tight/Parseval operator
characterizations, and concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- Predicates, bounds & properties (`PaperLib.InnerProductSpace`):
  `IsMeasurableContinuousBesselWithBound`, `isMeasurableContinuousBesselWithBound_iff`,
  `IsMeasurableContinuousBessel`, `isMeasurableContinuousBessel_iff`,
  `isMeasurableContinuousBessel_iff_exists_pos`, `forall_measurable_inner_left_iff_right`,
  `IsMeasurableContinuousFrameWithBounds`, `isMeasurableContinuousFrameWithBounds_iff`,
  `IsMeasurableContinuousFrame`, `isMeasurableContinuousFrame_iff`,
  `IsMeasurableContinuousTightFrameWithBound`, `isMeasurableContinuousTightFrameWithBound_iff`,
  `IsMeasurableContinuousTightFrame`, `isMeasurableContinuousTightFrame_iff`,
  `IsMeasurableContinuousParsevalFrame`, `isMeasurableContinuousParsevalFrame_iff`,
  `IsMeasurableContinuousFrameWithBounds.eq_zero_of_ae_inner_eq_zero`,
  `IsMeasurableContinuousFrameWithBounds.eq_zero_of_forall_inner_eq_zero`,
  `IsMeasurableContinuousFrameWithBounds.dense_span`, `IsMeasurableContinuousFrame.dense_span`,
  `integral_norm_inner_sq_congr_ae`, `IsMeasurableContinuousBesselWithBound.congr_ae`,
  `isMeasurableContinuousBesselWithBound_congr_ae`, `isMeasurableContinuousBessel_congr_ae`,
  `IsMeasurableContinuousFrameWithBounds.congr_ae`,
  `isMeasurableContinuousFrameWithBounds_congr_ae`,
  `isMeasurableContinuousFrameWithBounds_congr_nullSet`, `isMeasurableContinuousFrame_congr_ae`,
  `isMeasurableContinuousTightFrameWithBound_congr_ae`,
  `isMeasurableContinuousTightFrame_congr_ae`, `isMeasurableContinuousParsevalFrame_congr_ae`.
- Integral & counting-measure bridges (`PaperLib.InnerProductSpace`):
  `isMeasurableContinuousBesselWithBound_iff_lintegral`,
  `isMeasurableContinuousFrameWithBounds_iff_lintegral`,
  `isMeasurableContinuousBesselWithBound_count_iff`, `isMeasurableContinuousBessel_count_iff`,
  `isMeasurableContinuousFrameWithBounds_count_iff`, `isMeasurableContinuousFrame_count_iff`,
  `isMeasurableContinuousTightFrameWithBound_count_iff`,
  `isMeasurableContinuousTightFrame_count_iff`,
  `isMeasurableContinuousParsevalFrame_count_iff`.
- Analysis, synthesis, frame operators & characterizations (`PaperLib.InnerProductSpace`):
  `IsMeasurableContinuousBesselWithBound.memLp`,
  `IsMeasurableContinuousBesselWithBound.analysisCLM`,
  `IsMeasurableContinuousBesselWithBound.coeFn_analysisCLM`,
  `IsMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq`,
  `IsMeasurableContinuousBesselWithBound.norm_analysisCLM_le`,
  `IsMeasurableContinuousBesselWithBound.synthesisCLM`,
  `IsMeasurableContinuousBesselWithBound.inner_synthesisCLM_left`,
  `IsMeasurableContinuousBesselWithBound.adjoint_synthesisCLM`,
  `IsMeasurableContinuousBesselWithBound.norm_synthesisCLM_eq`,
  `IsMeasurableContinuousBesselWithBound.norm_synthesisCLM_le`,
  `IsMeasurableContinuousBesselWithBound.synthesisCLM_eq_integral`,
  `IsMeasurableContinuousBesselWithBound.frameCLM`,
  `IsMeasurableContinuousBesselWithBound.inner_frameCLM_left`,
  `IsMeasurableContinuousBesselWithBound.inner_frameCLM_self`,
  `IsMeasurableContinuousBesselWithBound.re_inner_frameCLM_self`,
  `IsMeasurableContinuousBesselWithBound.isSelfAdjoint_frameCLM`,
  `IsMeasurableContinuousBesselWithBound.isPositive_frameCLM`,
  `IsMeasurableContinuousBesselWithBound.norm_frameCLM_le`,
  `IsMeasurableContinuousBesselWithBound.frameCLM_eq_integral`,
  `IsMeasurableContinuousFrameWithBounds.frameEquiv`,
  `IsMeasurableContinuousFrameWithBounds.coe_frameEquiv`,
  `IsMeasurableContinuousFrameWithBounds.isSelfAdjoint_frameEquiv_symm`,
  `IsMeasurableContinuousFrameWithBounds.isPositive_frameEquiv_symm`,
  `IsMeasurableContinuousFrameWithBounds.norm_frameEquiv_symm_le`,
  `IsMeasurableContinuousFrameWithBounds.re_inner_frameEquiv_symm_bounds`,
  `IsMeasurableContinuousFrameWithBounds.re_inner_frameCLM_self_bounds`,
  `IsMeasurableContinuousFrameWithBounds.isPositive_frameCLM_sub_smul`,
  `IsMeasurableContinuousFrameWithBounds.isPositive_smul_sub_frameCLM`,
  `IsMeasurableContinuousFrameWithBounds.lower_mul_norm_le_norm_frameCLM_apply`,
  `IsMeasurableContinuousFrameWithBounds.antilipschitz_analysisCLM`,
  `IsMeasurableContinuousFrameWithBounds.sqrt_lower_mul_norm_le_norm_analysisCLM_apply`,
  `IsMeasurableContinuousFrameWithBounds.injective_analysisCLM`,
  `IsMeasurableContinuousFrameWithBounds.isClosed_range_analysisCLM`,
  `IsMeasurableContinuousFrameWithBounds.synthesisCLM_comp_analysisCLM_comp_frameEquiv_symm`,
  `IsMeasurableContinuousFrameWithBounds.surjective_synthesisCLM`,
  `IsMeasurableContinuousBesselWithBound.isMeasurableContinuousFrame_tfae`,
  `IsMeasurableContinuousBesselWithBound.isTightFrameWithBound_iff_frameCLM_eq_smul`,
  `IsMeasurableContinuousBesselWithBound.isTightFrame_iff_exists_frameCLM_eq_smul`,
  `IsMeasurableContinuousBesselWithBound.isParsevalFrame_iff_frameCLM_eq_id`,
  `IsMeasurableContinuousBesselWithBound.isParsevalFrame_iff_isometry_analysisCLM`,
  `norm_analysisCLM_of_isMeasurableContinuousParsevalFrame`,
  `frameCLM_eq_id_of_isMeasurableContinuousParsevalFrame`.
- Concrete witnesses (`PaperLib.InnerProductSpace.Examples`): `continuousParsevalUnit`,
  `isMeasurableContinuousParsevalFrame_continuousParsevalUnit`, `rankOneUnit`,
  `isMeasurableContinuousBesselWithBound_rankOneUnit`,
  `not_isMeasurableContinuousFrame_rankOneUnit`, `invSqrtUnit`,
  `not_isMeasurableContinuousBessel_invSqrtUnit`,
  `isMeasurableContinuousTightFrameWithBound_mercedesBenz_count`,
  `not_isMeasurableContinuousBessel_constNat_count`.

## References

- R. J. Duffin and A. C. Schaeffer, *A class of nonharmonic Fourier series*, Trans. Amer. Math.
  Soc. **72** (1952), 341–366, DOI: 10.1090/S0002-9947-1952-0047179-6.
- I. Daubechies, A. Grossmann, and Y. Meyer, *Painless nonorthogonal expansions*, J. Math. Phys.
  **27** (1986), 1271–1283, DOI: 10.1063/1.527388.
- S. T. Ali, J.-P. Antoine, and J.-P. Gazeau, *Continuous frames in Hilbert space*, Ann. Physics
  **222** (1993), 1–37, DOI: 10.1006/aphy.1993.1016.
- J.-P. Gabardo and D. Han, *Frames associated with measurable spaces*, Adv. Comput. Math. **18**
  (2003), 127–147, DOI: 10.1023/A:1021312429186.
- S. T. Ali, J.-P. Antoine, and J.-P. Gazeau, *Coherent States, Wavelets, and Their
  Generalizations*, 2nd ed., Springer, 2014, DOI: 10.1007/978-1-4614-8535-3.
* Nizar El Idrissi, *The topology of finite and infinite-dimensional Stiefel manifolds and the
  relation to Grassmannians*, arXiv:2311.11800 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

/-! ### Continuous Bessel families, continuous frames, tight and Parseval frames -/

section Defs

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X]

variable (𝕜) in
/-- Weak measurability of `x ↦ ⟪u x, v⟫_𝕜` for all `v : H` is equivalent to weak measurability of
`x ↦ ⟪v, u x⟫_𝕜` for all `v : H`. -/
theorem forall_measurable_inner_left_iff_right {u : X → H} :
    (∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) ↔
      ∀ v : H, Measurable fun x ↦ ⟪v, u x⟫_𝕜 :=
  isWeaklyMeasurableInner_iff_inner_left.symm

variable (𝕜) in
/-- A measurable-space indexed family `u : X → H` over `𝕜` is a continuous `B`-Bessel family
with respect to `μ : Measure X` if `u` is weakly measurable (`IsWeaklyMeasurableInner 𝕜 u`) and
satisfies `IsContinuousBesselWithBound 𝕜 μ u B`. -/
@[expose]
def IsMeasurableContinuousBesselWithBound (u : X → H) (μ : Measure X) (B : ℝ) : Prop :=
  IsWeaklyMeasurableInner 𝕜 u ∧ IsContinuousBesselWithBound 𝕜 μ u B

/-- Characterization of `PaperLib.InnerProductSpace.IsMeasurableContinuousBesselWithBound`. -/
theorem isMeasurableContinuousBesselWithBound_iff {u : X → H} {μ : Measure X} {B : ℝ} :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B ↔
      0 ≤ B ∧ (∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧
        ∀ v : H, Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ ∧
          (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2 :=
  ⟨fun ⟨hm, hB, hv⟩ ↦ ⟨hB, isWeaklyMeasurableInner_iff_inner_left.mp hm, hv⟩,
    fun ⟨hB, hm, hv⟩ ↦ ⟨isWeaklyMeasurableInner_iff_inner_left.mpr hm, hB, hv⟩⟩

/-- Nonnegativity of the Bessel bound `B` for a continuous `B`-Bessel family. -/
theorem IsMeasurableContinuousBesselWithBound.nonneg {u : X → H} {μ : Measure X} {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) : 0 ≤ B := hu.2.nonneg

/-- Measurability of `x ↦ ⟪u x, v⟫_𝕜` for a continuous `B`-Bessel family. -/
theorem IsMeasurableContinuousBesselWithBound.measurable {u : X → H} {μ : Measure X} {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v : H) :
    Measurable fun x ↦ ⟪u x, v⟫_𝕜 := isWeaklyMeasurableInner_iff_inner_left.mp hu.1 v

/-- `μ`-integrability of `x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2` for a continuous `B`-Bessel family. -/
theorem IsMeasurableContinuousBesselWithBound.integrable {u : X → H} {μ : Measure X} {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v : H) :
    Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ := hu.2.integrable v

/-- Continuous Bessel upper bound `(∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2`. -/
theorem IsMeasurableContinuousBesselWithBound.integral_le {u : X → H} {μ : Measure X} {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v : H) :
    (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2 := hu.2.integral_le v

/-- Monotonicity of the continuous Bessel bound `B`. -/
theorem IsMeasurableContinuousBesselWithBound.mono {u : X → H} {μ : Measure X} {B B' : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (hBB' : B ≤ B') :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B' :=
  ⟨hu.1, hu.2.mono hBB'⟩

variable (𝕜) in
/-- A family `u : X → H` is a continuous Bessel family with respect to `μ` if it is a
continuous `B`-Bessel family for some `B : ℝ`. -/
@[expose]
def IsMeasurableContinuousBessel (u : X → H) (μ : Measure X) : Prop :=
  ∃ B, IsMeasurableContinuousBesselWithBound 𝕜 u μ B

/-- Characterization of `PaperLib.InnerProductSpace.IsMeasurableContinuousBessel`. -/
theorem isMeasurableContinuousBessel_iff {u : X → H} {μ : Measure X} :
    IsMeasurableContinuousBessel 𝕜 u μ ↔ ∃ B, IsMeasurableContinuousBesselWithBound 𝕜 u μ B := by
  rfl

/-- Existence of a continuous Bessel bound is equivalent to existence of a strictly positive
continuous Bessel bound `B > 0`. -/
theorem isMeasurableContinuousBessel_iff_exists_pos {u : X → H} {μ : Measure X} :
    IsMeasurableContinuousBessel 𝕜 u μ ↔
      ∃ B > 0, IsMeasurableContinuousBesselWithBound 𝕜 u μ B :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hB.mono (le_max_left _ _)⟩, fun ⟨B, _, hB⟩ ↦ ⟨B, hB⟩⟩

/-- Every continuous `B`-Bessel family is a continuous Bessel family. -/
theorem IsMeasurableContinuousBesselWithBound.isMeasurableContinuousBessel {u : X → H}
    {μ : Measure X} {B : ℝ} (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsMeasurableContinuousBessel 𝕜 u μ := ⟨B, hu⟩

/-- Measurability of `x ↦ ⟪u x, v⟫_𝕜` for a continuous Bessel family. -/
theorem IsMeasurableContinuousBessel.measurable {u : X → H} {μ : Measure X}
    (hu : IsMeasurableContinuousBessel 𝕜 u μ) (v : H) : Measurable fun x ↦ ⟪u x, v⟫_𝕜 :=
  let ⟨_, hB⟩ := hu; hB.measurable v

/-- `μ`-integrability of `x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2` for a continuous Bessel family. -/
theorem IsMeasurableContinuousBessel.integrable {u : X → H} {μ : Measure X}
    (hu : IsMeasurableContinuousBessel 𝕜 u μ) (v : H) :
    Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ :=
  let ⟨_, hB⟩ := hu; hB.integrable v

variable (𝕜) in
/-- A family `u : X → H` over `𝕜` is a continuous `(A, B)`-frame with respect to `μ : Measure X`
if `u` is weakly measurable (`IsWeaklyMeasurableInner 𝕜 u`) and satisfies
`IsContinuousFrameWithBounds 𝕜 μ u A B`. -/
@[expose]
def IsMeasurableContinuousFrameWithBounds (u : X → H) (μ : Measure X) (A B : ℝ) : Prop :=
  IsWeaklyMeasurableInner 𝕜 u ∧ IsContinuousFrameWithBounds 𝕜 μ u A B

/-- Characterization of `PaperLib.InnerProductSpace.IsMeasurableContinuousFrameWithBounds`. -/
theorem isMeasurableContinuousFrameWithBounds_iff {u : X → H} {μ : Measure X} {A B : ℝ} :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B ↔
      0 < A ∧ A ≤ B ∧ (∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧
        ∀ v : H, Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ ∧
          A * ‖v‖ ^ 2 ≤ (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ∧
            (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2 :=
  ⟨fun ⟨hm, hA, hAB, hv⟩ ↦ ⟨hA, hAB, isWeaklyMeasurableInner_iff_inner_left.mp hm, hv⟩,
    fun ⟨hA, hAB, hm, hv⟩ ↦ ⟨isWeaklyMeasurableInner_iff_inner_left.mpr hm, hA, hAB, hv⟩⟩

/-- Positivity of the lower continuous frame bound `A`. -/
theorem IsMeasurableContinuousFrameWithBounds.lower_pos {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) : 0 < A := hf.2.lower_pos

/-- Ordering `A ≤ B` between the lower and upper continuous frame bounds. -/
theorem IsMeasurableContinuousFrameWithBounds.le {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) : A ≤ B := hf.2.le

/-- Positivity of the upper continuous frame bound `B`. -/
theorem IsMeasurableContinuousFrameWithBounds.upper_pos {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) : 0 < B := hf.2.upper_pos

/-- Measurability of `x ↦ ⟪u x, v⟫_𝕜` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.measurable {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    Measurable fun x ↦ ⟪u x, v⟫_𝕜 := isWeaklyMeasurableInner_iff_inner_left.mp hf.1 v

/-- `μ`-integrability of `x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.integrable {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ := hf.2.integrable v

/-- Lower continuous frame inequality `A * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsMeasurableContinuousFrameWithBounds.lower_le {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    A * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := hf.2.lower_le v

/-- Upper continuous frame inequality `(∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2`. -/
theorem IsMeasurableContinuousFrameWithBounds.le_upper {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2 := hf.2.le_upper v

/-- Every continuous `(A, B)`-frame is a continuous `B`-Bessel family. -/
theorem IsMeasurableContinuousFrameWithBounds.isMeasurableContinuousBesselWithBound {u : X → H}
    {μ : Measure X} {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B :=
  ⟨hf.1, hf.2.isContinuousBesselWithBound⟩

/-- Every continuous `(A, B)`-frame is a continuous Bessel family. -/
theorem IsMeasurableContinuousFrameWithBounds.isMeasurableContinuousBessel {u : X → H}
    {μ : Measure X} {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsMeasurableContinuousBessel 𝕜 u μ :=
  hf.isMeasurableContinuousBesselWithBound.isMeasurableContinuousBessel

/-- Widening the bounds of a continuous `(A, B)`-frame to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsMeasurableContinuousFrameWithBounds.mono {u : X → H} {μ : Measure X} {A B A' B' : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A' B' :=
  ⟨hf.1, hf.2.mono hA' hAA' hBB'⟩

/-- A continuous frame is `μ`-a.e. total: if `⟪u x, v⟫_𝕜 = 0` for `μ`-a.e. `x`, then `v = 0`. -/
theorem IsMeasurableContinuousFrameWithBounds.eq_zero_of_ae_inner_eq_zero {u : X → H}
    {μ : Measure X} {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) {v : H}
    (hv : ∀ᵐ x ∂μ, ⟪u x, v⟫_𝕜 = 0) : v = 0 :=
  hf.2.eq_zero_of_ae_inner_eq_zero hv

/-- A continuous frame is total: if `⟪u x, v⟫_𝕜 = 0` for all `x`, then `v = 0`. -/
theorem IsMeasurableContinuousFrameWithBounds.eq_zero_of_forall_inner_eq_zero {u : X → H}
    {μ : Measure X} {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) {v : H}
    (hv : ∀ x, ⟪u x, v⟫_𝕜 = 0) : v = 0 :=
  hf.eq_zero_of_ae_inner_eq_zero (Eventually.of_forall hv)

/-- In a complete inner product space, the `𝕜`-linear span of a continuous `(A, B)`-frame is
dense in `H`. -/
theorem IsMeasurableContinuousFrameWithBounds.dense_span [CompleteSpace H] {u : X → H}
    {μ : Measure X} {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    Dense (Submodule.span 𝕜 (Set.range u) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  exact hf.eq_zero_of_forall_inner_eq_zero fun x ↦
    hv (u x) (Submodule.subset_span (Set.mem_range_self x))

variable (𝕜) in
/-- A family `u : X → H` is a continuous frame with respect to `μ` if it is a continuous
`(A, B)`-frame for some `0 < A ≤ B`. -/
@[expose]
def IsMeasurableContinuousFrame (u : X → H) (μ : Measure X) : Prop :=
  ∃ A B, IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B

/-- Characterization of `PaperLib.InnerProductSpace.IsMeasurableContinuousFrame`. -/
theorem isMeasurableContinuousFrame_iff {u : X → H} {μ : Measure X} :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ ∃ A B, IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B :=
  by rfl

/-- Every continuous `(A, B)`-frame is a continuous frame. -/
theorem IsMeasurableContinuousFrameWithBounds.isMeasurableContinuousFrame {u : X → H}
    {μ : Measure X} {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsMeasurableContinuousFrame 𝕜 u μ := ⟨A, B, hf⟩

/-- Every continuous frame is a continuous Bessel family. -/
theorem IsMeasurableContinuousFrame.isMeasurableContinuousBessel {u : X → H} {μ : Measure X}
    (hf : IsMeasurableContinuousFrame 𝕜 u μ) : IsMeasurableContinuousBessel 𝕜 u μ :=
  let ⟨_, _, hAB⟩ := hf; hAB.isMeasurableContinuousBessel

/-- Measurability of `x ↦ ⟪u x, v⟫_𝕜` for a continuous frame. -/
theorem IsMeasurableContinuousFrame.measurable {u : X → H} {μ : Measure X}
    (hf : IsMeasurableContinuousFrame 𝕜 u μ) (v : H) : Measurable fun x ↦ ⟪u x, v⟫_𝕜 :=
  hf.isMeasurableContinuousBessel.measurable v

/-- `μ`-integrability of `x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2` for a continuous frame. -/
theorem IsMeasurableContinuousFrame.integrable {u : X → H} {μ : Measure X}
    (hf : IsMeasurableContinuousFrame 𝕜 u μ) (v : H) :
    Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ :=
  hf.isMeasurableContinuousBessel.integrable v

/-- In a complete inner product space, the `𝕜`-linear span of a continuous frame is dense in
`H`. -/
theorem IsMeasurableContinuousFrame.dense_span [CompleteSpace H] {u : X → H} {μ : Measure X}
    (hf : IsMeasurableContinuousFrame 𝕜 u μ) :
    Dense (Submodule.span 𝕜 (Set.range u) : Set H) :=
  let ⟨_, _, hAB⟩ := hf; hAB.dense_span

variable (𝕜) in
/-- A continuous `A`-tight frame is a continuous `(A, A)`-frame. -/
@[expose]
def IsMeasurableContinuousTightFrameWithBound (u : X → H) (μ : Measure X) (A : ℝ) : Prop :=
  IsMeasurableContinuousFrameWithBounds 𝕜 u μ A A

/-- Characterization of `PaperLib.InnerProductSpace.IsMeasurableContinuousTightFrameWithBound`. -/
theorem isMeasurableContinuousTightFrameWithBound_iff {u : X → H} {μ : Measure X} {A : ℝ} :
    IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A ↔
      IsMeasurableContinuousFrameWithBounds 𝕜 u μ A A := by rfl

/-- Exact energy identity `(∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) = A * ‖v‖ ^ 2` for a continuous
`A`-tight frame. -/
theorem IsMeasurableContinuousTightFrameWithBound.integral_eq {u : X → H} {μ : Measure X} {A : ℝ}
    (hf : IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A) (v : H) :
    (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) = A * ‖v‖ ^ 2 :=
  IsTightContinuousFrameWithBound.integral_eq hf.2 v

/-- Every continuous `A`-tight frame is a continuous frame. -/
theorem IsMeasurableContinuousTightFrameWithBound.isMeasurableContinuousFrame {u : X → H}
    {μ : Measure X} {A : ℝ} (hf : IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A) :
    IsMeasurableContinuousFrame 𝕜 u μ :=
  IsMeasurableContinuousFrameWithBounds.isMeasurableContinuousFrame hf

/-- Every continuous `A`-tight frame is a continuous `A`-Bessel family. -/
theorem IsMeasurableContinuousTightFrameWithBound.isMeasurableContinuousBesselWithBound {u : X → H}
    {μ : Measure X} {A : ℝ} (hf : IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ A :=
  IsMeasurableContinuousFrameWithBounds.isMeasurableContinuousBesselWithBound hf

variable (𝕜) in
/-- A family `u : X → H` is a continuous tight frame if it is a continuous `A`-tight frame for
some `A > 0`. -/
@[expose]
def IsMeasurableContinuousTightFrame (u : X → H) (μ : Measure X) : Prop :=
  ∃ A, IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A

/-- Characterization of `PaperLib.InnerProductSpace.IsMeasurableContinuousTightFrame`. -/
theorem isMeasurableContinuousTightFrame_iff {u : X → H} {μ : Measure X} :
    IsMeasurableContinuousTightFrame 𝕜 u μ ↔
      ∃ A, IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A := by rfl

/-- Every continuous `A`-tight frame is a continuous tight frame. -/
theorem IsMeasurableContinuousTightFrameWithBound.isMeasurableContinuousTightFrame {u : X → H}
    {μ : Measure X} {A : ℝ} (hf : IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A) :
    IsMeasurableContinuousTightFrame 𝕜 u μ := ⟨A, hf⟩

/-- Every continuous tight frame is a continuous frame. -/
theorem IsMeasurableContinuousTightFrame.isMeasurableContinuousFrame {u : X → H} {μ : Measure X}
    (hf : IsMeasurableContinuousTightFrame 𝕜 u μ) : IsMeasurableContinuousFrame 𝕜 u μ :=
  let ⟨_, hA⟩ := hf; hA.isMeasurableContinuousFrame

variable (𝕜) in
/-- A continuous Parseval frame is a continuous `(1, 1)`-frame. -/
@[expose]
def IsMeasurableContinuousParsevalFrame (u : X → H) (μ : Measure X) : Prop :=
  IsMeasurableContinuousFrameWithBounds 𝕜 u μ 1 1

/-- Characterization of `PaperLib.InnerProductSpace.IsMeasurableContinuousParsevalFrame`. -/
theorem isMeasurableContinuousParsevalFrame_iff {u : X → H} {μ : Measure X} :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔
      IsMeasurableContinuousFrameWithBounds 𝕜 u μ 1 1 := by rfl

/-- Exact energy identity `(∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) = ‖v‖ ^ 2` for a continuous
Parseval frame. -/
theorem IsMeasurableContinuousParsevalFrame.integral_eq {u : X → H} {μ : Measure X}
    (hp : IsMeasurableContinuousParsevalFrame 𝕜 u μ) (v : H) :
    (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) = ‖v‖ ^ 2 :=
  IsParsevalContinuousFrame.integral_eq hp.2 v

/-- Every continuous Parseval frame is a continuous `1`-tight frame. -/
theorem IsMeasurableContinuousParsevalFrame.isMeasurableContinuousTightFrameWithBound {u : X → H}
    {μ : Measure X} (hp : IsMeasurableContinuousParsevalFrame 𝕜 u μ) :
    IsMeasurableContinuousTightFrameWithBound 𝕜 u μ 1 := hp

/-- Every continuous Parseval frame is a continuous tight frame. -/
theorem IsMeasurableContinuousParsevalFrame.isMeasurableContinuousTightFrame {u : X → H}
    {μ : Measure X} (hp : IsMeasurableContinuousParsevalFrame 𝕜 u μ) :
    IsMeasurableContinuousTightFrame 𝕜 u μ := ⟨1, hp⟩

/-- Every continuous Parseval frame is a continuous frame. -/
theorem IsMeasurableContinuousParsevalFrame.isMeasurableContinuousFrame {u : X → H}
    {μ : Measure X} (hp : IsMeasurableContinuousParsevalFrame 𝕜 u μ) :
    IsMeasurableContinuousFrame 𝕜 u μ :=
  IsMeasurableContinuousFrameWithBounds.isMeasurableContinuousFrame hp

/-- Every continuous Parseval frame is a continuous `1`-Bessel family. -/
theorem IsMeasurableContinuousParsevalFrame.isMeasurableContinuousBesselWithBound {u : X → H}
    {μ : Measure X} (hp : IsMeasurableContinuousParsevalFrame 𝕜 u μ) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ 1 :=
  IsMeasurableContinuousFrameWithBounds.isMeasurableContinuousBesselWithBound hp

/-- Replacing `u` by a `μ`-a.e. equal family preserves `∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem integral_norm_inner_sq_congr_ae {u u' : X → H} {μ : Measure X} (hae : u =ᵐ[μ] u')
    (v : H) :
    (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) = ∫ x, ‖⟪u' x, v⟫_𝕜‖ ^ 2 ∂μ :=
  integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Modifying a continuous `B`-Bessel family on a `μ`-null set while preserving weak measurability
yields a continuous `B`-Bessel family. -/
theorem IsMeasurableContinuousBesselWithBound.congr_ae {u u' : X → H} {μ : Measure X} {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (hmeas : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousBesselWithBound 𝕜 u' μ B := by
  refine ⟨isWeaklyMeasurableInner_iff_inner_left.mpr hmeas, hu.nonneg, fun v ↦ ?_⟩
  have hfun : (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) =ᵐ[μ] fun x ↦ ‖⟪u' x, v⟫_𝕜‖ ^ 2 :=
    hae.mono fun _ hx ↦ by dsimp only; rw [hx]
  exact ⟨(hu.integrable v).congr hfun, (integral_congr_ae hfun).symm.trans_le (hu.integral_le v)⟩

/-- Equivalence of the continuous `B`-Bessel property for `μ`-a.e. equal weakly measurable
families. -/
theorem isMeasurableContinuousBesselWithBound_congr_ae {u u' : X → H} {μ : Measure X} {B : ℝ}
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B ↔
      IsMeasurableContinuousBesselWithBound 𝕜 u' μ B :=
  ⟨fun h ↦ h.congr_ae hu' hae, fun h ↦ h.congr_ae hu hae.symm⟩

/-- Equivalence of the continuous Bessel property for `μ`-a.e. equal weakly measurable
families. -/
theorem isMeasurableContinuousBessel_congr_ae {u u' : X → H} {μ : Measure X}
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousBessel 𝕜 u μ ↔ IsMeasurableContinuousBessel 𝕜 u' μ :=
  exists_congr fun _ ↦ isMeasurableContinuousBesselWithBound_congr_ae hu hu' hae

/-- Modifying a continuous `(A, B)`-frame on a `μ`-null set while preserving weak measurability
yields a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.congr_ae {u u' : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B)
    (hmeas : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousFrameWithBounds 𝕜 u' μ A B := by
  refine ⟨isWeaklyMeasurableInner_iff_inner_left.mpr hmeas, hf.lower_pos, hf.le, fun v ↦ ?_⟩
  have hfun : (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) =ᵐ[μ] fun x ↦ ‖⟪u' x, v⟫_𝕜‖ ^ 2 :=
    hae.mono fun _ hx ↦ by dsimp only; rw [hx]
  have hint_eq := integral_congr_ae hfun
  exact ⟨(hf.integrable v).congr hfun, hint_eq ▸ hf.lower_le v, hint_eq ▸ hf.le_upper v⟩

/-- Equivalence of the continuous `(A, B)`-frame property for `μ`-a.e. equal weakly measurable
families. -/
theorem isMeasurableContinuousFrameWithBounds_congr_ae {u u' : X → H} {μ : Measure X} {A B : ℝ}
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B ↔
      IsMeasurableContinuousFrameWithBounds 𝕜 u' μ A B :=
  ⟨fun h ↦ h.congr_ae hu' hae, fun h ↦ h.congr_ae hu hae.symm⟩

/-- Equivalence of the continuous `(A, B)`-frame property for weakly measurable families agreeing
outside a `μ`-null set `N`. -/
theorem isMeasurableContinuousFrameWithBounds_congr_nullSet {u u' : X → H} {μ : Measure X}
    {A B : ℝ} {N : Set X} (hN : μ N = 0) (heq : ∀ x ∉ N, u x = u' x)
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B ↔
      IsMeasurableContinuousFrameWithBounds 𝕜 u' μ A B :=
  isMeasurableContinuousFrameWithBounds_congr_ae hu hu'
    (ae_iff.mpr (measure_mono_null (fun x hx ↦ Classical.byContradiction fun hmem ↦
      hx (heq x hmem)) hN))

/-- Equivalence of the continuous frame property for `μ`-a.e. equal weakly measurable families. -/
theorem isMeasurableContinuousFrame_congr_ae {u u' : X → H} {μ : Measure X}
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ IsMeasurableContinuousFrame 𝕜 u' μ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦
    isMeasurableContinuousFrameWithBounds_congr_ae hu hu' hae

/-- Equivalence of the continuous `A`-tight frame property for `μ`-a.e. equal weakly measurable
families. -/
theorem isMeasurableContinuousTightFrameWithBound_congr_ae {u u' : X → H} {μ : Measure X} {A : ℝ}
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A ↔
      IsMeasurableContinuousTightFrameWithBound 𝕜 u' μ A :=
  isMeasurableContinuousFrameWithBounds_congr_ae hu hu' hae

/-- Equivalence of the continuous tight frame property for `μ`-a.e. equal weakly measurable
families. -/
theorem isMeasurableContinuousTightFrame_congr_ae {u u' : X → H} {μ : Measure X}
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousTightFrame 𝕜 u μ ↔ IsMeasurableContinuousTightFrame 𝕜 u' μ :=
  exists_congr fun _ ↦ isMeasurableContinuousTightFrameWithBound_congr_ae hu hu' hae

/-- Equivalence of the continuous Parseval frame property for `μ`-a.e. equal weakly measurable
families. -/
theorem isMeasurableContinuousParsevalFrame_congr_ae {u u' : X → H} {μ : Measure X}
    (hu : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hu' : ∀ v : H, Measurable fun x ↦ ⟪u' x, v⟫_𝕜) (hae : u =ᵐ[μ] u') :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔ IsMeasurableContinuousParsevalFrame 𝕜 u' μ :=
  isMeasurableContinuousFrameWithBounds_congr_ae hu hu' hae

end Defs

/-! ### Lebesgue-integral (`∫⁻`) and counting-measure characterizations -/

section LIntegralAndCount

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X]

private lemma measurable_rclike_stronglyMeasurable {f : X → 𝕜} (hf : Measurable f) :
    StronglyMeasurable f := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact hf.stronglyMeasurable

private lemma ofReal_sq_norm_eq_enorm_sq (z : 𝕜) :
    ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

private lemma integrable_sq_norm_and_le_iff_lintegral {u : X → H} {μ : Measure X} {B : ℝ}
    (hB : 0 ≤ B) (hmeas : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) (v : H) :
    (Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ ∧ (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2) ↔
      ∫⁻ x, ‖⟪u x, v⟫_𝕜‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (B * ‖v‖ ^ 2) := by
  refine ⟨fun ⟨hint, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp_rw [ofReal_sq_norm_eq_enorm_sq] at heq
    exact heq ▸ ENNReal.ofReal_le_ofReal hle
  · have hlt : ∫⁻ x, ‖⟪u x, v⟫_𝕜‖ₑ ^ 2 ∂μ < ∞ := hle.trans_lt ENNReal.ofReal_lt_top
    have haesm : AEStronglyMeasurable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ :=
      ((measurable_rclike_stronglyMeasurable (hmeas v)).norm.pow 2).aestronglyMeasurable
    have hfin : HasFiniteIntegral (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ := by
      rw [hasFiniteIntegral_iff_eNorm]
      simpa [eNorm_pow, ← ofReal_norm] using hlt
    have hint : Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ := ⟨haesm, hfin⟩
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp_rw [ofReal_sq_norm_eq_enorm_sq] at heq
    rw [← heq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (sq_nonneg ‖v‖))] at hle
    exact ⟨hint, hle⟩

/-- Extended-nonnegative Lebesgue integral (`∫⁻`) characterization of continuous `B`-Bessel
families. -/
theorem isMeasurableContinuousBesselWithBound_iff_lintegral {u : X → H} {μ : Measure X} {B : ℝ} :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B ↔
      0 ≤ B ∧ (∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧
        ∀ v : H, ∫⁻ x, ‖⟪u x, v⟫_𝕜‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (B * ‖v‖ ^ 2) := by
  rw [isMeasurableContinuousBesselWithBound_iff]
  refine and_congr_right fun hB ↦ and_congr_right fun hmeas ↦ forall_congr' fun v ↦ ?_
  exact integrable_sq_norm_and_le_iff_lintegral hB hmeas v

/-- Extended-nonnegative Lebesgue integral (`∫⁻`) characterization of continuous `(A, B)`-frames. -/
theorem isMeasurableContinuousFrameWithBounds_iff_lintegral {u : X → H} {μ : Measure X} {A B : ℝ} :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B ↔
      0 < A ∧ A ≤ B ∧ (∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧
        ∀ v : H, ENNReal.ofReal (A * ‖v‖ ^ 2) ≤ ∫⁻ x, ‖⟪u x, v⟫_𝕜‖ₑ ^ 2 ∂μ ∧
          ∫⁻ x, ‖⟪u x, v⟫_𝕜‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (B * ‖v‖ ^ 2) := by
  rw [isMeasurableContinuousFrameWithBounds_iff]
  refine and_congr_right fun hA ↦ and_congr_right fun hAB ↦
    and_congr_right fun hmeas ↦ forall_congr' fun v ↦ ?_
  have hB : 0 ≤ B := (hA.trans_le hAB).le
  have hup := integrable_sq_norm_and_le_iff_lintegral (μ := μ) hB hmeas v
  refine ⟨fun ⟨hint, hlow, hle⟩ ↦ ?_, fun ⟨hlow, hle⟩ ↦ ?_⟩
  · have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp_rw [ofReal_sq_norm_eq_enorm_sq] at heq
    exact ⟨heq ▸ ENNReal.ofReal_le_ofReal hlow, (hup.mp ⟨hint, hle⟩)⟩
  · obtain ⟨hint, hle'⟩ := hup.mpr hle
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp_rw [ofReal_sq_norm_eq_enorm_sq] at heq
    rw [← heq, ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at hlow
    exact ⟨hint, hlow, hle'⟩

section Count

variable [MeasurableSingletonClass X]

private lemma measurable_inner_of_summable_sq_norm {u : X → H} {v : H}
    (hsum : Summable fun x : X ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) :
    Measurable fun x ↦ ⟪u x, v⟫_𝕜 := by
  refine measurable_zero.measurable_of_countable_ne ?_
  have hsupp : {x : X | ‖⟪u x, v⟫_𝕜‖ ^ 2 ≠ 0}.Countable := hsum.countable_support
  refine hsupp.mono fun x hx ↦ ?_
  simpa [ne_comm, sq_eq_zero_iff, norm_eq_zero] using hx

private lemma integral_sq_norm_count_eq_tsum {u : X → H} {v : H}
    (hsum : Summable fun x : X ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) :
    (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂Measure.count) = ∑' x, ‖⟪u x, v⟫_𝕜‖ ^ 2 := by
  have hint : Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) Measure.count :=
    integrable_count_iff.mpr (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsum)
  have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum] at heq
  have hto := congrArg ENNReal.toReal heq
  simpa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] using hto

/-- Counting-measure bridge: a family `u : X → H` is a continuous `B`-Bessel family with respect
to `Measure.count` iff it is a discrete `B`-Bessel family `IsBesselFamily 𝕜 u B`. -/
theorem isMeasurableContinuousBesselWithBound_count_iff {u : X → H} {B : ℝ} :
    IsMeasurableContinuousBesselWithBound 𝕜 u Measure.count B ↔ IsBesselFamily 𝕜 u B := by
  rw [isMeasurableContinuousBesselWithBound_iff, isBesselFamily_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, hv⟩ v ↦ ?_, fun hv ↦ ?_⟩
  · have hsum : Summable fun x : X ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2 := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using integrable_count_iff.mp (hv v).1
    exact ⟨hsum, (integral_sq_norm_count_eq_tsum hsum) ▸ (hv v).2⟩
  · refine ⟨fun v ↦ measurable_inner_of_summable_sq_norm (hv v).1, fun v ↦ ?_⟩
    refine ⟨integrable_count_iff.mpr (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using (hv v).1),
      (integral_sq_norm_count_eq_tsum (hv v).1).symm ▸ (hv v).2⟩

/-- Counting-measure bridge for `IsMeasurableContinuousBessel`. -/
theorem isMeasurableContinuousBessel_count_iff {u : X → H} :
    IsMeasurableContinuousBessel 𝕜 u Measure.count ↔ ∃ B, IsBesselFamily 𝕜 u B := by
  simp only [isMeasurableContinuousBessel_iff, isMeasurableContinuousBesselWithBound_count_iff]
/-- Counting-measure bridge: a family `u : X → H` is a continuous `(A, B)`-frame with respect to
`Measure.count` iff it is a discrete `(A, B)`-Hilbert frame `IsHilbertFrame 𝕜 u A B`. -/
theorem isMeasurableContinuousFrameWithBounds_count_iff {u : X → H} {A B : ℝ} :
    IsMeasurableContinuousFrameWithBounds 𝕜 u Measure.count A B ↔ IsHilbertFrame 𝕜 u A B := by
  rw [isMeasurableContinuousFrameWithBounds_iff, isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨_, hv⟩ v ↦ ?_, fun hv ↦ ?_⟩
  · have hsum : Summable fun x : X ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2 := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using integrable_count_iff.mp (hv v).1
    have heq := integral_sq_norm_count_eq_tsum hsum
    exact ⟨hsum, heq ▸ (hv v).2.1, heq ▸ (hv v).2.2⟩
  · refine ⟨fun v ↦ measurable_inner_of_summable_sq_norm (hv v).1, fun v ↦ ?_⟩
    have heq := integral_sq_norm_count_eq_tsum (hv v).1
    exact ⟨integrable_count_iff.mpr (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using (hv v).1),
      heq.symm ▸ (hv v).2.1, heq.symm ▸ (hv v).2.2⟩
/-- Counting-measure bridge for `IsMeasurableContinuousFrame`. -/
theorem isMeasurableContinuousFrame_count_iff {u : X → H} :
    IsMeasurableContinuousFrame 𝕜 u Measure.count ↔ ∃ A B, IsHilbertFrame 𝕜 u A B := by
  simp only [isMeasurableContinuousFrame_iff, isMeasurableContinuousFrameWithBounds_count_iff]
/-- Counting-measure bridge for `IsMeasurableContinuousTightFrameWithBound`. -/
theorem isMeasurableContinuousTightFrameWithBound_count_iff {u : X → H} {A : ℝ} :
    IsMeasurableContinuousTightFrameWithBound 𝕜 u Measure.count A ↔ IsTightFrame 𝕜 u A := by
  simp only [isMeasurableContinuousTightFrameWithBound_iff, isTightFrame_iff,
    isMeasurableContinuousFrameWithBounds_count_iff]
/-- Counting-measure bridge for `IsMeasurableContinuousTightFrame`. -/
theorem isMeasurableContinuousTightFrame_count_iff {u : X → H} :
    IsMeasurableContinuousTightFrame 𝕜 u Measure.count ↔ ∃ A, IsTightFrame 𝕜 u A := by
  simp only [isMeasurableContinuousTightFrame_iff,
    isMeasurableContinuousTightFrameWithBound_count_iff]
/-- Counting-measure bridge for `IsMeasurableContinuousParsevalFrame`. -/
theorem isMeasurableContinuousParsevalFrame_count_iff {u : X → H} :
    IsMeasurableContinuousParsevalFrame 𝕜 u Measure.count ↔ IsParsevalFrame 𝕜 u := by
  simp only [isMeasurableContinuousParsevalFrame_iff, isParsevalFrame_iff,
    isMeasurableContinuousFrameWithBounds_count_iff]

end Count

end LIntegralAndCount

/-! ### Continuous analysis, synthesis, and frame operators -/

section AnalysisOperator

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] {u : X → H} {μ : Measure X} {B : ℝ}

/-- For a continuous `B`-Bessel family `u`, `x ↦ ⟪u x, v⟫_𝕜` belongs to `L²(μ)` (`MemLp · 2 μ`). -/
theorem IsMeasurableContinuousBesselWithBound.memLp (hu : IsMeasurableContinuousBesselWithBound 𝕜 u
    μ B) (v : H) :
    MemLp (fun x ↦ ⟪u x, v⟫_𝕜) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    (measurable_rclike_stronglyMeasurable (hu.measurable v)).aestronglyMeasurable).mpr
    (hu.integrable v)

private lemma norm_toLp_inner_sq (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v : H) :
    ‖(hu.memLp v).toLp (fun x ↦ ⟪u x, v⟫_𝕜)‖ ^ 2 = ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := by
  let f : Lp 𝕜 2 μ := (hu.memLp v).toLp (fun x ↦ ⟪u x, v⟫_𝕜)
  have hinner : ⟪f, f⟫_𝕜 = ((∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪f x, f x⟫_𝕜) =ᵐ[μ] fun x ↦ ((‖⟪u x, v⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      filter_upwards [(hu.memLp v).coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    rw [integral_congr_ae hae, integral_ofReal]
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hinner, RCLike.ofReal_re]

private def IsMeasurableContinuousBesselWithBound.analysisLinearMap
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) : H →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun v := (hu.memLp v).toLp (fun x ↦ ⟪u x, v⟫_𝕜)
  map_add' v w := by
    refine Lp.ext ?_
    filter_upwards [(hu.memLp (v + w)).coeFn_toLp,
      Lp.coeFn_add ((hu.memLp v).toLp _) ((hu.memLp w).toLp _),
      (hu.memLp v).coeFn_toLp, (hu.memLp w).coeFn_toLp] with x hx hadd h1 h2
    rw [hx, hadd, Pi.add_apply, h1, h2, inner_add_right]
  map_smul' c v := by
    refine Lp.ext ?_
    filter_upwards [(hu.memLp (c • v)).coeFn_toLp,
      Lp.coeFn_smul c ((hu.memLp v).toLp _), (hu.memLp v).coeFn_toLp] with x hx hsmul h1
    rw [RingHom.id_apply, hx, hsmul, Pi.smul_apply, h1, smul_eq_mul, inner_smul_right]

/-- Bounded linear continuous analysis operator `T_u : H →L[𝕜] Lp 𝕜 2 μ` of a continuous
`B`-Bessel family `u`. -/
def IsMeasurableContinuousBesselWithBound.analysisCLM (hu : IsMeasurableContinuousBesselWithBound 𝕜
    u μ B) :
    H →L[𝕜] Lp 𝕜 2 μ :=
  hu.analysisLinearMap.mkContinuous (√B) fun v ↦ by
    have hsq : ‖hu.analysisLinearMap v‖ ^ 2 ≤ (√B * ‖v‖) ^ 2 := by
      change ‖(hu.memLp v).toLp (fun x ↦ ⟪u x, v⟫_𝕜)‖ ^ 2 ≤ _
      rw [norm_toLp_inner_sq hu v, mul_pow, Real.sq_sqrt hu.nonneg]
      exact hu.integral_le v
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg v))).mp hsq
/-- Almost-everywhere evaluation `⇑(hu.analysisCLM v) =ᵐ[μ] fun x ↦ ⟪u x, v⟫_𝕜`. -/
theorem IsMeasurableContinuousBesselWithBound.coeFn_analysisCLM (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (v : H) : ⇑(hu.analysisCLM v) =ᵐ[μ] fun x ↦ ⟪u x, v⟫_𝕜 := (hu.memLp v).coeFn_toLp
/-- Squared `L²` norm identity `‖hu.analysisCLM v‖ ^ 2 = ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v : H) :
    ‖hu.analysisCLM v‖ ^ 2 = ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := norm_toLp_inner_sq hu v
/-- Operator norm bound `‖hu.analysisCLM‖ ≤ √B`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_analysisCLM_le (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    ‖hu.analysisCLM‖ ≤ √B := LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

end AnalysisOperator

section CoerciveAdjointHelper

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private def coerciveGramEquiv (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) : E ≃L[𝕜] E := by
  have hu : IsUnit (T.adjoint.comp T) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (T.adjoint.comp T)
      (c := ⟨A, hA.le⟩) (by exact_mod_cast hA) fun x ↦ by
      calc ‖x‖ ^ 2 * (⟨A, hA.le⟩ : ℝ≥0) = A * ‖x‖ ^ 2 := by simp [mul_comm]
        _ ≤ ‖T x‖ ^ 2 := hlow x
        _ = RCLike.re ⟪(T.adjoint.comp T) x, x⟫_𝕜 := T.apply_norm_sq_eq_inner_adjoint_left x
        _ ≤ ‖⟪(T.adjoint.comp T) x, x⟫_𝕜‖ := RCLike.re_le_norm _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective (T.adjoint.comp T)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

private theorem isSelfAdjoint_coerciveGramEquiv_symm (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    IsSelfAdjoint ((coerciveGramEquiv T hA hlow).symm : E →L[𝕜] E) := by
  let e := coerciveGramEquiv T hA hlow
  have hS := (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  have hx : (T.adjoint.comp T) (e.symm x) = x := e.apply_symm_apply x
  have hy : (T.adjoint.comp T) (e.symm y) = y := e.apply_symm_apply y
  calc ⟪e.symm x, y⟫_𝕜 = ⟪e.symm x, (T.adjoint.comp T) (e.symm y)⟫_𝕜 := by rw [hy]
    _ = ⟪(T.adjoint.comp T) (e.symm x), e.symm y⟫_𝕜 := (hS.isSymmetric _ _).symm
    _ = ⟪x, e.symm y⟫_𝕜 := by rw [hx]

private theorem norm_coerciveGramEquiv_symm_le (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    ‖((coerciveGramEquiv T hA hlow).symm : E →L[𝕜] E)‖ ≤ A⁻¹ := by
  let e := coerciveGramEquiv T hA hlow
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hA.le) fun x ↦ ?_
  change ‖e.symm x‖ ≤ A⁻¹ * ‖x‖; set y := e.symm x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hA.le) (norm_nonneg x)
  have hxy : (T.adjoint.comp T) y = x := e.apply_symm_apply x
  have h1 : A * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    calc A * ‖y‖ * ‖y‖ = A * ‖y‖ ^ 2 := by ring
      _ ≤ ‖T y‖ ^ 2 := hlow y
      _ = RCLike.re ⟪x, y⟫_𝕜 := by rw [T.apply_norm_sq_eq_inner_adjoint_left, hxy]
      _ ≤ ‖x‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  exact (le_inv_mul_iff₀ hA).mpr (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hy))

private theorem re_inner_coerciveGramEquiv_symm_bounds (T : E →L[𝕜] F) {A B : ℝ} (hA : 0 < A)
    (hAB : A ≤ B) (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) (hT : ‖T‖ ≤ √B) (x : E) :
    B⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪(coerciveGramEquiv T hA hlow).symm x, x⟫_𝕜 ∧
      RCLike.re ⟪(coerciveGramEquiv T hA hlow).symm x, x⟫_𝕜 ≤ A⁻¹ * ‖x‖ ^ 2 := by
  let e := coerciveGramEquiv T hA hlow; have hB : 0 < B := hA.trans_le hAB; refine ⟨?_, ?_⟩
  · set y := e.symm x; have hxy : (T.adjoint.comp T) y = x := e.apply_symm_apply x
    have hnorm : ‖x‖ ≤ √B * ‖T y‖ := by
      calc ‖x‖ = ‖T.adjoint (T y)‖ := by rw [← ContinuousLinearMap.comp_apply, hxy]
        _ ≤ ‖T‖ * ‖T y‖ := by simpa [LinearIsometryEquiv.norm_map] using T.adjoint.le_opNorm (T y)
        _ ≤ √B * ‖T y‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    have hsq : ‖x‖ ^ 2 ≤ B * RCLike.re ⟪e.symm x, x⟫_𝕜 := by
      calc ‖x‖ ^ 2 ≤ (√B * ‖T y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
        _ = B * ‖T y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]
        _ = B * RCLike.re ⟪y, x⟫_𝕜 := by
          rw [T.apply_norm_sq_eq_inner_adjoint_left, hxy, inner_re_symm]
    exact (inv_mul_le_iff₀ hB).mpr hsq
  · calc RCLike.re ⟪e.symm x, x⟫_𝕜 ≤ ‖(e.symm : E →L[𝕜] E) x‖ * ‖x‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (‖(e.symm : E →L[𝕜] E)‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((e.symm : E →L[𝕜] E).le_opNorm x) (norm_nonneg x)
      _ ≤ (A⁻¹ * ‖x‖) * ‖x‖ := by gcongr; exact norm_coerciveGramEquiv_symm_le T hA hlow
      _ = A⁻¹ * ‖x‖ ^ 2 := by ring

end CoerciveAdjointHelper

section SynthesisAndFrameOperator

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [MeasurableSpace X] {u : X → H} {μ : Measure X} {B : ℝ}

/-- Bounded linear continuous synthesis operator `T_u^* : Lp 𝕜 2 μ →L[𝕜] H` of a continuous
`B`-Bessel family `u`. -/
def IsMeasurableContinuousBesselWithBound.synthesisCLM (hu : IsMeasurableContinuousBesselWithBound 𝕜
    u μ B) :
    Lp 𝕜 2 μ →L[𝕜] H :=
  hu.analysisCLM.adjoint
/-- Definitional equation for `IsMeasurableContinuousBesselWithBound.synthesisCLM`. -/
theorem IsMeasurableContinuousBesselWithBound.synthesisCLM_def (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    hu.synthesisCLM = hu.analysisCLM.adjoint := by rfl
/-- Adjointness relation `⟪hu.synthesisCLM g, v⟫_𝕜 = ⟪g, hu.analysisCLM v⟫_𝕜`. -/
theorem IsMeasurableContinuousBesselWithBound.inner_synthesisCLM_left
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (g : Lp 𝕜 2 μ) (v : H) :
    ⟪hu.synthesisCLM g, v⟫_𝕜 = ⟪g, hu.analysisCLM v⟫_𝕜 :=
  hu.analysisCLM.adjoint_inner_left v g
/-- The adjoint of `hu.synthesisCLM` is `hu.analysisCLM`. -/
@[simp] theorem IsMeasurableContinuousBesselWithBound.adjoint_synthesisCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) : hu.synthesisCLM.adjoint = hu.analysisCLM
    :=
  hu.analysisCLM.adjoint_adjoint
/-- Exact operator norm equality `‖hu.synthesisCLM‖ = ‖hu.analysisCLM‖`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_synthesisCLM_eq
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    ‖hu.synthesisCLM‖ = ‖hu.analysisCLM‖ := by
  rw [hu.synthesisCLM_def, LinearIsometryEquiv.norm_map]
/-- Operator norm bound `‖hu.synthesisCLM‖ ≤ √B`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_synthesisCLM_le
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) : ‖hu.synthesisCLM‖ ≤ √B := by
  rw [hu.norm_synthesisCLM_eq]; exact hu.norm_analysisCLM_le
/-- Bochner integral representation `hu.synthesisCLM g = ∫ x, g x • u x ∂μ` whenever
`x ↦ g x • u x` is `μ`-integrable. -/
theorem IsMeasurableContinuousBesselWithBound.synthesisCLM_eq_integral [NormedSpace ℝ H]
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (g : Lp 𝕜 2 μ)
    (hg : Integrable (fun x ↦ g x • u x) μ) :
    hu.synthesisCLM g = ∫ x, g x • u x ∂μ := by
  refine ext_inner_right 𝕜 fun v ↦ ?_
  rw [hu.inner_synthesisCLM_left, L2.inner_def]
  have hae : (fun x ↦ ⟪g x, (hu.analysisCLM v) x⟫_𝕜) =ᵐ[μ] fun x ↦ ⟪g x • u x, v⟫_𝕜 := by
    filter_upwards [hu.coeFn_analysisCLM v] with x hx
    rw [hx, RCLike.inner_apply', inner_smul_left]
  rw [integral_congr_ae hae]
  have hconj : ∫ x, ⟪g x • u x, v⟫_𝕜 ∂μ = conj (∫ x, ⟪v, g x • u x⟫_𝕜 ∂μ) := by
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (inner_conj_symm _ _).symm)
  rw [hconj, integral_inner hg v, inner_conj_symm]

/-- Bounded linear continuous frame operator `S_u := T_u^* ∘ T_u : H →L[𝕜] H` of a continuous
`B`-Bessel family `u`. -/
def IsMeasurableContinuousBesselWithBound.frameCLM (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ
    B) : H →L[𝕜] H :=
  hu.synthesisCLM.comp hu.analysisCLM
/-- Definitional equation for `IsMeasurableContinuousBesselWithBound.frameCLM`. -/
theorem IsMeasurableContinuousBesselWithBound.frameCLM_def (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    hu.frameCLM = hu.synthesisCLM.comp hu.analysisCLM := by rfl
/-- Pointwise evaluation `hu.frameCLM v = hu.synthesisCLM (hu.analysisCLM v)`. -/
theorem IsMeasurableContinuousBesselWithBound.frameCLM_apply (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (v : H) : hu.frameCLM v = hu.synthesisCLM (hu.analysisCLM v) := by rfl
/-- Sesquilinear form identity `⟪hu.frameCLM v, w⟫_𝕜 = ⟪hu.analysisCLM v, hu.analysisCLM w⟫_𝕜`. -/
theorem IsMeasurableContinuousBesselWithBound.inner_frameCLM_left
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v w : H) :
    ⟪hu.frameCLM v, w⟫_𝕜 = ⟪hu.analysisCLM v, hu.analysisCLM w⟫_𝕜 :=
  hu.inner_synthesisCLM_left (hu.analysisCLM v) w
/-- Scalar quadratic form identity `⟪hu.frameCLM v, v⟫_𝕜 = ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsMeasurableContinuousBesselWithBound.inner_frameCLM_self (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (v : H) : ⟪hu.frameCLM v, v⟫_𝕜 = ((∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  rw [hu.inner_frameCLM_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    hu.norm_analysisCLM_apply_sq]
/-- Real quadratic form identity `RCLike.re ⟪hu.frameCLM v, v⟫_𝕜 = ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsMeasurableContinuousBesselWithBound.re_inner_frameCLM_self
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v : H) :
    RCLike.re ⟪hu.frameCLM v, v⟫_𝕜 = ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := by
  rw [hu.inner_frameCLM_self, RCLike.ofReal_re]
/-- Self-adjointness of `hu.frameCLM`. -/
theorem IsMeasurableContinuousBesselWithBound.isSelfAdjoint_frameCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) : IsSelfAdjoint hu.frameCLM :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self hu.analysisCLM).isSelfAdjoint
/-- Positivity of `hu.frameCLM`. -/
theorem IsMeasurableContinuousBesselWithBound.isPositive_frameCLM (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    ContinuousLinearMap.IsPositive hu.frameCLM :=
  ContinuousLinearMap.isPositive_adjoint_comp_self hu.analysisCLM
/-- Operator norm bound `‖hu.frameCLM‖ ≤ B`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_frameCLM_le (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    ‖hu.frameCLM‖ ≤ B := by
  rw [hu.frameCLM_def, hu.synthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self]
  exact (mul_le_mul hu.norm_analysisCLM_le hu.norm_analysisCLM_le
    (norm_nonneg _) (Real.sqrt_nonneg B)).trans_eq (Real.mul_self_sqrt hu.nonneg)
/-- Bochner integral representation `hu.frameCLM v = ∫ x, ⟪u x, v⟫_𝕜 • u x ∂μ` whenever
`x ↦ ⟪u x, v⟫_𝕜 • u x` is `μ`-integrable. -/
theorem IsMeasurableContinuousBesselWithBound.frameCLM_eq_integral [NormedSpace ℝ H]
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (v : H)
    (hv : Integrable (fun x ↦ ⟪u x, v⟫_𝕜 • u x) μ) :
    hu.frameCLM v = ∫ x, ⟪u x, v⟫_𝕜 • u x ∂μ := by
  have hae : (fun x ↦ (hu.analysisCLM v) x • u x) =ᵐ[μ] fun x ↦ ⟪u x, v⟫_𝕜 • u x :=
    (hu.coeFn_analysisCLM v).mono fun x hx ↦ by dsimp only; rw [hx]
  have hint : Integrable (fun x ↦ (hu.analysisCLM v) x • u x) μ :=
    (integrable_congr hae).mpr hv
  rw [hu.frameCLM_apply, hu.synthesisCLM_eq_integral (hu.analysisCLM v) hint]
  exact integral_congr_ae hae

end SynthesisAndFrameOperator

/-! ### Frame operator isomorphism, coercivity, characterizations, and Parseval identities -/

section FrameEquivAndParseval

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] {u : X → H} {μ : Measure X} {A B : ℝ}

/-- Lower bound makes the analysis operator `hf.isMeasurableContinuousBesselWithBound.analysisCLM`
antilipschitz with constant `(√A)⁻¹`. -/
theorem IsMeasurableContinuousFrameWithBounds.antilipschitz_analysisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    AntilipschitzWith (⟨√A, Real.sqrt_nonneg A⟩ : ℝ≥0)⁻¹
      hf.isMeasurableContinuousBesselWithBound.analysisCLM := by
  let cA : ℝ≥0 := ⟨√A, Real.sqrt_nonneg A⟩
  refine hf.isMeasurableContinuousBesselWithBound.analysisCLM.antilipschitz_of_bound (K := cA⁻¹) fun
    v ↦ ?_
  rw [NNReal.coe_inv]
  refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hf.lower_pos)).mpr ?_
  rw [← Real.sqrt_sq (norm_nonneg (hf.isMeasurableContinuousBesselWithBound.analysisCLM v)),
    ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hf.lower_pos.le,
    hf.isMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq]
  exact Real.sqrt_le_sqrt (hf.lower_le v)

/-- Bounded-below norm inequality `√A * ‖v‖ ≤ ‖T_u v‖` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.sqrt_lower_mul_norm_le_norm_analysisCLM_apply
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    √A * ‖v‖ ≤ ‖hf.isMeasurableContinuousBesselWithBound.analysisCLM v‖ := by
  have hsq : (√A * ‖v‖) ^ 2 ≤
      ‖hf.isMeasurableContinuousBesselWithBound.analysisCLM v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf.lower_pos.le,
      hf.isMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq]
    exact hf.lower_le v
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- The analysis operator of a continuous `(A, B)`-frame is injective. -/
theorem IsMeasurableContinuousFrameWithBounds.injective_analysisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    Function.Injective hf.isMeasurableContinuousBesselWithBound.analysisCLM :=
  hf.antilipschitz_analysisCLM.injective

/-- For a continuous Parseval frame, the analysis operator is isometric:
`‖hp.isMeasurableContinuousBesselWithBound.analysisCLM v‖ = ‖v‖`. -/
theorem norm_analysisCLM_of_isMeasurableContinuousParsevalFrame
    (hp : IsMeasurableContinuousParsevalFrame 𝕜 u μ) (v : H) :
    ‖hp.isMeasurableContinuousBesselWithBound.analysisCLM v‖ = ‖v‖ := by
  have hsq : ‖hp.isMeasurableContinuousBesselWithBound.analysisCLM v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hp.isMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq, hp.integral_eq v]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A continuous `B`-Bessel family `u` is a continuous Parseval frame if and only if its analysis
operator `hu.analysisCLM` is a linear isometry. -/
theorem IsMeasurableContinuousBesselWithBound.isParsevalFrame_iff_isometry_analysisCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔ Isometry hu.analysisCLM := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  refine ⟨fun hp v ↦ ?_, fun hiso ↦ ?_⟩
  · have hsq : ‖hu.analysisCLM v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hu.norm_analysisCLM_apply_sq, hp.integral_eq v]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [isMeasurableContinuousParsevalFrame_iff, isMeasurableContinuousFrameWithBounds_iff]
    refine ⟨zero_lt_one, le_rfl, hu.measurable, fun v ↦ ⟨hu.integrable v, ?_, ?_⟩⟩
    · rw [← hu.norm_analysisCLM_apply_sq, hiso v, one_mul]
    · rw [← hu.norm_analysisCLM_apply_sq, hiso v, one_mul]

variable [CompleteSpace H]

/-- Quadratic bounds `A * ‖v‖ ^ 2 ≤ RCLike.re ⟪S_u v, v⟫_𝕜 ≤ B * ‖v‖ ^ 2` for a continuous
`(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.re_inner_frameCLM_self_bounds
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    A * ‖v‖ ^ 2 ≤ RCLike.re ⟪hf.isMeasurableContinuousBesselWithBound.frameCLM v, v⟫_𝕜 ∧
      RCLike.re ⟪hf.isMeasurableContinuousBesselWithBound.frameCLM v, v⟫_𝕜 ≤ B * ‖v‖ ^ 2 := by
  rw [hf.isMeasurableContinuousBesselWithBound.re_inner_frameCLM_self]
  exact ⟨hf.lower_le v, hf.le_upper v⟩

/-- Operator positivity `0 ≤ S_u - A • id` expressing `A • id ≤ S_u` for a continuous
`(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.isPositive_frameCLM_sub_smul
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    ContinuousLinearMap.IsPositive
      (hf.isMeasurableContinuousBesselWithBound.frameCLM -
        (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
  have hsym : IsSelfAdjoint
      (hf.isMeasurableContinuousBesselWithBound.frameCLM -
        (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    refine (hf.isMeasurableContinuousBesselWithBound.isSelfAdjoint_frameCLM).isSymmetric.sub
      fun x y ↦ ?_
    simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsym, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, map_sub, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, sub_nonneg]
  exact (hf.re_inner_frameCLM_self_bounds v).1

/-- Operator positivity `0 ≤ B • id - S_u` expressing `S_u ≤ B • id` for a continuous
`(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.isPositive_smul_sub_frameCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    ContinuousLinearMap.IsPositive
      ((B : 𝕜) • ContinuousLinearMap.id 𝕜 H -
        hf.isMeasurableContinuousBesselWithBound.frameCLM) := by
  have hsym : IsSelfAdjoint
      ((B : 𝕜) • ContinuousLinearMap.id 𝕜 H -
        hf.isMeasurableContinuousBesselWithBound.frameCLM) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    refine LinearMap.IsSymmetric.sub (fun x y ↦ by
      simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal])
      (hf.isMeasurableContinuousBesselWithBound.isSelfAdjoint_frameCLM).isSymmetric
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsym, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, map_sub, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, sub_nonneg]
  exact (hf.re_inner_frameCLM_self_bounds v).2

/-- Coercivity bound `A * ‖v‖ ≤ ‖S_u v‖` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.lower_mul_norm_le_norm_frameCLM_apply
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    A * ‖v‖ ≤ ‖hf.isMeasurableContinuousBesselWithBound.frameCLM v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : A * ‖v‖ * ‖v‖ ≤ ‖hf.isMeasurableContinuousBesselWithBound.frameCLM v‖ * ‖v‖ := by
    calc A * ‖v‖ * ‖v‖ = A * ‖v‖ ^ 2 := by ring
      _ ≤ RCLike.re ⟪hf.isMeasurableContinuousBesselWithBound.frameCLM v, v⟫_𝕜 :=
          (hf.re_inner_frameCLM_self_bounds v).1
      _ ≤ ‖⟪hf.isMeasurableContinuousBesselWithBound.frameCLM v, v⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖hf.isMeasurableContinuousBesselWithBound.frameCLM v‖ * ‖v‖ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_right h1 hv_pos

/-- The analysis operator of a continuous `(A, B)`-frame has closed range in `Lp 𝕜 2 μ`. -/
theorem IsMeasurableContinuousFrameWithBounds.isClosed_range_analysisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsClosed (Set.range hf.isMeasurableContinuousBesselWithBound.analysisCLM) :=
  hf.antilipschitz_analysisCLM.isClosed_range
    hf.isMeasurableContinuousBesselWithBound.analysisCLM.uniformContinuous

/-- Topological linear isomorphism `H ≃L[𝕜] H` induced by the frame operator of a continuous
`(A, B)`-frame. -/
def IsMeasurableContinuousFrameWithBounds.frameEquiv (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u
    μ A B) :
    H ≃L[𝕜] H :=
  coerciveGramEquiv hf.isMeasurableContinuousBesselWithBound.analysisCLM hf.lower_pos fun v ↦ by
    rw [hf.isMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq]; exact hf.lower_le v
/-- Underlying continuous linear map of `hf.frameEquiv` is
`hf.isMeasurableContinuousBesselWithBound.frameCLM`. -/
@[simp] theorem IsMeasurableContinuousFrameWithBounds.coe_frameEquiv
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    (hf.frameEquiv : H →L[𝕜] H) = hf.isMeasurableContinuousBesselWithBound.frameCLM := by ext v; rfl
/-- Pointwise evaluation of `hf.frameEquiv` agrees with
`hf.isMeasurableContinuousBesselWithBound.frameCLM`. -/
@[simp] theorem IsMeasurableContinuousFrameWithBounds.frameEquiv_apply
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    hf.frameEquiv v = hf.isMeasurableContinuousBesselWithBound.frameCLM v := by rfl
/-- Left inverse identity `S_u⁻¹ (S_u v) = v`. -/
@[simp] theorem IsMeasurableContinuousFrameWithBounds.frameEquiv_symm_frameCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    hf.frameEquiv.symm (hf.isMeasurableContinuousBesselWithBound.frameCLM v) = v :=
  hf.frameEquiv.symm_apply_apply v
/-- Right inverse identity `S_u (S_u⁻¹ v) = v`. -/
@[simp] theorem IsMeasurableContinuousFrameWithBounds.frameCLM_frameEquiv_symm
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    hf.isMeasurableContinuousBesselWithBound.frameCLM (hf.frameEquiv.symm v) = v :=
  hf.frameEquiv.apply_symm_apply v
/-- Self-adjointness of `S_u⁻¹`. -/
theorem IsMeasurableContinuousFrameWithBounds.isSelfAdjoint_frameEquiv_symm
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsSelfAdjoint (hf.frameEquiv.symm : H →L[𝕜] H) :=
  isSelfAdjoint_coerciveGramEquiv_symm _ _ _
/-- Operator norm bound `‖S_u⁻¹‖ ≤ A⁻¹` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.norm_frameEquiv_symm_le
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ ≤ A⁻¹ :=
  norm_coerciveGramEquiv_symm_le _ _ _
/-- Quadratic bounds `B⁻¹ * ‖v‖ ^ 2 ≤ RCLike.re ⟪S_u⁻¹ v, v⟫_𝕜 ≤ A⁻¹ * ‖v‖ ^ 2`. -/
theorem IsMeasurableContinuousFrameWithBounds.re_inner_frameEquiv_symm_bounds
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v : H) :
    B⁻¹ * ‖v‖ ^ 2 ≤ RCLike.re ⟪hf.frameEquiv.symm v, v⟫_𝕜 ∧
      RCLike.re ⟪hf.frameEquiv.symm v, v⟫_𝕜 ≤ A⁻¹ * ‖v‖ ^ 2 :=
  re_inner_coerciveGramEquiv_symm_bounds hf.isMeasurableContinuousBesselWithBound.analysisCLM
    hf.lower_pos hf.le
    (fun w ↦ by
      rw [hf.isMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq]
      exact hf.lower_le w)
    hf.isMeasurableContinuousBesselWithBound.norm_analysisCLM_le v
/-- Positivity of `S_u⁻¹`. -/
theorem IsMeasurableContinuousFrameWithBounds.isPositive_frameEquiv_symm
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    ContinuousLinearMap.IsPositive (hf.frameEquiv.symm : H →L[𝕜] H) :=
  ContinuousLinearMap.isPositive_def'.mpr ⟨hf.isSelfAdjoint_frameEquiv_symm, fun v ↦
    (by positivity [hf.upper_pos] : 0 ≤ B⁻¹ * ‖v‖ ^ 2).trans
      (hf.re_inner_frameEquiv_symm_bounds v).1⟩
/-- Right-inverse identity `T_u^* ∘ (T_u ∘ S_u⁻¹) = id_H` showing `T_u ∘ S_u⁻¹` is a bounded right
inverse to `T_u^*`. -/
theorem IsMeasurableContinuousFrameWithBounds.synthesisCLM_comp_analysisCLM_comp_frameEquiv_symm
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    hf.isMeasurableContinuousBesselWithBound.synthesisCLM.comp
      (hf.isMeasurableContinuousBesselWithBound.analysisCLM.comp
        (hf.frameEquiv.symm : H →L[𝕜] H)) = ContinuousLinearMap.id 𝕜 H := by
  ext v
  exact hf.frameCLM_frameEquiv_symm v
/-- The synthesis operator of a continuous `(A, B)`-frame is surjective. -/
theorem IsMeasurableContinuousFrameWithBounds.surjective_synthesisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    Function.Surjective hf.isMeasurableContinuousBesselWithBound.synthesisCLM :=
  fun v ↦ ⟨hf.isMeasurableContinuousBesselWithBound.analysisCLM (hf.frameEquiv.symm v),
    hf.frameCLM_frameEquiv_symm v⟩

omit [CompleteSpace H] in
private lemma analysisCLM_eq_of_bessel {B₁ B₂ : ℝ}
    (h₁ : IsMeasurableContinuousBesselWithBound 𝕜 u μ B₁)
    (h₂ : IsMeasurableContinuousBesselWithBound 𝕜 u μ B₂) :
    h₁.analysisCLM = h₂.analysisCLM :=
  ContinuousLinearMap.ext fun v ↦ Lp.ext ((h₁.coeFn_analysisCLM v).trans
    (h₂.coeFn_analysisCLM v).symm)

/-- Five-way equivalence for a continuous `B`-Bessel family `u` in a complete Hilbert space `H`:
(1) `u` is a continuous frame, (2) `S_u` is a unit in `H →L[𝕜] H`, (3) `T_u` is bounded below,
(4) `T_u` is injective with closed range, and (5) `T_u^*` is surjective. -/
theorem IsMeasurableContinuousBesselWithBound.isMeasurableContinuousFrame_tfae
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    List.TFAE
      [IsMeasurableContinuousFrame 𝕜 u μ,
       IsUnit hu.frameCLM,
       ∃ c > (0 : ℝ), ∀ v : H, c * ‖v‖ ≤ ‖hu.analysisCLM v‖,
       Function.Injective hu.analysisCLM ∧ IsClosed (Set.range hu.analysisCLM),
       Function.Surjective hu.synthesisCLM] := by
  tfae_have 1 → 2 := by
    rintro ⟨A, B', hf⟩
    have ha := analysisCLM_eq_of_bessel hu hf.isMeasurableContinuousBesselWithBound
    have hs : hu.frameCLM = (hf.frameEquiv : H →L[𝕜] H) := by
      rw [hu.frameCLM_def, hu.synthesisCLM_def, ha]
      rfl
    rw [hs]
    exact ⟨⟨(hf.frameEquiv : H →L[𝕜] H), (hf.frameEquiv.symm : H →L[𝕜] H),
      by ext v; exact hf.frameEquiv.apply_symm_apply v,
      by ext v; exact hf.frameEquiv.symm_apply_apply v⟩, rfl⟩
  tfae_have 2 → 3 := by
    rintro ⟨e, he⟩
    let Sinv : H →L[𝕜] H := ↑e⁻¹
    let M : ℝ := max (‖Sinv‖ * ‖hu.synthesisCLM‖) 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.mpr hM, fun v ↦ (inv_mul_le_iff₀ hM).mpr ?_⟩
    have hleft : Sinv (hu.synthesisCLM (hu.analysisCLM v)) = v := by
      rw [← hu.frameCLM_apply, ← he]
      exact ContinuousLinearMap.ext_iff.mp e.inv_mul v
    calc ‖v‖ = ‖Sinv (hu.synthesisCLM (hu.analysisCLM v))‖ := by rw [hleft]
      _ ≤ ‖Sinv‖ * ‖hu.synthesisCLM (hu.analysisCLM v)‖ := Sinv.le_opNorm _
      _ ≤ ‖Sinv‖ * (‖hu.synthesisCLM‖ * ‖hu.analysisCLM v‖) :=
          mul_le_mul_of_nonneg_left (hu.synthesisCLM.le_opNorm _) (norm_nonneg _)
      _ = (‖Sinv‖ * ‖hu.synthesisCLM‖) * ‖hu.analysisCLM v‖ := by ring
      _ ≤ M * ‖hu.analysisCLM v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  tfae_have 3 → 4 := by
    rintro ⟨c, hc, hlow⟩
    let cNN : ℝ≥0 := ⟨c, hc.le⟩
    have hanti : AntilipschitzWith cNN⁻¹ hu.analysisCLM :=
      hu.analysisCLM.antilipschitz_of_bound (K := cNN⁻¹) fun v ↦ by
        rw [NNReal.coe_inv]
        exact (le_inv_mul_iff₀ hc).mpr (hlow v)
    exact ⟨hanti.injective, hanti.isClosed_range hu.analysisCLM.uniformContinuous⟩
  tfae_have 4 → 3 := by
    rintro ⟨hinj, hclosed⟩
    let V := hu.analysisCLM
    let R : Submodule 𝕜 (Lp 𝕜 2 μ) := LinearMap.range (V : H →ₗ[𝕜] Lp 𝕜 2 μ)
    have hR_closed : IsClosed (R : Set (Lp 𝕜 2 μ)) := by
      simpa [R, LinearMap.coe_range] using hclosed
    have : CompleteSpace R := hR_closed.completeSpace_coe
    let V₀ : H →L[𝕜] R := V.codRestrict R fun v ↦ ⟨v, rfl⟩
    have hker : (V₀ : H →ₗ[𝕜] R).ker = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun x y hxy ↦ hinj (congrArg Subtype.val hxy)
    have hrng : (V₀ : H →ₗ[𝕜] R).range = ⊤ :=
      LinearMap.range_eq_top.mpr fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    let e : H ≃L[𝕜] R := ContinuousLinearEquiv.ofBijective V₀ hker hrng
    let M : ℝ := ‖(e.symm : R →L[𝕜] H)‖ + 1
    have hM : 0 < M := by positivity
    refine ⟨M⁻¹, inv_pos.mpr hM, fun v ↦ (inv_mul_le_iff₀ hM).mpr ?_⟩
    calc ‖v‖ = ‖e.symm (e v)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : R →L[𝕜] H)‖ * ‖e v‖ := (e.symm : R →L[𝕜] H).le_opNorm _
      _ = ‖(e.symm : R →L[𝕜] H)‖ * ‖V v‖ := rfl
      _ ≤ M * ‖V v‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (norm_nonneg _)
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, hlow⟩
    refine isMeasurableContinuousFrame_iff.mpr ⟨c ^ 2, max (c ^ 2) B,
      isMeasurableContinuousFrameWithBounds_iff.mpr ⟨sq_pos_of_pos hc, le_max_left _ _,
        hu.measurable, fun v ↦ ⟨hu.integrable v, ?_, (hu.integral_le v).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖v‖))⟩⟩⟩
    rw [← hu.norm_analysisCLM_apply_sq]
    calc c ^ 2 * ‖v‖ ^ 2 = (c * ‖v‖) ^ 2 := by ring
      _ ≤ ‖hu.analysisCLM v‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hlow v) 2
  tfae_have 1 → 5 := by
    rintro ⟨A, B', hf⟩
    have ha := analysisCLM_eq_of_bessel hu hf.isMeasurableContinuousBesselWithBound
    have hs : hu.synthesisCLM = hf.isMeasurableContinuousBesselWithBound.synthesisCLM := by
      rw [hu.synthesisCLM_def, hf.isMeasurableContinuousBesselWithBound.synthesisCLM_def, ha]
    rw [hs]
    exact hf.surjective_synthesisCLM
  tfae_have 5 → 3 := by
    intro hsurj
    obtain ⟨C, hC, hpre⟩ := hu.synthesisCLM.exists_preimage_norm_le hsurj
    refine ⟨C⁻¹, inv_pos.mpr hC, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨g, hg_eq, hg_le⟩ := hpre v
    have hnorm : ‖v‖ * ‖v‖ ≤ ‖v‖ * (C * ‖hu.analysisCLM v‖) := by
      calc ‖v‖ * ‖v‖ = RCLike.re ⟪v, v⟫_𝕜 := by rw [← sq, inner_self_eq_norm_sq]
        _ = RCLike.re ⟪hu.synthesisCLM g, v⟫_𝕜 := by rw [hg_eq]
        _ = RCLike.re ⟪g, hu.analysisCLM v⟫_𝕜 := by rw [hu.inner_synthesisCLM_left]
        _ ≤ ‖g‖ * ‖hu.analysisCLM v‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (C * ‖v‖) * ‖hu.analysisCLM v‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
        _ = ‖v‖ * (C * ‖hu.analysisCLM v‖) := by ring
    exact (inv_mul_le_iff₀ hC).mpr (le_of_mul_le_mul_left hnorm hv_pos)
  tfae_finish

/-- A continuous `B`-Bessel family `u` is a continuous `A`-tight frame (`A > 0`) if and only if
its frame operator satisfies `hu.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H`. -/
theorem IsMeasurableContinuousBesselWithBound.isTightFrameWithBound_iff_frameCLM_eq_smul
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) {A : ℝ} (hA : 0 < A) :
    IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A ↔
      hu.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  refine ⟨fun ht ↦ ?_, fun heq ↦ ?_⟩
  · let S := hu.frameCLM
    have hsym : ((S - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric :=
      (hu.isSelfAdjoint_frameCLM).isSymmetric.sub fun x y ↦ by
        simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    have hzero : S - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H = 0 := by
      rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
        ← hsym.inner_map_self_eq_zero]
      intro v
      change ⟪(S - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) v, v⟫_𝕜 = 0
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        hu.inner_frameCLM_self, inner_smul_left, RCLike.conj_ofReal,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        ht.integral_eq v, sub_self]
    exact sub_eq_zero.mp hzero
  · rw [isMeasurableContinuousTightFrameWithBound_iff, isMeasurableContinuousFrameWithBounds_iff]
    refine ⟨hA, le_rfl, hu.measurable, fun v ↦ ?_⟩
    have hint_eq : (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) = A * ‖v‖ ^ 2 := by
      rw [← hu.re_inner_frameCLM_self, heq, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    exact ⟨hu.integrable v, hint_eq.ge, hint_eq.le⟩

/-- A continuous `B`-Bessel family `u` is a continuous tight frame if and only if there exists
`A > 0` such that `hu.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H`. -/
theorem IsMeasurableContinuousBesselWithBound.isTightFrame_iff_exists_frameCLM_eq_smul
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsMeasurableContinuousTightFrame 𝕜 u μ ↔
      ∃ A > (0 : ℝ), hu.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [isMeasurableContinuousTightFrame_iff]
  refine ⟨fun ⟨A, ht⟩ ↦ ⟨A, ht.lower_pos,
      (hu.isTightFrameWithBound_iff_frameCLM_eq_smul ht.lower_pos).mp ht⟩,
    fun ⟨A, hA, heq⟩ ↦
      ⟨A, (hu.isTightFrameWithBound_iff_frameCLM_eq_smul hA).mpr heq⟩⟩

/-- A continuous `B`-Bessel family `u` is a continuous Parseval frame if and only if
`hu.frameCLM = ContinuousLinearMap.id 𝕜 H`. -/
theorem IsMeasurableContinuousBesselWithBound.isParsevalFrame_iff_frameCLM_eq_id
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔
      hu.frameCLM = ContinuousLinearMap.id 𝕜 H := by
  rw [isMeasurableContinuousParsevalFrame_iff, ← isMeasurableContinuousTightFrameWithBound_iff,
    hu.isTightFrameWithBound_iff_frameCLM_eq_smul zero_lt_one,
    RCLike.ofReal_one, one_smul]

/-- For a continuous Parseval frame, the frame operator equals the identity `id 𝕜 H`. -/
theorem frameCLM_eq_id_of_isMeasurableContinuousParsevalFrame
    (hp : IsMeasurableContinuousParsevalFrame 𝕜 u μ) :
    hp.isMeasurableContinuousBesselWithBound.frameCLM = ContinuousLinearMap.id 𝕜 H :=
  hp.isMeasurableContinuousBesselWithBound.isParsevalFrame_iff_frameCLM_eq_id.mp hp

end FrameEquivAndParseval

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

namespace Examples

section Witnesses

/-- Trigonometric family `t ↦ (1, exp (2π i t))` in `EuclideanSpace ℂ (Fin 2)` providing a
continuous Parseval frame with respect to Lebesgue measure on `[0, 1]`. -/
def continuousParsevalUnit (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, Complex.exp (2 * Real.pi * Complex.I * t)]

private lemma inner_continuousParsevalUnit (t : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    ⟪continuousParsevalUnit t, v⟫_ℂ =
      v 0 + Complex.exp ((-2 * Real.pi * Complex.I) * t) * v 1 := by
  simp only [continuousParsevalUnit, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, map_one, mul_one,
    ← Complex.exp_conj]
  have hconj : conj (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      (-2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj]; ring

private lemma continuous_inner_continuousParsevalUnit (v : EuclideanSpace ℂ (Fin 2)) :
    Continuous fun t : ℝ ↦ ⟪continuousParsevalUnit t, v⟫_ℂ := by
  simp_rw [inner_continuousParsevalUnit]
  exact continuous_const.add
    (((continuous_const.mul Complex.continuous_ofReal).cexp).mul continuous_const)

private lemma integral_continuousParsevalUnit_eq (v : EuclideanSpace ℂ (Fin 2)) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖⟪continuousParsevalUnit t, v⟫_ℂ‖ ^ 2) = ‖v‖ ^ 2 := by
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp ((-2 * Real.pi * Complex.I) * t) * v 1‖ ^ 2 =
      ‖v 1‖ ^ 2 := fun t ↦ by
    rw [norm_mul,
      show (-2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) =
        ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hexpand : ∀ t : ℝ, ‖⟪continuousParsevalUnit t, v⟫_ℂ‖ ^ 2 = (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) +
      2 * Complex.re (v 0 * conj (v 1) * Complex.exp ((2 * Real.pi * Complex.I) * t)) := by
    intro t
    rw [inner_continuousParsevalUnit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm_exp]
    have hconj2 : conj (Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [map_mul, hconj2, mul_comm (Complex.exp _), ← mul_assoc]
  have hci_c : IntervalIntegrable (fun t : ℝ ↦
      v 0 * conj (v 1) * Complex.exp ((2 * Real.pi * Complex.I) * t)) volume 0 1 :=
    (continuous_const.mul
      (continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable 0 1
  have hci_r : IntervalIntegrable (fun t : ℝ ↦ 2 * Complex.re
      (v 0 * conj (v 1) * Complex.exp ((2 * Real.pi * Complex.I) * t))) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
      (continuous_const.mul Complex.continuous_ofReal).cexp))).intervalIntegrable 0 1
  have hexp0 : (∫ t in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I) * t)) = 0 := by
    rw [integral_exp_mul_complex (by simp [Real.pi_ne_zero, Complex.I_ne_zero])]
    simp [Complex.exp_two_pi_mul_I]
  have hre_com := Complex.reCLM.intervalIntegral_comp_comm hci_c
  dsimp only [Complex.reCLM_apply] at hre_com
  have hre_int : (∫ t in (0 : ℝ)..1, 2 * Complex.re
      (v 0 * conj (v 1) * Complex.exp ((2 * Real.pi * Complex.I) * t))) = 0 := by
    rw [intervalIntegral.integral_const_mul, hre_com, intervalIntegral.integral_const_mul,
      hexp0, mul_zero, Complex.zero_re, mul_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add intervalIntegrable_const hci_r, hre_int, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- `continuousParsevalUnit` is a continuous Parseval frame on `EuclideanSpace ℂ (Fin 2)` with
respect to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem isMeasurableContinuousParsevalFrame_continuousParsevalUnit :
    IsMeasurableContinuousParsevalFrame ℂ continuousParsevalUnit
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [isMeasurableContinuousParsevalFrame_iff, isMeasurableContinuousFrameWithBounds_iff]
  refine ⟨zero_lt_one, le_rfl,
    fun v ↦ (continuous_inner_continuousParsevalUnit v).measurable, fun v ↦ ?_⟩
  have hcont : Continuous fun t : ℝ ↦ ‖⟪continuousParsevalUnit t, v⟫_ℂ‖ ^ 2 :=
    (continuous_inner_continuousParsevalUnit v).norm.pow 2
  have heq := integral_continuousParsevalUnit_eq v
  exact ⟨hcont.continuousOn.integrableOn_Icc, by simp [heq], by simp [heq]⟩

/-- Constant rank-one family `t ↦ (1, 0)` on `EuclideanSpace ℂ (Fin 2)`. -/
def rankOneUnit (_ : ℝ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- `rankOneUnit` is a continuous `1`-Bessel family with respect to
`volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem isMeasurableContinuousBesselWithBound_rankOneUnit :
    IsMeasurableContinuousBesselWithBound ℂ rankOneUnit
      (volume.restrict (Set.Icc (0 : ℝ) 1)) 1 := by
  rw [isMeasurableContinuousBesselWithBound_iff]
  refine ⟨zero_le_one, fun v ↦ ?_, fun v ↦ ?_⟩
  · simp [rankOneUnit, PiLp.inner_apply, Fin.sum_univ_two]
  · have hinner : ∀ t : ℝ, ‖⟪rankOneUnit t, v⟫_ℂ‖ ^ 2 = ‖v 0‖ ^ 2 := fun t ↦ by
      simp [rankOneUnit, PiLp.inner_apply, Fin.sum_univ_two]
    simp_rw [hinner]
    refine ⟨integrableOn_const (by simp), ?_⟩
    rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul, one_mul,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- `rankOneUnit` fails the lower frame bound on `(0, 1)`, hence is not a continuous frame with
respect to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem not_isMeasurableContinuousFrame_rankOneUnit :
    ¬ IsMeasurableContinuousFrame ℂ rankOneUnit (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rintro ⟨A, B, hf⟩
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁ : e₁ = 0 := hf.eq_zero_of_forall_inner_eq_zero fun t ↦ by
    simp [rankOneUnit, e₁, PiLp.inner_apply, Fin.sum_univ_two]
  exact zero_ne_one ((congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) he₁).symm.trans rfl)

/-- Singular rank-one family `t ↦ ((√t)⁻¹, 0)` on `EuclideanSpace ℂ (Fin 2)`. -/
def invSqrtUnit (t : ℝ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((Real.sqrt t)⁻¹ : ℂ), 0]

/-- `invSqrtUnit` fails `L²`-integrability on `[0, 1]`, hence is not a continuous Bessel family
with respect to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem not_isMeasurableContinuousBessel_invSqrtUnit :
    ¬ IsMeasurableContinuousBessel ℂ invSqrtUnit (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  intro hu; let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hint : IntegrableOn (fun t : ℝ ↦ ‖⟪invSqrtUnit t, e₀⟫_ℂ‖ ^ 2) (Set.Icc 0 1) volume :=
    hu.integrable e₀
  have hioc : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 0 1) volume := by
    refine (hint.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp only [invSqrtUnit, e₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, mul_zero,
      map_zero, map_inv₀, Complex.conj_ofReal, one_mul, add_zero, norm_inv]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t), inv_pow, Real.sq_sqrt ht.1.le]
  have hinterval : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hioc
  rw [intervalIntegrable_inv_iff] at hinterval
  exact hinterval.elim zero_ne_one (fun h ↦ h Set.left_mem_uIcc)

/-- The Mercedes-Benz three-vector family on `Fin 3` is a continuous `(3 / 2)`-tight frame on
`EuclideanSpace ℂ (Fin 2)` with respect to counting measure `Measure.count`. -/
theorem isMeasurableContinuousTightFrameWithBound_mercedesBenz_count :
    IsMeasurableContinuousTightFrameWithBound ℂ mercedesBenzFrame Measure.count (3 / 2) :=
  isMeasurableContinuousTightFrameWithBound_count_iff.mpr isTightFrame_mercedesBenzFrame

/-- Constant nonzero family `ℕ → EuclideanSpace ℂ (Fin 2)` is not a continuous Bessel family with
respect to counting measure `Measure.count`. -/
theorem not_isMeasurableContinuousBessel_constNat_count :
    ¬ IsMeasurableContinuousBessel ℂ (fun _ : ℕ ↦ WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ))
      Measure.count := by
  rw [isMeasurableContinuousBessel_count_iff]; rintro ⟨B, hB⟩
  exact not_isBesselFamily_const_nat B hB

end Witnesses

end Examples

end PaperLib.InnerProductSpace
