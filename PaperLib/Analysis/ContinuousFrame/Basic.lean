module

public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Continuous Parseval Frames, Multiplicative Entropy, and Uncertainty Principles

This module develops continuous Parseval frames in inner product spaces over `𝕜` (`[RCLike 𝕜]`,
without any finite-dimensionality assumption), unit-bounded frame families, nonvanishing unit
support sets, submultiplicative decreasing entropy kernels on `(0, 1]`, continuous frame
`φ`-entropy (in both extended nonnegative `ℝ≥0∞` and real Bochner-integral `ℝ` formulations),
continuous-frame mutual coherence, and the Buzano-based multiplicative entropic uncertainty
principle (Ali–Antoine–Gazeau 1993, Kaiser 2011, Krishna 2024).

## Main declarations

- `InnerProductSpace.IsContinuousParsevalFrame`, `isContinuousParsevalFrame_def`,
  `isContinuousParsevalFrame_iff`, `IsContinuousParsevalFrame.measurable_inner`,
  `IsContinuousParsevalFrame.integrable_norm_inner_sq`,
  `IsContinuousParsevalFrame.integral_norm_inner_sq`,
  `IsContinuousParsevalFrame.lintegral_norm_inner_sq`,
  `IsContinuousParsevalFrame.nonempty_of_norm_eq_one`,
  `isContinuousParsevalFrame_count_iff_isParseval`,
  `isContinuousParsevalFrame_orthonormalBasis`: continuous Parseval frames and counting-measure /
  orthonormal-basis bridges.
- `InnerProductSpace.IsOneBounded`, `isOneBounded_def`, `isOneBounded_iff`,
  `IsOneBounded.norm_le_one`, `IsOneBounded.norm_inner_sq_le_one`,
  `isOneBounded_orthonormalBasis`, `isOneBounded_of_isParseval`: `1`-bounded frame families.
- `InnerProductSpace.frameUnitSupport`, `frameUnitSupport_def`, `mem_frameUnitSupport_iff`,
  `mem_frameUnitSupport_norm_inner_sq_mem_Ioc`: unit vectors with everywhere-nonzero frame
  coefficients.
- `InnerProductSpace.IsSubmultiplicativeDecreasingOnIoc`,
  `isSubmultiplicativeDecreasingOnIoc_def`, `isSubmultiplicativeDecreasingOnIoc_iff`,
  `IsSubmultiplicativeDecreasingOnIoc.pos`, `IsSubmultiplicativeDecreasingOnIoc.continuousOn`,
  `IsSubmultiplicativeDecreasingOnIoc.antitoneOn`, `IsSubmultiplicativeDecreasingOnIoc.mul_le`,
  `isSubmultiplicativeDecreasingOnIoc_rpow_neg`, `isSubmultiplicativeDecreasingOnIoc_inv`,
  `isSubmultiplicativeDecreasingOnIoc_const`: submultiplicative decreasing entropy kernels on
  `(0, 1]`.
- `InnerProductSpace.framePhiEntropy`, `framePhiEntropy_def`,
  `InnerProductSpace.framePhiEntropyReal`, `framePhiEntropyReal_def`,
  `measurable_norm_inner_sq_mul_phi`, `framePhiEntropyReal_nonneg`,
  `framePhiEntropy_eq_ofReal_framePhiEntropyReal`, `framePhiEntropyReal_count`: continuous frame
  `φ`-entropy in `ℝ≥0∞` and `ℝ`.
- `InnerProductSpace.continuousFrameCoherence`, `continuousFrameCoherence_def`,
  `norm_inner_le_continuousFrameCoherence`, `continuousFrameCoherence_nonneg`,
  `continuousFrameCoherence_le_one`, `continuousFrameCoherence_symm`,
  `half_one_add_continuousFrameCoherence_sq_mem_Ioc`: mutual coherence of continuous frames.
- `InnerProductSpace.ofReal_phi_le_framePhiEntropy_mul`,
  `InnerProductSpace.phi_le_framePhiEntropyReal_mul`,
  `InnerProductSpace.phi_le_sum_mul_sum_of_isParseval`: multiplicative entropic uncertainty
  principles for continuous Parseval frames (`ℝ≥0∞` and `ℝ`) and finite Parseval frames.
- Concrete examples:
  `InnerProductSpace.continuousFrameCoherence_basisFun_hadamardBasisTwo`,
  `InnerProductSpace.dyadicParsevalFrame`,
  `InnerProductSpace.isContinuousParsevalFrame_dyadicParsevalFrame`,
  `InnerProductSpace.not_integrable_dyadicParsevalFrame_invSq`,
  `InnerProductSpace.framePhiEntropy_dyadicParsevalFrame_invSq_eq_top`.

## References

* K. Mahesh Krishna, *Product Entropic Uncertainty Principle*, arXiv:2411.00790 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace InnerProductSpace

/-! ### Continuous Parseval Frames -/

section ContinuousParsevalFrame

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section MeasureSpace

variable [MeasurableSpace Ω]

variable (𝕜) in
/-- A family `τ : Ω → H` indexed by a measure space `(Ω, μ)` is a *continuous Parseval frame* over
`𝕜` if `τ` is weakly measurable (`IsWeaklyMeasurableInner 𝕜 τ`) and satisfies
`IsParsevalContinuousFrame 𝕜 μ τ`. -/
@[expose]
def IsContinuousParsevalFrame (μ : Measure Ω) (τ : Ω → H) : Prop :=
  IsWeaklyMeasurableInner 𝕜 τ ∧ IsParsevalContinuousFrame 𝕜 μ τ

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsContinuousParsevalFrame`. -/
theorem isContinuousParsevalFrame_def (μ : Measure Ω) (τ : Ω → H) :
    IsContinuousParsevalFrame 𝕜 μ τ =
      ((∀ h : H, Measurable fun α ↦ ⟪h, τ α⟫_𝕜) ∧
       (∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ) ∧
       (∀ h : H, ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ = ‖h‖ ^ 2)) := by
  refine propext ?_
  rw [IsContinuousParsevalFrame, isWeaklyMeasurableInner_iff, isParsevalContinuousFrame_iff,
    isContinuousFrameWithBounds_iff]
  have hsymm : ∀ h : H, (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) = fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2 := fun h ↦
    funext fun α ↦ by rw [norm_inner_symm]
  refine ⟨fun ⟨hm, _, _, hv⟩ ↦ ⟨hm,
      fun h ↦ by simpa only [hsymm h] using (hv h).1,
      fun h ↦ by simpa only [hsymm h, one_mul] using le_antisymm (hv h).2.2 (hv h).2.1⟩,
    fun ⟨hm, hint, heq⟩ ↦ ⟨hm, zero_lt_one, le_rfl, fun h ↦ ?_⟩⟩
  rw [hsymm h]
  exact ⟨hint h, by rw [one_mul, heq h], by rw [one_mul, heq h]⟩

/-- Characterization of `InnerProductSpace.IsContinuousParsevalFrame`. -/
theorem isContinuousParsevalFrame_iff {μ : Measure Ω} {τ : Ω → H} :
    IsContinuousParsevalFrame 𝕜 μ τ ↔
      (∀ h : H, Measurable fun α ↦ ⟪h, τ α⟫_𝕜) ∧
      (∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ) ∧
      (∀ h : H, ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ = ‖h‖ ^ 2) :=
  iff_of_eq (isContinuousParsevalFrame_def 𝕜 μ τ)

/-- Weak measurability of a continuous Parseval frame: `α ↦ ⟪h, τ α⟫_𝕜` is measurable. -/
theorem IsContinuousParsevalFrame.measurable_inner {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousParsevalFrame 𝕜 μ τ) (h : H) :
    Measurable fun α ↦ ⟪h, τ α⟫_𝕜 :=
  hτ.1 h

/-- Square-integrability of the analysis coefficients of a continuous Parseval frame. -/
theorem IsContinuousParsevalFrame.integrable_norm_inner_sq {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousParsevalFrame 𝕜 μ τ) (h : H) :
    Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ := by
  simpa only [norm_inner_symm h] using hτ.2.integrable h

/-- Parseval integral identity `∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ = ‖h‖ ^ 2`. -/
theorem IsContinuousParsevalFrame.integral_norm_inner_sq {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousParsevalFrame 𝕜 μ τ) (h : H) :
    ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ = ‖h‖ ^ 2 := by
  simpa only [norm_inner_symm h] using hτ.2.integral_eq h

/-- Lebesgue-integral (`ℝ≥0∞`) Parseval identity for a continuous Parseval frame. -/
theorem IsContinuousParsevalFrame.lintegral_norm_inner_sq {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousParsevalFrame 𝕜 μ τ) (h : H) :
    ∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2) ∂μ = ENNReal.ofReal (‖h‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hτ.integrable_norm_inner_sq h)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hτ.integral_norm_inner_sq h]

/-- If a continuous Parseval frame acts on a space containing a unit vector `h`, its index type `Ω`
is nonempty. -/
theorem IsContinuousParsevalFrame.nonempty_of_norm_eq_one {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousParsevalFrame 𝕜 μ τ) {h : H} (hh : ‖h‖ = 1) : Nonempty Ω := by
  by_contra hΩ
  have : IsEmpty Ω := not_nonempty_iff.mp hΩ
  have hzero : ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ = 0 := integral_of_isEmpty
  rw [hτ.integral_norm_inner_sq h, hh, one_pow] at hzero
  exact one_ne_zero hzero

end MeasureSpace

section FiniteCount

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- On a finite discrete measurable space equipped with counting measure `Measure.count`,
`IsContinuousParsevalFrame 𝕜 Measure.count τ` is equivalent to `FiniteFrame.IsParseval 𝕜 τ`. -/
theorem isContinuousParsevalFrame_count_iff_isParseval {τ : ι → H} :
    IsContinuousParsevalFrame 𝕜 Measure.count τ ↔ FiniteFrame.IsParseval 𝕜 τ := by
  rw [isContinuousParsevalFrame_iff, FiniteFrame.isParseval_iff]
  have hmeas : ∀ h : H, Measurable fun α ↦ ⟪h, τ α⟫_𝕜 := fun _ ↦ Measurable.of_discrete
  have hint : ∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) Measure.count := fun _ ↦
    integrable_count_iff.mpr (Summable.of_finite)
  have hsum : ∀ h : H, ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂Measure.count = ∑ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 := fun h ↦ by
    rw [integral_count]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [norm_inner_symm]
  simp only [hmeas, hint, hsum, true_and, forall_const]

/-- Every finite orthonormal basis forms a continuous Parseval frame with respect to counting
measure. -/
theorem isContinuousParsevalFrame_orthonormalBasis (b : OrthonormalBasis ι 𝕜 H) :
    IsContinuousParsevalFrame 𝕜 Measure.count b :=
  isContinuousParsevalFrame_count_iff_isParseval.mpr (FiniteFrame.isParseval_orthonormalBasis b)

end FiniteCount

end ContinuousParsevalFrame

/-! ### Unit-Bounded Families and Frame Unit Support -/

section BoundedAndSupport

variable {H Ω : Type*} [NormedAddCommGroup H]

/-- A family `τ : Ω → H` is *`1`-bounded* if every vector has norm at most `1`: `∀ α, ‖τ α‖ ≤ 1`.
-/
@[expose]
def IsOneBounded (τ : Ω → H) : Prop :=
  ∀ α, ‖τ α‖ ≤ 1

/-- Definitional equation for `InnerProductSpace.IsOneBounded`. -/
theorem isOneBounded_def (τ : Ω → H) :
    IsOneBounded τ = ∀ α, ‖τ α‖ ≤ 1 := rfl

/-- Characterization of `InnerProductSpace.IsOneBounded`. -/
theorem isOneBounded_iff {τ : Ω → H} :
    IsOneBounded τ ↔ ∀ α, ‖τ α‖ ≤ 1 := Iff.rfl

/-- Pointwise norm bound `‖τ α‖ ≤ 1` for a `1`-bounded family. -/
theorem IsOneBounded.norm_le_one {τ : Ω → H} (hτ : IsOneBounded τ) (α : Ω) : ‖τ α‖ ≤ 1 :=
  hτ α

section InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 H]

/-- For a `1`-bounded family `τ` and a unit vector `h`, every squared frame coefficient satisfies
`‖⟪h, τ α⟫_𝕜‖ ^ 2 ≤ 1`. -/
theorem IsOneBounded.norm_inner_sq_le_one {τ : Ω → H} (hτ : IsOneBounded τ) {h : H}
    (hh : ‖h‖ = 1) (α : Ω) : ‖⟪h, τ α⟫_𝕜‖ ^ 2 ≤ 1 := by
  have h1 : ‖⟪h, τ α⟫_𝕜‖ ≤ 1 :=
    (norm_inner_le_norm h (τ α)).trans <| by rw [hh, one_mul]; exact hτ.norm_le_one α
  nlinarith [norm_nonneg ⟪h, τ α⟫_𝕜]

/-- Every finite orthonormal basis is `1`-bounded. -/
theorem isOneBounded_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 H) :
    IsOneBounded b := fun i ↦ (b.orthonormal.1 i).le

/-- Every finite Parseval frame is `1`-bounded. -/
theorem isOneBounded_of_isParseval {ι : Type*} [Fintype ι] {τ : ι → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) : IsOneBounded τ := fun i ↦ by
  have hsum := hτ (τ i)
  have hle : ‖⟪τ i, τ i⟫_𝕜‖ ^ 2 ≤ ∑ j, ‖⟪τ j, τ i⟫_𝕜‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖⟪τ j, τ i⟫_𝕜‖) (Finset.mem_univ i)
  rw [hsum, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hle
  have hnorm_sq_le : ‖τ i‖ ^ 2 ≤ 1 := by
    by_cases h0 : ‖τ i‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖τ i‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      nlinarith
  nlinarith [norm_nonneg (τ i)]

variable (𝕜) in
/-- The *frame unit support* of `τ : Ω → H`: unit vectors `h : H` whose frame coefficients
`⟪h, τ α⟫_𝕜` are nonzero for every `α : Ω`. -/
@[expose]
def frameUnitSupport (τ : Ω → H) : Set H :=
  {h : H | ‖h‖ = 1 ∧ ∀ α, ⟪h, τ α⟫_𝕜 ≠ 0}

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.frameUnitSupport`. -/
theorem frameUnitSupport_def (τ : Ω → H) :
    frameUnitSupport 𝕜 τ = {h : H | ‖h‖ = 1 ∧ ∀ α, ⟪h, τ α⟫_𝕜 ≠ 0} := rfl

/-- Membership characterization for `InnerProductSpace.frameUnitSupport`. -/
theorem mem_frameUnitSupport_iff {τ : Ω → H} {h : H} :
    h ∈ frameUnitSupport 𝕜 τ ↔ ‖h‖ = 1 ∧ ∀ α, ⟪h, τ α⟫_𝕜 ≠ 0 := Iff.rfl

/-- If `τ` is `1`-bounded and `h ∈ frameUnitSupport 𝕜 τ`, then every squared frame coefficient
`‖⟪h, τ α⟫_𝕜‖ ^ 2` lies in `(0, 1]`. -/
theorem mem_frameUnitSupport_norm_inner_sq_mem_Ioc {τ : Ω → H} (hτ : IsOneBounded τ)
    {h : H} (hh : h ∈ frameUnitSupport 𝕜 τ) (α : Ω) :
    ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨sq_pos_of_pos (norm_pos_iff.mpr (hh.2 α)), hτ.norm_inner_sq_le_one hh.1 α⟩

end InnerProduct

end BoundedAndSupport

/-! ### Submultiplicative Decreasing Entropy Kernels on `(0, 1]` -/

section EntropyKernel

/-- A real function `φ : ℝ → ℝ` is a *submultiplicative decreasing entropy kernel on `(0, 1]`* if
it is strictly positive, continuous, antitone, and submultiplicative (`φ (x * y) ≤ φ x * φ y`) on
`Set.Ioc 0 1`. -/
@[expose]
def IsSubmultiplicativeDecreasingOnIoc (φ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x) ∧
  ContinuousOn φ (Set.Ioc 0 1) ∧
  AntitoneOn φ (Set.Ioc 0 1) ∧
  (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, φ (x * y) ≤ φ x * φ y)

/-- Definitional equation for `InnerProductSpace.IsSubmultiplicativeDecreasingOnIoc`. -/
theorem isSubmultiplicativeDecreasingOnIoc_def (φ : ℝ → ℝ) :
    IsSubmultiplicativeDecreasingOnIoc φ =
      ((∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x) ∧
       ContinuousOn φ (Set.Ioc 0 1) ∧
       AntitoneOn φ (Set.Ioc 0 1) ∧
       (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, φ (x * y) ≤ φ x * φ y)) := rfl

/-- Characterization of `InnerProductSpace.IsSubmultiplicativeDecreasingOnIoc`. -/
theorem isSubmultiplicativeDecreasingOnIoc_iff {φ : ℝ → ℝ} :
    IsSubmultiplicativeDecreasingOnIoc φ ↔
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x) ∧
      ContinuousOn φ (Set.Ioc 0 1) ∧
      AntitoneOn φ (Set.Ioc 0 1) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, φ (x * y) ≤ φ x * φ y) := Iff.rfl

/-- Strict positivity of `φ` on `(0, 1]`. -/
theorem IsSubmultiplicativeDecreasingOnIoc.pos {φ : ℝ → ℝ}
    (hφ : IsSubmultiplicativeDecreasingOnIoc φ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < φ x :=
  hφ.1 x hx

/-- Continuity of `φ` on `(0, 1]`. -/
theorem IsSubmultiplicativeDecreasingOnIoc.continuousOn {φ : ℝ → ℝ}
    (hφ : IsSubmultiplicativeDecreasingOnIoc φ) : ContinuousOn φ (Set.Ioc 0 1) :=
  hφ.2.1

/-- Antitonicity of `φ` on `(0, 1]`. -/
theorem IsSubmultiplicativeDecreasingOnIoc.antitoneOn {φ : ℝ → ℝ}
    (hφ : IsSubmultiplicativeDecreasingOnIoc φ) : AntitoneOn φ (Set.Ioc 0 1) :=
  hφ.2.2.1

/-- Submultiplicativity `φ (x * y) ≤ φ x * φ y` on `(0, 1]`. -/
theorem IsSubmultiplicativeDecreasingOnIoc.mul_le {φ : ℝ → ℝ}
    (hφ : IsSubmultiplicativeDecreasingOnIoc φ) {x y : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    φ (x * y) ≤ φ x * φ y :=
  hφ.2.2.2 x hx y hy

/-- For every `r ≥ 0`, the negative power function `x ↦ x ^ (-r)` is a submultiplicative decreasing
entropy kernel on `(0, 1]`. -/
theorem isSubmultiplicativeDecreasingOnIoc_rpow_neg {r : ℝ} (hr : 0 ≤ r) :
    IsSubmultiplicativeDecreasingOnIoc (fun x : ℝ ↦ x ^ (-r)) := by
  refine ⟨fun x hx ↦ Real.rpow_pos_of_pos hx.1 (-r), ?_, ?_, ?_⟩
  · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.1.ne'
  · intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos hx.1 hxy (neg_nonpos.mpr hr)
  · intro x hx y hy
    dsimp only
    rw [Real.mul_rpow hx.1.le hy.1.le]

/-- The reciprocal function `x ↦ x⁻¹` is a submultiplicative decreasing entropy kernel on `(0, 1]`.
-/
theorem isSubmultiplicativeDecreasingOnIoc_inv :
    IsSubmultiplicativeDecreasingOnIoc (fun x : ℝ ↦ x⁻¹) := by
  refine ⟨fun x hx ↦ inv_pos.mpr hx.1, ?_, ?_, ?_⟩
  · exact continuousOn_id.inv₀ fun x hx ↦ hx.1.ne'
  · intro x hx y hy hxy
    exact inv_anti₀ hx.1 hxy
  · intro x _ y _
    dsimp only
    rw [mul_inv]

/-- Every constant function `x ↦ c` with `1 ≤ c` is a submultiplicative decreasing entropy kernel
on `(0, 1]`. -/
theorem isSubmultiplicativeDecreasingOnIoc_const {c : ℝ} (hc : 1 ≤ c) :
    IsSubmultiplicativeDecreasingOnIoc (fun _ : ℝ ↦ c) := by
  refine ⟨fun _ _ ↦ lt_of_lt_of_le zero_lt_one hc, continuousOn_const, antitoneOn_const, ?_⟩
  intro _ _ _ _
  nlinarith

end EntropyKernel

/-! ### Continuous Frame `φ`-Entropy -/

section FramePhiEntropy

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section GeneralMeasure

variable [MeasurableSpace Ω]

variable (𝕜) in
/-- Extended nonnegative (`ℝ≥0∞`) continuous frame `φ`-entropy of a vector `h : H` with respect to
a family `τ : Ω → H` on `(Ω, μ)`:
`∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) ∂μ`. -/
@[expose]
noncomputable def framePhiEntropy (μ : Measure Ω) (τ : Ω → H) (φ : ℝ → ℝ) (h : H) : ℝ≥0∞ :=
  ∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) ∂μ

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.framePhiEntropy`. -/
theorem framePhiEntropy_def (μ : Measure Ω) (τ : Ω → H) (φ : ℝ → ℝ) (h : H) :
    framePhiEntropy 𝕜 μ τ φ h =
      ∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) ∂μ := rfl

variable (𝕜) in
/-- Real Bochner-integral continuous frame `φ`-entropy of a vector `h : H` with respect to a family
`τ : Ω → H` on `(Ω, μ)`: `∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) ∂μ`. -/
@[expose]
noncomputable def framePhiEntropyReal (μ : Measure Ω) (τ : Ω → H) (φ : ℝ → ℝ) (h : H) : ℝ :=
  ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) ∂μ

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.framePhiEntropyReal`. -/
theorem framePhiEntropyReal_def (μ : Measure Ω) (τ : Ω → H) (φ : ℝ → ℝ) (h : H) :
    framePhiEntropyReal 𝕜 μ τ φ h =
      ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) ∂μ := rfl

/-- Measurability of the `φ`-entropy integrand `α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)` when
`α ↦ ⟪h, τ α⟫_𝕜` is measurable, `τ` is `1`-bounded, `h ∈ frameUnitSupport 𝕜 τ`, and `φ` is
continuous on `(0, 1]`. -/
theorem measurable_norm_inner_sq_mul_phi {τ : Ω → H} {φ : ℝ → ℝ} {h : H}
    (hmeas : Measurable fun α ↦ ⟪h, τ α⟫_𝕜) (hτb : IsOneBounded τ)
    (hh : h ∈ frameUnitSupport 𝕜 τ) (hφ : ContinuousOn φ (Set.Ioc 0 1)) :
    Measurable fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) := by
  have hsq : Measurable fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2 := hmeas.norm.pow_const 2
  have hmem : ∀ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
    mem_frameUnitSupport_norm_inner_sq_mem_Ioc hτb hh
  have hφ_meas : Measurable fun α ↦ φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) :=
    hφ.domRestrict.measurable.comp (hsq.subtype_mk (h := hmem))
  exact hsq.mul hφ_meas

/-- Nonnegativity of `framePhiEntropyReal` when `τ` is `1`-bounded, `h ∈ frameUnitSupport 𝕜 τ`, and
`φ` is strictly positive on `(0, 1]`. -/
theorem framePhiEntropyReal_nonneg {μ : Measure Ω} {τ : Ω → H} {φ : ℝ → ℝ} {h : H}
    (hτb : IsOneBounded τ) (hh : h ∈ frameUnitSupport 𝕜 τ)
    (hφ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x) :
    0 ≤ framePhiEntropyReal 𝕜 μ τ φ h := by
  rw [framePhiEntropyReal_def]
  exact integral_nonneg fun α ↦ mul_nonneg (sq_nonneg _)
    (hφ _ (mem_frameUnitSupport_norm_inner_sq_mem_Ioc hτb hh α)).le

/-- Bridge between the `ℝ≥0∞` and Bochner-integral `φ`-entropies under integrability. -/
theorem framePhiEntropy_eq_ofReal_framePhiEntropyReal {μ : Measure Ω} {τ : Ω → H} {φ : ℝ → ℝ}
    {h : H} (hτb : IsOneBounded τ) (hh : h ∈ frameUnitSupport 𝕜 τ)
    (hφ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x)
    (hint : Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) μ) :
    framePhiEntropy 𝕜 μ τ φ h = ENNReal.ofReal (framePhiEntropyReal 𝕜 μ τ φ h) := by
  rw [framePhiEntropy_def, framePhiEntropyReal_def,
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun α ↦
      mul_nonneg (sq_nonneg _) (hφ _ (mem_frameUnitSupport_norm_inner_sq_mem_Ioc hτb hh α)).le)]

end GeneralMeasure

section FiniteCount

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- On a finite discrete measurable space with counting measure, `framePhiEntropyReal` reduces to a
finite sum. -/
theorem framePhiEntropyReal_count (τ : ι → H) (φ : ℝ → ℝ) (h : H) :
    framePhiEntropyReal 𝕜 Measure.count τ φ h =
      ∑ α : ι, ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) := by
  rw [framePhiEntropyReal_def, integral_count]

end FiniteCount

end FramePhiEntropy

/-! ### Mutual Coherence of Continuous Frames -/

section ContinuousFrameCoherence

variable {𝕜 H Ω Δ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- The *mutual coherence* of two families `τ : Ω → H` and `ω : Δ → H`, defined as the supremum
`⨆ p : Ω × Δ, ‖⟪τ p.1, ω p.2⟫_𝕜‖` (which equals `0` if either index type is empty). -/
@[expose]
noncomputable def continuousFrameCoherence (τ : Ω → H) (ω : Δ → H) : ℝ :=
  ⨆ p : Ω × Δ, ‖⟪τ p.1, ω p.2⟫_𝕜‖

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.continuousFrameCoherence`. -/
theorem continuousFrameCoherence_def (τ : Ω → H) (ω : Δ → H) :
    continuousFrameCoherence 𝕜 τ ω = ⨆ p : Ω × Δ, ‖⟪τ p.1, ω p.2⟫_𝕜‖ := rfl

private lemma bddAbove_range_norm_inner_of_isOneBounded {τ : Ω → H} {ω : Δ → H}
    (hτb : IsOneBounded τ) (hωb : IsOneBounded ω) :
    BddAbove (Set.range fun p : Ω × Δ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨α, β⟩, rfl⟩
  exact (norm_inner_le_norm (τ α) (ω β)).trans <| by
    have := mul_le_mul (hτb.norm_le_one α) (hωb.norm_le_one β) (norm_nonneg _) zero_le_one
    linarith

/-- For `1`-bounded families `τ` and `ω`, every pairwise inner-product norm is bounded above by
`continuousFrameCoherence 𝕜 τ ω`. -/
theorem norm_inner_le_continuousFrameCoherence {τ : Ω → H} {ω : Δ → H}
    (hτb : IsOneBounded τ) (hωb : IsOneBounded ω) (α : Ω) (β : Δ) :
    ‖⟪τ α, ω β⟫_𝕜‖ ≤ continuousFrameCoherence 𝕜 τ ω :=
  le_ciSup (bddAbove_range_norm_inner_of_isOneBounded (𝕜 := 𝕜) hτb hωb) (α, β)

/-- Nonnegativity of `continuousFrameCoherence 𝕜 τ ω`. -/
theorem continuousFrameCoherence_nonneg (τ : Ω → H) (ω : Δ → H) :
    0 ≤ continuousFrameCoherence 𝕜 τ ω :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- For `1`-bounded families `τ` and `ω`, `continuousFrameCoherence 𝕜 τ ω ≤ 1`. -/
theorem continuousFrameCoherence_le_one {τ : Ω → H} {ω : Δ → H}
    (hτb : IsOneBounded τ) (hωb : IsOneBounded ω) :
    continuousFrameCoherence 𝕜 τ ω ≤ 1 := by
  rw [continuousFrameCoherence_def]
  refine Real.iSup_le (fun p ↦ ?_) zero_le_one
  exact (norm_inner_le_norm (τ p.1) (ω p.2)).trans <| by
    have := mul_le_mul (hτb.norm_le_one p.1) (hωb.norm_le_one p.2) (norm_nonneg _) zero_le_one
    linarith

/-- Symmetry of mutual coherence:
`continuousFrameCoherence 𝕜 τ ω = continuousFrameCoherence 𝕜 ω τ`. -/
theorem continuousFrameCoherence_symm (τ : Ω → H) (ω : Δ → H) :
    continuousFrameCoherence 𝕜 τ ω = continuousFrameCoherence 𝕜 ω τ := by
  rw [continuousFrameCoherence_def, continuousFrameCoherence_def]
  have heq : (Set.range fun p : Ω × Δ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖) =
      Set.range fun p : Δ × Ω ↦ ‖⟪ω p.1, τ p.2⟫_𝕜‖ := by
    ext r
    simp only [Set.mem_range, Prod.exists]
    exact ⟨fun ⟨α, β, h⟩ ↦ ⟨β, α, by rwa [norm_inner_symm]⟩,
      fun ⟨β, α, h⟩ ↦ ⟨α, β, by rwa [norm_inner_symm]⟩⟩
  rw [iSup, iSup, heq]

/-- For `1`-bounded families `τ` and `ω`, the Buzano coherence threshold
`((1 + continuousFrameCoherence 𝕜 τ ω) ^ 2) / 4` lies in `(0, 1]`. -/
theorem half_one_add_continuousFrameCoherence_sq_mem_Ioc {τ : Ω → H} {ω : Δ → H}
    (hτb : IsOneBounded τ) (hωb : IsOneBounded ω) :
    ((1 + continuousFrameCoherence 𝕜 τ ω) ^ 2) / 4 ∈ Set.Ioc (0 : ℝ) 1 := by
  have h0 : 0 ≤ continuousFrameCoherence 𝕜 τ ω := continuousFrameCoherence_nonneg τ ω
  have h1 : continuousFrameCoherence 𝕜 τ ω ≤ 1 := continuousFrameCoherence_le_one hτb hωb
  constructor <;> nlinarith

end ContinuousFrameCoherence

/-! ### Multiplicative Entropic Uncertainty Principles -/

section EntropicUncertainty

variable {𝕜 H Ω Δ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Continuous Parseval frame multiplicative entropic uncertainty principle (`ℝ≥0∞`)**:
for any two `1`-bounded continuous Parseval frames `τ : Ω → H` on `(Ω, μ)` and `ω : Δ → H` on
`(Δ, ν)`, any submultiplicative decreasing entropy kernel `φ` on `(0, 1]`, and any unit vector
`h ∈ frameUnitSupport 𝕜 τ ∩ frameUnitSupport 𝕜 ω`,
`ENNReal.ofReal (φ (((1 + c) ^ 2) / 4)) ≤ framePhiEntropy 𝕜 μ τ φ h * framePhiEntropy 𝕜 ν ω φ h`,
where `c = continuousFrameCoherence 𝕜 τ ω`. No `SFinite` or integrability assumption on the entropy
integrands is required. -/
theorem ofReal_phi_le_framePhiEntropy_mul [MeasurableSpace Ω] [MeasurableSpace Δ]
    {μ : Measure Ω} {ν : Measure Δ} {τ : Ω → H} {ω : Δ → H} {φ : ℝ → ℝ} {h : H}
    (hτ : IsContinuousParsevalFrame 𝕜 μ τ) (hω : IsContinuousParsevalFrame 𝕜 ν ω)
    (hτb : IsOneBounded τ) (hωb : IsOneBounded ω)
    (hφ : IsSubmultiplicativeDecreasingOnIoc φ)
    (hhτ : h ∈ frameUnitSupport 𝕜 τ) (hhω : h ∈ frameUnitSupport 𝕜 ω) :
    ENNReal.ofReal (φ (((1 + continuousFrameCoherence 𝕜 τ ω) ^ 2) / 4)) ≤
      framePhiEntropy 𝕜 μ τ φ h * framePhiEntropy 𝕜 ν ω φ h := by
  set c : ℝ := continuousFrameCoherence 𝕜 τ ω
  set K : ℝ := ((1 + c) ^ 2) / 4
  have hK_mem : K ∈ Set.Ioc (0 : ℝ) 1 :=
    half_one_add_continuousFrameCoherence_sq_mem_Ioc hτb hωb
  have hφK_nonneg : 0 ≤ φ K := (hφ.pos hK_mem).le
  have hpt : ∀ α : Ω, ∀ β : Δ,
      φ K ≤ φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) * φ (‖⟪h, ω β⟫_𝕜‖ ^ 2) := fun α β ↦ by
    have hα_mem : ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      mem_frameUnitSupport_norm_inner_sq_mem_Ioc hτb hhτ α
    have hβ_mem : ‖⟪h, ω β⟫_𝕜‖ ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      mem_frameUnitSupport_norm_inner_sq_mem_Ioc hωb hhω β
    have hprod_mem : ‖⟪h, τ α⟫_𝕜‖ ^ 2 * ‖⟪h, ω β⟫_𝕜‖ ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨mul_pos hα_mem.1 hβ_mem.1, by nlinarith [hα_mem.1, hα_mem.2, hβ_mem.1, hβ_mem.2]⟩
    have hbuz := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := 𝕜) (τ α) (ω β) h
    have hc_le : ‖⟪τ α, ω β⟫_𝕜‖ ≤ c := norm_inner_le_continuousFrameCoherence hτb hωb α β
    have hnorm_mul : ‖⟪τ α, h⟫_𝕜 * ⟪h, ω β⟫_𝕜‖ = ‖⟪h, τ α⟫_𝕜‖ * ‖⟪h, ω β⟫_𝕜‖ := by
      rw [norm_mul, norm_inner_symm]
    have hstep1 : ‖⟪h, τ α⟫_𝕜‖ * ‖⟪h, ω β⟫_𝕜‖ ≤ (1 + c) / 2 := by
      rw [← hnorm_mul]
      refine hbuz.trans ?_
      rw [hhτ.1, one_pow, mul_one]
      have h1 : ‖τ α‖ * ‖ω β‖ ≤ 1 := by
        have := mul_le_mul (hτb.norm_le_one α) (hωb.norm_le_one β) (norm_nonneg _) zero_le_one
        linarith
      linarith
    have hsq_le : ‖⟪h, τ α⟫_𝕜‖ ^ 2 * ‖⟪h, ω β⟫_𝕜‖ ^ 2 ≤ K := by
      have hsq : (‖⟪h, τ α⟫_𝕜‖ * ‖⟪h, ω β⟫_𝕜‖) ^ 2 ≤ ((1 + c) / 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hstep1 2
      have hK_eq : ((1 + c) / 2) ^ 2 = K := by ring
      rwa [mul_pow, hK_eq] at hsq
    exact (hφ.antitoneOn hprod_mem hK_mem hsq_le).trans (hφ.mul_le hα_mem hβ_mem)
  have hparseval_τ : ∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2) ∂μ = 1 := by
    rw [hτ.lintegral_norm_inner_sq h, hhτ.1, one_pow, ENNReal.ofReal_one]
  have hparseval_ω : ∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2) ∂ν = 1 := by
    rw [hω.lintegral_norm_inner_sq h, hhω.1, one_pow, ENNReal.ofReal_one]
  have hmeas_τ : Measurable fun α ↦
      ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) :=
    (measurable_norm_inner_sq_mul_phi (hτ.measurable_inner h) hτb hhτ
      hφ.continuousOn).ennreal_ofReal
  have hmeas_ω : Measurable fun β ↦
      ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2 * φ (‖⟪h, ω β⟫_𝕜‖ ^ 2)) :=
    (measurable_norm_inner_sq_mul_phi (hω.measurable_inner h) hωb hhω
      hφ.continuousOn).ennreal_ofReal
  calc
    ENNReal.ofReal (φ K)
        = (∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2) ∂μ) *
            ((∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2) ∂ν) * ENNReal.ofReal (φ K)) := by
          rw [hparseval_τ, hparseval_ω, one_mul, one_mul]
    _ = ∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2) *
            (∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2) * ENNReal.ofReal (φ K) ∂ν) ∂μ := by
          rw [← lintegral_mul_const _ ((hω.measurable_inner h).norm.pow_const 2).ennreal_ofReal,
            ← lintegral_mul_const _ ((hτ.measurable_inner h).norm.pow_const 2).ennreal_ofReal]
    _ ≤ ∫⁻ α, ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) *
            (∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2 * φ (‖⟪h, ω β⟫_𝕜‖ ^ 2)) ∂ν) ∂μ := by
          refine lintegral_mono fun α ↦ ?_
          have hα_pos : 0 ≤ φ (‖⟪h, τ α⟫_𝕜‖ ^ 2) :=
            (hφ.pos (mem_frameUnitSupport_norm_inner_sq_mem_Ioc hτb hhτ α)).le
          calc
            ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2) *
                (∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2) * ENNReal.ofReal (φ K) ∂ν)
                ≤ ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2) *
                    (∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2) *
                      (ENNReal.ofReal (φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) *
                        ENNReal.ofReal (φ (‖⟪h, ω β⟫_𝕜‖ ^ 2))) ∂ν) := by
                  gcongr with β
                  rw [← ENNReal.ofReal_mul hα_pos]
                  exact ENNReal.ofReal_le_ofReal (hpt α β)
            _ = ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2) *
                  (ENNReal.ofReal (φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) *
                    ∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2 * φ (‖⟪h, ω β⟫_𝕜‖ ^ 2)) ∂ν) := by
                  congr 1
                  rw [← lintegral_const_mul _ hmeas_ω]
                  refine lintegral_congr fun β ↦ ?_
                  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm]
            _ = ENNReal.ofReal (‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) *
                  ∫⁻ β, ENNReal.ofReal (‖⟪h, ω β⟫_𝕜‖ ^ 2 * φ (‖⟪h, ω β⟫_𝕜‖ ^ 2)) ∂ν := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    _ = framePhiEntropy 𝕜 μ τ φ h * framePhiEntropy 𝕜 ν ω φ h := by
          rw [lintegral_mul_const _ hmeas_τ, framePhiEntropy_def, framePhiEntropy_def]

/-- **Continuous Parseval frame multiplicative entropic uncertainty principle (`ℝ`)**:
under the hypotheses of `ofReal_phi_le_framePhiEntropy_mul` together with integrability of both
entropy integrands, the real Bochner-integral `φ`-entropies satisfy
`0 ≤ φ (((1 + c) ^ 2) / 4)` and
`φ (((1 + c) ^ 2) / 4) ≤ framePhiEntropyReal 𝕜 μ τ φ h * framePhiEntropyReal 𝕜 ν ω φ h`. -/
theorem phi_le_framePhiEntropyReal_mul [MeasurableSpace Ω] [MeasurableSpace Δ]
    {μ : Measure Ω} {ν : Measure Δ} {τ : Ω → H} {ω : Δ → H} {φ : ℝ → ℝ} {h : H}
    (hτ : IsContinuousParsevalFrame 𝕜 μ τ) (hω : IsContinuousParsevalFrame 𝕜 ν ω)
    (hτb : IsOneBounded τ) (hωb : IsOneBounded ω)
    (hφ : IsSubmultiplicativeDecreasingOnIoc φ)
    (hhτ : h ∈ frameUnitSupport 𝕜 τ) (hhω : h ∈ frameUnitSupport 𝕜 ω)
    (hintτ : Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) μ)
    (hintω : Integrable (fun β ↦ ‖⟪h, ω β⟫_𝕜‖ ^ 2 * φ (‖⟪h, ω β⟫_𝕜‖ ^ 2)) ν) :
    0 ≤ φ (((1 + continuousFrameCoherence 𝕜 τ ω) ^ 2) / 4) ∧
    φ (((1 + continuousFrameCoherence 𝕜 τ ω) ^ 2) / 4) ≤
      framePhiEntropyReal 𝕜 μ τ φ h * framePhiEntropyReal 𝕜 ν ω φ h := by
  have hK_nonneg : 0 ≤ φ (((1 + continuousFrameCoherence 𝕜 τ ω) ^ 2) / 4) :=
    (hφ.pos (half_one_add_continuousFrameCoherence_sq_mem_Ioc hτb hωb)).le
  refine ⟨hK_nonneg, ?_⟩
  have henn := ofReal_phi_le_framePhiEntropy_mul hτ hω hτb hωb hφ hhτ hhω
  rw [framePhiEntropy_eq_ofReal_framePhiEntropyReal hτb hhτ hφ.1 hintτ,
    framePhiEntropy_eq_ofReal_framePhiEntropyReal hωb hhω hφ.1 hintω,
    ← ENNReal.ofReal_mul (framePhiEntropyReal_nonneg hτb hhτ hφ.1)] at henn
  have hprod_nonneg : 0 ≤ framePhiEntropyReal 𝕜 μ τ φ h * framePhiEntropyReal 𝕜 ν ω φ h :=
    mul_nonneg (framePhiEntropyReal_nonneg hτb hhτ hφ.1) (framePhiEntropyReal_nonneg hωb hhω hφ.1)
  exact (ENNReal.ofReal_le_ofReal_iff hprod_nonneg).mp henn

/-- **Finite Parseval frame specialization** of the multiplicative entropic uncertainty principle:
no integrability or measurability hypotheses are needed on finite index types `Ω` and `Δ`. -/
theorem phi_le_sum_mul_sum_of_isParseval [Fintype Ω] [Fintype Δ]
    {τ : Ω → H} {ω : Δ → H} {φ : ℝ → ℝ} {h : H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    (hφ : IsSubmultiplicativeDecreasingOnIoc φ)
    (hhτ : h ∈ frameUnitSupport 𝕜 τ) (hhω : h ∈ frameUnitSupport 𝕜 ω) :
    φ (((1 + continuousFrameCoherence 𝕜 τ ω) ^ 2) / 4) ≤
      (∑ α : Ω, ‖⟪h, τ α⟫_𝕜‖ ^ 2 * φ (‖⟪h, τ α⟫_𝕜‖ ^ 2)) *
        (∑ β : Δ, ‖⟪h, ω β⟫_𝕜‖ ^ 2 * φ (‖⟪h, ω β⟫_𝕜‖ ^ 2)) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace Δ := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Δ := ⟨fun _ ↦ trivial⟩
  have h := (phi_le_framePhiEntropyReal_mul
    (isContinuousParsevalFrame_count_iff_isParseval.mpr hτ)
    (isContinuousParsevalFrame_count_iff_isParseval.mpr hω)
    (isOneBounded_of_isParseval hτ)
    (isOneBounded_of_isParseval hω)
    hφ hhτ hhω
    (integrable_count_iff.mpr Summable.of_finite)
    (integrable_count_iff.mpr Summable.of_finite)).2
  rwa [framePhiEntropyReal_count, framePhiEntropyReal_count] at h

end EntropicUncertainty

/-! ### Concrete Examples -/

section Examples

/-- Mutual coherence between the standard basis and `OrthonormalBasis.hadamardBasisTwo` equals
`1 / √2`. -/
theorem continuousFrameCoherence_basisFun_hadamardBasisTwo :
    continuousFrameCoherence ℂ (EuclideanSpace.basisFun (Fin 2) ℂ)
      OrthonormalBasis.hadamardBasisTwo = 1 / Real.sqrt 2 := by
  have hinner (i j : Fin 2) :
      ‖⟪EuclideanSpace.basisFun (Fin 2) ℂ i, OrthonormalBasis.hadamardBasisTwo j⟫_ℂ‖ =
        1 / Real.sqrt 2 := by
    rw [EuclideanSpace.basisFun_inner]
    fin_cases i <;> fin_cases j <;> simp [one_div]
  refine le_antisymm ?_ ?_
  · rw [continuousFrameCoherence_def]
    exact ciSup_le fun p ↦ (hinner p.1 p.2).le
  · exact (hinner 0 0).symm.trans_le
      (norm_inner_le_continuousFrameCoherence
        (isOneBounded_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℂ))
        (isOneBounded_orthonormalBasis OrthonormalBasis.hadamardBasisTwo) 0 0)

/-- Countably infinite `1`-bounded Parseval frame `n ↦ (√2)⁻¹ ^ (n + 1)` on `ℝ` indexed by `ℕ`
with counting measure, satisfying `‖τ n‖ ^ 2 = (1 / 2) ^ (n + 1)` and `∑' n, ‖τ n‖ ^ 2 = 1`. -/
@[expose]
noncomputable def dyadicParsevalFrame (n : ℕ) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ (n + 1)

/-- Definitional equation for `InnerProductSpace.dyadicParsevalFrame`. -/
theorem dyadicParsevalFrame_def :
    dyadicParsevalFrame = fun n : ℕ ↦ (Real.sqrt 2)⁻¹ ^ (n + 1) := rfl

@[simp, grind =]
theorem dyadicParsevalFrame_apply (n : ℕ) :
    dyadicParsevalFrame n = (Real.sqrt 2)⁻¹ ^ (n + 1) := rfl

private lemma dyadicParsevalFrame_pos (n : ℕ) : 0 < dyadicParsevalFrame n := by
  rw [dyadicParsevalFrame_apply]
  positivity

private lemma dyadicParsevalFrame_sq (n : ℕ) :
    dyadicParsevalFrame n ^ 2 = ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [dyadicParsevalFrame_apply, ← pow_mul, mul_comm (n + 1) 2, pow_mul, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- The dyadic frame `dyadicParsevalFrame` is `1`-bounded. -/
theorem isOneBounded_dyadicParsevalFrame : IsOneBounded dyadicParsevalFrame := fun n ↦ by
  rw [Real.norm_of_nonneg (dyadicParsevalFrame_pos n).le, dyadicParsevalFrame_apply]
  refine pow_le_one₀ (by positivity) ?_
  rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)

/-- The vector `1 : ℝ` lies in `frameUnitSupport ℝ dyadicParsevalFrame`. -/
theorem one_mem_frameUnitSupport_dyadicParsevalFrame :
    (1 : ℝ) ∈ frameUnitSupport ℝ dyadicParsevalFrame := by
  refine ⟨by simp, fun n ↦ ?_⟩
  rw [RCLike.inner_apply, conj_trivial, mul_one]
  exact (dyadicParsevalFrame_pos n).ne'

/-- The dyadic family `dyadicParsevalFrame` is a continuous Parseval frame on `(ℕ, Measure.count)`
over `ℝ`. -/
theorem isContinuousParsevalFrame_dyadicParsevalFrame :
    IsContinuousParsevalFrame ℝ Measure.count dyadicParsevalFrame := by
  have hterm : ∀ h : ℝ, ∀ n : ℕ,
      ‖⟪h, dyadicParsevalFrame n⟫_ℝ‖ ^ 2 = ‖h‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := fun h n ↦ by
    rw [RCLike.inner_apply, conj_trivial, norm_mul, mul_pow,
      Real.norm_of_nonneg (dyadicParsevalFrame_pos n).le, dyadicParsevalFrame_sq, mul_comm]
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := h0.mul_left (1 / 2 : ℝ)
    convert h1 using 1
    · ext n; rw [pow_succ']
    · norm_num
  have hhas : ∀ h : ℝ, HasSum (fun n : ℕ ↦ ‖⟪h, dyadicParsevalFrame n⟫_ℝ‖ ^ 2) (‖h‖ ^ 2) :=
    fun h ↦ by
      simp_rw [hterm h]
      simpa only [mul_one] using hgeom.mul_left (‖h‖ ^ 2)
  have hint : ∀ h : ℝ, Integrable (fun n : ℕ ↦ ‖⟪h, dyadicParsevalFrame n⟫_ℝ‖ ^ 2) Measure.count :=
    fun h ↦ by
      rw [integrable_count_iff]
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hhas h).summable
  refine isContinuousParsevalFrame_iff.mpr ⟨fun _ ↦ Measurable.of_discrete, hint, fun h ↦ ?_⟩
  rw [integral_countable (hint h)]
  have htsum : (∑' n : ℕ, (Measure.count : Measure ℕ).real {n} • ‖⟪h, dyadicParsevalFrame n⟫_ℝ‖ ^ 2)
      = ∑' n : ℕ, ‖⟪h, dyadicParsevalFrame n⟫_ℝ‖ ^ 2 := by
    refine tsum_congr fun n ↦ ?_
    simp [Measure.real]
  rw [htsum, (hhas h).tsum_eq]

/-- The inverse-square entropy kernel `x ↦ (x⁻¹) ^ 2` satisfies
`IsSubmultiplicativeDecreasingOnIoc`. -/
theorem isSubmultiplicativeDecreasingOnIoc_invSq :
    IsSubmultiplicativeDecreasingOnIoc (fun x : ℝ ↦ x⁻¹ ^ 2) := by
  refine ⟨fun x hx ↦ sq_pos_of_pos (inv_pos.mpr hx.1), ?_, ?_, ?_⟩
  · exact ((continuousOn_id (s := Set.Ioc (0 : ℝ) 1)).inv₀ fun x hx ↦ hx.1.ne').pow 2
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ (inv_nonneg.mpr hy.1.le) (inv_anti₀ hx.1 hxy) 2
  · intro x _ y _
    dsimp only
    rw [mul_inv, mul_pow]

/-- For `dyadicParsevalFrame` on `(ℕ, Measure.count)`, `φ x = x⁻¹ ^ 2`, and `h = 1`, the entropy
integrand equals `2 ^ (n + 1)` and is therefore not `Measure.count`-integrable (showing why the
Bochner-integral bound requires an explicit `Integrable` hypothesis, as Mathlib assigns value `0`
to non-integrable Bochner integrals). -/
theorem not_integrable_dyadicParsevalFrame_invSq :
    ¬ Integrable
      (fun n : ℕ ↦
        ‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2 *
          (‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2)⁻¹ ^ 2)
      Measure.count := by
  intro hint
  have hsum := integrable_count_iff.mp hint
  have heq : ∀ n : ℕ,
      ‖‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2 *
        (‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2)⁻¹ ^ 2‖ = (2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hinner : ‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2 = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [RCLike.inner_apply, conj_trivial, mul_one,
        Real.norm_of_nonneg (dyadicParsevalFrame_pos n).le, dyadicParsevalFrame_sq]
    rw [hinner, Real.norm_of_nonneg (by positivity), one_div, inv_pow, inv_inv, sq]
    field_simp
  simp_rw [heq] at hsum
  have htend := hsum.tendsto_atTop_zero
  have hge : ∀ n : ℕ, (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := fun n ↦ by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  have hlim : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hge
  linarith

/-- In the same example, the extended nonnegative `ℝ≥0∞` frame entropy equals `⊤`, so
`ofReal_phi_le_framePhiEntropy_mul` holds unconditionally without any integrability hypothesis. -/
theorem framePhiEntropy_dyadicParsevalFrame_invSq_eq_top :
    framePhiEntropy ℝ Measure.count dyadicParsevalFrame (fun x : ℝ ↦ x⁻¹ ^ 2) 1 = ⊤ := by
  rw [framePhiEntropy_def, lintegral_count]
  have heq : ∀ n : ℕ,
      ENNReal.ofReal
        (‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2 *
          (‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2)⁻¹ ^ 2) =
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := fun n ↦ by
    congr 1
    have hinner : ‖⟪(1 : ℝ), dyadicParsevalFrame n⟫_ℝ‖ ^ 2 = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [RCLike.inner_apply, conj_trivial, mul_one,
        Real.norm_of_nonneg (dyadicParsevalFrame_pos n).le, dyadicParsevalFrame_sq]
    rw [hinner, one_div, inv_pow, inv_inv, sq]
    field_simp
  simp_rw [heq]
  have hle : ∑' _ : ℕ, (1 : ℝ≥0∞) ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
    refine tsum_le_tsum (fun n ↦ ?_)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [htop] at hle
  exact top_unique hle

end Examples

end InnerProductSpace
