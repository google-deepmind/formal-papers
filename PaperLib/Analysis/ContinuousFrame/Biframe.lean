module

public import PaperLib.Analysis.ContinuousFrame.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Continuous K-Frames, Continuous Biframes, and Controlled Continuous Frames

Continuous `K`-frames, continuous biframes, continuous `K`-biframes, and `P`- and
`(P, Q)`-controlled continuous (`K`-)frames over `𝕜` (`[RCLike 𝕜]`) and an arbitrary measure space
`(Ω, μ)`, building on weak measurability (`IsWeaklyMeasurableInner`), classical continuous Bessel
and continuous frame predicates, and continuous `L`-frames in
`PaperLib.Analysis.ContinuousFrame.Defs`.

With Mathlib's conjugate-linear-first inner product `⟪u, v⟫_𝕜`, the biframe integrand is
`⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜`, specializing to `((‖⟪X ω, f⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)` on `(X, X)`.

## Main declarations
- Continuous `K`-frames: `IsContinuousKFrameWithBounds`, `IsContinuousKFrame`,
  `.isContinuousBesselWithBound`, `.isContinuousLFrameWithBounds`.
- Continuous biframes & `K`-biframes: `IsContinuousKBiframeBesselWithBound`,
  `IsContinuousBiframeWithBounds`, `IsContinuousBiframe`, `IsTightContinuousBiframeWithBound`,
  `IsTightContinuousBiframe`, `IsParsevalContinuousBiframe`, `IsContinuousKBiframeWithBounds`,
  `IsContinuousKBiframe`, `IsTightContinuousKBiframeWithBound`, `IsTightContinuousKBiframe`,
  `IsParsevalContinuousKBiframe`.
- Controlled frames & bridges: `IsControlledContinuousFrameWithBounds`,
  `IsControlledContinuousFrame`, `IsTwoControlledContinuousFrameWithBounds`,
  `IsTwoControlledContinuousFrame`, `IsControlledContinuousKFrameWithBounds`,
  `IsTwoControlledContinuousKFrameWithBounds`, `isContinuousKBiframeWithBounds_self_iff`,
  `isContinuousBiframeWithBounds_self_iff`, `isContinuousKBiframeWithBounds_iff_complexOrder`,
  `IsContinuousKBiframeWithBounds.isContinuousFrameWithBounds_of_self_of_surjective`.
- Witnesses: `stdFinTwo`, `isParsevalContinuousFrame_stdFinTwo`,
  `isParsevalContinuousBiframe_stdFinTwo`,
  `exists_parsevalContinuousKBiframe_self_not_isContinuousFrame_finTwo`,
  `not_isContinuousBessel_const_volume_finTwo`.

## References

* Abdelilah Karara, Mohamed Rossafi, *Continuous K-biframes in Hilbert spaces*, arXiv:2402.16573
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Continuous K-frames -/

section ContinuousKFrames

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

section Defs

variable (𝕜) (μ : Measure Ω)

/-- `X : Ω → H` is a continuous `(A, B)`-`K`-frame if `0 < A ≤ B`, `X` is weakly measurable, and
`A * ‖K.adjoint f‖ ^ 2 ≤ ∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2` with integrable integrand. -/
@[expose]
def IsContinuousKFrameWithBounds (X : Ω → H) (K : H →L[𝕜] H) (A B : ℝ) : Prop :=
  IsWeaklyMeasurableInner 𝕜 X ∧ IsContinuousLFrameWithBounds 𝕜 μ K X A B

/-- Definitional equation for `InnerProductSpace.IsContinuousKFrameWithBounds`. -/
theorem isContinuousKFrameWithBounds_def (X : Ω → H) (K : H →L[𝕜] H) (A B : ℝ) :
    IsContinuousKFrameWithBounds 𝕜 μ X K A B = (0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      ∀ f : H, Integrable (fun ω ↦ ‖⟪X ω, f⟫_𝕜‖ ^ 2) μ ∧
        A * ‖K.adjoint f‖ ^ 2 ≤ (∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ) ∧
        (∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2) := by
  apply propext
  change IsWeaklyMeasurableInner 𝕜 X ∧ IsContinuousLFrameWithBounds 𝕜 μ K X A B ↔ _
  rw [isContinuousLFrameWithBounds_iff]
  tauto

/-- `X : Ω → H` is a continuous `K`-frame if it admits `K`-frame bounds `(A, B)`. -/
@[expose]
def IsContinuousKFrame (X : Ω → H) (K : H →L[𝕜] H) : Prop :=
  ∃ A B, IsContinuousKFrameWithBounds 𝕜 μ X K A B

/-- Definitional equation for `InnerProductSpace.IsContinuousKFrame`. -/
theorem isContinuousKFrame_def (X : Ω → H) (K : H →L[𝕜] H) :
    IsContinuousKFrame 𝕜 μ X K = (∃ A B, IsContinuousKFrameWithBounds 𝕜 μ X K A B) := rfl

end Defs

variable {μ : Measure Ω} {X : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}

/-- Characterization of `isContinuousKFrameWithBounds_iff`. -/
@[simp, grind =] theorem isContinuousKFrameWithBounds_iff :
    IsContinuousKFrameWithBounds 𝕜 μ X K A B ↔ 0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      ∀ f : H, Integrable (fun ω ↦ ‖⟪X ω, f⟫_𝕜‖ ^ 2) μ ∧
        A * ‖K.adjoint f‖ ^ 2 ≤ (∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ) ∧
        (∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := by
  rw [isContinuousKFrameWithBounds_def]

/-- Strict positivity of the lower continuous `K`-frame bound `A`. -/
theorem IsContinuousKFrameWithBounds.lower_pos
    (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) : 0 < A := h.2.lower_pos

/-- Ordering `A ≤ B` for a continuous `K`-frame. -/
theorem IsContinuousKFrameWithBounds.le
    (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) : A ≤ B := h.2.le

/-- Strict positivity of the upper continuous `K`-frame bound `B`. -/
theorem IsContinuousKFrameWithBounds.upper_pos (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) :
    0 < B := h.2.upper_pos

/-- Weak measurability of a continuous `K`-frame. -/
theorem IsContinuousKFrameWithBounds.weaklyMeasurable
    (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) : IsWeaklyMeasurableInner 𝕜 X := h.1

/-- Integrability of `ω ↦ ‖⟪X ω, f⟫_𝕜‖ ^ 2` for a continuous `K`-frame. -/
theorem IsContinuousKFrameWithBounds.integrable (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B)
    (f : H) : Integrable (fun ω ↦ ‖⟪X ω, f⟫_𝕜‖ ^ 2) μ := h.2.integrable f

/-- Lower continuous `K`-frame bound `A * ‖K.adjoint f‖ ^ 2 ≤ ∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem IsContinuousKFrameWithBounds.lower_bound (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B)
    (f : H) : A * ‖K.adjoint f‖ ^ 2 ≤ ∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ := h.2.lower_le f

/-- Upper continuous `K`-frame bound `∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2`. -/
theorem IsContinuousKFrameWithBounds.upper_bound (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B)
    (f : H) : (∫ ω, ‖⟪X ω, f⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := h.2.le_upper f

/-- Monotonicity of continuous `K`-frame bounds under widening `[A, B] ⊆ [A', B']`. -/
theorem IsContinuousKFrameWithBounds.mono {A' B' : ℝ}
    (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') : IsContinuousKFrameWithBounds 𝕜 μ X K A' B' :=
  ⟨h.1, h.2.mono hA' hAA' hBB'⟩

/-- Every continuous `(A, B)`-`K`-frame is continuous `B`-Bessel. -/
theorem IsContinuousKFrameWithBounds.isContinuousBesselWithBound
    (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) : IsContinuousBesselWithBound 𝕜 μ X B :=
  h.2.isContinuousBesselWithBound

/-- Every continuous `(A, B)`-`K`-frame satisfies `IsContinuousLFrameWithBounds`. -/
theorem IsContinuousKFrameWithBounds.isContinuousLFrameWithBounds
    (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) : IsContinuousLFrameWithBounds 𝕜 μ K X A B :=
  h.2

/-- Every continuous `(A, B)`-`K`-frame is a continuous `K`-frame. -/
theorem IsContinuousKFrameWithBounds.isContinuousKFrame
    (h : IsContinuousKFrameWithBounds 𝕜 μ X K A B) : IsContinuousKFrame 𝕜 μ X K := ⟨A, B, h⟩

/-- Characterization of `isContinuousKFrame_iff`. -/
@[simp, grind =] theorem isContinuousKFrame_iff :
    IsContinuousKFrame 𝕜 μ X K ↔ ∃ A B, IsContinuousKFrameWithBounds 𝕜 μ X K A B := Iff.rfl

/-- Every continuous `K`-frame is continuous Bessel. -/
theorem IsContinuousKFrame.isContinuousBessel (h : IsContinuousKFrame 𝕜 μ X K) :
    IsContinuousBessel 𝕜 μ X :=
  let ⟨_, _, hB⟩ := h; hB.isContinuousBesselWithBound.isContinuousBessel

/-- Every continuous `K`-frame is a continuous `L`-frame. -/
theorem IsContinuousKFrame.isContinuousLFrame (h : IsContinuousKFrame 𝕜 μ X K) :
    IsContinuousLFrame 𝕜 μ K X :=
  let ⟨_, _, hB⟩ := h; hB.isContinuousLFrameWithBounds.isContinuousLFrame

end ContinuousKFrames

/-! ### Continuous biframes -/

section ContinuousBiframes

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

section Defs

variable (𝕜) (μ : Measure Ω)

/-- `(X, Y)` is a continuous biframe Bessel pair with bound `B` (`0 ≤ B`), weakly measurable
components, and integrable `⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜` with real integral `≤ B * ‖f‖ ^ 2`. -/
@[expose]
def IsContinuousKBiframeBesselWithBound (X Y : Ω → H) (B : ℝ) : Prop :=
  0 ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧ IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H,
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
    ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
    RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsContinuousKBiframeBesselWithBound`. -/
theorem isContinuousKBiframeBesselWithBound_def (X Y : Ω → H) (B : ℝ) :
    IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B = (0 ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
        ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
        RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

/-- `(X, Y)` is a continuous `(A, B)`-biframe (`0 < A ≤ B`), weakly measurable components, and
integrable `⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜` with real integral in `[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]`. -/
@[expose]
def IsContinuousBiframeWithBounds (X Y : Ω → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧ IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H,
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
    ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
    A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ∧
    RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsContinuousBiframeWithBounds`. -/
theorem isContinuousBiframeWithBounds_def (X Y : Ω → H) (A B : ℝ) :
    IsContinuousBiframeWithBounds 𝕜 μ X Y A B = (0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
        ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
        A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ∧
        RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

/-- `(X, Y)` is a continuous biframe wrt `μ` if it admits biframe bounds `(A, B)`. -/
@[expose]
def IsContinuousBiframe (X Y : Ω → H) : Prop := ∃ A B, IsContinuousBiframeWithBounds 𝕜 μ X Y A B

/-- Definitional equation for `InnerProductSpace.IsContinuousBiframe`. -/
theorem isContinuousBiframe_def (X Y : Ω → H) :
    IsContinuousBiframe 𝕜 μ X Y = (∃ A B, IsContinuousBiframeWithBounds 𝕜 μ X Y A B) := rfl

/-- An `A`-tight continuous biframe is a continuous `(A, A)`-biframe. -/
@[expose]
def IsTightContinuousBiframeWithBound (X Y : Ω → H) (A : ℝ) : Prop :=
  IsContinuousBiframeWithBounds 𝕜 μ X Y A A

/-- Definitional equation for `InnerProductSpace.IsTightContinuousBiframeWithBound`. -/
theorem isTightContinuousBiframeWithBound_def (X Y : Ω → H) (A : ℝ) :
    IsTightContinuousBiframeWithBound 𝕜 μ X Y A = IsContinuousBiframeWithBounds 𝕜 μ X Y A A := rfl

/-- `(X, Y)` is a tight continuous biframe if it is `A`-tight for some `A`. -/
@[expose]
def IsTightContinuousBiframe (X Y : Ω → H) : Prop :=
  ∃ A, IsTightContinuousBiframeWithBound 𝕜 μ X Y A

/-- Definitional equation for `InnerProductSpace.IsTightContinuousBiframe`. -/
theorem isTightContinuousBiframe_def (X Y : Ω → H) :
    IsTightContinuousBiframe 𝕜 μ X Y = (∃ A, IsTightContinuousBiframeWithBound 𝕜 μ X Y A) := rfl

/-- A Parseval continuous biframe is a continuous `(1, 1)`-biframe. -/
@[expose]
def IsParsevalContinuousBiframe (X Y : Ω → H) : Prop := IsContinuousBiframeWithBounds 𝕜 μ X Y 1 1

/-- Definitional equation for `InnerProductSpace.IsParsevalContinuousBiframe`. -/
theorem isParsevalContinuousBiframe_def (X Y : Ω → H) :
    IsParsevalContinuousBiframe 𝕜 μ X Y = IsContinuousBiframeWithBounds 𝕜 μ X Y 1 1 := rfl

end Defs

variable {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}

/-- Characterization of `isContinuousKBiframeBesselWithBound_iff`. -/
@[simp, grind =] theorem isContinuousKBiframeBesselWithBound_iff :
    IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B ↔ 0 ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
        ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
        RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Nonnegativity of the biframe Bessel bound `B`. -/
theorem IsContinuousKBiframeBesselWithBound.nonneg
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B) : 0 ≤ B := h.1

/-- Weak measurability of the left family in a biframe Bessel pair. -/
theorem IsContinuousKBiframeBesselWithBound.weaklyMeasurable_left
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B) : IsWeaklyMeasurableInner 𝕜 X := h.2.1

/-- Weak measurability of the right family in a biframe Bessel pair. -/
theorem IsContinuousKBiframeBesselWithBound.weaklyMeasurable_right
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B) : IsWeaklyMeasurableInner 𝕜 Y := h.2.2.1

/-- Integrability of the biframe integrand for a biframe Bessel pair. -/
theorem IsContinuousKBiframeBesselWithBound.integrable
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B) (f : H) :
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ := (h.2.2.2 f).1

/-- Real-valuedness of the biframe integral for a biframe Bessel pair. -/
theorem IsContinuousKBiframeBesselWithBound.re_integral_eq
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B) (f : H) :
    ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) =
      ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ := (h.2.2.2 f).2.1

/-- Upper bound for a biframe Bessel pair. -/
theorem IsContinuousKBiframeBesselWithBound.upper_bound
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B) (f : H) :
    RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := (h.2.2.2 f).2.2

/-- Monotonicity of the biframe Bessel bound under `B ≤ B'`. -/
theorem IsContinuousKBiframeBesselWithBound.mono {B' : ℝ}
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B) (hBB' : B ≤ B') :
    IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B' :=
  ⟨h.nonneg.trans hBB', h.weaklyMeasurable_left, h.weaklyMeasurable_right, fun f ↦
    ⟨h.integrable f, h.re_integral_eq f,
      (h.upper_bound f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- Characterization of `isContinuousBiframeWithBounds_iff`. -/
@[simp, grind =] theorem isContinuousBiframeWithBounds_iff :
    IsContinuousBiframeWithBounds 𝕜 μ X Y A B ↔ 0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
        ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
        A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ∧
        RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Strict positivity of the lower continuous biframe bound `A`. -/
theorem IsContinuousBiframeWithBounds.lower_pos
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) : 0 < A := h.1

/-- Ordering `A ≤ B` for a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.le
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) : A ≤ B := h.2.1

/-- Strict positivity of the upper continuous biframe bound `B`. -/
theorem IsContinuousBiframeWithBounds.upper_pos
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) : 0 < B := h.lower_pos.trans_le h.le

/-- Weak measurability of the left family in a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.weaklyMeasurable_left
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) : IsWeaklyMeasurableInner 𝕜 X := h.2.2.1

/-- Weak measurability of the right family in a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.weaklyMeasurable_right
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) : IsWeaklyMeasurableInner 𝕜 Y := h.2.2.2.1

/-- Integrability of the biframe integrand for a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.integrable (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B)
    (f : H) : Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ := (h.2.2.2.2 f).1

/-- Real-valuedness of the biframe integral for a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.re_integral_eq
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) (f : H) :
    ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) =
      ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ := (h.2.2.2.2 f).2.1

/-- Lower bound for a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.lower_bound (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B)
    (f : H) : A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) := (h.2.2.2.2 f).2.2.1

/-- Upper bound for a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.upper_bound (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B)
    (f : H) : RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := (h.2.2.2.2 f).2.2.2

/-- Monotonicity of continuous biframe bounds under widening `[A, B] ⊆ [A', B']`. -/
theorem IsContinuousBiframeWithBounds.mono {A' B' : ℝ}
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') : IsContinuousBiframeWithBounds 𝕜 μ X Y A' B' :=
  ⟨hA', hAA'.trans (h.le.trans hBB'), h.weaklyMeasurable_left, h.weaklyMeasurable_right, fun f ↦
    ⟨h.integrable f, h.re_integral_eq f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖f‖)).trans (h.lower_bound f),
      (h.upper_bound f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- Every continuous `(A, B)`-biframe is a `B`-biframe Bessel pair. -/
theorem IsContinuousBiframeWithBounds.isContinuousKBiframeBesselWithBound
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) :
    IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B :=
  ⟨h.upper_pos.le, h.weaklyMeasurable_left, h.weaklyMeasurable_right, fun f ↦
    ⟨h.integrable f, h.re_integral_eq f, h.upper_bound f⟩⟩

/-- Every continuous `(A, B)`-biframe is a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.isContinuousBiframe
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) : IsContinuousBiframe 𝕜 μ X Y := ⟨A, B, h⟩

/-- Characterization of `isContinuousBiframe_iff`. -/
@[simp, grind =] theorem isContinuousBiframe_iff :
    IsContinuousBiframe 𝕜 μ X Y ↔ ∃ A B, IsContinuousBiframeWithBounds 𝕜 μ X Y A B := Iff.rfl

/-- Characterization of `isTightContinuousBiframeWithBound_iff`. -/
@[simp, grind =] theorem isTightContinuousBiframeWithBound_iff :
    IsTightContinuousBiframeWithBound 𝕜 μ X Y A ↔
      IsContinuousBiframeWithBounds 𝕜 μ X Y A A := Iff.rfl

/-- Scalar integral equality for an `A`-tight continuous biframe. -/
theorem IsTightContinuousBiframeWithBound.integral_eq
    (h : IsTightContinuousBiframeWithBound 𝕜 μ X Y A) (f : H) :
    ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ = ((A * ‖f‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← h.re_integral_eq f, le_antisymm (h.upper_bound f) (h.lower_bound f)]

/-- Characterization of `isTightContinuousBiframe_iff`. -/
@[simp, grind =] theorem isTightContinuousBiframe_iff :
    IsTightContinuousBiframe 𝕜 μ X Y ↔ ∃ A, IsTightContinuousBiframeWithBound 𝕜 μ X Y A := Iff.rfl

/-- Characterization of `isParsevalContinuousBiframe_iff`. -/
@[simp, grind =] theorem isParsevalContinuousBiframe_iff :
    IsParsevalContinuousBiframe 𝕜 μ X Y ↔ IsContinuousBiframeWithBounds 𝕜 μ X Y 1 1 := Iff.rfl

/-- A pair `(X, Y)` is a Parseval continuous biframe iff it is `1`-tight. -/
theorem isParsevalContinuousBiframe_iff_tight_one :
    IsParsevalContinuousBiframe 𝕜 μ X Y ↔ IsTightContinuousBiframeWithBound 𝕜 μ X Y 1 := Iff.rfl

/-- Parseval biframe integral identity. -/
theorem IsParsevalContinuousBiframe.integral_eq (h : IsParsevalContinuousBiframe 𝕜 μ X Y)
    (f : H) : ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ = ((‖f‖ ^ 2 : ℝ) : 𝕜) := by
  simpa using IsTightContinuousBiframeWithBound.integral_eq h f

end ContinuousBiframes

/-! ### Continuous K-biframes -/

section ContinuousKBiframes

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

section Defs

variable (𝕜) (μ : Measure Ω)

/-- `(X, Y)` is a continuous `(A, B)`-`K`-biframe (`0 < A ≤ B`), weakly measurable components,
and integrable `⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜` with real integral in `[A * ‖K† f‖ ^ 2, B * ‖f‖ ^ 2]`. -/
@[expose]
def IsContinuousKBiframeWithBounds (X Y : Ω → H) (K : H →L[𝕜] H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧ IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H,
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
    ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
    A * ‖K.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ∧
    RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsContinuousKBiframeWithBounds`. -/
theorem isContinuousKBiframeWithBounds_def (X Y : Ω → H) (K : H →L[𝕜] H) (A B : ℝ) :
    IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B = (0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
        ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
        A * ‖K.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ∧
        RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

/-- `(X, Y)` is a continuous `K`-biframe if it admits `K`-biframe bounds `(A, B)`. -/
@[expose]
def IsContinuousKBiframe (X Y : Ω → H) (K : H →L[𝕜] H) : Prop :=
  ∃ A B, IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B

/-- Definitional equation for `InnerProductSpace.IsContinuousKBiframe`. -/
theorem isContinuousKBiframe_def (X Y : Ω → H) (K : H →L[𝕜] H) :
    IsContinuousKBiframe 𝕜 μ X Y K = (∃ A B, IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) := rfl

/-- An `A`-tight continuous `K`-biframe is a continuous `(A, A)`-`K`-biframe. -/
@[expose]
def IsTightContinuousKBiframeWithBound (X Y : Ω → H) (K : H →L[𝕜] H) (A : ℝ) : Prop :=
  IsContinuousKBiframeWithBounds 𝕜 μ X Y K A A

/-- Definitional equation for `InnerProductSpace.IsTightContinuousKBiframeWithBound`. -/
theorem isTightContinuousKBiframeWithBound_def (X Y : Ω → H) (K : H →L[𝕜] H) (A : ℝ) :
    IsTightContinuousKBiframeWithBound 𝕜 μ X Y K A =
      IsContinuousKBiframeWithBounds 𝕜 μ X Y K A A := rfl

/-- `(X, Y)` is a tight continuous `K`-biframe if it is `A`-tight for some `A`. -/
@[expose]
def IsTightContinuousKBiframe (X Y : Ω → H) (K : H →L[𝕜] H) : Prop :=
  ∃ A, IsTightContinuousKBiframeWithBound 𝕜 μ X Y K A

/-- Definitional equation for `InnerProductSpace.IsTightContinuousKBiframe`. -/
theorem isTightContinuousKBiframe_def (X Y : Ω → H) (K : H →L[𝕜] H) :
    IsTightContinuousKBiframe 𝕜 μ X Y K =
      (∃ A, IsTightContinuousKBiframeWithBound 𝕜 μ X Y K A) := rfl

/-- A Parseval continuous `K`-biframe is a continuous `(1, 1)`-`K`-biframe. -/
@[expose]
def IsParsevalContinuousKBiframe (X Y : Ω → H) (K : H →L[𝕜] H) : Prop :=
  IsContinuousKBiframeWithBounds 𝕜 μ X Y K 1 1

/-- Definitional equation for `InnerProductSpace.IsParsevalContinuousKBiframe`. -/
theorem isParsevalContinuousKBiframe_def (X Y : Ω → H) (K : H →L[𝕜] H) :
    IsParsevalContinuousKBiframe 𝕜 μ X Y K = IsContinuousKBiframeWithBounds 𝕜 μ X Y K 1 1 := rfl

end Defs

variable {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}

/-- Characterization of `isContinuousKBiframeWithBounds_iff`. -/
@[simp, grind =] theorem isContinuousKBiframeWithBounds_iff :
    IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B ↔ 0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧
      IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
        ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
        A * ‖K.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ∧
        RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Strict positivity of the lower continuous `K`-biframe bound `A`. -/
theorem IsContinuousKBiframeWithBounds.lower_pos
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) : 0 < A := h.1

/-- Ordering `A ≤ B` for a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.le
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) : A ≤ B := h.2.1

/-- Strict positivity of the upper continuous `K`-biframe bound `B`. -/
theorem IsContinuousKBiframeWithBounds.upper_pos
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) : 0 < B := h.lower_pos.trans_le h.le

/-- Weak measurability of the left family in a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.weaklyMeasurable_left
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) : IsWeaklyMeasurableInner 𝕜 X := h.2.2.1

/-- Weak measurability of the right family in a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.weaklyMeasurable_right
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) : IsWeaklyMeasurableInner 𝕜 Y := h.2.2.2.1

/-- Integrability of the biframe integrand for a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.integrable
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) (f : H) :
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ := (h.2.2.2.2 f).1

/-- Real-valuedness of the biframe integral for a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.re_integral_eq
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) (f : H) :
    ((RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) : ℝ) : 𝕜) =
      ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ := (h.2.2.2.2 f).2.1

/-- Lower bound for a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.lower_bound
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) (f : H) :
    A * ‖K.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) := (h.2.2.2.2 f).2.2.1

/-- Upper bound for a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.upper_bound
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) (f : H) :
    RCLike.re (∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := (h.2.2.2.2 f).2.2.2

/-- Monotonicity of continuous `K`-biframe bounds under widening `[A, B] ⊆ [A', B']`. -/
theorem IsContinuousKBiframeWithBounds.mono {A' B' : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A' B' :=
  ⟨hA', hAA'.trans (h.le.trans hBB'), h.weaklyMeasurable_left, h.weaklyMeasurable_right, fun f ↦
    ⟨h.integrable f, h.re_integral_eq f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖K.adjoint f‖)).trans (h.lower_bound f),
      (h.upper_bound f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- Every continuous `(A, B)`-`K`-biframe is a `B`-biframe Bessel pair. -/
theorem IsContinuousKBiframeWithBounds.isContinuousKBiframeBesselWithBound
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) :
    IsContinuousKBiframeBesselWithBound 𝕜 μ X Y B :=
  ⟨h.upper_pos.le, h.weaklyMeasurable_left, h.weaklyMeasurable_right, fun f ↦
    ⟨h.integrable f, h.re_integral_eq f, h.upper_bound f⟩⟩

/-- Every continuous `(A, B)`-`K`-biframe is a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.isContinuousKBiframe
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) : IsContinuousKBiframe 𝕜 μ X Y K := ⟨A, B, h⟩

/-- Characterization of `isContinuousKBiframe_iff`. -/
@[simp, grind =] theorem isContinuousKBiframe_iff :
    IsContinuousKBiframe 𝕜 μ X Y K ↔ ∃ A B, IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B := Iff.rfl

/-- Characterization of `isTightContinuousKBiframeWithBound_iff`. -/
@[simp, grind =] theorem isTightContinuousKBiframeWithBound_iff :
    IsTightContinuousKBiframeWithBound 𝕜 μ X Y K A ↔
      IsContinuousKBiframeWithBounds 𝕜 μ X Y K A A := Iff.rfl

/-- Characterization of `isTightContinuousKBiframe_iff`. -/
@[simp, grind =] theorem isTightContinuousKBiframe_iff : IsTightContinuousKBiframe 𝕜 μ X Y K ↔
    ∃ A, IsTightContinuousKBiframeWithBound 𝕜 μ X Y K A := Iff.rfl

/-- Characterization of `isParsevalContinuousKBiframe_iff`. -/
@[simp, grind =] theorem isParsevalContinuousKBiframe_iff :
    IsParsevalContinuousKBiframe 𝕜 μ X Y K ↔ IsContinuousKBiframeWithBounds 𝕜 μ X Y K 1 1 := Iff.rfl

end ContinuousKBiframes

/-! ### Controlled and two-controlled continuous frames and K-frames -/

section ControlledContinuousFrames

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

section Defs

variable (𝕜) (μ : Measure Ω)

/-- `X : Ω → H` is a `P`-controlled `(A, B)`-frame if `(X, P ∘ X)` is a `(A, B)`-biframe. -/
@[expose]
def IsControlledContinuousFrameWithBounds (X : Ω → H) (P : H →L[𝕜] H) (A B : ℝ) : Prop :=
  IsContinuousBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) A B

/-- Definitional equation for `InnerProductSpace.IsControlledContinuousFrameWithBounds`. -/
theorem isControlledContinuousFrameWithBounds_def (X : Ω → H) (P : H →L[𝕜] H) (A B : ℝ) :
    IsControlledContinuousFrameWithBounds 𝕜 μ X P A B =
      IsContinuousBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) A B := rfl

/-- `X : Ω → H` is a `P`-controlled continuous frame if it admits bounds `(A, B)`. -/
@[expose]
def IsControlledContinuousFrame (X : Ω → H) (P : H →L[𝕜] H) : Prop :=
  ∃ A B, IsControlledContinuousFrameWithBounds 𝕜 μ X P A B

/-- Definitional equation for `InnerProductSpace.IsControlledContinuousFrame`. -/
theorem isControlledContinuousFrame_def (X : Ω → H) (P : H →L[𝕜] H) :
    IsControlledContinuousFrame 𝕜 μ X P =
      (∃ A B, IsControlledContinuousFrameWithBounds 𝕜 μ X P A B) := rfl

/-- `X : Ω → H` is `(P, Q)`-controlled `(A, B)`-frame if `(P ∘ X, Q ∘ X)` is `(A, B)`-biframe. -/
@[expose]
def IsTwoControlledContinuousFrameWithBounds (X : Ω → H) (P Q : H →L[𝕜] H) (A B : ℝ) : Prop :=
  IsContinuousBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) A B

/-- Definitional equation for `InnerProductSpace.IsTwoControlledContinuousFrameWithBounds`. -/
theorem isTwoControlledContinuousFrameWithBounds_def (X : Ω → H) (P Q : H →L[𝕜] H) (A B : ℝ) :
    IsTwoControlledContinuousFrameWithBounds 𝕜 μ X P Q A B =
      IsContinuousBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) A B := rfl

/-- `X : Ω → H` is a `(P, Q)`-controlled continuous frame if it admits bounds `(A, B)`. -/
@[expose]
def IsTwoControlledContinuousFrame (X : Ω → H) (P Q : H →L[𝕜] H) : Prop :=
  ∃ A B, IsTwoControlledContinuousFrameWithBounds 𝕜 μ X P Q A B

/-- Definitional equation for `InnerProductSpace.IsTwoControlledContinuousFrame`. -/
theorem isTwoControlledContinuousFrame_def (X : Ω → H) (P Q : H →L[𝕜] H) :
    IsTwoControlledContinuousFrame 𝕜 μ X P Q =
      (∃ A B, IsTwoControlledContinuousFrameWithBounds 𝕜 μ X P Q A B) := rfl

end Defs

variable {μ : Measure Ω} {X : Ω → H} {P Q : H →L[𝕜] H} {A B : ℝ}

/-- Characterization of `isControlledContinuousFrameWithBounds_iff`. -/
@[simp, grind =] theorem isControlledContinuousFrameWithBounds_iff :
    IsControlledContinuousFrameWithBounds 𝕜 μ X P A B ↔
      IsContinuousBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) A B := Iff.rfl

/-- Characterization of `isControlledContinuousFrame_iff`. -/
@[simp, grind =] theorem isControlledContinuousFrame_iff : IsControlledContinuousFrame 𝕜 μ X P ↔
    ∃ A B, IsControlledContinuousFrameWithBounds 𝕜 μ X P A B := Iff.rfl

/-- Characterization of `isTwoControlledContinuousFrameWithBounds_iff`. -/
@[simp, grind =] theorem isTwoControlledContinuousFrameWithBounds_iff :
    IsTwoControlledContinuousFrameWithBounds 𝕜 μ X P Q A B ↔
      IsContinuousBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) A B := Iff.rfl

/-- Characterization of `isTwoControlledContinuousFrame_iff`. -/
@[simp, grind =] theorem isTwoControlledContinuousFrame_iff :
    IsTwoControlledContinuousFrame 𝕜 μ X P Q ↔
      ∃ A B, IsTwoControlledContinuousFrameWithBounds 𝕜 μ X P Q A B := Iff.rfl

end ControlledContinuousFrames

section ControlledContinuousKFrames

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

section Defs

variable (𝕜) (μ : Measure Ω)

/-- `X : Ω → H` is a `P`-controlled `(A, B)`-`K`-frame if `(X, P ∘ X)` is a `(A, B)`-`K`-biframe. -/
@[expose]
def IsControlledContinuousKFrameWithBounds (X : Ω → H) (P K : H →L[𝕜] H) (A B : ℝ) : Prop :=
  IsContinuousKBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) K A B

/-- Definitional equation for `InnerProductSpace.IsControlledContinuousKFrameWithBounds`. -/
theorem isControlledContinuousKFrameWithBounds_def (X : Ω → H) (P K : H →L[𝕜] H) (A B : ℝ) :
    IsControlledContinuousKFrameWithBounds 𝕜 μ X P K A B =
      IsContinuousKBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) K A B := rfl

/-- `X` is a `(P, Q)`-controlled `(A, B)`-`K`-frame if `(P ∘ X, Q ∘ X)` is a `K`-biframe. -/
@[expose]
def IsTwoControlledContinuousKFrameWithBounds (X : Ω → H) (P Q K : H →L[𝕜] H) (A B : ℝ) : Prop :=
  IsContinuousKBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) K A B

/-- Definitional equation for `InnerProductSpace.IsTwoControlledContinuousKFrameWithBounds`. -/
theorem isTwoControlledContinuousKFrameWithBounds_def (X : Ω → H) (P Q K : H →L[𝕜] H)
    (A B : ℝ) : IsTwoControlledContinuousKFrameWithBounds 𝕜 μ X P Q K A B =
      IsContinuousKBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) K A B := rfl

end Defs

variable {μ : Measure Ω} {X : Ω → H} {P Q K : H →L[𝕜] H} {A B : ℝ}

/-- Characterization of `isControlledContinuousKFrameWithBounds_iff`. -/
@[simp, grind =] theorem isControlledContinuousKFrameWithBounds_iff :
    IsControlledContinuousKFrameWithBounds 𝕜 μ X P K A B ↔
      IsContinuousKBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) K A B := Iff.rfl

/-- Characterization of `isTwoControlledContinuousKFrameWithBounds_iff`. -/
@[simp, grind =] theorem isTwoControlledContinuousKFrameWithBounds_iff :
    IsTwoControlledContinuousKFrameWithBounds 𝕜 μ X P Q K A B ↔
      IsContinuousKBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) K A B := Iff.rfl

end ControlledContinuousKFrames

/-! ### Bridges between frames, biframes, controlled frames, `ComplexOrder`, and surjective `K` -/

section Bridges

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {P Q : H →L[𝕜] H} {A B : ℝ}

omit [MeasurableSpace Ω] in
private lemma inner_mul_inner_self_eq (X : Ω → H) (f : H) :
    (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, X ω⟫_𝕜) = fun ω ↦ ((‖⟪X ω, f⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  ext ω; rw [← inner_conj_symm f (X ω), RCLike.mul_conj]; norm_cast

private lemma integrable_ofReal_iff (g : Ω → ℝ) :
    Integrable (fun ω ↦ (g ω : 𝕜)) μ ↔ Integrable g μ :=
  ⟨fun h ↦ by simpa [RCLike.ofReal_re] using h.re, fun h ↦ h.ofReal⟩

/-- Diagonal specialization: a biframe Bessel pair `(X, X)` is a weakly measurable continuous
Bessel family. -/
theorem isContinuousKBiframeBesselWithBound_self_iff :
    IsContinuousKBiframeBesselWithBound 𝕜 μ X X B ↔
      IsWeaklyMeasurableInner 𝕜 X ∧ IsContinuousBesselWithBound 𝕜 μ X B := by
  simp only [isContinuousKBiframeBesselWithBound_iff, isContinuousBesselWithBound_iff,
    and_self_left, inner_mul_inner_self_eq, integrable_ofReal_iff, integral_ofReal,
    RCLike.ofReal_re, true_and]
  tauto

/-- Projection from a diagonal biframe Bessel pair `(X, X)` to `IsContinuousBesselWithBound`. -/
theorem IsContinuousKBiframeBesselWithBound.isContinuousBesselWithBound
    (h : IsContinuousKBiframeBesselWithBound 𝕜 μ X X B) : IsContinuousBesselWithBound 𝕜 μ X B :=
  (isContinuousKBiframeBesselWithBound_self_iff.mp h).2

/-- Diagonal specialization: `(X, X)` is a `(A, B)`-biframe iff `X` is a weakly measurable
`(A, B)`-frame. -/
theorem isContinuousBiframeWithBounds_self_iff :
    IsContinuousBiframeWithBounds 𝕜 μ X X A B ↔
      IsWeaklyMeasurableInner 𝕜 X ∧ IsContinuousFrameWithBounds 𝕜 μ X A B := by
  simp only [isContinuousBiframeWithBounds_iff, isContinuousFrameWithBounds_iff, and_self_left,
    inner_mul_inner_self_eq, integrable_ofReal_iff, integral_ofReal, RCLike.ofReal_re, true_and]
  tauto

/-- Diagonal specialization: `(X, X)` is a continuous biframe iff `X` is a weakly measurable
continuous frame. -/
theorem isContinuousBiframe_self_iff :
    IsContinuousBiframe 𝕜 μ X X ↔ IsWeaklyMeasurableInner 𝕜 X ∧ IsContinuousFrame 𝕜 μ X := by
  simp only [isContinuousBiframe_iff, isContinuousFrame_iff, isContinuousBiframeWithBounds_self_iff]
  exact ⟨fun ⟨A, B, hX, hF⟩ ↦ ⟨hX, A, B, hF⟩, fun ⟨hX, A, B, hF⟩ ↦ ⟨A, B, hX, hF⟩⟩

/-- Bridge from `IsControlledContinuousFrameWithBounds` to `IsContinuousBiframeWithBounds`. -/
theorem isControlledContinuousFrameWithBounds_iff_biframe :
    IsControlledContinuousFrameWithBounds 𝕜 μ X P A B ↔
      IsContinuousBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) A B := Iff.rfl

/-- Bridge from `IsTwoControlledContinuousFrameWithBounds` to `IsContinuousBiframeWithBounds`. -/
theorem isTwoControlledContinuousFrameWithBounds_iff_biframe :
    IsTwoControlledContinuousFrameWithBounds 𝕜 μ X P Q A B ↔
      IsContinuousBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) A B := Iff.rfl

/-- `1`-controlled continuous frame bounds coincide with weakly measurable continuous frame
bounds. -/
theorem isControlledContinuousFrameWithBounds_one_iff :
    IsControlledContinuousFrameWithBounds 𝕜 μ X 1 A B ↔
      IsWeaklyMeasurableInner 𝕜 X ∧ IsContinuousFrameWithBounds 𝕜 μ X A B := by
  simpa [isControlledContinuousFrameWithBounds_iff_biframe] using
    isContinuousBiframeWithBounds_self_iff

/-- `(1, Q)`-controlled continuous frame bounds coincide with `Q`-controlled bounds. -/
theorem isTwoControlledContinuousFrameWithBounds_one_left_iff :
    IsTwoControlledContinuousFrameWithBounds 𝕜 μ X 1 Q A B ↔
      IsControlledContinuousFrameWithBounds 𝕜 μ X Q A B := Iff.rfl

section ComplexOrder

open scoped ComplexOrder

private lemma re_eq_self_and_bounds_iff {z : 𝕜} {a b : ℝ} :
    (((RCLike.re z : ℝ) : 𝕜) = z ∧ a ≤ RCLike.re z ∧ RCLike.re z ≤ b) ↔
      ((a : 𝕜) ≤ z ∧ z ≤ (b : 𝕜)) := by
  refine ⟨fun ⟨hz, ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · rw [← hz]; exact ⟨RCLike.ofReal_le_ofReal.mpr ha, RCLike.ofReal_le_ofReal.mpr hb⟩
  · rw [RCLike.le_iff_re_im, RCLike.ofReal_re, RCLike.ofReal_im] at ha hb
    exact ⟨by simpa [ha.2.symm] using RCLike.re_add_im z, ha.1, hb.1⟩

/-- Under `ComplexOrder`, real-valuedness and real biframe bounds are equivalent to the two-sided
order inequality `((A * ‖f‖ ^ 2 : ℝ) : 𝕜) ≤ ∫ ... ≤ ((B * ‖f‖ ^ 2 : ℝ) : 𝕜)`. -/
theorem isContinuousBiframeWithBounds_iff_complexOrder : IsContinuousBiframeWithBounds 𝕜 μ X Y A B ↔
    0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧ IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H,
      Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
      ((A * ‖f‖ ^ 2 : ℝ) : 𝕜) ≤ ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
      ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ≤ ((B * ‖f‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [isContinuousBiframeWithBounds_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_congr_right fun _ ↦ re_eq_self_and_bounds_iff

end ComplexOrder

section CompleteBridges

variable [CompleteSpace H] {K : H →L[𝕜] H}

/-- Diagonal specialization: `(X, X)` is a `(A, B)`-`K`-biframe iff `X` is a `(A, B)`-`K`-frame. -/
theorem isContinuousKBiframeWithBounds_self_iff :
    IsContinuousKBiframeWithBounds 𝕜 μ X X K A B ↔ IsContinuousKFrameWithBounds 𝕜 μ X K A B := by
  simp only [isContinuousKBiframeWithBounds_iff, isContinuousKFrameWithBounds_iff, and_self_left,
    inner_mul_inner_self_eq, integrable_ofReal_iff, integral_ofReal, RCLike.ofReal_re, true_and]

/-- Diagonal specialization: `(X, X)` is a continuous `K`-biframe iff `X` is a `K`-frame. -/
theorem isContinuousKBiframe_self_iff :
    IsContinuousKBiframe 𝕜 μ X X K ↔ IsContinuousKFrame 𝕜 μ X K := by
  simp only [isContinuousKBiframe_iff, isContinuousKFrame_iff,
    isContinuousKBiframeWithBounds_self_iff]

/-- A continuous `(A, B)`-biframe is precisely a continuous `(A, B)`-`1`-biframe. -/
theorem isContinuousBiframeWithBounds_iff_isContinuousKBiframeWithBounds_one :
    IsContinuousBiframeWithBounds 𝕜 μ X Y A B ↔ IsContinuousKBiframeWithBounds 𝕜 μ X Y 1 A B := by
  simp [isContinuousBiframeWithBounds_iff, isContinuousKBiframeWithBounds_iff,
    ContinuousLinearMap.adjoint_one]

/-- Bridge from `IsControlledContinuousKFrameWithBounds` to `IsContinuousKBiframeWithBounds`. -/
theorem isControlledContinuousKFrameWithBounds_iff_kbiframe :
    IsControlledContinuousKFrameWithBounds 𝕜 μ X P K A B ↔
      IsContinuousKBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) K A B := Iff.rfl

/-- Bridge from `IsTwoControlledContinuousKFrameWithBounds` to `IsContinuousKBiframeWithBounds`. -/
theorem isTwoControlledContinuousKFrameWithBounds_iff_kbiframe :
    IsTwoControlledContinuousKFrameWithBounds 𝕜 μ X P Q K A B ↔
      IsContinuousKBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) K A B := Iff.rfl

section ComplexOrderK

open scoped ComplexOrder

/-- Under `ComplexOrder`, real-valuedness and real `K`-biframe bounds are equivalent to
`((A * ‖K.adjoint f‖ ^ 2 : ℝ) : 𝕜) ≤ ∫ ... ≤ ((B * ‖f‖ ^ 2 : ℝ) : 𝕜)`. -/
theorem isContinuousKBiframeWithBounds_iff_complexOrder :
    IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B ↔
      0 < A ∧ A ≤ B ∧ IsWeaklyMeasurableInner 𝕜 X ∧ IsWeaklyMeasurableInner 𝕜 Y ∧ ∀ f : H,
        Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) μ ∧
        ((A * ‖K.adjoint f‖ ^ 2 : ℝ) : 𝕜) ≤ ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ∧
        ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ ≤ ((B * ‖f‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [isContinuousKBiframeWithBounds_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_congr_right fun _ ↦ re_eq_self_and_bounds_iff

end ComplexOrderK

private lemma exists_pos_le_one_mul_norm_le_norm_adjoint_of_surjective (K : H →L[𝕜] H)
    (hK : Function.Surjective K) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ f : H, c * ‖f‖ ≤ ‖K.adjoint f‖ := by
  have hclosed : IsClosed (LinearMap.range (K : H →ₗ[𝕜] H) : Set H) :=
    LinearMap.range_eq_top.mpr hK ▸ isClosed_univ
  let e := ContinuousLinearMap.orthogonalKerEquivRange K hclosed
  let C : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1; have hC : 0 < C := by positivity
  refine ⟨min C⁻¹ 1, lt_min (inv_pos.mpr hC) zero_lt_one, min_le_right _ _, fun f ↦ ?_⟩
  by_cases hf : f = 0; · simp [hf]
  let y : LinearMap.range (K : H →ₗ[𝕜] H) := ⟨f, LinearMap.mem_range.mpr (hK f)⟩; let u := e.symm y
  have hKu : K (u : H) = f := ContinuousLinearMap.orthogonalKerEquivRange_symm_apply K hclosed y
  have hu : ‖(u : H)‖ ≤ C * ‖f‖ := (e.symm.toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg f))
  have hsq : ‖f‖ * ‖f‖ ≤ ‖f‖ * (C * ‖K.adjoint f‖) := by
    calc ‖f‖ * ‖f‖ = RCLike.re ⟪f, f⟫_𝕜 := by rw [← sq, inner_self_eq_norm_sq]
      _ = RCLike.re ⟪(u : H), K.adjoint f⟫_𝕜 := by rw [ContinuousLinearMap.adjoint_inner_right, hKu]
      _ ≤ ‖(u : H)‖ * ‖K.adjoint f‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖f‖ * (C * ‖K.adjoint f‖) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            mul_le_mul_of_nonneg_right hu (norm_nonneg (K.adjoint f))
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg f)).trans
    ((inv_mul_le_iff₀ hC).mpr (le_of_mul_le_mul_left hsq (norm_pos_iff.mpr hf)))

/-- Every continuous `K`-biframe with surjective `K` is an ordinary biframe with upper bound `B`. -/
theorem IsContinuousKBiframeWithBounds.isContinuousBiframeWithBounds_of_surjective
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) (hK : Function.Surjective K) :
    ∃ A', IsContinuousBiframeWithBounds 𝕜 μ X Y A' B := by
  obtain ⟨c, hc_pos, hc_le, hc_bound⟩ :=
    exists_pos_le_one_mul_norm_le_norm_adjoint_of_surjective K hK
  refine ⟨A * c ^ 2, mul_pos h.lower_pos (sq_pos_of_pos hc_pos),
    (mul_le_of_le_one_right h.lower_pos.le (by nlinarith)).trans h.le,
    h.weaklyMeasurable_left, h.weaklyMeasurable_right, fun f ↦
    ⟨h.integrable f, h.re_integral_eq f, ?_, h.upper_bound f⟩⟩
  have hnorm : (c * ‖f‖) ^ 2 ≤ ‖K.adjoint f‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg f)) (hc_bound f) 2
  calc A * c ^ 2 * ‖f‖ ^ 2 = A * (c * ‖f‖) ^ 2 := by ring
    _ ≤ A * ‖K.adjoint f‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm h.lower_pos.le
    _ ≤ _ := h.lower_bound f

/-- A diagonal continuous `K`-biframe `(X, X)` with surjective `K` is a continuous frame. -/
theorem IsContinuousKBiframeWithBounds.isContinuousFrameWithBounds_of_self_of_surjective
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X X K A B) (hK : Function.Surjective K) :
    ∃ A', IsWeaklyMeasurableInner 𝕜 X ∧ IsContinuousFrameWithBounds 𝕜 μ X A' B :=
  let ⟨A', hA'⟩ := h.isContinuousBiframeWithBounds_of_surjective hK
  ⟨A', isContinuousBiframeWithBounds_self_iff.mp hA'⟩

/-- A `K`-biframe `(X, P ∘ X)` with surjective `K` gives a `P`-controlled continuous frame. -/
theorem IsContinuousKBiframeWithBounds.isControlledContinuousFrameWithBounds_of_surjective
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X (fun ω ↦ P (X ω)) K A B)
    (hK : Function.Surjective K) : ∃ A', IsControlledContinuousFrameWithBounds 𝕜 μ X P A' B :=
  h.isContinuousBiframeWithBounds_of_surjective hK

/-- A `K`-biframe `(P ∘ X, Q ∘ X)` with surjective `K` gives a `(P, Q)`-controlled frame. -/
theorem IsContinuousKBiframeWithBounds.isTwoControlledContinuousFrameWithBounds_of_surjective
    (h : IsContinuousKBiframeWithBounds 𝕜 μ (fun ω ↦ P (X ω)) (fun ω ↦ Q (X ω)) K A B)
    (hK : Function.Surjective K) : ∃ A', IsTwoControlledContinuousFrameWithBounds 𝕜 μ X P Q A' B :=
  h.isContinuousBiframeWithBounds_of_surjective hK

end CompleteBridges

end Bridges

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Standard orthonormal basis `(e₀, e₁)` of `EuclideanSpace ℂ (Fin 2)` indexed by `Fin 2`. -/
@[expose]
def stdFinTwo : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

private lemma inner_stdFinTwo_zero (f : EuclideanSpace ℂ (Fin 2)) :
    ⟪stdFinTwo 0, f⟫_ℂ = f 0 := by simp [stdFinTwo, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_stdFinTwo_one (f : EuclideanSpace ℂ (Fin 2)) :
    ⟪stdFinTwo 1, f⟫_ℂ = f 1 := by simp [stdFinTwo, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_stdFinTwo_zero_one : ⟪stdFinTwo 0, stdFinTwo 1⟫_ℂ = 0 := by
  rw [inner_stdFinTwo_zero]; rfl

private lemma norm_sq_complexFinTwo (f : EuclideanSpace ℂ (Fin 2)) :
    ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- `stdFinTwo` with `Measure.count` is a Parseval continuous frame on `EuclideanSpace ℂ (Fin 2)`.
-/
theorem isParsevalContinuousFrame_stdFinTwo :
    IsParsevalContinuousFrame ℂ (Measure.count : Measure (Fin 2)) stdFinTwo := by
  rw [isParsevalContinuousFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun f ↦ ⟨Integrable.of_finite, ?_, ?_⟩⟩
  · rw [integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_two, inner_stdFinTwo_zero, inner_stdFinTwo_one, norm_sq_complexFinTwo]
  · rw [integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_two, inner_stdFinTwo_zero, inner_stdFinTwo_one, norm_sq_complexFinTwo]

/-- `(stdFinTwo, stdFinTwo)` with `Measure.count` is a Parseval continuous biframe. -/
theorem isParsevalContinuousBiframe_stdFinTwo :
    IsParsevalContinuousBiframe ℂ (Measure.count : Measure (Fin 2)) stdFinTwo stdFinTwo :=
  isContinuousBiframeWithBounds_self_iff.mpr
    ⟨fun _ ↦ measurable_of_countable _, isParsevalContinuousFrame_stdFinTwo⟩

/-- Separation witness on `EuclideanSpace ℂ (Fin 2)`: `fun _ : Fin 1 ↦ e₀` with orthogonal
projection `K = P_{e₀}` is a Parseval continuous `K`-biframe on `(X, X)` that is not a frame. -/
theorem exists_parsevalContinuousKBiframe_self_not_isContinuousFrame_finTwo :
    ∃ (X : Fin 1 → EuclideanSpace ℂ (Fin 2))
      (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsParsevalContinuousKBiframe ℂ (Measure.count : Measure (Fin 1)) X X K ∧
        ¬ IsContinuousFrame ℂ (Measure.count : Measure (Fin 1)) X := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := stdFinTwo 0
  let X : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ e₀; let K := InnerProductSpace.rankOne ℂ e₀ e₀
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, stdFinTwo, norm_sq_complexFinTwo]
    nlinarith [norm_nonneg e₀]
  have hKadj : K.adjoint = K := ((ContinuousLinearMap.eq_adjoint_iff K K).mpr fun x y ↦ by
    simp [K, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]).symm
  refine ⟨X, K, isContinuousKBiframeWithBounds_self_iff.mpr ?_, fun ⟨A, B, hAB⟩ ↦ ?_⟩
  · refine isContinuousKFrameWithBounds_iff.mpr
      ⟨zero_lt_one, le_rfl, fun _ ↦ measurable_of_countable _, fun f ↦
      ⟨Integrable.of_finite, ?_, ?_⟩⟩
    · rw [integral_fintype Integrable.of_finite]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        MeasureTheory.count_real_singleton, one_smul, hKadj, K, InnerProductSpace.rankOne_apply, X]
      rw [one_mul, norm_smul, he₀, mul_one]
    · rw [integral_fintype Integrable.of_finite]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        MeasureTheory.count_real_singleton, one_smul, one_mul, X]
      calc ‖⟪e₀, f⟫_ℂ‖ ^ 2 ≤ (‖e₀‖ * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm e₀ f) 2
        _ = ‖f‖ ^ 2 := by simp [he₀]
  · have hlo := (hAB.2.2 (stdFinTwo 1)).2.1; rw [integral_fintype (hAB.2.2 _).1] at hlo
    have h1 : ‖stdFinTwo 1‖ ^ 2 = 1 := by simp [stdFinTwo, norm_sq_complexFinTwo]
    simp only [X, e₀, inner_stdFinTwo_zero_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, smul_zero, Finset.sum_const_zero, h1, mul_one] at hlo
    linarith [hAB.1]

/-- Non-Bessel witness on `EuclideanSpace ℂ (Fin 2)`: the constant nonzero family
`fun _ : ℝ ↦ e₀` over Lebesgue `volume` is not continuous Bessel. -/
theorem not_isContinuousBessel_const_volume_finTwo : ¬ IsContinuousBessel ℂ (volume : Measure ℝ)
    (fun _ : ℝ ↦ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ))) := by
  rintro ⟨B, hB⟩; have hint := (hB.2 (WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ))).1
  have hconst : (fun _ : ℝ ↦ ‖⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ),
      WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)⟫_ℂ‖ ^ 2) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext _
    change ‖⟪stdFinTwo 0, stdFinTwo 0⟫_ℂ‖ ^ 2 = 1
    rw [inner_stdFinTwo_zero]; simp [stdFinTwo]
  rw [hconst, integrable_const_iff] at hint; rcases hint with h0 | hfin
  · exact one_ne_zero h0
  · exact absurd (@IsFiniteMeasure.measure_univ_lt_top _ _ (volume : Measure ℝ) hfin)
      (by rw [Real.volume_univ]; exact lt_irrefl ⊤)

end Witnesses

end InnerProductSpace

end
