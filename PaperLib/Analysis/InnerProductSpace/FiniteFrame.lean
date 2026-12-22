module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame.Examples
public import TauCeti.Analysis.InnerProductSpace.Frame.Function
public import TauCeti.Analysis.InnerProductSpace.Frame.Map
public import TauCeti.Analysis.InnerProductSpace.Frame.Multiplicity
public import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
public import TauCeti.Analysis.InnerProductSpace.Frame.Restriction

import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# Finite Frames, Canonical Parseval Frames, and the Casazza--Kutyniok Theorem

Finite-indexed frames in inner product spaces over `𝕜` (`[RCLike 𝕜]`), their continuous frame
operators, Loewner and spectral characterizations, canonical Parseval and canonical dual frames,
synthesis-row Euclidean geometry, and the Casazza--Kutyniok closest Parseval frame theorem.

## Main declarations & source correspondence

* `def:finite-frame-predicates`:
  `FiniteFrame.HasBounds`, `FiniteFrame.hasBounds_def`, `FiniteFrame.hasBounds_iff`,
  `FiniteFrame.HasBounds.pos_lower`, `FiniteFrame.HasBounds.lower_le_upper`,
  `FiniteFrame.HasBounds.pos_upper`, `FiniteFrame.HasBounds.lower_bound`,
  `FiniteFrame.HasBounds.upper_bound`, `FiniteFrame.HasBounds.mono`,
  `FiniteFrame.IsFrame`, `FiniteFrame.isFrame_def`, `FiniteFrame.isFrame_iff`,
  `FiniteFrame.HasBounds.isFrame`,
  `FiniteFrame.IsTight`, `FiniteFrame.isTight_def`, `FiniteFrame.isTight_iff`,
  `FiniteFrame.IsTight.pos`, `FiniteFrame.IsTight.sum_norm_inner_sq`,
  `FiniteFrame.IsTight.hasBounds`, `FiniteFrame.isTight_iff_hasBounds_self`,
  `FiniteFrame.IsTight.isFrame`,
  `FiniteFrame.IsParseval`, `FiniteFrame.isParseval_def`, `FiniteFrame.isParseval_iff`,
  `FiniteFrame.isParseval_iff_isTight_one`, `FiniteFrame.IsParseval.isTight`,
  `FiniteFrame.IsParseval.hasBounds`, `FiniteFrame.IsParseval.isFrame`,
  `FiniteFrame.hasBounds_iff_isHilbertFrame`, `FiniteFrame.isTight_iff_isTightFrame`,
  `FiniteFrame.isParseval_iff_isParsevalFrame`,
  `FiniteFrame.frameSet`, `FiniteFrame.frameSet_def`, `FiniteFrame.mem_frameSet_iff`,
  `FiniteFrame.frameBoundsSet`, `FiniteFrame.frameBoundsSet_def`,
  `FiniteFrame.mem_frameBoundsSet_iff`, `FiniteFrame.frameBoundsSet_subset_frameSet`,
  `FiniteFrame.frameBoundsSet_mono`.
* `thm:finite-frame-operator`:
  `FiniteFrame.frameOp`, `FiniteFrame.frameOp_def`, `FiniteFrame.frameOp_apply`,
  `FiniteFrame.toLinearMap_frameOp`, `FiniteFrame.inner_frameOp_left`,
  `FiniteFrame.inner_frameOp_right`, `FiniteFrame.re_inner_frameOp_self`,
  `FiniteFrame.isSymmetric_frameOp`, `FiniteFrame.frameOp_orthonormalBasis`,
  `FiniteFrame.isParseval_orthonormalBasis`, `FiniteFrame.isSelfAdjoint_frameOp`,
  `FiniteFrame.adjoint_frameOp`, `FiniteFrame.isPositive_frameOp`, `FiniteFrame.frameOp_nonneg`,
  `FiniteFrame.frameOp_map_clm`, `FiniteFrame.hasBounds_iff_loewner`,
  `FiniteFrame.isFrame_iff_isStrictlyPositive_frameOp`,
  `FiniteFrame.isTight_iff_frameOp_eq_smul_one`, `FiniteFrame.isParseval_iff_frameOp_eq_one`,
  `FiniteFrame.HasBounds.opNorm_frameOp_le`, `FiniteFrame.isFrame_iff_span_range_eq_top`,
  `FiniteFrame.hasBounds_iff_eigenvalues`, `FiniteFrame.isFrame_iff_forall_pos_eigenvalues`,
  `FiniteFrame.IsFrame.hasBounds_inf'_sup'_eigenvalues`,
  `FiniteFrame.hasBounds_iff_le_inf'_and_sup'_le_eigenvalues`.
* `thm:canonical-parseval-and-dual`:
  `FiniteFrame.canonicalParseval`, `FiniteFrame.canonicalParseval_def`,
  `FiniteFrame.canonicalParseval_apply`,
  `FiniteFrame.canonicalDual`, `FiniteFrame.canonicalDual_def`,
  `FiniteFrame.canonicalDual_apply`, `FiniteFrame.canonicalDual_eq_invSqrt_canonicalParseval`,
  `FiniteFrame.IsFrame.frameOp_canonicalParseval`,
  `FiniteFrame.IsFrame.isParseval_canonicalParseval`,
  `FiniteFrame.IsFrame.sum_canonicalParseval_reconstruction`,
  `FiniteFrame.IsFrame.sum_canonicalParseval_inner_smul_eq_cfcSqrt`,
  `FiniteFrame.IsFrame.sum_inner_smul_canonicalParseval_eq_cfcSqrt`,
  `FiniteFrame.IsFrame.forall_sum_canonicalParseval_inner_smul_eq_self_iff`,
  `FiniteFrame.IsFrame.forall_sum_inner_smul_canonicalParseval_eq_self_iff`,
  `FiniteFrame.IsFrame.sum_canonicalDual_inner_smul`,
  `FiniteFrame.IsFrame.sum_inner_smul_canonicalDual`,
  `FiniteFrame.IsFrame.frameOp_canonicalDual`,
  `FiniteFrame.HasBounds.canonicalDual`,
  `FiniteFrame.IsFrame.isFrame_canonicalDual`,
  `FiniteFrame.IsParseval.canonicalParseval_eq_self`,
  `FiniteFrame.IsFrame.canonicalParseval_eq_self_iff`.
* `thm:casazza-kutyniok-closest-parseval`:
  `FiniteFrame.frameDist`, `FiniteFrame.frameDist_def`, `FiniteFrame.frameDist_nonneg`,
  `FiniteFrame.frameDist_self`, `FiniteFrame.frameDist_comm`, `FiniteFrame.frameDist_sq`,
  `FiniteFrame.frameDist_eq_zero_iff`, `FiniteFrame.frameDist_eq_norm_piLp`,
  `FiniteFrame.frameDist_triangle`,
  `FiniteFrame.frameRow`, `FiniteFrame.frameRow_def`, `FiniteFrame.frameRow_apply`,
  `FiniteFrame.inner_frameRow_frameRow`, `FiniteFrame.norm_frameRow_sq`,
  `FiniteFrame.frameDist_sq_eq_sum_frameRow`, `FiniteFrame.frameDist_eq_sqrt_sum_frameRow`,
  `FiniteFrame.frameRow_eq_iff`, `FiniteFrame.isParseval_iff_orthonormal_frameRow`,
  `FiniteFrame.eigenFrameRow`, `FiniteFrame.eigenFrameRow_def`, `FiniteFrame.eigenFrameRow_apply`,
  `FiniteFrame.inner_eigenFrameRow_eq_zero_of_ne`, `FiniteFrame.norm_eigenFrameRow_sq`,
  `FiniteFrame.norm_eigenFrameRow`, `FiniteFrame.HasBounds.le_norm_eigenFrameRow`,
  `FiniteFrame.HasBounds.norm_eigenFrameRow_le`, `FiniteFrame.IsFrame.norm_eigenFrameRow_pos`,
  `FiniteFrame.IsFrame.eigenFrameRow_ne_zero`, `FiniteFrame.frameRow_canonicalParseval`,
  `FiniteFrame.norm_sub_normalize_eq_abs`,
  `FiniteFrame.norm_sub_sq_sub_norm_sub_normalize_sq`,
  `FiniteFrame.norm_sub_normalize_sq_le`, `FiniteFrame.norm_sub_normalize_le`,
  `FiniteFrame.norm_sub_sq_eq_norm_sub_normalize_sq_iff`,
  `FiniteFrame.norm_sub_eq_norm_sub_normalize_iff`,
  `FiniteFrame.IsFrame.frameDist_canonicalParseval_sq`,
  `FiniteFrame.IsFrame.frameDist_canonicalParseval_sq_eq_trace`,
  `FiniteFrame.IsFrame.frameDist_sq_sub_frameDist_canonicalParseval_sq`,
  `FiniteFrame.IsFrame.frameDist_canonicalParseval_sq_le`,
  `FiniteFrame.IsFrame.frameDist_canonicalParseval_le`,
  `FiniteFrame.IsFrame.frameDist_sq_eq_canonicalParseval_iff`,
  `FiniteFrame.IsFrame.frameDist_eq_canonicalParseval_iff`.
* `prop:finite-frame-witnesses`:
  `FiniteFrame.stdFrameFinTwo`, `FiniteFrame.anisotropicFrameFinTwo`,
  `FiniteFrame.scaledFrameFinTwo`, `FiniteFrame.rankOneFrameFinTwo`,
  `FiniteFrame.isParseval_stdFrameFinTwo`, `FiniteFrame.canonicalParseval_stdFrameFinTwo`,
  `FiniteFrame.hasBounds_anisotropicFrameFinTwo`, `FiniteFrame.isFrame_anisotropicFrameFinTwo`,
  `FiniteFrame.not_isTight_anisotropicFrameFinTwo`,
  `FiniteFrame.canonicalParseval_anisotropicFrameFinTwo`,
  `FiniteFrame.frameDist_anisotropicFrameFinTwo_canonicalParseval`,
  `FiniteFrame.isTight_scaledFrameFinTwo`, `FiniteFrame.not_isParseval_scaledFrameFinTwo`,
  `FiniteFrame.canonicalParseval_scaledFrameFinTwo`,
  `FiniteFrame.exists_mixed_sum_ne_self_scaledFrameFinTwo`,
  `FiniteFrame.frameDist_scaledFrameFinTwo_ne_invSqrt_sum`,
  `FiniteFrame.not_isFrame_rankOneFrameFinTwo`.

## References

* Matthew Fickus, Dustin G. Mixon, *Optimal frames and Newton's method*, arXiv:1202.0757 (2012)
  (source licensed under CC-PDDC).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace FiniteFrame

/-! ### Frame Predicates, Sets, and Hilbert-Frame Bridges -/

section Predicates

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `Φ : ι → E` has frame bounds `(A, B)` over `𝕜` if `0 < A ≤ B` and
`A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2` for every `x : E`. -/
def HasBounds (A B : ℝ) (Φ : ι → E) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : E,
    A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ∧ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.HasBounds`. -/
theorem hasBounds_def (A B : ℝ) (Φ : ι → E) :
    HasBounds 𝕜 A B Φ = (0 < A ∧ A ≤ B ∧ ∀ x : E,
      A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ∧ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2) := rfl

@[simp, grind =]
theorem hasBounds_iff {A B : ℝ} {Φ : ι → E} :
    HasBounds 𝕜 A B Φ ↔ 0 < A ∧ A ≤ B ∧ ∀ x : E,
      A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ∧ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := Iff.rfl

/-- Strict positivity of the lower frame bound. -/
theorem HasBounds.pos_lower {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) : 0 < A := h.1

/-- Ordering `A ≤ B` between the lower and upper frame bounds. -/
theorem HasBounds.lower_le_upper {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) : A ≤ B := h.2.1

/-- Strict positivity of the upper frame bound. -/
theorem HasBounds.pos_upper {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) : 0 < B :=
  h.1.trans_le h.2.1

/-- Lower frame inequality `A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2`. -/
theorem HasBounds.lower_bound {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) (x : E) :
    A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := (h.2.2 x).1

/-- Upper frame inequality `∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2`. -/
theorem HasBounds.upper_bound {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) (x : E) :
    ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := (h.2.2 x).2

/-- Monotonicity of frame bounds under widening `[A, B] ⊆ [A', B']` with `0 < A'`. -/
theorem HasBounds.mono {A B A' B' : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) (hA' : 0 < A')
    (hAA' : A' ≤ A) (hBB' : B ≤ B') : HasBounds 𝕜 A' B' Φ :=
  ⟨hA', hAA'.trans (h.lower_le_upper.trans hBB'), fun x ↦
    ⟨(mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖x‖)).trans (h.lower_bound x),
      (h.upper_bound x).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))⟩⟩

variable (𝕜) in
/-- A finite family `Φ : ι → E` is a frame over `𝕜` if it admits some frame bounds `(A, B)`. -/
def IsFrame (Φ : ι → E) : Prop := ∃ A B, HasBounds 𝕜 A B Φ

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsFrame`. -/
theorem isFrame_def (Φ : ι → E) : IsFrame 𝕜 Φ = (∃ A B, HasBounds 𝕜 A B Φ) := rfl

@[simp, grind =]
theorem isFrame_iff {Φ : ι → E} : IsFrame 𝕜 Φ ↔ ∃ A B, HasBounds 𝕜 A B Φ := Iff.rfl

/-- Every family with frame bounds `(A, B)` is a finite frame. -/
theorem HasBounds.isFrame {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) : IsFrame 𝕜 Φ := ⟨A, B, h⟩

variable (𝕜) in
/-- A finite family `Φ : ι → E` is an `A`-tight frame over `𝕜` if `0 < A` and
`∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2` for every `x : E`. -/
def IsTight (A : ℝ) (Φ : ι → E) : Prop :=
  0 < A ∧ ∀ x : E, ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsTight`. -/
theorem isTight_def (A : ℝ) (Φ : ι → E) :
    IsTight 𝕜 A Φ = (0 < A ∧ ∀ x : E, ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2) := rfl

@[simp, grind =]
theorem isTight_iff {A : ℝ} {Φ : ι → E} :
    IsTight 𝕜 A Φ ↔ 0 < A ∧ ∀ x : E, ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2 := Iff.rfl

/-- Strict positivity of the frame constant of a tight frame. -/
theorem IsTight.pos {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) : 0 < A := h.1

/-- Quadratic identity `∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2` for an `A`-tight frame. -/
theorem IsTight.sum_norm_inner_sq {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) (x : E) :
    ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2 := h.2 x

/-- An `A`-tight frame has equal frame bounds `(A, A)`. -/
theorem IsTight.hasBounds {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) : HasBounds 𝕜 A A Φ :=
  ⟨h.1, le_rfl, fun x ↦ ⟨(h.2 x).ge, (h.2 x).le⟩⟩

/-- Being an `A`-tight frame is equivalent to having frame bounds `(A, A)`. -/
theorem isTight_iff_hasBounds_self {A : ℝ} {Φ : ι → E} : IsTight 𝕜 A Φ ↔ HasBounds 𝕜 A A Φ :=
  ⟨IsTight.hasBounds, fun h ↦ ⟨h.1, fun x ↦ le_antisymm (h.upper_bound x) (h.lower_bound x)⟩⟩

/-- Every `A`-tight frame is a finite frame. -/
theorem IsTight.isFrame {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) : IsFrame 𝕜 Φ := h.hasBounds.isFrame

variable (𝕜) in
/-- A finite family `Φ : ι → E` is a Parseval frame over `𝕜` if
`∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2` for every `x : E`. -/
def IsParseval (Φ : ι → E) : Prop := ∀ x : E, ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsParseval`. -/
theorem isParseval_def (Φ : ι → E) :
    IsParseval 𝕜 Φ = (∀ x : E, ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2) := rfl

@[simp, grind =]
theorem isParseval_iff {Φ : ι → E} :
    IsParseval 𝕜 Φ ↔ ∀ x : E, ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := Iff.rfl

/-- A finite family is a Parseval frame if and only if it is a `1`-tight frame. -/
theorem isParseval_iff_isTight_one {Φ : ι → E} : IsParseval 𝕜 Φ ↔ IsTight 𝕜 1 Φ := by
  simp [isParseval_iff, isTight_iff]

/-- Every Parseval frame is `1`-tight. -/
theorem IsParseval.isTight {Φ : ι → E} (h : IsParseval 𝕜 Φ) : IsTight 𝕜 1 Φ :=
  isParseval_iff_isTight_one.mp h

/-- Every Parseval frame has frame bounds `(1, 1)`. -/
theorem IsParseval.hasBounds {Φ : ι → E} (h : IsParseval 𝕜 Φ) : HasBounds 𝕜 1 1 Φ :=
  h.isTight.hasBounds

/-- Every Parseval frame is a finite frame. -/
theorem IsParseval.isFrame {Φ : ι → E} (h : IsParseval 𝕜 Φ) : IsFrame 𝕜 Φ := h.hasBounds.isFrame

/-- On a finite index type `ι`, `FiniteFrame.HasBounds 𝕜 A B Φ` coincides with
`InnerProductSpace.IsHilbertFrame 𝕜 Φ A B`. -/
theorem hasBounds_iff_isHilbertFrame {A B : ℝ} {Φ : ι → E} :
    HasBounds 𝕜 A B Φ ↔ InnerProductSpace.IsHilbertFrame 𝕜 Φ A B := by
  simp [hasBounds_iff, InnerProductSpace.isHilbertFrame_iff, tsum_fintype, Summable.of_finite]

/-- On a finite index type `ι`, `FiniteFrame.IsTight 𝕜 A Φ` coincides with
`InnerProductSpace.IsTightFrame 𝕜 Φ A`. -/
theorem isTight_iff_isTightFrame {A : ℝ} {Φ : ι → E} :
    IsTight 𝕜 A Φ ↔ InnerProductSpace.IsTightFrame 𝕜 Φ A := by
  rw [isTight_iff_hasBounds_self, hasBounds_iff_isHilbertFrame, InnerProductSpace.isTightFrame_iff]

/-- On a finite index type `ι`, `FiniteFrame.IsParseval 𝕜 Φ` coincides with
`InnerProductSpace.IsParsevalFrame 𝕜 Φ`. -/
theorem isParseval_iff_isParsevalFrame {Φ : ι → E} :
    IsParseval 𝕜 Φ ↔ InnerProductSpace.IsParsevalFrame 𝕜 Φ := by
  rw [isParseval_iff_isTight_one, isTight_iff_hasBounds_self, hasBounds_iff_isHilbertFrame,
    InnerProductSpace.isParsevalFrame_iff]

end Predicates

section FrameSets

/-- The set of all `ι`-indexed finite frames in `E` over `𝕜`. -/
def frameSet (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] : Set (ι → E) := {Φ | IsFrame 𝕜 Φ}

/-- Definitional equation for `FiniteFrame.frameSet`. -/
theorem frameSet_def (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] : frameSet 𝕜 ι E = {Φ | IsFrame 𝕜 Φ} := rfl

@[simp, grind =]
theorem mem_frameSet_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {Φ : ι → E} :
    Φ ∈ frameSet 𝕜 ι E ↔ IsFrame 𝕜 Φ := Iff.rfl

/-- The set of all `ι`-indexed finite frames in `E` over `𝕜` with frame bounds `(A, B)`. -/
def frameBoundsSet (𝕜 : Type*) (A B : ℝ) (ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] : Set (ι → E) := {Φ | HasBounds 𝕜 A B Φ}

/-- Definitional equation for `FiniteFrame.frameBoundsSet`. -/
theorem frameBoundsSet_def (𝕜 : Type*) (A B : ℝ) (ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] :
    frameBoundsSet 𝕜 A B ι E = {Φ | HasBounds 𝕜 A B Φ} := rfl

@[simp, grind =]
theorem mem_frameBoundsSet_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {A B : ℝ} {Φ : ι → E} :
    Φ ∈ frameBoundsSet 𝕜 A B ι E ↔ HasBounds 𝕜 A B Φ := Iff.rfl

/-- Every bounded frame set `frameBoundsSet 𝕜 A B ι E` is contained in `frameSet 𝕜 ι E`. -/
theorem frameBoundsSet_subset_frameSet {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (A B : ℝ) :
    frameBoundsSet 𝕜 A B ι E ⊆ frameSet 𝕜 ι E :=
  fun _ h ↦ h.isFrame

/-- Monotonicity of `frameBoundsSet` in the lower and upper frame bounds. -/
theorem frameBoundsSet_mono {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {A B A' B' : ℝ}
    (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    frameBoundsSet 𝕜 A B ι E ⊆ frameBoundsSet 𝕜 A' B' ι E :=
  fun _ h ↦ h.mono hA' hAA' hBB'

end FrameSets

/-! ### Continuous Frame Operator and Characterizations -/

section FrameOperator

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The continuous frame operator `x ↦ ∑ i, ⟪Φ i, x⟫_𝕜 • Φ i` of a finite family `Φ : ι → E`. -/
def frameOp (Φ : ι → E) : E →L[𝕜] E :=
  ∑ i, (innerSL 𝕜 (Φ i)).smulRight (Φ i)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.frameOp`. -/
theorem frameOp_def (Φ : ι → E) :
    frameOp 𝕜 Φ = ∑ i, (innerSL 𝕜 (Φ i)).smulRight (Φ i) := rfl

@[simp, grind =]
theorem frameOp_apply (Φ : ι → E) (x : E) :
    frameOp 𝕜 Φ x = ∑ i, ⟪Φ i, x⟫_𝕜 • Φ i := by
  simp [frameOp_def]

/-- The underlying linear map of `frameOp 𝕜 Φ` is `TauCeti.frameOperator 𝕜 Φ`. -/
@[simp]
theorem toLinearMap_frameOp (Φ : ι → E) :
    (frameOp 𝕜 Φ).toLinearMap = TauCeti.frameOperator 𝕜 Φ := by
  ext x
  simp [TauCeti.frameOperator_apply]

/-- Sesquilinear form of `frameOp 𝕜 Φ` with `frameOp` in the left slot. -/
theorem inner_frameOp_left (Φ : ι → E) (x y : E) :
    ⟪frameOp 𝕜 Φ x, y⟫_𝕜 = ∑ i, ⟪x, Φ i⟫_𝕜 * ⟪Φ i, y⟫_𝕜 := by
  rw [frameOp_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_conj_symm]

/-- Sesquilinear form of `frameOp 𝕜 Φ` with `frameOp` in the right slot. -/
theorem inner_frameOp_right (Φ : ι → E) (x y : E) :
    ⟪x, frameOp 𝕜 Φ y⟫_𝕜 = ∑ i, ⟪x, Φ i⟫_𝕜 * ⟪Φ i, y⟫_𝕜 := by
  rw [frameOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, mul_comm]

/-- The real quadratic form of `frameOp 𝕜 Φ` equals `∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2`. -/
theorem re_inner_frameOp_self (Φ : ι → E) (x : E) :
    RCLike.re ⟪frameOp 𝕜 Φ x, x⟫_𝕜 = ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
  have h := TauCeti.re_inner_frameOperator_apply_self (𝕜 := 𝕜) Φ x
  rwa [← toLinearMap_frameOp] at h

/-- The continuous frame operator is symmetric. -/
theorem isSymmetric_frameOp (Φ : ι → E) : (frameOp 𝕜 Φ : E →ₗ[𝕜] E).IsSymmetric :=
  fun x y ↦ by rw [ContinuousLinearMap.coe_coe, inner_frameOp_left, inner_frameOp_right]

/-- The continuous frame operator of a finite orthonormal basis is `1`. -/
@[simp]
theorem frameOp_orthonormalBasis (b : OrthonormalBasis ι 𝕜 E) : frameOp 𝕜 b = 1 := by
  ext x
  have h := LinearMap.congr_fun b.frameOperator_eq_id x
  rw [← toLinearMap_frameOp] at h
  exact h

/-- Every finite orthonormal basis is a Parseval frame. -/
theorem isParseval_orthonormalBasis (b : OrthonormalBasis ι 𝕜 E) : IsParseval 𝕜 b := by
  intro x
  rw [← re_inner_frameOp_self, frameOp_orthonormalBasis, one_apply_eq_self, inner_self_eq_norm_sq]

section Complete

variable [CompleteSpace E]

/-- On a complete Hilbert space, `frameOp 𝕜 Φ` is self-adjoint. -/
theorem isSelfAdjoint_frameOp (Φ : ι → E) : IsSelfAdjoint (frameOp 𝕜 Φ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_frameOp Φ)

/-- The Hilbert-space adjoint of `frameOp 𝕜 Φ` equals `frameOp 𝕜 Φ`. -/
@[simp, grind =]
theorem adjoint_frameOp (Φ : ι → E) : (frameOp 𝕜 Φ).adjoint = frameOp 𝕜 Φ :=
  (isSelfAdjoint_frameOp Φ).adjoint_eq

/-- On a complete Hilbert space, `frameOp 𝕜 Φ` is a positive operator. -/
theorem isPositive_frameOp (Φ : ι → E) : (frameOp 𝕜 Φ).IsPositive :=
  ContinuousLinearMap.isPositive_def'.mpr ⟨isSelfAdjoint_frameOp Φ, fun x ↦ by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, re_inner_frameOp_self]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-- On a complete Hilbert space, `0 ≤ frameOp 𝕜 Φ` in the Loewner order. -/
@[simp]
theorem frameOp_nonneg (Φ : ι → E) : 0 ≤ frameOp 𝕜 Φ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_frameOp Φ)

/-- Transformation of the frame operator under a bounded linear map `T : E →L[𝕜] F`:
`S_{T ∘ Φ} = T ∘ S_Φ ∘ T*`. -/
theorem frameOp_map_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (T : E →L[𝕜] F) (Φ : ι → E) :
    frameOp 𝕜 (fun i ↦ T (Φ i)) = T ∘L frameOp 𝕜 Φ ∘L T.adjoint := by
  ext y
  simp only [frameOp_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.adjoint_inner_right]

section Loewner

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Frame bounds `(A, B)` are equivalent to two-sided Loewner scalar bounds
`A • 1 ≤ frameOp 𝕜 Φ ≤ B • 1` with `0 < A ≤ B`. -/
theorem hasBounds_iff_loewner {A B : ℝ} {Φ : ι → E} :
    HasBounds 𝕜 A B Φ ↔
      0 < A ∧ A ≤ B ∧ A • (1 : E →L[𝕜] E) ≤ frameOp 𝕜 Φ ∧ frameOp 𝕜 Φ ≤ B • (1 : E →L[𝕜] E) := by
  rw [hasBounds_iff,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds (isSelfAdjoint_frameOp Φ) A B,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  simp only [Submodule.mem_top, forall_true_left, re_inner_frameOp_self, forall_and]

/-- A finite family `Φ` is a frame if and only if its frame operator `frameOp 𝕜 Φ` is strictly
positive. -/
theorem isFrame_iff_isStrictlyPositive_frameOp {Φ : ι → E} :
    IsFrame 𝕜 Φ ↔ IsStrictlyPositive (frameOp 𝕜 Φ) := by
  refine ⟨fun ⟨A, B, hAB⟩ ↦ ?_, fun hsp ↦ ?_⟩
  · rw [hasBounds_iff_loewner] at hAB
    exact ContinuousLinearMap.isStrictlyPositive_of_smul_one_le (isSelfAdjoint_frameOp Φ) hAB.1
      hAB.2.2.1
  · obtain ⟨_, A, hA, hcoerc⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
    refine ⟨A, max A ‖frameOp 𝕜 Φ‖, hasBounds_iff_loewner.mpr ⟨hA, le_max_left _ _, ?_, ?_⟩⟩
    · rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn (isSelfAdjoint_frameOp Φ),
        ContinuousLinearMap.lowerFormBoundOn_iff]
      intro x _
      rw [inner_re_symm]
      exact hcoerc x
    · exact (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg (frameOp_nonneg Φ)
        (le_max_of_le_right (norm_nonneg _))).mp (le_max_right _ _)

/-- A finite family `Φ` is an `A`-tight frame if and only if `0 < A` and `frameOp 𝕜 Φ = A • 1`. -/
theorem isTight_iff_frameOp_eq_smul_one {A : ℝ} {Φ : ι → E} :
    IsTight 𝕜 A Φ ↔ 0 < A ∧ frameOp 𝕜 Φ = A • (1 : E →L[𝕜] E) := by
  rw [isTight_iff_hasBounds_self, hasBounds_iff_loewner]
  refine ⟨fun ⟨hA, _, hle, hge⟩ ↦ ⟨hA, le_antisymm hge hle⟩,
    fun ⟨hA, heq⟩ ↦ ⟨hA, le_rfl, heq.ge, heq.le⟩⟩

/-- A finite family `Φ` is a Parseval frame if and only if `frameOp 𝕜 Φ = 1`. -/
theorem isParseval_iff_frameOp_eq_one {Φ : ι → E} :
    IsParseval 𝕜 Φ ↔ frameOp 𝕜 Φ = 1 := by
  rw [isParseval_iff_isTight_one, isTight_iff_frameOp_eq_smul_one, one_smul]
  exact and_iff_right zero_lt_one

/-- For an `(A, B)`-frame `Φ`, the operator norm of `frameOp 𝕜 Φ` is at most `B`. -/
theorem HasBounds.opNorm_frameOp_le {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) :
    ‖frameOp 𝕜 Φ‖ ≤ B :=
  (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg (frameOp_nonneg Φ)
    h.pos_upper.le).mpr (hasBounds_iff_loewner.mp h).2.2.2

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

/-- In finite dimension, `Φ : ι → E` is a frame if and only if `Set.range Φ` spans `E`. -/
theorem isFrame_iff_span_range_eq_top {Φ : ι → E} :
    IsFrame 𝕜 Φ ↔ Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
  refine ⟨fun hΦ ↦ ?_, fun hspan ↦ ?_⟩
  · have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
    have hsurj : Function.Surjective (frameOp 𝕜 Φ) :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp hsp.isUnit).2
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    rw [frameOp_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [isFrame_iff_isStrictlyPositive_frameOp,
      ContinuousLinearMap.isStrictlyPositive_iff_forall_pos_eigenvalues
        (isSelfAdjoint_frameOp Φ) (rfl : finrank 𝕜 E = finrank 𝕜 E)]
    intro j
    set hsym := (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric
    set v := hsym.eigenvectorBasis rfl j
    have hv_norm : ‖v‖ = 1 := (hsym.eigenvectorBasis rfl).orthonormal.norm_eq_one j
    have hv_eig : RCLike.re ⟪frameOp 𝕜 Φ v, v⟫_𝕜 = hsym.eigenvalues rfl j := by
      have hbi : frameOp 𝕜 Φ v = (hsym.eigenvalues rfl j : 𝕜) • v :=
        hsym.apply_eigenvectorBasis rfl j
      rw [hbi, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
        inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hnonneg : 0 ≤ hsym.eigenvalues rfl j := by
      rw [← hv_eig, re_inner_frameOp_self]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
    have hsum0 : ∑ i, ‖⟪Φ i, v⟫_𝕜‖ ^ 2 = 0 := by
      rw [← re_inner_frameOp_self, hv_eig, ← hzero]
    have horth : ∀ i, ⟪Φ i, v⟫_𝕜 = 0 := fun i ↦ by
      have hi : ‖⟪Φ i, v⟫_𝕜‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hmem : v ∈ Submodule.span 𝕜 (Set.range Φ) := by rw [hspan]; trivial
    have hvv : ⟪v, v⟫_𝕜 = 0 := by
      refine Submodule.span_induction (p := fun w _ ↦ ⟪w, v⟫_𝕜 = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
      rintro z ⟨i, rfl⟩
      exact horth i
    have hv0 : v = 0 := inner_self_eq_zero.mp hvv
    rw [hv0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm

/-- In finite dimension, `HasBounds 𝕜 A B Φ` holds if and only if `0 < A ≤ B` and every
eigenvalue of `frameOp 𝕜 Φ` lies in `[A, B]`. -/
theorem hasBounds_iff_eigenvalues {A B : ℝ} {Φ : ι → E} {n : ℕ} (hn : finrank 𝕜 E = n) :
    HasBounds 𝕜 A B Φ ↔ 0 < A ∧ A ≤ B ∧
      ∀ j : Fin n, A ≤ (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn j ∧
        (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn j ≤ B := by
  rw [hasBounds_iff_loewner,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_eigenvalues (isSelfAdjoint_frameOp Φ) hn]

/-- In finite dimension, `Φ` is a frame if and only if every eigenvalue of `frameOp 𝕜 Φ` is
strictly positive. -/
theorem isFrame_iff_forall_pos_eigenvalues {Φ : ι → E} {n : ℕ} (hn : finrank 𝕜 E = n) :
    IsFrame 𝕜 Φ ↔
      ∀ j : Fin n, 0 < (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn j := by
  rw [isFrame_iff_isStrictlyPositive_frameOp,
    ContinuousLinearMap.isStrictlyPositive_iff_forall_pos_eigenvalues (isSelfAdjoint_frameOp Φ) hn]

/-- On a nontrivial finite-dimensional Hilbert space, the minimum and maximum eigenvalues of
`frameOp 𝕜 Φ` are optimal frame bounds of any frame `Φ`. -/
theorem IsFrame.hasBounds_inf'_sup'_eigenvalues {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {n : ℕ}
    (hn : finrank 𝕜 E = n) (hn0 : 0 < n) :
    HasBounds 𝕜
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn))
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn)) Φ := by
  have hpos := (isFrame_iff_forall_pos_eigenvalues hn).mp hΦ
  rw [hasBounds_iff_eigenvalues hn]
  refine ⟨(Finset.lt_inf'_iff _).mpr fun j _ ↦ hpos j,
    (Finset.inf'_le _ (Finset.mem_univ (⟨0, hn0⟩ : Fin n))).trans
      (Finset.le_sup' _ (Finset.mem_univ (⟨0, hn0⟩ : Fin n))),
    fun j ↦ ⟨Finset.inf'_le _ (Finset.mem_univ j), Finset.le_sup' _ (Finset.mem_univ j)⟩⟩

/-- On a nontrivial finite-dimensional Hilbert space, `(A, B)` are frame bounds of `Φ` if and only
if `0 < A`, `A ≤ min_j λ_j`, and `max_j λ_j ≤ B`. -/
theorem hasBounds_iff_le_inf'_and_sup'_le_eigenvalues {A B : ℝ} {Φ : ι → E} {n : ℕ}
    (hn : finrank 𝕜 E = n) (hn0 : 0 < n) :
    HasBounds 𝕜 A B Φ ↔ 0 < A ∧
      A ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn) ∧
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn) ≤ B := by
  rw [hasBounds_iff_loewner,
    ContinuousLinearMap.smul_one_le_iff_le_inf'_eigenvalues (isSelfAdjoint_frameOp Φ) hn hn0,
    ContinuousLinearMap.le_smul_one_iff_sup'_eigenvalues_le (isSelfAdjoint_frameOp Φ) hn hn0]
  refine ⟨fun ⟨hA, _, hle, hge⟩ ↦ ⟨hA, hle, hge⟩, fun ⟨hA, hle, hge⟩ ↦ ⟨hA, ?_, hle, hge⟩⟩
  exact hle.trans ((Finset.inf'_le _ (Finset.mem_univ (⟨0, hn0⟩ : Fin n))).trans
    ((Finset.le_sup' _ (Finset.mem_univ (⟨0, hn0⟩ : Fin n))).trans hge))

end FiniteDimensional

end Loewner

end Complete

end FrameOperator

/-! ### Canonical Parseval Frame and Canonical Dual Frame -/

section CanonicalParsevalAndDual

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

variable (𝕜) in
/-- The canonical Parseval frame `Φ† i = S_Φ⁻¹/² (Φ i)` associated to a finite family `Φ : ι → E`.
-/
def canonicalParseval (Φ : ι → E) (i : ι) : E :=
  (frameOp 𝕜 Φ).invSqrt (Φ i)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.canonicalParseval`. -/
theorem canonicalParseval_def (Φ : ι → E) :
    canonicalParseval 𝕜 Φ = fun i ↦ (frameOp 𝕜 Φ).invSqrt (Φ i) := rfl

@[simp, grind =]
theorem canonicalParseval_apply (Φ : ι → E) (i : ι) :
    canonicalParseval 𝕜 Φ i = (frameOp 𝕜 Φ).invSqrt (Φ i) := rfl

variable (𝕜) in
/-- The canonical dual frame `Φ̃ i = S_Φ⁻¹ (Φ i) = S_Φ⁻¹/² (S_Φ⁻¹/² (Φ i))` of `Φ : ι → E`. -/
def canonicalDual (Φ : ι → E) (i : ι) : E :=
  ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt) (Φ i)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.canonicalDual`. -/
theorem canonicalDual_def (Φ : ι → E) :
    canonicalDual 𝕜 Φ = fun i ↦ ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt) (Φ i) := rfl

@[simp, grind =]
theorem canonicalDual_apply (Φ : ι → E) (i : ι) :
    canonicalDual 𝕜 Φ i = ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt) (Φ i) := rfl

/-- The canonical dual equals `S_Φ⁻¹/²` applied to the canonical Parseval frame. -/
theorem canonicalDual_eq_invSqrt_canonicalParseval (Φ : ι → E) (i : ι) :
    canonicalDual 𝕜 Φ i = (frameOp 𝕜 Φ).invSqrt (canonicalParseval 𝕜 Φ i) := rfl

/-- The frame operator of the canonical Parseval frame of any frame `Φ` is `1`. -/
theorem IsFrame.frameOp_canonicalParseval {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    frameOp 𝕜 (canonicalParseval 𝕜 Φ) = 1 := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  rw [canonicalParseval_def, frameOp_map_clm, ContinuousLinearMap.adjoint_invSqrt,
    ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hsp]

/-- The canonical Parseval frame of any finite frame `Φ` is a Parseval frame. -/
theorem IsFrame.isParseval_canonicalParseval {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsParseval 𝕜 (canonicalParseval 𝕜 Φ) :=
  isParseval_iff_frameOp_eq_one.mpr hΦ.frameOp_canonicalParseval

/-- Symmetric reconstruction formula for the canonical Parseval frame:
`∑ i, ⟪Φ† i, x⟫ • Φ† i = x`. -/
theorem IsFrame.sum_canonicalParseval_reconstruction {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) (x : E) :
    ∑ i, ⟪canonicalParseval 𝕜 Φ i, x⟫_𝕜 • canonicalParseval 𝕜 Φ i = x := by
  rw [← frameOp_apply, hΦ.frameOp_canonicalParseval, one_apply_eq_self]

/-- Mixed reconstruction formula with canonical Parseval analysis and original synthesis:
`∑ i, ⟪Φ† i, x⟫ • Φ i = S_Φ¹/² x`. -/
theorem IsFrame.sum_canonicalParseval_inner_smul_eq_cfcSqrt {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (x : E) :
    ∑ i, ⟪canonicalParseval 𝕜 Φ i, x⟫_𝕜 • Φ i = CFC.sqrt (frameOp 𝕜 Φ) x := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hsum : ∑ i, ⟪canonicalParseval 𝕜 Φ i, x⟫_𝕜 • Φ i =
      frameOp 𝕜 Φ ((frameOp 𝕜 Φ).invSqrt x) := by
    rw [frameOp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [canonicalParseval_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_invSqrt]
  rw [hsum]
  calc frameOp 𝕜 Φ ((frameOp 𝕜 Φ).invSqrt x)
      = (CFC.sqrt (frameOp 𝕜 Φ) ∘L CFC.sqrt (frameOp 𝕜 Φ)) ((frameOp 𝕜 Φ).invSqrt x) := by
          rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hsp.nonneg]
    _ = CFC.sqrt (frameOp 𝕜 Φ) x := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.cfcSqrt_apply_invSqrt hsp]

/-- Mixed reconstruction formula with original analysis and canonical Parseval synthesis:
`∑ i, ⟪Φ i, x⟫ • Φ† i = S_Φ¹/² x`. -/
theorem IsFrame.sum_inner_smul_canonicalParseval_eq_cfcSqrt {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (x : E) :
    ∑ i, ⟪Φ i, x⟫_𝕜 • canonicalParseval 𝕜 Φ i = CFC.sqrt (frameOp 𝕜 Φ) x := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hsum : ∑ i, ⟪Φ i, x⟫_𝕜 • canonicalParseval 𝕜 Φ i =
      (frameOp 𝕜 Φ).invSqrt (frameOp 𝕜 Φ x) := by
    rw [frameOp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, canonicalParseval_apply]
  rw [hsum]
  calc (frameOp 𝕜 Φ).invSqrt (frameOp 𝕜 Φ x)
      = (frameOp 𝕜 Φ).invSqrt ((CFC.sqrt (frameOp 𝕜 Φ) ∘L CFC.sqrt (frameOp 𝕜 Φ)) x) := by
          rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hsp.nonneg]
    _ = CFC.sqrt (frameOp 𝕜 Φ) x := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.invSqrt_apply_cfcSqrt hsp]

/-- The mixed sum `∑ i, ⟪Φ† i, x⟫ • Φ i` reconstructs every `x : E` if and only if `Φ` is already
a Parseval frame. -/
theorem IsFrame.forall_sum_canonicalParseval_inner_smul_eq_self_iff {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    (∀ x : E, ∑ i, ⟪canonicalParseval 𝕜 Φ i, x⟫_𝕜 • Φ i = x) ↔ IsParseval 𝕜 Φ := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  simp_rw [hΦ.sum_canonicalParseval_inner_smul_eq_cfcSqrt]
  rw [isParseval_iff_frameOp_eq_one]
  refine ⟨fun h ↦ ?_, fun h x ↦ by rw [h, CFC.sqrt_one, one_apply_eq_self]⟩
  have h1 : CFC.sqrt (frameOp 𝕜 Φ) = 1 := ContinuousLinearMap.ext h
  rw [← ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hsp.nonneg, h1]
  ext x
  rfl

/-- The mixed sum `∑ i, ⟪Φ i, x⟫ • Φ† i` reconstructs every `x : E` if and only if `Φ` is already
a Parseval frame. -/
theorem IsFrame.forall_sum_inner_smul_canonicalParseval_eq_self_iff {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    (∀ x : E, ∑ i, ⟪Φ i, x⟫_𝕜 • canonicalParseval 𝕜 Φ i = x) ↔ IsParseval 𝕜 Φ := by
  simp_rw [hΦ.sum_inner_smul_canonicalParseval_eq_cfcSqrt,
    ← hΦ.sum_canonicalParseval_inner_smul_eq_cfcSqrt]
  exact hΦ.forall_sum_canonicalParseval_inner_smul_eq_self_iff

/-- Dual reconstruction formula `∑ i, ⟪Φ̃ i, x⟫ • Φ i = x` for any finite frame `Φ`. -/
theorem IsFrame.sum_canonicalDual_inner_smul {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) (x : E) :
    ∑ i, ⟪canonicalDual 𝕜 Φ i, x⟫_𝕜 • Φ i = x := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hsum : ∑ i, ⟪canonicalDual 𝕜 Φ i, x⟫_𝕜 • Φ i =
      (frameOp 𝕜 Φ ∘L (frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt) x := by
    rw [ContinuousLinearMap.comp_apply, frameOp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [canonicalDual_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
  rw [hsum, ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hsp, one_apply_eq_self]

/-- Dual reconstruction formula `∑ i, ⟪Φ i, x⟫ • Φ̃ i = x` for any finite frame `Φ`. -/
theorem IsFrame.sum_inner_smul_canonicalDual {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) (x : E) :
    ∑ i, ⟪Φ i, x⟫_𝕜 • canonicalDual 𝕜 Φ i = x := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hsum : ∑ i, ⟪Φ i, x⟫_𝕜 • canonicalDual 𝕜 Φ i =
      ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt ∘L frameOp 𝕜 Φ) x := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, frameOp_apply,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, canonicalDual_apply, ContinuousLinearMap.comp_apply]
  rw [hsum, ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hsp, one_apply_eq_self]

/-- The frame operator of the canonical dual frame is `S_Φ⁻¹ = S_Φ⁻¹/² ∘ S_Φ⁻¹/²`. -/
theorem IsFrame.frameOp_canonicalDual {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    frameOp 𝕜 (canonicalDual 𝕜 Φ) = Ring.inverse (frameOp 𝕜 Φ) := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  rw [canonicalDual_def, frameOp_map_clm, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_invSqrt]
  calc ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt) ∘L frameOp 𝕜 Φ ∘L
        ((frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt)
      = (frameOp 𝕜 Φ).invSqrt ∘L
          ((frameOp 𝕜 Φ).invSqrt ∘L frameOp 𝕜 Φ ∘L (frameOp 𝕜 Φ).invSqrt) ∘L
          (frameOp 𝕜 Φ).invSqrt := by simp only [ContinuousLinearMap.comp_assoc]
    _ = (frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt := by
          rw [ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hsp]
          ext x
          rfl
    _ = Ring.inverse (frameOp 𝕜 Φ) := ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp

/-- The canonical dual of an `(A, B)`-frame is a `(B⁻¹, A⁻¹)`-frame. -/
theorem HasBounds.canonicalDual {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) :
    HasBounds 𝕜 B⁻¹ A⁻¹ (FiniteFrame.canonicalDual 𝕜 Φ) := by
  have hΦ : IsFrame 𝕜 Φ := h.isFrame
  have hsp : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hlo : A • (1 : E →L[𝕜] E) ≤ frameOp 𝕜 Φ := (hasBounds_iff_loewner.mp h).2.2.1
  have hhi : frameOp 𝕜 Φ ≤ B • (1 : E →L[𝕜] E) := (hasBounds_iff_loewner.mp h).2.2.2
  have hnorm_inv : ‖(frameOp 𝕜 Φ).invSqrt‖ ≤ (Real.sqrt A)⁻¹ :=
    ContinuousLinearMap.opNorm_invSqrt_le h.pos_lower hlo
  have hnorm_sqrt : ‖CFC.sqrt (frameOp 𝕜 Φ)‖ ≤ Real.sqrt B :=
    ContinuousLinearMap.opNorm_cfcSqrt_le hhi
  refine ⟨inv_pos.mpr h.pos_upper, inv_anti₀ h.pos_lower h.lower_le_upper, fun x ↦ ?_⟩
  have hform : ∑ i, ‖⟪FiniteFrame.canonicalDual 𝕜 Φ i, x⟫_𝕜‖ ^ 2 =
      ‖(frameOp 𝕜 Φ).invSqrt x‖ ^ 2 := by
    rw [← re_inner_frameOp_self, hΦ.frameOp_canonicalDual,
      ← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_invSqrt (frameOp 𝕜 Φ), ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_invSqrt, inner_self_eq_norm_sq]
  rw [hform]
  refine ⟨?_, ?_⟩
  · have hx : ‖x‖ ≤ Real.sqrt B * ‖(frameOp 𝕜 Φ).invSqrt x‖ :=
      calc ‖x‖ = ‖CFC.sqrt (frameOp 𝕜 Φ) ((frameOp 𝕜 Φ).invSqrt x)‖ := by
            rw [ContinuousLinearMap.cfcSqrt_apply_invSqrt hsp]
        _ ≤ ‖CFC.sqrt (frameOp 𝕜 Φ)‖ * ‖(frameOp 𝕜 Φ).invSqrt x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.sqrt B * ‖(frameOp 𝕜 Φ).invSqrt x‖ :=
            mul_le_mul_of_nonneg_right hnorm_sqrt (norm_nonneg _)
    have hsq : ‖x‖ ^ 2 ≤ B * ‖(frameOp 𝕜 Φ).invSqrt x‖ ^ 2 :=
      calc ‖x‖ ^ 2 ≤ (Real.sqrt B * ‖(frameOp 𝕜 Φ).invSqrt x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg x) hx 2
        _ = B * ‖(frameOp 𝕜 Φ).invSqrt x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt h.pos_upper.le]
    exact (inv_mul_le_iff₀ h.pos_upper).mpr hsq
  · have hx : ‖(frameOp 𝕜 Φ).invSqrt x‖ ≤ (Real.sqrt A)⁻¹ * ‖x‖ :=
      (ContinuousLinearMap.le_opNorm _ x).trans
        (mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg x))
    calc ‖(frameOp 𝕜 Φ).invSqrt x‖ ^ 2
        ≤ ((Real.sqrt A)⁻¹ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = A⁻¹ * ‖x‖ ^ 2 := by rw [mul_pow, inv_pow, Real.sq_sqrt h.pos_lower.le]

/-- The canonical dual of any finite frame is again a finite frame. -/
theorem IsFrame.isFrame_canonicalDual {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsFrame 𝕜 (canonicalDual 𝕜 Φ) := by
  obtain ⟨A, B, hAB⟩ := hΦ
  exact hAB.canonicalDual.isFrame

/-- A Parseval frame is a fixed point of the canonical Parseval map: `Φ† = Φ`. -/
theorem IsParseval.canonicalParseval_eq_self {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) :
    canonicalParseval 𝕜 Φ = Φ := by
  funext i
  rw [canonicalParseval_apply, isParseval_iff_frameOp_eq_one.mp hΦ,
    ContinuousLinearMap.invSqrt_one, one_apply_eq_self]

/-- A finite frame `Φ` equals its canonical Parseval frame if and only if `Φ` is Parseval. -/
theorem IsFrame.canonicalParseval_eq_self_iff {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    canonicalParseval 𝕜 Φ = Φ ↔ IsParseval 𝕜 Φ :=
  ⟨fun h ↦ h ▸ hΦ.isParseval_canonicalParseval, IsParseval.canonicalParseval_eq_self⟩

end CanonicalParsevalAndDual

/-! ### Frame Distance, Synthesis Rows, and the Casazza--Kutyniok Theorem -/

section FrameDistance

variable {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]

/-- Euclidean `ℓ²` distance `(∑ i, ‖Φ i - Ψ i‖ ^ 2)^(1/2)` between two finite families `Φ, Ψ`. -/
def frameDist (Φ Ψ : ι → E) : ℝ :=
  Real.sqrt (∑ i, ‖Φ i - Ψ i‖ ^ 2)

/-- Definitional equation for `FiniteFrame.frameDist`. -/
theorem frameDist_def (Φ Ψ : ι → E) :
    frameDist Φ Ψ = Real.sqrt (∑ i, ‖Φ i - Ψ i‖ ^ 2) := rfl

/-- Nonnegativity of `frameDist`. -/
theorem frameDist_nonneg (Φ Ψ : ι → E) : 0 ≤ frameDist Φ Ψ :=
  Real.sqrt_nonneg _

/-- Zero self-distance `frameDist Φ Φ = 0`. -/
@[simp]
theorem frameDist_self (Φ : ι → E) : frameDist Φ Φ = 0 := by
  simp [frameDist_def]

/-- Symmetry of `frameDist`. -/
theorem frameDist_comm (Φ Ψ : ι → E) : frameDist Φ Ψ = frameDist Ψ Φ := by
  simp only [frameDist_def, norm_sub_rev]

/-- Squared distance identity `frameDist Φ Ψ ^ 2 = ∑ i, ‖Φ i - Ψ i‖ ^ 2`. -/
theorem frameDist_sq (Φ Ψ : ι → E) : frameDist Φ Ψ ^ 2 = ∑ i, ‖Φ i - Ψ i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `frameDist Φ Ψ = 0` if and only if `Φ = Ψ`. -/
theorem frameDist_eq_zero_iff (Φ Ψ : ι → E) : frameDist Φ Ψ = 0 ↔ Φ = Ψ := by
  rw [frameDist_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, forall_true_left,
    funext_iff]

/-- `frameDist Φ Ψ` coincides with the `PiLp 2` norm of `Φ - Ψ`. -/
theorem frameDist_eq_norm_piLp (Φ Ψ : ι → E) :
    frameDist Φ Ψ = ‖WithLp.toLp 2 Φ - WithLp.toLp 2 Ψ‖ := by
  rw [frameDist_def, PiLp.norm_eq_of_L2]
  rfl

/-- Triangle inequality for `frameDist`. -/
theorem frameDist_triangle (Φ Ψ Θ : ι → E) :
    frameDist Φ Θ ≤ frameDist Φ Ψ + frameDist Ψ Θ := by
  simp only [frameDist_eq_norm_piLp]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end FrameDistance

section UnitVectorNormalization

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Distance from a nonzero vector `P` to its unit normalization `‖P‖⁻¹ • P` is `|‖P‖ - 1|`. -/
theorem norm_sub_normalize_eq_abs [Module ℝ H] [IsScalarTower ℝ 𝕜 H] {P : H} (hP : P ≠ 0) :
    ‖P - (‖P‖⁻¹ : ℝ) • P‖ = |‖P‖ - 1| := by
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hsub : P - (‖P‖⁻¹ : ℝ) • P = ((1 - ‖P‖⁻¹ : ℝ) : 𝕜) • P := by
    rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul, sub_smul, one_smul]
  rw [hsub, norm_smul, RCLike.norm_ofReal, ← abs_of_pos hPpos, ← abs_mul, abs_of_pos hPpos]
  congr 1
  field_simp [hPpos.ne']

/-- Exact excess squared-distance identity to the unit sphere: for `P ≠ 0` and `‖R'‖ = 1`,
`‖P - R'‖ ^ 2 - ‖P - ‖P‖⁻¹ • P‖ ^ 2 = ‖P‖ * ‖‖P‖⁻¹ • P - R'‖ ^ 2`. -/
theorem norm_sub_sq_sub_norm_sub_normalize_sq [Module ℝ H] [IsScalarTower ℝ 𝕜 H] {P R' : H}
    (hP : P ≠ 0) (hR' : ‖R'‖ = 1) :
    ‖P - R'‖ ^ 2 - ‖P - (‖P‖⁻¹ : ℝ) • P‖ ^ 2 =
      ‖P‖ * ‖(‖P‖⁻¹ : ℝ) • P - R'‖ ^ 2 := by
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hsmul : (‖P‖⁻¹ : ℝ) • P = ((‖P‖⁻¹ : ℝ) : 𝕜) • P := by
    rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  have hUnorm : ‖(‖P‖⁻¹ : ℝ) • P‖ = 1 := by
    rw [hsmul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hPpos),
      inv_mul_cancel₀ hPpos.ne']
  have h1 : ‖P - R'‖ ^ 2 = ‖P‖ ^ 2 - 2 * RCLike.re ⟪P, R'⟫_𝕜 + 1 := by
    rw [norm_sub_sq (𝕜 := 𝕜) P R', hR', one_pow]
  have h2 : ‖P - (‖P‖⁻¹ : ℝ) • P‖ ^ 2 = (‖P‖ - 1) ^ 2 := by
    rw [norm_sub_normalize_eq_abs (𝕜 := 𝕜) hP, sq_abs]
  have h3 : ‖(‖P‖⁻¹ : ℝ) • P - R'‖ ^ 2 = 2 - 2 * (‖P‖⁻¹ * RCLike.re ⟪P, R'⟫_𝕜) := by
    rw [norm_sub_sq (𝕜 := 𝕜) ((‖P‖⁻¹ : ℝ) • P) R', hUnorm, hR', one_pow, hsmul, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    ring
  rw [h1, h2, h3]
  field_simp [hPpos.ne']
  ring

/-- Unit normalization minimizes squared distance from `P ≠ 0` to the unit sphere. -/
theorem norm_sub_normalize_sq_le [Module ℝ H] [IsScalarTower ℝ 𝕜 H] {P R' : H} (hP : P ≠ 0)
    (hR' : ‖R'‖ = 1) :
    ‖P - (‖P‖⁻¹ : ℝ) • P‖ ^ 2 ≤ ‖P - R'‖ ^ 2 := by
  have hdiff := norm_sub_sq_sub_norm_sub_normalize_sq (𝕜 := 𝕜) hP hR'
  have hnonneg : 0 ≤ ‖P‖ * ‖(‖P‖⁻¹ : ℝ) • P - R'‖ ^ 2 := by positivity
  linarith

/-- Unit normalization minimizes distance from `P ≠ 0` to the unit sphere. -/
theorem norm_sub_normalize_le [Module ℝ H] [IsScalarTower ℝ 𝕜 H] {P R' : H} (hP : P ≠ 0)
    (hR' : ‖R'‖ = 1) :
    ‖P - (‖P‖⁻¹ : ℝ) • P‖ ≤ ‖P - R'‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sub_normalize_sq_le (𝕜 := 𝕜) hP hR')

/-- Unit normalization is the unique minimizer of squared distance from `P ≠ 0` to the unit
sphere. -/
theorem norm_sub_sq_eq_norm_sub_normalize_sq_iff [Module ℝ H] [IsScalarTower ℝ 𝕜 H] {P R' : H}
    (hP : P ≠ 0) (hR' : ‖R'‖ = 1) :
    ‖P - R'‖ ^ 2 = ‖P - (‖P‖⁻¹ : ℝ) • P‖ ^ 2 ↔ R' = (‖P‖⁻¹ : ℝ) • P := by
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  rw [← sub_eq_zero, norm_sub_sq_sub_norm_sub_normalize_sq (𝕜 := 𝕜) hP hR', mul_eq_zero,
    or_iff_right hPpos.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Unit normalization is the unique minimizer of distance from `P ≠ 0` to the unit sphere. -/
theorem norm_sub_eq_norm_sub_normalize_iff [Module ℝ H] [IsScalarTower ℝ 𝕜 H] {P R' : H}
    (hP : P ≠ 0) (hR' : ‖R'‖ = 1) :
    ‖P - R'‖ = ‖P - (‖P‖⁻¹ : ℝ) • P‖ ↔ R' = (‖P‖⁻¹ : ℝ) • P := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact norm_sub_sq_eq_norm_sub_normalize_sq_iff (𝕜 := 𝕜) hP hR'

end UnitVectorNormalization

section FrameRows

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The `j`-th synthesis row `i ↦ ⟪Φ i, b j⟫_𝕜` in `EuclideanSpace 𝕜 ι` of a finite family
`Φ : ι → E` with respect to an orthonormal basis `b`. -/
def frameRow {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) (j : κ) :
    EuclideanSpace 𝕜 ι :=
  WithLp.toLp 2 fun i ↦ ⟪Φ i, b j⟫_𝕜

/-- Definitional equation for `FiniteFrame.frameRow`. -/
theorem frameRow_def {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) (j : κ) :
    frameRow b Φ j = WithLp.toLp 2 fun i ↦ ⟪Φ i, b j⟫_𝕜 := rfl

@[simp, grind =]
theorem frameRow_apply {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) (j : κ)
    (i : ι) : frameRow b Φ j i = ⟪Φ i, b j⟫_𝕜 := rfl

/-- Two families are equal if and only if all of their synthesis rows with respect to a finite
orthonormal basis agree. -/
theorem frameRow_eq_iff {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E) (Φ Ψ : ι → E) :
    (∀ j, frameRow b Φ j = frameRow b Ψ j) ↔ Φ = Ψ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h j ↦ h ▸ rfl⟩
  refine b.repr.injective (PiLp.ext fun j ↦ ?_)
  have hj := congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v i) (h j)
  rw [frameRow_apply, frameRow_apply] at hj
  rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm (b j) (Φ i),
    ← inner_conj_symm (b j) (Ψ i), hj]

section FintypeRows

variable [Fintype ι]

/-- Inner product of two synthesis rows:
`⟪frameRow b Φ j, frameRow b Φ k⟫_𝕜 = ⟪b j, frameOp 𝕜 Φ (b k)⟫_𝕜`. -/
theorem inner_frameRow_frameRow {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E)
    (j k : κ) : ⟪frameRow b Φ j, frameRow b Φ k⟫_𝕜 = ⟪b j, frameOp 𝕜 Φ (b k)⟫_𝕜 := by
  rw [inner_frameOp_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameRow_apply, frameRow_apply, RCLike.inner_apply, inner_conj_symm, mul_comm]

/-- Squared norm of a synthesis row: `‖frameRow b Φ j‖ ^ 2 = ∑ i, ‖⟪Φ i, b j⟫_𝕜‖ ^ 2`. -/
theorem norm_frameRow_sq {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) (j : κ) :
    ‖frameRow b Φ j‖ ^ 2 = ∑ i, ‖⟪Φ i, b j⟫_𝕜‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Squared frame distance decomposed by synthesis rows:
`frameDist Φ Ψ ^ 2 = ∑ j, ‖frameRow b Φ j - frameRow b Ψ j‖ ^ 2`. -/
theorem frameDist_sq_eq_sum_frameRow {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E)
    (Φ Ψ : ι → E) :
    frameDist Φ Ψ ^ 2 = ∑ j, ‖frameRow b Φ j - frameRow b Ψ j‖ ^ 2 := by
  have hrow : ∀ j : κ, ‖frameRow b Φ j - frameRow b Ψ j‖ ^ 2 =
      ∑ i, ‖⟪b j, Φ i - Ψ i⟫_𝕜‖ ^ 2 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, frameRow_apply, frameRow_apply, ← inner_sub_left, norm_inner_symm]
  simp_rw [hrow]
  rw [Finset.sum_comm, frameDist_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (b.sum_sq_norm_inner_right (Φ i - Ψ i)).symm

/-- Frame distance decomposed by synthesis rows. -/
theorem frameDist_eq_sqrt_sum_frameRow {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E)
    (Φ Ψ : ι → E) :
    frameDist Φ Ψ = Real.sqrt (∑ j, ‖frameRow b Φ j - frameRow b Ψ j‖ ^ 2) := by
  rw [← frameDist_sq_eq_sum_frameRow b, Real.sqrt_sq (frameDist_nonneg Φ Ψ)]

section CompleteRows

variable [CompleteSpace E]

section ParsevalRows

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- With respect to any finite orthonormal basis `b`, `Φ` is a Parseval frame if and only if its
synthesis rows `frameRow b Φ` form an orthonormal family in `EuclideanSpace 𝕜 ι`. -/
theorem isParseval_iff_orthonormal_frameRow {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E)
    (Φ : ι → E) :
    IsParseval 𝕜 Φ ↔ Orthonormal 𝕜 (frameRow b Φ) := by
  classical
  rw [isParseval_iff_frameOp_eq_one, orthonormal_iff_ite]
  refine ⟨fun h j k ↦ ?_, fun h ↦ ?_⟩
  · rw [inner_frameRow_frameRow, h, one_apply_eq_self]
    exact orthonormal_iff_ite.mp b.orthonormal j k
  · apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun k ↦ ?_
    refine b.repr.injective (PiLp.ext fun j ↦ ?_)
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, one_apply_eq_self, OrthonormalBasis.coe_toBasis,
      ← inner_frameRow_frameRow, h j k, orthonormal_iff_ite.mp b.orthonormal j k]

end ParsevalRows

section EigenRows

variable [FiniteDimensional 𝕜 E]

variable (𝕜) in
/-- The `j`-th synthesis row of `Φ` with respect to the canonical orthonormal eigenbasis of
`frameOp 𝕜 Φ`. -/
def eigenFrameRow {n : ℕ} (hn : finrank 𝕜 E = n) (Φ : ι → E) (j : Fin n) :
    EuclideanSpace 𝕜 ι :=
  frameRow ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn) Φ j

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.eigenFrameRow`. -/
theorem eigenFrameRow_def {n : ℕ} (hn : finrank 𝕜 E = n) (Φ : ι → E) (j : Fin n) :
    eigenFrameRow 𝕜 hn Φ j =
      frameRow ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn) Φ j := rfl

@[simp, grind =]
theorem eigenFrameRow_apply {n : ℕ} (hn : finrank 𝕜 E = n) (Φ : ι → E) (j : Fin n) (i : ι) :
    eigenFrameRow 𝕜 hn Φ j i =
      ⟪Φ i, (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn j⟫_𝕜 := rfl

/-- Distinct eigenbasis synthesis rows of `Φ` are orthogonal in `EuclideanSpace 𝕜 ι`. -/
theorem inner_eigenFrameRow_eq_zero_of_ne {n : ℕ} (hn : finrank 𝕜 E = n) (Φ : ι → E)
    {j k : Fin n} (hjk : j ≠ k) :
    ⟪eigenFrameRow 𝕜 hn Φ j, eigenFrameRow 𝕜 hn Φ k⟫_𝕜 = 0 := by
  set hsym := (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric
  set b := hsym.eigenvectorBasis hn
  rw [eigenFrameRow_def, eigenFrameRow_def, inner_frameRow_frameRow]
  have hbk : frameOp 𝕜 Φ (b k) = (hsym.eigenvalues hn k : 𝕜) • b k :=
    hsym.apply_eigenvectorBasis hn k
  rw [hbk, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j k, ite_eq_right_iff.mpr
    (fun h ↦ (hjk h).elim), mul_zero]

/-- The squared norm of the `j`-th eigenbasis synthesis row equals the `j`-th eigenvalue of
`frameOp 𝕜 Φ`. -/
theorem norm_eigenFrameRow_sq {n : ℕ} (hn : finrank 𝕜 E = n) (Φ : ι → E) (j : Fin n) :
    ‖eigenFrameRow 𝕜 hn Φ j‖ ^ 2 =
      (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn j := by
  set hsym := (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric
  set b := hsym.eigenvectorBasis hn
  have hbj : frameOp 𝕜 Φ (b j) = (hsym.eigenvalues hn j : 𝕜) • b j :=
    hsym.apply_eigenvectorBasis hn j
  rw [eigenFrameRow_def, norm_frameRow_sq, ← re_inner_frameOp_self, hbj, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one j, one_pow, mul_one]

/-- The norm of the `j`-th eigenbasis synthesis row equals the square root of the `j`-th eigenvalue
of `frameOp 𝕜 Φ`. -/
theorem norm_eigenFrameRow {n : ℕ} (hn : finrank 𝕜 E = n) (Φ : ι → E) (j : Fin n) :
    ‖eigenFrameRow 𝕜 hn Φ j‖ =
      Real.sqrt ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn j) := by
  rw [← norm_eigenFrameRow_sq hn Φ j, Real.sqrt_sq (norm_nonneg _)]

section CasazzaKutyniok

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Lower norm bound `√A ≤ ‖eigenFrameRow 𝕜 hn Φ j‖` for an `(A, B)`-frame. -/
theorem HasBounds.le_norm_eigenFrameRow {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) {n : ℕ}
    (hn : finrank 𝕜 E = n) (j : Fin n) :
    Real.sqrt A ≤ ‖eigenFrameRow 𝕜 hn Φ j‖ := by
  rw [norm_eigenFrameRow]
  exact Real.sqrt_le_sqrt (((hasBounds_iff_eigenvalues hn).mp h).2.2 j).1

/-- Upper norm bound `‖eigenFrameRow 𝕜 hn Φ j‖ ≤ √B` for an `(A, B)`-frame. -/
theorem HasBounds.norm_eigenFrameRow_le {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) {n : ℕ}
    (hn : finrank 𝕜 E = n) (j : Fin n) :
    ‖eigenFrameRow 𝕜 hn Φ j‖ ≤ Real.sqrt B := by
  rw [norm_eigenFrameRow]
  exact Real.sqrt_le_sqrt (((hasBounds_iff_eigenvalues hn).mp h).2.2 j).2

/-- Every eigenbasis synthesis row of a finite frame has strictly positive norm. -/
theorem IsFrame.norm_eigenFrameRow_pos {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {n : ℕ}
    (hn : finrank 𝕜 E = n) (j : Fin n) : 0 < ‖eigenFrameRow 𝕜 hn Φ j‖ := by
  rw [norm_eigenFrameRow]
  exact Real.sqrt_pos.mpr ((isFrame_iff_forall_pos_eigenvalues hn).mp hΦ j)

/-- Every eigenbasis synthesis row of a finite frame is nonzero. -/
theorem IsFrame.eigenFrameRow_ne_zero {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {n : ℕ}
    (hn : finrank 𝕜 E = n) (j : Fin n) : eigenFrameRow 𝕜 hn Φ j ≠ 0 :=
  norm_pos_iff.mp (hΦ.norm_eigenFrameRow_pos hn j)

/-- In the eigenbasis of `frameOp 𝕜 Φ`, the `j`-th synthesis row of the canonical Parseval frame
`canonicalParseval 𝕜 Φ` is the unit normalization of `eigenFrameRow 𝕜 hn Φ j`. -/
theorem frameRow_canonicalParseval {n : ℕ} (hn : finrank 𝕜 E = n) (Φ : ι → E) (j : Fin n) :
    frameRow ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn)
        (canonicalParseval 𝕜 Φ) j =
      (‖eigenFrameRow 𝕜 hn Φ j‖⁻¹ : ℝ) • eigenFrameRow 𝕜 hn Φ j := by
  set hS := isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ
  set b := hS.isSymmetric.eigenvectorBasis hn
  ext i
  rw [frameRow_apply, canonicalParseval_apply, ← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_invSqrt,
    ContinuousLinearMap.invSqrt_apply_eigenvectorBasis hS hn j, inner_smul_right,
    PiLp.smul_apply, eigenFrameRow_apply, norm_eigenFrameRow, RCLike.real_smul_eq_coe_mul]

/-- **Casazza--Kutyniok spectral distance formula.** For any finite frame `Φ`, the squared
distance to its canonical Parseval frame equals `∑ j, (√(λ_j(S_Φ)) - 1) ^ 2`. -/
theorem IsFrame.frameDist_canonicalParseval_sq {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {n : ℕ}
    (hn : finrank 𝕜 E = n) :
    frameDist Φ (canonicalParseval 𝕜 Φ) ^ 2 =
      ∑ j : Fin n,
        (Real.sqrt ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn j) - 1) ^ 2 := by
  set b := (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn
  rw [frameDist_sq_eq_sum_frameRow b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frameRow_canonicalParseval hn Φ j, ← eigenFrameRow_def 𝕜 hn Φ j,
    norm_sub_normalize_eq_abs (𝕜 := 𝕜) (hΦ.eigenFrameRow_ne_zero hn j), sq_abs, norm_eigenFrameRow]

/-- **Casazza--Kutyniok trace distance formula.** For any finite frame `Φ`,
`d(Φ, Φ†) ^ 2 = Re tr(S_Φ + 1 - 2 • S_Φ¹/²)`. -/
theorem IsFrame.frameDist_canonicalParseval_sq_eq_trace {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    frameDist Φ (canonicalParseval 𝕜 Φ) ^ 2 =
      RCLike.re (LinearMap.trace 𝕜 E
        (frameOp 𝕜 Φ + 1 - (2 : 𝕜) • CFC.sqrt (frameOp 𝕜 Φ)).toLinearMap) := by
  rw [hΦ.frameDist_canonicalParseval_sq (rfl : finrank 𝕜 E = finrank 𝕜 E),
    ContinuousLinearMap.trace_sub_two_mul_cfcSqrt_eq_sum_sq (isSelfAdjoint_frameOp Φ)
      (frameOp_nonneg Φ) rfl]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Casazza--Kutyniok excess squared-distance identity.** For any finite frame `Φ` and any
Parseval frame `Ψ`, the difference `d(Φ, Ψ) ^ 2 - d(Φ, Φ†) ^ 2` equals the weighted sum of squared
row discrepancies `∑ j, √(λ_j(S_Φ)) * ‖row_j(Φ†) - row_j(Ψ)‖ ^ 2`. -/
theorem IsFrame.frameDist_sq_sub_frameDist_canonicalParseval_sq {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hΨ : IsParseval 𝕜 Ψ) {n : ℕ} (hn : finrank 𝕜 E = n) :
    frameDist Φ Ψ ^ 2 - frameDist Φ (canonicalParseval 𝕜 Φ) ^ 2 =
      ∑ j : Fin n, Real.sqrt ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues hn j) *
        ‖frameRow ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn)
            (canonicalParseval 𝕜 Φ) j -
          frameRow ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn)
            Ψ j‖ ^ 2 := by
  set b := (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis hn
  have hΨ_orth : Orthonormal 𝕜 (frameRow b Ψ) :=
    (isParseval_iff_orthonormal_frameRow b Ψ).mp hΨ
  rw [frameDist_sq_eq_sum_frameRow b Φ Ψ, frameDist_sq_eq_sum_frameRow b Φ (canonicalParseval 𝕜 Φ),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frameRow_canonicalParseval hn Φ j, ← eigenFrameRow_def 𝕜 hn Φ j,
    ← norm_eigenFrameRow hn Φ j]
  exact norm_sub_sq_sub_norm_sub_normalize_sq (𝕜 := 𝕜) (hΦ.eigenFrameRow_ne_zero hn j)
    (hΨ_orth.norm_eq_one j)

/-- **Casazza--Kutyniok closest Parseval frame theorem (squared form).** Among all Parseval frames
`Ψ : ι → E`, the canonical Parseval frame `Φ†` minimizes `frameDist Φ Ψ ^ 2`. -/
theorem IsFrame.frameDist_canonicalParseval_sq_le {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hΨ : IsParseval 𝕜 Ψ) :
    frameDist Φ (canonicalParseval 𝕜 Φ) ^ 2 ≤ frameDist Φ Ψ ^ 2 := by
  have hdiff := hΦ.frameDist_sq_sub_frameDist_canonicalParseval_sq hΨ
    (rfl : finrank 𝕜 E = finrank 𝕜 E)
  have hnonneg : 0 ≤ frameDist Φ Ψ ^ 2 - frameDist Φ (canonicalParseval 𝕜 Φ) ^ 2 := by
    rw [hdiff]
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  linarith

/-- **Casazza--Kutyniok closest Parseval frame theorem.** Among all Parseval frames `Ψ : ι → E`,
the canonical Parseval frame `Φ†` minimizes `frameDist Φ Ψ`. -/
theorem IsFrame.frameDist_canonicalParseval_le {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hΨ : IsParseval 𝕜 Ψ) :
    frameDist Φ (canonicalParseval 𝕜 Φ) ≤ frameDist Φ Ψ :=
  (sq_le_sq₀ (frameDist_nonneg _ _) (frameDist_nonneg _ _)).mp
    (hΦ.frameDist_canonicalParseval_sq_le hΨ)

/-- **Casazza--Kutyniok uniqueness (squared form).** A Parseval frame `Ψ` attains
`frameDist Φ Ψ ^ 2 = frameDist Φ (canonicalParseval 𝕜 Φ) ^ 2` if and only if
`Ψ = canonicalParseval 𝕜 Φ`. -/
theorem IsFrame.frameDist_sq_eq_canonicalParseval_iff {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hΨ : IsParseval 𝕜 Ψ) :
    frameDist Φ Ψ ^ 2 = frameDist Φ (canonicalParseval 𝕜 Φ) ^ 2 ↔
      Ψ = canonicalParseval 𝕜 Φ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  set b := (isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvectorBasis
    (rfl : finrank 𝕜 E = finrank 𝕜 E)
  have hsum : ∑ j : Fin (finrank 𝕜 E),
      Real.sqrt ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues rfl j) *
        ‖frameRow b (canonicalParseval 𝕜 Φ) j - frameRow b Ψ j‖ ^ 2 = 0 := by
    rw [← hΦ.frameDist_sq_sub_frameDist_canonicalParseval_sq hΨ rfl, heq, sub_self]
  have hpos := (isFrame_iff_forall_pos_eigenvalues (rfl : finrank 𝕜 E = finrank 𝕜 E)).mp hΦ
  refine (frameRow_eq_iff b Ψ (canonicalParseval 𝕜 Φ)).mp fun j ↦ ?_
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp hsum j
    (Finset.mem_univ j)
  have hsqrt_pos :
      0 < Real.sqrt ((isSelfAdjoint_frameOp (𝕜 := 𝕜) Φ).isSymmetric.eigenvalues rfl j) :=
    Real.sqrt_pos.mpr (hpos j)
  have hnorm0 : ‖frameRow b (canonicalParseval 𝕜 Φ) j - frameRow b Ψ j‖ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left hsqrt_pos.ne')
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- **Casazza--Kutyniok uniqueness.** The canonical Parseval frame is the unique closest Parseval
frame to `Φ` in `frameDist`. -/
theorem IsFrame.frameDist_eq_canonicalParseval_iff {Φ Ψ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    (hΨ : IsParseval 𝕜 Ψ) :
    frameDist Φ Ψ = frameDist Φ (canonicalParseval 𝕜 Φ) ↔
      Ψ = canonicalParseval 𝕜 Φ := by
  rw [← sq_eq_sq₀ (frameDist_nonneg _ _) (frameDist_nonneg _ _)]
  exact hΦ.frameDist_sq_eq_canonicalParseval_iff hΨ

end CasazzaKutyniok

end EigenRows

end CompleteRows

end FintypeRows

end FrameRows

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)` viewed as a `Fin 2`-indexed frame. -/
def stdFrameFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

/-- Anisotropic orthogonal frame `(e₀, 2 e₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def anisotropicFrameFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

/-- Scaled tight frame `(2 e₀, 2 e₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def scaledFrameFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

/-- Rank-one degenerate family `(e₀, e₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rankOneFrameFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

private lemma sum_inner_sq_diag (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, ‖⟪(match i with
      | 0 => WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ)
      | 1 => WithLp.toLp 2 (![0, b] : Fin 2 → ℝ)), x⟫_ℝ‖ ^ 2 =
      a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2 := by
  rw [Fin.sum_univ_two]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma frameOp_diag_eq (a b : ℝ) :
    frameOp ℝ (fun i : Fin 2 ↦ match i with
      | 0 => WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ)
      | 1 => WithLp.toLp 2 (![0, b] : Fin 2 → ℝ)) =
      ContinuousLinearMap.diagFinTwo (a ^ 2) (b ^ 2) := by
  ext x j
  rw [frameOp_apply, Fin.sum_univ_two, ContinuousLinearMap.diagFinTwo_apply]
  fin_cases j <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] <;> ring

private lemma sum_inner_sq_anisotropic (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, ‖⟪anisotropicFrameFinTwo i, x⟫_ℝ‖ ^ 2 = x 0 ^ 2 + 4 * x 1 ^ 2 := by
  convert sum_inner_sq_diag 1 2 x using 1
  · exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl
  · ring

/-- The standard basis family `stdFrameFinTwo` is a Parseval frame on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem isParseval_stdFrameFinTwo : IsParseval ℝ stdFrameFinTwo := fun x ↦ by
  rw [norm_sq_finTwo]
  convert sum_inner_sq_diag 1 1 x using 1
  · exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl
  · ring

/-- The standard basis Parseval frame is fixed by `canonicalParseval`. -/
theorem canonicalParseval_stdFrameFinTwo :
    canonicalParseval ℝ stdFrameFinTwo = stdFrameFinTwo :=
  isParseval_stdFrameFinTwo.canonicalParseval_eq_self

/-- `anisotropicFrameFinTwo` has exact frame bounds `(1, 4)`. -/
theorem hasBounds_anisotropicFrameFinTwo : HasBounds ℝ 1 4 anisotropicFrameFinTwo :=
  ⟨by norm_num, by norm_num, fun x ↦ by
    rw [sum_inner_sq_anisotropic, norm_sq_finTwo]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩

/-- `anisotropicFrameFinTwo` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_anisotropicFrameFinTwo : IsFrame ℝ anisotropicFrameFinTwo :=
  hasBounds_anisotropicFrameFinTwo.isFrame

/-- Separation witness: `anisotropicFrameFinTwo` is a frame yet not `A`-tight for any `A : ℝ`. -/
theorem not_isTight_anisotropicFrameFinTwo (A : ℝ) : ¬ IsTight ℝ A anisotropicFrameFinTwo := by
  intro h
  have h0 := h.sum_norm_inner_sq (WithLp.toLp 2 ![1, 0])
  have h1 := h.sum_norm_inner_sq (WithLp.toLp 2 ![0, 1])
  rw [sum_inner_sq_anisotropic, norm_sq_finTwo] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

/-- The canonical Parseval frame of `anisotropicFrameFinTwo` is `stdFrameFinTwo`. -/
theorem canonicalParseval_anisotropicFrameFinTwo :
    canonicalParseval ℝ anisotropicFrameFinTwo = stdFrameFinTwo := by
  have hS : frameOp ℝ anisotropicFrameFinTwo = ContinuousLinearMap.diagFinTwo 1 4 := by
    convert frameOp_diag_eq 1 2 using 2
    · funext i; fin_cases i <;> rfl
    · norm_num
    · norm_num
  have hinv : (frameOp ℝ anisotropicFrameFinTwo).invSqrt =
      ContinuousLinearMap.diagFinTwo 1 (2 : ℝ)⁻¹ :=
    hS ▸ ContinuousLinearMap.witness_diagOneFour_finTwo.2.2.2.2.1
  funext i
  rw [canonicalParseval_apply, hinv]
  fin_cases i <;> (ext j; fin_cases j <;> simp [anisotropicFrameFinTwo, stdFrameFinTwo])

/-- The distance from `anisotropicFrameFinTwo` to its canonical Parseval frame is `1`. -/
theorem frameDist_anisotropicFrameFinTwo_canonicalParseval :
    frameDist anisotropicFrameFinTwo (canonicalParseval ℝ anisotropicFrameFinTwo) = 1 := by
  rw [canonicalParseval_anisotropicFrameFinTwo, frameDist_def, Fin.sum_univ_two,
    norm_sq_finTwo, norm_sq_finTwo]
  simp [anisotropicFrameFinTwo, stdFrameFinTwo]; norm_num

/-- `scaledFrameFinTwo` is a `4`-tight frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTight_scaledFrameFinTwo : IsTight ℝ 4 scaledFrameFinTwo :=
  ⟨by norm_num, fun x ↦ by
    rw [norm_sq_finTwo]
    convert sum_inner_sq_diag 2 2 x using 1
    · exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl
    · ring⟩

/-- Separation witness: `scaledFrameFinTwo` is `4`-tight yet not a Parseval frame. -/
theorem not_isParseval_scaledFrameFinTwo : ¬ IsParseval ℝ scaledFrameFinTwo := by
  intro hp
  have h1 := hp (WithLp.toLp 2 ![1, 0])
  have h4 := isTight_scaledFrameFinTwo.sum_norm_inner_sq (WithLp.toLp 2 ![1, 0])
  rw [norm_sq_finTwo] at h1 h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h4
  linarith

/-- The canonical Parseval frame of `scaledFrameFinTwo` is `stdFrameFinTwo`. -/
theorem canonicalParseval_scaledFrameFinTwo :
    canonicalParseval ℝ scaledFrameFinTwo = stdFrameFinTwo := by
  have hS : frameOp ℝ scaledFrameFinTwo = (4 : ℝ) • 1 :=
    (isTight_iff_frameOp_eq_smul_one.mp isTight_scaledFrameFinTwo).2
  have hsp : IsStrictlyPositive (frameOp ℝ scaledFrameFinTwo) :=
    isFrame_iff_isStrictlyPositive_frameOp.mp isTight_scaledFrameFinTwo.isFrame
  have hinv : (frameOp ℝ scaledFrameFinTwo).invSqrt = (2 : ℝ)⁻¹ • 1 := by
    refine ((ContinuousLinearMap.eq_invSqrt_iff hsp).mpr ⟨?_, ?_⟩).symm
    · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
          simp [real_inner_smul_left, real_inner_smul_right],
        fun x ↦ by
          simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, smul_apply,
            one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
          positivity⟩
    · rw [hS]; ext x j; simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
        PiLp.smul_apply, smul_eq_mul]; ring
  funext i
  rw [canonicalParseval_apply, hinv, smul_apply, one_apply_eq_self]
  fin_cases i <;> (ext j; fin_cases j <;> simp [scaledFrameFinTwo, stdFrameFinTwo])

/-- Sharpness witness: for the non-Parseval tight frame `scaledFrameFinTwo`, the mixed sum
`∑ i, ⟪Φ† i, x⟫ • Φ i` fails to reconstruct `x`. -/
theorem exists_mixed_sum_ne_self_scaledFrameFinTwo :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      ∑ i : Fin 2, ⟪canonicalParseval ℝ scaledFrameFinTwo i, x⟫_ℝ • scaledFrameFinTwo i ≠ x := by
  refine ⟨WithLp.toLp 2 ![1, 0], fun h ↦ ?_⟩
  rw [canonicalParseval_scaledFrameFinTwo] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, stdFrameFinTwo,
    scaledFrameFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0

/-- Sharpness witness: for `scaledFrameFinTwo`, `frameDist Φ Φ† ^ 2 = 2`, refuting the erroneous
formula `∑ j, (1 - (√(λ_j))⁻¹) ^ 2 = 1 / 2`. -/
theorem frameDist_scaledFrameFinTwo_ne_invSqrt_sum :
    frameDist scaledFrameFinTwo (canonicalParseval ℝ scaledFrameFinTwo) ^ 2 = 2 ∧
      frameDist scaledFrameFinTwo (canonicalParseval ℝ scaledFrameFinTwo) ^ 2 ≠
        ∑ j : Fin 2,
          (1 - (Real.sqrt
            ((isSelfAdjoint_frameOp (𝕜 := ℝ) scaledFrameFinTwo).isSymmetric.eigenvalues
              (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) j))⁻¹) ^ 2 := by
  have hdist : frameDist scaledFrameFinTwo (canonicalParseval ℝ scaledFrameFinTwo) ^ 2 = 2 := by
    rw [canonicalParseval_scaledFrameFinTwo, frameDist_sq, Fin.sum_univ_two,
      norm_sq_finTwo, norm_sq_finTwo]
    simp [scaledFrameFinTwo, stdFrameFinTwo]; norm_num
  have heig : ∀ j : Fin 2,
      (isSelfAdjoint_frameOp (𝕜 := ℝ) scaledFrameFinTwo).isSymmetric.eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) j = 4 := fun j ↦ by
    have h4 := (hasBounds_iff_eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).mp isTight_scaledFrameFinTwo.hasBounds
    exact le_antisymm (h4.2.2 j).2 (h4.2.2 j).1
  refine ⟨hdist, ?_⟩
  simp_rw [heig, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hdist, Fin.sum_univ_two]
  norm_num

/-- Non-frame witness: the rank-one family `rankOneFrameFinTwo` is not a frame on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isFrame_rankOneFrameFinTwo : ¬ IsFrame ℝ rankOneFrameFinTwo := by
  intro ⟨A, B, hAB⟩
  have hlo := hAB.lower_bound (WithLp.toLp 2 ![0, 1])
  rw [norm_sq_finTwo] at hlo
  simp only [rankOneFrameFinTwo, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one] at hlo
  norm_num at hlo
  linarith [hAB.pos_lower]

end Witnesses

end FiniteFrame
