module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.GeneralizedFrame.Operators
public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Defs

/-!
# Fusion Frame Operators, Tightness Characterizations, and Painless RKHS Frames

Bounded linear fusion analysis, synthesis, and frame operators, operator-theoretic tightness
characterizations for fusion frames and classical Hilbert frames, multiplication operators and
painless frames and fusion frames on scalar reproducing kernel Hilbert spaces, and concrete
non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)` under standard Lean axioms.

## Main declarations

- Fusion operators (`PaperLib.InnerProductSpace`): `fusionAnalysisCLM`, `fusionAnalysisCLM_def`,
  `fusionAnalysisCLM_apply`, `fusionSynthesisCLM`, `fusionSynthesisCLM_def`,
  `adjoint_fusionSynthesisCLM`, `adjoint_fusionAnalysisCLM`, `fusionSynthesisCLM_single`,
  `hasSum_fusionSynthesisCLM`, `fusionFrameCLM`, `fusionFrameCLM_def`, `fusionFrameCLM_apply`,
  `hasSum_fusionFrameCLM`, `isSelfAdjoint_fusionFrameCLM`, `isPositive_fusionFrameCLM`,
  `isUnit_fusionFrameCLM_of_isFusionFrame`, `isFusionFrame_iff_isUnit_fusionFrameCLM`,
  `fusionFrameCLM_comp_ringInverse`, `ringInverse_comp_fusionFrameCLM`,
  `hasSum_fusionFrame_reconstruct_left`, `hasSum_fusionFrame_reconstruct_right`.
- Tightness characterizations (`PaperLib.InnerProductSpace`):
  `isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul`,
  `IsFusionFrame.isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul`,
  `IsFusionFrame.isParsevalFusionFrame_iff_fusionFrameCLM_eq_id`,
  `isTightFrame_iff_frameCLM_eq_smul`, `isParsevalFrame_iff_frameCLM_eq_id`.
- Painless operators and RKHS frames (`PaperLib.InnerProductSpace`):
  `IsMultiplicationOperator`, `isMultiplicationOperator_def`, `isMultiplicationOperator_iff`,
  `IsMultiplicationOperator.of_eq`, `isMultiplicationOperator_smul_iff`, `IsPainlessFrame`,
  `isPainlessFrame_def`, `isPainlessFrame_iff`, `IsPainlessFusionFrame`,
  `isPainlessFusionFrame_def`, `isPainlessFusionFrame_iff`,
  `re_multiplier_bounds_of_isMultiplicationOperator`,
  `ringInverse_apply_eq_inv_mul_of_isMultiplicationOperator`,
  `exists_real_multiplier_bounds_of_isMultiplicationOperator`.

## References

* P. G. Casazza, M. Fickus, D. G. Mixon, Y. Wang, and Z. Zhou, *Constructing tight fusion frames*,
  Appl. Comput. Harmon. Anal. **30** (2011), 175–187, `doi:10.1016/j.acha.2010.05.002`.
* P. G. Massey, M. A. Ruiz, and D. Stojanoff, *The structure of minimizers of the frame potential on
  fusion frames*, J. Fourier Anal. Appl. **16** (2010), 514–543, `doi:10.1007/s00041-009-9098-5`.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, `doi:10.1017/cbo9781316219232`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser Boston, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
* Lukas Köhldorfer, Peter Balazs, *On the relation of the frame-related operators of fusion
  frame systems*, arXiv:2303.15129 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

section FusionFramePainless
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Fusion analysis, synthesis, and frame operators -/

section FusionOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}

/-- The bounded linear fusion analysis operator `C_V : H →L[𝕜] lp (fun i ↦ V i) 2`, defined as
`gAnalysisCLM (fusionGFamily V v)`. -/
noncomputable def fusionAnalysisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : H →L[𝕜] lp (fun i ↦ V i) 2 :=
  gAnalysisCLM (fusionGFamily V v)

/-- Definitional equation for `PaperLib.InnerProductSpace.fusionAnalysisCLM`. -/
theorem fusionAnalysisCLM_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)] (v : ι → ℝ) :
    fusionAnalysisCLM V v = gAnalysisCLM (fusionGFamily V v) := by rfl

/-- Coordinate evaluation of `fusionAnalysisCLM` for a Bessel fusion sequence. -/
theorem fusionAnalysisCLM_apply (hV : IsBesselFusionSequence V v) (f : H) (i : ι) :
    (fusionAnalysisCLM V v f : ∀ i, V i) i = (v i : 𝕜) • (V i).orthogonalProjectionOnto f := by
  have hB : IsGBessel (fusionGFamily V v) := (isBesselFusionSequence_iff_isGBessel.mp hV).2
  rw [fusionAnalysisCLM_def, gAnalysisCLM_apply hB f i, fusionGFamily_apply]

section FusionOperatorsComplete

variable [CompleteSpace H]

/-- The bounded linear fusion synthesis operator `D_V : lp (fun i ↦ V i) 2 →L[𝕜] H`, defined as
`gSynthesisCLM (fusionGFamily V v)`. -/
noncomputable def fusionSynthesisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : lp (fun i ↦ V i) 2 →L[𝕜] H :=
  gSynthesisCLM (fusionGFamily V v)

/-- Definitional equation for `PaperLib.InnerProductSpace.fusionSynthesisCLM`. -/
theorem fusionSynthesisCLM_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)] (v : ι → ℝ) :
    fusionSynthesisCLM V v = gSynthesisCLM (fusionGFamily V v) := by rfl

/-- The adjoint of `fusionSynthesisCLM V v` is `fusionAnalysisCLM V v`. -/
@[simp] theorem adjoint_fusionSynthesisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : (fusionSynthesisCLM V v).adjoint = fusionAnalysisCLM V v :=
  adjoint_gSynthesisCLM (fusionGFamily V v)

/-- The adjoint of `fusionAnalysisCLM V v` is `fusionSynthesisCLM V v`. -/
@[simp] theorem adjoint_fusionAnalysisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : (fusionAnalysisCLM V v).adjoint = fusionSynthesisCLM V v := by
  rw [fusionAnalysisCLM_def, fusionSynthesisCLM_def, gSynthesisCLM_def]

/-- Action of `fusionSynthesisCLM V v` on a single-coordinate sequence `lp.single 2 i g`. -/
theorem fusionSynthesisCLM_single [DecidableEq ι] (hV : IsBesselFusionSequence V v) (i : ι)
    (g : V i) : fusionSynthesisCLM V v (lp.single 2 i g) = (v i : 𝕜) • (g : H) := by
  have hB : IsGBessel (fusionGFamily V v) := (isBesselFusionSequence_iff_isGBessel.mp hV).2
  rw [fusionSynthesisCLM_def, gSynthesisCLM_single hB, adjoint_fusionGFamily_apply]

/-- Unconditional series representation
`HasSum (fun i ↦ (v i : 𝕜) • (c i : H)) (fusionSynthesisCLM V v c)` for a Bessel fusion sequence. -/
theorem hasSum_fusionSynthesisCLM (hV : IsBesselFusionSequence V v) (c : lp (fun i ↦ V i) 2) :
    HasSum (fun i ↦ (v i : 𝕜) • (c i : H)) (fusionSynthesisCLM V v c) := by
  have hB : IsGBessel (fusionGFamily V v) := (isBesselFusionSequence_iff_isGBessel.mp hV).2
  rw [fusionSynthesisCLM_def]
  simpa only [adjoint_fusionGFamily_apply] using hasSum_gSynthesisCLM hB c

/-- The bounded linear fusion frame operator `S_V := D_V ∘ C_V : H →L[𝕜] H`, defined as
`gFrameCLM (fusionGFamily V v)`. -/
noncomputable def fusionFrameCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : H →L[𝕜] H :=
  gFrameCLM (fusionGFamily V v)

/-- Definitional equation for `PaperLib.InnerProductSpace.fusionFrameCLM`. -/
theorem fusionFrameCLM_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)] (v : ι → ℝ) :
    fusionFrameCLM V v = (fusionSynthesisCLM V v).comp (fusionAnalysisCLM V v) := by
  rw [fusionFrameCLM, gFrameCLM_def, fusionSynthesisCLM_def, fusionAnalysisCLM_def]

/-- Pointwise evaluation
`fusionFrameCLM V v f = fusionSynthesisCLM V v (fusionAnalysisCLM V v f)`. -/
theorem fusionFrameCLM_apply (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (f : H) :
    fusionFrameCLM V v f = fusionSynthesisCLM V v (fusionAnalysisCLM V v f) := by
  rw [fusionFrameCLM_def, ContinuousLinearMap.comp_apply]

/-- Unconditional series representation
`HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) • (V i).starProjection f) (fusionFrameCLM V v f)` for a
Bessel fusion sequence. -/
theorem hasSum_fusionFrameCLM (hV : IsBesselFusionSequence V v) (f : H) :
    HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) • (V i).starProjection f) (fusionFrameCLM V v f) := by
  have hB : IsGBessel (fusionGFamily V v) := (isBesselFusionSequence_iff_isGBessel.mp hV).2
  have hterm : (fun i ↦ (fusionGFamily V v i).adjoint (fusionGFamily V v i f)) =
      (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) • (V i).starProjection f) := by
    funext i
    rw [adjoint_fusionGFamily_apply, fusionGFamily_apply, Submodule.coe_smul_of_tower,
      Submodule.coe_orthogonalProjectionOnto_apply, smul_smul, ← RCLike.ofReal_mul, sq]
  have hs := hasSum_gFrameCLM hB f
  rw [hterm] at hs
  exact hs

/-- Self-adjointness of `fusionFrameCLM V v`. -/
theorem isSelfAdjoint_fusionFrameCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : IsSelfAdjoint (fusionFrameCLM V v) :=
  isSelfAdjoint_gFrameCLM (fusionGFamily V v)

/-- Positivity of `fusionFrameCLM V v`. -/
theorem isPositive_fusionFrameCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : ContinuousLinearMap.IsPositive (fusionFrameCLM V v) :=
  isPositive_gFrameCLM (fusionGFamily V v)

/-- The fusion frame operator of a fusion frame is invertible in `H →L[𝕜] H`. -/
theorem isUnit_fusionFrameCLM_of_isFusionFrame (hV : IsFusionFrame V v) :
    IsUnit (fusionFrameCLM V v) :=
  isGFrame_iff_isUnit_gFrameCLM.mp (isFusionFrame_iff_isGFrame.mp hV).2

/-- Given positive weights `∀ i, 0 < v i`, `(V, v)` is a fusion frame if and only if
`fusionFrameCLM V v` is a unit in `H →L[𝕜] H`. -/
theorem isFusionFrame_iff_isUnit_fusionFrameCLM (hv : ∀ i, 0 < v i) :
    IsFusionFrame V v ↔ IsUnit (fusionFrameCLM V v) := by
  rw [isFusionFrame_iff_isGFrame, and_iff_right hv, isGFrame_iff_isUnit_gFrameCLM]; rfl

/-- Right-inverse identity `(fusionFrameCLM V v).comp (Ring.inverse (fusionFrameCLM V v)) = 1`. -/
theorem fusionFrameCLM_comp_ringInverse (hV : IsFusionFrame V v) :
    (fusionFrameCLM V v).comp (Ring.inverse (fusionFrameCLM V v)) = 1 :=
  gFrameCLM_comp_ringInverse (isFusionFrame_iff_isGFrame.mp hV).2

/-- Left-inverse identity `(Ring.inverse (fusionFrameCLM V v)).comp (fusionFrameCLM V v) = 1`. -/
theorem ringInverse_comp_fusionFrameCLM (hV : IsFusionFrame V v) :
    (Ring.inverse (fusionFrameCLM V v)).comp (fusionFrameCLM V v) = 1 :=
  ringInverse_comp_gFrameCLM (isFusionFrame_iff_isGFrame.mp hV).2

/-- Unconditional fusion frame reconstruction
`HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) • (V i).starProjection (Ring.inverse S_V f)) f`. -/
theorem hasSum_fusionFrame_reconstruct_left (hV : IsFusionFrame V v) (f : H) :
    HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) •
      (V i).starProjection (Ring.inverse (fusionFrameCLM V v) f)) f := by
  have hs := hasSum_fusionFrameCLM hV.isBesselFusionSequence (Ring.inverse (fusionFrameCLM V v) f)
  have hid : fusionFrameCLM V v (Ring.inverse (fusionFrameCLM V v) f) = f := by
    rw [← ContinuousLinearMap.comp_apply, fusionFrameCLM_comp_ringInverse hV, one_apply_eq_self]
  rwa [hid] at hs

/-- Unconditional fusion frame reconstruction
`HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) • Ring.inverse S_V ((V i).starProjection f)) f`. -/
theorem hasSum_fusionFrame_reconstruct_right (hV : IsFusionFrame V v) (f : H) :
    HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) •
      Ring.inverse (fusionFrameCLM V v) ((V i).starProjection f)) f := by
  have hs := (Ring.inverse (fusionFrameCLM V v)).hasSum
    (hasSum_fusionFrameCLM hV.isBesselFusionSequence f)
  have hid : Ring.inverse (fusionFrameCLM V v) (fusionFrameCLM V v f) = f := by
    rw [← ContinuousLinearMap.comp_apply, ringInverse_comp_fusionFrameCLM hV, one_apply_eq_self]
  simpa only [map_smul, hid] using hs

end FusionOperatorsComplete

end FusionOperators

/-! ### Tightness characterizations for g-frames, fusion frames, and classical frames -/

section TightnessCharacterizations

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]

private lemma isSelfAdjoint_ofReal_smul_id_aux (A : ℝ) :
    IsSelfAdjoint ((A : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
  rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_id, RCLike.star_def, RCLike.conj_ofReal]

private lemma isTightGFrameWithBound_iff_gFrameCLM_eq_smul {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)] [∀ i, CompleteSpace (K i)]
    {Λ : ∀ i : ι, H →L[𝕜] K i} {A : ℝ} (hA : 0 < A) :
    IsTightGFrameWithBound Λ A ↔
      IsGBessel Λ ∧ gFrameCLM Λ = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  refine ⟨fun hΛ ↦ ⟨hΛ.isGFrame.isGBessel, ?_⟩, fun ⟨hB, heq⟩ ↦ ?_⟩
  · have hsym : ((gFrameCLM Λ - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) :
        H →ₗ[𝕜] H).IsSymmetric :=
      ((isSelfAdjoint_gFrameCLM Λ).sub (isSelfAdjoint_ofReal_smul_id_aux (𝕜 := 𝕜) A)).isSymmetric
    have hzero : (gFrameCLM Λ - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) = 0 := by
      rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
        ← hsym.inner_map_self_eq_zero]
      intro f
      change ⟪(gFrameCLM Λ - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) f, f⟫_𝕜 = 0
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_gFrameCLM_left, inner_self_eq_norm_sq_to_K, inner_smul_left, RCLike.conj_ofReal,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        norm_gAnalysisCLM_apply_sq hΛ.isGFrame.isGBessel, hΛ.tsum_eq f, sub_self]
    exact sub_eq_zero.mp hzero
  · rw [isTightGFrameWithBound_iff, isGFrameWithBounds_iff]
    refine ⟨hA, le_rfl, fun f ↦ ⟨hB.summable f, ?_, ?_⟩⟩
    · have htsum : ∑' i, ‖Λ i f‖ ^ 2 = A * ‖f‖ ^ 2 := by
        rw [← re_inner_gFrameCLM_self hB f, heq, smul_apply, ContinuousLinearMap.id_apply,
          inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          ← RCLike.ofReal_mul, RCLike.ofReal_re]
      exact htsum.ge
    · have htsum : ∑' i, ‖Λ i f‖ ^ 2 = A * ‖f‖ ^ 2 := by
        rw [← re_inner_gFrameCLM_self hB f, heq, smul_apply, ContinuousLinearMap.id_apply,
          inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          ← RCLike.ofReal_mul, RCLike.ofReal_re]
      exact htsum.le

/-- Given positive weights `∀ i, 0 < v i` and `0 < A`, `(V, v)` is an `A`-tight fusion frame if and
only if it is a Bessel fusion sequence with `fusionFrameCLM V v = (A : 𝕜) • id`. -/
theorem isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul
    {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ} {A : ℝ}
    (hv : ∀ i, 0 < v i) (hA : 0 < A) :
    IsTightFusionFrameWithBound V v A ↔
      IsBesselFusionSequence V v ∧ fusionFrameCLM V v = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [isTightFusionFrameWithBound_iff_isTightGFrameWithBound, and_iff_right hv,
    isTightGFrameWithBound_iff_gFrameCLM_eq_smul hA, isBesselFusionSequence_iff_isGBessel,
    and_iff_right hv]
  rfl

/-- A fusion frame `(V, v)` is `A`-tight (`0 < A`) if and only if
`fusionFrameCLM V v = (A : 𝕜) • id`. -/
theorem IsFusionFrame.isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul
    {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ} {A : ℝ}
    (hV : IsFusionFrame V v) (hA : 0 < A) :
    IsTightFusionFrameWithBound V v A ↔
      fusionFrameCLM V v = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [PaperLib.InnerProductSpace.isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul
    hV.weight_pos hA, and_iff_right hV.isBesselFusionSequence]

/-- A fusion frame `(V, v)` is a Parseval fusion frame if and only if
`fusionFrameCLM V v = ContinuousLinearMap.id 𝕜 H`. -/
theorem IsFusionFrame.isParsevalFusionFrame_iff_fusionFrameCLM_eq_id
    {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ} (hV : IsFusionFrame V v) :
    IsParsevalFusionFrame V v ↔ fusionFrameCLM V v = ContinuousLinearMap.id 𝕜 H := by
  rw [isParsevalFusionFrame_iff, ← isTightFusionFrameWithBound_iff,
    hV.isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul zero_lt_one,
    RCLike.ofReal_one, one_smul]

/-- For a classical frame `ψ` (`∃ A₀ B₀, IsHilbertFrame 𝕜 ψ A₀ B₀`) and `0 < A`, `ψ` is
`A`-tight if and only if `gFrameCLM (scalarGFamily 𝕜 ψ) = (A : 𝕜) • id`. -/
theorem isTightFrame_iff_frameCLM_eq_smul {ψ : ι → H} {A : ℝ}
    (hψ : ∃ A₀ B₀, IsHilbertFrame 𝕜 ψ A₀ B₀) (hA : 0 < A) :
    IsTightFrame 𝕜 ψ A ↔
      gFrameCLM (scalarGFamily 𝕜 ψ) = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  have hB : IsGBessel (scalarGFamily 𝕜 ψ) := (isGFrame_scalarGFamily_iff.mpr hψ).isGBessel
  rw [← isTightGFrameWithBound_scalarGFamily_iff,
    isTightGFrameWithBound_iff_gFrameCLM_eq_smul hA, and_iff_right hB]

/-- For a classical frame `ψ`, `ψ` is a Parseval frame if and only if
`gFrameCLM (scalarGFamily 𝕜 ψ) = ContinuousLinearMap.id 𝕜 H`. -/
theorem isParsevalFrame_iff_frameCLM_eq_id {ψ : ι → H}
    (hψ : ∃ A₀ B₀, IsHilbertFrame 𝕜 ψ A₀ B₀) :
    IsParsevalFrame 𝕜 ψ ↔ gFrameCLM (scalarGFamily 𝕜 ψ) = ContinuousLinearMap.id 𝕜 H := by
  rw [isParsevalFrame_iff, ← isTightFrame_iff,
    isTightFrame_iff_frameCLM_eq_smul hψ zero_lt_one, RCLike.ofReal_one, one_smul]

end TightnessCharacterizations

/-! ### Painless operators, painless frames, and painless fusion frames on RKHSs -/

section PainlessRKHS

variable {𝕜 H X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [RKHS 𝕜 H X 𝕜]

/-- A bounded linear operator `T : H →L[𝕜] H` on a scalar RKHS `[RKHS 𝕜 H X 𝕜]` is a
multiplication operator if there exists `m : X → 𝕜` such that `(T f) x = m x * f x` for all
`f : H` and `x : X`. -/
def IsMultiplicationOperator (T : H →L[𝕜] H) : Prop :=
  ∃ m : X → 𝕜, ∀ (f : H) (x : X), (T f) x = m x * f x

/-- Definitional equation for `PaperLib.InnerProductSpace.IsMultiplicationOperator`. -/
theorem isMultiplicationOperator_def (T : H →L[𝕜] H) :
    IsMultiplicationOperator (𝕜 := 𝕜) (X := X) T =
      ∃ m : X → 𝕜, ∀ (f : H) (x : X), (T f) x = m x * f x := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsMultiplicationOperator`. -/
@[grind =] theorem isMultiplicationOperator_iff {T : H →L[𝕜] H} :
    IsMultiplicationOperator (𝕜 := 𝕜) (X := X) T ↔
      ∃ m : X → 𝕜, ∀ (f : H) (x : X), (T f) x = m x * f x := by rfl

/-- Transport of `IsMultiplicationOperator` along operator equality. -/
theorem IsMultiplicationOperator.of_eq {S T : H →L[𝕜] H}
    (hS : IsMultiplicationOperator (𝕜 := 𝕜) (X := X) S) (hST : S = T) :
    IsMultiplicationOperator (𝕜 := 𝕜) (X := X) T := hST ▸ hS

/-- For `c : 𝕜` with `c ≠ 0`, `c • T` is a multiplication operator if and only if `T` is. -/
theorem isMultiplicationOperator_smul_iff {T : H →L[𝕜] H} {c : 𝕜} (hc : c ≠ 0) :
    IsMultiplicationOperator (𝕜 := 𝕜) (X := X) (c • T) ↔
      IsMultiplicationOperator (𝕜 := 𝕜) (X := X) T := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨fun x ↦ c⁻¹ * m x, fun f x ↦ ?_⟩,
    fun ⟨m, hm⟩ ↦ ⟨fun x ↦ c * m x, fun f x ↦ ?_⟩⟩
  · have hfx := hm f x
    rw [smul_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] at hfx
    calc (T f) x = c⁻¹ * (c * (T f) x) := by rw [inv_mul_cancel_left₀ hc]
      _ = c⁻¹ * (m x * f x) := by rw [hfx]
      _ = (c⁻¹ * m x) * f x := by ring
  · rw [smul_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hm f x, mul_assoc]

section PainlessRKHSComplete

variable [CompleteSpace H]

/-- A classical frame `ψ : ι → H` on a scalar RKHS `[RKHS 𝕜 H X 𝕜]` is painless if it is a Hilbert
frame whose frame operator `gFrameCLM (scalarGFamily 𝕜 ψ)` is a multiplication operator. -/
def IsPainlessFrame (ψ : ι → H) : Prop :=
  (∃ A B, IsHilbertFrame 𝕜 ψ A B) ∧
    IsMultiplicationOperator (𝕜 := 𝕜) (X := X) (gFrameCLM (scalarGFamily 𝕜 ψ))

/-- Definitional equation for `PaperLib.InnerProductSpace.IsPainlessFrame`. -/
theorem isPainlessFrame_def (ψ : ι → H) :
    IsPainlessFrame (𝕜 := 𝕜) (X := X) ψ =
      ((∃ A B, IsHilbertFrame 𝕜 ψ A B) ∧
        IsMultiplicationOperator (𝕜 := 𝕜) (X := X) (gFrameCLM (scalarGFamily 𝕜 ψ))) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsPainlessFrame`. -/
@[grind =] theorem isPainlessFrame_iff {ψ : ι → H} :
    IsPainlessFrame (𝕜 := 𝕜) (X := X) ψ ↔
      (∃ A B, IsHilbertFrame 𝕜 ψ A B) ∧
        IsMultiplicationOperator (𝕜 := 𝕜) (X := X) (gFrameCLM (scalarGFamily 𝕜 ψ)) := by rfl

/-- A weighted family `(V i, v i)` of complete subspaces of a scalar RKHS `[RKHS 𝕜 H X 𝕜]` is a
painless fusion frame if it is a fusion frame whose fusion frame operator `fusionFrameCLM V v` is a
multiplication operator. -/
def IsPainlessFusionFrame (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)] (v : ι → ℝ) : Prop :=
  IsFusionFrame V v ∧ IsMultiplicationOperator (𝕜 := 𝕜) (X := X) (fusionFrameCLM V v)

/-- Definitional equation for `PaperLib.InnerProductSpace.IsPainlessFusionFrame`. -/
theorem isPainlessFusionFrame_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)] (v : ι → ℝ) :
    IsPainlessFusionFrame (𝕜 := 𝕜) (X := X) V v =
      (IsFusionFrame V v ∧ IsMultiplicationOperator (𝕜 := 𝕜) (X := X) (fusionFrameCLM V v)) := by
  rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsPainlessFusionFrame`. -/
@[grind =] theorem isPainlessFusionFrame_iff {V : ι → Submodule 𝕜 H}
    [∀ i, CompleteSpace (V i)] {v : ι → ℝ} :
    IsPainlessFusionFrame (𝕜 := 𝕜) (X := X) V v ↔
      IsFusionFrame V v ∧ IsMultiplicationOperator (𝕜 := 𝕜) (X := X) (fusionFrameCLM V v) := by rfl

/-- If a self-adjoint operator `T : H →L[𝕜] H` on a scalar RKHS `[RKHS 𝕜 H X 𝕜]` satisfies
`A * ‖f‖ ^ 2 ≤ RCLike.re ⟪T f, f⟫_𝕜 ≤ B * ‖f‖ ^ 2` (`0 < A`) and acts as multiplication by
`m : X → 𝕜`, then at every point `x : X` where some `f : H` does not vanish, `m x` is real,
satisfies `A ≤ RCLike.re (m x) ≤ B`, and `m x ≠ 0`. -/
theorem re_multiplier_bounds_of_isMultiplicationOperator {T : H →L[𝕜] H} {m : X → 𝕜} {A B : ℝ}
    (hT : IsSelfAdjoint T) (hA : 0 < A)
    (hbounds : ∀ f : H, A * ‖f‖ ^ 2 ≤ RCLike.re ⟪T f, f⟫_𝕜 ∧ RCLike.re ⟪T f, f⟫_𝕜 ≤ B * ‖f‖ ^ 2)
    (hm : ∀ (f : H) (x : X), (T f) x = m x * f x)
    {x : X} (hx : ∃ f : H, f x ≠ 0) :
    RCLike.im (m x) = 0 ∧ A ≤ RCLike.re (m x) ∧ RCLike.re (m x) ≤ B ∧ m x ≠ 0 := by
  set k : H := RKHS.kerFun H x 1
  have hk_ne : k ≠ 0 := by
    obtain ⟨f, hfx⟩ := hx
    intro hk0
    have h0 : ⟪k, f⟫_𝕜 = 0 := by rw [hk0, inner_zero_left]
    rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one] at h0
    exact hfx h0
  have hnorm_pos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
  have hTk_inner : ⟪T k, k⟫_𝕜 = conj (m x) * ((‖k‖ ^ 2 : ℝ) : 𝕜) := by
    have hk_self : k x = ((‖k‖ ^ 2 : ℝ) : 𝕜) := by
      have h1 : ⟪k, k⟫_𝕜 = k x := by
        calc ⟪k, k⟫_𝕜 = ⟪(1 : 𝕜), k x⟫_𝕜 := RKHS.kerFun_inner (H := H) x (1 : 𝕜) k
          _ = k x := by rw [RCLike.inner_apply, map_one, mul_one]
      rw [← h1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    have h2 : ⟪T k, k⟫_𝕜 = conj ((T k) x) := by
      rw [← inner_conj_symm, RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
    rw [h2, hm k x, map_mul, hk_self, RCLike.conj_ofReal]
  have him_inner : RCLike.im ⟪T k, k⟫_𝕜 = 0 := by
    have hsym : ⟪T k, k⟫_𝕜 = conj ⟪T k, k⟫_𝕜 := by
      rw [inner_conj_symm]
      exact hT.isSymmetric k k
    have h := congr_arg RCLike.im hsym
    rw [RCLike.conj_im] at h
    linarith
  have him : RCLike.im (m x) = 0 := by
    rw [hTk_inner, RCLike.mul_im, RCLike.conj_im, RCLike.ofReal_re, RCLike.ofReal_im,
      mul_zero, zero_add] at him_inner
    have hmul0 : RCLike.im (m x) * ‖k‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hnorm_pos.ne'
  have hre_inner : RCLike.re ⟪T k, k⟫_𝕜 = RCLike.re (m x) * ‖k‖ ^ 2 := by
    rw [hTk_inner, RCLike.mul_re, RCLike.conj_re, RCLike.ofReal_re, RCLike.ofReal_im,
      mul_zero, sub_zero]
  obtain ⟨hlow, hupp⟩ := hbounds k
  rw [hre_inner] at hlow hupp
  have hA_le : A ≤ RCLike.re (m x) := le_of_mul_le_mul_right hlow hnorm_pos
  have hre_le : RCLike.re (m x) ≤ B := le_of_mul_le_mul_right hupp hnorm_pos
  have hmx_ne : m x ≠ 0 := by
    intro h0
    have hre0 : RCLike.re (m x) = 0 := by rw [h0, map_zero]
    linarith
  exact ⟨him, hA_le, hre_le, hmx_ne⟩

/-- Under the hypotheses of `re_multiplier_bounds_of_isMultiplicationOperator`, `T` is invertible
and its inverse acts pointwise as division by `m`:
`(Ring.inverse T f) x = (m x)⁻¹ * f x` for every `f : H` and every `x : X`. -/
theorem ringInverse_apply_eq_inv_mul_of_isMultiplicationOperator {T : H →L[𝕜] H} {m : X → 𝕜}
    {A B : ℝ} (hT : IsSelfAdjoint T) (hA : 0 < A)
    (hbounds : ∀ f : H, A * ‖f‖ ^ 2 ≤ RCLike.re ⟪T f, f⟫_𝕜 ∧ RCLike.re ⟪T f, f⟫_𝕜 ≤ B * ‖f‖ ^ 2)
    (hm : ∀ (f : H) (x : X), (T f) x = m x * f x) (f : H) (x : X) :
    (Ring.inverse T f) x = (m x)⁻¹ * f x := by
  have hu : IsUnit T :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T
      (c := ⟨A, hA.le⟩) (by exact_mod_cast hA) fun g ↦ by
      calc ‖g‖ ^ 2 * (⟨A, hA.le⟩ : ℝ≥0) = A * ‖g‖ ^ 2 := by simp [mul_comm]
        _ ≤ RCLike.re ⟪T g, g⟫_𝕜 := (hbounds g).1
        _ ≤ ‖⟪T g, g⟫_𝕜‖ := RCLike.re_le_norm _
  by_cases hx : ∃ g : H, g x ≠ 0
  · have hmx : m x ≠ 0 :=
      (re_multiplier_bounds_of_isMultiplicationOperator hT hA hbounds hm hx).2.2.2
    have hid : T (Ring.inverse T f) = f := by
      have hmul : T * Ring.inverse T = 1 := Ring.mul_inverse_cancel T hu
      exact congr_arg (fun S : H →L[𝕜] H ↦ S f) hmul
    have hfx : m x * (Ring.inverse T f) x = f x := by
      rw [← hm (Ring.inverse T f) x, hid]
    calc (Ring.inverse T f) x = (m x)⁻¹ * (m x * (Ring.inverse T f) x) := by
          rw [inv_mul_cancel_left₀ hmx]
      _ = (m x)⁻¹ * f x := by rw [hfx]
  · push Not at hx
    rw [hx (Ring.inverse T f), hx f, mul_zero]

/-- If a self-adjoint multiplication operator `T : H →L[𝕜] H` on a scalar RKHS `[RKHS 𝕜 H X 𝕜]`
satisfies `A * ‖f‖ ^ 2 ≤ RCLike.re ⟪T f, f⟫_𝕜 ≤ B * ‖f‖ ^ 2` with `0 < A ≤ B`, then `T` admits a
globally bounded real-valued multiplier `m : X → ℝ` with `A ≤ m x ≤ B` for all `x : X` such that
`T` acts pointwise by `m x` and `Ring.inverse T` acts pointwise by `(m x)⁻¹`. -/
theorem exists_real_multiplier_bounds_of_isMultiplicationOperator {T : H →L[𝕜] H} {A B : ℝ}
    (hT : IsSelfAdjoint T) (hA : 0 < A) (hAB : A ≤ B)
    (hbounds : ∀ f : H, A * ‖f‖ ^ 2 ≤ RCLike.re ⟪T f, f⟫_𝕜 ∧ RCLike.re ⟪T f, f⟫_𝕜 ≤ B * ‖f‖ ^ 2)
    (hmul : IsMultiplicationOperator (𝕜 := 𝕜) (X := X) T) :
    ∃ m : X → ℝ, (∀ x : X, A ≤ m x ∧ m x ≤ B) ∧
      (∀ (f : H) (x : X), (T f) x = (m x : 𝕜) * f x) ∧
      (∀ (f : H) (x : X), (Ring.inverse T f) x = ((m x)⁻¹ : 𝕜) * f x) := by
  classical
  obtain ⟨m₀, hm₀⟩ := hmul
  let m : X → ℝ := fun x ↦ if ∃ f : H, f x ≠ 0 then RCLike.re (m₀ x) else A
  have hm_bounds : ∀ x : X, A ≤ m x ∧ m x ≤ B := fun x ↦ by
    dsimp only [m]
    split_ifs with hx
    · have hb := re_multiplier_bounds_of_isMultiplicationOperator hT hA hbounds hm₀ hx
      exact ⟨hb.2.1, hb.2.2.1⟩
    · exact ⟨le_rfl, hAB⟩
  have hm_apply : ∀ (f : H) (x : X), (T f) x = (m x : 𝕜) * f x := fun f x ↦ by
    dsimp only [m]
    split_ifs with hx
    · have him : RCLike.im (m₀ x) = 0 :=
        (re_multiplier_bounds_of_isMultiplicationOperator hT hA hbounds hm₀ hx).1
      have hre : (RCLike.re (m₀ x) : 𝕜) = m₀ x := by
        have h := RCLike.re_add_im (m₀ x)
        rw [him, RCLike.ofReal_zero, zero_mul, add_zero] at h
        exact h
      rw [hm₀ f x, hre]
    · push Not at hx
      rw [hx (T f), hx f, mul_zero]
  refine ⟨m, hm_bounds, hm_apply, fun f x ↦ ?_⟩
  exact ringInverse_apply_eq_inv_mul_of_isMultiplicationOperator
    hT hA hbounds (fun g y ↦ hm_apply g y) f x

end PainlessRKHSComplete

end PainlessRKHS

/-! ### Concrete non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private noncomputable def coordLineFinTwo (i : Fin 2) : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ℂ ∙ EuclideanSpace.basisFun (Fin 2) ℂ i

private lemma pairwise_isOrtho_coordLineFinTwo :
    Pairwise (fun i j : Fin 2 ↦ coordLineFinTwo i ⟂ coordLineFinTwo j) := by
  intro i j hij u hu v hv
  rw [coordLineFinTwo, Submodule.mem_span_singleton] at hu hv
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  rw [inner_smul_left, inner_smul_right,
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 hij.symm, mul_zero, mul_zero]

private lemma iSup_coordLineFinTwo_eq_top :
    (⨆ i : Fin 2, coordLineFinTwo i).topologicalClosure = ⊤ := by
  have hspan : (⨆ i : Fin 2, coordLineFinTwo i) =
      Submodule.span ℂ (Set.range (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis) := by
    apply le_antisymm
    · refine iSup_le fun i ↦ Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨i, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact le_iSup coordLineFinTwo i (Submodule.subset_span rfl)
  rw [hspan, (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.span_eq]
  exact top_unique (Submodule.le_topologicalClosure ⊤)

private lemma isOrthonormalFusionBasis_coordLineFinTwo :
    IsOrthonormalFusionBasis coordLineFinTwo :=
  isOrthonormalFusionBasis_iff.mpr ⟨pairwise_isOrtho_coordLineFinTwo, iSup_coordLineFinTwo_eq_top⟩

private lemma isTightFusionFrameWithBound_constTop_finTwo :
    IsTightFusionFrameWithBound
      (fun _ : Fin 2 ↦ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) (fun _ ↦ (1 : ℝ)) 2 := by
  rw [isTightFusionFrameWithBound_iff, isFusionFrameWithBounds_iff]
  refine ⟨fun _ ↦ zero_lt_one, by norm_num, le_rfl, fun f ↦ ?_⟩
  have hsum : (∑' _ : Fin 2, (1 : ℝ) ^ 2 *
      ‖(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection f‖ ^ 2) = 2 * ‖f‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply, one_pow, one_mul]
    ring
  exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩

private lemma not_isFusionRieszBasis_constTop_finTwo :
    ¬ IsFusionRieszBasis
      (fun _ : Fin 2 ↦ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) (fun _ ↦ (1 : ℝ)) := by
  rw [isFusionRieszBasis_iff]
  rintro ⟨α, β, hrb⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let g : Fin 2 → (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
    | 0 => ⟨e₀, trivial⟩
    | 1 => ⟨-e₀, trivial⟩
  have hle := hrb.lower_le Finset.univ g
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  simp only [Fin.sum_univ_two, g, RCLike.ofReal_one, one_smul, add_neg_cancel, norm_zero,
    zero_pow two_ne_zero, norm_neg, he₀_norm, one_pow] at hle
  linarith [hrb.lower_pos]

@[instance_reducible]
private noncomputable def euclideanFinTwoRKHS :
    RKHS ℂ (EuclideanSpace ℂ (Fin 2)) (Fin 2) ℂ where
  coeCLM := ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj i
  coeCLM_injective := fun f g hfg ↦ by
    ext i
    exact congr_fun hfg i

/-- Non-vacuity and separation witnesses on `EuclideanSpace ℂ (Fin 2)`:
1. The coordinate lines form an orthonormal fusion basis (hence a Parseval fusion frame and a
   `(1, 1)`-fusion Riesz basis).
2. Two copies of `⊤` with unit weights form a redundant `2`-tight fusion frame that is not a fusion
   Riesz basis.
3. Under the canonical coordinate evaluation `RKHS ℂ (EuclideanSpace ℂ (Fin 2)) (Fin 2) ℂ`, the
   coordinate-line Parseval fusion frame and standard orthonormal basis are painless. -/
private theorem exists_fusionFrame_witnesses_euclideanFinTwo :
    (∃ (V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (_ : ∀ i, CompleteSpace (V i)),
      IsOrthonormalFusionBasis V ∧ IsParsevalFusionFrame V (fun _ ↦ 1) ∧
        IsFusionRieszBasis V (fun _ ↦ 1)) ∧
    (∃ (V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (_ : ∀ i, CompleteSpace (V i))
      (v : Fin 2 → ℝ), IsTightFusionFrameWithBound V v 2 ∧ ¬ IsFusionRieszBasis V v) ∧
    (∃ (_ : RKHS ℂ (EuclideanSpace ℂ (Fin 2)) (Fin 2) ℂ)
      (V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (_ : ∀ i, CompleteSpace (V i))
      (v : Fin 2 → ℝ) (ψ : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      IsPainlessFusionFrame (𝕜 := ℂ) (X := Fin 2) V v ∧
        IsPainlessFrame (𝕜 := ℂ) (X := Fin 2) ψ) := by
  refine ⟨⟨coordLineFinTwo, inferInstance, isOrthonormalFusionBasis_coordLineFinTwo,
      isOrthonormalFusionBasis_coordLineFinTwo.isParsevalFusionFrame,
      isOrthonormalFusionBasis_coordLineFinTwo.isFusionRieszBasisWithBounds.isFusionRieszBasis⟩,
    ⟨fun _ ↦ ⊤, inferInstance, fun _ ↦ 1, isTightFusionFrameWithBound_constTop_finTwo,
      not_isFusionRieszBasis_constTop_finTwo⟩, ?_⟩
  let _ : RKHS ℂ (EuclideanSpace ℂ (Fin 2)) (Fin 2) ℂ := euclideanFinTwoRKHS
  have hpV : IsParsevalFusionFrame coordLineFinTwo (fun _ ↦ 1) :=
    isOrthonormalFusionBasis_coordLineFinTwo.isParsevalFusionFrame
  have hSV : fusionFrameCLM coordLineFinTwo (fun _ ↦ 1) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) :=
    hpV.isFusionFrame.isParsevalFusionFrame_iff_fusionFrameCLM_eq_id.mp hpV
  let ψ : Fin 2 → EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  have hpψ : IsParsevalFrame ℂ ψ :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis.isParsevalFrame
  have hfrψ : ∃ A B, IsHilbertFrame ℂ ψ A B := ⟨1, 1, isParsevalFrame_iff.mp hpψ⟩
  have hSψ : gFrameCLM (scalarGFamily ℂ ψ) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (isParsevalFrame_iff_frameCLM_eq_id hfrψ).mp hpψ
  have hmul_id : IsMultiplicationOperator (𝕜 := ℂ) (X := Fin 2)
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :=
    ⟨fun _ ↦ 1, fun f x ↦ by simp⟩
  exact ⟨euclideanFinTwoRKHS, coordLineFinTwo, inferInstance, fun _ ↦ 1, ψ,
    ⟨hpV.isFusionFrame, hmul_id.of_eq hSV.symm⟩,
    ⟨hfrψ, hmul_id.of_eq hSψ.symm⟩⟩

end Witnesses

end PaperLib.InnerProductSpace
end FusionFramePainless
