module

public import Mathlib.Data.List.TFAE
public import PaperLib.Analysis.GeneralizedFrame.Pseudoinverse
public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Painless

/-!
# Classical and Fusion Frame Operator Characterizations, Pseudoinverses, and Biorthogonality

Unbundled classical frame analysis, synthesis, frame, and canonical dual frame operators, operator
characterizations of classical Hilbert frames, Riesz bases, fusion frames, and fusion Riesz bases,
explicit Moore–Penrose pseudoinverse formulas and topological linear equivalences, frame-bound
coincidence for Riesz bases and fusion Riesz bases, and the projection biorthogonality
characterization of fusion Riesz bases under standard Lean axioms.

## Main declarations

- Classical frame operators and canonical dual (`PaperLib.InnerProductSpace`):
  `frameAnalysisCLM`, `frameAnalysisCLM_def`, `frameAnalysisCLM_apply`,
  `frameAnalysisCLM_eq_isBesselFamily_analysisCLM`, `frameSynthesisCLM`, `frameSynthesisCLM_def`,
  `adjoint_frameSynthesisCLM`, `adjoint_frameAnalysisCLM`, `frameSynthesisCLM_single`,
  `hasSum_frameSynthesisCLM`, `frameSynthesisCLM_eq_isBesselFamily_synthesisCLM`,
  `frameOperatorCLM`, `frameOperatorCLM_def`, `frameOperatorCLM_apply`,
  `hasSum_frameOperatorCLM`, `isSelfAdjoint_frameOperatorCLM`, `isPositive_frameOperatorCLM`,
  `frameOperatorCLM_eq_isBesselFamily_frameCLM`, `canonicalDualFrame`, `canonicalDualFrame_def`,
  `canonicalDualFrame_apply`, `scalarGFamily_canonicalDualFrame`,
  `isHilbertFrame_canonicalDualFrame`, `frameAnalysisCLM_canonicalDualFrame`,
  `frameSynthesisCLM_canonicalDualFrame`, `hasSum_canonicalDualFrame_reconstruct_left`,
  `hasSum_canonicalDualFrame_reconstruct_right`.
- Classical frame characterizations, pseudoinverses, and equivalences
  (`PaperLib.InnerProductSpace`):
  `isHilbertFrame_tfae`, `isHilbertFrame_iff_exists_surjective_synthesis`,
  `isHilbertFrame_iff_exists_injective_closed_range_analysis`, `isRieszBasis_tfae`,
  `isClosed_range_frameSynthesisCLM`, `isClosed_range_frameAnalysisCLM`,
  `moorePenrose_frameSynthesisCLM`, `moorePenrose_frameSynthesisCLM_eq_canonicalDual`,
  `moorePenrose_frameAnalysisCLM`, `moorePenrose_frameAnalysisCLM_eq_canonicalDual`,
  `frameSynthesisEquiv`, `coe_frameSynthesisEquiv`, `frameSynthesisEquiv_apply`,
  `frameSynthesisEquiv_symm_toCLM`, `frameAnalysisEquiv`, `coe_frameAnalysisEquiv`,
  `frameAnalysisEquiv_apply`, `frameAnalysisEquiv_symm_toCLM`,
  `isRieszBasis_iff_exists_isRieszBasis_and_isHilbertFrame`.
- Fusion frame characterizations, pseudoinverses, equivalences, and biorthogonality
  (`PaperLib.InnerProductSpace`):
  `isFusionFrame_tfae`, `isFusionRieszBasis_tfae`, `isClosed_range_fusionSynthesisCLM`,
  `isClosed_range_fusionAnalysisCLM`, `moorePenrose_fusionSynthesisCLM`,
  `moorePenrose_fusionAnalysisCLM`, `fusionSynthesisEquiv`, `coe_fusionSynthesisEquiv`,
  `fusionSynthesisEquiv_apply`, `fusionSynthesisEquiv_symm_toCLM`, `fusionAnalysisEquiv`,
  `coe_fusionAnalysisEquiv`, `fusionAnalysisEquiv_apply`, `fusionAnalysisEquiv_symm_toCLM`,
  `isFusionRieszBasisWithBounds_iff_isFusionRieszBasis_and_isFusionFrameWithBounds`,
  `isFusionRieszBasis_iff_starProjection_ringInverse`.

## References

* P. Găvruţa, *On the duality of fusion frames*, J. Math. Anal. Appl. **333** (2007), 871–879,
  `doi:10.1016/j.jmaa.2006.11.052`.
* S. B. Heineken, P. M. Morillas, A. M. Benavente, and M. I. Zakowicz, *Dual fusion frames*,
  Arch. Math. **103** (2014), 355–365, `doi:10.1007/s00013-014-0697-2`.
* R. J. Duffin and A. C. Schaeffer, *A class of nonharmonic Fourier series*, Trans. Amer. Math.
  Soc. **72** (1952), 341–366, `doi:10.1090/s0002-9947-1952-0047179-6`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser Boston, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
* Lukas Köhldorfer, Peter Balazs, *On the relation of the frame-related operators of fusion
  frame systems*, arXiv:2303.15129 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

section FusionFrameOperatorsSection
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Classical frame operators, characterizations, and pseudoinverses -/

section ClassicalFrameOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {ψ : ι → H} {A B : ℝ}

omit [CompleteSpace H] in variable (𝕜) in
/-- The unbundled bounded linear classical frame analysis operator
`C_ψ : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2`, defined as `gAnalysisCLM (scalarGFamily 𝕜 ψ)`. -/
noncomputable def frameAnalysisCLM (ψ : ι → H) : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  gAnalysisCLM (scalarGFamily 𝕜 ψ)

omit [CompleteSpace H] in variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.frameAnalysisCLM`. -/
theorem frameAnalysisCLM_def (ψ : ι → H) :
    frameAnalysisCLM 𝕜 ψ = gAnalysisCLM (scalarGFamily 𝕜 ψ) := by rfl

omit [CompleteSpace H] in
/-- Coordinate evaluation `(frameAnalysisCLM 𝕜 ψ f) i = ⟪ψ i, f⟫_𝕜` for a Bessel family `ψ`. -/
theorem frameAnalysisCLM_apply (hψ : ∃ B, IsBesselFamily 𝕜 ψ B) (f : H) (i : ι) :
    (frameAnalysisCLM 𝕜 ψ f : ι → 𝕜) i = ⟪ψ i, f⟫_𝕜 := by
  obtain ⟨B, hB⟩ := hψ
  rw [frameAnalysisCLM_def]
  simpa only [scalarGFamily_apply] using
    gAnalysisCLM_apply (isGBesselWithBound_scalarGFamily_iff.mpr hB).isGBessel f i

omit [CompleteSpace H] in
/-- Agreement of `frameAnalysisCLM 𝕜 ψ` with `hv.analysisCLM` for any `B`-Bessel witness `hv`. -/
theorem frameAnalysisCLM_eq_isBesselFamily_analysisCLM (hv : IsBesselFamily 𝕜 ψ B) :
    frameAnalysisCLM 𝕜 ψ = hv.analysisCLM := by
  ext f i; rw [frameAnalysisCLM_apply ⟨B, hv⟩ f i, hv.analysisCLM_apply]

variable (𝕜) in
/-- The unbundled bounded linear classical frame synthesis operator
`D_ψ : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H`, defined as `gSynthesisCLM (scalarGFamily 𝕜 ψ)`. -/
noncomputable def frameSynthesisCLM (ψ : ι → H) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H :=
  gSynthesisCLM (scalarGFamily 𝕜 ψ)

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.frameSynthesisCLM`. -/
theorem frameSynthesisCLM_def (ψ : ι → H) :
    frameSynthesisCLM 𝕜 ψ = gSynthesisCLM (scalarGFamily 𝕜 ψ) := by rfl

variable (𝕜) in
/-- The adjoint of `frameSynthesisCLM 𝕜 ψ` is `frameAnalysisCLM 𝕜 ψ`. -/
@[simp] theorem adjoint_frameSynthesisCLM (ψ : ι → H) :
    (frameSynthesisCLM 𝕜 ψ).adjoint = frameAnalysisCLM 𝕜 ψ :=
  adjoint_gSynthesisCLM (scalarGFamily 𝕜 ψ)

variable (𝕜) in
/-- The adjoint of `frameAnalysisCLM 𝕜 ψ` is `frameSynthesisCLM 𝕜 ψ`. -/
@[simp] theorem adjoint_frameAnalysisCLM (ψ : ι → H) :
    (frameAnalysisCLM 𝕜 ψ).adjoint = frameSynthesisCLM 𝕜 ψ := by
  rw [frameAnalysisCLM_def, frameSynthesisCLM_def, gSynthesisCLM_def]

/-- Action of `frameSynthesisCLM 𝕜 ψ` on a singleton `lp.single 2 i c`. -/
theorem frameSynthesisCLM_single [DecidableEq ι] (hψ : ∃ B, IsBesselFamily 𝕜 ψ B)
    (i : ι) (c : 𝕜) : frameSynthesisCLM 𝕜 ψ (lp.single 2 i c) = c • ψ i := by
  obtain ⟨B, hB⟩ := hψ
  rw [frameSynthesisCLM_def,
    gSynthesisCLM_single (isGBesselWithBound_scalarGFamily_iff.mpr hB).isGBessel,
    adjoint_scalarGFamily_apply]

/-- Unconditional synthesis series `HasSum (fun i ↦ c i • ψ i) (frameSynthesisCLM 𝕜 ψ c)` for a
Bessel family `ψ`. -/
theorem hasSum_frameSynthesisCLM (hψ : ∃ B, IsBesselFamily 𝕜 ψ B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    HasSum (fun i ↦ c i • ψ i) (frameSynthesisCLM 𝕜 ψ c) := by
  obtain ⟨B, hB⟩ := hψ
  rw [frameSynthesisCLM_def]
  simpa only [adjoint_scalarGFamily_apply] using
    hasSum_gSynthesisCLM (isGBesselWithBound_scalarGFamily_iff.mpr hB).isGBessel c

/-- Agreement of `frameSynthesisCLM 𝕜 ψ` with `hv.synthesisCLM` for any `B`-Bessel witness `hv`. -/
theorem frameSynthesisCLM_eq_isBesselFamily_synthesisCLM (hv : IsBesselFamily 𝕜 ψ B) :
    frameSynthesisCLM 𝕜 ψ = hv.synthesisCLM := by
  rw [← adjoint_frameAnalysisCLM, frameAnalysisCLM_eq_isBesselFamily_analysisCLM hv,
    hv.synthesisCLM_def]

variable (𝕜) in
/-- The unbundled bounded linear classical frame operator `S_ψ := D_ψ ∘ C_ψ : H →L[𝕜] H`,
defined as `gFrameCLM (scalarGFamily 𝕜 ψ)`. -/
noncomputable def frameOperatorCLM (ψ : ι → H) : H →L[𝕜] H :=
  gFrameCLM (scalarGFamily 𝕜 ψ)

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.frameOperatorCLM`. -/
theorem frameOperatorCLM_def (ψ : ι → H) :
    frameOperatorCLM 𝕜 ψ = (frameSynthesisCLM 𝕜 ψ).comp (frameAnalysisCLM 𝕜 ψ) := by
  rw [frameOperatorCLM, gFrameCLM_def, frameSynthesisCLM_def, frameAnalysisCLM_def]

variable (𝕜) in
/-- Pointwise evaluation `frameOperatorCLM 𝕜 ψ f = frameSynthesisCLM 𝕜 ψ (frameAnalysisCLM 𝕜 ψ f)`.
-/
theorem frameOperatorCLM_apply (ψ : ι → H) (f : H) :
    frameOperatorCLM 𝕜 ψ f = frameSynthesisCLM 𝕜 ψ (frameAnalysisCLM 𝕜 ψ f) := by
  rw [frameOperatorCLM_def, ContinuousLinearMap.comp_apply]

/-- Unconditional series representation `HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • ψ i) (frameOperatorCLM 𝕜 ψ f)`
for a Bessel family `ψ`. -/
theorem hasSum_frameOperatorCLM (hψ : ∃ B, IsBesselFamily 𝕜 ψ B) (f : H) :
    HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • ψ i) (frameOperatorCLM 𝕜 ψ f) := by
  obtain ⟨B, hB⟩ := hψ
  rw [frameOperatorCLM]
  simpa only [adjoint_scalarGFamily_apply, scalarGFamily_apply] using
    hasSum_gFrameCLM (isGBesselWithBound_scalarGFamily_iff.mpr hB).isGBessel f

variable (𝕜) in
/-- Self-adjointness of `frameOperatorCLM 𝕜 ψ`. -/
theorem isSelfAdjoint_frameOperatorCLM (ψ : ι → H) : IsSelfAdjoint (frameOperatorCLM 𝕜 ψ) :=
  isSelfAdjoint_gFrameCLM (scalarGFamily 𝕜 ψ)

variable (𝕜) in
/-- Positivity of `frameOperatorCLM 𝕜 ψ`. -/
theorem isPositive_frameOperatorCLM (ψ : ι → H) :
    ContinuousLinearMap.IsPositive (frameOperatorCLM 𝕜 ψ) :=
  isPositive_gFrameCLM (scalarGFamily 𝕜 ψ)

/-- Agreement of `frameOperatorCLM 𝕜 ψ` with `hv.frameCLM` for any `B`-Bessel witness `hv`. -/
theorem frameOperatorCLM_eq_isBesselFamily_frameCLM (hv : IsBesselFamily 𝕜 ψ B) :
    frameOperatorCLM 𝕜 ψ = hv.frameCLM := by
  rw [frameOperatorCLM_def, frameSynthesisCLM_eq_isBesselFamily_synthesisCLM hv,
    frameAnalysisCLM_eq_isBesselFamily_analysisCLM hv, hv.frameCLM_def]

variable (𝕜) in
/-- The canonical dual frame `i ↦ S_ψ⁻¹ (ψ i)` associated with a vector family `ψ : ι → H`. -/
noncomputable def canonicalDualFrame (ψ : ι → H) (i : ι) : H :=
  Ring.inverse (frameOperatorCLM 𝕜 ψ) (ψ i)

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.canonicalDualFrame`. -/
theorem canonicalDualFrame_def (ψ : ι → H) :
    canonicalDualFrame 𝕜 ψ = fun i ↦ Ring.inverse (frameOperatorCLM 𝕜 ψ) (ψ i) := by rfl

/-- Pointwise evaluation `canonicalDualFrame 𝕜 ψ i = Ring.inverse (frameOperatorCLM 𝕜 ψ) (ψ i)`. -/
@[grind =] theorem canonicalDualFrame_apply (ψ : ι → H) (i : ι) :
    canonicalDualFrame 𝕜 ψ i = Ring.inverse (frameOperatorCLM 𝕜 ψ) (ψ i) := by rfl

/-- The scalar g-family of `canonicalDualFrame 𝕜 ψ` coincides with the canonical dual g-frame of
`scalarGFamily 𝕜 ψ`. -/
theorem scalarGFamily_canonicalDualFrame (ψ : ι → H) :
    scalarGFamily 𝕜 (canonicalDualFrame 𝕜 ψ) = canonicalDualGFrame (scalarGFamily 𝕜 ψ) := by
  ext i f
  simp only [scalarGFamily_apply, canonicalDualFrame_apply, canonicalDualGFrame_apply]
  exact (isSelfAdjoint_ringInverse_gFrameCLM (scalarGFamily 𝕜 ψ)).isSymmetric (ψ i) f

/-- The canonical dual of an `(A, B)`-Hilbert frame is a `(B⁻¹, A⁻¹)`-Hilbert frame. -/
theorem isHilbertFrame_canonicalDualFrame (hψ : IsHilbertFrame 𝕜 ψ A B) :
    IsHilbertFrame 𝕜 (canonicalDualFrame 𝕜 ψ) B⁻¹ A⁻¹ := by
  rw [← isGFrameWithBounds_scalarGFamily_iff, scalarGFamily_canonicalDualFrame]
  exact (isGFrameWithBounds_scalarGFamily_iff.mpr hψ).canonicalDualGFrame

/-- Factorization `frameAnalysisCLM 𝕜 (canonicalDualFrame 𝕜 ψ) = frameAnalysisCLM 𝕜 ψ ∘ S_ψ⁻¹`
for a Hilbert frame `ψ`. -/
theorem frameAnalysisCLM_canonicalDualFrame (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    frameAnalysisCLM 𝕜 (canonicalDualFrame 𝕜 ψ) =
      (frameAnalysisCLM 𝕜 ψ).comp (Ring.inverse (frameOperatorCLM 𝕜 ψ)) := by
  rw [frameAnalysisCLM_def, scalarGFamily_canonicalDualFrame,
    gAnalysisCLM_canonicalDualGFrame (isGFrame_scalarGFamily_iff.mpr hψ)]
  rfl

/-- Factorization `frameSynthesisCLM 𝕜 (canonicalDualFrame 𝕜 ψ) = S_ψ⁻¹ ∘ frameSynthesisCLM 𝕜 ψ`
for a Hilbert frame `ψ`. -/
theorem frameSynthesisCLM_canonicalDualFrame (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    frameSynthesisCLM 𝕜 (canonicalDualFrame 𝕜 ψ) =
      (Ring.inverse (frameOperatorCLM 𝕜 ψ)).comp (frameSynthesisCLM 𝕜 ψ) := by
  have hsa : IsSelfAdjoint (Ring.inverse (frameOperatorCLM 𝕜 ψ)) :=
    isSelfAdjoint_ringInverse_gFrameCLM (scalarGFamily 𝕜 ψ)
  rw [← adjoint_frameAnalysisCLM, frameAnalysisCLM_canonicalDualFrame hψ,
    ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq,
    adjoint_frameAnalysisCLM]

/-- Unconditional canonical dual frame reconstruction
`HasSum (fun i ↦ ⟪canonicalDualFrame 𝕜 ψ i, f⟫_𝕜 • ψ i) f` for a Hilbert frame `ψ`. -/
theorem hasSum_canonicalDualFrame_reconstruct_left (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) (f : H) :
    HasSum (fun i ↦ ⟪canonicalDualFrame 𝕜 ψ i, f⟫_𝕜 • ψ i) f := by
  have h := hasSum_canonicalDualGFrame_right (isGFrame_scalarGFamily_iff.mpr hψ) f
  simpa only [← scalarGFamily_canonicalDualFrame, scalarGFamily_apply,
    adjoint_scalarGFamily_apply] using h

/-- Unconditional canonical dual frame reconstruction
`HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • canonicalDualFrame 𝕜 ψ i) f` for a Hilbert frame `ψ`. -/
theorem hasSum_canonicalDualFrame_reconstruct_right (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) (f : H) :
    HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • canonicalDualFrame 𝕜 ψ i) f := by
  have h := hasSum_canonicalDualGFrame_left (isGFrame_scalarGFamily_iff.mpr hψ) f
  simpa only [← scalarGFamily_canonicalDualFrame, scalarGFamily_apply,
    adjoint_scalarGFamily_apply] using h

variable (𝕜) in
/-- Operator characterization of classical Hilbert frames: the following are equivalent:
(i) `ψ` is a Hilbert frame,
(ii) `ψ` admits a bounded surjective synthesis operator `D`,
(iii) `ψ` admits a bounded injective analysis operator `C` with closed range. -/
theorem isHilbertFrame_tfae (ψ : ι → H) :
    List.TFAE [
      ∃ A B, IsHilbertFrame 𝕜 ψ A B,
      ∃ D : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
        (∀ c, HasSum (fun i ↦ c i • ψ i) (D c)) ∧ Function.Surjective D,
      ∃ C : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2,
        (∀ f i, (C f : ι → 𝕜) i = ⟪ψ i, f⟫_𝕜) ∧ Function.Injective C ∧
          IsClosed (LinearMap.range C.toLinearMap : Set (lp (fun _ : ι ↦ 𝕜) 2))
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [← isGFrame_scalarGFamily_iff, isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM]
    constructor
    · rintro ⟨hB, hsurj⟩
      refine ⟨gSynthesisCLM (scalarGFamily 𝕜 ψ), fun c ↦ ?_, hsurj⟩
      simpa only [adjoint_scalarGFamily_apply] using hasSum_gSynthesisCLM hB c
    · rintro ⟨D, hD, hsurj⟩
      have hD' : ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
          HasSum (fun i ↦ (scalarGFamily 𝕜 ψ i).adjoint (c i)) (D c) := by
        simpa only [adjoint_scalarGFamily_apply] using hD
      have hB : IsGBessel (scalarGFamily 𝕜 ψ) := isGBessel_iff_exists_synthesisCLM.mpr ⟨D, hD'⟩
      have heq : D = gSynthesisCLM (scalarGFamily 𝕜 ψ) := eq_gSynthesisCLM_of_hasSum hD'
      exact ⟨hB, heq ▸ hsurj⟩
  tfae_have 1 ↔ 3 := by
    rw [← isGFrame_scalarGFamily_iff,
      isGFrame_iff_isGBessel_and_injective_closed_range_gAnalysisCLM]
    constructor
    · rintro ⟨hB, hinj, hclosed⟩
      refine ⟨gAnalysisCLM (scalarGFamily 𝕜 ψ), fun f i ↦ ?_, hinj, hclosed⟩
      simpa only [scalarGFamily_apply] using gAnalysisCLM_apply hB f i
    · rintro ⟨C, hC, hinj, hclosed⟩
      have hC' : ∀ (f : H) (i : ι), (C f : ι → 𝕜) i = scalarGFamily 𝕜 ψ i f := by
        simpa only [scalarGFamily_apply] using hC
      have hB : IsGBessel (scalarGFamily 𝕜 ψ) := isGBessel_iff_exists_analysisCLM.mpr ⟨C, hC'⟩
      have heq : C = gAnalysisCLM (scalarGFamily 𝕜 ψ) := eq_gAnalysisCLM_of_apply hC'
      exact ⟨hB, heq ▸ hinj, heq ▸ hclosed⟩
  tfae_finish

/-- A vector family `ψ` is a Hilbert frame if and only if it admits a bounded surjective synthesis
operator on `ℓ²(ι, 𝕜)`. -/
theorem isHilbertFrame_iff_exists_surjective_synthesis :
    (∃ A B, IsHilbertFrame 𝕜 ψ A B) ↔
      ∃ D : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
        (∀ c, HasSum (fun i ↦ c i • ψ i) (D c)) ∧ Function.Surjective D :=
  (isHilbertFrame_tfae 𝕜 ψ).out 1 2

/-- A vector family `ψ` is a Hilbert frame if and only if it admits a bounded injective analysis
operator into `ℓ²(ι, 𝕜)` with closed range. -/
theorem isHilbertFrame_iff_exists_injective_closed_range_analysis :
    (∃ A B, IsHilbertFrame 𝕜 ψ A B) ↔
      ∃ C : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2,
        (∀ f i, (C f : ι → 𝕜) i = ⟪ψ i, f⟫_𝕜) ∧ Function.Injective C ∧
          IsClosed (LinearMap.range C.toLinearMap : Set (lp (fun _ : ι ↦ 𝕜) 2)) :=
  (isHilbertFrame_tfae 𝕜 ψ).out 1 3

variable (𝕜) in
/-- Operator characterization of classical Riesz bases: the following are equivalent:
(i) `ψ` is a Riesz basis,
(ii) `ψ` admits a bounded bijective synthesis operator `D`,
(iii) `ψ` admits a bounded bijective analysis operator `C`. -/
theorem isRieszBasis_tfae (ψ : ι → H) :
    List.TFAE [
      ∃ A B, IsRieszBasis 𝕜 ψ A B,
      ∃ D : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
        (∀ c, HasSum (fun i ↦ c i • ψ i) (D c)) ∧ Function.Bijective D,
      ∃ C : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2,
        (∀ f i, (C f : ι → 𝕜) i = ⟪ψ i, f⟫_𝕜) ∧ Function.Bijective C
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [← isGRieszBasis_scalarGFamily_iff, isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM]
    constructor
    · rintro ⟨hB, hbij⟩
      refine ⟨gSynthesisCLM (scalarGFamily 𝕜 ψ), fun c ↦ ?_, hbij⟩
      simpa only [adjoint_scalarGFamily_apply] using hasSum_gSynthesisCLM hB c
    · rintro ⟨D, hD, hbij⟩
      have hD' : ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
          HasSum (fun i ↦ (scalarGFamily 𝕜 ψ i).adjoint (c i)) (D c) := by
        simpa only [adjoint_scalarGFamily_apply] using hD
      have hB : IsGBessel (scalarGFamily 𝕜 ψ) := isGBessel_iff_exists_synthesisCLM.mpr ⟨D, hD'⟩
      have heq : D = gSynthesisCLM (scalarGFamily 𝕜 ψ) := eq_gSynthesisCLM_of_hasSum hD'
      exact ⟨hB, heq ▸ hbij⟩
  tfae_have 1 ↔ 3 := by
    rw [← isGRieszBasis_scalarGFamily_iff, isGRieszBasis_iff_isGBessel_and_bijective_gAnalysisCLM]
    constructor
    · rintro ⟨hB, hbij⟩
      refine ⟨gAnalysisCLM (scalarGFamily 𝕜 ψ), fun f i ↦ ?_, hbij⟩
      simpa only [scalarGFamily_apply] using gAnalysisCLM_apply hB f i
    · rintro ⟨C, hC, hbij⟩
      have hC' : ∀ (f : H) (i : ι), (C f : ι → 𝕜) i = scalarGFamily 𝕜 ψ i f := by
        simpa only [scalarGFamily_apply] using hC
      have hB : IsGBessel (scalarGFamily 𝕜 ψ) := isGBessel_iff_exists_analysisCLM.mpr ⟨C, hC'⟩
      have heq : C = gAnalysisCLM (scalarGFamily 𝕜 ψ) := eq_gAnalysisCLM_of_apply hC'
      exact ⟨hB, heq ▸ hbij⟩
  tfae_finish

/-- The synthesis operator of a Hilbert frame has closed range in `H`. -/
theorem isClosed_range_frameSynthesisCLM (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    IsClosed (LinearMap.range (frameSynthesisCLM 𝕜 ψ).toLinearMap : Set H) :=
  isClosed_range_gSynthesisCLM_of_isGFrame (isGFrame_scalarGFamily_iff.mpr hψ)

/-- The analysis operator of a Hilbert frame has closed range in `ℓ²(ι, 𝕜)`. -/
theorem isClosed_range_frameAnalysisCLM (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    IsClosed (LinearMap.range (frameAnalysisCLM 𝕜 ψ).toLinearMap : Set (lp (fun _ : ι ↦ 𝕜) 2)) :=
  isClosed_range_gAnalysisCLM_of_isGFrame (isGFrame_scalarGFamily_iff.mpr hψ)

/-- Moore–Penrose pseudoinverse formula `D_ψ⁺ = C_ψ ∘ S_ψ⁻¹` for a Hilbert frame `ψ`. -/
theorem moorePenrose_frameSynthesisCLM (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B)
    (hclosed : IsClosed (LinearMap.range (frameSynthesisCLM 𝕜 ψ).toLinearMap : Set H)) :
    (frameSynthesisCLM 𝕜 ψ).moorePenrose hclosed =
      (frameAnalysisCLM 𝕜 ψ).comp (Ring.inverse (frameOperatorCLM 𝕜 ψ)) :=
  moorePenrose_gSynthesisCLM (isGFrame_scalarGFamily_iff.mpr hψ) hclosed

/-- Moore–Penrose pseudoinverse formula `D_ψ⁺ = C_{ψ̃}` in terms of the canonical dual frame. -/
theorem moorePenrose_frameSynthesisCLM_eq_canonicalDual (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B)
    (hclosed : IsClosed (LinearMap.range (frameSynthesisCLM 𝕜 ψ).toLinearMap : Set H)) :
    (frameSynthesisCLM 𝕜 ψ).moorePenrose hclosed =
      frameAnalysisCLM 𝕜 (canonicalDualFrame 𝕜 ψ) := by
  rw [moorePenrose_frameSynthesisCLM hψ hclosed, frameAnalysisCLM_canonicalDualFrame hψ]

/-- Moore–Penrose pseudoinverse formula `C_ψ⁺ = S_ψ⁻¹ ∘ D_ψ` for a Hilbert frame `ψ`. -/
theorem moorePenrose_frameAnalysisCLM (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B)
    (hclosed : IsClosed
      (LinearMap.range (frameAnalysisCLM 𝕜 ψ).toLinearMap : Set (lp (fun _ : ι ↦ 𝕜) 2))) :
    (frameAnalysisCLM 𝕜 ψ).moorePenrose hclosed =
      (Ring.inverse (frameOperatorCLM 𝕜 ψ)).comp (frameSynthesisCLM 𝕜 ψ) :=
  moorePenrose_gAnalysisCLM (isGFrame_scalarGFamily_iff.mpr hψ) hclosed

/-- Moore–Penrose pseudoinverse formula `C_ψ⁺ = D_{ψ̃}` in terms of the canonical dual frame. -/
theorem moorePenrose_frameAnalysisCLM_eq_canonicalDual (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B)
    (hclosed : IsClosed
      (LinearMap.range (frameAnalysisCLM 𝕜 ψ).toLinearMap : Set (lp (fun _ : ι ↦ 𝕜) 2))) :
    (frameAnalysisCLM 𝕜 ψ).moorePenrose hclosed =
      frameSynthesisCLM 𝕜 (canonicalDualFrame 𝕜 ψ) := by
  rw [moorePenrose_frameAnalysisCLM hψ hclosed, frameSynthesisCLM_canonicalDualFrame hψ]

/-- Topological linear equivalence `ℓ²(ι, 𝕜) ≃L[𝕜] H` induced by the synthesis operator of a
classical Riesz basis `ψ`. -/
noncomputable def frameSynthesisEquiv (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B) :
    lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] H :=
  gSynthesisEquiv (isGRieszBasis_scalarGFamily_iff.mpr hψ)

/-- The underlying continuous linear map of `frameSynthesisEquiv hψ` is `frameSynthesisCLM 𝕜 ψ`. -/
@[simp] theorem coe_frameSynthesisEquiv (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B) :
    (frameSynthesisEquiv hψ : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H) = frameSynthesisCLM 𝕜 ψ :=
  coe_gSynthesisEquiv (isGRieszBasis_scalarGFamily_iff.mpr hψ)

/-- Pointwise evaluation of `frameSynthesisEquiv hψ` agrees with `frameSynthesisCLM 𝕜 ψ`. -/
@[simp] theorem frameSynthesisEquiv_apply (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) : frameSynthesisEquiv hψ c = frameSynthesisCLM 𝕜 ψ c := by
  rw [frameSynthesisEquiv, gSynthesisEquiv_apply, frameSynthesisCLM_def]

/-- Inverse formula `D_ψ⁻¹ = C_ψ ∘ S_ψ⁻¹` for a classical Riesz basis `ψ`. -/
theorem frameSynthesisEquiv_symm_toCLM (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B) :
    (frameSynthesisEquiv hψ).symm.toContinuousLinearMap =
      (frameAnalysisCLM 𝕜 ψ).comp (Ring.inverse (frameOperatorCLM 𝕜 ψ)) :=
  gSynthesisEquiv_symm_toCLM (isGRieszBasis_scalarGFamily_iff.mpr hψ)

/-- Topological linear equivalence `H ≃L[𝕜] ℓ²(ι, 𝕜)` induced by the analysis operator of a
classical Riesz basis `ψ`. -/
noncomputable def frameAnalysisEquiv (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B) :
    H ≃L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  gAnalysisEquiv (isGRieszBasis_scalarGFamily_iff.mpr hψ)

/-- The underlying continuous linear map of `frameAnalysisEquiv hψ` is `frameAnalysisCLM 𝕜 ψ`. -/
@[simp] theorem coe_frameAnalysisEquiv (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B) :
    (frameAnalysisEquiv hψ : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2) = frameAnalysisCLM 𝕜 ψ :=
  coe_gAnalysisEquiv (isGRieszBasis_scalarGFamily_iff.mpr hψ)

/-- Pointwise evaluation of `frameAnalysisEquiv hψ` agrees with `frameAnalysisCLM 𝕜 ψ`. -/
@[simp] theorem frameAnalysisEquiv_apply (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B) (f : H) :
    frameAnalysisEquiv hψ f = frameAnalysisCLM 𝕜 ψ f := by
  rw [frameAnalysisEquiv, gAnalysisEquiv_apply, frameAnalysisCLM_def]

/-- Inverse formula `C_ψ⁻¹ = S_ψ⁻¹ ∘ D_ψ` for a classical Riesz basis `ψ`. -/
theorem frameAnalysisEquiv_symm_toCLM (hψ : ∃ A B, IsRieszBasis 𝕜 ψ A B) :
    (frameAnalysisEquiv hψ).symm.toContinuousLinearMap =
      (Ring.inverse (frameOperatorCLM 𝕜 ψ)).comp (frameSynthesisCLM 𝕜 ψ) :=
  gAnalysisEquiv_symm_toCLM (isGRieszBasis_scalarGFamily_iff.mpr hψ)

/-- Exact bound coincidence: `ψ` is an `(A, B)`-Riesz basis if and only if it is a Riesz basis and
an `(A, B)`-Hilbert frame. -/
theorem isRieszBasis_iff_exists_isRieszBasis_and_isHilbertFrame :
    IsRieszBasis 𝕜 ψ A B ↔ (∃ A₀ B₀, IsRieszBasis 𝕜 ψ A₀ B₀) ∧ IsHilbertFrame 𝕜 ψ A B := by
  rw [← isGRieszBasisWithBounds_scalarGFamily_iff, ← isGRieszBasis_scalarGFamily_iff,
    ← isGFrameWithBounds_scalarGFamily_iff]
  exact isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds

end ClassicalFrameOperators

/-! ### Fusion frame operator characterizations, pseudoinverses, and projection biorthogonality -/

section FusionFrameOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ} {α β : ℝ}

/-- Operator characterization of fusion frames: for positive weights `hv : ∀ i, 0 < v i`, the
following are equivalent:
(i) `(V, v)` is a fusion frame,
(ii) there exists a bounded surjective fusion synthesis operator `D`,
(iii) there exists a bounded injective fusion analysis operator `C` with closed range. -/
theorem isFusionFrame_tfae (hv : ∀ i, 0 < v i) :
    List.TFAE [
      IsFusionFrame V v,
      ∃ D : lp (fun i ↦ V i) 2 →L[𝕜] H,
        (∀ g, HasSum (fun i ↦ (v i : 𝕜) • (g i : H)) (D g)) ∧ Function.Surjective D,
      ∃ C : H →L[𝕜] lp (fun i ↦ V i) 2,
        (∀ f i, (C f : ∀ j, V j) i = (v i : 𝕜) • (V i).orthogonalProjectionOnto f) ∧
          Function.Injective C ∧
          IsClosed (LinearMap.range C.toLinearMap : Set (lp (fun i ↦ V i) 2))
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [isFusionFrame_iff_isGFrame, and_iff_right hv,
      isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM]
    constructor
    · rintro ⟨hB, hsurj⟩
      refine ⟨gSynthesisCLM (fusionGFamily V v), fun g ↦ ?_, hsurj⟩
      simpa only [adjoint_fusionGFamily_apply] using hasSum_gSynthesisCLM hB g
    · rintro ⟨D, hD, hsurj⟩
      have hD' : ∀ g : lp (fun i ↦ V i) 2,
          HasSum (fun i ↦ (fusionGFamily V v i).adjoint (g i)) (D g) := by
        simpa only [adjoint_fusionGFamily_apply] using hD
      have hB : IsGBessel (fusionGFamily V v) := isGBessel_iff_exists_synthesisCLM.mpr ⟨D, hD'⟩
      have heq : D = gSynthesisCLM (fusionGFamily V v) := eq_gSynthesisCLM_of_hasSum hD'
      exact ⟨hB, heq ▸ hsurj⟩
  tfae_have 1 ↔ 3 := by
    rw [isFusionFrame_iff_isGFrame, and_iff_right hv,
      isGFrame_iff_isGBessel_and_injective_closed_range_gAnalysisCLM]
    constructor
    · rintro ⟨hB, hinj, hclosed⟩
      refine ⟨gAnalysisCLM (fusionGFamily V v), fun f i ↦ ?_, hinj, hclosed⟩
      simpa only [fusionGFamily_apply] using gAnalysisCLM_apply hB f i
    · rintro ⟨C, hC, hinj, hclosed⟩
      have hC' : ∀ (f : H) (i : ι), (C f : ∀ j, V j) i = fusionGFamily V v i f := by
        simpa only [fusionGFamily_apply] using hC
      have hB : IsGBessel (fusionGFamily V v) := isGBessel_iff_exists_analysisCLM.mpr ⟨C, hC'⟩
      have heq : C = gAnalysisCLM (fusionGFamily V v) := eq_gAnalysisCLM_of_apply hC'
      exact ⟨hB, heq ▸ hinj, heq ▸ hclosed⟩
  tfae_finish

/-- Operator characterization of fusion Riesz bases: for positive weights `hv : ∀ i, 0 < v i`, the
following are equivalent:
(i) `(V, v)` is a fusion Riesz basis,
(ii) there exists a bounded bijective fusion synthesis operator `D`,
(iii) there exists a bounded bijective fusion analysis operator `C`. -/
theorem isFusionRieszBasis_tfae (hv : ∀ i, 0 < v i) :
    List.TFAE [
      IsFusionRieszBasis V v,
      ∃ D : lp (fun i ↦ V i) 2 →L[𝕜] H,
        (∀ g, HasSum (fun i ↦ (v i : 𝕜) • (g i : H)) (D g)) ∧ Function.Bijective D,
      ∃ C : H →L[𝕜] lp (fun i ↦ V i) 2,
        (∀ f i, (C f : ∀ j, V j) i = (v i : 𝕜) • (V i).orthogonalProjectionOnto f) ∧
          Function.Bijective C
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [isFusionRieszBasis_iff_isGRieszBasis, and_iff_right hv,
      isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM]
    constructor
    · rintro ⟨hB, hbij⟩
      refine ⟨gSynthesisCLM (fusionGFamily V v), fun g ↦ ?_, hbij⟩
      simpa only [adjoint_fusionGFamily_apply] using hasSum_gSynthesisCLM hB g
    · rintro ⟨D, hD, hbij⟩
      have hD' : ∀ g : lp (fun i ↦ V i) 2,
          HasSum (fun i ↦ (fusionGFamily V v i).adjoint (g i)) (D g) := by
        simpa only [adjoint_fusionGFamily_apply] using hD
      have hB : IsGBessel (fusionGFamily V v) := isGBessel_iff_exists_synthesisCLM.mpr ⟨D, hD'⟩
      have heq : D = gSynthesisCLM (fusionGFamily V v) := eq_gSynthesisCLM_of_hasSum hD'
      exact ⟨hB, heq ▸ hbij⟩
  tfae_have 1 ↔ 3 := by
    rw [isFusionRieszBasis_iff_isGRieszBasis, and_iff_right hv,
      isGRieszBasis_iff_isGBessel_and_bijective_gAnalysisCLM]
    constructor
    · rintro ⟨hB, hbij⟩
      refine ⟨gAnalysisCLM (fusionGFamily V v), fun f i ↦ ?_, hbij⟩
      simpa only [fusionGFamily_apply] using gAnalysisCLM_apply hB f i
    · rintro ⟨C, hC, hbij⟩
      have hC' : ∀ (f : H) (i : ι), (C f : ∀ j, V j) i = fusionGFamily V v i f := by
        simpa only [fusionGFamily_apply] using hC
      have hB : IsGBessel (fusionGFamily V v) := isGBessel_iff_exists_analysisCLM.mpr ⟨C, hC'⟩
      have heq : C = gAnalysisCLM (fusionGFamily V v) := eq_gAnalysisCLM_of_apply hC'
      exact ⟨hB, heq ▸ hbij⟩
  tfae_finish

private lemma fusionFrameCLM_eq_gFrameCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) : fusionFrameCLM V v = gFrameCLM (fusionGFamily V v) := by
  rw [fusionFrameCLM_def, fusionSynthesisCLM_def, fusionAnalysisCLM_def, gFrameCLM_def]

/-- The fusion synthesis operator of a fusion frame has closed range in `H`. -/
theorem isClosed_range_fusionSynthesisCLM (hV : IsFusionFrame V v) :
    IsClosed (LinearMap.range (fusionSynthesisCLM V v).toLinearMap : Set H) := by
  rw [fusionSynthesisCLM_def]
  exact isClosed_range_gSynthesisCLM_of_isGFrame (isFusionFrame_iff_isGFrame.mp hV).2

/-- The fusion analysis operator of a fusion frame has closed range in `lp (fun i ↦ V i) 2`. -/
theorem isClosed_range_fusionAnalysisCLM (hV : IsFusionFrame V v) :
    IsClosed (LinearMap.range (fusionAnalysisCLM V v).toLinearMap : Set (lp (fun i ↦ V i) 2)) := by
  rw [fusionAnalysisCLM_def]
  exact isClosed_range_gAnalysisCLM_of_isGFrame (isFusionFrame_iff_isGFrame.mp hV).2

/-- Moore–Penrose pseudoinverse formula `D_V⁺ = C_V ∘ S_V⁻¹` for a fusion frame `(V, v)`. -/
theorem moorePenrose_fusionSynthesisCLM (hV : IsFusionFrame V v)
    (hclosed : IsClosed (LinearMap.range (fusionSynthesisCLM V v).toLinearMap : Set H)) :
    (fusionSynthesisCLM V v).moorePenrose hclosed =
      (fusionAnalysisCLM V v).comp (Ring.inverse (fusionFrameCLM V v)) := by
  have hclosed' : IsClosed (LinearMap.range (gSynthesisCLM (fusionGFamily V v)).toLinearMap :
      Set H) := by simpa only [fusionSynthesisCLM_def] using hclosed
  have heq : (fusionSynthesisCLM V v).moorePenrose hclosed =
      (gSynthesisCLM (fusionGFamily V v)).moorePenrose hclosed' := by
    congr 1; exact fusionSynthesisCLM_def V v
  rw [heq, moorePenrose_gSynthesisCLM (isFusionFrame_iff_isGFrame.mp hV).2 hclosed',
    ← fusionAnalysisCLM_def, ← fusionFrameCLM_eq_gFrameCLM]

/-- Moore–Penrose pseudoinverse formula `C_V⁺ = S_V⁻¹ ∘ D_V` for a fusion frame `(V, v)`. -/
theorem moorePenrose_fusionAnalysisCLM (hV : IsFusionFrame V v)
    (hclosed : IsClosed
      (LinearMap.range (fusionAnalysisCLM V v).toLinearMap : Set (lp (fun i ↦ V i) 2))) :
    (fusionAnalysisCLM V v).moorePenrose hclosed =
      (Ring.inverse (fusionFrameCLM V v)).comp (fusionSynthesisCLM V v) := by
  have hclosed' : IsClosed (LinearMap.range (gAnalysisCLM (fusionGFamily V v)).toLinearMap :
      Set (lp (fun i ↦ V i) 2)) := by simpa only [fusionAnalysisCLM_def] using hclosed
  have heq : (fusionAnalysisCLM V v).moorePenrose hclosed =
      (gAnalysisCLM (fusionGFamily V v)).moorePenrose hclosed' := by
    congr 1; exact fusionAnalysisCLM_def V v
  rw [heq, moorePenrose_gAnalysisCLM (isFusionFrame_iff_isGFrame.mp hV).2 hclosed',
    ← fusionSynthesisCLM_def, ← fusionFrameCLM_eq_gFrameCLM]

/-- Topological linear equivalence `lp (fun i ↦ V i) 2 ≃L[𝕜] H` induced by the fusion synthesis
operator of a fusion Riesz basis `(V, v)`. -/
noncomputable def fusionSynthesisEquiv (hV : IsFusionRieszBasis V v) :
    lp (fun i ↦ V i) 2 ≃L[𝕜] H :=
  gSynthesisEquiv (isFusionRieszBasis_iff_isGRieszBasis.mp hV).2

/-- The underlying continuous linear map of `fusionSynthesisEquiv hV` is `fusionSynthesisCLM V v`.
-/
@[simp] theorem coe_fusionSynthesisEquiv (hV : IsFusionRieszBasis V v) :
    (fusionSynthesisEquiv hV : lp (fun i ↦ V i) 2 →L[𝕜] H) = fusionSynthesisCLM V v := by
  rw [fusionSynthesisCLM_def]
  exact coe_gSynthesisEquiv (isFusionRieszBasis_iff_isGRieszBasis.mp hV).2

/-- Pointwise evaluation of `fusionSynthesisEquiv hV` agrees with `fusionSynthesisCLM V v`. -/
@[simp] theorem fusionSynthesisEquiv_apply (hV : IsFusionRieszBasis V v)
    (g : lp (fun i ↦ V i) 2) : fusionSynthesisEquiv hV g = fusionSynthesisCLM V v g := by
  rw [fusionSynthesisEquiv, gSynthesisEquiv_apply, fusionSynthesisCLM_def]

/-- Inverse formula `D_V⁻¹ = C_V ∘ S_V⁻¹` for a fusion Riesz basis `(V, v)`. -/
theorem fusionSynthesisEquiv_symm_toCLM (hV : IsFusionRieszBasis V v) :
    (fusionSynthesisEquiv hV).symm.toContinuousLinearMap =
      (fusionAnalysisCLM V v).comp (Ring.inverse (fusionFrameCLM V v)) := by
  rw [fusionAnalysisCLM_def, fusionFrameCLM_eq_gFrameCLM]
  exact gSynthesisEquiv_symm_toCLM (isFusionRieszBasis_iff_isGRieszBasis.mp hV).2

/-- Topological linear equivalence `H ≃L[𝕜] lp (fun i ↦ V i) 2` induced by the fusion analysis
operator of a fusion Riesz basis `(V, v)`. -/
noncomputable def fusionAnalysisEquiv (hV : IsFusionRieszBasis V v) :
    H ≃L[𝕜] lp (fun i ↦ V i) 2 :=
  gAnalysisEquiv (isFusionRieszBasis_iff_isGRieszBasis.mp hV).2

/-- The underlying continuous linear map of `fusionAnalysisEquiv hV` is `fusionAnalysisCLM V v`.
-/
@[simp] theorem coe_fusionAnalysisEquiv (hV : IsFusionRieszBasis V v) :
    (fusionAnalysisEquiv hV : H →L[𝕜] lp (fun i ↦ V i) 2) = fusionAnalysisCLM V v := by
  rw [fusionAnalysisCLM_def]
  exact coe_gAnalysisEquiv (isFusionRieszBasis_iff_isGRieszBasis.mp hV).2

/-- Pointwise evaluation of `fusionAnalysisEquiv hV` agrees with `fusionAnalysisCLM V v`. -/
@[simp] theorem fusionAnalysisEquiv_apply (hV : IsFusionRieszBasis V v) (f : H) :
    fusionAnalysisEquiv hV f = fusionAnalysisCLM V v f := by
  rw [fusionAnalysisEquiv, gAnalysisEquiv_apply, fusionAnalysisCLM_def]

/-- Inverse formula `C_V⁻¹ = S_V⁻¹ ∘ D_V` for a fusion Riesz basis `(V, v)`. -/
theorem fusionAnalysisEquiv_symm_toCLM (hV : IsFusionRieszBasis V v) :
    (fusionAnalysisEquiv hV).symm.toContinuousLinearMap =
      (Ring.inverse (fusionFrameCLM V v)).comp (fusionSynthesisCLM V v) := by
  rw [fusionSynthesisCLM_def, fusionFrameCLM_eq_gFrameCLM]
  exact gAnalysisEquiv_symm_toCLM (isFusionRieszBasis_iff_isGRieszBasis.mp hV).2

/-- Exact bound coincidence: `(V, v)` is an `(α, β)`-fusion Riesz basis if and only if it is a
fusion Riesz basis and an `(α, β)`-fusion frame. -/
theorem isFusionRieszBasisWithBounds_iff_isFusionRieszBasis_and_isFusionFrameWithBounds :
    IsFusionRieszBasisWithBounds V v α β ↔
      IsFusionRieszBasis V v ∧ IsFusionFrameWithBounds V v α β := by
  rw [isFusionRieszBasisWithBounds_iff_isGRieszBasisWithBounds,
    isFusionRieszBasis_iff_isGRieszBasis, isFusionFrameWithBounds_iff_isGFrameWithBounds,
    isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds]
  tauto

private lemma fusionSynthesisEquiv_symm_apply_coe [DecidableEq ι] (hV : IsFusionRieszBasis V v)
    (i : ι) (g : V i) :
    (fusionSynthesisEquiv hV).symm (g : H) = lp.single 2 i (((v i)⁻¹ : 𝕜) • g) := by
  apply (fusionSynthesisEquiv hV).injective
  rw [(fusionSynthesisEquiv hV).apply_symm_apply, fusionSynthesisEquiv_apply,
    fusionSynthesisCLM_single hV.isFusionFrame.isBesselFusionSequence, Submodule.coe_smul_of_tower,
    smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hV.weight_pos i).ne',
    RCLike.ofReal_one, one_smul]

/-- Projection biorthogonality characterization of fusion Riesz bases: a fusion frame `(V, v)` is a
fusion Riesz basis if and only if `v_i^2 • P_{V_i} ∘ S_V⁻¹ ∘ P_{V_j} = δ_{i,j} P_{V_j}` for all
`i, j : ι`. -/
theorem isFusionRieszBasis_iff_starProjection_ringInverse [DecidableEq ι]
    (hV : IsFusionFrame V v) :
    IsFusionRieszBasis V v ↔
      ∀ i j : ι, ((v i ^ 2 : ℝ) : 𝕜) •
        ((V i).starProjection.comp
          ((Ring.inverse (fusionFrameCLM V v)).comp (V j).starProjection)) =
        if i = j then (V j).starProjection else 0 := by
  refine ⟨fun hR i j ↦ ?_, fun hbiorth ↦ ?_⟩
  · ext f
    have hsymm := fusionSynthesisEquiv_symm_apply_coe hR j ((V j).orthogonalProjectionOnto f)
    have hcoord := congr_arg (fun c : lp (fun k ↦ V k) 2 ↦ (c : ∀ k, V k) i) hsymm
    have hclm : (fusionSynthesisEquiv hR).symm ((V j).starProjection f) =
        fusionAnalysisCLM V v (Ring.inverse (fusionFrameCLM V v) ((V j).starProjection f)) := by
      have h := DFunLike.congr_fun (fusionSynthesisEquiv_symm_toCLM hR) ((V j).starProjection f)
      simpa [ContinuousLinearMap.comp_apply] using h
    rw [Submodule.coe_orthogonalProjectionOnto_apply, hclm,
      fusionAnalysisCLM_apply hV.isBesselFusionSequence, lp.coeFn_single] at hcoord
    have hcoe := congr_arg (fun x : V i ↦ (v i : 𝕜) • (x : H)) hcoord
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_orthogonalProjectionOnto_apply,
      smul_smul, ← RCLike.ofReal_mul] at hcoe
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sq]
    rw [hcoe]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, ↓reduceIte, Submodule.coe_smul_of_tower,
        Submodule.coe_orthogonalProjectionOnto_apply, smul_smul, ← RCLike.ofReal_inv,
        ← RCLike.ofReal_mul, mul_inv_cancel₀ (hV.weight_pos i).ne', RCLike.ofReal_one, one_smul]
    · simp [hij]
  · rw [isFusionRieszBasis_iff_isGRieszBasis, and_iff_right hV.weight_pos,
      isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM]
    have hGB : IsGBessel (fusionGFamily V v) :=
      (isBesselFusionSequence_iff_isGBessel.mp hV.isBesselFusionSequence).2
    have hsurj : Function.Surjective (gSynthesisCLM (fusionGFamily V v)) :=
      (isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM.mp
        (isFusionFrame_iff_isGFrame.mp hV).2).2
    refine ⟨hGB, ?_, hsurj⟩
    let Q : H →L[𝕜] lp (fun i ↦ V i) 2 :=
      (fusionAnalysisCLM V v).comp (Ring.inverse (fusionFrameCLM V v))
    have hsingle : ∀ (j : ι) (g : V j),
        (Q.comp (fusionSynthesisCLM V v)) (lp.single 2 j g) = lp.single 2 j g := by
      intro j g
      ext i
      rw [ContinuousLinearMap.comp_apply, fusionSynthesisCLM_single hV.isBesselFusionSequence,
        ContinuousLinearMap.comp_apply, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply,
        fusionAnalysisCLM_apply hV.isBesselFusionSequence, Submodule.coe_smul_of_tower,
        Submodule.coe_smul_of_tower, Submodule.coe_orthogonalProjectionOnto_apply, lp.coeFn_single]
      have hvi_ne : v i ≠ 0 := (hV.weight_pos i).ne'
      have hproj_g : (V j).starProjection (g : H) = (g : H) :=
        Submodule.starProjection_eq_self_iff.mpr g.property
      have hbi := DFunLike.congr_fun (hbiorth i j) (g : H)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, hproj_g] at hbi
      have hscale : (v j : 𝕜) • (v i : 𝕜) •
          (V i).starProjection (Ring.inverse (fusionFrameCLM V v) (g : H)) =
          ((v i)⁻¹ : 𝕜) • (v j : 𝕜) • (((v i ^ 2 : ℝ) : 𝕜) •
            (V i).starProjection (Ring.inverse (fusionFrameCLM V v) (g : H))) := by
        rw [smul_smul, smul_smul, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
          ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
        congr 1
        exact congrArg RCLike.ofReal (by field_simp [hvi_ne])
      rw [hscale, hbi]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Pi.single_eq_same, hproj_g, smul_smul, ← RCLike.ofReal_inv,
          ← RCLike.ofReal_mul, inv_mul_cancel₀ hvi_ne, RCLike.ofReal_one, one_smul]
      · simp [hij]
    have hleft : Q.comp (fusionSynthesisCLM V v) = 1 := by
      ext1 c
      have hs := lp.hasSum_single (E := fun i ↦ V i) (p := 2) ENNReal.ofNat_ne_top c
      have hs' := (Q.comp (fusionSynthesisCLM V v)).hasSum hs
      simp_rw [hsingle] at hs'
      exact hs'.unique hs
    rw [← fusionSynthesisCLM_def]
    exact Function.LeftInverse.injective (g := Q) fun c ↦
      congr_arg (fun T : lp (fun i ↦ V i) 2 →L[𝕜] lp (fun i ↦ V i) 2 ↦ T c) hleft

end FusionFrameOperators

end PaperLib.InnerProductSpace
end FusionFrameOperatorsSection
