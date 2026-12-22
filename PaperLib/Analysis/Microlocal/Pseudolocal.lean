module

public import PaperLib.Analysis.Microlocal.EllipticRegularity
public import PaperLib.Analysis.Microlocal.KernelRelation

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Pseudolocal, Microlocal, and Hypoelliptic Operators and Schwartz Kernels

This module develops the hierarchy of local, pseudolocal, microlocal, smoothing, hypoelliptic, and
microhypoelliptic operators on distributions `𝓓'(Ω, ℂ)`, together with test-function-level
disjoint-support smoothness on `𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)` and the Schwartz-kernel characterizations
`K.IsPseudolocalKernel` (`singsupp(K) ⊆ Δ`) and `K.IsMicrolocalKernel` (`WF'(K) ⊆ Δ_{T^* E}`) on
`L²`-product open sets `W : Opens (WithLp 2 (E × E))` (Hörmander, *The Analysis of Linear Partial
Differential Operators I*, §§8.1–8.2; *III*, §18.1).

## Main declarations

* **Distribution-level operator classes (`𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)`)**:
  * `Distribution.IsLocalOp`: support preservation `∀ T, dsupport (A T) ⊆ dsupport T`, equivalent
    to preserving open vanishing sets (`Distribution.isLocalOp_iff_isVanishingOn`).
  * `Distribution.IsPseudolocalOp`: singular-support preservation
    `∀ T, (A T).singularSupport ⊆ T.singularSupport`, equivalent to preserving local `C^∞`
    integral representations at every point of `Ω`
    (`Distribution.isPseudolocalOp_iff_exists_contDiffOn_apply_eq_integral`).
  * `Distribution.IsMicrolocalOp`: wave-front preservation
    `∀ T, (A T).waveFrontSet ⊆ T.waveFrontSet`, equivalent to preserving `IsMicrolocallySmoothAt`
    at every nonzero covector over `Ω` (`Distribution.isMicrolocalOp_iff_isMicrolocallySmoothAt`).
  * `Distribution.IsSmoothingOp`: global smoothing `∀ T, (A T).singularSupport = ∅`, equivalent on
    finite-dimensional spaces to `∀ T, (A T).waveFrontSet = ∅`
    (`Distribution.isSmoothingOp_iff_waveFrontSet_eq_empty`).
  * `Distribution.IsHypoellipticOp` and `Distribution.IsMicrohypoellipticOp`: reverse inclusions
    `T.singularSupport ⊆ (A T).singularSupport` and `T.waveFrontSet ⊆ (A T).waveFrontSet`.
* **Hierarchy implications & operator algebra closure**:
  * `Distribution.IsMicrolocalOp.isPseudolocalOp` and
    `Distribution.IsMicrohypoellipticOp.isHypoellipticOp` (via Hörmander's wavefront projection
    theorem `Distribution.fst_image_waveFrontSet`),
    `Distribution.IsSmoothingOp.isMicrolocalOp`, `Distribution.IsSmoothingOp.isPseudolocalOp`,
    and the two-sided smoothing ideal laws `Distribution.IsSmoothingOp.comp_right` and
    `Distribution.IsPseudolocalOp.comp_isSmoothingOp`.
  * Closure under identity, zero, negation, scalar multiplication, addition, subtraction, finite
    sums, composition, smooth multipliers `smulLeftOnCLM`, directional and iterated directional
    derivatives, variable-coefficient linear partial differential operators, and elliptic
    constant-coefficient differential operators (including the distributional Laplacian).
* **Test-function and Schwartz-kernel pseudolocality & microlocality**:
  * `Distribution.MapsTestFunctionsToSmooth`, `Distribution.IsSupportLocalTestOp`,
    `Distribution.IsDisjointSmoothTestOp`: test-function-level regularity predicates on
    `𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)`.
  * `Distribution.IsPseudolocalKernel`: off-diagonal smoothness
    `K.singularSupport ⊆ diagSubmodule E` for `K : 𝓓'(W, ℂ)`.
  * `Distribution.IsMicrolocalKernel`: diagonal twisted wave front bound
    `K.twistedWaveFrontRelation ⊆ {q | q.1 = q.2}` for `K : 𝓓'(W, ℂ)`.
  * `Distribution.IsMicrolocalKernel.isPseudolocalKernel`,
    `Distribution.IsMicrolocalKernel.leftWaveFrontProjection_eq_empty`,
    `Distribution.IsMicrolocalKernel.rightWaveFrontProjection_eq_empty`, and
    `Distribution.IsMicrolocalKernel.relComp_subset`: every microlocal Schwartz kernel is
    off-diagonally smooth, has empty left and right boundary wave front projections
    `WF'_X(K) = ∅` and `WF'_Y(K) = ∅`, and maps any wave front set `S` into itself under relational
    composition.
* **Canonical benchmarks & strictness counterexamples**:
  * Diagonal `identityKernel W` and smooth integral kernels `ofFun W k volume ⊤` are both
    microlocal and pseudolocal Schwartz kernels.
  * Rank-one smoothing operator `T ↦ (T.complexPairing φ₀) • ofFun Ω 1 volume ⊤` is smoothing,
    microlocal, and pseudolocal, yet not local (`not_isLocalOp_rankOneSmoothingOp`).
  * Identity `id` is local, microlocal, and microhypoelliptic, yet not smoothing on any nonempty
    open subset of a nontrivial space (`not_isSmoothingOp_id`).
  * Planar directional derivative `∂_{e_0}` is local, microlocal, and pseudolocal, yet neither
    hypoelliptic nor microhypoelliptic (`not_isHypoellipticOp_lineDeriv_e0`).
  * Diagonal point-mass kernel `δ_{(x₀, x₀)}` is an off-diagonally smooth pseudolocal kernel whose
    operator satisfies `IsDisjointSmoothTestOp`, yet is **not** a microlocal kernel and fails
    `MapsTestFunctionsToSmooth` (`isPseudolocalKernel_delta_diag`,
    `not_isMicrolocalKernel_delta_diag`).
  * Off-diagonal point-mass kernel `δ_{(x₀, y₀)}` (`x₀ ≠ y₀`) is neither a pseudolocal kernel nor
    disjoint-support smoothing (`not_isPseudolocalKernel_delta_offDiag`).

## References

* Xi Chen, Shuai Lu, Ruochong Zhang, *Stable inversion of potential in nonlinear wave equations
  with cubic nonlinearity*, arXiv:2501.00748 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction LineDeriv
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff
  CompactConvergenceCLM

namespace Distribution

/-! ### 1. Distribution-Level Locality, Pseudolocality, Microlocality, and Hypoellipticity -/

section OperatorPredicates

section LocalAndMicrolocalDefs

variable {E : Type*} [NormedAddCommGroup E] {Ω : Opens E}

/-- An operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **local** if it never enlarges distributional
support: `dsupport (A T) ⊆ dsupport T` for all `T : 𝓓'(Ω, ℂ)`. -/
@[expose] def IsLocalOp [NormedSpace ℝ E] (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ T : 𝓓'(Ω, ℂ), dsupport (A T) ⊆ dsupport T

/-- Definitional expansion of `Distribution.IsLocalOp`. -/
theorem isLocalOp_def [NormedSpace ℝ E] (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsLocalOp A = ∀ T : 𝓓'(Ω, ℂ), dsupport (A T) ⊆ dsupport T := rfl

/-- Characterization of `Distribution.IsLocalOp`. -/
@[simp, grind =]
theorem isLocalOp_iff [NormedSpace ℝ E] {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsLocalOp A ↔ ∀ T : 𝓓'(Ω, ℂ), dsupport (A T) ⊆ dsupport T := Iff.rfl

/-- An operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **microlocal** if it never enlarges the wave front
set: `(A T).waveFrontSet ⊆ T.waveFrontSet` for all `T : 𝓓'(Ω, ℂ)` (Hörmander I, §8.1; III,
§18.1). -/
@[expose] def IsMicrolocalOp [InnerProductSpace ℝ E] (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ T : 𝓓'(Ω, ℂ), (A T).waveFrontSet ⊆ T.waveFrontSet

/-- Definitional expansion of `Distribution.IsMicrolocalOp`. -/
theorem isMicrolocalOp_def [InnerProductSpace ℝ E] (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsMicrolocalOp A = ∀ T : 𝓓'(Ω, ℂ), (A T).waveFrontSet ⊆ T.waveFrontSet := rfl

/-- Characterization of `Distribution.IsMicrolocalOp`. -/
@[simp, grind =]
theorem isMicrolocalOp_iff [InnerProductSpace ℝ E] {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsMicrolocalOp A ↔ ∀ T : 𝓓'(Ω, ℂ), (A T).waveFrontSet ⊆ T.waveFrontSet := Iff.rfl

/-- An operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **microhypoelliptic** (microlocally hypoelliptic) if
`T.waveFrontSet ⊆ (A T).waveFrontSet` for all `T : 𝓓'(Ω, ℂ)`. -/
@[expose] def IsMicrohypoellipticOp [InnerProductSpace ℝ E] (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ T : 𝓓'(Ω, ℂ), T.waveFrontSet ⊆ (A T).waveFrontSet

/-- Definitional expansion of `Distribution.IsMicrohypoellipticOp`. -/
theorem isMicrohypoellipticOp_def [InnerProductSpace ℝ E] (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsMicrohypoellipticOp A = ∀ T : 𝓓'(Ω, ℂ), T.waveFrontSet ⊆ (A T).waveFrontSet := rfl

/-- Characterization of `Distribution.IsMicrohypoellipticOp`. -/
@[simp, grind =]
theorem isMicrohypoellipticOp_iff [InnerProductSpace ℝ E] {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsMicrohypoellipticOp A ↔ ∀ T : 𝓓'(Ω, ℂ), T.waveFrontSet ⊆ (A T).waveFrontSet := Iff.rfl

/-- An operator `A` is local iff it preserves vanishing on every open set `U : Set E`. -/
theorem isLocalOp_iff_isVanishingOn [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsLocalOp A ↔
      ∀ (U : Set E), IsOpen U → ∀ T : 𝓓'(Ω, ℂ), IsVanishingOn T U → IsVanishingOn (A T) U := by
  constructor
  · intro hA U hU T hT
    rw [isVanishingOn_iff_disjoint_dsupport T hU] at hT
    rw [isVanishingOn_iff_disjoint_dsupport (A T) hU]
    exact hT.mono_right (hA T)
  · intro hvan T x hx
    by_contra hxnot
    have hdisj : Disjoint (dsupport T)ᶜ (dsupport (A T)) :=
      (isVanishingOn_iff_disjoint_dsupport (A T) isClosed_dsupport.isOpen_compl).1
        (hvan (dsupport T)ᶜ isClosed_dsupport.isOpen_compl T
          (isVanishingOn_compl_dsupport T))
    exact hdisj.le_bot ⟨hxnot, hx⟩

/-- An operator `A` is microlocal iff it preserves `IsMicrolocallySmoothAt x ξ` for all `x ∈ Ω`
and `ξ ≠ 0`. -/
theorem isMicrolocalOp_iff_isMicrolocallySmoothAt [InnerProductSpace ℝ E]
    {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsMicrolocalOp A ↔
      ∀ T : 𝓓'(Ω, ℂ), ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 →
        T.IsMicrolocallySmoothAt x ξ → (A T).IsMicrolocallySmoothAt x ξ := by
  constructor
  · intro hA T x hxΩ ξ hξ hsmooth
    by_contra hns
    exact (mem_waveFrontSet_iff.1 (hA T (mem_waveFrontSet_iff.2 ⟨hxΩ, hξ, hns⟩))).2.2 hsmooth
  · intro hsmooth T ⟨x, ξ⟩ hp
    obtain ⟨hxΩ, hξ, hns⟩ := mem_waveFrontSet_iff.1 hp
    exact mem_waveFrontSet_iff.2 ⟨hxΩ, hξ, fun hs ↦ hns (hsmooth T x hxΩ ξ hξ hs)⟩

/-- An operator `A` is microhypoelliptic iff microlocal smoothness of `A T` at `(x, ξ)` (`x ∈ Ω`,
`ξ ≠ 0`) implies microlocal smoothness of `T` at `(x, ξ)`. -/
theorem isMicrohypoellipticOp_iff_isMicrolocallySmoothAt [InnerProductSpace ℝ E]
    {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsMicrohypoellipticOp A ↔
      ∀ T : 𝓓'(Ω, ℂ), ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 →
        (A T).IsMicrolocallySmoothAt x ξ → T.IsMicrolocallySmoothAt x ξ := by
  constructor
  · intro hA T x hxΩ ξ hξ hsmooth
    by_contra hns
    exact (mem_waveFrontSet_iff.1 (hA T (mem_waveFrontSet_iff.2 ⟨hxΩ, hξ, hns⟩))).2.2 hsmooth
  · intro hsmooth T ⟨x, ξ⟩ hp
    obtain ⟨hxΩ, hξ, hns⟩ := mem_waveFrontSet_iff.1 hp
    exact mem_waveFrontSet_iff.2 ⟨hxΩ, hξ, fun hs ↦ hns (hsmooth T x hxΩ ξ hξ hs)⟩

end LocalAndMicrolocalDefs

section SingularSupportDefsAndHierarchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- An operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **pseudolocal** if it never enlarges singular
support: `(A T).singularSupport ⊆ T.singularSupport` for all `T : 𝓓'(Ω, ℂ)` (Hörmander I, §8.1;
III, §18.1). -/
@[expose] def IsPseudolocalOp (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ T : 𝓓'(Ω, ℂ), (A T).singularSupport ⊆ T.singularSupport

/-- Definitional expansion of `Distribution.IsPseudolocalOp`. -/
theorem isPseudolocalOp_def (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsPseudolocalOp A = ∀ T : 𝓓'(Ω, ℂ), (A T).singularSupport ⊆ T.singularSupport := rfl

/-- Characterization of `Distribution.IsPseudolocalOp`. -/
@[simp, grind =]
theorem isPseudolocalOp_iff {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsPseudolocalOp A ↔ ∀ T : 𝓓'(Ω, ℂ), (A T).singularSupport ⊆ T.singularSupport := Iff.rfl

/-- An operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **smoothing** (regularizing) if every output `A T` has
empty singular support `(A T).singularSupport = ∅`. -/
@[expose] def IsSmoothingOp (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ T : 𝓓'(Ω, ℂ), (A T).singularSupport = ∅

/-- Definitional expansion of `Distribution.IsSmoothingOp`. -/
theorem isSmoothingOp_def (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsSmoothingOp A = ∀ T : 𝓓'(Ω, ℂ), (A T).singularSupport = ∅ := rfl

/-- Characterization of `Distribution.IsSmoothingOp`. -/
@[simp, grind =]
theorem isSmoothingOp_iff {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsSmoothingOp A ↔ ∀ T : 𝓓'(Ω, ℂ), (A T).singularSupport = ∅ := Iff.rfl

/-- An operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **hypoelliptic** if
`T.singularSupport ⊆ (A T).singularSupport` for all `T : 𝓓'(Ω, ℂ)` (equivalently, `A T` smooth
near `x ∈ Ω` implies `T` smooth near `x`). -/
@[expose] def IsHypoellipticOp (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ T : 𝓓'(Ω, ℂ), T.singularSupport ⊆ (A T).singularSupport

/-- Definitional expansion of `Distribution.IsHypoellipticOp`. -/
theorem isHypoellipticOp_def (A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsHypoellipticOp A = ∀ T : 𝓓'(Ω, ℂ), T.singularSupport ⊆ (A T).singularSupport := rfl

/-- Characterization of `Distribution.IsHypoellipticOp`. -/
@[simp, grind =]
theorem isHypoellipticOp_iff {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsHypoellipticOp A ↔ ∀ T : 𝓓'(Ω, ℂ), T.singularSupport ⊆ (A T).singularSupport := Iff.rfl

/-- An operator `A` is pseudolocal iff it preserves local `C^∞` integral representations at every
`x ∈ Ω`. -/
theorem isPseudolocalOp_iff_exists_contDiffOn_apply_eq_integral
    {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsPseudolocalOp A ↔
      ∀ T : 𝓓'(Ω, ℂ), ∀ x ∈ Ω,
        (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f, ContDiffOn ℝ ∞ f U ∧
          ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y) →
        ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f, ContDiffOn ℝ ∞ f U ∧
          ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → A T φ = ∫ y, φ y • f y := by
  constructor
  · intro hA T x hxΩ hsmooth
    rw [← notMem_singularSupport_iff hxΩ] at hsmooth ⊢
    exact fun hmem ↦ hsmooth (hA T hmem)
  · intro hsmooth T x hx
    have hxΩ : x ∈ Ω := singularSupport_subset (A T) hx
    by_contra hxT
    exact ((notMem_singularSupport_iff hxΩ).2
      (hsmooth T x hxΩ ((notMem_singularSupport_iff hxΩ).1 hxT))) hx

/-- An operator `A` is hypoelliptic iff a local `C^∞` integral representation of `A T` near
`x ∈ Ω` implies one for `T` near `x`. -/
theorem isHypoellipticOp_iff_exists_contDiffOn_apply_eq_integral
    {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsHypoellipticOp A ↔
      ∀ T : 𝓓'(Ω, ℂ), ∀ x ∈ Ω,
        (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f, ContDiffOn ℝ ∞ f U ∧
          ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → A T φ = ∫ y, φ y • f y) →
        ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f, ContDiffOn ℝ ∞ f U ∧
          ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y := by
  constructor
  · intro hA T x hxΩ hsmooth
    rw [← notMem_singularSupport_iff hxΩ] at hsmooth ⊢
    exact fun hmem ↦ hsmooth (hA T hmem)
  · intro hsmooth T x hx
    have hxΩ : x ∈ Ω := singularSupport_subset T hx
    by_contra hxAT
    exact ((notMem_singularSupport_iff hxΩ).2
      (hsmooth T x hxΩ ((notMem_singularSupport_iff hxΩ).1 hxAT))) hx

/-- On a finite-dimensional real inner product space, `IsSmoothingOp A` is equivalent to
`∀ T, (A T).waveFrontSet = ∅`. -/
theorem isSmoothingOp_iff_waveFrontSet_eq_empty {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsSmoothingOp A ↔ ∀ T : 𝓓'(Ω, ℂ), (A T).waveFrontSet = ∅ :=
  forall_congr' fun _ ↦ singularSupport_eq_empty_iff_waveFrontSet_eq_empty

/-- Every smoothing operator is pseudolocal (`∅ ⊆ T.singularSupport`). -/
theorem IsSmoothingOp.isPseudolocalOp {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsSmoothingOp A) : IsPseudolocalOp A := fun T ↦ by
  rw [hA T]
  exact empty_subset _

/-- Every smoothing operator is microlocal (`∅ ⊆ T.waveFrontSet`). -/
theorem IsSmoothingOp.isMicrolocalOp {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (hA : IsSmoothingOp A) :
    IsMicrolocalOp A := fun T ↦ by
  rw [isSmoothingOp_iff_waveFrontSet_eq_empty.1 hA T]
  exact empty_subset _

/-- **Microlocality implies pseudolocality**: if `WF(A T) ⊆ WF(T)` for all `T`, then
`singsupp(A T) ⊆ singsupp(T)` for all `T`, obtained by projecting onto the base via
`fst_image_waveFrontSet`. -/
theorem IsMicrolocalOp.isPseudolocalOp {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (hA : IsMicrolocalOp A) :
    IsPseudolocalOp A := fun T ↦ by
  rw [← fst_image_waveFrontSet (A T), ← fst_image_waveFrontSet T]
  exact image_mono (hA T)

/-- **Microhypoellipticity implies hypoellipticity**: if `WF(T) ⊆ WF(A T)` for all `T`, then
`singsupp(T) ⊆ singsupp(A T)` for all `T` via `fst_image_waveFrontSet`. -/
theorem IsMicrohypoellipticOp.isHypoellipticOp {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsMicrohypoellipticOp A) : IsHypoellipticOp A := fun T ↦ by
  rw [← fst_image_waveFrontSet T, ← fst_image_waveFrontSet (A T)]
  exact image_mono (hA T)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An operator that is both microlocal and microhypoelliptic preserves wave front sets with
equality: `(A T).waveFrontSet = T.waveFrontSet`. -/
theorem IsMicrolocalOp.waveFrontSet_eq_of_isMicrohypoellipticOp {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (h₁ : IsMicrolocalOp A) (h₂ : IsMicrohypoellipticOp A) (T : 𝓓'(Ω, ℂ)) :
    (A T).waveFrontSet = T.waveFrontSet :=
  (h₁ T).antisymm (h₂ T)

/-- An operator that is both pseudolocal and hypoelliptic preserves singular supports with
equality: `(A T).singularSupport = T.singularSupport`. -/
theorem IsPseudolocalOp.singularSupport_eq_of_isHypoellipticOp
    {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (h₁ : IsPseudolocalOp A) (h₂ : IsHypoellipticOp A)
    (T : 𝓓'(Ω, ℂ)) :
    (A T).singularSupport = T.singularSupport :=
  (h₁ T).antisymm (h₂ T)

end SingularSupportDefsAndHierarchy

/-! #### Algebraic Closure Properties and Differential Operator Instantiations -/

section AlgebraicClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The identity operator on `𝓓'(Ω, ℂ)` is local. -/
theorem isLocalOp_id : IsLocalOp (id : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun _ ↦ subset_rfl

/-- The identity operator on `𝓓'(Ω, ℂ)` is pseudolocal. -/
theorem isPseudolocalOp_id : IsPseudolocalOp (id : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun _ ↦ subset_rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The identity operator on `𝓓'(Ω, ℂ)` is microlocal. -/
theorem isMicrolocalOp_id : IsMicrolocalOp (id : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun _ ↦ subset_rfl

/-- The identity operator on `𝓓'(Ω, ℂ)` is hypoelliptic. -/
theorem isHypoellipticOp_id : IsHypoellipticOp (id : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun _ ↦ subset_rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The identity operator on `𝓓'(Ω, ℂ)` is microhypoelliptic. -/
theorem isMicrohypoellipticOp_id : IsMicrohypoellipticOp (id : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun _ ↦ subset_rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The zero operator on `𝓓'(Ω, ℂ)` is local. -/
theorem isLocalOp_zero : IsLocalOp (0 : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) := fun _ x hx ↦
  False.elim ((notMem_dsupport_iff x).2 ⟨univ, fun _ _ ↦ rfl, isOpen_univ, trivial⟩ hx)

/-- The zero operator on `𝓓'(Ω, ℂ)` is smoothing. -/
theorem isSmoothingOp_zero : IsSmoothingOp (0 : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) := fun _ ↦ by
  simp

/-- The zero operator on `𝓓'(Ω, ℂ)` is pseudolocal. -/
theorem isPseudolocalOp_zero : IsPseudolocalOp (0 : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  isSmoothingOp_zero.isPseudolocalOp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The zero operator on `𝓓'(Ω, ℂ)` is microlocal. -/
theorem isMicrolocalOp_zero : IsMicrolocalOp (0 : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) := fun _ ↦ by
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local operators are closed under composition. -/
theorem IsLocalOp.comp {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsLocalOp A) (hB : IsLocalOp B) : IsLocalOp (A ∘ B) :=
  fun T ↦ (hA (B T)).trans (hB T)

/-- Pseudolocal operators are closed under composition. -/
theorem IsPseudolocalOp.comp {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsPseudolocalOp A) (hB : IsPseudolocalOp B) : IsPseudolocalOp (A ∘ B) :=
  fun T ↦ (hA (B T)).trans (hB T)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal operators are closed under composition. -/
theorem IsMicrolocalOp.comp {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsMicrolocalOp A) (hB : IsMicrolocalOp B) : IsMicrolocalOp (A ∘ B) :=
  fun T ↦ (hA (B T)).trans (hB T)

/-- Hypoelliptic operators are closed under composition. -/
theorem IsHypoellipticOp.comp {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsHypoellipticOp A) (hB : IsHypoellipticOp B) : IsHypoellipticOp (A ∘ B) :=
  fun T ↦ (hB T).trans (hA (B T))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Microhypoelliptic operators are closed under composition. -/
theorem IsMicrohypoellipticOp.comp {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsMicrohypoellipticOp A) (hB : IsMicrohypoellipticOp B) :
    IsMicrohypoellipticOp (A ∘ B) :=
  fun T ↦ (hB T).trans (hA (B T))

/-- Right ideal property of smoothing operators: precomposing a smoothing operator `A` with any
map `B` yields a smoothing operator `A ∘ B`. -/
theorem IsSmoothingOp.comp_right {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsSmoothingOp A) (B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) : IsSmoothingOp (A ∘ B) :=
  fun T ↦ hA (B T)

/-- Left ideal property of smoothing operators inside pseudolocal operators: postcomposing a
smoothing operator `B` with a pseudolocal operator `A` yields a smoothing operator `A ∘ B`. -/
theorem IsPseudolocalOp.comp_isSmoothingOp {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsPseudolocalOp A) (hB : IsSmoothingOp B) : IsSmoothingOp (A ∘ B) := fun T ↦
  subset_empty_iff.1 ((hA (B T)).trans (hB T).subset)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local operators are closed under negation. -/
theorem IsLocalOp.neg {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (hA : IsLocalOp A) :
    IsLocalOp (-A) := fun T x hx ↦
  hA T <| by
    by_contra hxnot
    obtain ⟨u, hvan, hu, hxu⟩ := (notMem_dsupport_iff x).1 hxnot
    exact (notMem_dsupport_iff x).2 ⟨u, fun φ hφ ↦ by simp [hvan φ hφ], hu, hxu⟩ hx

/-- Pseudolocal operators are closed under negation. -/
theorem IsPseudolocalOp.neg {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsPseudolocalOp A) : IsPseudolocalOp (-A) := fun T ↦ by
  simpa [Pi.neg_apply] using hA T

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal operators are closed under negation. -/
theorem IsMicrolocalOp.neg {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (hA : IsMicrolocalOp A) :
    IsMicrolocalOp (-A) := fun T ↦ by
  simpa [Pi.neg_apply] using hA T

/-- Smoothing operators are closed under negation. -/
theorem IsSmoothingOp.neg {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (hA : IsSmoothingOp A) :
    IsSmoothingOp (-A) := fun T ↦ by
  simpa [Pi.neg_apply] using hA T

/-- Pseudolocal operators are closed under complex scalar multiplication. -/
theorem IsPseudolocalOp.smul {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsPseudolocalOp A) (c : ℂ) : IsPseudolocalOp (c • A) := fun T ↦
  (singularSupport_smul_subset c (A T)).trans (hA T)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal operators are closed under complex scalar multiplication. -/
theorem IsMicrolocalOp.smul {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (hA : IsMicrolocalOp A) (c : ℂ) :
    IsMicrolocalOp (c • A) := fun T ↦ by
  by_cases hc : c = 0
  · subst hc; simp
  · simpa [Pi.smul_apply, waveFrontSet_smul hc] using hA T

/-- Smoothing operators are closed under complex scalar multiplication. -/
theorem IsSmoothingOp.smul {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsSmoothingOp A) (c : ℂ) : IsSmoothingOp (c • A) := fun T ↦
  subset_empty_iff.1 ((singularSupport_smul_subset c (A T)).trans (hA T).subset)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local operators are closed under pointwise addition. -/
theorem IsLocalOp.add {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsLocalOp A) (hB : IsLocalOp B) : IsLocalOp (A + B) := fun T ↦ by
  have hsub : dsupport (⇑(A T + B T)) ⊆ dsupport (A T) ∪ dsupport (B T) :=
    dsupport_add_subset (A T) (B T)
  exact hsub.trans (union_subset (hA T) (hB T))

/-- Pseudolocal operators are closed under pointwise addition. -/
theorem IsPseudolocalOp.add {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsPseudolocalOp A) (hB : IsPseudolocalOp B) : IsPseudolocalOp (A + B) := fun T ↦
  (singularSupport_add_subset (A T) (B T)).trans (union_subset (hA T) (hB T))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal operators are closed under pointwise addition. -/
theorem IsMicrolocalOp.add {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsMicrolocalOp A) (hB : IsMicrolocalOp B) : IsMicrolocalOp (A + B) := fun T ↦
  (waveFrontSet_add_subset (A T) (B T)).trans (union_subset (hA T) (hB T))

/-- Smoothing operators are closed under pointwise addition. -/
theorem IsSmoothingOp.add {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsSmoothingOp A) (hB : IsSmoothingOp B) : IsSmoothingOp (A + B) := fun T ↦
  subset_empty_iff.1 <|
    (singularSupport_add_subset (A T) (B T)).trans (by simp [hA T, hB T])

/-- Pseudolocal operators are closed under subtraction. -/
theorem IsPseudolocalOp.sub {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsPseudolocalOp A) (hB : IsPseudolocalOp B) : IsPseudolocalOp (A - B) := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

omit [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal operators are closed under subtraction. -/
theorem IsMicrolocalOp.sub {A B : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsMicrolocalOp A) (hB : IsMicrolocalOp B) : IsMicrolocalOp (A - B) := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

omit [MeasurableSpace E] [BorelSpace E] in
/-- Finite sums of microlocal operators are microlocal. -/
theorem isMicrolocalOp_sum {ι : Type*} (s : Finset ι) {A : ι → 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : ∀ i ∈ s, IsMicrolocalOp (A i)) :
    IsMicrolocalOp (fun T ↦ ∑ i ∈ s, A i T) := fun T ↦
  (waveFrontSet_sum_subset s fun i ↦ A i T).trans <|
    iUnion₂_subset fun i hi ↦ hA i hi T

/-- Finite sums of pseudolocal operators are pseudolocal. -/
theorem isPseudolocalOp_sum {ι : Type*} (s : Finset ι)
    {A : ι → 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)} (hA : ∀ i ∈ s, IsPseudolocalOp (A i)) :
    IsPseudolocalOp (fun T ↦ ∑ i ∈ s, A i T) := fun T ↦
  (singularSupport_sum_subset s fun i ↦ A i T).trans <|
    iUnion₂_subset fun i hi ↦ hA i hi T

/-! #### Differential and Smooth-Multiplier Operators -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Multiplication by a smooth function `g : E → ℂ` on `Ω` is a local operator on `𝓓'(Ω, ℂ)`. -/
theorem isLocalOp_smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) :
    IsLocalOp (smulLeftOnCLM hg : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  isLocalOp_iff_isVanishingOn.2 fun U _ T hT φ hφU ↦ by
    let ψ : 𝓓(Ω, ℂ) := TestFunction.smulLeftOnCLM hg (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
    have hψU : tsupport ψ ⊆ U :=
      (closure_minimal (fun x hx ↦ subset_tsupport φ (by
        intro h0; exact (mem_support.1 hx) (by simp [ψ, h0]))) isClosed_closure).trans hφU
    have hre : tsupport (postcompCLM (𝕜 := ℝ) reCLM ψ) ⊆ U :=
      (closure_minimal (fun x hx ↦ subset_tsupport ψ fun h0 ↦ (mem_support.1 hx) (by simp [h0]))
        isClosed_closure).trans hψU
    have him : tsupport (postcompCLM (𝕜 := ℝ) imCLM ψ) ⊆ U :=
      (closure_minimal (fun x hx ↦ subset_tsupport ψ fun h0 ↦ (mem_support.1 hx) (by simp [h0]))
        isClosed_closure).trans hψU
    rw [smulLeftOnCLM_def hg T φ ψ (fun _ ↦ by simp [ψ]), complexPairing_apply,
      hT _ hre, hT _ him]
    simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Multiplication by `g : E → ℂ` smooth on `Ω` is a microlocal operator on `𝓓'(Ω, ℂ)`. -/
theorem isMicrolocalOp_smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) :
    IsMicrolocalOp (smulLeftOnCLM hg : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun T ↦ (waveFrontSet_smulLeftOnCLM_subset T hg).trans inter_subset_left

/-- Multiplication by `g : E → ℂ` smooth on `Ω` is a pseudolocal operator on `𝓓'(Ω, ℂ)`. -/
theorem isPseudolocalOp_smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) :
    IsPseudolocalOp (smulLeftOnCLM hg : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun T ↦ (singularSupport_smulLeftOnCLM_subset T hg).trans inter_subset_right

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Directional differentiation `∂_{v}` is a local operator on `𝓓'(Ω, ℂ)`. -/
theorem isLocalOp_lineDerivOp (v : E) :
    IsLocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∂_{v} T) :=
  fun _ ↦ dsupport_lineDerivOp_subset v

omit [MeasurableSpace E] [BorelSpace E] in
/-- Directional differentiation `∂_{v}` is a microlocal operator on `𝓓'(Ω, ℂ)`. -/
theorem isMicrolocalOp_lineDerivOp (v : E) :
    IsMicrolocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∂_{v} T) :=
  fun T ↦ waveFrontSet_lineDerivOp_subset T v

/-- Directional differentiation `∂_{v}` is a pseudolocal operator on `𝓓'(Ω, ℂ)`. -/
theorem isPseudolocalOp_lineDerivOp (v : E) :
    IsPseudolocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∂_{v} T) :=
  (isMicrolocalOp_lineDerivOp v).isPseudolocalOp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Iterated directional differentiation `∂^{v}` is a local operator on `𝓓'(Ω, ℂ)`. -/
theorem isLocalOp_iteratedLineDerivOp {r : ℕ} (v : Fin r → E) :
    IsLocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∂^{v} T) := by
  induction r with
  | zero =>
      intro T
      dsimp only
      rw [iteratedLineDerivOp_fin_zero]
  | succ _ ih =>
      intro T
      dsimp only
      rw [iteratedLineDerivOp_succ_left]
      exact (dsupport_lineDerivOp_subset (v 0)).trans (ih (Fin.tail v) T)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Iterated directional differentiation `∂^{v}` is a microlocal operator on `𝓓'(Ω, ℂ)`. -/
theorem isMicrolocalOp_iteratedLineDerivOp {r : ℕ} (v : Fin r → E) :
    IsMicrolocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∂^{v} T) :=
  fun T ↦ waveFrontSet_iteratedLineDerivOp_subset T v

/-- Iterated directional differentiation `∂^{v}` is a pseudolocal operator on `𝓓'(Ω, ℂ)`. -/
theorem isPseudolocalOp_iteratedLineDerivOp {r : ℕ} (v : Fin r → E) :
    IsPseudolocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∂^{v} T) :=
  (isMicrolocalOp_iteratedLineDerivOp v).isPseudolocalOp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every variable-coefficient linear partial differential operator
`T ↦ ∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)` with `C^∞` coefficients on `Ω` is microlocal. -/
theorem isMicrolocalOp_sum_smulLeftOnCLM_iteratedLineDerivOp {ι : Type*} {k : ι → ℕ}
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) Ω) :
    IsMicrolocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)) :=
  waveFrontSet_sum_smulLeftOnCLM_iteratedLineDerivOp_subset s v hc

/-- Every variable-coefficient linear partial differential operator
`T ↦ ∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)` with `C^∞` coefficients on `Ω` is pseudolocal. -/
theorem isPseudolocalOp_sum_smulLeftOnCLM_iteratedLineDerivOp {ι : Type*} {k : ι → ℕ}
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) Ω) :
    IsPseudolocalOp (fun T : 𝓓'(Ω, ℂ) ↦ ∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)) :=
  (isMicrolocalOp_sum_smulLeftOnCLM_iteratedLineDerivOp s v hc).isPseudolocalOp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every constant-coefficient differential operator `constDiffOp s v c` is microlocal. -/
theorem isMicrolocalOp_constDiffOp {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) :
    IsMicrolocalOp (constDiffOp s v c : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  waveFrontSet_constDiffOp_subset s v c

/-- Every constant-coefficient differential operator `constDiffOp s v c` is pseudolocal. -/
theorem isPseudolocalOp_constDiffOp {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) :
    IsPseudolocalOp (constDiffOp s v c : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  (isMicrolocalOp_constDiffOp s v c).isPseudolocalOp

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Elliptic constant-coefficient differential operators are microhypoelliptic**: if
`IsConstDiffElliptic m s v c` holds for an operator of formal order `m`, then
`IsMicrohypoellipticOp (constDiffOp s v c)`. -/
theorem isMicrohypoellipticOp_constDiffOp {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    (hell : IsConstDiffElliptic m s v c) :
    IsMicrohypoellipticOp (constDiffOp s v c : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  fun T ↦ (waveFrontSet_constDiffOp_eq hm hell T).symm.subset

/-- **Elliptic constant-coefficient differential operators are hypoelliptic** (Weyl–Hörmander): if
`IsConstDiffElliptic m s v c` holds for an operator of formal order `m`, then
`IsHypoellipticOp (constDiffOp s v c)`. -/
theorem isHypoellipticOp_constDiffOp {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    (hell : IsConstDiffElliptic m s v c) :
    IsHypoellipticOp (constDiffOp s v c : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  (isMicrohypoellipticOp_constDiffOp hm hell).isHypoellipticOp

omit [MeasurableSpace E] [BorelSpace E] in
/-- For any orthonormal basis `b` of `E`, the distributional Laplacian
`T ↦ ∑ i, ∂_{b i}(∂_{b i} T)` is microhypoelliptic on `𝓓'(Ω, ℂ)`. -/
theorem isMicrohypoellipticOp_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    IsMicrohypoellipticOp
      (constDiffOp (k := fun _ : ι ↦ 2) Finset.univ (fun i (_ : Fin 2) ↦ b i) (fun _ ↦ 1) :
        𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  isMicrohypoellipticOp_constDiffOp (fun _ _ ↦ le_rfl) (isConstDiffElliptic_laplacian b)

/-- For any orthonormal basis `b` of `E`, the distributional Laplacian is hypoelliptic on
`𝓓'(Ω, ℂ)`. -/
theorem isHypoellipticOp_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    IsHypoellipticOp
      (constDiffOp (k := fun _ : ι ↦ 2) Finset.univ (fun i (_ : Fin 2) ↦ b i) (fun _ ↦ 1) :
        𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) :=
  (isMicrohypoellipticOp_laplacian b).isHypoellipticOp

end AlgebraicClosure

end OperatorPredicates

/-! ### 2. Test-Function Operators and Schwartz-Kernel Pseudolocality & Microlocality -/

section KernelAndTestPredicates

/-! #### Test-Function-to-Distribution Regularity Predicates (`𝓓(O, ℂ) → 𝓓'(Ω, ℂ)`) -/

section SupportLocalTestOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- An operator `A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **support-local on test functions** if
`dsupport (A₀ ψ) ⊆ tsupport ψ` for every `ψ : 𝓓(Ω, ℂ)`. -/
@[expose] def IsSupportLocalTestOp (A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ ψ : 𝓓(Ω, ℂ), dsupport (A₀ ψ) ⊆ tsupport ψ

/-- Definitional expansion of `Distribution.IsSupportLocalTestOp`. -/
theorem isSupportLocalTestOp_def (A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsSupportLocalTestOp A₀ = ∀ ψ : 𝓓(Ω, ℂ), dsupport (A₀ ψ) ⊆ tsupport ψ := rfl

/-- Characterization of `Distribution.IsSupportLocalTestOp`. -/
@[simp, grind =]
theorem isSupportLocalTestOp_iff {A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsSupportLocalTestOp A₀ ↔ ∀ ψ : 𝓓(Ω, ℂ), dsupport (A₀ ψ) ⊆ tsupport ψ := Iff.rfl

end SupportLocalTestOp

section TestOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- An operator `A₀ : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)` **maps test functions to smooth distributions** if
`(A₀ ψ).singularSupport = ∅` for every `ψ : 𝓓(O, ℂ)` (the distributional avatar of mapping
`C_c^∞(O) → C^∞(Ω)`, governed microlocally by `WF'_X(K) = ∅`). -/
@[expose] def MapsTestFunctionsToSmooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {O : Opens D} (A₀ : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ ψ : 𝓓(O, ℂ), (A₀ ψ).singularSupport = ∅

/-- Definitional expansion of `Distribution.MapsTestFunctionsToSmooth`. -/
theorem mapsTestFunctionsToSmooth_def {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {O : Opens D} (A₀ : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)) :
    MapsTestFunctionsToSmooth A₀ = ∀ ψ : 𝓓(O, ℂ), (A₀ ψ).singularSupport = ∅ := rfl

/-- Characterization of `Distribution.MapsTestFunctionsToSmooth`. -/
@[simp, grind =]
theorem mapsTestFunctionsToSmooth_iff {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {O : Opens D} {A₀ : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)} :
    MapsTestFunctionsToSmooth A₀ ↔ ∀ ψ : 𝓓(O, ℂ), (A₀ ψ).singularSupport = ∅ := Iff.rfl

/-- An operator `A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)` is **disjoint-support smoothing on test functions**
(test-function off-diagonal smoothness) if `(A₀ ψ).singularSupport ⊆ tsupport ψ` for all
`ψ : 𝓓(Ω, ℂ)`, i.e., `A₀ ψ` is `C^∞` on `Ω \ tsupport ψ`. -/
@[expose] def IsDisjointSmoothTestOp (A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ ψ : 𝓓(Ω, ℂ), (A₀ ψ).singularSupport ⊆ tsupport ψ

/-- Definitional expansion of `Distribution.IsDisjointSmoothTestOp`. -/
theorem isDisjointSmoothTestOp_def (A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)) :
    IsDisjointSmoothTestOp A₀ = ∀ ψ : 𝓓(Ω, ℂ), (A₀ ψ).singularSupport ⊆ tsupport ψ := rfl

/-- Characterization of `Distribution.IsDisjointSmoothTestOp`. -/
@[simp, grind =]
theorem isDisjointSmoothTestOp_iff {A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)} :
    IsDisjointSmoothTestOp A₀ ↔ ∀ ψ : 𝓓(Ω, ℂ), (A₀ ψ).singularSupport ⊆ tsupport ψ := Iff.rfl

/-- Every operator mapping test functions to smooth distributions is disjoint-support smoothing. -/
theorem MapsTestFunctionsToSmooth.isDisjointSmoothTestOp {A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : MapsTestFunctionsToSmooth A₀) : IsDisjointSmoothTestOp A₀ := fun ψ ↦ by
  rw [hA ψ]
  exact empty_subset _

/-- Every support-local operator on test functions is disjoint-support smoothing
(`singularSupport ⊆ dsupport ⊆ tsupport`). -/
theorem IsSupportLocalTestOp.isDisjointSmoothTestOp {A₀ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsSupportLocalTestOp A₀) : IsDisjointSmoothTestOp A₀ := fun ψ ↦
  (singularSupport_subset_dsupport (A₀ ψ)).trans (hA ψ)

/-- Restricting any pseudolocal distribution operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` along the regular
embedding `ψ ↦ ofFun Ω ψ volume ⊤` maps all test functions to smooth distributions (and hence is
disjoint-support smoothing). -/
theorem IsPseudolocalOp.mapsTestFunctionsToSmooth {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsPseudolocalOp A) :
    MapsTestFunctionsToSmooth (fun ψ : 𝓓(Ω, ℂ) ↦ A (ofFun Ω ψ volume ⊤)) := fun ψ ↦
  subset_empty_iff.1 <|
    (hA (ofFun Ω ψ volume ⊤)).trans (singularSupport_ofFun_eq_empty ψ.contDiff.contDiffOn).subset

/-- Restricting any local distribution operator `A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)` along
`ψ ↦ ofFun Ω ψ volume ⊤` yields a support-local test-function operator. -/
theorem IsLocalOp.isSupportLocalTestOp {A : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)}
    (hA : IsLocalOp A) :
    IsSupportLocalTestOp (fun ψ : 𝓓(Ω, ℂ) ↦ A (ofFun Ω ψ volume ⊤)) := fun ψ ↦ by
  refine (hA (ofFun Ω ψ volume ⊤)).trans ?_
  have hvan : IsVanishingOn (ofFun Ω ψ volume ⊤) (tsupport ψ)ᶜ := fun φ hφ ↦ by
    rw [ofFun_apply (ψ.continuous.locallyIntegrable.locallyIntegrableOn Ω)]
    have hzero : (fun x : E ↦ φ x • ψ x) = 0 := funext fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · simp [image_eq_zero_of_notMem_tsupport (hφ hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hzero]
    simp
  intro x hx
  by_contra hxnot
  exact ((isVanishingOn_iff_disjoint_dsupport (ofFun Ω ψ volume ⊤)
    (isClosed_tsupport ψ).isOpen_compl).1 hvan).le_bot ⟨hxnot, hx⟩

end TestOperators

/-! #### Schwartz-Kernel Pseudolocality & Microlocality (`𝓓'(W, ℂ)` on `WithLp 2 (E × E)`) -/

section KernelPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {W : Opens (WithLp 2 (E × E))}

/-- A Schwartz kernel `K : 𝓓'(W, ℂ)` on `W : Opens (WithLp 2 (E × E))` is a **pseudolocal kernel**
(off-diagonally smooth) if `K.singularSupport ⊆ diagSubmodule E`, i.e., `K` is `C^∞` outside the
diagonal `{p | p.fst = p.snd}` (Hörmander I, §8.2; III, §18.1). -/
@[expose] def IsPseudolocalKernel (K : 𝓓'(W, ℂ)) : Prop :=
  K.singularSupport ⊆ (diagSubmodule E : Set (WithLp 2 (E × E)))

/-- Definitional expansion of `Distribution.IsPseudolocalKernel`. -/
theorem isPseudolocalKernel_def (K : 𝓓'(W, ℂ)) :
    K.IsPseudolocalKernel = (K.singularSupport ⊆ (diagSubmodule E : Set (WithLp 2 (E × E)))) := rfl

/-- Characterization of `Distribution.IsPseudolocalKernel`. -/
@[simp, grind =]
theorem isPseudolocalKernel_iff {K : 𝓓'(W, ℂ)} :
    K.IsPseudolocalKernel ↔
      ∀ p ∈ K.singularSupport, p.fst = p.snd := by
  simp [IsPseudolocalKernel, subset_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A Schwartz kernel `K : 𝓓'(W, ℂ)` on `W : Opens (WithLp 2 (E × E))` is a **microlocal kernel**
if its twisted wave front relation `WF'(K)` is contained in the cotangent diagonal
`{((x, ξ), (y, η)) | (x, ξ) = (y, η)}` (Hörmander III, §18.1, p. 69). -/
@[expose] def IsMicrolocalKernel (K : 𝓓'(W, ℂ)) : Prop :=
  K.twistedWaveFrontRelation ⊆ {q | q.1 = q.2}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional expansion of `Distribution.IsMicrolocalKernel`. -/
theorem isMicrolocalKernel_def (K : 𝓓'(W, ℂ)) :
    K.IsMicrolocalKernel = (K.twistedWaveFrontRelation ⊆ {q | q.1 = q.2}) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Characterization of `Distribution.IsMicrolocalKernel`. -/
@[simp, grind =]
theorem isMicrolocalKernel_iff {K : 𝓓'(W, ℂ)} :
    K.IsMicrolocalKernel ↔
      ∀ ⦃x ξ y η : E⦄, ((x, ξ), (y, η)) ∈ K.twistedWaveFrontRelation → x = y ∧ ξ = η := by
  constructor
  · intro hK x ξ y η hmem
    have hdiag : (x, ξ) = (y, η) := hK hmem
    exact Prod.mk.inj hdiag
  · rintro hK ⟨⟨x, ξ⟩, ⟨y, η⟩⟩ hmem
    obtain ⟨hx, hξ⟩ := hK hmem
    exact Prod.ext hx hξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Every microlocal Schwartz kernel has empty target boundary wave front projection**
`WF'_X(K) = ∅`. -/
theorem IsMicrolocalKernel.leftWaveFrontProjection_eq_empty {K : 𝓓'(W, ℂ)}
    (hK : K.IsMicrolocalKernel) :
    K.leftWaveFrontProjection = ∅ := by
  ext ⟨x, ξ⟩
  simp only [mem_leftWaveFrontProjection_iff, mem_empty_iff_false, iff_false, not_exists]
  intro y hy
  obtain ⟨-, hξ0⟩ := isMicrolocalKernel_iff.1 hK hy
  subst hξ0
  exact (mem_waveFrontSet_iff.1 hy).2.1
    ((WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Every microlocal Schwartz kernel has empty source boundary wave front projection**
`WF'_Y(K) = ∅` (so the pairing condition `WF(u) ∩ WF'_Y(K) = ∅` holds for every distribution
`u`). -/
theorem IsMicrolocalKernel.rightWaveFrontProjection_eq_empty {K : 𝓓'(W, ℂ)}
    (hK : K.IsMicrolocalKernel) :
    K.rightWaveFrontProjection = ∅ := by
  ext ⟨y, η⟩
  simp only [mem_rightWaveFrontProjection_iff, mem_empty_iff_false, iff_false, not_exists]
  intro x hx
  obtain ⟨-, hη0⟩ := isMicrolocalKernel_iff.1 hK hx
  subst hη0
  exact (mem_waveFrontSet_iff.1 hx).2.1
    ((WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Relational composition bound for microlocal kernels**: for any subset `S : Set (E × E)`, the
relational image of `S` under `K.twistedWaveFrontRelation` is contained in `S`. Combined with
`leftWaveFrontProjection_eq_empty`, this collapses Hörmander's general bound
`WF'(K) ∘ WF(u) ∪ WF'_X(K)` directly to `WF(u)`. -/
theorem IsMicrolocalKernel.relComp_subset {K : 𝓓'(W, ℂ)} (hK : K.IsMicrolocalKernel)
    (S : Set (E × E)) :
    {p : E × E | ∃ q ∈ S, (p, q) ∈ K.twistedWaveFrontRelation} ⊆ S := by
  rintro ⟨x, ξ⟩ ⟨⟨y, η⟩, hS, hrel⟩
  obtain ⟨rfl, rfl⟩ := isMicrolocalKernel_iff.1 hK hrel
  exact hS

/-- **Every microlocal Schwartz kernel is a pseudolocal (off-diagonally smooth) kernel**
(`WF'(K) ⊆ Δ_{T^* E} ⇒ singsupp(K) ⊆ Δ_E`), proved via Hörmander's wavefront projection theorem on
`WithLp 2 (E × E)`. -/
theorem IsMicrolocalKernel.isPseudolocalKernel {K : 𝓓'(W, ℂ)} (hK : K.IsMicrolocalKernel) :
    K.IsPseudolocalKernel := by
  rw [isPseudolocalKernel_iff]
  intro p hp
  rw [← fst_image_waveFrontSet K] at hp
  obtain ⟨⟨q, ζ⟩, hwf, rfl⟩ := hp
  have htw : ((q.fst, ζ.fst), (q.snd, -ζ.snd)) ∈ K.twistedWaveFrontRelation := by
    rw [mem_twistedWaveFrontRelation_iff]
    have hq : WithLp.toLp 2 (q.fst, q.snd) = q := (WithLp.ext_iff 2).2 (Prod.ext rfl rfl)
    have hζ : WithLp.toLp 2 (ζ.fst, - -ζ.snd) = ζ :=
      (WithLp.ext_iff 2).2 (Prod.ext rfl (neg_neg ζ.snd))
    rwa [hq, hζ]
  exact (isMicrolocalKernel_iff.1 hK htw).1

/-! #### Algebraic Closure of Pseudolocal and Microlocal Kernels -/

/-- The zero Schwartz kernel is pseudolocal. -/
theorem isPseudolocalKernel_zero : (0 : 𝓓'(W, ℂ)).IsPseudolocalKernel := by
  simp [IsPseudolocalKernel]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The zero Schwartz kernel is microlocal. -/
theorem isMicrolocalKernel_zero : (0 : 𝓓'(W, ℂ)).IsMicrolocalKernel := by
  simp [IsMicrolocalKernel]

/-- Pseudolocal Schwartz kernels are closed under negation. -/
theorem IsPseudolocalKernel.neg {K : 𝓓'(W, ℂ)} (hK : K.IsPseudolocalKernel) :
    (-K).IsPseudolocalKernel := by
  simpa [IsPseudolocalKernel] using hK

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal Schwartz kernels are closed under negation. -/
theorem IsMicrolocalKernel.neg {K : 𝓓'(W, ℂ)} (hK : K.IsMicrolocalKernel) :
    (-K).IsMicrolocalKernel := by
  simpa [IsMicrolocalKernel] using hK

/-- Pseudolocal Schwartz kernels are closed under scalar multiplication. -/
theorem IsPseudolocalKernel.smul {K : 𝓓'(W, ℂ)}
    (hK : K.IsPseudolocalKernel) (c : ℂ) : (c • K).IsPseudolocalKernel :=
  (singularSupport_smul_subset c K).trans hK

omit [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal Schwartz kernels are closed under scalar multiplication. -/
theorem IsMicrolocalKernel.smul {K : 𝓓'(W, ℂ)}
    (hK : K.IsMicrolocalKernel) (c : ℂ) : (c • K).IsMicrolocalKernel := by
  by_cases hc : c = 0
  · subst hc; simp
  · rwa [IsMicrolocalKernel, twistedWaveFrontRelation_smul_of_ne_zero K hc]

/-- Pseudolocal Schwartz kernels are closed under addition. -/
theorem IsPseudolocalKernel.add {K₁ K₂ : 𝓓'(W, ℂ)}
    (h₁ : K₁.IsPseudolocalKernel) (h₂ : K₂.IsPseudolocalKernel) :
    (K₁ + K₂).IsPseudolocalKernel :=
  (singularSupport_add_subset K₁ K₂).trans (union_subset h₁ h₂)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Microlocal Schwartz kernels are closed under addition. -/
theorem IsMicrolocalKernel.add {K₁ K₂ : 𝓓'(W, ℂ)}
    (h₁ : K₁.IsMicrolocalKernel) (h₂ : K₂.IsMicrolocalKernel) :
    (K₁ + K₂).IsMicrolocalKernel :=
  (twistedWaveFrontRelation_add_subset K₁ K₂).trans (union_subset h₁ h₂)

/-! #### Benchmark Instantiations: Diagonal Identity Kernel and Smooth Integral Kernels -/

/-- **The diagonal identity kernel `identityKernel W` is a microlocal Schwartz kernel**: its
twisted wave front relation is the exact punctured diagonal of `T^* Ω`. -/
theorem isMicrolocalKernel_identityKernel
    (hW : ∀ p : WithLp 2 (E × E), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ Ω) :
    (identityKernel W).IsMicrolocalKernel := by
  rw [IsMicrolocalKernel, twistedWaveFrontRelation_identityKernel hW]
  exact fun _ h ↦ h.1

/-- **The diagonal identity kernel `identityKernel W` is a pseudolocal Schwartz kernel**. -/
theorem isPseudolocalKernel_identityKernel
    (hW : ∀ p : WithLp 2 (E × E), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ Ω) :
    (identityKernel W).IsPseudolocalKernel :=
  (isMicrolocalKernel_identityKernel hW).isPseudolocalKernel

/-- The canonical inclusion `ψ ↦ ofFun Ω ψ volume ⊤` represented by `identityKernel W` maps test
functions to smooth distributions. -/
theorem mapsTestFunctionsToSmooth_ofFun :
    MapsTestFunctionsToSmooth (fun ψ : 𝓓(Ω, ℂ) ↦ ofFun Ω ψ volume ⊤) :=
  isPseudolocalOp_id.mapsTestFunctionsToSmooth

/-- Every smooth integral kernel `ofFun W k volume ⊤` (`hk : ContDiffOn ℝ ∞ k W`) is a microlocal
Schwartz kernel (with empty twisted wave front relation). -/
theorem isMicrolocalKernel_ofFun_smooth {k : WithLp 2 (E × E) → ℂ} (hk : ContDiffOn ℝ ∞ k W) :
    (ofFun W k volume ⊤).IsMicrolocalKernel := by
  rw [IsMicrolocalKernel, twistedWaveFrontRelation_ofFun_eq_empty hk]
  exact empty_subset _

/-- Every smooth integral kernel `ofFun W k volume ⊤` (`hk : ContDiffOn ℝ ∞ k W`) is a pseudolocal
Schwartz kernel. -/
theorem isPseudolocalKernel_ofFun_smooth {k : WithLp 2 (E × E) → ℂ} (hk : ContDiffOn ℝ ∞ k W) :
    (ofFun W k volume ⊤).IsPseudolocalKernel :=
  (isMicrolocalKernel_ofFun_smooth hk).isPseudolocalKernel

/-- Every smooth integral operator `smoothIntegralOp Ω k` (`hk : ContDiffOn ℝ ∞ k W'`) maps test
functions to smooth distributions. -/
theorem mapsTestFunctionsToSmooth_smoothIntegralOp
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] {O : Opens D}
    {W' : Opens (WithLp 2 (E × D))}
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W' ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    {k : WithLp 2 (E × D) → ℂ} (hk : ContDiffOn ℝ ∞ k W') :
    MapsTestFunctionsToSmooth (smoothIntegralOp (O := O) Ω k) := fun ψ ↦
  singularSupport_ofFun_eq_empty (contDiffOn_integral_smoothKernel hW hk ψ)

end KernelPredicates

end KernelAndTestPredicates

/-! ### 3. Strict Separation and Sharpness Counterexamples -/

section Counterexamples

/-! #### 3a. Smoothing (Hence Microlocal & Pseudolocal) Operator That Is Not Local -/

section NonlocalSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- The rank-one smoothing operator `T ↦ (T.complexPairing φ₀) • ofFun Ω 1 volume ⊤` on
`𝓓'(Ω, ℂ)` associated with a test function `φ₀ : 𝓓(Ω, ℂ)`. -/
@[expose] def rankOneSmoothingOp (φ₀ : 𝓓(Ω, ℂ)) (T : 𝓓'(Ω, ℂ)) : 𝓓'(Ω, ℂ) :=
  T.complexPairing φ₀ • ofFun Ω (1 : E → ℂ) volume ⊤

/-- `rankOneSmoothingOp φ₀` is a smoothing operator (hence microlocal and pseudolocal). -/
theorem isSmoothingOp_rankOneSmoothingOp (φ₀ : 𝓓(Ω, ℂ)) :
    IsSmoothingOp (rankOneSmoothingOp φ₀) := fun T ↦
  subset_empty_iff.1 <|
    (singularSupport_smul_subset (T.complexPairing φ₀) _).trans
      (singularSupport_ofFun_eq_empty contDiffOn_const).subset

/-- `rankOneSmoothingOp φ₀` is microlocal. -/
theorem isMicrolocalOp_rankOneSmoothingOp (φ₀ : 𝓓(Ω, ℂ)) :
    IsMicrolocalOp (rankOneSmoothingOp φ₀) :=
  (isSmoothingOp_rankOneSmoothingOp φ₀).isMicrolocalOp

/-- `rankOneSmoothingOp φ₀` is pseudolocal. -/
theorem isPseudolocalOp_rankOneSmoothingOp (φ₀ : 𝓓(Ω, ℂ)) :
    IsPseudolocalOp (rankOneSmoothingOp φ₀) :=
  (isSmoothingOp_rankOneSmoothingOp φ₀).isPseudolocalOp

/-- **Smoothing and microlocality do not imply locality**: if `x₁ ∈ Ω`, `x₁ ≠ x₀`, and
`φ₀ x₀ ≠ 0`, then `rankOneSmoothingOp φ₀` is **not** a local operator (`¬ IsLocalOp`), because it
spreads the point mass `δ_{x₀}` across `x₁`. -/
theorem not_isLocalOp_rankOneSmoothingOp {φ₀ : 𝓓(Ω, ℂ)} {x₀ x₁ : E}
    (hx₁ : x₁ ∈ Ω) (hne : x₁ ≠ x₀) (hφ₀ : φ₀ x₀ ≠ 0) :
    ¬ IsLocalOp (rankOneSmoothingOp φ₀) := by
  intro hloc
  let δ₀ : 𝓓'(Ω, ℂ) := mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))
  have hpair : δ₀.complexPairing φ₀ = φ₀ x₀ :=
    complexPairing_mapCLM_ofRealCLM_delta x₀ φ₀
  have hsupp_δ : dsupport δ₀ ⊆ {x₀} :=
    dsupport_apply_apply_subset ofRealCLM.toLinearMap.toAddMonoidHom
  have hx₁_mem : x₁ ∈ dsupport (rankOneSmoothingOp φ₀ δ₀) := by
    by_contra hx₁_not
    let U : Set E := (dsupport (rankOneSmoothingOp φ₀ δ₀))ᶜ
    have hU_open : IsOpen U := isClosed_dsupport.isOpen_compl
    have hvan : IsVanishingOn (rankOneSmoothingOp φ₀ δ₀) U :=
      isVanishingOn_compl_dsupport (rankOneSmoothingOp φ₀ δ₀)
    obtain ⟨ψ, hψ_smooth, hψ_range, hψ1, hψ_cpt, hψ_supp⟩ :=
      (isCompact_singleton (x := x₁)).exists_contDiff_cutoff
        (hU_open.inter Ω.isOpen) (singleton_subset_iff.2 ⟨hx₁_not, hx₁⟩)
    have hψ_nonneg : 0 ≤ ψ := fun y ↦ (hψ_range (mem_range_self y)).1
    let ψT : 𝓓(Ω, ℝ) := ⟨ψ, hψ_smooth, hψ_cpt, hψ_supp.trans inter_subset_right⟩
    have h0 : rankOneSmoothingOp φ₀ δ₀ ψT = 0 := hvan ψT (hψ_supp.trans inter_subset_left)
    have hloc1 : LocallyIntegrableOn (1 : E → ℂ) Ω volume :=
      continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet
    have hval : rankOneSmoothingOp φ₀ δ₀ ψT = φ₀ x₀ * (∫ y : E, ψ y : ℝ) := by
      rw [rankOneSmoothingOp, hpair]
      change φ₀ x₀ * ofFun Ω (1 : E → ℂ) volume ⊤ ψT = _
      rw [ofFun_apply hloc1]
      congr 1
      simp only [Pi.one_apply, Complex.real_smul, mul_one]
      exact ofRealCLM.integral_comp_comm
        (hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_cpt)
    have hint_pos : 0 < ∫ y : E, ψ y := by
      refine (integral_pos_iff_support_of_nonneg hψ_nonneg
        (hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_cpt)).2 ?_
      exact (isOpen_interior.measure_pos volume ⟨x₁, hψ1 rfl⟩).trans_le
        (measure_mono fun y hy ↦ by
          have hy1 : ψ y = 1 := interior_subset hy
          simp [mem_support, hy1])
    have hmul0 : φ₀ x₀ * ((∫ y : E, ψ y : ℝ) : ℂ) = 0 := hval.symm.trans h0
    rcases mul_eq_zero.1 hmul0 with hφ0 | hint0
    · exact hφ₀ hφ0
    · exact hint_pos.ne' (Complex.ofReal_eq_zero.1 hint0)
  exact hne (mem_singleton_iff.1 (hsupp_δ (hloc δ₀ hx₁_mem)))

end NonlocalSmoothing

/-! #### 3b. Local, Microlocal, and Microhypoelliptic Operator That Is Not Smoothing -/

section NonSmoothingIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- On any nonempty open subset `Ω` of a nontrivial space `E`, the identity operator on
`𝓓'(Ω, ℂ)` is **not** smoothing (`¬ IsSmoothingOp id`). -/
theorem not_isSmoothingOp_id [Nontrivial E] {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ¬ IsSmoothingOp (id : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ)) := by
  intro hsm
  have h := hsm (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ)))
  simp [singularSupport_delta hx₀] at h

end NonSmoothingIdentity

/-! #### 3c. Local, Microlocal, and Pseudolocal Differential Operator That Is Not Hypoelliptic -/

section NonHypoellipticDeriv

/-- On `EuclideanSpace ℝ (Fin 2)`, the first-order directional derivative along `e₀ = (1, 0)` is
local, microlocal, and pseudolocal, yet **not** microhypoelliptic. -/
theorem not_isMicrohypoellipticOp_lineDeriv_e0 :
    ¬ IsMicrohypoellipticOp
      (fun T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) ↦
        ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} T) := by
  intro hmicro
  let T_V : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) :=
    ofFun ⊤ (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (volume.map ((↑) : (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) →
        EuclideanSpace ℝ (Fin 2))) ⊤
  have hmem : ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 (1 : ℝ)) ∈
      (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} T_V).waveFrontSet :=
    hmicro T_V waveFrontSet_surface_e0_nonempty
  rw [lineDeriv_e0_surface_eq_zero, waveFrontSet_zero] at hmem
  exact notMem_empty _ hmem

/-- On `EuclideanSpace ℝ (Fin 2)`, the first-order directional derivative along `e₀ = (1, 0)` is
**not** hypoelliptic (`¬ IsHypoellipticOp`). -/
theorem not_isHypoellipticOp_lineDeriv_e0 :
    ¬ IsHypoellipticOp
      (fun T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) ↦
        ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} T) := by
  intro hhypo
  let T_V : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) :=
    ofFun ⊤ (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (volume.map ((↑) : (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) →
        EuclideanSpace ℝ (Fin 2))) ⊤
  have h0_wf : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Prod.fst '' T_V.waveFrontSet :=
    ⟨(0, EuclideanSpace.single 1 (1 : ℝ)), waveFrontSet_surface_e0_nonempty, rfl⟩
  rw [fst_image_waveFrontSet] at h0_wf
  have hmem := hhypo T_V h0_wf
  dsimp only at hmem
  rw [lineDeriv_e0_surface_eq_zero, singularSupport_zero] at hmem
  exact notMem_empty _ hmem

end NonHypoellipticDeriv

/-! #### 3d. Point-Mass Schwartz Kernels: Pseudolocal Kernel ⇏ Microlocal Kernel -/

section PointMassKernels

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  {Ω : Opens E} {O : Opens D} {W : Opens (WithLp 2 (E × D))}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The point mass `mapCLM ofRealCLM (delta (toLp 2 (x₀, y₀)) : 𝓓'(W, ℝ))` at `(x₀, y₀)` is the
Schwartz kernel of the evaluation-impulse operator
`ψ ↦ ψ y₀ • mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))`. -/
theorem isSchwartzKernel_delta_prodLp
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) (x₀ : E) (y₀ : D) :
    (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, y₀)) : 𝓓'(W, ℝ))).IsSchwartzKernel hW
      (fun ψ ↦ ψ y₀ • mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) := by
  intro φ ψ
  rw [complexPairing_smul, complexPairing_mapCLM_ofRealCLM_delta x₀ φ,
    complexPairing_mapCLM_ofRealCLM_delta (WithLp.toLp 2 (x₀, y₀)),
    TestFunction.prodLpMul_apply, WithLp.toLp_fst, WithLp.toLp_snd, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D] in
/-- Exact twisted wave front relation of a point-mass Schwartz kernel at `(x₀, y₀) ∈ W`:
`WF'(δ_{(x₀, y₀)}) = {((x₀, ξ), (y₀, η)) | ξ ≠ 0 ∨ η ≠ 0}`. -/
theorem mem_twistedWaveFrontRelation_delta_iff
    {x₀ : E} {y₀ : D} (hp₀ : WithLp.toLp 2 (x₀, y₀) ∈ W) {x ξ : E} {y η : D} :
    ((x, ξ), (y, η)) ∈
      (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, y₀)) : 𝓓'(W, ℝ))).twistedWaveFrontRelation ↔
      x = x₀ ∧ y = y₀ ∧ (ξ ≠ 0 ∨ η ≠ 0) := by
  rw [mem_twistedWaveFrontRelation_iff, waveFrontSet_delta hp₀, mem_prod, mem_singleton_iff,
    mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hζ⟩
    have hx : x = x₀ := congrArg WithLp.fst hp
    have hy : y = y₀ := congrArg WithLp.snd hp
    refine ⟨hx, hy, ?_⟩
    by_contra h0
    rw [not_or, not_ne_iff, not_ne_iff] at h0
    exact hζ ((WithLp.ext_iff 2).2 (Prod.ext (by simp [h0.1]) (by simp [h0.2])))
  · rintro ⟨rfl, rfl, hne⟩
    refine ⟨rfl, fun h0 ↦ ?_⟩
    rcases hne with hξ | hη
    · exact hξ (congrArg WithLp.fst h0)
    · exact hη (neg_eq_zero.1 (congrArg WithLp.snd h0))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D] in
/-- Exact target endpoint projection `WF'_X(δ_{(x₀, y₀)}) = {x₀} ×ˢ {0}ᶜ` for `(x₀, y₀) ∈ W`. -/
theorem leftWaveFrontProjection_delta
    {x₀ : E} {y₀ : D} (hp₀ : WithLp.toLp 2 (x₀, y₀) ∈ W) :
    (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, y₀)) : 𝓓'(W, ℝ))).leftWaveFrontProjection =
      ({x₀} : Set E) ×ˢ ({0}ᶜ : Set E) := by
  ext ⟨x, ξ⟩
  simp only [mem_leftWaveFrontProjection_iff, mem_twistedWaveFrontRelation_delta_iff hp₀,
    ne_self_iff_false, or_false, mem_prod, mem_singleton_iff, mem_compl_iff]
  exact ⟨fun ⟨_, hx, _, hξ⟩ ↦ ⟨hx, hξ⟩, fun ⟨hx, hξ⟩ ↦ ⟨y₀, hx, rfl, hξ⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D] in
/-- Exact source endpoint projection `WF'_Y(δ_{(x₀, y₀)}) = {y₀} ×ˢ {0}ᶜ` for `(x₀, y₀) ∈ W`. -/
theorem rightWaveFrontProjection_delta
    {x₀ : E} {y₀ : D} (hp₀ : WithLp.toLp 2 (x₀, y₀) ∈ W) :
    (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, y₀)) : 𝓓'(W, ℝ))).rightWaveFrontProjection =
      ({y₀} : Set D) ×ˢ ({0}ᶜ : Set D) := by
  ext ⟨y, η⟩
  simp only [mem_rightWaveFrontProjection_iff, mem_twistedWaveFrontRelation_delta_iff hp₀,
    ne_self_iff_false, false_or, mem_prod, mem_singleton_iff, mem_compl_iff]
  exact ⟨fun ⟨_, _, hy, hη⟩ ↦ ⟨hy, hη⟩, fun ⟨hy, hη⟩ ↦ ⟨x₀, rfl, hy, hη⟩⟩

end PointMassKernels

section DiagonalVsOffDiagonalWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {W : Opens (WithLp 2 (E × E))}

/-- **Diagonal point-mass Schwartz kernel is a pseudolocal kernel**: for `toLp 2 (x₀, x₀) ∈ W`,
`singsupp(δ_{(x₀, x₀)}) ⊆ diagSubmodule E`. -/
theorem isPseudolocalKernel_delta_diag {x₀ : E} (hp₀ : WithLp.toLp 2 (x₀, x₀) ∈ W) :
    (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, x₀)) : 𝓓'(W, ℝ))).IsPseudolocalKernel := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial (WithLp 2 (E × E)) := by
      obtain ⟨a, b, hab⟩ := hnt
      refine ⟨WithLp.toLp 2 (a, a), WithLp.toLp 2 (b, b), fun h ↦ hab (congrArg WithLp.fst h)⟩
    rw [IsPseudolocalKernel, singularSupport_delta hp₀, singleton_subset_iff]
    simp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton (WithLp 2 (E × E)) :=
      ⟨fun p q ↦ (WithLp.ext_iff 2).2 (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    rw [IsPseudolocalKernel,
      singularSupport_eq_empty_of_subsingleton
        (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, x₀)) : 𝓓'(W, ℝ)))]
    exact empty_subset _

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Pseudolocal Schwartz kernel does not imply microlocal Schwartz kernel**: on any nontrivial
space `E`, the diagonal point-mass kernel `δ_{(x₀, x₀)}` (`toLp 2 (x₀, x₀) ∈ W`) is **not** a
microlocal kernel (`¬ IsMicrolocalKernel`), because `((x₀, ξ), (x₀, 0)) ∈ WF'(δ_{(x₀, x₀)})` for
every `ξ ≠ 0` (equivalently `WF'_X(δ_{(x₀, x₀)}) = {x₀} ×ˢ {0}ᶜ ≠ ∅`). -/
theorem not_isMicrolocalKernel_delta_diag [Nontrivial E] {x₀ : E}
    (hp₀ : WithLp.toLp 2 (x₀, x₀) ∈ W) :
    ¬ (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, x₀)) : 𝓓'(W, ℝ))).IsMicrolocalKernel := by
  intro hmicro
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  have hmem : (x₀, ξ) ∈
      (mapCLM ofRealCLM
        (delta (WithLp.toLp 2 (x₀, x₀)) : 𝓓'(W, ℝ))).leftWaveFrontProjection := by
    rw [leftWaveFrontProjection_delta hp₀]
    exact ⟨rfl, hξ⟩
  rw [hmicro.leftWaveFrontProjection_eq_empty] at hmem
  exact notMem_empty _ hmem

/-- The test-function operator `ψ ↦ ψ x₀ • δ_{x₀}` associated with the diagonal point-mass kernel
`δ_{(x₀, x₀)}` satisfies `IsDisjointSmoothTestOp`. -/
theorem isDisjointSmoothTestOp_delta_diag (x₀ : E) :
    IsDisjointSmoothTestOp
      (fun ψ : 𝓓(Ω, ℂ) ↦ ψ x₀ • mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) := by
  intro ψ
  dsimp only
  by_cases hψ : ψ x₀ = 0
  · rw [hψ, zero_smul, singularSupport_zero]
    exact empty_subset _
  · refine (singularSupport_smul_subset (ψ x₀) _).trans ?_
    refine (singularSupport_subset_dsupport _).trans ?_
    refine (dsupport_apply_apply_subset ofRealCLM.toLinearMap.toAddMonoidHom).trans ?_
    rw [singleton_subset_iff]
    exact subset_tsupport ψ hψ

/-- Yet on a nontrivial space `E` with `x₀ ∈ Ω`, `ψ ↦ ψ x₀ • δ_{x₀}` does **not** map test
functions to smooth distributions (`¬ MapsTestFunctionsToSmooth`), witnessing why
`WF'_X(K) = ∅` (present for microlocal kernels, absent for `δ_{(x₀, x₀)}`) is essential. -/
theorem not_mapsTestFunctionsToSmooth_delta_diag [Nontrivial E] {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ¬ MapsTestFunctionsToSmooth
      (fun ψ : 𝓓(Ω, ℂ) ↦ ψ x₀ • mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) := by
  intro hsm
  obtain ⟨ψ, -, hψx₀⟩ := TestFunction.exists_tsupport_subset_apply_eq (Ω := Ω) (n := ⊤)
    (Ω.isOpen.mem_nhds hx₀) hx₀ (1 : ℂ)
  have h := hsm ψ
  dsimp only at h
  rw [hψx₀, one_smul, singularSupport_delta hx₀] at h
  exact (singleton_nonempty x₀).ne_empty h

/-- **An off-diagonal point-mass kernel `δ_{(x₀, y₀)}` (`x₀ ≠ y₀`) is not a pseudolocal kernel**
(`¬ IsPseudolocalKernel`), and hence not a microlocal kernel. -/
theorem not_isPseudolocalKernel_delta_offDiag {x₀ y₀ : E}
    (hp₀ : WithLp.toLp 2 (x₀, y₀) ∈ W) (hne : x₀ ≠ y₀) :
    ¬ (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, y₀)) : 𝓓'(W, ℝ))).IsPseudolocalKernel := by
  have : Nontrivial (WithLp 2 (E × E)) :=
    ⟨WithLp.toLp 2 (x₀, y₀), WithLp.toLp 2 (y₀, y₀), fun h ↦ hne (congrArg WithLp.fst h)⟩
  intro hpseudo
  have hmem : WithLp.toLp 2 (x₀, y₀) ∈
      (mapCLM ofRealCLM (delta (WithLp.toLp 2 (x₀, y₀)) : 𝓓'(W, ℝ))).singularSupport := by
    rw [singularSupport_delta hp₀]
    exact rfl
  exact hne (isPseudolocalKernel_iff.1 hpseudo _ hmem)

/-- Correspondingly, for `x₀, y₀ ∈ Ω` with `x₀ ≠ y₀`, the off-diagonal evaluation-impulse operator
`ψ ↦ ψ y₀ • δ_{x₀}` fails `IsDisjointSmoothTestOp`: a test function supported near `y₀` away from
`x₀` creates a singularity at `x₀ ∉ tsupport ψ`. -/
theorem not_isDisjointSmoothTestOp_delta_offDiag {x₀ y₀ : E}
    (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω) (hne : x₀ ≠ y₀) :
    ¬ IsDisjointSmoothTestOp
      (fun ψ : 𝓓(Ω, ℂ) ↦ ψ y₀ • mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) := by
  have : Nontrivial E := ⟨x₀, y₀, hne⟩
  intro hdisj
  have hopen : IsOpen ((Ω : Set E) \ {x₀}) := Ω.isOpen.sdiff isClosed_singleton
  obtain ⟨ψ, hψ_supp, hψy₀⟩ := TestFunction.exists_tsupport_subset_apply_eq (Ω := Ω) (n := ⊤)
    (hopen.mem_nhds ⟨hy₀, hne.symm⟩) hy₀ (1 : ℂ)
  have hsub := hdisj ψ
  dsimp only at hsub
  rw [hψy₀, one_smul, singularSupport_delta hx₀, singleton_subset_iff] at hsub
  exact (hψ_supp hsub).2 rfl

end DiagonalVsOffDiagonalWitnesses

end Counterexamples

end Distribution
