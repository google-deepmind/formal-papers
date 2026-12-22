module

public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import TauCeti.Analysis.Normed.Module.Dual.Spectrum

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Banach Dual Spectrum, Dense-Range Criteria, and Shift Witnesses

Dual characterizations of dense range and of the classical fine-spectrum partition for bounded
linear operators via the Banach transpose `ContinuousLinearMap.precomp` on `StrongDual`.

Unlike Hilbert-space adjoints (`ContinuousLinearMap.adjoint`), the Banach transpose
`precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E` is `𝕜`-linear without complex
conjugation, exists on arbitrary normed (or topological) spaces without an inner product, and
relates the spectrum and fine spectrum of `T` directly to those of `precomp 𝕜 T`:

- **Scalar shifts of the Banach transpose**: `precomp 𝕜 (T - μ • 1) = precomp 𝕜 T - μ • 1` and
  `precomp 𝕜 (μ • 1 - T) = μ • 1 - precomp 𝕜 T` (along with additive and scalar laws).
- **Goldberg's dense-range criterion**: for any bounded linear operator `T : E →L[𝕜] F` between
  seminormed spaces over `ℝ` or `ℂ` (no completeness required), `DenseRange T` holds if and only
  if `precomp 𝕜 T` is injective (`ker (precomp 𝕜 T) = ⊥`).
- **Dual characterization of residual and continuous spectra**: for a bounded operator
  `T : E →L[𝕜] E` on a normed space `E` over `ℝ` or `ℂ` (no completeness required),
  `residualSpectrum 𝕜 T = pointSpectrum 𝕜 (precomp 𝕜 T) \ pointSpectrum 𝕜 T` and
  `continuousSpectrum 𝕜 T = spectrum 𝕜 T \ (pointSpectrum 𝕜 T ∪ pointSpectrum 𝕜 (precomp 𝕜 T))`.
  When `E` is a Banach space (`[CompleteSpace E]`), `spectrum_precomp` further gives
  `pointSpectrum 𝕜 T ⊆ pointSpectrum 𝕜 (precomp 𝕜 T) ∪ residualSpectrum 𝕜 (precomp 𝕜 T)` and
  `continuousSpectrum 𝕜 (precomp 𝕜 T) ⊆ continuousSpectrum 𝕜 T`.
- **Non-Hilbert Banach shift witnesses**: on `C₀(ℕ, ℂ)` (which fails the parallelogram law),
  the unilateral right shift `c0RightShift` satisfies `0 ∉ pointSpectrum ℂ c0RightShift`,
  `0 ∈ pointSpectrum ℂ (precomp ℂ c0RightShift)`, `0 ∈ residualSpectrum ℂ c0RightShift`, and
  `0 ∉ continuousSpectrum ℂ c0RightShift`, whereas the left shift `c0LeftShift` satisfies
  `0 ∈ pointSpectrum ℂ c0LeftShift`, `0 ∉ residualSpectrum ℂ c0LeftShift`, and
  `0 ∈ residualSpectrum ℂ (precomp ℂ c0LeftShift)`.

## Main declarations

- **Shift & algebraic laws**: `ContinuousLinearMap.precomp_zero`,
  `ContinuousLinearMap.precomp_add`, `ContinuousLinearMap.precomp_neg`,
  `ContinuousLinearMap.precomp_sub`, `ContinuousLinearMap.precomp_smul`,
  `ContinuousLinearMap.precomp_sub_smul`, `ContinuousLinearMap.precomp_smul_sub`.
- **Dense-range criteria**: `ContinuousLinearMap.denseRange_iff_ker_precomp_eq_bot`,
  `ContinuousLinearMap.denseRange_iff_injective_precomp`,
  `ContinuousLinearMap.dense_range_iff_ker_precomp_eq_bot`,
  `ContinuousLinearMap.dense_range_iff_injective_precomp`,
  `ContinuousLinearMap.range_topologicalClosure_eq_top_iff_ker_precomp_eq_bot`,
  `ContinuousLinearMap.range_topologicalClosure_eq_top_iff_injective_precomp`,
  `ContinuousLinearMap.not_denseRange_sub_smul_iff_mem_pointSpectrum_precomp`,
  `ContinuousLinearMap.not_denseRange_iff_zero_mem_pointSpectrum_precomp`,
  `ContinuousLinearMap.not_denseRange_precomp_of_ker_ne_bot`.
- **Fine-spectrum dual criteria**:
  `ContinuousLinearMap.mem_residualSpectrum_iff_mem_pointSpectrum_precomp`,
  `ContinuousLinearMap.residualSpectrum_eq_pointSpectrum_precomp_sdiff`,
  `ContinuousLinearMap.pointSpectrum_precomp_subset_spectrum`,
  `ContinuousLinearMap.continuousSpectrum_eq_spectrum_diff_pointSpectrum_precomp`,
  `ContinuousLinearMap.mem_continuousSpectrum_iff_notMem_pointSpectrum`,
  `ContinuousLinearMap.pointSpectrum_subset_pointSpectrum_union_residualSpectrum_precomp`,
  `ContinuousLinearMap.continuousSpectrum_precomp_subset_continuousSpectrum`.
- **Non-Hilbert Banach witnesses**: `ContinuousLinearMap.c0RightShift`,
  `ContinuousLinearMap.c0LeftShift`,
  `ContinuousLinearMap.zero_notMem_pointSpectrum_c0RightShift`,
  `ContinuousLinearMap.zero_mem_pointSpectrum_precomp_c0RightShift`,
  `ContinuousLinearMap.zero_mem_residualSpectrum_c0RightShift`,
  `ContinuousLinearMap.zero_notMem_continuousSpectrum_c0RightShift`,
  `ContinuousLinearMap.zero_mem_pointSpectrum_c0LeftShift`,
  `ContinuousLinearMap.zero_notMem_residualSpectrum_c0LeftShift`,
  `ContinuousLinearMap.zero_mem_residualSpectrum_precomp_c0LeftShift`,
  `ContinuousLinearMap.c0_not_parallelogram`.

## References

* Arnab Patra, Jyoti Rani, Sanjay Kumar Mahto, *Spectral properties of the Rhaly operator on
  weighted null sequence spaces and associated operator ideals*, arXiv:2305.04624 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace ContinuousLinearMap

/-! ### Section 1: Algebraic and Shift Identities for the Banach Transpose -/

section PrecompAlgebra

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]

/-- The Banach transpose of the zero continuous linear map is zero. -/
theorem precomp_zero :
    (precomp 𝕜 (0 : E →L[𝕜] F) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) = 0 := by
  ext f x
  simp

/-- The Banach transpose respects addition of continuous linear maps. -/
theorem precomp_add [IsTopologicalAddGroup F] (S T : E →L[𝕜] F) :
    (precomp 𝕜 (S + T) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) =
      precomp 𝕜 S + precomp 𝕜 T := by
  ext f x
  simp

/-- The Banach transpose respects negation of continuous linear maps. -/
theorem precomp_neg [IsTopologicalAddGroup F] (T : E →L[𝕜] F) :
    (precomp 𝕜 (-T) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) = -precomp 𝕜 T := by
  ext f x
  simp

/-- The Banach transpose respects subtraction of continuous linear maps. -/
theorem precomp_sub [IsTopologicalAddGroup F] (S T : E →L[𝕜] F) :
    (precomp 𝕜 (S - T) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) =
      precomp 𝕜 S - precomp 𝕜 T := by
  ext f x
  simp

/-- The Banach transpose respects scalar multiplication of continuous linear maps. -/
theorem precomp_smul [ContinuousConstSMul 𝕜 F] (c : 𝕜) (T : E →L[𝕜] F) :
    (precomp 𝕜 (c • T) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) =
      c • precomp 𝕜 T := by
  ext f x
  simp

/-- The Banach transpose commutes with scalar shifts `T - μ • 1`. -/
theorem precomp_sub_smul [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    (T : E →L[𝕜] E) (μ : 𝕜) :
    (precomp 𝕜 (T - μ • (1 : E →L[𝕜] E)) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) =
      precomp 𝕜 T - μ • (1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  ext f x
  simp

/-- The Banach transpose commutes with scalar shifts `μ • 1 - T`. -/
theorem precomp_smul_sub [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    (T : E →L[𝕜] E) (μ : 𝕜) :
    (precomp 𝕜 (μ • (1 : E →L[𝕜] E) - T) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) =
      μ • (1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - precomp 𝕜 T := by
  ext f x
  simp

end PrecompAlgebra

/-! ### Section 2: Dense Range and Injectivity of the Banach Transpose -/

section DenseRange

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Goldberg's dense-range criterion (kernel form)**: a bounded linear operator between
seminormed spaces over `ℝ` or `ℂ` has dense range if and only if its Banach transpose has
trivial kernel. Neither domain nor codomain completeness is required. -/
theorem denseRange_iff_ker_precomp_eq_bot (T : E →L[𝕜] F) :
    DenseRange T ↔ (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker = ⊥ := by
  constructor
  · intro hT
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker, coe_coe] at hf
    refine DFunLike.coe_injective <|
      hT.equalizer f.continuous continuous_zero (funext fun x ↦ ?_)
    simpa [precomp_apply] using DFunLike.congr_fun hf x
  · intro hker
    by_contra hnd
    have hnd' : ¬ ∀ v : F, v ∈ closure (Set.range T) := fun h ↦
      hnd (dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr h))
    push Not at hnd'
    obtain ⟨v, hv⟩ := hnd'
    let W : Submodule 𝕜 F := T.range.topologicalClosure
    have hvW : v ∉ (W : Set F) := by
      simpa [W, Submodule.topologicalClosure_coe, LinearMap.coe_range] using hv
    have : IsClosed (W : Set F) := T.range.isClosed_topologicalClosure
    have hnorm : ‖W.mkQL v‖ ≠ 0 := by
      rw [Submodule.mkQL_apply]
      exact mt (QuotientAddGroup.norm_mk_eq_zero (S := W.toAddSubgroup)).mp hvW
    obtain ⟨φ, -, hφv⟩ := exists_dual_vector 𝕜 (W.mkQL v) hnorm
    let f : StrongDual 𝕜 F := φ.comp W.mkQL
    have hf_ker : f ∈ (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker := by
      rw [LinearMap.mem_ker, coe_coe]
      ext x
      have hxW : T x ∈ W := T.range.le_topologicalClosure ⟨x, rfl⟩
      have hq : W.mkQL (T x) = 0 := by
        simpa [Submodule.mkQL_apply] using (Submodule.Quotient.mk_eq_zero W).mpr hxW
      simp [f, hq]
    have hf0 : f = 0 := (Submodule.mem_bot 𝕜).mp (hker ▸ hf_ker)
    have hfv0 : f v = 0 := by simp [hf0]
    have hfv : f v = (‖W.mkQL v‖ : 𝕜) := by simpa [f] using hφv
    rw [hfv, RCLike.ofReal_eq_zero] at hfv0
    exact hnorm hfv0

/-- **Goldberg's dense-range criterion (injectivity form)**: a bounded linear operator between
seminormed spaces over `ℝ` or `ℂ` has dense range if and only if its Banach transpose is
injective. -/
theorem denseRange_iff_injective_precomp (T : E →L[𝕜] F) :
    DenseRange T ↔
      Function.Injective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  (denseRange_iff_ker_precomp_eq_bot T).trans LinearMap.ker_eq_bot

/-- Density of `T.range` is equivalent to triviality of `ker (precomp 𝕜 T)`. -/
theorem dense_range_iff_ker_precomp_eq_bot (T : E →L[𝕜] F) :
    Dense (T.range : Set F) ↔
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker = ⊥ :=
  denseRange_iff_ker_precomp_eq_bot T

/-- Density of `T.range` is equivalent to injectivity of `precomp 𝕜 T`. -/
theorem dense_range_iff_injective_precomp (T : E →L[𝕜] F) :
    Dense (T.range : Set F) ↔
      Function.Injective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  denseRange_iff_injective_precomp T

/-- Topological closure of `T.range` equals `⊤` if and only if `ker (precomp 𝕜 T) = ⊥`. -/
theorem range_topologicalClosure_eq_top_iff_ker_precomp_eq_bot (T : E →L[𝕜] F) :
    T.range.topologicalClosure = ⊤ ↔
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker = ⊥ :=
  (Submodule.dense_iff_topologicalClosure_eq_top (s := T.range)).symm.trans
    (dense_range_iff_ker_precomp_eq_bot T)

/-- Topological closure of `T.range` equals `⊤` if and only if `precomp 𝕜 T` is injective. -/
theorem range_topologicalClosure_eq_top_iff_injective_precomp (T : E →L[𝕜] F) :
    T.range.topologicalClosure = ⊤ ↔
      Function.Injective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  (Submodule.dense_iff_topologicalClosure_eq_top (s := T.range)).symm.trans
    (dense_range_iff_injective_precomp T)

end DenseRange

section DualDensity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `T : E →L[𝕜] F` has nontrivial kernel, then the range of its Banach transpose
`precomp 𝕜 T` is not norm-dense in `StrongDual 𝕜 E`. -/
theorem not_denseRange_precomp_of_ker_ne_bot {T : E →L[𝕜] F} (hker : T.ker ≠ ⊥) :
    ¬ DenseRange (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) := by
  rw [Submodule.ne_bot_iff] at hker
  obtain ⟨x, hx, hx0⟩ := hker
  have hxT : T x = 0 := LinearMap.mem_ker.mp hx
  obtain ⟨g, -, hgx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx0)
  let Z : Set (StrongDual 𝕜 E) := {φ : StrongDual 𝕜 E | φ x = 0}
  have hZ_closed : IsClosed Z := isClosed_eq (continuous_eval_const x) continuous_const
  have hrange_sub : Set.range (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ⊆ Z := by
    rintro _ ⟨ψ, rfl⟩
    simp [Z, precomp_apply, hxT]
  have hcl_sub :
      closure (Set.range (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)) ⊆ Z :=
    closure_minimal hrange_sub hZ_closed
  intro hd
  have hg_mem : g ∈ Z := hcl_sub (hd.closure_eq ▸ Set.mem_univ g)
  change g x = 0 at hg_mem
  rw [hgx, RCLike.ofReal_eq_zero, norm_eq_zero] at hg_mem
  exact hx0 hg_mem

/-- If `T : E →L[𝕜] F` has nontrivial kernel, then
`(precomp 𝕜 T).range.topologicalClosure ≠ ⊤`. -/
theorem range_precomp_topologicalClosure_ne_top_of_ker_ne_bot {T : E →L[𝕜] F}
    (hker : T.ker ≠ ⊥) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range.topologicalClosure ≠ ⊤ := by
  rw [ne_eq, ← Submodule.dense_iff_topologicalClosure_eq_top]
  exact not_denseRange_precomp_of_ker_ne_bot hker

end DualDensity

/-! ### Section 3: Dual Characterizations of the Fine Spectrum -/

section DualFineSpectrum

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For a bounded operator `T : E →L[𝕜] E` on a normed space `E` over `ℝ` or `ℂ`, failure of
`T - μ • 1` to have dense range is equivalent to `μ` lying in the point spectrum of the Banach
transpose `precomp 𝕜 T`. -/
theorem not_denseRange_sub_smul_iff_mem_pointSpectrum_precomp (T : E →L[𝕜] E) (μ : 𝕜) :
    ¬ DenseRange (T - μ • (1 : E →L[𝕜] E)) ↔
      μ ∈ pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  rw [denseRange_iff_ker_precomp_eq_bot, precomp_sub_smul, mem_pointSpectrum_iff]

/-- For a bounded operator `T : E →L[𝕜] E` on a normed space `E` over `ℝ` or `ℂ`, failure of
`T` to have dense range is equivalent to `0` lying in the point spectrum of `precomp 𝕜 T`. -/
theorem not_denseRange_iff_zero_mem_pointSpectrum_precomp (T : E →L[𝕜] E) :
    ¬ DenseRange T ↔
      (0 : 𝕜) ∈ pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  simpa using not_denseRange_sub_smul_iff_mem_pointSpectrum_precomp T 0

private lemma range_topologicalClosure_eq_top_of_isUnit {S : E →L[𝕜] E} (hu : IsUnit S) :
    S.range.topologicalClosure = ⊤ := by
  obtain ⟨u, rfl⟩ := hu
  have htop : (u : E →L[𝕜] E).range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) y, ?_⟩
    have hmul := DFunLike.congr_fun u.mul_inv y
    change (u : E →L[𝕜] E) (((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) y) = y at hmul
    exact hmul
  exact top_unique (htop ▸ Submodule.le_topologicalClosure _)

/-- **Dual characterization of the residual spectrum**: for a bounded operator `T : E →L[𝕜] E`
on a normed space `E` over `ℝ` or `ℂ`, `μ ∈ residualSpectrum 𝕜 T` if and only if
`μ ∉ pointSpectrum 𝕜 T` and `μ ∈ pointSpectrum 𝕜 (precomp 𝕜 T)`. No completeness of `E` is
required. -/
theorem mem_residualSpectrum_iff_mem_pointSpectrum_precomp (T : E →L[𝕜] E) (μ : 𝕜) :
    μ ∈ residualSpectrum 𝕜 T ↔
      μ ∉ pointSpectrum 𝕜 T ∧
        μ ∈ pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  rw [mem_residualSpectrum_iff, mem_pointSpectrum_iff, mem_pointSpectrum_iff, ne_eq,
    range_topologicalClosure_eq_top_iff_ker_precomp_eq_bot (T - μ • (1 : E →L[𝕜] E)),
    precomp_sub_smul]
  constructor
  · rintro ⟨_, hk, hne⟩
    exact ⟨not_not.mpr hk, hne⟩
  · rintro ⟨hnk, hne⟩
    refine ⟨?_, not_not.mp hnk, hne⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hu' : IsUnit (T - μ • (1 : E →L[𝕜] E)) := by
      simpa only [neg_sub] using hu.neg
    have htop := range_topologicalClosure_eq_top_of_isUnit hu'
    rw [range_topologicalClosure_eq_top_iff_ker_precomp_eq_bot, precomp_sub_smul] at htop
    exact hne htop

/-- Set-difference formula for the residual spectrum:
`σ_r(T) = σ_p(T') \ σ_p(T)`. -/
theorem residualSpectrum_eq_pointSpectrum_precomp_sdiff (T : E →L[𝕜] E) :
    residualSpectrum 𝕜 T =
      pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) \
        pointSpectrum 𝕜 T := by
  ext μ
  rw [Set.mem_sdiff, mem_residualSpectrum_iff_mem_pointSpectrum_precomp, and_comm]

/-- Every eigenvalue of the Banach transpose lies in the spectrum of `T`. -/
theorem pointSpectrum_precomp_subset_spectrum (T : E →L[𝕜] E) :
    pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ⊆ spectrum 𝕜 T := by
  intro μ hμ
  by_cases hp : μ ∈ pointSpectrum 𝕜 T
  · exact pointSpectrum_subset_spectrum T hp
  · exact residualSpectrum_subset_spectrum T
      ((mem_residualSpectrum_iff_mem_pointSpectrum_precomp T μ).mpr ⟨hp, hμ⟩)

/-- Set-difference formula for the continuous spectrum:
`σ_c(T) = σ(T) \ (σ_p(T) ∪ σ_p(T'))`. -/
theorem continuousSpectrum_eq_spectrum_diff_pointSpectrum_precomp (T : E →L[𝕜] E) :
    continuousSpectrum 𝕜 T =
      spectrum 𝕜 T \
        (pointSpectrum 𝕜 T ∪
          pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) := by
  rw [continuousSpectrum_eq_spectrum_diff, residualSpectrum_eq_pointSpectrum_precomp_sdiff,
    Set.union_sdiff_self]

/-- **Dual characterization of the continuous spectrum**: `μ ∈ continuousSpectrum 𝕜 T` if and
only if `μ ∈ spectrum 𝕜 T`, `μ ∉ pointSpectrum 𝕜 T`, and `μ ∉ pointSpectrum 𝕜 (precomp 𝕜 T)`.
-/
theorem mem_continuousSpectrum_iff_notMem_pointSpectrum (T : E →L[𝕜] E) (μ : 𝕜) :
    μ ∈ continuousSpectrum 𝕜 T ↔
      μ ∈ spectrum 𝕜 T ∧ μ ∉ pointSpectrum 𝕜 T ∧
        μ ∉ pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  rw [continuousSpectrum_eq_spectrum_diff_pointSpectrum_precomp]
  simp only [Set.mem_sdiff, Set.mem_union, not_or]

section Banach

variable [CompleteSpace E]

/-- On a Banach space, every eigenvalue of `T` lies in `σ_p(T') ∪ σ_r(T')`. -/
theorem pointSpectrum_subset_pointSpectrum_union_residualSpectrum_precomp (T : E →L[𝕜] E) :
    pointSpectrum 𝕜 T ⊆
      pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ∪
        residualSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  intro μ hμ
  have hspec : μ ∈ spectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
    rw [spectrum_precomp]
    exact pointSpectrum_subset_spectrum T hμ
  rw [mem_pointSpectrum_iff] at hμ
  have hcl :
      ((precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) -
        μ • (1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)).range.topologicalClosure ≠ ⊤ := by
    rw [← precomp_sub_smul]
    exact range_precomp_topologicalClosure_ne_top_of_ker_ne_bot hμ
  by_cases hker :
      ((precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) -
        μ • (1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)).ker = ⊥
  · exact Or.inr ((mem_residualSpectrum_iff).mpr ⟨hspec, hker, hcl⟩)
  · exact Or.inl ((mem_pointSpectrum_iff).mpr hker)

/-- On a Banach space, the continuous spectrum of `precomp 𝕜 T` is contained in the continuous
spectrum of `T`. -/
theorem continuousSpectrum_precomp_subset_continuousSpectrum (T : E →L[𝕜] E) :
    continuousSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ⊆
      continuousSpectrum 𝕜 T := by
  intro μ hμ
  rw [mem_continuousSpectrum_iff] at hμ
  obtain ⟨hspec', hker', hcl'⟩ := hμ
  have hspec : μ ∈ spectrum 𝕜 T := (spectrum_precomp T) ▸ hspec'
  have hnp' :
      μ ∉ pointSpectrum 𝕜 (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
    rw [mem_pointSpectrum_iff, not_not]
    exact hker'
  have hnp : μ ∉ pointSpectrum 𝕜 T := by
    intro hp
    rcases pointSpectrum_subset_pointSpectrum_union_residualSpectrum_precomp T hp with hp' | hr'
    · exact ((mem_pointSpectrum_iff).mp hp') hker'
    · exact ((mem_residualSpectrum_iff).mp hr').2.2 hcl'
  exact (mem_continuousSpectrum_iff_notMem_pointSpectrum T μ).mpr ⟨hspec, hnp, hnp'⟩

end Banach

end DualFineSpectrum

/-! ### Section 4: Concrete Non-Hilbert Banach Shift Witnesses on `C₀(ℕ, ℂ)` -/

section Witnesses

open scoped ZeroAtInfty

/-- The unilateral right shift on `C₀(ℕ, ℂ)`, sending `x` to `n ↦ if n = 0 then 0 else x (n - 1)`.
-/
noncomputable def c0RightShift : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  let L : C₀(ℕ, ℂ) →ₗ[ℂ] C₀(ℕ, ℂ) :=
    { toFun := ZeroAtInftyContinuousMap.cons 0
      map_add' x y := by
        simpa only [zero_add] using ZeroAtInftyContinuousMap.cons_add (0 : ℂ) 0 x y
      map_smul' c x := by
        change ZeroAtInftyContinuousMap.cons (0 : ℂ) (c • x) =
          c • ZeroAtInftyContinuousMap.cons (0 : ℂ) x
        simpa only [smul_zero] using ZeroAtInftyContinuousMap.cons_smul c (0 : ℂ) x }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun x ↦ by
      simp [L, ZeroAtInftyContinuousMap.norm_cons] }

@[simp]
theorem c0RightShift_apply_zero (x : C₀(ℕ, ℂ)) : c0RightShift x 0 = 0 :=
  ZeroAtInftyContinuousMap.cons_apply_zero 0 x

@[simp]
theorem c0RightShift_apply_succ (x : C₀(ℕ, ℂ)) (n : ℕ) : c0RightShift x (n + 1) = x n :=
  ZeroAtInftyContinuousMap.cons_apply_succ 0 x n

/-- `c0RightShift` is norm-preserving on `C₀(ℕ, ℂ)`. -/
@[simp]
theorem norm_c0RightShift_apply (x : C₀(ℕ, ℂ)) : ‖c0RightShift x‖ = ‖x‖ := by
  change ‖ZeroAtInftyContinuousMap.cons (0 : ℂ) x‖ = ‖x‖
  simp [ZeroAtInftyContinuousMap.norm_cons]

/-- `c0RightShift` is an isometry on `C₀(ℕ, ℂ)`. -/
theorem isometry_c0RightShift : Isometry c0RightShift :=
  AddMonoidHomClass.isometry_of_norm c0RightShift norm_c0RightShift_apply

/-- The operator norm of `c0RightShift` equals `1`. -/
theorem opNorm_c0RightShift : ‖c0RightShift‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by simp) ?_
  let e₀ : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h1 := c0RightShift.le_opNorm e₀
  rwa [norm_c0RightShift_apply, he₀, mul_one] at h1

/-- The unilateral left shift on `C₀(ℕ, ℂ)`, sending `x` to `n ↦ x (n + 1)`. -/
noncomputable def c0LeftShift : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  let L : C₀(ℕ, ℂ) →ₗ[ℂ] C₀(ℕ, ℂ) :=
    { toFun x := ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ x (n + 1))
        (x.tendsto_cofinite.comp Nat.succ_injective.tendsto_cofinite)
      map_add' x y := by
        ext n
        simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      map_smul' c x := by
        ext n
        simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete] }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun x ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).2 fun n ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (fun m ↦ x (m + 1)) _ n‖ ≤ ‖x‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm x (n + 1) }

@[simp]
theorem c0LeftShift_apply (x : C₀(ℕ, ℂ)) (n : ℕ) : c0LeftShift x n = x (n + 1) := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete (fun m ↦ x (m + 1)) _ n = x (n + 1)
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- `c0LeftShift` is a contraction on `C₀(ℕ, ℂ)`. -/
theorem norm_c0LeftShift_apply_le (x : C₀(ℕ, ℂ)) : ‖c0LeftShift x‖ ≤ ‖x‖ :=
  (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).2 fun n ↦ by
    rw [c0LeftShift_apply]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm x (n + 1)

/-- `c0LeftShift` is a left inverse to `c0RightShift`. -/
@[simp]
theorem c0LeftShift_c0RightShift (x : C₀(ℕ, ℂ)) : c0LeftShift (c0RightShift x) = x := by
  ext n
  simp

/-- `c0LeftShift.comp c0RightShift = ContinuousLinearMap.id ℂ C₀(ℕ, ℂ)`. -/
@[simp]
theorem c0LeftShift_comp_c0RightShift :
    c0LeftShift.comp c0RightShift = ContinuousLinearMap.id ℂ C₀(ℕ, ℂ) := by
  ext x n
  simp

/-- The operator norm of `c0LeftShift` equals `1`. -/
theorem opNorm_c0LeftShift : ‖c0LeftShift‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using norm_c0LeftShift_apply_le x) ?_
  let e₁ : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hL : ‖c0LeftShift e₁‖ = 1 := by
    have h0 : c0LeftShift e₁ = ZeroAtInftyContinuousMap.single 0 (1 : ℂ) := by
      ext n
      simp [e₁, ZeroAtInftyContinuousMap.single_apply]
    simp [h0]
  have hle := c0LeftShift.le_opNorm e₁
  rwa [hL, he₁, mul_one] at hle

/-- `0` is not an eigenvalue of `c0RightShift`. -/
theorem zero_notMem_pointSpectrum_c0RightShift :
    (0 : ℂ) ∉ pointSpectrum ℂ c0RightShift := by
  rw [mem_pointSpectrum_iff, zero_smul, sub_zero, not_not]
  exact LinearMap.ker_eq_bot.mpr isometry_c0RightShift.injective

/-- `0` is an eigenvalue of `precomp ℂ c0RightShift` on `StrongDual ℂ C₀(ℕ, ℂ)`, witnessed by
coordinate evaluation at `0`. -/
theorem zero_mem_pointSpectrum_precomp_c0RightShift :
    (0 : ℂ) ∈ pointSpectrum ℂ
      (precomp ℂ c0RightShift : StrongDual ℂ C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) := by
  rw [mem_pointSpectrum_iff, zero_smul, sub_zero, Submodule.ne_bot_iff]
  let φ₀ : StrongDual ℂ C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.evalCLM ℂ 0
  refine ⟨φ₀, ?_, ?_⟩
  · rw [LinearMap.mem_ker, coe_coe]
    ext x
    simp [φ₀, precomp_apply]
  · intro h0
    have hval := DFunLike.congr_fun h0 (ZeroAtInftyContinuousMap.single 0 (1 : ℂ))
    simp [φ₀, ZeroAtInftyContinuousMap.single_apply] at hval

/-- `0` lies in the residual spectrum of `c0RightShift`. -/
theorem zero_mem_residualSpectrum_c0RightShift :
    (0 : ℂ) ∈ residualSpectrum ℂ c0RightShift :=
  (mem_residualSpectrum_iff_mem_pointSpectrum_precomp c0RightShift 0).mpr
    ⟨zero_notMem_pointSpectrum_c0RightShift, zero_mem_pointSpectrum_precomp_c0RightShift⟩

/-- `0` does not lie in the continuous spectrum of `c0RightShift`. -/
theorem zero_notMem_continuousSpectrum_c0RightShift :
    (0 : ℂ) ∉ continuousSpectrum ℂ c0RightShift :=
  Set.disjoint_left.mp (disjoint_residualSpectrum_continuousSpectrum c0RightShift)
    zero_mem_residualSpectrum_c0RightShift

/-- `0` is an eigenvalue of `c0LeftShift`, witnessed by the zeroth unit vector. -/
theorem zero_mem_pointSpectrum_c0LeftShift :
    (0 : ℂ) ∈ pointSpectrum ℂ c0LeftShift := by
  rw [mem_pointSpectrum_iff, zero_smul, sub_zero, Submodule.ne_bot_iff]
  let e₀ : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.single 0 (1 : ℂ)
  refine ⟨e₀, ?_, ?_⟩
  · rw [LinearMap.mem_ker, coe_coe]
    ext n
    simp [e₀, ZeroAtInftyContinuousMap.single_apply]
  · intro h0
    have hval := DFunLike.congr_fun h0 0
    simp [e₀, ZeroAtInftyContinuousMap.single_apply] at hval

/-- `0` does not lie in the residual spectrum of `c0LeftShift`. -/
theorem zero_notMem_residualSpectrum_c0LeftShift :
    (0 : ℂ) ∉ residualSpectrum ℂ c0LeftShift :=
  Set.disjoint_left.mp (disjoint_pointSpectrum_residualSpectrum c0LeftShift)
    zero_mem_pointSpectrum_c0LeftShift

/-- `c0LeftShift` is surjective and hence has dense range. -/
theorem denseRange_c0LeftShift : DenseRange c0LeftShift :=
  Function.Surjective.denseRange fun y ↦ ⟨c0RightShift y, c0LeftShift_c0RightShift y⟩

/-- `0` is not an eigenvalue of `precomp ℂ c0LeftShift`. -/
theorem zero_notMem_pointSpectrum_precomp_c0LeftShift :
    (0 : ℂ) ∉ pointSpectrum ℂ
      (precomp ℂ c0LeftShift : StrongDual ℂ C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) := by
  rw [← not_denseRange_iff_zero_mem_pointSpectrum_precomp, not_not]
  exact denseRange_c0LeftShift

/-- `0` lies in the residual spectrum of `precomp ℂ c0LeftShift`. -/
theorem zero_mem_residualSpectrum_precomp_c0LeftShift :
    (0 : ℂ) ∈ residualSpectrum ℂ
      (precomp ℂ c0LeftShift : StrongDual ℂ C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) := by
  rcases pointSpectrum_subset_pointSpectrum_union_residualSpectrum_precomp c0LeftShift
      zero_mem_pointSpectrum_c0LeftShift with hp | hr
  · exact False.elim (zero_notMem_pointSpectrum_precomp_c0LeftShift hp)
  · exact hr

/-- `C₀(ℕ, ℂ)` violates the parallelogram identity, confirming it is a genuine non-Hilbert
Banach space. -/
theorem c0_not_parallelogram :
    ∃ x y : C₀(ℕ, ℂ), ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let x : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.single 0 1
  let y : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.single 1 1
  refine ⟨x, y, ?_⟩
  have hxy_add : ‖x + y‖ = 1 := by
    refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun n ↦ ?_) ?_
    · rcases n with _ | _ | n <;> simp [x, y, ZeroAtInftyContinuousMap.single_apply]
    · have h0 := ZeroAtInftyContinuousMap.norm_coe_le_norm (x + y) 0
      simpa [x, y, ZeroAtInftyContinuousMap.single_apply] using h0
  have hxy_sub : ‖x - y‖ = 1 := by
    refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun n ↦ ?_) ?_
    · rcases n with _ | _ | n <;> simp [x, y, ZeroAtInftyContinuousMap.single_apply]
    · have h0 := ZeroAtInftyContinuousMap.norm_coe_le_norm (x - y) 0
      simpa [x, y, ZeroAtInftyContinuousMap.single_apply] using h0
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  rw [hxy_add, hxy_sub, hx, hy]
  norm_num

end Witnesses

end ContinuousLinearMap
