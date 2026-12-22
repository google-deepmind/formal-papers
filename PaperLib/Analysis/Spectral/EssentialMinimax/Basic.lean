module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum

/-!
# Essential Spectrum Bounds, Rayleigh Infima, Weyl Criterion, and Spectral Subspaces

Foundational spectral theory for bounded self-adjoint operators `T : H →L[ℂ] H` supporting the
Courant--Fischer--Weyl minimax principle below the bottom of the essential spectrum:

* Discrete spectrum and real spectral slices (`discreteSpectrum`, `realSpectrum`,
  `realEssentialSpectrum`, `realDiscreteSpectrum`).
* Extremal bounds and Rayleigh infima (`essentialInf`, `essentialSup`, `rayleighInf`,
  `subspaceRayleighInf`), with `IsLeast`/`IsGreatest` characterizations, unitary invariance via
  `LinearIsometryEquiv.conjStarAlgEquiv`, shift/scale/negation rules, and compact perturbation
  invariance.
* Weyl orthonormal sequence criterion (`mem_essentialSpectrum_of_exists_orthonormal_tendsto`,
  `mem_essentialSpectrum_iff_exists_orthonormal_tendsto`).
* Below-threshold spectral subspaces (`spectralSubspaceBelow`, `spectralSubspaceLE`) built from
  `ContinuousLinearMap.realSpectralPVM`, quadratic-form bounds, invariance, eigenspace
  decomposition, finrank identity below `essentialInf`, and the dimension dichotomy across
  `essentialInf`.
* Non-vacuity witnesses on `ℓ²(ℕ, ℂ)`: positive and negative harmonic diagonal operators
  `harmonicDiagOp` and `-harmonicDiagOp`.

## Main declarations

* `ContinuousLinearMap.discreteSpectrum`, `ContinuousLinearMap.realSpectrum`,
  `ContinuousLinearMap.realEssentialSpectrum`, `ContinuousLinearMap.realDiscreteSpectrum`
* `ContinuousLinearMap.essentialInf`, `ContinuousLinearMap.essentialSup`,
  `ContinuousLinearMap.rayleighInf`, `ContinuousLinearMap.subspaceRayleighInf`
* `ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf`,
  `ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup`,
  `ContinuousLinearMap.isLeast_realSpectrum_rayleighInf`,
  `ContinuousLinearMap.rayleighInf_le_essentialInf`
* `ContinuousLinearMap.essentialSpectrum_conj`, `ContinuousLinearMap.rayleighInf_conj`,
  `ContinuousLinearMap.essentialInf_add_of_isCompactOperator`
* `ContinuousLinearMap.mem_essentialSpectrum_of_exists_orthonormal_tendsto`,
  `ContinuousLinearMap.mem_essentialSpectrum_iff_exists_orthonormal_tendsto`
* `ContinuousLinearMap.spectralSubspaceBelow`, `ContinuousLinearMap.spectralSubspaceLE`,
  `ContinuousLinearMap.re_inner_le_of_mem_spectralSubspaceBelow`,
  `ContinuousLinearMap.le_re_inner_of_mem_orthogonal_spectralSubspaceBelow`,
  `ContinuousLinearMap.finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf`,
  `ContinuousLinearMap.not_finiteDimensional_spectralSubspaceBelow_of_essentialInf_lt`,
  `ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker`
* `ContinuousLinearMap.harmonicDiagOp`, `ContinuousLinearMap.essentialInf_harmonicDiagOp`,
  `ContinuousLinearMap.rayleighInf_harmonicDiagOp`,
  `ContinuousLinearMap.not_exists_unit_re_inner_harmonicDiagOp_eq_rayleighInf`,
  `ContinuousLinearMap.infinite_realDiscreteSpectrum_inter_Iio_neg_harmonicDiagOp`
-/

public section

noncomputable section

open Filter Set Submodule MeasureTheory Function
open scoped Topology ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Discrete spectrum and real spectral slices -/

section DiscreteSpectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

variable (𝕜) in
/-- The **discrete spectrum** `σ_d(T) = σ(T) \ σ_ess(T)` of `T : E →L[𝕜] E` over `𝕜`. -/
def discreteSpectrum (T : E →L[𝕜] E) : Set 𝕜 := spectrum 𝕜 T \ essentialSpectrum 𝕜 T
/-- Definitional unfolding of `ContinuousLinearMap.discreteSpectrum`. -/
theorem discreteSpectrum_def (T : E →L[𝕜] E) :
    discreteSpectrum 𝕜 T = spectrum 𝕜 T \ essentialSpectrum 𝕜 T := (rfl)
@[simp, grind =] theorem mem_discreteSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ discreteSpectrum 𝕜 T ↔ μ ∈ spectrum 𝕜 T ∧ μ ∉ essentialSpectrum 𝕜 T := Iff.rfl

/-- The discrete spectrum is contained in the spectrum. -/
theorem discreteSpectrum_subset_spectrum (T : E →L[𝕜] E) :
    discreteSpectrum 𝕜 T ⊆ spectrum 𝕜 T := sdiff_subset
/-- The essential spectrum and discrete spectrum are disjoint. -/
theorem disjoint_essentialSpectrum_discreteSpectrum (T : E →L[𝕜] E) :
    Disjoint (essentialSpectrum 𝕜 T) (discreteSpectrum 𝕜 T) := disjoint_sdiff_self_right
/-- The spectrum is the union of the essential spectrum and the discrete spectrum. -/
theorem essentialSpectrum_union_discreteSpectrum (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 T ∪ discreteSpectrum 𝕜 T = spectrum 𝕜 T :=
  union_sdiff_cancel (essentialSpectrum_subset_spectrum T)

/-- Shifting `T` by `c • 1` translates `essentialSpectrum 𝕜 T` by `+ c`. -/
theorem essentialSpectrum_add_smul (T : E →L[𝕜] E) (c : 𝕜) :
    essentialSpectrum 𝕜 (T + c • (1 : E →L[𝕜] E)) = (· + c) '' essentialSpectrum 𝕜 T := by
  ext μ; simp only [mem_essentialSpectrum_iff, mem_image]
  refine ⟨fun hμ ↦ ⟨μ - c, ?_, sub_add_cancel μ c⟩, ?_⟩
  · have heq : T + c • (1 : E →L[𝕜] E) - μ • 1 = T - (μ - c) • 1 := by rw [sub_smul]; abel
    rwa [← heq]
  · rintro ⟨ν, hν, rfl⟩
    have heq : T + c • (1 : E →L[𝕜] E) - (ν + c) • 1 = T - ν • 1 := by rw [add_smul]; abel
    rwa [heq]

/-- Scaling `T` by a nonzero scalar `c` scales `essentialSpectrum 𝕜 T` by `c`. -/
theorem essentialSpectrum_smul (T : E →L[𝕜] E) {c : 𝕜} (hc : c ≠ 0) :
    essentialSpectrum 𝕜 (c • T) = (c * ·) '' essentialSpectrum 𝕜 T := by
  ext μ; simp only [mem_essentialSpectrum_iff, mem_image]
  refine ⟨fun hμ ↦ ⟨c⁻¹ * μ, fun hF ↦ hμ ?_, mul_inv_cancel_left₀ hc μ⟩, ?_⟩
  · have heq : c • T - μ • (1 : E →L[𝕜] E) = c • (T - (c⁻¹ * μ) • 1) := by
      rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hc]
    rw [heq]; exact hF.smul hc
  · rintro ⟨ν, hν, rfl⟩ hF; apply hν
    have heq : T - ν • (1 : E →L[𝕜] E) = c⁻¹ • (c • T - (c * ν) • 1) := by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, inv_mul_cancel_left₀ hc]
    rw [heq]; exact hF.smul (inv_ne_zero hc)

/-- Negating `T` negates `essentialSpectrum 𝕜 T`. -/
theorem essentialSpectrum_neg (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 (-T) = Neg.neg '' essentialSpectrum 𝕜 T := by
  simpa only [neg_one_smul, neg_one_mul] using essentialSpectrum_smul T (c := (-1 : 𝕜)) (by simp)

end DiscreteSpectrum

section ZeroEssentialSpectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On an infinite-dimensional normed space, `essentialSpectrum 𝕜 0 = {0}`. -/
theorem essentialSpectrum_zero_of_not_finiteDimensional (hE : ¬ FiniteDimensional 𝕜 E) :
    essentialSpectrum 𝕜 (0 : E →L[𝕜] E) = {0} := by
  ext μ; simp only [mem_essentialSpectrum_iff, mem_singleton_iff, zero_sub]
  refine ⟨fun hμ ↦ by_contra fun hne ↦ hμ ?_, fun hμ hF ↦ ?_⟩
  · rw [ContinuousLinearMap.one_def]
    simpa only [neg_smul] using (IsFredholm.id (𝕜 := 𝕜) (E := E)).smul (neg_ne_zero.mpr hne)
  · subst hμ; rw [zero_smul, neg_zero] at hF
    have hker : (0 : E →L[𝕜] E).ker = ⊤ := LinearMap.ker_zero
    have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) := hker ▸ hF.finite_ker
    exact hE (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := E)))

/-- On a finite-dimensional normed space over a complete field, `essentialSpectrum 𝕜 T = ∅`. -/
theorem essentialSpectrum_eq_empty_of_finiteDimensional [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) : essentialSpectrum 𝕜 T = ∅ := by
  ext μ; simp only [mem_essentialSpectrum_iff, mem_empty_iff_false, iff_false, not_not]
  exact isFredholm_of_finiteDimensional (T - μ • (1 : E →L[𝕜] E))

end ZeroEssentialSpectrum

section RealSpectraDefs

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]

/-- The **real slice of the spectrum** of `T : E →L[ℂ] E`: `{x : ℝ | (x : ℂ) ∈ spectrum ℂ T}`. -/
def realSpectrum (T : E →L[ℂ] E) : Set ℝ := {x : ℝ | (x : ℂ) ∈ spectrum ℂ T}
/-- Definitional unfolding of `ContinuousLinearMap.realSpectrum`. -/
theorem realSpectrum_def (T : E →L[ℂ] E) :
    realSpectrum T = {x : ℝ | (x : ℂ) ∈ spectrum ℂ T} := (rfl)
@[simp, grind =] theorem mem_realSpectrum_iff {T : E →L[ℂ] E} {x : ℝ} :
    x ∈ realSpectrum T ↔ (x : ℂ) ∈ spectrum ℂ T := Iff.rfl

/-- The **real slice of the essential spectrum** of `T : E →L[ℂ] E`. -/
def realEssentialSpectrum (T : E →L[ℂ] E) : Set ℝ := {x : ℝ | (x : ℂ) ∈ essentialSpectrum ℂ T}
/-- Definitional unfolding of `ContinuousLinearMap.realEssentialSpectrum`. -/
theorem realEssentialSpectrum_def (T : E →L[ℂ] E) :
    realEssentialSpectrum T = {x : ℝ | (x : ℂ) ∈ essentialSpectrum ℂ T} := (rfl)
@[simp, grind =] theorem mem_realEssentialSpectrum_iff {T : E →L[ℂ] E} {x : ℝ} :
    x ∈ realEssentialSpectrum T ↔ (x : ℂ) ∈ essentialSpectrum ℂ T := Iff.rfl

/-- The **real slice of the discrete spectrum** of `T : E →L[ℂ] E`. -/
def realDiscreteSpectrum (T : E →L[ℂ] E) : Set ℝ := {x : ℝ | (x : ℂ) ∈ discreteSpectrum ℂ T}
/-- Definitional unfolding of `ContinuousLinearMap.realDiscreteSpectrum`. -/
theorem realDiscreteSpectrum_def (T : E →L[ℂ] E) :
    realDiscreteSpectrum T = {x : ℝ | (x : ℂ) ∈ discreteSpectrum ℂ T} := (rfl)
@[simp, grind =] theorem mem_realDiscreteSpectrum_iff {T : E →L[ℂ] E} {x : ℝ} :
    x ∈ realDiscreteSpectrum T ↔ (x : ℂ) ∈ discreteSpectrum ℂ T := Iff.rfl

/-- The real essential spectrum is contained in the real spectrum. -/
theorem realEssentialSpectrum_subset_realSpectrum (T : E →L[ℂ] E) :
    realEssentialSpectrum T ⊆ realSpectrum T := fun _ hx ↦ essentialSpectrum_subset_spectrum T hx
/-- The real discrete spectrum is contained in the real spectrum. -/
theorem realDiscreteSpectrum_subset_realSpectrum (T : E →L[ℂ] E) :
    realDiscreteSpectrum T ⊆ realSpectrum T := fun _ hx ↦ discreteSpectrum_subset_spectrum T hx
/-- The real essential spectrum and real discrete spectrum are disjoint. -/
theorem disjoint_realEssentialSpectrum_realDiscreteSpectrum (T : E →L[ℂ] E) :
    Disjoint (realEssentialSpectrum T) (realDiscreteSpectrum T) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁
/-- The real discrete spectrum equals `realSpectrum T \ realEssentialSpectrum T`. -/
theorem realDiscreteSpectrum_eq_sdiff (T : E →L[ℂ] E) :
    realDiscreteSpectrum T = realSpectrum T \ realEssentialSpectrum T := by ext x; rfl
/-- Partition of the real spectrum into real essential and real discrete spectra. -/
theorem realSpectrum_eq_union (T : E →L[ℂ] E) :
    realSpectrum T = realEssentialSpectrum T ∪ realDiscreteSpectrum T := by
  rw [realDiscreteSpectrum_eq_sdiff]
  exact (union_sdiff_cancel (realEssentialSpectrum_subset_realSpectrum T)).symm

/-- The bottom of the essential spectrum: `E_min(T) := sInf (realEssentialSpectrum T)`. -/
def essentialInf (T : E →L[ℂ] E) : ℝ := sInf (realEssentialSpectrum T)
/-- Definitional unfolding of `ContinuousLinearMap.essentialInf`. -/
theorem essentialInf_def (T : E →L[ℂ] E) : essentialInf T = sInf (realEssentialSpectrum T) := (rfl)

/-- The top of the essential spectrum: `E_max(T) := sSup (realEssentialSpectrum T)`. -/
def essentialSup (T : E →L[ℂ] E) : ℝ := sSup (realEssentialSpectrum T)
/-- Definitional unfolding of `ContinuousLinearMap.essentialSup`. -/
theorem essentialSup_def (T : E →L[ℂ] E) : essentialSup T = sSup (realEssentialSpectrum T) := (rfl)

/-- Shifting `T` by `(c : ℂ) • 1` translates `realEssentialSpectrum T` by `+ c`. -/
theorem realEssentialSpectrum_add_smul (T : E →L[ℂ] E) (c : ℝ) :
    realEssentialSpectrum (T + (c : ℂ) • (1 : E →L[ℂ] E)) =
      (· + c) '' realEssentialSpectrum T := by
  ext x; simp only [mem_realEssentialSpectrum_iff, essentialSpectrum_add_smul, mem_image]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨x - c, ?_, sub_add_cancel x c⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨(y : ℂ), hy, by rw [← hyx]; push_cast; rfl⟩⟩
  have hz_eq : z = ((x - c : ℝ) : ℂ) := by push_cast; exact eq_sub_of_add_eq hzx
  rwa [← hz_eq]

/-- Scaling `T` by a nonzero real scalar `c` scales `realEssentialSpectrum T` by `c`. -/
theorem realEssentialSpectrum_smul_of_ne_zero (T : E →L[ℂ] E) {c : ℝ} (hc : c ≠ 0) :
    realEssentialSpectrum ((c : ℂ) • T) = (c * ·) '' realEssentialSpectrum T := by
  ext x; have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp only [mem_realEssentialSpectrum_iff, essentialSpectrum_smul T hc', mem_image]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨c⁻¹ * x, ?_, mul_inv_cancel_left₀ hc x⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨(y : ℂ), hy, by rw [← hyx]; push_cast; rfl⟩⟩
  have hz_eq : z = ((c⁻¹ * x : ℝ) : ℂ) := by push_cast; exact (eq_inv_mul_iff_mul_eq₀ hc').mpr hzx
  rwa [← hz_eq]

/-- Negating `T` negates `realEssentialSpectrum T`. -/
theorem realEssentialSpectrum_neg (T : E →L[ℂ] E) :
    realEssentialSpectrum (-T) = Neg.neg '' realEssentialSpectrum T := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_mul] using
    realEssentialSpectrum_smul_of_ne_zero T (c := -1) (by norm_num)

open scoped Pointwise in
/-- `essentialInf (-T) = -essentialSup T`. -/
theorem essentialInf_neg (T : E →L[ℂ] E) : essentialInf (-T) = -essentialSup T := by
  rw [essentialInf_def, essentialSup_def, realEssentialSpectrum_neg,
    show Neg.neg '' realEssentialSpectrum T = -realEssentialSpectrum T by ext x; simp,
    Real.sInf_neg]

end RealSpectraDefs

/-! ### Rayleigh infima and subspace Rayleigh infima -/

section Rayleigh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The global **Rayleigh infimum** `S_min(T) := inf {Re ⟪T x, x⟫ | ‖x‖ = 1}`. -/
def rayleighInf (T : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re}
/-- Definitional unfolding of `ContinuousLinearMap.rayleighInf`. -/
theorem rayleighInf_def (T : H →L[ℂ] H) :
    rayleighInf T = sInf {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re} := (rfl)

/-- The **subspace Rayleigh infimum** `inf {Re ⟪T x, x⟫ | x ∈ L, ‖x‖ = 1}`. -/
def subspaceRayleighInf (T : H →L[ℂ] H) (L : Submodule ℂ H) : ℝ :=
  sInf {r : ℝ | ∃ x : H, x ∈ L ∧ ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re}
/-- Definitional unfolding of `ContinuousLinearMap.subspaceRayleighInf`. -/
theorem subspaceRayleighInf_def (T : H →L[ℂ] H) (L : Submodule ℂ H) :
    subspaceRayleighInf T L =
      sInf {r : ℝ | ∃ x : H, x ∈ L ∧ ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re} := (rfl)

private lemma abs_re_inner_le_opNorm_mul_sq (T : H →L[ℂ] H) (x : H) :
    |(⟪T x, x⟫_ℂ).re| ≤ ‖T‖ * ‖x‖ ^ 2 :=
  calc |(⟪T x, x⟫_ℂ).re| ≤ ‖⟪T x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm (T x) x
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := by gcongr; exact T.le_opNorm x
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- The set of unit-sphere Rayleigh quotients of `T` on a subspace `L` is bounded below. -/
theorem bddBelow_subspaceRayleighSet (T : H →L[ℂ] H) (L : Submodule ℂ H) :
    BddBelow {r : ℝ | ∃ x : H, x ∈ L ∧ ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re} :=
  ⟨-‖T‖, fun _ ⟨x, _, hx, hr⟩ ↦ hr ▸ by
    simpa [hx] using (abs_le.mp (abs_re_inner_le_opNorm_mul_sq T x)).1⟩
/-- The set of unit-sphere Rayleigh quotients of `T` on `H` is bounded below. -/
theorem bddBelow_rayleighSet (T : H →L[ℂ] H) :
    BddBelow {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re} :=
  ⟨-‖T‖, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ by
    simpa [hx] using (abs_le.mp (abs_re_inner_le_opNorm_mul_sq T x)).1⟩

private lemma exists_unit_mem_of_ne_bot {L : Submodule ℂ H} (hL : L ≠ ⊥) :
    ∃ x : H, x ∈ L ∧ ‖x‖ = 1 := by
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  refine ⟨(‖v‖⁻¹ : ℝ) • v, L.smul_mem _ hvL, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

private lemma re_inner_add_smul_unit (T : H →L[ℂ] H) (c : ℝ) {x : H} (hx : ‖x‖ = 1) :
    (⟪(T + (c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re = (⟪T x, x⟫_ℂ).re + c := by
  rw [add_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, inner_add_left,
    inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hx]
  simp

/-- For every unit vector `x ∈ L`, `subspaceRayleighInf T L ≤ (⟪T x, x⟫_ℂ).re`. -/
theorem subspaceRayleighInf_le {T : H →L[ℂ] H} {L : Submodule ℂ H} {x : H}
    (hxL : x ∈ L) (hx : ‖x‖ = 1) : subspaceRayleighInf T L ≤ (⟪T x, x⟫_ℂ).re :=
  csInf_le (bddBelow_subspaceRayleighSet T L) ⟨x, hxL, hx, rfl⟩
/-- Lower bound criterion for `subspaceRayleighInf T L` on a nonzero subspace `L`. -/
theorem le_subspaceRayleighInf {T : H →L[ℂ] H} {L : Submodule ℂ H} (hL : L ≠ ⊥) {c : ℝ}
    (hc : ∀ x ∈ L, ‖x‖ = 1 → c ≤ (⟪T x, x⟫_ℂ).re) : c ≤ subspaceRayleighInf T L := by
  obtain ⟨x₀, hx₀L, hx₀⟩ := exists_unit_mem_of_ne_bot hL
  exact le_csInf ⟨(⟪T x₀, x₀⟫_ℂ).re, x₀, hx₀L, hx₀, rfl⟩ fun _ ⟨x, hxL, hx, hr⟩ ↦ hr ▸ hc x hxL hx

/-- Homogeneous form of `subspaceRayleighInf_le` for all `x ∈ L`. -/
theorem subspaceRayleighInf_mul_norm_sq_le {T : H →L[ℂ] H} {L : Submodule ℂ H} {x : H}
    (hxL : x ∈ L) : subspaceRayleighInf T L * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle := subspaceRayleighInf_le (T := T) (L.smul_mem _ hxL) hu
    have hinner : (⟪T u, u⟫_ℂ).re = ‖x‖⁻¹ ^ 2 * (⟪T x, x⟫_ℂ).re := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
    rw [hinner] at hle
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)).trans_eq (by field_simp [hpos.ne'])

@[simp] theorem subspaceRayleighInf_top (T : H →L[ℂ] H) :
    subspaceRayleighInf T ⊤ = rayleighInf T := by simp [subspaceRayleighInf_def, rayleighInf_def]
/-- `subspaceRayleighInf T` is antitone in the subspace (when the smaller subspace is nonzero). -/
theorem subspaceRayleighInf_antitone {T : H →L[ℂ] H} {L₁ L₂ : Submodule ℂ H}
    (h12 : L₁ ≤ L₂) (hL₁ : L₁ ≠ ⊥) : subspaceRayleighInf T L₂ ≤ subspaceRayleighInf T L₁ :=
  le_subspaceRayleighInf hL₁ fun _ hx hx1 ↦ subspaceRayleighInf_le (h12 hx) hx1
/-- Loewner monotonicity of `subspaceRayleighInf` in the operator. -/
theorem subspaceRayleighInf_mono {A B : H →L[ℂ] H} {L : Submodule ℂ H} (hL : L ≠ ⊥)
    (hAB : ∀ x ∈ L, (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re) :
    subspaceRayleighInf A L ≤ subspaceRayleighInf B L :=
  le_subspaceRayleighInf hL fun x hx hx1 ↦ (subspaceRayleighInf_le hx hx1).trans (hAB x hx)

/-- Shifting `T` by `(c : ℂ) • 1` shifts `subspaceRayleighInf T L` by `+ c` when `L ≠ ⊥`. -/
theorem subspaceRayleighInf_add_smul {L : Submodule ℂ H} (hL : L ≠ ⊥) (T : H →L[ℂ] H) (c : ℝ) :
    subspaceRayleighInf (T + (c : ℂ) • (1 : H →L[ℂ] H)) L = subspaceRayleighInf T L + c := by
  refine le_antisymm ?_ (le_subspaceRayleighInf hL fun x hxL hx ↦ by
    rw [re_inner_add_smul_unit T c hx]; linarith [subspaceRayleighInf_le (T := T) hxL hx])
  rw [← sub_le_iff_le_add]
  exact le_subspaceRayleighInf hL fun x hxL hx ↦ by
    have hle := subspaceRayleighInf_le (T := T + (c : ℂ) • (1 : H →L[ℂ] H)) hxL hx
    rw [re_inner_add_smul_unit T c hx] at hle; linarith

/-- For every unit vector `x : H`, `rayleighInf T ≤ (⟪T x, x⟫_ℂ).re`. -/
theorem rayleighInf_le_re_inner (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    rayleighInf T ≤ (⟪T x, x⟫_ℂ).re := csInf_le (bddBelow_rayleighSet T) ⟨x, hx, rfl⟩
/-- Lower bound criterion for `rayleighInf T` on a nontrivial inner product space. -/
theorem le_rayleighInf_of_forall_re_inner_le [Nontrivial H] (T : H →L[ℂ] H) {c : ℝ}
    (hc : ∀ x : H, ‖x‖ = 1 → c ≤ (⟪T x, x⟫_ℂ).re) : c ≤ rayleighInf T := by
  rw [← subspaceRayleighInf_top]
  exact le_subspaceRayleighInf top_ne_bot fun x _ hx ↦ hc x hx
/-- For every `x : H`, `rayleighInf T * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re`. -/
theorem rayleighInf_mul_norm_sq_le_re_inner (T : H →L[ℂ] H) (x : H) :
    rayleighInf T * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  rw [← subspaceRayleighInf_top]; exact subspaceRayleighInf_mul_norm_sq_le Submodule.mem_top
/-- Loewner monotonicity of `rayleighInf` on nontrivial inner product spaces. -/
theorem rayleighInf_mono [Nontrivial H] {A B : H →L[ℂ] H}
    (hAB : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re) : rayleighInf A ≤ rayleighInf B :=
  le_rayleighInf_of_forall_re_inner_le B fun x hx ↦ (rayleighInf_le_re_inner A hx).trans (hAB x)
/-- Shifting `T` by `(c : ℂ) • 1` shifts `rayleighInf T` by `+ c` on nontrivial spaces. -/
theorem rayleighInf_add_smul [Nontrivial H] (T : H →L[ℂ] H) (c : ℝ) :
    rayleighInf (T + (c : ℂ) • (1 : H →L[ℂ] H)) = rayleighInf T + c := by
  rw [← subspaceRayleighInf_top, ← subspaceRayleighInf_top]
  exact subspaceRayleighInf_add_smul top_ne_bot T c

/-- Nonnegative real scaling of `rayleighInf`. -/
theorem rayleighInf_smul_of_nonneg (T : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) :
    rayleighInf ((c : ℂ) • T) = c * rayleighInf T := by
  by_cases hH : Nontrivial H
  · rcases hc.eq_or_lt with rfl | hpos
    · simp only [Complex.ofReal_zero, zero_smul, zero_mul, rayleighInf_def]
      obtain ⟨x₀, _, hx₀⟩ := exists_unit_mem_of_ne_bot (top_ne_bot (α := Submodule ℂ H))
      rw [show {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = (⟪(0 : H →L[ℂ] H) x, x⟫_ℂ).re} = {0} by
        ext r; simp only [zero_apply, inner_zero_left, Complex.zero_re, mem_ofPred_eq,
          mem_singleton_iff]; exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨x₀, hx₀, hr⟩⟩,
        csInf_singleton]
    · refine le_antisymm ?_ (le_rayleighInf_of_forall_re_inner_le _ fun x hx ↦ by
        rw [show (⟪((c : ℂ) • T) x, x⟫_ℂ).re = c * (⟪T x, x⟫_ℂ).re by
          rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]]
        exact mul_le_mul_of_nonneg_left (rayleighInf_le_re_inner T hx) hpos.le)
      rw [← div_le_iff₀' hpos]
      exact le_rayleighInf_of_forall_re_inner_le T fun x hx ↦ (div_le_iff₀' hpos).mpr <| by
        have hle := rayleighInf_le_re_inner ((c : ℂ) • T) hx
        have heq : (⟪((c : ℂ) • T) x, x⟫_ℂ).re = c * (⟪T x, x⟫_ℂ).re := by
          rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
        linarith
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    have hempty (A : H →L[ℂ] H) : {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = (⟪A x, x⟫_ℂ).re} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx; rw [Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx
    rw [rayleighInf_def, rayleighInf_def, hempty, hempty, Real.sInf_empty, mul_zero]

end Rayleigh

/-! ### Unitary invariance, Banach compactness, and compact perturbation invariance -/

section UnitaryInvariance

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Unitary conjugation preserves `essentialSpectrum ℂ T`. -/
theorem essentialSpectrum_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    essentialSpectrum ℂ (e.conjStarAlgEquiv T) = essentialSpectrum ℂ T := by
  ext μ; simp only [mem_essentialSpectrum_iff, not_iff_not]
  have heq : e.conjStarAlgEquiv T - μ • (1 : H' →L[ℂ] H') =
      ((e.toContinuousLinearEquiv : H →L[ℂ] H').comp (T - μ • 1)).comp
        (e.symm.toContinuousLinearEquiv : H' →L[ℂ] H) := by
    ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [heq]
  refine ⟨fun hF ↦ ?_,
    fun hF ↦ (hF.equiv_comp e.toContinuousLinearEquiv).comp_equiv e.symm.toContinuousLinearEquiv⟩
  have h1 := (hF.comp_equiv e.toContinuousLinearEquiv).equiv_comp e.symm.toContinuousLinearEquiv
  have hid : ((e.symm.toContinuousLinearEquiv : H' →L[ℂ] H).comp
      ((((e.toContinuousLinearEquiv : H →L[ℂ] H').comp (T - μ • 1)).comp
        (e.symm.toContinuousLinearEquiv : H' →L[ℂ] H)).comp
        (e.toContinuousLinearEquiv : H →L[ℂ] H'))) = T - μ • 1 := by ext x; simp
  rwa [hid] at h1

private lemma spectrum_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    spectrum ℂ (e.conjStarAlgEquiv T) = spectrum ℂ T :=
  AlgEquiv.spectrum_eq e.conjStarAlgEquiv.toAlgEquiv T
/-- Unitary conjugation preserves `discreteSpectrum ℂ T`. -/
theorem discreteSpectrum_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    discreteSpectrum ℂ (e.conjStarAlgEquiv T) = discreteSpectrum ℂ T := by
  rw [discreteSpectrum_def, discreteSpectrum_def, spectrum_conj, essentialSpectrum_conj]
/-- Unitary conjugation preserves `realSpectrum T`. -/
theorem realSpectrum_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    realSpectrum (e.conjStarAlgEquiv T) = realSpectrum T := by
  ext x; rw [mem_realSpectrum_iff, mem_realSpectrum_iff, spectrum_conj]
/-- Unitary conjugation preserves `realEssentialSpectrum T`. -/
theorem realEssentialSpectrum_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    realEssentialSpectrum (e.conjStarAlgEquiv T) = realEssentialSpectrum T := by
  ext x; rw [mem_realEssentialSpectrum_iff, mem_realEssentialSpectrum_iff, essentialSpectrum_conj]
/-- Unitary conjugation preserves `realDiscreteSpectrum T`. -/
theorem realDiscreteSpectrum_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    realDiscreteSpectrum (e.conjStarAlgEquiv T) = realDiscreteSpectrum T := by
  ext x; rw [mem_realDiscreteSpectrum_iff, mem_realDiscreteSpectrum_iff, discreteSpectrum_conj]
/-- Unitary conjugation preserves `essentialInf T`. -/
theorem essentialInf_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    essentialInf (e.conjStarAlgEquiv T) = essentialInf T := by
  rw [essentialInf_def, essentialInf_def, realEssentialSpectrum_conj]
/-- Unitary conjugation preserves `essentialSup T`. -/
theorem essentialSup_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    essentialSup (e.conjStarAlgEquiv T) = essentialSup T := by
  rw [essentialSup_def, essentialSup_def, realEssentialSpectrum_conj]

/-- Unitary conjugation preserves `rayleighInf T`. -/
theorem rayleighInf_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    rayleighInf (e.conjStarAlgEquiv T) = rayleighInf T := by
  rw [rayleighInf_def, rayleighInf_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨y, hy, hr⟩ ↦ ⟨e.symm y, by simpa using hy, hr ▸ ?_⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨e x, by simpa using hx, hr ▸ ?_⟩⟩
  · rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show ⟪e (T (e.symm y)), y⟫_ℂ = ⟪T (e.symm y), e.symm y⟫_ℂ by
        simpa using e.inner_map_map (T (e.symm y)) (e.symm y)]
  · rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.inner_map_map]

end UnitaryInvariance

section BanachCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- `realSpectrum T` is compact on any complex Banach space. -/
theorem isCompact_realSpectrum (T : E →L[ℂ] E) : IsCompact (realSpectrum T) :=
  Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage (spectrum.isCompact ℂ T)
/-- `realEssentialSpectrum T` is compact on any complex Banach space. -/
theorem isCompact_realEssentialSpectrum (T : E →L[ℂ] E) : IsCompact (realEssentialSpectrum T) :=
  Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage (isCompact_essentialSpectrum T)
/-- `realSpectrum T` is bounded below on any complex Banach space. -/
theorem bddBelow_realSpectrum (T : E →L[ℂ] E) : BddBelow (realSpectrum T) :=
  (isCompact_realSpectrum T).bddBelow
/-- `realSpectrum T` is bounded above on any complex Banach space. -/
theorem bddAbove_realSpectrum (T : E →L[ℂ] E) : BddAbove (realSpectrum T) :=
  (isCompact_realSpectrum T).bddAbove
/-- `realEssentialSpectrum T` is bounded below on any complex Banach space. -/
theorem bddBelow_realEssentialSpectrum (T : E →L[ℂ] E) : BddBelow (realEssentialSpectrum T) :=
  (isCompact_realEssentialSpectrum T).bddBelow
/-- `realEssentialSpectrum T` is bounded above on any complex Banach space. -/
theorem bddAbove_realEssentialSpectrum (T : E →L[ℂ] E) : BddAbove (realEssentialSpectrum T) :=
  (isCompact_realEssentialSpectrum T).bddAbove

/-- Compact perturbation invariance of `realEssentialSpectrum`. -/
theorem realEssentialSpectrum_add_of_isCompactOperator (T : E →L[ℂ] E) {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) : realEssentialSpectrum (T + K) = realEssentialSpectrum T := by
  ext x; rw [mem_realEssentialSpectrum_iff, mem_realEssentialSpectrum_iff,
    essentialSpectrum_add_of_isCompactOperator T hK]
/-- Compact perturbation invariance of `essentialInf`. -/
theorem essentialInf_add_of_isCompactOperator (T : E →L[ℂ] E) {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) : essentialInf (T + K) = essentialInf T := by
  rw [essentialInf_def, essentialInf_def, realEssentialSpectrum_add_of_isCompactOperator T hK]
/-- Compact perturbation invariance of `essentialSup`. -/
theorem essentialSup_add_of_isCompactOperator (T : E →L[ℂ] E) {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) : essentialSup (T + K) = essentialSup T := by
  rw [essentialSup_def, essentialSup_def, realEssentialSpectrum_add_of_isCompactOperator T hK]

/-- Shifting `T` by `(c : ℂ) • 1` shifts `essentialInf T` by `+ c` when
`realEssentialSpectrum T` is nonempty. -/
theorem essentialInf_add_smul {T : E →L[ℂ] E} (hne : (realEssentialSpectrum T).Nonempty) (c : ℝ) :
    essentialInf (T + (c : ℂ) • (1 : E →L[ℂ] E)) = essentialInf T + c := by
  rw [essentialInf_def, essentialInf_def, realEssentialSpectrum_add_smul]
  obtain ⟨m, hm⟩ := bddBelow_realEssentialSpectrum T
  have hbd : BddBelow ((· + c) '' realEssentialSpectrum T) :=
    ⟨m + c, by rintro _ ⟨x, hx, rfl⟩; exact add_le_add_left (hm hx) c⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ by linarith [csInf_le (bddBelow_realEssentialSpectrum T) hx])
  rw [← sub_le_iff_le_add]
  exact le_csInf hne fun x hx ↦ by linarith [csInf_le hbd ⟨x, hx, rfl⟩]

/-- Nonnegative real scaling of `essentialInf` on a complex Banach space. -/
theorem essentialInf_smul_of_nonneg (T : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c) :
    essentialInf ((c : ℂ) • T) = c * essentialInf T := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [Complex.ofReal_zero, zero_smul, zero_mul, essentialInf_def]
    by_cases hE : FiniteDimensional ℂ E
    · rw [show realEssentialSpectrum (0 : E →L[ℂ] E) = ∅ by
        ext x; rw [mem_realEssentialSpectrum_iff,
          essentialSpectrum_eq_empty_of_finiteDimensional]; simp, Real.sInf_empty]
    · rw [show realEssentialSpectrum (0 : E →L[ℂ] E) = {0} by
        ext x; rw [mem_realEssentialSpectrum_iff,
          essentialSpectrum_zero_of_not_finiteDimensional hE]; simp, csInf_singleton]
  · rw [essentialInf_def, essentialInf_def, realEssentialSpectrum_smul_of_ne_zero T hpos.ne']
    by_cases hne : (realEssentialSpectrum T).Nonempty
    · obtain ⟨m, hm⟩ := bddBelow_realEssentialSpectrum T
      have hbd : BddBelow ((c * ·) '' realEssentialSpectrum T) :=
        ⟨c * m, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hx) hpos.le⟩
      refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, hr⟩ ↦
        hr ▸ mul_le_mul_of_nonneg_left (csInf_le (bddBelow_realEssentialSpectrum T) hx) hpos.le)
      rw [← div_le_iff₀' hpos]
      exact le_csInf hne fun x hx ↦ (div_le_iff₀' hpos).mpr (csInf_le hbd ⟨x, hx, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sInf_empty, mul_zero]

end BanachCompactness

/-! ### Self-adjoint reality of spectra and extremal bounds -/

section SelfAdjointReality

attribute [local instance] realAlgebra realIsScalarTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectrum of a bounded self-adjoint operator on a complex Hilbert space is real. -/
theorem spectrum_subset_ofReal {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    spectrum ℂ T ⊆ Set.range ((↑) : ℝ → ℂ) := fun z hz ↦ ⟨z.re, (hT.mem_spectrum_eq_re hz).symm⟩
/-- The essential spectrum of a bounded self-adjoint operator is real. -/
theorem essentialSpectrum_subset_ofReal {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    essentialSpectrum ℂ T ⊆ Set.range ((↑) : ℝ → ℂ) :=
  (essentialSpectrum_subset_spectrum T).trans (spectrum_subset_ofReal hT)
/-- The discrete spectrum of a bounded self-adjoint operator is real. -/
theorem discreteSpectrum_subset_ofReal {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    discreteSpectrum ℂ T ⊆ Set.range ((↑) : ℝ → ℂ) :=
  (discreteSpectrum_subset_spectrum T).trans (spectrum_subset_ofReal hT)

private lemma ofReal_image_preimage_eq {S : Set ℂ} (hS : S ⊆ Set.range ((↑) : ℝ → ℂ)) :
    ((↑) : ℝ → ℂ) '' {x : ℝ | (x : ℂ) ∈ S} = S := by
  ext z; simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ let ⟨x, hxz⟩ := hS hz; ⟨x, hxz.symm ▸ hz, hxz⟩⟩

/-- The image of `realSpectrum T` under `ℝ → ℂ` is `spectrum ℂ T` for self-adjoint `T`. -/
theorem ofReal_image_realSpectrum {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((↑) : ℝ → ℂ) '' realSpectrum T = spectrum ℂ T :=
  ofReal_image_preimage_eq (spectrum_subset_ofReal hT)
/-- The image of `realEssentialSpectrum T` under `ℝ → ℂ` is `essentialSpectrum ℂ T`. -/
theorem ofReal_image_realEssentialSpectrum {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((↑) : ℝ → ℂ) '' realEssentialSpectrum T = essentialSpectrum ℂ T :=
  ofReal_image_preimage_eq (essentialSpectrum_subset_ofReal hT)
/-- The image of `realDiscreteSpectrum T` under `ℝ → ℂ` is `discreteSpectrum ℂ T`. -/
theorem ofReal_image_realDiscreteSpectrum {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((↑) : ℝ → ℂ) '' realDiscreteSpectrum T = discreteSpectrum ℂ T :=
  ofReal_image_preimage_eq (discreteSpectrum_subset_ofReal hT)

/-- On a nontrivial complex Hilbert space, `realSpectrum T` is nonempty for self-adjoint `T`. -/
theorem realSpectrum_nonempty [Nontrivial H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (realSpectrum T).Nonempty := by
  obtain ⟨z, hz⟩ := spectrum.nonempty T
  rw [← ofReal_image_realSpectrum hT] at hz; obtain ⟨x, hx, _⟩ := hz; exact ⟨x, hx⟩

/-- On an infinite-dimensional complex Hilbert space, `realEssentialSpectrum T` is nonempty. -/
theorem realEssentialSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : (realEssentialSpectrum T).Nonempty := by
  obtain ⟨z, hz⟩ := essentialSpectrum_nonempty hH T
  rw [← ofReal_image_realEssentialSpectrum hT] at hz; obtain ⟨x, hx, _⟩ := hz; exact ⟨x, hx⟩

/-- `essentialInf T` is the least element of `realEssentialSpectrum T`. -/
theorem isLeast_realEssentialSpectrum_essentialInf (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsLeast (realEssentialSpectrum T) (essentialInf T) :=
  ⟨(isCompact_realEssentialSpectrum T).isClosed.csInf_mem
      (realEssentialSpectrum_nonempty hH hT) (bddBelow_realEssentialSpectrum T),
    fun _ hx ↦ csInf_le (bddBelow_realEssentialSpectrum T) hx⟩

/-- `essentialSup T` is the greatest element of `realEssentialSpectrum T`. -/
theorem isGreatest_realEssentialSpectrum_essentialSup (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsGreatest (realEssentialSpectrum T) (essentialSup T) :=
  ⟨(isCompact_realEssentialSpectrum T).isClosed.csSup_mem
      (realEssentialSpectrum_nonempty hH hT) (bddAbove_realEssentialSpectrum T),
    fun _ hx ↦ le_csSup (bddAbove_realEssentialSpectrum T) hx⟩

omit [CompleteSpace H] in
private lemma realSpectrum_eq_spectrum_real_aux (T : H →L[ℂ] H) :
    realSpectrum T = spectrum ℝ T := by
  ext x; rw [mem_realSpectrum_iff, spectrum.mem_iff, spectrum.mem_iff,
    IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) x]; rfl

/-- On a nontrivial complex Hilbert space, `rayleighInf T` is the least element of `realSpectrum T`
for any bounded self-adjoint operator `T`. -/
theorem isLeast_realSpectrum_rayleighInf [Nontrivial H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : IsLeast (realSpectrum T) (rayleighInf T) := by
  have hleast : IsLeast (realSpectrum T) (sInf (realSpectrum T)) :=
    ⟨(isCompact_realSpectrum T).isClosed.csInf_mem (realSpectrum_nonempty hT)
      (bddBelow_realSpectrum T), fun _ hx ↦ csInf_le (bddBelow_realSpectrum T) hx⟩
  set m := sInf (realSpectrum T)
  have hm_le : m ≤ rayleighInf T :=
    le_rayleighInf_of_forall_re_inner_le T fun x hx ↦ by
      have hσ : spectrum ℝ T ⊆ Set.Ici m := fun r hr ↦
        hleast.2 (by rwa [realSpectrum_eq_spectrum_real_aux T])
      simpa [hx] using le_re_inner_of_spectrum_subset_Ici T hT hσ x
  have hray_le : rayleighInf T ≤ m := by
    set c := rayleighInf T
    have hc_sym : (algebraMap ℝ (H →L[ℂ] H) c).IsSymmetric := fun x y ↦ by
      change ⟪(algebraMap ℝ (H →L[ℂ] H) c) x, y⟫_ℂ = ⟪x, (algebraMap ℝ (H →L[ℂ] H) c) y⟫_ℂ
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) c, Algebra.algebraMap_eq_smul_one]
      simp only [smul_apply, ContinuousLinearMap.one_def, id_apply, Complex.coe_algebraMap,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hpos : (T - algebraMap ℝ (H →L[ℂ] H) c).IsPositive := by
      refine isPositive_of_lowerFormBoundOn_top
        ((isSelfAdjoint_iff_isSymmetric.mp hT).sub hc_sym) ?_
      rw [lowerFormBoundOn_iff]; intro x _
      have hx := rayleighInf_mul_norm_sq_le_re_inner T x
      simp only [sub_apply, inner_sub_left, map_sub, re_inner_algebraMap_apply,
        RCLike.re_eq_complex_re]
      linarith
    have hsub : 0 ≤ T - algebraMap ℝ (H →L[ℂ] H) c :=
      sub_nonneg.mpr (ContinuousLinearMap.le_def.mpr hpos)
    have hm_mem : m - c ∈ spectrum ℝ (T - algebraMap ℝ (H →L[ℂ] H) c) := by
      have hm_spec : m ∈ spectrum ℝ T := (realSpectrum_eq_spectrum_real_aux T) ▸ hleast.1
      rw [spectrum.mem_iff] at hm_spec ⊢
      have heq : algebraMap ℝ (H →L[ℂ] H) (m - c) - (T - algebraMap ℝ (H →L[ℂ] H) c) =
          algebraMap ℝ (H →L[ℂ] H) m - T := by rw [map_sub]; abel
      rwa [heq]
    linarith [spectrum_nonneg_of_nonneg hsub hm_mem]
  have heq : rayleighInf T = m := le_antisymm hray_le hm_le
  rwa [heq]

/-- For self-adjoint `T` on an infinite-dimensional complex Hilbert space,
`rayleighInf T ≤ essentialInf T`. -/
theorem rayleighInf_le_essentialInf (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : rayleighInf T ≤ essentialInf T := by
  have : Nontrivial H := by
    by_contra h; exact hH (have := not_nontrivial_iff_subsingleton.mp h; inferInstance)
  exact (isLeast_realSpectrum_rayleighInf hT).2 (realEssentialSpectrum_subset_realSpectrum T
    (isLeast_realEssentialSpectrum_essentialInf hH hT).1)

end SelfAdjointReality

/-! ### Below-threshold spectral subspaces and quadratic-form bounds -/

section SpectralSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral subspace of self-adjoint `T` strictly below `a`: range of `E((-∞, a))`. -/
def spectralSubspaceBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) : Submodule ℂ H :=
  ((T.realSpectralPVM hT).proj (Set.Iio a) measurableSet_Iio).range
/-- Definitional unfolding of `ContinuousLinearMap.spectralSubspaceBelow`. -/
theorem spectralSubspaceBelow_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    spectralSubspaceBelow T hT a =
      ((T.realSpectralPVM hT).proj (Set.Iio a) measurableSet_Iio).range := (rfl)
@[simp] theorem mem_spectralSubspaceBelow_iff (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ)
    (x : H) : x ∈ spectralSubspaceBelow T hT a ↔
      (T.realSpectralPVM hT).proj (Set.Iio a) measurableSet_Iio x = x :=
  (T.realSpectralPVM hT).mem_range_proj_iff measurableSet_Iio x

/-- Spectral subspace of self-adjoint `T` at or below `a`: range of `E((-∞, a])`. -/
def spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) : Submodule ℂ H :=
  ((T.realSpectralPVM hT).proj (Set.Iic a) measurableSet_Iic).range
/-- Definitional unfolding of `ContinuousLinearMap.spectralSubspaceLE`. -/
theorem spectralSubspaceLE_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    spectralSubspaceLE T hT a =
      ((T.realSpectralPVM hT).proj (Set.Iic a) measurableSet_Iic).range := (rfl)
@[simp] theorem mem_spectralSubspaceLE_iff (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ)
    (x : H) : x ∈ spectralSubspaceLE T hT a ↔
      (T.realSpectralPVM hT).proj (Set.Iic a) measurableSet_Iic x = x :=
  (T.realSpectralPVM hT).mem_range_proj_iff measurableSet_Iic x

/-- `spectralSubspaceBelow T hT` is monotone in the threshold `a`. -/
theorem spectralSubspaceBelow_mono (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {a b : ℝ}
    (hab : a ≤ b) : spectralSubspaceBelow T hT a ≤ spectralSubspaceBelow T hT b :=
  (T.realSpectralPVM hT).range_proj_mono (Set.Iio_subset_Iio hab)
    measurableSet_Iio measurableSet_Iio
/-- `spectralSubspaceLE T hT` is monotone in the threshold `a`. -/
theorem spectralSubspaceLE_mono (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {a b : ℝ}
    (hab : a ≤ b) : spectralSubspaceLE T hT a ≤ spectralSubspaceLE T hT b :=
  (T.realSpectralPVM hT).range_proj_mono (Set.Iic_subset_Iic.mpr hab)
    measurableSet_Iic measurableSet_Iic
/-- `spectralSubspaceBelow T hT a ≤ spectralSubspaceLE T hT a`. -/
theorem spectralSubspaceBelow_le_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) : spectralSubspaceBelow T hT a ≤ spectralSubspaceLE T hT a :=
  (T.realSpectralPVM hT).range_proj_mono Set.Iio_subset_Iic_self measurableSet_Iio measurableSet_Iic

private lemma isClosed_range_proj (P : TauCeti.ProjValMeasure ℝ H) {B : Set ℝ}
    (hB : MeasurableSet B) : IsClosed ((P.proj B hB).range : Set H) := by
  have heq : ((P.proj B hB).range : Set H) =
      ((ContinuousLinearMap.id ℂ H - P.proj B hB).ker : Set H) := by
    ext x
    change x ∈ (P.proj B hB).range ↔ (ContinuousLinearMap.id ℂ H - P.proj B hB) x = 0
    rw [P.mem_range_proj_iff hB, sub_apply, id_apply, sub_eq_zero, eq_comm]
  rw [heq]; exact (ContinuousLinearMap.id ℂ H - P.proj B hB).isClosed_ker

/-- `spectralSubspaceBelow T hT a` is closed in `H`. -/
theorem isClosed_spectralSubspaceBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    IsClosed (spectralSubspaceBelow T hT a : Set H) :=
  isClosed_range_proj (T.realSpectralPVM hT) measurableSet_Iio
/-- `spectralSubspaceLE T hT a` is closed in `H`. -/
theorem isClosed_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    IsClosed (spectralSubspaceLE T hT a : Set H) :=
  isClosed_range_proj (T.realSpectralPVM hT) measurableSet_Iic

private lemma mapsTo_range_realSpectralPVM_proj (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (B : Set ℝ) (hB : MeasurableSet B) :
    MapsTo T ((T.realSpectralPVM hT).proj B hB).range
      ((T.realSpectralPVM hT).proj B hB).range := fun x hx ↦ by
  have := hT.isStarNormal
  rw [SetLike.mem_coe, (T.realSpectralPVM hT).mem_range_proj_iff hB] at hx ⊢
  have hcomm : Commute T ((T.realSpectralPVM hT).proj B hB) := by
    rw [realSpectralPVM_proj T hT B hB]
    exact (T.forall_commute_spectralPVM_proj_iff T).mpr (Commute.refl T) _ _
  exact (DFunLike.congr_fun hcomm.eq x).symm.trans
    (by change T ((T.realSpectralPVM hT).proj B hB x) = T x; rw [hx])

/-- `T` leaves `spectralSubspaceBelow T hT a` invariant. -/
theorem mapsTo_spectralSubspaceBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    MapsTo T (spectralSubspaceBelow T hT a) (spectralSubspaceBelow T hT a) :=
  mapsTo_range_realSpectralPVM_proj T hT (Set.Iio a) measurableSet_Iio
/-- `T` leaves `spectralSubspaceLE T hT a` invariant. -/
theorem mapsTo_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    MapsTo T (spectralSubspaceLE T hT a) (spectralSubspaceLE T hT a) :=
  mapsTo_range_realSpectralPVM_proj T hT (Set.Iic a) measurableSet_Iic

private lemma orthogonal_range_proj (P : TauCeti.ProjValMeasure ℝ H) {B : Set ℝ}
    (hB : MeasurableSet B) : (P.proj B hB).rangeᗮ = (P.proj Bᶜ hB.compl).range := by
  ext x
  rw [Submodule.mem_orthogonal, P.mem_range_proj_iff hB.compl, P.proj_compl B hB,
    sub_apply, id_apply, sub_eq_self]
  refine ⟨fun h ↦ (inner_self_eq_zero (𝕜 := ℂ)).mp ?_, fun h0 y hy ↦ ?_⟩
  · have hsym : ⟪P.proj B hB (P.proj B hB x), x⟫_ℂ = ⟪P.proj B hB x, P.proj B hB x⟫_ℂ :=
      (P.isSelfAdjoint_proj B hB).isSymmetric (P.proj B hB x) x
    rw [P.proj_apply_proj] at hsym; rw [← hsym]; exact h (P.proj B hB x) ⟨x, rfl⟩
  · obtain ⟨u, rfl⟩ := hy
    have hsym : ⟪P.proj B hB u, x⟫_ℂ = ⟪u, P.proj B hB x⟫_ℂ :=
      (P.isSelfAdjoint_proj B hB).isSymmetric u x
    change ⟪P.proj B hB u, x⟫_ℂ = 0; rw [hsym, h0, inner_zero_right]

/-- The orthogonal complement of `spectralSubspaceBelow T hT a` is the range of `E([a, ∞))`. -/
theorem orthogonal_spectralSubspaceBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    (spectralSubspaceBelow T hT a)ᗮ =
      ((T.realSpectralPVM hT).proj (Set.Ici a) measurableSet_Ici).range := by
  rw [spectralSubspaceBelow_def, orthogonal_range_proj]
  exact congrArg (fun f : H →L[ℂ] H ↦ f.range)
    ((T.realSpectralPVM hT).proj_congr Set.compl_Iio measurableSet_Iio.compl measurableSet_Ici)

/-- The orthogonal complement of `spectralSubspaceLE T hT a` is the range of `E((a, ∞))`. -/
theorem orthogonal_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    (spectralSubspaceLE T hT a)ᗮ =
      ((T.realSpectralPVM hT).proj (Set.Ioi a) measurableSet_Ioi).range := by
  rw [spectralSubspaceLE_def, orthogonal_range_proj]
  exact congrArg (fun f : H →L[ℂ] H ↦ f.range)
    ((T.realSpectralPVM hT).proj_congr Set.compl_Iic measurableSet_Iic.compl measurableSet_Ioi)

private lemma diagMeasure_isFinite (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) :
    have := hT.isStarNormal; IsFiniteMeasure (T.diagMeasure x) := by
  have := hT.isStarNormal; dsimp only; rw [← T.spectralPVM_diag x]; infer_instance

private lemma integrable_re_diagMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) :
    have := hT.isStarNormal
    Integrable (fun z : spectrum ℂ T ↦ (z : ℂ).re) (T.diagMeasure x) := by
  have := hT.isStarNormal; dsimp only
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact ℂ T)
  have : IsFiniteMeasure (T.diagMeasure x) := diagMeasure_isFinite T hT x
  exact (Complex.continuous_re.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma re_inner_eq_integral_diagMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) :
    have := hT.isStarNormal
    (⟪T x, x⟫_ℂ).re = ∫ z : spectrum ℂ T, (z : ℂ).re ∂(T.diagMeasure x) := by
  have := hT.isStarNormal; dsimp only
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact ℂ T)
  have : IsFiniteMeasure (T.diagMeasure x) := diagMeasure_isFinite T hT x
  rw [show ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ from (isSelfAdjoint_iff_isSymmetric.mp hT) x x]
  have hint : ⟪x, T x⟫_ℂ = ∫ z : spectrum ℂ T, (z : ℂ) ∂(T.diagMeasure x) :=
    calc ⟪x, T x⟫_ℂ = ⟪x, T.borelCalculus T.spectrumId x⟫_ℂ := by rw [T.borelCalculus_spectrumId]
      _ = ∫ z : spectrum ℂ T, T.spectrumId z ∂(T.diagMeasure x) :=
        T.inner_borelCalculus_self T.spectrumId x
      _ = ∫ z : spectrum ℂ T, (z : ℂ) ∂(T.diagMeasure x) :=
        integral_congr_ae (Eventually.of_forall fun z ↦ T.spectrumId_apply z)
  rw [hint]
  exact (Complex.reCLM.integral_comp_comm
    (continuous_subtypeVal.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm

private lemma diagMeasure_ae_mem_of_mem_range_proj (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {B : Set ℝ} (hB : MeasurableSet B) {x : H}
    (hx : x ∈ ((T.realSpectralPVM hT).proj B hB).range) :
    have := hT.isStarNormal
    ∀ᵐ z : spectrum ℂ T ∂(T.diagMeasure x), (z : ℂ).re ∈ B := by
  have := hT.isStarNormal; dsimp only
  have hzero : (T.realSpectralPVM hT).diag x Bᶜ = 0 :=
    ((T.realSpectralPVM hT).proj_apply_eq_self_iff_diag_compl_eq_zero hB x).mp
      (((T.realSpectralPVM hT).mem_range_proj_iff hB x).mp hx)
  have hκ : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  rw [realSpectralPVM_diag T hT x, Measure.map_apply hκ hB.compl] at hzero
  rw [ae_iff]; exact hzero

private lemma diagMeasure_real_univ_eq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) :
    have := hT.isStarNormal; (T.diagMeasure x).real Set.univ = ‖x‖ ^ 2 := by
  have := hT.isStarNormal; dsimp only
  rw [← T.spectralPVM_diag x]; exact T.spectralPVM.diag_real_univ x

private lemma re_inner_le_of_mem_range_proj (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {B : Set ℝ} (hB : MeasurableSet B) {a : ℝ} (hBa : ∀ t ∈ B, t ≤ a) {x : H}
    (hx : x ∈ ((T.realSpectralPVM hT).proj B hB).range) :
    (⟪T x, x⟫_ℂ).re ≤ a * ‖x‖ ^ 2 := by
  have := hT.isStarNormal; have : IsFiniteMeasure (T.diagMeasure x) := diagMeasure_isFinite T hT x
  rw [re_inner_eq_integral_diagMeasure T hT x]
  calc ∫ z : spectrum ℂ T, (z : ℂ).re ∂(T.diagMeasure x)
      ≤ ∫ _ : spectrum ℂ T, a ∂(T.diagMeasure x) :=
        integral_mono_ae (integrable_re_diagMeasure T hT x) (integrable_const a)
          ((diagMeasure_ae_mem_of_mem_range_proj T hT hB hx).mono fun _ hz ↦ hBa _ hz)
    _ = a * ‖x‖ ^ 2 := by
        rw [integral_const, smul_eq_mul, diagMeasure_real_univ_eq T hT x, mul_comm]

private lemma le_re_inner_of_mem_range_proj (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {B : Set ℝ} (hB : MeasurableSet B) {a : ℝ} (haB : ∀ t ∈ B, a ≤ t) {x : H}
    (hx : x ∈ ((T.realSpectralPVM hT).proj B hB).range) :
    a * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  have := hT.isStarNormal; have : IsFiniteMeasure (T.diagMeasure x) := diagMeasure_isFinite T hT x
  rw [re_inner_eq_integral_diagMeasure T hT x]
  calc a * ‖x‖ ^ 2 = ∫ _ : spectrum ℂ T, a ∂(T.diagMeasure x) := by
        rw [integral_const, smul_eq_mul, diagMeasure_real_univ_eq T hT x, mul_comm]
    _ ≤ ∫ z : spectrum ℂ T, (z : ℂ).re ∂(T.diagMeasure x) :=
        integral_mono_ae (integrable_const a) (integrable_re_diagMeasure T hT x)
          ((diagMeasure_ae_mem_of_mem_range_proj T hT hB hx).mono fun _ hz ↦ haB _ hz)

/-- Quadratic-form upper bound on `spectralSubspaceBelow T hT a`. -/
theorem re_inner_le_of_mem_spectralSubspaceBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) {x : H} (hx : x ∈ spectralSubspaceBelow T hT a) :
    (⟪T x, x⟫_ℂ).re ≤ a * ‖x‖ ^ 2 :=
  re_inner_le_of_mem_range_proj T hT measurableSet_Iio (fun _ ht ↦ le_of_lt ht) hx

/-- Strict quadratic-form upper bound on `spectralSubspaceBelow T hT a` for nonzero vectors. -/
theorem re_inner_lt_of_mem_spectralSubspaceBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) {x : H} (hx : x ∈ spectralSubspaceBelow T hT a) (hx0 : x ≠ 0) :
    (⟪T x, x⟫_ℂ).re < a * ‖x‖ ^ 2 := by
  have := hT.isStarNormal; have : IsFiniteMeasure (T.diagMeasure x) := diagMeasure_isFinite T hT x
  rw [re_inner_eq_integral_diagMeasure T hT x]
  have hint_re := integrable_re_diagMeasure T hT x
  have hae : ∀ᵐ z : spectrum ℂ T ∂(T.diagMeasure x), 0 < a - (z : ℂ).re :=
    (diagMeasure_ae_mem_of_mem_range_proj T hT measurableSet_Iio hx).mono fun _ hz ↦ sub_pos.mpr hz
  have hsupp : (T.diagMeasure x) (Function.support fun z : spectrum ℂ T ↦ a - (z : ℂ).re) =
      (T.diagMeasure x) Set.univ := measure_congr <| by
    filter_upwards [hae] with z hz; simp [hz.ne']
  have hpos : 0 < ∫ z : spectrum ℂ T, (a - (z : ℂ).re) ∂(T.diagMeasure x) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ h ↦ h.le)
      ((integrable_const a).sub hint_re), hsupp, ← T.spectralPVM_diag x, T.spectralPVM.diag_univ x]
    exact pos_iff_ne_zero.mpr (pow_ne_zero 2 (by simp [hx0]))
  rw [integral_sub (integrable_const a) hint_re, integral_const, smul_eq_mul,
    diagMeasure_real_univ_eq T hT x] at hpos
  linarith

/-- Quadratic-form upper bound on `spectralSubspaceLE T hT a`. -/
theorem re_inner_le_of_mem_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) {x : H} (hx : x ∈ spectralSubspaceLE T hT a) :
    (⟪T x, x⟫_ℂ).re ≤ a * ‖x‖ ^ 2 :=
  re_inner_le_of_mem_range_proj T hT measurableSet_Iic (fun _ ht ↦ ht) hx

/-- Quadratic-form lower bound on `(spectralSubspaceBelow T hT a)ᗮ`. -/
theorem le_re_inner_of_mem_orthogonal_spectralSubspaceBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) {x : H} (hx : x ∈ (spectralSubspaceBelow T hT a)ᗮ) :
    a * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  rw [orthogonal_spectralSubspaceBelow] at hx
  exact le_re_inner_of_mem_range_proj T hT measurableSet_Ici (fun _ ht ↦ ht) hx

/-- Quadratic-form lower bound on `(spectralSubspaceLE T hT a)ᗮ`. -/
theorem le_re_inner_of_mem_orthogonal_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) {x : H} (hx : x ∈ (spectralSubspaceLE T hT a)ᗮ) :
    a * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  rw [orthogonal_spectralSubspaceLE] at hx
  exact le_re_inner_of_mem_range_proj T hT measurableSet_Ioi (fun _ ht ↦ le_of_lt ht) hx

end SpectralSubspace

/-! ### Weyl orthonormal sequence criterion -/

section WeylCriterion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Weyl criterion (sufficiency, general bounded operators)**: if there exists an orthonormal
sequence `u : ℕ → H` with `‖T (u n) - μ • u n‖ → 0`, then `μ ∈ essentialSpectrum ℂ T`. -/
theorem mem_essentialSpectrum_of_exists_orthonormal_tendsto (T : H →L[ℂ] H) (μ : ℂ)
    (h : ∃ u : ℕ → H, Orthonormal ℂ u ∧
      Tendsto (fun n ↦ ‖T (u n) - μ • u n‖) atTop (𝓝 0)) :
    μ ∈ essentialSpectrum ℂ T := by
  obtain ⟨u, hu, ht⟩ := h
  rw [mem_essentialSpectrum_iff]; intro hF
  obtain ⟨S, hSA, -⟩ := (TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one).mp hF
  let K : H →L[ℂ] H := 1 - S.comp (T - μ • 1)
  have hK : IsCompactOperator K := by
    rw [show K = -(S.comp (T - μ • 1) - 1) by dsimp [K]; abel]
    simpa only [FunLike.coe_neg] using hSA.neg
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ := (hK.isCompact_closure_image_closedBall 1).tendsto_subseq
    fun n ↦ subset_closure ⟨u n, by simp [Metric.mem_closedBall, hu.1 n], rfl⟩
  have hSA_lim : Tendsto (fun n ↦ S ((T - μ • 1) (u (φ n)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ ‖S‖ * ‖T (u (φ n)) - μ • u (φ n)‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ (S.le_opNorm _).trans_eq (by simp)) ?_
    simpa using (tendsto_const_nhds (x := ‖S‖)).mul (ht.comp hφ_mono.tendsto_atTop)
  have hu_lim : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 y) :=
    ((hφ_lim.add hSA_lim).congr fun n ↦ by
      change (u (φ n) - S ((T - μ • 1) (u (φ n)))) + S ((T - μ • 1) (u (φ n))) = u (φ n)
      abel).trans (by rw [add_zero])
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq 1 zero_lt_one
  have hlt : ‖u (φ N) - u (φ (N + 1))‖ < 1 := by
    simpa [dist_eq_norm] using hN N le_rfl (N + 1) (Nat.le_succ N)
  have hdist_sq : ‖u (φ N) - u (φ (N + 1))‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hu.1 (φ N), hu.1 (φ (N + 1)),
      hu.2 (hφ_mono (Nat.lt_succ_self N)).ne]; simp; norm_num
  nlinarith [norm_nonneg (u (φ N) - u (φ (N + 1)))]

private lemma exists_orthonormal_in_infiniteDimensional_closed_subspace
    (V : Submodule ℂ H) (hV_closed : IsClosed (V : Set H)) (hV_inf : ¬ FiniteDimensional ℂ V) :
    ∃ u : ℕ → H, Orthonormal ℂ u ∧ ∀ n, u n ∈ V := by
  have : CompleteSpace V := hV_closed.completeSpace_coe
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ V
  have hw_inf : Infinite w := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    have hsp_fin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hcl := (Submodule.span ℂ (Set.range b)).isClosed_of_finiteDimensional
    have hsp_top : Submodule.span ℂ (Set.range b) = ⊤ :=
      hcl.submodule_topologicalClosure_eq.symm.trans b.dense_span
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := hsp_top ▸ hsp_fin
    exact hV_inf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := V)))
  let e : ℕ ↪ w := Infinite.natEmbedding w
  exact ⟨fun n ↦ (b (e n) : H), ⟨fun n ↦ by simpa [Submodule.norm_coe] using b.orthonormal.1 (e n),
    fun {_ _} hmn ↦ b.orthonormal.2 (e.injective.ne hmn)⟩, fun n ↦ (b (e n)).property⟩

private lemma exists_seq_accPt_realSpectrum {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {lam r₀ : ℝ}
    (hr₀ : 0 < r₀) (hacc : AccPt (lam : ℂ) (𝓟 (spectrum ℂ T))) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ realSpectrum T ∧ s n ≠ lam) ∧
      (∀ n, |s n - lam| < r₀ / 2) ∧
      (∀ n, |s (n + 1) - lam| < min (|s n - lam| / 2) (1 / ((n : ℝ) + 2))) := by
  have hex : ∀ δ : ℝ, 0 < δ → ∃ s : ℝ, s ∈ realSpectrum T ∧ s ≠ lam ∧ |s - lam| < δ := by
    intro δ hδ
    obtain ⟨z, ⟨hz_ne, hz_spec⟩, hz_ball⟩ :=
      ((accPt_iff_frequently.mp hacc).and_eventually (Metric.ball_mem_nhds (lam : ℂ) hδ)).exists
    refine ⟨z.re, by rwa [mem_realSpectrum_iff, ← hT.mem_spectrum_eq_re hz_spec],
      fun heq ↦ hz_ne (by rw [hT.mem_spectrum_eq_re hz_spec, heq]), ?_⟩
    have hdist : dist z (lam : ℂ) < δ := Metric.mem_ball.mp hz_ball
    rwa [hT.mem_spectrum_eq_re hz_spec, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hdist
  let P := {x : ℝ // x ∈ realSpectrum T ∧ x ≠ lam ∧ |x - lam| < r₀ / 2}
  let step (n : ℕ) (p : P) :
      {x : ℝ // (x ∈ realSpectrum T ∧ x ≠ lam ∧ |x - lam| < r₀ / 2) ∧
        |x - lam| < min (|p.val - lam| / 2) (1 / ((n : ℝ) + 2))} := by
    have hd : 0 < min (|p.val - lam| / 2) (1 / ((n : ℝ) + 2)) :=
      lt_min (half_pos (abs_pos.mpr (sub_ne_zero.mpr p.property.2.1))) (by positivity)
    have hspec := Classical.choose_spec (hex _ hd)
    exact ⟨_, ⟨hspec.1, hspec.2.1, by
      linarith [hspec.2.2.trans_le (min_le_left _ _), p.property.2.2, abs_nonneg (p.val -
          lam)]⟩, hspec.2.2⟩
  let seq : ℕ → P :=
    Nat.rec (⟨_, Classical.choose_spec (hex (r₀ / 2) (half_pos hr₀))⟩)
      fun n p ↦ ⟨(step n p).val, (step n p).property.1⟩
  exact ⟨fun n ↦ (seq n).val, fun n ↦ ⟨(seq n).property.1, (seq n).property.2.1⟩, fun n ↦
      (seq n).property.2.2,
    fun n ↦ (step n (seq n)).property.2⟩

private lemma exists_orthonormal_mem_range_proj_tendsto_of_mem_realEssentialSpectrum
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {lam : ℝ}
    (hlam : lam ∈ realEssentialSpectrum T) {U : Set ℝ} (hU : IsOpen U) (hlamU : lam ∈ U) :
    ∃ u : ℕ → H, Orthonormal ℂ u ∧
      (∀ n, u n ∈ ((T.realSpectralPVM hT).proj U hU.measurableSet).range) ∧
      Tendsto (fun n ↦ ‖T (u n) - (lam : ℂ) • u n‖) atTop (𝓝 0) := by
  have := hT.isStarNormal
  have hspec : (lam : ℂ) ∈ spectrum ℂ T := essentialSpectrum_subset_spectrum T hlam
  by_cases hfin : FiniteDimensional ℂ (T - (lam : ℂ) • (1 : H →L[ℂ] H)).ker
  · have hacc : AccPt (lam : ℂ) (𝓟 (spectrum ℂ T)) := by
      by_contra hiso
      exact ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hT).mpr
        ⟨hspec, hiso, hfin⟩).2 hlam
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU lam hlamU
    obtain ⟨s, hs, hs_r0, hs_succ⟩ := exists_seq_accPt_realSpectrum hT hr₀_pos hacc
    have hs_half : ∀ {m n}, m < n → |s n - lam| < |s m - lam| / 2 := by
      intro m n hmn; induction hmn with
      | refl => exact (hs_succ m).trans_le (min_le_left _ _)
      | @step k _ ih => linarith [(hs_succ k).trans_le (min_le_left _ _), abs_nonneg (s k - lam)]
    let B : ℕ → Set ℝ := fun n ↦ Metric.ball (s n) (|s n - lam| / 4)
    have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isOpen_ball.measurableSet
    have hB_sub_U : ∀ n, B n ⊆ U := fun n x hx ↦ hr₀_sub <| by
      rw [Metric.mem_ball, Real.dist_eq] at hx ⊢; linarith [abs_sub_le x (s n) lam, hs_r0 n]
    have hB_disj : Pairwise (Disjoint on B) := by
      intro m n hmn
      wlog hlt : m < n generalizing m n
      · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
      rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
      rw [Metric.mem_ball, Real.dist_eq] at hxm hxn
      have hlo := abs_sub_le (s m) x lam; rw [abs_sub_comm (s m) x] at hlo
      linarith [abs_sub_le x (s n) lam, hs_half hlt, abs_nonneg (s m - lam)]
    have hP_ne : ∀ n, (T.realSpectralPVM hT).proj (B n) (hB_meas n) ≠ 0 := fun n ↦ by
      rw [realSpectralPVM_proj T hT (B n) (hB_meas n)]
      refine T.spectralPVM_proj_ne_zero
        (Metric.isOpen_ball.preimage (Complex.continuous_re.comp continuous_subtypeVal))
        ⟨⟨(s n : ℂ), (hs n).1⟩, ?_⟩
      change dist ((s n : ℂ).re) (s n) < |s n - lam| / 4
      rw [Complex.ofReal_re, dist_self]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hs n).2)) (by norm_num)
    have hv_ex : ∀ n, ∃ v : H, (T.realSpectralPVM hT).proj (B n) (hB_meas n) v ≠ 0 := fun n ↦ by
      by_contra hall; push Not at hall; exact hP_ne n (ContinuousLinearMap.ext hall)
    choose v hv using hv_ex
    let w : ℕ → H := fun n ↦ (T.realSpectralPVM hT).proj (B n) (hB_meas n) (v n)
    let u : ℕ → H := fun n ↦ ((‖w n‖⁻¹ : ℝ) : ℂ) • w n
    have hu_mem_B : ∀ n, u n ∈ ((T.realSpectralPVM hT).proj (B n) (hB_meas n)).range := fun n ↦
      Submodule.smul_mem _ _ ⟨v n, rfl⟩
    have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
      change ‖((‖w n‖⁻¹ : ℝ) : ℂ) • w n‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv n))]
    have hu_orth : Orthonormal ℂ u := ⟨hu_norm, fun {m n} hmn ↦ by
      change ⟪u m, u n⟫_ℂ = 0
      have hm := ((T.realSpectralPVM hT).mem_range_proj_iff (hB_meas m) (u m)).mp (hu_mem_B m)
      have hn := ((T.realSpectralPVM hT).mem_range_proj_iff (hB_meas n) (u n)).mp (hu_mem_B n)
      have hsym : ⟪(T.realSpectralPVM hT).proj (B m) (hB_meas m) (u m),
            (T.realSpectralPVM hT).proj (B n) (hB_meas n) (u n)⟫_ℂ =
          ⟪u m, (T.realSpectralPVM hT).proj (B m) (hB_meas m)
            ((T.realSpectralPVM hT).proj (B n) (hB_meas n) (u n))⟫_ℂ :=
        ((T.realSpectralPVM hT).isSelfAdjoint_proj (B m) (hB_meas m)).isSymmetric (u m) _
      rw [← hm, ← hn, hsym, ← mul_apply_eq_comp,
        (T.realSpectralPVM hT).proj_mul_eq_zero_of_disjoint (hB_meas m) (hB_meas n) (hB_disj hmn),
        zero_apply, inner_zero_right]⟩
    refine ⟨u, hu_orth, fun n ↦
      (T.realSpectralPVM hT).range_proj_mono (hB_sub_U n) (hB_meas n) hU.measurableSet (hu_mem_B n),
      ?_⟩
    have hnorm_bound : ∀ n, ‖T (u n) - (lam : ℂ) • u n‖ ≤ (5 / 4 : ℝ) * |s n - lam| := fun n ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      let φ : TauCeti.BoundedBorelFunction (spectrum ℂ T) :=
        T.spectrumId - algebraMap ℂ _ (lam : ℂ)
      have hφ_calc : T.borelCalculus φ = T - (lam : ℂ) • ContinuousLinearMap.id ℂ H := by
        rw [map_sub, T.borelCalculus_spectrumId, Algebra.algebraMap_eq_smul_one, map_smul,
          map_one, ContinuousLinearMap.one_def]
      have hnsq := T.norm_sq_borelCalculus_apply φ (u n); rw [hφ_calc] at hnsq
      rw [show T (u n) - (lam : ℂ) • u n = (T - (lam : ℂ) • ContinuousLinearMap.id ℂ H) (u n) by
        simp, hnsq]
      have : IsFiniteMeasure (T.diagMeasure (u n)) := diagMeasure_isFinite T hT (u n)
      have hae_bd : ∀ᵐ z : spectrum ℂ T ∂(T.diagMeasure (u n)),
          ‖φ z‖ ^ 2 ≤ ((5 / 4 : ℝ) * |s n - lam|) ^ 2 :=
        (diagMeasure_ae_mem_of_mem_range_proj T hT (hB_meas n) (hu_mem_B n)).mono fun z hz ↦ by
          have hφz : ‖φ z‖ = |(z : ℂ).re - lam| := by
            rw [show φ z = (z : ℂ) - (lam : ℂ) by simp [φ, ContinuousLinearMap.spectrumId_apply],
              hT.mem_spectrum_eq_re z.property, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, Complex.ofReal_re]
          rw [hφz]; rw [Metric.mem_ball, Real.dist_eq] at hz
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub_le (z : ℂ).re (s n) lam]) 2
      have hint : Integrable (fun z : spectrum ℂ T ↦ ‖φ z‖ ^ 2) (T.diagMeasure (u n)) :=
        Integrable.of_bound (φ.measurable.norm.pow_const 2).aestronglyMeasurable (‖φ‖ ^ 2)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (φ.norm_coe_le_norm z) 2)
      calc ∫ z : spectrum ℂ T, ‖φ z‖ ^ 2 ∂(T.diagMeasure (u n))
          ≤ ∫ _ : spectrum ℂ T, ((5 / 4 : ℝ) * |s n - lam|) ^ 2 ∂(T.diagMeasure (u n)) :=
            integral_mono_ae hint (integrable_const _) hae_bd
        _ = ((5 / 4 : ℝ) * |s n - lam|) ^ 2 := by
            rw [integral_const, smul_eq_mul, diagMeasure_real_univ_eq T hT (u n), hu_norm n]; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bound ?_
    have hpick_lim : Tendsto (fun n ↦ |s n - lam|) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ((hs_succ k).trans_le (min_le_right _ _)).le.trans_eq (by push_cast; ring_nf)
    simpa using (tendsto_const_nhds (x := (5 / 4 : ℝ))).mul hpick_lim
  · let V : Submodule ℂ H := (T - (lam : ℂ) • (1 : H →L[ℂ] H)).ker
    obtain ⟨u, hu_orth, hu_V⟩ := exists_orthonormal_in_infiniteDimensional_closed_subspace V
      (T - (lam : ℂ) • (1 : H →L[ℂ] H)).isClosed_ker hfin
    have hV_le : V ≤ ((T.realSpectralPVM hT).proj U hU.measurableSet).range := by
      rw [show V = ((T.realSpectralPVM hT).proj {lam} (measurableSet_singleton lam)).range by
        simpa only [V, ContinuousLinearMap.one_def] using
          ker_sub_smul_eq_range_realSpectralPVM_singleton T hT lam]
      exact (T.realSpectralPVM hT).range_proj_mono (Set.singleton_subset_iff.mpr hlamU)
        (measurableSet_singleton lam) hU.measurableSet
    refine ⟨u, hu_orth, fun n ↦ hV_le (hu_V n), ?_⟩
    rw [show (fun n ↦ ‖T (u n) - (lam : ℂ) • u n‖) = fun _ ↦ 0 by
      funext n; have hn : (T - (lam : ℂ) • (1 : H →L[ℂ] H)) (u n) = 0 := hu_V n
      rw [show T (u n) - (lam : ℂ) • u n = 0 by simpa using hn, norm_zero]]
    exact tendsto_const_nhds

/-- **Weyl's orthonormal sequence criterion** for bounded self-adjoint operators. -/
theorem mem_essentialSpectrum_iff_exists_orthonormal_tendsto {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (lam : ℝ) :
    (lam : ℂ) ∈ essentialSpectrum ℂ T ↔
      ∃ u : ℕ → H, Orthonormal ℂ u ∧
        Tendsto (fun n ↦ ‖T (u n) - (lam : ℂ) • u n‖) atTop (𝓝 0) :=
  ⟨fun hlam ↦ by
    obtain ⟨u, hu, -, ht⟩ := exists_orthonormal_mem_range_proj_tendsto_of_mem_realEssentialSpectrum
      hT hlam isOpen_univ (Set.mem_univ lam)
    exact ⟨u, hu, ht⟩,
    mem_essentialSpectrum_of_exists_orthonormal_tendsto T (lam : ℂ)⟩

end WeylCriterion

/-! ### Finiteness, eigenspace decomposition, and dimension dichotomy -/

section SpectralDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every element of `realDiscreteSpectrum T` for self-adjoint `T` has finite-dimensional
eigenspace. -/
theorem finiteDimensional_ker_of_mem_realDiscreteSpectrum {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ∈ realDiscreteSpectrum T) :
    FiniteDimensional ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker :=
  ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hT).mp hμ).2.2

/-- Every element of `realDiscreteSpectrum T` for self-adjoint `T` is an eigenvalue. -/
theorem nontrivial_ker_of_mem_realDiscreteSpectrum {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ∈ realDiscreteSpectrum T) :
    Nontrivial (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker :=
  nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hT hμ

/-- If every point of `realEssentialSpectrum T` lies strictly above `a`, then
`realSpectrum T ∩ Set.Iic a` is finite. -/
theorem finite_realSpectrum_inter_Iic_of_forall_lt {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {a : ℝ} (hgap : ∀ μ ∈ realEssentialSpectrum T, a < μ) :
    (realSpectrum T ∩ Set.Iic a).Finite := by
  set K := realSpectrum T ∩ Set.Iic a
  have hiso : ∀ μ ∈ K, ∃ r > 0, Metric.ball μ r ∩ K ⊆ {μ} := fun μ hμ ↦ by
    have hnot_ess : μ ∉ realEssentialSpectrum T := fun hess ↦ not_lt.mpr hμ.2 (hgap μ hess)
    have hnacc : ¬ AccPt (μ : ℂ) (𝓟 (spectrum ℂ T)) :=
      ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hT).mp ⟨hμ.1, hnot_ess⟩).2.1
    rw [accPt_iff_frequently, not_frequently] at hnacc
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hnacc
    refine ⟨r, hr_pos, fun x ⟨hx_ball, hxK⟩ ↦ mem_singleton_iff.mpr (by_contra fun hne ↦ hr (x : ℂ)
      ?_ ⟨Complex.ofReal_injective.ne hne, hxK.1⟩)⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact Metric.mem_ball.mp hx_ball
  choose r hr_pos hr_sub using hiso
  obtain ⟨s, hs⟩ := ((isCompact_realSpectrum T).inter_right isClosed_Iic).elim_finite_subcover
    (fun μ : K ↦ Metric.ball μ.val (r μ.val μ.property)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  refine (s.image Subtype.val).finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨μ, hμs, hxμ⟩ := Set.mem_iUnion₂.mp (hs hx)
  rw [Set.mem_singleton_iff.mp (hr_sub μ.val μ.property ⟨hxμ, hx⟩)]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hμs)

/-- For self-adjoint `T` on an infinite-dimensional complex Hilbert space and `a < essentialInf T`,
`realDiscreteSpectrum T ∩ Set.Iio a` is finite. -/
theorem isFinite_realDiscreteSpectrum_inter_Iio (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < essentialInf T) :
    (realDiscreteSpectrum T ∩ Set.Iio a).Finite :=
  (finite_realSpectrum_inter_Iic_of_forall_lt hT fun _ hμ ↦
    ha.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hT).2 hμ)).subset
    (Set.inter_subset_inter (realDiscreteSpectrum_subset_realSpectrum T) Set.Iio_subset_Iic_self)

private lemma proj_finset_eq_sum_singleton (P : TauCeti.ProjValMeasure ℝ H) (s : Finset ℝ) :
    P.proj (s : Set ℝ) s.measurableSet = ∑ μ ∈ s, P.proj {μ} (measurableSet_singleton μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, P.proj_congr Finset.coe_empty _ MeasurableSet.empty, P.proj_empty]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat,
      P.proj_congr (by rw [Finset.coe_insert, Set.insert_eq]) _
        ((measurableSet_singleton a).union t.measurableSet),
      P.proj_union (measurableSet_singleton a) t.measurableSet
        (Set.disjoint_singleton_left.mpr (by simpa using hat)), ih]

private lemma realSpectralPVM_proj_eq_finset {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {B : Set ℝ} (hB : MeasurableSet B) (F : Finset ℝ)
    (hF : ∀ x ∈ realSpectrum T, x ∈ B ↔ x ∈ F) :
    (T.realSpectralPVM hT).proj B hB = (T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet := by
  have := hT.isStarNormal
  rw [realSpectralPVM_proj T hT B hB, realSpectralPVM_proj T hT (F : Set ℝ) F.measurableSet]
  refine T.spectralPVM.proj_congr ?_ _ _
  ext z; simp only [mem_preimage, Finset.mem_coe]
  exact hF (z : ℂ).re (by rw [mem_realSpectrum_iff, ← hT.mem_spectrum_eq_re z.property]; exact
      z.property)

private lemma range_proj_finset_eq_iSup_ker {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (F : Finset ℝ) :
    ((T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet).range =
      ⨆ μ ∈ F, (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have hker (μ : ℝ) : (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker =
      ((T.realSpectralPVM hT).proj {μ} (measurableSet_singleton μ)).range := by
    simpa only [ContinuousLinearMap.one_def] using
      ker_sub_smul_eq_range_realSpectralPVM_singleton T hT μ
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun μ hμ ↦ by
    rw [hker μ]
    exact (T.realSpectralPVM hT).range_proj_mono
      (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hμ))
      (measurableSet_singleton μ) F.measurableSet)
  have hfix := ((T.realSpectralPVM hT).mem_range_proj_iff F.measurableSet x).mp hx
  rw [proj_finset_eq_sum_singleton] at hfix; rw [← hfix, sum_apply]
  exact Submodule.sum_mem _ fun μ hμ ↦ Submodule.mem_iSup_of_mem μ
    (Submodule.mem_iSup_of_mem hμ (by rw [hker μ]; exact ⟨x, rfl⟩))

private lemma finrank_proj_finset_eq_sum {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (F : Finset ℝ)
    (hfin : ∀ μ ∈ F, FiniteDimensional ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker) :
    FiniteDimensional ℂ ((T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet).range ∧
      Module.finrank ℂ ((T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet).range =
        ∑ μ ∈ F, Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hbot : ((T.realSpectralPVM hT).proj ((∅ : Finset ℝ) : Set ℝ)
        (∅ : Finset ℝ).measurableSet).range = ⊥ := by
      rw [(T.realSpectralPVM hT).proj_congr Finset.coe_empty _ MeasurableSet.empty,
        TauCeti.ProjValMeasure.proj_empty]; exact LinearMap.range_zero
    exact ⟨hbot ▸ inferInstance, by rw [hbot, finrank_bot, Finset.sum_empty]⟩
  | @insert a s has ih =>
    have hih := ih fun μ hμ ↦ hfin μ (Finset.mem_insert_of_mem hμ)
    have : FiniteDimensional ℂ (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker :=
      hfin a (Finset.mem_insert_self a s)
    have : FiniteDimensional ℂ ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range :=
      hih.1
    have hsup : ((T.realSpectralPVM hT).proj ((insert a s : Finset ℝ) : Set ℝ)
        (insert a s).measurableSet).range = (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker ⊔
          ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range := by
      rw [range_proj_finset_eq_iSup_ker hT (insert a s), range_proj_finset_eq_iSup_ker hT s,
        Finset.iSup_insert]
    have hinf : (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker ⊓
        ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxa, hxs⟩
      have hker_a : x ∈ ((T.realSpectralPVM hT).proj {a} (measurableSet_singleton a)).range := by
        rwa [← ker_sub_smul_eq_range_realSpectralPVM_singleton T hT a]
      have hpa :=
        ((T.realSpectralPVM hT).mem_range_proj_iff (measurableSet_singleton a) x).mp hker_a
      have hps := ((T.realSpectralPVM hT).mem_range_proj_iff s.measurableSet x).mp hxs
      rw [Submodule.mem_bot, ← hpa, ← hps, ← mul_apply_eq_comp,
        (T.realSpectralPVM hT).proj_mul_eq_zero_of_disjoint (measurableSet_singleton a)
          s.measurableSet (Set.disjoint_singleton_left.mpr (by simpa using has)), zero_apply]
    refine ⟨hsup ▸ inferInstance, ?_⟩
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker
      ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range
    rw [hinf, finrank_bot, add_zero] at hadd; rw [hsup, hadd, hih.2, Finset.sum_insert has]

private lemma finrank_range_proj_of_subset_Iic {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {a : ℝ} (hgap : ∀ μ ∈ realEssentialSpectrum T, a < μ) {B : Set ℝ} (hB : MeasurableSet B)
    (hBI : B ⊆ Set.Iic a) (hfin : (realSpectrum T ∩ B).Finite) :
    FiniteDimensional ℂ ((T.realSpectralPVM hT).proj B hB).range ∧
      Module.finrank ℂ ((T.realSpectralPVM hT).proj B hB).range =
        ∑ μ ∈ hfin.toFinset, Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  rw [realSpectralPVM_proj_eq_finset hT hB hfin.toFinset (fun _ hx ↦ by simp [hx])]
  exact finrank_proj_finset_eq_sum hT hfin.toFinset fun μ hμ ↦ by
    rw [Set.Finite.mem_toFinset] at hμ
    exact finiteDimensional_ker_of_mem_realDiscreteSpectrum hT
      ⟨hμ.1, fun hess ↦ not_lt.mpr (hBI hμ.2) (hgap μ hess)⟩

/-- Below the essential spectrum, `spectralSubspaceBelow T hT a` decomposes as the finite direct
supremum of the eigenspaces `(T - (μ : ℂ) • 1).ker` for eigenvalues `μ < a`. -/
theorem spectralSubspaceBelow_eq_iSup_ker {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ}
    (hgap : ∀ μ ∈ realEssentialSpectrum T, a < μ) :
    spectralSubspaceBelow T hT a =
      ⨆ μ ∈ (realSpectrum T ∩ Set.Iio a), (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have hfin : (realSpectrum T ∩ Set.Iio a).Finite :=
    (finite_realSpectrum_inter_Iic_of_forall_lt hT hgap).subset
      (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
  rw [spectralSubspaceBelow_def,
    realSpectralPVM_proj_eq_finset hT measurableSet_Iio hfin.toFinset (fun _ hx ↦ by simp [hx]),
    range_proj_finset_eq_iSup_ker hT hfin.toFinset]
  simp only [Set.Finite.mem_toFinset]

/-- If every point of `realEssentialSpectrum T` lies strictly above `a`, then
`spectralSubspaceBelow T hT a` is finite-dimensional. -/
theorem finiteDimensional_spectralSubspaceBelow_of_forall_lt {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {a : ℝ} (hgap : ∀ μ ∈ realEssentialSpectrum T, a < μ) :
    FiniteDimensional ℂ (spectralSubspaceBelow T hT a) :=
  (finrank_range_proj_of_subset_Iic hT hgap measurableSet_Iio Set.Iio_subset_Iic_self
    ((finite_realSpectrum_inter_Iic_of_forall_lt hT hgap).subset
      (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self))).1

/-- For self-adjoint `T` on an infinite-dimensional complex Hilbert space and `a < essentialInf T`,
`spectralSubspaceBelow T hT a` is finite-dimensional. -/
theorem finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ}
    (ha : a < essentialInf T) : FiniteDimensional ℂ (spectralSubspaceBelow T hT a) :=
  finiteDimensional_spectralSubspaceBelow_of_forall_lt hT fun _ hμ ↦
    ha.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hT).2 hμ)

/-- For self-adjoint `T` on an infinite-dimensional complex Hilbert space and `a < essentialInf T`,
`spectralSubspaceLE T hT a` is finite-dimensional. -/
theorem finiteDimensional_spectralSubspaceLE_of_lt_essentialInf
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ}
    (ha : a < essentialInf T) : FiniteDimensional ℂ (spectralSubspaceLE T hT a) :=
  have hgap : ∀ μ ∈ realEssentialSpectrum T, a < μ := fun _ hμ ↦
    ha.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hT).2 hμ)
  (finrank_range_proj_of_subset_Iic hT hgap measurableSet_Iic Subset.rfl
    (finite_realSpectrum_inter_Iic_of_forall_lt hT hgap)).1

/-- Below the essential spectrum, `Module.finrank ℂ (spectralSubspaceBelow T hT a)` equals the
sum of geometric multiplicities of eigenvalues `< a`. -/
theorem finrank_spectralSubspaceBelow_eq_sum_finrank_ker {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {a : ℝ} (hgap : ∀ μ ∈ realEssentialSpectrum T, a < μ)
    (hfin : (realSpectrum T ∩ Set.Iio a).Finite) :
    Module.finrank ℂ (spectralSubspaceBelow T hT a) =
      ∑ μ ∈ hfin.toFinset, Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker :=
  (finrank_range_proj_of_subset_Iic hT hgap measurableSet_Iio Set.Iio_subset_Iic_self hfin).2

/-- For self-adjoint `T` on an infinite-dimensional complex Hilbert space and `essentialInf T < a`,
`spectralSubspaceBelow T hT a` is infinite-dimensional. -/
theorem not_finiteDimensional_spectralSubspaceBelow_of_essentialInf_lt
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ}
    (ha : essentialInf T < a) : ¬ FiniteDimensional ℂ (spectralSubspaceBelow T hT a) := by
  obtain ⟨u, hu_orth, hu_mem, -⟩ :=
    exists_orthonormal_mem_range_proj_tendsto_of_mem_realEssentialSpectrum
      hT (isLeast_realEssentialSpectrum_essentialInf hH hT).1 isOpen_Iio ha
  intro hfin
  have hli : LinearIndependent ℂ (fun n ↦ (⟨u n, hu_mem n⟩ : spectralSubspaceBelow T hT a)) :=
    hu_orth.linearIndependent.of_comp (spectralSubspaceBelow T hT a).subtype
  exact Infinite.not_finite hli.finite

end SpectralDichotomy

/-! ### Non-vacuity witnesses on `ℓ²(ℕ, ℂ)` -/

section HarmonicWitnesses

private lemma harmonic_antitone :
    Antitone (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 1), by positivity⟩ : ℝ≥0)) := fun _ _ hmn ↦
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- The bounded harmonic sequence `n ↦ (n + 1)⁻¹` in `ℓ^∞(ℕ, ℂ)`. -/
def harmonicDiagSeq : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ harmonic_antitone
/-- The positive compact harmonic diagonal operator `D e_n = (n + 1)⁻¹ e_n` on `ℓ²(ℕ, ℂ)`. -/
def harmonicDiagOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) harmonicDiagSeq
/-- Definitional unfolding of `ContinuousLinearMap.harmonicDiagOp`. -/
theorem harmonicDiagOp_def : harmonicDiagOp = lp.diagonalCLM (p := 2) harmonicDiagSeq := (rfl)

@[simp] theorem harmonicDiagSeq_apply (n : ℕ) :
    harmonicDiagSeq n = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) :=
  lp.ofAntitone_apply ℂ harmonic_antitone n

@[simp] theorem harmonicDiagOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    harmonicDiagOp x n = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n := by
  rw [harmonicDiagOp_def, lp.diagonalCLM_apply, harmonicDiagSeq_apply]

private lemma not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

private lemma nontrivial_l2_nat : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := by
  by_contra h
  exact not_finiteDimensional_l2_nat (have := not_nontrivial_iff_subsingleton.mp h; inferInstance)

/-- `harmonicDiagOp` is self-adjoint. -/
theorem isSelfAdjoint_harmonicDiagOp : IsSelfAdjoint harmonicDiagOp := by
  rw [harmonicDiagOp_def, lp.isSelfAdjoint_diagonalCLM_iff]; intro n; simp

/-- `harmonicDiagOp` is a compact operator. -/
theorem isCompactOperator_harmonicDiagOp : IsCompactOperator harmonicDiagOp := by
  rw [harmonicDiagOp_def]
  refine lp.isCompactOperator_diagonalCLM harmonicDiagSeq ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖harmonicDiagSeq n‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n; rw [harmonicDiagSeq_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact hnorm ▸ tendsto_one_div_add_atTop_nhds_zero_nat

/-- `realEssentialSpectrum harmonicDiagOp = {0}`. -/
theorem realEssentialSpectrum_harmonicDiagOp : realEssentialSpectrum harmonicDiagOp = {0} := by
  rw [show harmonicDiagOp = 0 + harmonicDiagOp from (zero_add _).symm,
    realEssentialSpectrum_add_of_isCompactOperator 0 isCompactOperator_harmonicDiagOp]
  ext x; rw [mem_realEssentialSpectrum_iff,
    essentialSpectrum_zero_of_not_finiteDimensional not_finiteDimensional_l2_nat]; simp

/-- `essentialInf harmonicDiagOp = 0`. -/
theorem essentialInf_harmonicDiagOp : essentialInf harmonicDiagOp = 0 := by
  rw [essentialInf_def, realEssentialSpectrum_harmonicDiagOp, csInf_singleton]

/-- `0` is not an eigenvalue of `harmonicDiagOp`: `harmonicDiagOp.ker = ⊥`. -/
theorem ker_harmonicDiagOp : harmonicDiagOp.ker = ⊥ := by
  rw [eq_bot_iff]; intro x hx; ext n
  have h0 : harmonicDiagOp x n = 0 := by rw [show harmonicDiagOp x = 0 from hx]; rfl
  rw [harmonicDiagOp_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

/-- `rayleighInf harmonicDiagOp = 0`. -/
theorem rayleighInf_harmonicDiagOp : rayleighInf harmonicDiagOp = 0 := by
  have := nontrivial_l2_nat
  have hpos : harmonicDiagOp.IsPositive :=
    harmonicDiagOp_def ▸ lp.isPositive_diagonalCLM_ofAntitone harmonic_antitone
  exact le_antisymm ((rayleighInf_le_essentialInf not_finiteDimensional_l2_nat
    isSelfAdjoint_harmonicDiagOp).trans_eq essentialInf_harmonicDiagOp)
    (le_rayleighInf_of_forall_re_inner_le harmonicDiagOp fun x _ ↦ by
      simpa [RCLike.re_eq_complex_re] using hpos.re_inner_nonneg_left x)

/-- No unit vector in `ℓ²(ℕ, ℂ)` attains `rayleighInf harmonicDiagOp = 0`. -/
theorem not_exists_unit_re_inner_harmonicDiagOp_eq_rayleighInf :
    ¬ ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖x‖ = 1 ∧
      (⟪harmonicDiagOp x, x⟫_ℂ).re = rayleighInf harmonicDiagOp := by
  rintro ⟨x, hx1, hx_eq⟩
  rw [rayleighInf_harmonicDiagOp] at hx_eq
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; norm_num at hx1
  obtain ⟨k, hkx⟩ : ∃ k : ℕ, x k ≠ 0 := by
    by_contra h; push Not at h; exact hx_ne (lp.ext (funext h))
  have hsum := lp.summable_inner (𝕜 := ℂ) (harmonicDiagOp x) x
  have hterm : ∀ n : ℕ, (⟪harmonicDiagOp x n, x n⟫_ℂ).re = (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
    intro n; have h1 := harmonicDiagOp_apply x n; set c : ℂ := x n
    rw [h1, ← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    congr 1; rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  have hsum_re : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2) :=
    ((Complex.reCLM.hasSum hsum.hasSum).summable).congr hterm
  have hre : (⟪harmonicDiagOp x, x⟫_ℂ).re = ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
    rw [lp.inner_eq_tsum]; exact (Complex.reCLM.map_tsum hsum).trans (tsum_congr hterm)
  have hk_pos : 0 < (1 / ((k : ℝ) + 1)) * ‖x k‖ ^ 2 :=
    have : 0 < ‖x k‖ := norm_pos_iff.mpr hkx; by positivity
  linarith [hre ▸ hsum_re.le_tsum k fun _ _ ↦ by positivity]

/-- `-harmonicDiagOp` is self-adjoint. -/
theorem isSelfAdjoint_neg_harmonicDiagOp : IsSelfAdjoint (-harmonicDiagOp) :=
  isSelfAdjoint_harmonicDiagOp.neg
/-- `realEssentialSpectrum (-harmonicDiagOp) = {0}`. -/
theorem realEssentialSpectrum_neg_harmonicDiagOp :
    realEssentialSpectrum (-harmonicDiagOp) = {0} := by
  rw [realEssentialSpectrum_neg, realEssentialSpectrum_harmonicDiagOp]; simp
/-- `essentialInf (-harmonicDiagOp) = 0`. -/
theorem essentialInf_neg_harmonicDiagOp : essentialInf (-harmonicDiagOp) = 0 := by
  rw [essentialInf_def, realEssentialSpectrum_neg_harmonicDiagOp, csInf_singleton]

/-- `rayleighInf (-harmonicDiagOp) = -1`. -/
theorem rayleighInf_neg_harmonicDiagOp : rayleighInf (-harmonicDiagOp) = -1 := by
  have := nontrivial_l2_nat
  refine le_antisymm ?_ (le_rayleighInf_of_forall_re_inner_le (-harmonicDiagOp) fun x hx ↦ ?_)
  · let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have hle := rayleighInf_le_re_inner (-harmonicDiagOp) (x := e0) (by simp [e0])
    have hval : (⟪(-harmonicDiagOp) e0, e0⟫_ℂ).re = -1 := by simp [e0, harmonicDiagOp_def]
    linarith
  · have hnorm : ‖harmonicDiagOp‖ ≤ 1 := by
      rw [harmonicDiagOp_def, lp.norm_diagonalCLM]
      refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
      rw [harmonicDiagSeq_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hbd := abs_le.mp (abs_re_inner_le_opNorm_mul_sq harmonicDiagOp x)
    rw [hx, one_pow, mul_one] at hbd
    have hneg : (⟪(-harmonicDiagOp) x, x⟫_ℂ).re = -(⟪harmonicDiagOp x, x⟫_ℂ).re := by simp
    linarith

/-- `-harmonicDiagOp` has infinitely many discrete eigenvalues strictly below
`essentialInf (-harmonicDiagOp) = 0`. -/
theorem infinite_realDiscreteSpectrum_inter_Iio_neg_harmonicDiagOp :
    (realDiscreteSpectrum (-harmonicDiagOp) ∩
      Set.Iio (essentialInf (-harmonicDiagOp))).Infinite := by
  let f : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by linarith
    field_simp at h1; exact_mod_cast add_right_cancel h1.symm
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [essentialInf_neg_harmonicDiagOp]
  refine ⟨?_, by change -(1 / ((n : ℝ) + 1)) < 0; linarith⟩
  rw [realDiscreteSpectrum_eq_sdiff, Set.mem_sdiff, realEssentialSpectrum_neg_harmonicDiagOp,
    mem_singleton_iff]
  refine ⟨?_, by linarith⟩
  have hneg : -harmonicDiagOp = lp.diagonalCLM (p := 2) (-harmonicDiagSeq) := by
    ext x k; simp [harmonicDiagOp_def]
  rw [mem_realSpectrum_iff, hneg, lp.mem_spectrum_diagonalCLM_iff]
  exact subset_closure ⟨n, by simp [f]⟩

end HarmonicWitnesses

end ContinuousLinearMap
