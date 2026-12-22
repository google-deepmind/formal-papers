module

public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Isolated Eigenvalues, Coburn's Weyl Theorem, and Countable-Spectrum Normality

For hyponormal (and shift-hereditarily normaloid) operators on a complex Hilbert space, this module
establishes Stampfli's isolated spectral point theorem, invertibility of the orthogonal-complement
restriction at isolated spectral points, Coburn's Weyl theorem identifying
`spectrum ℂ T \ weylSpectrum ℂ T = isolatedFiniteEigenvalues ℂ T`, and the Putnam--Stampfli
normality theorems under countable spectrum or countable Weyl spectrum.

## Main declarations

- Stampfli's isolated spectral point theorem:
  `ContinuousLinearMap.mem_pointSpectrum_of_sub_smul_isHereditarilyNormaloid`,
  `ContinuousLinearMap.IsHyponormal.mem_pointSpectrum_of_not_accPt_spectrum`.
- Orthogonal-complement invertibility and Weyl kernel symmetry:
  `ContinuousLinearMap.IsHyponormal.notMem_spectrum_restrict_orthogonal_ker_sub_of_not_accPt`,
  `ContinuousLinearMap.IsHyponormal.isUnit_restrict_orthogonal_ker_sub_of_not_accPt`,
  `ContinuousLinearMap.IsHyponormal.ker_eq_ker_adjoint_of_isFredholm_of_index_eq_zero`,
  `ContinuousLinearMap.IsHyponormal.ker_eq_ker_adjoint_of_notMem_weylSpectrum`,
  `ContinuousLinearMap.IsHyponormal.isUnit_iff_notMem_weylSpectrum_and_ker_eq_bot`.
- Coburn's Weyl theorem:
  `ContinuousLinearMap.IsHyponormal.mem_isolatedFiniteEigenvalues_iff`,
  `ContinuousLinearMap.IsHyponormal.sdiff_weylSpectrum_eq_isolatedFiniteEigenvalues`,
  `ContinuousLinearMap.IsHyponormal.disjoint_weylSpectrum_isolatedFiniteEigenvalues`,
  `ContinuousLinearMap.IsHyponormal.weylSpectrum_union_isolatedFiniteEigenvalues`.
- Putnam--Stampfli countable-spectrum normality:
  `ContinuousLinearMap.countable_isolatedFiniteEigenvalues`,
  `ContinuousLinearMap.IsHyponormal.isStarNormal_of_countable_spectrum`,
  `ContinuousLinearMap.IsHyponormal.isStarNormal_of_countable_weylSpectrum`.
- Witnesses:
  `ContinuousLinearMap.spectrum_shift2Op`,
  `ContinuousLinearMap.countable_spectrum_shift2Op`,
  `ContinuousLinearMap.not_isStarNormal_shift2Op`,
  `ContinuousLinearMap.spectrum_reflection2Op`,
  `ContinuousLinearMap.weylSpectrum_reflection2Op`,
  `ContinuousLinearMap.isolatedFiniteEigenvalues_reflection2Op`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Section 1: Stampfli's Isolated Spectral Point Theorem -/

section StampfliIsolated

private lemma isIsolatedSpectralPoint_toPMap_top_of_not_accPt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) (hiso : ¬ AccPt μ (𝓟 (spectrum ℂ T))) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (by rwa [accPt_iff_frequently, not_frequently] at hiso)
  rw [LinearPMap.isIsolatedSpectralPoint_iff]
  refine ⟨r, hr, ?_⟩
  rw [T.spectrum_toPMap_top]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz_ball, hz_spec⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact hball z hz_ball ⟨hne, hz_spec⟩
  · rintro rfl
    exact ⟨Metric.mem_ball_self hr, hμ⟩

private lemma spectrum_sub_smul_eq_zero_of_spectrum_eq_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {S : E →L[ℂ] E} {μ : ℂ}
    (hspec : spectrum ℂ S = {μ}) :
    spectrum ℂ (S - μ • (1 : E →L[ℂ] E)) = {0} := by
  have h1 : (0 : ℂ) ∈ spectrum ℂ (S - μ • (1 : E →L[ℂ] E)) := by
    have hμS : μ ∈ spectrum ℂ S := hspec ▸ Set.mem_singleton μ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμS ⊢
    intro hu
    apply hμS
    have heq : μ • (1 : E →L[ℂ] E) - S = (0 : ℂ) • (1 : E →L[ℂ] E) - (S - μ • 1) := by
      ext x; simp
    exact heq ▸ hu
  ext z
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ h1⟩
  have hzμ : z + μ ∈ spectrum ℂ S := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
    intro hu
    apply hz
    have heq : z • (1 : E →L[ℂ] E) - (S - μ • 1) = (z + μ) • (1 : E →L[ℂ] E) - S := by
      ext x; simp [add_smul]; abel
    exact heq ▸ hu
  rw [hspec, Set.mem_singleton_iff] at hzμ
  linear_combination hzμ

/-- **Stampfli's isolated spectral point theorem (shift-hereditarily normaloid Banach version)**:
if `T : E →L[ℂ] E` on a complex Banach space satisfies `(T - μ • 1).IsHereditarilyNormaloid`,
then an isolated spectral value `μ ∈ spectrum ℂ T` belongs to `pointSpectrum ℂ T`. -/
theorem mem_pointSpectrum_of_sub_smul_isHereditarilyNormaloid {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {μ : ℂ}
    (hHN : (T - μ • (1 : E →L[ℂ] E)).IsHereditarilyNormaloid)
    (hμ : μ ∈ spectrum ℂ T) (hiso : ¬ AccPt μ (𝓟 (spectrum ℂ T))) :
    μ ∈ pointSpectrum ℂ T := by
  set A : E →ₗ.[ℂ] E := T.toLinearMap.toPMap ⊤
  have hisoA : A.IsIsolatedSpectralPoint μ :=
    isIsolatedSpectralPoint_toPMap_top_of_not_accPt hμ hiso
  obtain ⟨C, hC⟩ := hisoA.exists_isSpectralCycle
  let M : Submodule ℂ E := LinearMap.range (A.rieszProjection C).toLinearMap
  have hM_cl : IsClosed (M : Set E) := LinearPMap.isClosed_range_rieszProjection hC
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hTM : ∀ x ∈ M, T x ∈ M := fun x hx ↦ by
    let y : M := ⟨x, hx⟩
    have hval := LinearPMap.coe_spectralPartOnRange_apply hC y
    have hAy : A ⟨x, LinearPMap.range_rieszProjection_le_domain hC hx⟩ = T x := rfl
    rw [hAy] at hval
    exact hval ▸ (LinearPMap.spectralPartOnRange hC y).property
  have hsubM : ∀ x ∈ M, (T - μ • (1 : E →L[ℂ] E)) x ∈ M := fun x hx ↦
    M.sub_mem (hTM x hx) (M.smul_mem μ hx)
  have hTM_eq : T.restrict hTM = LinearPMap.spectralPartOnRange hC := by
    ext y
    exact (LinearPMap.coe_spectralPartOnRange_apply hC y).symm
  have hspec_M : spectrum ℂ (T.restrict hTM) = {μ} := by
    rw [hTM_eq]
    exact LinearPMap.spectrum_spectralPartOnRange hC
  have hrest_sub : (T - μ • (1 : E →L[ℂ] E)).restrict hsubM =
      T.restrict hTM - μ • (1 : M →L[ℂ] M) := by
    ext y; rfl
  have hspec_zero : spectrum ℂ ((T - μ • (1 : E →L[ℂ] E)).restrict hsubM) = {0} := by
    rw [hrest_sub]
    exact spectrum_sub_smul_eq_zero_of_spectrum_eq_singleton hspec_M
  have hsr_zero : spectralRadius ℂ ((T - μ • (1 : E →L[ℂ] E)).restrict hsubM) = 0 := by
    rw [spectralRadius_eq_of_unital, hspec_zero]
    simp
  have hzero : (T - μ • (1 : E →L[ℂ] E)).restrict hsubM = 0 :=
    eq_zero_of_isNormaloid_of_spectralRadius_eq_zero (hHN M hM_cl hsubM) hsr_zero
  have hP_ne : A.rieszProjection C ≠ 0 :=
    LinearPMap.rieszProjection_ne_zero_of_nonempty hC (Set.singleton_nonempty μ)
  obtain ⟨x, hx⟩ : ∃ x : E, A.rieszProjection C x ≠ 0 := by
    by_contra! hall
    exact hP_ne (ContinuousLinearMap.ext hall)
  rw [mem_pointSpectrum_iff]
  intro hbot
  have hmem : A.rieszProjection C x ∈ (T - μ • (1 : E →L[ℂ] E)).ker := by
    rw [LinearMap.mem_ker]
    exact congrArg (fun f : M →L[ℂ] M ↦ (f ⟨A.rieszProjection C x, ⟨x, rfl⟩⟩ : E)) hzero
  exact hx ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))

/-- **Stampfli's isolated spectral point theorem**: every isolated point of the spectrum of a
hyponormal operator on a complex Hilbert space is an eigenvalue. -/
theorem IsHyponormal.mem_pointSpectrum_of_not_accPt_spectrum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) {μ : ℂ} (hμ : μ ∈ spectrum ℂ T)
    (hiso : ¬ AccPt μ (𝓟 (spectrum ℂ T))) :
    μ ∈ pointSpectrum ℂ T :=
  mem_pointSpectrum_of_sub_smul_isHereditarilyNormaloid
    (((isHyponormal_sub_smul_iff T μ).mpr hT).isParanormal.isKParanormal
      le_rfl).isHereditarilyNormaloid
    hμ hiso

end StampfliIsolated

/-! ### Section 2: Orthogonal-Complement Invertibility and Coburn's Weyl Theorem -/

section CoburnWeyl

private lemma spectrum_restrict_subset_of_isReducing {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {T : H →L[𝕜] H} {M : Submodule 𝕜 H}
    [CompleteSpace M] (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    spectrum 𝕜 (T.restrict hM.mapsTo) ⊆ spectrum 𝕜 T := by
  intro z hz
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
  intro hu
  apply hz
  obtain ⟨u, hu_eq⟩ := hu
  set S : H →L[𝕜] H := z • (1 : H →L[𝕜] H) - T
  have hSM : M.IsReducing (S : Module.End 𝕜 H) := by
    refine (Submodule.isReducing_iff M _).mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact M.sub_mem (M.smul_mem z hx) (hM.mapsTo x hx)
    · exact Mᗮ.sub_mem (Mᗮ.smul_mem z hx) (hM.orthogonal_mapsTo x hx)
  have hSu_right : ∀ w : H, S ((u.inv : H →L[𝕜] H) w) = w := fun w ↦ by
    have h1 := DFunLike.congr_fun u.val_inv w
    change (u : H →L[𝕜] H) ((u.inv : H →L[𝕜] H) w) = w at h1
    rwa [hu_eq] at h1
  have hSu_left : ∀ w : H, (u.inv : H →L[𝕜] H) (S w) = w := fun w ↦ by
    have h1 := DFunLike.congr_fun u.inv_val w
    change (u.inv : H →L[𝕜] H) ((u : H →L[𝕜] H) w) = w at h1
    rwa [hu_eq] at h1
  have hinv_mapsTo : ∀ x ∈ M, (u.inv : H →L[𝕜] H) x ∈ M := fun x hx ↦ by
    let x₁ : H := M.starProjection ((u.inv : H →L[𝕜] H) x)
    let x₂ : H := (u.inv : H →L[𝕜] H) x - x₁
    have hx₁ : x₁ ∈ M := M.starProjection_apply_mem ((u.inv : H →L[𝕜] H) x)
    have hx₂ : x₂ ∈ Mᗮ := M.sub_starProjection_mem_orthogonal ((u.inv : H →L[𝕜] H) x)
    have hsplit : (u.inv : H →L[𝕜] H) x = x₁ + x₂ := by simp [x₂]
    have hSu : S ((u.inv : H →L[𝕜] H) x) = x := hSu_right x
    have hSx₂_eq : S x₂ = x - S x₁ := by
      rw [hsplit, map_add] at hSu
      exact eq_sub_of_add_eq' hSu
    have hSx₂_M : S x₂ ∈ M := hSx₂_eq ▸ M.sub_mem hx (hSM.mapsTo x₁ hx₁)
    have hSx₂_orth : S x₂ ∈ Mᗮ := hSM.orthogonal_mapsTo x₂ hx₂
    have hSx₂_zero : S x₂ = 0 := inner_self_eq_zero (𝕜 := 𝕜).mp (hSx₂_orth (S x₂) hSx₂_M)
    have hx₂_zero : x₂ = 0 := by
      have h1 := hSu_left x₂
      rw [hSx₂_zero, map_zero] at h1
      exact h1.symm
    rw [hsplit, hx₂_zero, add_zero]
    exact hx₁
  let R_M : M →L[𝕜] M := (u.inv : H →L[𝕜] H).restrict hinv_mapsTo
  have hSM_eq : z • (1 : M →L[𝕜] M) - T.restrict hM.mapsTo = S.restrict hSM.mapsTo := by
    ext y; rfl
  rw [hSM_eq]
  refine ⟨⟨S.restrict hSM.mapsTo, R_M, ?_, ?_⟩, rfl⟩
  · ext y
    exact hSu_right (y : H)
  · ext y
    exact hSu_left (y : H)

section GeneralHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If `T` is a hyponormal Fredholm operator of index `0` on a Hilbert space, then
`T.ker = (T.adjoint).ker`. -/
theorem IsHyponormal.ker_eq_ker_adjoint_of_isFredholm_of_index_eq_zero {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) (hF : T.IsFredholm) (hind : T.index = 0) :
    T.ker = (T.adjoint).ker := by
  have := hF.finite_ker
  have := hF.adjoint.finite_ker
  have := hF.finite_coker
  have hle : T.ker ≤ (T.adjoint).ker := hT.ker_le_ker_adjoint
  have hfin_eq : Module.finrank 𝕜 T.ker = Module.finrank 𝕜 (T.adjoint).ker := by
    have hidx := T.index_eq_finrank_sub
    have hcoker :=
      LinearEquiv.finrank_eq (T.cokerEquivKerAdjoint hF.isClosed_range).toLinearEquiv
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq

/-- If `T` is hyponormal and `0 ∉ weylSpectrum 𝕜 T`, then `T.ker = (T.adjoint).ker`. -/
theorem IsHyponormal.ker_eq_ker_adjoint_of_notMem_weylSpectrum {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) (hW : (0 : 𝕜) ∉ weylSpectrum 𝕜 T) :
    T.ker = (T.adjoint).ker := by
  have hW' : T.IsWeyl := not_not.mp (zero_mem_weylSpectrum_iff.not.mp hW)
  exact hT.ker_eq_ker_adjoint_of_isFredholm_of_index_eq_zero hW'.isFredholm hW'.index_eq_zero

/-- A hyponormal operator `T` on a Hilbert space is invertible (`IsUnit T`) if and only if
`0 ∉ weylSpectrum 𝕜 T` and `T.ker = ⊥`. -/
theorem IsHyponormal.isUnit_iff_notMem_weylSpectrum_and_ker_eq_bot {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) :
    IsUnit T ↔ (0 : 𝕜) ∉ weylSpectrum 𝕜 T ∧ T.ker = ⊥ := by
  constructor
  · intro hu
    refine ⟨fun hmem ↦ (zero_mem_weylSpectrum_iff.mp hmem) hu.isWeyl, ?_⟩
    exact LinearMap.ker_eq_bot.mpr (isUnit_iff_bijective.mp hu).1
  · rintro ⟨hW, hker⟩
    have hker_adj : (T.adjoint).ker = ⊥ := by
      rw [← hT.ker_eq_ker_adjoint_of_notMem_weylSpectrum hW, hker]
    have hW' : T.IsWeyl := not_not.mp (zero_mem_weylSpectrum_iff.not.mp hW)
    obtain ⟨e, he⟩ := hW'.isFredholm.isInvertible_of_index_eq_zero hW'.index_eq_zero
      (Or.inr hker_adj)
    exact isUnit_iff_bijective.mpr (he ▸ e.bijective)

end GeneralHilbert

section ComplexHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T` is hyponormal on a complex Hilbert space and `μ` is not an accumulation point of
`spectrum ℂ T`, then `μ` does not belong to the spectrum of `T` restricted to
`((T - μ • 1).ker)ᗮ`. -/
theorem IsHyponormal.notMem_spectrum_restrict_orthogonal_ker_sub_of_not_accPt {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) {μ : ℂ} (hiso : ¬ AccPt μ (𝓟 (spectrum ℂ T))) :
    μ ∉ spectrum ℂ (T.restrict (hT.isReducing_ker_sub μ).orthogonal_mapsTo) := by
  let M : Submodule ℂ H := (T - μ • (1 : H →L[ℂ] H)).ker
  have : CompleteSpace M := (T - μ • (1 : H →L[ℂ] H)).isClosed_ker.completeSpace_coe
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  have hMo_red : Mᗮ.IsReducing (T : Module.End ℂ H) :=
    (Submodule.isReducing_orthogonal_iff M _).mpr (hT.isReducing_ker_sub μ)
  have hsub_spec : spectrum ℂ (T.restrict (hT.isReducing_ker_sub μ).orthogonal_mapsTo) ⊆
      spectrum ℂ T :=
    spectrum_restrict_subset_of_isReducing hMo_red
  intro hμ_spec
  have hiso' : ¬ AccPt μ (𝓟 (spectrum ℂ
      (T.restrict (hT.isReducing_ker_sub μ).orthogonal_mapsTo))) :=
    fun hacc ↦ hiso (hacc.mono (principal_mono.mpr hsub_spec))
  have hp := (hT.restrict_orthogonal_ker_sub μ).mem_pointSpectrum_of_not_accPt_spectrum
    hμ_spec hiso'
  rw [mem_pointSpectrum_iff] at hp
  apply hp
  rw [Submodule.eq_bot_iff]
  intro y hy
  have hy_ker : (y : H) ∈ M := by
    rw [LinearMap.mem_ker] at hy ⊢
    exact congrArg Subtype.val hy
  have hy0 : (y : H) = 0 := inner_self_eq_zero (𝕜 := ℂ).mp (y.property (y : H) hy_ker)
  exact Subtype.ext hy0

/-- If `T` is hyponormal on a complex Hilbert space and `μ` is not an accumulation point of
`spectrum ℂ T`, then `T|_((T - μ • 1).ker)ᗮ - μ • 1` is invertible. -/
theorem IsHyponormal.isUnit_restrict_orthogonal_ker_sub_of_not_accPt {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) {μ : ℂ} (hiso : ¬ AccPt μ (𝓟 (spectrum ℂ T))) :
    IsUnit (T.restrict (hT.isReducing_ker_sub μ).orthogonal_mapsTo - μ • 1) := by
  have hnot := hT.notMem_spectrum_restrict_orthogonal_ker_sub_of_not_accPt hiso
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot
  simpa only [neg_sub] using hnot.neg

private lemma isOpen_setOf_isUnit_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) :
    IsOpen {z : ℂ | IsUnit (A - z • (1 : E →L[ℂ] E))} := by
  have heq : {z : ℂ | IsUnit (A - z • (1 : E →L[ℂ] E))} = (spectrum ℂ A)ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, spectrum.mem_iff, not_not,
      Algebra.algebraMap_eq_smul_one]
    exact ⟨fun h ↦ by simpa only [neg_sub] using h.neg,
      fun h ↦ by simpa only [neg_sub] using h.neg⟩
  rw [heq]
  exact (spectrum.isCompact ℂ A).isClosed.isOpen_compl

private lemma isUnit_sub_smul_of_isUnit_restrict_of_isReducing {T : H →L[ℂ] H}
    {M : Submodule ℂ H} [CompleteSpace M] (hM : M.IsReducing (T : Module.End ℂ H)) {z : ℂ}
    (h1 : IsUnit (T.restrict hM.mapsTo - z • (1 : M →L[ℂ] M)))
    (h2 : IsUnit (T.restrict hM.orthogonal_mapsTo - z • (1 : Mᗮ →L[ℂ] Mᗮ))) :
    IsUnit (T - z • (1 : H →L[ℂ] H)) := by
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  obtain ⟨u₁, hu₁⟩ := h1
  obtain ⟨u₂, hu₂⟩ := h2
  let e : H ≃L[ℂ] WithLp 2 (M × Mᗮ) := M.orthogonalDecomposition.toContinuousLinearEquiv
  let w : WithLp 2 (M × Mᗮ) ≃L[ℂ] M × Mᗮ := WithLp.prodContinuousLinearEquiv 2 ℂ M Mᗮ
  let ψ : H ≃L[ℂ] M × Mᗮ := e.trans w
  let S₁ : M →L[ℂ] M := (u₁ : M →L[ℂ] M)
  let S₂ : Mᗮ →L[ℂ] Mᗮ := (u₂ : Mᗮ →L[ℂ] Mᗮ)
  let S_prod : M × Mᗮ →L[ℂ] M × Mᗮ := S₁.prodMap S₂
  let R_prod : M × Mᗮ →L[ℂ] M × Mᗮ := u₁.inv.prodMap u₂.inv
  have hconj : T - z • (1 : H →L[ℂ] H) =
      (ψ.symm : M × Mᗮ →L[ℂ] H).comp (S_prod.comp (ψ : H →L[ℂ] M × Mᗮ)) := by
    ext x
    have hx : x = (M.orthogonalProjectionOnto x : H) + (Mᗮ.orthogonalProjectionOnto x : H) := by
      simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
        (Submodule.starProjection_add_starProjection_orthogonal x).symm
    have hψ_fst : (ψ x).1 = M.orthogonalProjectionOnto x := by simp [ψ, e, w]
    have hψ_snd : (ψ x).2 = Mᗮ.orthogonalProjectionOnto x := by simp [ψ, e, w]
    have hψ_symm (p : M × Mᗮ) : ψ.symm p = (p.1 : H) + (p.2 : H) := by
      change M.orthogonalDecomposition.symm (WithLp.toLp 2 p) = (p.1 : H) + (p.2 : H)
      simp
    change (T - z • (1 : H →L[ℂ] H)) x = ψ.symm (S_prod (ψ x))
    rw [hψ_symm]
    have hS1 : (S₁ (ψ x).1 : H) = (T - z • (1 : H →L[ℂ] H)) ((ψ x).1 : H) := by
      dsimp only [S₁]; rw [hu₁]; rfl
    have hS2 : (S₂ (ψ x).2 : H) = (T - z • (1 : H →L[ℂ] H)) ((ψ x).2 : H) := by
      dsimp only [S₂]; rw [hu₂]; rfl
    change (T - z • (1 : H →L[ℂ] H)) x = (S₁ (ψ x).1 : H) + (S₂ (ψ x).2 : H)
    rw [hS1, hS2, hψ_fst, hψ_snd, ← map_add, ← hx]
  let invH : H →L[ℂ] H := (ψ.symm : M × Mᗮ →L[ℂ] H).comp (R_prod.comp (ψ : H →L[ℂ] M × Mᗮ))
  have hSR : ∀ p : M × Mᗮ, S_prod (R_prod p) = p := fun p ↦
    Prod.ext (DFunLike.congr_fun u₁.val_inv p.1) (DFunLike.congr_fun u₂.val_inv p.2)
  have hRS : ∀ p : M × Mᗮ, R_prod (S_prod p) = p := fun p ↦
    Prod.ext (DFunLike.congr_fun u₁.inv_val p.1) (DFunLike.congr_fun u₂.inv_val p.2)
  refine ⟨⟨T - z • 1, invH, ?_, ?_⟩, rfl⟩
  · ext x
    change ((T - z • 1) (invH x)) = x
    rw [hconj]
    change ψ.symm (S_prod (ψ (ψ.symm (R_prod (ψ x))))) = x
    rw [ψ.apply_symm_apply, hSR (ψ x), ψ.symm_apply_apply]
  · ext x
    change invH ((T - z • 1) x) = x
    rw [hconj]
    change ψ.symm (R_prod (ψ (ψ.symm (S_prod (ψ x))))) = x
    rw [ψ.apply_symm_apply, hRS (ψ x), ψ.symm_apply_apply]

private lemma isWeyl_of_isReducing_finiteDimensional_and_isUnit {S : H →L[ℂ] H}
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] (hM : M.IsReducing (S : Module.End ℂ H))
    (hzero : S.restrict hM.mapsTo = 0)
    (hunit : IsUnit (S.restrict hM.orthogonal_mapsTo)) :
    S.IsWeyl := by
  have : CompleteSpace M := (Submodule.isClosed_of_finiteDimensional M).completeSpace_coe
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  let e : H ≃L[ℂ] WithLp 2 (M × Mᗮ) := M.orthogonalDecomposition.toContinuousLinearEquiv
  let w : WithLp 2 (M × Mᗮ) ≃L[ℂ] M × Mᗮ := WithLp.prodContinuousLinearEquiv 2 ℂ M Mᗮ
  let ψ : H ≃L[ℂ] M × Mᗮ := e.trans w
  let S₁ : M →L[ℂ] M := 0
  let S₂ : Mᗮ →L[ℂ] Mᗮ := S.restrict hM.orthogonal_mapsTo
  have hS₁_weyl : S₁.IsWeyl := by
    rw [isWeyl_iff]
    have hF : S₁.IsFredholm := isFredholm_of_finiteDimensional S₁
    refine ⟨hF, index_eq_zero_of_isSelfAdjoint hF ?_⟩
    simp [S₁]
  have hS₂_weyl : S₂.IsWeyl := hunit.isWeyl
  have hprod_weyl : (S₁.prodMap S₂).IsWeyl := hS₁_weyl.prodMap hS₂_weyl
  have hconj : S = (ψ.symm : M × Mᗮ →L[ℂ] H).comp ((S₁.prodMap S₂).comp (ψ : H →L[ℂ] M × Mᗮ)) := by
    ext x
    have hx : x = (M.orthogonalProjectionOnto x : H) + (Mᗮ.orthogonalProjectionOnto x : H) := by
      simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
        (Submodule.starProjection_add_starProjection_orthogonal x).symm
    have hψ_symm (p : M × Mᗮ) : ψ.symm p = (p.1 : H) + (p.2 : H) := by
      change M.orthogonalDecomposition.symm (WithLp.toLp 2 p) = (p.1 : H) + (p.2 : H)
      simp
    change S x = ψ.symm ((S₁.prodMap S₂) (ψ x))
    rw [hψ_symm]
    have h1 : S (M.orthogonalProjectionOnto x : H) = 0 :=
      congrArg (fun f : M →L[ℂ] M ↦ (f (M.orthogonalProjectionOnto x) : H)) hzero
    have hψ_snd : (ψ x).2 = Mᗮ.orthogonalProjectionOnto x := by simp [ψ, e, w]
    change S x = (S₁ (ψ x).1 : H) + (S₂ (ψ x).2 : H)
    rw [show (S₁ (ψ x).1 : H) = 0 from rfl, zero_add, hψ_snd]
    conv_lhs => rw [hx, map_add, h1, zero_add]
    rfl
  rw [hconj]
  exact (hprod_weyl.comp_equiv ψ).equiv_comp ψ.symm

private lemma isUnit_restrict_orthogonal_ker_of_isReducing {S : H →L[ℂ] H}
    [CompleteSpace S.kerᗮ]
    (hS_cl : IsClosed (S.range : Set H)) (hker_eq : S.ker = (S.adjoint).ker)
    (hM_red : S.ker.IsReducing (S : Module.End ℂ H)) :
    IsUnit (S.restrict hM_red.orthogonal_mapsTo) := by
  have : CompleteSpace S.ker := S.isClosed_ker.completeSpace_coe
  have hcl_adj : IsClosed ((S.adjoint).range : Set H) :=
    (isClosed_range_adjoint_iff S).mpr hS_cl
  have hrange_eq : S.range = S.kerᗮ := by
    have hr : S.range = (S.adjoint).kerᗮ := by
      simpa only [adjoint_adjoint] using
        (S.adjoint).range_adjoint_eq_orthogonal_ker_of_isClosed_range hcl_adj
    rw [hr, ← hker_eq]
  let S₂ : S.kerᗮ →L[ℂ] S.kerᗮ := S.restrict hM_red.orthogonal_mapsTo
  refine isUnit_iff_bijective.mpr ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hsub : ((x - y : S.kerᗮ) : H) ∈ S.kerᗮ := (x - y).property
    have hker_mem : ((x - y : S.kerᗮ) : H) ∈ S.ker := by
      rw [LinearMap.mem_ker]
      change (S₂ (x - y) : H) = 0
      rw [map_sub, hxy, sub_self, ZeroMemClass.coe_zero]
    have h0 : ((x - y : S.kerᗮ) : H) = 0 :=
      inner_self_eq_zero (𝕜 := ℂ).mp (hsub _ hker_mem)
    exact sub_eq_zero.mp (Subtype.ext h0)
  · have hy_range : (y : H) ∈ S.range := hrange_eq.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy_range
    let x₁ : H := S.ker.starProjection x
    let x₂ : S.kerᗮ := ⟨x - x₁, S.ker.sub_starProjection_mem_orthogonal x⟩
    have hx_split : x = x₁ + (x₂ : H) := by simp [x₂]
    have hSx₁ : S x₁ = 0 := LinearMap.mem_ker.mp (S.ker.starProjection_apply_mem x)
    refine ⟨x₂, Subtype.ext ?_⟩
    change S (x₂ : H) = (y : H)
    have hx' : S x = (y : H) := hx
    rw [← hx', hx_split, S.map_add, hSx₁, zero_add]

/-- **Coburn's Weyl theorem (pointwise form)**: for a hyponormal operator `T` on a complex Hilbert
space, `μ ∈ isolatedFiniteEigenvalues ℂ T ↔ μ ∈ spectrum ℂ T ∧ μ ∉ weylSpectrum ℂ T`. -/
theorem IsHyponormal.mem_isolatedFiniteEigenvalues_iff {T : H →L[ℂ] H} (hT : T.IsHyponormal)
    {μ : ℂ} :
    μ ∈ isolatedFiniteEigenvalues ℂ T ↔ μ ∈ spectrum ℂ T ∧ μ ∉ weylSpectrum ℂ T := by
  constructor
  · rintro ⟨hμ_spec, hiso, _, hfin⟩
    refine ⟨hμ_spec, ?_⟩
    rw [mem_weylSpectrum_iff, not_not]
    let S : H →L[ℂ] H := T - μ • (1 : H →L[ℂ] H)
    have hM_red_T := hT.isReducing_ker_sub μ
    have hM_red_S : S.ker.IsReducing (S : Module.End ℂ H) := by
      refine (Submodule.isReducing_iff S.ker _).mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · exact S.ker.sub_mem (hM_red_T.mapsTo x hx) (S.ker.smul_mem μ hx)
      · exact S.kerᗮ.sub_mem (hM_red_T.orthogonal_mapsTo x hx) (S.kerᗮ.smul_mem μ hx)
    have hzero : S.restrict hM_red_S.mapsTo = 0 := by
      ext y
      exact LinearMap.mem_ker.mp y.property
    have hrest_eq : S.restrict hM_red_S.orthogonal_mapsTo =
        T.restrict hM_red_T.orthogonal_mapsTo - μ • 1 := by
      ext y; rfl
    have hunit : IsUnit (S.restrict hM_red_S.orthogonal_mapsTo) := by
      rw [hrest_eq]
      exact hT.isUnit_restrict_orthogonal_ker_sub_of_not_accPt hiso
    exact isWeyl_of_isReducing_finiteDimensional_and_isUnit hM_red_S hzero hunit
  · rintro ⟨hμ_spec, hnot_weyl⟩
    set S : H →L[ℂ] H := T - μ • (1 : H →L[ℂ] H)
    have hS_hyp : S.IsHyponormal := (isHyponormal_sub_smul_iff T μ).mpr hT
    have hSW : S.IsWeyl := not_not.mp (mem_weylSpectrum_iff.not.mp hnot_weyl)
    have hfin : FiniteDimensional ℂ S.ker := hSW.isFredholm.finite_ker
    have hker_ne : S.ker ≠ ⊥ := by
      intro hbot
      have h0W : (0 : ℂ) ∉ weylSpectrum ℂ S := by
        rw [zero_mem_weylSpectrum_iff, not_not]
        exact hSW
      have hu : IsUnit S :=
        (hS_hyp.isUnit_iff_notMem_weylSpectrum_and_ker_eq_bot).mpr ⟨h0W, hbot⟩
      exact (spectrum.mem_iff.mp hμ_spec) (by
        rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]
        exact hu.neg)
    have hker_eq : S.ker = (S.adjoint).ker :=
      hS_hyp.ker_eq_ker_adjoint_of_isFredholm_of_index_eq_zero hSW.isFredholm hSW.index_eq_zero
    have : CompleteSpace S.ker := S.isClosed_ker.completeSpace_coe
    have : CompleteSpace S.kerᗮ := S.ker.isClosed_orthogonal.completeSpace_coe
    have hM_red_T := hT.isReducing_ker_sub μ
    have hM_red_S : S.ker.IsReducing (S : Module.End ℂ H) := by
      refine (Submodule.isReducing_iff S.ker _).mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · exact S.ker.sub_mem (hM_red_T.mapsTo x hx) (S.ker.smul_mem μ hx)
      · exact S.kerᗮ.sub_mem (hM_red_T.orthogonal_mapsTo x hx) (S.kerᗮ.smul_mem μ hx)
    have hS₂_unit : IsUnit (S.restrict hM_red_S.orthogonal_mapsTo) :=
      isUnit_restrict_orthogonal_ker_of_isReducing hSW.isFredholm.isClosed_range hker_eq hM_red_S
    let T₂ : S.kerᗮ →L[ℂ] S.kerᗮ := T.restrict hM_red_T.orthogonal_mapsTo
    have hS₂_eq : S.restrict hM_red_S.orthogonal_mapsTo =
        T₂ - μ • (1 : S.kerᗮ →L[ℂ] S.kerᗮ) := by ext y; rfl
    have hopen : IsOpen {z : ℂ | IsUnit (T₂ - z • (1 : S.kerᗮ →L[ℂ] S.kerᗮ))} :=
      isOpen_setOf_isUnit_sub_smul T₂
    have hμ_open : μ ∈ {z : ℂ | IsUnit (T₂ - z • (1 : S.kerᗮ →L[ℂ] S.kerᗮ))} := by
      rw [Set.mem_ofPred_eq, ← hS₂_eq]
      exact hS₂_unit
    have hiso : ¬ AccPt μ (𝓟 (spectrum ℂ T)) := by
      intro hacc
      obtain ⟨z, ⟨hz_ne, hz_spec⟩, hz_unit⟩ :=
        ((accPt_iff_frequently.mp hacc).and_eventually (hopen.mem_nhds hμ_open)).exists
      have hT₁_unit : IsUnit (T.restrict hM_red_T.mapsTo - z • (1 : S.ker →L[ℂ] S.ker)) := by
        have heq1 : T.restrict hM_red_T.mapsTo - z • (1 : S.ker →L[ℂ] S.ker) =
            (μ - z) • (1 : S.ker →L[ℂ] S.ker) := by
          ext y
          have hy : (T.restrict hM_red_T.mapsTo y : H) = μ • (y : H) :=
            sub_eq_zero.mp (LinearMap.mem_ker.mp y.property)
          change (T.restrict hM_red_T.mapsTo y : H) - z • (y : H) = (μ - z) • (y : H)
          rw [hy, sub_smul]
        rw [heq1]
        have hne : μ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne)
        exact ⟨⟨(μ - z) • 1, (μ - z)⁻¹ • 1,
          by rw [smul_mul_smul, mul_inv_cancel₀ hne, one_mul, one_smul],
          by rw [smul_mul_smul, inv_mul_cancel₀ hne, one_mul, one_smul]⟩, rfl⟩
      have hTz_unit : IsUnit (T - z • (1 : H →L[ℂ] H)) :=
        isUnit_sub_smul_of_isUnit_restrict_of_isReducing hM_red_T hT₁_unit hz_unit
      exact (spectrum.mem_iff.mp hz_spec) (by
        rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]
        exact hTz_unit.neg)
    exact ⟨hμ_spec, hiso, hker_ne, hfin⟩

/-- **Coburn's Weyl theorem**: for a hyponormal operator `T` on a complex Hilbert space,
`spectrum ℂ T \ weylSpectrum ℂ T = isolatedFiniteEigenvalues ℂ T`. -/
theorem IsHyponormal.sdiff_weylSpectrum_eq_isolatedFiniteEigenvalues {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) :
    spectrum ℂ T \ weylSpectrum ℂ T = isolatedFiniteEigenvalues ℂ T := by
  ext μ
  exact hT.mem_isolatedFiniteEigenvalues_iff.symm

/-- For a hyponormal operator `T` on a complex Hilbert space, `weylSpectrum ℂ T` and
`isolatedFiniteEigenvalues ℂ T` are disjoint. -/
theorem IsHyponormal.disjoint_weylSpectrum_isolatedFiniteEigenvalues {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) :
    Disjoint (weylSpectrum ℂ T) (isolatedFiniteEigenvalues ℂ T) := by
  rw [← hT.sdiff_weylSpectrum_eq_isolatedFiniteEigenvalues]
  exact disjoint_sdiff_self_right

/-- For a hyponormal operator `T` on a complex Hilbert space,
`weylSpectrum ℂ T ∪ isolatedFiniteEigenvalues ℂ T = spectrum ℂ T`. -/
theorem IsHyponormal.weylSpectrum_union_isolatedFiniteEigenvalues {T : H →L[ℂ] H}
    (hT : T.IsHyponormal) :
    weylSpectrum ℂ T ∪ isolatedFiniteEigenvalues ℂ T = spectrum ℂ T := by
  rw [← hT.sdiff_weylSpectrum_eq_isolatedFiniteEigenvalues]
  exact Set.union_sdiff_cancel' (fun _ h ↦ h) (weylSpectrum_subset_spectrum T)

end ComplexHilbert

end CoburnWeyl

/-! ### Section 3: Putnam--Stampfli Countable-Spectrum Normality -/

section PutnamStampfli

/-- The set `isolatedFiniteEigenvalues 𝕜 T` is countable whenever `𝕜` is second-countable. -/
theorem countable_isolatedFiniteEigenvalues {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) :
    (isolatedFiniteEigenvalues 𝕜 T).Countable := by
  let I : Set 𝕜 := {μ ∈ spectrum 𝕜 T | ¬ AccPt μ (𝓟 (spectrum 𝕜 T))}
  have hsub : isolatedFiniteEigenvalues 𝕜 T ⊆ I := fun μ hμ ↦ ⟨hμ.1, hμ.2.1⟩
  have hnoAcc : ∀ μ ∈ I, ¬ AccPt μ (𝓟 I) := fun μ hμ hacc ↦
    hμ.2 (hacc.mono (principal_mono.mpr fun _ h ↦ h.1))
  have : DiscreteTopology I := discreteTopology_of_noAccPts hnoAcc
  have : Countable I := (TopologicalSpace.separableSpace_iff_countable (α := I)).mp inferInstance
  exact (Set.countable_coe_iff.mp ‹Countable I›).mono hsub

private lemma exists_isolated_of_nonempty_compact_countable {S : Set ℂ}
    (hne : S.Nonempty) (hK : IsCompact S) (hc : S.Countable) :
    ∃ μ ∈ S, ¬ AccPt μ (𝓟 S) := by
  have : CompleteSpace S := hK.isClosed.completeSpace_coe
  have : Nonempty S := hne.to_subtype
  have : Countable S := hc.to_subtype
  by_contra! hall
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (X := S)
    (f := fun z : S ↦ ({z} : Set S)) (fun _ ↦ isClosed_singleton) (by ext z; simp)
  have hyx : y = x := interior_subset hy
  rw [hyx] at hy
  have hnhds : ({x} : Set S) ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hy
  rw [nhds_subtype_eq_comap, mem_comap] at hnhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := hnhds
  obtain ⟨z, ⟨hz_ne, hz_mem⟩, hzU⟩ :=
    ((accPt_iff_frequently.mp (hall x.val x.property)).and_eventually hU_nhds).exists
  have hzx : (⟨z, hz_mem⟩ : S) = x := Set.mem_singleton_iff.mp (hU_sub hzU)
  exact hz_ne (congrArg Subtype.val hzx)

private lemma commutator_eq_zero_on_closed_span_eigenspaces {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsHyponormal) :
    let K : Submodule ℂ H := (⨆ μ : ℂ, (T - μ • (1 : H →L[ℂ] H)).ker).topologicalClosure
    IsClosed (K : Set H) ∧ K.IsReducing (T : Module.End ℂ H) ∧
      K ≤ (T.adjoint ∘L T - T ∘L T.adjoint).ker := by
  let E : ℂ → Submodule ℂ H := fun μ ↦ (T - μ • (1 : H →L[ℂ] H)).ker
  let K : Submodule ℂ H := (⨆ μ, E μ).topologicalClosure
  have hK_cl : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_cl.completeSpace_coe
  have hcl : ∀ (S : H →L[ℂ] H), (∀ μ v, v ∈ E μ → S v ∈ E μ) →
      K ∈ Module.End.invtSubmodule (S : Module.End ℂ H) := fun S hS ↦
    Submodule.topologicalClosure_minimal (s := ⨆ μ, E μ) (t := K.comap (S : Module.End ℂ H))
      (iSup_le fun μ v hv ↦ Submodule.le_topologicalClosure _ (le_iSup E μ (hS μ v hv)))
      (hK_cl.preimage S.continuous)
  have hK_T := hcl T fun μ v hv ↦ by
    have hv' : T v = μ • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    exact hv' ▸ (E μ).smul_mem μ hv
  have hK_A := hcl T.adjoint fun μ v hv ↦ by
    have hv' : T v = μ • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    exact (hT.adjoint_apply_eq_star_smul hv') ▸ (E μ).smul_mem (star μ) hv
  have hK_red : K.IsReducing (T : Module.End ℂ H) :=
    isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hK_T, hK_A⟩
  have hle : K ≤ (T.adjoint ∘L T - T ∘L T.adjoint).ker :=
    Submodule.topologicalClosure_minimal (s := ⨆ μ, E μ) (iSup_le fun μ v hv ↦ by
      have h1 : T v = μ • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      have h2 : T.adjoint v = star μ • v := hT.adjoint_apply_eq_star_smul h1
      rw [LinearMap.mem_ker]
      change T.adjoint (T v) - T (T.adjoint v) = 0
      rw [h1, h2, map_smul, map_smul, h1, h2, smul_smul, smul_smul, mul_comm, sub_self])
      (T.adjoint ∘L T - T ∘L T.adjoint).isClosed_ker
  exact ⟨hK_cl, hK_red, hle⟩

/-- **Putnam--Stampfli countable-spectrum theorem**: every hyponormal operator on a complex Hilbert
space whose spectrum is countable is normal. -/
theorem IsHyponormal.isStarNormal_of_countable_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsHyponormal)
    (hc : (spectrum ℂ T).Countable) :
    IsStarNormal T := by
  let K : Submodule ℂ H := (⨆ μ : ℂ, (T - μ • (1 : H →L[ℂ] H)).ker).topologicalClosure
  obtain ⟨hK_cl, hK_red, hK_ker⟩ := commutator_eq_zero_on_closed_span_eigenspaces hT
  have : CompleteSpace K := hK_cl.completeSpace_coe
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have hKo_bot : Kᗮ = ⊥ := by
    by_contra hne_bot
    have : Nontrivial Kᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne_bot
    let T₂ : Kᗮ →L[ℂ] Kᗮ := T.restrict hK_red.orthogonal_mapsTo
    have hKo_red : Kᗮ.IsReducing (T : Module.End ℂ H) :=
      (Submodule.isReducing_orthogonal_iff K _).mpr hK_red
    have hsub_spec : spectrum ℂ T₂ ⊆ spectrum ℂ T :=
      spectrum_restrict_subset_of_isReducing hKo_red
    obtain ⟨μ, hμ_spec, hiso⟩ := exists_isolated_of_nonempty_compact_countable
      (spectrum.nonempty T₂) (spectrum.isCompact ℂ T₂) (hc.mono hsub_spec)
    have hp := (hT.restrict hK_red.orthogonal_mapsTo).mem_pointSpectrum_of_not_accPt_spectrum
      hμ_spec hiso
    rw [mem_pointSpectrum_iff] at hp
    apply hp
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy_ker : (y : H) ∈ (T - μ • (1 : H →L[ℂ] H)).ker := by
      rw [LinearMap.mem_ker] at hy ⊢
      exact congrArg Subtype.val hy
    have hy_K : (y : H) ∈ K := Submodule.le_topologicalClosure _
      (le_iSup (fun ν : ℂ ↦ (T - ν • (1 : H →L[ℂ] H)).ker) μ hy_ker)
    exact Subtype.ext (inner_self_eq_zero (𝕜 := ℂ).mp (y.property (y : H) hy_K))
  have hK_top : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hKo_bot
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, star_eq_adjoint]
  ext x
  have hxK : x ∈ K := by
    rw [hK_top]
    exact Submodule.mem_top
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hK_ker hxK))

/-- **Putnam--Stampfli countable-Weyl-spectrum theorem**: every hyponormal operator on a complex
Hilbert space whose Weyl spectrum is countable is normal. -/
theorem IsHyponormal.isStarNormal_of_countable_weylSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsHyponormal)
    (hc : (weylSpectrum ℂ T).Countable) :
    IsStarNormal T := by
  refine hT.isStarNormal_of_countable_spectrum ?_
  rw [← hT.weylSpectrum_union_isolatedFiniteEigenvalues]
  exact hc.union (countable_isolatedFiniteEigenvalues T)

end PutnamStampfli

/-! ### Section 4: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- The 2D nilpotent shift `shift2Op` on `WithLp 2 (ℂ × ℂ)` has `spectrum ℂ shift2Op = {0}`. -/
theorem spectrum_shift2Op : spectrum ℂ shift2Op = {0} := by
  have : Nontrivial (WithLp 2 (ℂ × ℂ)) :=
    ⟨WithLp.toLp 2 (1, 0), 0, fun h ↦ by
      simpa using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) h⟩
  have hsub : spectrum ℂ shift2Op ⊆ {0} := by
    intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hz0
    have hsq : shift2Op * shift2Op = 0 := by simpa only [sq] using shift2Op_sq
    have hcoeff : (1 : ℂ) - z * z⁻¹ = 0 ∧ z * (z ^ 2)⁻¹ - z⁻¹ = 0 ∧ (z ^ 2)⁻¹ * z - z⁻¹ = 0 := by
      refine ⟨by field_simp [hz0]; ring, by field_simp [hz0]; ring, by field_simp [hz0]; ring⟩
    let R : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
      z⁻¹ • 1 + (z ^ 2)⁻¹ • shift2Op
    have hmul1 : (z • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - shift2Op) * R = 1 := by
      rw [← sub_eq_zero]
      calc (z • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - shift2Op) * R - 1
          = -(1 - z * z⁻¹) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) +
              (z * (z ^ 2)⁻¹ - z⁻¹) • shift2Op - (z ^ 2)⁻¹ • (shift2Op * shift2Op) := by
            dsimp only [R]
            simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
            module
        _ = 0 := by rw [hcoeff.1, hcoeff.2.1, hsq]; module
    have hmul2 : R * (z • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - shift2Op) = 1 := by
      rw [← sub_eq_zero]
      calc R * (z • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - shift2Op) - 1
          = -(1 - z * z⁻¹) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) +
              ((z ^ 2)⁻¹ * z - z⁻¹) • shift2Op - (z ^ 2)⁻¹ • (shift2Op * shift2Op) := by
            dsimp only [R]
            simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
            module
        _ = 0 := by rw [hcoeff.1, hcoeff.2.2, hsq]; module
    exact (spectrum.mem_iff.mp hz) (by
      rw [Algebra.algebraMap_eq_smul_one]
      exact ⟨⟨_, R, hmul1, hmul2⟩, rfl⟩)
  obtain ⟨z, hz⟩ := spectrum.nonempty shift2Op
  have hz0 : z = 0 := Set.mem_singleton_iff.mp (hsub hz)
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hz0 ▸ hz))

/-- `shift2Op` has countable spectrum (`{0}`). -/
theorem countable_spectrum_shift2Op : (spectrum ℂ shift2Op).Countable := by
  rw [spectrum_shift2Op]
  exact Set.countable_singleton 0

/-- `shift2Op` is not normal (confirming that the hyponormality hypothesis in
`IsHyponormal.isStarNormal_of_countable_spectrum` cannot be dropped). -/
theorem not_isStarNormal_shift2Op : ¬ IsStarNormal shift2Op :=
  fun h ↦ not_isStarParanormal_shift2Op h.isStarParanormal

/-- The 2D reflection `reflection2Op` on `WithLp 2 (ℂ × ℂ)` has
`spectrum ℂ reflection2Op = {1, -1}`. -/
theorem spectrum_reflection2Op : spectrum ℂ reflection2Op = {1, -1} := by
  refine Set.Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hsq : reflection2Op * reflection2Op = 1 := by
      have htfae : reflection2Op.IsSymmetryOperator ↔
          reflection2Op ∈ unitary (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∧
            reflection2Op.IsInvolutionOperator :=
        (isSymmetryOperator_tfae reflection2Op).out 1 2
      have h1 : reflection2Op ^ 2 = 1 :=
        (isInvolutionOperator_iff reflection2Op).mp (htfae.mp isSymmetryOperator_reflection2Op).2
      rwa [sq] at h1
    have hden : μ ^ 2 - 1 ≠ 0 := by
      intro h0
      have : (μ - 1) * (μ + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hnot.1 (sub_eq_zero.mp h1)
      · exact hnot.2 (eq_neg_of_add_eq_zero_left h2)
    have hprod1 : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) *
        (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op) =
        (μ ^ 2 - 1) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
      module
    have hprod2 : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op) *
        (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) =
        (μ ^ 2 - 1) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
      module
    have hmul : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) *
        ((μ ^ 2 - 1)⁻¹ • (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op)) = 1 := by
      rw [mul_smul_comm, hprod1, smul_smul, inv_mul_cancel₀ hden, one_smul]
    have hmul' : ((μ ^ 2 - 1)⁻¹ • (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op)) *
        (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) = 1 := by
      rw [smul_mul_assoc, hprod2, smul_smul, inv_mul_cancel₀ hden, one_smul]
    exact (spectrum.mem_iff.mp hμ) (by
      rw [Algebra.algebraMap_eq_smul_one]
      exact ⟨⟨_, _, hmul, hmul'⟩, rfl⟩)
  · intro μ hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl
    · exact one_mem_isolatedFiniteEigenvalues_reflection2Op.1
    · apply pointSpectrum_subset_spectrum
      rw [mem_pointSpectrum_iff]
      intro hbot
      let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
      have hv : v ∈ (reflection2Op - (-1 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _)).ker := by
        rw [LinearMap.mem_ker]
        exact WithLp.ofLp_injective 2 (by simp [v])
      have hv0 : v = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hv)
      simpa [v] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).2) hv0

/-- On the finite-dimensional Hilbert space `WithLp 2 (ℂ × ℂ)`,
`weylSpectrum ℂ reflection2Op = ∅`. -/
theorem weylSpectrum_reflection2Op : weylSpectrum ℂ reflection2Op = ∅ := by
  rw [← essentialSpectrum_eq_weylSpectrum_of_isSelfAdjoint isSymmetryOperator_reflection2Op.1]
  ext μ
  simp only [mem_essentialSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_not]
  exact isFredholm_of_finiteDimensional _

/-- Active `[Nontrivial]` witness for Coburn's Weyl theorem:
`isolatedFiniteEigenvalues ℂ reflection2Op = {1, -1}`. -/
theorem isolatedFiniteEigenvalues_reflection2Op :
    isolatedFiniteEigenvalues ℂ reflection2Op = {1, -1} := by
  have hhyp : reflection2Op.IsHyponormal :=
    isSymmetryOperator_reflection2Op.1.isStarNormal.isQuasinormal.isHyponormal
  rw [← hhyp.sdiff_weylSpectrum_eq_isolatedFiniteEigenvalues, weylSpectrum_reflection2Op,
    Set.sdiff_empty, spectrum_reflection2Op]

end Witnesses

end ContinuousLinearMap
