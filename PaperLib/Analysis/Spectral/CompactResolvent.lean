module

public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Compact Resolvent, Discrete Spectrum, and Simple Poles for Closed Operators

Constructive criteria, bounded-perturbation stability, discrete spectral theory, and
self-adjoint / skew-adjoint simple-pole multiplicity theorems for closed operators
`A : E →ₗ.[ℂ] E` with compact resolvent (`LinearPMap.HasCompactResolvent`), built directly on
`TauCeti`'s compact-resolvent API and `PaperLib.Analysis.Spectral.RieszProjection.SimplePole`.

## Main declarations

* **Criteria & stability**: `LinearPMap.isResolventAt_of_embedding`,
  `LinearPMap.mem_resolventSet_of_embedding`, `LinearPMap.resolvent_eq_of_embedding`,
  `LinearPMap.hasCompactResolvent_of_compact_embedding`,
  `LinearPMap.resolvent_vadd_eq_resolvent_comp`, `LinearPMap.HasCompactResolvent.vadd`.
* **Discrete spectrum**: `LinearPMap.HasCompactResolvent.exists_eigenvector_of_mem_spectrum`,
  `LinearPMap.HasCompactResolvent.mem_spectrum_iff_exists_eigenvector`,
  `LinearPMap.HasCompactResolvent.finite_spectrum_norm_le`,
  `LinearPMap.HasCompactResolvent.not_accPt_spectrum`,
  `LinearPMap.HasCompactResolvent.isIsolatedSpectralPoint_of_mem_spectrum`,
  `LinearPMap.HasCompactResolvent.finiteDimensional_range_pointRieszProjection`,
  `LinearPMap.HasCompactResolvent.finiteDimensional_eigenspace`,
  `LinearPMap.mem_range_pointRieszProjection_of_smul_sub_mem`.
* **Self- and skew-adjoint simple poles**:
  `IsSelfAdjoint.isSimpleSpectralPole_of_hasCompactResolvent`,
  `LinearPMap.isSimpleSpectralPole_of_adjoint_eq_neg_of_hasCompactResolvent`,
  `LinearPMap.range_pointRieszProjection_eq_eigenspace_of_isSelfAdjoint`,
  `LinearPMap.range_pointRieszProjection_eq_eigenspace_of_adjoint_eq_neg`,
  `LinearPMap.finrank_range_pointRieszProjection_eq_finrank_eigenspace_of_isSelfAdjoint`,
  `LinearPMap.finrank_range_pointRieszProjection_eq_finrank_eigenspace_of_adjoint_eq_neg`,
  `IsSelfAdjoint.meromorphicOn_resolvent_of_hasCompactResolvent`,
  `LinearPMap.meromorphicOn_resolvent_of_adjoint_eq_neg_of_hasCompactResolvent`.
* **Witnesses**: `LinearPMap.diagSuccOp`, `LinearPMap.hasCompactResolvent_diagSuccOp`,
  `LinearPMap.isSelfAdjoint_diagSuccOp_one`, `LinearPMap.adjoint_diagSuccOp_I`,
  `LinearPMap.spectrum_diagSuccOp`, `LinearPMap.diagSuccOp_witness`,
  `LinearPMap.hasCompactResolvent_jordanTwoOp`, `LinearPMap.jordanInfOp`,
  `LinearPMap.hasCompactResolvent_jordanInfOp`, `LinearPMap.one_mem_spectrum_jordanInfOp`,
  `LinearPMap.not_isSimpleSpectralPole_jordanInfOp_one`.

## References

* Roberto de A. Capistrano-Filho, William Artiles Roqueta, *Optimal Polynomial Stabilization of
  the Linearized Periodic Whitham--Boussinesq System*, arXiv:2608.25226 (2026) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti.Contour
open scoped ENNReal InnerProductSpace lp

namespace LinearPMap

/-! ## 1. Constructive criteria and perturbation stability for `HasCompactResolvent` -/

section EmbeddingCriterion

variable {𝕜 D E : Type*} [Ring 𝕜]
  [AddCommGroup D] [TopologicalSpace D] [Module 𝕜 D]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]

/-- Constructive resolvent witness from a bounded embedding `ι : D →L[𝕜] E` onto `A.domain`,
an operator `A_D : D →L[𝕜] E` representing `A` on `D`, and a continuous linear isomorphism
`e : D ≃L[𝕜] E` satisfying `e d = z • ι d - A_D d`. Injectivity of `ι` follows automatically
from `hA` and `he`. -/
theorem isResolventAt_of_embedding {ι : D →L[𝕜] E} {A : E →ₗ.[𝕜] E}
    (hdom : A.domain = LinearMap.range ι.toLinearMap) {A_D : D →L[𝕜] E}
    (hA : ∀ d : D, A ⟨ι d, hdom.ge ⟨d, rfl⟩⟩ = A_D d)
    {z : 𝕜} (e : D ≃L[𝕜] E) (he : ∀ d : D, e d = z • ι d - A_D d) :
    IsResolventAt A z (ι ∘L e.symm.toContinuousLinearMap) where
  mem_domain y := hdom.ge ⟨e.symm y, rfl⟩
  smul_sub_apply y := by
    change z • ι (e.symm y) - A ⟨ι (e.symm y), hdom.ge ⟨e.symm y, rfl⟩⟩ = y
    rw [hA (e.symm y), ← he (e.symm y), e.apply_symm_apply]
  apply_smul_sub x := by
    obtain ⟨d, hd⟩ := hdom.le x.property
    have hxd : x = ⟨ι d, hdom.ge ⟨d, rfl⟩⟩ := Subtype.ext hd.symm
    change ι (e.symm (z • (x : E) - A x)) = (x : E)
    rw [hxd, hA d, ← he d, e.symm_apply_apply]

/-- Resolvent membership from the embedding criterion `LinearPMap.isResolventAt_of_embedding`. -/
theorem mem_resolventSet_of_embedding {ι : D →L[𝕜] E} {A : E →ₗ.[𝕜] E}
    (hdom : A.domain = LinearMap.range ι.toLinearMap) {A_D : D →L[𝕜] E}
    (hA : ∀ d : D, A ⟨ι d, hdom.ge ⟨d, rfl⟩⟩ = A_D d)
    {z : 𝕜} (e : D ≃L[𝕜] E) (he : ∀ d : D, e d = z • ι d - A_D d) :
    z ∈ A.continuousResolventSet :=
  (isResolventAt_of_embedding hdom hA e he).mem_continuousResolventSet

/-- Explicit formula `A.resolvent z = ι ∘L e.symm` under the embedding criterion. -/
theorem resolvent_eq_of_embedding {ι : D →L[𝕜] E} {A : E →ₗ.[𝕜] E}
    (hdom : A.domain = LinearMap.range ι.toLinearMap) {A_D : D →L[𝕜] E}
    (hA : ∀ d : D, A ⟨ι d, hdom.ge ⟨d, rfl⟩⟩ = A_D d)
    {z : 𝕜} (e : D ≃L[𝕜] E) (he : ∀ d : D, e d = z • ι d - A_D d) :
    A.resolvent z = ι ∘L e.symm.toContinuousLinearMap :=
  resolvent_eq_of_isResolventAt (isResolventAt_of_embedding hdom hA e he)

/-- **Compact-embedding criterion for compact resolvent.** If `ι : D →L[𝕜] E` is a compact
operator onto `A.domain` intertwining `A_D : D →L[𝕜] E` with `A`, and `e : D ≃L[𝕜] E` satisfies
`e d = z • ι d - A_D d`, then `A` has compact resolvent. -/
theorem hasCompactResolvent_of_compact_embedding {ι : D →L[𝕜] E} (hι : IsCompactOperator ι)
    {A : E →ₗ.[𝕜] E} (hdom : A.domain = LinearMap.range ι.toLinearMap) {A_D : D →L[𝕜] E}
    (hA : ∀ d : D, A ⟨ι d, hdom.ge ⟨d, rfl⟩⟩ = A_D d)
    {z : 𝕜} (e : D ≃L[𝕜] E) (he : ∀ d : D, e d = z • ι d - A_D d) :
    A.HasCompactResolvent := by
  refine HasCompactResolvent.of_isCompactOperator_resolvent
    (mem_resolventSet_of_embedding hdom hA e he) ?_
  rw [resolvent_eq_of_embedding hdom hA e he, ContinuousLinearMap.coe_comp]
  exact hι.comp_clm e.symm.toContinuousLinearMap

end EmbeddingCriterion

section BoundedPerturbation

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- **Resolvent comparison under bounded perturbations.** For `lam ∈ A.continuousResolventSet` and
`mu ∈ (B +ᵥ A).continuousResolventSet`,
`R(mu, B +ᵥ A) = R(lam, A) ∘L (1 + ((lam - mu) • 1 + B) ∘L R(mu, B +ᵥ A))`. -/
theorem resolvent_vadd_eq_resolvent_comp {A : E →ₗ.[𝕜] E} (B : E →L[𝕜] E) {lam mu : 𝕜}
    (hl : lam ∈ A.continuousResolventSet)
    (hm : mu ∈ (B.toLinearMap +ᵥ A).continuousResolventSet) :
    (B.toLinearMap +ᵥ A).resolvent mu =
      A.resolvent lam ∘L
        (1 + ((lam - mu) • (1 : E →L[𝕜] E) + B) ∘L (B.toLinearMap +ᵥ A).resolvent mu) := by
  ext y
  set Rμ := (B.toLinearMap +ᵥ A).resolvent mu
  have hmem : Rμ y ∈ A.domain := resolvent_mem_domain hm y
  have hval : B (Rμ y) + A ⟨Rμ y, hmem⟩ = mu • Rμ y - y := by
    have h := apply_resolvent hm y; rwa [LinearPMap.vadd_apply] at h
  have hlam : lam • Rμ y - A ⟨Rμ y, hmem⟩ = y + ((lam - mu) • Rμ y + B (Rμ y)) := by
    rw [eq_sub_of_add_eq' hval, sub_smul]; abel
  have hres := resolvent_smul_sub_apply hl ⟨Rμ y, hmem⟩
  rw [hlam] at hres
  simpa only [ContinuousLinearMap.comp_apply, _root_.add_apply,
    one_apply_eq_self, _root_.smul_apply] using hres.symm

/-- **Perturbation stability of `HasCompactResolvent`.** If `A` has compact resolvent,
`B : E →L[𝕜] E` is bounded, and `(B +ᵥ A).continuousResolventSet` is nonempty, then `B +ᵥ A` has
compact resolvent. -/
theorem HasCompactResolvent.vadd {A : E →ₗ.[𝕜] E} (hA : A.HasCompactResolvent) (B : E →L[𝕜] E)
    (hne : (B.toLinearMap +ᵥ A).continuousResolventSet.Nonempty) :
    (B.toLinearMap +ᵥ A).HasCompactResolvent := by
  obtain ⟨lam, hl, hc⟩ := hasCompactResolvent_def.mp hA
  obtain ⟨mu, hm⟩ := hne
  refine HasCompactResolvent.of_isCompactOperator_resolvent hm ?_
  rw [resolvent_vadd_eq_resolvent_comp B hl hm, ContinuousLinearMap.coe_comp]
  exact hc.comp_clm _

end BoundedPerturbation

/-! ## 2. Discrete spectrum theorem for general operators with compact resolvent -/

section DiscreteSpectrumField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {A : E →ₗ.[𝕜] E}

/-- Every spectral point of an operator with compact resolvent on a Banach space is an
eigenvalue. -/
theorem HasCompactResolvent.exists_eigenvector_of_mem_spectrum (hcomp : A.HasCompactResolvent)
    {w : 𝕜} (hw : w ∈ A.spectrum) :
    ∃ x : A.domain, (x : E) ≠ 0 ∧ A x = w • (x : E) := by
  obtain ⟨z₀, hz₀⟩ := hcomp.nonempty_continuousResolventSet
  have hne : z₀ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_spectrum_iff A w).mp hw (h ▸ hz₀)
  set μ : 𝕜 := (z₀ - w)⁻¹
  have hμ0 : μ ≠ 0 := inv_ne_zero hne
  have hzw : z₀ - μ⁻¹ = w := by simp [μ]
  have hμspec : μ ∈ _root_.spectrum 𝕜 (A.resolvent z₀) := by
    by_contra hnot
    exact (mem_spectrum_iff A w).mp hw
      (hzw ▸ (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz₀ hμ0).mp hnot)
  have heig : Module.End.HasEigenvalue (A.resolvent z₀ : Module.End 𝕜 E) μ :=
    ((hcomp.isCompactOperator_resolvent hz₀).hasEigenvalue_iff_mem_spectrum hμ0).mpr hμspec
  obtain ⟨v, hv, hv0⟩ := heig.exists_hasEigenvector
  have hKv : A.resolvent z₀ v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  refine ⟨⟨A.resolvent z₀ v, resolvent_mem_domain hz₀ v⟩, ?_, ?_⟩
  · change A.resolvent z₀ v ≠ 0; rw [hKv]; exact smul_ne_zero hμ0 hv0
  · change A ⟨A.resolvent z₀ v, resolvent_mem_domain hz₀ v⟩ = w • A.resolvent z₀ v
    rw [apply_resolvent hz₀ v, hKv]
    have hcoeff : z₀ * μ - 1 = w * μ := by
      calc z₀ * μ - 1 = z₀ * μ - (z₀ - w) * μ := by rw [mul_inv_cancel₀ hne]
        _ = w * μ := by ring
    calc z₀ • (μ • v) - v = (z₀ * μ) • v - (1 : 𝕜) • v := by rw [smul_smul, one_smul]
      _ = (z₀ * μ - 1) • v := by rw [← sub_smul]
      _ = (w * μ) • v := by rw [hcoeff]
      _ = w • (μ • v) := (smul_smul w μ v).symm

/-- For an operator with compact resolvent on a Banach space, the spectrum consists precisely of
its eigenvalues. -/
theorem HasCompactResolvent.mem_spectrum_iff_exists_eigenvector (hcomp : A.HasCompactResolvent)
    (w : 𝕜) : w ∈ A.spectrum ↔ ∃ x : A.domain, (x : E) ≠ 0 ∧ A x = w • (x : E) :=
  ⟨hcomp.exists_eigenvector_of_mem_spectrum, fun ⟨x, hx0, hAx⟩ ↦
    (mem_spectrum_iff A w).mpr fun hw ↦
      hx0 (congrArg Subtype.val (eq_zero_of_apply_eq_smul hw x hAx))⟩

/-- For any operator with compact resolvent on a Banach space and any `R : ℝ`, the set of
spectral points of norm at most `R` is finite. -/
theorem HasCompactResolvent.finite_spectrum_norm_le (hcomp : A.HasCompactResolvent) (R : ℝ) :
    {w ∈ A.spectrum | ‖w‖ ≤ R}.Finite := by
  obtain ⟨z₀, hz₀⟩ := hcomp.nonempty_continuousResolventSet
  have hR0 : 0 < ‖z₀‖ + max R 0 + 1 := by positivity
  set ε : ℝ := (‖z₀‖ + max R 0 + 1)⁻¹
  set S : Set 𝕜 := {μ : 𝕜 | μ ∈ _root_.spectrum 𝕜 (A.resolvent z₀) ∧ ε ≤ ‖μ‖}
  have hS : S.Finite :=
    (hcomp.isCompactOperator_resolvent hz₀).finite_spectrum_norm_ge (inv_pos.mpr hR0)
  let φ : 𝕜 → 𝕜 := fun w ↦ (z₀ - w)⁻¹
  have hmaps : MapsTo φ {w ∈ A.spectrum | ‖w‖ ≤ R} S := by
    rintro w ⟨hw, hwR⟩
    have hne : z₀ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_spectrum_iff A w).mp hw (h ▸ hz₀)
    have hμspec : φ w ∈ _root_.spectrum 𝕜 (A.resolvent z₀) := by
      by_contra hnot
      exact (mem_spectrum_iff A w).mp hw ((show z₀ - (φ w)⁻¹ = w by simp [φ]) ▸
        (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz₀ (inv_ne_zero hne)).mp hnot)
    refine ⟨hμspec, ?_⟩
    rw [norm_inv]
    refine inv_anti₀ (norm_pos_iff.mpr hne) ?_
    calc ‖z₀ - w‖ ≤ ‖z₀‖ + ‖w‖ := norm_sub_le z₀ w
      _ ≤ ‖z₀‖ + max R 0 := by gcongr; exact hwR.trans (le_max_left R 0)
      _ ≤ ‖z₀‖ + max R 0 + 1 := le_add_of_nonneg_right zero_le_one
  have hinj : InjOn φ {w ∈ A.spectrum | ‖w‖ ≤ R} := fun w₁ _ w₂ _ heq ↦ by
    have h1 : z₀ - (φ w₁)⁻¹ = w₁ := by simp [φ]
    have h2 : z₀ - (φ w₂)⁻¹ = w₂ := by simp [φ]
    rw [← h1, ← h2, heq]
  exact Set.Finite.of_finite_image (hS.subset (image_subset_iff.mpr hmaps)) hinj

/-- The spectrum of an operator with compact resolvent on a Banach space has no accumulation
points. -/
theorem HasCompactResolvent.not_accPt_spectrum (hcomp : A.HasCompactResolvent) (z : 𝕜) :
    ¬ AccPt z (𝓟 A.spectrum) := by
  intro hacc
  set S : Set 𝕜 := {w ∈ A.spectrum | ‖w‖ ≤ ‖z‖ + 1}
  have hS : S.Finite := hcomp.finite_spectrum_norm_le (‖z‖ + 1)
  have hball : Metric.ball z 1 ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  have havoid : (S \ {z})ᶜ ∈ 𝓝 z := hS.sdiff.isClosed.compl_mem_nhds (by simp)
  obtain ⟨w, ⟨hne, hwspec⟩, hwball, hwnot⟩ :=
    ((accPt_iff_frequently.mp hacc).and_eventually (Filter.inter_mem hball havoid)).exists
  have hwnorm : ‖w‖ ≤ ‖z‖ + 1 := by
    have hlt : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hwball
    calc ‖w‖ = ‖z + (w - z)‖ := by abel_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 := by gcongr
  exact hwnot ⟨⟨hwspec, hwnorm⟩, hne⟩

end DiscreteSpectrumField

section DiscreteSpectrumComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem pointRieszProjection_eq_zero_of_notMem_spectrum
    {A : E →ₗ.[ℂ] E} {w : ℂ} (hw : w ∉ A.spectrum) : A.pointRieszProjection w = 0 := by
  classical
  rw [pointRieszProjection_def]
  split_ifs with h
  · exact absurd h.mem_spectrum hw
  · rfl

private theorem ker_smul_sub_eq_bot_of_notMem_spectrum
    {A : E →ₗ.[ℂ] E} {w : ℂ} (hw : w ∉ A.spectrum) :
    LinearMap.ker (w • A.domain.subtype - A.toFun) = ⊥ := by
  have hres : w ∈ A.continuousResolventSet := not_not.mp ((mem_spectrum_iff A w).not.mp hw)
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    Submodule.coe_subtype, sub_eq_zero] at hx
  exact eq_zero_of_apply_eq_smul hres x hx.symm

variable [CompleteSpace E] {A : E →ₗ.[ℂ] E}

/-- Every spectral point of an operator with compact resolvent on a complex Banach space is an
isolated spectral point. -/
theorem HasCompactResolvent.isIsolatedSpectralPoint_of_mem_spectrum
    (hcomp : A.HasCompactResolvent) {w : ℂ} (hw : w ∈ A.spectrum) :
    A.IsIsolatedSpectralPoint w := by
  set S : Set ℂ := {s ∈ A.spectrum | ‖s‖ ≤ ‖w‖ + 1}
  have hS : S.Finite := hcomp.finite_spectrum_norm_le (‖w‖ + 1)
  have hU : IsOpen (Metric.ball w 1 ∩ (S \ {w})ᶜ) :=
    Metric.isOpen_ball.inter hS.sdiff.isClosed.isOpen_compl
  have hwU : w ∈ Metric.ball w 1 ∩ (S \ {w})ᶜ := ⟨Metric.mem_ball_self zero_lt_one, by simp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hwU
  refine isIsolatedSpectralPoint_iff.mpr ⟨r, hr, ?_⟩
  ext s
  constructor
  · rintro ⟨hsball, hsspec⟩
    have hsU := hball hsball
    have hsnorm : ‖s‖ ≤ ‖w‖ + 1 := by
      have hlt : ‖s - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hsU.1
      calc ‖s‖ = ‖w + (s - w)‖ := by abel_nf
        _ ≤ ‖w‖ + ‖s - w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + 1 := by gcongr
    by_contra hne
    exact hsU.2 ⟨⟨hsspec, hsnorm⟩, hne⟩
  · intro hs
    rw [mem_singleton_iff.mp hs]
    exact ⟨Metric.mem_ball_self hr, hw⟩

/-- At every `w : ℂ`, the range of the canonical point Riesz projection `A.pointRieszProjection w`
of an operator with compact resolvent is finite-dimensional. -/
theorem HasCompactResolvent.finiteDimensional_range_pointRieszProjection
    (hcomp : A.HasCompactResolvent) (w : ℂ) :
    FiniteDimensional ℂ (LinearMap.range (A.pointRieszProjection w).toLinearMap) := by
  by_cases hw : w ∈ A.spectrum
  · have hiso := hcomp.isIsolatedSpectralPoint_of_mem_spectrum hw
    obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
    rw [pointRieszProjection_eq_rieszProjection hiso hC]
    let M := LinearMap.range (A.rieszProjection C).toLinearMap
    have hMclosed : _root_.IsClosed (M : Set E) := isClosed_range_rieszProjection hC
    obtain ⟨z₀, hz₀⟩ := hcomp.nonempty_continuousResolventSet
    let L : M →L[ℂ] E := z₀ • M.subtypeL - M.subtypeL ∘L spectralPartOnRange hC
    let T : M →L[ℂ] E := (A.resolvent z₀).comp L
    have hT_comp : IsCompactOperator (T : M → E) :=
      (hcomp.isCompactOperator_resolvent hz₀).comp_clm L
    have hT_id : ∀ y : M, T y = (y : E) := fun y ↦ by
      change A.resolvent z₀ (z₀ • (y : E) - (spectralPartOnRange hC y : E)) = (y : E)
      rw [coe_spectralPartOnRange_apply]
      exact resolvent_smul_sub_apply hz₀ ⟨(y : E), range_rieszProjection_le_domain hC y.property⟩
    have hid : IsCompactOperator (_root_.id : M → M) := by
      have hcod := hT_comp.codRestrict (fun y : M ↦ hT_id y ▸ y.property) hMclosed
      convert hcod using 1
      ext y
      exact (hT_id y).symm
    exact FiniteDimensional.of_isCompactOperator_id hid
  · rw [pointRieszProjection_eq_zero_of_notMem_spectrum hw,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    infer_instance

/-- For any operator with compact resolvent and any `w : ℂ`, the eigenspace
`ker (w • I - A)` is finite-dimensional. -/
theorem HasCompactResolvent.finiteDimensional_eigenspace (hcomp : A.HasCompactResolvent) (w : ℂ) :
    FiniteDimensional ℂ (LinearMap.ker (w • A.domain.subtype - A.toFun)) := by
  by_cases hw : w ∈ A.spectrum
  · have hiso := hcomp.isIsolatedSpectralPoint_of_mem_spectrum hw
    have hle : Submodule.map A.domain.subtype (LinearMap.ker (w • A.domain.subtype - A.toFun)) ≤
        LinearMap.range (A.pointRieszProjection w).toLinearMap := by
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Submodule.coe_subtype, sub_eq_zero] at hx
      exact eigenspace_subset_range_pointRieszProjection hiso hx.symm
    have := hcomp.finiteDimensional_range_pointRieszProjection w
    have hfinMap : FiniteDimensional ℂ
        (Submodule.map A.domain.subtype (LinearMap.ker (w • A.domain.subtype - A.toFun))) :=
      Submodule.finiteDimensional_of_le hle
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective A.domain.subtype Subtype.coe_injective
        (LinearMap.ker (w • A.domain.subtype - A.toFun))).symm
  · rw [ker_smul_sub_eq_bot_of_notMem_spectrum hw]
    infer_instance

/-- **Generalized-eigenvector absorption into the Riesz range.** If `s₀` is an isolated spectral
point of `A`, `x ∈ A.domain`, and `(s₀ • I - A) x` lies in `range (A.pointRieszProjection s₀)`,
then `(x : E)` itself lies in `range (A.pointRieszProjection s₀)`. -/
theorem mem_range_pointRieszProjection_of_smul_sub_mem {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) {x : A.domain}
    (hx : s₀ • (x : E) - A x ∈ LinearMap.range (A.pointRieszProjection s₀).toLinearMap) :
    (x : E) ∈ LinearMap.range (A.pointRieszProjection s₀).toLinearMap := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszProjection_eq_rieszProjection hiso hC] at hx ⊢
  let P := A.rieszProjection C
  let N := LinearMap.ker P.toLinearMap
  have hy_ker : (x : E) - P (x : E) ∈ N := by
    change P ((x : E) - P (x : E)) = 0
    rw [P.map_sub, rieszProjection_apply_idem hC, sub_self]
  have hy_dom : (x : E) - P (x : E) ∈ A.domain :=
    A.domain.sub_mem x.property (rieszProjection_mem_domain hC.isIn_resolventSet (x : E))
  let y : (spectralPartOnKer hC.isIn_resolventSet).domain :=
    ⟨⟨(x : E) - P (x : E), hy_ker⟩, (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hy_dom⟩
  have hPsub : P (s₀ • (x : E) - A x) = s₀ • (x : E) - A x := by
    obtain ⟨u, hu⟩ := hx
    have hu' : P u = s₀ • (x : E) - A x := hu
    rw [← hu', rieszProjection_apply_idem hC]
  have hAy : spectralPartOnKer hC.isIn_resolventSet y = s₀ • (y : N) := by
    apply Subtype.ext
    rw [coe_spectralPartOnKer_apply]
    have hsub_dom : (⟨((y : N) : E), hy_dom⟩ : A.domain) =
        x - ⟨P (x : E), rieszProjection_mem_domain hC.isIn_resolventSet (x : E)⟩ := rfl
    change A ⟨((y : N) : E), hy_dom⟩ = s₀ • ((x : E) - P (x : E))
    rw [hsub_dom, map_sub, ← rieszProjection_apply_comm hC.isIn_resolventSet x]
    have hdiff : s₀ • (x : E) - A x - (s₀ • P (x : E) - P (A x)) = 0 := by
      rw [← P.map_smul, ← P.map_sub, hPsub, sub_self]
    have hrearr : A x - P (A x) = s₀ • (x : E) - s₀ • P (x : E) := by
      rw [← sub_eq_zero] at hdiff ⊢
      rw [← neg_zero, ← hdiff]
      abel
    rw [hrearr, smul_sub]
  have hs₀N : s₀ ∈ (spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
    by_contra hnot
    have hspec : s₀ ∈ (spectralPartOnKer hC.isIn_resolventSet).spectrum :=
      (mem_spectrum_iff _ _).mpr hnot
    rw [spectrum_spectralPartOnKer hC] at hspec
    exact hspec.2 (mem_singleton s₀)
  have hy0 : y = 0 := eq_zero_of_apply_eq_smul hs₀N y hAy
  have hdiff0 : (x : E) - P (x : E) = 0 :=
    congrArg (fun u : (spectralPartOnKer hC.isIn_resolventSet).domain ↦ ((u : N) : E)) hy0
  exact ⟨(x : E), (sub_eq_zero.mp hdiff0).symm⟩

end DiscreteSpectrumComplex

/-! ## 3. Self-adjoint and skew-adjoint simple-pole & multiplicity theorems -/

section SelfAndSkewAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- Common symmetry reduction on `M = range P_w`: if `c • spectralPartOnRange hC` is symmetric
for some `c ≠ 0`, then `w` is a simple spectral pole of `A`. -/
private theorem isSimpleSpectralPole_of_isSymmetric_smul_spectralPartOnRange
    (hcomp : A.HasCompactResolvent) {w : ℂ} (hw : w ∈ A.spectrum) {c : ℂ} (hc : c ≠ 0)
    (hsym : ∀ {C : Cycle} (hC : A.IsSpectralCycle {w} C),
      (c • (spectralPartOnRange hC :
        LinearMap.range (A.rieszProjection C).toLinearMap →ₗ[ℂ]
          LinearMap.range (A.rieszProjection C).toLinearMap)).IsSymmetric) :
    A.IsSimpleSpectralPole w := by
  have hiso : A.IsIsolatedSpectralPoint w := hcomp.isIsolatedSpectralPoint_of_mem_spectrum hw
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  let M := LinearMap.range (A.rieszProjection C).toLinearMap
  have hMfin : FiniteDimensional ℂ M := by
    have h := hcomp.finiteDimensional_range_pointRieszProjection w
    rwa [pointRieszProjection_eq_rieszProjection hiso hC] at h
  let A_M := spectralPartOnRange hC
  let T : M →ₗ[ℂ] M := c • (A_M : M →ₗ[ℂ] M)
  have hT : T.IsSymmetric := hsym hC
  let b := hT.eigenvectorBasis rfl
  let lam := hT.eigenvalues rfl
  have hAM_basis : ∀ i : Fin (Module.finrank ℂ M), A_M (b i) = w • b i := by
    intro i
    have hTi : T (b i) = (lam i : ℂ) • b i := hT.apply_eigenvectorBasis rfl i
    have hAi : A_M (b i) = (c⁻¹ * (lam i : ℂ)) • b i := by
      have h1 : c • A_M (b i) = (lam i : ℂ) • b i := hTi
      calc A_M (b i) = c⁻¹ • (c • A_M (b i)) := (inv_smul_smul₀ hc _).symm
        _ = c⁻¹ • ((lam i : ℂ) • b i) := by rw [h1]
        _ = (c⁻¹ * (lam i : ℂ)) • b i := smul_smul _ _ _
    have hbi_ne : b i ≠ 0 := fun h0 ↦ by
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
    have heig_spec : c⁻¹ * (lam i : ℂ) ∈ _root_.spectrum ℂ A_M := by
      intro hunit
      have hinv : ((hunit.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) *
          (algebraMap ℂ (M →L[ℂ] M) (c⁻¹ * (lam i : ℂ)) - A_M) = 1 := hunit.val_inv_mul
      have happ := congrArg (fun S : M →L[ℂ] M ↦ S (b i)) hinv
      rw [mul_apply_eq_comp, _root_.sub_apply, ContinuousLinearMap.algebraMap_apply, hAi,
        sub_self, ContinuousLinearMap.map_zero, one_apply_eq_self] at happ
      exact hbi_ne happ.symm
    rw [spectrum_spectralPartOnRange hC, mem_singleton_iff] at heig_spec
    rwa [heig_spec] at hAi
  have hAM_eq : A_M = w • (1 : M →L[ℂ] M) := by
    ext1 y; have hy := b.sum_repr y
    conv_lhs => rw [← hy, map_sum]
    have hsum : ∑ i : Fin (Module.finrank ℂ M), A_M (b.repr y i • b i) =
        ∑ i : Fin (Module.finrank ℂ M), (w * b.repr y i) • b i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [A_M.map_smul, hAM_basis i, smul_smul, mul_comm]
    rw [hsum]; simp_rw [← smul_smul, ← Finset.smul_sum, hy]; rfl
  exact (isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul hiso hC).mpr hAM_eq

/-- **Simple-pole theorem for self-adjoint operators with compact resolvent.** Every spectral point
of a self-adjoint operator with compact resolvent on a complex Hilbert space is a simple spectral
pole. -/
theorem _root_.IsSelfAdjoint.isSimpleSpectralPole_of_hasCompactResolvent
    (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent) {w : ℂ} (hw : w ∈ A.spectrum) :
    A.IsSimpleSpectralPole w := by
  refine isSimpleSpectralPole_of_isSymmetric_smul_spectralPartOnRange hcomp hw one_ne_zero
    fun {C} hC u v ↦ ?_
  simp only [one_smul, ContinuousLinearMap.coe_coe]
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_spectralPartOnRange_apply,
    coe_spectralPartOnRange_apply]
  exact hA.isFormalAdjoint ⟨(u : H), range_rieszProjection_le_domain hC u.property⟩
    ⟨(v : H), range_rieszProjection_le_domain hC v.property⟩

/-- **Simple-pole and imaginary-axis theorem for skew-adjoint operators with compact resolvent.**
If `A.adjoint = -A` and `A` has compact resolvent on a complex Hilbert space, then every
`w ∈ A.spectrum` is a simple spectral pole with `w.re = 0`. -/
theorem isSimpleSpectralPole_of_adjoint_eq_neg_of_hasCompactResolvent
    (hA : A.adjoint = -A) (hcomp : A.HasCompactResolvent) {w : ℂ} (hw : w ∈ A.spectrum) :
    A.IsSimpleSpectralPole w ∧ w.re = 0 := by
  have hdense : Dense (A.domain : Set H) := dense_domain_of_adjoint_eq_neg hA
  have hskew : ∀ x y : A.domain, ⟪A x, (y : H)⟫_ℂ = -⟪(x : H), A y⟫_ℂ := fun x y ↦ by
    have hy : (y : H) ∈ A.adjoint.domain := by rw [hA, LinearPMap.neg_domain]; exact y.property
    have hfad := adjoint_isFormalAdjoint (T := A) hdense ⟨(y : H), hy⟩ x
    have hadj_y : A.adjoint ⟨(y : H), hy⟩ = -A y :=
      (hA.le.2 (x := ⟨(y : H), hy⟩) (y := y) rfl).trans (LinearPMap.neg_apply A y)
    rw [hadj_y, inner_neg_left] at hfad
    have hconj := congrArg (starRingEnd ℂ) hfad
    simp only [RingHom.map_neg, inner_conj_symm] at hconj; exact hconj.symm
  have hsp : A.IsSimpleSpectralPole w := by
    refine isSimpleSpectralPole_of_isSymmetric_smul_spectralPartOnRange hcomp hw I_ne_zero
      fun {C} hC u v ↦ ?_
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    rw [Submodule.coe_inner, Submodule.coe_inner, SetLike.val_smul, SetLike.val_smul,
      coe_spectralPartOnRange_apply, coe_spectralPartOnRange_apply, inner_smul_left,
      inner_smul_right, Complex.conj_I, hskew ⟨(u : H), range_rieszProjection_le_domain hC
          u.property⟩
        ⟨(v : H), range_rieszProjection_le_domain hC v.property⟩]
    ring
  refine ⟨hsp, ?_⟩
  obtain ⟨x, hx0, hAx⟩ := hcomp.exists_eigenvector_of_mem_spectrum hw
  have h1 := hskew x x
  rw [hAx, inner_smul_left, inner_smul_right] at h1
  have hsum : (starRingEnd ℂ w + w) * ⟪(x : H), (x : H)⟫_ℂ = 0 := by linear_combination h1
  have hconj : starRingEnd ℂ w + w = 0 :=
    (mul_eq_zero.mp hsum).resolve_right (inner_self_ne_zero.mpr hx0)
  have hre : (starRingEnd ℂ w + w).re = 0 := by rw [hconj, Complex.zero_re]
  simp only [Complex.add_re, Complex.conj_re] at hre; linarith

private theorem range_pointRieszProjection_eq_eigenspace_of_forall
    (hcomp : A.HasCompactResolvent) (hsp : ∀ w ∈ A.spectrum, A.IsSimpleSpectralPole w)
    (w : ℂ) :
    LinearMap.range (A.pointRieszProjection w).toLinearMap =
      Submodule.map A.domain.subtype (LinearMap.ker (w • A.domain.subtype - A.toFun)) := by
  by_cases hw : w ∈ A.spectrum
  · exact (isSimpleSpectralPole_iff_range_eq_eigenspace
      (hcomp.isIsolatedSpectralPoint_of_mem_spectrum hw)).mp (hsp w hw)
  · rw [pointRieszProjection_eq_zero_of_notMem_spectrum hw,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero,
      ker_smul_sub_eq_bot_of_notMem_spectrum hw, Submodule.map_bot]

/-- For a self-adjoint operator with compact resolvent, the range of `A.pointRieszProjection w`
equals the `w`-eigenspace for every `w : ℂ`. -/
theorem range_pointRieszProjection_eq_eigenspace_of_isSelfAdjoint
    (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent) (w : ℂ) :
    LinearMap.range (A.pointRieszProjection w).toLinearMap =
      Submodule.map A.domain.subtype (LinearMap.ker (w • A.domain.subtype - A.toFun)) :=
  range_pointRieszProjection_eq_eigenspace_of_forall hcomp
    (fun _ hw ↦ hA.isSimpleSpectralPole_of_hasCompactResolvent hcomp hw) w

/-- For a skew-adjoint operator (`A.adjoint = -A`) with compact resolvent, the range of
`A.pointRieszProjection w` equals the `w`-eigenspace for every `w : ℂ`. -/
theorem range_pointRieszProjection_eq_eigenspace_of_adjoint_eq_neg
    (hA : A.adjoint = -A) (hcomp : A.HasCompactResolvent) (w : ℂ) :
    LinearMap.range (A.pointRieszProjection w).toLinearMap =
      Submodule.map A.domain.subtype (LinearMap.ker (w • A.domain.subtype - A.toFun)) :=
  range_pointRieszProjection_eq_eigenspace_of_forall hcomp
    (fun _ hw ↦ (isSimpleSpectralPole_of_adjoint_eq_neg_of_hasCompactResolvent hA hcomp hw).1) w

/-- Equality of algebraic and geometric multiplicities for a self-adjoint operator with compact
resolvent. -/
theorem finrank_range_pointRieszProjection_eq_finrank_eigenspace_of_isSelfAdjoint
    (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent) (w : ℂ) :
    Module.finrank ℂ (LinearMap.range (A.pointRieszProjection w).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (w • A.domain.subtype - A.toFun)) := by
  rw [range_pointRieszProjection_eq_eigenspace_of_isSelfAdjoint hA hcomp w]
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective A.domain.subtype Subtype.coe_injective
      (LinearMap.ker (w • A.domain.subtype - A.toFun))).symm

/-- Equality of algebraic and geometric multiplicities for a skew-adjoint operator with compact
resolvent. -/
theorem finrank_range_pointRieszProjection_eq_finrank_eigenspace_of_adjoint_eq_neg
    (hA : A.adjoint = -A) (hcomp : A.HasCompactResolvent) (w : ℂ) :
    Module.finrank ℂ (LinearMap.range (A.pointRieszProjection w).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (w • A.domain.subtype - A.toFun)) := by
  rw [range_pointRieszProjection_eq_eigenspace_of_adjoint_eq_neg hA hcomp w]
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective A.domain.subtype Subtype.coe_injective
      (LinearMap.ker (w • A.domain.subtype - A.toFun))).symm

/-- The resolvent of a self-adjoint operator with compact resolvent is meromorphic on all of
`ℂ`. -/
theorem _root_.IsSelfAdjoint.meromorphicOn_resolvent_of_hasCompactResolvent
    (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent) :
    MeromorphicOn A.resolvent Set.univ :=
  meromorphicOn_resolvent_of_forall_isSimpleSpectralPole fun _ ⟨_, hs⟩ ↦
    hA.isSimpleSpectralPole_of_hasCompactResolvent hcomp hs

/-- The resolvent of a skew-adjoint operator with compact resolvent is meromorphic on all of
`ℂ`. -/
theorem meromorphicOn_resolvent_of_adjoint_eq_neg_of_hasCompactResolvent
    (hA : A.adjoint = -A) (hcomp : A.HasCompactResolvent) :
    MeromorphicOn A.resolvent Set.univ :=
  meromorphicOn_resolvent_of_forall_isSimpleSpectralPole fun _ ⟨_, hs⟩ ↦
    (isSimpleSpectralPole_of_adjoint_eq_neg_of_hasCompactResolvent hA hcomp hs).1

end SelfAndSkewAdjoint

/-! ## 4. Concrete infinite-dimensional positive witnesses and Jordan-block counterexamples -/

section Witnesses

private theorem lp_diag_injective (d : ℓ^∞(ℕ, ℂ)) (hd : ∀ n, d n ≠ 0) :
    Function.Injective (lp.diagonalCLM (p := 2) d) := fun _ _ hxy ↦ lp.ext <| funext fun n ↦
  mul_left_cancel₀ (hd n) <| by
    have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hxy
    rwa [lp.diagonalCLM_apply, lp.diagonalCLM_apply] at hn

private def lpDiagInvOp (d : ℓ^∞(ℕ, ℂ)) (hd : ∀ n, d n ≠ 0) (α : ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := LinearMap.range (lp.diagonalCLM (p := 2) d).toLinearMap
  toFun := (α • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap.comp
    (LinearEquiv.ofInjective (lp.diagonalCLM (p := 2) d).toLinearMap
      (lp_diag_injective d hd)).symm.toLinearMap

private theorem lpDiagInvOp_apply (d : ℓ^∞(ℕ, ℂ)) (hd : ∀ n, d n ≠ 0) (α : ℂ)
    (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpDiagInvOp d hd α ⟨lp.diagonalCLM (p := 2) d u, ⟨u, rfl⟩⟩ = α • u := by
  change α • (LinearEquiv.ofInjective (lp.diagonalCLM (p := 2) d).toLinearMap
    (lp_diag_injective d hd)).symm ⟨lp.diagonalCLM (p := 2) d u, ⟨u, rfl⟩⟩ = α • u
  rw [show (⟨lp.diagonalCLM (p := 2) d u, ⟨u, rfl⟩⟩ :
    LinearMap.range (lp.diagonalCLM (p := 2) d).toLinearMap) =
      LinearEquiv.ofInjective (lp.diagonalCLM (p := 2) d).toLinearMap
        (lp_diag_injective d hd) u from rfl,
    LinearEquiv.symm_apply_apply]

private theorem lpDiagInvOp_single_mem_domain (d : ℓ^∞(ℕ, ℂ)) (hd : ∀ n, d n ≠ 0) (α : ℂ)
    (n : ℕ) (c : ℂ) : lp.single 2 n c ∈ (lpDiagInvOp d hd α).domain := by
  refine ⟨lp.single 2 n ((d n)⁻¹ * c), lp.ext <| funext fun m ↦ ?_⟩
  rcases eq_or_ne m n with rfl | hm
  · simp [lp.single_apply, mul_inv_cancel_left₀ (hd m)]
  · simp [lp.single_apply, hm]

private theorem lpDiagInvOp_single (d : ℓ^∞(ℕ, ℂ)) (hd : ∀ n, d n ≠ 0) (α : ℂ)
    (n : ℕ) (c : ℂ) :
    lpDiagInvOp d hd α ⟨lp.single 2 n c, lpDiagInvOp_single_mem_domain d hd α n c⟩ =
      lp.single 2 n (α * (d n)⁻¹ * c) := by
  have heq : (⟨lp.single 2 n c, lpDiagInvOp_single_mem_domain d hd α n c⟩ :
      (lpDiagInvOp d hd α).domain) =
      ⟨lp.diagonalCLM (p := 2) d (lp.single 2 n ((d n)⁻¹ * c)), ⟨_, rfl⟩⟩ := by
    apply Subtype.ext; ext m; rcases eq_or_ne m n with rfl | hm
    · simp [lp.single_apply, mul_inv_cancel_left₀ (hd m)]
    · simp [lp.single_apply, hm]
  rw [heq, lpDiagInvOp_apply, ← lp.single_smul, smul_eq_mul, mul_assoc]

private theorem hasCompactResolvent_lpDiagInvOp (d : ℓ^∞(ℕ, ℂ)) (hd : ∀ n, d n ≠ 0)
    (htend : Tendsto (fun n ↦ ‖d n‖) cofinite (𝓝 0)) {α : ℂ} (hα : α ≠ 0) :
    (lpDiagInvOp d hd α).HasCompactResolvent := by
  let e : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun u ↦ (-α) • u
      map_add' := fun x y ↦ smul_add _ _ _
      map_smul' := fun c x ↦ smul_comm _ _ _
      invFun := fun y ↦ (-α)⁻¹ • y
      left_inv := fun x ↦ inv_smul_smul₀ (neg_ne_zero.mpr hα) x
      right_inv := fun y ↦ smul_inv_smul₀ (neg_ne_zero.mpr hα) y
      continuous_toFun := continuous_id.const_smul (-α)
      continuous_invFun := continuous_id.const_smul (-α)⁻¹ }
  refine hasCompactResolvent_of_compact_embedding (lp.isCompactOperator_diagonalCLM d htend)
    rfl (A_D := α • ContinuousLinearMap.id ℂ _) (lpDiagInvOp_apply d hd α) (z := 0) e fun u ↦ ?_
  change (-α) • u = (0 : ℂ) • lp.diagonalCLM (p := 2) d u - α • u
  rw [zero_smul, zero_sub, neg_smul]

private def invSuccLinfty : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ (((n + 1 : ℕ) : ℂ))⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    change ‖(((n + 1 : ℕ) : ℂ))⁻¹‖ ≤ 1
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by norm_cast; omega)⟩⟩

private theorem invSuccLinfty_apply (n : ℕ) : invSuccLinfty n = (((n + 1 : ℕ) : ℂ))⁻¹ := rfl

private theorem invSuccLinfty_ne_zero (n : ℕ) : invSuccLinfty n ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

private theorem tendsto_norm_invSuccLinfty :
    Tendsto (fun n ↦ ‖invSuccLinfty n‖) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  rw [show (fun n : ℕ ↦ ‖invSuccLinfty n‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) from funext fun n ↦ by
    rw [invSuccLinfty_apply, norm_inv, Complex.norm_natCast, Nat.cast_succ, one_div]]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Unbounded diagonal multiplier operator on `ℓ²(ℕ, ℂ)` sending `eₙ ↦ α * (n + 1) • eₙ`. -/
def diagSuccOp (α : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lpDiagInvOp invSuccLinfty invSuccLinfty_ne_zero α

@[simp]
theorem diagSuccOp_single_mem_domain (α : ℂ) (n : ℕ) (c : ℂ) :
    lp.single 2 n c ∈ (diagSuccOp α).domain :=
  lpDiagInvOp_single_mem_domain invSuccLinfty invSuccLinfty_ne_zero α n c

@[simp]
theorem diagSuccOp_single (α : ℂ) (n : ℕ) (c : ℂ) :
    diagSuccOp α ⟨lp.single 2 n c, diagSuccOp_single_mem_domain α n c⟩ =
      lp.single 2 n (α * ((n + 1 : ℕ) : ℂ) * c) := by
  change lpDiagInvOp invSuccLinfty invSuccLinfty_ne_zero α
    ⟨lp.single 2 n c, lpDiagInvOp_single_mem_domain _ _ α n c⟩ = _
  rw [lpDiagInvOp_single, invSuccLinfty_apply, inv_inv]

/-- For every `α ≠ 0`, `diagSuccOp α` has compact resolvent (with `0` in its resolvent set). -/
theorem hasCompactResolvent_diagSuccOp {α : ℂ} (hα : α ≠ 0) :
    (diagSuccOp α).HasCompactResolvent :=
  hasCompactResolvent_lpDiagInvOp invSuccLinfty invSuccLinfty_ne_zero tendsto_norm_invSuccLinfty hα

/-- `diagSuccOp 1` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_diagSuccOp_one : IsSelfAdjoint (diagSuccOp 1) := by
  have hdense : Dense ((diagSuccOp 1).domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := fun x ↦
    mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) x)
      (Eventually.of_forall fun s ↦ (diagSuccOp 1).domain.sum_mem
        fun n _ ↦ diagSuccOp_single_mem_domain 1 n (x n))
  have hsym : (diagSuccOp 1).IsFormalAdjoint (diagSuccOp 1) := by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
    change ⟪lpDiagInvOp invSuccLinfty invSuccLinfty_ne_zero 1
      ⟨lp.diagonalCLM (p := 2) invSuccLinfty u, ⟨u, rfl⟩⟩,
        lp.diagonalCLM (p := 2) invSuccLinfty v⟫_ℂ =
      ⟪lp.diagonalCLM (p := 2) invSuccLinfty u,
        lpDiagInvOp invSuccLinfty invSuccLinfty_ne_zero 1
          ⟨lp.diagonalCLM (p := 2) invSuccLinfty v, ⟨v, rfl⟩⟩⟫_ℂ
    rw [lpDiagInvOp_apply, lpDiagInvOp_apply, one_smul, one_smul,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [lp.diagonalCLM_apply, invSuccLinfty_apply, RCLike.inner_apply, map_mul, map_inv₀,
      Complex.conj_natCast]
    ring
  have h0 : (0 : ℂ) ∈ (diagSuccOp 1).continuousResolventSet :=
    mem_resolventSet_of_embedding rfl (A_D := (1 : ℂ) • ContinuousLinearMap.id ℂ _)
      (lpDiagInvOp_apply invSuccLinfty invSuccLinfty_ne_zero 1) (z := 0)
      (ContinuousLinearEquiv.neg ℂ) fun d ↦ by
        change -d = (0 : ℂ) • lp.diagonalCLM (p := 2) invSuccLinfty d - (1 : ℂ) • d
        rw [zero_smul, zero_sub, one_smul]
  have hsurj : Function.Surjective (diagSuccOp 1) := fun y ↦
    ⟨⟨(diagSuccOp 1).resolvent 0 (-y), resolvent_mem_domain h0 (-y)⟩,
      by simpa only [zero_smul, zero_sub, neg_neg] using apply_resolvent h0 (-y)⟩
  have hle : diagSuccOp 1 ≤ (diagSuccOp 1).adjoint := hsym.le_adjoint hdense
  have hdom : (diagSuccOp 1).adjoint.domain ≤ (diagSuccOp 1).domain := fun y hy ↦ by
    obtain ⟨u, hu⟩ := hsurj ((diagSuccOp 1).adjoint ⟨y, hy⟩)
    have horth : ∀ z : lp (fun _ : ℕ ↦ ℂ) 2, ⟪(u : lp (fun _ : ℕ ↦ ℂ) 2) - y, z⟫_ℂ = 0 := by
      intro z; obtain ⟨x, rfl⟩ := hsurj z
      rw [inner_sub_left, ← hsym u x, hu, adjoint_isFormalAdjoint hdense ⟨y, hy⟩ x, sub_self]
    have huy : (u : lp (fun _ : ℕ ↦ ℂ) 2) - y = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (horth _)
    rw [← sub_eq_zero.mp huy]; exact u.property
  rw [LinearPMap.isSelfAdjoint_def]
  exact (eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

private theorem diagSuccOp_apply (α : ℂ) (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    diagSuccOp α ⟨lp.diagonalCLM (p := 2) invSuccLinfty d, ⟨d, rfl⟩⟩ = α • d :=
  lpDiagInvOp_apply invSuccLinfty invSuccLinfty_ne_zero α d

/-- `diagSuccOp Complex.I` is skew-adjoint (`A.adjoint = -A`) on `ℓ²(ℕ, ℂ)`. -/
theorem adjoint_diagSuccOp_I :
    (diagSuccOp Complex.I).adjoint = -diagSuccOp Complex.I := by
  have heq : diagSuccOp Complex.I = Complex.I • diagSuccOp 1 := by
    refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
    have ⟨d, hd⟩ := hx
    have h1 : (⟨x, hx⟩ : (diagSuccOp Complex.I).domain) =
        ⟨lp.diagonalCLM (p := 2) invSuccLinfty d, ⟨d, rfl⟩⟩ := Subtype.ext hd.symm
    have h2 : (⟨x, hx'⟩ : (diagSuccOp 1).domain) =
        ⟨lp.diagonalCLM (p := 2) invSuccLinfty d, ⟨d, rfl⟩⟩ := Subtype.ext hd.symm
    change diagSuccOp Complex.I ⟨x, hx⟩ = Complex.I • diagSuccOp 1 ⟨x, hx'⟩
    rw [h1, h2, diagSuccOp_apply, diagSuccOp_apply, one_smul]
  rw [heq, adjoint_smul (diagSuccOp 1) I_ne_zero, Complex.conj_I,
    isSelfAdjoint_def.mp isSelfAdjoint_diagSuccOp_one]
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  change (-Complex.I) • (diagSuccOp 1) ⟨x, hx⟩ = -(Complex.I • (diagSuccOp 1) ⟨x, hx'⟩)
  rw [_root_.neg_smul]

/-- Exact spectrum of `diagSuccOp α` for `α ≠ 0`: `{α * (n + 1) | n : ℕ}`. -/
theorem spectrum_diagSuccOp {α : ℂ} (hα : α ≠ 0) :
    (diagSuccOp α).spectrum = Set.range fun n : ℕ ↦ α * ((n + 1 : ℕ) : ℂ) := by
  ext w
  rw [(hasCompactResolvent_diagSuccOp hα).mem_spectrum_iff_exists_eigenvector]
  constructor
  · rintro ⟨x, hx0, hAx⟩
    have hcoord : ∃ n : ℕ, (x : lp (fun _ : ℕ ↦ ℂ) 2) n ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (lp.ext (funext h))
    obtain ⟨n, hn⟩ := hcoord
    obtain ⟨d, hd⟩ := x.property
    have hxd : x = ⟨lp.diagonalCLM (p := 2) invSuccLinfty d, ⟨d, rfl⟩⟩ := Subtype.ext hd.symm
    rw [hxd, diagSuccOp_apply] at hAx
    have hd' : lp.diagonalCLM (p := 2) invSuccLinfty d = (x : lp (fun _ : ℕ ↦ ℂ) 2) := hd
    change α • d = w • lp.diagonalCLM (p := 2) invSuccLinfty d at hAx
    rw [hd'] at hAx
    have hc1 : α * d n = w * (x : lp (fun _ : ℕ ↦ ℂ) 2) n := by
      simpa using congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hAx
    have hc2 : (((n + 1 : ℕ) : ℂ))⁻¹ * d n = (x : lp (fun _ : ℕ ↦ ℂ) 2) n := by
      simpa [invSuccLinfty_apply] using congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hd
    have hdn : d n = ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n := by
      rw [← hc2, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]
    rw [hdn] at hc1; exact ⟨n, mul_right_cancel₀ hn (by linear_combination hc1)⟩
  · rintro ⟨n, rfl⟩
    refine ⟨⟨lp.single 2 n 1, diagSuccOp_single_mem_domain α n 1⟩, ?_, ?_⟩
    · intro h0; simpa [lp.single_apply] using congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) h0
    · rw [diagSuccOp_single, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]

/-- **Infinite-dimensional positive witness.** On `lp (fun _ : ℕ ↦ ℂ) 2`, both `diagSuccOp 1`
(self-adjoint) and `diagSuccOp Complex.I` (skew-adjoint) have compact resolvent, empty spectral
accumulation set, and simple poles throughout their spectra. -/
theorem diagSuccOp_witness :
    (¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsSelfAdjoint (diagSuccOp 1) ∧ (diagSuccOp 1).HasCompactResolvent ∧
      (∀ z : ℂ, ¬ AccPt z (𝓟 (diagSuccOp 1).spectrum)) ∧
      (∀ w ∈ (diagSuccOp 1).spectrum, (diagSuccOp 1).IsSimpleSpectralPole w) ∧
      (diagSuccOp Complex.I).adjoint = -diagSuccOp Complex.I ∧
      (diagSuccOp Complex.I).HasCompactResolvent ∧
      (∀ z : ℂ, ¬ AccPt z (𝓟 (diagSuccOp Complex.I).spectrum)) ∧
      (∀ w ∈ (diagSuccOp Complex.I).spectrum,
        (diagSuccOp Complex.I).IsSimpleSpectralPole w ∧ w.re = 0) := by
  have h1 := hasCompactResolvent_diagSuccOp (α := 1) one_ne_zero
  have hI := hasCompactResolvent_diagSuccOp (α := Complex.I) I_ne_zero
  exact ⟨lp.not_finite, isSelfAdjoint_diagSuccOp_one, h1,
    fun z ↦ h1.not_accPt_spectrum z,
    fun _ hw ↦ isSelfAdjoint_diagSuccOp_one.isSimpleSpectralPole_of_hasCompactResolvent h1 hw,
    adjoint_diagSuccOp_I, hI, fun z ↦ hI.not_accPt_spectrum z,
    fun _ hw ↦ isSimpleSpectralPole_of_adjoint_eq_neg_of_hasCompactResolvent
      adjoint_diagSuccOp_I hI hw⟩

/-- **Finite-dimensional Jordan-block negative witness.** `jordanTwoOp` on
`EuclideanSpace ℂ (Fin 2)` has compact resolvent, yet `0 ∈ spectrum` is not a simple spectral
pole. -/
theorem hasCompactResolvent_jordanTwoOp :
    (jordanTwoOp.toLinearMap.toPMap ⊤).HasCompactResolvent ∧
      (0 : ℂ) ∈ (jordanTwoOp.toLinearMap.toPMap ⊤).spectrum ∧
      ¬ (jordanTwoOp.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 0 := by
  set A := jordanTwoOp.toLinearMap.toPMap ⊤
  have h0 : (0 : ℂ) ∈ A.spectrum := (not_isSimpleSpectralPole_jordanTwoOp_zero).1.mem_spectrum
  have h1 : (1 : ℂ) ∉ A.spectrum := by
    rw [spectrum_jordanTwoOp, mem_singleton_iff]; exact one_ne_zero
  have hres1 : (1 : ℂ) ∈ A.continuousResolventSet := not_not.mp ((mem_spectrum_iff A 1).not.mp h1)
  exact ⟨HasCompactResolvent.of_isCompactOperator_resolvent hres1
    (isCompactOperator_of_locallyCompactSpace_dom (A.resolvent 1)),
    h0, (not_isSimpleSpectralPole_jordanTwoOp_zero).2⟩

private def invRepeatOneLinfty : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ if n ≤ 1 then 1 else (((n : ℕ) : ℂ))⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; change ‖if n ≤ 1 then (1 : ℂ) else (((n : ℕ) : ℂ))⁻¹‖ ≤ 1
    split_ifs with hn
    · simp
    · rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by norm_cast; omega)⟩⟩

private theorem invRepeatOneLinfty_apply (n : ℕ) :
    invRepeatOneLinfty n = if n ≤ 1 then 1 else (((n : ℕ) : ℂ))⁻¹ := rfl

private theorem invRepeatOneLinfty_ne_zero (n : ℕ) : invRepeatOneLinfty n ≠ 0 := by
  rw [invRepeatOneLinfty_apply]; split_ifs with h
  · exact one_ne_zero
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

private theorem tendsto_norm_invRepeatOneLinfty :
    Tendsto (fun n ↦ ‖invRepeatOneLinfty n‖) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
  intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨max (N + 1) 2, fun n hn ↦ ?_⟩
  have hgt : ¬ n ≤ 1 := by have := le_max_right (N + 1) 2; omega
  have hN1 : N + 1 ≤ n := by have := le_max_left (N + 1) 2; omega
  rw [dist_zero_right, norm_norm, invRepeatOneLinfty_apply]; split_ifs
  rw [norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast hN1)
    _ = 1 / ((N : ℝ) + 1) := by rw [one_div, Nat.cast_succ]
    _ < ε := hN

private def jordanShiftPerturb : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1).smulRight (lp.single 2 0 1)

private theorem jordanShiftPerturb_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    jordanShiftPerturb x n = if n = 0 then x 1 else 0 := by
  change (x 1 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) n = _
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lp.single_apply]
  · simp [lp.single_apply, hn]

/-- **Infinite-dimensional Jordan-block operator** on `ℓ²(ℕ, ℂ)`, adding `jordanShiftPerturb`
to `lpDiagInvOp invRepeatOneLinfty`. -/
def jordanInfOp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  jordanShiftPerturb.toLinearMap +ᵥ lpDiagInvOp invRepeatOneLinfty invRepeatOneLinfty_ne_zero 1

@[simp]
theorem jordanInfOp_single_mem_domain (n : ℕ) (c : ℂ) : lp.single 2 n c ∈ jordanInfOp.domain :=
  lpDiagInvOp_single_mem_domain invRepeatOneLinfty invRepeatOneLinfty_ne_zero 1 n c

/-- Action of `jordanInfOp` on the zeroth basis vector `e₀`. -/
@[simp]
theorem jordanInfOp_single_zero :
    jordanInfOp ⟨lp.single 2 0 1, jordanInfOp_single_mem_domain 0 1⟩ = lp.single 2 0 1 := by
  change (jordanShiftPerturb.toLinearMap +ᵥ
    lpDiagInvOp invRepeatOneLinfty invRepeatOneLinfty_ne_zero 1)
    ⟨lp.single 2 0 1, jordanInfOp_single_mem_domain 0 1⟩ = _
  rw [LinearPMap.vadd_apply, lpDiagInvOp_single, invRepeatOneLinfty_apply]
  simp only [Nat.zero_le, ↓reduceIte, inv_one, mul_one]; ext m
  have hpert : jordanShiftPerturb (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) m = 0 := by
    rw [jordanShiftPerturb_apply]; split_ifs <;> simp [lp.single_apply]
  simp [hpert]

/-- Action of `jordanInfOp` on the first basis vector `e₁`: `jordanInfOp e₁ = e₀ + e₁`. -/
@[simp]
theorem jordanInfOp_single_one :
    jordanInfOp ⟨lp.single 2 1 1, jordanInfOp_single_mem_domain 1 1⟩ =
      lp.single 2 0 1 + lp.single 2 1 1 := by
  change (jordanShiftPerturb.toLinearMap +ᵥ
    lpDiagInvOp invRepeatOneLinfty invRepeatOneLinfty_ne_zero 1)
    ⟨lp.single 2 1 1, jordanInfOp_single_mem_domain 1 1⟩ = _
  rw [LinearPMap.vadd_apply, lpDiagInvOp_single, invRepeatOneLinfty_apply]
  simp only [le_refl, ↓reduceIte, inv_one, mul_one]; ext m
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.coe_coe, jordanShiftPerturb_apply,
    lp.single_apply]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

/-- `jordanInfOp` has compact resolvent, proved via `HasCompactResolvent.vadd` with `0` in its
resolvent set. -/
theorem hasCompactResolvent_jordanInfOp : jordanInfOp.HasCompactResolvent := by
  let ι := lp.diagonalCLM (p := 2) invRepeatOneLinfty
  let U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    -ContinuousLinearMap.id ℂ _ + jordanShiftPerturb
  have hU_apply (y : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
      U y n = if n = 0 then -y 0 + y 1 else -y n := by
    simp only [U, _root_.add_apply, _root_.neg_apply, ContinuousLinearMap.id_apply,
      jordanShiftPerturb_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte]
    · simp [hn]
  have hres0 : (0 : ℂ) ∈ jordanInfOp.continuousResolventSet := by
    refine IsResolventAt.mem_continuousResolventSet (R := ι.comp U)
      ⟨fun y ↦ ⟨U y, rfl⟩, fun y ↦ ?_, fun x ↦ ?_⟩
    · change (0 : ℂ) • ι (U y) - (jordanShiftPerturb.toLinearMap +ᵥ
        lpDiagInvOp invRepeatOneLinfty invRepeatOneLinfty_ne_zero 1) ⟨ι (U y), ⟨U y, rfl⟩⟩ = y
      rw [zero_smul, zero_sub, LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe,
        lpDiagInvOp_apply, one_smul]
      ext n; rcases eq_or_ne n 0 with rfl | hn
      · simp [ι, lp.diagonalCLM_apply, invRepeatOneLinfty_apply, jordanShiftPerturb_apply, hU_apply]
      · simp [jordanShiftPerturb_apply, hU_apply, hn]
    · obtain ⟨d, hd⟩ := x.property
      have hxd : x = ⟨ι d, ⟨d, rfl⟩⟩ := Subtype.ext hd.symm
      change ι (U ((0 : ℂ) • (x : lp (fun _ : ℕ ↦ ℂ) 2) - jordanInfOp x)) =
        (x : lp (fun _ : ℕ ↦ ℂ) 2)
      rw [hxd, zero_smul, zero_sub]
      change ι (U (-(jordanShiftPerturb (ι d) +
        lpDiagInvOp invRepeatOneLinfty invRepeatOneLinfty_ne_zero 1 ⟨ι d, ⟨d, rfl⟩⟩))) = ι d
      rw [lpDiagInvOp_apply, one_smul]; congr 1; ext n; rcases eq_or_ne n 0 with rfl | hn
      · simp [ι, lp.diagonalCLM_apply, invRepeatOneLinfty_apply, hU_apply, jordanShiftPerturb_apply]
      · simp [hU_apply, jordanShiftPerturb_apply, hn]
  exact (hasCompactResolvent_lpDiagInvOp invRepeatOneLinfty invRepeatOneLinfty_ne_zero
    tendsto_norm_invRepeatOneLinfty one_ne_zero).vadd jordanShiftPerturb ⟨0, hres0⟩

/-- `1` lies in the spectrum of `jordanInfOp`. -/
theorem one_mem_spectrum_jordanInfOp : (1 : ℂ) ∈ jordanInfOp.spectrum := by
  rw [hasCompactResolvent_jordanInfOp.mem_spectrum_iff_exists_eigenvector]
  refine ⟨⟨lp.single 2 0 1, jordanInfOp_single_mem_domain 0 1⟩, ?_, ?_⟩
  · intro h0; simpa [lp.single_apply] using congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) h0
  · rw [jordanInfOp_single_zero, one_smul]

/-- **Infinite-dimensional Jordan-block negative witness.** Although `jordanInfOp` has compact
resolvent and `1 ∈ jordanInfOp.spectrum` is an isolated spectral point, `1` is not a simple
spectral pole of `jordanInfOp` (showing the necessity of self-adjointness or skew-adjointness). -/
theorem not_isSimpleSpectralPole_jordanInfOp_one : ¬ jordanInfOp.IsSimpleSpectralPole 1 := by
  intro hsp
  have hiso := hasCompactResolvent_jordanInfOp.isIsolatedSpectralPoint_of_mem_spectrum
    one_mem_spectrum_jordanInfOp
  have he0_mem : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 ∈
      LinearMap.range (jordanInfOp.pointRieszProjection 1).toLinearMap :=
    eigenspace_subset_range_pointRieszProjection hiso
      (x := ⟨lp.single 2 0 1, jordanInfOp_single_mem_domain 0 1⟩)
      (by rw [jordanInfOp_single_zero, one_smul])
  have he1_sub : (1 : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 1 -
      jordanInfOp ⟨lp.single 2 1 1, jordanInfOp_single_mem_domain 1 1⟩ ∈
      LinearMap.range (jordanInfOp.pointRieszProjection 1).toLinearMap := by
    rw [jordanInfOp_single_one, one_smul]
    have heq : lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 1 - (lp.single 2 0 1 + lp.single 2 1 1) =
        -lp.single 2 0 1 := by abel
    rw [heq]; exact Submodule.neg_mem _ he0_mem
  obtain ⟨u, hu⟩ := mem_range_pointRieszProjection_of_smul_sub_mem hiso
    (x := ⟨lp.single 2 1 1, jordanInfOp_single_mem_domain 1 1⟩) he1_sub
  have hP : jordanInfOp.pointRieszProjection 1 (lp.single 2 1 1) = lp.single 2 1 1 := by
    obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
    rw [pointRieszProjection_eq_rieszProjection hiso hC] at hu ⊢
    have hu' : jordanInfOp.rieszProjection C u = lp.single 2 1 1 := hu
    rw [← hu', rieszProjection_apply_idem hC]
  have happ := hsp.apply_pointRieszProjection (lp.single 2 1 1)
  have hdom : (⟨jordanInfOp.pointRieszProjection 1 (lp.single 2 1 1),
      pointRieszProjection_mem_domain hiso _⟩ : jordanInfOp.domain) =
      ⟨lp.single 2 1 1, jordanInfOp_single_mem_domain 1 1⟩ := Subtype.ext hP
  rw [hdom, jordanInfOp_single_one, hP, one_smul] at happ
  simpa [lp.single_apply] using congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) happ

end Witnesses

end LinearPMap

end
