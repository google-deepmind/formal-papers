/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

/-!
# Local Spectral Subspaces, Unbounded Projection Bounds, and Fibered PVMs

Foundational definitions and theorems for the spectral analysis of fibered self-adjoint operators:

1. **Local absolutely continuous spectral subspaces**:
   `TauCeti.ProjValMeasure.absolutelyContinuousSubspaceOn P U` is the closed linear subspace of
   vectors whose diagonal spectral measure restricted to `U` is absolutely continuous with respect
   to Lebesgue measure `volume`.
2. **Unbounded spectral projection and resolvent helpers**: norm-squared shift formula
   `LinearPMap.norm_sq_smul_sub_apply_eq_integral_realSpectralPVM`, eigenvector characterization
   `LinearPMap.mem_range_realSpectralPVM_singleton_iff`, ball projection localization
   `LinearPMap.norm_smul_sub_realSpectralPVM_ball_le`, and spectral-gap resolvent formula
   `LinearPMap.isResolventAt_integral_of_disjoint_ball`.
3. **Fibered bounded operators and fibered PVMs**: `MeasureTheory.fiberedBoundedCLM`
   and `MeasureTheory.fiberedPVM μ P hP`, with pointwise functional calculus and
   preservation of local pure absolute continuity
   (`MeasureTheory.isPurelyAbsolutelyContinuousOn_fiberedPVM`).

## References

* Jonathan Ben-Artzi, Baptiste Morisse, *A uniform ergodic theorem for degenerate flows on the
  annulus*, arXiv:1902.06681 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### Local absolutely continuous spectral subspaces -/

namespace TauCeti.ProjValMeasure

section LocalACSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The local absolutely continuous spectral subspace of a Borel PVM `P` on `ℝ` over a subset
`U ⊆ ℝ`: vectors `ψ` whose restricted diagonal measure `(P.diag ψ).restrict U` is absolutely
continuous with respect to Lebesgue measure `volume`. -/
def absolutelyContinuousSubspaceOn (P : ProjValMeasure ℝ H) (U : Set ℝ) : Submodule ℂ H where
  carrier := {ψ : H | (P.diag ψ).restrict U ≪ volume}
  zero_mem' := by
    change (P.diag 0).restrict U ≪ volume
    rw [P.diag_zero, Measure.restrict_zero]
    exact Measure.AbsolutelyContinuous.zero _
  add_mem' {ψ φ} hψ hφ := by
    change (P.diag (ψ + φ)).restrict U ≪ volume
    have hle : (P.diag (ψ + φ)).restrict U ≤
        (2 : ℝ≥0∞) • (P.diag ψ).restrict U + (2 : ℝ≥0∞) • (P.diag φ).restrict U := by
      have h1 := Measure.restrict_mono_measure (P.diag_add_le ψ φ) U
      simpa only [Measure.restrict_add, Measure.restrict_smul] using h1
    refine (Measure.absolutelyContinuous_of_le hle).trans ?_
    exact (hψ.smul_left (2 : ℝ≥0∞)).add_left (hφ.smul_left (2 : ℝ≥0∞))
  smul_mem' c {ψ} hψ := by
    change (P.diag (c • ψ)).restrict U ≪ volume
    rw [P.diag_smul c ψ, Measure.restrict_smul]
    exact hψ.smul_left (‖c‖ₑ ^ 2)

/-- Definitional equality for `P.absolutelyContinuousSubspaceOn U`. -/
theorem absolutelyContinuousSubspaceOn_def (P : ProjValMeasure ℝ H) (U : Set ℝ) :
    (P.absolutelyContinuousSubspaceOn U : Set H) =
      {ψ : H | (P.diag ψ).restrict U ≪ volume} := (rfl)

/-- Membership characterization for `P.absolutelyContinuousSubspaceOn U`. -/
@[simp, grind =] theorem mem_absolutelyContinuousSubspaceOn_iff (P : ProjValMeasure ℝ H)
    (U : Set ℝ) (ψ : H) :
    ψ ∈ P.absolutelyContinuousSubspaceOn U ↔ (P.diag ψ).restrict U ≪ volume := (Iff.rfl)

/-- The local absolutely continuous spectral subspace `P.absolutelyContinuousSubspaceOn U` is
closed in `H` for every `U : Set ℝ`. -/
theorem isClosed_absolutelyContinuousSubspaceOn (P : ProjValMeasure ℝ H) (U : Set ℝ) :
    IsClosed (P.absolutelyContinuousSubspaceOn U : Set H) := by
  refine IsSeqClosed.isClosed fun u ψ hu hlim ↦ ?_
  refine Measure.AbsolutelyContinuous.mk fun B hB hvol ↦ ?_
  have hun (n : ℕ) : P.diag (u n) (B ∩ U) = 0 := by
    rw [← Measure.restrict_apply hB]
    exact hu n hvol
  let E : ℕ → Set ℝ := fun n ↦ toMeasurable (P.diag (u n)) (B ∩ U)
  let S : Set ℝ := ⋂ n : ℕ, E n
  have hSm : MeasurableSet S := MeasurableSet.iInter fun n ↦ measurableSet_toMeasurable _ _
  have hBU_sub : B ∩ U ⊆ S := subset_iInter fun n ↦ subset_toMeasurable _ _
  have huS (n : ℕ) : P.proj S hSm (u n) = 0 := by
    rw [← P.diag_apply_eq_zero_iff hSm]
    refine measure_mono_null (iInter_subset E n) ?_
    rw [measure_toMeasurable]
    exact hun n
  have hψS : P.proj S hSm ψ = 0 :=
    tendsto_nhds_unique (((P.proj S hSm).continuous.tendsto ψ).comp hlim)
      (by simp [Function.comp_def, huS])
  have hdiagS : P.diag ψ S = 0 := (P.diag_apply_eq_zero_iff hSm ψ).2 hψS
  rw [Measure.restrict_apply hB]
  exact measure_mono_null hBU_sub hdiagS

/-- Over `Set.univ`, `P.absolutelyContinuousSubspaceOn Set.univ` coincides with
`P.absolutelyContinuousSubspace`. -/
@[simp] theorem absolutelyContinuousSubspaceOn_univ (P : ProjValMeasure ℝ H) :
    P.absolutelyContinuousSubspaceOn Set.univ = P.absolutelyContinuousSubspace := by
  ext ψ
  simp [Measure.restrict_univ]

/-- Local pure absolute continuity on `U` is equivalent to
`P.absolutelyContinuousSubspaceOn U = ⊤`. -/
theorem isPurelyAbsolutelyContinuousOn_iff_absolutelyContinuousSubspaceOn_eq_top
    (P : ProjValMeasure ℝ H) (U : Set ℝ) :
    P.IsPurelyAbsolutelyContinuousOn U ↔ P.absolutelyContinuousSubspaceOn U = ⊤ := by
  simp [Submodule.eq_top_iff']

/-- Polarized spectral measures of vectors in `P.absolutelyContinuousSubspaceOn U` vanish on all
Lebesgue-null measurable subsets of `U`. -/
theorem polarizedComplexMeasure_apply_eq_zero_of_mem_absolutelyContinuousSubspaceOn
    (P : ProjValMeasure ℝ H) {U : Set ℝ} {ψ : H} (hψ : ψ ∈ P.absolutelyContinuousSubspaceOn U)
    (g : H) {B : Set ℝ} (hBU : B ⊆ U) (hB : MeasurableSet B) (hvol : volume B = 0) :
    P.polarizedComplexMeasure ψ g B = 0 := by
  have hres0 : (P.diag ψ).restrict U B = 0 := hψ hvol
  rw [Measure.restrict_apply hB, inter_eq_left.mpr hBU, P.diag_apply_eq_zero_iff hB ψ] at hres0
  calc P.polarizedComplexMeasure ψ g B
      = ⟪ψ, P.proj B hB g⟫_ℂ := P.polarizedComplexMeasure_apply ψ g B hB
    _ = ⟪P.proj B hB ψ, g⟫_ℂ := ((P.isSelfAdjoint_proj B hB).isSymmetric ψ g).symm
    _ = 0 := by rw [hres0, inner_zero_left]

/-- Symmetric right-argument form of
`polarizedComplexMeasure_apply_eq_zero_of_mem_absolutelyContinuousSubspaceOn`. -/
theorem polarizedComplexMeasure_apply_eq_zero_of_mem_absolutelyContinuousSubspaceOn_right
    (P : ProjValMeasure ℝ H) {U : Set ℝ} {ψ : H} (hψ : ψ ∈ P.absolutelyContinuousSubspaceOn U)
    (g : H) {B : Set ℝ} (hBU : B ⊆ U) (hB : MeasurableSet B) (hvol : volume B = 0) :
    P.polarizedComplexMeasure g ψ B = 0 := by
  have hres0 : (P.diag ψ).restrict U B = 0 := hψ hvol
  rw [Measure.restrict_apply hB, inter_eq_left.mpr hBU, P.diag_apply_eq_zero_iff hB ψ] at hres0
  rw [P.polarizedComplexMeasure_apply g ψ B hB, hres0, inner_zero_right]

end LocalACSubspace

end TauCeti.ProjValMeasure

/-! ### Unbounded spectral projection and resolvent helpers -/

namespace LinearPMap

open TauCeti (BoundedBorelFunction ProjValMeasure)
open TauCeti.ProjValMeasure (resolventSymbol)

section UnboundedHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma integrable_id_of_integrable_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsq : Integrable (fun t : ℝ ↦ t ^ 2) ν) : Integrable (fun t : ℝ ↦ t) ν := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono' continuous_id.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

/-- Squared norm of a real shift `(r : ℂ) • x - A x` expressed via `A.realSpectralPVM hA`. -/
theorem norm_sq_smul_sub_apply_eq_integral_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (r : ℝ) (x : A.domain) :
    ‖(r : ℂ) • (x : H) - A x‖ ^ 2 =
      ∫ t : ℝ, (r - t) ^ 2 ∂((A.realSpectralPVM hA).diag (x : H)) := by
  set P := A.realSpectralPVM hA
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag (x : H)) :=
    (mem_domain_iff_integrable_sq_realSpectralPVM hA (x : H)).1 x.property
  have hid : Integrable (fun t : ℝ ↦ t) (P.diag (x : H)) :=
    integrable_id_of_integrable_sq hsq
  have hidC : Integrable (fun t : ℝ ↦ (t : ℂ)) (P.diag (x : H)) :=
    Complex.ofRealCLM.integrable_comp hid
  have hre : (⟪(x : H), A x⟫_ℂ).re = ∫ t : ℝ, t ∂(P.diag (x : H)) := by
    rw [inner_self_apply_eq_integral_realSpectralPVM hA x]
    change (∫ t : ℝ, (t : ℂ) ∂(P.diag (x : H))).re = _
    have hc := Complex.reCLM.integral_comp_comm hidC
    simpa using hc.symm
  have hnorm_sq : ‖(r : ℂ) • (x : H) - A x‖ ^ 2 =
      r ^ 2 * ‖(x : H)‖ ^ 2 - 2 * r * (⟪(x : H), A x⟫_ℂ).re + ‖A x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hc : Integrable (fun _ : ℝ ↦ r ^ 2) (P.diag (x : H)) := integrable_const _
  have hl : Integrable (fun t : ℝ ↦ 2 * r * t) (P.diag (x : H)) := hid.const_mul _
  have h12 : ∫ t : ℝ, (r ^ 2 - 2 * r * t) ∂(P.diag (x : H)) =
      r ^ 2 * ‖(x : H)‖ ^ 2 - 2 * r * ∫ t : ℝ, t ∂(P.diag (x : H)) := by
    calc ∫ t : ℝ, (r ^ 2 - 2 * r * t) ∂(P.diag (x : H))
        = (∫ _ : ℝ, r ^ 2 ∂(P.diag (x : H))) - ∫ t : ℝ, 2 * r * t ∂(P.diag (x : H)) :=
            integral_sub hc hl
      _ = r ^ 2 * ‖(x : H)‖ ^ 2 - 2 * r * ∫ t : ℝ, t ∂(P.diag (x : H)) := by
            rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm (‖(x : H)‖ ^ 2),
              integral_const_mul]
  calc ‖(r : ℂ) • (x : H) - A x‖ ^ 2
      = r ^ 2 * ‖(x : H)‖ ^ 2 - 2 * r * (⟪(x : H), A x⟫_ℂ).re + ‖A x‖ ^ 2 := hnorm_sq
    _ = (∫ t : ℝ, (r ^ 2 - 2 * r * t) ∂(P.diag (x : H))) +
          ∫ t : ℝ, t ^ 2 ∂(P.diag (x : H)) := by
        rw [hre, ← h12, norm_sq_apply_eq_integral_realSpectralPVM hA x]
    _ = ∫ t : ℝ, (r ^ 2 - 2 * r * t + t ^ 2) ∂(P.diag (x : H)) :=
        (integral_add (hc.sub hl) hsq).symm
    _ = ∫ t : ℝ, (r - t) ^ 2 ∂(P.diag (x : H)) := by
        congr 1; ext t; ring

/-- Characterization of eigenvectors of a self-adjoint operator `A` via singleton spectral
projections of `A.realSpectralPVM hA`. -/
theorem mem_range_realSpectralPVM_singleton_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (r : ℝ) (x : H) :
    x ∈ ((A.realSpectralPVM hA).proj {r} (measurableSet_singleton r)).range ↔
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = (r : ℂ) • x := by
  set P := A.realSpectralPVM hA
  constructor
  · rintro ⟨u, rfl⟩
    have hdiag : P.diag (P.proj {r} (measurableSet_singleton r) u) =
        (P.diag u).restrict {r} := P.diag_proj {r} (measurableSet_singleton r) u
    have hsq_mem : Integrable (fun t : ℝ ↦ t ^ 2)
        (P.diag (P.proj {r} (measurableSet_singleton r) u)) := by
      rw [hdiag]
      refine (integrable_const (r ^ 2)).mono' (continuous_pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_singleton r)] with t ht
      rw [mem_singleton_iff] at ht
      subst ht
      simp [Real.norm_of_nonneg (sq_nonneg _)]
    have hx : P.proj {r} (measurableSet_singleton r) u ∈ A.domain :=
      (mem_domain_iff_integrable_sq_realSpectralPVM hA _).2 hsq_mem
    refine ⟨hx, ?_⟩
    have hzero : ‖(r : ℂ) • P.proj {r} (measurableSet_singleton r) u -
        A ⟨P.proj {r} (measurableSet_singleton r) u, hx⟩‖ ^ 2 = 0 := by
      rw [norm_sq_smul_sub_apply_eq_integral_realSpectralPVM hA r ⟨_, hx⟩, hdiag]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_singleton r)] with t ht
      rw [mem_singleton_iff] at ht
      simp [ht]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  · rintro ⟨hx, hAx⟩
    have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag x) :=
      (mem_domain_iff_integrable_sq_realSpectralPVM hA x).1 hx
    have hid : Integrable (fun t : ℝ ↦ t) (P.diag x) := integrable_id_of_integrable_sq hsq
    have hint : Integrable (fun t : ℝ ↦ (r - t) ^ 2) (P.diag x) := by
      have heq : (fun t : ℝ ↦ (r - t) ^ 2) = fun t ↦ r ^ 2 - 2 * r * t + t ^ 2 := by
        ext t; ring
      rw [heq]
      exact ((integrable_const (r ^ 2)).sub (hid.const_mul (2 * r))).add hsq
    have hzero : ∫ t : ℝ, (r - t) ^ 2 ∂(P.diag x) = 0 := by
      rw [← norm_sq_smul_sub_apply_eq_integral_realSpectralPVM hA r ⟨x, hx⟩, hAx, sub_self,
        norm_zero, zero_pow two_ne_zero]
    have hae : (fun t : ℝ ↦ (r - t) ^ 2) =ᵐ[P.diag x] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 hzero
    have hcompl : P.diag x ({r} : Set ℝ)ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with t ht hnot
      rw [mem_compl_iff, mem_singleton_iff] at hnot
      exact hnot (by linarith [sq_eq_zero_iff.mp ht])
    exact ⟨x, (P.proj_apply_eq_self_iff_diag_compl_eq_zero
      (measurableSet_singleton r) x).2 hcompl⟩

/-- Every spectral projection onto a ball `Metric.ball r ε` maps `H` into `A.domain`. -/
theorem mem_domain_realSpectralPVM_ball {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (r ε : ℝ) (u : H) :
    (A.realSpectralPVM hA).proj (Metric.ball r ε) measurableSet_ball u ∈ A.domain := by
  set P := A.realSpectralPVM hA
  rw [mem_domain_iff_integrable_sq_realSpectralPVM hA,
    P.diag_proj (Metric.ball r ε) measurableSet_ball u]
  refine (integrable_const ((|r| + |ε|) ^ 2)).mono'
    (continuous_pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
  have htr : |t - r| < ε := by simpa [Real.dist_eq] using ht
  have ht_le : |t| ≤ |r| + |ε| := by
    calc |t| = |(t - r) + r| := by ring_nf
      _ ≤ |t - r| + |r| := abs_add_le _ _
      _ ≤ |ε| + |r| := add_le_add (htr.le.trans (le_abs_self ε)) le_rfl
      _ = |r| + |ε| := add_comm _ _
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
  exact pow_le_pow_left₀ (abs_nonneg t) ht_le 2

/-- Spectral localization estimate: vectors in the range of `(A.realSpectralPVM hA).proj
(Metric.ball r ε)` satisfy `‖r • x - A x‖ ≤ ε * ‖x‖`. -/
theorem norm_smul_sub_realSpectralPVM_ball_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (r : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (u : H) :
    let x := (A.realSpectralPVM hA).proj (Metric.ball r ε) measurableSet_ball u
    ‖(r : ℂ) • x - A ⟨x, mem_domain_realSpectralPVM_ball hA r ε u⟩‖ ≤ ε * ‖x‖ := by
  intro x
  set P := A.realSpectralPVM hA
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg x))).1 ?_
  rw [norm_sq_smul_sub_apply_eq_integral_realSpectralPVM hA r ⟨x, _⟩, mul_pow,
    ← P.diag_real_univ x, P.diag_proj (Metric.ball r ε) measurableSet_ball u]
  calc ∫ t : ℝ, (r - t) ^ 2 ∂((P.diag u).restrict (Metric.ball r ε))
      ≤ ∫ _ : ℝ, ε ^ 2 ∂((P.diag u).restrict (Metric.ball r ε)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
        have htr : |r - t| ≤ ε := by
          rw [abs_sub_comm]; exact (by simpa [Real.dist_eq] using ht : |t - r| < ε).le
        rw [← sq_abs (r - t)]
        exact pow_le_pow_left₀ (abs_nonneg _) htr 2
    _ = ε ^ 2 * ((P.diag u).restrict (Metric.ball r ε)).real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

/-- Bounded Borel symbol equal to `((r : ℂ) - t)⁻¹` outside `Metric.ball r ε` and `0` inside. -/
def resolventOutsideBallSymbol (r : ℝ) {ε : ℝ} (hε : 0 < ε) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ by
      classical exact if t ∈ Metric.ball r ε then (0 : ℂ) else ((r : ℂ) - (t : ℂ))⁻¹)
    (by
      classical
      exact Measurable.ite measurableSet_ball measurable_const
        ((continuous_const.sub Complex.continuous_ofReal).measurable.inv))
    ⟨ε⁻¹, inv_nonneg.2 hε.le, fun t ↦ by
      classical
      by_cases ht : t ∈ Metric.ball r ε
      · simp [ht, inv_nonneg.2 hε.le]
      · simp only [ht, ↓reduceIte, norm_inv]
        have hle : ε ≤ ‖(r : ℂ) - (t : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact not_lt.mp (by simpa [Real.dist_eq] using ht)
        exact inv_anti₀ hε hle⟩

@[simp] theorem resolventOutsideBallSymbol_apply (r : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    resolventOutsideBallSymbol r hε t =
      by classical exact if t ∈ Metric.ball r ε then (0 : ℂ) else ((r : ℂ) - (t : ℂ))⁻¹ :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma neg_I_im_ne_zero_fs : (-Complex.I).im ≠ 0 := by simp

private lemma neg_I_sub_ofReal_ne_zero_fs (t : ℝ) : -Complex.I - (t : ℂ) ≠ 0 :=
  fun h ↦ by simpa using congrArg Complex.im h

/-- Resolvent representation outside a spectral gap: if `Metric.ball r ε` is disjoint from
`Complex.ofReal ⁻¹' A.spectrum`, then
`(A.realSpectralPVM hA).integral (resolventOutsideBallSymbol r hε)` is a resolvent of `A` at
`(r : ℂ)`. -/
theorem isResolventAt_integral_of_disjoint_ball {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (r : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdisj : Disjoint (Metric.ball r ε) (Complex.ofReal ⁻¹' A.spectrum)) :
    IsResolventAt A (r : ℂ)
      ((A.realSpectralPVM hA).integral (resolventOutsideBallSymbol r hε)) := by
  set P := A.realSpectralPVM hA
  set φ := resolventOutsideBallSymbol r hε
  set rNeg := resolventSymbol (-Complex.I) neg_I_im_ne_zero_fs
  have hresNeg : A.resolvent (-Complex.I) = P.integral rNeg :=
    resolvent_eq_integral_realSpectralPVM hA neg_I_im_ne_zero_fs
  have hproj0 : P.proj (Metric.ball r ε) measurableSet_ball = 0 :=
    realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_ball hdisj
  have hae : (Metric.ball r ε)ᶜ ∈ P.ae :=
    (P.proj_eq_zero_iff_compl_mem_ae (Metric.ball r ε) measurableSet_ball).1 hproj0
  have hident : ⇑(rNeg - φ) =ᶠ[P.ae] ⇑(((r : ℂ) + Complex.I) • (rNeg * φ)) := by
    filter_upwards [hae] with t ht
    have ht_not : t ∉ Metric.ball r ε := ht
    have hrt : (r : ℂ) - (t : ℂ) ≠ 0 := by
      intro h0
      have heq : t = r := by
        simpa using (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm
      apply ht_not; simp [heq, hε]
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.mul_apply, rNeg, φ]
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply, resolventOutsideBallSymbol_apply]
    classical
    by_cases ht' : t ∈ Metric.ball r ε
    · exact absurd ht' ht_not
    · simp only [ht', ↓reduceIte, smul_eq_mul]
      field_simp [neg_I_sub_ofReal_ne_zero_fs t, hrt]
      ring
  have hmul : A.resolvent (-Complex.I) - P.integral φ =
      ((r : ℂ) + Complex.I) • (A.resolvent (-Complex.I) * P.integral φ) := by
    rw [hresNeg, ← _root_.map_sub P.integral, P.integral_congr_ae hident, _root_.map_smul,
      map_mul]
  have hmul' : A.resolvent (-Complex.I) - P.integral φ =
      ((r : ℂ) + Complex.I) • (P.integral φ * A.resolvent (-Complex.I)) := by
    rw [hmul, hresNeg, ← map_mul, ← map_mul, mul_comm φ rNeg]
  have hdom (y : H) : P.integral φ y ∈ A.domain := by
    have heq := congrArg (fun T : H →L[ℂ] H ↦ T y) hmul
    change A.resolvent (-Complex.I) y - P.integral φ y =
      ((r : ℂ) + Complex.I) • A.resolvent (-Complex.I) (P.integral φ y) at heq
    have hrew : P.integral φ y =
        A.resolvent (-Complex.I) (y - ((r : ℂ) + Complex.I) • P.integral φ y) := by
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]
      linear_combination (norm := module) -heq
    rw [hrew]
    exact resolvent_mem_domain hA.neg_I_mem_continuousResolventSet _
  refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · have heq := congrArg (fun T : H →L[ℂ] H ↦ T y) hmul
    change A.resolvent (-Complex.I) y - P.integral φ y =
      ((r : ℂ) + Complex.I) • A.resolvent (-Complex.I) (P.integral φ y) at heq
    have hrew : P.integral φ y =
        A.resolvent (-Complex.I) (y - ((r : ℂ) + Complex.I) • P.integral φ y) := by
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]
      linear_combination (norm := module) -heq
    have hs := smul_sub_apply_resolvent hA.neg_I_mem_continuousResolventSet
      (y - ((r : ℂ) + Complex.I) • P.integral φ y)
    have hsub : (⟨A.resolvent (-Complex.I) (y - ((r : ℂ) + Complex.I) • P.integral φ y),
        resolvent_mem_domain hA.neg_I_mem_continuousResolventSet _⟩ : A.domain) =
        ⟨P.integral φ y, hdom y⟩ :=
      Subtype.ext hrew.symm
    rw [hsub, ← hrew] at hs
    rw [add_smul] at hs
    linear_combination (norm := module) hs
  · set u := (-Complex.I) • (x : H) - A x
    have hx : A.resolvent (-Complex.I) u = (x : H) :=
      resolvent_smul_sub_apply hA.neg_I_mem_continuousResolventSet x
    have heq := congrArg (fun T : H →L[ℂ] H ↦ T u) hmul'
    change A.resolvent (-Complex.I) u - P.integral φ u =
      ((r : ℂ) + Complex.I) • P.integral φ (A.resolvent (-Complex.I) u) at heq
    rw [hx] at heq
    have hsplit : (r : ℂ) • (x : H) - A x = u + ((r : ℂ) + Complex.I) • (x : H) := by
      dsimp [u]; module
    rw [hsplit, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    linear_combination (norm := module) -heq

end UnboundedHelpers

end LinearPMap

/-! ### Fibered bounded operators and fibered projection-valued measures -/

namespace MeasureTheory

open TauCeti (BoundedBorelFunction ProjValMeasure)
open TauCeti.ProjValMeasure

section FiberedBounded

variable {M H' : Type*} [MeasurableSpace M]
  [NormedAddCommGroup H'] [NormedSpace ℂ H']

private lemma aestronglyMeasurable_fibered_simpleFunc (μ : Measure M)
    {T : M → H' →L[ℂ] H'} (hT : ∀ v : H', AEStronglyMeasurable (fun m ↦ T m v) μ)
    (s : SimpleFunc M H') : AEStronglyMeasurable (fun m ↦ T m (s m)) μ := by
  have heq : (fun m ↦ T m (s m)) =
      fun m ↦ ∑ v ∈ s.range, (s ⁻¹' {v}).indicator (fun m' ↦ T m' v) m := by
    funext m
    rw [Finset.sum_eq_single_of_mem (s m) (s.mem_range_self m) fun v _ hv ↦
      Set.indicator_of_notMem (fun (hm : s m = v) ↦ hv hm.symm) _]
    exact (Set.indicator_of_mem (show m ∈ s ⁻¹' {s m} from rfl)
      (fun m' ↦ T m' (s m))).symm
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum s.range fun v _ ↦
    (hT v).indicator (s.measurableSet_fiber v)

/-- Fiberwise application of a pointwise `AEStronglyMeasurable` family of bounded linear
operators preserves `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_fibered_apply (μ : Measure M)
    {T : M → H' →L[ℂ] H'} (hT : ∀ v : H', AEStronglyMeasurable (fun m ↦ T m v) μ)
    {g : M → H'} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun m ↦ T m (g m)) μ := by
  let g' := hg.mk g
  have hsm : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hseq (n : ℕ) : AEStronglyMeasurable (fun m ↦ T m (hsm.approx n m)) μ :=
    aestronglyMeasurable_fibered_simpleFunc μ hT (hsm.approx n)
  have hlim : ∀ m, Tendsto (fun n ↦ T m (hsm.approx n m)) atTop (𝓝 (T m (g' m))) := fun m ↦
    ((T m).continuous.tendsto (g' m)).comp (hsm.tendsto_approx m)
  have hmeas' : AEStronglyMeasurable (fun m ↦ T m (g' m)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hseq (Eventually.of_forall hlim)
  exact hmeas'.congr (hg.ae_eq_mk.mono fun m hm ↦ congrArg (T m) hm.symm)

private lemma memLp_fibered_apply (μ : Measure M) {T : M → H' →L[ℂ] H'} {C : ℝ}
    (hnorm : ∀ᵐ m ∂μ, ‖T m‖ ≤ C)
    (hT : ∀ v : H', AEStronglyMeasurable (fun m ↦ T m v) μ) (f : Lp H' 2 μ) :
    MemLp (fun m ↦ T m ((f : M → H') m)) 2 μ :=
  MemLp.mono' ((Lp.memLp f).norm.const_mul C)
    (aestronglyMeasurable_fibered_apply μ hT (Lp.aestronglyMeasurable f))
    (hnorm.mono fun m hm ↦
      ((T m).le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))

/-- Continuous linear operator on `Lp H' 2 μ` induced by a uniformly `μ`-a.e. bounded and
`AEStronglyMeasurable` family of fiber operators `T : M → H' →L[ℂ] H'`. -/
def fiberedBoundedCLM (μ : Measure M) (T : M → H' →L[ℂ] H') (C : ℝ) (hC : 0 ≤ C)
    (hnorm : ∀ᵐ m ∂μ, ‖T m‖ ≤ C) (hT : ∀ v : H', AEStronglyMeasurable (fun m ↦ T m v) μ) :
    Lp H' 2 μ →L[ℂ] Lp H' 2 μ :=
  let L : Lp H' 2 μ →ₗ[ℂ] Lp H' 2 μ :=
    { toFun := fun f ↦ (memLp_fibered_apply μ hnorm hT f).toLp (fun m ↦ T m ((f : M → H') m))
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [(memLp_fibered_apply μ hnorm hT (f + g)).coeFn_toLp,
          (memLp_fibered_apply μ hnorm hT f).coeFn_toLp,
          (memLp_fibered_apply μ hnorm hT g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_fibered_apply μ hnorm hT f).toLp _)
            ((memLp_fibered_apply μ hnorm hT g).toLp _)]
          with m h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(memLp_fibered_apply μ hnorm hT (c • f)).coeFn_toLp,
          (memLp_fibered_apply μ hnorm hT f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_fibered_apply μ hnorm hT f).toLp _)]
          with m h1 h2 h3 h4
        simp only [RingHom.id_apply] at h4 ⊢
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul]) }
  L.mkContinuous C fun f ↦ by
    change ‖(memLp_fibered_apply μ hnorm hT f).toLp (fun m ↦ T m ((f : M → H') m))‖ ≤ C * ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
    calc eLpNorm (fun m ↦ T m ((f : M → H') m)) 2 μ
        ≤ eLpNorm (fun m ↦ C • (f : M → H') m) 2 μ := by
          refine eLpNorm_mono_ae (aestronglyMeasurable_fibered_apply μ hT
            (Lp.aestronglyMeasurable f)) ?_
          filter_upwards [hnorm] with m hm
          rw [norm_smul, Real.norm_of_nonneg hC]
          exact ((T m).le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
      _ = ENNReal.ofReal C * eLpNorm (f : M → H') 2 μ := by
          have hsm : (fun m ↦ C • (f : M → H') m) = C • (f : M → H') := rfl
          rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC]

/-- Pointwise almost-everywhere action of `fiberedBoundedCLM`. -/
theorem coeFn_fiberedBoundedCLM (μ : Measure M) (T : M → H' →L[ℂ] H') (C : ℝ) (hC : 0 ≤ C)
    (hnorm : ∀ᵐ m ∂μ, ‖T m‖ ≤ C) (hT : ∀ v : H', AEStronglyMeasurable (fun m ↦ T m v) μ)
    (f : Lp H' 2 μ) :
    ⇑(fiberedBoundedCLM μ T C hC hnorm hT f) =ᵐ[μ] fun m ↦ T m ((f : M → H') m) :=
  (memLp_fibered_apply μ hnorm hT f).coeFn_toLp

end FiberedBounded

section FiberedPVM

variable {X M H' : Type*} [MeasurableSpace X] [MeasurableSpace M]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private lemma aemeasurable_fibered_diag (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    (f : Lp H' 2 μ) {B : Set X} (hB : MeasurableSet B) :
    AEMeasurable (fun m ↦ (P m).diag ((f : M → H') m) B) μ := by
  have heq : (fun m ↦ (P m).diag ((f : M → H') m) B) =
      fun m ↦ ‖(P m).proj B hB ((f : M → H') m)‖ₑ ^ 2 := by
    funext m; exact ((P m).enorm_sq_proj_apply B hB _).symm
  rw [heq]
  exact (aestronglyMeasurable_fibered_apply μ (hP B hB)
    (Lp.aestronglyMeasurable f)).eNorm.pow_const 2

private lemma norm_proj_le_one (P : ProjValMeasure X H') (B : Set X) (hB : MeasurableSet B) :
    ‖P.proj B hB‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    simpa using P.norm_proj_apply_le B hB ξ

private lemma fibered_diag_mUnion (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    (f : Lp H' 2 μ) :
    ∀ ⦃s : ℕ → Set X⦄, (∀ i, MeasurableSet (s i)) → Pairwise (Function.onFun Disjoint s) →
      ∫⁻ m, (P m).diag ((f : M → H') m) (⋃ i, s i) ∂μ =
        ∑' i, ∫⁻ m, (P m).diag ((f : M → H') m) (s i) ∂μ := by
  intro s hs hdisj
  have hsum : (fun m ↦ (P m).diag ((f : M → H') m) (⋃ i, s i)) =
      fun m ↦ ∑' i, (P m).diag ((f : M → H') m) (s i) :=
    funext fun m ↦ measure_iUnion hdisj hs
  rw [hsum, lintegral_tsum fun i ↦ aemeasurable_fibered_diag μ P hP f (hs i)]

/-- Direct-integral projection-valued measure on `Lp H' 2 μ` constructed from a measurable family
`P : M → ProjValMeasure X H'`. -/
def fiberedPVM (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ) :
    ProjValMeasure X (Lp H' 2 μ) where
  proj B hB := fiberedBoundedCLM μ (fun m ↦ (P m).proj B hB) 1 zero_le_one
    (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) B hB) (hP B hB)
  diag f := Measure.ofMeasurable
    (fun B _ ↦ ∫⁻ m, (P m).diag ((f : M → H') m) B ∂μ)
    (by simp) (fibered_diag_mUnion μ P hP f)
  diag_finite f := ⟨by
    rw [Measure.ofMeasurable_apply (mU := fibered_diag_mUnion μ P hP f) _ MeasurableSet.univ]
    have hsq : Integrable (fun m ↦ ‖(f : M → H') m‖ ^ 2) μ := (Lp.memLp f).norm.integrable_sq
    have hfin : ∫⁻ m, (P m).diag ((f : M → H') m) Set.univ ∂μ =
        ∫⁻ m, ‖‖(f : M → H') m‖ ^ 2‖ₑ ∂μ := by
      refine lintegral_congr fun m ↦ ?_
      rw [(P m).diag_univ, eNorm_pow, eNorm_norm]
    rw [hfin]
    exact hsq.2⟩
  inner_proj B hB f := by
    rw [Measure.ofMeasurable_apply (mU := fibered_diag_mUnion μ P hP f) _ hB, L2.inner_def]
    have hcoe : ⇑(fiberedBoundedCLM μ (fun m ↦ (P m).proj B hB) 1 zero_le_one
        (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) B hB) (hP B hB) f) =ᵐ[μ]
        fun m ↦ (P m).proj B hB ((f : M → H') m) :=
      coeFn_fiberedBoundedCLM μ (fun m ↦ (P m).proj B hB) 1 zero_le_one
        (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) B hB) (hP B hB) f
    have hcongr : (fun m ↦ ⟪(f : M → H') m,
        (fiberedBoundedCLM μ (fun m ↦ (P m).proj B hB) 1 zero_le_one
          (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) B hB) (hP B hB) f : M → H') m⟫_ℂ)
        =ᵐ[μ] fun m ↦ ((((P m).diag ((f : M → H') m) B).toReal : ℝ) : ℂ) := by
      filter_upwards [hcoe] with m hm
      rw [hm, (P m).inner_proj B hB]
    have hmeas_real : AEStronglyMeasurable
        (fun m ↦ ((P m).diag ((f : M → H') m) B).toReal) μ :=
      (aemeasurable_fibered_diag μ P hP f hB).ennreal_toReal.aestronglyMeasurable
    rw [MeasureTheory.integral_congr_ae hcongr, integral_complex_ofReal]
    congr 1
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hmeas_real]
    congr 1
    refine lintegral_congr fun m ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  proj_univ := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [coeFn_fiberedBoundedCLM μ (fun m ↦ (P m).proj Set.univ MeasurableSet.univ)
      1 zero_le_one (Eventually.of_forall fun m ↦
        norm_proj_le_one (P m) Set.univ MeasurableSet.univ)
      (hP Set.univ MeasurableSet.univ) f] with m hm
    simpa using hm
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext1 f
    rw [mul_apply_eq_comp]
    change (fiberedBoundedCLM μ (fun m ↦ (P m).proj B₁ hB₁) 1 zero_le_one _ _
        (fiberedBoundedCLM μ (fun m ↦ (P m).proj B₂ hB₂) 1 zero_le_one _ _ f)) =
      fiberedBoundedCLM μ (fun m ↦ (P m).proj (B₁ ∩ B₂) (hB₁.inter hB₂)) 1 zero_le_one _ _ f
    refine Lp.ext ?_
    filter_upwards [coeFn_fiberedBoundedCLM μ (fun m ↦ (P m).proj B₁ hB₁) 1 zero_le_one
        (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) B₁ hB₁) (hP B₁ hB₁) _,
      coeFn_fiberedBoundedCLM μ (fun m ↦ (P m).proj B₂ hB₂) 1 zero_le_one
        (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) B₂ hB₂) (hP B₂ hB₂) f,
      coeFn_fiberedBoundedCLM μ (fun m ↦ (P m).proj (B₁ ∩ B₂) (hB₁.inter hB₂)) 1 zero_le_one
        (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) (B₁ ∩ B₂) (hB₁.inter hB₂))
        (hP (B₁ ∩ B₂) (hB₁.inter hB₂)) f] with m h1 h2 h3
    rw [h1, h2, h3, ← mul_apply_eq_comp, (P m).proj_inter B₁ B₂ hB₁ hB₂]

/-- Almost-everywhere pointwise action of `(fiberedPVM μ P hP).proj B hB`. -/
theorem fiberedPVM_proj_apply_ae (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    {B : Set X} (hB : MeasurableSet B) (f : Lp H' 2 μ) :
    ⇑((fiberedPVM μ P hP).proj B hB f) =ᵐ[μ] fun m ↦ (P m).proj B hB ((f : M → H') m) :=
  coeFn_fiberedBoundedCLM μ (fun m ↦ (P m).proj B hB) 1 zero_le_one
    (Eventually.of_forall fun m ↦ norm_proj_le_one (P m) B hB) (hP B hB) f

/-- Diagonal spectral measure formula for `fiberedPVM μ P hP`. -/
theorem fiberedPVM_diag_apply (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    (f : Lp H' 2 μ) {B : Set X} (hB : MeasurableSet B) :
    (fiberedPVM μ P hP).diag f B = ∫⁻ m, (P m).diag ((f : M → H') m) B ∂μ := by
  dsimp only [fiberedPVM]
  exact Measure.ofMeasurable_apply (mU := fibered_diag_mUnion μ P hP f) _ hB

/-- Real-valued diagonal spectral measure formula for `fiberedPVM μ P hP`. -/
theorem fiberedPVM_diag_apply_toReal (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    (f : Lp H' 2 μ) {B : Set X} (hB : MeasurableSet B) :
    ((fiberedPVM μ P hP).diag f B).toReal =
      ∫ m, ((P m).diag ((f : M → H') m) B).toReal ∂μ := by
  have hmeas : AEStronglyMeasurable (fun m ↦ ((P m).diag ((f : M → H') m) B).toReal) μ :=
    (aemeasurable_fibered_diag μ P hP f hB).ennreal_toReal.aestronglyMeasurable
  rw [fiberedPVM_diag_apply μ P hP f hB,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hmeas]
  congr 1
  refine lintegral_congr fun m ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Polarized complex spectral measure formula for `fiberedPVM μ P hP`. -/
theorem fiberedPVM_polarizedComplexMeasure_apply (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    (ψ ξ : Lp H' 2 μ) {B : Set X} (hB : MeasurableSet B) :
    (fiberedPVM μ P hP).polarizedComplexMeasure ψ ξ B =
      ∫ m, (P m).polarizedComplexMeasure ((ψ : M → H') m) ((ξ : M → H') m) B ∂μ := by
  rw [ProjValMeasure.polarizedComplexMeasure_apply (P := fiberedPVM μ P hP) ψ ξ B hB, L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [fiberedPVM_proj_apply_ae μ P hP hB ξ] with m hm
  change ⟪(ψ : M → H') m, (⇑((fiberedPVM μ P hP).proj B hB ξ)) m⟫_ℂ = _
  rw [hm, (P m).polarizedComplexMeasure_apply _ _ B hB]

omit [InnerProductSpace ℂ H'] [CompleteSpace H'] in
private lemma coeFn_finset_sum_lp (μ : Measure M) {ι : Type*} (s : Finset ι)
    (g : ι → Lp H' 2 μ) :
    ⇑(∑ i ∈ s, g i) =ᵐ[μ] fun m ↦ ∑ i ∈ s, (g i : M → H') m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero H' 2 μ] with m hm
    change ((0 : Lp H' 2 μ) : M → H') m = 0
    rw [hm, Pi.zero_apply]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with m h1 h2
    rw [h1, Pi.add_apply, h2]

/-- Pointwise almost-everywhere formula for bounded Borel functional calculus against
`fiberedPVM μ P hP`. -/
theorem coeFn_fiberedPVM_integral (μ : Measure M) (P : M → ProjValMeasure X H')
    (hP : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    (φ : TauCeti.BoundedBorelFunction X) (f : Lp H' 2 μ) :
    ⇑((fiberedPVM μ P hP).integral φ f) =ᵐ[μ] fun m ↦ (P m).integral φ ((f : M → H') m) := by
  obtain ⟨s, -, hs_lim⟩ := TauCeti.BoundedBorelFunction.exists_seq_tendsto_ofSimpleFunc φ
  have hsimple (u : SimpleFunc X ℂ) :
      ⇑((fiberedPVM μ P hP).integral (TauCeti.BoundedBorelFunction.ofSimpleFunc u) f) =ᵐ[μ]
        fun m ↦ (P m).integral (TauCeti.BoundedBorelFunction.ofSimpleFunc u) ((f : M → H') m) := by
    rw [(fiberedPVM μ P hP).integral_ofSimpleFunc]
    simp only [sum_apply, smul_apply]
    have hsum : ∀ᵐ m ∂μ,
        (⇑(∑ c ∈ u.range, c • (fiberedPVM μ P hP).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) f) :
          M → H') m =
          ∑ c ∈ u.range, c • (P m).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) ((f : M → H') m) := by
      have hfin : ∀ c ∈ u.range,
          ⇑(c • (fiberedPVM μ P hP).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) f) =ᵐ[μ]
            fun m ↦ c • (P m).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) ((f : M → H') m) := by
        intro c _
        filter_upwards [Lp.coeFn_smul c
            ((fiberedPVM μ P hP).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) f),
          fiberedPVM_proj_apply_ae μ P hP (u.measurableSet_fiber c) f] with m hsm hpr
        rw [hsm, Pi.smul_apply, hpr]
      have hall : ∀ᵐ m ∂μ, ∀ c ∈ u.range,
          (⇑(c • (fiberedPVM μ P hP).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) f) : M → H') m =
            c • (P m).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) ((f : M → H') m) :=
        (ae_ball_iff u.range.countable_toSet).2 hfin
      filter_upwards [coeFn_finset_sum_lp μ u.range
          (fun c ↦ c • (fiberedPVM μ P hP).proj (u ⁻¹' {c}) (u.measurableSet_fiber c) f), hall]
        with m hsum_coe hc
      rw [hsum_coe]
      exact Finset.sum_congr rfl hc
    filter_upwards [hsum] with m hm
    rw [hm, (P m).integral_ofSimpleFunc]
    simp only [sum_apply, smul_apply]
  have hLp : Tendsto (fun n ↦ (fiberedPVM μ P hP).integral
      (TauCeti.BoundedBorelFunction.ofSimpleFunc (s n)) f) atTop
      (𝓝 ((fiberedPVM μ P hP).integral φ f)) :=
    (((ContinuousLinearMap.apply ℂ (Lp H' 2 μ) f).continuous.comp
      (fiberedPVM μ P hP).continuous_integral).tendsto φ).comp hs_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hall_simple : ∀ᵐ m ∂μ, ∀ k : ℕ,
      (⇑((fiberedPVM μ P hP).integral
        (TauCeti.BoundedBorelFunction.ofSimpleFunc (s (ns k))) f) : M → H') m =
        (P m).integral (TauCeti.BoundedBorelFunction.ofSimpleFunc (s (ns k))) ((f : M → H') m) :=
    ae_all_iff.2 fun k ↦ hsimple (s (ns k))
  filter_upwards [hns_ae, hall_simple] with m hm_lim hm_eq
  have hm_rhs : Tendsto (fun k ↦ (P m).integral
      (TauCeti.BoundedBorelFunction.ofSimpleFunc (s (ns k))) ((f : M → H') m)) atTop
      (𝓝 ((P m).integral φ ((f : M → H') m))) := by
    have hcont := (((ContinuousLinearMap.apply ℂ H' ((f : M → H') m)).continuous.comp
      (P m).continuous_integral).tendsto φ).comp hs_lim
    exact hcont.comp hns_mono.tendsto_atTop
  exact tendsto_nhds_unique (hm_lim.congr fun k ↦ hm_eq k) hm_rhs

/-- Congruence of `fiberedPVM` under almost-everywhere equality of the fiber PVMs. -/
theorem fiberedPVM_congr_ae (μ : Measure M) {P₁ P₂ : M → ProjValMeasure X H'}
    (hP₁ : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P₁ m).proj B hB v) μ)
    (hP₂ : ∀ (B : Set X) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P₂ m).proj B hB v) μ)
    (h : ∀ᵐ m ∂μ, P₁ m = P₂ m) :
    fiberedPVM μ P₁ hP₁ = fiberedPVM μ P₂ hP₂ := by
  refine ProjValMeasure.ext fun B hB ↦ ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [fiberedPVM_proj_apply_ae μ P₁ hP₁ hB f,
    fiberedPVM_proj_apply_ae μ P₂ hP₂ hB f, h] with m h1 h2 hm
  rw [h1, h2, hm]

/-- **Pure absolute continuity of a fibered PVM**: if `U ⊆ ℝ` is measurable and `(P m)` is
purely absolutely continuous on `U` for `μ`-almost every `m`, then `fiberedPVM μ P hP` is purely
absolutely continuous on `U`. -/
theorem isPurelyAbsolutelyContinuousOn_fiberedPVM (μ : Measure M) (P : M → ProjValMeasure ℝ H')
    (hP : ∀ (B : Set ℝ) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hAC : ∀ᵐ m ∂μ, (P m).IsPurelyAbsolutelyContinuousOn U) :
    (fiberedPVM μ P hP).IsPurelyAbsolutelyContinuousOn U := by
  rw [isPurelyAbsolutelyContinuousOn_iff]
  intro f
  refine Measure.AbsolutelyContinuous.mk fun B hB hvol ↦ ?_
  rw [Measure.restrict_apply hB, fiberedPVM_diag_apply μ P hP f (hB.inter hU)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hAC] with m hm
  rw [isPurelyAbsolutelyContinuousOn_iff] at hm
  rw [← Measure.restrict_apply hB]
  exact hm ((f : M → H') m) hvol

/-- Pure absolute continuity on all of `ℝ` for a fibered PVM whose fibers are `μ`-a.e. purely
absolutely continuous on `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_fiberedPVM_univ (μ : Measure M)
    (P : M → ProjValMeasure ℝ H')
    (hP : ∀ (B : Set ℝ) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ)
    (hAC : ∀ᵐ m ∂μ, (P m).IsPurelyAbsolutelyContinuousOn Set.univ) :
    (fiberedPVM μ P hP).IsPurelyAbsolutelyContinuousOn Set.univ :=
  isPurelyAbsolutelyContinuousOn_fiberedPVM μ P hP MeasurableSet.univ hAC

end FiberedPVM

end MeasureTheory
