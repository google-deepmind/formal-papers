/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Resolvent Perturbation, Spectral Upper Semicontinuity, and Kato Simple Eigenvalues

Kato-type analytic perturbation theory for bounded linear operators on Banach spaces: resolvent
perturbation Neumann series and operator-norm bounds over arbitrary `NontriviallyNormedField`s,
upper semicontinuity and spectral-ball stability of the complex spectrum, norm continuity and
affine power-series analyticity of Dunford–Riesz spectral projections, Kato's two-projection
rank invariance theorem, and Kato's analytic perturbation theorem for general isolated
algebraically simple eigenvalues of affine operator families `T₀ + z • D`.

## Main declarations

* `ContinuousLinearMap.mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one`,
  `ContinuousLinearMap.resolvent_eq_inverse_mul_resolvent`,
  `ContinuousLinearMap.hasSum_resolvent_perturbation`,
  `ContinuousLinearMap.norm_resolvent_perturbation_le`,
  `ContinuousLinearMap.norm_resolvent_sub_resolvent_le`,
  `ContinuousLinearMap.analyticAt_resolvent_comp`: resolvent perturbation Neumann series, bounds,
  and analytic composition.
* `ContinuousLinearMap.exists_pos_forall_spectrum_subset_of_isOpen`,
  `ContinuousLinearMap.exists_pos_forall_spectrum_subset_ball_of_spectrum_subset_ball`,
  `ContinuousLinearMap.exists_pos_forall_spectrum_subset_ball_of_subset_closedBall`: upper
  semicontinuity of the complex spectrum and spectral-ball stability.
* `ContinuousLinearMap.exists_pos_forall_isIn_resolventSet_cycle`,
  `ContinuousLinearMap.continuousAt_rieszProjection_cycle`,
  `ContinuousLinearMap.hasFPowerSeriesOnBall_rieszProjection_affine`,
  `ContinuousLinearMap.analyticOnNhd_rieszProjection_affine`,
  `ContinuousLinearMap.finrank_range_eq_of_isIdempotent_norm_sub_lt`,
  `ContinuousLinearMap.isSimpleSpectralPole_of_finrank_range_pointRieszProjection_eq_one`,
  `ContinuousLinearMap.exists_analyticOnNhd_simpleEigenvalue_affine`: Riesz projection continuity,
  affine power-series analyticity, two-projection rank invariance, and Kato's simple-eigenvalue
  perturbation theorem.
-/

@[expose] public section

noncomputable section

open Filter Metric Set TauCeti TauCeti.Contour Topology
open scoped ENNReal Interval NNReal Real

namespace ContinuousLinearMap

/-! ### Elementary norm-bound helpers -/

private lemma mul_lt_one_of_lt_inv_add_one {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : a < (M + 1)⁻¹) : a * M < 1 :=
  ((mul_le_mul_of_nonneg_left (by linarith) ha).trans_lt
    (mul_lt_mul_of_pos_right h (by positivity))).trans_eq (inv_mul_cancel₀ (by positivity))

private lemma mul_lt_of_lt_div_add_one {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a < δ / (b + 1)) : a * b < δ :=
  ((mul_le_mul_of_nonneg_left (by linarith) ha).trans_lt
    (mul_lt_mul_of_pos_right h (by positivity))).trans_eq (div_mul_cancel₀ δ (by positivity))

/-! ### Resolvent perturbation stability and spectral upper semicontinuity -/

section ResolventPerturbation
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_resolvent_mul_sub_lt_one {S₀ S : E →L[𝕜] E} {μ : 𝕜}
    (h : ‖S - S₀‖ * ‖resolvent S₀ μ‖ < 1) : ‖resolvent S₀ μ * (S - S₀)‖ < 1 :=
  (opNorm_comp_le _ _).trans_lt (by rwa [mul_comm])

private lemma sub_eq_mul_one_sub_resolvent_mul {S₀ S : E →L[𝕜] E} {μ : 𝕜}
    (hμ : μ ∈ resolventSet 𝕜 S₀) : algebraMap 𝕜 (E →L[𝕜] E) μ - S =
      (algebraMap 𝕜 (E →L[𝕜] E) μ - S₀) * (1 - resolvent S₀ μ * (S - S₀)) := by
  rw [mul_sub, mul_one, ← mul_assoc, resolvent, Ring.mul_inverse_cancel _ hμ, one_mul]; abel

private lemma norm_mul_pow_mul_le {A B : E →L[𝕜] E} {M : ℝ} (hM : 0 ≤ M) (hA : ‖A‖ ≤ M)
    (n : ℕ) : ‖(A * B) ^ n * A‖ ≤ M * (M * ‖B‖) ^ n := by
  cases n with
  | zero => simpa using hA
  | succ n =>
    have hstep : ‖A * B‖ ≤ M * ‖B‖ :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    exact (((opNorm_comp_le _ _).trans (mul_le_mul (norm_pow_le' _ (Nat.succ_pos n)) hA
      (norm_nonneg _) (by positivity))).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hstep _) hM)).trans_eq (mul_comm _ _)

variable [CompleteSpace E] {S₀ S : E →L[𝕜] E} {μ : 𝕜}

/-- **Resolvent stability under norm perturbation.** -/
theorem mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one
    (hμ : μ ∈ resolventSet 𝕜 S₀) (h : ‖S - S₀‖ * ‖resolvent S₀ μ‖ < 1) :
    μ ∈ resolventSet 𝕜 S := by
  change IsUnit (algebraMap 𝕜 (E →L[𝕜] E) μ - S)
  rw [sub_eq_mul_one_sub_resolvent_mul hμ]
  exact hμ.mul (isUnit_one_sub_of_norm_lt_one (norm_resolvent_mul_sub_lt_one h))

/-- Explicit factorization of a perturbed resolvent. -/
theorem resolvent_eq_inverse_mul_resolvent
    (hμ : μ ∈ resolventSet 𝕜 S₀) (h : ‖S - S₀‖ * ‖resolvent S₀ μ‖ < 1) :
    resolvent S μ = Ring.inverse (1 - resolvent S₀ μ * (S - S₀)) * resolvent S₀ μ := by
  obtain ⟨u₁, hu₁⟩ := hμ
  obtain ⟨u₂, hu₂⟩ := isUnit_one_sub_of_norm_lt_one (norm_resolvent_mul_sub_lt_one h)
  rw [resolvent, sub_eq_mul_one_sub_resolvent_mul ⟨u₁, hu₁⟩, ← hu₁, ← hu₂, ← Units.val_mul,
    Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul, resolvent, ← hu₁,
    Ring.inverse_unit]

/-- **Perturbation Neumann series for the resolvent.** -/
theorem hasSum_resolvent_perturbation
    (hμ : μ ∈ resolventSet 𝕜 S₀) (h : ‖S - S₀‖ * ‖resolvent S₀ μ‖ < 1) :
    HasSum (fun n : ℕ ↦ (resolvent S₀ μ * (S - S₀)) ^ n * resolvent S₀ μ)
      (resolvent S μ) := by
  rw [resolvent_eq_inverse_mul_resolvent hμ h]
  exact (hasSum_geom_series_inverse (resolvent S₀ μ * (S - S₀))
    (norm_resolvent_mul_sub_lt_one h)).mul_right (resolvent S₀ μ)

/-- Operator-norm bound for a perturbed resolvent. -/
theorem norm_resolvent_perturbation_le
    (hμ : μ ∈ resolventSet 𝕜 S₀) (h : ‖S - S₀‖ * ‖resolvent S₀ μ‖ < 1) :
    ‖resolvent S μ‖ ≤ ‖resolvent S₀ μ‖ / (1 - ‖S - S₀‖ * ‖resolvent S₀ μ‖) := by
  rw [div_eq_mul_inv]
  refine (hasSum_resolvent_perturbation hμ h).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (by positivity) h).mul_left ‖resolvent S₀ μ‖) fun n ↦ ?_
  simpa [mul_comm] using norm_mul_pow_mul_le (B := S - S₀) (norm_nonneg _) le_rfl n

/-- Perturbation difference bound for the resolvent. -/
theorem norm_resolvent_sub_resolvent_le
    (hμ : μ ∈ resolventSet 𝕜 S₀) (h : ‖S - S₀‖ * ‖resolvent S₀ μ‖ < 1) :
    ‖resolvent S μ - resolvent S₀ μ‖ ≤
      ‖resolvent S₀ μ‖ ^ 2 * ‖S - S₀‖ / (1 - ‖S - S₀‖ * ‖resolvent S₀ μ‖) := by
  have hL : resolvent S μ * (algebraMap 𝕜 (E →L[𝕜] E) μ - S) = 1 :=
    Ring.inverse_mul_cancel _ (mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one hμ h)
  have hR : (algebraMap 𝕜 (E →L[𝕜] E) μ - S₀) * resolvent S₀ μ = 1 :=
    Ring.mul_inverse_cancel _ hμ
  have hdiff : resolvent S μ - resolvent S₀ μ = resolvent S μ * (S - S₀) * resolvent S₀ μ := by
    calc resolvent S μ - resolvent S₀ μ
        = resolvent S μ * ((algebraMap 𝕜 _ μ - S₀) * resolvent S₀ μ) -
            (resolvent S μ * (algebraMap 𝕜 _ μ - S)) * resolvent S₀ μ := by
          rw [hR, hL, mul_one, one_mul]
      _ = resolvent S μ * (S - S₀) * resolvent S₀ μ := by
          rw [← mul_assoc, ← sub_mul, ← mul_sub]; congr 2; abel
  have h2 := norm_resolvent_perturbation_le hμ h
  have hden : 1 - ‖S - S₀‖ * ‖resolvent S₀ μ‖ ≠ 0 := (sub_pos.mpr h).ne'
  rw [hdiff]
  calc ‖resolvent S μ * (S - S₀) * resolvent S₀ μ‖
      ≤ ‖resolvent S μ‖ * ‖S - S₀‖ * ‖resolvent S₀ μ‖ := (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (‖resolvent S₀ μ‖ / (1 - ‖S - S₀‖ * ‖resolvent S₀ μ‖)) *
          ‖S - S₀‖ * ‖resolvent S₀ μ‖ := by gcongr
    _ = ‖resolvent S₀ μ‖ ^ 2 * ‖S - S₀‖ /
          (1 - ‖S - S₀‖ * ‖resolvent S₀ μ‖) := by field_simp [hden]

/-- If `T : 𝕜 → E →L[𝕜] E` is analytic at `z₀` and `μ ∈ resolventSet 𝕜 (T z₀)`,
then `z ↦ resolvent (T z) μ` is analytic at `z₀`. -/
theorem analyticAt_resolvent_comp {T : 𝕜 → E →L[𝕜] E} {z₀ μ : 𝕜}
    (hT : AnalyticAt 𝕜 T z₀) (hμ : μ ∈ resolventSet 𝕜 (T z₀)) :
    AnalyticAt 𝕜 (fun z ↦ resolvent (T z) μ) z₀ :=
  (((analyticAt_inverse_one_sub 𝕜 (E →L[𝕜] E)).comp_of_eq
    (analyticAt_const.mul (hT.sub analyticAt_const)) (by simp)).mul analyticAt_const).congr <|
    ((((hT.continuousAt.sub continuousAt_const).norm).mul continuousAt_const).eventually_lt
      continuousAt_const (by simp)).mono fun _ hz ↦
        (resolvent_eq_inverse_mul_resolvent hμ hz).symm

end ResolventPerturbation

section SpectrumUpperSemicontinuity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma norm_le_norm_of_mem_spectrum {S : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ S) : ‖μ‖ ≤ ‖S‖ := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius S) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hμ
  rw [← ENNReal.ofReal_coe_nnreal] at hle
  exact ((ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg S)).mp hle).trans
    (gelfandRadius_le_norm S)

private lemma continuousOn_resolvent_complex (S₀ : E →L[ℂ] E) :
    ContinuousOn (resolvent S₀) (resolventSet ℂ S₀) := fun μ hμ ↦ by
  have hpmap := (mem_continuousResolventSet_toPMap_top_iff S₀ μ).mpr hμ
  refine (((S₀.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent μ hpmap).continuousAt.congr
    ?_).continuousWithinAt
  filter_upwards [(S₀.toLinearMap.toPMap ⊤).isOpen_continuousResolventSet.mem_nhds hpmap]
    with s hs
  exact resolvent_toPMap_top S₀ ((mem_continuousResolventSet_toPMap_top_iff S₀ s).mp hs)

/-- **Upper semicontinuity of the spectrum.** -/
theorem exists_pos_forall_spectrum_subset_of_isOpen {S₀ : E →L[ℂ] E} {U : Set ℂ}
    (hU : IsOpen U) (hspec : spectrum ℂ S₀ ⊆ U) :
    ∃ δ > 0, ∀ S : E →L[ℂ] E, ‖S - S₀‖ < δ → spectrum ℂ S ⊆ U := by
  let K : Set ℂ := Metric.closedBall 0 (‖S₀‖ + 1) \ U
  have hK_res : K ⊆ resolventSet ℂ S₀ :=
    fun _ hz ↦ spectrum.notMem_iff.mp fun hs ↦ hz.2 (hspec hs)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ‖resolvent S₀ z‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · exact ⟨0, le_rfl, fun _ hz ↦ (hK_empty ▸ hz : _ ∈ (∅ : Set ℂ)).elim⟩
    · obtain ⟨z₀, _, hz₀⟩ :=
        ((isCompact_closedBall (0 : ℂ) (‖S₀‖ + 1)).diff hU).exists_isMaxOn
          hK_ne ((continuousOn_resolvent_complex S₀).mono hK_res).norm
      exact ⟨‖resolvent S₀ z₀‖, norm_nonneg _, fun _ hz ↦ hz₀ hz⟩
  refine ⟨min 1 (M + 1)⁻¹, lt_min zero_lt_one (inv_pos.mpr (by linarith)),
    fun S hS μ hμS ↦ ?_⟩
  have hμ_ball : μ ∈ Metric.closedBall (0 : ℂ) (‖S₀‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖S - S₀‖ < 1 := lt_of_lt_of_le hS (min_le_left _ _)
    have hS_le : ‖S‖ ≤ ‖S - S₀‖ + ‖S₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (S - S₀) S₀
    exact (norm_le_norm_of_mem_spectrum hμS).trans (hS_le.trans (by linarith))
  by_contra hμU
  exact hμS <| mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one (hK_res ⟨hμ_ball, hμU⟩)
    ((mul_le_mul_of_nonneg_left (hM μ ⟨hμ_ball, hμU⟩) (norm_nonneg _)).trans_lt
      (mul_lt_one_of_lt_inv_add_one (norm_nonneg _) hM0
        (lt_of_lt_of_le hS (min_le_right _ _))))

/-- **Spectral-ball stability.** -/
theorem exists_pos_forall_spectrum_subset_ball_of_spectrum_subset_ball {S₀ : E →L[ℂ] E}
    {r r' : ℝ} (hspec : spectrum ℂ S₀ ⊆ Metric.ball 0 r) (hrr' : r < r') :
    ∃ δ > 0, ∀ S : E →L[ℂ] E, ‖S - S₀‖ < δ → spectrum ℂ S ⊆ Metric.ball 0 r' :=
  exists_pos_forall_spectrum_subset_of_isOpen Metric.isOpen_ball
    (hspec.trans (Metric.ball_subset_ball hrr'.le))

/-- **Closed-disk to open-ball spectral stability.** -/
theorem exists_pos_forall_spectrum_subset_ball_of_subset_closedBall {S₀ : E →L[ℂ] E}
    {r r' : ℝ} (hspec : spectrum ℂ S₀ ⊆ Metric.closedBall 0 r) (hrr' : r < r') :
    ∃ δ > 0, ∀ S : E →L[ℂ] E, ‖S - S₀‖ < δ → spectrum ℂ S ⊆ Metric.ball 0 r' :=
  exists_pos_forall_spectrum_subset_of_isOpen Metric.isOpen_ball
    (hspec.trans (Metric.closedBall_subset_ball hrr'))

end SpectrumUpperSemicontinuity

/-! ### Riesz projection stability, affine analyticity, and Kato simple-eigenvalue perturbation -/

section RieszProjectionPerturbation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma rieszProjection_eq_smul_cycleIntegral {S : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (S.toLinearMap.toPMap ⊤).continuousResolventSet) :
    (S.toLinearMap.toPMap ⊤).rieszProjection C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (resolvent S) C := by
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]; congr 1
  exact Cycle.integral_congr fun s hs ↦ by
    rw [one_smul, resolvent_toPMap_top S
      ((mem_continuousResolventSet_toPMap_top_iff S s).mp (Cycle.isIn_iff.mp hC hs))]

variable [CompleteSpace E]

private lemma exists_bound_resolvent_on_cycle {S₀ : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (S₀.toLinearMap.toPMap ⊤).continuousResolventSet) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Cycle.trace C, s ∈ resolventSet ℂ S₀ ∧ ‖resolvent S₀ s‖ ≤ M := by
  have htr : Cycle.trace C ⊆ resolventSet ℂ S₀ := fun s hs ↦
    (mem_continuousResolventSet_toPMap_top_iff S₀ s).mp (Cycle.isIn_iff.mp hC hs)
  rcases (Cycle.trace C).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun s hs ↦ (hemp ▸ hs : s ∈ (∅ : Set ℂ)).elim⟩
  · obtain ⟨s₀, _, hs₀⟩ := (Cycle.isCompact_trace C).exists_isMaxOn hne
      (((continuousOn_resolvent_complex S₀).mono htr).norm)
    exact ⟨‖resolvent S₀ s₀‖, norm_nonneg _, fun s hs ↦ ⟨htr hs, hs₀ hs⟩⟩

/-- Stability of `C.IsIn (S.toLinearMap.toPMap ⊤).continuousResolventSet` under small
perturbations. -/
theorem exists_pos_forall_isIn_resolventSet_cycle {S₀ : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (S₀.toLinearMap.toPMap ⊤).continuousResolventSet) :
    ∃ δ > 0, ∀ S : E →L[ℂ] E,
      ‖S - S₀‖ < δ → C.IsIn (S.toLinearMap.toPMap ⊤).continuousResolventSet := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_resolvent_on_cycle hC
  refine ⟨(M + 1)⁻¹, inv_pos.mpr (by linarith), fun S hS ↦ Cycle.isIn_iff.mpr fun s hs ↦ ?_⟩
  rw [mem_continuousResolventSet_toPMap_top_iff]
  exact mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one (hM s hs).1
    ((mul_le_mul_of_nonneg_left (hM s hs).2 (norm_nonneg _)).trans_lt
      (mul_lt_one_of_lt_inv_add_one (norm_nonneg _) hM0 hS))

private lemma exists_cycle_integral_bound (C : Cycle) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
      {f : ℂ → F} {B : ℝ}, (∀ s ∈ Cycle.trace C, ‖f s‖ ≤ B) →
        ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral f C‖ ≤ K * B :=
  ⟨‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * ∑ γ ∈ FreeAddCommGroup.support C,
      |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)),
    fun hf ↦ by
      rw [norm_smul]; refine (mul_le_mul_of_nonneg_left
        (Cycle.norm_integral_le_of_norm_le_const hf) (norm_nonneg _)).trans_eq (by ring)⟩

/-- Operator-norm continuity of `S ↦ rieszProjection C` at `S₀`. -/
theorem continuousAt_rieszProjection_cycle {S₀ : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (S₀.toLinearMap.toPMap ⊤).continuousResolventSet) :
    ContinuousAt (fun S : E →L[ℂ] E ↦ (S.toLinearMap.toPMap ⊤).rieszProjection C) S₀ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_resolvent_on_cycle hC
  obtain ⟨K, hK0, hK⟩ := exists_cycle_integral_bound C
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min (2 * (M + 1))⁻¹ (ε / (K * (2 * M ^ 2) + 1)),
    lt_min (inv_pos.mpr (by positivity)) (div_pos hε (by positivity)), fun S hS ↦ ?_⟩
  rw [dist_eq_norm] at hS ⊢
  have hhalf : ∀ s ∈ Cycle.trace C, ‖S - S₀‖ * ‖resolvent S₀ s‖ ≤ 1 / 2 := fun s hs ↦ by
    have hlt : ‖S - S₀‖ * (M + 1) < 1 / 2 :=
      (mul_lt_mul_of_pos_right (lt_of_lt_of_le hS (min_le_left _ _))
        (by positivity)).trans_eq (by field_simp [show (M + 1) ≠ 0 by positivity])
    exact ((mul_le_mul_of_nonneg_left ((hM s hs).2.trans (by linarith))
      (norm_nonneg _)).trans_lt hlt).le
  have hCS : C.IsIn (S.toLinearMap.toPMap ⊤).continuousResolventSet :=
    Cycle.isIn_iff.mpr fun s hs ↦
      (mem_continuousResolventSet_toPMap_top_iff S s).mpr
        (mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one (hM s hs).1
          ((hhalf s hs).trans_lt (by norm_num)))
  rw [rieszProjection_eq_smul_cycleIntegral hCS, rieszProjection_eq_smul_cycleIntegral hC,
    ← smul_sub, ← Cycle.integral_sub
      ((continuousOn_resolvent_complex S).mono fun s hs ↦
        (mem_continuousResolventSet_toPMap_top_iff S s).mp (Cycle.isIn_iff.mp hCS hs))
      ((continuousOn_resolvent_complex S₀).mono fun s hs ↦ (hM s hs).1)]
  have hbd : ∀ s ∈ Cycle.trace C,
      ‖resolvent S s - resolvent S₀ s‖ ≤ 2 * M ^ 2 * ‖S - S₀‖ := fun s hs ↦
    ((norm_resolvent_sub_resolvent_le (hM s hs).1
      ((hhalf s hs).trans_lt (by norm_num))).trans (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM s hs).2 2)
          (norm_nonneg _)) (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [hhalf s hs]))).trans_eq (by ring)
  exact ((hK hbd).trans_eq (by ring)).trans_lt
    (mul_lt_of_lt_div_add_one (norm_nonneg _) (by positivity)
      (lt_of_lt_of_le hS (min_le_right _ _)))

private lemma cycleIntegral_range_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {C : Cycle} (N : ℕ) {f : ℕ → ℂ → F}
    (hf : ∀ k < N, ContinuousOn (f k) (Cycle.trace C)) :
    ContinuousOn (fun z ↦ ∑ k ∈ Finset.range N, f k z) (Cycle.trace C) ∧
      Cycle.integral (fun z ↦ ∑ k ∈ Finset.range N, f k z) C =
        ∑ k ∈ Finset.range N, Cycle.integral (f k) C := by
  induction N with
  | zero =>
    refine ⟨by simpa using continuousOn_const, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [show (fun _ : ℂ ↦ (0 : F)) = fun _ ↦ (0 : ℂ) • (0 : F) by ext; simp,
      Cycle.integral_smul, zero_smul]
  | succ N ih =>
    obtain ⟨hc, hi⟩ := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    simp_rw [Finset.sum_range_succ]
    exact ⟨hc.add (hf N (Nat.lt_succ_self N)),
      (Cycle.integral_add hc (hf N (Nat.lt_succ_self N))).trans (by rw [hi])⟩

/-- **Power-series analyticity of Riesz projections for affine families.** -/
theorem hasFPowerSeriesOnBall_rieszProjection_affine {T₀ D : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (T₀.toLinearMap.toPMap ⊤).continuousResolventSet) :
    ∃ ε > 0, HasFPowerSeriesOnBall
        (fun z : ℂ ↦ ((T₀ + z • D).toLinearMap.toPMap ⊤).rieszProjection C)
        (fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            Cycle.integral (fun s ↦ (resolvent T₀ s * D) ^ n * resolvent T₀ s) C))
        0 (ENNReal.ofReal ε) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_resolvent_on_cycle hC
  obtain ⟨K, hK0, hK⟩ := exists_cycle_integral_bound C
  let P : ℕ → E →L[ℂ] E := fun n ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    Cycle.integral (fun s ↦ (resolvent T₀ s * D) ^ n * resolvent T₀ s) C
  have hpt : ∀ n s, s ∈ Cycle.trace C →
      ‖(resolvent T₀ s * D) ^ n * resolvent T₀ s‖ ≤ M * (M * ‖D‖) ^ n :=
    fun n s hs ↦ norm_mul_pow_mul_le hM0 (hM s hs).2 n
  have hPn : ∀ n, ‖P n‖ ≤ K * M * (M * ‖D‖) ^ n := fun n ↦ (hK (hpt n)).trans_eq (by ring)
  set ε : ℝ := (M * ‖D‖ + 1)⁻¹; have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hε_mul : ε * (M * ‖D‖) < 1 :=
    (mul_lt_mul_of_pos_left (by linarith) hε).trans_eq (inv_mul_cancel₀ (by positivity))
  refine ⟨ε, hε, ?_, ENNReal.ofReal_pos.mpr hε, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (K * M) fun n ↦ ?_
    rw [ContinuousMultilinearMap.norm_mkPiRing, Real.coe_toNNReal ε hε.le]
    exact (((mul_le_mul_of_nonneg_right (hPn n) (by positivity)).trans_eq
      (by rw [mul_pow]; ring)).trans (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by positivity) hε_mul.le) (by positivity))).trans_eq (mul_one _)
  · intro y hy
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hε] at hy
    have hq : ‖y‖ * (M * ‖D‖) < 1 :=
      (mul_le_mul_of_nonneg_right hy.le (by positivity)).trans_lt hε_mul
    have hcontR₀ : ContinuousOn (resolvent T₀) (Cycle.trace C) :=
      (continuousOn_resolvent_complex T₀).mono fun s hs ↦ (hM s hs).1
    have hmul_s : ∀ s ∈ Cycle.trace C, ‖(T₀ + y • D) - T₀‖ * ‖resolvent T₀ s‖ < 1 :=
      fun s hs ↦ by
        rw [add_sub_cancel_left, norm_smul]
        exact (mul_le_mul_of_nonneg_left (hM s hs).2 (by positivity)).trans_lt
          (by rwa [show ‖y‖ * ‖D‖ * M = ‖y‖ * (M * ‖D‖) by ring])
    have hCy : C.IsIn ((T₀ + y • D).toLinearMap.toPMap ⊤).continuousResolventSet :=
      Cycle.isIn_iff.mpr fun s hs ↦
        (mem_continuousResolventSet_toPMap_top_iff _ s).mpr
          (mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one (hM s hs).1 (hmul_s s hs))
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (show Tendsto (fun N : ℕ ↦
          K * (M * (‖y‖ * (M * ‖D‖)) ^ N / (1 - ‖y‖ * (M * ‖D‖)))) atTop (𝓝 0) by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul M
          |>.div_const (1 - ‖y‖ * (M * ‖D‖))).const_mul K)) δ hδ
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [dist_eq_norm, zero_add]
      have hck : ∀ k < N, ContinuousOn
          (fun s ↦ y ^ k • ((resolvent T₀ s * D) ^ k * resolvent T₀ s)) (Cycle.trace C) :=
        fun k _ ↦ (((hcontR₀.mul continuousOn_const).pow k).mul hcontR₀).const_smul (y ^ k)
      have hsum : (∑ k ∈ Finset.range N,
          ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (P k) fun _ ↦ y) =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun s ↦ ∑ k ∈ Finset.range N,
            y ^ k • ((resolvent T₀ s * D) ^ k * resolvent T₀ s)) C := by
        rw [(cycleIntegral_range_sum N hck).2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Cycle.integral_smul, smul_comm]
      rw [hsum, rieszProjection_eq_smul_cycleIntegral hCy, ← smul_sub,
        ← Cycle.integral_sub (cycleIntegral_range_sum N hck).1
          ((continuousOn_resolvent_complex (T₀ + y • D)).mono fun s hs ↦
            (mem_continuousResolventSet_toPMap_top_iff _ s).mp (Cycle.isIn_iff.mp hCy hs))]
      have hNb := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have : 0 < 1 - ‖y‖ * (M * ‖D‖) := sub_pos.mpr hq; positivity)] at hNb
      refine (hK fun s hs ↦ norm_sub_le_of_geometric_bound_of_hasSum (C := M)
        (r := ‖y‖ * (M * ‖D‖)) hq (fun k ↦ by
          rw [norm_smul, norm_pow]
          exact (mul_le_mul_of_nonneg_left (hpt k s hs) (by positivity)).trans_eq
            (by rw [mul_pow]; ring))
        ((hasSum_resolvent_perturbation (S := T₀ + y • D) (hM s hs).1 (hmul_s s hs)).congr_fun
          fun k ↦ by
            rw [add_sub_cancel_left, mul_smul_comm, smul_pow, smul_mul_assoc]) N).trans_lt hNb
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left (K * M))
      rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, norm_smul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (hPn n) (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- **Analyticity of Riesz projections for affine families** on `Metric.ball 0 ε`. -/
theorem analyticOnNhd_rieszProjection_affine {T₀ D : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (T₀.toLinearMap.toPMap ⊤).continuousResolventSet) :
    ∃ ε > 0, AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ((T₀ + z • D).toLinearMap.toPMap ⊤).rieszProjection C)
      (Metric.ball 0 ε) := by
  obtain ⟨ε, hε, hps⟩ := hasFPowerSeriesOnBall_rieszProjection_affine (D := D) hC
  exact ⟨ε, hε, hps.analyticOnNhd.mono fun z hz ↦ by
    rw [Metric.mem_eball, edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hz⟩

/-- **Kato's two-projection rank invariance.** -/
theorem finrank_range_eq_of_isIdempotent_norm_sub_lt {P P₀ : E →L[ℂ] E}
    (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀)
    (h : ‖P - P₀‖ * ‖(2 : ℂ) • P₀ - 1‖ < 1) :
    Module.finrank ℂ (LinearMap.range P.toLinearMap) =
      Module.finrank ℂ (LinearMap.range P₀.toLinearMap) := by
  let U : E →L[ℂ] E := P * P₀ + (1 - P) * (1 - P₀)
  obtain ⟨u, hu⟩ : IsUnit U := (show U = 1 - (P₀ - P) * ((2 : ℂ) • P₀ - 1) by
    simp only [U, two_smul, mul_sub, sub_mul, mul_add, mul_one, one_mul, hP₀]; abel) ▸
    isUnit_one_sub_of_norm_lt_one ((opNorm_comp_le _ _).trans_lt (by rwa [norm_sub_rev]))
  let V : E →L[ℂ] E := (u⁻¹ : (E →L[ℂ] E)ˣ)
  have hUV : U * V = 1 := by simp [V, ← hu]
  have hVU : V * U = 1 := by simp [V, ← hu]
  have hUP : P * U = U * P₀ :=
    (show P * U = P * P₀ by
      simp only [U, mul_add, mul_sub, mul_one, ← mul_assoc, hP, sub_self,
        zero_mul, add_zero]).trans
    (show U * P₀ = P * P₀ by
      simp only [U, add_mul, sub_mul, one_mul, mul_assoc, hP₀, sub_self,
        mul_zero, add_zero]).symm
  have hVP : P₀ * V = V * P := by
    calc P₀ * V = (V * U) * P₀ * V := by rw [hVU, one_mul]
      _ = V * (P * U) * V := by rw [mul_assoc V U P₀, hUP]
      _ = V * P := by rw [mul_assoc, mul_assoc, hUV, mul_one]
  let e : LinearMap.range P₀.toLinearMap ≃ₗ[ℂ] LinearMap.range P.toLinearMap :=
    { toFun := fun x ↦ ⟨U x.val, by
        obtain ⟨y, hy⟩ := x.property; exact ⟨U y, by
          change (P * U) y = U x.val; rw [hUP, mul_apply_eq_comp]; exact congrArg U hy⟩⟩
      invFun := fun x ↦ ⟨V x.val, by
        obtain ⟨y, hy⟩ := x.property; exact ⟨V y, by
          change (P₀ * V) y = V x.val; rw [hVP, mul_apply_eq_comp]; exact congrArg V hy⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (U.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (U.map_smul _ _)
      left_inv := fun x ↦ Subtype.ext <| by change (V * U) x.val = x.val; rw [hVU]; rfl
      right_inv := fun x ↦ Subtype.ext <| by change (U * V) x.val = x.val; rw [hUV]; rfl }
  exact e.finrank_eq.symm

private lemma eq_smul_one_of_finrank_eq_one {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (hdim : Module.finrank ℂ M = 1) (A : M →L[ℂ] M) :
    ∃ μ : ℂ, A = μ • (1 : M →L[ℂ] M) ∧ spectrum ℂ A = {μ} := by
  have : Module.Finite ℂ M := Module.finite_of_finrank_pos (hdim ▸ zero_lt_one)
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (hdim ▸ zero_lt_one)
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hspan : Submodule.span ℂ ({v} : Set M) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hdim])
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : A v ∈ _)
  have hA : A = μ • (1 : M →L[ℂ] M) := by
    ext x
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    rw [map_smul, ← hμ, smul_apply, one_apply_eq_self, smul_comm]
  refine ⟨μ, hA, Set.ext fun z ↦ ?_⟩
  rw [hA, spectrum.mem_iff, Set.mem_singleton_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul]
  refine ⟨fun hnot ↦ by_contra fun hne ↦ hnot ⟨⟨(z - μ) • 1, (z - μ)⁻¹ • 1,
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul, one_smul]⟩,
    rfl⟩, fun h ⟨u, hu⟩ ↦ hv ?_⟩
  subst h; rw [sub_self, zero_smul] at hu
  simpa [mul_apply_eq_comp, hu] using (congrArg (fun f : M →L[ℂ] M ↦ f v) u.inv_mul).symm

/-- An isolated spectral point with `1`-dimensional point Riesz projection is a simple pole. -/
theorem isSimpleSpectralPole_of_finrank_range_pointRieszProjection_eq_one {T : E →L[ℂ] E}
    {μ₀ : ℂ} (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀)
    (hdim : Module.finrank ℂ
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap) = 1) :
    (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole μ₀ := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  obtain ⟨μ, hAM, hspec⟩ := eq_smul_one_of_finrank_eq_one
    ((LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC) ▸ hdim)
    (LinearPMap.spectralPartOnRange hC)
  have hμμ₀ : μ = μ₀ := Set.singleton_eq_singleton_iff.mp
    (hspec.symm.trans (LinearPMap.spectrum_spectralPartOnRange hC))
  exact (LinearPMap.isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul hiso hC).mpr
    (hμμ₀ ▸ hAM)

/-- **Kato's analytic perturbation theorem for simple isolated eigenvalues.** -/
theorem exists_analyticOnNhd_simpleEigenvalue_affine {T₀ D : E →L[ℂ] E} {μ₀ : ℂ}
    (hiso : (T₀.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀)
    (hdim : Module.finrank ℂ (LinearMap.range
      ((T₀.toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap) = 1) :
    ∃ ε₀ > 0, ∃ μ : ℂ → ℂ, ∃ v : ℂ → E,
      AnalyticOnNhd ℂ μ (Metric.ball 0 ε₀) ∧ AnalyticOnNhd ℂ v (Metric.ball 0 ε₀) ∧
      μ 0 = μ₀ ∧ ∀ z ∈ Metric.ball (0 : ℂ) ε₀,
        v z ≠ 0 ∧ (T₀ + z • D) (v z) = μ z • v z ∧
        ((T₀ + z • D).toLinearMap.toPMap ⊤).IsSimpleSpectralPole (μ z) ∧
        Module.finrank ℂ (LinearMap.range
          (((T₀ + z • D).toLinearMap.toPMap ⊤).pointRieszProjection (μ z)).toLinearMap) = 1 := by
  obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hiso
  set ρ := r / 2; have hρ0 : 0 < ρ := half_pos hr; let C : Cycle := circleCycle μ₀ ρ
  have hC₀ : (T₀.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C :=
    LinearPMap.isSpectralCycle_circleCycle hball hρ0 (half_lt_self hr)
  let P₀ : E →L[ℂ] E := (T₀.toLinearMap.toPMap ⊤).rieszProjection C
  have hP₀_eq : (T₀.toLinearMap.toPMap ⊤).pointRieszProjection μ₀ = P₀ :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC₀
  have hdim₀ : Module.finrank ℂ (LinearMap.range P₀.toLinearMap) = 1 := hP₀_eq ▸ hdim
  have : Nontrivial (LinearMap.range P₀.toLinearMap) :=
    Module.nontrivial_of_finrank_pos (hdim₀ ▸ zero_lt_one)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : LinearMap.range P₀.toLinearMap)
  have hu₀_ne : (u₀ : E) ≠ 0 := Submodule.coe_eq_zero.not.mpr hu₀
  obtain ⟨φ, -, hφ_apply⟩ := exists_dual_vector ℂ (u₀ : E) (norm_ne_zero_iff.mpr hu₀_ne)
  let ψ : E →L[ℂ] ℂ := (‖(u₀ : E)‖ : ℂ)⁻¹ • φ
  have hψu₀ : ψ (u₀ : E) = 1 := by
    simp only [ψ, smul_apply, smul_eq_mul, hφ_apply]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu₀_ne))
  obtain ⟨δ₁, hδ₁, hspec_stab⟩ := exists_pos_forall_spectrum_subset_of_isOpen
    Metric.isClosed_sphere.isOpen_compl (fun s hs hsp ↦ hs <|
      (mem_continuousResolventSet_toPMap_top_iff T₀ s).mp
        (Cycle.isIn_iff.mp hC₀.isIn_resolventSet
          (by rwa [Cycle.trace_circleCycle, abs_of_pos hρ0])))
  obtain ⟨ε₁, hε₁, hP_ana⟩ :=
    analyticOnNhd_rieszProjection_affine (D := D) hC₀.isIn_resolventSet
  let P : ℂ → E →L[ℂ] E := fun z ↦ ((T₀ + z • D).toLinearMap.toPMap ⊤).rieszProjection C
  have hP0 : P 0 = P₀ := by simp [P, P₀]
  have hP₀u₀ : P₀ (u₀ : E) = (u₀ : E) := by
    obtain ⟨w, hw⟩ := u₀.property; rw [← (hw : P₀ w = (u₀ : E))]
    exact LinearPMap.rieszProjection_apply_idem hC₀ w
  let v : ℂ → E := fun z ↦ P z (u₀ : E)
  have hv0 : v 0 = (u₀ : E) := by change P 0 (u₀ : E) = (u₀ : E); rw [hP0, hP₀u₀]
  have hv_ana : AnalyticOnNhd ℂ v (Metric.ball 0 ε₁) :=
    (apply ℂ E (u₀ : E)).comp_analyticOnNhd hP_ana
  have hPc : ContinuousAt P 0 := (hP_ana 0 (Metric.mem_ball_self hε₁)).continuousAt
  have hvc : ContinuousAt v 0 := (hv_ana 0 (Metric.mem_ball_self hε₁)).continuousAt
  have hev2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖P z - P₀‖ * ‖(2 : ℂ) • P₀ - 1‖ < 1 :=
    (((hPc.sub continuousAt_const).norm).mul continuousAt_const).eventually_lt
      (g := fun _ ↦ (1 : ℝ)) continuousAt_const
        (by change ‖P 0 - P₀‖ * ‖(2 : ℂ) • P₀ - 1‖ < 1; rw [hP0, sub_self, norm_zero, zero_mul]
            exact zero_lt_one)
  have hev3 : ∀ᶠ z in 𝓝 (0 : ℂ), ψ (v z) ≠ 0 :=
    (ψ.continuous.continuousAt.comp hvc).eventually_ne (by simp [hv0, hψu₀])
  have hev4 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(T₀ + z • D) - T₀‖ < δ₁ :=
    (((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).sub
      continuousAt_const).norm).eventually_lt (g := fun _ ↦ δ₁) continuousAt_const
        (by simpa using hδ₁)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 ε₁ ∧
      ‖P z - P₀‖ * ‖(2 : ℂ) • P₀ - 1‖ < 1 ∧ ψ (v z) ≠ 0 ∧
      spectrum ℂ (T₀ + z • D) ⊆ (Metric.sphere μ₀ ρ)ᶜ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁), hev2, hev3, hev4]
      with z h1 h2 h3 h4 using ⟨h1, h2, h3, hspec_stab _ h4⟩
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let μ : ℂ → ℂ := fun z ↦ ψ ((T₀ + z • D) (v z)) / ψ (v z)
  have hμ_ana : AnalyticOnNhd ℂ μ (Metric.ball 0 ε₀) := fun z hz ↦ by
    have hvz := hv_ana z (hball₀ z hz).1
    have hTv : AnalyticAt ℂ (fun w ↦ (T₀ + w • D) (v w)) z :=
      (show (fun w ↦ (T₀ + w • D) (v w)) =
          (fun w ↦ T₀ (v w)) + (fun w ↦ w • D (v w)) from funext fun _ ↦ by simp) ▸
      ((T₀.analyticAt _).comp hvz).add (analyticAt_id.smul ((D.analyticAt _).comp hvz))
    exact ((ψ.analyticAt _).comp hTv).div ((ψ.analyticAt _).comp hvz) (hball₀ z hz).2.2.1
  have hμ0 : μ 0 = μ₀ := by
    have hT₀u₀ : T₀ (u₀ : E) = μ₀ • (u₀ : E) := by
      have h := (isSimpleSpectralPole_of_finrank_range_pointRieszProjection_eq_one hiso
        hdim).apply_pointRieszProjection (u₀ : E)
      have hT : (T₀.toLinearMap.toPMap ⊤) ⟨(u₀ : E), Submodule.mem_top⟩ = μ₀ • (u₀ : E) := by
        simpa only [hP₀_eq, hP₀u₀] using h
      exact (LinearMap.toPMap_apply T₀.toLinearMap ⊤ ⟨(u₀ : E), Submodule.mem_top⟩).symm.trans hT
    simp [μ, hv0, hT₀u₀, hψu₀]
  refine ⟨ε₀, hε₀, μ, v, hμ_ana, hv_ana.mono fun z hz ↦ (hball₀ z hz).1, hμ0, fun z hz ↦ ?_⟩
  obtain ⟨_, hP_diff, hden_ne, hspec_z⟩ := hball₀ z hz
  have hCz : ((T₀ + z • D).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (T₀ + z • D) ∩ Metric.ball μ₀ ρ) C :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦ by
        rw [mem_continuousResolventSet_toPMap_top_iff]
        rw [Cycle.trace_circleCycle, abs_of_pos hρ0] at hs
        exact spectrum.notMem_iff.mp fun hss ↦ hspec_z hss hs
      subset_spectrum := by rw [spectrum_toPMap_top]; exact Set.inter_subset_left
      isCompact := (show spectrum ℂ (T₀ + z • D) ∩ Metric.ball μ₀ ρ =
          spectrum ℂ (T₀ + z • D) ∩ Metric.closedBall μ₀ ρ by
        ext s; simp only [Set.mem_inter_iff, Metric.mem_ball, Metric.mem_closedBall]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun h ↦
          hspec_z h1 (Metric.mem_sphere.mpr h)⟩⟩) ▸
        (isCompact_closedBall μ₀ ρ).inter_left (spectrum.isClosed ℂ _)
      isClosed_sdiff := by
        rw [spectrum_toPMap_top, show spectrum ℂ (T₀ + z • D) \
          (spectrum ℂ (T₀ + z • D) ∩ Metric.ball μ₀ ρ) =
            spectrum ℂ (T₀ + z • D) ∩ (Metric.ball μ₀ ρ)ᶜ by ext s; simp]
        exact (spectrum.isClosed ℂ _).inter Metric.isOpen_ball.isClosed_compl
      windingNumber_eq_one := fun _ hs ↦ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hs.2
      windingNumber_eq_zero := fun s hs ↦ by
        rw [spectrum_toPMap_top] at hs
        exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le <|
          lt_of_le_of_ne (not_lt.mp fun hlt ↦ hs.2 ⟨hs.1, hlt⟩) fun heq ↦
            hspec_z hs.1 (Metric.mem_sphere.mpr heq.symm) }
  have hdim_z : Module.finrank ℂ (LinearMap.range (P z).toLinearMap) = 1 :=
    (finrank_range_eq_of_isIdempotent_norm_sub_lt (LinearPMap.rieszProjection_mul_self hCz)
      (LinearPMap.rieszProjection_mul_self hC₀) hP_diff).trans hdim₀
  obtain ⟨μz, hAM, hspec_AM⟩ := eq_smul_one_of_finrank_eq_one hdim_z
    (LinearPMap.spectralPartOnRange hCz)
  have hTv : (T₀ + z • D) (v z) = μz • v z := by
    have h := congrArg (fun f ↦ (f ⟨v z, LinearMap.mem_range.mpr ⟨(u₀ : E), rfl⟩⟩ : E)) hAM
    rw [LinearPMap.coe_spectralPartOnRange_apply hCz] at h
    have hL : ((T₀ + z • D).toLinearMap.toPMap ⊤) ⟨v z, Submodule.mem_top⟩ =
        (T₀ + z • D) (v z) := LinearMap.toPMap_apply _ ⊤ ⟨v z, Submodule.mem_top⟩
    simpa only [smul_apply, one_apply_eq_self, SetLike.val_smul, hL] using h
  have hμ_eq : μ z = μz := by
    dsimp only [μ]; rw [hTv, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hden_ne]
  rw [← hμ_eq] at hTv hspec_AM
  have hspec_inter : spectrum ℂ (T₀ + z • D) ∩ Metric.ball μ₀ ρ = {μ z} :=
    (LinearPMap.spectrum_spectralPartOnRange hCz).symm.trans hspec_AM
  have hμz_mem : μ z ∈ spectrum ℂ (T₀ + z • D) ∩ Metric.ball μ₀ ρ :=
    hspec_inter.symm ▸ Set.mem_singleton (μ z)
  obtain ⟨δ', hδ', hsub_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (μ z) hμz_mem.2
  have hiso_z : ((T₀ + z • D).toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint (μ z) := by
    rw [LinearPMap.isIsolatedSpectralPoint_iff]; refine ⟨δ', hδ', ?_⟩
    rw [spectrum_toPMap_top]; ext s; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hs1, hs2⟩ ↦ Set.mem_singleton_iff.mp (hspec_inter ▸ ⟨hs2, hsub_ball hs1⟩),
      fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hδ', hμz_mem.1⟩⟩
  have hdim_pt : Module.finrank ℂ (LinearMap.range
      (((T₀ + z • D).toLinearMap.toPMap ⊤).pointRieszProjection (μ z)).toLinearMap) = 1 :=
    (LinearPMap.pointRieszProjection_eq_rieszProjection hiso_z
      (hspec_inter ▸ hCz)).symm ▸ hdim_z
  exact ⟨fun h0 ↦ hden_ne (by rw [h0, map_zero]), hTv,
    isSimpleSpectralPole_of_finrank_range_pointRieszProjection_eq_one hiso_z hdim_pt, hdim_pt⟩

end RieszProjectionPerturbation

end ContinuousLinearMap

end
