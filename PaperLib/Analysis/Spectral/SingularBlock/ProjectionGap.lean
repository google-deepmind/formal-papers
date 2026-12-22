module

public import PaperLib.Analysis.Spectral.SingularBlock.Subspace

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Riesz Projection Gap and Orthogonal Projection Convergence for Singular Block Families

This module proves the subspace-gap and orthogonal-projection convergence theorems for singular
cut-cell block-matrix families `Matrix.SingularBlockFamily`:

* `Matrix.SingularBlockFamily.projectionGap_unboundedSubspace_isBigO`: for any cutoff radius
  `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`, the subspace gap
  `Submodule.projectionGap (S.unboundedSubspace α r) (cutCellSubspace m n)` is `O(α ^ p)` as
  `α → 0⁺`.
* `Matrix.SingularBlockFamily.projectionGap_unboundedSubspace_isBigO_half`: the corresponding
  `O(α ^ (p / 2))` subspace-gap bound.
* `Matrix.SingularBlockFamily.norm_starProjection_unboundedSubspace_sub_isBigO` and
  `Matrix.SingularBlockFamily.norm_starProjection_unboundedSubspace_sub_isBigO_half`: operator-norm
  convergence `‖P_{V_u(α)} - P_cut‖ = O(α ^ p)` and `O(α ^ (p / 2))` as `α → 0⁺`.

## References

* Justo E. Karell, *Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume
  Methods*, arXiv:2607.28808 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.L2Operator InnerProductSpace Real

namespace Matrix

namespace SingularBlockFamily

section ProjectionGapTheorems

variable {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p)

/-- **Riesz projection gap bound for the unbounded invariant subspace (Theorem 3, gap bound).**
Under `S.IsAsymptoticCutCell`, for any `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`, the subspace gap
`Submodule.projectionGap (S.unboundedSubspace α r) (cutCellSubspace m n)` is `O(α ^ p)` as
`α → 0⁺`. -/
theorem projectionGap_unboundedSubspace_isBigO (hS : S.IsAsymptoticCutCell)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    (fun α : ℝ ↦ (S.unboundedSubspace α r).projectionGap (cutCellSubspace m n)) =O[𝓝[>] 0]
      (fun α : ℝ ↦ α ^ p) := by
  let B₀ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Matrix.scalar (Fin m) z + S.Gamma
  have hB₀_det : ∀ z ∈ Metric.closedBall (0 : ℂ) r, (B₀ z).det ≠ 0 := fun z hz h0 ↦ by
    have hroot : S.Gamma.charpoly.IsRoot (-z) := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly]
      have hsub : Matrix.scalar (Fin m) (-z) - S.Gamma = -(B₀ z) := by
        ext i j; by_cases hij : i = j <;> simp [B₀, hij]; ring
      rw [hsub, Matrix.det_neg, h0, mul_zero]
    have hmem : -z ∈ S.Gamma.charpoly.roots :=
      (Polynomial.mem_roots S.Gamma.charpoly_monic.ne_zero).mpr hroot
    have hlt := hr_lt (-z) hmem
    rw [norm_neg] at hlt
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    linarith
  have hB₀_cont_all : Continuous B₀ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    dsimp only [B₀]
    simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact continuous_id.add continuous_const
    · exact continuous_const
  have hB₀_cont : ContinuousOn B₀ (Metric.closedBall (0 : ℂ) r) := hB₀_cont_all.continuousOn
  have hB₀_diff : DifferentiableOn ℂ B₀ (Metric.ball (0 : ℂ) r) := by
    rw [Matrix.differentiableOn_iff_entrywise]; intro i j
    have hfun : (fun z : ℂ ↦ B₀ z i j) =
        fun z : ℂ ↦ (if i = j then z else 0) + S.Gamma i j :=
      funext fun z ↦ by by_cases hij : i = j <;> simp [B₀, hij]
    rw [hfun]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact (differentiable_id.add (differentiable_const (S.Gamma j j))).differentiableOn
    · simp only [hij, ↓reduceIte, zero_add]
      exact (differentiable_const (S.Gamma i j)).differentiableOn
  have hB₀_inv_cont :
      ContinuousOn (fun z ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ z)⁻¹)
        (Metric.closedBall (0 : ℂ) r) :=
    continuousOn_toEuclideanCLM_inv B₀ (Metric.closedBall 0 r) hB₀_cont hB₀_det
  have hB₀_inv_diff :
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        DifferentiableAt ℂ (fun w ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ w)⁻¹) z :=
    fun z hz ↦ differentiableAt_toEuclideanCLM_inv B₀ Metric.isOpen_ball hB₀_diff
      (fun w hw ↦ hB₀_det w (Metric.ball_subset_closedBall hw)) hz
  have hB₀_norm_cont : ContinuousOn (fun z ↦ ‖(B₀ z)⁻¹‖) (Metric.closedBall (0 : ℂ) r) := by
    have hcont_mat : ContinuousOn (fun z ↦ (B₀ z)⁻¹) (Metric.closedBall (0 : ℂ) r) := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      have hentry : ∀ z : ℂ, (B₀ z)⁻¹ i j =
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) i).comp
            ((EuclideanSpace.equiv (Fin m) ℂ).toContinuousLinearMap.comp
              (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin m))
                (WithLp.toLp 2 (Pi.single j (1 : ℂ))))))
            (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ z)⁻¹) := fun z ↦ by
        simp [Matrix.mulVec_single]
      simp_rw [hentry]
      exact (ContinuousLinearMap.continuous _).comp_continuousOn hB₀_inv_cont
    exact continuous_norm.comp_continuousOn hcont_mat
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hB₀_norm_cont
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := by positivity
  have hK_le : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖(B₀ z)⁻¹‖ ≤ K := fun z hz ↦
    (le_trans (le_abs_self _) (hK₀ z (Metric.sphere_subset_closedBall hz))).trans (le_max_left _ _)
  obtain ⟨CB, hCB⟩ := hS.isBigO_B.bound
  obtain ⟨CC, hCC⟩ := hS.isBigO_C.bound
  obtain ⟨CQ, hCQ⟩ := hS.isBigO_Q.bound
  let C_B : ℝ := max CB 0
  let C_C : ℝ := max CC 0
  let C_Q : ℝ := max CQ 0
  have hC_B : 0 ≤ C_B := le_max_right _ _
  have hC_C : 0 ≤ C_C := le_max_right _ _
  let C_gap : ℝ := 8 * K * C_C
  have hC_gap : 0 ≤ C_gap := by positivity
  have hrpow : Filter.Tendsto (fun α : ℝ ↦ α ^ p) (𝓝[>] 0) (𝓝 0) :=
    (Filter.tendsto_id.rpow_const_nhds_zero hS.p_pos).mono_left nhdsWithin_le_nhds
  have hQ_small : ∀ᶠ α in 𝓝[>] 0, C_Q * α ^ p ≤ r / 2 := by
    have ht : Filter.Tendsto (fun α : ℝ ↦ C_Q * α ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa using hrpow.const_mul C_Q
    exact (ht.eventually (gt_mem_nhds (half_pos hr_pos))).mono fun _ h ↦ h.le
  have hE_small : ∀ᶠ α in 𝓝[>] 0,
      ‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p) ≤ 1 / (2 * K) := by
    have ht : Filter.Tendsto
        (fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := hS.tendsto_R
      have h2 : Filter.Tendsto (fun α : ℝ ↦ C_B * (2 / r) * (C_C * α ^ p)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hrpow.const_mul C_C).const_mul (C_B * (2 / r))
      simpa using h1.add h2
    exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * K)))).mono
      fun _ h ↦ h.le
  have hP11_small : ∀ᶠ α in 𝓝[>] 0,
      r * (2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p))) ≤ 1 / 2 := by
    have ht : Filter.Tendsto
        (fun α : ℝ ↦
          r * (2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p))))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := hS.tendsto_R
      have h2 : Filter.Tendsto (fun α : ℝ ↦ C_B * (2 / r) * (C_C * α ^ p)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hrpow.const_mul C_C).const_mul (C_B * (2 / r))
      simpa using ((h1.add h2).const_mul (2 * K ^ 2)).const_mul r
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  refine Asymptotics.isBigO_iff.mpr ⟨C_gap, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hCB, hCC, hCQ, hQ_small, hE_small, hP11_small,
    S.finrank_unboundedSubspace_eventually_eq hS hr_pos hr_lt] with
    α (hα : 0 < α) hBα hCα hQα hQ_sm hE_sm hP11_sm hfin
  have hαp_pos : 0 < α ^ p := Real.rpow_pos_of_pos hα p
  have hαnp_pos : 0 < α ^ (-p) := Real.rpow_pos_of_pos hα (-p)
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_one, mul_one] at hCα hQα
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg hαnp_pos.le] at hBα
  rw [Real.norm_of_nonneg (Submodule.projectionGap_nonneg _ _), Real.norm_of_nonneg hαp_pos.le]
  have hB_le : ‖S.B α‖ ≤ C_B * α ^ (-p) :=
    hBα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hαnp_pos.le)
  have hC_le : ‖S.C α‖ ≤ C_C := hCα.trans (le_max_left _ _)
  have hQ_le : ‖S.Q α‖ ≤ C_Q := hQα.trans (le_max_left _ _)
  let M := S.scaledMat α
  let T_orig := Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)
  let T := Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M
  let P_orig := ContinuousLinearMap.circleRieszProjection T_orig 0 (r * α ^ (-p))
  let P := ContinuousLinearMap.circleRieszProjection T 0 r
  have hP_eq : P_orig = P := by
    have hR_eq : r * α ^ (-p) = (α ^ p)⁻¹ * r := by
      rw [Real.rpow_neg hα.le p, mul_comm]
    have hT_eq : ((α ^ p : ℝ) : ℂ) • T_orig = T := by
      dsimp only [T_orig, T, M]
      rw [S.scaledMat_def α, map_smul]
    rw [show P_orig = ContinuousLinearMap.circleRieszProjection T_orig 0 (r * α ^ (-p)) from rfl,
      hR_eq, circleRieszProjection_smul_radius T_orig hαp_pos, hT_eq]
  have hM12_norm : ‖M.toBlocks₁₂‖ ≤ C_B := by
    change ‖((α ^ p : ℝ) : ℂ) • S.B α‖ ≤ C_B
    rw [norm_smul, norm_complex_rpow hα]
    calc α ^ p * ‖S.B α‖ ≤ α ^ p * (C_B * α ^ (-p)) :=
          mul_le_mul_of_nonneg_left hB_le hαp_pos.le
      _ = C_B * (α ^ p * α ^ (-p)) := by ring
      _ = C_B := by rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, mul_one]
  have hM21_norm : ‖M.toBlocks₂₁‖ ≤ C_C * α ^ p := by
    change ‖((α ^ p : ℝ) : ℂ) • S.C α‖ ≤ C_C * α ^ p
    rw [norm_smul, norm_complex_rpow hα]
    exact (mul_le_mul_of_nonneg_left hC_le hαp_pos.le).trans_eq (mul_comm _ _)
  have hM22_norm : ‖M.toBlocks₂₂‖ ≤ C_Q * α ^ p := by
    change ‖((α ^ p : ℝ) : ℂ) • S.Q α‖ ≤ C_Q * α ^ p
    rw [norm_smul, norm_complex_rpow hα]
    exact (mul_le_mul_of_nonneg_left hQ_le hαp_pos.le).trans_eq (mul_comm _ _)
  have hblk_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      let M₂₂ := Matrix.scalar (Fin n) z - M.toBlocks₂₂
      let S₁₁ := (Matrix.scalar (Fin m) z - M.toBlocks₁₁) - M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁
      M₂₂.det ≠ 0 ∧ ‖M₂₂⁻¹‖ ≤ 2 / r ∧
        S₁₁.det ≠ 0 ∧ ‖S₁₁⁻¹‖ ≤ 2 * K ∧
        ‖S₁₁⁻¹ - (B₀ z)⁻¹‖ ≤
          2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hr_pos.ne')
    have hM22_le_z : ‖M.toBlocks₂₂‖ ≤ ‖z‖ / 2 := by rw [hz]; exact hM22_norm.trans hQ_sm
    obtain ⟨h22_det, h22_inv⟩ := det_scalar_sub_ne_zero_of_norm_le M.toBlocks₂₂ hz_ne hM22_le_z
    rw [hz] at h22_inv
    let M₂₂ := Matrix.scalar (Fin n) z - M.toBlocks₂₂
    let E₁₁ := ((α ^ p : ℝ) : ℂ) • S.R α + M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁
    let S₁₁ := (Matrix.scalar (Fin m) z - M.toBlocks₁₁) - M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁
    have hM11 : M.toBlocks₁₁ = -S.Gamma + ((α ^ p : ℝ) : ℂ) • S.R α := by
      rw [show M = ((α ^ p : ℝ) : ℂ) • S.matrix α from S.scaledMat_def α,
        S.matrix_def, Matrix.fromBlocks_smul, Matrix.toBlocks_fromBlocks₁₁, smul_add,
        smul_smul, mul_neg, complex_rpow_mul_neg_rpow hα, neg_one_smul]
    have hS11_eq : S₁₁ = B₀ z + (-E₁₁) := by
      rw [show S₁₁ = (Matrix.scalar (Fin m) z - M.toBlocks₁₁) -
          M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁ from rfl, hM11]
      simp only [B₀, E₁₁]
      abel
    have hE11_norm : ‖E₁₁‖ ≤ ‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p) := by
      have hterm2 : ‖M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁‖ ≤ C_B * (2 / r) * (C_C * α ^ p) :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hM12_norm h22_inv (norm_nonneg _) hC_B))
          hM21_norm (norm_nonneg _) (by positivity))
      exact (norm_add_le _ _).trans (add_le_add le_rfl hterm2)
    have hz_sph : z ∈ Metric.sphere (0 : ℂ) r := by rw [Metric.mem_sphere, dist_zero_right, hz]
    have hB₀_z_det := hB₀_det z (Metric.sphere_subset_closedBall hz_sph)
    have hB₀_z_norm := hK_le z hz_sph
    have hGE : ‖(B₀ z)⁻¹‖ * ‖-E₁₁‖ ≤ 1 / 2 := by
      rw [norm_neg]
      calc ‖(B₀ z)⁻¹‖ * ‖E₁₁‖ ≤ K * (1 / (2 * K)) :=
            mul_le_mul hB₀_z_norm (hE11_norm.trans hE_sm) (norm_nonneg _) hK_pos.le
        _ = 1 / 2 := by field_simp [hK_pos.ne']
    obtain ⟨h11_det', h11_inv'⟩ := det_add_ne_zero_and_norm_inv_le (B₀ z) (-E₁₁) hB₀_z_det hGE
    have h11_det : S₁₁.det ≠ 0 := hS11_eq.symm ▸ h11_det'
    have h11_le_2K : ‖S₁₁⁻¹‖ ≤ 2 * K :=
      (hS11_eq.symm ▸ h11_inv').trans (mul_le_mul_of_nonneg_left hB₀_z_norm zero_le_two)
    have hdiff_eq : S₁₁⁻¹ - (B₀ z)⁻¹ = S₁₁⁻¹ * E₁₁ * (B₀ z)⁻¹ := by
      have hS11_mul : S₁₁⁻¹ * S₁₁ = 1 :=
        Matrix.nonsing_inv_mul S₁₁ (isUnit_iff_ne_zero.mpr h11_det)
      have hB0_mul : B₀ z * (B₀ z)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (B₀ z) (isUnit_iff_ne_zero.mpr hB₀_z_det)
      have hS11_B0 : S₁₁ = B₀ z - E₁₁ := by rw [hS11_eq, sub_eq_add_neg]
      calc S₁₁⁻¹ - (B₀ z)⁻¹
          = S₁₁⁻¹ * (B₀ z * (B₀ z)⁻¹) - (S₁₁⁻¹ * S₁₁) * (B₀ z)⁻¹ := by
            rw [hB0_mul, hS11_mul, Matrix.mul_one, Matrix.one_mul]
        _ = S₁₁⁻¹ * (B₀ z - S₁₁) * (B₀ z)⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = S₁₁⁻¹ * E₁₁ * (B₀ z)⁻¹ := by rw [hS11_B0, sub_sub_cancel]
    have hdiff_norm : ‖S₁₁⁻¹ - (B₀ z)⁻¹‖ ≤
        2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p)) := by
      rw [hdiff_eq]
      calc ‖S₁₁⁻¹ * E₁₁ * (B₀ z)⁻¹‖
          ≤ ‖S₁₁⁻¹ * E₁₁‖ * ‖(B₀ z)⁻¹‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖S₁₁⁻¹‖ * ‖E₁₁‖) * ‖(B₀ z)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((2 * K) * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p))) * K :=
            mul_le_mul (mul_le_mul h11_le_2K hE11_norm (norm_nonneg _) (by positivity))
              hB₀_z_norm (norm_nonneg _) (by positivity)
        _ = 2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p)) := by ring
    exact ⟨h22_det, h22_inv, h11_det, h11_le_2K, hdiff_norm⟩
  have hres_sphere : Metric.sphere (0 : ℂ) r ⊆ _root_.resolventSet ℂ T := fun z hz ↦ by
    obtain ⟨h22, _, h11, _, _⟩ := hblk_sphere z hz
    exact (resolvent_toEuclideanCLM_block M z h22 h11).1
  have hres_int : CircleIntegrable (fun z : ℂ ↦ _root_.resolvent T z) 0 r := by
    have hcont : ContinuousOn (fun z : ℂ ↦ _root_.resolvent T z) (Metric.sphere 0 r) :=
      fun z hz ↦ by
        have hu := hres_sphere hz
        have hca : ContinuousAt Ring.inverse (algebraMap ℂ _ z - T) := by
          rw [← IsUnit.unit_spec hu]
          exact NormedRing.inverse_continuousAt hu.unit
        have hlin : ContinuousWithinAt (fun w : ℂ ↦ algebraMap ℂ _ w - T)
            (Metric.sphere 0 r) z :=
          ((algebraMapCLM ℂ _).continuous.sub continuous_const).continuousWithinAt
        exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ ↦ algebraMap ℂ _ w - T)
          hca hlin
    exact hcont.circleIntegrable hr_pos.le
  let P11 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fstCLM m n ∘L P ∘L inlCLM m n
  let P21 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    sndCLM m n ∘L P ∘L inlCLM m n
  have hP11_norm : ‖P11‖ ≤ 1 / 2 := by
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
    intro u
    have hint_u : CircleIntegrable (fun z ↦ _root_.resolvent T z (inlCLM m n u)) 0 r :=
      circleIntegrable_comp_clm (ContinuousLinearMap.apply ℂ _ (inlCLM m n u)) hres_int
    have hP_inl : P (inlCLM m n u) = (2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, r), _root_.resolvent T z (inlCLM m n u) := by
      have hcr : P = ContinuousLinearMap.circleRieszProjection T 0 r := rfl
      rw [hcr, ContinuousLinearMap.circleRieszProjection_def T 0 r]
      change ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), _root_.resolvent T z) (inlCLM m n u) = _
      rw [smul_apply]
      congr 1
      exact circleIntegral_comp_clm (ContinuousLinearMap.apply ℂ _ (inlCLM m n u)) hres_int
    have hP11_eq : P11 u = (2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, r), (fstCLM m n (_root_.resolvent T z (inlCLM m n u)) -
          Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ z)⁻¹ u) := by
      have hzero : (∮ z in C(0, r), Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ z)⁻¹ u) =
          0 := by
        refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr_pos.le
          Set.countable_empty ?_ fun z hz ↦ ?_
        · exact (ContinuousLinearMap.apply ℂ _ u).continuous.comp_continuousOn hB₀_inv_cont
        · exact (ContinuousLinearMap.apply ℂ _ u).differentiableAt.comp z (hB₀_inv_diff z hz.1)
      have hint_fst : CircleIntegrable (fun z ↦ fstCLM m n (_root_.resolvent T z (inlCLM m n u)))
          0 r :=
        circleIntegrable_comp_clm (fstCLM m n) hint_u
      have hint_B0 : CircleIntegrable
          (fun z ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ z)⁻¹ u) 0 r :=
        ((ContinuousLinearMap.apply ℂ _ u).continuous.comp_continuousOn
          (hB₀_inv_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable hr_pos.le
      simp only [P11, ContinuousLinearMap.comp_apply]
      rw [hP_inl, map_smul, circleIntegral_comp_clm (fstCLM m n) hint_u,
        circleIntegral.integral_sub hint_fst hint_B0, hzero, sub_zero]
    rw [hP11_eq]
    have hint_le := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr_pos.le
      (f := fun z ↦ fstCLM m n (_root_.resolvent T z (inlCLM m n u)) -
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ z)⁻¹ u)
      (C := 2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p)) * ‖u‖)
      fun z hz ↦ by
        obtain ⟨h22, _, h11, _, hdiff⟩ := hblk_sphere z hz
        let M₂₂ := Matrix.scalar (Fin n) z - M.toBlocks₂₂
        let S₁₁ := (Matrix.scalar (Fin m) z - M.toBlocks₁₁) - M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁
        have hfst := (resolvent_toEuclideanCLM_block M z h22 h11).2.1 u
        rw [hfst, ← toEuclideanCLM_sub_apply]
        exact (ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_toEuclideanCLM _).le.trans hdiff)
            (norm_nonneg u))
    calc ‖(2 * π * Complex.I : ℂ)⁻¹ •
          ∮ z in C(0, r), (fstCLM m n (_root_.resolvent T z (inlCLM m n u)) -
            Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B₀ z)⁻¹ u)‖
        ≤ r * (2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p)) * ‖u‖) :=
          hint_le
      _ = (r * (2 * K ^ 2 * (‖((α ^ p : ℝ) : ℂ) • S.R α‖ + C_B * (2 / r) * (C_C * α ^ p)))) *
          ‖u‖ := by ring
      _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hP11_sm (norm_nonneg u)
  have hP21_norm : ‖P21‖ ≤ 4 * K * C_C * α ^ p := by
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro u
    have hint_u : CircleIntegrable (fun z ↦ _root_.resolvent T z (inlCLM m n u)) 0 r :=
      circleIntegrable_comp_clm (ContinuousLinearMap.apply ℂ _ (inlCLM m n u)) hres_int
    have hP_inl : P (inlCLM m n u) = (2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, r), _root_.resolvent T z (inlCLM m n u) := by
      have hcr : P = ContinuousLinearMap.circleRieszProjection T 0 r := rfl
      rw [hcr, ContinuousLinearMap.circleRieszProjection_def T 0 r]
      change ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), _root_.resolvent T z) (inlCLM m n u) = _
      rw [smul_apply]
      congr 1
      exact circleIntegral_comp_clm (ContinuousLinearMap.apply ℂ _ (inlCLM m n u)) hres_int
    have hP21_eq : P21 u = (2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, r), sndCLM m n (_root_.resolvent T z (inlCLM m n u)) := by
      simp only [P21, ContinuousLinearMap.comp_apply]
      rw [hP_inl, map_smul, circleIntegral_comp_clm (sndCLM m n) hint_u]
    rw [hP21_eq]
    have hint_le := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr_pos.le
      (f := fun z ↦ sndCLM m n (_root_.resolvent T z (inlCLM m n u)))
      (C := (2 / r) * (C_C * α ^ p) * (2 * K) * ‖u‖) fun z hz ↦ by
        obtain ⟨h22, h22_inv, h11, h11_inv, _⟩ := hblk_sphere z hz
        let M₂₂ := Matrix.scalar (Fin n) z - M.toBlocks₂₂
        let S₁₁ := (Matrix.scalar (Fin m) z - M.toBlocks₁₁) - M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁
        have hsnd := (resolvent_toEuclideanCLM_block M z h22 h11).2.2.1 u
        rw [hsnd]
        have hmat : ‖M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹‖ ≤ (2 / r) * (C_C * α ^ p) * (2 * K) :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h22_inv hM21_norm (norm_nonneg _)
              (by positivity)))
            h11_inv (norm_nonneg _) (by positivity))
        exact (ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_mul_of_nonneg_right ((norm_rectCLM_le _).trans hmat) (norm_nonneg u))
    calc ‖(2 * π * Complex.I : ℂ)⁻¹ •
          ∮ z in C(0, r), sndCLM m n (_root_.resolvent T z (inlCLM m n u))‖
        ≤ r * ((2 / r) * (C_C * α ^ p) * (2 * K) * ‖u‖) := hint_le
      _ = (r * (2 / r)) * (C_C * α ^ p * (2 * K) * ‖u‖) := by ring
      _ = 4 * K * C_C * α ^ p * ‖u‖ := by rw [mul_div_cancel₀ _ hr_pos.ne']; ring
  let Q_op := 1 - P_orig
  let Q11 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fstCLM m n ∘L Q_op ∘L inlCLM m n
  let Q21 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    sndCLM m n ∘L Q_op ∘L inlCLM m n
  have hQ11_eq : Q11 = 1 - P11 := by
    ext u i
    simp [Q11, P11, Q_op, hP_eq, fstCLM_inlCLM]
  have hQ21_eq : Q21 = -P21 := by
    ext u j
    simp [Q21, P21, Q_op, hP_eq, sndCLM_inlCLM]
  have hP11_lt : ‖P11‖ < 1 := by linarith
  let Q11_unit := Units.oneSub P11 hP11_lt
  let Y : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    ((Q11_unit⁻¹ : (_ →L[ℂ] _)ˣ) : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
  have hQ11_Y : Q11 ∘L Y = 1 := by
    have h1 : (1 - P11) * Y = 1 := Q11_unit.mul_inv
    rw [hQ11_eq]
    exact h1
  have hY_norm : ‖Y‖ ≤ 2 := by
    have hY_eq : Y = 1 + P11 ∘L Y := by
      have h1 : (1 - P11) ∘L Y = 1 := Q11_unit.mul_inv
      rw [ContinuousLinearMap.sub_comp] at h1
      change Y - P11 ∘L Y = 1 at h1
      exact eq_add_of_sub_eq h1
    have hle : ‖Y‖ ≤ 1 + (1 / 2 : ℝ) * ‖Y‖ := by
      conv_lhs => rw [hY_eq]
      calc ‖1 + P11 ∘L Y‖
          ≤ ‖(1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))‖ + ‖P11 ∘L Y‖ :=
              norm_add_le _ _
        _ ≤ 1 + ‖P11‖ * ‖Y‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 1 + (1 / 2 : ℝ) * ‖Y‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hP11_norm (norm_nonneg Y)) 1
    linarith
  let G : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin n) := Q21 ∘L Y
  have hG_norm : ‖G‖ ≤ C_gap * α ^ p := by
    calc ‖G‖ ≤ ‖Q21‖ * ‖Y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖P21‖ * ‖Y‖ := by rw [hQ21_eq, norm_neg]
      _ ≤ (4 * K * C_C * α ^ p) * 2 :=
          mul_le_mul hP21_norm hY_norm (norm_nonneg _) (by positivity)
      _ = C_gap * α ^ p := by dsimp only [C_gap]; ring
  let J : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
    (inlCLM m n).toLinearMap + (inrCLM m n).toLinearMap ∘ₗ G.toLinearMap
  have hJ_le : LinearMap.range J ≤ S.unboundedSubspace α r := by
    rintro _ ⟨u, rfl⟩
    refine ⟨inlCLM m n (Y u), ?_⟩
    change Q_op (inlCLM m n (Y u)) = inlCLM m n u + inrCLM m n (G u)
    rw [← inlCLM_fstCLM_add_inrCLM_sndCLM m n (Q_op (inlCLM m n (Y u)))]
    have hfst : fstCLM m n (Q_op (inlCLM m n (Y u))) = u :=
      DFunLike.congr_fun hQ11_Y u
    have hsnd : sndCLM m n (Q_op (inlCLM m n (Y u))) = G u := rfl
    rw [hfst, hsnd]
  have hJ_inj : Function.Injective J := fun u₁ u₂ hu ↦ by
    have h1 := congrArg (fstCLM m n) hu
    simpa [J, fstCLM_inlCLM, fstCLM_inrCLM] using h1
  have hU_eq_rangeJ : S.unboundedSubspace α r = LinearMap.range J := by
    apply (Submodule.eq_of_le_of_finrank_eq hJ_le ?_).symm
    rw [LinearMap.finrank_range_of_inj hJ_inj, finrank_euclideanSpace_fin, hfin]
  have hdir1 : (S.unboundedSubspace α r).directedProjectionGap (cutCellSubspace m n) ≤ ‖G‖ := by
    rw [Submodule.directedProjectionGap_le_iff _ _ (norm_nonneg G)]
    intro x hx
    rw [hU_eq_rangeJ] at hx
    obtain ⟨u, rfl⟩ := hx
    have hu_norm : ‖u‖ ≤ ‖J u‖ := by
      have h1 : fstCLM m n (J u) = u := by simp [J, fstCLM_inlCLM, fstCLM_inrCLM]
      calc ‖u‖ = ‖fstCLM m n (J u)‖ := by rw [h1]
        _ ≤ ‖fstCLM m n‖ * ‖J u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖J u‖ := mul_le_mul_of_nonneg_right (norm_fstCLM_le m n) (norm_nonneg _)
        _ = ‖J u‖ := one_mul _
    have hinl_mem : inlCLM m n u ∈ cutCellSubspace m n := by
      rw [mem_cutCellSubspace_iff]
      intro j
      exact LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) u
    have hmin : ‖(cutCellSubspace m n)ᗮ.starProjection (J u)‖ ≤ ‖J u - inlCLM m n u‖ := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨inlCLM m n u, hinl_mem⟩ : cutCellSubspace m n)
    have hsub : J u - inlCLM m n u = inrCLM m n (G u) := by
      simp [J]
    calc ‖(cutCellSubspace m n)ᗮ.starProjection (J u)‖
        ≤ ‖J u - inlCLM m n u‖ := hmin
      _ = ‖inrCLM m n (G u)‖ := by rw [hsub]
      _ ≤ ‖inrCLM m n‖ * ‖G u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖G‖ * ‖u‖) :=
          mul_le_mul (norm_inrCLM_le m n) (ContinuousLinearMap.le_opNorm G u) (norm_nonneg _)
            zero_le_one
      _ = ‖G‖ * ‖u‖ := one_mul _
      _ ≤ ‖G‖ * ‖J u‖ := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg G)
  have hdir2 : (cutCellSubspace m n).directedProjectionGap (S.unboundedSubspace α r) ≤ ‖G‖ := by
    rw [Submodule.directedProjectionGap_le_iff _ _ (norm_nonneg G)]
    intro y hy
    let u := fstCLM m n y
    have hy_eq : y = inlCLM m n u := by
      rw [← inlCLM_fstCLM_add_inrCLM_sndCLM m n y]
      have hsnd0 : sndCLM m n y = 0 := by
        ext j
        rw [mem_cutCellSubspace_iff] at hy
        exact hy j
      rw [hsnd0, map_zero, add_zero]
    have hu_norm : ‖u‖ ≤ ‖y‖ := by
      calc ‖u‖ = ‖fstCLM m n y‖ := rfl
        _ ≤ ‖fstCLM m n‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (norm_fstCLM_le m n) (norm_nonneg _)
        _ = ‖y‖ := one_mul _
    have hJu_mem : J u ∈ S.unboundedSubspace α r := hU_eq_rangeJ ▸ ⟨u, rfl⟩
    have hmin : ‖(S.unboundedSubspace α r)ᗮ.starProjection y‖ ≤ ‖y - J u‖ := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨J u, hJu_mem⟩ : S.unboundedSubspace α r)
    have hsub : y - J u = -inrCLM m n (G u) := by
      rw [hy_eq]
      simp [J]
    calc ‖(S.unboundedSubspace α r)ᗮ.starProjection y‖
        ≤ ‖y - J u‖ := hmin
      _ = ‖-inrCLM m n (G u)‖ := by rw [hsub]
      _ = ‖inrCLM m n (G u)‖ := norm_neg _
      _ ≤ ‖inrCLM m n‖ * ‖G u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖G‖ * ‖u‖) :=
          mul_le_mul (norm_inrCLM_le m n) (ContinuousLinearMap.le_opNorm G u) (norm_nonneg _)
            zero_le_one
      _ = ‖G‖ * ‖u‖ := one_mul _
      _ ≤ ‖G‖ * ‖y‖ := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg G)
  rw [Submodule.projectionGap_eq_max]
  exact (max_le hdir1 hdir2).trans hG_norm

/-- **Sub-leading `O(α ^ (p / 2))` Riesz projection gap bound (Theorem 3, half-exponent).**
Since `α ^ p ≤ α ^ (p / 2)` for `0 < α ≤ 1` and `p > 0`, the projection gap
`(S.unboundedSubspace α r).projectionGap (cutCellSubspace m n)` is also `O(α ^ (p / 2))` as
`α → 0⁺`. -/
theorem projectionGap_unboundedSubspace_isBigO_half (hS : S.IsAsymptoticCutCell)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    (fun α : ℝ ↦ (S.unboundedSubspace α r).projectionGap (cutCellSubspace m n)) =O[𝓝[>] 0]
      (fun α : ℝ ↦ α ^ (p / 2)) := by
  have hle : (fun α : ℝ ↦ α ^ p) =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ (p / 2)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with
      α (hα : 0 < α) hα1
    have hα_le1 : α ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hα.le] at hα1
      exact hα1.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hα.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hα.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hα hα_le1 (by linarith [hS.p_pos])
  exact (S.projectionGap_unboundedSubspace_isBigO hS hr_pos hr_lt).trans hle

/-- **Orthogonal projection norm convergence (Theorem 3, operator-norm form).**
Under `S.IsAsymptoticCutCell`, for `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`,
`‖(S.unboundedSubspace α r).starProjection - (cutCellSubspace m n).starProjection‖` is `O(α ^ p)`
as `α → 0⁺`. -/
theorem norm_starProjection_unboundedSubspace_sub_isBigO (hS : S.IsAsymptoticCutCell)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    (fun α : ℝ ↦
        ‖(S.unboundedSubspace α r).starProjection -
          (cutCellSubspace m n).starProjection‖) =O[𝓝[>] 0]
      (fun α : ℝ ↦ α ^ p) := by
  simpa only [← Submodule.projectionGap_def] using
    S.projectionGap_unboundedSubspace_isBigO hS hr_pos hr_lt

/-- **Orthogonal projection norm convergence (Theorem 3, `O(α ^ (p / 2))` operator-norm form).**
Under `S.IsAsymptoticCutCell`, for `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`,
`‖(S.unboundedSubspace α r).starProjection - (cutCellSubspace m n).starProjection‖` is
`O(α ^ (p / 2))` as `α → 0⁺`. -/
theorem norm_starProjection_unboundedSubspace_sub_isBigO_half (hS : S.IsAsymptoticCutCell)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    (fun α : ℝ ↦
        ‖(S.unboundedSubspace α r).starProjection -
          (cutCellSubspace m n).starProjection‖) =O[𝓝[>] 0]
      (fun α : ℝ ↦ α ^ (p / 2)) := by
  simpa only [← Submodule.projectionGap_def] using
    S.projectionGap_unboundedSubspace_isBigO_half hS hr_pos hr_lt

end ProjectionGapTheorems

end SingularBlockFamily

end Matrix
