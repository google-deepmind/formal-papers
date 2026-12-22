module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicMollifier
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Rescaled Parabolic Cutoff Localization Helpers

Provides the shared localization and rescaling machinery for boundary linear parabolic Schauder
estimates:
* `exists_parabolic_holder_of_compact_contDiff1`: compact `C¹` functions are parabolically
  `α`-Hölder for every `α ∈ [0, 1]`.
* `contDiffAt_spatial_derivs_of_uncurry`: extracts joint `C¹` regularity of `u, Du, D²u, ∂_t u`
  and Hessian symmetry from `ContDiffAt ℝ 3 (uncurry u)`.
* `holder_cone_of_support`: lifts sup and `α`-Hölder bounds from `Q_{3/4} ∩ K` to
  `K × [-1, 0]`.
* `bdy_derivs_zero_of_halfSpace_zero`: vanishing of `w` on `{y_{n-1} = 0} × [-1, 0]` forces
  vanishing of `∂_t w`, tangential `∂_p w`, and tangential `∂_p∂_q w`.
* `rescaled_cutoff_setup`: constructs the localized rescaled cutoff
  `w y s = φ y * ψ s * u (x_c + R_loc • y) (t₀ + R_loc² * s)` on `K_loc × [-1, 0]` with
  `C³` regularity, global sup/Hölder bounds, support vanishing, inner scaling formulas, and
  exact frozen-coefficient PDE right-hand side.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

variable {n : ℕ}

section RescaledCutoff

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private lemma hasDerivAt_eval_line
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y v w : EuclideanSpace ℝ (Fin n)} (hG : HasFDerivAt G L y) :
    HasDerivAt (fun τ : ℝ ↦ G (y + τ • v) w) (L v w) (0 : ℝ) := by
  have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hG0 : HasFDerivAt G L (y + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hG
  simpa only [Function.comp_def, map_zero, add_zero] using
    (hG0.comp_hasDerivAt (0 : ℝ) hline).clm_apply (hasDerivAt_const (0 : ℝ) w)

/-! ### Section 1: Compact `C¹` Hölder bounds, uncurry derivatives, support lifting, projection -/

/-- Any `C¹` function on a compact subset `S ⊆ ℝⁿ × ℝ` is bounded and parabolically
`α`-Hölder on `S` for every `α ∈ [0, 1]`. -/
lemma exists_parabolic_holder_of_compact_contDiff1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hS : IsCompact S)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → E} (hg : ∀ z ∈ S, ContDiffAt ℝ 1 g z) :
    ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
      (∀ z ∈ S, ‖g z‖ ≤ M) ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S,
        ‖g z₁ - g z₂‖ ≤ H * parabolicDist z₁ z₂ ^ α) := by
  by_cases hSne : S.Nonempty
  · have hcont : ContinuousOn g S := fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt
    obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hcont
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM_bd : ∀ z ∈ S, ‖g z‖ ≤ M := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
    have hloc : ∀ z ∈ S, ∃ r > (0 : ℝ), ∃ L ≥ (0 : ℝ),
        ∀ w₁ ∈ ball z r, ∀ w₂ ∈ ball z r,
          ‖g w₁ - g w₂‖ ≤ L * dist w₁ w₂ := by
      intro z hz
      have hcd_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 g w := (hg z hz).eventually (by simp)
      have hcf : ContinuousAt (fderiv ℝ g) z := (hg z hz).continuousAt_fderiv one_ne_zero
      have hbd_ev : ∀ᶠ w in 𝓝 z, ‖fderiv ℝ g w‖ ≤ ‖fderiv ℝ g z‖ + 1 := by
        have hlt : ∀ᶠ w in 𝓝 z, ‖fderiv ℝ g w‖ < ‖fderiv ℝ g z‖ + 1 :=
          (hcf.norm.eventually (Iio_mem_nhds (lt_add_one _)))
        exact hlt.mono fun _ hw ↦ hw.le
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp (hcd_ev.and hbd_ev)
      refine ⟨r, hr_pos, ‖fderiv ℝ g z‖ + 1, by positivity,
        fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
      have hdiff : ∀ w ∈ ball z r, DifferentiableAt ℝ g w := fun w hw ↦
        (hr_sub w hw).1.differentiableAt one_ne_zero
      have hnorm : ∀ w ∈ ball z r, ‖fderiv ℝ g w‖ ≤ ‖fderiv ℝ g z‖ + 1 :=
        fun w hw ↦ (hr_sub w hw).2
      simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
        hdiff hnorm (convex_ball z r) hw₂ hw₁
    choose r hr_pos L hL_nn hlip using fun z : S ↦ hloc z.val z.property
    have hcov : S ⊆ ⋃ z : S, ball z.val (r z / 2) := fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun z : S ↦ ball z.val (r z / 2))
      (fun _ ↦ isOpen_ball) hcov
    have hFne : F.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hSne
      obtain ⟨z, hzF, _⟩ := mem_iUnion₂.mp (hF hz₀)
      exact ⟨z, hzF⟩
    let r_min : ℝ := min 1 (F.inf' hFne fun z ↦ r z / 2)
    have hrmin_pos : 0 < r_min := by
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro z _; exact half_pos (hr_pos z)
    have hrmin_le1 : r_min ≤ 1 := min_le_left _ _
    let L_max : ℝ := F.sup' hFne L
    have hLmax_nn : 0 ≤ L_max := by
      obtain ⟨z₀, hz₀⟩ := hFne
      exact (hL_nn z₀).trans (Finset.le_sup' L hz₀)
    let H : ℝ := 2 * L_max + 2 * M / r_min ^ α
    have hH_nn : 0 ≤ H := by positivity
    refine ⟨M, H, hM_nn, hH_nn, hM_bd, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    let d := parabolicDist z₁ z₂
    have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
    by_cases hlt : dist z₁ z₂ < r_min
    · obtain ⟨zk, hzkF, hzk⟩ := mem_iUnion₂.mp (hF hz₁)
      have hrk : r_min ≤ r zk / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hzkF)
      have hz₁_in : z₁ ∈ ball zk.val (r zk) :=
        (mem_ball.mp hzk).trans (by linarith [hr_pos zk])
      have hz₂_in : z₂ ∈ ball zk.val (r zk) := by
        rw [mem_ball]
        calc dist z₂ zk.val ≤ dist z₂ z₁ + dist z₁ zk.val := dist_triangle z₂ z₁ zk.val
          _ = dist z₁ z₂ + dist z₁ zk.val := by rw [dist_comm]
          _ < r_min + r zk / 2 := add_lt_add hlt (mem_ball.mp hzk)
          _ ≤ r zk := by linarith
      have hdist_le1 : dist z₁ z₂ ≤ 1 := hlt.le.trans hrmin_le1
      have ht_le1 : |z₁.2 - z₂.2| ≤ 1 := by
        have h := le_max_right (dist z₁.1 z₂.1) (dist z₁.2 z₂.2)
        rw [← Prod.dist_eq, Real.dist_eq] at h
        exact h.trans hdist_le1
      have hdist_le_d : dist z₁ z₂ ≤ d := by
        dsimp only [d]
        rw [Prod.dist_eq, parabolicDist_def, dist_eq_norm, Real.dist_eq]
        refine max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ?_
        have hsq : |z₁.2 - z₂.2| ≤ Real.sqrt |z₁.2 - z₂.2| := by
          have h1 : |z₁.2 - z₂.2| * |z₁.2 - z₂.2| ≤ |z₁.2 - z₂.2| := by
            nlinarith only [abs_nonneg (z₁.2 - z₂.2), ht_le1]
          exact (Real.sqrt_mul_self (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h1)
        linarith [norm_nonneg (z₁.1 - z₂.1)]
      have hd_le2 : d ≤ 2 := by
        dsimp only [d]
        rw [parabolicDist_def]
        have hx : ‖z₁.1 - z₂.1‖ ≤ 1 := by
          have h := le_max_left (dist z₁.1 z₂.1) (dist z₁.2 z₂.2)
          rw [← Prod.dist_eq, dist_eq_norm] at h
          exact h.trans hdist_le1
        have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ 1 :=
          (Real.sqrt_le_sqrt ht_le1).trans (by norm_num)
        linarith
      have hd_pow : d ≤ 2 * d ^ α := by
        by_cases hd0 : d = 0
        · rw [hd0]; positivity
        · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
          have h1 : d ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) :=
            Real.rpow_le_rpow hd_nn hd_le2 (by linarith)
          have h2 : (2 : ℝ) ^ (1 - α) ≤ 2 := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
              (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - α ≤ 1)
          have hmul : d = d ^ (1 - α) * d ^ α := by
            rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
          calc d = d ^ (1 - α) * d ^ α := hmul
            _ ≤ 2 * d ^ α :=
                mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hd_nn α)
      calc ‖g z₁ - g z₂‖ ≤ L zk * dist z₁ z₂ := hlip zk z₁ hz₁_in z₂ hz₂_in
        _ ≤ L_max * d := mul_le_mul (Finset.le_sup' L hzkF) hdist_le_d dist_nonneg hLmax_nn
        _ ≤ L_max * (2 * d ^ α) := mul_le_mul_of_nonneg_left hd_pow hLmax_nn
        _ = 2 * L_max * d ^ α := by ring
        _ ≤ H * d ^ α := mul_le_mul_of_nonneg_right
            (by dsimp only [H]; linarith [show (0 : ℝ) ≤ 2 * M / r_min ^ α by positivity])
            (Real.rpow_nonneg hd_nn α)
    · have hge : r_min ≤ dist z₁ z₂ := le_of_not_gt hlt
      have hrmin_le_d : r_min ≤ d := by
        dsimp only [d]
        rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hge
        rw [parabolicDist_def]
        rcases le_max_iff.mp hge with hx | ht
        · linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
        · have h1 : r_min ≤ Real.sqrt |z₁.2 - z₂.2| := by
            have hsq : r_min * r_min ≤ r_min := by nlinarith only [hrmin_pos, hrmin_le1]
            calc r_min = Real.sqrt (r_min * r_min) := (Real.sqrt_mul_self hrmin_pos.le).symm
              _ ≤ Real.sqrt r_min := Real.sqrt_le_sqrt hsq
              _ ≤ Real.sqrt |z₁.2 - z₂.2| := Real.sqrt_le_sqrt ht
          linarith [norm_nonneg (z₁.1 - z₂.1)]
      have hpow : r_min ^ α ≤ d ^ α := Real.rpow_le_rpow hrmin_pos.le hrmin_le_d hα₀
      calc ‖g z₁ - g z₂‖ ≤ ‖g z₁‖ + ‖g z₂‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM_bd z₁ hz₁) (hM_bd z₂ hz₂)
        _ = 2 * M / r_min ^ α * r_min ^ α := by
            field_simp [(Real.rpow_pos_of_pos hrmin_pos α).ne']; ring
        _ ≤ 2 * M / r_min ^ α * d ^ α := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ H * d ^ α := mul_le_mul_of_nonneg_right
            (by dsimp only [H]; linarith) (Real.rpow_nonneg hd_nn α)
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩

/-- Extracts joint `C¹` regularity of `u`, `Du`, `D²u`, and `∂_t u`, as well as Hessian
symmetry, from `ContDiffAt ℝ 3 (uncurry u) z`. -/
lemma contDiffAt_spatial_derivs_of_uncurry {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ 3 (uncurry u) z) :
    ContDiffAt ℝ 1 (uncurry u) z ∧
    ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun y ↦ u y w.2) w.1) z ∧
    ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ u y w.2)) w.1) z ∧
    ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u w.1) w.2) z ∧
    (∀ v₁ v₂, fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1 v₁ v₂ =
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1 v₂ v₁) := by
  let inlL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have h1 : ContDiffAt ℝ 1 (uncurry u) z := hu.of_le (by norm_num)
  have hfd_cd2 : ContDiffAt ℝ 2 (fderiv ℝ (uncurry u)) z :=
    hu.fderiv_right (m := 2) (by norm_num)
  have hDu_eq_ev : ∀ᶠ w : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 z,
      fderiv ℝ (fun y ↦ u y w.2) w.1 = (fderiv ℝ (uncurry u) w).comp inlL := by
    filter_upwards [hu.eventually (by simp)] with w hw
    have hdiff := hw.differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (fun y ↦ u y w.2) ((fderiv ℝ (uncurry u) w).comp inlL) w.1 := by
      have hpair : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, w.2)) inlL w.1 :=
        (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
      exact hdiff.hasFDerivAt.comp w.1 hpair
    exact hcomp.fderiv
  have hDu_cd2 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun y ↦ u y w.2) w.1) z := by
    have hcompL : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (fderiv ℝ (uncurry u) w).comp inlL) z :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip inlL).contDiff.contDiffAt.comp z hfd_cd2
    exact hcompL.congr_of_eventuallyEq hDu_eq_ev
  have hDu_cd1 : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun y ↦ u y w.2) w.1) z := hDu_cd2.of_le (by norm_num)
  have hD2u_eq_ev : ∀ᶠ w : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 z,
      fderiv ℝ (fderiv ℝ (fun y ↦ u y w.2)) w.1 =
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fderiv ℝ (fun y ↦ u y q.2) q.1) w).comp inlL := by
    filter_upwards [hDu_cd2.eventually (by simp)] with w hw
    have hdiff := hw.differentiableAt (by norm_num)
    have hpair : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, w.2)) inlL w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact (hdiff.hasFDerivAt.comp w.1 hpair).fderiv
  have hD2u_cd1 : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ u y w.2)) w.1) z := by
    have hfd_Du : ContDiffAt ℝ 1 (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (fun y ↦ u y q.2) q.1)) z :=
      hDu_cd2.fderiv_right (m := 1) (by norm_num)
    have hcompL : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fderiv ℝ (fun y ↦ u y q.2) q.1) w).comp inlL) z :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).flip
        inlL).contDiff.contDiffAt.comp z hfd_Du
    exact hcompL.congr_of_eventuallyEq hD2u_eq_ev
  have hdt_eq_ev : ∀ᶠ w : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 z,
      deriv (u w.1) w.2 = fderiv ℝ (uncurry u) w (0, 1) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    have hdiff := hw.differentiableAt (by norm_num)
    have hpair : HasDerivAt (fun t : ℝ ↦ (w.1, t)) (0, (1 : ℝ)) w.2 :=
      (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt w.2 hpair).deriv
  have hdt_cd1 : ContDiffAt ℝ 1
      (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u w.1) w.2) z := by
    have hev : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (uncurry u) w (0, 1)) z :=
      (hfd_cd2.of_le (by norm_num)).clm_apply contDiffAt_const
    exact hev.congr_of_eventuallyEq hdt_eq_ev
  have hsymm : ∀ v₁ v₂, fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1 v₁ v₂ =
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1 v₂ v₁ := by
    have hsp : ContDiffAt ℝ 2 (fun y ↦ u y z.2) z.1 :=
      (contDiffAt_space_of_uncurry hu).of_le (by norm_num)
    exact hsp.isSymmSndFDerivAt (by simp)
  exact ⟨h1, hDu_cd1, hD2u_cd1, hdt_cd1, hsymm⟩

/-- Lifts sup and `α`-Hölder bounds from `(closedBall 0 (3/4) ∩ K) × [-(3/4)², 0]` to all of
`K × [-1, 0]` for functions supported inside `ball 0 (5/8) × (-(5/8)², 0]`. -/
lemma holder_cone_of_support {E : Type*} [NormedAddCommGroup E]
    {K : Set (EuclideanSpace ℝ (Fin n))} {α M H : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E}
    (hsupp : ∀ y ∈ K, ∀ s ∈ Icc (-1 : ℝ) 0,
      (5 / 8 : ℝ) ≤ ‖y‖ ∨ s ≤ -(5 / 8 : ℝ) ^ 2 → g y s = 0)
    (hbd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ K,
      ∀ s ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0, ‖g y s‖ ≤ M)
    (hhold : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ K,
      ∀ s₁ ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ K,
      ∀ s₂ ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ α) :
    (∀ y ∈ K, ∀ s ∈ Icc (-1 : ℝ) 0, ‖g y s‖ ≤ M) ∧
    (∀ y₁ ∈ K, ∀ s₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂ ∈ K, ∀ s₂ ∈ Icc (-1 : ℝ) 0,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤
        (H + 8 * M) * parabolicDist (y₁, s₁) (y₂, s₂) ^ α) := by
  have h18_pow : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) ^ α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1) hα₁
  have hdist_gap : ∀ {y₁ y₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ},
      ‖y₁‖ < 5 / 8 → -(5 / 8 : ℝ) ^ 2 < s₁ →
      (3 / 4 < ‖y₂‖ ∨ s₂ < -(3 / 4 : ℝ) ^ 2) →
      1 / 8 ≤ parabolicDist (y₁, s₁) (y₂, s₂) := by
    intro y₁ y₂ s₁ s₂ hy₁ hs₁ hout
    rw [parabolicDist_def]
    rcases hout with hy₂ | hs₂
    · have h1 : ‖y₂‖ - ‖y₁‖ ≤ ‖y₁ - y₂‖ := by
        have := norm_sub_norm_le y₂ y₁; rwa [norm_sub_rev] at this
      linarith [Real.sqrt_nonneg |s₁ - s₂|]
    · have h1 : (1 / 8 : ℝ) ^ 2 ≤ |s₁ - s₂| := by
        rw [abs_of_nonneg (by linarith)]; norm_num at hs₁ hs₂ ⊢; linarith
      have h2 : (1 / 8 : ℝ) ≤ Real.sqrt |s₁ - s₂| := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
        exact Real.sqrt_le_sqrt h1
      linarith [norm_nonneg (y₁ - y₂)]
  refine ⟨fun y hy s hs ↦ ?_, fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ ?_⟩
  · by_cases hin : ‖y‖ < 5 / 8 ∧ -(5 / 8 : ℝ) ^ 2 < s
    · exact hbd y ⟨mem_closedBall_zero_iff.mpr (by linarith [hin.1]), hy⟩ s
        ⟨by linarith [hin.2], hs.2⟩
    · have h0 : g y s = 0 := hsupp y hy s hs (by
        by_contra h; push Not at h; exact hin h)
      rw [h0, norm_zero]; exact hM
  · by_cases h1 : ‖y₁‖ ≤ 3 / 4 ∧ -(3 / 4 : ℝ) ^ 2 ≤ s₁
    · by_cases h2 : ‖y₂‖ ≤ 3 / 4 ∧ -(3 / 4 : ℝ) ^ 2 ≤ s₂
      · exact (hhold y₁ ⟨mem_closedBall_zero_iff.mpr h1.1, hy₁⟩ s₁ ⟨h1.2, hs₁.2⟩
          y₂ ⟨mem_closedBall_zero_iff.mpr h2.1, hy₂⟩ s₂ ⟨h2.2, hs₂.2⟩).trans
          (mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) α))
      · have hg₂ : g y₂ s₂ = 0 := hsupp y₂ hy₂ s₂ hs₂ (by
          by_contra h; push Not at h; exact h2 ⟨by linarith [h.1], by linarith [h.2]⟩)
        by_cases h1s : ‖y₁‖ < 5 / 8 ∧ -(5 / 8 : ℝ) ^ 2 < s₁
        · have hd := hdist_gap h1s.1 h1s.2 (by
            by_contra h; push Not at h; exact h2 h)
          have hpow : (1 / 8 : ℝ) ≤ parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
            h18_pow.trans (Real.rpow_le_rpow (by norm_num) hd hα₀)
          rw [hg₂, sub_zero]
          calc ‖g y₁ s₁‖
              ≤ M := hbd y₁ ⟨mem_closedBall_zero_iff.mpr h1.1, hy₁⟩
                s₁ ⟨h1.2, hs₁.2⟩
            _ = 8 * M * (1 / 8) := by ring
            _ ≤ 8 * M * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ ≤ (H + 8 * M) * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
        · have hg₁ : g y₁ s₁ = 0 := hsupp y₁ hy₁ s₁ hs₁ (by
            by_contra h; push Not at h; exact h1s h)
          rw [hg₁, hg₂, sub_self, norm_zero]
          exact mul_nonneg (by linarith) (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
    · have hg₁ : g y₁ s₁ = 0 := hsupp y₁ hy₁ s₁ hs₁ (by
        by_contra h; push Not at h; exact h1 ⟨by linarith [h.1], by linarith [h.2]⟩)
      by_cases h2s : ‖y₂‖ < 5 / 8 ∧ -(5 / 8 : ℝ) ^ 2 < s₂
      · have hd := hdist_gap h2s.1 h2s.2 (by
          by_contra h; push Not at h; exact h1 h)
        rw [parabolicDist_comm] at hd
        have hpow : (1 / 8 : ℝ) ≤ parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
          h18_pow.trans (Real.rpow_le_rpow (by norm_num) hd hα₀)
        rw [hg₁, zero_sub, norm_neg]
        calc ‖g y₂ s₂‖
            ≤ M := hbd y₂ ⟨mem_closedBall_zero_iff.mpr (by linarith [h2s.1]), hy₂⟩ s₂
                ⟨by linarith [h2s.2], hs₂.2⟩
          _ = 8 * M * (1 / 8) := by ring
          _ ≤ 8 * M * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ (H + 8 * M) * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
              mul_le_mul_of_nonneg_right (by linarith)
                (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
      · have hg₂ : g y₂ s₂ = 0 := hsupp y₂ hy₂ s₂ hs₂ (by
          by_contra h; push Not at h; exact h2s h)
        rw [hg₁, hg₂, sub_self, norm_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)

/-- Norm of the tangential projection is bounded by the original norm. -/
lemma norm_projTang_le (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projTang hn x‖ ≤ ‖x‖ := by
  have h0 : projTang hn (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
    projTang_eq_self_of_last_zero hn (by simp)
  simpa [h0] using norm_projTang_sub_le hn x 0

/-- Distance to the tangential projection equals the absolute value of the last coordinate. -/
lemma norm_sub_projTang (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - projTang hn x‖ = |x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩| := by
  have hy0 : (x + (-x (lastIdx hn)) • EuclideanSpace.single (lastIdx hn) (1 : ℝ)) (lastIdx hn) =
      0 := by
    simp
  have hproj : projTang hn x =
      x + (-x (lastIdx hn)) • EuclideanSpace.single (lastIdx hn) (1 : ℝ) := by
    rw [← projTang_add_last hn x (-x (lastIdx hn)), projTang_eq_self_of_last_zero hn hy0]
  have heq : x - projTang hn x =
      x (lastIdx hn) • EuclideanSpace.single (lastIdx hn) (1 : ℝ) := by
    rw [hproj, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul, neg_neg]
  rw [heq, norm_smul, Real.norm_eq_abs, norm_euclideanSingle, mul_one]
  congr 1; exact congrArg x (Fin.ext (lastIdx_val hn))

/-! ### Section 2: Localized rescaled setup and frozen-coefficient RHS bounds -/

/-- Product sup and `α`-Hölder estimate for two scalar functions. -/
lemma prod_holder_bound {A B H_A H_B dα a₁ a₂ b₁ b₂ : ℝ}
    (hA : 0 ≤ A) (ha₁ : |a₁| ≤ A) (hb₂ : |b₂| ≤ B)
    (ha_h : |a₁ - a₂| ≤ H_A * dα) (hb_h : |b₁ - b₂| ≤ H_B * dα) :
    |a₁ * b₁ - a₂ * b₂| ≤ (A * H_B + H_A * B) * dα := by
  have h1 : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [h1]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
    _ ≤ A * (H_B * dα) + (H_A * dα) * B :=
        add_le_add (mul_le_mul ha₁ hb_h (abs_nonneg _) hA)
          (mul_le_mul ha_h hb₂ (abs_nonneg _) (le_trans (abs_nonneg _) ha_h))
    _ = (A * H_B + H_A * B) * dα := by ring

/-- Fixed spatial cutoff `spatialCutoff (1/2) (3/4)` and its first two derivatives vanish
whenever `5/8 ≤ ‖y‖`. -/
lemma spatialCutoff_derivs_zero_of_ge {y : EuclideanSpace ℝ (Fin n)}
    (hy : (5 / 8 : ℝ) ≤ ‖y‖) :
    spatialCutoff (1 / 2) (3 / 4) y = 0 ∧
    fderiv ℝ (spatialCutoff (1 / 2) (3 / 4)) y = 0 ∧
    fderiv ℝ (fderiv ℝ (spatialCutoff (1 / 2) (3 / 4))) y = 0 := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := spatialCutoff (1 / 2) (3 / 4)
  have hφ0 : ∀ z : EuclideanSpace ℝ (Fin n), 5 / 8 < ‖z‖ →
      φ z = 0 ∧ fderiv ℝ φ z = 0 ∧ fderiv ℝ (fderiv ℝ φ) z = 0 := fun z hz ↦ by
    have hopen : IsOpen ({q : EuclideanSpace ℝ (Fin n) | (5 / 8 : ℝ) < ‖q‖}) :=
      isOpen_lt continuous_const continuous_norm
    have hev : φ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun q hq ↦
        spatialCutoff_eq_zero (by norm_num) (by norm_num) (by norm_num at hq ⊢; linarith)
    have hfd_ev : fderiv ℝ φ =ᶠ[𝓝 z]
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      filter_upwards [hev.eventuallyEq_nhds] with q hq
      rw [hq.fderiv_eq, fderiv_const_apply]
    have hfd2_ev : fderiv ℝ (fderiv ℝ φ) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hfd_ev.eventuallyEq_nhds] with q hq
      rw [hq.fderiv_eq, fderiv_const_apply]
    exact ⟨hev.eq_of_nhds, hfd_ev.eq_of_nhds, hfd2_ev.eq_of_nhds⟩
  have hseq : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) • y) atTop (𝓝 y) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero, one_smul] using h1.smul_const y
  have hgt : ∀ k : ℕ, 5 / 8 < ‖(1 + 1 / ((k : ℝ) + 1)) • y‖ := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hc3 : ContDiff ℝ 3 φ := (contDiff_spatialCutoff _ _).of_le (by simp)
  have hc0 : Continuous φ := hc3.continuous
  have hc1 : Continuous (fderiv ℝ φ) := (hc3.fderiv_right (m := 2) (by decide)).continuous
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    ((hc3.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)).continuous
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_nhds_unique ((hc0.tendsto y).comp hseq)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hφ0 _ (hgt k)).1.symm)
  · exact tendsto_nhds_unique ((hc1.tendsto y).comp hseq)
      ((tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))).congr
        fun k ↦ (hφ0 _ (hgt k)).2.1.symm)
  · exact tendsto_nhds_unique ((hc2.tendsto y).comp hseq)
      ((tendsto_const_nhds
          (x := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))).congr
        fun k ↦ (hφ0 _ (hgt k)).2.2.symm)

/-- Fixed temporal cutoff `timeCutoff (1/2) (3/4)` and its first derivative vanish whenever
`s ≤ -(5/8)²`. -/
lemma timeCutoff_deriv_zero_of_le {s : ℝ} (hs : s ≤ -(5 / 8 : ℝ) ^ 2) :
    timeCutoff (1 / 2) (3 / 4) s = 0 ∧ deriv (timeCutoff (1 / 2) (3 / 4)) s = 0 := by
  let ψ : ℝ → ℝ := timeCutoff (1 / 2) (3 / 4)
  have hψ0 : ∀ τ : ℝ, τ < -(5 / 8 : ℝ) ^ 2 →
      ψ τ = 0 ∧ deriv ψ τ = 0 := fun τ hτ ↦ by
    have hev : ψ =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hτ) fun q hq ↦
        timeCutoff_eq_zero (by norm_num) (by norm_num) (by norm_num at hq ⊢; linarith)
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
  have hseq : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ) + 1)) atTop (𝓝 s) := by
    have h1 : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using h1
  have hlt : ∀ k : ℕ, s - 1 / ((k : ℝ) + 1) < -(5 / 8 : ℝ) ^ 2 := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hc2 : ContDiff ℝ 2 ψ := (contDiff_timeCutoff _ _).of_le (by simp)
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique ((hc2.continuous.tendsto s).comp hseq)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hψ0 _ (hlt k)).1.symm)
  · exact tendsto_nhds_unique (((hc2.deriv' (n := 1)).continuous.tendsto s).comp hseq)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hψ0 _ (hlt k)).2.symm)

/-- Vanishing of a `C³` function `w` on `{y_{n-1} = 0} × [-1, 0]` forces vanishing of `∂_t w`,
tangential first derivatives `∂_p w`, and tangential second derivatives `∂_p∂_q w`
(`p, q ≠ n - 1`). -/
lemma bdy_derivs_zero_of_halfSpace_zero (hn : 0 < n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cd : ∀ y ∈ {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      ∀ s ∈ Icc (-1 : ℝ) 0, ContDiffAt ℝ 3 (uncurry w) (y, s))
    (hw_bdy : ∀ y ∈ {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → ∀ s ∈ Icc (-1 : ℝ) 0, w y s = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy_last : y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    w y s = 0 ∧ deriv (w y) s = 0 ∧
    (∀ p, p ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
      fderiv ℝ (fun z ↦ w z s) y (EuclideanSpace.single p 1) = 0) ∧
    (∀ p q, p ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
      q ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
      fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) y (EuclideanSpace.single p 1)
        (EuclideanSpace.single q 1) = 0) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hw0 : w y s = 0 := hw_bdy y hy_last.ge hy_last s hs
  have hdt0 : deriv (w y) s = 0 := by
    have hdiff : DifferentiableAt ℝ (w y) s :=
      (contDiffAt_time_of_uncurry (hw_cd y hy_last.ge s hs)).differentiableAt (by decide)
    have hud : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 0) s :=
      uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs
    have hdw : HasDerivWithinAt (w y) 0 (Icc (-1 : ℝ) 0) s :=
      (hasDerivWithinAt_const s (Icc (-1 : ℝ) 0) (0 : ℝ)).congr
        (fun τ hτ ↦ hw_bdy y hy_last.ge hy_last τ hτ) hw0
    exact hud.eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hdw
  have hDw0 : ∀ z : EuclideanSpace ℝ (Fin n), z i_last = 0 →
      ∀ p, p ≠ i_last → fderiv ℝ (fun q ↦ w q s) z (EuclideanSpace.single p 1) = 0 := by
    intro z hz_last p hp
    have hdiff := (contDiffAt_space_of_uncurry (hw_cd z hz_last.ge s hs)).differentiableAt
      (by decide)
    have hline : HasDerivAt (fun τ : ℝ ↦ z + τ • EuclideanSpace.single p (1 : ℝ))
        (EuclideanSpace.single p 1) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ))).const_add z
    have hfd0 : HasFDerivAt (fun q ↦ w q s) (fderiv ℝ (fun q ↦ w q s) z)
        (z + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ)) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hline
    have hfun : (fun τ : ℝ ↦ w (z + τ • EuclideanSpace.single p (1 : ℝ)) s) =
        fun _ ↦ 0 := by
      funext τ
      have hlast : (z + τ • EuclideanSpace.single p (1 : ℝ)) i_last = 0 := by
        simp [hz_last, Ne.symm hp]
      exact hw_bdy _ hlast.ge hlast s hs
    have h0 : deriv (fun τ : ℝ ↦
        w (z + τ • EuclideanSpace.single p (1 : ℝ)) s) 0 = 0 := by
      rw [hfun, deriv_const]
    simpa [Function.comp_def] using hcomp.deriv.symm.trans h0
  have hD20 : ∀ p q, p ≠ i_last → q ≠ i_last →
      fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) y (EuclideanSpace.single p 1)
        (EuclideanSpace.single q 1) = 0 := by
    intro p q hp hq
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ w z s)) y :=
      ((contDiffAt_space_of_uncurry (hw_cd y hy_last.ge s hs)).fderiv_right (m := 2)
        (by decide)).differentiableAt (by decide)
    have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • EuclideanSpace.single p (1 : ℝ))
        (EuclideanSpace.single p 1) (0 : ℝ) := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ))).const_add y
    have hfd2 : HasFDerivAt (fderiv ℝ (fun q' ↦ w q' s))
        (fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) y)
        (y + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hdiff2.hasFDerivAt
    have hcomp : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ (fun z ↦ w z s)
        (y + τ • EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q 1))
        (fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) y (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1)) (0 : ℝ) := by
      simpa only [Function.comp_def, map_zero, add_zero] using
        (hfd2.comp_hasDerivAt (0 : ℝ) hline).clm_apply
          (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single q (1 : ℝ)))
    have hfun : (fun τ : ℝ ↦ fderiv ℝ (fun z ↦ w z s)
        (y + τ • EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q 1)) =
        fun _ ↦ 0 := by
      funext τ
      have hlast : (y + τ • EuclideanSpace.single p (1 : ℝ)) i_last = 0 := by
        have hyi : y i_last = 0 := hy_last
        simp [hyi, Ne.symm hp]
      exact hDw0 _ hlast q hq
    have h0 : deriv (fun τ : ℝ ↦ fderiv ℝ (fun z ↦ w z s)
        (y + τ • EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q 1)) 0 = 0 := by
      rw [hfun, deriv_const]
    exact hcomp.deriv.symm.trans h0
  exact ⟨hw0, hdt0, hDw0 y hy_last, hD20⟩

private def rescaledCutoff (x_c : EuclideanSpace ℝ (Fin n)) (t₀ R_loc : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  if ‖y‖ < 3 / 4 ∧ -(3 / 4 : ℝ) ^ 2 < s then
    spatialCutoff (1 / 2) (3 / 4) y * timeCutoff (1 / 2) (3 / 4) s *
      u (x_c + R_loc • y) (t₀ + R_loc ^ 2 * s)
  else 0

private lemma rescaled_cutoff_inner {x_c : EuclideanSpace ℝ (Fin n)} {t₀ R_loc : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hy12 : ‖y‖ < 1 / 2)
    (hs12 : -(1 / 2 : ℝ) ^ 2 < s)
    (hcd_u : ContDiffAt ℝ 3 (uncurry u) (x_c + R_loc • y, t₀ + R_loc ^ 2 * s)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ rescaledCutoff x_c t₀ R_loc u z s)) y =
      (R_loc ^ 2) • fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * s)))
        (x_c + R_loc • y) ∧
    deriv (rescaledCutoff x_c t₀ R_loc u y) s =
      R_loc ^ 2 * deriv (u (x_c + R_loc • y)) (t₀ + R_loc ^ 2 * s) := by
  let w := rescaledCutoff x_c t₀ R_loc u
  have hsp_ev : (fun z ↦ w z s) =ᶠ[𝓝 y]
      fun z ↦ u (x_c + R_loc • z) (t₀ + R_loc ^ 2 * s) := by
    have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1 / 2}) :=
      isOpen_lt continuous_norm continuous_const
    refine Filter.eventually_of_mem (hopen.mem_nhds hy12) fun z hz ↦ ?_
    have hlt34 : ‖z‖ < 3 / 4 := by linarith [show ‖z‖ < 1 / 2 from hz]
    have hlt_s : -(3 / 4 : ℝ) ^ 2 < s := by norm_num at hs12 ⊢; linarith
    dsimp only [w, rescaledCutoff]
    simp only [hlt34, hlt_s, and_self, ↓reduceIte]
    rw [spatialCutoff_eq_one (by norm_num) (by norm_num)
        (show ‖z‖ ≤ 1 / 2 from le_of_lt hz),
      timeCutoff_eq_one (by norm_num) (by norm_num) hs12.le, one_mul, one_mul]
  have hDu_ev : (fun z ↦ fderiv ℝ (fun q ↦ w q s) z) =ᶠ[𝓝 y]
      fun z ↦ R_loc • fderiv ℝ (fun q ↦ u q (t₀ + R_loc ^ 2 * s))
        (x_c + R_loc • z) := by
    have hsp_u_ev : ∀ᶠ z in 𝓝 y,
        DifferentiableAt ℝ (fun q ↦ u q (t₀ + R_loc ^ 2 * s)) (x_c + R_loc • z) := by
      have hcd := (contDiffAt_space_of_uncurry hcd_u).eventually (by simp)
      have hcont : ContinuousAt (fun z ↦ x_c + R_loc • z) y :=
        continuousAt_const.add (continuousAt_id.const_smul R_loc)
      exact (hcont.eventually hcd).mono fun z hz ↦ hz.differentiableAt (by decide)
    filter_upwards [hsp_ev.eventuallyEq_nhds, hsp_u_ev] with z hz hdz
    have haff : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ x_c + R_loc • q)
        (R_loc • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z := by
      simpa using ((hasFDerivAt_id z).const_smul R_loc).const_add x_c
    have hcomp : HasFDerivAt (fun q ↦ u (x_c + R_loc • q) (t₀ + R_loc ^ 2 * s))
        ((fderiv ℝ (fun q ↦ u q (t₀ + R_loc ^ 2 * s)) (x_c + R_loc • z)).comp
          (R_loc • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z := by
      simpa only [Function.comp_def] using hdz.hasFDerivAt.comp z haff
    rw [hz.fderiv_eq, hcomp.fderiv]
    ext v; simp
  have hD2_eq : fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) y =
      (R_loc ^ 2) • fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * s)))
        (x_c + R_loc • y) := by
    have hdz2 : DifferentiableAt ℝ (fderiv ℝ (fun q ↦ u q (t₀ + R_loc ^ 2 * s)))
        (x_c + R_loc • y) :=
      ((contDiffAt_space_of_uncurry hcd_u).fderiv_right (m := 2)
        (by decide)).differentiableAt (by decide)
    have haff : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ x_c + R_loc • q)
        (R_loc • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
      simpa using ((hasFDerivAt_id y).const_smul R_loc).const_add x_c
    have hcomp : HasFDerivAt
        (fun q ↦ R_loc • fderiv ℝ (fun p ↦ u p (t₀ + R_loc ^ 2 * s)) (x_c + R_loc • q))
        (R_loc • ((fderiv ℝ (fderiv ℝ (fun p ↦ u p (t₀ + R_loc ^ 2 * s)))
            (x_c + R_loc • y)).comp
          (R_loc • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
      (HasFDerivAt.comp y hdz2.hasFDerivAt haff).const_smul R_loc
    rw [hDu_ev.fderiv_eq, hcomp.fderiv]
    ext v₁ v₂
    simp [sq, mul_assoc]
  have htm_ev : w y =ᶠ[𝓝 s] fun τ ↦ u (x_c + R_loc • y) (t₀ + R_loc ^ 2 * τ) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hs12) fun τ hτ ↦ ?_
    have hlt34 : ‖y‖ < 3 / 4 := by linarith
    have hlt_τ : -(3 / 4 : ℝ) ^ 2 < τ := by norm_num at hτ ⊢; linarith
    dsimp only [w, rescaledCutoff]
    simp only [hlt34, hlt_τ, and_self, ↓reduceIte]
    rw [spatialCutoff_eq_one (by norm_num) (by norm_num) hy12.le,
      timeCutoff_eq_one (by norm_num) (by norm_num)
        (show -(1 / 2 : ℝ) ^ 2 ≤ τ from le_of_lt hτ),
      one_mul, one_mul]
  have hdt_eq : deriv (w y) s =
      R_loc ^ 2 * deriv (u (x_c + R_loc • y)) (t₀ + R_loc ^ 2 * s) := by
    have hdtu : DifferentiableAt ℝ (u (x_c + R_loc • y)) (t₀ + R_loc ^ 2 * s) :=
      (contDiffAt_time_of_uncurry hcd_u).differentiableAt (by decide)
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₀ + R_loc ^ 2 * τ) (R_loc ^ 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (R_loc ^ 2)).const_add t₀
    have hcomp : HasDerivAt (fun τ ↦ u (x_c + R_loc • y) (t₀ + R_loc ^ 2 * τ))
        (deriv (u (x_c + R_loc • y)) (t₀ + R_loc ^ 2 * s) * R_loc ^ 2) s :=
      hdtu.hasDerivAt.comp s hlin
    rw [htm_ev.deriv_eq, hcomp.deriv, mul_comm]
  exact ⟨hD2_eq, hdt_eq⟩

private lemma rescaled_cutoff_dt {x_c : EuclideanSpace ℝ (Fin n)} {t₀ R_loc : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hlt34 : ‖y‖ < 3 / 4) (hlt_s : -(3 / 4 : ℝ) ^ 2 < s)
    (hcd_u : ContDiffAt ℝ 3 (uncurry u) (x_c + R_loc • y, t₀ + R_loc ^ 2 * s)) :
    deriv (rescaledCutoff x_c t₀ R_loc u y) s =
      R_loc ^ 2 * spatialCutoff (1 / 2) (3 / 4) y * timeCutoff (1 / 2) (3 / 4) s *
        deriv (u (x_c + R_loc • y)) (t₀ + R_loc ^ 2 * s) +
      spatialCutoff (1 / 2) (3 / 4) y * deriv (timeCutoff (1 / 2) (3 / 4)) s *
        u (x_c + R_loc • y) (t₀ + R_loc ^ 2 * s) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := spatialCutoff (1 / 2) (3 / 4)
  let ψ : ℝ → ℝ := timeCutoff (1 / 2) (3 / 4)
  let x := x_c + R_loc • y
  let t := t₀ + R_loc ^ 2 * s
  have htm_ev : rescaledCutoff x_c t₀ R_loc u y =ᶠ[𝓝 s]
      fun τ ↦ φ y * (ψ τ * u x (t₀ + R_loc ^ 2 * τ)) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hlt_s) fun τ hτ ↦ ?_
    dsimp only [rescaledCutoff, φ, ψ, x]
    simp only [hlt34, show -(3 / 4 : ℝ) ^ 2 < τ from hτ, and_self, ↓reduceIte]
    ring
  have hψd : HasDerivAt ψ (deriv ψ s) s :=
    ((contDiff_timeCutoff _ _).differentiable (by simp) s).hasDerivAt
  have hud : HasDerivAt (fun τ ↦ u x (t₀ + R_loc ^ 2 * τ))
      (deriv (u x) t * R_loc ^ 2) s := by
    have h1 : HasDerivAt (u x) (deriv (u x) t) t :=
      ((contDiffAt_time_of_uncurry hcd_u).differentiableAt (by decide)).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ t₀ + R_loc ^ 2 * τ) (R_loc ^ 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (R_loc ^ 2)).const_add t₀
    exact h1.comp s h2
  have hprod : HasDerivAt (fun τ ↦ φ y * (ψ τ * u x (t₀ + R_loc ^ 2 * τ)))
      (φ y * (deriv ψ s * u x t + ψ s * (deriv (u x) t * R_loc ^ 2))) s :=
    (hψd.mul hud).const_mul (φ y)
  rw [htm_ev.deriv_eq, hprod.deriv]; ring

private lemma rescaled_cutoff_D2 {x_c : EuclideanSpace ℝ (Fin n)} {t₀ R_loc : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hlt34 : ‖y‖ < 3 / 4) (hlt_s : -(3 / 4 : ℝ) ^ 2 < s)
    (hcd_u : ContDiffAt ℝ 3 (uncurry u) (x_c + R_loc • y, t₀ + R_loc ^ 2 * s))
    (hD2w_fd : HasFDerivAt
      (fun z ↦ fderiv ℝ (fun q ↦ rescaledCutoff x_c t₀ R_loc u q s) z)
      (fderiv ℝ (fderiv ℝ (fun q ↦ rescaledCutoff x_c t₀ R_loc u q s)) y) y)
    (i j : Fin n) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := spatialCutoff (1 / 2) (3 / 4)
    let ψ : ℝ → ℝ := timeCutoff (1 / 2) (3 / 4)
    let x := x_c + R_loc • y
    let t := t₀ + R_loc ^ 2 * s
    fderiv ℝ (fderiv ℝ (fun z ↦ rescaledCutoff x_c t₀ R_loc u z s)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      R_loc ^ 2 * φ y * ψ s *
        fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
        fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
      R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
        fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
      fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        ψ s * u x t := by
  intro φ ψ x t
  let w := rescaledCutoff x_c t₀ R_loc u
  let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun z ↦ fderiv ℝ (fun q ↦ w q s) z
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hsp_ev : (fun z ↦ w z s) =ᶠ[𝓝 y]
      fun z ↦ ψ s * (φ z * u (x_c + R_loc • z) t) := by
    have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 3 / 4}) :=
      isOpen_lt continuous_norm continuous_const
    refine Filter.eventually_of_mem (hopen.mem_nhds hlt34) fun z hz ↦ ?_
    dsimp only [w, rescaledCutoff, φ, ψ, t]
    simp only [show ‖z‖ < 3 / 4 from hz, hlt_s, and_self, ↓reduceIte]
    ring
  have hsp_u_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 3 (fun q ↦ u q t) (x_c + R_loc • z) := by
    have hcont : ContinuousAt (fun z ↦ x_c + R_loc • z) y :=
      continuousAt_const.add (continuousAt_id.const_smul R_loc)
    exact hcont.eventually ((contDiffAt_space_of_uncurry hcd_u).eventually (by simp))
  have hDu_ev : (fun z ↦ Dw z ej) =ᶠ[𝓝 y]
      fun z ↦ ψ s * (fderiv ℝ φ z ej * u (x_c + R_loc • z) t +
        φ z * (R_loc * fderiv ℝ (fun q ↦ u q t) (x_c + R_loc • z) ej)) := by
    filter_upwards [hsp_ev.eventuallyEq_nhds, hsp_u_ev] with z hz hcdz
    have hφd : HasFDerivAt φ (fderiv ℝ φ z) z :=
      ((contDiff_spatialCutoff _ _).differentiable (by simp) z).hasFDerivAt
    have haff : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ x_c + R_loc • q)
        (R_loc • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z := by
      simpa using ((hasFDerivAt_id z).const_smul R_loc).const_add x_c
    have hud := (hcdz.differentiableAt (by decide)).hasFDerivAt.comp z haff
    have hprod : HasFDerivAt (fun q ↦ ψ s * (φ q * u (x_c + R_loc • q) t))
        (ψ s • (φ z • ((fderiv ℝ (fun q ↦ u q t) (x_c + R_loc • z)).comp
          (R_loc • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) +
          u (x_c + R_loc • z) t • fderiv ℝ φ z)) z := by
      simpa only [Function.comp_def, Pi.mul_apply] using (hφd.mul hud).const_mul (ψ s)
    dsimp only [Dw]; rw [hz.fderiv_eq, hprod.fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
    ring
  have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • ei) ei (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add y
  have hD2_lhs : HasDerivAt (fun τ : ℝ ↦ Dw (y + τ • ei) ej)
      (fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) y ei ej) (0 : ℝ) :=
    hasDerivAt_eval_line hD2w_fd
  have hφ_d : HasDerivAt (fun τ : ℝ ↦ φ (y + τ • ei)) (fderiv ℝ φ y ei) (0 : ℝ) := by
    have hfd0 : HasFDerivAt φ (fderiv ℝ φ y) (y + (0 : ℝ) • ei) := by
      simpa only [zero_smul, add_zero] using
        ((contDiff_spatialCutoff _ _).differentiable (by simp) y).hasFDerivAt
    simpa only [Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) hline
  have hDφ_d : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ φ (y + τ • ei) ej)
      (fderiv ℝ (fderiv ℝ φ) y ei ej) (0 : ℝ) :=
    hasDerivAt_eval_line ((((contDiff_spatialCutoff (n := n) _ _).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right
      (m := 1) (by decide)).differentiable one_ne_zero y).hasFDerivAt
  have hline_x : HasDerivAt (fun τ : ℝ ↦ x_c + R_loc • (y + τ • ei))
      (R_loc • ei) (0 : ℝ) := by
    simpa using (hline.const_smul R_loc).const_add x_c
  have hu_d : HasDerivAt (fun τ : ℝ ↦ u (x_c + R_loc • (y + τ • ei)) t)
      (R_loc * fderiv ℝ (fun q ↦ u q t) x ei) (0 : ℝ) := by
    have h1 : HasFDerivAt (fun q ↦ u q t) (fderiv ℝ (fun q ↦ u q t) x)
        (x_c + R_loc • (y + (0 : ℝ) • ei)) := by
      simpa only [zero_smul, add_zero] using
        ((contDiffAt_space_of_uncurry hcd_u).differentiableAt (by decide)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hline_x
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using h2
  have hDu_d : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ (fun q ↦ u q t)
      (x_c + R_loc • (y + τ • ei)) ej)
      (R_loc * fderiv ℝ (fderiv ℝ (fun q ↦ u q t)) x ei ej) (0 : ℝ) := by
    have h1 : HasFDerivAt (fderiv ℝ (fun q ↦ u q t))
        (fderiv ℝ (fderiv ℝ (fun q ↦ u q t)) x) x :=
      (((contDiffAt_space_of_uncurry hcd_u).fderiv_right (m := 2)
        (by decide)).differentiableAt (by decide)).hasFDerivAt
    have h2 := hasDerivAt_eval_line (v := R_loc • ei) (w := ej) h1
    have hfun : (fun τ : ℝ ↦ fderiv ℝ (fun q ↦ u q t) (x + τ • (R_loc • ei)) ej) =
        fun τ : ℝ ↦ fderiv ℝ (fun q ↦ u q t) (x_c + R_loc • (y + τ • ei)) ej := by
      funext τ; congr 2; dsimp only [x]; rw [smul_add, add_assoc, smul_comm]
    rw [hfun, map_smul, smul_apply, smul_eq_mul] at h2
    exact h2
  have hrhs_d : HasDerivAt
      (fun τ : ℝ ↦ ψ s * (fderiv ℝ φ (y + τ • ei) ej *
        u (x_c + R_loc • (y + τ • ei)) t +
        φ (y + τ • ei) *
        (R_loc * fderiv ℝ (fun q ↦ u q t) (x_c + R_loc • (y + τ • ei)) ej)))
      (ψ s * ((fderiv ℝ (fderiv ℝ φ) y ei ej * u x t +
        fderiv ℝ φ y ej * (R_loc * fderiv ℝ (fun q ↦ u q t) x ei)) +
        (fderiv ℝ φ y ei * (R_loc * fderiv ℝ (fun q ↦ u q t) x ej) +
        φ y * (R_loc *
          (R_loc * fderiv ℝ (fderiv ℝ (fun q ↦ u q t)) x ei ej))))) (0 : ℝ) := by
    simpa only [zero_smul, add_zero, Pi.add_apply, Pi.mul_apply] using
      ((hDφ_d.mul hu_d).add (hφ_d.mul (hDu_d.const_mul R_loc))).const_mul (ψ s)
  have hcomp_ev : (fun τ : ℝ ↦ Dw (y + τ • ei) ej) =ᶠ[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ ψ s * (fderiv ℝ φ (y + τ • ei) ej *
        u (x_c + R_loc • (y + τ • ei)) t +
        φ (y + τ • ei) *
        (R_loc * fderiv ℝ (fun q ↦ u q t) (x_c + R_loc • (y + τ • ei)) ej)) := by
    have hDu_ev0 : ∀ᶠ z in 𝓝 (y + (0 : ℝ) • ei),
        Dw z ej = ψ s * (fderiv ℝ φ z ej * u (x_c + R_loc • z) t +
          φ z * (R_loc * fderiv ℝ (fun q ↦ u q t) (x_c + R_loc • z) ej)) := by
      rw [zero_smul, add_zero]
      exact hDu_ev.mono fun _ h ↦ h
    exact hline.continuousAt.eventually hDu_ev0
  have heq := hD2_lhs.deriv.symm.trans (hcomp_ev.deriv_eq.trans hrhs_d.deriv)
  rw [heq]; ring

/-- Constructs the localized rescaled cutoff function
`w y s = φ y * ψ s * u (x_c + R_loc • y) (t₀ + R_loc² * s)` on `K_loc × [-1, 0]`, giving
its `C³` regularity, global sup/Hölder bounds, support vanishing, `ball 0 (1/2)` scaling formulas,
and exact frozen-coefficient PDE right-hand side on `Q_{3/4} ∩ K_loc`. -/
lemma rescaled_cutoff_setup (hn : 0 < n) {α : ℝ≥0} (hα1 : α < 1)
    {K_loc : Set (EuclideanSpace ℝ (Fin n))} (hK_closed : IsClosed K_loc)
    {x_c : EuclideanSpace ℝ (Fin n)} {t₀ R_loc : ℝ}
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hmap_34 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ K_loc,
      ∀ s ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        (x_c + R_loc • y, t₀ + R_loc ^ 2 * s) ∈
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
            {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0)
    (hu_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    (hpde : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        deriv (u x) t -
          ((∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
           (∑ i, b i x t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) +
           c x t * u x t) = f x t) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := spatialCutoff (1 / 2) (3 / 4)
    let ψ : ℝ → ℝ := timeCutoff (1 / 2) (3 / 4)
    let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      if ‖y‖ < 3 / 4 ∧ -(3 / 4 : ℝ) ^ 2 < s then
        φ y * ψ s * u (x_c + R_loc • y) (t₀ + R_loc ^ 2 * s)
      else 0
    let Dw : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun y s ↦ fderiv ℝ (fun z ↦ w z s) y
    let D2w : EuclideanSpace ℝ (Fin n) → ℝ →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun y s ↦ fderiv ℝ (fderiv ℝ (fun z ↦ w z s)) y
    let dtw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ deriv (w y) s
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a i j x_c t₀
    let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      dtw y s -
        ∑ i, ∑ j, A i j * D2w y s (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    (∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0, ContDiffAt ℝ 3 (uncurry w) (y, s)) ∧
    (∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
      HasFDerivAt (fun z ↦ w z s) (Dw y s) y ∧
      HasFDerivAt (fun z ↦ Dw z s) (D2w y s) y ∧
      HasDerivWithinAt (w y) (dtw y s) (Icc (-1) 0) s ∧
      (∀ v₁ v₂, D2w y s v₁ v₂ = D2w y s v₂ v₁)) ∧
    (∃ Mw Hw : ℝ, 0 ≤ Hw ∧
      (∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
        |w y s| ≤ Mw ∧ ‖Dw y s‖ ≤ Mw ∧ ‖D2w y s‖ ≤ Mw ∧ |dtw y s| ≤ Mw) ∧
      (∀ y₁ ∈ K_loc, ∀ s₁ ∈ Icc (-1 : ℝ) 0,
        ∀ y₂ ∈ K_loc, ∀ s₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)
        |w y₁ s₁ - w y₂ s₂| ≤ Hw * dα ∧
        ‖Dw y₁ s₁ - Dw y₂ s₂‖ ≤ Hw * dα ∧
        ‖D2w y₁ s₁ - D2w y₂ s₂‖ ≤ Hw * dα ∧
        |dtw y₁ s₁ - dtw y₂ s₂| ≤ Hw * dα)) ∧
    (∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
      (5 / 8 : ℝ) ≤ ‖y‖ ∨ s ≤ -(5 / 8 : ℝ) ^ 2 →
      w y s = 0 ∧ Dw y s = 0 ∧ D2w y s = 0 ∧ dtw y s = 0 ∧ F y s = 0) ∧
    (∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0, ‖y‖ < 1 / 2 → -(1 / 2 : ℝ) ^ 2 < s →
      D2w y s = (R_loc ^ 2) • fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * s)))
        (x_c + R_loc • y) ∧
      dtw y s = R_loc ^ 2 * deriv (u (x_c + R_loc • y)) (t₀ + R_loc ^ 2 * s)) ∧
    (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ K_loc,
      ∀ s ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        let x := x_c + R_loc • y
        let t := t₀ + R_loc ^ 2 * s
        F y s =
          R_loc ^ 2 * φ y * ψ s *
            (∑ i, ∑ j, (a i j x t - a i j x_c t₀) *
              fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          R_loc ^ 2 * φ y * ψ s *
            ((∑ i, b i x t * fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1)) +
              c x t * u x t + f x t) +
          φ y * deriv ψ s * u x t -
          ∑ i, ∑ j, A i j *
            (R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
             R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
             fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ψ s * u x t)) := by
  intro φ ψ w Dw D2w dtw A F
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  -- Step 1: `w` vanishes on a neighborhood of `{5/8 < ‖y‖ ∨ s < -(5/8)²}`, and equals
  -- `φ * ψ * (u ∘ resc)` on the open set `{‖y‖ < 3/4 ∧ -(3/4)² < s}`.
  have hw_ev_out : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      (5 / 8 : ℝ) < ‖q.1‖ ∨ q.2 < -(5 / 8 : ℝ) ^ 2 →
      uncurry w =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := fun q hq ↦ by
    have hopen : IsOpen ({p : EuclideanSpace ℝ (Fin n) × ℝ |
        (5 / 8 : ℝ) < ‖p.1‖ ∨ p.2 < -(5 / 8 : ℝ) ^ 2}) :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).union
        (isOpen_lt continuous_snd continuous_const)
    refine Filter.eventually_of_mem (hopen.mem_nhds hq) fun p hp ↦ ?_
    dsimp only [uncurry, w]
    split_ifs
    · rcases hp with hx | hs
      · dsimp only [φ]; rw [(spatialCutoff_derivs_zero_of_ge hx.le).1, zero_mul, zero_mul]
      · dsimp only [ψ]; rw [(timeCutoff_deriv_zero_of_le hs.le).1, mul_zero, zero_mul]
    · rfl
  let resc : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q ↦ (x_c + R_loc • q.1, t₀ + R_loc ^ 2 * q.2)
  have hresc_cd : ContDiff ℝ ∞ resc :=
    (contDiff_const.add (contDiff_fst.const_smul R_loc)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hw_ev_in : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      ‖q.1‖ < 3 / 4 → -(3 / 4 : ℝ) ^ 2 < q.2 →
      uncurry w =ᶠ[𝓝 q] fun p ↦ φ p.1 * ψ p.2 * uncurry u (resc p) := fun q hq1 hq2 ↦ by
    have hopen : IsOpen ({p : EuclideanSpace ℝ (Fin n) × ℝ |
        ‖p.1‖ < 3 / 4 ∧ -(3 / 4 : ℝ) ^ 2 < p.2}) :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)
    refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hq1, hq2⟩) fun p hp ↦ ?_
    dsimp only [uncurry, w, resc]
    simp only [hp.1, hp.2, and_self, ↓reduceIte]
  have hw_cd : ∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (uncurry w) (y, s) := by
    intro y hy s hs
    by_cases hin : ‖y‖ < 3 / 4 ∧ -(3 / 4 : ℝ) ^ 2 < s
    · have hmem := hmap_34 y ⟨mem_closedBall_zero_iff.mpr hin.1.le, hy⟩ s ⟨hin.2.le, hs.2⟩
      have hcd_u : ContDiffAt ℝ 3 (fun p ↦ uncurry u (resc p)) (y, s) :=
        (hu_cd _ hmem).comp (y, s) (hresc_cd.contDiffAt.of_le (by simp))
      have hcd_φ : ContDiffAt ℝ 3
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ p.1) (y, s) :=
        ((contDiff_spatialCutoff _ _).contDiffAt.of_le (by simp)).comp (y, s)
          contDiffAt_fst
      have hcd_ψ : ContDiffAt ℝ 3
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ψ p.2) (y, s) :=
        ((contDiff_timeCutoff _ _).contDiffAt.of_le (by simp)).comp (y, s)
          contDiffAt_snd
      exact ((hcd_φ.mul hcd_ψ).mul hcd_u).congr_of_eventuallyEq (hw_ev_in (y, s) hin.1 hin.2)
    · have hout : (5 / 8 : ℝ) < ‖y‖ ∨ s < -(5 / 8 : ℝ) ^ 2 := by
        rcases not_and_or.mp hin with hx | ht
        · exact Or.inl (by linarith [le_of_not_gt hx])
        · exact Or.inr (by norm_num at ht ⊢; linarith)
      exact contDiffAt_const.congr_of_eventuallyEq (hw_ev_out (y, s) hout)
  -- Step 2: Pointwise derivatives and Hessian symmetry on `K_loc × [-1, 0]`.
  have hderivs : ∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
      HasFDerivAt (fun z ↦ w z s) (Dw y s) y ∧
      HasFDerivAt (fun z ↦ Dw z s) (D2w y s) y ∧
      HasDerivWithinAt (w y) (dtw y s) (Icc (-1) 0) s ∧
      (∀ v₁ v₂, D2w y s v₁ v₂ = D2w y s v₂ v₁) := fun y hy s hs ↦ by
    have hcd := hw_cd y hy s hs
    have hsp := contDiffAt_space_of_uncurry hcd
    have htm := contDiffAt_time_of_uncurry hcd
    exact ⟨(hsp.differentiableAt (by decide)).hasFDerivAt,
      ((hsp.fderiv_right (m := 2) (by decide)).differentiableAt (by decide)).hasFDerivAt,
      (htm.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt,
      (contDiffAt_spatial_derivs_of_uncurry hcd).2.2.2.2⟩
  -- Step 3: Vanishing of `w, Dw, D2w, dtw, F` when `5/8 ≤ ‖y‖ ∨ s ≤ -(5/8)²`.
  have hzero_out_strict : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      (5 / 8 : ℝ) < ‖q.1‖ ∨ q.2 < -(5 / 8 : ℝ) ^ 2 →
      w q.1 q.2 = 0 ∧ Dw q.1 q.2 = 0 ∧ D2w q.1 q.2 = 0 ∧ dtw q.1 q.2 = 0 := fun q hq ↦ by
    have hev := hw_ev_out q hq
    have hopen : IsOpen ({p : EuclideanSpace ℝ (Fin n) × ℝ |
        (5 / 8 : ℝ) < ‖p.1‖ ∨ p.2 < -(5 / 8 : ℝ) ^ 2}) :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).union
        (isOpen_lt continuous_snd continuous_const)
    have hsp_ev : (fun z ↦ w z q.2) =ᶠ[𝓝 q.1] fun _ ↦ (0 : ℝ) := by
      have hpre : IsOpen ({z : EuclideanSpace ℝ (Fin n) |
          (5 / 8 : ℝ) < ‖z‖ ∨ q.2 < -(5 / 8 : ℝ) ^ 2}) :=
        hopen.preimage (continuous_id.prodMk continuous_const)
      refine Filter.eventually_of_mem (hpre.mem_nhds hq) fun z hz ↦
        (hw_ev_out (z, q.2) hz).eq_of_nhds
    have hDu_ev : (fun z ↦ Dw z q.2) =ᶠ[𝓝 q.1] fun _ ↦ 0 := by
      filter_upwards [hsp_ev.eventuallyEq_nhds] with z hz
      dsimp only [Dw]; rw [hz.fderiv_eq, fderiv_const_apply]
    have htm_ev : w q.1 =ᶠ[𝓝 q.2] fun _ ↦ (0 : ℝ) := by
      have hpre : IsOpen ({τ : ℝ | (5 / 8 : ℝ) < ‖q.1‖ ∨ τ < -(5 / 8 : ℝ) ^ 2}) :=
        hopen.preimage (continuous_const.prodMk continuous_id)
      refine Filter.eventually_of_mem (hpre.mem_nhds hq) fun τ hτ ↦
        (hw_ev_out (q.1, τ) hτ).eq_of_nhds
    exact ⟨hev.eq_of_nhds, hDu_ev.eq_of_nhds,
      by dsimp only [D2w]; rw [hDu_ev.fderiv_eq, fderiv_const_apply],
      by dsimp only [dtw]; rw [htm_ev.deriv_eq, deriv_const]⟩
  have hzero_out : ∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
      (5 / 8 : ℝ) ≤ ‖y‖ ∨ s ≤ -(5 / 8 : ℝ) ^ 2 →
      w y s = 0 ∧ Dw y s = 0 ∧ D2w y s = 0 ∧ dtw y s = 0 ∧ F y s = 0 := by
    intro y hy s hs hout
    obtain ⟨hc0, hc1, hc2, hct, _⟩ := contDiffAt_spatial_derivs_of_uncurry (hw_cd y hy s hs)
    have hlim : ∃ seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ,
        Tendsto seq atTop (𝓝 (y, s)) ∧
        ∀ k, (5 / 8 : ℝ) < ‖(seq k).1‖ ∨ (seq k).2 < -(5 / 8 : ℝ) ^ 2 := by
      rcases hout with hny | hns
      · refine ⟨fun k ↦ ((1 + 1 / ((k : ℝ) + 1)) • y, s), ?_, fun k ↦ Or.inl ?_⟩
        · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1))
              atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) + 1 / ((k : ℝ) + 1)) • y)
              atTop (𝓝 y) := by
            simpa only [add_zero, one_smul] using h1.smul_const y
          exact h2.prodMk_nhds tendsto_const_nhds
        · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
      · refine ⟨fun k ↦ (y, s - 1 / ((k : ℝ) + 1)), ?_, fun k ↦ Or.inr ?_⟩
        · have h1 : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
            tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ) + 1)) atTop (𝓝 s) := by
            simpa only [sub_zero] using h1
          exact tendsto_const_nhds.prodMk_nhds h2
        · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
    obtain ⟨seq, hseq, hstrict⟩ := hlim
    have hw0 : w y s = 0 := tendsto_nhds_unique (hc0.continuousAt.tendsto.comp hseq)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr
        fun k ↦ (hzero_out_strict (seq k) (hstrict k)).1.symm)
    have hDw0 : Dw y s = 0 := tendsto_nhds_unique (hc1.continuousAt.tendsto.comp hseq)
      ((tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))).congr
        fun k ↦ (hzero_out_strict (seq k) (hstrict k)).2.1.symm)
    have hD2w0 : D2w y s = 0 := tendsto_nhds_unique (hc2.continuousAt.tendsto.comp hseq)
      ((tendsto_const_nhds
          (x := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))).congr
        fun k ↦ (hzero_out_strict (seq k) (hstrict k)).2.2.1.symm)
    have hdt0 : dtw y s = 0 := tendsto_nhds_unique (hct.continuousAt.tendsto.comp hseq)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr
        fun k ↦ (hzero_out_strict (seq k) (hstrict k)).2.2.2.symm)
    refine ⟨hw0, hDw0, hD2w0, hdt0, ?_⟩
    dsimp only [F]; rw [hdt0, hD2w0]; simp
  -- Step 4: Global sup and `α`-Hölder bounds on `K_loc × [-1, 0]` via compactness + support.
  have hglobal_bd : ∃ Mw Hw : ℝ, 0 ≤ Hw ∧
      (∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
        |w y s| ≤ Mw ∧ ‖Dw y s‖ ≤ Mw ∧ ‖D2w y s‖ ≤ Mw ∧ |dtw y s| ≤ Mw) ∧
      (∀ y₁ ∈ K_loc, ∀ s₁ ∈ Icc (-1 : ℝ) 0,
        ∀ y₂ ∈ K_loc, ∀ s₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)
        |w y₁ s₁ - w y₂ s₂| ≤ Hw * dα ∧
        ‖Dw y₁ s₁ - Dw y₂ s₂‖ ≤ Hw * dα ∧
        ‖D2w y₁ s₁ - D2w y₂ s₂‖ ≤ Hw * dα ∧
        |dtw y₁ s₁ - dtw y₂ s₂| ≤ Hw * dα) := by
    let S_cp : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ K_loc) ×ˢ
        Icc (-(3 / 4 : ℝ) ^ 2) 0
    have hScp : IsCompact S_cp :=
      ((isCompact_closedBall _ _).inter_right hK_closed).prod isCompact_Icc
    have hSsub : ∀ z ∈ S_cp, z.1 ∈ K_loc ∧ z.2 ∈ Icc (-1 : ℝ) 0 := fun z hz ↦
      ⟨hz.1.2, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    obtain ⟨M0, H0, hM0, hH0, hM0_bd, hH0_bd⟩ :=
      exists_parabolic_holder_of_compact_contDiff1 hScp hα₀ hα₁ (g := uncurry w)
        (fun z hz ↦
          (contDiffAt_spatial_derivs_of_uncurry
            (hw_cd z.1 (hSsub z hz).1 z.2 (hSsub z hz).2)).1)
    obtain ⟨M1, H1, hM1, hH1, hM1_bd, hH1_bd⟩ :=
      exists_parabolic_holder_of_compact_contDiff1 hScp hα₀ hα₁ (g := fun z ↦ Dw z.1 z.2)
        (fun z hz ↦
          (contDiffAt_spatial_derivs_of_uncurry
            (hw_cd z.1 (hSsub z hz).1 z.2 (hSsub z hz).2)).2.1)
    obtain ⟨M2, H2, hM2, hH2, hM2_bd, hH2_bd⟩ :=
      exists_parabolic_holder_of_compact_contDiff1 hScp hα₀ hα₁ (g := fun z ↦ D2w z.1 z.2)
        (fun z hz ↦
          (contDiffAt_spatial_derivs_of_uncurry
            (hw_cd z.1 (hSsub z hz).1 z.2 (hSsub z hz).2)).2.2.1)
    obtain ⟨Mt, Ht, hMt, hHt, hMt_bd, hHt_bd⟩ :=
      exists_parabolic_holder_of_compact_contDiff1 hScp hα₀ hα₁ (g := fun z ↦ dtw z.1 z.2)
        (fun z hz ↦
          (contDiffAt_spatial_derivs_of_uncurry
            (hw_cd z.1 (hSsub z hz).1 z.2 (hSsub z hz).2)).2.2.2.1)
    have h0 := holder_cone_of_support hα₀ hα₁ hM0 hH0
      (fun y hy s hs h ↦ (hzero_out y hy s hs h).1)
      (fun y hy s hs ↦ hM0_bd (y, s) ⟨hy, hs⟩)
      (fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦
        hH0_bd (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)
    have h1 := holder_cone_of_support hα₀ hα₁ hM1 hH1
      (fun y hy s hs h ↦ (hzero_out y hy s hs h).2.1)
      (fun y hy s hs ↦ hM1_bd (y, s) ⟨hy, hs⟩)
      (fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦
        hH1_bd (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)
    have h2 := holder_cone_of_support hα₀ hα₁ hM2 hH2
      (fun y hy s hs h ↦ (hzero_out y hy s hs h).2.2.1)
      (fun y hy s hs ↦ hM2_bd (y, s) ⟨hy, hs⟩)
      (fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦
        hH2_bd (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)
    have ht := holder_cone_of_support hα₀ hα₁ hMt hHt
      (fun y hy s hs h ↦ (hzero_out y hy s hs h).2.2.2.1)
      (fun y hy s hs ↦ hMt_bd (y, s) ⟨hy, hs⟩)
      (fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦
        hHt_bd (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)
    let Mw : ℝ := max (max M0 M1) (max M2 Mt)
    let Hw : ℝ := max (max (H0 + 8 * M0) (H1 + 8 * M1)) (max (H2 + 8 * M2) (Ht + 8 * Mt))
    refine ⟨Mw, Hw, by positivity,
      fun y hy s hs ↦ ?_, fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Real.norm_eq_abs, uncurry] using
          (h0.1 y hy s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (h1.1 y hy s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (h2.1 y hy s hs).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simpa only [Real.norm_eq_abs] using
          (ht.1 y hy s hs).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hdα_nn : 0 ≤ parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) :=
        Real.rpow_nonneg (parabolicDist_nonneg _ _) _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Real.norm_eq_abs, uncurry] using
          (h0.2 y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂).trans
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hdα_nn)
      · exact (h1.2 y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hdα_nn)
      · exact (h2.2 y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hdα_nn)
      · simpa only [Real.norm_eq_abs] using
          (ht.2 y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂).trans
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hdα_nn)
  -- Step 5: Exact scaling formulas on `ball 0 (1/2) × (-(1/2)², 0]`.
  have hinner : ∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
      ‖y‖ < 1 / 2 → -(1 / 2 : ℝ) ^ 2 < s →
      D2w y s = (R_loc ^ 2) • fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * s)))
        (x_c + R_loc • y) ∧
      dtw y s = R_loc ^ 2 * deriv (u (x_c + R_loc • y)) (t₀ + R_loc ^ 2 * s) :=
    fun y hy s hs hy12 hs12 ↦
      rescaled_cutoff_inner hy12 hs12
        (hu_cd _ (hmap_34 y ⟨mem_closedBall_zero_iff.mpr (by linarith), hy⟩ s
          ⟨by norm_num at hs12 ⊢; linarith, hs.2⟩))
  -- Step 6: Exact frozen-coefficient PDE right-hand side on `Q_{3/4} ∩ K_loc`.
  have hF_formula : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ K_loc,
      ∀ s ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        let x := x_c + R_loc • y
        let t := t₀ + R_loc ^ 2 * s
        F y s =
          R_loc ^ 2 * φ y * ψ s *
            (∑ i, ∑ j, (a i j x t - a i j x_c t₀) *
              fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          R_loc ^ 2 * φ y * ψ s *
            ((∑ i, b i x t * fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1)) +
              c x t * u x t + f x t) +
          φ y * deriv ψ s * u x t -
          ∑ i, ∑ j, A i j *
            (R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
             R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
             fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ψ s * u x t) := by
    intro y hy s hs x t
    by_cases hout : (5 / 8 : ℝ) ≤ ‖y‖ ∨ s ≤ -(5 / 8 : ℝ) ^ 2
    · rw [(hzero_out y hy.2 s ⟨by linarith [hs.1], hs.2⟩ hout).2.2.2.2]
      rcases hout with hny | hns
      · obtain ⟨hφ0, hDφ0, hD2φ0⟩ := spatialCutoff_derivs_zero_of_ge hny
        dsimp only [φ]; rw [hφ0, hDφ0, hD2φ0]; simp
      · obtain ⟨hψ0, hψ'0⟩ := timeCutoff_deriv_zero_of_le hns
        dsimp only [ψ]; rw [hψ0, hψ'0]; simp
    · push Not at hout
      have hlt34 : ‖y‖ < 3 / 4 := by linarith [hout.1]
      have hlt_s : -(3 / 4 : ℝ) ^ 2 < s := by norm_num at hout ⊢; linarith [hout.2]
      have hmem := hmap_34 y hy s hs
      have hcd_u := hu_cd (x, t) hmem
      have hdt_w : dtw y s =
          R_loc ^ 2 * φ y * ψ s * deriv (u x) t + φ y * deriv ψ s * u x t :=
        rescaled_cutoff_dt hlt34 hlt_s hcd_u
      have hD2_w : ∀ i j : Fin n,
          D2w y s (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            R_loc ^ 2 * φ y * ψ s *
              fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
            R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ψ s * u x t := fun i j ↦
        rescaled_cutoff_D2 hlt34 hlt_s hcd_u
          (hderivs y hy.2 s ⟨by linarith [hs.1], hs.2⟩).2.1 i j
      have hpde_xt := hpde x hmem.1 t hmem.2
      have hdtu_eq : deriv (u x) t =
          (∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          (∑ i, b i x t * fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1)) +
          c x t * u x t + f x t := by linarith
      dsimp only [F]
      rw [hdt_w, hdtu_eq]
      have hsum_D2 : ∑ i, ∑ j, A i j *
            D2w y s (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          R_loc ^ 2 * φ y * ψ s *
            (∑ i, ∑ j, a i j x_c t₀ *
              fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i, ∑ j, A i j *
            (R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
             R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
             fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ψ s * u x t) := by
        have h1 : ∀ i j : Fin n, A i j *
            D2w y s (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            R_loc ^ 2 * φ y * ψ s * (a i j x_c t₀ *
              fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            A i j * (R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
             R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
             fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ψ s * u x t) := fun i j ↦ by
          rw [hD2_w i j]; dsimp only [A]; simp only [Matrix.of_apply]; ring
        have h2 : ∑ i, ∑ j, A i j *
            D2w y s (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            ∑ i, ∑ j, (R_loc ^ 2 * φ y * ψ s * (a i j x_c t₀ *
              fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            A i j * (R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
             R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
             fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ψ s * u x t)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
        rw [h2]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_D2]
      have hdiff_sum : (∑ i, ∑ j, a i j x t *
            fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          (∑ i, ∑ j, a i j x_c t₀ *
            fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          ∑ i, ∑ j, (a i j x t - a i j x_c t₀) *
            fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linear_combination (R_loc ^ 2 * φ y * ψ s) * hdiff_sum
  exact ⟨hw_cd, hderivs, hglobal_bd, hzero_out, hinner, hF_formula⟩

end RescaledCutoff

end TauCeti.PDE

end
