module

public import PaperLib.Geometry.RiemannianMetric.DpRigidity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Scale-Invariant Euclidean Localization for the `d_p` Constant

For integers `n ≥ 1` and exponents `p > n`, this module establishes a scale-invariant dyadic
localization inequality for `C^1` functions on Euclidean balls in `ℝⁿ` with the sharp universal
constant `euclideanDpConst n p` up to an arbitrary multiplicative error `1 + η`.

In dimension `n = 1`, the bound follows from the fundamental theorem of calculus, Hölder's
inequality, and the lower bound `1 ≤ euclideanDpConst 1 p`. In dimensions `n ≥ 2`, finite ball
coverings of a connected compact annulus combined with Euclidean Morrey estimates control the
annulus oscillation; cutting off on a pigeonholed low-energy dyadic annulus then reduces the
local estimate to the global compactly supported inequality defining `euclideanDpConst n p`.

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.abs_sub_le_euclideanDpConst_mul_dyadic`: scale-invariant
  Euclidean localization bound on balls for all `1 ≤ n < p`.

## Formalization notes

None.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

section EuclideanLocalization

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
private def euclidOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- In dimension `1`, `1 ≤ euclideanDpConst 1 p` for every `p > 1`. -/
private lemma one_le_euclideanDpConst_one {p : ℝ} (hp : 1 < p) : 1 ≤ euclideanDpConst 1 p := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_gt : ((1 : ℕ) : ℝ) < p := by simpa using hp
  obtain ⟨c_χ, hc_χ, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := ℝ)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hε1 : 1 ≤ ε
  · linarith [(euclideanDpConst_pos one_pos hp_gt).le]
  push Not at hε1; have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  set δ : ℝ := min (1 / 16) (ε / 8); have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_eps : 4 * δ ≤ ε / 2 := by linarith [min_le_right (1 / 16 : ℝ) (ε / 8)]
  set q : ℝ := (1 - ε / 2) / (1 - ε); have hq1 : 1 < q := by rw [one_lt_div h1mε]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  set η : ℝ := q ^ p - 1; have hη : 0 < η := sub_pos.mpr (Real.one_lt_rpow hq1 hp0)
  set K : ℝ := (c_χ + 1) ^ p; have hK : 0 < K := by positivity
  set R : ℝ := max 2 ((K / η) ^ (1 / (p - 1)) + 1)
  have hR2 : 2 ≤ R := le_max_left _ _; have hR0 : 0 < R := by linarith
  have hR_eta : K / R ^ (p - 1) ≤ η := by
    have h1 := Real.rpow_lt_rpow (x := (K / η) ^ (1 / (p - 1))) (y := R)
      (by positivity) (lt_of_lt_of_le (lt_add_one _) (le_max_right 2 _)) hp1
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at h1
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hR0 _)).mpr (by linarith [(div_lt_iff₀ hη).mp h1])
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - 2 * δ, 1 / 2 - δ, by linarith, by linarith⟩
  have hb0 : ∀ t ∉ Ioo (0 : ℝ) 1, b t = 0 := fun t ht ↦ b.zero_of_le_dist (by
    rw [Real.dist_eq]; dsimp only [b]; rcases le_or_gt t 0 with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith [le_of_not_gt fun hlt ↦ ht ⟨h, hlt⟩])]
      linarith [le_of_not_gt fun hlt ↦ ht ⟨h, hlt⟩])
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_ts, hχ_gr, -⟩ :=
    hcut (1 / 2 : ℝ) (r := 3 / 2) (R := 3 / 2 + R) (by norm_num) (by linarith)
  have hχ1 : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, b t
  have hFd : ∀ x, HasDerivAt F (b x) x := fun x ↦ intervalIntegral.integral_hasDerivAt_right
    (b.continuous.intervalIntegrable 0 x) (b.continuous.stronglyMeasurableAtFilter _ _)
    b.continuous.continuousAt
  have hF_cd : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hFd x).differentiableAt,
    by convert b.continuous using 1; ext x; exact (hFd x).deriv⟩
  have hF0 : ∀ t ≤ (0 : ℝ), F t = 0 := fun t ht ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
      hb0 s fun h ↦ by rw [uIcc_of_ge ht] at hs; linarith [hs.2, h.1]]; simp
  have hF1_ge : 1 - 4 * δ ≤ F 1 := by
    rw [show F 1 = ∫ t in Icc (0 : ℝ) 1, b t ∂MeasureTheory.volume by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]]
    calc 1 - 4 * δ = ∫ _ in Icc (2 * δ) (1 - 2 * δ), (1 : ℝ) ∂MeasureTheory.volume := by
          simp [Real.volume_real_Icc_of_le (by linarith : 2 * δ ≤ 1 - 2 * δ)]; ring
      _ = ∫ t in Icc (2 * δ) (1 - 2 * δ), b t ∂MeasureTheory.volume := setIntegral_congr_fun
          measurableSet_Icc fun t ht ↦ (b.one_of_mem_closedBall (by
            rw [mem_closedBall, Real.dist_eq, abs_le]; dsimp only [b]
            constructor <;> linarith [ht.1, ht.2])).symm
      _ ≤ _ := setIntegral_mono_set b.continuous.integrableOn_Icc (ae_of_all _ fun _ ↦ b.nonneg)
          (Eventually.of_forall (Icc_subset_Icc (by linarith) (by linarith)))
  have hF_le1 : ∀ t, 0 ≤ F t ∧ F t ≤ 1 := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hF0 t ht]; exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨intervalIntegral.integral_nonneg ht.le fun _ _ ↦ b.nonneg, ?_⟩
      rcases le_or_gt t 1 with ht1 | ht1
      · exact (intervalIntegral.integral_mono_on ht.le (b.continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun _ _ ↦ b.le_one).trans (by simp [ht1])
      · rw [show F t = F 1 by
          dsimp only [F]; rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
            (b.continuous.intervalIntegrable _ _) (b.continuous.intervalIntegrable _ _),
            show ∫ s in (1 : ℝ)..t, b s = 0 by
              rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
                hb0 s fun h ↦ by rw [uIcc_of_le ht1.le] at hs; linarith [hs.1, h.2]]; simp,
            add_zero]]
        exact (intervalIntegral.integral_mono_on zero_le_one (b.continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun _ _ ↦ b.le_one).trans_eq (by simp)
  let G : ℝ → ℝ := fun t ↦ F t * χ t
  have hG_cd : ContDiff ℝ 1 G := hF_cd.mul hχ1
  have hG_cpt : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (1 / 2 : ℝ) (3 / 2 + R)) fun t ht ↦
      hχ_ts (subset_tsupport χ fun h0 ↦ ht (by simp [G, h0]))
  have hGd_0 : ∀ t ∉ Icc (0 : ℝ) (2 + R), deriv G t = 0 := fun t ht ↦ by
    have hev : G =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      rcases lt_or_ge t 0 with h | h
      · filter_upwards [Iio_mem_nhds h] with s hs; simp [G, hF0 s hs.le]
      · have hgt : 2 + R < t := lt_of_not_ge fun hle ↦ ht ⟨h, hle⟩
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [G, image_eq_zero_of_notMem_tsupport (x := s) fun hm ↦ by
          have := mem_closedBall.mp (hχ_ts hm); rw [Real.dist_eq, abs_le] at this
          linarith [mem_Ioi.mp hs]]
    rw [hev.deriv_eq, deriv_const]
  set E_bd : ℝ := 1 + K / R ^ (p - 1); have hE_bd_pos : 0 < E_bd := by positivity
  have hG_int : ∫ t : ℝ, |deriv G t| ^ p ∂MeasureTheory.volume ≤ E_bd := by
    have hGp : Continuous fun t : ℝ ↦ |deriv G t| ^ p :=
      (hG_cd.continuous_deriv le_rfl).abs.rpow_const fun _ ↦ Or.inr hp0.le
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0 : ℝ) (2 + R)) fun t ht ↦ by
      simp [hGd_0 t ht, Real.zero_rpow hp0.ne'], integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 + R),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 2)
        (hGp.intervalIntegrable _ _) (hGp.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := 2)
        (hGp.intervalIntegrable _ _) (hGp.intervalIntegrable _ _)]
    have hχeq : ∀ t ∈ Ioo (-1 : ℝ) 2, χ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := fun t ht ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hχ_one (by
        rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hs.1, hs.2])
    have hGd_eq : ∀ t, deriv G t = b t * χ t + F t * deriv χ t := fun t ↦
      ((hFd t).mul (hχ1.differentiable one_ne_zero t).hasDerivAt).deriv
    have hI01 : ∫ t in (0 : ℝ)..1, |deriv G t| ^ p ≤ 1 :=
      (intervalIntegral.integral_mono_on zero_le_one (hGp.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht ↦ by
          have hχt := hχeq t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [hGd_eq, hχt.deriv_eq, deriv_const, mul_zero, add_zero, hχt.self_of_nhds, mul_one,
            abs_of_nonneg b.nonneg]
          exact (Real.rpow_le_rpow b.nonneg b.le_one hp0.le).trans_eq (Real.one_rpow p)).trans_eq
        (by simp)
    have hI12 : ∫ t in (1 : ℝ)..2, |deriv G t| ^ p = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hχt := hχeq t ⟨by linarith [ht.1], ht.2⟩
      rw [hGd_eq, hb0 t fun h ↦ by linarith [ht.1, h.2], zero_mul, zero_add, hχt.deriv_eq,
        deriv_const, mul_zero, abs_zero, Real.zero_rpow hp0.ne']
    have hI2R : ∫ t in (2 : ℝ)..(2 + R), |deriv G t| ^ p ≤ K / R ^ (p - 1) :=
      (intervalIntegral.integral_mono_on (g := fun _ ↦ ((c_χ + 1) / R) ^ p) (by linarith)
        (hGp.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ by
          rw [hGd_eq, hb0 t fun h ↦ by linarith [ht.1, h.2], zero_mul, zero_add, abs_mul,
            abs_of_nonneg (hF_le1 t).1]
          have hgr : |deriv χ t| ≤ c_χ / R := by
            have h1 := hχ_gr t; rw [gradient, LinearIsometryEquiv.norm_map] at h1
            have h2 := ((hχ1.differentiable one_ne_zero t).hasDerivAt).hasFDerivAt.fderiv
            rw [h2] at h1
            simpa [Real.norm_eq_abs, add_sub_cancel_left] using h1
          exact Real.rpow_le_rpow (mul_nonneg (hF_le1 t).1 (abs_nonneg _))
            (by nlinarith [(hF_le1 t).2, abs_nonneg (deriv χ t),
              div_le_div_of_nonneg_right (by linarith : c_χ ≤ c_χ + 1) hR0.le]) hp0.le).trans_eq
        (by dsimp only [K]
            rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
              Real.div_rpow (by linarith) hR0.le, show R ^ p = R * R ^ (p - 1) by
                rw [← Real.rpow_one_add' hR0.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
                congr 1; ring]
            field_simp [hR0.ne', (Real.rpow_pos_of_pos hR0 (p - 1)).ne'])
    linarith
  set c : ℝ := E_bd ^ (-(1 / p)); have hc_pos : 0 < c := Real.rpow_pos_of_pos hE_bd_pos _
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ c * G (euclidOneEquivReal z)
  have hu_E : (∫ z, ‖fderiv ℝ u z‖ ^ p
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 1)))) ≤ 1 := by
    have hfd : ∀ z, ‖fderiv ℝ u z‖ = c * |deriv G (euclidOneEquivReal z)| := fun z ↦ by
      have h1 : HasFDerivAt u ((c • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (deriv G (euclidOneEquivReal z))).comp
          (euclidOneEquivReal : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) z :=
        ((((hG_cd.differentiable one_ne_zero _).hasDerivAt).hasFDerivAt.comp z
          euclidOneEquivReal.toContinuousLinearMap.hasFDerivAt).const_smul c).congr_fderiv
          (by ext v; simp)
      rw [h1.fderiv, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, norm_smul,
        Real.norm_eq_abs, abs_of_pos hc_pos, ContinuousLinearMap.norm_smulRight_apply]
      simp [Real.norm_eq_abs]
    simp_rw [hfd, Real.mul_rpow hc_pos.le (abs_nonneg _), integral_const_mul]
    rw [euclidOneEquivReal.measurePreserving.integral_comp
      euclidOneEquivReal.toHomeomorph.measurableEmbedding (fun t ↦ |deriv G t| ^ p)]
    exact (mul_le_mul_of_nonneg_left hG_int (Real.rpow_nonneg hc_pos.le p)).trans_eq (by
      dsimp only [c]; rw [← Real.rpow_mul hE_bd_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
        Real.rpow_neg_one, inv_mul_cancel₀ hE_bd_pos.ne'])
  set e₀ : EuclideanSpace ℝ (Fin 1) := euclidOneEquivReal.symm 1
  have hval : 1 - ε ≤ |u e₀ - u 0| := by
    have hc_ge : q⁻¹ ≤ c := by
      dsimp only [c]; rw [Real.rpow_neg hE_bd_pos.le]
      exact (inv_le_inv₀ hq_pos (Real.rpow_pos_of_pos hE_bd_pos _)).mpr
        ((Real.rpow_le_rpow (y := q ^ p) hE_bd_pos.le (by dsimp only [E_bd, η] at *; linarith)
          (by positivity)).trans_eq
          (by rw [← Real.rpow_mul hq_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]))
    rw [show |u e₀ - u 0| = c * F 1 by
      have hχ1' : χ 1 = 1 := hχ_one (by rw [mem_closedBall, Real.dist_eq]; norm_num)
      dsimp only [u, e₀, G]; rw [euclidOneEquivReal.apply_symm_apply, map_zero, hχ1', mul_one,
        hF0 0 le_rfl, zero_mul, mul_zero, sub_zero, abs_mul, abs_of_pos hc_pos,
        abs_of_nonneg (hF_le1 1).1]]
    exact (show 1 - ε = q⁻¹ * (1 - ε / 2) by
      dsimp only [q]; rw [inv_div, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - ε / 2 ≠ 0)]).trans_le
      (mul_le_mul hc_ge (by linarith) (by linarith) hc_pos.le)
  have hmem : |u e₀ - u 0| ≤ euclideanDpConst 1 p := by
    rw [euclideanDpConst_def]
    have hu_cd : ContDiff ℝ 1 u :=
      contDiff_const.mul (hG_cd.comp euclidOneEquivReal.toContinuousLinearEquiv.contDiff)
    have hu_cpt : HasCompactSupport u :=
      (hG_cpt.comp_homeomorph euclidOneEquivReal.toHomeomorph).mul_left
    have hu_int : Integrable (fun z ↦ ‖fderiv ℝ u z‖ ^ p) MeasureTheory.volume :=
      ((hu_cd.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
        |>.integrable_of_hasCompactSupport
          ((hu_cpt.fderiv ℝ).comp_left (g := fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ ‖T‖ ^ p)
            (by simp [Real.zero_rpow hp0.ne']))
    exact le_csSup (euclideanDpConst_bddAbove one_pos hp_gt)
      ⟨e₀, u, by simp [e₀], hu_cd, hu_cpt, hu_int, hu_E, rfl⟩
  linarith

/-- One-dimensional local Morrey bound on a ball with sharp constant `euclideanDpConst 1 p`. -/
private lemma abs_sub_le_euclideanDpConst_one_of_ball {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} {y : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball y r))
    (hint : IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ p) (ball y r) MeasureTheory.volume)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ball y r) :
    |u x - u y| ≤ euclideanDpConst 1 p *
      (∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume) ^ (1 / p) *
      ‖x - y‖ ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hE0 : 0 ≤ ∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, abs_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (euclideanDpConst_pos one_pos (by simpa using hp)).le
      (Real.rpow_nonneg hE0 _)) (Real.rpow_nonneg le_rfl _)
  let v : ℝ → ℝ := u ∘ euclidOneEquivReal.symm
  set tx : ℝ := euclidOneEquivReal x; set ty : ℝ := euclidOneEquivReal y
  have hdist : |tx - ty| = ‖x - y‖ := by
    rw [← Real.norm_eq_abs, ← map_sub, euclidOneEquivReal.norm_map]
  have hsub : uIcc ty tx ⊆ ball ty r := fun t ht ↦ by
    rw [mem_ball, Real.dist_eq]
    have hxyr : |tx - ty| < r := by rw [hdist]; simpa [mem_ball, dist_eq_norm] using hx
    rcases le_total ty tx with hle | hle
    · rw [uIcc_of_le hle] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2, le_abs_self (tx - ty)]
    · rw [uIcc_of_ge hle] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1, neg_le_abs (tx - ty)]
  have himg_ball : euclidOneEquivReal.symm ⁻¹' ball y r = ball ty r := by
    ext t; simp only [mem_preimage, mem_ball, dist_eq_norm, ty]
    rw [← euclidOneEquivReal.norm_map, map_sub, euclidOneEquivReal.apply_symm_apply]
  have hv_cd : ContDiffOn ℝ 1 v (ball ty r) := hu.comp
    euclidOneEquivReal.symm.toContinuousLinearEquiv.contDiff.contDiffOn
    fun _ ht ↦ by rwa [← himg_ball] at ht
  have hv_cont : ContinuousOn (deriv v) (uIcc ty tx) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono hsub
  have habs : |u x - u y| ≤ ∫ t in uIcc ty tx, |deriv v t| ∂MeasureTheory.volume := by
    rw [show u x - u y = v tx - v ty by simp [v, tx, ty],
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ((hv_cd.differentiableOn
        one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hsub ht))).hasDerivAt)
        hv_cont.intervalIntegrable]
    rcases le_total ty tx with hle | hle
    · rw [uIcc_of_le hle, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
      exact abs_integral_le_integral_abs
    · rw [uIcc_of_ge hle, intervalIntegral.integral_symm, abs_neg,
        intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
      exact abs_integral_le_integral_abs
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [q]; field_simp [(sub_pos.mpr hp).ne']; ring⟩
  have hfin : IsFiniteMeasure ((MeasureTheory.volume : Measure ℝ).restrict (uIcc ty tx)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := MeasureTheory.volume.restrict (uIcc ty tx)) hpq (ae_of_all _ fun _ ↦ abs_nonneg _)
    (ae_of_all _ fun _ ↦ zero_le_one)
    (hv_cont.abs.memLp_restrict_of_subset_isCompact isCompact_uIcc measurableSet_uIcc subset_rfl _)
    (memLp_const (1 : ℝ))
  simp only [mul_one, Real.one_rpow, setIntegral_const, smul_eq_mul] at hhold
  have hmeas : MeasureTheory.volume.real (uIcc ty tx) = ‖x - y‖ := by
    rw [← hdist]; rcases le_total ty tx with hle | hle
    · rw [uIcc_of_le hle, Real.volume_real_Icc_of_le hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [uIcc_of_ge hle, Real.volume_real_Icc_of_le hle,
        abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hint_le : ∫ t in uIcc ty tx, |deriv v t| ^ p ∂MeasureTheory.volume ≤
      ∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume := by
    have hdv : ∀ t ∈ ball ty r, |deriv v t| = ‖fderiv ℝ u (euclidOneEquivReal.symm t)‖ :=
      fun t ht ↦ by
        have h1 : HasFDerivAt v ((fderiv ℝ u (euclidOneEquivReal.symm t)).comp
            (euclidOneEquivReal.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) t :=
          ((hu.differentiableOn one_ne_zero).differentiableAt
            (isOpen_ball.mem_nhds (by rwa [← himg_ball] at ht))).hasFDerivAt.comp t
            euclidOneEquivReal.symm.toContinuousLinearMap.hasFDerivAt
        have hfn : ‖fderiv ℝ v t‖ = |deriv v t| := by
          rw [h1.hasDerivAt.hasFDerivAt.fderiv, h1.hasDerivAt.deriv]; simp [Real.norm_eq_abs]
        rw [← hfn, h1.fderiv, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    have hmp := euclidOneEquivReal.symm.measurePreserving.setIntegral_preimage_emb
      euclidOneEquivReal.symm.toHomeomorph.measurableEmbedding (fun z ↦ ‖fderiv ℝ u z‖ ^ p)
      (ball y r)
    rw [himg_ball] at hmp
    rw [setIntegral_congr_fun measurableSet_uIcc fun t ht ↦ by rw [hdv t (hsub ht)], ← hmp]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      hsub.eventuallySubset
    rw [← himg_ball]
    exact (euclidOneEquivReal.symm.measurePreserving.integrableOn_comp_preimage
      euclidOneEquivReal.symm.toHomeomorph.measurableEmbedding).mpr hint
  rw [hmeas, show 1 / q = (p - 1) / p by dsimp only [q]; field_simp [hp0.ne', (sub_pos.mpr hp).ne']]
    at hhold
  have hstep1 := (habs.trans hhold).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_uIcc fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) p) hint_le (by positivity))
    (Real.rpow_nonneg (norm_nonneg _) _))
  calc |u x - u y| ≤ 1 * ((∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume) ^ (1 / p) *
          ‖x - y‖ ^ ((p - 1) / p)) := by simpa using hstep1
    _ ≤ euclideanDpConst 1 p * ((∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume) ^
          (1 / p) * ‖x - y‖ ^ ((p - 1) / p)) :=
        mul_le_mul_of_nonneg_right (one_le_euclideanDpConst_one hp)
          (mul_nonneg (Real.rpow_nonneg hE0 _) (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by ring

/-- Oscillation bound on a preconnected set covered by finitely many balls of bounded
oscillation. -/
private lemma abs_sub_le_card_mul_of_isPreconnected {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsPreconnected K) {t : Finset X} {r M : ℝ} (hM : 0 ≤ M)
    (hcov : K ⊆ ⋃ c ∈ t, ball c r) {v : X → ℝ}
    (hosc : ∀ c ∈ t, ∀ a ∈ ball c r, ∀ b ∈ ball c r, |v a - v b| ≤ M)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    |v y - v x| ≤ (t.card : ℝ) * M := by
  classical
  have hstep : ∀ k (s : Finset X), s ⊆ t → t.card - s.card ≤ k →
      x ∈ ⋃ c ∈ s, ball c r → (∀ z ∈ ⋃ c ∈ s, ball c r, |v z - v x| ≤ (s.card : ℝ) * M) →
      |v y - v x| ≤ (t.card : ℝ) * M := by
    intro k; induction k with
    | zero =>
      intro s hst hk _ hbd
      have hseq : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
      subst hseq; exact hbd y (hcov hy)
    | succ k ih =>
      intro s hst hk hx_s hbd
      by_cases hsub : K ⊆ ⋃ c ∈ s, ball c r
      · exact (hbd y (hsub hy)).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card hst)) hM)
      · obtain ⟨z₀, hz₀K, hz₀ns⟩ := not_subset.mp hsub
        set U : Set X := ⋃ c ∈ s, ball c r; set V : Set X := ⋃ c ∈ t \ s, ball c r
        have hKUV : K ⊆ U ∪ V := fun w hw ↦ by
          obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.mp (hcov hw)
          by_cases hcs : c ∈ s
          · exact Or.inl (mem_iUnion₂.mpr ⟨c, hcs, hwc⟩)
          · exact Or.inr (mem_iUnion₂.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc, hcs⟩, hwc⟩)
        obtain ⟨w, _, hwU, hwV⟩ := hK U V (isOpen_biUnion fun _ _ ↦ isOpen_ball)
          (isOpen_biUnion fun _ _ ↦ isOpen_ball) hKUV ⟨x, hx, hx_s⟩
          ⟨z₀, hz₀K, (hKUV hz₀K).resolve_left hz₀ns⟩
        obtain ⟨c, hcts, hwc⟩ := mem_iUnion₂.mp hwV
        have ⟨hc_t, hc_ns⟩ := Finset.mem_sdiff.mp hcts
        refine ih (insert c s) (Finset.insert_subset_iff.mpr ⟨hc_t, hst⟩)
          (by rw [Finset.card_insert_of_notMem hc_ns]; omega)
          (by obtain ⟨c', hc', hxc'⟩ := mem_iUnion₂.mp hx_s
              exact mem_iUnion₂.mpr ⟨c', Finset.mem_insert_of_mem hc', hxc'⟩) fun z hz ↦ ?_
        rw [Finset.card_insert_of_notMem hc_ns, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        obtain ⟨c', hc', hzc'⟩ := mem_iUnion₂.mp hz
        rcases Finset.mem_insert.mp hc' with hc'eq | hc's
        · rw [hc'eq] at hzc'
          linarith [abs_sub_le (v z) (v w) (v x), hosc c hc_t z hzc' w hwc, hbd w hwU]
        · exact (hbd z (mem_iUnion₂.mpr ⟨c', hc's, hzc'⟩)).trans (le_add_of_nonneg_right hM)
  obtain ⟨c₀, hc₀, hxc₀⟩ := mem_iUnion₂.mp (hcov hx)
  refine hstep t.card {c₀} (Finset.singleton_subset_iff.mpr hc₀) (Nat.sub_le _ _)
    (mem_iUnion₂.mpr ⟨c₀, Finset.mem_singleton_self c₀, hxc₀⟩) fun z hz ↦ ?_
  obtain ⟨c', hc', hzc'⟩ := mem_iUnion₂.mp hz; rw [Finset.mem_singleton.mp hc'] at hzc'
  simpa using hosc c₀ hc₀ z hzc' x hxc₀

/-- Scale-normalized oscillation bound on the closed annulus `closedBall 0 (7/4) \ ball 0 (5/4)`
for `2 ≤ n < p`. -/
private lemma exists_annulus_oscillation_bound {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : (n : ℝ) < p) :
    ∃ C_osc ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (ball 0 2) →
      IntegrableOn (fun z ↦ ‖fderiv ℝ v z‖ ^ p) (ball 0 2 \ closedBall 0 1) MeasureTheory.volume →
      ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 4) \ ball 0 (5 / 4),
      ∀ b ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 4) \ ball 0 (5 / 4),
        |v a - v b| ≤ C_osc * (∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 2 \ closedBall 0 1,
          ‖fderiv ℝ v z‖ ^ p ∂MeasureTheory.volume) ^ (1 / p) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  set K_ann : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (7 / 4) \ ball 0 (5 / 4)
  set U_ann : Set (EuclideanSpace ℝ (Fin n)) := ball 0 2 \ closedBall 0 1
  have hK_pre : IsPreconnected K_ann := by
    set S : Set (EuclideanSpace ℝ (Fin n)) := sphere 0 (3 / 2)
    have hS : IsPreconnected S := isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n)) 0 _
    have hSK : S ⊆ K_ann := fun z hz ↦ by
      rw [mem_sphere, dist_zero_right] at hz
      exact ⟨by rw [mem_closedBall, dist_zero_right, hz]; norm_num,
        by rw [mem_ball, dist_zero_right, hz]; norm_num⟩
    have hKeq : K_ann = ⋃ z : K_ann, (S ∪ segment ℝ z.val ((3 / (2 * ‖z.val‖)) • z.val)) := by
      refine subset_antisymm (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Or.inr (left_mem_segment ℝ _ _)⟩)
        (iUnion_subset fun ⟨z, hz⟩ ↦ union_subset hSK fun w ⟨a, b, ha, hb, hab, hw⟩ ↦ ?_)
      have hz1 : 5 / 4 ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball, dist_zero_right] using hz.2)
      have hz2 : ‖z‖ ≤ 7 / 4 := by simpa [mem_closedBall, dist_zero_right] using hz.1
      have hzn : 0 < ‖z‖ := by linarith
      have hnorm : ‖w‖ = a * ‖z‖ + b * (3 / 2) := by
        rw [← hw, smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp [hzn.ne']
      exact ⟨by rw [mem_closedBall, dist_zero_right, hnorm]; nlinarith,
        by rw [mem_ball, dist_zero_right, hnorm, not_lt]; nlinarith⟩
    rw [hKeq]
    have hs₀ : (3 / 2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∈ S := by
      rw [mem_sphere, dist_zero_right, norm_smul]; simp
    refine isPreconnected_iUnion ⟨_, mem_iInter.mpr fun _ ↦ Or.inl hs₀⟩ fun ⟨z, hz⟩ ↦ ?_
    have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5 / 4)
      (not_lt.mp (by simpa [mem_ball, dist_zero_right] using hz.2))
    have hpt : (3 / (2 * ‖z‖)) • z ∈ S := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp [hzn.ne']
    exact hS.union' ⟨_, hpt, right_mem_segment ℝ _ _⟩ (convex_segment z _).isPreconnected
  obtain ⟨t_set, htK, ht_fin, htcov_set⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (7 / 4)).diff isOpen_ball).elim_finite_subcover_image (c := fun c ↦ ball c (1 / 8))
    (fun _ _ ↦ isOpen_ball) fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, mem_ball_self (by norm_num)⟩
  set t : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
  have htcov : K_ann ⊆ ⋃ c ∈ t, ball c (1 / 8) := fun z hz ↦ by
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp (htcov_set hz)
    exact mem_iUnion₂.mpr ⟨c, ht_fin.mem_toFinset.mpr hc, hzc⟩
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hp1 : 1 ≤ p := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega); linarith
  set pNN : ℝ≥0 := p.toNNReal; have hpNN_coe : (pNN : ℝ) = p := Real.coe_toNNReal p hp0.le
  have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0) < pNN := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast (by rwa [hpNN_coe] : (n : ℝ) < (pNN : ℝ))
  let K_M : ℝ := 2 ^ (n + 1) / (n * μ.real (ball 0 1)) *
    (n * μ.real (ball 0 1) * (p - 1) / (p - n)) ^ (1 - 1 / p) *
    (2 * (1 / 8 : ℝ)) ^ (1 - (n : ℝ) / p)
  have hK_M : 0 ≤ K_M := by
    have hω : 0 < μ.real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpn : 0 < p - n := sub_pos.mpr hp; have hp1' : 0 ≤ p - 1 := sub_nonneg.mpr hp1
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg
      (by positivity : 0 ≤ (n : ℝ) * μ.real (ball 0 1) * (p - 1) / (p - n)) _)) (by positivity)
  refine ⟨(t.card : ℝ) * K_M, mul_nonneg (Nat.cast_nonneg _) hK_M, fun v hv hint a ha b hb ↦ ?_⟩
  set E : ℝ := ∫ z in U_ann, ‖fderiv ℝ v z‖ ^ p ∂μ
  have hE0 : 0 ≤ E := setIntegral_nonneg (isOpen_ball.sdiff isClosed_closedBall).measurableSet
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hM0 : 0 ≤ K_M * E ^ (1 / p) := mul_nonneg hK_M (Real.rpow_nonneg hE0 _)
  rw [abs_sub_comm]
  refine (abs_sub_le_card_mul_of_isPreconnected hK_pre hM0 htcov
    (fun c hc x hx y hy ↦ ?_) ha hb).trans_eq (by ring)
  have hcK : c ∈ K_ann := htK (ht_fin.mem_toFinset.mp hc)
  have hball_sub : ball c (1 / 8) ⊆ U_ann := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have hc1 : 5 / 4 ≤ ‖c‖ := not_lt.mp (by simpa [mem_ball, dist_zero_right] using hcK.2)
    have hc2 : ‖c‖ ≤ 7 / 4 := by simpa [mem_closedBall, dist_zero_right] using hcK.1
    have h1 : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa using norm_add_le (w - c) c
    have h2 : ‖c‖ ≤ ‖w‖ + ‖w - c‖ := by simpa using norm_sub_le w (w - c)
    exact ⟨by rw [mem_ball, dist_zero_right]; linarith,
      by rw [mem_closedBall, dist_zero_right, not_le]; linarith⟩
  have hM := TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := μ)
    (hv.mono (hball_sub.trans sdiff_subset)) hx hy hlt
  rw [finrank_euclideanSpace_fin, hpNN_coe] at hM
  have heLp : eLpNorm (fderiv ℝ v) (pNN : ℝ≥0∞) (μ.restrict (ball c (1 / 8))) ≤
      ENNReal.ofReal (E ^ (1 / p)) := by
    have hpNN_ne0 : (pNN : ℝ≥0∞) ≠ 0 := by
      rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, hpNN_coe]; exact hp0.ne'
    rw [eLpNorm_eq_eLpNorm' hpNN_ne0 ENNReal.coe_ne_top, eLpNorm'_eq_lintegral_eNorm,
      ENNReal.coe_toReal, hpNN_coe]
    · change (∫⁻ z in ball c (1 / 8), ‖fderiv ℝ v z‖ₑ ^ p ∂μ) ^ (1 / p) ≤ _
      rw [← ENNReal.ofReal_rpow_of_nonneg hE0 (by positivity)]
      refine ENNReal.rpow_le_rpow ((lintegral_mono_set hball_sub).trans_eq ?_) (by positivity)
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      exact lintegral_congr fun z ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    · exact ((hv.mono (hball_sub.trans sdiff_subset)).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl).aestronglyMeasurable isOpen_ball.measurableSet
  refine (ENNReal.ofReal_le_ofReal_iff hM0).mp ?_
  calc ENNReal.ofReal |v x - v y| = ‖v x - v y‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
    _ ≤ ENNReal.ofReal K_M * ENNReal.ofReal (E ^ (1 / p)) := hM.trans (mul_le_mul_right heLp _)
    _ = ENNReal.ofReal (K_M * E ^ (1 / p)) := (ENNReal.ofReal_mul hK_M).symm

/-- Scale-invariant cutoff localization on an annulus in `ℝⁿ` (`2 ≤ n < p`). -/
private lemma exists_cutoff_annulus_abs_sub_le {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : (n : ℝ) < p) :
    ∃ C_cut ≥ (0 : ℝ), ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (y x : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      ContDiffOn ℝ 1 u (ball y (5 / 2 * R)) → x ∈ closedBall y (5 / 4 * R) →
      |u x - u y| ≤ euclideanDpConst n p *
        ((∫ z in ball y (5 / 4 * R), ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume) +
          C_cut * (∫ z in ball y (2 * R) \ closedBall y R,
            ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume)) ^ (1 / p) *
        ‖x - y‖ ^ ((p - (n : ℝ)) / p) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp; have hn0 : 0 < n := by omega
  obtain ⟨C_osc, hC_osc, hosc⟩ := exists_annulus_oscillation_bound hn hp
  obtain ⟨c_χ, hc_χ, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, hχ_tsupp, hχ_grad, -⟩ :=
    hcut (0 : EuclideanSpace ℝ (Fin n)) (r := 5 / 4) (R := 7 / 4) (by norm_num) (by norm_num)
  have hχ_cd1 : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  set M_χ : ℝ := c_χ / (7 / 4 - 5 / 4); have hM_χ : 0 ≤ M_χ := div_nonneg hc_χ (by norm_num)
  set K_ann : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (7 / 4) \ ball 0 (5 / 4)
  set U_ann : Set (EuclideanSpace ℝ (Fin n)) := ball 0 2 \ closedBall 0 1
  set C_cut : ℝ := 2 ^ p + 2 ^ p * (M_χ * C_osc) ^ p * μ.real K_ann
  have hC_cut : 0 ≤ C_cut := by positivity
  set w₀ : EuclideanSpace ℝ (Fin n) := (3 / 2 : ℝ) • EuclideanSpace.single ⟨0, hn0⟩ 1
  have hw₀ : w₀ ∈ K_ann := by
    have hnrm : ‖w₀‖ = 3 / 2 := by simp [w₀, norm_smul]
    exact ⟨by rw [mem_closedBall, dist_zero_right, hnrm]; norm_num,
      by rw [mem_ball, dist_zero_right, hnrm]; norm_num⟩
  refine ⟨C_cut, hC_cut, fun u y x R hR hu hxy ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ u (y + R • z)
  have hmap : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 2), y + R • z ∈ ball y (5 / 2 * R) :=
    fun z hz ↦ by
      rw [mem_ball, dist_zero_right] at hz
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      nlinarith
  have hv_cd : ContDiffOn ℝ 1 v (ball 0 (5 / 2)) :=
    hu.comp (contDiff_const.add (contDiff_id.const_smul R)).contDiffOn hmap
  have hv_fderiv : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 2),
      ‖fderiv ℝ v z‖ = R * ‖fderiv ℝ u (y + R • z)‖ := fun z hz ↦ by
    have h1 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) ↦ y + R • t)
        (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      ((hasFDerivAt_const y z).add ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul R)).congr_fderiv
        (by ext ξ; simp)
    have h2 : HasFDerivAt v (R • fderiv ℝ u (y + R • z)) z :=
      (((hu.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hmap z hz))).hasFDerivAt.comp z h1).congr_fderiv (by ext ξ; simp)
    rw [h2.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hv_int_ann : IntegrableOn (fun z ↦ ‖fderiv ℝ v z‖ ^ p) U_ann μ :=
    (((((hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
      (closedBall_subset_ball (by norm_num : (2 : ℝ) < 5 / 2))).norm.rpow_const
      fun _ _ ↦ Or.inr hp0.le).integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall).mono_set sdiff_subset
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ χ z * (v z - v w₀)
  have hw_cd : ContDiff ℝ 1 w :=
    ((hv_cd.mono (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2))).sub
      contDiffOn_const).contDiff_smul_of_tsupport_subset isOpen_ball hχ_cd1.contDiffOn
      (hχ_tsupp.trans (closedBall_subset_ball (by norm_num)))
  have hw_cpt : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (7 / 4)) fun z hz ↦
      hχ_tsupp (subset_tsupport χ fun h0 ↦ hz (by simp [w, h0]))
  have hw_int_all : Integrable (fun z ↦ ‖fderiv ℝ w z‖ ^ p) μ :=
    ((hw_cd.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
      |>.integrable_of_hasCompactSupport
        ((hw_cpt.fderiv ℝ).comp_left (g := fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ ‖T‖ ^ p)
          (by simp [Real.zero_rpow hp0.ne']))
  have hw_energy : ∫ z, ‖fderiv ℝ w z‖ ^ p ∂μ ≤ (∫ z in ball 0 (5 / 4), ‖fderiv ℝ v z‖ ^ p ∂μ) +
      C_cut * (∫ z in U_ann, ‖fderiv ℝ v z‖ ^ p ∂μ) := by
    have hsupp_w : ∫ z, ‖fderiv ℝ w z‖ ^ p ∂μ =
        ∫ z in closedBall 0 (7 / 4), ‖fderiv ℝ w z‖ ^ p ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hev : w =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with t ht
          simp [w, image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hχ_tsupp hm)]
        simp [hev.fderiv_eq, fderiv_const_apply, Real.zero_rpow hp0.ne']).symm
    have hunion : ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) ∪ K_ann = closedBall 0 (7 / 4) :=
      union_sdiff_cancel (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
    rw [hsupp_w, ← hunion, setIntegral_union disjoint_sdiff_self_right
      (isClosed_closedBall.sdiff isOpen_ball).measurableSet hw_int_all.integrableOn
      hw_int_all.integrableOn]
    have hpart1 : ∫ z in ball 0 (5 / 4), ‖fderiv ℝ w z‖ ^ p ∂μ =
        ∫ z in ball 0 (5 / 4), ‖fderiv ℝ v z‖ ^ p ∂μ :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
        have hev : w =ᶠ[𝓝 z] fun t ↦ v t - v w₀ := by
          filter_upwards [isOpen_ball.mem_nhds hz] with t ht
          simp [w, hχ_one (ball_subset_closedBall ht)]
        rw [hev.fderiv_eq, fderiv_sub_const]
    have hK_sub_U : K_ann ⊆ U_ann := fun z hz ↦
      ⟨closedBall_subset_ball (by norm_num : (7 / 4 : ℝ) < 2) hz.1,
        fun h1 ↦ hz.2 (closedBall_subset_ball (by norm_num : (1 : ℝ) < 5 / 4) h1)⟩
    set E_ann : ℝ := ∫ t in U_ann, ‖fderiv ℝ v t‖ ^ p ∂μ
    have hE_ann : 0 ≤ E_ann := setIntegral_nonneg
      (isOpen_ball.sdiff isClosed_closedBall).measurableSet
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hw_fd_ann : ∀ z ∈ K_ann,
        ‖fderiv ℝ w z‖ ^ p ≤ 2 ^ p * ‖fderiv ℝ v z‖ ^ p + 2 ^ p * (M_χ * C_osc) ^ p * E_ann := by
      intro z hz
      have hvd : DifferentiableAt ℝ (fun t ↦ v t - v w₀) z :=
        (((hv_cd.mono (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2))).differentiableOn
          one_ne_zero).differentiableAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (by norm_num : (7 / 4 : ℝ) < 2) hz.1))).sub_const _
      have hfd := ((hχ_cd1.differentiable one_ne_zero z).hasFDerivAt.mul hvd.hasFDerivAt).fderiv
      have hχm : χ z ∈ Icc (0 : ℝ) 1 := hχ_rng ⟨z, rfl⟩
      have hχfd : ‖fderiv ℝ χ z‖ ≤ M_χ := by
        have hge := hχ_grad z; rwa [gradient, LinearIsometryEquiv.norm_map] at hge
      have hosc_z := hosc v (hv_cd.mono (ball_subset_ball (by norm_num))) hv_int_ann z hz w₀ hw₀
      set A : ℝ := ‖fderiv ℝ v z‖; set B : ℝ := M_χ * C_osc * E_ann ^ (1 / p)
      have hA : 0 ≤ A := norm_nonneg _; have hB : 0 ≤ B := by positivity
      have hnorm_w : ‖fderiv ℝ w z‖ ≤ A + B := by
        change ‖fderiv ℝ (fun t ↦ χ t * (v t - v w₀)) z‖ ≤ A + B
        have hfd' : fderiv ℝ (fun t ↦ χ t * (v t - v w₀)) z =
            χ z • fderiv ℝ (fun t ↦ v t - v w₀) z + (v z - v w₀) • fderiv ℝ χ z := hfd
        rw [hfd']
        calc _ ≤ ‖χ z • fderiv ℝ (fun t ↦ v t - v w₀) z‖ + ‖(v z - v w₀) • fderiv ℝ χ z‖ :=
              norm_add_le _ _
          _ = χ z * A + |v z - v w₀| * ‖fderiv ℝ χ z‖ := by
              rw [fderiv_sub_const, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hχm.1]
          _ ≤ 1 * A + (C_osc * E_ann ^ (1 / p)) * M_χ := add_le_add
              (mul_le_mul_of_nonneg_right hχm.2 hA)
              (mul_le_mul hosc_z hχfd (norm_nonneg _)
                (mul_nonneg hC_osc (Real.rpow_nonneg hE_ann _)))
          _ = A + B := by dsimp only [B]; ring
      calc ‖fderiv ℝ w z‖ ^ p ≤ (2 * max A B) ^ p := Real.rpow_le_rpow (norm_nonneg _)
            (hnorm_w.trans (by linarith [le_max_left A B, le_max_right A B])) hp0.le
        _ = 2 ^ p * (max A B) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hA)
        _ ≤ 2 ^ p * (A ^ p + B ^ p) := by
            gcongr; rcases le_total A B with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hA p)
            · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hB p)
        _ = 2 ^ p * A ^ p + 2 ^ p * (M_χ * C_osc) ^ p * E_ann := by
            dsimp only [B]; rw [Real.mul_rpow (mul_nonneg hM_χ hC_osc) (Real.rpow_nonneg hE_ann _),
              ← Real.rpow_mul hE_ann, one_div_mul_cancel hp0.ne', Real.rpow_one]; ring
    have hKfin : μ K_ann < ⊤ := (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
    have hpart2 : ∫ z in K_ann, ‖fderiv ℝ w z‖ ^ p ∂μ ≤ C_cut * E_ann := by
      have h1 := setIntegral_mono_on hw_int_all.integrableOn
        (((hv_int_ann.mono_set hK_sub_U).const_mul (2 ^ p)).add (integrableOn_const hKfin.ne))
        (isClosed_closedBall.sdiff isOpen_ball).measurableSet hw_fd_ann
      have hadd : ∫ z in K_ann,
            (2 ^ p * ‖fderiv ℝ v z‖ ^ p + 2 ^ p * (M_χ * C_osc) ^ p * E_ann) ∂μ =
          2 ^ p * ∫ z in K_ann, ‖fderiv ℝ v z‖ ^ p ∂μ +
            μ.real K_ann * (2 ^ p * (M_χ * C_osc) ^ p * E_ann) := by
        rw [integral_add ((hv_int_ann.mono_set hK_sub_U).const_mul _) (integrableOn_const hKfin.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul]
      have h2 : ∫ z in K_ann, ‖fderiv ℝ v z‖ ^ p ∂μ ≤ E_ann := setIntegral_mono_set hv_int_ann
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hK_sub_U.eventuallySubset
      have h2p : 0 ≤ (2 : ℝ) ^ p := by positivity
      calc ∫ z in K_ann, ‖fderiv ℝ w z‖ ^ p ∂μ
          ≤ 2 ^ p * ∫ z in K_ann, ‖fderiv ℝ v z‖ ^ p ∂μ +
              μ.real K_ann * (2 ^ p * (M_χ * C_osc) ^ p * E_ann) := h1.trans_eq hadd
        _ ≤ 2 ^ p * E_ann + μ.real K_ann * (2 ^ p * (M_χ * C_osc) ^ p * E_ann) := by nlinarith
        _ = C_cut * E_ann := by dsimp only [C_cut]; ring
    linarith
  have hcov_set : ∀ (S : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet S → S ⊆ ball 0 (5 / 2) →
      (R⁻¹) ^ p * R ^ n * ∫ z in S, ‖fderiv ℝ v z‖ ^ p ∂μ =
        ∫ z in (fun t ↦ y + R • t) '' S, ‖fderiv ℝ u z‖ ^ p ∂μ := fun S hSm hS ↦ by
    have h_inner : ∫ z in S, ‖fderiv ℝ v z‖ ^ p ∂μ =
        R ^ p * ∫ z in S, ‖fderiv ℝ u (y + R • z)‖ ^ p ∂μ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hSm fun z hz ↦ by
        rw [hv_fderiv z (hS hz), Real.mul_rpow hR.le (norm_nonneg _)]
    have hT_meas : MeasurableSet ((fun t ↦ y + R • t) '' S) :=
      ((Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft y)).measurableEmbedding
        |>.measurableSet_image.mpr hSm
    have h_chg : R ^ n * ∫ z in S, ‖fderiv ℝ u (y + R • z)‖ ^ p ∂μ =
        ∫ z in (fun t ↦ y + R • t) '' S, ‖fderiv ℝ u z‖ ^ p ∂μ := by
      rw [← integral_indicator hSm, ← integral_indicator hT_meas]
      have hcomp : (fun z ↦ S.indicator (fun t ↦ ‖fderiv ℝ u (y + R • t)‖ ^ p) z) =
          fun z ↦ ((fun t ↦ y + R • t) '' S).indicator
            (fun t ↦ ‖fderiv ℝ u t‖ ^ p) (y + R • z) := by
        ext z; by_cases hz : z ∈ S
        · simp [hz, show y + R • z ∈ (fun t ↦ y + R • t) '' S from ⟨z, hz, rfl⟩]
        · simp [hz, show y + R • z ∉ (fun t ↦ y + R • t) '' S from fun ⟨t, ht, hteq⟩ ↦
            hz ((smul_right_injective _ hR.ne' (add_left_cancel hteq)) ▸ ht)]
      rw [hcomp, Measure.integral_comp_smul_of_nonneg μ
        (fun z ↦ ((fun t ↦ y + R • t) '' S).indicator (fun t ↦ ‖fderiv ℝ u t‖ ^ p) (y + z)) R
        (hR := hR.le), finrank_euclideanSpace_fin, smul_eq_mul,
        integral_add_left_eq_self (μ := μ)
          (fun z ↦ ((fun t ↦ y + R • t) '' S).indicator (fun t ↦ ‖fderiv ℝ u t‖ ^ p) z) y,
        ← mul_assoc, mul_inv_cancel₀ (pow_pos hR n).ne', one_mul]
    calc (R⁻¹) ^ p * R ^ n * ∫ z in S, ‖fderiv ℝ v z‖ ^ p ∂μ
        = ((R⁻¹) ^ p * R ^ p) * (R ^ n * ∫ z in S, ‖fderiv ℝ u (y + R • z)‖ ^ p ∂μ) := by
          rw [h_inner]; ring
      _ = _ := by rw [h_chg, ← Real.mul_rpow (inv_nonneg.mpr hR.le) hR.le, inv_mul_cancel₀ hR.ne',
          Real.one_rpow, one_mul]
  have himg_ball : (fun t ↦ y + R • t) '' ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) =
      ball y (5 / 4 * R) := by
    ext z; simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]; constructor
    · rintro ⟨t, ht, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      nlinarith
    · intro hz; refine ⟨R⁻¹ • (z - y), ?_, by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
        add_sub_cancel]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
  have himg_ann : (fun t ↦ y + R • t) '' U_ann = ball y (2 * R) \ closedBall y R := by
    ext z; constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [mem_ball, dist_zero_right] at ht1; rw [mem_closedBall, dist_zero_right] at ht2
      exact ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR]; nlinarith, fun h ↦ ht2 (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hR] at h; nlinarith)⟩
    · rintro ⟨hz1, hz2⟩
      rw [mem_ball, dist_eq_norm] at hz1; rw [mem_closedBall, dist_eq_norm] at hz2
      refine ⟨R⁻¹ • (z - y), ⟨?_, ?_⟩, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR.ne',
        one_smul, add_sub_cancel]⟩
      · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hR)]
        exact fun h ↦ hz2 (((inv_mul_le_iff₀ hR).mp h).trans_eq (mul_one R))
  set z₁ : EuclideanSpace ℝ (Fin n) := R⁻¹ • (x - y)
  have hz₁_in : z₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hxy' : ‖x - y‖ ≤ 5 / 4 * R := by simpa [mem_closedBall, dist_eq_norm] using hxy
    exact (inv_mul_le_iff₀ hR).mpr (by linarith)
  have hw_diff : w z₁ - w 0 = u x - u y := by
    have hχz₁ : χ z₁ = 1 := hχ_one hz₁_in
    have hχ0 : χ 0 = 1 := hχ_one (by rw [mem_closedBall, dist_self]; norm_num)
    dsimp only [w, v, z₁]
    rw [hχz₁, hχ0, one_mul, one_mul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel,
      smul_zero, add_zero]; ring
  set E_rhs : ℝ := (∫ z in ball y (5 / 4 * R), ‖fderiv ℝ u z‖ ^ p ∂μ) +
    C_cut * (∫ z in ball y (2 * R) \ closedBall y R, ‖fderiv ℝ u z‖ ^ p ∂μ)
  have hE_rhs0 : 0 ≤ E_rhs := add_nonneg (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) p) (mul_nonneg hC_cut (setIntegral_nonneg
      (isOpen_ball.sdiff isClosed_closedBall).measurableSet
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
  have hw_E_scaled : (R⁻¹) ^ p * R ^ n * ∫ z, ‖fderiv ℝ w z‖ ^ p ∂μ ≤ E_rhs := calc
    _ ≤ (R⁻¹) ^ p * R ^ n * ((∫ z in ball 0 (5 / 4), ‖fderiv ℝ v z‖ ^ p ∂μ) +
          C_cut * ∫ z in U_ann, ‖fderiv ℝ v z‖ ^ p ∂μ) :=
        mul_le_mul_of_nonneg_left hw_energy (by positivity)
    _ = ((R⁻¹) ^ p * R ^ n * ∫ z in ball 0 (5 / 4), ‖fderiv ℝ v z‖ ^ p ∂μ) +
          C_cut * ((R⁻¹) ^ p * R ^ n * ∫ z in U_ann, ‖fderiv ℝ v z‖ ^ p ∂μ) := by ring
    _ = E_rhs := by
        rw [hcov_set _ isOpen_ball.measurableSet (ball_subset_ball (by norm_num)), himg_ball,
          hcov_set _ (isOpen_ball.sdiff isClosed_closedBall).measurableSet
            (sdiff_subset.trans (ball_subset_ball (by norm_num))), himg_ann]
  set E_w : ℝ := ∫ z, ‖fderiv ℝ w z‖ ^ p ∂μ
  have hE_w0 : 0 ≤ E_w := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  by_cases hEw0 : E_w = 0
  · have hEq := (Continuous.ae_eq_iff_eq μ ((hw_cd.continuous_fderiv one_ne_zero).norm.rpow_const
      fun _ ↦ Or.inr hp0.le) continuous_zero).mp ((integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hw_int_all).mp hEw0)
    have hz : ∀ z, fderiv ℝ w z = 0 := fun z ↦ by
      simpa [Real.rpow_eq_zero (norm_nonneg _) hp0.ne'] using congrFun hEq z
    rw [← hw_diff, is_const_of_fderiv_eq_zero (hw_cd.differentiable one_ne_zero) hz z₁ 0, sub_self,
      abs_zero]
    exact mul_nonneg (mul_nonneg (euclideanDpConst_pos hn0 hp).le (Real.rpow_nonneg hE_rhs0 _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · have hEw_pos : 0 < E_w := lt_of_le_of_ne hE_w0 (Ne.symm hEw0)
    set c_s : ℝ := E_w ^ (1 / p); have hc_s : 0 < c_s := Real.rpow_pos_of_pos hEw_pos _
    let w' : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ c_s⁻¹ * w z
    have hw'_E : ∫ z, ‖fderiv ℝ w' z‖ ^ p ∂μ ≤ 1 := by
      have hfd : ∀ z, ‖fderiv ℝ w' z‖ = c_s⁻¹ * ‖fderiv ℝ w z‖ := fun z ↦ by
        change ‖fderiv ℝ (c_s⁻¹ • w) z‖ = _
        rw [fderiv_const_smul (hw_cd.differentiable one_ne_zero z), norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hc_s)]
      simp_rw [hfd, Real.mul_rpow (inv_nonneg.mpr hc_s.le) (norm_nonneg _), integral_const_mul]
      rw [Real.inv_rpow hc_s.le, show c_s ^ p = E_w by
        dsimp only [c_s]
        rw [← Real.rpow_mul hEw_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]]
      exact le_of_eq (inv_mul_cancel₀ hEw_pos.ne')
    have hbd := abs_sub_le_euclideanDpConst_mul hn0 hp (contDiff_const.mul hw_cd) hw_cpt.mul_left
      hw'_E z₁ 0
    have hval : |w' z₁ - w' 0| = c_s⁻¹ * |u x - u y| := by
      dsimp only [w']; rw [← mul_sub, hw_diff, abs_mul, abs_of_pos (inv_pos.mpr hc_s)]
    have hnz₁ : ‖z₁ - 0‖ = R⁻¹ * ‖x - y‖ := by
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [hval, hnz₁] at hbd
    have hscale : c_s * (R⁻¹) ^ ((p - (n : ℝ)) / p) ≤ E_rhs ^ (1 / p) := by
      rw [show c_s * (R⁻¹) ^ ((p - (n : ℝ)) / p) = ((R⁻¹) ^ p * R ^ n * E_w) ^ (1 / p) by
        rw [Real.mul_rpow (by positivity) hEw_pos.le,
          Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hR.le) p) (pow_nonneg hR.le n),
          ← Real.rpow_mul (inv_nonneg.mpr hR.le), mul_one_div_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le, Real.inv_rpow hR.le,
          ← Real.rpow_neg hR.le, ← Real.rpow_neg_one R, ← Real.rpow_add hR, mul_comm c_s]
        congr 2; field_simp [hp0.ne']; ring]
      exact Real.rpow_le_rpow (by positivity) hw_E_scaled (by positivity)
    calc |u x - u y| = c_s * (c_s⁻¹ * |u x - u y|) := by field_simp [hc_s.ne']
      _ ≤ c_s * (euclideanDpConst n p * (R⁻¹ * ‖x - y‖) ^ ((p - (n : ℝ)) / p)) :=
          mul_le_mul_of_nonneg_left hbd hc_s.le
      _ = euclideanDpConst n p * (c_s * (R⁻¹) ^ ((p - (n : ℝ)) / p)) *
            ‖x - y‖ ^ ((p - (n : ℝ)) / p) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _)]; ring
      _ ≤ euclideanDpConst n p * E_rhs ^ (1 / p) * ‖x - y‖ ^ ((p - (n : ℝ)) / p) := by
          gcongr; exact (euclideanDpConst_pos hn0 hp).le

/-- **Scale-invariant Euclidean dyadic localization bound.** For every dimension `n ≥ 1`,
exponent `p > n`, and relative error `η > 0`, there exists a scale factor `Λ > 1` such that
every `C^1` function `u` on `ball y r` with `p`-integrable derivative satisfies
`|u x - u y| ≤ (1 + η) * euclideanDpConst n p * (∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p) ^ (1 / p) *
‖x - y‖ ^ ((p - n) / p)` whenever `Λ * ‖x - y‖ < r`. -/
theorem abs_sub_le_euclideanDpConst_mul_dyadic {n : ℕ} {p : ℝ}
    (hn : 0 < n) (hp : (n : ℝ) < p) {η : ℝ} (hη : 0 < η) :
    ∃ Λ > (1 : ℝ), ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (y x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, Λ * ‖x - y‖ < r → 0 < r →
      ContDiffOn ℝ 1 u (ball y r) →
      IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ p) (ball y r) MeasureTheory.volume →
      |u x - u y| ≤ (1 + η) * euclideanDpConst n p *
        (∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂MeasureTheory.volume) ^ (1 / p) *
        ‖x - y‖ ^ ((p - (n : ℝ)) / p) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  by_cases hn1 : n = 1
  · subst hn1; refine ⟨3, by norm_num, fun u y x r hΛ _ hu hint ↦ ?_⟩
    have h1 := abs_sub_le_euclideanDpConst_one_of_ball (by simpa using hp) hu hint
      (by rw [mem_ball, dist_eq_norm]; linarith [norm_nonneg (x - y)])
    have hbase : 0 ≤ euclideanDpConst 1 p * (∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂μ) ^ (1 / p) *
        ‖x - y‖ ^ ((p - ((1 : ℕ) : ℝ)) / p) := mul_nonneg (mul_nonneg
      (euclideanDpConst_pos one_pos hp).le (Real.rpow_nonneg (setIntegral_nonneg
        isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _))
      (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨C_cut, hC_cut, hcut⟩ := exists_cutoff_annulus_abs_sub_le hn2 hp
    have hpow_gt : 1 < (1 + η) ^ p := Real.one_lt_rpow (by linarith) hp0
    obtain ⟨K, hK⟩ := exists_nat_gt (C_cut / ((1 + η) ^ p - 1))
    set K' : ℕ := max K 1; have hK'_pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right K 1)
    have hK'_bound : 1 + C_cut / (K' : ℝ) ≤ (1 + η) ^ p := by
      have h1 : C_cut / (K' : ℝ) ≤ (1 + η) ^ p - 1 := (div_le_iff₀ (Nat.cast_pos.mpr hK'_pos)).mpr
        (by have := (div_lt_iff₀ (sub_pos.mpr hpow_gt)).mp
              (hK.trans_le (Nat.cast_le.mpr (le_max_left K 1))); linarith)
      linarith
    refine ⟨(2 : ℝ) ^ (K' + 2), by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (K' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith, fun u y x r hΛ _ hu hint ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, abs_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (euclideanDpConst_pos hn hp).le)
        (Real.rpow_nonneg (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) p) _)) (Real.rpow_nonneg le_rfl _)
    set s : ℝ := ‖x - y‖; have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
      ball y (2 ^ (k + 2) * s) \ closedBall y (2 ^ (k + 1) * s)
    have hA_sub : ∀ k ∈ Finset.range K', A k ⊆ ball y r := fun k hk z hz ↦ by
      rw [Finset.mem_range] at hk
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 2 ≤ K' + 2)
      exact mem_ball.mpr (by nlinarith [mem_ball.mp hz.1])
    have hA_disj : PairwiseDisjoint (Finset.range K' : Set ℕ) A := by
      have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (A i) (A j) := fun {i j} hlt ↦
        disjoint_left.mpr fun z hzi hzj ↦ by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : i + 2 ≤ j + 1)
          exact hzj.2 (mem_closedBall.mpr (by nlinarith [mem_ball.mp hzi.1]))
      intro i _ j _ hij; rcases lt_or_gt_of_ne hij with h | h
      · exact hlt_disj h
      · exact (hlt_disj h).symm
    set E_tot : ℝ := ∫ z in ball y r, ‖fderiv ℝ u z‖ ^ p ∂μ
    have hE_tot : 0 ≤ E_tot := setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p
    have hsum_le : ∑ k ∈ Finset.range K', ∫ z in A k, ‖fderiv ℝ u z‖ ^ p ∂μ ≤ E_tot := by
      rw [← integral_biUnion_finset (Finset.range K')
        (fun _ _ ↦ (isOpen_ball.sdiff isClosed_closedBall).measurableSet) hA_disj
        (fun k hk ↦ hint.mono_set (hA_sub k hk))]
      exact setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Eventually.of_forall (iUnion₂_subset hA_sub))
    have hex_k : ∃ k ∈ Finset.range K', ∫ z in A k, ‖fderiv ℝ u z‖ ^ p ∂μ ≤ E_tot / (K' : ℝ) := by
      by_contra hno; push Not at hno
      have hsum_gt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK'_pos.ne') hno
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_pos.mpr hK'_pos).ne'] at hsum_gt; linarith
    obtain ⟨k, hk, hk_bd⟩ := hex_k; rw [Finset.mem_range] at hk
    set R : ℝ := 2 ^ (k + 1) * s; have hR : 0 < R := by positivity
    have hball_sub : ball y (5 / 2 * R) ⊆ ball y r := fun z hz ↦ by
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 1 ≤ K')
      have hpow2 : (2 : ℝ) ^ (K' + 2) = 4 * (2 : ℝ) ^ K' := by ring
      exact mem_ball.mpr (by dsimp only [R] at hz; nlinarith [mem_ball.mp hz])
    have hx_in : x ∈ closedBall y (5 / 4 * R) := by
      rw [mem_closedBall, dist_eq_norm]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k + 1)
      dsimp only [R]; nlinarith
    have hbd := hcut u y x hR (hu.mono hball_sub) hx_in
    have hAeq : ball y (2 * R) \ closedBall y R = A k := by dsimp only [A, R]; congr 2; ring
    have hE_le : (∫ z in ball y (5 / 4 * R), ‖fderiv ℝ u z‖ ^ p ∂μ) +
        C_cut * (∫ z in ball y (2 * R) \ closedBall y R, ‖fderiv ℝ u z‖ ^ p ∂μ) ≤
        (1 + η) ^ p * E_tot := by
      have h1 : ∫ z in ball y (5 / 4 * R), ‖fderiv ℝ u z‖ ^ p ∂μ ≤ E_tot :=
        setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (Eventually.of_forall ((ball_subset_ball (by linarith)).trans hball_sub))
      rw [hAeq]
      calc _ ≤ E_tot + C_cut * (E_tot / (K' : ℝ)) := by nlinarith
        _ = (1 + C_cut / (K' : ℝ)) * E_tot := by ring
        _ ≤ (1 + η) ^ p * E_tot := mul_le_mul_of_nonneg_right hK'_bound hE_tot
    have hrpow_le : ((∫ z in ball y (5 / 4 * R), ‖fderiv ℝ u z‖ ^ p ∂μ) +
        C_cut * (∫ z in ball y (2 * R) \ closedBall y R, ‖fderiv ℝ u z‖ ^ p ∂μ)) ^ (1 / p) ≤
        (1 + η) * E_tot ^ (1 / p) := by
      have h0 : 0 ≤ (∫ z in ball y (5 / 4 * R), ‖fderiv ℝ u z‖ ^ p ∂μ) +
          C_cut * (∫ z in ball y (2 * R) \ closedBall y R, ‖fderiv ℝ u z‖ ^ p ∂μ) :=
        add_nonneg (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) p) (mul_nonneg hC_cut (setIntegral_nonneg
            (isOpen_ball.sdiff isClosed_closedBall).measurableSet fun _ _ ↦
              Real.rpow_nonneg (norm_nonneg _) p))
      calc _ ≤ ((1 + η) ^ p * E_tot) ^ (1 / p) := Real.rpow_le_rpow h0 hE_le (by positivity)
        _ = (1 + η) * E_tot ^ (1 / p) := by
            rw [Real.mul_rpow (by positivity) hE_tot, ← Real.rpow_mul (by linarith),
              mul_one_div_cancel hp0.ne', Real.rpow_one]
    calc |u x - u y| ≤ euclideanDpConst n p * ((1 + η) * E_tot ^ (1 / p)) *
            s ^ ((p - (n : ℝ)) / p) := hbd.trans (by gcongr; exact (euclideanDpConst_pos hn hp).le)
      _ = _ := by ring

end EuclideanLocalization

end Bundle.ContMDiffRiemannianMetric

end
