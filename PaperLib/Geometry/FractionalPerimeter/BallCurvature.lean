module

public import PaperLib.Geometry.FractionalPerimeter.MeanCurvature

import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fractional Mean Curvature of Euclidean Balls and Divergence at `s ≥ 1`

This module proves explicit constancy, strict positivity, and `r ^ (-s)` scaling of the nonlocal
`s`-mean curvature `fractionalMeanCurvature s` on open and closed Euclidean balls in `ℝⁿ`
(`2 ≤ n`, `0 < s < 1`), together with divergence of the principal-value integral on the unit ball
when `1 ≤ s` (`not_hasFractionalMeanCurvatureAt_unitBall_of_one_le`).

## Main declarations

* `TauCeti.PDE.fractionalMeanCurvature_unitBall_pos`: strict positivity of
  `fractionalMeanCurvature s (ball 0 1) x` for `x ∈ sphere 0 1` (`2 ≤ n`, `0 < s < 1`).
* `TauCeti.PDE.unitBallFractionalMeanCurvature`,
  `TauCeti.PDE.unitBallFractionalMeanCurvature_pos`: canonical positive unit-ball nonlocal
  curvature constant `c_{n,s} > 0`.
* `TauCeti.PDE.fractionalMeanCurvature_ball_eq_const`,
  `TauCeti.PDE.fractionalMeanCurvature_ball_pos`,
  `TauCeti.PDE.fractionalMeanCurvature_closedBall_eq_const`,
  `TauCeti.PDE.fractionalMeanCurvature_closedBall_pos`: constancy, `r ^ (-s)` scaling, and
  strict positivity of `fractionalMeanCurvature` on Euclidean balls (`2 ≤ n`, `0 < s < 1`,
  `0 < r`).
* `TauCeti.PDE.not_hasFractionalMeanCurvatureAt_unitBall_of_one_le`: divergence of the
  truncated principal-value integral on the unit ball when `1 ≤ s`.

## References

* Vesa Julin, Giampiero Palatucci, *A counterexample to the fractional Michael-Simon
  inequality*, arXiv:2610.27973 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

namespace TauCeti.PDE

section BallCurvature

variable {n : ℕ}

private lemma nontrivial_euclid_pos {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, by omega⟩) h⟩

private lemma norm_euclid_single_one {m : ℕ} (i : Fin m) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  simp

private lemma volume_sphere_eq_zero (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere c r) = 0 := by
  have := nontrivial_euclid_pos hn
  exact Measure.addHaar_sphere volume c r

private lemma ball_ae_eq_closedBall (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (Metric.ball c r : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] Metric.closedBall c r := by
  have := nontrivial_euclid_pos hn
  have hdiff : Metric.closedBall c r \ Metric.ball c r = Metric.sphere c r :=
    closedBall_sdiff_ball
  refine eventuallyEqSet_iff.mpr ?_
  filter_upwards [compl_mem_ae_iff.mpr (hdiff ▸ volume_sphere_eq_zero hn c r)] with x hx
  exact ⟨fun h ↦ Metric.ball_subset_closedBall h, fun hcb ↦ by_contra fun hnb ↦ hx ⟨hcb, hnb⟩⟩

/-- Point reflection `y ↦ 2 • p - y` about `p` as an affine isometry equivalence of `ℝⁿ`. -/
private def pointRefl (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (AffineIsometryEquiv.vaddConst ℝ (-p)).trans
    ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ p))

private lemma pointRefl_apply (p y : EuclideanSpace ℝ (Fin n)) :
    pointRefl p y = (2 : ℝ) • p - y := by
  change -(y + -p) + p = (2 : ℝ) • p - y
  rw [two_smul]; abel

/-- Truncated nonlocal curvature of the unit ball `ball 0 1` at `x ∈ sphere 0 1` equals the positive
integral `∫ y in (ball x ε)ᶜ, ({y | ⟪x, y⟫_ℝ < 1} \ ball 0 1).indicator 2 y / ‖x - y‖^(n+s)`. -/
private lemma fractionalMeanCurvatureTrunc_unitBall_eq_cusp (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun y ↦ ({z | ⟪x, z⟫_ℝ < 1} \ Metric.ball 0 1).indicator (fun _ ↦ (2 : ℝ)) y /
        ‖x - y‖ ^ ((n : ℝ) + s))
      (Metric.ball x ε)ᶜ volume ∧
    fractionalMeanCurvatureTrunc s (Metric.ball 0 1) ε x =
      ∫ y in (Metric.ball x ε)ᶜ,
        ({z | ⟪x, z⟫_ℝ < 1} \ Metric.ball 0 1).indicator (fun _ ↦ (2 : ℝ)) y /
          ‖x - y‖ ^ ((n : ℝ) + s) := by
  have := nontrivial_euclid_pos hn
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx_ne : x ≠ 0 := by intro h; rw [h, norm_zero] at hx_norm; norm_num at hx_norm
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  let Hp : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪x, z⟫_ℝ < 1}
  have hB_sub_H : B₁ ⊆ Hp := fun y hy ↦
    (real_inner_le_norm x y).trans_lt (by rw [hx_norm, one_mul]; exact mem_ball_zero_iff.mp hy)
  have hH_trunc_zero : fractionalMeanCurvatureTrunc s Hp ε x = 0 := by
    let R := pointRefl x
    have hpres : MeasurePreserving R volume volume := R.measurePreserving
    have hemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
    have hpre : R ⁻¹' (Metric.ball x ε)ᶜ = (Metric.ball x ε)ᶜ := by
      ext y
      simp only [R, mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm, pointRefl_apply,
        show (2 : ℝ) • x - y - x = -(y - x) by rw [two_smul]; abel, norm_neg]
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (Hpᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Hp.indicator (fun _ ↦ (1 : ℝ)) y) /
        ‖x - y‖ ^ ((n : ℝ) + s)
    have hchg0 : ∫ y in (Metric.ball x ε)ᶜ, g y = ∫ y in R ⁻¹' (Metric.ball x ε)ᶜ, g (R y) :=
      (hpres.setIntegral_preimage_emb hemb g (Metric.ball x ε)ᶜ).symm
    rw [hpre] at hchg0
    have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) {y | ⟪y, x⟫_ℝ = 1} = 0 :=
      Measure.addHaar_setOf_inner_eq volume hx_ne 1
    have hae : (fun y ↦ g (R y)) =ᵐ[volume.restrict (Metric.ball x ε)ᶜ] fun y ↦ -g y := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with y hy
      have hinner_R : ⟪x, R y⟫_ℝ = 2 - ⟪x, y⟫_ℝ := by
        rw [pointRefl_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hx_norm, one_pow, mul_one]
      have hnorm_R : ‖x - R y‖ = ‖x - y‖ := by
        rw [pointRefl_apply, show x - ((2 : ℝ) • x - y) = y - x by rw [two_smul]; abel,
          norm_sub_rev]
      have hne1 : ⟪x, y⟫_ℝ ≠ 1 := by
        intro h1; apply hy; rwa [real_inner_comm]
      dsimp only [g]; rw [hnorm_R]
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hmH : y ∈ Hp := hlt
        have hnmR : R y ∉ Hp := by simp only [Hp, mem_ofPred_eq, hinner_R, not_lt]; linarith
        simp only [mem_compl_iff, hmH, not_true_eq_false, indicator_of_notMem, indicator_of_mem,
          hnmR, not_false_eq_true]
        ring
      · have hnmH : y ∉ Hp := not_lt.mpr hgt.le
        have hmR : R y ∈ Hp := by simp only [Hp, mem_ofPred_eq, hinner_R]; linarith
        simp only [mem_compl_iff, hnmH, not_false_eq_true, indicator_of_mem, indicator_of_notMem,
          hmR, not_true_eq_false]
        ring
    have hneg : ∫ y in (Metric.ball x ε)ᶜ, g y = -∫ y in (Metric.ball x ε)ᶜ, g y :=
      hchg0.trans ((integral_congr_ae hae).trans (integral_neg g))
    rw [fractionalMeanCurvatureTrunc_def]
    change ∫ y in (Metric.ball x ε)ᶜ, g y = 0
    linarith
  have hH_meas : MeasurableSet Hp :=
    measurableSet_lt ((continuous_const.inner continuous_id).measurable) measurable_const
  have hint_base : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (-((n : ℝ) + s)))
      (Metric.ball x ε)ᶜ volume := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x
    have hemb := (MeasurableEquiv.addRight x :
      EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
    have hsub : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)ᶜ ⊆
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ε / 2))ᶜ := fun z hz ↦ by
      simp only [mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt, not_le] at hz ⊢
      linarith
    have hint0 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-((n : ℝ) + s)))
        (Metric.ball 0 ε)ᶜ volume := by
      refine IntegrableOn.mono_set ?_ hsub
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (half_pos hε), hfin]; linarith
    have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x) ⁻¹' (Metric.ball x ε)ᶜ =
        (Metric.ball 0 ε)ᶜ := by ext z; simp [mem_ball]
    rw [← hpres.integrableOn_comp_preimage hemb, hpre]
    exact hint0.congr_fun (fun z _ ↦ by simp [norm_neg]) measurableSet_ball.compl
  have hint_set : ∀ {S : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet S →
      IntegrableOn
        (fun y ↦ (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y - S.indicator (fun _ ↦ (1 : ℝ)) y) /
          ‖x - y‖ ^ ((n : ℝ) + s)) (Metric.ball x ε)ᶜ volume := fun {S} hS ↦ by
    refine hint_base.mono'
      ((((measurable_const.indicator hS.compl).sub (measurable_const.indicator hS)).div
        (((continuous_const.sub continuous_id).norm.measurable).pow_const _))
        |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy_pos : 0 < ‖x - y‖ := by
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      exact lt_of_lt_of_le hε hy
    have habs : |Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y - S.indicator (fun _ ↦ (1 : ℝ)) y| = 1 := by
      by_cases hyS : y ∈ S <;> simp [hyS]
    rw [norm_div, Real.norm_eq_abs, habs,
      Real.norm_of_nonneg (Real.rpow_nonneg hxy_pos.le _), one_div, ← Real.rpow_neg hxy_pos.le]
  have hint_ind : IntegrableOn
      (fun y ↦ (Hp \ B₁).indicator (fun _ ↦ (2 : ℝ)) y / ‖x - y‖ ^ ((n : ℝ) + s))
      (Metric.ball x ε)ᶜ volume := by
    refine (hint_base.const_mul 2).mono'
      (((measurable_const.indicator (hH_meas.diff measurableSet_ball)).div
        (((continuous_const.sub continuous_id).norm.measurable).pow_const _))
        |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy_pos : 0 < ‖x - y‖ := by
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      exact lt_of_lt_of_le hε hy
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hxy_pos.le _), div_eq_mul_inv,
      ← Real.rpow_neg hxy_pos.le]
    by_cases hm : y ∈ Hp \ B₁ <;> simp [hm, Real.rpow_nonneg hxy_pos.le]
  refine ⟨hint_ind, ?_⟩
  rw [← sub_zero (fractionalMeanCurvatureTrunc s B₁ ε x), ← hH_trunc_zero,
    fractionalMeanCurvatureTrunc_def, fractionalMeanCurvatureTrunc_def,
    ← integral_sub (hint_set measurableSet_ball) (hint_set hH_meas)]
  refine setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
  change ((B₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) y - B₁.indicator (fun _ ↦ (1 : ℝ)) y) /
      ‖x - y‖ ^ ((n : ℝ) + s)) -
    ((Hpᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Hp.indicator (fun _ ↦ (1 : ℝ)) y) /
      ‖x - y‖ ^ ((n : ℝ) + s)) =
    (Hp \ B₁).indicator (fun _ ↦ (2 : ℝ)) y / ‖x - y‖ ^ ((n : ℝ) + s)
  rw [← sub_div]
  congr 1
  by_cases hyB : y ∈ B₁
  · have hyH : y ∈ Hp := hB_sub_H hyB
    have hnm : y ∉ Hp \ B₁ := fun h : y ∈ Hp \ B₁ ↦ h.2 hyB
    rw [indicator_of_notMem (notMem_compl_iff.mpr hyB), indicator_of_mem hyB,
      indicator_of_notMem (notMem_compl_iff.mpr hyH), indicator_of_mem hyH,
      indicator_of_notMem hnm]
    ring
  · by_cases hyH : y ∈ Hp
    · have hm : y ∈ Hp \ B₁ := ⟨hyH, hyB⟩
      rw [indicator_of_mem (mem_compl hyB), indicator_of_notMem hyB,
        indicator_of_notMem (notMem_compl_iff.mpr hyH), indicator_of_mem hyH,
        indicator_of_mem hm]
      ring
    · have hnm : y ∉ Hp \ B₁ := fun h : y ∈ Hp \ B₁ ↦ hyH h.1
      rw [indicator_of_mem (mem_compl hyB), indicator_of_notMem hyB,
        indicator_of_mem (mem_compl hyH), indicator_of_notMem hyH,
        indicator_of_notMem hnm]
      ring

/-- Strict positivity of the nonlocal `s`-mean curvature at every boundary point of the unit ball
`ball 0 1 ⊆ ℝⁿ` (`2 ≤ n`, `0 < s < 1`). -/
public theorem fractionalMeanCurvature_unitBall_pos (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < fractionalMeanCurvature s (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) x := by
  have := nontrivial_euclid_pos (by omega : 1 ≤ n)
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hB₁_smooth : IsSmoothBoundedDomain B₁ := by
    have hcb := isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
    simpa [B₁, interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] using
      hcb.isSmoothBoundedDomain_interior
  have hx_fr : x ∈ frontier B₁ := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]; exact hx
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  let H : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪x, z⟫_ℝ < 1}
  let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball ((-3 : ℝ) • x) (1 / 2)
  have hW_sub_HB : W ⊆ H \ B₁ := fun y hy ↦ by
    have hy_dist : ‖y - (-3 : ℝ) • x‖ < 1 / 2 := by simpa [W, mem_ball, dist_eq_norm] using hy
    have h3x_norm : ‖(-3 : ℝ) • x‖ = 3 := by rw [norm_smul, hx_norm]; norm_num
    have hy_gt : 2 < ‖y‖ := by
      have htri : ‖(-3 : ℝ) • x‖ ≤ ‖y‖ + ‖(-3 : ℝ) • x - y‖ := by
        simpa using norm_add_le y ((-3 : ℝ) • x - y)
      rw [norm_sub_rev] at htri; linarith
    have hy_inner : ⟪x, y⟫_ℝ < 1 := by
      have h1 : ⟪x, y - (-3 : ℝ) • x⟫_ℝ ≤ ‖x‖ * ‖y - (-3 : ℝ) • x‖ := real_inner_le_norm _ _
      rw [hx_norm, one_mul, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one] at h1
      linarith
    exact ⟨hy_inner, fun hb ↦ by linarith [mem_ball_zero_iff.mp hb]⟩
  have h4x : ‖x - (-3 : ℝ) • x‖ = 4 := by
    rw [show x - (-3 : ℝ) • x = (4 : ℝ) • x by
      calc x - (-3 : ℝ) • x = (1 : ℝ) • x - (-3 : ℝ) • x := by rw [one_smul]
        _ = (4 : ℝ) • x := by rw [← sub_smul]; norm_num,
      norm_smul, hx_norm]; norm_num
  have hW_sub_compl : ∀ ε : ℝ, ε ≤ 1 → W ⊆ (Metric.ball x ε)ᶜ := fun ε hε y hy ↦ by
    have hy_dist : ‖y - (-3 : ℝ) • x‖ < 1 / 2 := by simpa [W, mem_ball, dist_eq_norm] using hy
    have htri := norm_sub_le_norm_sub_add_norm_sub x y ((-3 : ℝ) • x)
    rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt]; linarith
  have hW_upper : ∀ y ∈ W, ‖x - y‖ ≤ 5 := fun y hy ↦ by
    have hy_dist : ‖y - (-3 : ℝ) • x‖ < 1 / 2 := by simpa [W, mem_ball, dist_eq_norm] using hy
    have htri := norm_sub_le_norm_sub_add_norm_sub x ((-3 : ℝ) • x) y
    rw [norm_sub_rev ((-3 : ℝ) • x) y] at htri; linarith
  let c₀ : ℝ := 2 * (5 : ℝ) ^ (-((n : ℝ) + s)) * volume.real W
  have hc₀_pos : 0 < c₀ := by
    have hvol_pos : 0 < volume.real W :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by positivity)).ne'
        measure_ball_ne_top
    positivity
  have htrunc_ge : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c₀ ≤ fractionalMeanCurvatureTrunc s B₁ ε x := fun ε hε hε1 ↦ by
    obtain ⟨hint_ind, htrunc_eq⟩ :=
      fractionalMeanCurvatureTrunc_unitBall_eq_cusp (by omega) hs0 hx hε
    have hW_sub := hW_sub_compl ε hε1
    rw [htrunc_eq]
    have hge_W : ∫ _ in W, (2 : ℝ) * (5 : ℝ) ^ (-((n : ℝ) + s)) ≤
        ∫ y in (Metric.ball x ε)ᶜ,
          (H \ B₁).indicator (fun _ ↦ (2 : ℝ)) y / ‖x - y‖ ^ ((n : ℝ) + s) := by
      refine (setIntegral_mono_on (integrableOn_const (hs := measure_ball_ne_top))
        (hint_ind.mono_set hW_sub) measurableSet_ball fun y hyW ↦ ?_).trans
        (setIntegral_mono_set hint_ind
          (ae_of_all _ fun y ↦ div_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_two) y)
            (Real.rpow_nonneg (norm_nonneg _) _)) hW_sub.eventuallySubset)
      rw [indicator_of_mem (hW_sub_HB hyW), div_eq_mul_inv]
      have hxy_pos : 0 < ‖x - y‖ := by
        have hmem := hW_sub hyW
        rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hmem
        exact lt_of_lt_of_le hε hmem
      rw [← Real.rpow_neg hxy_pos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hxy_pos (hW_upper y hyW) (by linarith)) zero_le_two
    simpa [c₀, setIntegral_const, smul_eq_mul, mul_comm] using hge_W
  have htend := hasFractionalMeanCurvatureAt_of_isSmoothBoundedDomain hn hs0 hs1 hB₁_smooth hx_fr
  rw [hasFractionalMeanCurvatureAt_iff] at htend
  exact hc₀_pos.trans_le (ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩ using htrunc_ge ε hε0 hε1.le))

/-- Canonical positive nonlocal curvature constant `c_{n,s} > 0` of the unit ball `ball 0 1 ⊆ ℝⁿ`:
`unitBallFractionalMeanCurvature n s = fractionalMeanCurvature s (ball 0 1) e₀`. -/
public def unitBallFractionalMeanCurvature (n : ℕ) (s : ℝ) : ℝ :=
  if h : 1 ≤ n then
    fractionalMeanCurvature s (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (EuclideanSpace.single ⟨0, by omega⟩ 1)
  else 0

/-- Unfolding lemma for `unitBallFractionalMeanCurvature`. -/
public theorem unitBallFractionalMeanCurvature_def (n : ℕ) (s : ℝ) :
    unitBallFractionalMeanCurvature n s =
      if h : 1 ≤ n then
        fractionalMeanCurvature s (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
          (EuclideanSpace.single ⟨0, by omega⟩ 1)
      else 0 := by
  rw [unitBallFractionalMeanCurvature]

/-- Strict positivity of `unitBallFractionalMeanCurvature n s` for `2 ≤ n` and `0 < s < 1`. -/
public theorem unitBallFractionalMeanCurvature_pos (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    0 < unitBallFractionalMeanCurvature n s := by
  rw [unitBallFractionalMeanCurvature_def]
  split_ifs with h1
  · refine fractionalMeanCurvature_unitBall_pos hn hs0 hs1 ?_
    rw [mem_sphere_zero_iff_norm, norm_euclid_single_one]
  · omega

/-- Explicit scaling and constancy of `fractionalMeanCurvature` on any Euclidean ball `ball c r`
(`2 ≤ n`, `0 < s < 1`, `0 < r`): for every `x ∈ sphere c r`,
`fractionalMeanCurvature s (ball c r) x = r ^ (-s) * unitBallFractionalMeanCurvature n s`. -/
public theorem fractionalMeanCurvature_ball_eq_const (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere c r) :
    fractionalMeanCurvature s (Metric.ball c r) x =
      r ^ (-s) * unitBallFractionalMeanCurvature n s := by
  have := nontrivial_euclid_pos (by omega : 1 ≤ n)
  let u : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - c)
  have hxc_norm : ‖x - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      hxc_norm, inv_mul_cancel₀ hr.ne']
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_sphere : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_euclid_single_one]
  have hu_eq_e₀ : fractionalMeanCurvature s (Metric.ball 0 1) u =
      unitBallFractionalMeanCurvature n s := by
    rw [unitBallFractionalMeanCurvature_def]
    split_ifs with h1
    · exact fractionalMeanCurvature_eq_on_sphere_of_radial s
        (fun p q hpq ↦ by simp [hpq]) hu_sphere he₀_sphere
    · omega
  have hB₁_smooth : IsSmoothBoundedDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    simpa [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] using
      (isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one)
        |>.isSmoothBoundedDomain_interior
  have hu_fr : u ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]; exact hu_sphere
  have hu_has := hasFractionalMeanCurvatureAt_of_isSmoothBoundedDomain hn hs0 hs1 hB₁_smooth hu_fr
  have hsmul_ball : r • (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = Metric.ball 0 r := by
    ext z
    simp only [Set.mem_smul_set, mem_ball_zero_iff]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨r⁻¹ • z, ?_, smul_inv_smul₀ hr.ne' z⟩⟩
    · rw [← hwz, norm_smul, Real.norm_of_nonneg hr.le]
      calc r * ‖w‖ < r * 1 := (mul_lt_mul_iff_right₀ hr).mpr hw
        _ = r := mul_one r
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
      exact hz
  let T : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    AffineIsometryEquiv.vaddConst ℝ c
  have hT_ball : T '' Metric.ball 0 r = Metric.ball c r := by
    ext z
    simp only [T, AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, mem_image, mem_ball, dist_eq_norm,
      sub_zero]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz, add_sub_cancel_right]; exact hw,
      fun hz ↦ ⟨z - c, hz, sub_add_cancel z c⟩⟩
  have hT_ru : T (r • u) = x := by
    change r • (r⁻¹ • (x - c)) + c = x
    rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
  calc
    fractionalMeanCurvature s (Metric.ball c r) x
        = fractionalMeanCurvature s (T '' Metric.ball 0 r) (T (r • u)) := by rw [hT_ball, hT_ru]
    _ = fractionalMeanCurvature s (Metric.ball 0 r) (r • u) :=
          fractionalMeanCurvature_affineIsometryEquiv_image s T _ _
    _ = fractionalMeanCurvature s (r • Metric.ball 0 1) (r • u) := by rw [hsmul_ball]
    _ = r ^ (-s) * fractionalMeanCurvature s (Metric.ball 0 1) u :=
          fractionalMeanCurvature_smul hr hu_has
    _ = r ^ (-s) * unitBallFractionalMeanCurvature n s := by rw [hu_eq_e₀]

/-- Strict positivity of `fractionalMeanCurvature` at every boundary point of `ball c r`
(`2 ≤ n`, `0 < s < 1`, `0 < r`). -/
public theorem fractionalMeanCurvature_ball_pos (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere c r) :
    0 < fractionalMeanCurvature s (Metric.ball c r) x := by
  rw [fractionalMeanCurvature_ball_eq_const hn hs0 hs1 c hr hx]
  exact mul_pos (Real.rpow_pos_of_pos hr _) (unitBallFractionalMeanCurvature_pos hn hs0 hs1)

/-- Explicit scaling and constancy of `fractionalMeanCurvature` on any closed Euclidean ball
`closedBall c r` (`2 ≤ n`, `0 < s < 1`, `0 < r`). -/
public theorem fractionalMeanCurvature_closedBall_eq_const (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere c r) :
    fractionalMeanCurvature s (Metric.closedBall c r) x =
      r ^ (-s) * unitBallFractionalMeanCurvature n s := by
  rw [← fractionalMeanCurvature_congr_ae s (ball_ae_eq_closedBall (by omega) c r) x]
  exact fractionalMeanCurvature_ball_eq_const hn hs0 hs1 c hr hx

/-- Strict positivity of `fractionalMeanCurvature` at every boundary point of `closedBall c r`
(`2 ≤ n`, `0 < s < 1`, `0 < r`). -/
public theorem fractionalMeanCurvature_closedBall_pos (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere c r) :
    0 < fractionalMeanCurvature s (Metric.closedBall c r) x := by
  rw [fractionalMeanCurvature_closedBall_eq_const hn hs0 hs1 c hr hx]
  exact mul_pos (Real.rpow_pos_of_pos hr _) (unitBallFractionalMeanCurvature_pos hn hs0 hs1)

/-- Divergence of the nonlocal `s`-mean curvature for `1 ≤ s`: at any boundary point
`x ∈ sphere 0 1` of the unit ball `ball 0 1 ⊆ ℝⁿ` (`2 ≤ n`), the principal-value integral diverges
to `+∞` as `ε → 0⁺` whenever `1 ≤ s`, so `HasFractionalMeanCurvatureAt s (ball 0 1) H x` holds for
no `H : ℝ`. -/
public theorem not_hasFractionalMeanCurvatureAt_unitBall_of_one_le (hn : 2 ≤ n)
    {s : ℝ} (hs1 : 1 ≤ s) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (H : ℝ) :
    ¬ HasFractionalMeanCurvatureAt s (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) H x := by
  have := nontrivial_euclid_pos (by omega : 1 ≤ n)
  intro hlim
  rw [hasFractionalMeanCurvatureAt_iff] at hlim
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  let Hp : Set (EuclideanSpace ℝ (Fin n)) := {y | ⟪x, y⟫_ℝ < 1}
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  obtain ⟨e, hex0, helin⟩ := exists_unitNormal_affineIsometryEquiv hn x (-x)
    (by rw [norm_neg, hx_norm])
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  have : Nontrivial E' := nontrivial_euclid_pos (by omega)
  have hfinE' : Module.finrank ℝ E' = n - 1 := finrank_euclideanSpace_fin
  let Q : ℕ → Set (ℝ × E') := fun k ↦
    {q : ℝ × E' | (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖q.2‖ ∧ ‖q.2‖ < (2⁻¹ : ℝ) ^ k ∧
      0 < q.1 ∧ q.1 < (1 / 4 : ℝ) * ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2}
  have hQ_disj : Pairwise (Function.onFun Disjoint Q) := fun i j hij ↦ by
    change Disjoint (Q i) (Q j)
    rw [Set.disjoint_left]
    intro q hqi hqj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (i + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hqi.1, hqj.2.1]
    · have hle : (2⁻¹ : ℝ) ^ i ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hqj.1, hqi.2.1]
  let f_map : EuclideanSpace ℝ (Fin n) → ℝ × E' := fun y ↦ WithLp.ofLp (e y)
  have hf_pres : MeasurePreserving f_map volume volume :=
    (WithLp.volume_preserving_ofLp ℝ E').comp e.measurePreserving
  have hf_emb : MeasurableEmbedding f_map :=
    (WithLp.homeomorphProd 2 ℝ E').measurableEmbedding.comp e.toHomeomorph.measurableEmbedding
  have hey_rel : ∀ y : EuclideanSpace ℝ (Fin n),
      (f_map y).1 = 1 - ⟪x, y⟫_ℝ ∧ ‖x - y‖ ^ 2 = (f_map y).1 ^ 2 + ‖(f_map y).2‖ ^ 2 := fun y ↦ by
    have hey : e y = e.linearIsometryEquiv (y - x) := by
      have hv := e.map_vadd x (y - x)
      rw [vadd_eq_add, sub_add_cancel, vadd_eq_add, hex0, add_zero] at hv; exact hv
    have hinner := e.linearIsometryEquiv.inner_map_map (-x) (y - x)
    have helin' : e.linearIsometryEquiv (-x) = WithLp.toLp 2 ((1 : ℝ), (0 : E')) := helin
    rw [← hey, helin', WithLp.prod_inner_apply] at hinner
    have h1 : (f_map y).1 = ⟪-x, y - x⟫_ℝ := by simpa [f_map] using hinner
    have h1' : ⟪-x, y - x⟫_ℝ = 1 - ⟪x, y⟫_ℝ := by
      rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hx_norm, one_pow]; ring
    have hdist : ‖x - y‖ = ‖e y‖ := by
      rw [← dist_eq_norm, dist_comm, ← e.dist_map, hex0, dist_zero_right]
    have hnsq := WithLp.prod_norm_sq_eq_of_L2 (x := e y)
    rw [Real.norm_eq_abs, sq_abs] at hnsq
    exact ⟨h1.trans h1', by rw [hdist, hnsq]; rfl⟩
  have hQ_geom : ∀ k : ℕ, 2 ≤ k → ∀ y ∈ f_map ⁻¹' Q k,
      y ∈ Hp \ B₁ ∧ (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (2⁻¹ : ℝ) ^ (k - 1) := by
    intro k hk y ⟨hw1, hw2, ht1, ht2⟩
    rcases hey_rel y with ⟨hfst, hnsq⟩
    have hy_Hp : y ∈ Hp := by simp only [Hp, mem_ofPred_eq]; linarith
    have hy_norm_sq : 1 < ‖y‖ ^ 2 := by
      have hdecomp : ‖y‖ ^ 2 = 1 - 2 * (f_map y).1 + ‖x - y‖ ^ 2 := by
        have h := norm_sub_sq_real x y
        rw [hx_norm, one_pow] at h
        linarith
      rw [hdecomp, hnsq]
      have hw_sq : ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 ≤ ‖(f_map y).2‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hw1 2
      have hk_le : (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 / 8 := by
        calc (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 8 := by norm_num
      nlinarith [sq_nonneg (f_map y).1]
    have hy_notB : y ∉ B₁ := by
      rw [mem_ball_zero_iff, not_lt]; nlinarith [norm_nonneg y]
    have hxy_lb : (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖x - y‖ := by
      have : ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [hnsq]; linarith [pow_le_pow_left₀ (by positivity) hw1 2, sq_nonneg (f_map y).1]
      nlinarith [norm_nonneg (x - y)]
    have hxy_ub : ‖x - y‖ ≤ (2⁻¹ : ℝ) ^ (k - 1) := by
      have hpow_rel : (2⁻¹ : ℝ) ^ k = (1 / 2) * (2⁻¹ : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      have ht_ub : (f_map y).1 < (2⁻¹ : ℝ) ^ k := by
        have h0 : 0 ≤ (2⁻¹ : ℝ) ^ (k + 1) := by positivity
        have h1 : (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 ≤ (2⁻¹ : ℝ) ^ (k + 1) := by nlinarith
        have h3 : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ k :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith
      have hsq_ub : ‖x - y‖ ^ 2 ≤ ((2⁻¹ : ℝ) ^ (k - 1)) ^ 2 := by
        rw [hnsq]
        have h1 : (f_map y).1 ^ 2 ≤ ((2⁻¹ : ℝ) ^ k) ^ 2 := sq_le_sq' (by linarith) ht_ub.le
        have h2 : ‖(f_map y).2‖ ^ 2 ≤ ((2⁻¹ : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw2.le 2
        rw [hpow_rel] at h1 h2
        nlinarith
      have hrhs_nn : 0 ≤ (2⁻¹ : ℝ) ^ (k - 1) := by positivity
      nlinarith [norm_nonneg (x - y)]
    exact ⟨⟨hy_Hp, hy_notB⟩, hxy_lb, hxy_ub⟩
  let ω' : ℝ := volume.real (Metric.ball (0 : E') 1)
  have hω'_pos : 0 < ω' :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E') zero_lt_one).ne'
      measure_ball_ne_top
  let c_shell : ℝ :=
    ((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) * ω' * (2 : ℝ) ^ (-2 * (n : ℝ) - s - 2)
  have hc_shell_pos : 0 < c_shell := by
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) :=
      Real.one_lt_rpow one_lt_two (by exact_mod_cast (by omega : 0 < n - 1))
    dsimp only [c_shell]
    have hsub_pos : 0 < (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1 := sub_pos.mpr hpow_gt
    positivity
  have hshell_lb : ∀ k : ℕ, 2 ≤ k →
      c_shell ≤ ∫ y in f_map ⁻¹' Q k, (2 : ℝ) * ‖x - y‖ ^ (-((n : ℝ) + s)) := fun k hk ↦ by
    let r_k : ℝ := (2⁻¹ : ℝ) ^ k
    have hrk_pos : 0 < r_k := by positivity
    let A_w : Set E' := Metric.ball (0 : E') r_k \ Metric.ball (0 : E') (r_k / 2)
    let I_t : Set ℝ := Ioo 0 ((1 / 4 : ℝ) * (r_k / 2) ^ 2)
    have hQ_prod : Q k = I_t ×ˢ A_w := by
      ext ⟨t, w⟩
      have hdiv : (2⁻¹ : ℝ) ^ (k + 1) = r_k / 2 := by
        dsimp only [r_k]; rw [pow_succ]; ring
      dsimp only [Q, I_t, A_w]
      simp only [mem_ofPred_eq, mem_prod, mem_Ioo, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
      rw [hdiv]
      change r_k / 2 ≤ ‖w‖ ∧ ‖w‖ < r_k ∧ 0 < t ∧ t < (1 / 4 : ℝ) * (r_k / 2) ^ 2 ↔
        (0 < t ∧ t < (1 / 4 : ℝ) * (r_k / 2) ^ 2) ∧ ‖w‖ < r_k ∧ r_k / 2 ≤ ‖w‖
      tauto
    have hQ_meas : MeasurableSet (Q k) := by
      rw [hQ_prod]; exact measurableSet_Ioo.prod (measurableSet_ball.diff measurableSet_ball)
    have hvol_ball_E' : ∀ ρ : ℝ, 0 < ρ →
        volume.real (Metric.ball (0 : E') ρ) = ρ ^ (n - 1) * ω' := fun ρ hρ ↦ by
      have hsmul : ρ • Metric.ball (0 : E') 1 = Metric.ball (0 : E') ρ := by
        ext z
        simp only [Set.mem_smul_set, mem_ball_zero_iff]
        refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨ρ⁻¹ • z, ?_, smul_inv_smul₀ hρ.ne' z⟩⟩
        · rw [← hwz, norm_smul, Real.norm_of_nonneg hρ.le]
          calc ρ * ‖w‖ < ρ * 1 := (mul_lt_mul_iff_right₀ hρ).mpr hw
            _ = ρ := mul_one ρ
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_lt_iff₀ hρ, mul_one]
          exact hz
      rw [← hsmul, Measure.real_def, Measure.addHaar_smul_of_nonneg volume hρ.le, hfinE',
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le _), ← Measure.real_def]
    have hvol_Aw : volume.real A_w =
        (1 - (2⁻¹ : ℝ) ^ (n - 1)) * r_k ^ (n - 1) * ω' := by
      have hsub_b : Metric.ball (0 : E') (r_k / 2) ⊆ Metric.ball (0 : E') r_k :=
        Metric.ball_subset_ball (by linarith)
      rw [measureReal_sdiff hsub_b measurableSet_ball (measure_ball_lt_top.ne),
        hvol_ball_E' r_k hrk_pos, hvol_ball_E' (r_k / 2) (half_pos hrk_pos),
        div_eq_mul_inv, mul_pow]
      ring
    have hvol_It : volume.real I_t = (1 / 16 : ℝ) * r_k ^ 2 := by
      have hnn : 0 ≤ (1 / 4 : ℝ) * (r_k / 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hnn]
      ring
    have hvol_pre : volume.real (f_map ⁻¹' Q k) = volume.real I_t * volume.real A_w := by
      rw [Measure.real_def, hf_pres.measure_preimage hQ_meas.nullMeasurableSet, hQ_prod,
        Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
        ← Measure.real_def]
    have hub_val : ∀ y ∈ f_map ⁻¹' Q k,
        (2 : ℝ) * ((2 : ℝ) * r_k) ^ (-((n : ℝ) + s)) ≤
          (2 : ℝ) * ‖x - y‖ ^ (-((n : ℝ) + s)) := fun y hy ↦ by
      rcases hQ_geom k hk y hy with ⟨_, hlb, hub⟩
      have h2rk : (2⁻¹ : ℝ) ^ (k - 1) = 2 * r_k := by
        dsimp only [r_k]
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [h2rk] at hub
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hlb
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hxy_pos hub (by linarith)) zero_le_two
    have hfin_pre : volume (f_map ⁻¹' Q k) ≠ ⊤ := by
      rw [hf_pres.measure_preimage hQ_meas.nullMeasurableSet, hQ_prod, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    have hint_on : IntegrableOn (fun y ↦ (2 : ℝ) * ‖x - y‖ ^ (-((n : ℝ) + s)))
        (f_map ⁻¹' Q k) volume := by
      refine (integrableOn_const (C := (2 : ℝ) * ((2⁻¹ : ℝ) ^ (k + 1)) ^ (-((n : ℝ) + s)))
        (hs := hfin_pre)).mono'
        ((((continuous_const.sub continuous_id).norm.measurable).pow_const _).const_mul 2
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (hQ_meas.preimage hf_emb.measurable)] with y hy
      rcases hQ_geom k hk y hy with ⟨_, hlb, _⟩
      have hlb_pos : 0 < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hlb_pos hlb (by linarith)) zero_le_two
    have hconst_le : ∫ _ in f_map ⁻¹' Q k, (2 : ℝ) * (2 * r_k) ^ (-((n : ℝ) + s)) ≤
        ∫ y in f_map ⁻¹' Q k, (2 : ℝ) * ‖x - y‖ ^ (-((n : ℝ) + s)) :=
      setIntegral_mono_on (integrableOn_const (hs := hfin_pre))
        hint_on (hQ_meas.preimage hf_emb.measurable) hub_val
    rw [setIntegral_const, smul_eq_mul, hvol_pre, hvol_It, hvol_Aw] at hconst_le
    refine le_trans ?_ hconst_le
    have hrk_le1 : r_k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hrk_rpow_ge1 : 1 ≤ r_k ^ (1 - s) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hrk_pos hrk_le1 (by linarith)
    have h2n1 : (1 - (2⁻¹ : ℝ) ^ (n - 1)) =
        ((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ)) := by
      rw [sub_mul, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul,
        Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
    have hrpow_prod : r_k ^ 2 * r_k ^ (n - 1) * (2 * r_k) ^ (-((n : ℝ) + s)) =
        (2 : ℝ) ^ (-((n : ℝ) + s)) * r_k ^ (1 - s) := by
      rw [Real.mul_rpow zero_le_two hrk_pos.le, ← Real.rpow_natCast r_k 2,
        ← Real.rpow_natCast r_k (n - 1), Nat.cast_ofNat]
      have h1 : r_k ^ (2 : ℝ) * r_k ^ ((n - 1 : ℕ) : ℝ) * r_k ^ (-((n : ℝ) + s)) =
          r_k ^ ((2 : ℝ) + ((n - 1 : ℕ) : ℝ) + (-((n : ℝ) + s))) := by
        rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
      have hexp : (2 : ℝ) + ((n - 1 : ℕ) : ℝ) + (-((n : ℝ) + s)) = 1 - s := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      calc
        r_k ^ (2 : ℝ) * r_k ^ ((n - 1 : ℕ) : ℝ) * (2 ^ (-((n : ℝ) + s)) * r_k ^ (-((n : ℝ) + s)))
            = 2 ^ (-((n : ℝ) + s)) *
                (r_k ^ (2 : ℝ) * r_k ^ ((n - 1 : ℕ) : ℝ) * r_k ^ (-((n : ℝ) + s))) := by ring
        _ = 2 ^ (-((n : ℝ) + s)) * r_k ^ (1 - s) := by rw [h1, hexp]
    have hc_eq : (1 / 16 : ℝ) * (((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) *
        (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ))) * ω' * (2 * (2 : ℝ) ^ (-((n : ℝ) + s))) = c_shell := by
      dsimp only [c_shell]
      have hpow2 : (1 / 8 : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) + s)) =
          (2 : ℝ) ^ (-2 * (n : ℝ) - s - 2) := by
        have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by
          rw [Real.rpow_neg zero_le_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          norm_num
        rw [h8, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      calc
        (1 / 16 : ℝ) * (((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) *
            (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ))) * ω' * (2 * (2 : ℝ) ^ (-((n : ℝ) + s)))
          = ((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) * ω' *
              ((1 / 8 : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) + s))) := by
            ring
        _ = c_shell := by rw [hpow2]
    have hrew : (1 / 16 : ℝ) * r_k ^ 2 * ((1 - (2⁻¹ : ℝ) ^ (n - 1)) * r_k ^ (n - 1) * ω') *
        (2 * (2 * r_k) ^ (-((n : ℝ) + s))) = c_shell * r_k ^ (1 - s) := by
      rw [h2n1]
      calc
        (1 / 16 : ℝ) * r_k ^ 2 *
            (((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ)) *
              r_k ^ (n - 1) * ω') * (2 * (2 * r_k) ^ (-((n : ℝ) + s)))
          = ((1 / 16 : ℝ) * (((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) *
              (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ))) * ω' * 2) *
              (r_k ^ 2 * r_k ^ (n - 1) * (2 * r_k) ^ (-((n : ℝ) + s))) := by ring
        _ = ((1 / 16 : ℝ) * (((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) - 1) *
              (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ))) * ω' * (2 * (2 : ℝ) ^ (-((n : ℝ) + s)))) *
              r_k ^ (1 - s) := by rw [hrpow_prod]; ring
        _ = c_shell * r_k ^ (1 - s) := by rw [hc_eq]
    rw [hrew]
    exact le_mul_of_one_le_right hc_shell_pos.le hrk_rpow_ge1
  obtain ⟨N, hN⟩ := exists_nat_gt ((|H| + 1) / c_shell)
  have hev_lt : ∀ᶠ ε : ℝ in 𝓝[>] 0, fractionalMeanCurvatureTrunc s B₁ ε x < |H| + 1 :=
    hlim.eventually (Iio_mem_nhds (by linarith [le_abs_self H]))
  let ε_N : ℝ := (2⁻¹ : ℝ) ^ (N + 3)
  have hεN_pos : 0 < ε_N := by positivity
  obtain ⟨ε, ⟨hε_lt_H, hε_Ioo⟩⟩ :=
    (hev_lt.and (Ioo_mem_nhdsGT hεN_pos)).exists
  rcases hε_Ioo with ⟨hε_pos, hε_lt_N⟩
  have hsum_le : (N : ℝ) * c_shell ≤ fractionalMeanCurvatureTrunc s B₁ ε x := by
    obtain ⟨hint_ind, htrunc_eq⟩ :=
      fractionalMeanCurvatureTrunc_unitBall_eq_cusp (by omega) hs_pos hx hε_pos
    let U_N : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ k ∈ Finset.Ico 2 (N + 2), f_map ⁻¹' Q k
    have hpre_meas : ∀ k, MeasurableSet (f_map ⁻¹' Q k) := fun k ↦ by
      refine MeasurableSet.preimage ?_ hf_emb.measurable
      exact ((measurableSet_le measurable_const measurable_snd.norm).inter
        ((measurableSet_lt measurable_snd.norm measurable_const).inter
          ((measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_const))))
    have hpre_disj : Pairwise (Function.onFun Disjoint fun k ↦ f_map ⁻¹' Q k) :=
      fun i j hij ↦ (hQ_disj hij).preimage f_map
    have hUN_sub : U_N ⊆ (Metric.ball x ε)ᶜ := by
      intro y hy
      rcases mem_iUnion₂.mp hy with ⟨k, hk_mem, hyk⟩
      rw [Finset.mem_Ico] at hk_mem
      rcases hQ_geom k hk_mem.1 y hyk with ⟨_, hlb, _⟩
      have hpow_ge : ε_N ≤ (2⁻¹ : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
      exact hε_lt_N.le.trans (hpow_ge.trans hlb)
    rw [htrunc_eq]
    calc
      (N : ℝ) * c_shell
          = ∑ _k ∈ Finset.Ico 2 (N + 2), c_shell := by
            rw [Finset.sum_const, Nat.card_Ico, show N + 2 - 2 = N by omega, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico 2 (N + 2),
            ∫ y in f_map ⁻¹' Q k, (2 : ℝ) * ‖x - y‖ ^ (-((n : ℝ) + s)) :=
          Finset.sum_le_sum fun k hk ↦ hshell_lb k (Finset.mem_Ico.mp hk).1
      _ = ∑ k ∈ Finset.Ico 2 (N + 2),
            ∫ y in f_map ⁻¹' Q k,
              (Hp \ B₁).indicator (fun _ ↦ (2 : ℝ)) y / ‖x - y‖ ^ ((n : ℝ) + s) := by
          refine Finset.sum_congr rfl fun k hk ↦ setIntegral_congr_fun (hpre_meas k) fun y hy ↦ ?_
          rcases hQ_geom k (Finset.mem_Ico.mp hk).1 y hy with ⟨hyHB, hlb, _⟩
          have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hlb
          rw [indicator_of_mem hyHB, div_eq_mul_inv, ← Real.rpow_neg hxy_pos.le]
      _ = ∫ y in U_N,
            (Hp \ B₁).indicator (fun _ ↦ (2 : ℝ)) y / ‖x - y‖ ^ ((n : ℝ) + s) := by
          rw [integral_biUnion_finset (Finset.Ico 2 (N + 2)) (fun k _ ↦ hpre_meas k)
            (hpre_disj.set_pairwise _)
            (fun k hk ↦ hint_ind.mono_set (fun y hy ↦ hUN_sub (mem_iUnion₂.mpr ⟨k, hk, hy⟩)))]
      _ ≤ ∫ y in (Metric.ball x ε)ᶜ,
            (Hp \ B₁).indicator (fun _ ↦ (2 : ℝ)) y / ‖x - y‖ ^ ((n : ℝ) + s) :=
          setIntegral_mono_set hint_ind
            (ae_of_all _ fun y ↦ div_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_two) y)
              (Real.rpow_nonneg (norm_nonneg _) _)) hUN_sub.eventuallySubset
  have hgt : |H| + 1 < (N : ℝ) * c_shell := (div_lt_iff₀ hc_shell_pos).mp hN
  linarith

end BallCurvature

end TauCeti.PDE

end
