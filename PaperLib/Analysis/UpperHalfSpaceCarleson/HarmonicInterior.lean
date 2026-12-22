module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.DyadicTail
public import PaperLib.Analysis.UpperHalfSpaceCarleson.Spaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Harmonic Interior Gradient Bounds and Hyperbolic Path Oscillation

This module proves the unconditional interior gradient mean-value bounds on `H^{α, 2}` and
`ℋ^{α, 2}` (using harmonicity of `∇_{x, t} u` and the solid-ball mean-value property) and the
hyperbolic path oscillation estimates in all four regimes together with Poisson tail integrability
of horizontal slices ( (i)–(ii)).

## Main declarations

* `MeasureTheory.norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm`,
  `MeasureTheory.norm_fderiv_upperHalfSpace_le_scaledHarmonicCarlesonSeminorm`.
* `MeasureTheory.abs_sub_le_of_norm_le_height`,
  `MeasureTheory.abs_sub_le_of_height_lt_norm_pos`,
  `MeasureTheory.abs_sub_le_of_height_lt_norm_zero`,
  `MeasureTheory.abs_sub_le_of_height_lt_norm_neg`,
  `MeasureTheory.integrable_poissonKernel_mul_slice_of_grad_bound`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma ennrpow_sq_half_hi (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_neg_mul_rpow_hi {r a : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (r ^ a) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one]

private lemma ofReal_rpow_half_eq_sqrt {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma withLp_prod_ext {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

/-! ### 1. Unconditional interior gradient mean-value bounds (`lem:uhc-harmonic-interior`(i)) -/

section InteriorMeanValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurePreserving_toUpperHalfSpace :
    MeasurePreserving (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)
      (volume : Measure (WithLp 2 (E × ℝ))) ((volume : Measure E).prod (volume : Measure ℝ)) := by
  simpa only [← Measure.volume_eq_prod] using WithLp.volume_preserving_ofLp E ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ball_prod_subset_box (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2) ⊆
      (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' (ball x₀ (2 * t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀)) := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hfst : ‖z.fst - x₀‖ < t₀ / 2 := by
    have h : ‖z.fst - x₀‖ ≤ ‖WithLp.fstL 2 ℝ E ℝ‖ * ‖z - WithLp.toLp 2 (x₀, t₀)‖ := by
      simpa using (WithLp.fstL 2 ℝ E ℝ).le_opNorm (z - WithLp.toLp 2 (x₀, t₀))
    have hnorm : ‖WithLp.fstL 2 ℝ E ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [one_mul]; exact WithLp.norm_fst_le (p := 2) (x := w)
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)).trans_lt hz
  have hsnd : |z.snd - t₀| < t₀ / 2 := by
    have h : |z.snd - t₀| ≤ ‖WithLp.sndL 2 ℝ E ℝ‖ * ‖z - WithLp.toLp 2 (x₀, t₀)‖ := by
      simpa [Real.norm_eq_abs] using (WithLp.sndL 2 ℝ E ℝ).le_opNorm (z - WithLp.toLp 2 (x₀, t₀))
    have hnorm : ‖WithLp.sndL 2 ℝ E ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [one_mul]; exact WithLp.norm_snd_le (p := 2) (x := w)
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)).trans_lt hz
  refine ⟨?_, ?_, ?_⟩
  · change dist z.fst x₀ < 2 * t₀; rw [dist_eq_norm]; linarith
  · change t₀ / 2 < z.snd; linarith [(abs_lt.mp hsnd).1]
  · change z.snd < 2 * t₀; linarith [(abs_lt.mp hsnd).2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma closedBall_subset_upperHalfSpace (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    closedBall (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2) ⊆ upperHalfSpaceSet E := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hsnd : |z.snd - t₀| ≤ t₀ / 2 := by
    have h : |z.snd - t₀| ≤ ‖WithLp.sndL 2 ℝ E ℝ‖ * ‖z - WithLp.toLp 2 (x₀, t₀)‖ := by
      simpa [Real.norm_eq_abs] using (WithLp.sndL 2 ℝ E ℝ).le_opNorm (z - WithLp.toLp 2 (x₀, t₀))
    have hnorm : ‖WithLp.sndL 2 ℝ E ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [one_mul]; exact WithLp.norm_snd_le (p := 2) (x := w)
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)).trans hz
  exact show 0 < z.snd by linarith [(abs_le.mp hsnd).1]

private lemma totalGradNormSq_le_setLIntegral_ball {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ENNReal.ofReal (totalGradNormSq u x₀ t₀) ≤
      (volume (ball (0 : WithLp 2 (E × ℝ)) (t₀ / 2)))⁻¹ *
        ∫⁻ z in ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2),
          ENNReal.ofReal (totalGradNormSq u z.fst z.snd) := by
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, t₀)
  set r : ℝ := t₀ / 2
  have hr : 0 < r := half_pos ht₀
  have hgrad_harm : HarmonicOnNhd (gradient (toUpperHalfSpace u)) (closedBall z₀ r) :=
    (hu.gradient).mono (closedBall_subset_upperHalfSpace x₀ ht₀)
  have hmv : ⨍ z in ball z₀ r, gradient (toUpperHalfSpace u) z =
      gradient (toUpperHalfSpace u) z₀ :=
    hgrad_harm.setAverage_ball_eq hr
  have hcont : ContinuousOn (gradient (toUpperHalfSpace u)) (closedBall z₀ r) :=
    hgrad_harm.continuousOn
  have hint : IntegrableOn (gradient (toUpperHalfSpace u)) (ball z₀ r) volume :=
    (hcont.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
  have hnorm_le : ‖gradient (toUpperHalfSpace u) z₀‖ ≤
      ⨍ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ := by
    rw [← hmv, setAverage_eq, setAverage_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have hnorm_sq_int : IntegrableOn (fun z ↦ ‖gradient (toUpperHalfSpace u) z‖ ^ 2)
      (ball z₀ r) volume :=
    ((hcont.norm.pow 2).integrableOn_compact (isCompact_closedBall z₀ r)).mono_set
      ball_subset_closedBall
  have hcs : (⨍ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖) ^ 2 ≤
      ⨍ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2 := by
    have hμpos : 0 < volume.real (ball z₀ r) :=
      ENNReal.toReal_pos (measure_ball_pos volume z₀ hr).ne' measure_ball_lt_top.ne
    set m := ⨍ w in ball z₀ r, ‖gradient (toUpperHalfSpace u) w‖
    have hvar : 0 ≤ ⨍ z in ball z₀ r, (‖gradient (toUpperHalfSpace u) z‖ - m) ^ 2 := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
    have h1 : IntegrableOn (fun z ↦ ‖gradient (toUpperHalfSpace u) z‖) (ball z₀ r) volume :=
      hint.norm
    have hexp : ⨍ z in ball z₀ r, (‖gradient (toUpperHalfSpace u) z‖ - m) ^ 2 =
        (⨍ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2) - m ^ 2 := by
      have hsub : ∫ z in ball z₀ r, (‖gradient (toUpperHalfSpace u) z‖ - m) ^ 2 =
          (∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2) -
            2 * m * (∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖) +
            volume.real (ball z₀ r) * m ^ 2 := by
        have hpt : (fun z ↦ (‖gradient (toUpperHalfSpace u) z‖ - m) ^ 2) =
            fun z ↦ (‖gradient (toUpperHalfSpace u) z‖ ^ 2 -
              (2 * m) * ‖gradient (toUpperHalfSpace u) z‖) + m ^ 2 := by ext z; ring
        have h_add := integral_add (μ := volume.restrict (ball z₀ r))
          (hnorm_sq_int.sub (h1.const_mul (2 * m)))
          (integrableOn_const measure_ball_lt_top.ne (C := m ^ 2))
        have h_sub := integral_sub (μ := volume.restrict (ball z₀ r))
          hnorm_sq_int (h1.const_mul (2 * m))
        calc ∫ z in ball z₀ r, (‖gradient (toUpperHalfSpace u) z‖ - m) ^ 2
          _ = ∫ z in ball z₀ r, ((‖gradient (toUpperHalfSpace u) z‖ ^ 2 -
                (2 * m) * ‖gradient (toUpperHalfSpace u) z‖) + m ^ 2) := by
              exact congrArg (fun f ↦ ∫ z in ball z₀ r, f z) hpt
          _ = (∫ z in ball z₀ r, (‖gradient (toUpperHalfSpace u) z‖ ^ 2 -
                (2 * m) * ‖gradient (toUpperHalfSpace u) z‖)) +
                ∫ _ in ball z₀ r, m ^ 2 := h_add
          _ = ((∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2) -
                ∫ z in ball z₀ r, (2 * m) * ‖gradient (toUpperHalfSpace u) z‖) +
                ∫ _ in ball z₀ r, m ^ 2 := by rw [h_sub]
          _ = (∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2) -
                2 * m * (∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖) +
                volume.real (ball z₀ r) * m ^ 2 := by
              rw [integral_const_mul, setIntegral_const, smul_eq_mul]
      rw [setAverage_eq, smul_eq_mul, hsub, setAverage_eq, smul_eq_mul]
      have hm_eq : (volume.real (ball z₀ r))⁻¹ *
          ∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ = m := by
        rw [← smul_eq_mul, ← setAverage_eq]
      have hvol_ne : volume.real (ball z₀ r) ≠ 0 := hμpos.ne'
      calc (volume.real (ball z₀ r))⁻¹ *
            ((∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2) -
              2 * m * (∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖) +
              volume.real (ball z₀ r) * m ^ 2)
        _ = (volume.real (ball z₀ r))⁻¹ *
              (∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2) -
            2 * m * ((volume.real (ball z₀ r))⁻¹ *
              ∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖) +
            ((volume.real (ball z₀ r))⁻¹ * volume.real (ball z₀ r)) * m ^ 2 := by ring
        _ = (volume.real (ball z₀ r))⁻¹ *
              (∫ z in ball z₀ r, ‖gradient (toUpperHalfSpace u) z‖ ^ 2) - m ^ 2 := by
            rw [hm_eq, inv_mul_cancel₀ hvol_ne]; ring
    linarith [hexp ▸ hvar]
  have hreal : totalGradNormSq u x₀ t₀ ≤
      (volume.real (ball z₀ r))⁻¹ * ∫ z in ball z₀ r, totalGradNormSq u z.fst z.snd := by
    rw [totalGradNormSq_eq_norm_gradient_sq]
    have hstep := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
    rw [setAverage_eq, smul_eq_mul] at hstep
    refine hstep.trans_eq (congrArg _ (setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_))
    exact (totalGradNormSq_eq_norm_gradient_sq u z.fst z.snd).symm
  have hvol_eq : volume (ball z₀ r) = volume (ball (0 : WithLp 2 (E × ℝ)) r) :=
    Measure.addHaar_ball_center volume z₀ r
  have hvol_pos : volume (ball (0 : WithLp 2 (E × ℝ)) r) ≠ 0 :=
    (measure_ball_pos volume 0 hr).ne'
  have hvol_top : volume (ball (0 : WithLp 2 (E × ℝ)) r) ≠ ⊤ := measure_ball_lt_top.ne
  calc ENNReal.ofReal (totalGradNormSq u x₀ t₀)
    _ ≤ ENNReal.ofReal ((volume.real (ball z₀ r))⁻¹ *
          ∫ z in ball z₀ r, totalGradNormSq u z.fst z.snd) := ENNReal.ofReal_le_ofReal hreal
    _ = (volume (ball (0 : WithLp 2 (E × ℝ)) r))⁻¹ *
          ENNReal.ofReal (∫ z in ball z₀ r, totalGradNormSq u z.fst z.snd) := by
        rw [ENNReal.ofReal_mul (by positivity), measureReal_def, hvol_eq,
          ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hvol_pos hvol_top),
          ENNReal.ofReal_toReal hvol_top]
    _ = (volume (ball (0 : WithLp 2 (E × ℝ)) r))⁻¹ *
          ∫⁻ z in ball z₀ r, ENNReal.ofReal (totalGradNormSq u z.fst z.snd) := by
        congr 1
        have hint_tot : IntegrableOn (fun z : WithLp 2 (E × ℝ) ↦ totalGradNormSq u z.fst z.snd)
            (ball z₀ r) volume :=
          hnorm_sq_int.congr_fun
            (fun z _ ↦ (totalGradNormSq_eq_norm_gradient_sq u z.fst z.snd).symm)
            measurableSet_ball
        exact ofReal_integral_eq_lintegral_ofReal hint_tot
          (.of_forall fun z ↦ totalGradNormSq_nonneg u z.fst z.snd)

private lemma lintegral_ball_totalGradNormSq_le_weighted_box {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) (γ : ℝ) :
    ∫⁻ z in ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2),
        ENNReal.ofReal (totalGradNormSq u z.fst z.snd) ≤
      ENNReal.ofReal (max ((t₀ / 2) ^ (-γ)) ((2 * t₀) ^ (-γ))) *
        ∫⁻ x in ball x₀ (2 * t₀), ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
          ENNReal.ofReal (totalGradNormSq u x t * t ^ γ) := by
  have hsub := ball_prod_subset_box x₀ ht₀
  have hmeas_box : MeasurableSet (ball x₀ (2 * t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀)) :=
    measurableSet_ball.prod measurableSet_Ioo
  have hcont_grad : ContinuousOn (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2))
      (ball x₀ (2 * t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀)) := by
    have hgrad_c : ContinuousOn (fun z : WithLp 2 (E × ℝ) ↦
        ENNReal.ofReal (‖gradient (toUpperHalfSpace u) z‖ ^ 2)) (upperHalfSpaceSet E) :=
      ENNReal.continuous_ofReal.comp_continuousOn ((hu.gradient.continuousOn.norm).pow 2)
    have heq : (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2)) =
        (fun z : WithLp 2 (E × ℝ) ↦ ENNReal.ofReal (‖gradient (toUpperHalfSpace u) z‖ ^ 2)) ∘
          (WithLp.equiv 2 (E × ℝ)).symm := by
      ext ⟨x, t⟩; exact congrArg ENNReal.ofReal (totalGradNormSq_eq_norm_gradient_sq u x t)
    rw [heq]
    refine hgrad_c.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
      fun p hp ↦ ?_
    exact show 0 < p.2 by linarith [hp.2.1]
  have hstep1 : ∫⁻ z in ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2),
        ENNReal.ofReal (totalGradNormSq u z.fst z.snd) ≤
      ∫⁻ p in ball x₀ (2 * t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀),
        ENNReal.ofReal (totalGradNormSq u p.1 p.2)
        ∂((volume : Measure E).prod (volume : Measure ℝ)) := by
    calc _ ≤ ∫⁻ z in (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹'
              (ball x₀ (2 * t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀)),
            ENNReal.ofReal (totalGradNormSq u z.fst z.snd) := lintegral_mono_set hsub
      _ = ∫⁻ p in ball x₀ (2 * t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀),
            ENNReal.ofReal (totalGradNormSq u p.1 p.2) ∂((volume : Measure E).prod volume) := by
          have hmp := measurePreserving_toUpperHalfSpace (E := E)
          rw [← hmp.setLIntegral_comp_preimage_emb
            (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toHomeomorph.measurableEmbedding
            (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2))
            (ball x₀ (2 * t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀))]
          rfl
  refine hstep1.trans ?_
  rw [← Measure.prod_restrict, lintegral_prod _ (by
    rw [Measure.prod_restrict]
    exact hcont_grad.aemeasurable hmeas_box)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ t in Ioo (t₀ / 2) (2 * t₀), ENNReal.ofReal (totalGradNormSq u x t)
    _ ≤ ∫⁻ t in Ioo (t₀ / 2) (2 * t₀),
          ENNReal.ofReal (max ((t₀ / 2) ^ (-γ)) ((2 * t₀) ^ (-γ))) *
            ENNReal.ofReal (totalGradNormSq u x t * t ^ γ) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have ht0 : 0 < t := by linarith [ht.1]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htγ : t ^ (-γ) ≤ max ((t₀ / 2) ^ (-γ)) ((2 * t₀) ^ (-γ)) := by
          by_cases hγ : 0 ≤ γ
          · exact (Real.rpow_le_rpow_of_nonpos (by positivity) ht.1.le (by linarith)).trans
              (le_max_left _ _)
          · exact (Real.rpow_le_rpow ht0.le ht.2.le (by linarith)).trans (le_max_right _ _)
        have hmul : t ^ (-γ) * t ^ γ = 1 := by
          rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
        calc totalGradNormSq u x t
          _ = totalGradNormSq u x t * (t ^ (-γ) * t ^ γ) := by rw [hmul, mul_one]
          _ = t ^ (-γ) * (totalGradNormSq u x t * t ^ γ) := by ring
          _ ≤ max ((t₀ / 2) ^ (-γ)) ((2 * t₀) ^ (-γ)) * (totalGradNormSq u x t * t ^ γ) :=
              mul_le_mul_of_nonneg_right htγ
                (mul_nonneg (totalGradNormSq_nonneg u x t) (Real.rpow_nonneg ht0.le _))
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
          ENNReal.ofReal (max ((t₀ / 2) ^ (-γ)) ((2 * t₀) ^ (-γ))) *
            ENNReal.ofReal (totalGradNormSq u x t * t ^ γ) :=
        lintegral_mono_set (Ioo_subset_Ioo (by linarith) le_rfl)

private lemma volume_ball_upperHalfSpace {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : WithLp 2 (E × ℝ)) r) =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) + 1)) *
        volume (ball (0 : WithLp 2 (E × ℝ)) 1) := by
  have hfin : finrank ℝ (WithLp 2 (E × ℝ)) = finrank ℝ E + 1 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  rw [Measure.addHaar_ball_of_pos volume 0 hr, hfin, ← Real.rpow_natCast r]
  simp only [Nat.cast_add, Nat.cast_one]

private lemma inv_volume_ball_upperHalfSpace {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (volume (ball (0 : WithLp 2 (E × ℝ)) (t₀ / 2)))⁻¹ =
      ENNReal.ofReal ((t₀ / 2) ^ (-((finrank ℝ E : ℝ) + 1)) /
        volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)) := by
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  have hV1_pos : 0 < V1 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rw [volume_ball_upperHalfSpace (half_pos ht₀), ENNReal.mul_inv (Or.inl (by positivity))
    (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (half_pos ht₀) _),
    ← Real.rpow_neg (half_pos ht₀).le,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : WithLp 2 (E × ℝ)))
      (r := 1)).ne, ← measureReal_def, ← ENNReal.ofReal_inv_of_pos hV1_pos,
    ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]

/-- **Unconditional interior gradient bound on `H^{α, 2}`**
( (i)): if `u` is harmonic on `E × (0, ∞)`, then for every
`x₀: E` and `t₀ > 0`,
`ENNReal.ofReal |∇_{x, t} u(x₀, t₀)| ≤ C(E, α) · t₀^{α - 1} · ‖u‖_{H^{α, 2}}`. -/
theorem norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm (α : ℝ) {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ENNReal.ofReal (Real.sqrt (totalGradNormSq u x₀ t₀)) ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
        volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))) *
        ENNReal.ofReal (t₀ ^ (α - 1)) * harmonicCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  have h1 := totalGradNormSq_le_setLIntegral_ball hu x₀ ht₀
  have h2 := lintegral_ball_totalGradNormSq_le_weighted_box hu x₀ ht₀ 1
  have hmax : max ((t₀ / 2) ^ (-(1 : ℝ))) ((2 * t₀) ^ (-(1 : ℝ))) = 2 * t₀⁻¹ := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one, inv_div,
      max_eq_left (by
        have : (2 * t₀)⁻¹ ≤ 2 / t₀ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          field_simp; norm_num
        exact this)]
    ring
  rw [hmax] at h2
  have h3 : ∫⁻ x in ball x₀ (2 * t₀), ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
        ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 : ℝ)) ≤
      ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) * harmonicCarlesonSeminorm α u ^ 2 := by
    have hcar := le_harmonicCarlesonSeminorm_sq (α := α) (u := u) x₀ (r := 2 * t₀) (by positivity)
    have hpow : ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) *
        ENNReal.ofReal ((2 * t₀) ^ (-(2 * α + n))) = 1 := by
      rw [mul_comm]; exact ofReal_rpow_neg_mul_rpow_hi (by positivity)
    calc ∫⁻ x in ball x₀ (2 * t₀), ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
          ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 : ℝ))
      _ = ∫⁻ x in ball x₀ (2 * t₀), ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
            ENNReal.ofReal (totalGradNormSq u x t * t) := by
          refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
            setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [Real.rpow_one]
      _ = ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) *
            (ENNReal.ofReal ((2 * t₀) ^ (-(2 * α + n))) *
              ∫⁻ x in ball x₀ (2 * t₀), ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
                ENNReal.ofReal (totalGradNormSq u x t * t)) := by
          rw [← mul_assoc, hpow, one_mul]
      _ ≤ ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) * harmonicCarlesonSeminorm α u ^ 2 :=
          mul_le_mul_right hcar _
  have hsq : ENNReal.ofReal (totalGradNormSq u x₀ t₀) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1 * (t₀ ^ (α - 1)) ^ 2) *
        harmonicCarlesonSeminorm α u ^ 2 := by
    calc ENNReal.ofReal (totalGradNormSq u x₀ t₀)
      _ ≤ (volume (ball (0 : WithLp 2 (E × ℝ)) (t₀ / 2)))⁻¹ *
            (ENNReal.ofReal (2 * t₀⁻¹) *
              (ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) * harmonicCarlesonSeminorm α u ^ 2)) :=
          h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _)
      _ = (ENNReal.ofReal ((t₀ / 2) ^ (-(n + 1)) / V1) * ENNReal.ofReal (2 * t₀⁻¹) *
            ENNReal.ofReal ((2 * t₀) ^ (2 * α + n))) * harmonicCarlesonSeminorm α u ^ 2 := by
          rw [inv_volume_ball_upperHalfSpace ht₀]; ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1 * (t₀ ^ (α - 1)) ^ 2) *
            harmonicCarlesonSeminorm α u ^ 2 := by
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hdiv : (t₀ / 2) ^ (-(n + 1)) = (2 : ℝ) ^ (n + 1) * t₀ ^ (-(n + 1)) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht₀.le (by positivity),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
          have hmul2 : (2 * t₀) ^ (2 * α + n) = (2 : ℝ) ^ (2 * α + n) * t₀ ^ (2 * α + n) :=
            Real.mul_rpow zero_le_two ht₀.le
          have h2pow : (2 : ℝ) ^ (n + 1) * (2 : ℝ) * (2 : ℝ) ^ (2 * α + n) =
              (2 : ℝ) ^ (2 * n + 2 * α + 2) := by
            calc (2 : ℝ) ^ (n + 1) * (2 : ℝ) * (2 : ℝ) ^ (2 * α + n)
              _ = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * α + n) := by
                  rw [Real.rpow_one]
              _ = (2 : ℝ) ^ ((n + 1) + 1 + (2 * α + n)) := by
                  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              _ = (2 : ℝ) ^ (2 * n + 2 * α + 2) := by congr 1; ring
          have htpow : t₀ ^ (-(n + 1)) * t₀⁻¹ * t₀ ^ (2 * α + n) = (t₀ ^ (α - 1)) ^ 2 := by
            rw [← Real.rpow_neg_one t₀, ← Real.rpow_add ht₀, ← Real.rpow_add ht₀,
              ← Real.rpow_natCast (t₀ ^ (α - 1)) 2, ← Real.rpow_mul ht₀.le]
            congr 1; ring
          rw [hdiv, hmul2]
          calc (2 : ℝ) ^ (n + 1) * t₀ ^ (-(n + 1)) / V1 * (2 * t₀⁻¹) *
                ((2 : ℝ) ^ (2 * α + n) * t₀ ^ (2 * α + n))
            _ = ((2 : ℝ) ^ (n + 1) * (2 : ℝ) * (2 : ℝ) ^ (2 * α + n)) / V1 *
                  (t₀ ^ (-(n + 1)) * t₀⁻¹ * t₀ ^ (2 * α + n)) := by ring
            _ = (2 : ℝ) ^ (2 * n + 2 * α + 2) / V1 * (t₀ ^ (α - 1)) ^ 2 := by rw [h2pow, htpow]
  have hrpow := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_hi,
    ofReal_rpow_half_eq_sqrt (totalGradNormSq_nonneg u x₀ t₀),
    ofReal_rpow_half_eq_sqrt (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Real.rpow_nonneg ht₀.le _), ENNReal.ofReal_mul (by positivity)] at hrpow
  exact hrpow

/-- **Unconditional interior gradient bound on `ℋ^{α, 2}`** ( (ii)):
if `u` is harmonic on `E × (0, ∞)`, then for every `x₀: E` and `t₀ > 0`,
`ENNReal.ofReal (t₀ * |∇_{x, t} u(x₀, t₀)|) ≤ C(E, α) · ‖u‖_{ℋ^{α, 2}}`. -/
theorem norm_fderiv_upperHalfSpace_le_scaledHarmonicCarlesonSeminorm (α : ℝ) {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ENNReal.ofReal (t₀ * Real.sqrt (totalGradNormSq u x₀ t₀)) ≤
      ENNReal.ofReal (Real.sqrt (max ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 4 * α + 2))
        ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ))) /
        volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))) *
        scaledHarmonicCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  have h1 := totalGradNormSq_le_setLIntegral_ball hu x₀ ht₀
  have h2 := lintegral_ball_totalGradNormSq_le_weighted_box hu x₀ ht₀ (1 + 2 * α)
  have h3 : ∫⁻ x in ball x₀ (2 * t₀), ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
        ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * α)) ≤
      ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) * scaledHarmonicCarlesonSeminorm α u ^ 2 := by
    have hcar := le_scaledHarmonicCarlesonSeminorm_sq (α := α) (u := u) x₀ (r := 2 * t₀)
      (by positivity)
    have hpow : ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) *
        ENNReal.ofReal ((2 * t₀) ^ (-(2 * α + n))) = 1 := by
      rw [mul_comm]; exact ofReal_rpow_neg_mul_rpow_hi (by positivity)
    calc _ = ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) *
              (ENNReal.ofReal ((2 * t₀) ^ (-(2 * α + n))) *
                ∫⁻ x in ball x₀ (2 * t₀), ∫⁻ t in Ioo (0 : ℝ) (2 * t₀),
                  ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * α))) := by
            rw [← mul_assoc, hpow, one_mul]
      _ ≤ ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) * scaledHarmonicCarlesonSeminorm α u ^ 2 :=
          mul_le_mul_right hcar _
  have hmax_factor : max ((t₀ / 2) ^ (-(1 + 2 * α))) ((2 * t₀) ^ (-(1 + 2 * α))) =
      max ((2 : ℝ) ^ (1 + 2 * α)) ((2 : ℝ) ^ (-(1 + 2 * α))) * t₀ ^ (-(1 + 2 * α)) := by
    have ha : (t₀ / 2) ^ (-(1 + 2 * α)) = (2 : ℝ) ^ (1 + 2 * α) * t₀ ^ (-(1 + 2 * α)) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht₀.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    have hb : (2 * t₀) ^ (-(1 + 2 * α)) = (2 : ℝ) ^ (-(1 + 2 * α)) * t₀ ^ (-(1 + 2 * α)) :=
      Real.mul_rpow zero_le_two ht₀.le
    rw [ha, hb, ← max_mul_of_nonneg _ _ (Real.rpow_nonneg ht₀.le _)]
  have hsq : ENNReal.ofReal ((t₀ * Real.sqrt (totalGradNormSq u x₀ t₀)) ^ 2) ≤
      ENNReal.ofReal (max ((2 : ℝ) ^ (2 * n + 4 * α + 2)) ((2 : ℝ) ^ (2 * n)) / V1) *
        scaledHarmonicCarlesonSeminorm α u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (totalGradNormSq_nonneg u x₀ t₀),
      ENNReal.ofReal_mul (sq_nonneg t₀)]
    calc ENNReal.ofReal (t₀ ^ 2) * ENNReal.ofReal (totalGradNormSq u x₀ t₀)
      _ ≤ ENNReal.ofReal (t₀ ^ 2) * ((volume (ball (0 : WithLp 2 (E × ℝ)) (t₀ / 2)))⁻¹ *
            (ENNReal.ofReal (max ((t₀ / 2) ^ (-(1 + 2 * α))) ((2 * t₀) ^ (-(1 + 2 * α)))) *
              (ENNReal.ofReal ((2 * t₀) ^ (2 * α + n)) *
                scaledHarmonicCarlesonSeminorm α u ^ 2))) :=
          mul_le_mul_right (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _)) _
      _ = (ENNReal.ofReal (t₀ ^ 2) * ENNReal.ofReal ((t₀ / 2) ^ (-(n + 1)) / V1) *
            ENNReal.ofReal (max ((t₀ / 2) ^ (-(1 + 2 * α))) ((2 * t₀) ^ (-(1 + 2 * α)))) *
            ENNReal.ofReal ((2 * t₀) ^ (2 * α + n))) * scaledHarmonicCarlesonSeminorm α u ^ 2 := by
          rw [inv_volume_ball_upperHalfSpace ht₀]; ring
      _ = ENNReal.ofReal (max ((2 : ℝ) ^ (2 * n + 4 * α + 2)) ((2 : ℝ) ^ (2 * n)) / V1) *
            scaledHarmonicCarlesonSeminorm α u ^ 2 := by
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hdiv : (t₀ / 2) ^ (-(n + 1)) = (2 : ℝ) ^ (n + 1) * t₀ ^ (-(n + 1)) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht₀.le (by positivity),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
          have hmul2 : (2 * t₀) ^ (2 * α + n) = (2 : ℝ) ^ (2 * α + n) * t₀ ^ (2 * α + n) :=
            Real.mul_rpow zero_le_two ht₀.le
          have htpow : t₀ ^ 2 * t₀ ^ (-(n + 1)) * t₀ ^ (-(1 + 2 * α)) * t₀ ^ (2 * α + n) = 1 := by
            rw [← Real.rpow_natCast t₀ 2, ← Real.rpow_add ht₀, ← Real.rpow_add ht₀,
              ← Real.rpow_add ht₀]
            have : (2 : ℝ) + -(n + 1) + -(1 + 2 * α) + (2 * α + n) = 0 := by ring
            rw [Nat.cast_ofNat, this, Real.rpow_zero]
          have h2max : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * α + n) *
              max ((2 : ℝ) ^ (1 + 2 * α)) ((2 : ℝ) ^ (-(1 + 2 * α))) =
              max ((2 : ℝ) ^ (2 * n + 4 * α + 2)) ((2 : ℝ) ^ (2 * n)) := by
            rw [mul_max_of_nonneg _ _ (by positivity), ← Real.rpow_add two_pos,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1 <;> (congr 1; ring)
          rw [hdiv, hmax_factor, hmul2]
          calc t₀ ^ 2 * ((2 : ℝ) ^ (n + 1) * t₀ ^ (-(n + 1)) / V1) *
                (max ((2 : ℝ) ^ (1 + 2 * α)) ((2 : ℝ) ^ (-(1 + 2 * α))) * t₀ ^ (-(1 + 2 * α))) *
                ((2 : ℝ) ^ (2 * α + n) * t₀ ^ (2 * α + n))
            _ = ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * α + n) *
                  max ((2 : ℝ) ^ (1 + 2 * α)) ((2 : ℝ) ^ (-(1 + 2 * α)))) / V1 *
                (t₀ ^ 2 * t₀ ^ (-(n + 1)) * t₀ ^ (-(1 + 2 * α)) * t₀ ^ (2 * α + n)) := by ring
            _ = max ((2 : ℝ) ^ (2 * n + 4 * α + 2)) ((2 : ℝ) ^ (2 * n)) / V1 := by
                rw [h2max, htpow, mul_one]
  have hrpow := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_hi,
    ofReal_rpow_half_eq_sqrt (sq_nonneg _), Real.sqrt_sq (by positivity),
    ofReal_rpow_half_eq_sqrt (by positivity)] at hrpow
  exact hrpow

end InteriorMeanValue

/-! ### 2. Hyperbolic path oscillation and Poisson tail integrability
(`lem:uhc-harmonic-interior`(ii)) -/

section HyperbolicOscillation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma abs_sub_horizontal_le {u : E → ℝ → ℝ} {A : ℝ}
    (hu : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E))
    {t : ℝ} (ht : 0 < t)
    (hgrad : ∀ y : E, Real.sqrt (totalGradNormSq u y t) ≤ A) (x x₀ : E) :
    |u x t - u x₀ t| ≤ A * ‖x - x₀‖ := by
  let g : ℝ → ℝ := fun s ↦ u (x₀ + s • (x - x₀)) t
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ (toUpperHalfSpace u)
        (WithLp.toLp 2 (x₀ + s • (x - x₀), t)) (WithLp.toLp 2 (x - x₀, (0 : ℝ)))) s := by
    intro s _
    set z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀ + s • (x - x₀), t)
    have hdiff_z : DifferentiableAt ℝ (toUpperHalfSpace u) z :=
      (hu z (show 0 < t from ht)).differentiableAt
        ((isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < t from ht))
    let γ : ℝ → WithLp 2 (E × ℝ) := fun r ↦ WithLp.toLp 2 (x₀ + r • (x - x₀), t)
    have hγ : HasDerivAt γ (WithLp.toLp 2 (x - x₀, (0 : ℝ))) s := by
      let L : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ E ℝ)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (x - x₀))
      have hγ_eq : γ = fun r ↦ WithLp.toLp 2 (x₀, t) + L r := by
        funext r
        exact withLp_prod_ext (by simp [γ, L]) (by simp [γ, L])
      rw [hγ_eq]
      have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x₀, t)) s).fun_add
        (L.hasFDerivAt (x := s))).hasDerivAt
      simpa [L] using h1
    exact hdiff_z.hasFDerivAt.comp_hasDerivAt s hγ
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (toUpperHalfSpace u)
        (WithLp.toLp 2 (x₀ + s • (x - x₀), t)) (WithLp.toLp 2 (x - x₀, (0 : ℝ)))‖ ≤
        A * ‖x - x₀‖ := by
    intro s _
    calc ‖fderiv ℝ (toUpperHalfSpace u)
            (WithLp.toLp 2 (x₀ + s • (x - x₀), t)) (WithLp.toLp 2 (x - x₀, (0 : ℝ)))‖
      _ ≤ ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x₀ + s • (x - x₀), t))‖ *
            ‖WithLp.toLp 2 (x - x₀, (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = Real.sqrt (totalGradNormSq u (x₀ + s • (x - x₀)) t) * ‖x - x₀‖ := by
          rw [sqrt_totalGradNormSq, WithLp.prod_norm_eq_of_L2]
          simp [Real.sqrt_sq (norm_nonneg _)]
      _ ≤ A * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (hgrad _) (norm_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g, Real.norm_eq_abs, mul_one] using hmvt

private lemma abs_sub_vertical_le {u : E → ℝ → ℝ} {α A : ℝ}
    (hu : ContDiffOn ℝ 1 (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (α - 1))
    (x : E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |u x b - u x a| ≤ ∫ s in a..b, A * s ^ (α - 1) := by
  have hdiff_u : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E) :=
    hu.differentiableOn one_ne_zero
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun τ ↦ u x τ) (deriv (fun τ ↦ u x τ) s) s := by
    intro s hs
    have hs0 : 0 < s := by rw [uIcc_of_le hab] at hs; linarith [hs.1]
    have hdiff_z : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s)) :=
      (hdiff_u _ (show 0 < s from hs0)).differentiableAt
        ((isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < s from hs0))
    let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E ℝ)
    have hγ : DifferentiableAt ℝ (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) s := by
      have hEq : (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) =
          fun τ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt τ :=
        funext fun τ ↦ withLp_prod_ext (by simp [jt]) (by simp [jt])
      rw [hEq]; exact (differentiableAt_const _).add jt.differentiableAt
    exact (hdiff_z.comp s hγ).hasDerivAt
  have hcont_d : ContinuousOn (fun s ↦ deriv (fun τ ↦ u x τ) s) (uIcc a b) := by
    have hfd : ContinuousOn (fderiv ℝ (toUpperHalfSpace u)) (upperHalfSpaceSet E) :=
      hu.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) le_rfl
    have hEq : Set.EqOn (fun s ↦ deriv (fun τ ↦ u x τ) s)
        (fun s ↦ fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s))
          (WithLp.toLp 2 ((0 : E), (1 : ℝ)))) (uIcc a b) := by
      intro s hs
      have hs0 : 0 < s := by rw [uIcc_of_le hab] at hs; linarith [hs.1]
      have hdiff_z : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s)) :=
        (hdiff_u _ (show 0 < s from hs0)).differentiableAt
          ((isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < s from hs0))
      let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ E ℝ)
      have hγ : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) (WithLp.toLp 2 ((0 : E), 1)) s := by
        have hEq2 : (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) =
            fun τ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt τ :=
          funext fun τ ↦ withLp_prod_ext (by simp [jt]) (by simp [jt])
        rw [hEq2]
        simpa [jt] using ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) s).fun_add
          (jt.hasFDerivAt (x := s))).hasDerivAt
      exact (hdiff_z.hasFDerivAt.comp_hasDerivAt s hγ).deriv
    refine ContinuousOn.congr ?_ hEq
    let γ : ℝ → WithLp 2 (E × ℝ) := fun s ↦ WithLp.toLp 2 (x, s)
    have hγc : Continuous γ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id)
    exact (hfd.comp hγc.continuousOn fun s hs ↦ by
      rw [uIcc_of_le hab] at hs; exact show 0 < s by linarith [hs.1]).clm_apply continuousOn_const
  have hint_d : IntervalIntegrable (fun s ↦ deriv (fun τ ↦ u x τ) s) volume a b :=
    hcont_d.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_d
  have hint_rhs : IntervalIntegrable (fun s ↦ A * s ^ (α - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦
      Or.inl (by rw [uIcc_of_le hab] at hs; simp only [id_eq]; linarith [hs.1]))
  calc |u x b - u x a|
    _ = |∫ s in a..b, deriv (fun τ ↦ u x τ) s| := by rw [hftc]
    _ ≤ ∫ s in a..b, |deriv (fun τ ↦ u x τ) s| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, A * s ^ (α - 1) := by
        refine intervalIntegral.integral_mono_on hab hint_d.abs hint_rhs fun s hs ↦ ?_
        have hs0 : 0 < s := by linarith [hs.1]
        have hdiff_z : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s)) :=
          (hdiff_u _ (show 0 < s from hs0)).differentiableAt
            ((isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < s from hs0))
        have hle1 : |deriv (fun τ ↦ u x τ) s| ≤ Real.sqrt (totalGradNormSq u x s) := by
          rw [totalGradNormSq_eq_spatial_add_time hdiff_z]
          calc |deriv (fun τ ↦ u x τ) s|
            _ = Real.sqrt ((deriv (fun τ ↦ u x τ) s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (spatialGradNormSq u x s + (deriv (fun τ ↦ u x τ) s) ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_left (spatialGradNormSq_nonneg u x s))
        exact hle1.trans (hgrad x hs0)

omit [FiniteDimensional ℝ E] in
/-- **Near-field horizontal oscillation** (`‖x - x₀‖ ≤ t`,
 (ii)). -/
theorem abs_sub_le_of_norm_le_height {u : E → ℝ → ℝ} {α A : ℝ}
    (hu : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (α - 1))
    {x x₀ : E} {t : ℝ} (ht : 0 < t) :
    |u x t - u x₀ t| ≤ A * t ^ (α - 1) * ‖x - x₀‖ :=
  abs_sub_horizontal_le hu ht (fun y ↦ hgrad y ht) x x₀

private lemma abs_sub_three_step_le (a b c d : ℝ) :
    |a - d| ≤ |b - a| + |b - c| + |c - d| := by
  calc |a - d|
    _ = |(a - b + (b - c)) + (c - d)| := by ring_nf
    _ ≤ |a - b + (b - c)| + |c - d| := abs_add_le _ _
    _ ≤ |a - b| + |b - c| + |c - d| := add_le_add_left (abs_add_le _ _) _
    _ = |b - a| + |b - c| + |c - d| := by rw [abs_sub_comm a b]

/-- **Hyperbolic oscillation for `α > 0`** and `‖x - x₀‖ > t`
( (ii)). -/
theorem abs_sub_le_of_height_lt_norm_pos {u : E → ℝ → ℝ} {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (hu : ContDiffOn ℝ 1 (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (α - 1))
    {x x₀ : E} {t : ℝ} (ht : 0 < t) (hR : t < ‖x - x₀‖) :
    |u x t - u x₀ t| ≤ A * (1 + 2 / α) * ‖x - x₀‖ ^ α := by
  set R : ℝ := ‖x - x₀‖
  have hR0 : 0 < R := ht.trans hR
  have hvert (y : E) : |u y R - u y t| ≤ A / α * R ^ α := by
    have hv := abs_sub_vertical_le hu hgrad y ht hR.le
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (show (-1 : ℝ) < α - 1 by linarith))] at hv
    rw [show α - 1 + 1 = α by ring] at hv
    refine hv.trans ?_
    have ht_nonneg : 0 ≤ t ^ α := Real.rpow_nonneg ht.le α
    have hdiv : (R ^ α - t ^ α) / α ≤ R ^ α / α :=
      div_le_div_of_nonneg_right (by linarith) hα.le
    calc A * ((R ^ α - t ^ α) / α) ≤ A * (R ^ α / α) := mul_le_mul_of_nonneg_left hdiv hA
      _ = A / α * R ^ α := by ring
  have hhoriz : |u x R - u x₀ R| ≤ A * R ^ α := by
    have hh := abs_sub_le_of_norm_le_height (hu.differentiableOn one_ne_zero) hgrad hR0 (x := x)
      (x₀ := x₀)
    have hRpow : R ^ (α - 1) * R = R ^ α := by
      calc R ^ (α - 1) * R = R ^ (α - 1) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = R ^ (α - 1 + 1) := (Real.rpow_add hR0 _ _).symm
        _ = R ^ α := by ring_nf
    exact hh.trans_eq (by rw [mul_assoc, show ‖x - x₀‖ = R from rfl, hRpow])
  have htri := abs_sub_three_step_le (u x t) (u x R) (u x₀ R) (u x₀ t)
  calc |u x t - u x₀ t|
    _ ≤ A / α * R ^ α + A * R ^ α + A / α * R ^ α := by linarith [hvert x, hhoriz, hvert x₀]
    _ = A * (1 + 2 / α) * R ^ α := by ring

/-- **Sharp hyperbolic oscillation for `α = 0`** and `‖x - x₀‖ > t`
( (ii)):
`|u(x, t) - u(x₀, t)| ≤ A · (1 + 2 log(‖x - x₀‖ / t))`. -/
theorem abs_sub_le_of_height_lt_norm_zero {u : E → ℝ → ℝ} {A : ℝ}
    (hu : ContDiffOn ℝ 1 (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (-1 : ℝ))
    {x x₀ : E} {t : ℝ} (ht : 0 < t) (hR : t < ‖x - x₀‖) :
    |u x t - u x₀ t| ≤ A * (1 + 2 * Real.log (‖x - x₀‖ / t)) := by
  set R : ℝ := ‖x - x₀‖
  have hR0 : 0 < R := ht.trans hR
  have hvert (y : E) : |u y R - u y t| ≤ A * Real.log (R / t) := by
    have hv := abs_sub_vertical_le (α := 0) hu (by simpa using hgrad) y ht hR.le
    rw [show (0 : ℝ) - 1 = -1 by ring, intervalIntegral.integral_const_mul] at hv
    have hlog : ∫ s in t..R, s ^ (-1 : ℝ) = Real.log (R / t) := by
      have heq : ∫ s in t..R, s ^ (-1 : ℝ) = ∫ s in t..R, s⁻¹ :=
        intervalIntegral.integral_congr fun s _ ↦ Real.rpow_neg_one s
      rw [heq, integral_inv_of_pos ht hR0]
    rwa [hlog] at hv
  have hhoriz : |u x R - u x₀ R| ≤ A := by
    have hh := abs_sub_le_of_norm_le_height (α := 0) (hu.differentiableOn one_ne_zero)
      (by simpa using hgrad) hR0 (x := x) (x₀ := x₀)
    rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, show ‖x - x₀‖ = R from rfl] at hh
    simpa [mul_assoc, inv_mul_cancel₀ hR0.ne'] using hh
  have htri := abs_sub_three_step_le (u x t) (u x R) (u x₀ R) (u x₀ t)
  linarith [hvert x, hhoriz, hvert x₀]

/-- **Hyperbolic oscillation for `α < 0`** and `‖x - x₀‖ > t`
( (ii)). -/
theorem abs_sub_le_of_height_lt_norm_neg {u : E → ℝ → ℝ} {α A : ℝ} (hα : α < 0) (hA : 0 ≤ A)
    (hu : ContDiffOn ℝ 1 (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (α - 1))
    {x x₀ : E} {t : ℝ} (ht : 0 < t) (hR : t < ‖x - x₀‖) :
    |u x t - u x₀ t| ≤ A * (1 + 2 / |α|) * t ^ α := by
  set R : ℝ := ‖x - x₀‖
  have hR0 : 0 < R := ht.trans hR
  have habs : |α| = -α := abs_of_neg hα
  have hvert (y : E) : |u y R - u y t| ≤ A / |α| * t ^ α := by
    have hv := abs_sub_vertical_le hu hgrad y ht hR.le
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hR.le]; intro h0; linarith [h0.1]⟩)]
      at hv
    rw [show α - 1 + 1 = α by ring] at hv
    refine hv.trans ?_
    have hRα : 0 ≤ R ^ α := Real.rpow_nonneg hR0.le α
    have heq : (R ^ α - t ^ α) / α = (t ^ α - R ^ α) / (-α) := by field_simp; ring
    rw [heq, ← habs]
    have hdiv : (t ^ α - R ^ α) / |α| ≤ t ^ α / |α| :=
      div_le_div_of_nonneg_right (by linarith) (abs_nonneg α)
    calc A * ((t ^ α - R ^ α) / |α|) ≤ A * (t ^ α / |α|) := mul_le_mul_of_nonneg_left hdiv hA
      _ = A / |α| * t ^ α := by ring
  have hhoriz : |u x R - u x₀ R| ≤ A * t ^ α := by
    have hh := abs_sub_le_of_norm_le_height (hu.differentiableOn one_ne_zero) hgrad hR0 (x := x)
      (x₀ := x₀)
    have hRpow : R ^ (α - 1) * R = R ^ α := by
      calc R ^ (α - 1) * R = R ^ (α - 1) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = R ^ (α - 1 + 1) := (Real.rpow_add hR0 _ _).symm
        _ = R ^ α := by ring_nf
    rw [mul_assoc, show ‖x - x₀‖ = R from rfl, hRpow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht hR.le hα.le) hA)
  have htri := abs_sub_three_step_le (u x t) (u x R) (u x₀ R) (u x₀ t)
  calc |u x t - u x₀ t|
    _ ≤ A / |α| * t ^ α + A * t ^ α + A / |α| * t ^ α := by linarith [hvert x, hhoriz, hvert x₀]
    _ = A * (1 + 2 / |α|) * t ^ α := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **Poisson tail integrability of horizontal slices** ( (ii)):
if `u` is `C¹` on `E × (0, ∞)` with `|∇_{x, t} u(x, s)| ≤ A s^{α - 1}` for some `α < 1`, then
for every `ε > 0`, `x: E`, and `t > 0`, the Poisson integrand `y ↦ P_t(x - y) u(y, ε)` is
integrable on `E`. -/
theorem integrable_poissonKernel_mul_slice_of_grad_bound {u : E → ℝ → ℝ} {α A : ℝ}
    (hα : α < 1) (hA : 0 ≤ A)
    (hu : ContDiffOn ℝ 1 (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (α - 1))
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : E) :
    Integrable (fun y : E ↦ poissonKernel t (x - y) * u y ε) := by
  set γ : ℝ := (1 + max α 0) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith [le_max_right α 0]
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith [max_lt hα zero_lt_one]
  have hα_le_γ : α ≤ γ := by dsimp [γ]; linarith [le_max_left α 0]
  have hcont_u : Continuous (fun y : E ↦ u y ε) := by
    have hcomp : (fun y : E ↦ u y ε) = toUpperHalfSpace u ∘ fun y : E ↦ WithLp.toLp 2 (y, ε) := rfl
    rw [hcomp]
    refine hu.continuousOn.comp_continuous
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) fun _ ↦ hε
  have hcont_P0 : Continuous (poissonKernel t : E → ℝ) := by
    have heq : (poissonKernel t : E → ℝ) = fun y : E ↦
        Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) * Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) *
          t * (‖y‖ ^ 2 + t ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) := by
      ext y; exact poissonKernel_def t y
    rw [heq]
    exact continuous_const.mul (((continuous_norm.pow 2).add continuous_const).rpow_const
      fun y ↦ Or.inl (by dsimp; exact (by positivity : 0 < ‖y‖ ^ 2 + t ^ 2).ne'))
  have hcont_P : Continuous (fun y : E ↦ poissonKernel t (x - y)) :=
    hcont_P0.comp (continuous_const.sub continuous_id)
  have hdiff_u : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E) :=
    hu.differentiableOn one_ne_zero
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, |u y ε| ≤ C * (1 + ‖y‖ ^ γ) := by
    by_cases hα_pos : 0 < α
    · set C0 : ℝ := |u 0 ε| + A * ε ^ (α - 1) * ε + A * (1 + 2 / α)
      refine ⟨C0, by positivity, fun y ↦ ?_⟩
      have htri : |u y ε| ≤ |u 0 ε| + |u y ε - u 0 ε| := by
        simpa [sub_add_cancel] using abs_add_le (u 0 ε) (u y ε - u 0 ε)
      have h1_le : (1 : ℝ) ≤ 1 + ‖y‖ ^ γ :=
        le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
      by_cases hy : ‖y‖ ≤ ε
      · have h1 := abs_sub_le_of_norm_le_height hdiff_u hgrad hε (x := y) (x₀ := 0)
        simp only [sub_zero] at h1
        have h2 : A * ε ^ (α - 1) * ‖y‖ ≤ A * ε ^ (α - 1) * ε :=
          mul_le_mul_of_nonneg_left hy (by positivity)
        have hstep : |u y ε| ≤ C0 := by
          dsimp [C0]; linarith [show 0 ≤ A * (1 + 2 / α) by positivity]
        exact hstep.trans (le_mul_of_one_le_right (by positivity) h1_le)
      · have hy' : ε < ‖y‖ := lt_of_not_ge hy
        have h1 := abs_sub_le_of_height_lt_norm_pos hα_pos hA hu hgrad hε
          (x := y) (x₀ := 0) (by simpa using hy')
        simp only [sub_zero] at h1
        have hpow : ‖y‖ ^ α ≤ 1 + ‖y‖ ^ γ := by
          by_cases hy1 : ‖y‖ ≤ 1
          · exact (Real.rpow_le_one (norm_nonneg y) hy1 hα_pos.le).trans h1_le
          · exact (Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge hy1).le hα_le_γ).trans
              (le_add_of_nonneg_left zero_le_one)
        have h1' : |u y ε - u 0 ε| ≤ A * (1 + 2 / α) * (1 + ‖y‖ ^ γ) :=
          h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        have h0' : |u 0 ε| ≤ |u 0 ε| * (1 + ‖y‖ ^ γ) :=
          le_mul_of_one_le_right (abs_nonneg _) h1_le
        have hC0_ge : |u 0 ε| + A * (1 + 2 / α) ≤ C0 := by
          dsimp [C0]; linarith [show 0 ≤ A * ε ^ (α - 1) * ε by positivity]
        calc |u y ε| ≤ |u 0 ε| * (1 + ‖y‖ ^ γ) + A * (1 + 2 / α) * (1 + ‖y‖ ^ γ) := by linarith
          _ = (|u 0 ε| + A * (1 + 2 / α)) * (1 + ‖y‖ ^ γ) := by ring
          _ ≤ C0 * (1 + ‖y‖ ^ γ) := mul_le_mul_of_nonneg_right hC0_ge (by linarith)
    · by_cases hα_neg : α < 0
      · set C0 : ℝ := |u 0 ε| + A * ε ^ (α - 1) * ε + A * (1 + 2 / |α|) * ε ^ α
        refine ⟨C0, by positivity, fun y ↦ ?_⟩
        have htri : |u y ε| ≤ |u 0 ε| + |u y ε - u 0 ε| := by
          simpa [sub_add_cancel] using abs_add_le (u 0 ε) (u y ε - u 0 ε)
        have h1_le : (1 : ℝ) ≤ 1 + ‖y‖ ^ γ :=
          le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        have hstep : |u y ε| ≤ C0 := by
          by_cases hy : ‖y‖ ≤ ε
          · have h1 := abs_sub_le_of_norm_le_height hdiff_u hgrad hε (x := y) (x₀ := 0)
            simp only [sub_zero] at h1
            have h2 : A * ε ^ (α - 1) * ‖y‖ ≤ A * ε ^ (α - 1) * ε :=
              mul_le_mul_of_nonneg_left hy (by positivity)
            dsimp [C0]
            have hnon : 0 ≤ A * (1 + 2 / |α|) * ε ^ α := by positivity
            linarith
          · have hy' : ε < ‖y‖ := lt_of_not_ge hy
            have h1 := abs_sub_le_of_height_lt_norm_neg hα_neg hA hu hgrad hε
              (x := y) (x₀ := 0) (by simpa using hy')
            dsimp [C0]
            have hnon : 0 ≤ A * ε ^ (α - 1) * ε := by positivity
            linarith
        exact hstep.trans (le_mul_of_one_le_right (by positivity) h1_le)
      · have hα0 : α = 0 := le_antisymm (not_lt.mp hα_pos) (not_lt.mp hα_neg)
        subst hα0
        have hγ_half : γ = 1 / 2 := by dsimp [γ]; norm_num
        set C0 : ℝ := |u 0 ε| + A + A * (1 + 4 * ε ^ (-(1 / 2 : ℝ)))
        refine ⟨C0, by positivity, fun y ↦ ?_⟩
        have htri : |u y ε| ≤ |u 0 ε| + |u y ε - u 0 ε| := by
          simpa [sub_add_cancel] using abs_add_le (u 0 ε) (u y ε - u 0 ε)
        have h1_le : (1 : ℝ) ≤ 1 + ‖y‖ ^ γ :=
          le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        by_cases hy : ‖y‖ ≤ ε
        · have h1 := abs_sub_le_of_norm_le_height (α := 0) hdiff_u hgrad hε (x := y) (x₀ := 0)
          simp only [sub_zero, zero_sub, Real.rpow_neg_one] at h1
          have h2 : A * ε⁻¹ * ‖y‖ ≤ A := by
            calc A * ε⁻¹ * ‖y‖ ≤ A * ε⁻¹ * ε := mul_le_mul_of_nonneg_left hy (by positivity)
              _ = A := by field_simp
          have hstep : |u y ε| ≤ C0 := by
            dsimp [C0]
            have hnon : 0 ≤ A * (1 + 4 * ε ^ (-(1 / 2 : ℝ))) := by positivity
            linarith
          exact hstep.trans (le_mul_of_one_le_right (by positivity) h1_le)
        · have hy' : ε < ‖y‖ := lt_of_not_ge hy
          have hy_pos : 0 < ‖y‖ := hε.trans hy'
          have h1 := abs_sub_le_of_height_lt_norm_zero hu (by simpa using hgrad) hε
            (x := y) (x₀ := 0) (by simpa using hy')
          simp only [sub_zero] at h1
          have hdiv_pos : 0 < ‖y‖ / ε := div_pos hy_pos hε
          have hlog : Real.log (‖y‖ / ε) ≤ 2 * (‖y‖ / ε) ^ (1 / 2 : ℝ) := by
            have hpos : 0 < (‖y‖ / ε) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hdiv_pos _
            have hlt := Real.log_le_sub_one_of_pos hpos
            rw [Real.log_rpow hdiv_pos] at hlt
            linarith
          have hpow_div : (‖y‖ / ε) ^ (1 / 2 : ℝ) = ε ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ γ := by
            rw [hγ_half, div_eq_mul_inv, Real.mul_rpow (norm_nonneg y) (by positivity),
              Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, mul_comm]
          have h1' : |u y ε - u 0 ε| ≤
              A * (1 + 4 * ε ^ (-(1 / 2 : ℝ))) * (1 + ‖y‖ ^ γ) := by
            rw [hpow_div] at hlog
            have hlog2 : 1 + 2 * Real.log (‖y‖ / ε) ≤
                (1 + 4 * ε ^ (-(1 / 2 : ℝ))) * (1 + ‖y‖ ^ γ) := by
              nlinarith [Real.rpow_nonneg hε.le (-(1 / 2 : ℝ)), Real.rpow_nonneg (norm_nonneg y) γ]
            calc |u y ε - u 0 ε|
              _ ≤ A * (1 + 2 * Real.log (‖y‖ / ε)) := h1
              _ ≤ A * ((1 + 4 * ε ^ (-(1 / 2 : ℝ))) * (1 + ‖y‖ ^ γ)) :=
                  mul_le_mul_of_nonneg_left hlog2 hA
              _ = A * (1 + 4 * ε ^ (-(1 / 2 : ℝ))) * (1 + ‖y‖ ^ γ) := by ring
          have h0' : |u 0 ε| ≤ |u 0 ε| * (1 + ‖y‖ ^ γ) :=
            le_mul_of_one_le_right (abs_nonneg _) h1_le
          have hC0_ge : |u 0 ε| + A * (1 + 4 * ε ^ (-(1 / 2 : ℝ))) ≤ C0 := by
            dsimp [C0]; linarith
          calc |u y ε|
            _ ≤ (|u 0 ε| + A * (1 + 4 * ε ^ (-(1 / 2 : ℝ)))) * (1 + ‖y‖ ^ γ) := by linarith
            _ ≤ C0 * (1 + ‖y‖ ^ γ) := mul_le_mul_of_nonneg_right hC0_ge (by linarith)
  have hdom_int : Integrable (fun y : E ↦
      C * (1 + ‖x‖ ^ γ + ‖x - y‖ ^ γ) * poissonKernel t (x - y)) := by
    have hP_int : Integrable (fun y : E ↦ poissonKernel t (x - y)) :=
      (integrable_poissonKernel ht).comp_sub_left x
    have hP_norm_int : Integrable (fun y : E ↦ ‖x - y‖ ^ γ * poissonKernel t (x - y)) := by
      have h0 : Integrable (fun z : E ↦ ‖z‖ ^ γ * poissonKernel t z) := by
        set n : ℝ := (finrank ℝ E : ℝ)
        set cP : ℝ := Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2)) * t
        have hcP : 0 < cP := by
          dsimp [cP]
          have := Real.Gamma_pos_of_pos (show 0 < (n + 1) / 2 by positivity)
          have := Real.rpow_pos_of_pos Real.pi_pos (-((n + 1) / 2))
          positivity
        have hdom := (TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) ht.ne'
          (show n < n + 1 - γ by linarith)).const_mul cP
        have hmeas : AEStronglyMeasurable (fun z : E ↦ ‖z‖ ^ γ * poissonKernel t z) volume :=
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hγ_pos.le).mul hcont_P0).aestronglyMeasurable
        refine hdom.mono' hmeas (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) γ)
          (poissonKernel_pos ht z).le), poissonKernel_def]
        change ‖z‖ ^ γ * (cP * (‖z‖ ^ 2 + t ^ 2) ^ (-((n + 1) / 2))) ≤
          cP * (t ^ 2 + ‖z‖ ^ 2) ^ (-(n + 1 - γ) / 2)
        have hz_le : ‖z‖ ^ γ ≤ (t ^ 2 + ‖z‖ ^ 2) ^ (γ / 2) := by
          rw [show γ / 2 = (1 / 2 : ℝ) * γ by ring, Real.rpow_mul (by positivity),
            ← Real.sqrt_eq_rpow]
          have hsqz : ‖z‖ ≤ Real.sqrt (t ^ 2 + ‖z‖ ^ 2) := by
            calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
              _ ≤ Real.sqrt (t ^ 2 + ‖z‖ ^ 2) :=
                  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t))
          exact Real.rpow_le_rpow (norm_nonneg z) hsqz hγ_pos.le
        have hcomb : (t ^ 2 + ‖z‖ ^ 2) ^ (γ / 2) * (t ^ 2 + ‖z‖ ^ 2) ^ (-((n + 1) / 2)) =
            (t ^ 2 + ‖z‖ ^ 2) ^ (-(n + 1 - γ) / 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        rw [add_comm (‖z‖ ^ 2) (t ^ 2), mul_left_comm]
        calc cP * (‖z‖ ^ γ * (t ^ 2 + ‖z‖ ^ 2) ^ (-((n + 1) / 2)))
          _ ≤ cP * ((t ^ 2 + ‖z‖ ^ 2) ^ (γ / 2) * (t ^ 2 + ‖z‖ ^ 2) ^ (-((n + 1) / 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hz_le (Real.rpow_nonneg (by positivity) _)) hcP.le
          _ = cP * (t ^ 2 + ‖z‖ ^ 2) ^ (-(n + 1 - γ) / 2) := by rw [hcomb]
      exact h0.comp_sub_left x
    have heq : (fun y : E ↦ C * (1 + ‖x‖ ^ γ + ‖x - y‖ ^ γ) * poissonKernel t (x - y)) =
        fun y ↦ (C * (1 + ‖x‖ ^ γ)) * poissonKernel t (x - y) +
          C * (‖x - y‖ ^ γ * poissonKernel t (x - y)) := by ext y; ring
    rw [heq]
    exact (hP_int.const_mul _).add (hP_norm_int.const_mul C)
  refine hdom_int.mono' (hcont_P.mul hcont_u).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ht (x - y)), mul_comm]
  have hy_sub : ‖y‖ ^ γ ≤ ‖x‖ ^ γ + ‖x - y‖ ^ γ := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have : y = x - (x - y) := by abel
      calc ‖y‖ = ‖x - (x - y)‖ := by rw [← this]
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
    exact (Real.rpow_le_rpow (norm_nonneg y) htri hγ_pos.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg (x - y)) hγ_pos.le hγ_lt.le)
  exact mul_le_mul_of_nonneg_right
    ((hC y).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)) (poissonKernel_pos ht (x - y)).le

end HyperbolicOscillation

end MeasureTheory
