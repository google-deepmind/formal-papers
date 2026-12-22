/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.CoulombBallIdentity
public import PaperLib.Analysis.LiebThirring.DensityMatrix
public import PaperLib.Analysis.LiebThirring.HartreeFockMuller

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Newton's Ball Potential, Radial Windows, and Coulomb Convolution Monotonicity

This module proves Newton's three-dimensional ball-potential evaluation, deduces the spherical-shell
domination bound used in Thomas--Fermi mass-escape estimates, constructs an explicit $C^1_c$ radial
coherent-state window $g_\ell$ satisfying Newton's exterior Coulomb averaging identity, and proves
that convolving a nonnegative three-dimensional density with any probability density never increases
its direct Coulomb energy.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.PotentialTheory.radialWindowNormConst`: normalization constant $\sqrt{3465 / (512\pi)}$.
* `PaperLib.PotentialTheory.radialWindow`: unit radial window $g_0(x) = c_0 (1 - \|x\|^2)_+^2$.
* `PaperLib.PotentialTheory.scaledRadialWindow`: rescaled window
  $g_\ell(x) = \ell^{-3/2} g_0(x/\ell)$.

## Main results

* `PaperLib.PotentialTheory.integrable_inv_norm_sub_ball`,
  `PaperLib.PotentialTheory.integral_inv_norm_sub_ball_eq`: Newton's three-dimensional ball
  potential.
* `PaperLib.PotentialTheory.integral_inv_norm_sub_shell_le`: spherical-shell Coulomb domination.
* `PaperLib.PotentialTheory.integral_scaledRadialWindow_sq`,
  `PaperLib.PotentialTheory.scaledRadialWindow_mem_w12`,
  `PaperLib.PotentialTheory.dirichletEnergy_scaledRadialWindow`,
  `PaperLib.PotentialTheory.integral_scaledRadialWindow_sq_div_norm_sub_le`,
  `PaperLib.PotentialTheory.integral_scaledRadialWindow_sq_div_norm_sub_eq`: normalization,
  $W^{1,2}$ regularity, Dirichlet energy $11 / \ell^2$, and Newton exterior Coulomb identity for
  $g_\ell$.
* `PaperLib.PotentialTheory.directCoulombEnergy_conv_le`: direct Coulomb monotonicity under
  convolution with a nonnegative probability density.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**,
  American Mathematical Society (2001), Chapter 9. DOI: `10.1090/gsm/014`.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2009). DOI: `10.1017/cbo9780511819681`.
* C. Fefferman and R. de la Llave, *Relativistic stability of matter. I*, Rev. Mat. Iberoam.
  **2** (1986), no. 1–2, 119–213. DOI: `10.4171/rmi/30`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal Gradient Real ContDiff

namespace PaperLib.PotentialTheory

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Coordinate Splitting and Newton's 3D Ball Potential -/

section NewtonBall

private def splitThree (p : ℝ × R2) : R3 :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (p.1, p.2.ofLp))

private lemma measurePreserving_splitThree :
    MeasurePreserving splitThree (volume : Measure (ℝ × R2)) (volume : Measure R3) := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.ofLp 2 (Fin 2 → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod ℝ R2, Measure.volume_eq_prod ℝ (Fin 2 → ℝ)]
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have h3 : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact (h3.comp h2).comp h1

private lemma splitThree_apply_zero (t : ℝ) (u : R2) : splitThree (t, u) 0 = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) 0 t u.ofLp

private lemma splitThree_apply_one (t : ℝ) (u : R2) : splitThree (t, u) 1 = u 0 :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 0 t u.ofLp 0

private lemma splitThree_apply_two (t : ℝ) (u : R2) : splitThree (t, u) 2 = u 1 :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 0 t u.ofLp 1

private lemma norm_sq_splitThree (t : ℝ) (u : R2) :
    ‖splitThree (t, u)‖ ^ 2 = t ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
    splitThree_apply_zero, splitThree_apply_one, splitThree_apply_two,
    Real.norm_eq_abs, sq_abs, add_assoc]

private lemma norm_sq_splitThree_sub_axis (a t : ℝ) (u : R2) :
    ‖splitThree (t, u) - a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 =
      (t - a) ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  have e0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0 = 1 :=
    Pi.single_eq_same (M := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) (1 : ℝ)
  have e1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 1 = 0 :=
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0) (1 : ℝ)
  have e2 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 2 = 0 :=
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0) (1 : ℝ)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, splitThree_apply_zero,
    splitThree_apply_one, splitThree_apply_two, e0, e1, e2, mul_one, mul_zero, sub_zero,
    Real.norm_eq_abs, sq_abs, add_assoc]

private lemma integral_inv_sqrt_disk {c s : ℝ} (hs : 0 < s) (hc : c ≠ 0) :
    ∫ u in ball (0 : R2) s, (Real.sqrt (c ^ 2 + ‖u‖ ^ 2))⁻¹ =
      2 * Real.pi * (Real.sqrt (c ^ 2 + s ^ 2) - |c|) := by
  let f : ℝ → ℝ := (Iio s).indicator (fun r ↦ (Real.sqrt (c ^ 2 + r ^ 2))⁻¹)
  have hind : ∫ u in ball (0 : R2) s, (Real.sqrt (c ^ 2 + ‖u‖ ^ 2))⁻¹ =
      ∫ u : R2, f ‖u‖ := by
    rw [← integral_indicator isOpen_ball.measurableSet]
    congr 1; ext u
    simp [f, Metric.mem_ball, dist_zero_right, indicator]
  rw [hind, MeasureTheory.integral_fun_norm_addHaar (volume : Measure R2) f]
  have hfin : Module.finrank ℝ R2 = 2 := finrank_euclideanSpace_fin
  have hvol : volume.real (ball (0 : R2) 1) = Real.pi := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_nonneg]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • f r = Real.sqrt (c ^ 2 + s ^ 2) - |c| := by
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • f r =
        ∫ r in Ioo (0 : ℝ) s, r * (Real.sqrt (c ^ 2 + r ^ 2))⁻¹ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hrs : r < s
        · simp [f, hr0, hrs]
        · simp [f, hr0, hrs]
      · simp [f, hr0]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
    let F : ℝ → ℝ := fun r ↦ Real.sqrt (c ^ 2 + r ^ 2)
    have hderiv : ∀ r ∈ Set.uIcc 0 s, HasDerivAt F (r * (Real.sqrt (c ^ 2 + r ^ 2))⁻¹) r := by
      intro r _
      have hpos : 0 < c ^ 2 + r ^ 2 := by positivity
      have h1 : HasDerivAt (fun t : ℝ ↦ c ^ 2 + t ^ 2) (2 * r) r :=
        ((hasDerivAt_const r (c ^ 2)).add ((hasDerivAt_id r).pow 2)).congr_deriv (by dsimp; ring)
      have h2 := h1.sqrt hpos.ne'
      exact h2.congr_deriv (by field_simp [Real.sqrt_ne_zero'.mpr hpos])
    have hint : IntervalIntegrable (fun r : ℝ ↦ r * (Real.sqrt (c ^ 2 + r ^ 2))⁻¹) volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_id.mul (ContinuousOn.inv₀ ?_ fun r _ ↦ ?_)
      · exact (continuous_const.add (continuous_id.pow 2)).sqrt.continuousOn
      · exact (Real.sqrt_pos.mpr (by positivity : 0 < c ^ 2 + r ^ 2)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F, Real.sqrt_sq_eq_abs]
  rw [hfin, hvol, hrad]
  simp only [smul_eq_mul]; ring

/-- Integrability of `x ↦ ‖x - y‖⁻¹` on any open ball `B_R(0) ⊂ ℝ³`. -/
theorem integrable_inv_norm_sub_ball (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹)
      (ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume := by
  by_cases hR : R ≤ 0
  · rw [Metric.ball_eq_empty.mpr hR]; exact integrableOn_empty
  · push Not at hR
    have hsub : ball (0 : R3) R ⊆ ball y (R + ‖y‖) := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hx
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ < R + ‖y‖ := by linarith
    have h : IntegrableOn (fun x : R3 ↦ ‖y - x‖ ^ (-1 : ℝ)) (ball y (R + ‖y‖)) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball
        (by rw [finrank_euclideanSpace_fin]; norm_num) y
    refine (h.congr_fun (fun x _ ↦ ?_) isOpen_ball.measurableSet).mono_set hsub
    rw [norm_sub_rev, Real.rpow_neg_one]

private lemma volume_real_unitBall : volume.real (ball (0 : R3) 1) = (4 / 3 : ℝ) * Real.pi := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  ring

private lemma integral_inv_norm_ball_zero {R : ℝ} (hR : 0 < R) :
    ∫ x in ball (0 : R3) R, ‖x‖⁻¹ = 2 * Real.pi * R ^ 2 := by
  let f : ℝ → ℝ := (Iio R).indicator (fun r ↦ r⁻¹)
  have hind : ∫ x in ball (0 : R3) R, ‖x‖⁻¹ = ∫ x : R3, f ‖x‖ := by
    rw [← integral_indicator isOpen_ball.measurableSet]
    congr 1; ext x
    simp [f, Metric.mem_ball, dist_zero_right, indicator]
  rw [hind, MeasureTheory.integral_fun_norm_addHaar (volume : Measure R3) f]
  have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = R ^ 2 / 2 := by
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = ∫ r in Ioo (0 : ℝ) R, r := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hrR : r < R
        · simp only [Set.mem_Ioi, Set.mem_Ioo, hr0, hrR, and_self, indicator_of_mem, f,
            Set.mem_Iio, smul_eq_mul]
          field_simp [hr0.ne']
        · simp [f, hr0, hrR]
      · simp [f, hr0]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
    simp
  rw [hfin, volume_real_unitBall, hrad]
  simp only [smul_eq_mul]
  ring

private lemma integral_sqrt_linear {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∫ t in (-R)..R, Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * t) =
      ((R + a) ^ 3 - |R - a| ^ 3) / (3 * a) := by
  let F : ℝ → ℝ := fun t ↦ -((R ^ 2 + a ^ 2 - 2 * a * t) ^ (3 / 2 : ℝ)) / (3 * a)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * t))
      (Set.uIcc (-R) R) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).sqrt.continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (-R) R,
      HasDerivAt F (Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * t)) t := by
    intro t ht
    have hpos : 0 < R ^ 2 + a ^ 2 - 2 * a * t := by
      have h1 : t < R := ht.2
      nlinarith [sq_nonneg (R - a)]
    have hlin : HasDerivAt (fun s : ℝ ↦ R ^ 2 + a ^ 2 - 2 * a * s) (-2 * a) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * a * s) (2 * a) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * a)
      have h2 := (hasDerivAt_const t (R ^ 2 + a ^ 2)).sub h1
      exact h2.congr_deriv (by ring)
    have hpow := hlin.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')
    have hF := (hpow.neg).div_const (3 * a)
    refine hF.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    field_simp [ha.ne']
  have hFcont : ContinuousOn F (Set.uIcc (-R) R) := by
    refine (((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).neg.div_const _).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -R ≤ R)
    (by simpa [Set.uIcc_of_le (by linarith : -R ≤ R)] using hFcont) hderiv hcont.intervalIntegrable]
  have hR_eq : R ^ 2 + a ^ 2 - 2 * a * R = |R - a| ^ 2 := by rw [sq_abs]; ring
  have hmR_eq : R ^ 2 + a ^ 2 - 2 * a * (-R) = (R + a) ^ 2 := by ring
  have hp1 : (|R - a| ^ 2) ^ (3 / 2 : ℝ) = |R - a| ^ 3 := by
    rw [← Real.rpow_natCast |R - a| 2, ← Real.rpow_mul (abs_nonneg _),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp2 : ((R + a) ^ 2) ^ (3 / 2 : ℝ) = (R + a) ^ 3 := by
    rw [← Real.rpow_natCast (R + a) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  dsimp only [F]
  rw [hR_eq, hmR_eq, hp1, hp2]
  ring

private lemma integral_abs_sub_symm {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∫ t in (-R)..R, |t - a| = if a ≤ R then R ^ 2 + a ^ 2 else 2 * R * a := by
  have hint_abs (u v : ℝ) : IntervalIntegrable (fun t : ℝ ↦ |t - a|) volume u v :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable u v
  have hint_c (u v : ℝ) : IntervalIntegrable (fun _ : ℝ ↦ a) volume u v :=
    intervalIntegrable_const
  have hint_t (u v : ℝ) : IntervalIntegrable (fun t : ℝ ↦ t) volume u v :=
    continuous_id.intervalIntegrable u v
  split_ifs with haR
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_abs (-R) a) (hint_abs a R)]
    have h1 : ∫ t in (-R)..a, |t - a| = ∫ t in (-R)..a, (a - t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        rw [abs_of_nonpos (by linarith [ht.2])]; ring
    have h2 : ∫ t in a..R, |t - a| = ∫ t in a..R, (t - a) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le haR] at ht
        rw [abs_of_nonneg (by linarith [ht.1])]
    rw [h1, h2,
      intervalIntegral.integral_sub (hint_c (-R) a) (hint_t (-R) a),
      intervalIntegral.integral_sub (hint_t a R) (hint_c a R),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      integral_id, integral_id]
    simp only [smul_eq_mul]
    ring
  · push Not at haR
    have h1 : ∫ t in (-R)..R, |t - a| = ∫ t in (-R)..R, (a - t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        rw [abs_of_nonpos (by linarith [ht.2])]; ring
    rw [h1, intervalIntegral.integral_sub (hint_c (-R) R) (hint_t (-R) R),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring

private lemma integral_inv_norm_sub_axis {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∫ x in ball (0 : R3) R, ‖x - a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖⁻¹ =
      if a ≤ R then 2 * Real.pi * (R ^ 2 - a ^ 2 / 3)
      else 4 * Real.pi * R ^ 3 / (3 * a) := by
  let y : R3 := a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let F : R3 → ℝ := (ball (0 : R3) R).indicator (fun x ↦ ‖x - y‖⁻¹)
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr (integrable_inv_norm_sub_ball R y)
  have hsplit_emb : MeasurableEmbedding splitThree := by
    have he1 : MeasurableEmbedding (Prod.map (id : ℝ → ℝ) (@WithLp.ofLp 2 (Fin 2 → ℝ))) :=
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
        |>.measurableEmbedding
    have he2 : MeasurableEmbedding
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.measurableEmbedding
    have he3 : MeasurableEmbedding (@WithLp.toLp 2 (Fin 3 → ℝ)) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    exact (he3.comp he2).comp he1
  have hsplit : ∫ x in ball (0 : R3) R, ‖x - y‖⁻¹ =
      ∫ p : ℝ × R2, F (splitThree p) := by
    rw [← integral_indicator isOpen_ball.measurableSet]
    exact (measurePreserving_splitThree.integral_comp hsplit_emb F).symm
  rw [hsplit]
  have hprod_int : Integrable (fun p : ℝ × R2 ↦ F (splitThree p))
      ((volume : Measure ℝ).prod (volume : Measure R2)) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_splitThree.integrable_comp_of_integrable hF_int)
  rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
  have hslice_ae : ∀ᵐ t : ℝ,
      (∫ u : R2, F (splitThree (t, u))) =
        (Ioo (-R) R).indicator
          (fun t ↦ 2 * Real.pi * (Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * t) - |t - a|)) t := by
    have hae_ne : ∀ᵐ t : ℝ, t ≠ a := by
      rw [ae_iff]; simp
    filter_upwards [hae_ne] with t hta
    by_cases ht : t ∈ Ioo (-R) R
    · rw [indicator_of_mem ht]
      have hs_pos : 0 < Real.sqrt (R ^ 2 - t ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
      have hcongr : (fun u : R2 ↦ F (splitThree (t, u))) =
          (ball (0 : R2) (Real.sqrt (R ^ 2 - t ^ 2))).indicator
            (fun u ↦ (Real.sqrt ((t - a) ^ 2 + ‖u‖ ^ 2))⁻¹) := by
        ext u
        by_cases hu : u ∈ ball (0 : R2) (Real.sqrt (R ^ 2 - t ^ 2))
        · have hu_lt : ‖u‖ ^ 2 < R ^ 2 - t ^ 2 := by
            rw [Metric.mem_ball, dist_zero_right] at hu
            have := sq_lt_sq₀ (norm_nonneg u) hs_pos.le |>.mpr hu
            rwa [Real.sq_sqrt (by nlinarith [ht.1, ht.2])] at this
          have hmem : splitThree (t, u) ∈ ball (0 : R3) R := by
            rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
              norm_sq_splitThree]
            linarith
          dsimp only [F]
          rw [indicator_of_mem hu, indicator_of_mem hmem]
          have hnorm : ‖splitThree (t, u) - y‖ = Real.sqrt ((t - a) ^ 2 + ‖u‖ ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_splitThree_sub_axis]
          rw [hnorm]
        · have hnot : splitThree (t, u) ∉ ball (0 : R3) R := by
            intro hmem
            rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
              norm_sq_splitThree] at hmem
            apply hu
            rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg u) hs_pos.le,
              Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
            linarith
          dsimp only [F]
          rw [indicator_of_notMem hu, indicator_of_notMem hnot]
      rw [hcongr, integral_indicator isOpen_ball.measurableSet,
        integral_inv_sqrt_disk hs_pos (sub_ne_zero.mpr hta)]
      have hsq : (t - a) ^ 2 + Real.sqrt (R ^ 2 - t ^ 2) ^ 2 = R ^ 2 + a ^ 2 - 2 * a * t := by
        rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; ring
      rw [hsq]
    · rw [indicator_of_notMem ht]
      have hzero : ∀ u : R2, F (splitThree (t, u)) = 0 := fun u ↦ by
        apply indicator_of_notMem
        intro hmem
        rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
          norm_sq_splitThree] at hmem
        apply ht
        have hlt : t ^ 2 < R ^ 2 := by nlinarith [sq_nonneg ‖u‖]
        rw [Set.mem_Ioo]
        constructor <;> nlinarith
      simp [hzero]
  have hint_sq : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * t))
      volume (-R) R :=
    (continuous_const.sub (continuous_const.mul continuous_id)).sqrt.intervalIntegrable _ _
  have hint_ab : IntervalIntegrable (fun t : ℝ ↦ |t - a|) volume (-R) R :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable _ _
  rw [integral_congr_ae hslice_ae, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_sq hint_ab,
    integral_sqrt_linear hR ha, integral_abs_sub_symm hR ha]
  split_ifs with haR
  · rw [abs_of_nonneg (sub_nonneg.mpr haR)]
    field_simp [ha.ne']
    ring
  · push Not at haR
    rw [abs_of_neg (sub_neg.mpr haR)]
    field_simp [ha.ne']
    ring

/-- **Newton's three-dimensional ball potential**: for $R > 0$ and $y \in \mathbb{R}^3$,
$$\int_{B_R(0)} \frac{dx}{\|x - y\|} =
  \begin{cases}
    2\pi\bigl(R^2 - \frac{1}{3}\|y\|^2\bigr), & \|y\| \le R,\\
    \frac{4\pi R^3}{3\|y\|}, & \|y\| > R.
  \end{cases}$$ -/
theorem integral_inv_norm_sub_ball_eq {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x - y‖⁻¹ =
      if ‖y‖ ≤ R then 2 * Real.pi * (R ^ 2 - ‖y‖ ^ 2 / 3)
      else 4 * Real.pi * R ^ 3 / (3 * ‖y‖) := by
  by_cases hy : y = 0
  · subst hy
    simp [hR.le, integral_inv_norm_ball_zero hR]
  · have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u₀ : R3 := ‖y‖⁻¹ • y
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have horth : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ ↦ u₀)) :=
      ⟨fun _ ↦ hu₀_norm, fun i j hij ↦ absurd (Subtype.ext (i.property.trans j.property.symm)) hij⟩
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)) horth
    let rot : R3 ≃ₗᵢ[ℝ] R3 := b.repr.symm
    have hrot_y : rot (‖y‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = y := by
      rw [map_smul, OrthonormalBasis.repr_symm_single, hb 0 (Set.mem_singleton 0)]
      simp [u₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    let F : R3 → ℝ := (ball (0 : R3) R).indicator (fun x ↦ ‖x - y‖⁻¹)
    have hcomp : ∫ x in ball (0 : R3) R, ‖x - y‖⁻¹ =
        ∫ x in ball (0 : R3) R, ‖x - ‖y‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖⁻¹ := by
      rw [← integral_indicator isOpen_ball.measurableSet,
        ← integral_indicator isOpen_ball.measurableSet]
      rw [← rot.measurePreserving.integral_comp
        rot.toHomeomorph.toMeasurableEquiv.measurableEmbedding F]
      congr 1; ext x
      simp only [F]
      have hmem : rot x ∈ ball (0 : R3) R ↔ x ∈ ball (0 : R3) R := by
        simp [Metric.mem_ball, dist_zero_right]
      have hsub : ‖rot x - y‖ = ‖x - ‖y‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ := by
        conv_lhs => rw [← hrot_y, ← map_sub]
        exact LinearIsometryEquiv.norm_map rot _
      by_cases hx : x ∈ ball (0 : R3) R
      · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, hsub]
      · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
    rw [hcomp, integral_inv_norm_sub_axis hR hnorm_pos]

/-- **Spherical-shell Coulomb domination**: for $R > 0$ and every $y \in \mathbb{R}^3$,
$$\int_{B_{2R}(0) \setminus B_R(0)} \frac{dx}{\|x - y\|} \le 6\pi R^2.$$ -/
theorem integral_inv_norm_sub_shell_le {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R) \
        ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x - y‖⁻¹ ≤ 6 * Real.pi * R ^ 2 := by
  have hsub : ball (0 : R3) R ⊆ ball (0 : R3) (2 * R) := Metric.ball_subset_ball (by linarith)
  have hint2 := integrable_inv_norm_sub_ball (2 * R) y
  have hint1 := integrable_inv_norm_sub_ball R y
  have hdiff : ∫ x in ball (0 : R3) (2 * R) \ ball (0 : R3) R, ‖x - y‖⁻¹ =
      (∫ x in ball (0 : R3) (2 * R), ‖x - y‖⁻¹) - ∫ x in ball (0 : R3) R, ‖x - y‖⁻¹ := by
    have hu : ball (0 : R3) (2 * R) =
        (ball (0 : R3) (2 * R) \ ball (0 : R3) R) ∪ ball (0 : R3) R :=
      (Set.sdiff_union_of_subset hsub).symm
    have hdisj : Disjoint (ball (0 : R3) (2 * R) \ ball (0 : R3) R) (ball (0 : R3) R) :=
      disjoint_sdiff_self_left
    have hadd := setIntegral_union hdisj isOpen_ball.measurableSet
      (hint2.mono_set sdiff_subset) hint1
    rw [← hu] at hadd
    linarith
  rw [hdiff, integral_inv_norm_sub_ball_eq (by linarith) y, integral_inv_norm_sub_ball_eq hR y]
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : ‖y‖ ≤ R
  · have h2 : ‖y‖ ≤ 2 * R := by linarith
    simp only [h1, h2, ↓reduceIte]
    ring_nf; exact le_rfl
  · push Not at h1
    by_cases h2 : ‖y‖ ≤ 2 * R
    · simp only [not_le.mpr h1, h2, ↓reduceIte]
      have hy_pos : 0 < ‖y‖ := hR.trans h1
      have hfactor : 6 * Real.pi * R ^ 2 -
          (2 * Real.pi * ((2 * R) ^ 2 - ‖y‖ ^ 2 / 3) - 4 * Real.pi * R ^ 3 / (3 * ‖y‖)) =
          2 * Real.pi * (‖y‖ - R) ^ 2 * (‖y‖ + 2 * R) / (3 * ‖y‖) := by
        field_simp [hy_pos.ne']
        ring
      have hnn : 0 ≤ 2 * Real.pi * (‖y‖ - R) ^ 2 * (‖y‖ + 2 * R) / (3 * ‖y‖) := by positivity
      linarith
    · push Not at h2
      simp only [not_le.mpr h1, not_le.mpr h2, ↓reduceIte]
      have hy_pos : 0 < ‖y‖ := (by linarith : 0 < 2 * R).trans h2
      have hcalc : 4 * Real.pi * (2 * R) ^ 3 / (3 * ‖y‖) - 4 * Real.pi * R ^ 3 / (3 * ‖y‖) =
          28 * Real.pi * R ^ 3 / (3 * ‖y‖) := by
        field_simp [hy_pos.ne']; ring
      rw [hcalc, div_le_iff₀ (by positivity)]
      have hpiR2 : 0 < Real.pi * R ^ 2 := by positivity
      nlinarith

end NewtonBall

/-! ### 2. Explicit $C^1_c$ Radial Coherent-State Window -/

section RadialWindow

/-- Normalization constant $c_0 = \sqrt{3465 / (512\pi)}$ for `radialWindow`. -/
def radialWindowNormConst : ℝ := Real.sqrt (3465 / (512 * Real.pi))

/-- Definitional unfolding of `radialWindowNormConst`. -/
theorem radialWindowNormConst_def :
    radialWindowNormConst = Real.sqrt (3465 / (512 * Real.pi)) := by rfl

/-- `radialWindowNormConst` is strictly positive. -/
theorem radialWindowNormConst_pos : 0 < radialWindowNormConst := by
  rw [radialWindowNormConst_def]
  exact Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)

/-- Unit radial coherent-state window $g_0(x) = c_0 (1 - \|x\|^2)_+^2$ on $\mathbb{R}^3$. -/
def radialWindow (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  radialWindowNormConst * (max 0 (1 - ‖x‖ ^ 2)) ^ 2

/-- Definitional unfolding of `radialWindow`. -/
theorem radialWindow_def (x : EuclideanSpace ℝ (Fin 3)) :
    radialWindow x = radialWindowNormConst * (max 0 (1 - ‖x‖ ^ 2)) ^ 2 := by rfl

/-- Rescaled radial coherent-state window $g_\ell(x) = \ell^{-3/2} g_0(x / \ell)$ for $\ell > 0$. -/
def scaledRadialWindow (ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ℓ ^ (-(3 / 2 : ℝ)) * radialWindow (ℓ⁻¹ • x)

/-- Definitional unfolding of `scaledRadialWindow`. -/
theorem scaledRadialWindow_def (ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scaledRadialWindow ℓ x = ℓ ^ (-(3 / 2 : ℝ)) * radialWindow (ℓ⁻¹ • x) := by rfl

/-- Nonnegativity of `radialWindow`. -/
theorem radialWindow_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ radialWindow x := by
  rw [radialWindow_def]; exact mul_nonneg radialWindowNormConst_pos.le (sq_nonneg _)

/-- Nonnegativity of `scaledRadialWindow` for `ℓ > 0`. -/
theorem scaledRadialWindow_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ scaledRadialWindow ℓ x := by
  rw [scaledRadialWindow_def]
  exact mul_nonneg (Real.rpow_nonneg hℓ.le _) (radialWindow_nonneg _)

/-- Evenness of `radialWindow`. -/
theorem radialWindow_neg (x : EuclideanSpace ℝ (Fin 3)) : radialWindow (-x) = radialWindow x := by
  simp [radialWindow_def]

/-- Evenness of `scaledRadialWindow`. -/
theorem scaledRadialWindow_neg (ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scaledRadialWindow ℓ (-x) = scaledRadialWindow ℓ x := by
  simp [scaledRadialWindow_def, radialWindow_neg]

/-- `radialWindow` vanishes outside the open unit ball `B_1(0)`. -/
theorem radialWindow_eq_zero_of_one_le {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 ≤ ‖x‖) :
    radialWindow x = 0 := by
  rw [radialWindow_def]
  have h1 : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
  rw [max_eq_left h1]; simp

/-- `scaledRadialWindow ℓ` vanishes outside `B_ℓ(0)`. -/
theorem scaledRadialWindow_eq_zero_of_le {ℓ : ℝ} (hℓ : 0 < ℓ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ℓ ≤ ‖x‖) : scaledRadialWindow ℓ x = 0 := by
  rw [scaledRadialWindow_def]
  have h1 : 1 ≤ ‖ℓ⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le),
      inv_mul_eq_div, one_le_div hℓ]
    exact hx
  rw [radialWindow_eq_zero_of_one_le h1, mul_zero]

/-- Continuity of `radialWindow`. -/
@[fun_prop]
theorem continuous_radialWindow : Continuous radialWindow := by
  unfold radialWindow
  exact continuous_const.mul ((continuous_const.max (continuous_const.sub
    (continuous_norm.pow 2))).pow 2)

/-- Continuity of `scaledRadialWindow ℓ`. -/
@[fun_prop]
theorem continuous_scaledRadialWindow (ℓ : ℝ) : Continuous (scaledRadialWindow ℓ) := by
  unfold scaledRadialWindow
  exact continuous_const.mul (continuous_radialWindow.comp (continuous_const_smul ℓ⁻¹))

/-- Compact support of `scaledRadialWindow ℓ` for `ℓ > 0`. -/
theorem hasCompactSupport_scaledRadialWindow {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasCompactSupport (scaledRadialWindow ℓ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) ℓ) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (scaledRadialWindow_eq_zero_of_le hℓ hgt.le)

/-- Exact $L^2$ normalization of `radialWindow`: `∫ x, (radialWindow x)^2 = 1`. -/
theorem integral_radialWindow_sq : ∫ x : EuclideanSpace ℝ (Fin 3), radialWindow x ^ 2 = 1 := by
  let f : ℝ → ℝ := fun r ↦ radialWindowNormConst ^ 2 * (max 0 (1 - r ^ 2)) ^ 4
  have hfun : (fun x : R3 ↦ radialWindow x ^ 2) = fun x : R3 ↦ f ‖x‖ := by
    ext x; simp only [radialWindow_def, f]; ring
  rw [hfun, MeasureTheory.integral_fun_norm_addHaar (volume : Measure R3) f]
  have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r =
      radialWindowNormConst ^ 2 * (128 / 3465 : ℝ) := by
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r =
        ∫ r in Ioo (0 : ℝ) 1, radialWindowNormConst ^ 2 * (r ^ 2 * (1 - r ^ 2) ^ 4) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hr1 : r < 1
        · simp only [Set.mem_Ioi, Set.mem_Ioo, hr0, hr1, and_self, indicator_of_mem, f,
            smul_eq_mul, max_eq_right (by nlinarith : (0 : ℝ) ≤ 1 - r ^ 2)]
          ring
        · push Not at hr1
          simp only [Set.mem_Ioi, Set.mem_Ioo, hr0, not_lt.mpr hr1, and_false, indicator_of_mem,
            indicator_of_notMem, not_false_eq_true, f, smul_eq_mul,
            max_eq_left (by nlinarith : 1 - r ^ 2 ≤ 0)]
          ring
      · simp [hr0]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    congr 1
    let P : ℝ → ℝ := fun r ↦
      r ^ 3 / 3 - 4 * r ^ 5 / 5 + 6 * r ^ 7 / 7 - 4 * r ^ 9 / 9 + r ^ 11 / 11
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P (r ^ 2 * (1 - r ^ 2) ^ 4) r := by
      intro r _
      have h1 : HasDerivAt P (r ^ 2 - 4 * r ^ 4 + 6 * r ^ 6 - 4 * r ^ 8 + r ^ 10) r := by
        dsimp only [P]
        have p3 := ((hasDerivAt_id r).pow 3).div_const 3
        have p5 := (((hasDerivAt_id r).pow 5).const_mul 4).div_const 5
        have p7 := (((hasDerivAt_id r).pow 7).const_mul 6).div_const 7
        have p9 := (((hasDerivAt_id r).pow 9).const_mul 4).div_const 9
        have p11 := ((hasDerivAt_id r).pow 11).div_const 11
        exact ((((p3.sub p5).add p7).sub p9).add p11).congr_deriv (by dsimp; ring)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.pow 2).mul ((continuous_const.sub (continuous_id.pow 2)).pow 4)
        |>.intervalIntegrable 0 1)]
    norm_num [P]
  rw [hfin, volume_real_unitBall, hrad, radialWindowNormConst_def,
    Real.sq_sqrt (by have := Real.pi_pos; positivity)]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact $L^2$ normalization of `scaledRadialWindow ℓ` for `ℓ > 0`. -/
theorem integral_scaledRadialWindow_sq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), scaledRadialWindow ℓ x ^ 2 = 1 := by
  have hsq : (fun x : R3 ↦ scaledRadialWindow ℓ x ^ 2) =
      fun x : R3 ↦ ℓ ^ (-3 : ℝ) * radialWindow (ℓ⁻¹ • x) ^ 2 := by
    ext x
    rw [scaledRadialWindow_def, mul_pow, ← Real.rpow_natCast (ℓ ^ (-(3 / 2 : ℝ))) 2,
      ← Real.rpow_mul hℓ.le]
    norm_num
  rw [hsq, integral_const_mul,
    Measure.integral_comp_smul volume (fun x : R3 ↦ radialWindow x ^ 2) ℓ⁻¹,
    integral_radialWindow_sq, finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hℓ 3), Real.rpow_neg hℓ.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero 3 hℓ.ne')

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := by
  by_cases ht : 0 < t
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ 2) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right (le_of_lt hs)]
    exact ((hasDerivAt_id t).pow 2).congr_of_eventuallyEq hev |>.congr_deriv
      (by simp [max_eq_right ht.le])
  · by_cases ht0 : t < 0
    · have hev : (fun s : ℝ ↦ (max 0 s) ^ 2) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht0] with s hs
        rw [max_eq_left (le_of_lt hs), zero_pow (by decide)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev |>.congr_deriv
        (by simp [max_eq_left ht0.le])
    · have hteq : t = 0 := le_antisymm (le_of_not_gt ht) (le_of_not_gt ht0)
      subst hteq
      rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hle : ∀ s : ℝ, ‖s⁻¹ • ((max 0 (0 + s)) ^ 2 - (max 0 (0 : ℝ)) ^ 2)‖ ≤ ‖s‖ := by
        intro s
        simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul,
          norm_mul, norm_inv, Real.norm_eq_abs]
        by_cases hs : 0 ≤ s
        · rw [max_eq_right hs, abs_of_nonneg (sq_nonneg s), abs_of_nonneg hs]
          by_cases hs0 : s = 0
          · simp [hs0]
          · field_simp [hs0]; exact le_rfl
        · rw [max_eq_left (le_of_not_ge hs), zero_pow (by decide), abs_zero, mul_zero]
          exact abs_nonneg s
      exact squeeze_zero_norm hle (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)

private lemma hasGradientAt_radialWindow (x : R3) :
    HasGradientAt radialWindow
      ((-4 * radialWindowNormConst * max 0 (1 - ‖x‖ ^ 2)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinner : HasFDerivAt (fun y : R3 ↦ ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ R3 ((2 : ℝ) • x)) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    dsimp only [id_eq] at h1
    have hfun : (fun y : R3 ↦ inner ℝ y y) = fun y : R3 ↦ ‖y‖ ^ 2 := by
      ext y; exact real_inner_self_eq_norm_sq y
    rw [hfun] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    ring
  have hsub : HasFDerivAt (fun y : R3 ↦ 1 - ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ R3 ((-2 : ℝ) • x)) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub hinner).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hcomp := (hasDerivAt_max_zero_sq (1 - ‖x‖ ^ 2)).comp_hasFDerivAt x hsub
  have hmul := hcomp.const_mul radialWindowNormConst
  dsimp only [Function.comp_def] at hmul
  have hfn : (fun y : R3 ↦ radialWindowNormConst * (max 0 (1 - ‖y‖ ^ 2)) ^ 2) = radialWindow := by
    ext y; rfl
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]
  ring

private lemma contDiff_radialWindow : ContDiff ℝ 1 radialWindow := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_radialWindow x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ radialWindow = fun x ↦
      InnerProductSpace.toDual ℝ R3
        ((-4 * radialWindowNormConst * max 0 (1 - ‖x‖ ^ 2)) • x) := by
    ext x v
    rw [(hasGradientAt_radialWindow x).hasFDerivAt.fderiv]
  rw [hfderiv]
  refine (InnerProductSpace.toDual ℝ R3).continuous.comp ?_
  exact (continuous_const.mul (continuous_const.max
    (continuous_const.sub (continuous_norm.pow 2)))).smul continuous_id

private lemma gradient_radialWindow (x : R3) :
    ∇ radialWindow x = (-4 * radialWindowNormConst * max 0 (1 - ‖x‖ ^ 2)) • x :=
  (hasGradientAt_radialWindow x).gradient

private lemma contDiff_scaledRadialWindow (ℓ : ℝ) : ContDiff ℝ 1 (scaledRadialWindow ℓ) := by
  unfold scaledRadialWindow
  exact contDiff_const.mul (contDiff_radialWindow.comp (contDiff_id.const_smul ℓ⁻¹))

private lemma gradient_scaledRadialWindow (ℓ : ℝ) (x : R3) :
    ∇ (scaledRadialWindow ℓ) x =
      (ℓ ^ (-(3 / 2 : ℝ)) * ℓ⁻¹) • ∇ radialWindow (ℓ⁻¹ • x) := by
  have hg : HasFDerivAt (fun y : R3 ↦ radialWindow (ℓ⁻¹ • y))
      (InnerProductSpace.toDual ℝ R3 (ℓ⁻¹ • ∇ radialWindow (ℓ⁻¹ • x))) x := by
    have h1 := (hasGradientAt_radialWindow (ℓ⁻¹ • x)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : R3 ↦ ℓ⁻¹ • y) (ℓ⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
      (hasFDerivAt_id x).const_smul ℓ⁻¹
    refine (h1.comp x h2).congr_fderiv ?_
    ext v
    rw [gradient_radialWindow]
    simp [InnerProductSpace.toDual_apply_apply]
  have hmul : HasGradientAt (scaledRadialWindow ℓ)
      ((ℓ ^ (-(3 / 2 : ℝ)) * ℓ⁻¹) • ∇ radialWindow (ℓ⁻¹ • x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hg.const_mul (ℓ ^ (-(3 / 2 : ℝ)))
    have hfn : (fun y : R3 ↦ ℓ ^ (-(3 / 2 : ℝ)) * radialWindow (ℓ⁻¹ • y)) =
        scaledRadialWindow ℓ := rfl
    rw [hfn] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp [mul_assoc]
  exact hmul.gradient

private lemma integral_norm_sq_gradient_radialWindow :
    ∫ x : R3, ‖∇ radialWindow x‖ ^ 2 = 11 := by
  let f : ℝ → ℝ := fun r ↦ 16 * radialWindowNormConst ^ 2 * (max 0 (1 - r ^ 2)) ^ 2 * r ^ 2
  have hfun : (fun x : R3 ↦ ‖∇ radialWindow x‖ ^ 2) = fun x : R3 ↦ f ‖x‖ := by
    ext x
    rw [gradient_radialWindow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp only [f]; ring
  rw [hfun, MeasureTheory.integral_fun_norm_addHaar (volume : Measure R3) f]
  have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r =
      16 * radialWindowNormConst ^ 2 * (8 / 315 : ℝ) := by
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r =
        ∫ r in Ioo (0 : ℝ) 1, 16 * radialWindowNormConst ^ 2 * (r ^ 4 * (1 - r ^ 2) ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hr1 : r < 1
        · simp only [Set.mem_Ioi, Set.mem_Ioo, hr0, hr1, and_self, indicator_of_mem, f,
            smul_eq_mul, max_eq_right (by nlinarith : (0 : ℝ) ≤ 1 - r ^ 2)]
          ring
        · push Not at hr1
          simp only [Set.mem_Ioi, Set.mem_Ioo, hr0, not_lt.mpr hr1, and_false, indicator_of_mem,
            indicator_of_notMem, not_false_eq_true, f, smul_eq_mul,
            max_eq_left (by nlinarith : 1 - r ^ 2 ≤ 0)]
          ring
      · simp [hr0]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    congr 1
    let P : ℝ → ℝ := fun r ↦ r ^ 5 / 5 - 2 * r ^ 7 / 7 + r ^ 9 / 9
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P (r ^ 4 * (1 - r ^ 2) ^ 2) r := by
      intro r _
      have p5 := ((hasDerivAt_id r).pow 5).div_const 5
      have p7 := (((hasDerivAt_id r).pow 7).const_mul 2).div_const 7
      have p9 := ((hasDerivAt_id r).pow 9).div_const 9
      exact ((p5.sub p7).add p9).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.pow 4).mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)
        |>.intervalIntegrable 0 1)]
    norm_num [P]
  rw [hfin, volume_real_unitBall, hrad, radialWindowNormConst_def,
    Real.sq_sqrt (by have := Real.pi_pos; positivity)]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

private lemma integral_norm_sq_gradient_scaledRadialWindow {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x : R3, ‖∇ (scaledRadialWindow ℓ) x‖ ^ 2 = 11 / ℓ ^ 2 := by
  have hfun : (fun x : R3 ↦ ‖∇ (scaledRadialWindow ℓ) x‖ ^ 2) =
      fun x : R3 ↦ ℓ ^ (-5 : ℝ) * ‖∇ radialWindow (ℓ⁻¹ • x)‖ ^ 2 := by
    ext x
    rw [gradient_scaledRadialWindow, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
      mul_pow, ← Real.rpow_natCast (ℓ ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hℓ.le,
      ← Real.rpow_neg_one ℓ, ← Real.rpow_natCast (ℓ ^ (-1 : ℝ)) 2, ← Real.rpow_mul hℓ.le,
      ← Real.rpow_add hℓ]
    norm_num
  rw [hfun, integral_const_mul,
    Measure.integral_comp_smul volume (fun x : R3 ↦ ‖∇ radialWindow x‖ ^ 2) ℓ⁻¹,
    integral_norm_sq_gradient_radialWindow, finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hℓ 3)]
  simp only [smul_eq_mul]
  rw [show ℓ ^ (-5 : ℝ) = (ℓ ^ 5)⁻¹ by
      rw [Real.rpow_neg hℓ.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  field_simp [hℓ.ne']

/-- Existence of a `W^{1,2}(ℝ³; ℝ)` Sobolev representative of `scaledRadialWindow ℓ` for `ℓ > 0`. -/
theorem scaledRadialWindow_mem_w12 {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2,
      (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] scaledRadialWindow ℓ ∧
      (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[volume]
        ∇ (scaledRadialWindow ℓ) := by
  have htop : (volume : Measure R3).restrict ((⊤ : TopologicalSpace.Opens R3) : Set R3) =
      volume := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  have hv : MemLp (scaledRadialWindow ℓ) 2
      ((volume : Measure R3).restrict ((⊤ : TopologicalSpace.Opens R3) : Set R3)) := by
    rw [htop]
    exact (continuous_scaledRadialWindow ℓ).memLp_of_hasCompactSupport
      (hasCompactSupport_scaledRadialWindow hℓ)
  have hgrad_cont : Continuous (∇ (scaledRadialWindow ℓ)) := by
    have hfun : ∇ (scaledRadialWindow ℓ) = fun x : R3 ↦
        (ℓ ^ (-(3 / 2 : ℝ)) * ℓ⁻¹) •
          ((-4 * radialWindowNormConst * max 0 (1 - ‖ℓ⁻¹ • x‖ ^ 2)) • (ℓ⁻¹ • x)) := by
      ext x; rw [gradient_scaledRadialWindow, gradient_radialWindow]
    rw [hfun]
    have hsm : Continuous (fun x : R3 ↦ ℓ⁻¹ • x) := continuous_const_smul ℓ⁻¹
    have hc : Continuous (fun x : R3 ↦ -4 * radialWindowNormConst * max 0 (1 - ‖ℓ⁻¹ • x‖ ^ 2)) :=
      continuous_const.mul (continuous_const.max (continuous_const.sub (hsm.norm.pow 2)))
    exact (hc.smul hsm).const_smul (ℓ ^ (-(3 / 2 : ℝ)) * ℓ⁻¹)
  have hgrad_supp : HasCompactSupport (∇ (scaledRadialWindow ℓ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) ℓ) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt; apply hx
    rw [gradient_scaledRadialWindow, gradient_radialWindow]
    have h1 : 1 ≤ ‖ℓ⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le), inv_mul_eq_div, one_le_div hℓ]
      exact hgt.le
    rw [max_eq_left (by nlinarith : 1 - ‖ℓ⁻¹ • x‖ ^ 2 ≤ 0)]; simp
  have hg : MemLp (∇ (scaledRadialWindow ℓ)) 2
      ((volume : Measure R3).restrict ((⊤ : TopologicalSpace.Opens R3) : Set R3)) := by
    rw [htop]; exact hgrad_cont.memLp_of_hasCompactSupport hgrad_supp
  obtain ⟨u, huv, hug⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (contDiff_scaledRadialWindow ℓ).contDiffOn hv hg
  refine ⟨u, ?_, ?_⟩
  · set s : Set R3 := {a | ¬ (TauCeti.W1p.value u : R3 → ℝ) a = scaledRadialWindow ℓ a}
    rw [Filter.EventuallyEq, ae_iff]; change volume s = 0
    rw [← htop]; exact ae_iff.mp huv
  · set s : Set R3 := {a | ¬ (TauCeti.W1p.gradient u : R3 → R3) a = ∇ (scaledRadialWindow ℓ) a}
    rw [Filter.EventuallyEq, ae_iff]; change volume s = 0
    rw [← htop]; exact ae_iff.mp hug

/-- The Dirichlet energy of any complex `W^{1,2}` representative of `scaledRadialWindow ℓ`
equals `11 / ℓ^2`. -/
theorem dirichletEnergy_scaledRadialWindow {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2}
    (hug : (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      =ᵐ[volume] ∇ (scaledRadialWindow ℓ)) :
    LiebThirring.dirichletEnergy (TauCeti.W12Complex.mk u 0) = 11 / ℓ ^ 2 := by
  rw [LiebThirring.dirichletEnergy_def, TauCeti.W12Complex.gradRe_def,
    TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk,
    map_zero, norm_zero, zero_pow (by decide), add_zero]
  have hnorm_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 = ∫ x : R3, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq (𝕜 := ℝ) (TauCeti.W1p.gradient u)
    rw [L2.inner_def] at h1
    set g : R3 → R3 := fun x ↦ TauCeti.W1p.gradient u x
    set N : ℝ := ‖TauCeti.W1p.gradient u‖ ^ 2
    change ∫ x in ((⊤ : TopologicalSpace.Opens R3) : Set R3), ⟪g x, g x⟫_ℝ = N at h1
    rw [TopologicalSpace.Opens.coe_top, setIntegral_univ] at h1
    rw [← h1]
    exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℝ) (g x))
  rw [hnorm_sq, integral_congr_ae (hug.mono fun x hx ↦ by rw [hx]),
    integral_norm_sq_gradient_scaledRadialWindow hℓ]

private lemma fourth_pow_max_eq_integral_ball (u : R3) :
    (max 0 (1 - ‖u‖ ^ 2)) ^ 4 =
      ∫ r in Ioo (0 : ℝ) 1, 8 * r * (1 - r ^ 2) ^ 3 * LiebThirring.ballIndicator r 0 u := by
  by_cases hu : ‖u‖ < 1
  · have hmax : max 0 (1 - ‖u‖ ^ 2) = 1 - ‖u‖ ^ 2 := max_eq_right (by nlinarith [norm_nonneg u])
    rw [hmax, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := ‖u‖) (c := 1)
      (f := fun r ↦ 8 * r * (1 - r ^ 2) ^ 3 * LiebThirring.ballIndicator r 0 u)
      ((intervalIntegrable_const (μ := volume) (c := (0 : ℝ))).congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le (norm_nonneg u)] at hr
        simp [LiebThirring.ballIndicator_apply, not_lt.mpr hr.2]))
      (((by fun_prop : Continuous fun r : ℝ ↦ 8 * r * (1 - r ^ 2) ^ 3).intervalIntegrable
        ‖u‖ 1).congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
          rw [Set.uIoc_of_le hu.le] at hr
          simp [LiebThirring.ballIndicator_apply, hr.1]))
    rw [← hsplit]
    have h0 : ∫ r in (0 : ℝ)..‖u‖,
        8 * r * (1 - r ^ 2) ^ 3 * LiebThirring.ballIndicator r 0 u = 0 := by
      rw [intervalIntegral.integral_of_le (norm_nonneg u)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      simp [LiebThirring.ballIndicator_apply, not_lt.mpr hr.2]
    have h1 : ∫ r in ‖u‖..1,
        8 * r * (1 - r ^ 2) ^ 3 * LiebThirring.ballIndicator r 0 u =
        ∫ r in ‖u‖..1, 8 * r * (1 - r ^ 2) ^ 3 := by
      rw [intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_of_le hu.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      simp [LiebThirring.ballIndicator_apply, hr.1]
    rw [h0, zero_add, h1]
    let Q : ℝ → ℝ := fun r ↦ -(1 - r ^ 2) ^ 4
    have hd : ∀ r ∈ Set.uIcc ‖u‖ 1, HasDerivAt Q (8 * r * (1 - r ^ 2) ^ 3) r := by
      intro r _
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)).congr_deriv (by dsimp; ring)
      exact (hsub.pow 4).neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul continuous_id).mul
        ((continuous_const.sub (continuous_id.pow 2)).pow 3)).intervalIntegrable _ _)]
    simp [Q]
  · push Not at hu
    rw [max_eq_left (by nlinarith : 1 - ‖u‖ ^ 2 ≤ 0), zero_pow (by decide)]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    simp [LiebThirring.ballIndicator_apply, not_lt.mpr (hr.2.le.trans hu)]

private lemma integral_radial_ball_weight :
    ∫ r in Ioo (0 : ℝ) 1,
      8 * r * (1 - r ^ 2) ^ 3 * (4 * Real.pi * r ^ 3 / 3) = 512 * Real.pi / 3465 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let W : ℝ → ℝ := fun r ↦ (32 * Real.pi / 3) *
    (r ^ 5 / 5 - 3 * r ^ 7 / 7 + 3 * r ^ 9 / 9 - r ^ 11 / 11)
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt W (8 * r * (1 - r ^ 2) ^ 3 * (4 * Real.pi * r ^ 3 / 3)) r := by
    intro r _
    have p5 := ((hasDerivAt_id r).pow 5).div_const 5
    have p7 := (((hasDerivAt_id r).pow 7).const_mul 3).div_const 7
    have p9 := (((hasDerivAt_id r).pow 9).const_mul 3).div_const 9
    have p11 := ((hasDerivAt_id r).pow 11).div_const 11
    exact ((((p5.sub p7).add p9).sub p11).const_mul (32 * Real.pi / 3)).congr_deriv
      (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_const.mul continuous_id).mul
      ((continuous_const.sub (continuous_id.pow 2)).pow 3)).mul
      ((continuous_const.mul (continuous_id.pow 3)).div_const 3)).intervalIntegrable 0 1)]
  simp only [W]
  ring

private lemma ball_potential_le_inv_norm {R : ℝ} (hR : 0 < R) {y : R3} (hy : y ≠ 0) :
    ∫ x in ball (0 : R3) R, ‖x - y‖⁻¹ ≤ 4 * Real.pi * R ^ 3 / (3 * ‖y‖) := by
  rw [integral_inv_norm_sub_ball_eq hR y]
  split_ifs with hyR
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hdiff : 4 * Real.pi * R ^ 3 / (3 * ‖y‖) - 2 * Real.pi * (R ^ 2 - ‖y‖ ^ 2 / 3) =
        2 * Real.pi * (R - ‖y‖) ^ 2 * (2 * R + ‖y‖) / (3 * ‖y‖) := by
      field_simp [hy_pos.ne']
      ring
    have hnn : 0 ≤ 2 * Real.pi * (R - ‖y‖) ^ 2 * (2 * R + ‖y‖) / (3 * ‖y‖) := by
      have := Real.pi_pos; positivity
    linarith
  · exact le_rfl

private lemma lintegral_scaledRadialWindow_sq_div_norm_sub {ℓ : ℝ} (hℓ : 0 < ℓ) (y : R3) :
    (∫⁻ x : R3, ENNReal.ofReal (scaledRadialWindow ℓ x ^ 2 / ‖x - y‖)) =
      ENNReal.ofReal (ℓ ^ (-3 : ℝ) * radialWindowNormConst ^ 2) *
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (8 * r * (1 - r ^ 2) ^ 3) *
            ENNReal.ofReal (∫ x in ball (0 : R3) (ℓ * r), ‖x - y‖⁻¹) := by
  have hpoint (x : R3) :
      ENNReal.ofReal (scaledRadialWindow ℓ x ^ 2 / ‖x - y‖) =
        ENNReal.ofReal (ℓ ^ (-3 : ℝ) * radialWindowNormConst ^ 2) *
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (8 * r * (1 - r ^ 2) ^ 3 *
              (LiebThirring.ballIndicator (ℓ * r) 0 x / ‖x - y‖)) := by
    have hsq : scaledRadialWindow ℓ x ^ 2 =
        (ℓ ^ (-3 : ℝ) * radialWindowNormConst ^ 2) * (max 0 (1 - ‖ℓ⁻¹ • x‖ ^ 2)) ^ 4 := by
      rw [scaledRadialWindow_def, radialWindow_def, mul_pow, mul_pow,
        ← Real.rpow_natCast (ℓ ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hℓ.le]
      norm_num; ring
    rw [hsq, mul_div_assoc, ENNReal.ofReal_mul (by positivity), fourth_pow_max_eq_integral_ball]
    congr 1
    have hball_eq (r : ℝ) :
        LiebThirring.ballIndicator r 0 (ℓ⁻¹ • x) = LiebThirring.ballIndicator (ℓ * r) 0 x := by
      simp only [LiebThirring.ballIndicator_apply, sub_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
      have hiff : ℓ⁻¹ * ‖x‖ < r ↔ ‖x‖ < ℓ * r := by
        rw [inv_mul_eq_div, div_lt_iff₀ hℓ, mul_comm]
      by_cases h : ‖x‖ < ℓ * r
      · simp only [hiff.mpr h, h, ↓reduceIte]
      · simp only [mt hiff.mp h, h, ↓reduceIte]
    have hint_r : IntegrableOn
        (fun r : ℝ ↦ 8 * r * (1 - r ^ 2) ^ 3 *
          (LiebThirring.ballIndicator (ℓ * r) 0 x / ‖x - y‖)) (Ioo (0 : ℝ) 1) volume := by
      have hdom : IntegrableOn (fun r : ℝ ↦ 8 * r * (1 - r ^ 2) ^ 3 * ‖x - y‖⁻¹)
          (Ioo (0 : ℝ) 1) volume :=
        (((continuous_const.mul continuous_id).mul
          ((continuous_const.sub (continuous_id.pow 2)).pow 3)).mul continuous_const)
            |>.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      refine hdom.mono' ?_ ?_
      · refine (((continuous_const.mul continuous_id).mul
          ((continuous_const.sub (continuous_id.pow 2)).pow 3)).measurable.mul ?_)
            |>.aestronglyMeasurable
        exact ((LiebThirring.measurable_ballIndicator_uncurry.comp
          ((measurable_const.mul measurable_id).prodMk
            (measurable_const.prodMk measurable_const))).div_const _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have h1 : 0 ≤ 8 * r * (1 - r ^ 2) ^ 3 := by
          have hr0 : 0 < r := hr.1
          have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          positivity
        rw [Real.norm_of_nonneg (mul_nonneg h1
          (div_nonneg (LiebThirring.ballIndicator_nonneg _ _ _) (norm_nonneg _))), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _))
            (LiebThirring.ballIndicator_le_one _ _ _)) h1
    have hdiv : (∫ r in Ioo (0 : ℝ) 1,
          8 * r * (1 - r ^ 2) ^ 3 * LiebThirring.ballIndicator r 0 (ℓ⁻¹ • x)) / ‖x - y‖ =
        ∫ r in Ioo (0 : ℝ) 1,
          8 * r * (1 - r ^ 2) ^ 3 * (LiebThirring.ballIndicator (ℓ * r) 0 x / ‖x - y‖) := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [hball_eq r, mul_div_assoc]
    rw [hdiv, ofReal_integral_eq_lintegral_ofReal hint_r]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact mul_nonneg (by positivity)
      (div_nonneg (LiebThirring.ballIndicator_nonneg _ _ _) (norm_nonneg _))
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas : AEMeasurable (fun p : R3 × ℝ ↦
      ENNReal.ofReal (8 * p.2 * (1 - p.2 ^ 2) ^ 3 *
        (LiebThirring.ballIndicator (ℓ * p.2) 0 p.1 / ‖p.1 - y‖)))
      ((volume : Measure R3).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
    have h1 : Measurable (fun p : R3 × ℝ ↦ 8 * p.2 * (1 - p.2 ^ 2) ^ 3) := by fun_prop
    have h2 : Measurable (fun p : R3 × ℝ ↦ LiebThirring.ballIndicator (ℓ * p.2) 0 p.1) :=
      LiebThirring.measurable_ballIndicator_uncurry.comp
        ((measurable_const.mul measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst))
    have h3 : Measurable (fun p : R3 × ℝ ↦ ‖p.1 - y‖) := by fun_prop
    exact h1.mul (h2.div h3)
  rw [lintegral_lintegral_swap hmeas]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hwt_nn : 0 ≤ 8 * r * (1 - r ^ 2) ^ 3 := by
    have hr0 : 0 < r := hr.1
    have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    positivity
  have hcongr_x : (fun x : R3 ↦ ENNReal.ofReal (8 * r * (1 - r ^ 2) ^ 3 *
        (LiebThirring.ballIndicator (ℓ * r) 0 x / ‖x - y‖))) =
      fun x : R3 ↦ ENNReal.ofReal (8 * r * (1 - r ^ 2) ^ 3) *
        (ball (0 : R3) (ℓ * r)).indicator (fun x ↦ ENNReal.ofReal ‖x - y‖⁻¹) x := by
    ext x
    rw [ENNReal.ofReal_mul hwt_nn]
    congr 1
    by_cases hx : x ∈ ball (0 : R3) (ℓ * r)
    · have hlt : ‖x - 0‖ < ℓ * r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      rw [indicator_of_mem hx, LiebThirring.ballIndicator_apply]
      simp only [hlt, ↓reduceIte, one_div]
    · have hge : ¬ ‖x - 0‖ < ℓ * r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      rw [indicator_of_notMem hx, LiebThirring.ballIndicator_apply]
      simp only [hge, ↓reduceIte, zero_div, ENNReal.ofReal_zero]
  rw [hcongr_x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator isOpen_ball.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_norm_sub_ball (ℓ * r) y)
      (.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]

private lemma lintegral_radial_ball_weight_scaled {ℓ : ℝ} (hℓ : 0 < ℓ) {y : R3} (hy : 0 < ‖y‖) :
    ENNReal.ofReal (ℓ ^ (-3 : ℝ) * radialWindowNormConst ^ 2) *
      (∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (8 * r * (1 - r ^ 2) ^ 3 * (4 * Real.pi * (ℓ * r) ^ 3 / (3 * ‖y‖)))) =
      ENNReal.ofReal ‖y‖⁻¹ := by
  have hrhs_int : IntegrableOn (fun r : ℝ ↦
      8 * r * (1 - r ^ 2) ^ 3 * (4 * Real.pi * (ℓ * r) ^ 3 / (3 * ‖y‖)))
      (Ioo (0 : ℝ) 1) volume :=
    (((continuous_const.mul continuous_id).mul
      ((continuous_const.sub (continuous_id.pow 2)).pow 3)).mul
      ((continuous_const.mul ((continuous_const.mul continuous_id).pow 3)).div_const _))
        |>.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int]
  · have hpull : (∫ r in Ioo (0 : ℝ) 1,
          8 * r * (1 - r ^ 2) ^ 3 * (4 * Real.pi * (ℓ * r) ^ 3 / (3 * ‖y‖))) =
        ℓ ^ 3 * ‖y‖⁻¹ * ∫ r in Ioo (0 : ℝ) 1,
          8 * r * (1 - r ^ 2) ^ 3 * (4 * Real.pi * r ^ 3 / 3) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      field_simp [hy.ne']
    rw [hpull, integral_radial_ball_weight, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [radialWindowNormConst_def, Real.sq_sqrt (by have := Real.pi_pos; positivity),
      Real.rpow_neg hℓ.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hℓ.ne', Real.pi_ne_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have := Real.pi_pos
    positivity

/-- **Newton upper bound for `scaledRadialWindow ℓ`**: for every $\ell > 0$ and $y \ne 0$,
$$\int_{\mathbb{R}^3} \frac{g_\ell(x)^2}{\|x - y\|}\,dx \le \frac{1}{\|y\|}.$$ -/
theorem integral_scaledRadialWindow_sq_div_norm_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3), scaledRadialWindow ℓ x ^ 2 / ‖x - y‖ ≤ ‖y‖⁻¹ := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hlint_le : (∫⁻ x : R3, ENNReal.ofReal (scaledRadialWindow ℓ x ^ 2 / ‖x - y‖)) ≤
      ENNReal.ofReal ‖y‖⁻¹ := by
    rw [lintegral_scaledRadialWindow_sq_div_norm_sub hℓ y,
      ← lintegral_radial_ball_weight_scaled hℓ hy_pos]
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hwt_nn : 0 ≤ 8 * r * (1 - r ^ 2) ^ 3 := by
      have hr0 : 0 < r := hr.1
      have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      positivity
    rw [← ENNReal.ofReal_mul hwt_nn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (ball_potential_le_inv_norm (mul_pos hℓ hr.1) hy) hwt_nn)
  have hint : Integrable (fun x : R3 ↦ scaledRadialWindow ℓ x ^ 2 / ‖x - y‖) volume := by
    refine ⟨((continuous_scaledRadialWindow ℓ).pow 2).measurable.div
        (continuous_id.sub continuous_const).norm.measurable |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (norm_nonneg _))]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (norm_nonneg y)),
    ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (norm_nonneg _))]
  exact hlint_le

/-- **Newton exterior identity for `scaledRadialWindow ℓ`**: whenever $\ell > 0$ and
$\|y\| \ge \ell$,
$$\int_{\mathbb{R}^3} \frac{g_\ell(x)^2}{\|x - y\|}\,dx = \frac{1}{\|y\|}.$$ -/
theorem integral_scaledRadialWindow_sq_div_norm_sub_eq {ℓ : ℝ} (hℓ : 0 < ℓ)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ℓ ≤ ‖y‖) :
    ∫ x : EuclideanSpace ℝ (Fin 3), scaledRadialWindow ℓ x ^ 2 / ‖x - y‖ = ‖y‖⁻¹ := by
  have hy_pos : 0 < ‖y‖ := hℓ.trans_le hy
  have hlint_eq : (∫⁻ x : R3, ENNReal.ofReal (scaledRadialWindow ℓ x ^ 2 / ‖x - y‖)) =
      ENNReal.ofReal ‖y‖⁻¹ := by
    rw [lintegral_scaledRadialWindow_sq_div_norm_sub hℓ y,
      ← lintegral_radial_ball_weight_scaled hℓ hy_pos]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hwt_nn : 0 ≤ 8 * r * (1 - r ^ 2) ^ 3 := by
      have hr0 : 0 < r := hr.1
      have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      positivity
    have hgt : ¬ ‖y‖ ≤ ℓ * r := not_le.mpr (by nlinarith [hr.2])
    rw [integral_inv_norm_sub_ball_eq (mul_pos hℓ hr.1) y]
    simp only [hgt, ↓reduceIte, ← ENNReal.ofReal_mul hwt_nn]
  have hint : Integrable (fun x : R3 ↦ scaledRadialWindow ℓ x ^ 2 / ‖x - y‖) volume := by
    refine ⟨((continuous_scaledRadialWindow ℓ).pow 2).measurable.div
        (continuous_id.sub continuous_const).norm.measurable |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (norm_nonneg _))]
    rw [hlint_eq]; exact ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (norm_nonneg _))
      (inv_nonneg.mpr (norm_nonneg y)),
    ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (norm_nonneg _))]
  exact hlint_eq

end RadialWindow

/-! ### 3. Direct Coulomb Monotonicity under Probability Convolution -/

section CoulombConvolution

private lemma measurePreserving_shear_sub :
    MeasurePreserving (fun p : R3 × R3 ↦ (p.1 - p.2, p.2))
      ((volume : Measure R3).prod volume) ((volume : Measure R3).prod volume) := by
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop)),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x : R3 ↦ (x, y)) ⁻¹' ((fun p : R3 × R3 ↦ (p.1 - p.2, p.2)) ⁻¹' s) =
      (fun x : R3 ↦ x - y) ⁻¹' ((fun x : R3 ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_sub_right (volume : Measure R3) y).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

private lemma directCoulomb_lintegral_eq_ball {f : R3 → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_meas : AEMeasurable f volume) :
    (∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (f x * f y / ‖x - y‖)) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-5 : ℝ)) *
          ∫⁻ z : R3, (∫⁻ x : R3,
            ENNReal.ofReal (LiebThirring.ballIndicator r z x * f x)) ^ 2 := by
  let μ : Measure R3 := volume
  let ν : Measure (ℝ × R3) := (volume.restrict (Ioi (0 : ℝ))).prod μ
  let g : (ℝ × R3) → R3 → ℝ≥0∞ := fun p x ↦
    ENNReal.ofReal (LiebThirring.ballIndicator p.1 p.2 x * f x)
  have hg_meas : AEMeasurable (fun q : (ℝ × R3) × R3 ↦ g q.1 q.2) (ν.prod μ) := by
    refine AEMeasurable.ennreal_ofReal ?_
    have hb : Measurable (fun q : (ℝ × R3) × R3 ↦
        LiebThirring.ballIndicator q.1.1 q.1.2 q.2) :=
      LiebThirring.measurable_ballIndicator_uncurry.comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact hb.aemeasurable.mul
      (hf_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)))
  have hpoint {x y : R3} (hxy : x ≠ y) :
      ENNReal.ofReal (f x * f y / ‖x - y‖) =
        ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ p : ℝ × R3, ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (g p x * g p y) ∂ν := by
    have hfdll := (LiebThirring.feffermanDeLaLlave_ennreal x y).symm
    rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos Real.pi_pos] at hfdll
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hlhs : ENNReal.ofReal (f x * f y / ‖x - y‖) =
        ENNReal.ofReal (f x * f y) * (ENNReal.ofReal ‖x - y‖)⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg (hf_nn x) (hf_nn y)),
        ENNReal.ofReal_inv_of_pos hnorm_pos]
    rw [hlhs, hfdll, ← mul_assoc, mul_comm (ENNReal.ofReal (f x * f y)) (ENNReal.ofReal Real.pi⁻¹),
      mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hprod_meas : AEMeasurable (fun p : ℝ × R3 ↦
        ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (g p x * g p y)) ν := by
      have hm1 : Measurable (fun p : ℝ × R3 ↦ ENNReal.ofReal (p.1 ^ (-5 : ℝ))) := by fun_prop
      have hm2 : Measurable (fun p : ℝ × R3 ↦ g p x) :=
        Measurable.ennreal_ofReal ((LiebThirring.measurable_ballIndicator_uncurry.comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).mul_const _)
      have hm3 : Measurable (fun p : ℝ × R3 ↦ g p y) :=
        Measurable.ennreal_ofReal ((LiebThirring.measurable_ballIndicator_uncurry.comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).mul_const _)
      exact (hm1.mul (hm2.mul hm3)).aemeasurable
    rw [lintegral_prod _ hprod_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr5 : (1 : ℝ) / r ^ 5 = r ^ (-5 : ℝ) := by
      rw [one_div, Real.rpow_neg (le_of_lt hr), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hr5, ← mul_assoc, mul_comm (ENNReal.ofReal (f x * f y)) (ENNReal.ofReal (r ^ (-5 : ℝ))),
      mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    dsimp only [g]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hf_nn x) (hf_nn y)),
      ← ENNReal.ofReal_mul (mul_nonneg (LiebThirring.ballIndicator_nonneg _ _ _) (hf_nn x))]
    congr 2; ring
  have houter : (∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (f x * f y / ‖x - y‖)) =
      ∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ p : ℝ × R3, ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (g p x * g p y) ∂ν := by
    refine lintegral_congr fun x ↦ lintegral_congr_ae ?_
    have hae_ne : ∀ᵐ y : R3, x ≠ y := by
      rw [ae_iff, show {y : R3 | ¬ x ≠ y} = {x} by ext y; simp [eq_comm], measure_singleton]
    filter_upwards [hae_ne] with y hxy
    exact hpoint hxy
  rw [houter]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have htriple : AEMeasurable (fun q : (R3 × R3) × (ℝ × R3) ↦
      ENNReal.ofReal (q.2.1 ^ (-5 : ℝ)) * (g q.2 q.1.1 * g q.2 q.1.2))
      ((μ.prod μ).prod ν) := by
    have hm1 : Measurable (fun q : (R3 × R3) × (ℝ × R3) ↦
        ENNReal.ofReal (q.2.1 ^ (-5 : ℝ))) := by fun_prop
    have hm2 : AEMeasurable (fun q : (R3 × R3) × (ℝ × R3) ↦ g q.2 q.1.1) ((μ.prod μ).prod ν) := by
      refine AEMeasurable.ennreal_ofReal ?_
      have hb : Measurable (fun q : (R3 × R3) × (ℝ × R3) ↦
          LiebThirring.ballIndicator q.2.1 q.2.2 q.1.1) :=
        LiebThirring.measurable_ballIndicator_uncurry.comp
          (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst.fst))
      have hf1 : AEMeasurable (fun q : (R3 × R3) × (ℝ × R3) ↦ f q.1.1) ((μ.prod μ).prod ν) :=
        hf_meas.comp_quasiMeasurePreserving
          ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).comp
            (Measure.quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := ν)))
      exact hb.aemeasurable.mul hf1
    have hm3 : AEMeasurable (fun q : (R3 × R3) × (ℝ × R3) ↦ g q.2 q.1.2) ((μ.prod μ).prod ν) := by
      refine AEMeasurable.ennreal_ofReal ?_
      have hb : Measurable (fun q : (R3 × R3) × (ℝ × R3) ↦
          LiebThirring.ballIndicator q.2.1 q.2.2 q.1.2) :=
        LiebThirring.measurable_ballIndicator_uncurry.comp
          (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst.snd))
      have hf2 : AEMeasurable (fun q : (R3 × R3) × (ℝ × R3) ↦ f q.1.2) ((μ.prod μ).prod ν) :=
        hf_meas.comp_quasiMeasurePreserving
          ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).comp
            (Measure.quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := ν)))
      exact hb.aemeasurable.mul hf2
    exact hm1.aemeasurable.mul (hm2.mul hm3)
  have hpair_eq : (∫⁻ x : R3, ∫⁻ y : R3,
        ∫⁻ p : ℝ × R3, ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (g p x * g p y) ∂ν) =
      ∫⁻ xy : R3 × R3,
        ∫⁻ p : ℝ × R3, ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (g p xy.1 * g p xy.2) ∂ν ∂(μ.prod μ) :=
    (lintegral_prod _ htriple.lintegral_prod_right').symm
  rw [hpair_eq, lintegral_lintegral_swap htriple]
  have hinner_eq (p : ℝ × R3) :
      (∫⁻ xy : R3 × R3, ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (g p xy.1 * g p xy.2) ∂(μ.prod μ)) =
        ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (∫⁻ x : R3, g p x) ^ 2 := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hgp : AEMeasurable (fun x : R3 ↦ g p x) μ :=
      ((LiebThirring.measurable_ballIndicator p.1 p.2).aemeasurable.mul hf_meas).ennreal_ofReal
    rw [lintegral_prod_mul hgp hgp, sq]
  simp_rw [hinner_eq]
  have hrhs_meas : AEMeasurable (fun p : ℝ × R3 ↦
      ENNReal.ofReal (p.1 ^ (-5 : ℝ)) * (∫⁻ x : R3, g p x) ^ 2) ν := by
    have hm1 : Measurable (fun p : ℝ × R3 ↦ ENNReal.ofReal (p.1 ^ (-5 : ℝ))) := by fun_prop
    exact hm1.aemeasurable.mul (hg_meas.lintegral_prod_right'.pow_const 2)
  rw [lintegral_prod _ hrhs_meas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Direct Coulomb monotonicity under probability convolution**: for nonnegative integrable
densities $\rho, \phi$ on $\mathbb{R}^3$ with $\int \phi = 1$ and finite direct Coulomb energy
$D[\rho]$, the convolution $\tilde{\rho}(x) = \int \rho(x - u)\phi(u)\,du$ satisfies
$D[\tilde{\rho}] \le D[\rho]$. -/
theorem directCoulombEnergy_conv_le {ρ φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_int : Integrable φ volume) (hφ_one : ∫ u, φ u = 1)
    (hD_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ρ p.1 * ρ p.2 / ‖p.1 - p.2‖)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) :
    LiebThirring.directCoulombEnergy (fun x ↦ ∫ u, ρ (x - u) * φ u) ≤
      LiebThirring.directCoulombEnergy ρ := by
  let μ : Measure R3 := volume
  let ρtilde : R3 → ℝ := fun x ↦ ∫ u : R3, ρ (x - u) * φ u
  have hρtilde_nn : ∀ x, 0 ≤ ρtilde x := fun x ↦
    integral_nonneg fun u ↦ mul_nonneg (hρ_nn _) (hφ_nn _)
  have hprod_int : Integrable (fun p : R3 × R3 ↦ ρ (p.1 - p.2) * φ p.2) (μ.prod μ) :=
    measurePreserving_shear_sub.integrable_comp_of_integrable (hρ_int.mul_prod hφ_int)
  have hρtilde_int : Integrable ρtilde μ := hprod_int.integral_prod_left
  have hφ_lint : ∫⁻ u : R3, ENNReal.ofReal (φ u) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall hφ_nn), hφ_one, ENNReal.ofReal_one]
  have hball_le (r : ℝ) :
      (∫⁻ z : R3, (∫⁻ x : R3, ENNReal.ofReal (LiebThirring.ballIndicator r z x * ρtilde x)) ^ 2) ≤
        ∫⁻ z : R3, (∫⁻ x : R3, ENNReal.ofReal (LiebThirring.ballIndicator r z x * ρ x)) ^ 2 := by
    let F : R3 → ℝ≥0∞ := fun z ↦
      ∫⁻ w : R3, ENNReal.ofReal (LiebThirring.ballIndicator r z w * ρ w)
    have hF_meas : AEMeasurable F μ := by
      have hm : AEMeasurable (fun p : R3 × R3 ↦
          ENNReal.ofReal (LiebThirring.ballIndicator r p.1 p.2 * ρ p.2)) (μ.prod μ) := by
        have hb : Measurable (fun p : R3 × R3 ↦ LiebThirring.ballIndicator r p.1 p.2) :=
          LiebThirring.measurable_ballIndicator_uncurry.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
        exact (hb.aemeasurable.mul
          (hρ_int.aemeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)))).ennreal_ofReal
      exact hm.lintegral_prod_right'
    have hconv_eq (z : R3) :
        (∫⁻ x : R3, ENNReal.ofReal (LiebThirring.ballIndicator r z x * ρtilde x)) =
          ∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u) := by
      have hae_x : ∀ᵐ x : R3,
          ENNReal.ofReal (LiebThirring.ballIndicator r z x * ρtilde x) =
            ∫⁻ u : R3, ENNReal.ofReal (LiebThirring.ballIndicator r z x * (ρ (x - u) * φ u)) := by
        filter_upwards [hprod_int.prod_right_ae] with x hx
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hx.const_mul _)
            (.of_forall fun u ↦ mul_nonneg (LiebThirring.ballIndicator_nonneg _ _ _)
              (mul_nonneg (hρ_nn _) (hφ_nn _)))]
      rw [lintegral_congr_ae hae_x]
      have hswap_meas : AEMeasurable (fun p : R3 × R3 ↦
          ENNReal.ofReal (LiebThirring.ballIndicator r z p.1 * (ρ (p.1 - p.2) * φ p.2)))
          (μ.prod μ) := by
        have hb : Measurable (fun p : R3 × R3 ↦ LiebThirring.ballIndicator r z p.1) :=
          (LiebThirring.measurable_ballIndicator r z).comp measurable_fst
        exact (hb.aemeasurable.mul hprod_int.aemeasurable).ennreal_ofReal
      rw [lintegral_lintegral_swap hswap_meas]
      refine lintegral_congr fun u ↦ ?_
      have hshift : (∫⁻ x : R3,
            ENNReal.ofReal (LiebThirring.ballIndicator r z x * (ρ (x - u) * φ u))) =
          ∫⁻ w : R3,
            ENNReal.ofReal (LiebThirring.ballIndicator r z (w + u) * (ρ w * φ u)) := by
        have h1 := lintegral_add_right_eq_self (μ := volume)
          (fun w : R3 ↦ ENNReal.ofReal (LiebThirring.ballIndicator r z w * (ρ (w - u) * φ u))) u
        simpa [add_sub_cancel_right] using h1.symm
      rw [hshift]
      have hind_eq (w : R3) :
          LiebThirring.ballIndicator r z (w + u) = LiebThirring.ballIndicator r (z - u) w := by
        simp only [LiebThirring.ballIndicator_apply]
        have : w + u - z = w - (z - u) := by abel
        rw [this]
      simp_rw [hind_eq]
      have hmul_eq (w : R3) :
          ENNReal.ofReal (LiebThirring.ballIndicator r (z - u) w * (ρ w * φ u)) =
            ENNReal.ofReal (φ u) *
              ENNReal.ofReal (LiebThirring.ballIndicator r (z - u) w * ρ w) := by
        rw [← ENNReal.ofReal_mul (hφ_nn u)]
        congr 1; ring
      simp_rw [hmul_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    have hcs (z : R3) :
        (∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u)) ^ 2 ≤
          ∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u) ^ 2 := by
      have hf1 : AEMeasurable (fun u : R3 ↦ (ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ)) μ :=
        hφ_int.aemeasurable.ennreal_ofReal.pow_const _
      have hf2 : AEMeasurable (fun u : R3 ↦ (ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ) * F (z - u)) μ :=
        hf1.mul (hF_meas.comp_quasiMeasurePreserving
          ((Measure.measurePreserving_sub_left μ z).quasiMeasurePreserving))
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf1 hf2
      have hlhs : (∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u)) =
          ∫⁻ u : R3, (ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ) *
            ((ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ) * F (z - u)) := by
        refine lintegral_congr fun u ↦ ?_
        rw [← mul_assoc,
          ← ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (φ u)) (1 / 2 : ℝ) (1 / 2 : ℝ)
            (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      have hrhs1 : (∫⁻ u : R3, ((ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = 1 := by
        have : (fun u : R3 ↦ ((ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) =
            fun u ↦ ENNReal.ofReal (φ u) := by
          ext u; rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        rw [this, hφ_lint]
      have hrhs2 : (∫⁻ u : R3, ((ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ) * F (z - u)) ^ (2 : ℝ)) =
          ∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u) ^ 2 := by
        refine lintegral_congr fun u ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rw [hlhs]
      calc (∫⁻ u : R3, (ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ) *
              ((ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ) * F (z - u))) ^ 2
          ≤ ((∫⁻ u : R3, ((ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫⁻ u : R3, ((ENNReal.ofReal (φ u)) ^ (1 / 2 : ℝ) * F (z - u)) ^ (2 : ℝ)) ^
                (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left hholder 2
        _ = (1 * (∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [hrhs1, hrhs2, ENNReal.one_rpow]
        _ = ∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u) ^ 2 := by
            rw [one_mul, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
              show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    calc (∫⁻ z : R3, (∫⁻ x : R3, ENNReal.ofReal (LiebThirring.ballIndicator r z x * ρtilde x)) ^ 2)
        ≤ ∫⁻ z : R3, ∫⁻ u : R3, ENNReal.ofReal (φ u) * F (z - u) ^ 2 := by
          refine lintegral_mono fun z ↦ ?_
          rw [hconv_eq z]; exact hcs z
      _ = ∫⁻ u : R3, ∫⁻ z : R3, ENNReal.ofReal (φ u) * F (z - u) ^ 2 := by
          refine lintegral_lintegral_swap ?_
          have h1 : AEMeasurable (fun p : R3 × R3 ↦ ENNReal.ofReal (φ p.2)) (μ.prod μ) :=
            hφ_int.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
          have hqmp := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).comp
            measurePreserving_shear_sub.quasiMeasurePreserving
          have h2 : AEMeasurable (fun p : R3 × R3 ↦ F (p.1 - p.2) ^ 2) (μ.prod μ) :=
            (hF_meas.comp_quasiMeasurePreserving hqmp).pow_const 2
          exact h1.mul h2
      _ = ∫⁻ u : R3, ENNReal.ofReal (φ u) * ∫⁻ z : R3, F z ^ 2 := by
          refine lintegral_congr fun u ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun z ↦ F z ^ 2) u]
      _ = ∫⁻ z : R3, F z ^ 2 := by
          rw [lintegral_mul_const'' _ hφ_int.aemeasurable.ennreal_ofReal, hφ_lint, one_mul]
  have hlint_le :
      (∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (ρtilde x * ρtilde y / ‖x - y‖)) ≤
        ∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (ρ x * ρ y / ‖x - y‖) := by
    rw [directCoulomb_lintegral_eq_ball hρtilde_nn hρtilde_int.aemeasurable,
      directCoulomb_lintegral_eq_ball hρ_nn hρ_int.aemeasurable]
    exact mul_le_mul_of_nonneg_left
      (lintegral_mono_ae (.of_forall fun r ↦ mul_le_mul_of_nonneg_left (hball_le r) zero_le))
      zero_le
  have hD_prod_eq :
      ENNReal.ofReal (∫ p : R3 × R3, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖ ∂(μ.prod μ)) =
        ∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (ρ x * ρ y / ‖x - y‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hD_int
        (.of_forall fun p ↦ div_nonneg (mul_nonneg (hρ_nn _) (hρ_nn _)) (norm_nonneg _)),
      lintegral_prod _ (hD_int.aemeasurable.ennreal_ofReal)]
  have hDtilde_meas : AEMeasurable
      (fun p : R3 × R3 ↦ ρtilde p.1 * ρtilde p.2 / ‖p.1 - p.2‖) (μ.prod μ) := by
    have h1 : AEMeasurable (fun p : R3 × R3 ↦ ρtilde p.1) (μ.prod μ) :=
      hρtilde_int.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
    have h2 : AEMeasurable (fun p : R3 × R3 ↦ ρtilde p.2) (μ.prod μ) :=
      hρtilde_int.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    have h3 : Measurable (fun p : R3 × R3 ↦ ‖p.1 - p.2‖) := by fun_prop
    exact (h1.mul h2).div h3.aemeasurable
  have hDtilde_int : Integrable (fun p : R3 × R3 ↦ ρtilde p.1 * ρtilde p.2 / ‖p.1 - p.2‖)
      (μ.prod μ) := by
    refine ⟨hDtilde_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (.of_forall fun p ↦ div_nonneg (mul_nonneg (hρtilde_nn _) (hρtilde_nn _)) (norm_nonneg _)),
      lintegral_prod _ hDtilde_meas.ennreal_ofReal]
    exact hlint_le.trans_lt (by rw [← hD_prod_eq]; exact ENNReal.ofReal_lt_top)
  have hDtilde_prod_eq :
      ENNReal.ofReal (∫ p : R3 × R3, ρtilde p.1 * ρtilde p.2 / ‖p.1 - p.2‖ ∂(μ.prod μ)) =
        ∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (ρtilde x * ρtilde y / ‖x - y‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hDtilde_int
        (.of_forall fun p ↦ div_nonneg (mul_nonneg (hρtilde_nn _) (hρtilde_nn _)) (norm_nonneg _)),
      lintegral_prod _ hDtilde_meas.ennreal_ofReal]
  have hint_le : (∫ p : R3 × R3, ρtilde p.1 * ρtilde p.2 / ‖p.1 - p.2‖ ∂(μ.prod μ)) ≤
      ∫ p : R3 × R3, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖ ∂(μ.prod μ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p ↦
      div_nonneg (mul_nonneg (hρ_nn _) (hρ_nn _)) (norm_nonneg _)), hDtilde_prod_eq, hD_prod_eq]
    exact hlint_le
  rw [LiebThirring.directCoulombEnergy_def, LiebThirring.directCoulombEnergy_def]
  rw [← integral_prod (fun p : R3 × R3 ↦ ρtilde p.1 * ρtilde p.2 / ‖p.1 - p.2‖) hDtilde_int,
    ← integral_prod (fun p : R3 × R3 ↦ ρ p.1 * ρ p.2 / ‖p.1 - p.2‖) hD_int]
  exact mul_le_mul_of_nonneg_left hint_le (by norm_num)

end CoulombConvolution

end PaperLib.PotentialTheory

end
