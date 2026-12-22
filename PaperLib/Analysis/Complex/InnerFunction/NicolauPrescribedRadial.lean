module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import PaperLib.Analysis.Complex.HardySpace.Frostman.Basic
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Nicolau's Blaschke Extraction from Schur–Nevanlinna Families

This module establishes the Blaschke extraction step in Nicolau's theorem on prescribed radial
boundary behavior of Blaschke products after Schur–Nevanlinna parametrization of a
Pick–Nevanlinna interpolation class. Given a Schur–Nevanlinna family of inner elements
$I_\lambda = (d \lambda + c) / (b \lambda + 1)$ ($\lambda \in \mathbb{T}$) associated to a
Blaschke sequence and satisfying the determinant identity $d - c b = u B_0 a^2$ together with
surjectivity onto the interpolation coset, there exists $\lambda \in \mathbb{T}$ such that
$I_\lambda$ is a Blaschke element.

All results are proved under standard Lean axioms.
-/

public section

open Set Metric Filter Function MeasureTheory Complex
open scoped ComplexConjugate Topology ENNReal

namespace PaperLib.Complex

section RadialBoundaryHelpers

private lemma ae_hasRadialBoundaryLimitAt_val (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂volume, HasRadialBoundaryLimitAt f t (radialBoundaryValue f t) :=
  (fatouRadialLimitProperty f).mono fun _ ⟨_, hL⟩ ↦ by
    rwa [hL.radialBoundaryValue_eq]

private lemma ae_radialBoundaryValue_add (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (f + g) t = radialBoundaryValue f t + radialBoundaryValue g t :=
  (ae_hasRadialBoundaryLimitAt_val f).mp <| (ae_hasRadialBoundaryLimitAt_val g).mono fun _ hg hf ↦
    (hf.add hg).radialBoundaryValue_eq

private lemma ae_radialBoundaryValue_smul (c : ℂ) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (c • f) t = c * radialBoundaryValue f t :=
  (ae_hasRadialBoundaryLimitAt_val f).mono fun _ hf ↦ (hf.smul c).radialBoundaryValue_eq

private lemma ae_radialBoundaryValue_mul (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (f * g) t = radialBoundaryValue f t * radialBoundaryValue g t :=
  (ae_hasRadialBoundaryLimitAt_val f).mp <| (ae_hasRadialBoundaryLimitAt_val g).mono fun _ hg hf ↦
    (hf.mul hg).radialBoundaryValue_eq

private lemma ae_radialBoundaryValue_sub (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (f - g) t = radialBoundaryValue f t - radialBoundaryValue g t := by
  have hfg : f - g = f + (-1 : ℂ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  filter_upwards [ae_radialBoundaryValue_add f ((-1 : ℂ) • g),
    ae_radialBoundaryValue_smul (-1 : ℂ) g] with t hadd hsmul
  rw [hfg, hadd, hsmul]; ring

private lemma ae_norm_radialBoundaryValue_eq_one_of_isInnerElement
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B) :
    ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue B t‖ = 1 :=
  hB.2.mono fun _ ⟨_, hL, hnorm⟩ ↦ by rwa [hL.radialBoundaryValue_eq]

private lemma ae_radialBoundaryValue_ne_zero {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : f ≠ 0) :
    ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue f t ≠ 0 := by
  obtain ⟨C, v, hC, hv, rfl⟩ := exists_inner_outer_mul_eq hf
  filter_upwards [ae_radialBoundaryValue_mul C v,
    ae_norm_radialBoundaryValue_eq_one_of_isInnerElement hC, hv.2.2.1] with t hmul hC1 hv0
  rw [hmul]
  exact mul_ne_zero (fun h0 ↦ by rw [h0, norm_zero] at hC1; norm_num at hC1) hv0

private lemma integrable_log_norm_radialBoundaryValue {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : f ≠ 0) :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue f t‖) volume := by
  obtain ⟨C, v, hC, hv, rfl⟩ := exists_inner_outer_mul_eq hf
  refine hv.2.2.2.1.congr ?_
  filter_upwards [ae_radialBoundaryValue_mul C v,
    ae_norm_radialBoundaryValue_eq_one_of_isInnerElement hC] with t hmul hC1
  rw [hmul, norm_mul, hC1, one_mul]

end RadialBoundaryHelpers

section OuterElementLemmas

private lemma norm_sq_one_add_real_mul (r : ℝ) (w : ℂ) :
    ‖(1 : ℂ) + (r : ℂ) * w‖ ^ 2 =
      (1 - r) * (1 - r * ‖w‖ ^ 2) + r * ‖(1 : ℂ) + w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma abs_log_norm_one_add_real_mul_le {r : ℝ} {w : ℂ}
    (hr0 : (1 / 2 : ℝ) ≤ r) (hr1 : r ≤ 1) (hw : ‖w‖ ≤ 1) (hw1 : (1 : ℂ) + w ≠ 0) :
    |Real.log ‖(1 : ℂ) + (r : ℂ) * w‖| ≤ |Real.log ‖(1 : ℂ) + w‖| + Real.log 2 := by
  have h1w_pos : 0 < ‖(1 : ℂ) + w‖ := norm_pos_iff.mpr hw1
  have hsq_ge : (1 / 2 : ℝ) * ‖(1 : ℂ) + w‖ ^ 2 ≤ ‖(1 : ℂ) + (r : ℂ) * w‖ ^ 2 := by
    rw [norm_sq_one_add_real_mul]
    have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have h2 : 0 ≤ 1 - r * ‖w‖ ^ 2 := by
      have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg ‖(1 : ℂ) + w‖]
  have hrw_pos : 0 < ‖(1 : ℂ) + (r : ℂ) * w‖ := by
    by_contra hle
    have h0 : ‖(1 : ℂ) + (r : ℂ) * w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq_ge
    nlinarith [sq_pos_of_pos h1w_pos]
  have hrw_le : ‖(1 : ℂ) + (r : ℂ) * w‖ ≤ 2 := by
    calc ‖(1 : ℂ) + (r : ℂ) * w‖
        ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * w‖ := norm_add_le _ _
      _ = 1 + r * ‖w‖ := by
          rw [norm_one, norm_mul, Complex.norm_of_nonneg (by linarith)]
      _ ≤ 2 := by nlinarith [norm_nonneg w]
  have hlog_ub : Real.log ‖(1 : ℂ) + (r : ℂ) * w‖ ≤ Real.log 2 :=
    Real.log_le_log hrw_pos hrw_le
  have hlog_lb : Real.log ‖(1 : ℂ) + w‖ - Real.log 2 ≤ Real.log ‖(1 : ℂ) + (r : ℂ) * w‖ := by
    have hlog2 : Real.log ((1 / 2 : ℝ) * ‖(1 : ℂ) + w‖ ^ 2) ≤
        Real.log (‖(1 : ℂ) + (r : ℂ) * w‖ ^ 2) :=
      Real.log_le_log (by positivity) hsq_ge
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 h1w_pos.ne'), Real.log_pow, Real.log_pow,
      one_div, Real.log_inv] at hlog2
    push_cast at hlog2
    have h2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (Real.log ‖(1 : ℂ) + w‖)]
  · linarith [abs_nonneg (Real.log ‖(1 : ℂ) + w‖)]

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma mul_circle_add_one_ne_zero {b : ℂ} (hb : ‖b‖ < 1) (u : Circle) :
    b * (u : ℂ) + 1 ≠ 0 := fun h0 ↦ by
  have heq : b * (u : ℂ) = -1 := eq_neg_of_add_eq_zero_left h0
  have h1 : ‖b * (u : ℂ)‖ = 1 := by rw [heq, norm_neg, norm_one]
  rw [norm_mul, Circle.norm_coe, mul_one] at h1
  linarith

private lemma isOuterElement_one_add {h : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hh_norm : ‖h‖ ≤ 1) (hh_lt : ∀ z : ball (0 : ℂ) 1, ‖h.val z‖ < 1) :
    IsOuterElement (1 + h) := by
  have hnz : ∀ z : ball (0 : ℂ) 1, (1 + h).val z ≠ 0 := fun z hz ↦ by
    have heq : h.val z = -1 := eq_neg_of_add_eq_zero_right (show (1 : ℂ) + h.val z = 0 from hz)
    have hlt := hh_lt z
    rw [heq, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hne0 : (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) + h ≠ 0 := fun h0 ↦
    hnz ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)
  have hint := integrable_log_norm_radialBoundaryValue hne0
  have hae_nz := ae_radialBoundaryValue_ne_zero hne0
  refine ⟨hnz, fatouRadialLimitProperty (1 + h), hae_nz, hint, ?_⟩
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_ge : ∀ n : ℕ, (1 / 2 : ℝ) ≤ r n := fun n ↦ by
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  let u : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1) := fun n ↦ 1 + (r n : ℂ) • h
  have hu_outer : ∀ n : ℕ, IsOuterElement (u n) := fun n ↦
    isOuterElement_of_isUnit <| (isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound _).mpr
      ⟨1 - r n, sub_pos.mpr (hr_lt n), fun z ↦ by
        change 1 - r n ≤ ‖(1 : ℂ) + (r n : ℂ) * h.val z‖
        have htri := norm_sub_norm_le (1 : ℂ) (-((r n : ℂ) * h.val z))
        rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul,
          Complex.norm_of_nonneg (by linarith [hr_ge n])] at htri
        nlinarith [hr_ge n, (hh_lt z).le]⟩
  have hae_u : ∀ᵐ t : UnitAddCircle ∂volume,
      ∀ n : ℕ, radialBoundaryValue (u n) t = 1 + (r n : ℂ) * radialBoundaryValue h t :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [ae_radialBoundaryValue_add 1 ((r n : ℂ) • h),
        ae_radialBoundaryValue_smul (r n : ℂ) h] with t hadd hsmul
      rw [hadd, radialBoundaryValue_one, hsmul]
  have hae_1h : ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (1 + h) t = 1 + radialBoundaryValue h t := by
    filter_upwards [ae_radialBoundaryValue_add 1 h] with t hadd
    rwa [radialBoundaryValue_one] at hadd
  have hsub : ∀ w : ℂ, Tendsto (fun n ↦ (1 : ℂ) + (r n : ℂ) * w) atTop (𝓝 ((1 : ℂ) + w)) :=
    fun w ↦ by
      have h1 := (tendsto_const_nhds (x := (1 : ℂ))).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          tendsto_one_sub_inv_add_two).mul (tendsto_const_nhds (x := w)))
      simpa [r, Function.comp_def] using h1
  have hint_tend : Tendsto (fun n : ℕ ↦
      ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue (u n) t‖ ∂volume) atTop
      (𝓝 (∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue (1 + h) t‖ ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ |Real.log ‖radialBoundaryValue (1 + h) t‖| + Real.log 2)
      (fun n ↦ (hu_outer n).2.2.2.1.aestronglyMeasurable)
      (hint.abs.add (integrable_const (Real.log 2))) (fun n ↦ ?_) ?_
    · filter_upwards [hae_u, hae_1h, hae_nz] with t hu_t h1h_t hnz_t
      rw [Real.norm_eq_abs, hu_t n, h1h_t]
      exact abs_log_norm_one_add_real_mul_le (hr_ge n) (hr_lt n).le
        ((norm_radialBoundaryValue_le_norm h t).trans hh_norm) (h1h_t ▸ hnz_t)
    · filter_upwards [hae_u, hae_1h, hae_nz] with t hu_t h1h_t hnz_t
      simpa [Function.comp_def, hu_t, h1h_t] using
        (Real.continuousAt_log (norm_ne_zero_iff.mpr (h1h_t ▸ hnz_t))).tendsto.comp
          (continuous_norm.continuousAt.tendsto.comp (hsub (radialBoundaryValue h t)))
  have hlhs_tend : Tendsto (fun n : ℕ ↦
      Real.log ‖(u n).val ⟨0, mem_ball_self zero_lt_one⟩‖) atTop
      (𝓝 (Real.log ‖(1 + h).val ⟨0, mem_ball_self zero_lt_one⟩‖)) :=
    (Real.continuousAt_log
      (norm_ne_zero_iff.mpr (hnz ⟨0, mem_ball_self zero_lt_one⟩))).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp (hsub (h.val ⟨0, mem_ball_self zero_lt_one⟩)))
  have heq : (fun n : ℕ ↦ Real.log ‖(u n).val ⟨0, mem_ball_self zero_lt_one⟩‖) =
      fun n : ℕ ↦ ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue (u n) t‖ ∂volume :=
    funext fun n ↦ (hu_outer n).2.2.2.2
  rw [heq] at hlhs_tend
  exact tendsto_nhds_unique hlhs_tend hint_tend

private lemma isOuterElement_mul {p q : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hp : IsOuterElement p) (hq : IsOuterElement q) : IsOuterElement (p * q) := by
  have hnz : ∀ z : ball (0 : ℂ) 1, (p * q).val z ≠ 0 := fun z ↦
    mul_ne_zero (hp.1 z) (hq.1 z)
  have hae_nz : ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue (p * q) t ≠ 0 := by
    filter_upwards [ae_radialBoundaryValue_mul p q, hp.2.2.1, hq.2.2.1] with t hmul hp0 hq0
    rw [hmul]; exact mul_ne_zero hp0 hq0
  have hae_log : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue (p * q) t‖) =ᵐ[volume]
      fun t : UnitAddCircle ↦
        Real.log ‖radialBoundaryValue p t‖ + Real.log ‖radialBoundaryValue q t‖ := by
    filter_upwards [ae_radialBoundaryValue_mul p q, hp.2.2.1, hq.2.2.1] with t hmul hp0 hq0
    rw [hmul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr hq0)]
  refine ⟨hnz, fatouRadialLimitProperty (p * q), hae_nz,
    (hp.2.2.2.1.add hq.2.2.2.1).congr hae_log.symm, ?_⟩
  rw [integral_congr_ae hae_log, integral_add hp.2.2.2.1 hq.2.2.2.1, ← hp.2.2.2.2, ← hq.2.2.2.2]
  change Real.log ‖p.val ⟨0, mem_ball_self zero_lt_one⟩ * q.val ⟨0, mem_ball_self zero_lt_one⟩‖ = _
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hp.1 _)) (norm_ne_zero_iff.mpr (hq.1 _))]

private lemma log_norm_zero_le_integral_log_norm {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf0 : f.val ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0) :
    Real.log ‖f.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤
      ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue f t‖ ∂volume := by
  have hf_ne : f ≠ 0 := fun h0 ↦ hf0 (by rw [h0]; rfl)
  obtain ⟨C, v, hC, hv, rfl⟩ := exists_inner_outer_mul_eq hf_ne
  have hC0 : C.val ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0 := fun h0 ↦ hf0 (by
    change C.val _ * v.val _ = 0; rw [h0, zero_mul])
  have hv0 : v.val ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0 := hv.1 _
  have hC_le : ‖C.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm C.val _).trans hC.norm_le_one
  have hlogC : Real.log ‖C.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) hC_le
  have hae : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue (C * v) t‖) =ᵐ[volume]
      fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖ := by
    filter_upwards [ae_radialBoundaryValue_mul C v,
      ae_norm_radialBoundaryValue_eq_one_of_isInnerElement hC] with t hmul hC1
    rw [hmul, norm_mul, hC1, one_mul]
  rw [integral_congr_ae hae, ← hv.2.2.2.2]
  change Real.log ‖C.val ⟨0, mem_ball_self zero_lt_one⟩ * v.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ _
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hC0) (norm_ne_zero_iff.mpr hv0)]
  linarith

private lemma isOuterElement_of_mul_left {p q : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hpq : IsOuterElement (p * q)) : IsOuterElement p := by
  have hp_nz : ∀ z : ball (0 : ℂ) 1, p.val z ≠ 0 := fun z h0 ↦
    hpq.1 z (by change p.val z * q.val z = 0; rw [h0, zero_mul])
  have hq_nz : ∀ z : ball (0 : ℂ) 1, q.val z ≠ 0 := fun z h0 ↦
    hpq.1 z (by change p.val z * q.val z = 0; rw [h0, mul_zero])
  have hp_ne : p ≠ 0 := fun h0 ↦ hp_nz ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)
  have hq_ne : q ≠ 0 := fun h0 ↦ hq_nz ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)
  have hp_int := integrable_log_norm_radialBoundaryValue hp_ne
  have hq_int := integrable_log_norm_radialBoundaryValue hq_ne
  have hp_nz_ae := ae_radialBoundaryValue_ne_zero hp_ne
  have hq_nz_ae := ae_radialBoundaryValue_ne_zero hq_ne
  refine ⟨hp_nz, fatouRadialLimitProperty p, hp_nz_ae, hp_int, ?_⟩
  have hp_le := log_norm_zero_le_integral_log_norm (hp_nz ⟨0, mem_ball_self zero_lt_one⟩)
  have hq_le := log_norm_zero_le_integral_log_norm (hq_nz ⟨0, mem_ball_self zero_lt_one⟩)
  have hae_sum : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue (p * q) t‖) =ᵐ[volume]
      fun t : UnitAddCircle ↦
        Real.log ‖radialBoundaryValue p t‖ + Real.log ‖radialBoundaryValue q t‖ := by
    filter_upwards [ae_radialBoundaryValue_mul p q, hp_nz_ae, hq_nz_ae] with t hmul hp0 hq0
    rw [hmul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr hq0)]
  have hsum_eq :
      Real.log ‖p.val ⟨0, mem_ball_self zero_lt_one⟩‖ +
        Real.log ‖q.val ⟨0, mem_ball_self zero_lt_one⟩‖ =
      (∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue p t‖ ∂volume) +
        (∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue q t‖ ∂volume) := by
    rw [← integral_add hp_int hq_int, ← integral_congr_ae hae_sum, ← hpq.2.2.2.2]
    change _ = Real.log ‖p.val ⟨0, mem_ball_self zero_lt_one⟩ * q.val ⟨0, mem_ball_self
        zero_lt_one⟩‖
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hp_nz _)) (norm_ne_zero_iff.mpr (hq_nz _))]
  linarith

end OuterElementLemmas

section BoundaryAlgebraAndOuterA

private lemma complex_norm_sq_three_points {d c b : ℂ}
    (h1 : ‖(1 : ℂ) * d + c‖ ^ 2 = ‖(1 : ℂ) * b + 1‖ ^ 2)
    (hm1 : ‖(-1 : ℂ) * d + c‖ ^ 2 = ‖(-1 : ℂ) * b + 1‖ ^ 2)
    (hI : ‖Complex.I * d + c‖ ^ 2 = ‖Complex.I * b + 1‖ ^ 2) :
    ‖d‖ ^ 2 + ‖c‖ ^ 2 = 1 + ‖b‖ ^ 2 ∧ b = d * starRingEnd ℂ c := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im] at h1 hm1 hI ⊢
  refine ⟨by linarith, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linarith

private lemma ae_boundary_identities
    {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {I : Circle → HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hc_norm : ‖cH‖ ≤ 1)
    (ha_nz : ∀ z : ball (0 : ℂ) 1, aH.val z ≠ 0)
    (hb_lt : ∀ z : ball (0 : ℂ) 1, ‖bH.val z‖ < 1)
    (hdet : ∃ u : Circle, ∀ z : ball (0 : ℂ) 1,
      dH.val z - cH.val z * bH.val z = (u : ℂ) * (blaschkeSeqHInfty 1 ha).val z * (aH.val z) ^ 2)
    (hI_eq : ∀ (lam : Circle) (z : ball (0 : ℂ) 1),
      (I lam).val z = (dH.val z * (lam : ℂ) + cH.val z) / (bH.val z * (lam : ℂ) + 1))
    (hI_inner : ∀ lam : Circle, IsInnerElement (I lam)) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue dH t‖ = 1 ∧
        ‖radialBoundaryValue aH t‖ ^ 2 = 1 - ‖radialBoundaryValue cH t‖ ^ 2 := by
  let B₀ := blaschkeSeqHInfty 1 ha
  have hB₀_in : IsInnerElement B₀ := (isBlaschkeElement_blaschkeSeqHInfty 1 ha).isInnerElement
  have hI_sq : ∀ lam : Circle, ∀ᵐ t : UnitAddCircle ∂volume,
      ‖(lam : ℂ) * radialBoundaryValue dH t + radialBoundaryValue cH t‖ ^ 2 =
        ‖(lam : ℂ) * radialBoundaryValue bH t + 1‖ ^ 2 := fun lam ↦ by
    have hmul_eq : I lam * ((lam : ℂ) • bH + 1) = (lam : ℂ) • dH + cH := by
      apply Subtype.ext; ext z
      change (I lam).val z * ((lam : ℂ) * bH.val z + 1) = (lam : ℂ) * dH.val z + cH.val z
      rw [hI_eq lam z, mul_comm (lam : ℂ) (bH.val z),
        div_mul_cancel₀ _ (mul_circle_add_one_ne_zero (hb_lt z) lam),
        mul_comm (dH.val z) (lam : ℂ)]
    filter_upwards [ae_radialBoundaryValue_mul (I lam) ((lam : ℂ) • bH + 1),
      ae_radialBoundaryValue_add ((lam : ℂ) • bH) 1,
      ae_radialBoundaryValue_smul (lam : ℂ) bH,
      ae_radialBoundaryValue_add ((lam : ℂ) • dH) cH,
      ae_radialBoundaryValue_smul (lam : ℂ) dH,
      ae_norm_radialBoundaryValue_eq_one_of_isInnerElement (hI_inner lam)]
      with t hmul haddb hsmulb haddd hsmuld hI1
    have hrhs : radialBoundaryValue (I lam * ((lam : ℂ) • bH + 1)) t =
        (lam : ℂ) * radialBoundaryValue dH t + radialBoundaryValue cH t := by
      rw [hmul_eq, haddd, hsmuld]
    rw [hmul, haddb, hsmulb, radialBoundaryValue_one] at hrhs
    have hnorm :
        ‖radialBoundaryValue (I lam) t * ((lam : ℂ) * radialBoundaryValue bH t + 1)‖ ^ 2 =
          ‖(lam : ℂ) * radialBoundaryValue dH t + radialBoundaryValue cH t‖ ^ 2 :=
      congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hrhs
    rw [norm_mul, hI1, one_mul] at hnorm
    exact hnorm.symm
  obtain ⟨u, hu⟩ := hdet
  have hdet_alg : dH - cH * bH = (u : ℂ) • (B₀ * (aH * aH)) := by
    apply Subtype.ext; ext z
    change dH.val z - cH.val z * bH.val z = (u : ℂ) * (B₀.val z * (aH.val z * aH.val z))
    rw [hu z, sq, mul_assoc]
  have haH_ne : aH ≠ 0 := fun h0 ↦
    ha_nz ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)
  let cI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  filter_upwards [hI_sq 1, hI_sq (-1), hI_sq cI,
    ae_radialBoundaryValue_sub dH (cH * bH),
    ae_radialBoundaryValue_mul cH bH,
    ae_radialBoundaryValue_smul (u : ℂ) (B₀ * (aH * aH)),
    ae_radialBoundaryValue_mul B₀ (aH * aH),
    ae_radialBoundaryValue_mul aH aH,
    ae_norm_radialBoundaryValue_eq_one_of_isInnerElement hB₀_in,
    ae_radialBoundaryValue_ne_zero haH_ne]
    with t h1 hm1 hI hsub hcb hsmul hBa haa hB1 ha0
  have h1' : ‖(1 : ℂ) * radialBoundaryValue dH t + radialBoundaryValue cH t‖ ^ 2 =
      ‖(1 : ℂ) * radialBoundaryValue bH t + 1‖ ^ 2 := by simpa using h1
  have hm1' : ‖(-1 : ℂ) * radialBoundaryValue dH t + radialBoundaryValue cH t‖ ^ 2 =
      ‖(-1 : ℂ) * radialBoundaryValue bH t + 1‖ ^ 2 := by simpa using hm1
  have hI' : ‖Complex.I * radialBoundaryValue dH t + radialBoundaryValue cH t‖ ^ 2 =
      ‖Complex.I * radialBoundaryValue bH t + 1‖ ^ 2 := by simpa [cI] using hI
  obtain ⟨hsum_sq, hb_eq⟩ := complex_norm_sq_three_points h1' hm1' hI'
  have hb_sq : ‖radialBoundaryValue bH t‖ ^ 2 =
      ‖radialBoundaryValue dH t‖ ^ 2 * ‖radialBoundaryValue cH t‖ ^ 2 := by
    rw [hb_eq, norm_mul, norm_conj, mul_pow]
  have hfac0 : (1 - ‖radialBoundaryValue dH t‖ ^ 2) *
      (1 - ‖radialBoundaryValue cH t‖ ^ 2) = 0 := by nlinarith
  have hdet_t : radialBoundaryValue dH t -
      radialBoundaryValue cH t * radialBoundaryValue bH t =
      (u : ℂ) * (radialBoundaryValue B₀ t * (radialBoundaryValue aH t *
        radialBoundaryValue aH t)) := by
    rw [← hcb, ← hsub, hdet_alg, hsmul, hBa, haa]
  have hlhs_det : radialBoundaryValue dH t -
      radialBoundaryValue cH t * radialBoundaryValue bH t =
      radialBoundaryValue dH t * ((1 - ‖radialBoundaryValue cH t‖ ^ 2 : ℝ) : ℂ) := by
    rw [hb_eq, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    have hcc : radialBoundaryValue cH t * starRingEnd ℂ (radialBoundaryValue cH t) =
        ((‖radialBoundaryValue cH t‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj']
    calc radialBoundaryValue dH t -
          radialBoundaryValue cH t * (radialBoundaryValue dH t *
            starRingEnd ℂ (radialBoundaryValue cH t))
        = radialBoundaryValue dH t *
            (1 - radialBoundaryValue cH t * starRingEnd ℂ (radialBoundaryValue cH t)) := by ring
      _ = radialBoundaryValue dH t * (1 - (‖radialBoundaryValue cH t‖ : ℂ) ^ 2) := by rw [hcc]
  have hc_le : ‖radialBoundaryValue cH t‖ ≤ 1 :=
    (norm_radialBoundaryValue_le_norm cH t).trans hc_norm
  have h1c_nn : 0 ≤ 1 - ‖radialBoundaryValue cH t‖ ^ 2 := by
    nlinarith [norm_nonneg (radialBoundaryValue cH t)]
  have hnorm_det : ‖radialBoundaryValue dH t‖ * (1 - ‖radialBoundaryValue cH t‖ ^ 2) =
      ‖radialBoundaryValue aH t‖ ^ 2 := by
    have hn := congrArg norm hdet_t
    rw [hlhs_det, norm_mul, Complex.norm_of_nonneg h1c_nn, norm_mul, Circle.norm_coe, one_mul,
      norm_mul, hB1, one_mul, norm_mul, ← sq] at hn
    exact hn
  have ha_sq_pos : 0 < ‖radialBoundaryValue aH t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have h1c_ne : 1 - ‖radialBoundaryValue cH t‖ ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hnorm_det
    linarith
  have hd_sq : ‖radialBoundaryValue dH t‖ ^ 2 = 1 := by
    rcases mul_eq_zero.mp hfac0 with h1 | h2
    · linarith
    · exact absurd h2 h1c_ne
  have hd1 : ‖radialBoundaryValue dH t‖ = 1 := by
    nlinarith [norm_nonneg (radialBoundaryValue dH t)]
  refine ⟨hd1, ?_⟩
  rw [hd1, one_mul] at hnorm_det
  exact hnorm_det.symm

private lemma exists_mem_Ioo_notMem_countable {x y : ℝ} (hxy : x < y) {s : Set ℝ}
    (hs : s.Countable) : ∃ r ∈ Ioo x y, r ∉ s := by
  by_contra h
  push Not at h
  have hsub : Ioo x y ⊆ s := fun r hr ↦ h r hr
  have hvol0 : volume (Ioo x y) = 0 := measure_mono_null hsub (hs.measure_zero volume)
  rw [Real.volume_Ioo] at hvol0
  have hpos : 0 < y - x := sub_pos.mpr hxy
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hvol0

private lemma dense_blaschkeSeq_ne_zero {a : ℕ → ℂ} (ha : IsBlaschkeSeq a) :
    Dense {z : ball (0 : ℂ) 1 | (blaschkeSeqHInfty 1 ha).val z ≠ 0} := by
  rw [Metric.dense_iff]
  intro z ε hε
  have hz1 : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
  let δ : ℝ := min ε (1 - ‖z.val‖)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hz1)
  have hpre_cnt : ((fun t : ℝ ↦ z.val + (t : ℂ)) ⁻¹' Set.range a).Countable := by
    refine (Set.countable_range a).preimage ?_
    intro t₁ t₂ h
    exact Complex.ofReal_injective (add_left_cancel h)
  obtain ⟨t, ht_Ioo, ht_notMem⟩ := exists_mem_Ioo_notMem_countable hδ hpre_cnt
  have hw_ball : z.val + (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    calc ‖z.val + (t : ℂ)‖ ≤ ‖z.val‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ = ‖z.val‖ + t := by rw [Complex.norm_of_nonneg ht_Ioo.1.le]
      _ < ‖z.val‖ + δ := by linarith [ht_Ioo.2]
      _ ≤ 1 := by linarith [min_le_right ε (1 - ‖z.val‖)]
  let w : ball (0 : ℂ) 1 := ⟨z.val + (t : ℂ), hw_ball⟩
  refine ⟨w, ?_, ?_⟩
  · rw [mem_ball, Subtype.dist_eq, Complex.dist_eq]
    have hsub : w.val - z.val = (t : ℂ) := by simp [w]
    rw [hsub, Complex.norm_of_nonneg ht_Ioo.1.le]
    exact ht_Ioo.2.trans_le (min_le_left ε (1 - ‖z.val‖))
  · change (blaschkeSeqHInfty 1 ha).val w ≠ 0
    intro h0
    rcases (coe_blaschkeSeqHInfty_eq_zero_iff 1 ha w).mp h0 with ⟨k, hk⟩
    exact ht_notMem ⟨k, hk.symm⟩

private lemma isOuterElement_aH
    {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb_norm : ‖bH‖ ≤ 1)
    (ha_nz : ∀ z : ball (0 : ℂ) 1, aH.val z ≠ 0)
    (hb_lt : ∀ z : ball (0 : ℂ) 1, ‖bH.val z‖ < 1)
    (hdet : ∃ u : Circle, ∀ z : ball (0 : ℂ) 1,
      dH.val z - cH.val z * bH.val z = (u : ℂ) * (blaschkeSeqHInfty 1 ha).val z * (aH.val z) ^ 2)
    (hK_surj : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ‖f‖ ≤ 1 →
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), f - G = blaschkeSeqHInfty 1 ha * h) →
      ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
        ∀ z : ball (0 : ℂ) 1,
          f.val z * (bH.val z * ω.val z + 1) = dH.val z * ω.val z + cH.val z)
    (hc_mem : ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), cH - G = blaschkeSeqHInfty 1 ha * h)
    (hae_ac : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue aH t‖ ^ 2 = 1 - ‖radialBoundaryValue cH t‖ ^ 2) :
    IsOuterElement aH := by
  let B₀ := blaschkeSeqHInfty 1 ha
  have hB₀_in : IsInnerElement B₀ := (isBlaschkeElement_blaschkeSeqHInfty 1 ha).isInnerElement
  have haH_ne : aH ≠ 0 := fun h0 ↦
    ha_nz ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)
  obtain ⟨C, F, hC, hF, ha_eq⟩ := exists_inner_outer_mul_eq haH_ne
  have hae_F : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue F t‖ ^ 2 = 1 - ‖radialBoundaryValue cH t‖ ^ 2 := by
    filter_upwards [hae_ac, ae_radialBoundaryValue_mul C F,
      ae_norm_radialBoundaryValue_eq_one_of_isInnerElement hC] with t hac hmul hC1
    rw [ha_eq, hmul, norm_mul, hC1, one_mul] at hac
    exact hac
  let f : HInftyBanachAlg (ball (0 : ℂ) 1) := cH + (1 / 2 : ℂ) • (B₀ * (F * F))
  have hf_norm : ‖f‖ ≤ 1 := by
    refine norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one ?_
    filter_upwards [ae_radialBoundaryValue_add cH ((1 / 2 : ℂ) • (B₀ * (F * F))),
      ae_radialBoundaryValue_smul (1 / 2 : ℂ) (B₀ * (F * F)),
      ae_radialBoundaryValue_mul B₀ (F * F),
      ae_radialBoundaryValue_mul F F,
      ae_norm_radialBoundaryValue_eq_one_of_isInnerElement hB₀_in,
      hae_F] with t hadd hsmul hBF hFF hB1 hF2
    rw [hadd, hsmul, hBF, hFF]
    calc ‖radialBoundaryValue cH t +
            (1 / 2 : ℂ) * (radialBoundaryValue B₀ t *
              (radialBoundaryValue F t * radialBoundaryValue F t))‖
        ≤ ‖radialBoundaryValue cH t‖ +
            ‖(1 / 2 : ℂ) * (radialBoundaryValue B₀ t *
              (radialBoundaryValue F t * radialBoundaryValue F t))‖ := norm_add_le _ _
      _ = ‖radialBoundaryValue cH t‖ + (1 / 2 : ℝ) * ‖radialBoundaryValue F t‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, hB1, one_mul, sq]
          norm_num
      _ = ‖radialBoundaryValue cH t‖ + (1 / 2 : ℝ) * (1 - ‖radialBoundaryValue cH t‖ ^ 2) := by
          rw [hF2]
      _ ≤ 1 := by nlinarith [sq_nonneg (1 - ‖radialBoundaryValue cH t‖)]
  have hf_mem : ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), f - G = B₀ * h := by
    obtain ⟨h, hh⟩ := hc_mem
    refine ⟨h + (1 / 2 : ℂ) • (F * F), ?_⟩
    dsimp only [f]
    rw [add_sub_right_comm, hh, mul_add, mul_smul_comm]
  obtain ⟨ω, hω_norm, hω_eq⟩ := hK_surj f hf_norm hf_mem
  obtain ⟨u, hu⟩ := hdet
  let g₁ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (1 / 2 : ℂ) * (1 + bH * ω)
  let g₂ : HInftyBanachAlg (ball (0 : ℂ) 1) := C * ((u : ℂ) • (C * ω))
  have hg_eq_on : ∀ z : ball (0 : ℂ) 1, B₀.val z ≠ 0 → g₁.val z = g₂.val z := fun z hBz ↦ by
    have hf_z : f.val z = cH.val z + (1 / 2 : ℂ) * (B₀.val z * (F.val z * F.val z)) := rfl
    have hω_z := hω_eq z
    rw [hf_z] at hω_z
    have hdet_z : dH.val z - cH.val z * bH.val z =
        (u : ℂ) * B₀.val z * (C.val z * F.val z) ^ 2 := by
      rw [hu z, ha_eq]; rfl
    have hprod0 : B₀.val z * (F.val z * F.val z) *
        ((1 / 2 : ℂ) * (1 + bH.val z * ω.val z) - (u : ℂ) * (C.val z * (C.val z * ω.val z))) =
            0 := by
      have h1 : (1 / 2 : ℂ) * (B₀.val z * (F.val z * F.val z)) * (bH.val z * ω.val z + 1) =
          (dH.val z - cH.val z * bH.val z) * ω.val z := by linear_combination hω_z
      rw [hdet_z] at h1
      linear_combination h1
    have hF2_ne : B₀.val z * (F.val z * F.val z) ≠ 0 :=
      mul_ne_zero hBz (mul_ne_zero (hF.1 z) (hF.1 z))
    have hdiff0 := (mul_eq_zero.mp hprod0).resolve_left hF2_ne
    have hres : (1 / 2 : ℂ) * (1 + bH.val z * ω.val z) =
        (u : ℂ) * (C.val z * (C.val z * ω.val z)) :=
      sub_eq_zero.mp hdiff0
    change (1 / 2 : ℂ) * (1 + bH.val z * ω.val z) = C.val z * ((u : ℂ) * (C.val z * ω.val z))
    rw [hres]; ring
  have hg_eq : g₁ = g₂ :=
    Subtype.ext (BoundedContinuousFunction.ext fun z ↦
      congrFun (Continuous.ext_on (dense_blaschkeSeq_ne_zero ha) g₁.val.continuous g₂.val.continuous
        fun w hw ↦ hg_eq_on w hw) z)
  have hbω_norm : ‖bH * ω‖ ≤ 1 :=
    (norm_mul_le bH ω).trans (by nlinarith [norm_nonneg bH, norm_nonneg ω])
  have hbω_lt : ∀ z : ball (0 : ℂ) 1, ‖(bH * ω).val z‖ < 1 := fun z ↦ by
    change ‖bH.val z * ω.val z‖ < 1
    rw [norm_mul]
    have hωz : ‖ω.val z‖ ≤ 1 := (BoundedContinuousFunction.norm_coe_le_norm ω.val z).trans hω_norm
    calc ‖bH.val z‖ * ‖ω.val z‖ ≤ ‖bH.val z‖ * 1 :=
          mul_le_mul_of_nonneg_left hωz (norm_nonneg _)
      _ = ‖bH.val z‖ := mul_one _
      _ < 1 := hb_lt z
  have hg₁_outer : IsOuterElement g₁ :=
    isOuterElement_mul (isOuterElement_algebraMap (by norm_num : (1 / 2 : ℂ) ≠ 0))
      (isOuterElement_one_add hbω_norm hbω_lt)
  have hC_outer : IsOuterElement C := isOuterElement_of_mul_left (hg_eq ▸ hg₁_outer)
  rw [ha_eq]
  exact isOuterElement_mul hC_outer hF

end BoundaryAlgebraAndOuterA

section LogIntegralIdentities

private lemma integral_log_norm_one_add_mul_toCircle {α : ℂ} (hα : ‖α‖ ≤ 1) :
    Integrable (fun s : UnitAddCircle ↦
      Real.log ‖(1 : ℂ) + α * (AddCircle.toCircle s : ℂ)‖) volume ∧
    (∫ s : UnitAddCircle, Real.log ‖(1 : ℂ) + α * (AddCircle.toCircle s : ℂ)‖ ∂volume) = 0 ∧
    (∀ᵐ s : UnitAddCircle ∂volume, (1 : ℂ) + α * (AddCircle.toCircle s : ℂ) ≠ 0) := by
  let h : HInftyBanachAlg (ball (0 : ℂ) 1) := α • hInftyCoord
  have hh_norm : ‖h‖ ≤ 1 := by
    rw [norm_smul, norm_hInftyCoord, mul_one]
    exact hα
  have hh_lt : ∀ z : ball (0 : ℂ) 1, ‖h.val z‖ < 1 := fun z ↦ by
    change ‖α * hInftyCoord.val z‖ < 1
    rw [norm_mul, coe_hInftyCoord_apply]
    have hz : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
    calc ‖α‖ * ‖z.val‖ ≤ 1 * ‖z.val‖ := mul_le_mul_of_nonneg_right hα (norm_nonneg _)
      _ = ‖z.val‖ := one_mul _
      _ < 1 := hz
  have houter : IsOuterElement (1 + h) := isOuterElement_one_add hh_norm hh_lt
  have hrbv : ∀ s : UnitAddCircle,
      radialBoundaryValue (1 + h) s = (1 : ℂ) + α * (AddCircle.toCircle s : ℂ) := fun s ↦
    ((hasRadialBoundaryLimitAt_one s).add
      ((hasRadialBoundaryLimitAt_hInftyCoord s).smul α)).radialBoundaryValue_eq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hrbv] using houter.2.2.2.1
  · have heq := houter.2.2.2.2
    simp only [hrbv] at heq
    rw [← heq]
    change Real.log ‖(1 : ℂ) + α * (0 : ℂ)‖ = 0
    simp
  · simpa only [hrbv] using houter.2.2.1

private lemma norm_mul_toCircle_add_eq_conj (d c : ℂ) (s : UnitAddCircle) (hd : d ≠ 0) :
    ‖d * (AddCircle.toCircle s : ℂ) + c‖ =
      ‖d‖ * ‖(1 : ℂ) + starRingEnd ℂ (c / d) * (AddCircle.toCircle s : ℂ)‖ := by
  set ζ : ℂ := (AddCircle.toCircle s : ℂ)
  have hζ1 : ‖ζ‖ = 1 := Circle.norm_coe _
  have hζ_mul : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj', hζ1]
    norm_num
  have h1 : d * ζ + c = d * (ζ * (1 + starRingEnd ℂ ζ * (c / d))) := by
    have hmul : ζ * (1 + starRingEnd ℂ ζ * (c / d)) = ζ + (ζ * starRingEnd ℂ ζ) * (c / d) := by
      ring
    rw [hmul, hζ_mul, one_mul, mul_add, mul_div_cancel₀ _ hd]
  rw [h1, norm_mul, norm_mul, hζ1, one_mul]
  congr 1
  rw [← Complex.norm_conj]
  simp only [map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    mul_comm ζ]

private lemma integral_log_norm_mobius_toCircle {d c b : ℂ} (hb : ‖b‖ < 1)
    (hdc : d ≠ 0 ∨ c ≠ 0) :
    Integrable (fun s : UnitAddCircle ↦
      Real.log ‖(d * (AddCircle.toCircle s : ℂ) + c) /
        (b * (AddCircle.toCircle s : ℂ) + 1)‖) volume ∧
    (∫ s : UnitAddCircle,
      Real.log ‖(d * (AddCircle.toCircle s : ℂ) + c) /
        (b * (AddCircle.toCircle s : ℂ) + 1)‖ ∂volume) =
      Real.log (max ‖d‖ ‖c‖) := by
  obtain ⟨hden_int, hden_eq, _⟩ := integral_log_norm_one_add_mul_toCircle hb.le
  have hden_nz : ∀ s : UnitAddCircle, b * (AddCircle.toCircle s : ℂ) + 1 ≠ 0 :=
    fun s ↦ mul_circle_add_one_ne_zero hb (AddCircle.toCircle s)
  have hnum : Integrable (fun s : UnitAddCircle ↦
      Real.log ‖d * (AddCircle.toCircle s : ℂ) + c‖) volume ∧
      (∫ s : UnitAddCircle, Real.log ‖d * (AddCircle.toCircle s : ℂ) + c‖ ∂volume) =
        Real.log (max ‖d‖ ‖c‖) ∧
      (∀ᵐ s : UnitAddCircle ∂volume, d * (AddCircle.toCircle s : ℂ) + c ≠ 0) := by
    by_cases hle : ‖d‖ ≤ ‖c‖
    · have hc_ne : c ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hle
        have hd0 : d = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg d))
        exact hdc.elim (fun h ↦ h hd0) (fun h ↦ h h0)
      have hα : ‖d / c‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.mpr hc_ne)]
        exact hle
      obtain ⟨hα_int, hα_eq, hα_nz⟩ := integral_log_norm_one_add_mul_toCircle hα
      have hfac : ∀ s : UnitAddCircle, d * (AddCircle.toCircle s : ℂ) + c =
          c * (1 + (d / c) * (AddCircle.toCircle s : ℂ)) := fun s ↦ by
        rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hc_ne, add_comm]
      have hae_eq : (fun s : UnitAddCircle ↦ Real.log ‖d * (AddCircle.toCircle s : ℂ) +
        c‖) =ᵐ[volume]
          fun s : UnitAddCircle ↦
            Real.log ‖c‖ + Real.log ‖(1 : ℂ) + (d / c) * (AddCircle.toCircle s : ℂ)‖ := by
        filter_upwards [hα_nz] with s hs
        rw [hfac s, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc_ne) (norm_ne_zero_iff.mpr hs)]
      refine ⟨((integrable_const (Real.log ‖c‖)).add hα_int).congr hae_eq.symm, ?_, ?_⟩
      · rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hα_int,
          integral_const, hα_eq, add_zero, max_eq_right hle]
        simp
      · filter_upwards [hα_nz] with s hs
        rw [hfac s]
        exact mul_ne_zero hc_ne hs
    · push Not at hle
      have hd_ne : d ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hle
        linarith [norm_nonneg c]
      let α : ℂ := starRingEnd ℂ (c / d)
      have hα_lt : ‖α‖ < 1 := by
        rw [norm_conj, norm_div, div_lt_one (norm_pos_iff.mpr hd_ne)]
        exact hle
      obtain ⟨hα_int, hα_eq, hα_nz⟩ := integral_log_norm_one_add_mul_toCircle hα_lt.le
      have hae_eq : (fun s : UnitAddCircle ↦ Real.log ‖d * (AddCircle.toCircle s : ℂ) +
        c‖) =ᵐ[volume]
          fun s : UnitAddCircle ↦
            Real.log ‖d‖ + Real.log ‖(1 : ℂ) + α * (AddCircle.toCircle s : ℂ)‖ := by
        filter_upwards [hα_nz] with s hs
        rw [norm_mul_toCircle_add_eq_conj d c s hd_ne,
          Real.log_mul (norm_ne_zero_iff.mpr hd_ne) (norm_ne_zero_iff.mpr hs)]
      refine ⟨((integrable_const (Real.log ‖d‖)).add hα_int).congr hae_eq.symm, ?_, ?_⟩
      · rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hα_int,
          integral_const, hα_eq, add_zero, max_eq_left hle.le]
        simp
      · filter_upwards [hα_nz] with s hs
        intro h0
        have hn := norm_mul_toCircle_add_eq_conj d c s hd_ne
        rw [h0, norm_zero] at hn
        exact (mul_ne_zero (norm_ne_zero_iff.mpr hd_ne) (norm_ne_zero_iff.mpr hs)) hn.symm
  obtain ⟨hnum_int, hnum_eq, hnum_nz⟩ := hnum
  have hae_div : (fun s : UnitAddCircle ↦
      Real.log ‖(d * (AddCircle.toCircle s : ℂ) + c) /
        (b * (AddCircle.toCircle s : ℂ) + 1)‖) =ᵐ[volume]
      fun s : UnitAddCircle ↦
        Real.log ‖d * (AddCircle.toCircle s : ℂ) + c‖ -
          Real.log ‖(1 : ℂ) + b * (AddCircle.toCircle s : ℂ)‖ := by
    filter_upwards [hnum_nz] with s hs
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr (hden_nz s)),
      add_comm (b * (AddCircle.toCircle s : ℂ)) 1]
  refine ⟨(hnum_int.sub hden_int).congr hae_div.symm, ?_⟩
  rw [integral_congr_ae hae_div, integral_sub hnum_int hden_int, hnum_eq, hden_eq, sub_zero]

private lemma integral_unitAddCircle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ t : UnitAddCircle, f ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂volume) =
      Real.circleAverage f 0 r := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [hvol]
  simpa using AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) f 0 r

private noncomputable def diskCirclePt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (t : UnitAddCircle) : ball (0 : ℂ) 1 :=
  ⟨(r : ℂ) * (AddCircle.toCircle t : ℂ), by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
    exact hr1⟩

private lemma continuous_diskCirclePt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (diskCirclePt hr0 hr1) :=
  Continuous.subtype_mk
    (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) _

private lemma norm_diskCirclePt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : UnitAddCircle) :
    ‖(diskCirclePt hr0 hr1 t).val‖ = r := by
  change ‖(r : ℂ) * (AddCircle.toCircle t : ℂ)‖ = r
  rw [norm_mul, Complex.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]

private lemma integrable_log_norm_comp_toCircle
    (φ : HInftyBanachAlg (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun t : UnitAddCircle ↦
      Real.log ‖bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖) volume := by
  have hφ_an : AnalyticOnNhd ℂ (bcfZeroExtend φ.val) (ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_bcfZeroExtend φ).1.analyticOnNhd isOpen_ball
  have hsph : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
    rwa [mem_ball_zero_iff, hz]
  have hci : CircleIntegrable (fun z ↦ Real.log ‖bcfZeroExtend φ.val z‖) 0 r :=
    (hφ_an.mono hsph).meromorphicOn.circleIntegrable_log_norm
  have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hint_01 : IntervalIntegrable
      (fun x : ℝ ↦ Real.log ‖bcfZeroExtend φ.val (circleMap 0 r (2 * Real.pi * x))‖)
      volume 0 1 := by
    have hcomp := IntervalIntegrable.comp_mul_left (c := 2 * Real.pi) hci
    simpa [div_self h2pi] using hcomp
  have hint_Ioc : IntegrableOn
      (fun x : ℝ ↦ Real.log ‖bcfZeroExtend φ.val
        ((r : ℂ) * (AddCircle.toCircle (QuotientAddGroup.mk x : UnitAddCircle) : ℂ))‖)
      (Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine hint_01.congr fun x _ ↦ ?_
    congr 2
    simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap, zero_add, div_one]
  have hmp : MeasurePreserving (QuotientAddGroup.mk : ℝ → UnitAddCircle)
      (volume.restrict (Ioc 0 1)) volume := by
    simpa [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hcont_val : Continuous (fun t : UnitAddCircle ↦
      bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))) := by
    have heq : (fun t : UnitAddCircle ↦
        bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))) =
        fun t ↦ φ.val (diskCirclePt hr0 hr1 t) :=
      funext fun t ↦ bcfZeroExtend_of_mem _ (diskCirclePt hr0 hr1 t).property
    rw [heq]
    exact φ.val.continuous.comp (continuous_diskCirclePt hr0 hr1)
  have hmeas : Measurable (fun t : UnitAddCircle ↦
      Real.log ‖bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖) :=
    Real.measurable_log.comp (continuous_norm.comp hcont_val).measurable
  rw [← hmp.map_eq]
  exact (integrable_map_measure hmeas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr hint_Ioc

end LogIntegralIdentities

section MainExtraction

private lemma blaschkeSeq_ne_zero_diskCirclePt {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (havoid : ∀ k, r ≠ ‖a k‖) (t : UnitAddCircle) :
    (blaschkeSeqHInfty 1 ha).val (diskCirclePt hr0 hr1 t) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff 1 ha (diskCirclePt hr0 hr1 t)).mp h0
  have hn : ‖(diskCirclePt hr0 hr1 t).val‖ = ‖a k‖ := congrArg norm hk
  rw [norm_diskCirclePt hr0 hr1 t] at hn
  exact havoid k hn

private lemma max_norm_pos_of_det {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (ha_nz : ∀ z : ball (0 : ℂ) 1, aH.val z ≠ 0)
    (hdet : ∃ u : Circle, ∀ z : ball (0 : ℂ) 1,
      dH.val z - cH.val z * bH.val z = (u : ℂ) * (blaschkeSeqHInfty 1 ha).val z * (aH.val z) ^ 2)
    {z : ball (0 : ℂ) 1} (hBz : (blaschkeSeqHInfty 1 ha).val z ≠ 0) :
    0 < max ‖dH.val z‖ ‖cH.val z‖ := by
  obtain ⟨u, hu⟩ := hdet
  by_contra hle
  have h0 : max ‖dH.val z‖ ‖cH.val z‖ = 0 :=
    le_antisymm (not_lt.mp hle) (le_max_of_le_left (norm_nonneg _))
  have hd0 : dH.val z = 0 := norm_eq_zero.mp
    (le_antisymm ((le_max_left _ _).trans_eq h0) (norm_nonneg _))
  have hc0 : cH.val z = 0 := norm_eq_zero.mp
    (le_antisymm ((le_max_right _ _).trans_eq h0) (norm_nonneg _))
  have hdet0 := hu z
  rw [hd0, hc0, zero_mul, sub_zero] at hdet0
  exact mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero u) hBz)
    (pow_ne_zero 2 (ha_nz z)) hdet0.symm

private lemma fatou_tendsto_zero_of_dominating
    {h g : ℕ → UnitAddCircle → ℝ} {gLim : UnitAddCircle → ℝ}
    (hh_nn : ∀ n t, 0 ≤ h n t) (hh_le_g : ∀ n t, h n t ≤ g n t)
    (hh_cont : ∀ n, Continuous (h n)) (hg_cont : ∀ n, Continuous (g n))
    (hgLim_int : Integrable gLim volume) (hgLim_nn : 0 ≤ᵐ[volume] gLim)
    (hL_pos : 0 < ∫ t : UnitAddCircle, gLim t ∂volume)
    (hg_int_tend : Tendsto (fun n : ℕ ↦ ∫ t : UnitAddCircle, g n t ∂volume) atTop
      (𝓝 (∫ t : UnitAddCircle, gLim t ∂volume)))
    (hae_tend : ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun n : ℕ ↦ g n t - h n t) atTop (𝓝 (gLim t))) :
    Tendsto (fun n : ℕ ↦ ∫ t : UnitAddCircle, h n t ∂volume) atTop (𝓝 0) := by
  have hh_int : ∀ n, Integrable (h n) volume := fun n ↦
    (hh_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_int : ∀ n, Integrable (g n) volume := fun n ↦
    (hg_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfatou : ENNReal.ofReal (∫ t : UnitAddCircle, gLim t ∂volume) ≤
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((∫ t : UnitAddCircle, g n t ∂volume) -
          (∫ t : UnitAddCircle, h n t ∂volume))) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal hgLim_int hgLim_nn]
    have hae_liminf : (fun t : UnitAddCircle ↦ ENNReal.ofReal (gLim t)) =ᵐ[volume]
        fun t : UnitAddCircle ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (g n t - h n t)) atTop := by
      filter_upwards [hae_tend] with t ht
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).liminf_eq.symm
    rw [lintegral_congr_ae hae_liminf]
    have hmeas : ∀ n : ℕ, Measurable (fun t : UnitAddCircle ↦ ENNReal.ofReal (g n t - h n t)) :=
      fun n ↦ ENNReal.measurable_ofReal.comp ((hg_cont n).sub (hh_cont n)).measurable
    refine (lintegral_liminf_le hmeas).trans_eq ?_
    congr 1; funext n
    have hsub_int : Integrable (fun t : UnitAddCircle ↦ g n t - h n t) volume :=
      (hg_int n).sub (hh_int n)
    have hsub_nn : 0 ≤ᵐ[volume] fun t : UnitAddCircle ↦ g n t - h n t :=
      Eventually.of_forall fun t ↦ sub_nonneg.mpr (hh_le_g n t)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn, integral_sub (hg_int n) (hh_int n)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L : ℝ := ∫ t : UnitAddCircle, gLim t ∂volume
  let δ : ℝ := min (ε / 2) (L / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hL_pos)
  have hLδ_lt : ENNReal.ofReal (L - δ) < ENNReal.ofReal L :=
    (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith)
  have hev_liminf : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (L - δ) <
        ENNReal.ofReal ((∫ t : UnitAddCircle, g n t ∂volume) -
          (∫ t : UnitAddCircle, h n t ∂volume)) :=
    Filter.eventually_lt_of_lt_liminf (hLδ_lt.trans_le hfatou)
  have hev_g : ∀ᶠ n : ℕ in atTop, (∫ t : UnitAddCircle, g n t ∂volume) < L + δ :=
    hg_int_tend.eventually (gt_mem_nhds (by linarith : L < L + δ))
  filter_upwards [hev_liminf, hev_g] with n hlt hg_lt
  have hdiff_gt : L - δ <
      (∫ t : UnitAddCircle, g n t ∂volume) - (∫ t : UnitAddCircle, h n t ∂volume) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [min_le_right (ε / 2) (L / 2)])).mp hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hh_nn n))]
  linarith [min_le_left (ε / 2) (L / 2)]

private lemma tendsto_integral_neg_log_max_zero
    {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (ha_norm : ‖aH‖ ≤ 1) (hb_norm : ‖bH‖ ≤ 1) (hc_norm : ‖cH‖ ≤ 1) (hd_norm : ‖dH‖ ≤ 1)
    (ha_nz : ∀ z : ball (0 : ℂ) 1, aH.val z ≠ 0)
    (ha_outer : IsOuterElement aH)
    (hdet : ∃ u : Circle, ∀ z : ball (0 : ℂ) 1,
      dH.val z - cH.val z * bH.val z = (u : ℂ) * (blaschkeSeqHInfty 1 ha).val z * (aH.val z) ^ 2)
    (hae_d1 : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue dH t‖ = 1)
    {r : ℕ → ℝ} (hr_mem : ∀ n, r n ∈ Ioo (0 : ℝ) 1) (hr_tend : Tendsto r atTop (𝓝 1))
    (hr_avoid : ∀ n k, r n ≠ ‖a k‖) :
    Tendsto (fun n : ℕ ↦
      ∫ t : UnitAddCircle,
        -Real.log (max ‖dH.val (diskCirclePt (hr_mem n).1 (hr_mem n).2 t)‖
          ‖cH.val (diskCirclePt (hr_mem n).1 (hr_mem n).2 t)‖) ∂volume) atTop (𝓝 0) := by
  let B₀ := blaschkeSeqHInfty 1 ha
  have hB₀_bl : IsBlaschkeElement B₀ := isBlaschkeElement_blaschkeSeqHInfty 1 ha
  have hB₀_in : IsInnerElement B₀ := hB₀_bl.isInnerElement
  obtain ⟨u, hu⟩ := hdet
  let zPt : (n : ℕ) → UnitAddCircle → ball (0 : ℂ) 1 :=
    fun n ↦ diskCirclePt (hr_mem n).1 (hr_mem n).2
  have hzPt_cont : ∀ n : ℕ, Continuous (zPt n) :=
    fun n ↦ continuous_diskCirclePt (hr_mem n).1 (hr_mem n).2
  have hB₀_nz : ∀ n t, B₀.val (zPt n t) ≠ 0 :=
    fun n t ↦ blaschkeSeq_ne_zero_diskCirclePt ha (hr_mem n).1 (hr_mem n).2 (hr_avoid n) t
  have hmax_pos : ∀ n t, 0 < max ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖ :=
    fun n t ↦ max_norm_pos_of_det ha ha_nz ⟨u, hu⟩ (hB₀_nz n t)
  let h : ℕ → UnitAddCircle → ℝ := fun n t ↦
    -Real.log (max ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖)
  let g : ℕ → UnitAddCircle → ℝ := fun n t ↦
    -Real.log ‖B₀.val (zPt n t)‖ - 2 * Real.log ‖aH.val (zPt n t)‖ + Real.log 2
  let gLim : UnitAddCircle → ℝ := fun t ↦
    -2 * Real.log ‖radialBoundaryValue aH t‖ + Real.log 2
  have hh_nn : ∀ n t, 0 ≤ h n t := fun n t ↦ by
    dsimp only [h]
    have hle1 : max ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖ ≤ 1 := max_le
      ((BoundedContinuousFunction.norm_coe_le_norm dH.val _).trans hd_norm)
      ((BoundedContinuousFunction.norm_coe_le_norm cH.val _).trans hc_norm)
    linarith [Real.log_nonpos (hmax_pos n t).le hle1]
  have hh_le_g : ∀ n t, h n t ≤ g n t := fun n t ↦ by
    dsimp only [h, g]
    have hBpos : 0 < ‖B₀.val (zPt n t)‖ := norm_pos_iff.mpr (hB₀_nz n t)
    have hapos : 0 < ‖aH.val (zPt n t)‖ := norm_pos_iff.mpr (ha_nz (zPt n t))
    have hineq : ‖B₀.val (zPt n t)‖ * ‖aH.val (zPt n t)‖ ^ 2 ≤
        2 * max ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖ := by
      have h1 : ‖(u : ℂ) * B₀.val (zPt n t) * (aH.val (zPt n t)) ^ 2‖ =
          ‖B₀.val (zPt n t)‖ * ‖aH.val (zPt n t)‖ ^ 2 := by
        rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow]
      rw [← h1, ← hu (zPt n t)]
      have hbz : ‖bH.val (zPt n t)‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm bH.val _).trans hb_norm
      calc ‖dH.val (zPt n t) - cH.val (zPt n t) * bH.val (zPt n t)‖
          ≤ ‖dH.val (zPt n t)‖ + ‖cH.val (zPt n t) * bH.val (zPt n t)‖ := norm_sub_le _ _
        _ = ‖dH.val (zPt n t)‖ + ‖cH.val (zPt n t)‖ * ‖bH.val (zPt n t)‖ := by rw [norm_mul]
        _ ≤ ‖dH.val (zPt n t)‖ + ‖cH.val (zPt n t)‖ * 1 := by gcongr
        _ ≤ 2 * max ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖ := by
            linarith [le_max_left ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖,
              le_max_right ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖]
    have hlog := Real.log_le_log (by positivity) hineq
    rw [Real.log_mul hBpos.ne' (pow_ne_zero 2 hapos.ne'), Real.log_pow,
      Real.log_mul (by norm_num) (hmax_pos n t).ne'] at hlog
    push_cast at hlog
    linarith
  have hh_cont : ∀ n, Continuous (h n) := fun n ↦
    (((continuous_norm.comp (dH.val.continuous.comp (hzPt_cont n))).max
      (continuous_norm.comp (cH.val.continuous.comp (hzPt_cont n)))).log
        fun t ↦ (hmax_pos n t).ne').neg
  have hlogB_cont : ∀ n, Continuous (fun t ↦ Real.log ‖B₀.val (zPt n t)‖) := fun n ↦
    (continuous_norm.comp (B₀.val.continuous.comp (hzPt_cont n))).log fun t ↦
      norm_ne_zero_iff.mpr (hB₀_nz n t)
  have hloga_cont : ∀ n, Continuous (fun t ↦ Real.log ‖aH.val (zPt n t)‖) := fun n ↦
    (continuous_norm.comp (aH.val.continuous.comp (hzPt_cont n))).log fun t ↦
      norm_ne_zero_iff.mpr (ha_nz (zPt n t))
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦
    ((hlogB_cont n).neg.sub (continuous_const.mul (hloga_cont n))).add continuous_const
  have hgLim_int : Integrable gLim volume :=
    (ha_outer.2.2.2.1.const_mul (-2)).add (integrable_const (Real.log 2))
  have haH_avg : ∀ n, Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend aH.val z‖) 0 (r n) =
      Real.log ‖aH.val ⟨0, mem_ball_self zero_lt_one⟩‖ := fun n ↦ by
    have hcl : closedBall (0 : ℂ) |r n| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos (hr_mem n).1]; exact closedBall_subset_ball (hr_mem n).2
    have han := (isBoundedHolomorphicOn_bcfZeroExtend aH).1.analyticOnNhd isOpen_ball
    have havg := (han.mono hcl).circleAverage_log_norm_of_ne_zero fun z hz ↦ by
      rw [bcfZeroExtend_of_mem _ (hcl hz)]; exact ha_nz ⟨z, hcl hz⟩
    rwa [bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one)] at havg
  have hg_integral : ∀ n, ∫ t : UnitAddCircle, g n t ∂volume =
      -Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend B₀.val z‖) 0 (r n) -
        2 * Real.log ‖aH.val ⟨0, mem_ball_self zero_lt_one⟩‖ + Real.log 2 := fun n ↦ by
    have hi1 : Integrable (fun t ↦ Real.log ‖B₀.val (zPt n t)‖) volume :=
      (hlogB_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun t ↦ Real.log ‖aH.val (zPt n t)‖) volume :=
      (hloga_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1n : Integrable (fun t ↦ -Real.log ‖B₀.val (zPt n t)‖) volume := hi1.neg
    have hi2m : Integrable (fun t ↦ 2 * Real.log ‖aH.val (zPt n t)‖) volume := hi2.const_mul 2
    have hi_sub : Integrable (fun t ↦ -Real.log ‖B₀.val (zPt n t)‖ -
        2 * Real.log ‖aH.val (zPt n t)‖) volume := hi1n.sub hi2m
    dsimp only [g]
    rw [integral_add hi_sub (integrable_const _), integral_sub hi1n hi2m, integral_neg,
      integral_const_mul, integral_const]
    have havg_eq : ∀ k : HInftyBanachAlg (ball (0 : ℂ) 1),
        (∫ t : UnitAddCircle, Real.log ‖k.val (zPt n t)‖ ∂volume) =
          Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend k.val z‖) 0 (r n) := fun k ↦ by
      rw [← integral_unitAddCircle_eq_circleAverage]
      exact congrArg (∫ t : UnitAddCircle, · t ∂volume) <| funext fun t ↦
        congrArg (fun w : ℂ ↦ Real.log ‖w‖) (bcfZeroExtend_of_mem _ (zPt n t).property).symm
    rw [havg_eq B₀, havg_eq aH, haH_avg n]
    simp
  have hgLim_integral : ∫ t : UnitAddCircle, gLim t ∂volume =
      -2 * Real.log ‖aH.val ⟨0, mem_ball_self zero_lt_one⟩‖ + Real.log 2 := by
    dsimp only [gLim]
    rw [integral_add (ha_outer.2.2.2.1.const_mul (-2)) (integrable_const _),
      integral_const_mul, ← ha_outer.2.2.2.2, integral_const]
    simp
  have hr_lt_tend : Tendsto r atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend
      (Eventually.of_forall fun n ↦ (hr_mem n).2)
  have hg_int_tend : Tendsto (fun n : ℕ ↦ ∫ t : UnitAddCircle, g n t ∂volume) atTop
      (𝓝 (∫ t : UnitAddCircle, gLim t ∂volume)) := by
    have hB_tend := (tendsto_circleAverage_log_norm_of_isBlaschkeElement hB₀_bl).comp hr_lt_tend
    simp_rw [hg_integral]
    rw [hgLim_integral]
    simpa [Function.comp_def, neg_mul] using
      (hB_tend.neg.sub (tendsto_const_nhds (x :=
        2 * Real.log ‖aH.val ⟨0, mem_ball_self zero_lt_one⟩‖))).add
        (tendsto_const_nhds (x := Real.log 2))
  have hae_tend : ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun n : ℕ ↦ g n t - h n t) atTop (𝓝 (gLim t)) := by
    filter_upwards [ae_hasRadialBoundaryLimitAt_val dH, ae_hasRadialBoundaryLimitAt_val cH,
      ae_hasRadialBoundaryLimitAt_val B₀, ae_hasRadialBoundaryLimitAt_val aH,
      hae_d1, ae_norm_radialBoundaryValue_eq_one_of_isInnerElement hB₀_in,
      ha_outer.2.2.1] with t hd_lim hc_lim hB_lim ha_lim hd1 hB1 ha0
    have hnorm_tend : ∀ (k : HInftyBanachAlg (ball (0 : ℂ) 1)) {L : ℂ},
        HasRadialBoundaryLimitAt k t L → Tendsto (fun n ↦ ‖k.val (zPt n t)‖) atTop (𝓝 ‖L‖) :=
      fun _ _ hk ↦ (continuous_norm.continuousAt.tendsto.comp (hk.comp hr_lt_tend)).congr fun n ↦
        congrArg norm (bcfZeroExtend_of_mem _ (zPt n t).property)
    have hd_n : Tendsto (fun n ↦ ‖dH.val (zPt n t)‖) atTop (𝓝 1) := by
      simpa only [hd1] using hnorm_tend dH hd_lim
    have hc_n := hnorm_tend cH hc_lim
    have hB_n : Tendsto (fun n ↦ ‖B₀.val (zPt n t)‖) atTop (𝓝 1) := by
      simpa only [hB1] using hnorm_tend B₀ hB_lim
    have ha_n := hnorm_tend aH ha_lim
    have hmax_n : Tendsto (fun n ↦ max ‖dH.val (zPt n t)‖ ‖cH.val (zPt n t)‖) atTop (𝓝 1) := by
      have hc_le : ‖radialBoundaryValue cH t‖ ≤ 1 :=
        (norm_radialBoundaryValue_le_norm cH t).trans hc_norm
      simpa [max_eq_left hc_le] using hd_n.max hc_n
    have hh_n : Tendsto (fun n ↦ h n t) atTop (𝓝 0) := by
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hmax_n
      simpa [h, Function.comp_def, Real.log_one] using hlog.neg
    have hg_n : Tendsto (fun n ↦ g n t) atTop (𝓝 (gLim t)) := by
      have hlogB := (Real.continuousAt_log one_ne_zero).tendsto.comp hB_n
      have hloga := (Real.continuousAt_log (norm_ne_zero_iff.mpr ha0)).tendsto.comp ha_n
      simpa [g, gLim, Function.comp_def, Real.log_one, neg_mul] using
        (hlogB.neg.sub (tendsto_const_nhds.mul hloga)).add (tendsto_const_nhds (x := Real.log 2))
    simpa using hg_n.sub hh_n
  have hgLim_nn : 0 ≤ᵐ[volume] gLim := by
    filter_upwards [ha_outer.2.2.1] with t _
    change 0 ≤ -2 * Real.log ‖radialBoundaryValue aH t‖ + Real.log 2
    have ha1 : ‖radialBoundaryValue aH t‖ ≤ 1 :=
      (norm_radialBoundaryValue_le_norm aH t).trans ha_norm
    linarith [Real.log_nonpos (norm_nonneg _) ha1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hL_pos : 0 < ∫ t : UnitAddCircle, gLim t ∂volume := by
    rw [hgLim_integral]
    have ha0_le : ‖aH.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm aH.val _).trans ha_norm
    linarith [Real.log_nonpos (norm_nonneg _) ha0_le, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact fatou_tendsto_zero_of_dominating hh_nn hh_le_g hh_cont hg_cont hgLim_int hgLim_nn
    hL_pos hg_int_tend hae_tend

private lemma lintegral_neg_circleAverage_eq_of_mobius
    {bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {I : Circle → HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hc_norm : ‖cH‖ ≤ 1) (hd_norm : ‖dH‖ ≤ 1)
    (hb_lt : ∀ z : ball (0 : ℂ) 1, ‖bH.val z‖ < 1)
    (hI_eq : ∀ (lam : Circle) (z : ball (0 : ℂ) 1),
      (I lam).val z = (dH.val z * (lam : ℂ) + cH.val z) / (bH.val z * (lam : ℂ) + 1))
    (hI_inner : ∀ lam : Circle, IsInnerElement (I lam))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hmax_pos : ∀ t : UnitAddCircle,
      0 < max ‖dH.val (diskCirclePt hr0 hr1 t)‖ ‖cH.val (diskCirclePt hr0 hr1 t)‖) :
    Measurable (fun s : UnitAddCircle ↦ ENNReal.ofReal (-Real.circleAverage
      (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) 0 r)) ∧
    ∫⁻ s : UnitAddCircle, ENNReal.ofReal (-Real.circleAverage
      (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) 0 r) ∂volume =
      ENNReal.ofReal (∫ t : UnitAddCircle,
        -Real.log (max ‖dH.val (diskCirclePt hr0 hr1 t)‖
          ‖cH.val (diskCirclePt hr0 hr1 t)‖) ∂volume) := by
  let zPt : UnitAddCircle → ball (0 : ℂ) 1 := diskCirclePt hr0 hr1
  have hzPt_cont : Continuous zPt := continuous_diskCirclePt hr0 hr1
  let F : UnitAddCircle → UnitAddCircle → ℝ≥0∞ := fun s t ↦
    ENNReal.ofReal (-Real.log ‖(I (AddCircle.toCircle s)).val (zPt t)‖)
  have hF_meas : Measurable (uncurry F) := by
    have hc_lam : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
        (AddCircle.toCircle p.1 : ℂ)) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp continuous_fst)
    have hcont_num : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
        dH.val (zPt p.2) * (AddCircle.toCircle p.1 : ℂ) + cH.val (zPt p.2)) :=
      ((dH.val.continuous.comp (hzPt_cont.comp continuous_snd)).mul hc_lam).add
        (cH.val.continuous.comp (hzPt_cont.comp continuous_snd))
    have hcont_den : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
        bH.val (zPt p.2) * (AddCircle.toCircle p.1 : ℂ) + 1) :=
      ((bH.val.continuous.comp (hzPt_cont.comp continuous_snd)).mul hc_lam).add continuous_const
    have hcont_I : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
        (I (AddCircle.toCircle p.1)).val (zPt p.2)) := by
      have heq : (fun p : UnitAddCircle × UnitAddCircle ↦
          (I (AddCircle.toCircle p.1)).val (zPt p.2)) =
          fun p ↦ (dH.val (zPt p.2) * (AddCircle.toCircle p.1 : ℂ) + cH.val (zPt p.2)) /
            (bH.val (zPt p.2) * (AddCircle.toCircle p.1 : ℂ) + 1) :=
        funext fun p ↦ hI_eq (AddCircle.toCircle p.1) (zPt p.2)
      rw [heq]
      exact hcont_num.div hcont_den fun p ↦
        mul_circle_add_one_ne_zero (hb_lt (zPt p.2)) (AddCircle.toCircle p.1)
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (continuous_norm.comp hcont_I).measurable).neg
  let ψ : UnitAddCircle → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (-Real.circleAverage
      (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) 0 r)
  have hψ_eq : ∀ s, ψ s = ∫⁻ t : UnitAddCircle, F s t ∂volume := fun s ↦ by
    dsimp only [ψ, F]
    have hφ_in := hI_inner (AddCircle.toCircle s)
    have hint : Integrable (fun t : UnitAddCircle ↦
        -Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val
          ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖) volume :=
      (integrable_log_norm_comp_toCircle (I (AddCircle.toCircle s)) hr0 hr1).neg
    have hnn : 0 ≤ᵐ[volume] fun t : UnitAddCircle ↦
        -Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val
          ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ :=
      Eventually.of_forall fun t ↦ by
        change 0 ≤ -Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val
          ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖
        have hle : ‖bcfZeroExtend (I (AddCircle.toCircle s)).val
            ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ≤ 1 :=
          (norm_bcfZeroExtend_le_norm _ _).trans hφ_in.norm_le_one
        linarith [Real.log_nonpos (norm_nonneg _) hle]
    have havg : -Real.circleAverage
        (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) 0 r =
        ∫ t : UnitAddCircle, -Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val
          ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂volume := by
      rw [integral_neg, integral_unitAddCircle_eq_circleAverage
        (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) r]
    rw [havg, ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1; funext t
    exact congrArg (fun w : ℂ ↦ ENNReal.ofReal (-Real.log ‖w‖))
      (bcfZeroExtend_of_mem _ (zPt t).property)
  refine ⟨?_, ?_⟩
  · have heq : ψ = fun s ↦ ∫⁻ t : UnitAddCircle, uncurry F (s, t) ∂volume := funext hψ_eq
    rw [show (fun s : UnitAddCircle ↦ ENNReal.ofReal (-Real.circleAverage
      (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) 0 r)) = ψ from rfl, heq]
    exact hF_meas.lintegral_prod_right'
  · simp_rw [show ∀ s, ENNReal.ofReal (-Real.circleAverage
      (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) 0 r) =
      ∫⁻ t : UnitAddCircle, F s t ∂volume from hψ_eq]
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hinner : ∀ t : UnitAddCircle,
        ∫⁻ s : UnitAddCircle, F s t ∂volume =
          ENNReal.ofReal (-Real.log (max ‖dH.val (zPt t)‖ ‖cH.val (zPt t)‖)) := fun t ↦ by
      have hdc : dH.val (zPt t) ≠ 0 ∨ cH.val (zPt t) ≠ 0 := by
        by_contra h0
        push Not at h0
        have hp := hmax_pos t
        rw [h0.1, h0.2, norm_zero, max_self] at hp
        exact lt_irrefl 0 hp
      obtain ⟨hint0, heq⟩ := integral_log_norm_mobius_toCircle (hb_lt (zPt t)) hdc
      have hint : Integrable (fun s : UnitAddCircle ↦
          -Real.log ‖(dH.val (zPt t) * (AddCircle.toCircle s : ℂ) + cH.val (zPt t)) /
            (bH.val (zPt t) * (AddCircle.toCircle s : ℂ) + 1)‖) volume := hint0.neg
      have hnn : 0 ≤ᵐ[volume] fun s : UnitAddCircle ↦
          -Real.log ‖(dH.val (zPt t) * (AddCircle.toCircle s : ℂ) + cH.val (zPt t)) /
            (bH.val (zPt t) * (AddCircle.toCircle s : ℂ) + 1)‖ :=
        Eventually.of_forall fun s ↦ by
          change 0 ≤ -Real.log ‖(dH.val (zPt t) * (AddCircle.toCircle s : ℂ) + cH.val (zPt t)) /
            (bH.val (zPt t) * (AddCircle.toCircle s : ℂ) + 1)‖
          have hval := (hI_eq (AddCircle.toCircle s) (zPt t)).symm
          rw [hval]
          have hle : ‖(I (AddCircle.toCircle s)).val (zPt t)‖ ≤ 1 :=
            (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
              (hI_inner (AddCircle.toCircle s)).norm_le_one
          linarith [Real.log_nonpos (norm_nonneg _) hle]
      rw [← heq, ← integral_neg, ofReal_integral_eq_lintegral_ofReal hint hnn]
      congr 1; funext s
      exact congrArg (fun w : ℂ ↦ ENNReal.ofReal (-Real.log ‖w‖))
        (hI_eq (AddCircle.toCircle s) (zPt t))
    simp_rw [hinner]
    have hcont : Continuous (fun t : UnitAddCircle ↦
        -Real.log (max ‖dH.val (zPt t)‖ ‖cH.val (zPt t)‖)) :=
      (((continuous_norm.comp (dH.val.continuous.comp hzPt_cont)).max
        (continuous_norm.comp (cH.val.continuous.comp hzPt_cont))).log
          fun t ↦ (hmax_pos t).ne').neg
    have hnn : 0 ≤ᵐ[volume] fun t : UnitAddCircle ↦
        -Real.log (max ‖dH.val (zPt t)‖ ‖cH.val (zPt t)‖) :=
      Eventually.of_forall fun t ↦ by
        change 0 ≤ -Real.log (max ‖dH.val (zPt t)‖ ‖cH.val (zPt t)‖)
        have hle1 : max ‖dH.val (zPt t)‖ ‖cH.val (zPt t)‖ ≤ 1 := max_le
          ((BoundedContinuousFunction.norm_coe_le_norm dH.val _).trans hd_norm)
          ((BoundedContinuousFunction.norm_coe_le_norm cH.val _).trans hc_norm)
        linarith [Real.log_nonpos (hmax_pos t).le hle1]
    exact (ofReal_integral_eq_lintegral_ofReal
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hnn).symm

/-- **Nicolau's Blaschke extraction from a Schur–Nevanlinna family**: given a Blaschke sequence
`a` with Blaschke product $B_0$, a Schur–Nevanlinna family of inner elements
$I_\lambda(z) = (d(z)\lambda + c(z)) / (b(z)\lambda + 1)$ ($\lambda \in \mathbb{T}$) satisfying
$\|a\|, \|b\|, \|c\|, \|d\| \le 1$, $a(z) \ne 0$, $\|b(z)\| < 1$, the determinant identity
$d - c b = u B_0 a^2$, and surjectivity onto the $B_0$-coset of $G$ containing $c$, there exists
$\lambda \in \mathbb{T}$ such that $I_\lambda$ is a Blaschke element. -/
theorem exists_blaschke_of_schurNevanlinna_family
    {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {I : Circle → HInftyBanachAlg (ball (0 : ℂ) 1)}
    (ha_norm : ‖aH‖ ≤ 1) (hb_norm : ‖bH‖ ≤ 1) (hc_norm : ‖cH‖ ≤ 1) (hd_norm : ‖dH‖ ≤ 1)
    (ha_nz : ∀ z : ball (0 : ℂ) 1, aH.val z ≠ 0)
    (hb_lt : ∀ z : ball (0 : ℂ) 1, ‖bH.val z‖ < 1)
    (hdet : ∃ u : Circle, ∀ z : ball (0 : ℂ) 1,
      dH.val z - cH.val z * bH.val z = (u : ℂ) * (blaschkeSeqHInfty 1 ha).val z * (aH.val z) ^ 2)
    (hI_eq : ∀ (lam : Circle) (z : ball (0 : ℂ) 1),
      (I lam).val z = (dH.val z * (lam : ℂ) + cH.val z) / (bH.val z * (lam : ℂ) + 1))
    (hI_inner : ∀ lam : Circle, IsInnerElement (I lam))
    (hK_surj : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ‖f‖ ≤ 1 →
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), f - G = blaschkeSeqHInfty 1 ha * h) →
      ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
        ∀ z : ball (0 : ℂ) 1,
          f.val z * (bH.val z * ω.val z + 1) = dH.val z * ω.val z + cH.val z)
    (hc_mem : ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), cH - G = blaschkeSeqHInfty 1 ha * h) :
    ∃ lam : Circle, IsBlaschkeElement (I lam) := by
  have hae_bdry := ae_boundary_identities ha hc_norm ha_nz hb_lt hdet hI_eq hI_inner
  have ha_outer : IsOuterElement aH :=
    isOuterElement_aH ha hb_norm ha_nz hb_lt hdet hK_surj hc_mem (hae_bdry.mono fun _ h ↦ h.2)
  have hr_ex : ∀ n : ℕ, ∃ r ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1,
      r ∉ Set.range (fun k : ℕ ↦ ‖a k‖) := fun n ↦
    exists_mem_Ioo_notMem_countable
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
      (Set.countable_range _)
  choose r hr_Ioo hr_notMem using hr_ex
  have hr_mem : ∀ n : ℕ, r n ∈ Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [(hr_Ioo n).1], (hr_Ioo n).2⟩
  have hr_avoid : ∀ n k, r n ≠ ‖a k‖ := fun n k h ↦ hr_notMem n ⟨k, h.symm⟩
  have hr_tend : Tendsto r atTop (𝓝 (1 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_one_sub_inv_add_two tendsto_const_nhds
      (fun n ↦ (hr_Ioo n).1.le) (fun n ↦ (hr_Ioo n).2.le)
  have hh_tend := tendsto_integral_neg_log_max_zero ha ha_norm hb_norm hc_norm hd_norm ha_nz
    ha_outer hdet (hae_bdry.mono fun _ h ↦ h.1) hr_mem hr_tend hr_avoid
  have htonelli := fun n : ℕ ↦ lintegral_neg_circleAverage_eq_of_mobius hc_norm hd_norm hb_lt
    hI_eq hI_inner (hr_mem n).1 (hr_mem n).2 fun t ↦ max_norm_pos_of_det ha ha_nz hdet
      (blaschkeSeq_ne_zero_diskCirclePt ha (hr_mem n).1 (hr_mem n).2 (hr_avoid n) t)
  let ψ : ℕ → UnitAddCircle → ℝ≥0∞ := fun n s ↦
    ENNReal.ofReal (-Real.circleAverage
      (fun z ↦ Real.log ‖bcfZeroExtend (I (AddCircle.toCircle s)).val z‖) 0 (r n))
  have hψ_meas : ∀ n : ℕ, Measurable (ψ n) := fun n ↦ (htonelli n).1
  have hliminf_zero : ∫⁻ s : UnitAddCircle, Filter.liminf (fun n ↦ ψ n s) atTop ∂volume = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ s : UnitAddCircle, Filter.liminf (fun n ↦ ψ n s) atTop ∂volume
        ≤ Filter.liminf (fun n ↦ ∫⁻ s : UnitAddCircle, ψ n s ∂volume) atTop :=
          lintegral_liminf_le hψ_meas
      _ = Filter.liminf (fun n ↦ ENNReal.ofReal (∫ t : UnitAddCircle,
            -Real.log (max ‖dH.val (diskCirclePt (hr_mem n).1 (hr_mem n).2 t)‖
              ‖cH.val (diskCirclePt (hr_mem n).1 (hr_mem n).2 t)‖) ∂volume)) atTop := by
          simp_rw [show ∀ n, ∫⁻ s : UnitAddCircle, ψ n s ∂volume = _ from fun n ↦ (htonelli n).2]
      _ = 0 := by
          have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh_tend
          simpa [Function.comp_def] using ht.liminf_eq
  have hae_lim0 : (fun s : UnitAddCircle ↦ Filter.liminf (fun n ↦ ψ n s) atTop) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff (Measurable.liminf hψ_meas)).mp hliminf_zero
  obtain ⟨s, hs⟩ := hae_lim0.exists
  exact ⟨AddCircle.toCircle s,
    isBlaschkeElement_of_isInnerElement_of_liminf_eq_zero (hI_inner (AddCircle.toCircle s))
      hr_mem hr_tend hs⟩

end MainExtraction

end PaperLib.Complex
