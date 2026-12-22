/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Complex.Pompeiu.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Cauchy Transform Bounds and the Bers--Vekua Similarity Principle

This module establishes quantitative bounds, $1/2$-Hölder continuity, conjugation symmetry, and
uniform $L^1$ approximation for the planar Cauchy transform `TauCeti.cauchyTransform` of a bounded
compactly supported measurable density, and derives the Bers--Vekua similarity principle for weak
solutions of the generalized Cauchy--Riemann (Vekua) equation $\partial_{\bar{z}} H = q H$,
together with a Schwarz-reflection criterion across the real axis.

## Main results

* `PaperLib.PDE.cauchyTransform_norm_le_of_bounded`: integrability of $z \mapsto (w - z)^{-1} q(z)$
  and the uniform bound $|(T q)(w)| \le 3 R M$ for measurable $q$ supported in
  $\overline{B}(0, R)$ with $|q| \le M$.
* `PaperLib.PDE.cauchyTransform_holder_half_of_bounded`: $1/2$-Hölder continuity
  $|(T q)(w_1) - (T q)(w_2)| \le 18 M \sqrt{R} |w_1 - w_2|^{1/2}$ for $|w_1 - w_2| \le R$.
* `PaperLib.PDE.cauchyTransform_conj`: conjugation equivariance
  $(T q)(\bar{w}) = \overline{(T q)(w)}$ for conjugation-symmetric $q$.
* `PaperLib.PDE.cauchyTransform_tendsto_uniform_of_l1`: uniform convergence $T q_n \to T q$ from
  $L^1$ convergence $q_n \to q$ under a uniform support and $L^\infty$ bound.
* `PaperLib.PDE.bersVekua_holomorphic_of_weakConjWirtingerDeriv`: the Bers--Vekua similarity
  principle showing that $z \mapsto \exp(-(T q)(z)) H(z)$ is holomorphic on $\Omega$ whenever $H$
  is continuous on $\Omega$ and solves the weak Vekua equation $\partial_{\bar{z}} H = q H$.
* `PaperLib.PDE.weakVekua_of_conjSymmetric_contDiffOn_halfPlane`: Schwarz reflection criterion
  yielding the weak Vekua equation across the real axis from $C^1$ regularity on the closed upper
  half-plane and conjugation symmetry.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Pergamon Press / Addison--Wesley, 1962,
  Chapter I, §§ 6--8 and Chapter III, § 4 (Theorem 3.2).
* L. Bers, *Theory of Pseudo-Analytic Functions*, New York University, 1953.
* Jules Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided
  Reflections*, arXiv:2604.27951 (2026) (CC BY 4.0).
-/

open scoped Topology
open MeasureTheory Metric Filter Set

namespace PaperLib.PDE

public section

/-! ### Private measure-theoretic and polar-coordinate helpers -/

private lemma complex_norm_eq_sqrt_sq_add_sq (z : ℂ) :
    ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by rw [Complex.norm_def, Complex.normSq_apply]; ring_nf

private lemma lintegral_ofReal_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ} (hc : 0 ≤ c) {f : α → ℝ} (hf : Measurable f) :
    ∫⁻ z, ENNReal.ofReal (c * f z) ∂μ = ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul (ENNReal.ofReal c) (ENNReal.measurable_ofReal.comp hf)

private lemma lintegral_enorm_eq_ofReal_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} : ∫⁻ z, ‖f z‖ₑ ∂μ = ∫⁻ z, ENNReal.ofReal ‖f z‖ ∂μ := by
  congr 1; ext z; exact (ofReal_norm (f z)).symm

private lemma norm_integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {C : ℝ} (hC : 0 ≤ C) (hmeas : AEStronglyMeasurable f μ)
    (hlint : ∫⁻ z, ENNReal.ofReal ‖f z‖ ∂μ ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ ‖∫ z, f z ∂μ‖ ≤ C := by
  have hint : Integrable f μ := ⟨hmeas, by
    rw [HasFiniteIntegral, lintegral_enorm_eq_ofReal_norm]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (norm_integral_le_integral_norm f).trans ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_norm_eq_lintegral_eNorm hint, lintegral_enorm_eq_ofReal_norm]
  exact hlint

private lemma volume_closedBall_complex (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall a R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
    show (NNReal.pi : ℝ) = Real.pi from rfl, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (sq_nonneg R)]
  congr 1; ring

private lemma lintegral_ball_inv_rpow_norm_sub (w : ℂ) {ρ α : ℝ} (hρ : 0 < ρ) (hα : α < 2) :
    ∫⁻ z in ball w ρ, ENNReal.ofReal (‖w - z‖ ^ (-α)) ∂volume =
      ENNReal.ofReal (2 * Real.pi * ρ ^ (2 - α) / (2 - α)) := by
  have h1 : ∫⁻ z in ball w ρ, ENNReal.ofReal (‖w - z‖ ^ (-α)) ∂volume =
      ∫⁻ z : ℂ, (ball (0 : ℂ) ρ).indicator
        (fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ (-α))) (z - w) ∂volume := by
    rw [← lintegral_indicator measurableSet_ball]; congr 1; ext z
    by_cases hz : z ∈ ball w ρ <;>
      simp [hz, show z - w ∈ ball (0 : ℂ) ρ ↔ z ∈ ball w ρ by simp [mem_ball, dist_eq_norm],
        norm_sub_rev]
  have hmeas_ind : Measurable (fun u : ℂ ↦ (ball (0 : ℂ) ρ).indicator
      (fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-α))) u) :=
    (ENNReal.measurable_ofReal.comp
      (continuous_norm.measurable.pow_const (-α))).indicator measurableSet_ball
  rw [h1, (measurePreserving_sub_right (volume : Measure ℂ) w).lintegral_comp hmeas_ind]
  let g : ℝ × ℝ → ENNReal := fun p ↦
    if Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < ρ then
      ENNReal.ofReal ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-α)) else 0
  have hg_meas : Measurable g := by
    have hnorm : Measurable (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).sqrt
    exact Measurable.ite (measurableSet_lt hnorm measurable_const)
      (ENNReal.measurable_ofReal.comp (hnorm.pow_const (-α))) measurable_const
  rw [show (fun u : ℂ ↦ (ball (0 : ℂ) ρ).indicator
        (fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-α))) u) =
      fun u : ℂ ↦ g (Complex.measurableEquivRealProd u) by
        ext u; simp only [g, Complex.measurableEquivRealProd_apply, indicator, mem_ball,
          dist_zero_right, complex_norm_eq_sqrt_sq_add_sq],
    Complex.volume_preserving_equiv_real_prod.lintegral_comp hg_meas,
    ← lintegral_comp_polarCoord_symm g]
  have hpolar_eq :
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • g (polarCoord.symm p) ∂volume =
        ∫⁻ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (p.1 ^ (1 - α)) ∂volume := by
    rw [polarCoord_target, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, θ⟩
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
    · by_cases hr0 : 0 < r
      · have hsqrt : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
          rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
            nlinarith [Real.cos_sq_add_sin_sq θ], Real.sqrt_sq hr0.le]
        by_cases hrρ : r < ρ
        · have hm1 : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
          have hm2 : (r, θ) ∈ Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hrρ⟩, hθ⟩
          simp only [indicator_of_mem hm1, indicator_of_mem hm2, polarCoord_symm_apply, g,
            hsqrt, hrρ, ↓reduceIte, smul_eq_mul]
          rw [← ENNReal.ofReal_mul hr0.le]
          congr 1
          rw [show r * r ^ (-α) = r ^ (1 : ℝ) * r ^ (-α) by rw [Real.rpow_one],
            ← Real.rpow_add hr0, sub_eq_add_neg]
        · have hm1 : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
          have hm2 : (r, θ) ∉ Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hrρ h.1.2
          simp [indicator_of_mem hm1, hm2, polarCoord_symm_apply, g, hsqrt, hrρ]
      · simp [indicator_of_notMem, hr0]
    · simp [indicator_of_notMem, hθ]
  rw [hpolar_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (1 - α))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (1 - α))
    rw [lintegral_mul_const _ hm, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    have hpow_gt : (-1 : ℝ) < 1 - α := by linarith
    have hint_rpow : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo 0 ρ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hpow_gt)
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) ρ)] fun r : ℝ ↦ r ^ (1 - α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact Real.rpow_nonneg hr.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow hnonneg]
    have hint_val : ∫ r in Ioo (0 : ℝ) ρ, r ^ (1 - α) = ρ ^ (2 - α) / (2 - α) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le,
        integral_rpow (Or.inl hpow_gt), show 1 - α + 1 = 2 - α by ring,
        Real.zero_rpow (by linarith : (2 - α) ≠ 0), sub_zero]
    rw [hint_val, ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hρ.le _) (by linarith))]
    congr 1; ring
  · exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (1 - α))).aemeasurable

private lemma lintegral_ball_inv_norm_sub (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ z in ball w ρ, ENNReal.ofReal (‖w - z‖⁻¹) ∂volume =
      ENNReal.ofReal (2 * Real.pi * ρ) := by
  have h := lintegral_ball_inv_rpow_norm_sub w hρ (α := 1) (by norm_num)
  rw [show (fun z : ℂ ↦ ENNReal.ofReal (‖w - z‖⁻¹)) =
      fun z : ℂ ↦ ENNReal.ofReal (‖w - z‖ ^ (-(1 : ℝ))) by ext z; rw [Real.rpow_neg_one], h]
  congr 1; norm_num

private lemma lintegral_closedBall_inv_rpow_le (w : ℂ) {R α : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α)
    (hα2 : α < 2) :
    ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖w - z‖ ^ (-α)) ∂volume ≤
      ENNReal.ofReal ((2 / (2 - α) + 1) * Real.pi * R ^ (2 - α)) := by
  have hsub : closedBall (0 : ℂ) R ⊆
      (closedBall (0 : ℂ) R ∩ ball w R) ∪ (closedBall (0 : ℂ) R \ ball w R) := fun z hz ↦ by
    by_cases hzw : z ∈ ball w R
    · exact Or.inl ⟨hz, hzw⟩
    · exact Or.inr ⟨hz, hzw⟩
  have hpart1 :
      ∫⁻ z in closedBall (0 : ℂ) R ∩ ball w R, ENNReal.ofReal (‖w - z‖ ^ (-α)) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * R ^ (2 - α) / (2 - α)) :=
    (lintegral_mono_set inter_subset_right).trans (lintegral_ball_inv_rpow_norm_sub w hR hα2).le
  have hpart2 :
      ∫⁻ z in closedBall (0 : ℂ) R \ ball w R, ENNReal.ofReal (‖w - z‖ ^ (-α)) ∂volume ≤
        ENNReal.ofReal (Real.pi * R ^ (2 - α)) := by
    calc
      ∫⁻ z in closedBall (0 : ℂ) R \ ball w R, ENNReal.ofReal (‖w - z‖ ^ (-α)) ∂volume
        ≤ ∫⁻ _ in closedBall (0 : ℂ) R \ ball w R, ENNReal.ofReal (R ^ (-α)) ∂volume := by
          refine setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_ball)
            fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
          have hge : R ≤ ‖w - z‖ := by
            have hnot : ¬ dist z w < R := hz.2
            rwa [not_lt, dist_eq_norm, norm_sub_rev] at hnot
          exact Real.rpow_le_rpow_of_nonpos hR hge (neg_nonpos.mpr hα0)
      _ ≤ ∫⁻ _ in closedBall (0 : ℂ) R, ENNReal.ofReal (R ^ (-α)) ∂volume :=
          lintegral_mono_set sdiff_subset
      _ = ENNReal.ofReal (Real.pi * R ^ (2 - α)) := by
          rw [setLIntegral_const, volume_closedBall_complex 0 hR.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
          congr 1
          rw [show R ^ 2 = R ^ (2 : ℝ) by norm_cast]
          calc
            R ^ (-α) * (Real.pi * R ^ (2 : ℝ))
              = Real.pi * (R ^ (-α) * R ^ (2 : ℝ)) := by ring
            _ = Real.pi * R ^ (-α + 2) := by rw [← Real.rpow_add hR]
            _ = Real.pi * R ^ (2 - α) := by ring_nf
  calc
    ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖w - z‖ ^ (-α)) ∂volume
      ≤ ENNReal.ofReal (2 * Real.pi * R ^ (2 - α) / (2 - α)) +
          ENNReal.ofReal (Real.pi * R ^ (2 - α)) :=
        ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans
          (add_le_add hpart1 hpart2)
    _ = ENNReal.ofReal ((2 / (2 - α) + 1) * Real.pi * R ^ (2 - α)) := by
        rw [← ENNReal.ofReal_add (div_nonneg (by positivity) (by linarith)) (by positivity)]
        congr 1; ring

private lemma norm_inv_sub_inv_le_of_ge_two_mul {w₁ w₂ z : ℂ} (hδ : 0 < ‖w₁ - w₂‖)
    (hz1 : 2 * ‖w₁ - w₂‖ ≤ ‖w₁ - z‖) :
    ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ≤
      Real.sqrt 2 * ‖w₁ - w₂‖ ^ ((1 : ℝ) / 2) * ‖w₁ - z‖ ^ (-(3 : ℝ) / 2) := by
  set δ : ℝ := ‖w₁ - w₂‖
  have hz1_pos : 0 < ‖w₁ - z‖ := by linarith
  have hz2 : ‖w₁ - z‖ / 2 ≤ ‖w₂ - z‖ := by
    have htri := norm_sub_norm_le (w₁ - z) (w₁ - w₂)
    rw [show (w₁ - z) - (w₁ - w₂) = w₂ - z by ring] at htri
    linarith
  have hz2_pos : 0 < ‖w₂ - z‖ := by linarith
  have halg : (w₁ - z)⁻¹ - (w₂ - z)⁻¹ = -(w₁ - w₂) / ((w₁ - z) * (w₂ - z)) := by
    field_simp [norm_ne_zero_iff.mp hz1_pos.ne', norm_ne_zero_iff.mp hz2_pos.ne']
    ring
  rw [halg, norm_div, norm_neg, norm_mul]
  have hstep1 : δ / (‖w₁ - z‖ * ‖w₂ - z‖) ≤ 2 * δ / (‖w₁ - z‖ * ‖w₁ - z‖) :=
    (div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul_of_nonneg_left hz2 hz1_pos.le)).trans_eq (by field_simp [hz1_pos.ne'])
  have hmul_rpow :
      ‖w₁ - z‖ * ‖w₁ - z‖ = ‖w₁ - z‖ ^ ((1 : ℝ) / 2) * ‖w₁ - z‖ ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hz1_pos]; norm_num; rw [sq]
  calc
    δ / (‖w₁ - z‖ * ‖w₂ - z‖)
      ≤ 2 * δ / (‖w₁ - z‖ ^ ((1 : ℝ) / 2) * ‖w₁ - z‖ ^ ((3 : ℝ) / 2)) := by
        rw [← hmul_rpow]; exact hstep1
    _ ≤ 2 * δ / ((2 * δ) ^ ((1 : ℝ) / 2) * ‖w₁ - z‖ ^ ((3 : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hz1 (by norm_num))
            (Real.rpow_nonneg hz1_pos.le _))
    _ = Real.sqrt 2 * δ ^ ((1 : ℝ) / 2) * ‖w₁ - z‖ ^ (-(3 : ℝ) / 2) := by
        have h2δ : 2 * δ / (2 * δ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 * δ ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_rpow (by norm_num) hδ.le, ← Real.sqrt_eq_rpow]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hsqδ : δ ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2) = δ := by
            rw [← Real.rpow_add hδ]; norm_num
          have hne_s2 : Real.sqrt 2 ≠ 0 := by positivity
          have hne_sδ : δ ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
          field_simp [hne_s2, hne_sδ]
          nlinarith [hsq2, hsqδ]
        have hneg : ‖w₁ - z‖ ^ (-(3 : ℝ) / 2) = (‖w₁ - z‖ ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hz1_pos.le]
        rw [hneg, div_mul_eq_div_div, h2δ, div_eq_mul_inv]

private lemma continuous_integrable_of_continuousOn_of_supp {Ω : TopologicalSpace.Opens ℂ}
    {K : Set ℂ} (hK_cpt : IsCompact K) (hK_sub : K ⊆ (Ω : Set ℂ))
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g Ω) (hg_zero : ∀ z ∉ K, g z = 0) :
    Continuous g ∧ Integrable g volume := by
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ (Ω : Set ℂ)
    · exact hg_cont.continuousAt (Ω.isOpen.mem_nhds hz)
    · have hzK : z ∈ Kᶜ := fun h ↦ hz (hK_sub h)
      have hzero : g =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hzK] with u hu
        exact hg_zero u hu
      exact continuousAt_const.congr hzero.symm
  have hcpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hK_cpt fun z hz ↦ by
      by_contra hnot; exact hz (hg_zero z hnot)
  exact ⟨hcont, hcont.integrable_of_hasCompactSupport hcpt⟩

private lemma exists_norm_bound_on_compact {K : Set ℂ} (hK : IsCompact K)
    {g : ℂ → ℂ} (hg : ContinuousOn g K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖g z‖ ≤ C := by
  by_cases hne : K.Nonempty
  · obtain ⟨z0, _, hz0⟩ := hK.exists_isMaxOn hne hg.norm
    exact ⟨‖g z0‖, norm_nonneg _, fun z hz ↦ hz0 hz⟩
  · exact ⟨0, le_rfl, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩

private lemma norm_exp_neg_le {B : ℝ} {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖Complex.exp (-z)‖ ≤ Real.exp B := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_exp.mpr ((neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz))

private lemma lintegral_ofReal_norm_eq_setLIntegral {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℂ} (hf : ∀ z ∉ s, f z = 0) :
    ∫⁻ z, ENNReal.ofReal ‖f z‖ ∂volume = ∫⁻ z in s, ENNReal.ofReal ‖f z‖ ∂volume := by
  rw [← lintegral_indicator hs]; congr 1; ext z
  by_cases hz : z ∈ s
  · simp [hz]
  · simp [hz, hf z hz]

private lemma integrable_of_bounded_support {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {q : ℂ → ℂ} (hq_meas : Measurable q)
    (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ M) :
    Integrable q volume := by
  refine (norm_integral_le_of_lintegral_le (C := M * (Real.pi * R ^ 2))
    (by positivity) hq_meas.aestronglyMeasurable ?_).1
  calc
    ∫⁻ z, ENNReal.ofReal ‖q z‖ ∂volume
      = ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal ‖q z‖ ∂volume :=
        lintegral_ofReal_norm_eq_setLIntegral measurableSet_closedBall fun z hz ↦ by
          by_contra hne; exact hz (hq_supp hne)
    _ ≤ ∫⁻ _ in closedBall (0 : ℂ) R, ENNReal.ofReal M ∂volume :=
        setLIntegral_mono' measurableSet_closedBall fun z _ ↦ ENNReal.ofReal_le_ofReal (hq_bd z)
    _ = ENNReal.ofReal (M * (Real.pi * R ^ 2)) := by
        rw [setLIntegral_const, volume_closedBall_complex 0 hR.le, ← ENNReal.ofReal_mul hM]

/-! ### Elementary bounds, Hölder continuity, symmetry, and uniform $L^1$ approximation -/

/-- If `q : ℂ → ℂ` is measurable, supported in `closedBall 0 R`, and bounded by `M`, then
`z ↦ (w - z)⁻¹ * q z` is integrable and `‖TauCeti.cauchyTransform q w‖ ≤ 3 * R * M`. -/
theorem cauchyTransform_norm_le_of_bounded {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {q : ℂ → ℂ} (hq_meas : Measurable q)
    (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ M) (w : ℂ) :
    Integrable (fun z : ℂ ↦ (w - z)⁻¹ * q z) volume ∧
      ‖TauCeti.cauchyTransform q w‖ ≤ 3 * R * M := by
  have hmeas : Measurable (fun z : ℂ ↦ (w - z)⁻¹ * q z) :=
    ((measurable_const.sub measurable_id).inv).mul hq_meas
  have hlint_kernel :
      ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖w - z‖⁻¹) ∂volume ≤
        ENNReal.ofReal (3 * Real.pi * R) := by
    have h := lintegral_closedBall_inv_rpow_le w hR (α := 1) (by norm_num) (by norm_num)
    rw [show (fun z : ℂ ↦ ENNReal.ofReal (‖w - z‖⁻¹)) =
        fun z : ℂ ↦ ENNReal.ofReal (‖w - z‖ ^ (-(1 : ℝ))) by ext z; rw [Real.rpow_neg_one]]
    exact h.trans_eq (by congr 1; norm_num)
  have hlint :
      ∫⁻ z, ENNReal.ofReal ‖(w - z)⁻¹ * q z‖ ∂volume ≤ ENNReal.ofReal (3 * Real.pi * R * M) := by
    calc
      ∫⁻ z, ENNReal.ofReal ‖(w - z)⁻¹ * q z‖ ∂volume
        = ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal ‖(w - z)⁻¹ * q z‖ ∂volume :=
          lintegral_ofReal_norm_eq_setLIntegral measurableSet_closedBall fun z hz ↦ by
            have hqz : q z = 0 := by by_contra hne; exact hz (hq_supp hne)
            simp [hqz]
      _ ≤ ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (M * ‖w - z‖⁻¹) ∂volume := by
          refine setLIntegral_mono' measurableSet_closedBall fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (hq_bd z) (inv_nonneg.mpr (norm_nonneg _))
      _ = ENNReal.ofReal M *
            ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖w - z‖⁻¹) ∂volume :=
          lintegral_ofReal_const_mul hM ((continuous_const.sub continuous_id).norm.measurable.inv)
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (3 * Real.pi * R) := by gcongr
      _ = ENNReal.ofReal (3 * Real.pi * R * M) := by rw [← ENNReal.ofReal_mul hM]; congr 1; ring
  obtain ⟨hint, hbd⟩ :=
    norm_integral_le_of_lintegral_le (by positivity) hmeas.aestronglyMeasurable hlint
  refine ⟨hint, ?_⟩
  rw [TauCeti.cauchyTransform_apply]
  simp only [smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc
    Real.pi⁻¹ * ‖∫ z : ℂ, (w - z)⁻¹ * q z‖ ≤ Real.pi⁻¹ * (3 * Real.pi * R * M) := by gcongr
    _ = 3 * R * M := by field_simp [Real.pi_pos.ne']

/-- The planar Cauchy transform of a bounded compactly supported measurable density is
$1/2$-Hölder continuous on pairs at distance at most `R`. -/
theorem cauchyTransform_holder_half_of_bounded {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {q : ℂ → ℂ} (hq_meas : Measurable q)
    (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ M) {w₁ w₂ : ℂ} (hw : ‖w₁ - w₂‖ ≤ R) :
    ‖TauCeti.cauchyTransform q w₁ - TauCeti.cauchyTransform q w₂‖ ≤
      18 * M * Real.sqrt R * ‖w₁ - w₂‖ ^ ((1 : ℝ) / 2) := by
  set δ : ℝ := ‖w₁ - w₂‖
  by_cases hδ0 : δ = 0
  · have heq : w₁ = w₂ := sub_eq_zero.mp (norm_eq_zero.mp hδ0)
    subst heq; simp only [sub_self, norm_zero]; positivity
  have hδ : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hδ0)
  have hint1 := (cauchyTransform_norm_le_of_bounded hR hM hq_meas hq_supp hq_bd w₁).1
  have hint2 := (cauchyTransform_norm_le_of_bounded hR hM hq_meas hq_supp hq_bd w₂).1
  have hdiff_eq :
      TauCeti.cauchyTransform q w₁ - TauCeti.cauchyTransform q w₂ =
        (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * q z := by
    rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
    simp only [smul_eq_mul, ← mul_sub]
    congr 1; rw [← integral_sub hint1 hint2]; congr 1; ext z; ring
  rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  let S₁ : Set ℂ := closedBall (0 : ℂ) R ∩ ball w₁ (2 * δ)
  let S₂ : Set ℂ := closedBall (0 : ℂ) R \ ball w₁ (2 * δ)
  have hS1_lint :
      ∫⁻ z in S₁, ENNReal.ofReal ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ∂volume ≤
        ENNReal.ofReal (10 * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by
    have hS1_sub2 : S₁ ⊆ ball w₂ (3 * δ) := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm]
      have hz1 : ‖z - w₁‖ < 2 * δ := by simpa [mem_ball, dist_eq_norm] using hz.2
      calc
        ‖z - w₂‖ = ‖(z - w₁) + (w₁ - w₂)‖ := by ring_nf
        _ ≤ ‖z - w₁‖ + ‖w₁ - w₂‖ := norm_add_le _ _
        _ < 3 * δ := by linarith
    have htri :
        ∫⁻ z in S₁, ENNReal.ofReal ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ∂volume ≤
          (∫⁻ z in S₁, ENNReal.ofReal (‖w₁ - z‖⁻¹) ∂volume) +
            (∫⁻ z in S₁, ENNReal.ofReal (‖w₂ - z‖⁻¹) ∂volume) := by
      have hm1 : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖w₁ - z‖⁻¹)) :=
        ENNReal.measurable_ofReal.comp ((continuous_const.sub continuous_id).norm.measurable.inv)
      rw [← lintegral_add_left hm1]
      refine setLIntegral_mono' (measurableSet_closedBall.inter measurableSet_ball) fun z _ ↦ ?_
      rw [← ENNReal.ofReal_add (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (by simpa [norm_inv] using norm_sub_le (w₁ - z)⁻¹ (w₂ - z)⁻¹)
    calc
      ∫⁻ z in S₁, ENNReal.ofReal ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ∂volume
        ≤ ENNReal.ofReal (2 * Real.pi * (2 * δ)) + ENNReal.ofReal (2 * Real.pi * (3 * δ)) := by
          rw [← lintegral_ball_inv_norm_sub w₁ (by positivity),
            ← lintegral_ball_inv_norm_sub w₂ (by positivity)]
          exact htri.trans (add_le_add (lintegral_mono_set inter_subset_right)
            (lintegral_mono_set hS1_sub2))
      _ = ENNReal.ofReal (10 * Real.pi * δ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (10 * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have hsqrt : δ ^ ((1 : ℝ) / 2) ≤ Real.sqrt R := by
            rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hw
          have hδ_split : δ = δ ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hδ]; norm_num
          conv_lhs => rw [hδ_split]
          have hnonneg : 0 ≤ 10 * Real.pi * δ ^ ((1 : ℝ) / 2) := by positivity
          nlinarith
  have hS2_lint :
      ∫⁻ z in S₂, ENNReal.ofReal ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ∂volume ≤
        ENNReal.ofReal (8 * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by
    have hker32 :
        ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖w₁ - z‖ ^ (-(3 : ℝ) / 2)) ∂volume ≤
          ENNReal.ofReal (5 * Real.pi * Real.sqrt R) := by
      have h := lintegral_closedBall_inv_rpow_le w₁ hR (α := (3 : ℝ) / 2)
        (by norm_num) (by norm_num)
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring]
      refine h.trans_eq ?_
      congr 1; rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]; ring
    calc
      ∫⁻ z in S₂, ENNReal.ofReal ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ∂volume
        ≤ ∫⁻ z in S₂, ENNReal.ofReal
            (Real.sqrt 2 * δ ^ ((1 : ℝ) / 2) * ‖w₁ - z‖ ^ (-(3 : ℝ) / 2)) ∂volume := by
          refine setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_ball) fun z hz ↦
            ENNReal.ofReal_le_ofReal (norm_inv_sub_inv_le_of_ge_two_mul hδ ?_)
          have hnot : ¬ dist z w₁ < 2 * δ := hz.2
          rwa [not_lt, dist_eq_norm, norm_sub_rev] at hnot
      _ ≤ ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal
            (Real.sqrt 2 * δ ^ ((1 : ℝ) / 2) * ‖w₁ - z‖ ^ (-(3 : ℝ) / 2)) ∂volume :=
          lintegral_mono_set sdiff_subset
      _ = ENNReal.ofReal (Real.sqrt 2 * δ ^ ((1 : ℝ) / 2)) *
            ∫⁻ z in closedBall (0 : ℂ) R,
              ENNReal.ofReal (‖w₁ - z‖ ^ (-(3 : ℝ) / 2)) ∂volume :=
          lintegral_ofReal_const_mul (by positivity)
            ((continuous_const.sub continuous_id).norm.measurable.pow_const _)
      _ ≤ ENNReal.ofReal (Real.sqrt 2 * δ ^ ((1 : ℝ) / 2)) *
            ENNReal.ofReal (5 * Real.pi * Real.sqrt R) := by gcongr
      _ = ENNReal.ofReal (5 * Real.sqrt 2 * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (8 * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have h5sqrt2 : 5 * Real.sqrt 2 ≤ 8 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
          have hnonneg : 0 ≤ Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2) := by positivity
          nlinarith
  have htotal_lint :
      ∫⁻ z, ENNReal.ofReal ‖((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * q z‖ ∂volume ≤
        ENNReal.ofReal (18 * M * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by
    have hsplit : closedBall (0 : ℂ) R ⊆ S₁ ∪ S₂ := fun z hz ↦ by
      by_cases hzw : z ∈ ball w₁ (2 * δ)
      · exact Or.inl ⟨hz, hzw⟩
      · exact Or.inr ⟨hz, hzw⟩
    calc
      ∫⁻ z, ENNReal.ofReal ‖((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * q z‖ ∂volume
        = ∫⁻ z in closedBall (0 : ℂ) R,
            ENNReal.ofReal ‖((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * q z‖ ∂volume :=
          lintegral_ofReal_norm_eq_setLIntegral measurableSet_closedBall fun z hz ↦ by
            have hqz : q z = 0 := by by_contra hne; exact hz (hq_supp hne)
            simp [hqz]
      _ ≤ ∫⁻ z in closedBall (0 : ℂ) R,
            ENNReal.ofReal (M * ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖) ∂volume := by
          refine setLIntegral_mono' measurableSet_closedBall fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hq_bd z) (norm_nonneg _)
      _ = ENNReal.ofReal M *
            ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ∂volume :=
          lintegral_ofReal_const_mul hM
            ((((measurable_const.sub measurable_id).inv).sub
              ((measurable_const.sub measurable_id).inv)).norm)
      _ ≤ ENNReal.ofReal M *
            (ENNReal.ofReal (10 * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) +
              ENNReal.ofReal (8 * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2))) := by
          gcongr
          exact ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)).trans
            (add_le_add hS1_lint hS2_lint)
      _ = ENNReal.ofReal (18 * M * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hM]
          congr 1; ring
  have hmeas_diff : Measurable (fun z : ℂ ↦ ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * q z) :=
    (((measurable_const.sub measurable_id).inv).sub
      ((measurable_const.sub measurable_id).inv)).mul hq_meas
  have hbd := (norm_integral_le_of_lintegral_le (by positivity)
    hmeas_diff.aestronglyMeasurable htotal_lint).2
  calc
    Real.pi⁻¹ * ‖∫ z : ℂ, ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * q z‖
      ≤ Real.pi⁻¹ * (18 * M * Real.pi * Real.sqrt R * δ ^ ((1 : ℝ) / 2)) := by gcongr
    _ = 18 * M * Real.sqrt R * δ ^ ((1 : ℝ) / 2) := by field_simp [Real.pi_pos.ne']

/-- The planar Cauchy transform of a bounded compactly supported measurable density is continuous
on `ℂ`. -/
theorem continuous_cauchyTransform_of_bounded {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {q : ℂ → ℂ} (hq_meas : Measurable q)
    (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ M) :
    Continuous (TauCeti.cauchyTransform q) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  set C : ℝ := 18 * M * Real.sqrt R + 1
  have hC : 0 < C := by positivity
  refine ⟨min R ((ε / (2 * C)) ^ 2), by positivity, fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz ⊢
  have hhold := cauchyTransform_holder_half_of_bounded hR hM hq_meas hq_supp hq_bd
    (lt_of_lt_of_le hz (min_le_left _ _)).le
  have hsqrt : ‖z - w‖ ^ ((1 : ℝ) / 2) < ε / (2 * C) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt_sqrt (norm_nonneg _)
      (lt_of_lt_of_le hz (min_le_right _ _))).trans_eq (Real.sqrt_sq (by positivity))
  calc
    ‖TauCeti.cauchyTransform q z - TauCeti.cauchyTransform q w‖
      ≤ C * ‖z - w‖ ^ ((1 : ℝ) / 2) :=
        hhold.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
    _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hsqrt hC
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-- Conjugation equivariance of the planar Cauchy transform: if `q (conj z) = conj (q z)`
everywhere, then `(T q) (conj w) = conj ((T q) w)` for all `w : ℂ`. -/
theorem cauchyTransform_conj {q : ℂ → ℂ}
    (hq_conj : ∀ z : ℂ, q (starRingEnd ℂ z) = starRingEnd ℂ (q z)) (w : ℂ) :
    TauCeti.cauchyTransform q (starRingEnd ℂ w) =
      starRingEnd ℂ (TauCeti.cauchyTransform q w) := by
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
  simp only [smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [(Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding
    (fun z : ℂ ↦ (starRingEnd ℂ w - z)⁻¹ * q z)).symm]
  rw [show (fun z : ℂ ↦ (starRingEnd ℂ w - Complex.conjLIE z)⁻¹ * q (Complex.conjLIE z)) =
      fun z : ℂ ↦ Complex.conjCLE ((w - z)⁻¹ * q z) by ext z; simp [hq_conj z]]
  by_cases hint : Integrable (fun z : ℂ ↦ (w - z)⁻¹ * q z) volume
  · simpa using Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  · have hnot : ¬ Integrable (fun z : ℂ ↦ Complex.conjCLE ((w - z)⁻¹ * q z)) volume := fun h ↦
      hint ((Complex.conjCLE.symm.toContinuousLinearMap.integrable_comp h).congr
        (Filter.Eventually.of_forall fun z ↦ Complex.conjCLE.symm_apply_apply _))
    rw [integral_undef hnot, integral_undef hint, map_zero]

/-- Uniform convergence of planar Cauchy transforms from $L^1$ convergence under a uniform
support radius and $L^\infty$ bound. -/
theorem cauchyTransform_tendsto_uniform_of_l1 {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {q : ℂ → ℂ} {qn : ℕ → ℂ → ℂ}
    (hq_meas : Measurable q) (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ M)
    (hqn_meas : ∀ n, Measurable (qn n))
    (hqn_supp : ∀ n, Function.support (qn n) ⊆ closedBall (0 : ℂ) R)
    (hqn_bd : ∀ n z, ‖qn n z‖ ≤ M)
    (hL1 : Tendsto (fun n ↦ ∫ z : ℂ, ‖qn n z - q z‖) atTop (𝓝 0)) :
    TendstoUniformly (fun n ↦ TauCeti.cauchyTransform (qn n))
      (TauCeti.cauchyTransform q) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set η : ℝ := ε / (8 * M + 1)
  have hη : 0 < η := by positivity
  have h4Mη : 4 * M * η < ε / 2 := by
    rw [show 4 * M * η = (4 * M / (8 * M + 1)) * ε by dsimp [η]; ring]
    have hfrac : 4 * M / (8 * M + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hL1_ev : ∀ᶠ n in atTop, ∫ z : ℂ, ‖qn n z - q z‖ < Real.pi * η * ε / 2 := by
    filter_upwards [Filter.eventually_atTop.mpr
      ((Metric.tendsto_atTop.mp hL1) (Real.pi * η * ε / 2) (by positivity))] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hn
  filter_upwards [hL1_ev] with n hn w
  rw [dist_comm, dist_eq_norm]
  have hint_q := (cauchyTransform_norm_le_of_bounded hR hM hq_meas hq_supp hq_bd w).1
  have hint_qn := (cauchyTransform_norm_le_of_bounded hR hM (hqn_meas n) (hqn_supp n)
    (hqn_bd n) w).1
  have hsub_eq :
      TauCeti.cauchyTransform (qn n) w - TauCeti.cauchyTransform q w =
        (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, (w - z)⁻¹ * (qn n z - q z) := by
    rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
    simp only [smul_eq_mul, ← mul_sub]
    congr 1; rw [← integral_sub hint_qn hint_q]; congr 1; ext z; ring
  rw [hsub_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint_diff : Integrable (fun z : ℂ ↦ qn n z - q z) volume :=
    (integrable_of_bounded_support hR hM (hqn_meas n) (hqn_supp n) (hqn_bd n)).sub
      (integrable_of_bounded_support hR hM hq_meas hq_supp hq_bd)
  have h1 :
      ∫⁻ z in ball w η, ENNReal.ofReal ‖(w - z)⁻¹ * (qn n z - q z)‖ ∂volume ≤
        ENNReal.ofReal (4 * Real.pi * M * η) := by
    calc
      ∫⁻ z in ball w η, ENNReal.ofReal ‖(w - z)⁻¹ * (qn n z - q z)‖ ∂volume
        ≤ ∫⁻ z in ball w η, ENNReal.ofReal ((2 * M) * ‖w - z‖⁻¹) ∂volume := by
          refine setLIntegral_mono' measurableSet_ball fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (by linarith [hqn_bd n z, hq_bd z]))
            (inv_nonneg.mpr (norm_nonneg _))
      _ = ENNReal.ofReal (2 * M) *
            ∫⁻ z in ball w η, ENNReal.ofReal (‖w - z‖⁻¹) ∂volume :=
          lintegral_ofReal_const_mul (by positivity)
            ((continuous_const.sub continuous_id).norm.measurable.inv)
      _ = ENNReal.ofReal (4 * Real.pi * M * η) := by
          rw [lintegral_ball_inv_norm_sub w hη, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have h2 :
      ∫⁻ z in (ball w η)ᶜ, ENNReal.ofReal ‖(w - z)⁻¹ * (qn n z - q z)‖ ∂volume ≤
        ENNReal.ofReal (η⁻¹ * ∫ z : ℂ, ‖qn n z - q z‖) := by
    calc
      ∫⁻ z in (ball w η)ᶜ, ENNReal.ofReal ‖(w - z)⁻¹ * (qn n z - q z)‖ ∂volume
        ≤ ∫⁻ z in (ball w η)ᶜ, ENNReal.ofReal (η⁻¹ * ‖qn n z - q z‖) ∂volume := by
          refine setLIntegral_mono' measurableSet_ball.compl fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_inv]
          have hge : η ≤ ‖w - z‖ := by
            have hnot : ¬ dist z w < η := hz
            rwa [not_lt, dist_eq_norm, norm_sub_rev] at hnot
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hη hge) (norm_nonneg _)
      _ ≤ ∫⁻ z, ENNReal.ofReal (η⁻¹ * ‖qn n z - q z‖) ∂volume := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal η⁻¹ * ∫⁻ z, ENNReal.ofReal ‖qn n z - q z‖ ∂volume :=
          lintegral_ofReal_const_mul (inv_nonneg.mpr hη.le) (((hqn_meas n).sub hq_meas).norm)
      _ = ENNReal.ofReal (η⁻¹ * ∫ z : ℂ, ‖qn n z - q z‖) := by
          rw [← lintegral_enorm_eq_ofReal_norm,
            ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le)]
  have hlint :
      ∫⁻ z, ENNReal.ofReal ‖(w - z)⁻¹ * (qn n z - q z)‖ ∂volume ≤
        ENNReal.ofReal (4 * Real.pi * M * η + η⁻¹ * ∫ z : ℂ, ‖qn n z - q z‖) := by
    calc
      ∫⁻ z, ENNReal.ofReal ‖(w - z)⁻¹ * (qn n z - q z)‖ ∂volume
        = ∫⁻ z in ball w η ∪ (ball w η)ᶜ,
            ENNReal.ofReal ‖(w - z)⁻¹ * (qn n z - q z)‖ ∂volume := by
          rw [union_compl_self, Measure.restrict_univ]
      _ ≤ ENNReal.ofReal (4 * Real.pi * M * η) +
            ENNReal.ofReal (η⁻¹ * ∫ z : ℂ, ‖qn n z - q z‖) :=
          (lintegral_union_le _ _ _).trans (add_le_add h1 h2)
      _ = ENNReal.ofReal (4 * Real.pi * M * η + η⁻¹ * ∫ z : ℂ, ‖qn n z - q z‖) := by
          rw [← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (inv_nonneg.mpr hη.le) (integral_nonneg fun _ ↦ norm_nonneg _))]
  have hmeas_prod : Measurable (fun z : ℂ ↦ (w - z)⁻¹ * (qn n z - q z)) :=
    ((measurable_const.sub measurable_id).inv).mul ((hqn_meas n).sub hq_meas)
  have hbd := (norm_integral_le_of_lintegral_le
    (add_nonneg (by positivity)
      (mul_nonneg (inv_nonneg.mpr hη.le) (integral_nonneg fun _ ↦ norm_nonneg _)))
    hmeas_prod.aestronglyMeasurable hlint).2
  calc
    Real.pi⁻¹ * ‖∫ z : ℂ, (w - z)⁻¹ * (qn n z - q z)‖
      ≤ Real.pi⁻¹ * (4 * Real.pi * M * η + η⁻¹ * ∫ z : ℂ, ‖qn n z - q z‖) := by gcongr
    _ = 4 * M * η + (Real.pi * η)⁻¹ * ∫ z : ℂ, ‖qn n z - q z‖ := by
        field_simp [Real.pi_pos.ne', hη.ne']
    _ < ε / 2 + (Real.pi * η)⁻¹ * (Real.pi * η * ε / 2) := by gcongr
    _ = ε := by field_simp [Real.pi_pos.ne', hη.ne']; ring

/-! ### The Bers--Vekua similarity principle -/

private lemma norm_exp_neg_sub_le {B : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖Complex.exp (-z) - Complex.exp (-w)‖ ≤ Real.exp B * ‖z - w‖ := by
  have hdiff : ∀ x ∈ closedBall (0 : ℂ) B, DifferentiableAt ℂ (fun u : ℂ ↦ Complex.exp (-u)) x :=
    fun x _ ↦ Complex.differentiableAt_exp.comp x differentiableAt_id.neg
  have hderiv : ∀ x ∈ closedBall (0 : ℂ) B,
      ‖deriv (fun u : ℂ ↦ Complex.exp (-u)) x‖ ≤ Real.exp B := by
    intro x hx
    have hhd : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (-Complex.exp (-x)) x := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    rw [hhd.deriv, norm_neg]
    exact norm_exp_neg_le (by simpa [mem_closedBall, dist_zero_right] using hx)
  simpa using (convex_closedBall (0 : ℂ) B).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (by simpa [mem_closedBall, dist_zero_right] using hw)
    (by simpa [mem_closedBall, dist_zero_right] using hz)

private lemma fderiv_conjWirtinger_mul_exp_neg
    {φ : ℂ → ℝ} {s : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ContDiff ℝ 1 s) (z : ℂ) :
    let ψ : ℂ → ℂ := fun u ↦ (φ u : ℂ) * Complex.exp (-s u)
    fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I =
      (Complex.ofReal (lineDeriv ℝ φ z 1) +
          Complex.I * Complex.ofReal (lineDeriv ℝ φ z Complex.I)) * Complex.exp (-s z) -
      (φ z : ℂ) * Complex.exp (-s z) *
        (fderiv ℝ s z 1 + Complex.I * fderiv ℝ s z Complex.I) := by
  intro ψ
  have hφ_diff : DifferentiableAt ℝ φ z := hφ.differentiable one_ne_zero z
  have hφc_diff : DifferentiableAt ℝ (fun u : ℂ ↦ (φ u : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hφ_diff
  have hs_diff : DifferentiableAt ℝ s z := hs.differentiable one_ne_zero z
  have hexp_diff : DifferentiableAt ℝ (fun u : ℂ ↦ Complex.exp (-s u)) z :=
    ((Complex.differentiableAt_exp : DifferentiableAt ℂ Complex.exp (-s z)).restrictScalars ℝ).comp
      z hs_diff.neg
  have hφc_fderiv : ∀ v : ℂ,
      fderiv ℝ (fun u : ℂ ↦ (φ u : ℂ)) z v = Complex.ofReal (lineDeriv ℝ φ z v) := fun v ↦ by
    have hcomp : HasFDerivAt (fun u : ℂ ↦ (φ u : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hφ_diff.hasFDerivAt
    rw [hcomp.fderiv]
    simp [hφ_diff.lineDeriv_eq_fderiv]
  have hexp_fderiv :
      ∀ v : ℂ, fderiv ℝ (fun u : ℂ ↦ Complex.exp (-s u)) z v =
        -Complex.exp (-s z) * fderiv ℝ s z v := fun v ↦ by
    have hd : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (-Complex.exp (-s z)) (s z) := by
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_exp (-s z)).comp (s z) (hasDerivAt_neg (s z))
    have h1 : HasFDerivAt (fun u : ℂ ↦ Complex.exp (-u))
        ((-Complex.exp (-s z)) • ContinuousLinearMap.id ℂ ℂ) (s z) := by
      convert hd.hasFDerivAt using 1; ext; simp [mul_comm]
    have hcomp : HasFDerivAt (fun u : ℂ ↦ Complex.exp (-s u))
        ((((-Complex.exp (-s z)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          (fderiv ℝ s z)) z :=
      (h1.restrictScalars ℝ).comp z hs_diff.hasFDerivAt
    rw [hcomp.fderiv]; simp
  have hψ_fderiv : ∀ v : ℂ,
      fderiv ℝ ψ z v =
        Complex.ofReal (lineDeriv ℝ φ z v) * Complex.exp (-s z) -
          (φ z : ℂ) * Complex.exp (-s z) * fderiv ℝ s z v := fun v ↦ by
    have hmul : HasFDerivAt ψ
        ((φ z : ℂ) • fderiv ℝ (fun u : ℂ ↦ Complex.exp (-s u)) z +
          Complex.exp (-s z) • fderiv ℝ (fun u : ℂ ↦ (φ u : ℂ)) z) z :=
      hφc_diff.hasFDerivAt.mul hexp_diff.hasFDerivAt
    rw [hmul.fderiv]
    simp [hφc_fderiv v, hexp_fderiv v]
    ring
  rw [hψ_fderiv 1, hψ_fderiv Complex.I]; ring

private lemma exists_mollified_approx {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {q : ℂ → ℂ} (hq_meas : Measurable q)
    (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ M) :
    ∃ qn : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ (1 : ℕ∞) (qn n)) ∧
      (∀ n, Function.support (qn n) ⊆ closedBall (0 : ℂ) (R + 1)) ∧
      (∀ n z, ‖qn n z‖ ≤ M) ∧
      Tendsto (fun n ↦ ∫ z : ℂ, ‖qn n z - q z‖) atTop (𝓝 0) := by
  have hq_int : Integrable q volume := integrable_of_bounded_support hR hM hq_meas hq_supp hq_bd
  have hR1 : 0 < R + 1 := by linarith
  let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (show (0 : ℝ) < 1 by norm_num)
  let qn : ℕ → ℂ → ℂ := fun n ↦
    convolution ((ρ n).normed volume) q (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hqn_c1 : ∀ n, ContDiff ℝ (1 : ℕ∞) (qn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hq_int.locallyIntegrable
  have hqn_supp : ∀ n, Function.support (qn n) ⊆ closedBall (0 : ℂ) (R + 1) := fun n ↦ by
    refine (subset_tsupport (qn n)).trans
      (((ρ n).tsupport_normed_convolution_subset (μ := volume) (g := q)).trans ?_)
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hx' : ‖x‖ ≤ 1 :=
      (by simpa [mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ (ρ n).rOut).trans
        (by rw [ContDiffBump.rOut_shrinking]
            exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hy' : ‖y‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using
        (closure_minimal hq_supp isClosed_closedBall hy)
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_add_le x y]
  have hqn_bd : ∀ n z, ‖qn n z‖ ≤ M := fun n z ↦ by
    dsimp [qn]; rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply]
    have hint_lhs : Integrable (fun t : ℂ ↦ ‖(ρ n).normed volume t • q (z - t)‖) volume := by
      refine ((ρ n).integrable_normed.mul_const M).mono'
        ((((ρ n).contDiff_normed (n := 0)).continuous.measurable.smul
          (hq_meas.comp (measurable_const.sub measurable_id))).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ((ρ n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hq_bd (z - t)) ((ρ n).nonneg_normed t)
    calc
      ‖∫ t : ℂ, (ρ n).normed volume t • q (z - t)‖
        ≤ ∫ t : ℂ, ‖(ρ n).normed volume t • q (z - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℂ, (ρ n).normed volume t * M := by
          refine integral_mono hint_lhs ((ρ n).integrable_normed.mul_const M) fun t ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((ρ n).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hq_bd (z - t)) ((ρ n).nonneg_normed t)
      _ = M := by rw [integral_mul_const, (ρ n).integral_normed, one_mul]
  refine ⟨qn, hqn_c1, hqn_supp, hqn_bd, ?_⟩
  have hconv := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 1) (by norm_num)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℂ)) (show (0 : ℝ) < 1 by norm_num))
    (memLp_one_iff_integrable.2 hq_int)
  have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv
  simp only [Function.comp_def, ENNReal.toReal_zero] at htoReal
  refine htoReal.congr fun n ↦ ?_
  have hint_diff : Integrable (qn n - q) volume :=
    (integrable_of_bounded_support hR1 hM (hqn_c1 n).continuous.measurable
      (hqn_supp n) (hqn_bd n)).sub hq_int
  rw [eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  rfl

/-- **Bers--Vekua similarity principle**: if `q` is measurable, bounded, and compactly supported,
and `H` is continuous on an open set `Ω ⊆ ℂ` and satisfies the weak Vekua equation
`∂_{z̄} H = q H` on `Ω`, then `z ↦ exp (-TauCeti.cauchyTransform q z) * H z` is holomorphic on
`Ω`. -/
theorem bersVekua_holomorphic_of_weakConjWirtingerDeriv
    (Ω : TopologicalSpace.Opens ℂ) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {q H : ℂ → ℂ}
    (hq_meas : Measurable q)
    (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ M)
    (hH_cont : ContinuousOn H Ω)
    (hweak : ∀ ψ : ℂ → ℂ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set ℂ) →
      ∫ z : ℂ, (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) * H z =
        -2 * ∫ z : ℂ, ψ z * q z * H z) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (-TauCeti.cauchyTransform q z) * H z) Ω := by
  let s : ℂ → ℂ := TauCeti.cauchyTransform q
  let F : ℂ → ℂ := fun z ↦ Complex.exp (-s z) * H z
  have hF_cont : ContinuousOn F Ω :=
    (Complex.continuous_exp.comp
      (continuous_cauchyTransform_of_bounded hR hM hq_meas hq_supp hq_bd).neg).continuousOn.mul
      hH_cont
  have hq_int : Integrable q volume := integrable_of_bounded_support hR hM hq_meas hq_supp hq_bd
  have hR1 : 0 < R + 1 := by linarith
  have hq_supp1 : Function.support q ⊆ closedBall (0 : ℂ) (R + 1) :=
    hq_supp.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨qn, hqn_c1, hqn_supp, hqn_bd, hL1⟩ :=
    exists_mollified_approx hR hM hq_meas hq_supp hq_bd
  have hqn_meas : ∀ n, Measurable (qn n) := fun n ↦ (hqn_c1 n).continuous.measurable
  have hqn_cpt : ∀ n, HasCompactSupport (qn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + 1))
      (hqn_supp n)
  let sn : ℕ → ℂ → ℂ := fun n ↦ TauCeti.cauchyTransform (qn n)
  have hsn_unif : TendstoUniformly sn s atTop :=
    cauchyTransform_tendsto_uniform_of_l1 hR1 hM hq_meas hq_supp1 hq_bd
      hqn_meas hqn_supp hqn_bd hL1
  set B : ℝ := 3 * (R + 1) * M
  have hs_bd : ∀ z : ℂ, ‖s z‖ ≤ B := fun z ↦
    (cauchyTransform_norm_le_of_bounded hR1 hM hq_meas hq_supp1 hq_bd z).2
  have hsn_bd : ∀ n z, ‖sn n z‖ ≤ B := fun n z ↦
    (cauchyTransform_norm_le_of_bounded hR1 hM (hqn_meas n) (hqn_supp n) (hqn_bd n) z).2
  have hexp_unif :
      TendstoUniformly (fun n z ↦ Complex.exp (-sn n z)) (fun z ↦ Complex.exp (-s z)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp hsn_unif) (ε / Real.exp B)
      (div_pos hε (Real.exp_pos B))] with n hn z
    rw [dist_comm, dist_eq_norm]
    calc
      ‖Complex.exp (-sn n z) - Complex.exp (-s z)‖
        ≤ Real.exp B * ‖sn n z - s z‖ := norm_exp_neg_sub_le (hsn_bd n z) (hs_bd z)
      _ < Real.exp B * (ε / Real.exp B) :=
          mul_lt_mul_of_pos_left (by simpa [dist_eq_norm, norm_sub_rev] using hn z)
            (Real.exp_pos B)
      _ = ε := mul_div_cancel₀ ε (Real.exp_pos B).ne'
  have hsn_c1 : ∀ n, ContDiff ℝ 1 (sn n) := fun n ↦
    (hqn_cpt n).contDiff_cauchyTransform (n := 1) (hqn_c1 n)
  have hsn_pde : ∀ n z, fderiv ℝ (sn n) z 1 + Complex.I * fderiv ℝ (sn n) z Complex.I =
      2 * qn n z := fun n z ↦ by
    have hcw := (hqn_cpt n).conjWirtingerDeriv_cauchyTransform (hqn_c1 n) z
    rw [TauCeti.conjWirtingerDeriv_apply] at hcw
    simp only [smul_eq_mul, mul_one] at hcw
    calc
      fderiv ℝ (sn n) z 1 + Complex.I * fderiv ℝ (sn n) z Complex.I
        = 2 * ((2 : ℂ)⁻¹ * (fderiv ℝ (sn n) z 1 + Complex.I * fderiv ℝ (sn n) z Complex.I)) := by
          ring
      _ = 2 * qn n z := by rw [hcw]
  have hweak_F : TauCeti.HasWeakConjWirtingerDerivOn volume Ω F 0 := by
    rw [TauCeti.hasWeakConjWirtingerDerivOn_iff]
    refine ⟨inferInstance, hF_cont.locallyIntegrableOn Ω.isOpen.measurableSet,
      locallyIntegrableOn_zero, ?_⟩
    intro φ
    simp only [Pi.zero_apply, smul_zero, integral_zero]
    let K : Set ℂ := tsupport (φ : ℂ → ℝ)
    have hK_cpt : IsCompact K := φ.hasCompactSupport
    have hK_sub : K ⊆ (Ω : Set ℂ) := φ.tsupport_subset
    have hφ_c1 : ContDiff ℝ 1 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
    have hld_zero : ∀ (v z : ℂ), z ∉ K → lineDeriv ℝ (φ : ℂ → ℝ) z v = 0 := fun v z hz ↦ by
      have hzero : (φ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hz] with u hu
        exact image_eq_zero_of_notMem_tsupport hu
      rw [(hφ_c1.differentiable one_ne_zero z).lineDeriv_eq_fderiv, hzero.fderiv_eq,
        (hasFDerivAt_const (0 : ℝ) z).fderiv]
      rfl
    have hld_cont : ∀ v : ℂ, Continuous (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v) := fun v ↦ by
      rw [show (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v) =
          fun z : ℂ ↦ fderiv ℝ (φ : ℂ → ℝ) z v from
        funext fun z ↦ (hφ_c1.differentiable one_ne_zero z).lineDeriv_eq_fderiv]
      exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    let dφ : ℂ → ℂ := fun z ↦
      Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) z 1) +
        Complex.I * Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) z Complex.I)
    have hdφ_cont : Continuous dφ :=
      (Complex.continuous_ofReal.comp (hld_cont 1)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hld_cont Complex.I)))
    have hdφ_zero : ∀ z ∉ K, dφ z = 0 := fun z hz ↦ by
      simp [dφ, hld_zero 1 z hz, hld_zero Complex.I z hz]
    have hφH_cont : Continuous (fun z : ℂ ↦ (φ z : ℂ) * H z) :=
      (continuous_integrable_of_continuousOn_of_supp hK_cpt hK_sub
        ((Complex.continuous_ofReal.comp φ.contDiff.continuous).continuousOn.mul hH_cont)
        fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]).1
    have hdφH_cont : Continuous (fun z : ℂ ↦ dφ z * H z) :=
      (continuous_integrable_of_continuousOn_of_supp hK_cpt hK_sub
        (hdφ_cont.continuousOn.mul hH_cont) fun z hz ↦ by simp [hdφ_zero z hz]).1
    obtain ⟨CK, hCK_nn, hCK_on⟩ := exists_norm_bound_on_compact hK_cpt hφH_cont.continuousOn
    have hCK : ∀ z : ℂ, ‖(φ z : ℂ) * H z‖ ≤ CK := fun z ↦ by
      by_cases hz : z ∈ K
      · exact hCK_on z hz
      · simp [image_eq_zero_of_notMem_tsupport hz, hCK_nn]
    obtain ⟨DK, hDK_nn, hDK_on⟩ := exists_norm_bound_on_compact hK_cpt hdφH_cont.continuousOn
    have hDK : ∀ z : ℂ, ‖dφ z * H z‖ ≤ DK := fun z ↦ by
      by_cases hz : z ∈ K
      · exact hDK_on z hz
      · simp [hdφ_zero z hz, hDK_nn]
    have hint_dφ_sn : ∀ n, Integrable (fun z : ℂ ↦ dφ z * (Complex.exp (-sn n z) * H z)) volume :=
      fun n ↦ (continuous_integrable_of_continuousOn_of_supp hK_cpt hK_sub
        (hdφ_cont.continuousOn.mul
          ((Complex.continuous_exp.comp (hsn_c1 n).continuous.neg).continuousOn.mul hH_cont))
        fun z hz ↦ by simp [hdφ_zero z hz]).2
    have hprod_int : ∀ (n : ℕ) {g : ℂ → ℂ}, Measurable g → Integrable g volume →
        Integrable (fun z : ℂ ↦ (φ z : ℂ) * Complex.exp (-sn n z) * g z * H z) volume ∧
          ∀ z : ℂ, ‖(φ z : ℂ) * Complex.exp (-sn n z) * g z * H z‖ ≤
            (CK * Real.exp B) * ‖g z‖ := by
      intro n g hg_meas hg_int
      have hpt : ∀ z : ℂ, ‖(φ z : ℂ) * Complex.exp (-sn n z) * g z * H z‖ ≤
          (CK * Real.exp B) * ‖g z‖ := fun z ↦ by
        rw [show (φ z : ℂ) * Complex.exp (-sn n z) * g z * H z =
            ((φ z : ℂ) * H z) * Complex.exp (-sn n z) * g z by ring, norm_mul, norm_mul]
        have := hCK z; have := norm_exp_neg_le (hsn_bd n z); gcongr
      have hmeas : Measurable (fun z : ℂ ↦ (φ z : ℂ) * Complex.exp (-sn n z) * g z * H z) := by
        rw [show (fun z : ℂ ↦ (φ z : ℂ) * Complex.exp (-sn n z) * g z * H z) =
            fun z : ℂ ↦ ((φ z : ℂ) * H z) * Complex.exp (-sn n z) * g z by ext z; ring]
        exact (hφH_cont.measurable.mul
          (Complex.continuous_exp.comp (hsn_c1 n).continuous.neg).measurable).mul hg_meas
      exact ⟨(hg_int.norm.const_mul (CK * Real.exp B)).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hpt), hpt⟩
    have hstep : ∀ n : ℕ,
        ∫ z : ℂ, dφ z * (Complex.exp (-sn n z) * H z) =
          2 * ∫ z : ℂ, (φ z : ℂ) * Complex.exp (-sn n z) * (qn n z - q z) * H z := by
      intro n
      let ψn : ℂ → ℂ := fun z ↦ (φ z : ℂ) * Complex.exp (-sn n z)
      have hψn_c1 : ContDiff ℝ 1 ψn :=
        (Complex.ofRealCLM.contDiff.comp hφ_c1).mul
          (((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).comp
            (hsn_c1 n).neg)
      have hψn_tsupp : tsupport ψn ⊆ K :=
        closure_minimal (fun z hz ↦ subset_tsupport _ (fun h0 ↦ hz (by simp [ψn, h0])))
          hK_cpt.isClosed
      have hw_n := hweak ψn hψn_c1
        (HasCompactSupport.of_support_subset_isCompact hK_cpt
          ((subset_tsupport ψn).trans hψn_tsupp))
        (hψn_tsupp.trans hK_sub)
      have hrew_lhs :
          (fun z : ℂ ↦ (fderiv ℝ ψn z 1 + Complex.I * fderiv ℝ ψn z Complex.I) * H z) =
            fun z : ℂ ↦
              dφ z * (Complex.exp (-sn n z) * H z) -
                2 * ((φ z : ℂ) * Complex.exp (-sn n z) * qn n z * H z) := by
        ext z
        have hf := fderiv_conjWirtinger_mul_exp_neg hφ_c1 (hsn_c1 n) z
        rw [hsn_pde n z] at hf; dsimp only [ψn, dφ] at hf ⊢; rw [hf]; ring
      have hint2 := (hprod_int n (hqn_meas n)
        (integrable_of_bounded_support hR1 hM (hqn_meas n) (hqn_supp n) (hqn_bd n))).1
      have hint3 := (hprod_int n hq_meas hq_int).1
      rw [hrew_lhs, integral_sub (hint_dφ_sn n) (hint2.const_mul 2), integral_const_mul] at hw_n
      have hsub_int :
          ∫ z : ℂ, (φ z : ℂ) * Complex.exp (-sn n z) * (qn n z - q z) * H z =
            (∫ z : ℂ, (φ z : ℂ) * Complex.exp (-sn n z) * qn n z * H z) -
              ∫ z : ℂ, (φ z : ℂ) * Complex.exp (-sn n z) * q z * H z := by
        rw [← integral_sub hint2 hint3]; congr 1; ext z; ring
      rw [hsub_int]; dsimp only [ψn] at hw_n; linear_combination hw_n
    have hlhs_tendsto :
        Tendsto (fun n ↦ ∫ z : ℂ, dφ z * (Complex.exp (-sn n z) * H z)) atTop
          (𝓝 (∫ z : ℂ, dφ z * F z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set μK : ℝ := (volume K).toReal
      set A : ℝ := DK * μK + 1
      have hA : 0 < A := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformly_iff.mp hexp_unif) (ε / (2 * A)) (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hint_lim : Integrable (fun z : ℂ ↦ dφ z * F z) volume :=
        (continuous_integrable_of_continuousOn_of_supp hK_cpt hK_sub
          (hdφ_cont.continuousOn.mul hF_cont) fun z hz ↦ by simp [hdφ_zero z hz]).2
      rw [← integral_sub (hint_dφ_sn n) hint_lim]
      have hlint_diff :
          ∫⁻ z, ENNReal.ofReal
              ‖dφ z * (Complex.exp (-sn n z) * H z) - dφ z * F z‖ ∂volume ≤
            ENNReal.ofReal (DK * (ε / (2 * A)) * μK) := by
        calc
          ∫⁻ z, ENNReal.ofReal
              ‖dφ z * (Complex.exp (-sn n z) * H z) - dφ z * F z‖ ∂volume
            = ∫⁻ z in K, ENNReal.ofReal
                ‖dφ z * (Complex.exp (-sn n z) * H z) - dφ z * F z‖ ∂volume :=
              lintegral_ofReal_norm_eq_setLIntegral hK_cpt.measurableSet fun z hz ↦ by
                simp [hdφ_zero z hz]
          _ ≤ ∫⁻ _ in K, ENNReal.ofReal (DK * (ε / (2 * A))) ∂volume := by
              refine setLIntegral_mono' hK_cpt.measurableSet fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
              rw [show dφ z * (Complex.exp (-sn n z) * H z) - dφ z * F z =
                  (dφ z * H z) * (Complex.exp (-sn n z) - Complex.exp (-s z)) by dsimp [F]; ring,
                norm_mul]
              exact mul_le_mul (hDK z)
                (by simpa [dist_eq_norm, norm_sub_rev] using (hN n hn z).le)
                (norm_nonneg _) hDK_nn
          _ = ENNReal.ofReal (DK * (ε / (2 * A)) * μK) := by
              rw [setLIntegral_const, ← ENNReal.ofReal_toReal hK_cpt.measure_lt_top.ne,
                ← ENNReal.ofReal_mul (by positivity)]
      have hbd_n :
          ‖∫ z : ℂ, (dφ z * (Complex.exp (-sn n z) * H z) - dφ z * F z)‖ ≤
            DK * (ε / (2 * A)) * μK :=
        (norm_integral_le_of_lintegral_le (by positivity)
          ((hint_dφ_sn n).sub hint_lim).aestronglyMeasurable hlint_diff).2
      calc
        ‖∫ z : ℂ, (dφ z * (Complex.exp (-sn n z) * H z) - dφ z * F z)‖
          ≤ (DK * μK) * (ε / (2 * A)) := by linarith
        _ ≤ A * (ε / (2 * A)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hA.ne']
        _ < ε := half_lt_self hε
    have hrhs_tendsto :
        Tendsto (fun n ↦
            2 * ∫ z : ℂ, (φ z : ℂ) * Complex.exp (-sn n z) * (qn n z - q z) * H z)
          atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using hL1.const_mul (2 * CK * Real.exp B))
      rw [norm_mul, Complex.norm_ofNat]
      have hdiff_int : Integrable (fun z : ℂ ↦ qn n z - q z) volume :=
        (integrable_of_bounded_support hR1 hM (hqn_meas n) (hqn_supp n) (hqn_bd n)).sub hq_int
      obtain ⟨hint_lhs, hpt_bd⟩ := hprod_int n ((hqn_meas n).sub hq_meas) hdiff_int
      have hbound_int :
          ‖∫ z : ℂ, (φ z : ℂ) * Complex.exp (-sn n z) * (qn n z - q z) * H z‖ ≤
            (CK * Real.exp B) * ∫ z : ℂ, ‖qn n z - q z‖ :=
        (norm_integral_le_integral_norm _).trans
          ((integral_mono hint_lhs.norm (hdiff_int.norm.const_mul (CK * Real.exp B))
            hpt_bd).trans_eq (integral_const_mul _ _))
      calc
        2 * ‖∫ z : ℂ, (φ z : ℂ) * Complex.exp (-sn n z) * (qn n z - q z) * H z‖
          ≤ 2 * ((CK * Real.exp B) * ∫ z : ℂ, ‖qn n z - q z‖) := by gcongr
        _ = (2 * CK * Real.exp B) * ∫ z : ℂ, ‖qn n z - q z‖ := by ring
    have hzero_int : ∫ z : ℂ, dφ z * F z = 0 := by
      rw [funext hstep] at hlhs_tendsto
      exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto
    have hint_v : ∀ v : ℂ, Integrable (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v • F z) volume :=
      fun v ↦ by
        rw [show (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v • F z) =
            fun z : ℂ ↦ Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) z v) * F z by
          ext z; rw [Complex.real_smul]]
        exact (continuous_integrable_of_continuousOn_of_supp hK_cpt hK_sub
          ((Complex.continuous_ofReal.comp (hld_cont v)).continuousOn.mul hF_cont)
          fun z hz ↦ by simp [hld_zero v z hz]).2
    have hsplit :
        ∫ z : ℂ, dφ z * F z =
          (∫ z : ℂ, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • F z) +
            Complex.I • ∫ z : ℂ, lineDeriv ℝ (φ : ℂ → ℝ) z Complex.I • F z := by
      have hint_Iy : Integrable
          (fun z : ℂ ↦ Complex.I • lineDeriv ℝ (φ : ℂ → ℝ) z Complex.I • F z) volume :=
        (hint_v Complex.I).smul Complex.I
      rw [← integral_smul, ← integral_add (hint_v 1) hint_Iy]
      congr 1; ext z; simp only [dφ, Complex.real_smul, smul_eq_mul]; ring
    rw [← hsplit, hzero_int]
  exact hweak_F.differentiableOn hF_cont

/-! ### Weak Vekua equation via Schwarz reflection across the real axis -/

private lemma volume_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  have hpre : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {(0 : ℝ)}) := by
    ext z; simp [Complex.measurableEquivRealProd_apply]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma uniqueDiffOn_closedUpperHalfPlane (Ω : TopologicalSpace.Opens ℂ) :
    UniqueDiffOn ℝ ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) := by
  have hconv : Convex ℝ {z : ℂ | 0 ≤ z.im} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    nlinarith [show (0 : ℝ) ≤ x.im from hx, show (0 : ℝ) ≤ y.im from hy]
  have hint : (interior {z : ℂ | 0 ≤ z.im}).Nonempty := by
    refine ⟨Complex.I, interior_maximal (fun z hz ↦ show (0 : ℝ) ≤ z.im from le_of_lt hz)
      (isOpen_lt continuous_const Complex.continuous_im) (show (0 : ℝ) < Complex.I.im by simp)⟩
  simpa [inter_comm] using (uniqueDiffOn_convex hconv hint).inter Ω.isOpen

private lemma uniqueDiffOn_closedLowerHalfPlane (Ω : TopologicalSpace.Opens ℂ) :
    UniqueDiffOn ℝ ((Ω : Set ℂ) ∩ {z : ℂ | z.im ≤ 0}) := by
  have hconv : Convex ℝ {z : ℂ | z.im ≤ 0} := by
    intro x hx y hy a b ha hb _
    change (a • x + b • y).im ≤ 0
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    nlinarith [show x.im ≤ (0 : ℝ) from hx, show y.im ≤ (0 : ℝ) from hy]
  have hint : (interior {z : ℂ | z.im ≤ 0}).Nonempty := by
    refine ⟨-Complex.I, interior_maximal (fun z hz ↦ show z.im ≤ (0 : ℝ) from le_of_lt hz)
      (isOpen_lt Complex.continuous_im continuous_const) (show (-Complex.I).im < (0 : ℝ) by simp)⟩
  simpa [inter_comm] using (uniqueDiffOn_convex hconv hint).inter Ω.isOpen

private lemma continuousOn_mul_clm_of_supp {Ω : TopologicalSpace.Opens ℂ} {K S : Set ℂ}
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ (Ω : Set ℂ))
    {ψ : ℂ → ℂ} (hψ_cont : Continuous ψ) (hψ_zero : ∀ z ∉ K, ψ z = 0)
    {D : ℂ → (ℂ →L[ℝ] ℂ)} (hD_cont : ContinuousOn D ((Ω : Set ℂ) ∩ S)) (v : ℂ) :
    ContinuousOn (fun z : ℂ ↦ ψ z * D z v) S := by
  intro z hz
  by_cases hzΩ : z ∈ (Ω : Set ℂ)
  · have h1 : ContinuousWithinAt (fun u : ℂ ↦ ψ u * D u v) ((Ω : Set ℂ) ∩ S) z :=
      hψ_cont.continuousWithinAt.mul ((hD_cont z ⟨hzΩ, hz⟩).clm_apply continuousWithinAt_const)
    exact h1.mono_of_mem_nhdsWithin
      (by simpa [inter_comm] using inter_mem_nhdsWithin S (Ω.isOpen.mem_nhds hzΩ))
  · have hzK : z ∈ Kᶜ := fun h ↦ hzΩ (hK_sub h)
    have hzero : (fun u : ℂ ↦ ψ u * D u v) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hzK] with u hu
      simp [hψ_zero u hu]
    exact (continuousAt_const.congr hzero.symm).continuousWithinAt

/-- Schwarz reflection criterion for the weak Vekua equation across the real axis: if `Ω` is
conjugation-symmetric, `H` is continuous on `Ω`, conjugation-symmetric, and `C¹` on the closed
upper half-plane `Ω ∩ {Im ≥ 0}`, and `q` is conjugation-symmetric on `Ω` and satisfies
`∂_x H + i ∂_y H = 2 q H` on `Ω ∩ {Im > 0}`, then `H` satisfies the weak Vekua equation on `Ω`. -/
theorem weakVekua_of_conjSymmetric_contDiffOn_halfPlane
    (Ω : TopologicalSpace.Opens ℂ)
    (hΩ_conj : ∀ z : ℂ, z ∈ (Ω : Set ℂ) ↔ starRingEnd ℂ z ∈ (Ω : Set ℂ))
    {H q : ℂ → ℂ}
    (hH_cont : ContinuousOn H Ω)
    (hH_conj : ∀ z ∈ (Ω : Set ℂ), H (starRingEnd ℂ z) = starRingEnd ℂ (H z))
    (hH_c1 : ContDiffOn ℝ 1 H ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}))
    (hq_conj : ∀ z ∈ (Ω : Set ℂ), q (starRingEnd ℂ z) = starRingEnd ℂ (q z))
    (hPDE : ∀ z ∈ (Ω : Set ℂ), 0 < z.im →
      fderiv ℝ H z 1 + Complex.I * fderiv ℝ H z Complex.I = 2 * q z * H z) :
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set ℂ) →
      ∫ z : ℂ, (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) * H z =
        -2 * ∫ z : ℂ, ψ z * q z * H z := by
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let Spos : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  let Sneg : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | z.im ≤ 0}
  let Ωpos : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 < z.im}
  let Ωneg : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | z.im < 0}
  have hΩpos_open : IsOpen Ωpos :=
    Ω.isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hΩneg_open : IsOpen Ωneg :=
    Ω.isOpen.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hΩpos_sub : Ωpos ⊆ Spos := fun u hu ↦ ⟨hu.1, show (0 : ℝ) ≤ u.im from le_of_lt hu.2⟩
  have hΩneg_sub : Ωneg ⊆ Sneg := fun u hu ↦ ⟨hu.1, show u.im ≤ (0 : ℝ) from le_of_lt hu.2⟩
  have hH_c1_neg : ContDiffOn ℝ 1 H Sneg := by
    have hcomp : ContDiffOn ℝ 1 (fun z : ℂ ↦ conjL (H (conjL z))) Sneg :=
      conjL.contDiff.comp_contDiffOn (hH_c1.comp conjL.contDiff.contDiffOn fun z hz ↦
        ⟨(hΩ_conj z).mp hz.1, show 0 ≤ (conjL z).im by simpa [conjL] using hz.2⟩)
    exact hcomp.congr fun z hz ↦ by simp [conjL, hH_conj z hz.1]
  let Dpos : ℂ → (ℂ →L[ℝ] ℂ) := fderivWithin ℝ H Spos
  let Dneg : ℂ → (ℂ →L[ℝ] ℂ) := fderivWithin ℝ H Sneg
  have hDpos_cont : ContinuousOn Dpos Spos :=
    hH_c1.continuousOn_fderivWithin (uniqueDiffOn_closedUpperHalfPlane Ω) le_rfl
  have hDneg_cont : ContinuousOn Dneg Sneg :=
    hH_c1_neg.continuousOn_fderivWithin (uniqueDiffOn_closedLowerHalfPlane Ω) le_rfl
  have hH_diff_pos : ∀ z ∈ Ωpos, DifferentiableAt ℝ H z := fun z hz ↦
    (hH_c1.differentiableOn one_ne_zero z (hΩpos_sub hz)).differentiableAt
      (Filter.mem_of_superset (hΩpos_open.mem_nhds hz) hΩpos_sub)
  have hH_diff_neg : ∀ z ∈ Ωneg, DifferentiableAt ℝ H z := fun z hz ↦
    (hH_c1_neg.differentiableOn one_ne_zero z (hΩneg_sub hz)).differentiableAt
      (Filter.mem_of_superset (hΩneg_open.mem_nhds hz) hΩneg_sub)
  have hDpos_eq : ∀ z ∈ Ωpos, Dpos z = fderiv ℝ H z := fun z hz ↦
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩpos_open.mem_nhds hz) hΩpos_sub)
  have hDneg_eq : ∀ z ∈ Ωneg, Dneg z = fderiv ℝ H z := fun z hz ↦
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩneg_open.mem_nhds hz) hΩneg_sub)
  have hPDE_neg : ∀ z ∈ Ωneg,
      fderiv ℝ H z 1 + Complex.I * fderiv ℝ H z Complex.I = 2 * q z * H z := fun z hz ↦ by
    have hzc : starRingEnd ℂ z ∈ Ωpos :=
      ⟨(hΩ_conj z).mp hz.1, show 0 < (starRingEnd ℂ z).im by simpa using hz.2⟩
    have hloc : H =ᶠ[𝓝 z] fun u : ℂ ↦ conjL (H (conjL u)) := by
      filter_upwards [Ω.isOpen.mem_nhds hz.1] with u hu; simp [conjL, hH_conj u hu]
    have hf_eq : fderiv ℝ H z = conjL.comp ((fderiv ℝ H (starRingEnd ℂ z)).comp conjL) :=
      hloc.fderiv_eq.trans
        (conjL.hasFDerivAt.comp z ((hH_diff_pos _ hzc).hasFDerivAt.comp z conjL.hasFDerivAt)).fderiv
    have hf1 : fderiv ℝ H z 1 = starRingEnd ℂ (fderiv ℝ H (starRingEnd ℂ z) 1) := by
      rw [hf_eq]; simp [conjL]
    have hfI : fderiv ℝ H z Complex.I =
        -starRingEnd ℂ (fderiv ℝ H (starRingEnd ℂ z) Complex.I) := by
      rw [hf_eq]; simp [conjL, map_neg]
    rw [hf1, hfI]
    have hconj_pde := congr_arg (starRingEnd ℂ) (hPDE (starRingEnd ℂ z) hzc.1 hzc.2)
    simp only [map_add, map_mul, map_ofNat, Complex.conj_I, hq_conj z hz.1, hH_conj z hz.1,
      starRingEnd_self_apply] at hconj_pde
    linear_combination hconj_pde
  intro ψ hψ_c1 hψ_cpt hψ_tsupp
  let K : Set ℂ := tsupport ψ
  have hK_cpt : IsCompact K := hψ_cpt
  obtain ⟨R0, hR0⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
  set L : ℝ := max R0 0 + 1
  have hL : 0 < L := by positivity
  have hK_box : ∀ x y : ℝ, (L ≤ |x| ∨ L ≤ |y|) → (x : ℂ) + (y : ℂ) * Complex.I ∉ K := by
    intro x y hxy hmem
    have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ R0 := by
      simpa [mem_closedBall, dist_zero_right] using hR0 hmem
    have hre : |x| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    have him : |y| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    rcases hxy with hx | hy <;> linarith [le_max_left R0 0]
  have hψ_zero : ∀ z ∉ K, ψ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hfψ_zero : ∀ z ∉ K, fderiv ℝ ψ z = 0 := fun z hz ↦ by
    have hloc : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hz] with u hu; exact hψ_zero u hu
    exact hloc.fderiv_eq.trans (hasFDerivAt_const (0 : ℂ) z).fderiv
  let Fx : ℂ → ℂ := fun z ↦ fderiv ℝ ψ z 1 * H z
  let Fy : ℂ → ℂ := fun z ↦ fderiv ℝ ψ z Complex.I * H z
  let Gx : ℂ → ℂ := fun z ↦
    if 0 < z.im then ψ z * Dpos z 1 else if z.im < 0 then ψ z * Dneg z 1 else 0
  let Gy : ℂ → ℂ := fun z ↦
    if 0 < z.im then ψ z * Dpos z Complex.I else if z.im < 0 then ψ z * Dneg z Complex.I else 0
  have hFx_ci : Continuous Fx ∧ Integrable Fx volume :=
    continuous_integrable_of_continuousOn_of_supp hK_cpt hψ_tsupp
      (((hψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.mul hH_cont)
      fun z hz ↦ by simp [Fx, hfψ_zero z hz]
  have hFy_ci : Continuous Fy ∧ Integrable Fy volume :=
    continuous_integrable_of_continuousOn_of_supp hK_cpt hψ_tsupp
      (((hψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.mul hH_cont)
      fun z hz ↦ by simp [Fy, hfψ_zero z hz]
  have hψDpos_cont : ∀ v : ℂ, ContinuousOn (fun z : ℂ ↦ ψ z * Dpos z v) {z : ℂ | 0 ≤ z.im} :=
    continuousOn_mul_clm_of_supp hK_cpt hψ_tsupp hψ_c1.continuous hψ_zero hDpos_cont
  have hψDneg_cont : ∀ v : ℂ, ContinuousOn (fun z : ℂ ↦ ψ z * Dneg z v) {z : ℂ | z.im ≤ 0} :=
    continuousOn_mul_clm_of_supp hK_cpt hψ_tsupp hψ_c1.continuous hψ_zero hDneg_cont
  have hG_int : ∀ v : ℂ, Integrable (fun z : ℂ ↦
      if 0 < z.im then ψ z * Dpos z v else if z.im < 0 then ψ z * Dneg z v else 0) volume := by
    intro v
    set g : ℂ → ℂ := fun z ↦
      if 0 < z.im then ψ z * Dpos z v else if z.im < 0 then ψ z * Dneg z v else 0
    have hpos_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hneg_open : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hmeas : AEStronglyMeasurable g volume := by
      have hsub1 : {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} :=
        fun z hz ↦ show (0 : ℝ) ≤ z.im from le_of_lt (hz : (0 : ℝ) < z.im)
      have hsub2 : {z : ℂ | z.im < 0} ⊆ {z : ℂ | z.im ≤ 0} :=
        fun z hz ↦ show z.im ≤ (0 : ℝ) from le_of_lt (hz : z.im < (0 : ℝ))
      have h1 := (aestronglyMeasurable_indicator_iff (μ := volume) hpos_open.measurableSet).mpr
        (((hψDpos_cont v).mono hsub1).aestronglyMeasurable hpos_open.measurableSet)
      have h2 := (aestronglyMeasurable_indicator_iff (μ := volume) hneg_open.measurableSet).mpr
        (((hψDneg_cont v).mono hsub2).aestronglyMeasurable hneg_open.measurableSet)
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hp : 0 < z.im
      · simp [g, hp, not_lt.mpr hp.le]
      · by_cases hn : z.im < 0 <;> simp [g, hp, hn]
    obtain ⟨C1, hC1_nn, hC1⟩ := exists_norm_bound_on_compact
      (hK_cpt.inter_right (isClosed_le continuous_const Complex.continuous_im))
      ((hψDpos_cont v).mono inter_subset_right)
    obtain ⟨C2, _, hC2⟩ := exists_norm_bound_on_compact
      (hK_cpt.inter_right (isClosed_le Complex.continuous_im continuous_const))
      ((hψDneg_cont v).mono inter_subset_right)
    refine (norm_integral_le_of_lintegral_le (C := max C1 C2 * (volume K).toReal)
      (mul_nonneg (le_max_of_le_left hC1_nn) ENNReal.toReal_nonneg) hmeas ?_).1
    calc
      ∫⁻ z, ENNReal.ofReal ‖g z‖ ∂volume
        = ∫⁻ z in K, ENNReal.ofReal ‖g z‖ ∂volume :=
          lintegral_ofReal_norm_eq_setLIntegral hK_cpt.measurableSet fun z hz ↦ by
            simp [g, hψ_zero z hz]
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal (max C1 C2) ∂volume := by
          refine setLIntegral_mono' hK_cpt.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
          by_cases hp : 0 < z.im
          · simp only [g, hp, ↓reduceIte]; exact (hC1 z ⟨hz, le_of_lt hp⟩).trans (le_max_left _ _)
          · by_cases hn : z.im < 0
            · simp only [g, hp, hn, ↓reduceIte]
              exact (hC2 z ⟨hz, le_of_lt hn⟩).trans (le_max_right _ _)
            · simp only [g, hp, hn, ↓reduceIte, norm_zero]; exact le_max_of_le_left hC1_nn
      _ = ENNReal.ofReal (max C1 C2 * (volume K).toReal) := by
          rw [setLIntegral_const]
          conv_lhs => rw [← ENNReal.ofReal_toReal hK_cpt.measure_lt_top.ne]
          rw [← ENNReal.ofReal_mul (le_max_of_le_left hC1_nn)]
  have hGx_int : Integrable Gx volume := hG_int 1
  have hGy_int : Integrable Gy volume := hG_int Complex.I
  have hmp_symm :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hemb_symm := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hsymm_apply : ∀ p : ℝ × ℝ,
      Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    Complex.equivRealProd_symm_apply
  have hsupp_int : ∀ {f : ℝ → ℂ}, (∀ t : ℝ, L ≤ |t| → f t = 0) →
      ∫ t : ℝ, f t = ∫ t in (-L)..L, f t := fun hf ↦ by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hf t (by
      by_contra hlt; rw [not_le, abs_lt] at hlt; exact ht ⟨hlt.1, hlt.2.le⟩)).symm
  -- Step 1: ∫ (Fx + Gx) = 0 by Fubini (x inner, y outer) and 1D FTC on [-L, L]
  have hsum_x : ∫ z : ℂ, (Fx z + Gx z) = 0 := by
    rw [(hmp_symm.integral_comp hemb_symm (fun z : ℂ ↦ Fx z + Gx z)).symm, Measure.volume_eq_prod]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        Fx (Complex.measurableEquivRealProd.symm p) +
          Gx (Complex.measurableEquivRealProd.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb hemb_symm).mpr (hFx_ci.2.add hGx_int)
    rw [integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ 0 by rw [ae_iff]; simp] with y hy
    simp only [hsymm_apply]
    rw [hsupp_int fun x hxL ↦ by
      have hnotK := hK_box x y (Or.inl hxL); simp [Fx, Gx, hψ_zero _ hnotK, hfψ_zero _ hnotK]]
    let g_y : ℝ → ℂ := fun x ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
      H ((x : ℂ) + (y : ℂ) * Complex.I)
    have hderiv_x : ∀ x ∈ uIcc (-L) L,
        HasDerivAt g_y (Fx ((x : ℂ) + (y : ℂ) * Complex.I) +
          Gx ((x : ℂ) + (y : ℂ) * Complex.I)) x := fun x _ ↦ by
      set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
      by_cases hzΩ : z ∈ (Ω : Set ℂ)
      · have hψd := (hψ_c1.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt x hline
        rcases lt_or_gt_of_ne hy with hyn | hyp
        · have hzneg : z ∈ Ωneg := ⟨hzΩ, show z.im < 0 by simpa [z] using hyn⟩
          have hprod := hψd.mul ((hH_diff_neg z hzneg).hasFDerivAt.comp_hasDerivAt x hline)
          have heq : fderiv ℝ ψ z 1 * H z + ψ z * fderiv ℝ H z 1 = Fx z + Gx z := by
            simp [Fx, Gx, z, hyn, not_lt.mpr hyn.le, hDneg_eq z hzneg]
          exact heq ▸ hprod
        · have hzpos : z ∈ Ωpos := ⟨hzΩ, show 0 < z.im by simpa [z] using hyp⟩
          have hprod := hψd.mul ((hH_diff_pos z hzpos).hasFDerivAt.comp_hasDerivAt x hline)
          have heq : fderiv ℝ ψ z 1 * H z + ψ z * fderiv ℝ H z 1 = Fx z + Gx z := by
            simp [Fx, Gx, z, hyp, hDpos_eq z hzpos]
          exact heq ▸ hprod
      · have hzK : z ∈ Kᶜ := fun h ↦ hzΩ (hψ_tsupp h)
        have hloc0 : g_y =ᶠ[𝓝 x] 0 := by
          filter_upwards [(hK_cpt.isClosed.isOpen_compl.preimage
            (Complex.continuous_ofReal.add continuous_const)).mem_nhds hzK] with t ht
          have ht' : (t : ℂ) + (y : ℂ) * Complex.I ∉ K := ht
          change ψ ((t : ℂ) + (y : ℂ) * Complex.I) * H ((t : ℂ) + (y : ℂ) * Complex.I) = 0
          rw [hψ_zero _ ht', zero_mul]
        have heq0 : (0 : ℂ) = Fx z + Gx z := by simp [Fx, Gx, hψ_zero z hzK, hfψ_zero z hzK]
        exact heq0 ▸ (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hloc0
    have hcont_x : Continuous (fun x : ℝ ↦
        Fx ((x : ℂ) + (y : ℂ) * Complex.I) + Gx ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      have hline_cont : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      refine (hFx_ci.1.comp hline_cont).add ?_
      rcases lt_or_gt_of_ne hy with hyn | hyp
      · rw [show (fun x : ℝ ↦ Gx ((x : ℂ) + (y : ℂ) * Complex.I)) =
            fun x : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
              Dneg ((x : ℂ) + (y : ℂ) * Complex.I) 1 by
          ext x; simp [Gx, hyn, not_lt.mpr hyn.le]]
        exact (hψDneg_cont 1).comp_continuous hline_cont fun x ↦ show _ ≤ 0 by simpa using hyn.le
      · rw [show (fun x : ℝ ↦ Gx ((x : ℂ) + (y : ℂ) * Complex.I)) =
            fun x : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
              Dpos ((x : ℂ) + (y : ℂ) * Complex.I) 1 by
          ext x; simp [Gx, hyp]]
        exact (hψDpos_cont 1).comp_continuous hline_cont fun x ↦ show 0 ≤ _ by simpa using hyp.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x (hcont_x.intervalIntegrable _ _)]
    have hL1 := hψ_zero _ (hK_box L y (Or.inl (by rw [abs_of_pos hL])))
    have hL2 := hψ_zero _ (hK_box (-L) y (Or.inl (by rw [abs_neg, abs_of_pos hL])))
    dsimp only [g_y, Pi.zero_apply]; rw [hL1, hL2]; ring
  -- Step 2: ∫ (Fy + Gy) = 0 by Fubini (y inner, x outer) and 1D FTC on [-L, 0] and [0, L]
  have hsum_y : ∫ z : ℂ, (Fy z + Gy z) = 0 := by
    rw [(hmp_symm.integral_comp hemb_symm (fun z : ℂ ↦ Fy z + Gy z)).symm, Measure.volume_eq_prod]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        Fy (Complex.measurableEquivRealProd.symm p) +
          Gy (Complex.measurableEquivRealProd.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb hemb_symm).mpr (hFy_ci.2.add hGy_int)
    rw [integral_prod _ hint_prod]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hsymm_apply]
    rw [hsupp_int fun y hyL ↦ by
      have hnotK := hK_box x y (Or.inr hyL); simp [Fy, Gy, hψ_zero _ hnotK, hfψ_zero _ hnotK]]
    let h_x : ℝ → ℂ := fun y ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
      H ((x : ℂ) + (y : ℂ) * Complex.I)
    have hvline_cont : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hhx_cont : Continuous h_x :=
      (continuous_integrable_of_continuousOn_of_supp hK_cpt hψ_tsupp
        (hψ_c1.continuous.continuousOn.mul hH_cont)
        fun z hz ↦ by simp [hψ_zero z hz]).1.comp hvline_cont
    let dh_pos : ℝ → ℂ := fun y ↦ Fy ((x : ℂ) + (y : ℂ) * Complex.I) +
      ψ ((x : ℂ) + (y : ℂ) * Complex.I) * Dpos ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I
    let dh_neg : ℝ → ℂ := fun y ↦ Fy ((x : ℂ) + (y : ℂ) * Complex.I) +
      ψ ((x : ℂ) + (y : ℂ) * Complex.I) * Dneg ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I
    have hdh_pos_ii : IntervalIntegrable dh_pos volume 0 L :=
      ((hFy_ci.1.comp hvline_cont).continuousOn.add
        ((hψDpos_cont Complex.I).comp hvline_cont.continuousOn
          fun y hy ↦ show 0 ≤ _ by simpa using hy.1)).intervalIntegrable_of_Icc hL.le
    have hdh_neg_ii : IntervalIntegrable dh_neg volume (-L) 0 :=
      ((hFy_ci.1.comp hvline_cont).continuousOn.add
        ((hψDneg_cont Complex.I).comp hvline_cont.continuousOn
          fun y hy ↦ show _ ≤ 0 by simpa using hy.2)).intervalIntegrable_of_Icc (by linarith)
    have hderiv_vert : ∀ {D : ℂ → (ℂ →L[ℝ] ℂ)} {y : ℝ},
        ((x : ℂ) + (y : ℂ) * Complex.I ∈ (Ω : Set ℂ) →
          DifferentiableAt ℝ H ((x : ℂ) + (y : ℂ) * Complex.I) ∧
            D ((x : ℂ) + (y : ℂ) * Complex.I) = fderiv ℝ H ((x : ℂ) + (y : ℂ) * Complex.I)) →
        HasDerivAt h_x (Fy ((x : ℂ) + (y : ℂ) * Complex.I) +
          ψ ((x : ℂ) + (y : ℂ) * Complex.I) * D ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) y := by
      intro D y hD
      set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hline : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
      by_cases hzΩ : z ∈ (Ω : Set ℂ)
      · obtain ⟨hHd, hDeq⟩ := hD hzΩ
        have hprod := ((hψ_c1.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt y
          hline).mul (hHd.hasFDerivAt.comp_hasDerivAt y hline)
        have heq : fderiv ℝ ψ z Complex.I * H z + ψ z * fderiv ℝ H z Complex.I =
            Fy z + ψ z * D z Complex.I := by simp [Fy, hDeq]
        exact heq ▸ hprod
      · have hzK : z ∈ Kᶜ := fun h ↦ hzΩ (hψ_tsupp h)
        have hloc0 : h_x =ᶠ[𝓝 y] 0 := by
          filter_upwards [(hK_cpt.isClosed.isOpen_compl.preimage hvline_cont).mem_nhds hzK]
            with t ht
          have ht' : (x : ℂ) + (t : ℂ) * Complex.I ∉ K := ht
          change ψ ((x : ℂ) + (t : ℂ) * Complex.I) * H ((x : ℂ) + (t : ℂ) * Complex.I) = 0
          rw [hψ_zero _ ht', zero_mul]
        have heq0 : (0 : ℂ) = Fy z + ψ z * D z Complex.I := by
          simp [Fy, hψ_zero z hzK, hfψ_zero z hzK]
        exact heq0 ▸ (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hloc0
    have hderiv_pos : ∀ y ∈ Ioo (0 : ℝ) L, HasDerivAt h_x (dh_pos y) y := fun y hy ↦
      hderiv_vert fun hzΩ ↦
        have hzpos : (x : ℂ) + (y : ℂ) * Complex.I ∈ Ωpos := ⟨hzΩ, show 0 < _ by simpa using hy.1⟩
        ⟨hH_diff_pos _ hzpos, hDpos_eq _ hzpos⟩
    have hderiv_neg : ∀ y ∈ Ioo (-L) (0 : ℝ), HasDerivAt h_x (dh_neg y) y := fun y hy ↦
      hderiv_vert fun hzΩ ↦
        have hzneg : (x : ℂ) + (y : ℂ) * Complex.I ∈ Ωneg := ⟨hzΩ, show _ < 0 by simpa using hy.2⟩
        ⟨hH_diff_neg _ hzneg, hDneg_eq _ hzneg⟩
    have hae_neg : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc (-L) 0 →
        Fy ((x : ℂ) + (y : ℂ) * Complex.I) + Gy ((x : ℂ) + (y : ℂ) * Complex.I) = dh_neg y := by
      filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ 0 by rw [ae_iff]; simp] with y hy0 hy
      rw [uIoc_of_le (by linarith)] at hy
      have hyn : y < 0 := lt_of_le_of_ne hy.2 hy0
      simp [Gy, dh_neg, hyn, not_lt.mpr hyn.le]
    have hae_pos : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc 0 L →
        Fy ((x : ℂ) + (y : ℂ) * Complex.I) + Gy ((x : ℂ) + (y : ℂ) * Complex.I) = dh_pos y :=
      Filter.Eventually.of_forall fun y hy ↦ by
        rw [uIoc_of_le hL.le] at hy; simp [Gy, dh_pos, hy.1]
    have hii_neg : IntervalIntegrable (fun y : ℝ ↦
        Fy ((x : ℂ) + (y : ℂ) * Complex.I) + Gy ((x : ℂ) + (y : ℂ) * Complex.I)) volume (-L) 0 :=
      hdh_neg_ii.congr_ae (by
        filter_upwards [ae_restrict_of_ae hae_neg, ae_restrict_mem measurableSet_uIoc] with y hy hm
        exact (hy hm).symm)
    have hii_pos : IntervalIntegrable (fun y : ℝ ↦
        Fy ((x : ℂ) + (y : ℂ) * Complex.I) + Gy ((x : ℂ) + (y : ℂ) * Complex.I)) volume 0 L :=
      hdh_pos_ii.congr_ae (by
        filter_upwards [ae_restrict_of_ae hae_pos, ae_restrict_mem measurableSet_uIoc] with y hy hm
        exact (hy hm).symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals hii_neg hii_pos,
      intervalIntegral.integral_congr_ae hae_neg, intervalIntegral.integral_congr_ae hae_pos,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        hhx_cont.continuousOn hderiv_neg hdh_neg_ii,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
        hhx_cont.continuousOn hderiv_pos hdh_pos_ii]
    have hL1 := hψ_zero _ (hK_box x L (Or.inr (by rw [abs_of_pos hL])))
    have hL2 := hψ_zero _ (hK_box x (-L) (Or.inr (by rw [abs_neg, abs_of_pos hL])))
    dsimp only [h_x, Pi.zero_apply]; rw [hL1, hL2]; ring
  -- Step 3: Combine hsum_x + I * hsum_y = 0 and identify Gx + I * Gy = 2 * ψ * q * H a.e.
  have hcomb :
      (∫ z : ℂ, (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) * H z) +
        ∫ z : ℂ, (Gx z + Complex.I * Gy z) = 0 := by
    have h1 : (∫ z : ℂ, (Fx z + Gx z)) + Complex.I * (∫ z : ℂ, (Fy z + Gy z)) = 0 := by
      rw [hsum_x, hsum_y, mul_zero, add_zero]
    rw [integral_add hFx_ci.2 hGx_int, integral_add hFy_ci.2 hGy_int] at h1
    have h2 :
        ∫ z : ℂ, (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) * H z =
          (∫ z : ℂ, Fx z) + Complex.I * ∫ z : ℂ, Fy z := by
      rw [← integral_const_mul, ← integral_add hFx_ci.2 (hFy_ci.2.const_mul Complex.I)]
      congr 1; ext z; simp only [Fx, Fy]; ring
    have h3 :
        ∫ z : ℂ, (Gx z + Complex.I * Gy z) = (∫ z : ℂ, Gx z) + Complex.I * ∫ z : ℂ, Gy z := by
      rw [← integral_const_mul, ← integral_add hGx_int (hGy_int.const_mul Complex.I)]
    rw [h2, h3]; linear_combination h1
  have hae_pde : (fun z : ℂ ↦ Gx z + Complex.I * Gy z) =ᵐ[volume]
      fun z : ℂ ↦ 2 * (ψ z * q z * H z) := by
    filter_upwards [show ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 by rw [ae_iff]; simpa using volume_im_eq_zero]
      with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rcases lt_or_gt_of_ne hz with hzn | hzp
      · have hzneg : z ∈ Ωneg := ⟨hzΩ, hzn⟩
        simp only [Gx, Gy, not_lt.mpr hzn.le, hzn, ↓reduceIte, hDneg_eq z hzneg]
        linear_combination ψ z * hPDE_neg z hzneg
      · have hzpos : z ∈ Ωpos := ⟨hzΩ, hzp⟩
        simp only [Gx, Gy, hzp, ↓reduceIte, hDpos_eq z hzpos]
        linear_combination ψ z * hPDE z hzΩ hzp
    · simp [Gx, Gy, hψ_zero z (fun h ↦ hzΩ (hψ_tsupp h))]
  rw [integral_congr_ae hae_pde, integral_const_mul] at hcomb
  linear_combination hcomb

end

end PaperLib.PDE
