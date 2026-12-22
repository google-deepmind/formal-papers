/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedHardyStein

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Composition Operators and Sharp Norm Bounds on Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$

Constructs bounded composition operators `Complex.DiskWeightedBergmanSpace.compOp p α hφ hmaps` on
`Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$) for any holomorphic
self-map `φ` of the open unit disc `Metric.ball (0: ℂ) 1`, and proves both sharp two-sided
operator-norm bounds:
$$
  \left(\frac{1}{1 - |\varphi(0)|^2}\right)^{(\alpha + 2)/p}
  \le \|C_\varphi\|_{A_\alpha^p \to A_\alpha^p}
  \le \left(\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}\right)^{(\alpha + 2)/p}.
$$

## Main declarations

* `Complex.circleAverage_norm_rpow_comp_le_of_apply_zero`:
  radial-mean Littlewood subordination inequality for holomorphic self-maps fixing the origin.
* `Complex.DiskWeightedBergmanSpace.memLp_comp`,
  `Complex.DiskWeightedBergmanSpace.compOp`, `Complex.DiskWeightedBergmanSpace.compOp_def`,
  `Complex.DiskWeightedBergmanSpace.compOp_apply_of_mem`,
  `Complex.DiskWeightedBergmanSpace.compOp_apply_of_notMem`,
  `Complex.DiskWeightedBergmanSpace.compOp_id`,
  `Complex.DiskWeightedBergmanSpace.compOp_comp`:
  bounded composition operator $C_\varphi: A_\alpha^p(\mathbb{D}) \to A_\alpha^p(\mathbb{D})$ via
  Möbius precomposition to reduce to $\varphi(0) = 0$, followed by Littlewood radial-mean
  subordination and exact Möbius-weight evaluation.
* `Complex.DiskWeightedBergmanSpace.compTestKernel`,
  `Complex.DiskWeightedBergmanSpace.compTestKernel_def`,
  `Complex.DiskWeightedBergmanSpace.compTestKernel_apply_of_mem`,
  `Complex.DiskWeightedBergmanSpace.compTestKernel_apply_of_notMem`,
  `Complex.DiskWeightedBergmanSpace.norm_compTestKernel`:
  normalized reproducing-kernel test family
  $k_{a, p, \alpha}(z) = (\alpha + 1)^{1/p} (1 - |a|^2)^{(\alpha + 2)/p}
  (1 - \bar a z)^{-2(\alpha + 2)/p}$ of unit norm in $A_\alpha^p(\mathbb{D})$.
* `Complex.DiskWeightedBergmanSpace.norm_compOp_le`,
  `Complex.DiskWeightedBergmanSpace.le_norm_compOp`,
  `Complex.DiskWeightedBergmanSpace.norm_compOp_bounds`,
  `Complex.DiskWeightedBergmanSpace.norm_compOp_eq_one_of_apply_zero`:
  sharp upper and lower operator-norm bounds and isometric
  specialization at $\varphi(0) = 0$.

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

/-! ### 1. Littlewood Subordination for Origin-Fixing Self-Maps and Möbius Reduction -/

section Subordination

private lemma harmonicOnNhd_comp_analytic {u : ℂ → ℝ} {φ : ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hu : HarmonicOnNhd u V) (hφ : DifferentiableOn ℂ φ U)
    (hU : IsOpen U) (hmap : MapsTo φ U V) : HarmonicOnNhd (u ∘ φ) U := fun z hz ↦ by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hV (φ z) (hmap hz)
  obtain ⟨F, hF_an, hF_re⟩ := (hu.mono hbr).exists_analyticOnNhd_ball_re_eq (z := φ z) (R := r)
  have hφ_an : AnalyticAt ℂ φ z := hφ.analyticAt (hU.mem_nhds hz)
  refine (harmonicAt_congr_nhds ?_).mpr ((hF_an (φ z) (mem_ball_self hr)).comp hφ_an).harmonicAt_re
  filter_upwards [hφ_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with w hw
  exact (hF_re hw).symm

private lemma norm_rpow_le_planarPoissonIntegral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p R : ℝ} (hp : 1 ≤ p)
    (hR0 : 0 < R) (hR1 : R < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ‖f w‖ ^ p ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) 0 R w := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hfcl : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
    ⟨hf.mono (ball_subset_ball hR1.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR1))⟩
  let K : ℝ → ℝ := fun θ ↦ poissonKernel 0 w (circleMap 0 R θ)
  let F : ℝ → ℂ := fun θ ↦ f (circleMap 0 R θ)
  have hmem_sph : ∀ θ : ℝ, circleMap 0 R θ ∈ sphere (0 : ℂ) |R| :=
    fun θ ↦ circleMap_mem_sphere' 0 R θ
  have hmem_ball : ∀ θ : ℝ, circleMap 0 R θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hR0.le,
      norm_exp_ofReal_mul_I, mul_one]; exact hR1
  have hK_nn : ∀ θ : ℝ, 0 ≤ K θ := fun θ ↦ TauCeti.poissonKernel_nonneg (by
    rw [sub_zero, sub_zero, circleMap_zero, norm_mul, Complex.norm_of_nonneg hR0.le,
      norm_exp_ofReal_mul_I, mul_one]; exact (mem_ball_zero_iff.mp hw).le)
  have hK_cont : Continuous K :=
    (TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_of_pos hR0] using sphere_disjoint_ball) hw)).comp_continuous
      (continuous_circleMap 0 R) hmem_sph
  have hF_cont : Continuous F :=
    hf.continuousOn.comp_continuous (continuous_circleMap 0 R) hmem_ball
  let μ₀ : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))
  let μ : Measure ℝ := μ₀.withDensity (fun θ ↦ ENNReal.ofReal (K θ))
  have hK_int₀ : Integrable K μ₀ :=
    ((hK_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK_int₀ (Eventually.of_forall hK_nn)]
    have hK_avg : ∫ θ, K θ ∂μ₀ = Real.circleAverage (poissonKernel 0 w) 0 R := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
        Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hK_avg, TauCeti.circleAverage_poissonKernel (by simpa [abs_of_pos hR0] using hw),
      ENNReal.ofReal_one]⟩
  have hfw_eq : f w = ∫ θ, F θ ∂μ := by
    rw [← hfcl.circleAverage_poissonKernel_smul hw,
      integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
      dsimp only [Pi.smul_apply, K, F]; rw [ENNReal.toReal_ofReal (hK_nn θ)]; rfl
  have hF1 : Integrable (fun θ ↦ ‖F θ‖) μ := by
    rw [integrable_withDensity_iff_integrable_smul' hK_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact ((((hK_cont.smul hF_cont.norm).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun θ ↦ by
        dsimp only [Pi.smul_apply]; rw [ENNReal.toReal_ofReal (hK_nn θ)]; rfl)
  have hFp : Integrable (fun θ ↦ ‖F θ‖ ^ p) μ := by
    rw [integrable_withDensity_iff_integrable_smul' hK_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact ((((hK_cont.smul (hF_cont.norm.rpow_const fun _ ↦
        Or.inr hp0.le)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun θ ↦ by
        dsimp only [Pi.smul_apply]; rw [ENNReal.toReal_ofReal (hK_nn θ)]; rfl)
  have hjensen := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p) hF1 hFp
  refine ((Real.rpow_le_rpow (norm_nonneg _) (hfw_eq ▸ norm_integral_le_integral_norm _)
    hp0.le).trans hjensen).trans_eq ?_
  rw [TauCeti.planarPoissonIntegral_def,
    integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
    Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
    dsimp only [Pi.smul_apply, K, F]; rw [ENNReal.toReal_ofReal (hK_nn θ)]; rfl

/-- **Circle-average Littlewood subordination for origin-fixing self-maps of $\mathbb{D}$.**
If $f$ and $\psi$ are holomorphic on `Metric.ball (0 : ℂ) 1` with $\psi(\mathbb{D}) \subseteq
\mathbb{D}$ and $\psi(0) = 0$, then for every $1 \le p$ and $0 < r < 1$,
$$\mathrm{circleAverage}\ (\|(f \circ \psi) \cdot\|^p)\ 0\ r
  \le \mathrm{circleAverage}\ (\|f \cdot\|^p)\ 0\ r.$$ -/
theorem circleAverage_norm_rpow_comp_le_of_apply_zero {f ψ : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hmaps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hψ0 : ψ 0 = 0) {p r : ℝ} (hp : 1 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖f (ψ z)‖ ^ p) 0 r ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hschwarz : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ ‖z‖ := fun z hz ↦
    Complex.norm_le_norm_of_mapsTo_ball hψ
      (fun w hw ↦ ball_subset_closedBall (hmaps hw)) hψ0 (mem_ball_zero_iff.mp hz)
  let Rseq : ℕ → ℝ := fun n ↦ r + (1 - r) / (2 * ((n : ℝ) + 2))
  have hR_mem : ∀ n : ℕ, Rseq n ∈ Ioo r ((r + 1) / 2) := fun n ↦ by
    dsimp only [Rseq]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpos : 0 < (1 - r) / (2 * ((n : ℝ) + 2)) := div_pos (sub_pos.mpr hr1) (by positivity)
    have hlt : (1 - r) / (2 * ((n : ℝ) + 2)) < (1 - r) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [sub_pos.mpr hr1]
    exact ⟨by linarith, by linarith⟩
  have hR_tend : Tendsto Rseq atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 - r) / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds).const_mul_atTop
          two_pos)
    simpa [Rseq] using tendsto_const_nhds.add h0
  have havg_R : ∀ n : ℕ, Real.circleAverage (fun z ↦ ‖f (ψ z)‖ ^ p) 0 r ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (Rseq n) := fun n ↦ by
    set R := Rseq n
    have hrR : r < R := (hR_mem n).1
    have hR_mid : R < (r + 1) / 2 := (hR_mem n).2
    have hR1 : R < 1 := by linarith
    have hR0 : 0 < R := hr0.trans hrR
    let s : ℝ := (r + R) / 2
    have hrs : r < s := by dsimp [s]; linarith
    have hsR : s < R := by dsimp [s]; linarith
    have hs1 : s < 1 := hsR.trans hR1
    have hψ_ball : ∀ z ∈ ball (0 : ℂ) s, ψ z ∈ ball (0 : ℂ) R := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      exact (hschwarz z (ball_subset_ball hs1.le hz)).trans_lt
        ((mem_ball_zero_iff.mp hz).trans hsR)
    have hsph_ball : sphere (0 : ℂ) |R| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hR0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hR1)
    let u : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) 0 R
    have hu_harm : HarmonicOnNhd u (ball (0 : ℂ) R) :=
      (TauCeti.harmonicOnNhd_planarPoissonIntegral
        (((hf.continuousOn.mono hsph_ball).norm.rpow_const
          fun _ _ ↦ Or.inr hp0.le).circleIntegrable')).mono
        (Set.disjoint_right.mp (by simpa [abs_of_pos hR0] using sphere_disjoint_ball))
    have huψ_harm : HarmonicOnNhd (u ∘ ψ) (closedBall (0 : ℂ) |r|) :=
      (harmonicOnNhd_comp_analytic isOpen_ball hu_harm (hψ.mono (ball_subset_ball hs1.le))
        isOpen_ball hψ_ball).mono (closedBall_subset_ball (by rw [abs_of_pos hr0]; exact hrs))
    have hsub_sph : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) s := by
      rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hrs)
    have havg_le : Real.circleAverage (fun z ↦ ‖f (ψ z)‖ ^ p) 0 r ≤
        Real.circleAverage (u ∘ ψ) 0 r :=
      Real.circleAverage_mono
        ((((hf.continuousOn.comp (hψ.continuousOn.mono (ball_subset_ball hs1.le))
          fun z hz ↦ hmaps (ball_subset_ball hs1.le hz)).norm.rpow_const
          fun _ _ ↦ Or.inr hp0.le).mono hsub_sph).circleIntegrable')
        (huψ_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable' fun z hz ↦
        norm_rpow_le_planarPoissonIntegral hf hp hR0 hR1 (hψ_ball z (hsub_sph hz))
    have hmval : Real.circleAverage (u ∘ ψ) 0 r = u (ψ 0) := by
      simpa using InnerProductSpace.HarmonicOnNhd.circleAverage_eq huψ_harm
    have hu0 : u 0 = Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 R := by
      rw [show u 0 = TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) 0 R 0 from rfl,
        TauCeti.planarPoissonIntegral_def]
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR0] using hζ
      simp [poissonKernel_def, hζR, hR0.ne']
    rw [hmval, hψ0, hu0] at havg_le
    exact havg_le
  -- Pass `n → ∞` (`Rseq n → r`) by dominated convergence on `Ioc 0 (2 * π)`
  have havg_tend : Tendsto (fun n : ℕ ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (Rseq n))
      atTop (𝓝 (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)) := by
    let r_hi : ℝ := (r + 1) / 2
    have hr_hi1 : r_hi < 1 := by dsimp [r_hi]; linarith
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r_hi).exists_bound_of_continuousOn
      ((hf.continuousOn.mono (closedBall_subset_ball hr_hi1)).norm.rpow_const
        fun _ _ ↦ Or.inr hp0.le)
    simp only [Real.circleAverage_def, smul_eq_mul]
    refine Tendsto.const_mul _ ?_
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ?_) (integrable_const M)
      (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun θ ↦ ?_)
    · have hc : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 (Rseq n) θ)‖ ^ p) := by
        have hfc : Continuous (fun θ : ℝ ↦ f (circleMap 0 (Rseq n) θ)) :=
          hf.continuousOn.comp_continuous (continuous_circleMap 0 (Rseq n)) fun θ ↦ by
            have hRn_pos : 0 < Rseq n := hr0.trans (hR_mem n).1
            have hRn_lt1 : Rseq n < 1 := (hR_mem n).2.trans hr_hi1
            rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hRn_pos.le,
              norm_exp_ofReal_mul_I, mul_one]
            exact hRn_lt1
        exact hfc.norm.rpow_const fun _ ↦ Or.inr hp0.le
      exact hc.aestronglyMeasurable
    · have hRn_pos : 0 < Rseq n := hr0.trans (hR_mem n).1
      have hmem : circleMap 0 (Rseq n) θ ∈ closedBall (0 : ℂ) r_hi := by
        rw [mem_closedBall_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hRn_pos.le,
          norm_exp_ofReal_mul_I, mul_one]
        exact (hR_mem n).2.le
      exact hM _ hmem
    · have hcm_tend : Tendsto (fun n : ℕ ↦ circleMap 0 (Rseq n) θ) atTop
          (𝓝 (circleMap 0 r θ)) := by
        simp only [circleMap_zero]
        exact (Complex.continuous_ofReal.tendsto r |>.comp hR_tend).mul tendsto_const_nhds
      have hcm_in : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
          norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      exact ((hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hcm_in)).norm.rpow_const
        (Or.inr hp0.le)).tendsto.comp hcm_tend
  exact ge_of_tendsto havg_tend (Eventually.of_forall havg_R)

private lemma one_sub_norm_sq_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]

private lemma one_sub_norm_moebius_sq {a w : ℂ} (hden : 1 - (starRingEnd ℂ) a * w ≠ 0) :
    1 - ‖(w - a) / (1 - (starRingEnd ℂ) a * w)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_pos.ne']
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im]
  ring

private lemma one_sub_conj_mul_mem_slitPlane {a w : ℂ} (ha : ‖a‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) :
    1 - (starRingEnd ℂ) a * w ∈ slitPlane := by
  refine Or.inl ?_
  have hmul : ‖(starRingEnd ℂ) a * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg w, mem_ball_zero_iff.mp hw]
  have hre := Complex.re_le_norm ((starRingEnd ℂ) a * w)
  simp only [sub_re, one_re]; linarith

private lemma lintegral_comp_weightedDiskAreaMeasure_le_moebius {p α : ℝ} (hp0 : 0 < p)
    {g ψ φ : ℂ → ℂ} (f : DiskWeightedBergmanSpace p α)
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hψ0 : ψ 0 = 0) (hp : 1 ≤ p)
    (hcomp : ∀ z ∈ ball (0 : ℂ) 1, g (ψ z) = f (φ z)) :
    ∫⁻ z, ‖f (φ z)‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
      ∫⁻ w, ‖g w‖ₑ ^ p ∂weightedDiskAreaMeasure α := by
  let fφ₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator (f ∘ φ)
  let g₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator g
  have hfφ₀_meas : Measurable fφ₀ := by
    classical
    have hm := (f.differentiableOn.comp hφ hmaps).continuousOn.measurable_piecewise (g := 0)
      continuousOn_const isOpen_ball.measurableSet
    rwa [piecewise_eq_indicator] at hm
  have hg₀_meas : Measurable g₀ := by
    classical
    have hm := hg_diff.continuousOn.measurable_piecewise (g := 0)
      continuousOn_const isOpen_ball.measurableSet
    rwa [piecewise_eq_indicator] at hm
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  have hc1 : ∫⁻ z, ‖f (φ z)‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ∫⁻ z, ‖fφ₀ z‖ₑ ^ p ∂weightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      simp [fφ₀, hz])
  have hc2 : ∫⁻ w, ‖g w‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ∫⁻ w, ‖g₀ w‖ₑ ^ p ∂weightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun w hw ↦ by
      simp [g₀, hw])
  rw [hc1, hc2, weightedDiskAreaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
      (hfφ₀_meas.eNorm.pow_const p).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
      (hg₀_meas.eNorm.pow_const p).aemeasurable]
  change (∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * ‖fφ₀ z‖ₑ ^ p ∂diskAreaMeasure) ≤
    ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α) * ‖g₀ w‖ₑ ^ p ∂diskAreaMeasure
  have hm1 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * ‖fφ₀ z‖ₑ ^ p) :=
    hw_meas.mul (hfφ₀_meas.eNorm.pow_const p)
  have hm2 : Measurable (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α) * ‖g₀ w‖ₑ ^ p) :=
    hw_meas.mul (hg₀_meas.eNorm.pow_const p)
  rw [lintegral_diskAreaMeasure_eq_polar _ hm1, lintegral_diskAreaMeasure_eq_polar _ hm2]
  refine mul_le_mul_of_nonneg_left
    (setLIntegral_mono' measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_) zero_le
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
    rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
  have hcm_in : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, hcm_norm θ]; exact hr1
  have h1r_nn : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
  have hθ_eq : ∀ h_ind h_raw : ℂ → ℂ, ContinuousOn h_raw (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, h_ind z = h_raw z) →
      ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖h_ind (circleMap 0 r θ)‖ₑ ^ p =
        ENNReal.ofReal
          ((1 - r ^ 2) ^ α * (2 * π * Real.circleAverage (fun z ↦ ‖h_raw z‖ ^ p) 0 r)) := by
    intro h_ind h_raw hraw_cont h_agree
    have hcm_c : Continuous (fun θ : ℝ ↦ ‖h_raw (circleMap 0 r θ)‖ ^ p) :=
      (hraw_cont.comp_continuous (continuous_circleMap 0 r) hcm_in).norm.rpow_const
        fun _ ↦ Or.inr hp0.le
    have hcongr : ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖h_ind (circleMap 0 r θ)‖ₑ ^ p =
        ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ((1 - r ^ 2) ^ α * ‖h_raw (circleMap 0 r θ)‖ ^ p) :=
      setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        rw [hcm_norm θ, h_agree _ (hcm_in θ), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← ENNReal.ofReal_mul h1r_nn]
    have hint_θ : IntegrableOn
        (fun θ : ℝ ↦ (1 - r ^ 2) ^ α * ‖h_raw (circleMap 0 r θ)‖ ^ p) (Ioo (-π) π) volume :=
      (((continuous_const.mul hcm_c).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_θ
      (Eventually.of_forall fun θ ↦ mul_nonneg h1r_nn (Real.rpow_nonneg (norm_nonneg _) _)),
      integral_const_mul]
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖h_raw (circleMap 0 r θ)‖ ^ p) (2 * π) :=
      fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]
    have hshift := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hshift
    have hIoo_eq : ∫ θ in Ioo (-π) π, ‖h_raw (circleMap 0 r θ)‖ ^ p =
        2 * π * Real.circleAverage (fun z ↦ ‖h_raw z‖ ^ p) 0 r := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        hshift, Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [hIoo_eq]
  rw [hθ_eq fφ₀ (g ∘ ψ) (hg_diff.comp hψ_diff hψ_maps).continuousOn
      (fun z hz ↦ by simp [fφ₀, hz, hcomp z hz]),
    hθ_eq g₀ g hg_diff.continuousOn (fun z hz ↦ by simp [g₀, hz])]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le) h1r_nn)
  exact circleAverage_norm_rpow_comp_le_of_apply_zero hg_diff hψ_diff hψ_maps hψ0 hp hr0 hr1

private lemma lintegral_weightedDiskAreaMeasure_moebius_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {b : ℂ} (hb_lt : ‖b‖ < 1) :
    let τ : ℂ → ℂ := fun w ↦ (w - (-b)) / (1 - (starRingEnd ℂ) (-b) * w)
    ∫⁻ w, ‖f (τ w)‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
      ENNReal.ofReal (((1 + ‖b‖) / (1 - ‖b‖)) ^ (α + 2) * ‖f‖ ^ p) := by
  intro τ
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα : -1 < α := Fact.out
  have hα2 : 0 < α + 2 := by linarith
  have h1b_pos : 0 < 1 - ‖b‖ := sub_pos.mpr hb_lt
  have h1bsq_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  let a : ℂ := -b
  have ha_lt : ‖a‖ < 1 := by simpa [a] using hb_lt
  let σ : ℂ → ℂ := fun u ↦ (u - b) / (1 - (starRingEnd ℂ) b * u)
  have hτ_diff : DifferentiableOn ℂ τ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hτ_maps : MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hτ_bij : BijOn τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    refine ⟨hτ_maps, (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn, ?_⟩
    intro u hu
    refine ⟨σ u, TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hb_lt hu, ?_⟩
    simpa [τ, σ, a] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := b) hb_lt hu
  let g : ℂ → ℂ := f ∘ τ
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := f.differentiableOn.comp hτ_diff hτ_maps
  let g₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator g
  have hg₀_meas : Measurable g₀ := by
    classical
    have hm := hg_diff.continuousOn.measurable_piecewise (g := 0)
      continuousOn_const isOpen_ball.measurableSet
    rwa [piecewise_eq_indicator] at hm
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  let h_u : ℂ → ℝ := fun u ↦ ‖f u‖ ^ p * (1 - ‖u‖ ^ 2) ^ α
  have hh_u_int : Integrable h_u diskAreaMeasure :=
    (integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun u _ ↦ by dsimp only [h_u, smul_eq_mul]; ring)
  have hh_u_eq : ∫ u, h_u u ∂diskAreaMeasure = ‖f‖ ^ p :=
    (DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure f).symm
  have hτ_at : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ τ w :=
    fun w hw ↦ hτ_diff.differentiableAt (isOpen_ball.mem_nhds hw)
  have hh_pull_int : Integrable (fun w ↦ h_u (τ w) * ‖deriv τ w‖ ^ 2) diskAreaMeasure := by
    rw [integrable_diskAreaMeasure_iff] at hh_u_int ⊢
    rw [← hτ_bij.image_eq] at hh_u_int
    exact ((TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hτ_at
      isOpen_ball.measurableSet hτ_bij.injOn h_u).mp hh_u_int).congr_fun
      (fun w _ ↦ by simp [smul_eq_mul, mul_comm]) isOpen_ball.measurableSet
  have hh_pull_eq : ∫ w, h_u (τ w) * ‖deriv τ w‖ ^ 2 ∂diskAreaMeasure = ‖f‖ ^ p := by
    rw [← hh_u_eq, integral_diskAreaMeasure_eq, integral_diskAreaMeasure_eq]
    congr 1; conv_rhs => rw [← hτ_bij.image_eq]
    rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hτ_at
      isOpen_ball.measurableSet hτ_bij.injOn]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ by simp [smul_eq_mul, mul_comm]
  let M_b : ℝ := ((1 + ‖b‖) / (1 - ‖b‖)) ^ (α + 2)
  have hM_b_nn : 0 ≤ M_b := Real.rpow_nonneg (div_nonneg (by positivity) h1b_pos.le) _
  have hpt_bound : ∀ w ∈ ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) ^ α * ‖g w‖ ^ p ≤ M_b * (h_u (τ w) * ‖deriv τ w‖ ^ 2) := fun w hw ↦ by
    have hden_ne : 1 - (starRingEnd ℂ) a * w ≠ 0 :=
      slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane ha_lt hw)
    have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * w‖ := norm_pos_iff.mpr hden_ne
    have hden_sq_pos : 0 < ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := sq_pos_of_pos hden_pos
    have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hw
    have hτ_1sq : 1 - ‖τ w‖ ^ 2 =
        (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := by
      dsimp only [τ]; rw [one_sub_norm_moebius_sq hden_ne]; simp [a]
    have hderiv_τ : ‖deriv τ w‖ = (1 - ‖b‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := by
      rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula a w hden_ne).deriv, norm_div, norm_pow]
      congr 1
      have hab : (starRingEnd ℂ) a * a = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp [a, Complex.conj_mul']
      rw [hab, show (1 : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1bsq_pos.le]
    have hw_weight_eq : (1 - ‖w‖ ^ 2) ^ α =
        ((‖1 - (starRingEnd ℂ) a * w‖ ^ 2 / (1 - ‖b‖ ^ 2)) ^ (α + 2)) *
          ((1 - ‖τ w‖ ^ 2) ^ α * ‖deriv τ w‖ ^ 2) := by
      rw [hτ_1sq, hderiv_τ,
        Real.div_rpow hden_sq_pos.le h1bsq_pos.le,
        Real.div_rpow (mul_nonneg h1bsq_pos.le h1w_pos.le) hden_sq_pos.le,
        Real.mul_rpow h1bsq_pos.le h1w_pos.le, div_pow,
        Real.rpow_add hden_sq_pos, Real.rpow_two,
        Real.rpow_add h1bsq_pos, Real.rpow_two]
      have hd1 : (‖1 - (starRingEnd ℂ) a * w‖ ^ 2) ^ α ≠ 0 :=
        (Real.rpow_pos_of_pos hden_sq_pos _).ne'
      have hb1 : (1 - ‖b‖ ^ 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1bsq_pos _).ne'
      field_simp [hd1, hb1, hden_sq_pos.ne', h1bsq_pos.ne']
    have hden_le : ‖1 - (starRingEnd ℂ) a * w‖ ≤ 1 + ‖b‖ := by
      calc ‖1 - (starRingEnd ℂ) a * w‖
          ≤ ‖(1 : ℂ)‖ + ‖(starRingEnd ℂ) a * w‖ := norm_sub_le _ _
        _ = 1 + ‖b‖ * ‖w‖ := by simp [a]
        _ ≤ 1 + ‖b‖ * 1 := by gcongr; exact (mem_ball_zero_iff.mp hw).le
        _ = 1 + ‖b‖ := by ring
    have hquot_le : ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 / (1 - ‖b‖ ^ 2) ≤ (1 + ‖b‖) / (1 - ‖b‖) := by
      have hsq_le : ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 ≤ (1 + ‖b‖) ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hden_le 2
      calc ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 / (1 - ‖b‖ ^ 2)
          ≤ (1 + ‖b‖) ^ 2 / (1 - ‖b‖ ^ 2) := div_le_div_of_nonneg_right hsq_le h1bsq_pos.le
        _ = ((1 + ‖b‖) * (1 + ‖b‖)) / ((1 + ‖b‖) * (1 - ‖b‖)) := by ring_nf
        _ = (1 + ‖b‖) / (1 - ‖b‖) := mul_div_mul_left _ _ (by positivity)
    have hrpow_le : (‖1 - (starRingEnd ℂ) a * w‖ ^ 2 / (1 - ‖b‖ ^ 2)) ^ (α + 2) ≤ M_b :=
      Real.rpow_le_rpow (div_nonneg hden_sq_pos.le h1bsq_pos.le) hquot_le hα2.le
    rw [hw_weight_eq]
    have h1τ : 0 ≤ (1 - ‖τ w‖ ^ 2) ^ α :=
      Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem_ball (hτ_maps hw)).le _
    calc ((‖1 - (starRingEnd ℂ) a * w‖ ^ 2 / (1 - ‖b‖ ^ 2)) ^ (α + 2)) *
            ((1 - ‖τ w‖ ^ 2) ^ α * ‖deriv τ w‖ ^ 2) * ‖g w‖ ^ p
        ≤ M_b * ((1 - ‖τ w‖ ^ 2) ^ α * ‖deriv τ w‖ ^ 2) * ‖g w‖ ^ p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrpow_le (mul_nonneg h1τ (sq_nonneg _)))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = M_b * (h_u (τ w) * ‖deriv τ w‖ ^ 2) := by dsimp [h_u, g]; ring
  have hc_g : ∫⁻ w, ‖g w‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α * ‖g w‖ ^ p) ∂diskAreaMeasure := by
    have hc0 : ∫⁻ w, ‖g w‖ₑ ^ p ∂weightedDiskAreaMeasure α =
        ∫⁻ w, ‖g₀ w‖ₑ ^ p ∂weightedDiskAreaMeasure α :=
      lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun w hw ↦ by simp [g₀, hw])
    rw [hc0, weightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        (hg₀_meas.eNorm.pow_const p).aemeasurable]
    refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ ?_)
    dsimp only [Pi.mul_apply]
    have h1w_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ α :=
      Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem_ball hw).le _
    rw [show g₀ w = g w from indicator_of_mem hw g, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← ENNReal.ofReal_mul h1w_nn]
  change ∫⁻ w, ‖g w‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤ _
  rw [hc_g]
  calc ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α * ‖g w‖ ^ p) ∂diskAreaMeasure
      ≤ ∫⁻ w, ENNReal.ofReal (M_b * (h_u (τ w) * ‖deriv τ w‖ ^ 2)) ∂diskAreaMeasure :=
        lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦
          ENNReal.ofReal_le_ofReal (hpt_bound w hw))
    _ = ENNReal.ofReal (∫ w, M_b * (h_u (τ w) * ‖deriv τ w‖ ^ 2) ∂diskAreaMeasure) := by
        refine (ofReal_integral_eq_lintegral_ofReal (hh_pull_int.const_mul M_b) ?_).symm
        filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
        exact mul_nonneg hM_b_nn (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem_ball (hτ_maps hw)).le _))
          (sq_nonneg _))
    _ = ENNReal.ofReal (M_b * ‖f‖ ^ p) := by rw [integral_const_mul, hh_pull_eq]

/-- Weighted area integral bound for precomposition with a holomorphic self-map of `ball 0 1`. -/
private lemma lintegral_comp_weightedDiskAreaMeasure_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∫⁻ z, ‖f (φ z)‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
      ENNReal.ofReal (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α + 2) * ‖f‖ ^ p) := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let b : ℂ := φ 0
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
  let a : ℂ := -b
  have ha_lt : ‖a‖ < 1 := by simpa [a] using hb_lt
  let τ : ℂ → ℂ := fun w ↦ (w - a) / (1 - (starRingEnd ℂ) a * w)
  let σ : ℂ → ℂ := fun u ↦ (u - b) / (1 - (starRingEnd ℂ) b * u)
  let ψ : ℂ → ℂ := σ ∘ φ
  have hτ_diff : DifferentiableOn ℂ τ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hτ_maps : MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hb_lt
  have hσ_maps : MapsTo σ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hb_lt
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := hσ_diff.comp hφ hmaps
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hσ_maps.comp hmaps
  have hψ0 : ψ 0 = 0 := by simp [ψ, σ, b]
  have hτψ_eq : ∀ z ∈ ball (0 : ℂ) 1, τ (ψ z) = φ z := fun z hz ↦ by
    simpa [τ, σ, ψ, a] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := b) hb_lt (hmaps hz)
  have hlhs_polar := lintegral_comp_weightedDiskAreaMeasure_le_moebius hp0 f hφ hmaps
    (f.differentiableOn.comp hτ_diff hτ_maps) hψ_diff hψ_maps hψ0 hp
    (fun z hz ↦ by dsimp [Function.comp_def]; rw [hτψ_eq z hz])
  exact hlhs_polar.trans (lintegral_weightedDiskAreaMeasure_moebius_le f hb_lt)

end Subordination

/-! ### 2. Composition Operators and Sharp Two-Sided Norm Bounds on $A_\alpha^p(\mathbb{D})$ -/

namespace DiskWeightedBergmanSpace

section CompOp

variable (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Precomposition with any holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1` preserves
membership in $L^p(\mathbb{D}, \mathrm{d}A_\alpha)$ for all `f : DiskWeightedBergmanSpace p α`. -/
theorem memLp_comp (f : DiskWeightedBergmanSpace p α) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    MemLp (f ∘ φ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hfφ_meas : AEStronglyMeasurable (f ∘ φ) (weightedDiskAreaMeasure α) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (f.differentiableOn.comp hφ hmaps).continuousOn
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hp_ne0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hfφ_meas,
    ENNReal.toReal_ofReal hp0.le, one_div, ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp0)]
  exact (lintegral_comp_weightedDiskAreaMeasure_le f hφ hmaps).trans_lt ENNReal.ofReal_lt_top

/-- Bounded composition operator `C_φ f = f ∘ φ` on `DiskWeightedBergmanSpace p α`
($1 \le p < \infty$, $\alpha > -1$) induced by a holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1`. -/
def compOp {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn p α (f ∘ φ)
        (f.differentiableOn.comp hφ hmaps) (memLp_comp p α f hφ hmaps)
      map_add' := fun f g ↦ ext fun z hz ↦ by simp [hz]
      map_smul' := fun c f ↦ ext fun z hz ↦ by simp [hz] }
    (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ ((α + 2) / p))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
      have hden_pos : 0 < 1 - ‖φ 0‖ :=
        sub_pos.mpr (mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one)))
      let C : ℝ := ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ ((α + 2) / p)
      have hC_nn : 0 ≤ C := Real.rpow_nonneg (div_nonneg (by positivity) hden_pos.le) _
      let g_elt : DiskWeightedBergmanSpace p α :=
        mkOfDifferentiableOn p α (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
          (memLp_comp p α f hφ hmaps)
      have hlint_eq : ∫⁻ z, ‖(g_elt : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
          ∫⁻ z, ‖f (φ z)‖ₑ ^ p ∂weightedDiskAreaMeasure α :=
        lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
          simp [g_elt, hz])
      have hbound := lintegral_comp_weightedDiskAreaMeasure_le f hφ hmaps
      rw [← hlint_eq] at hbound
      have heLp : eLpNorm (g_elt : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≤
          ENNReal.ofReal (C * ‖f‖) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
            g_elt.memLp.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
        calc (∫⁻ z, ‖(g_elt : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p)
            ≤ (ENNReal.ofReal (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α + 2) * ‖f‖ ^ p)) ^ (1 / p) :=
              ENNReal.rpow_le_rpow hbound (by positivity)
          _ = ENNReal.ofReal (C * ‖f‖) := by
              have hq_nn : 0 ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖) :=
                div_nonneg (by positivity) hden_pos.le
              rw [ENNReal.ofReal_rpow_of_nonneg
                (mul_nonneg (Real.rpow_nonneg hq_nn _) (Real.rpow_nonneg (norm_nonneg f) _))
                (by positivity),
                Real.mul_rpow (Real.rpow_nonneg hq_nn _) (Real.rpow_nonneg (norm_nonneg f) _),
                ← Real.rpow_mul hq_nn, ← Real.rpow_mul (norm_nonneg f),
                mul_one_div_cancel hp0.ne', Real.rpow_one]
              dsimp only [C]; ring_nf
      rw [norm_eq_eLpNorm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC_nn (norm_nonneg f))))

/-- Definitional expansion of `DiskWeightedBergmanSpace.compOp`. -/
theorem compOp_def {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskWeightedBergmanSpace p α) :
    compOp p α hφ hmaps f =
      mkOfDifferentiableOn p α (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
        (memLp_comp p α f hφ hmaps) :=
  rfl

@[simp, grind =]
theorem compOp_apply_of_mem {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOp p α hφ hmaps f z = f (φ z) := by
  rw [compOp_def]; exact mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Outside `ball 0 1`, `compOp p α hφ hmaps f` vanishes. -/
@[grind =]
theorem compOp_apply_of_notMem {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compOp p α hφ hmaps f z = 0 := by
  rw [compOp_def]; exact mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- Composition with the identity map is the identity operator on `DiskWeightedBergmanSpace p α`. -/
@[simp]
theorem compOp_id :
    compOp p α differentiableOn_id (mapsTo_id (ball (0 : ℂ) 1)) =
      ContinuousLinearMap.id ℂ (DiskWeightedBergmanSpace p α) := by
  ext f z hz; simp only [compOp_apply_of_mem _ _ _ _ _ hz, id_eq, ContinuousLinearMap.coe_id']

/-- Semigroup law for composition operators on `DiskWeightedBergmanSpace p α`:
`C_{ψ ∘ φ} = C_φ ∘ C_ψ`. -/
@[simp]
theorem compOp_comp {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    compOp p α (hψ.comp hφ hφ_maps) (hψ_maps.comp hφ_maps) =
      (compOp p α hφ hφ_maps).comp (compOp p α hψ hψ_maps) := by
  ext f z hz
  simp only [ContinuousLinearMap.comp_apply, compOp_apply_of_mem _ _ _ _ _ hz,
    compOp_apply_of_mem _ _ _ _ _ (hφ_maps hz), Function.comp_apply]

/-- **Sharp upper operator-norm bound** for weighted Bergman composition operators:
`‖compOp p α hφ hmaps‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ ((α + 2) / p)`. -/
theorem norm_compOp_le {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ‖compOp p α hφ hmaps‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ ((α + 2) / p) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (div_nonneg (by positivity)
    (sub_nonneg.mpr (mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))).le)) _) _

/-! ### 3. Normalized Reproducing-Kernel Test Family and Sharp Lower Bound -/

private lemma integral_compTestKernelFun_eq {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∫ z, ‖(((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ ^ p
      ∂weightedDiskAreaMeasure α = 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  let ψ : ℂ → ℂ := fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    refine ⟨hψ_maps, (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn, ?_⟩
    intro u hu
    refine ⟨(u - (-a)) / (1 - (starRingEnd ℂ) (-a) * u),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha_lt) hu, ?_⟩
    simpa [ψ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -a) (by simpa using ha_lt) hu
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ((1 - ‖z‖ ^ 2) ^ α) *
        ‖(((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ ^ p =
        (α + 1) * ((1 - ‖ψ z‖ ^ 2) ^ α * ‖deriv ψ z‖ ^ 2) := fun z hz ↦ by
    have hden_ne : 1 - (starRingEnd ℂ) a * z ≠ 0 :=
      slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane ha_lt hz)
    have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ := norm_pos_iff.mpr hden_ne
    have hden_sq_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := sq_pos_of_pos hden_pos
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hz
    have hcpow : ‖(1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ =
        ‖1 - (starRingEnd ℂ) a * z‖ ^ (-(2 * (α + 2) / p)) := by
      rw [Complex.norm_cpow_of_ne_zero hden_ne]; simp
    have hconst_nn : 0 ≤ (α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) :=
      mul_nonneg (Real.rpow_nonneg hα1.le _) (Real.rpow_nonneg h1a.le _)
    have hnorm_p :
        ‖(((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ ^ p =
          (α + 1) * (1 - ‖a‖ ^ 2) ^ (α + 2) *
            ‖1 - (starRingEnd ℂ) a * z‖ ^ (-(2 * (α + 2))) := by
      rw [norm_mul, Complex.norm_of_nonneg hconst_nn, hcpow,
        Real.mul_rpow hconst_nn (Real.rpow_nonneg hden_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hα1.le _) (Real.rpow_nonneg h1a.le _),
        ← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul h1a.le, div_mul_cancel₀ (α + 2) hp0.ne',
        ← Real.rpow_mul hden_pos.le, neg_mul, div_mul_cancel₀ (2 * (α + 2)) hp0.ne']
    have hψ_1sq : 1 - ‖ψ z‖ ^ 2 =
        (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 :=
      one_sub_norm_moebius_sq hden_ne
    have hderiv_ψ : ‖deriv ψ z‖ = (1 - ‖a‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
      rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hden_ne).deriv, norm_div, norm_pow]
      congr 1
      have haa : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.conj_mul']
      rw [haa, show (1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1a.le]
    rw [hnorm_p, hψ_1sq, hderiv_ψ,
      Real.div_rpow (mul_nonneg h1a.le h1z_pos.le) hden_sq_pos.le,
      Real.mul_rpow h1a.le h1z_pos.le, div_pow,
      show (1 - ‖a‖ ^ 2) ^ (α + 2) = (1 - ‖a‖ ^ 2) ^ α * (1 - ‖a‖ ^ 2) ^ 2 by
        rw [Real.rpow_add h1a, Real.rpow_two],
      show ‖1 - (starRingEnd ℂ) a * z‖ ^ (-(2 * (α + 2))) =
        ((‖1 - (starRingEnd ℂ) a * z‖ ^ 2) ^ α * (‖1 - (starRingEnd ℂ) a * z‖ ^ 2) ^ 2)⁻¹ by
        rw [← Real.rpow_natCast ‖1 - (starRingEnd ℂ) a * z‖ 2,
          ← Real.rpow_mul hden_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le,
          ← Real.rpow_add hden_pos, ← Real.rpow_neg hden_pos.le]; congr 1; ring]
    have hd1 : (‖1 - (starRingEnd ℂ) a * z‖ ^ 2) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos hden_sq_pos _).ne'
    field_simp [hd1, hden_sq_pos.ne']
  rw [integral_weightedDiskAreaMeasure_eq]
  have hcongr : ∫ z, ((1 - ‖z‖ ^ 2) ^ α) •
        ‖(((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ ^ p ∂diskAreaMeasure =
      (α + 1) * ∫ z, (1 - ‖ψ z‖ ^ 2) ^ α * ‖deriv ψ z‖ ^ 2 ∂diskAreaMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only; rw [smul_eq_mul, hpt z hz])
  rw [hcongr, integral_diskAreaMeasure_eq]
  have hψ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ z :=
    fun z hz ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have himg : ∫ z in ball (0 : ℂ) 1, (1 - ‖ψ z‖ ^ 2) ^ α * ‖deriv ψ z‖ ^ 2 =
      ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ α := by
    conv_rhs => rw [← hψ_bij.image_eq]
    rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_at
      isOpen_ball.measurableSet hψ_bij.injOn]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by
      simp [smul_eq_mul, mul_comm]
  rw [smul_eq_mul, himg]
  have hmass : Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ α = (α + 1)⁻¹ := by
    have h1 := norm_monomial_zero_rpow (p := p) (α := α)
    rw [norm_rpow_eq_setIntegral_ball] at h1
    have h2 : ∫ z in ball (0 : ℂ) 1, ‖monomial p α 0 z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α =
        ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ α :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ by simp [hu]
    rw [h2, one_div] at h1
    exact h1
  calc (α + 1) * (Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) ^ α)
      = (α + 1) * (α + 1)⁻¹ := by rw [hmass]
    _ = 1 := mul_inv_cancel₀ hα1.ne'

omit [Fact (1 ≤ p)] [Fact (-1 < α)] in
/-- Holomorphicity on `Metric.ball (0 : ℂ) 1` of the weighted Bergman reproducing-kernel test
function at `a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_compTestKernelFun {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ
      (fun z ↦ (((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) := fun _ hz ↦
  ((differentiableAt_const _).mul (((differentiableAt_const 1).sub
    ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
    (one_sub_conj_mul_mem_slitPlane (mem_ball_zero_iff.mp ha) hz))).differentiableWithinAt

/-- $L^p(\mathbb{D}, \mathrm{d}A_\alpha)$-membership of the weighted Bergman reproducing-kernel
test function at `a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem memLp_compTestKernelFun {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MemLp (fun z ↦ (((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ))
      (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
  have h1asq_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hα2 : 0 < α + 2 := by linarith [(Fact.out : -1 < α)]
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  let M : ℝ := (α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) *
    (1 - ‖a‖) ^ (-(2 * (α + 2) / p))
  refine MemLp.of_bound
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_compTestKernelFun p α ha).continuousOn) M ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
  have hden_ne : 1 - (starRingEnd ℂ) a * z ≠ 0 :=
    slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane ha_lt hz)
  have hden_lo : 1 - ‖a‖ ≤ ‖1 - (starRingEnd ℂ) a * z‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖(starRingEnd ℂ) a * z‖ ≤ ‖1 - (starRingEnd ℂ) a * z‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖(starRingEnd ℂ) a * z‖ ≤ ‖a‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg a) (mem_ball_zero_iff.mp hz).le
    simp only [norm_one] at h1; linarith
  have hconst_nn : 0 ≤ (α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) :=
    mul_nonneg (Real.rpow_nonneg hα1.le _) (Real.rpow_nonneg h1asq_pos.le _)
  have hexp_np : -(2 * (α + 2) / p) ≤ 0 := neg_nonpos.mpr (div_nonneg (by linarith) hp0.le)
  rw [norm_mul, Complex.norm_of_nonneg hconst_nn, Complex.norm_cpow_of_ne_zero hden_ne]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1a_pos hden_lo hexp_np) hconst_nn

/-- Normalized reproducing-kernel test function
$$k_{a, p, \alpha}(z) = (\alpha + 1)^{1/p} (1 - \|a\|^2)^{(\alpha + 2)/p}
  (1 - \bar a z)^{-2(\alpha + 2)/p}$$
in `DiskWeightedBergmanSpace p α` for `a ∈ Metric.ball (0 : ℂ) 1`. -/
def compTestKernel {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : DiskWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α
    (fun z ↦ (((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
      (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ))
    (differentiableOn_compTestKernelFun p α ha)
    (memLp_compTestKernelFun p α ha)

@[simp, grind =]
theorem compTestKernel_apply_of_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compTestKernel p α ha z =
      (((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) :=
  mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Outside `ball 0 1`, `compTestKernel p α ha` vanishes. -/
@[grind =]
theorem compTestKernel_apply_of_notMem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compTestKernel p α ha z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- Definitional expansion of `DiskWeightedBergmanSpace.compTestKernel`. -/
theorem compTestKernel_def {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (z : ℂ) :
    compTestKernel p α ha z = (ball (0 : ℂ) 1).indicator
      (fun w ↦ (((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * w) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)) z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hz]; exact compTestKernel_apply_of_mem p α ha hz
  · rw [indicator_of_notMem hz]; exact compTestKernel_apply_of_notMem p α ha hz

/-- The reproducing-kernel test function `compTestKernel p α ha` has unit norm in
`DiskWeightedBergmanSpace p α`. -/
@[simp]
theorem norm_compTestKernel {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖compTestKernel p α ha‖ = 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hpow : ‖compTestKernel p α ha‖ ^ p = 1 := by
    rw [norm_rpow_eq_integral]
    have hcongr : ∫ z, ‖compTestKernel p α ha z‖ ^ p ∂weightedDiskAreaMeasure α =
        ∫ z, ‖(((α + 1) ^ (1 / p) * (1 - ‖a‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ ^ p
          ∂weightedDiskAreaMeasure α :=
      integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
        dsimp only; rw [compTestKernel_apply_of_mem p α ha hz])
    rw [hcongr, integral_compTestKernelFun_eq p α ha]
  exact Real.rpow_left_injOn hp0.ne' (norm_nonneg _) zero_le_one (by simpa using hpow)

/-- **Sharp lower operator-norm bound** for weighted Bergman composition operators:
`((1 - ‖φ 0‖ ^ 2)⁻¹) ^ ((α + 2) / p) ≤ ‖compOp p α hφ hmaps‖`. -/
theorem le_norm_compOp {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ ((α + 2) / p) ≤ ‖compOp p α hφ hmaps‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have ha : φ 0 ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self zero_lt_one)
  have h1a : 0 < 1 - ‖φ 0‖ ^ 2 := by nlinarith [norm_nonneg (φ 0), mem_ball_zero_iff.mp ha]
  let k : DiskWeightedBergmanSpace p α := compTestKernel p α ha
  have heval0 : ‖compOp p α hφ hmaps k 0‖ =
      (α + 1) ^ (1 / p) * ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ ((α + 2) / p) := by
    rw [compOp_apply_of_mem p α hφ hmaps k (mem_ball_self zero_lt_one),
      compTestKernel_apply_of_mem p α ha ha,
      show 1 - (starRingEnd ℂ) (φ 0) * φ 0 = ((1 - ‖φ 0‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, Complex.mul_conj']; push_cast; ring,
      norm_mul, Complex.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hα1.le _) (Real.rpow_nonneg h1a.le _)),
      Complex.norm_cpow_eq_rpow_re_of_pos h1a, Complex.ofReal_re, mul_assoc,
      ← Real.rpow_add h1a,
      show ((α + 2) / p + -(2 * (α + 2) / p) : ℝ) = -((α + 2) / p) by ring,
      Real.rpow_neg h1a.le, Real.inv_rpow h1a.le]
  have horig := norm_apply_zero_le (compOp p α hφ hmaps k)
  rw [heval0] at horig
  have hα1_pos : 0 < (α + 1) ^ (1 / p) := Real.rpow_pos_of_pos hα1 _
  have hle_k : ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ ((α + 2) / p) ≤ ‖compOp p α hφ hmaps k‖ :=
    le_of_mul_le_mul_left horig hα1_pos
  calc ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ ((α + 2) / p)
      ≤ ‖compOp p α hφ hmaps k‖ := hle_k
    _ ≤ ‖compOp p α hφ hmaps‖ * ‖k‖ := (compOp p α hφ hmaps).le_opNorm k
    _ = ‖compOp p α hφ hmaps‖ := by rw [norm_compTestKernel p α ha, mul_one]

/-- **Two-sided sharp operator-norm estimate** for weighted Bergman composition operators:
$$
  \left(\frac{1}{1 - \|\varphi(0)\|^2}\right)^{(\alpha + 2)/p}
  \le \|C_\varphi\|_{A_\alpha^p \to A_\alpha^p}
  \le \left(\frac{1 + \|\varphi(0)\|}{1 - \|\varphi(0)\|}\right)^{(\alpha + 2)/p}.
$$ -/
theorem norm_compOp_bounds {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ ((α + 2) / p) ≤ ‖compOp p α hφ hmaps‖ ∧
      ‖compOp p α hφ hmaps‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ ((α + 2) / p) :=
  ⟨le_norm_compOp p α hφ hmaps, norm_compOp_le p α hφ hmaps⟩

/-- Whenever `φ 0 = 0`, the composition operator `compOp p α hφ hmaps` on
`DiskWeightedBergmanSpace p α` has operator norm equal to `1`. -/
theorem norm_compOp_eq_one_of_apply_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : φ 0 = 0) :
    ‖compOp p α hφ hmaps‖ = 1 := by
  obtain ⟨hlo, hhi⟩ := norm_compOp_bounds p α hφ hmaps
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    inv_one, Real.one_rpow, add_zero, div_one] at hlo hhi
  exact le_antisymm hhi hlo

end CompOp

end DiskWeightedBergmanSpace

end Complex
