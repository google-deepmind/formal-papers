/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildToMartingale
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Basic
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Positive-Time SHE Martingale Interface and Product-Space White Noise Lift

This file establishes the unified positive-time Bertini–Giacomin martingale-solution interface
`ProbabilityTheory.IsPosTimeSheMartingale` (satisfied by both whole-line and narrow-wedge
martingale solutions), its elementary generator inner-product isometry (`OrthoGen`), the
all-time causal canonical space-time white noise, and its product-space lift with an independent
Walsh integral $\tilde J$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Convolution

namespace ProbabilityTheory

section SmoothApprox

/-- Every $g \in L^2(\mathbb{R})$ supported in $[-R, R]$ can be approximated arbitrarily closely in
$L^2(\mathbb{R})$ by a smooth compactly supported function supported in $[-(R + 1), R + 1]$. -/
theorem exists_smooth_compactSupport_support_sub_L2 {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume : Measure ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x : ℝ, R < |x| → g x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x : ℝ, R + 1 < |x| → h x = 0) ∧ ∫ x : ℝ, (h x - g x) ^ 2 ≤ ε := by
  have hε4 : 0 < ε / 4 := by linarith
  let δ₁ : ℝ≥0∞ := ENNReal.ofReal (√(ε / 4))
  have hδ₁ : δ₁ ≠ 0 := by positivity
  obtain ⟨f₀, hf₀_supp, hsub₁, hf₀_cont, hf₀_lp⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hδ₁
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (2 * (R + 1 / 2 - |x|)))
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_one : ∀ x, |x| ≤ R → χ x = 1 := fun x hx ↦ by
    dsimp only [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_zero : ∀ x, R + 1 / 2 ≤ |x| → χ x = 0 := fun x hx ↦ by
    dsimp only [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hχ_bd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let f : ℝ → ℝ := fun x ↦ χ x * f₀ x
  have hf_cont : Continuous f := hχ_cont.mul hf₀_cont
  have hf_zero : ∀ x, R + 1 / 2 ≤ |x| → f x = 0 := fun x hx ↦ by
    simp only [f, hχ_zero x hx, zero_mul]
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun x hx ↦ ?_
    by_contra hnot
    have hgt : R + 1 < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self x)
    exact hx (hf_zero x (by linarith))
  have hf_lp : MemLp f 2 (volume : Measure ℝ) := hf_cont.memLp_of_hasCompactSupport hf_supp
  have hfg_le : ∀ x, |f x - g x| ≤ |g x - f₀ x| := fun x ↦ by
    by_cases hx : |x| ≤ R
    · simp only [f, hχ_one x hx, one_mul, abs_sub_comm, le_rfl]
    · rw [hsupp x (not_le.mp hx), sub_zero, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (hχ_bd x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bd x).2
  have hfg_int : ∫ x : ℝ, (f x - g x) ^ 2 ≤ ε / 4 := by
    have h1 : ∫ x : ℝ, (f x - g x) ^ 2 ≤ ∫ x : ℝ, (g x - f₀ x) ^ 2 :=
      integral_mono (hf_lp.sub hg).integrable_sq (hg.sub hf₀_lp).integrable_sq fun x ↦ by
        rw [← sq_abs (f x - g x), ← sq_abs (g x - f₀ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg_le x) 2
    have h2 : ∫ x : ℝ, (g x - f₀ x) ^ 2 ≤ ε / 4 := by
      have hnorm : ‖(hg.sub hf₀_lp).toLp (g - f₀)‖ ≤ √(ε / 4) := by
        rw [Lp.norm_toLp]
        exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hsub₁
      have hsq := lp_norm_sq_eq_integral_sq ((hg.sub hf₀_lp).toLp (g - f₀))
      have heq : (fun x ↦ ((hg.sub hf₀_lp).toLp (g - f₀) x) ^ 2) =ᵐ[volume]
          fun x ↦ (g x - f₀ x) ^ 2 := by
        filter_upwards [(hg.sub hf₀_lp).coeFn_toLp] with x hx; simp [hx]
      rw [integral_congr_ae heq] at hsq
      rw [← hsq]
      calc ‖(hg.sub hf₀_lp).toLp (g - f₀)‖ ^ 2 ≤ (√(ε / 4)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ε / 4 := Real.sq_sqrt hε4.le
    exact h1.trans h2
  have hf_uc : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
  let η : ℝ := √(ε / (8 * (R + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη
  let δ : ℝ := min (1 / 2) δ₀
  have hδ_pos : 0 < δ := lt_min (by norm_num) hδ₀
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let h : ℝ → ℝ := (b.normed (volume : Measure ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hh_smooth : ContDiff ℝ ∞ h :=
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
      hf_cont.locallyIntegrable
  have hh_supp : HasCompactSupport h := b.hasCompactSupport_normed.convolution _ hf_supp
  have hh_zero : ∀ x, R + 1 < |x| → h x = 0 := fun x hx ↦ by
    dsimp only [h, convolution_def]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    by_cases ht : |t| < δ
    · have hxt : R + 1 / 2 ≤ |x - t| := by
        have htri : |x| - |t| ≤ |x - t| := abs_sub_abs_le_abs_sub x t
        have hδle : δ ≤ 1 / 2 := min_le_left _ _
        linarith
      simp [hf_zero (x - t) hxt]
    · have hbn : b.normed (volume : Measure ℝ) t = 0 := by
        have hnout : t ∉ Metric.ball (0 : ℝ) b.rOut := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact ht
        exact Function.notMem_support.mp fun hm ↦
          hnout ((b.support_normed_eq (μ := (volume : Measure ℝ))) ▸ hm)
      simp [hbn]
  have hh_dist : ∀ x, |h x - f x| ≤ η := fun x ↦ by
    have hd := b.dist_normed_convolution_le (μ := (volume : Measure ℝ))
      hf_cont.aestronglyMeasurable (x₀ := x) (ε := η) fun y hy ↦ by
        have hlt : dist y x < δ₀ :=
          lt_of_lt_of_le (by simpa [b] using hy : dist y x < δ) (min_le_right _ _)
        exact (huc hlt).le
    simpa [h, Real.dist_eq] using hd
  have hh_lp : MemLp h 2 (volume : Measure ℝ) :=
    hh_smooth.continuous.memLp_of_hasCompactSupport hh_supp
  have hhf_int : ∫ x : ℝ, (h x - f x) ^ 2 ≤ ε / 4 := by
    let B : ℝ → ℝ := (Icc (-(R + 1)) (R + 1)).indicator fun _ ↦ η ^ 2
    have hpt : ∀ x, (h x - f x) ^ 2 ≤ B x := fun x ↦ by
      dsimp only [B]
      by_cases hx : x ∈ Icc (-(R + 1)) (R + 1)
      · rw [indicator_of_mem hx, ← sq_abs (h x - f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hh_dist x) 2
      · rw [indicator_of_notMem hx]
        have hgt : R + 1 < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h1 | h2
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
          · exact lt_of_lt_of_le (by linarith) (le_abs_self x)
        rw [hh_zero x hgt, hf_zero x (by linarith), sub_self, zero_pow two_ne_zero]
    have hB_int : Integrable B (volume : Measure ℝ) :=
      (integrableOn_const (C := η ^ 2) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    calc ∫ x : ℝ, (h x - f x) ^ 2 ≤ ∫ x : ℝ, B x :=
          integral_mono (hh_lp.sub hf_lp).integrable_sq hB_int hpt
      _ = (2 * (R + 1)) * η ^ 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
            Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      _ = ε / 4 := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ ε / (8 * (R + 1)))]
          have hpos : (R + 1 : ℝ) ≠ 0 := by linarith
          field_simp [hpos]; ring
  refine ⟨h, hh_smooth, hh_supp, hh_zero, ?_⟩
  have htri : ∫ x : ℝ, (h x - g x) ^ 2 ≤
      2 * (∫ x : ℝ, (h x - f x) ^ 2) + 2 * (∫ x : ℝ, (f x - g x) ^ 2) := by
    have hpt : ∀ x, (h x - g x) ^ 2 ≤ 2 * (h x - f x) ^ 2 + 2 * (f x - g x) ^ 2 := fun x ↦ by
      nlinarith [sq_nonneg ((h x - f x) - (f x - g x))]
    have hmono := integral_mono (hh_lp.sub hg).integrable_sq
      (((hh_lp.sub hf_lp).integrable_sq.const_mul 2).add
        ((hf_lp.sub hg).integrable_sq.const_mul 2)) hpt
    simp only [Pi.add_apply] at hmono
    rwa [integral_add ((hh_lp.sub hf_lp).integrable_sq.const_mul 2)
        ((hf_lp.sub hg).integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
  linarith

/-- Smooth compactly supported functions are dense in $L^2(\mathbb{R})$. -/
theorem exists_smooth_compactSupport_L2 {g : ℝ → ℝ} (hg : MemLp g 2 (volume : Measure ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ ∫ x : ℝ, (h x - g x) ^ 2 ≤ ε := by
  let δ : ℝ≥0∞ := ENNReal.ofReal (√(ε / 4))
  have hδ : δ ≠ 0 := by positivity
  obtain ⟨f, hf_supp, hsub, hf_cont, hf_lp⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hδ
  obtain ⟨R, hR, hR0⟩ := exists_support_radius hf_supp
  obtain ⟨h, hh_smooth, hh_supp, _, hh_dist⟩ :=
    exists_smooth_compactSupport_support_sub_L2 hf_lp (by linarith) hR0 (by linarith : 0 < ε / 4)
  have hh_lp : MemLp h 2 (volume : Measure ℝ) :=
    hh_smooth.continuous.memLp_of_hasCompactSupport hh_supp
  have hfg_int : ∫ x : ℝ, (f x - g x) ^ 2 ≤ ε / 4 := by
    have hnorm : ‖(hg.sub hf_lp).toLp (g - f)‖ ≤ √(ε / 4) := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hsub
    have hsq := lp_norm_sq_eq_integral_sq ((hg.sub hf_lp).toLp (g - f))
    have heq : (fun x ↦ ((hg.sub hf_lp).toLp (g - f) x) ^ 2) =ᵐ[volume]
        fun x ↦ (f x - g x) ^ 2 := by
      filter_upwards [(hg.sub hf_lp).coeFn_toLp] with x hx
      rw [hx]; simp only [Pi.sub_apply]; ring
    rw [integral_congr_ae heq] at hsq
    rw [← hsq]
    calc ‖(hg.sub hf_lp).toLp (g - f)‖ ^ 2 ≤ (√(ε / 4)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ε / 4 := Real.sq_sqrt (by linarith)
  refine ⟨h, hh_smooth, hh_supp, ?_⟩
  have hpt : ∀ x, (h x - g x) ^ 2 ≤ 2 * (h x - f x) ^ 2 + 2 * (f x - g x) ^ 2 := fun x ↦ by
    nlinarith [sq_nonneg ((h x - f x) - (f x - g x))]
  have hmono := integral_mono (hh_lp.sub hg).integrable_sq
    (((hh_lp.sub hf_lp).integrable_sq.const_mul 2).add
      ((hf_lp.sub hg).integrable_sq.const_mul 2)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add ((hh_lp.sub hf_lp).integrable_sq.const_mul 2)
      ((hf_lp.sub hg).integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  simp only [Pi.sub_apply] at hmono
  linarith

end SmoothApprox

section PosTimeMartingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Unified positive-time Bertini–Giacomin martingale-solution interface on $(0, T] \times
\mathbb{R}$, satisfied by both whole-line and narrow-wedge martingale solutions. -/
structure IsPosTimeSheMartingale (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) : Prop where
  /-- Underlying measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Borel measurability of `Z`. -/
  measurable : Measurable Z
  /-- Almost-sure $\mathcal{F}_t$-adaptedness of point evaluations $Z(t, x)$. -/
  adapted : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y
  /-- Uniform $L^2$ bound on every compact box $[\varepsilon, T] \times [-R, R]$. -/
  local_L2 : ∀ (ε R : ℝ), 0 < ε → 0 < R → ∃ M ≥ (0 : ℝ), ∀ (s : Ioc (0 : ℝ) T) (x : ℝ),
    ε ≤ s.val → |x| ≤ R → MemLp (fun om ↦ Z om s x) 2 μ ∧ ∫ om, (Z om s x) ^ 2 ∂μ ≤ M
  /-- Positive-time linear and compensated quadratic martingale conditions on $[\varepsilon, T]$. -/
  martingale : ∀ ε ∈ Ioo (0 : ℝ) T, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ t ∈ Icc ε T, MemLp (shePosLinearMartingale α ε Z φ t) 2 μ) ∧
      IsAeMartingaleOn μ ℱ ε T (shePosLinearMartingale α ε Z φ) ∧
      IsAeMartingaleOn μ ℱ ε T (shePosQuadMartingale α lam ε Z φ)

/-- Every narrow-wedge SHE martingale solution satisfies `IsPosTimeSheMartingale`. -/
theorem IsNarrowWedgeSheMartingaleSolution.toPosTimeSheMartingale {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    IsPosTimeSheMartingale μ ℱ T α lam Z where
  isProbabilityMeasure := hZ.isProbabilityMeasure
  measurable := hZ.measurable
  adapted := hZ.adapted
  local_L2 := fun ε _ hε _ ↦ by
    rcases hZ.growth with ⟨M, hM, hbd⟩
    refine ⟨M / (2 * Real.pi * α * ε), by positivity, fun s x hs _ ↦ ?_⟩
    refine ⟨(hbd s x).1, (hbd s x).2.trans ?_⟩
    have hK_le : lineHeatKernel α s.val x ≤ (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) := by
      have hspos : 0 < s.val := hε.trans_le hs
      rw [lineHeatKernel_of_pos hα hspos x]
      calc (2 * Real.pi * α * s.val) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * s.val))
          ≤ (2 * Real.pi * α * s.val) ^ (-(1 / 2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))
              (by positivity)
        _ = (2 * Real.pi * α * s.val) ^ (-(1 / 2 : ℝ)) := mul_one _
        _ ≤ (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num)
    have hK_sq : lineHeatKernel α s.val x ^ 2 ≤ (2 * Real.pi * α * ε)⁻¹ := by
      calc lineHeatKernel α s.val x ^ 2
          ≤ ((2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (lineHeatKernel_nonneg α s.val x) hK_le 2
        _ = (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
            (Real.rpow_mul_natCast (by positivity) _ 2).symm
        _ = (2 * Real.pi * α * ε) ^ (-1 : ℝ) := by norm_num
        _ = (2 * Real.pi * α * ε)⁻¹ := Real.rpow_neg_one _
    calc M * lineHeatKernel α s.val x ^ 2 ≤ M * (2 * Real.pi * α * ε)⁻¹ :=
          mul_le_mul_of_nonneg_left hK_sq hM
      _ = M / (2 * Real.pi * α * ε) := by rw [div_eq_mul_inv]
  martingale := hZ.martingale

/-- Continuity of `s ↦ lineSpatialPairing (F s) ψ` on `[0, T]` for compactly supported `ψ`. -/
lemma continuous_lineSpatialPairing_Icc {T : ℝ} (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Continuous (fun r : Icc (0 : ℝ) T ↦ lineSpatialPairing (F r) ψ) := by
  obtain ⟨R, _, hzero⟩ := exists_support_radius hsupp
  have hcomp : IsCompact ((univ : Set (Icc (0 : ℝ) T)) ×ˢ Icc (-R) R) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    ((F.uncurry.continuous.mul (hψ.comp continuous_snd))).continuousOn
  refine continuous_of_dominated
    (bound := (Icc (-R) R).indicator (fun _ ↦ max B 0))
    (fun r ↦ (((F r).continuous.mul hψ).integrable_of_hasCompactSupport
      hsupp.mul_left).aestronglyMeasurable)
    (fun r ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        exact (by simpa [Real.norm_eq_abs] using hB (r, x) ⟨mem_univ _, hx⟩ :
          |F r x * ψ x| ≤ B).trans (le_max_left B 0)
      · rw [indicator_of_notMem hx, hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)),
          mul_zero, abs_zero])
    ((integrableOn_const (C := max B 0) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc)
    (.of_forall fun x ↦ ((continuous_eval_const x).comp F.continuous).mul continuous_const)

/-- Continuity of `s ↦ lineSpatialPairing (F s) ψ` on `[a, b] ⊆ (0, T]`. -/
lemma continuous_lineSpatialPairing_Ioc {T a b : ℝ} (ha : 0 < a) (hb : b ≤ T)
    (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Continuous (fun r : Icc a b ↦
      lineSpatialPairing (F ⟨r.val, ha.trans_le r.property.1, r.property.2.trans hb⟩) ψ) := by
  obtain ⟨R, _, hzero⟩ := exists_support_radius hsupp
  let ι : Icc a b → Ioc (0 : ℝ) T :=
      fun r ↦ ⟨r.val, ha.trans_le r.property.1, r.property.2.trans hb⟩
  have hι : Continuous ι := by fun_prop
  have hcomp : IsCompact ((univ : Set (Icc a b)) ×ˢ Icc (-R) R) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (((F.uncurry.continuous.comp (hι.prodMap continuous_id)).mul
      (hψ.comp continuous_snd))).continuousOn
  refine continuous_of_dominated
    (bound := (Icc (-R) R).indicator (fun _ ↦ max B 0))
    (fun r ↦ (((F (ι r)).continuous.mul hψ).integrable_of_hasCompactSupport
      hsupp.mul_left).aestronglyMeasurable)
    (fun r ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        exact (by simpa [Real.norm_eq_abs] using hB (r, x) ⟨mem_univ _, hx⟩ :
          |F (ι r) x * ψ x| ≤ B).trans (le_max_left B 0)
      · rw [indicator_of_notMem hx, hzero x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)),
          mul_zero, abs_zero])
    ((integrableOn_const (C := max B 0) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc)
    (.of_forall fun x ↦
      (((continuous_eval_const x).comp F.continuous).comp hι).mul continuous_const)

/-- Every whole-line SHE martingale solution restricts on $(0, T]$ to an
`IsPosTimeSheMartingale`. -/
theorem IsWholeLineSheMartingaleSolution.toPosTimeSheMartingale {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} {z₀ : C(ℝ, ℝ)}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    IsPosTimeSheMartingale μ ℱ T α lam (restrictContinuousToPos T ∘ Z) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let Zp : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := restrictContinuousToPos T ∘ Z
  refine ⟨hZ.isProbabilityMeasure, (measurable_restrictContinuousToPos T).comp hZ.measurable,
    fun t x ↦ hZ.adapted ⟨t.val, t.property.1.le, t.property.2⟩ x, ?_, ?_⟩
  · intro _ R _ _
    rcases hZ.growth with ⟨C, hC, a, ha, hbd⟩
    refine ⟨C * Real.exp (a * R), by positivity, fun s x _ hx ↦ ?_⟩
    have h0 := hbd ⟨s.val, s.property.1.le, s.property.2⟩ x
    exact ⟨h0.1, h0.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha)) hC)⟩
  · intro ε hε φ hφ hsupp
    obtain ⟨hMlp, hMmart, hQmart⟩ := hZ.martingale φ hφ hsupp
    have hεIcc : ε ∈ Icc (0 : ℝ) T := ⟨hε.1.le, hε.2.le⟩
    have hM_eq : ∀ t ∈ Icc ε T, ∀ om : Ω,
        shePosLinearMartingale α ε Zp φ t om =
          sheLinearMartingale α Z φ t om - sheLinearMartingale α Z φ ε om := fun t ht om ↦ by
      have htIcc : t ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans ht.1, ht.2⟩
      have hpos : 0 < ε ∧ ε ≤ t ∧ t ≤ T := ⟨hε.1, ht.1, ht.2⟩
      rw [shePosLinearMartingale_of_mem α ε Zp φ hpos om,
        sheLinearMartingale_of_mem α Z φ htIcc om,
        sheLinearMartingale_of_mem α Z φ hεIcc om]
      have hφ''_c : Continuous (deriv (deriv φ)) :=
        (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
      have hcont := continuous_lineSpatialPairing_Icc (Z om) hφ''_c hsupp.deriv.deriv
      let clamp : ℝ → Icc (0 : ℝ) T := fun r ↦
        ⟨max 0 (min T r), le_max_left _ _, max_le (hε.1.le.trans hε.2.le) (min_le_left _ _)⟩
      have hint_all : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
          IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing
            (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))) volume a b :=
        fun a b ha hb ↦ by
          refine ((hcont.comp (by fun_prop : Continuous clamp)).intervalIntegrable a b).congr
            fun s hs ↦ ?_
          have hsIcc : s ∈ Icc (0 : ℝ) T := by
            rcases le_total a b with hab | hba
            · rw [uIoc_of_le hab] at hs; exact ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
            · rw [uIoc_of_ge hba] at hs; exact ⟨hb.1.trans hs.1.le, hs.2.trans ha.2⟩
          rw [dite_eq_left hsIcc]
          have hcl : clamp s = ⟨s, hsIcc⟩ := by
            ext; dsimp only [clamp]; rw [min_eq_right hsIcc.2, max_eq_right hsIcc.1]
          dsimp only [Function.comp_apply]; rw [hcl]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all 0 ε ⟨le_rfl, hε.1.le.trans hε.2.le⟩ hεIcc)
        (hint_all ε t hεIcc htIcc)).symm
      have hcongr_et : (∫ s in ε..t, lineSpatialPairing
            (if hs : s ∈ Ioc (0 : ℝ) T then Zp om ⟨s, hs⟩ else 0) (deriv (deriv φ))) =
          ∫ s in ε..t, lineSpatialPairing
            (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hε.1.trans_le hs.1, hs.2.trans ht.2⟩
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hsIoc.1.le, hsIoc.2⟩
        rw [dite_eq_left hsIoc, dite_eq_left hsIcc]; rfl
      rw [hcongr_et, hsplit]
      change lineSpatialPairing (Z om ⟨t, htIcc⟩) φ - lineSpatialPairing (Z om ⟨ε, hεIcc⟩) φ -
        α / 2 * _ = _
      ring
    have hQ_eq : ∀ t ∈ Icc ε T, ∀ om : Ω,
        shePosQuadMartingale α lam ε Zp φ t om =
          sheQuadMartingale α lam Z φ t om - sheQuadMartingale α lam Z φ ε om -
            2 * sheLinearMartingale α Z φ ε om *
              (sheLinearMartingale α Z φ t om - sheLinearMartingale α Z φ ε om) := fun t ht om ↦ by
      have htIcc : t ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans ht.1, ht.2⟩
      have hpos : 0 < ε ∧ ε ≤ t ∧ t ≤ T := ⟨hε.1, ht.1, ht.2⟩
      rw [shePosQuadMartingale_of_mem α lam ε Zp φ hpos om, hM_eq t ht om,
        sheQuadMartingale_of_mem α lam Z φ htIcc om,
        sheQuadMartingale_of_mem α lam Z φ hεIcc om]
      let Zsq : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
        ContinuousMap.curry ⟨fun p ↦ (Z om p.1 p.2) ^ 2, (Z om).uncurry.continuous.pow 2⟩
      have hcont := continuous_lineSpatialPairing_Icc Zsq (hφ.continuous.pow 2)
        (hsupp.comp_left (zero_pow two_ne_zero))
      let clamp : ℝ → Icc (0 : ℝ) T := fun r ↦
        ⟨max 0 (min T r), le_max_left _ _, max_le (hε.1.le.trans hε.2.le) (min_le_left _ _)⟩
      have hint_all : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
          IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing
            (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
            (fun x ↦ φ x ^ 2)) volume a b := fun a b ha hb ↦ by
        refine ((hcont.comp (by fun_prop : Continuous clamp)).intervalIntegrable a b).congr
          fun s hs ↦ ?_
        have hsIcc : s ∈ Icc (0 : ℝ) T := by
          rcases le_total a b with hab | hba
          · rw [uIoc_of_le hab] at hs; exact ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
          · rw [uIoc_of_ge hba] at hs; exact ⟨hb.1.trans hs.1.le, hs.2.trans ha.2⟩
        rw [dite_eq_left hsIcc]
        have hcl : clamp s = ⟨s, hsIcc⟩ := by
          ext; dsimp only [clamp]; rw [min_eq_right hsIcc.2, max_eq_right hsIcc.1]
        dsimp only [Function.comp_apply]; rw [hcl]; rfl
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all 0 ε ⟨le_rfl, hε.1.le.trans hε.2.le⟩ hεIcc)
        (hint_all ε t hεIcc htIcc)).symm
      have hcongr_et : (∫ s in ε..t, lineSpatialPairing
            (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Zp om ⟨s, hs⟩ x) ^ 2 else 0)
            (fun x ↦ φ x ^ 2)) =
          ∫ s in ε..t, lineSpatialPairing
            (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
            (fun x ↦ φ x ^ 2) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hε.1.trans_le hs.1, hs.2.trans ht.2⟩
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hsIoc.1.le, hsIoc.2⟩
        rw [dite_eq_left hsIoc, dite_eq_left hsIcc]; rfl
      rw [hcongr_et, hsplit]; ring
    have hMpos_lp : ∀ t ∈ Icc ε T, MemLp (shePosLinearMartingale α ε Zp φ t) 2 μ := fun t ht ↦ by
      have heq : shePosLinearMartingale α ε Zp φ t =
          fun om ↦ sheLinearMartingale α Z φ t om - sheLinearMartingale α Z φ ε om :=
        funext (hM_eq t ht)
      rw [heq]; exact (hMlp t ⟨hε.1.le.trans ht.1, ht.2⟩).sub (hMlp ε hεIcc)
    have hMpos_mart : IsAeMartingaleOn μ ℱ ε T (shePosLinearMartingale α ε Zp φ) := by
      refine ⟨fun t ht ↦ (hMpos_lp t ht).integrable one_le_two,
        fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
      · obtain ⟨Yt, hYt_m, hYt_ae⟩ := hMmart.2.1 t ⟨hε.1.le.trans ht.1, ht.2⟩
        obtain ⟨Yε, hYε_m, hYε_ae⟩ := hMmart.2.1 ε hεIcc
        refine ⟨fun om ↦ Yt om - Yε om, hYt_m.sub (hYε_m.mono (ℱ.mono ht.1) le_rfl), ?_⟩
        filter_upwards [hYt_ae, hYε_ae] with om h1 h2; rw [hM_eq t ht om, h1, h2]
      · have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans hs.1, hs.2⟩
        have htIcc : t ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans ht.1, ht.2⟩
        obtain ⟨Yε, hYε_m, hYε_ae⟩ := hMmart.2.1 ε hεIcc
        have hce_ε : μ[sheLinearMartingale α Z φ ε | ℱ s] =ᵐ[μ] sheLinearMartingale α Z φ ε := by
          refine (condExp_congr_ae hYε_ae).trans ?_
          rw [condExp_of_stronglyMeasurable (ℱ.le s)
            (hYε_m.mono (ℱ.mono hs.1) le_rfl).stronglyMeasurable
            ((hMmart.1 ε hεIcc).congr hYε_ae)]
          exact hYε_ae.symm
        have hfn : shePosLinearMartingale α ε Zp φ t =
            sheLinearMartingale α Z φ t - sheLinearMartingale α Z φ ε := funext (hM_eq t ht)
        rw [hfn]
        refine (condExp_sub (hMmart.1 t htIcc) (hMmart.1 ε hεIcc) (ℱ s)).trans ?_
        filter_upwards [hMmart.2.2 s hsIcc t htIcc hst, hce_ε] with om h1 h2
        rw [Pi.sub_apply, h1, h2, hM_eq s hs om]
    have hQpos_mart : IsAeMartingaleOn μ ℱ ε T (shePosQuadMartingale α lam ε Zp φ) := by
      obtain ⟨Yε, hYε_m, hYε_ae⟩ := hMmart.2.1 ε hεIcc
      have hQpos_int : ∀ t ∈ Icc ε T, Integrable (shePosQuadMartingale α lam ε Zp φ t) μ :=
        fun t ht ↦ by
          have htIcc : t ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans ht.1, ht.2⟩
          have hfn : shePosQuadMartingale α lam ε Zp φ t =
              fun om ↦ (sheQuadMartingale α lam Z φ t om - sheQuadMartingale α lam Z φ ε om) -
                2 * (sheLinearMartingale α Z φ ε om * shePosLinearMartingale α ε Zp φ t om) := by
            ext om; rw [hQ_eq t ht om, hM_eq t ht om]; ring
          rw [hfn]
          exact ((hQmart.1 t htIcc).sub (hQmart.1 ε hεIcc)).sub
            (((hMlp ε hεIcc).integrable_mul (hMpos_lp t ht)).const_mul 2)
      refine ⟨hQpos_int, fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
      · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans ht.1, ht.2⟩
        obtain ⟨Qt, hQt_m, hQt_ae⟩ := hQmart.2.1 t htIcc
        obtain ⟨Qε, hQε_m, hQε_ae⟩ := hQmart.2.1 ε hεIcc
        obtain ⟨Mt, hMt_m, hMt_ae⟩ := hMpos_mart.2.1 t ht
        refine ⟨fun om ↦ Qt om - Qε om - 2 * Yε om * Mt om,
          (hQt_m.sub (hQε_m.mono (ℱ.mono ht.1) le_rfl)).sub
            ((measurable_const.mul (hYε_m.mono (ℱ.mono ht.1) le_rfl)).mul hMt_m), ?_⟩
        filter_upwards [hQt_ae, hQε_ae, hYε_ae, hMt_ae] with om h1 h2 h3 h4
        rw [hQ_eq t ht om, ← hM_eq t ht om, h1, h2, h3, h4]
      · have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans hs.1, hs.2⟩
        have htIcc : t ∈ Icc (0 : ℝ) T := ⟨hε.1.le.trans ht.1, ht.2⟩
        have hfn : shePosQuadMartingale α lam ε Zp φ t =
            (sheQuadMartingale α lam Z φ t - sheQuadMartingale α lam Z φ ε) -
              (fun om ↦ 2 * (sheLinearMartingale α Z φ ε om *
                shePosLinearMartingale α ε Zp φ t om)) := by
          ext om; simp only [Pi.sub_apply]; rw [hQ_eq t ht om, hM_eq t ht om]; ring
        rw [hfn]
        have hi1 : Integrable (sheQuadMartingale α lam Z φ t - sheQuadMartingale α lam Z φ ε) μ :=
          (hQmart.1 t htIcc).sub (hQmart.1 ε hεIcc)
        have hi2 : Integrable (fun om ↦ 2 * (sheLinearMartingale α Z φ ε om *
            shePosLinearMartingale α ε Zp φ t om)) μ :=
          ((hMlp ε hεIcc).integrable_mul (hMpos_lp t ht)).const_mul 2
        have hce1 : μ[sheQuadMartingale α lam Z φ t - sheQuadMartingale α lam Z φ ε | ℱ s] =ᵐ[μ]
            fun om ↦ sheQuadMartingale α lam Z φ s om - sheQuadMartingale α lam Z φ ε om := by
          refine (condExp_sub (hQmart.1 t htIcc) (hQmart.1 ε hεIcc) (ℱ s)).trans ?_
          obtain ⟨Qε, hQε_m, hQε_ae⟩ := hQmart.2.1 ε hεIcc
          have hce_Qε : μ[sheQuadMartingale α lam Z φ ε | ℱ s] =ᵐ[μ]
              sheQuadMartingale α lam Z φ ε := by
            refine (condExp_congr_ae hQε_ae).trans ?_
            rw [condExp_of_stronglyMeasurable (ℱ.le s)
              (hQε_m.mono (ℱ.mono hs.1) le_rfl).stronglyMeasurable
              ((hQmart.1 ε hεIcc).congr hQε_ae)]
            exact hQε_ae.symm
          filter_upwards [hQmart.2.2 s hsIcc t htIcc hst, hce_Qε] with om h1 h2
          simp [Pi.sub_apply, h1, h2]
        have hce2 : μ[(fun om ↦ 2 * (sheLinearMartingale α Z φ ε om *
              shePosLinearMartingale α ε Zp φ t om)) | ℱ s] =ᵐ[μ]
            fun om ↦ 2 * (sheLinearMartingale α Z φ ε om *
              shePosLinearMartingale α ε Zp φ s om) := by
          have hcongr : (fun om ↦ 2 * (sheLinearMartingale α Z φ ε om *
                shePosLinearMartingale α ε Zp φ t om)) =ᵐ[μ]
              fun om ↦ (2 * Yε om) * shePosLinearMartingale α ε Zp φ t om := by
            filter_upwards [hYε_ae] with om hom; rw [hom]; ring
          refine (condExp_congr_ae hcongr).trans ?_
          have hsm : StronglyMeasurable[ℱ s] (fun om ↦ 2 * Yε om) :=
            (measurable_const.mul (hYε_m.mono (ℱ.mono hs.1) le_rfl)).stronglyMeasurable
          refine (condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (μ := μ)
            hsm (hi2.congr hcongr) (hMpos_mart.1 t ht)).trans ?_
          filter_upwards [hYε_ae, hMpos_mart.2.2 s hs t ht hst] with om h1 h2
          simp only [Pi.mul_apply, h1, h2]; ring
        refine (condExp_sub hi1 hi2 (ℱ s)).trans ?_
        filter_upwards [hce1, hce2] with om h1 h2
        rw [Pi.sub_apply, h1, h2, hQ_eq s hs om, hM_eq s hs om]; ring
    exact ⟨hMpos_lp, hMpos_mart, hQpos_mart⟩

/-- Product of two real-indexed filtrations on a product measurable space. -/
def prodFiltration {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    (ℱ : Filtration ℝ mΩ) (ℱ' : Filtration ℝ mΩ') : Filtration ℝ (mΩ.prod mΩ') where
  seq t := (ℱ t).prod (ℱ' t)
  mono' _ _ hst := MeasurableSpace.prod_mono (ℱ.mono hst) (ℱ'.mono hst)
  le' t := MeasurableSpace.prod_mono (ℱ.le t) (ℱ'.le t)

@[simp] lemma prodFiltration_apply {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    (ℱ : Filtration ℝ mΩ) (ℱ' : Filtration ℝ mΩ') (t : ℝ) :
    prodFiltration ℱ ℱ' t = (ℱ t).prod (ℱ' t) := rfl

/-- Lifting an `IsAeMartingaleOn` on `(Ω, μ, ℱ)` to the first factor of `(Ω × Ω', μ.prod μ')`. -/
theorem IsAeMartingaleOn.prod_fst {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ : Filtration ℝ mΩ} {ℱ' : Filtration ℝ mΩ'} {a b : ℝ} {X : ℝ → Ω → ℝ}
    (hX : IsAeMartingaleOn μ ℱ a b X) :
    IsAeMartingaleOn (μ.prod μ') (prodFiltration ℱ ℱ') a b (fun t p ↦ X t p.1) := by
  refine ⟨fun t ht ↦ (hX.1 t ht).comp_fst μ', fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · obtain ⟨Y, hYm, hYae⟩ := hX.2.1 t ht
    exact ⟨fun p ↦ Y p.1, hYm.comp (@measurable_fst Ω Ω' (ℱ t) (ℱ' t)),
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hYae⟩
  · obtain ⟨Ys, hYs_m, hYs_ae⟩ := hX.2.1 s hs
    have hYs_prod_m : StronglyMeasurable[prodFiltration ℱ ℱ' s] (fun p : Ω × Ω' ↦ Ys p.1) :=
      (hYs_m.comp (@measurable_fst Ω Ω' (ℱ s) (ℱ' s))).stronglyMeasurable
    have hYs_prod_ae : (fun p : Ω × Ω' ↦ X s p.1) =ᵐ[μ.prod μ'] fun p ↦ Ys p.1 :=
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hYs_ae
    have hYs_int : Integrable (fun p : Ω × Ω' ↦ Ys p.1) (μ.prod μ') :=
      ((hX.1 s hs).comp_fst μ').congr hYs_prod_ae
    have hce_eq : (μ.prod μ')[fun p : Ω × Ω' ↦ X t p.1 | prodFiltration ℱ ℱ' s] =ᵐ[μ.prod μ']
        fun p ↦ Ys p.1 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq ((prodFiltration ℱ ℱ').le s)
        ((hX.1 t ht).comp_fst μ') (fun _ _ _ ↦ hYs_int.integrableOn) ?_
        hYs_prod_m.aestronglyMeasurable).symm
      intro E hE _
      let C : Set (Set (Ω × Ω')) :=
        image2 (· ×ˢ ·) {A | MeasurableSet[ℱ s] A} {B | MeasurableSet[ℱ' s] B}
      have hgen : prodFiltration ℱ ℱ' s = MeasurableSpace.generateFrom C :=
        (@generateFrom_prod Ω Ω' (ℱ s) (ℱ' s)).symm
      have hpi : IsPiSystem C := by
        rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
        exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, prod_inter_prod.symm⟩
      have hsub : ∀ S ∈ C, ∫ p in S, Ys p.1 ∂(μ.prod μ') = ∫ p in S, X t p.1 ∂(μ.prod μ') := by
        rintro _ ⟨A, hA, B, hB, rfl⟩
        have hA_amb : MeasurableSet A := ℱ.le s A hA
        change ∫ p in A ×ˢ B, Ys p.1 ∂(μ.prod μ') = ∫ p in A ×ˢ B, X t p.1 ∂(μ.prod μ')
        rw [← Measure.prod_restrict]
        have hf1 : ∫ p, Ys p.1 ∂((μ.restrict A).prod (μ'.restrict B)) =
            (∫ om in A, Ys om ∂μ) * μ'.real B := by
          simpa [Measure.real_def] using
            integral_prod_mul (μ := μ.restrict A) (ν := μ'.restrict B) Ys (fun _ : Ω' ↦ (1 : ℝ))
        have hf2 : ∫ p, X t p.1 ∂((μ.restrict A).prod (μ'.restrict B)) =
            (∫ om in A, X t om ∂μ) * μ'.real B := by
          simpa [Measure.real_def] using
            integral_prod_mul (μ := μ.restrict A) (ν := μ'.restrict B) (X t) (fun _ : Ω' ↦ (1 : ℝ))
        rw [hf1, hf2]
        have hmart_set : ∫ om in A, X t om ∂μ = ∫ om in A, X s om ∂μ :=
          (setIntegral_condExp (ℱ.le s) (hX.1 t ht) hA).symm.trans
            (setIntegral_congr_ae hA_amb (hX.2.2 s hs t ht hst |>.mono fun _ h _ ↦ h))
        rw [hmart_set, setIntegral_congr_ae hA_amb (hYs_ae.symm.mono fun _ h _ ↦ h)]
      refine @MeasurableSpace.induction_on_inter (Ω × Ω') (prodFiltration ℱ ℱ' s)
        (fun E _ ↦ ∫ p in E, Ys p.1 ∂(μ.prod μ') = ∫ p in E, X t p.1 ∂(μ.prod μ'))
        C hgen hpi ?_ hsub ?_ ?_ E hE
      · simp
      · intro S hS hEq
        have hSm : MeasurableSet S := (prodFiltration ℱ ℱ').le s S hS
        have htot : ∫ p, Ys p.1 ∂(μ.prod μ') = ∫ p, X t p.1 ∂(μ.prod μ') := by
          simpa [univ_prod_univ] using hsub (univ ×ˢ univ) ⟨univ, @MeasurableSet.univ Ω (ℱ s),
            univ, @MeasurableSet.univ Ω' (ℱ' s), rfl⟩
        have hadd1 := integral_add_compl hSm hYs_int
        have hadd2 := integral_add_compl hSm ((hX.1 t ht).comp_fst μ')
        linarith
      · intro f hdisj hfm hEq
        have hfm_amb : ∀ n, MeasurableSet (f n) := fun n ↦ (prodFiltration ℱ ℱ').le s _ (hfm n)
        rw [integral_iUnion hfm_amb hdisj hYs_int.integrableOn,
          integral_iUnion hfm_amb hdisj ((hX.1 t ht).comp_fst μ').integrableOn]
        exact tsum_congr hEq
    exact hce_eq.trans hYs_prod_ae.symm

/-- Lifting an `IsPosTimeSheMartingale` to the first factor of `(Ω × Ω', μ.prod μ')`. -/
theorem IsPosTimeSheMartingale.prod_fst {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ : Filtration ℝ mΩ} {ℱ' : Filtration ℝ mΩ'} {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z) :
    IsPosTimeSheMartingale (μ.prod μ') (prodFiltration ℱ ℱ') T α lam (fun p ↦ Z p.1) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  refine ⟨inferInstance, hZ.measurable.comp measurable_fst, fun t x ↦ ?_, fun ε R hε hR ↦ ?_,
    fun ε hε φ hφ hsupp ↦ ?_⟩
  · obtain ⟨Y, hYm, hYae⟩ := hZ.adapted t x
    exact ⟨fun p ↦ Y p.1, hYm.comp (@measurable_fst Ω Ω' (ℱ t.val) (ℱ' t.val)),
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hYae⟩
  · obtain ⟨M, hM, hbd⟩ := hZ.local_L2 ε R hε hR
    refine ⟨M, hM, fun s x hs hx ↦ ?_⟩
    have h0 := hbd s x hs hx
    refine ⟨h0.1.comp_fst μ', ?_⟩
    have hmul := integral_prod_mul (μ := μ) (ν := μ')
      (fun om ↦ (Z om s x) ^ 2) (fun _ : Ω' ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hmul
    rw [hmul]; exact h0.2
  · obtain ⟨hMlp, hMmart, hQmart⟩ := hZ.martingale ε hε φ hφ hsupp
    refine ⟨fun t ht ↦ (hMlp t ht).comp_fst μ', hMmart.prod_fst, hQmart.prod_fst⟩

/-- Restriction of a real-indexed filtration to `ℝ≥0` via `ambientNullAugmentation`. -/
def nnrealAugFiltration (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) : Filtration ℝ≥0 mΩ where
  seq t := ℱ.ambientNullAugmentation μ (t : ℝ)
  mono' _ _ hst := (ℱ.ambientNullAugmentation μ).mono (NNReal.coe_le_coe.mpr hst)
  le' t := (ℱ.ambientNullAugmentation μ).le (t : ℝ)

@[simp] lemma nnrealAugFiltration_apply (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (t : ℝ≥0) :
    nnrealAugFiltration ℱ μ t = ℱ.ambientNullAugmentation μ (t : ℝ) := rfl

/-- Every ambient-measurable process on `ℝ≥0` satisfying the a.e.-martingale conditions becomes a
strict `MeasureTheory.Martingale` on `nnrealAugFiltration ℱ μ`. -/
theorem martingale_nnrealAugFiltration_of_isAeMartingale {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t : ℝ≥0, Measurable (X t))
    (hX_int : ∀ t : ℝ≥0, Integrable (X t) μ)
    (hX_ad : ∀ t : ℝ≥0, ∃ Y : Ω → ℝ, Measurable[ℱ (t : ℝ)] Y ∧ X t =ᵐ[μ] Y)
    (hX_ce : ∀ s t : ℝ≥0, s ≤ t → μ[X t | ℱ (s : ℝ)] =ᵐ[μ] X s) :
    Martingale X (nnrealAugFiltration ℱ μ) μ := by
  have had : Adapted (nnrealAugFiltration ℱ μ) X := fun t s hs ↦ by
    obtain ⟨Y, hYm, hYae⟩ := hX_ad t
    exact (ℱ.measurableSet_ambientNullAugmentation_iff μ (t : ℝ) _).mpr
      ⟨hXm t hs, Y ⁻¹' s, hYm hs, hYae.preimage s⟩
  refine ⟨fun t ↦ (had t).stronglyMeasurable, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((nnrealAugFiltration ℱ μ).le s)
    (hX_int t) (fun _ _ _ ↦ (hX_int s).integrableOn) ?_
    ((had s).stronglyMeasurable.aestronglyMeasurable)).symm
  intro E hE _
  obtain ⟨_, B, hB, hEB⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff μ (s : ℝ) E).mp hE
  have hB_amb : MeasurableSet B := ℱ.le (s : ℝ) B hB
  rw [setIntegral_congr_set hEB, setIntegral_congr_set hEB]
  exact ((setIntegral_condExp (ℱ.le (s : ℝ)) (hX_int t) hB).symm.trans
    (setIntegral_congr_ae hB_amb ((hX_ce s t hst).mono fun _ h _ ↦ h))).symm

end PosTimeMartingale

section CausalWhiteNoiseLift

/-- Canonical probability space in `Type` carrying a space-time white noise $W'$ that is causal
and has future increments independent of $\mathcal{F}'_t$ for **every** $t \ge 0$. -/
theorem exists_causal_whiteNoise_allTime :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (ℱ' : Filtration ℝ mΩ') (W' : (ℝ × ℝ → ℝ) → Ω' → ℝ),
      IsLineSpaceTimeWhiteNoise μ' W' ∧
      (∀ ψ : ℝ × ℝ → ℝ, Measurable (W' ψ)) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → Measurable[ℱ' t] (W' ψ)) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
        Indep (MeasurableSpace.comap (W' ψ) inferInstance) (ℱ' t) μ') := by
  classical
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  let H := Lp ℝ 2 ν
  let K : H → H → ℝ := fun u v ↦ inner ℝ u v
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner id
  let Ω' : Type := H → ℝ
  let μ' : Measure Ω' := gaussianProcessLaw (0 : H → ℝ) K hK
  let toL2 : (ℝ × ℝ → ℝ) → H := fun φ ↦ if h : MemLp φ 2 ν then h.toLp φ else 0
  let W' : (ℝ × ℝ → ℝ) → Ω' → ℝ := fun φ om ↦ om (toL2 φ)
  have hgp_eval : IsGaussianProcess (fun (u : H) (om : Ω') ↦ om u) μ' :=
    isGaussianProcess_eval_gaussianProcessLaw (0 : H → ℝ) K hK
  have hgp : IsGaussianProcess W' μ' := hgp_eval.comp_right toL2
  have hmean : ∀ u : H, ∫ om, om u ∂μ' = 0 := fun u ↦ integral_eval_gaussianProcessLaw 0 K hK u
  have hlp : ∀ u : H, MemLp (fun om : Ω' ↦ om u) 2 μ' := fun u ↦
    (hgp_eval.hasGaussianLaw_eval u).memLp_two
  have hcov_eval : ∀ u v : H, cov[fun om : Ω' ↦ om u, fun om : Ω' ↦ om v; μ'] = K u v :=
    covariance_eval_gaussianProcessLaw 0 K hK
  have hmul : ∀ u v : H, ∫ om, om u * om v ∂μ' = inner ℝ u v := fun u v ↦ by
    have hcov := covariance_eq_sub (hlp u) (hlp v)
    rw [hmean u, zero_mul, sub_zero, hcov_eval u v] at hcov
    simpa [Pi.mul_apply, K] using hcov.symm
  have hi : ∀ a b : H, Integrable (fun om : Ω' ↦ om a * om b) μ' := fun a b ↦
    (hlp a).integrable_mul (hlp b)
  have hsum_sq : ∀ {n : ℕ} (c : Fin n → ℝ) (u : Fin n → H),
      ∫ om, (∑ i : Fin n, c i * om (u i)) ^ 2 ∂μ' =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * inner ℝ (u i) (u j) := fun c u ↦ by
    have hexp : ∀ om : Ω', (∑ i, c i * om (u i)) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (om (u i) * om (u j)) := fun om ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hmul]
  have hzero_sq : ∀ {f : Ω' → ℝ}, MemLp f 2 μ' → (∫ om, f om ^ 2 ∂μ' = 0) → f =ᵐ[μ'] 0 :=
    fun hf h0 ↦ by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp h0]
        with om hom; exact sq_eq_zero_iff.mp hom
  have htoL2 : ∀ {φ} (h : MemLp φ 2 ν), toL2 φ = h.toLp φ := fun h ↦ by
    simp only [toL2, h, ↓reduceDIte]
  have hW' : IsLineSpaceTimeWhiteNoise μ' W' := by
    refine ⟨hgp, ?_, ?_, ?_, fun φ _ ↦ hmean (toL2 φ), fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
    · have h0 : toL2 0 = 0 := by
        rw [htoL2 MemLp.zero]
        exact Lp.ext (MemLp.coeFn_toLp MemLp.zero |>.trans (Lp.coeFn_zero ℝ 2 _).symm)
      exact hzero_sq (hlp _) (by simp [W', h0, sq, hmul])
    · intro φ₁ φ₂ h₁ h₂
      have hadd : toL2 (φ₁ + φ₂) = toL2 φ₁ + toL2 φ₂ := by
        rw [htoL2 (h₁.add h₂), htoL2 h₁, htoL2 h₂]; exact MemLp.toLp_add h₁ h₂
      have hzero := hzero_sq ((hlp (toL2 (φ₁ + φ₂))).sub ((hlp (toL2 φ₁)).add (hlp (toL2 φ₂)))) (by
        let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
        let p : Fin 3 → H := fun i ↦
          if i = 0 then toL2 (φ₁ + φ₂) else if i = 1 then toL2 φ₁ else toL2 φ₂
        have hfn : (fun om : Ω' ↦ (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2) =
            fun om ↦ (∑ i : Fin 3, c i * om (p i)) ^ 2 := funext fun om ↦ by
          simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false]; ring
        change ∫ om, (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2 ∂μ' = 0
        rw [hfn, hsum_sq c p]
        simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false, hadd,
          inner_add_left, inner_add_right, real_inner_comm (toL2 φ₂) (toL2 φ₁)]; ring)
      filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
    · intro c φ hφ
      have hsm : toL2 (c • φ) = c • toL2 φ := by
        rw [htoL2 (hφ.const_smul c), htoL2 hφ]; exact MemLp.toLp_const_smul c hφ
      have hzero := hzero_sq ((hlp (toL2 (c • φ))).sub ((hlp (toL2 φ)).const_mul c)) (by
        let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -c
        let p : Fin 2 → H := fun i ↦ if i = 0 then toL2 (c • φ) else toL2 φ
        have hfn : (fun om : Ω' ↦ (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2) =
            fun om ↦ (∑ i : Fin 2, a i * om (p i)) ^ 2 := funext fun om ↦ by
          simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false]; ring
        change ∫ om, (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2 ∂μ' = 0
        rw [hfn, hsum_sq a p]
        simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false, hsm,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring)
      filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
    · rw [show (fun om ↦ W' φ₁ om * W' φ₂ om) = fun om ↦ om (toL2 φ₁) * om (toL2 φ₂) from rfl,
        hmul, htoL2 h₁, htoL2 h₂, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z hz₁ hz₂; simp [hz₁, hz₂, mul_comm]
  let pastH : ℝ → Set H := fun t ↦ {u : H | ∀ᵐ z ∂ν, t < z.1 → u z = 0}
  let ℱ' : Filtration ℝ (inferInstance : MeasurableSpace Ω') :=
    { seq := fun t ↦ ⨆ u ∈ pastH t, MeasurableSpace.comap (fun om : Ω' ↦ om u) inferInstance
      mono' := fun s t hst ↦ iSup₂_mono' fun u hu ↦ ⟨u, by
        have hu' : ∀ᵐ z ∂ν, s < z.1 → u z = 0 := hu
        filter_upwards [hu'] with z hz hlt; exact hz (hst.trans_lt hlt), le_rfl⟩
      le' := fun t ↦ iSup₂_le fun u _ ↦ (measurable_pi_apply u).comap_le }
  refine ⟨Ω', inferInstance, μ', inferInstance, ℱ', W', hW',
    fun ψ ↦ measurable_pi_apply (toL2 ψ), ?_, ?_⟩
  · intro t _ ψ hψ hsupp
    have hmem : toL2 ψ ∈ pastH t := by
      change ∀ᵐ z ∂ν, t < z.1 → (toL2 ψ) z = 0
      rw [htoL2 hψ]
      filter_upwards [hψ.coeFn_toLp] with z hz hlt; rw [hz, hsupp z hlt]
    exact Measurable.mono (comap_measurable (fun om : Ω' ↦ om (toL2 ψ)))
      (le_iSup₂ (f := fun (u : H) (_ : u ∈ pastH t) ↦
        MeasurableSpace.comap (fun om : Ω' ↦ om u) inferInstance) (toL2 ψ) hmem) le_rfl
  · intro t _ ψ hψ hsupp
    let u₀ : H := toL2 ψ
    have horth : ∀ v ∈ pastH t, K u₀ v = 0 := fun v hv ↦ by
      change inner ℝ (toL2 ψ) v = 0
      rw [htoL2 hψ, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hψ.coeFn_toLp, hv] with z hz hvz
      by_cases hle : z.1 ≤ t
      · simp [hz, hsupp z hle]
      · simp [hvz (not_le.mp hle)]
    let mFin : Finset (pastH t) → MeasurableSpace Ω' := fun S ↦
      ⨆ v ∈ S, MeasurableSpace.comap (fun om : Ω' ↦ om v.val) inferInstance
    have hInd_fin : ∀ S : Finset (pastH t),
        Indep (MeasurableSpace.comap (W' ψ) inferInstance) (mFin S) μ' := fun S ↦ by
      let I : Finset H := insert u₀ (S.image Subtype.val)
      have hI : HasGaussianLaw (fun om : Ω' ↦ I.restrict om) μ' := hgp_eval.hasGaussianLaw I
      let Llin : (I → ℝ) →ₗ[ℝ] (Unit → ℝ) × (S → ℝ) :=
        { toFun := fun x ↦ (fun _ ↦ x ⟨u₀, Finset.mem_insert_self _ _⟩,
            fun v ↦ x ⟨v.val.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ v.property)⟩)
          map_add' := fun _ _ ↦ by ext <;> rfl
          map_smul' := fun _ _ ↦ by ext <;> rfl }
      let Lc : (I → ℝ) →L[ℝ] (Unit → ℝ) × (S → ℝ) := Llin.toContinuousLinearMap
      have hG : HasGaussianLaw (fun om : Ω' ↦
          (fun _ : Unit ↦ om u₀, fun v : S ↦ om v.val.val)) μ' :=
        hI.map_of_measurable Lc Lc.continuous.measurable
      have hIndFun : IndepFun (fun om : Ω' ↦ fun _ : Unit ↦ om u₀)
          (fun om : Ω' ↦ fun v : S ↦ om v.val.val) μ' :=
        HasGaussianLaw.indepFun_of_covariance_eval hG fun _ v ↦ by
          rw [hcov_eval u₀ v.val.val]; exact horth v.val.val v.val.property
      refine indep_of_indep_of_le_right (hIndFun.comp (measurable_pi_apply ()) measurable_id) ?_
      refine iSup₂_le fun v hv ↦ ?_
      have hproj : (fun om : Ω' ↦ om v.val) =
          (fun f : S → ℝ ↦ f ⟨v, hv⟩) ∘ (fun om : Ω' ↦ fun w : S ↦ om w.val.val) := rfl
      rw [hproj, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨v, hv⟩ : S)).comap_le
    have hℱ_eq : ℱ' t = ⨆ S : Finset (pastH t), mFin S := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun v hv ↦ le_iSup_of_le ({⟨v, hv⟩} : Finset (pastH t)) ?_
        exact le_iSup₂ (f := fun (w : pastH t) (_ : w ∈ ({⟨v, hv⟩} : Finset (pastH t))) ↦
          MeasurableSpace.comap (fun om : Ω' ↦ om w.val) inferInstance) ⟨v, hv⟩
          (Finset.mem_singleton_self _)
      · refine iSup_le fun S ↦ iSup₂_le fun v _ ↦ ?_
        exact le_iSup₂ (f := fun (u : H) (_ : u ∈ pastH t) ↦
          MeasurableSpace.comap (fun om : Ω' ↦ om u) inferInstance) v.val v.property
    have hdir : Directed (· ≤ ·) mFin := fun S₁ S₂ ↦
      ⟨S₁ ∪ S₂,
        iSup₂_le fun v hv ↦ le_iSup₂ (f := fun (w : pastH t) (_ : w ∈ S₁ ∪ S₂) ↦
          MeasurableSpace.comap (fun om : Ω' ↦ om w.val) inferInstance) v
          (Finset.mem_union_left S₂ hv),
        iSup₂_le fun v hv ↦ le_iSup₂ (f := fun (w : pastH t) (_ : w ∈ S₁ ∪ S₂) ↦
          MeasurableSpace.comap (fun om : Ω' ↦ om w.val) inferInstance) v
          (Finset.mem_union_right S₁ hv)⟩
    rw [hℱ_eq]
    exact (indep_iSup_of_directed_le (fun S ↦ (hInd_fin S).symm)
      (fun S ↦ iSup₂_le fun v _ ↦ (measurable_pi_apply v.val).comap_le)
      (measurable_pi_apply u₀).comap_le hdir).symm

/-- On a product probability space `(Ω × Ω', μ.prod μ')`, a random variable `f ∘ Prod.snd`
independent of `ℱ' t` under `μ'` is independent of `prodFiltration ℱ ℱ' t`. -/
lemma indep_comap_snd_prod {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (ℱ : Filtration ℝ mΩ) (ℱ' : Filtration ℝ mΩ') (t : ℝ)
    {f : Ω' → ℝ} (hf : Measurable f)
    (hind : Indep (MeasurableSpace.comap f inferInstance) (ℱ' t) μ') :
    Indep (MeasurableSpace.comap (fun p : Ω × Ω' ↦ f p.2) inferInstance)
      (prodFiltration ℱ ℱ' t) (μ.prod μ') := by
  let mf : MeasurableSpace (Ω × Ω') := MeasurableSpace.comap (fun p : Ω × Ω' ↦ f p.2) inferInstance
  let C₁ : Set (Set (Ω × Ω')) := {S | MeasurableSet[mf] S}
  let C₂ : Set (Set (Ω × Ω')) :=
    image2 (· ×ˢ ·) {A | MeasurableSet[ℱ t] A} {B | MeasurableSet[ℱ' t] B}
  have hgen1 : mf = MeasurableSpace.generateFrom C₁ :=
    (@MeasurableSpace.generateFrom_measurableSet (Ω × Ω') mf).symm
  have hgen2 : prodFiltration ℱ ℱ' t = MeasurableSpace.generateFrom C₂ :=
    (@generateFrom_prod Ω Ω' (ℱ t) (ℱ' t)).symm
  have hpi1 : IsPiSystem C₁ := by
    intro S₁ hS₁ S₂ hS₂ _; exact @MeasurableSet.inter _ mf _ _ hS₁ hS₂
  have hpi2 : IsPiSystem C₂ := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, prod_inter_prod.symm⟩
  refine IndepSets.indep (hf.comp measurable_snd).comap_le ((prodFiltration ℱ ℱ').le t)
    hpi1 hpi2 hgen1 hgen2 ((IndepSets_iff _ _ _).mpr ?_)
  rintro _ _ ⟨U, hU, rfl⟩ ⟨A, hA, B, hB, rfl⟩
  have hpre : (fun p : Ω × Ω' ↦ f p.2) ⁻¹' U = univ ×ˢ (f ⁻¹' U) := by ext ⟨_, _⟩; simp
  rw [hpre, prod_inter_prod, univ_inter, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul]
  have hind_eq := (Indep_iff _ _ _).mp hind (f ⁻¹' U) B ⟨U, hU, rfl⟩ hB
  rw [hind_eq]; ring

/-- Lifting an all-time causal white noise `W'` on `Ω'` to `Ω × Ω'` preserves the white noise
property, all-time causality, and all-time future independence, and yields an adapted Walsh
integral `J̃` on `(Ω × Ω', μ.prod μ', prodFiltration ℱ ℱ')`. -/
theorem exists_lifted_aux_walshIntegral {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ : Filtration ℝ mΩ} {ℱ' : Filtration ℝ mΩ'}
    {T : ℝ} {W' : (ℝ × ℝ → ℝ) → Ω' → ℝ}
    (hW' : IsLineSpaceTimeWhiteNoise μ' W') (hW'm : ∀ ψ : ℝ × ℝ → ℝ, Measurable (W' ψ))
    (hcausal' : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → Measurable[ℱ' t] (W' ψ))
    (hind' : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
      Indep (MeasurableSpace.comap (W' ψ) inferInstance) (ℱ' t) μ') :
    let Wlift : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ := fun ψ p ↦ W' ψ p.2
    IsLineSpaceTimeWhiteNoise (μ.prod μ') Wlift ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → Measurable[prodFiltration ℱ ℱ' t] (Wlift ψ)) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
      Indep (MeasurableSpace.comap (Wlift ψ) inferInstance) (prodFiltration ℱ ℱ' t) (μ.prod μ')) ∧
    ∃ J' : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ,
      IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T Wlift J' := by
  intro Wlift
  have hmp : MeasurePreserving (Prod.snd : Ω × Ω' → Ω') (μ.prod μ') μ' := measurePreserving_snd
  have hqmp : QuasiMeasurePreserving (Prod.snd : Ω × Ω' → Ω') (μ.prod μ') μ' :=
    hmp.quasiMeasurePreserving
  have hWlift : IsLineSpaceTimeWhiteNoise (μ.prod μ') Wlift := by
    refine ⟨⟨fun I ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have hae : AEMeasurable (fun p : Ω × Ω' ↦ I.restrict (Wlift · p)) (μ.prod μ') :=
        (hW'.isGaussianProcess.hasGaussianLaw I).aemeasurable.comp_quasiMeasurePreserving hqmp
      refine ⟨hae, ?_⟩
      have hmap' : (μ.prod μ').map (fun p : Ω × Ω' ↦ I.restrict (Wlift · p)) =
          μ'.map (fun om' : Ω' ↦ I.restrict (W' · om')) := by
        have hae' : AEMeasurable (fun om' : Ω' ↦ I.restrict (W' · om'))
            ((μ.prod μ').map Prod.snd) := by
          rw [hmp.map_eq]; exact (hW'.isGaussianProcess.hasGaussianLaw I).aemeasurable
        calc (μ.prod μ').map (fun p : Ω × Ω' ↦ I.restrict (Wlift · p))
            = ((μ.prod μ').map Prod.snd).map (fun om' : Ω' ↦ I.restrict (W' · om')) :=
              (AEMeasurable.map_map_of_aemeasurable hae' measurable_snd.aemeasurable).symm
          _ = μ'.map (fun om' : Ω' ↦ I.restrict (W' · om')) := by rw [hmp.map_eq]
      rw [hmap']
      exact (hW'.isGaussianProcess.hasGaussianLaw I).isGaussian_map
    · exact hqmp.ae_eq_comp hW'.map_zero
    · intro φ₁ φ₂ h₁ h₂; exact hqmp.ae_eq_comp (hW'.map_add φ₁ φ₂ h₁ h₂)
    · intro c φ hφ; exact hqmp.ae_eq_comp (hW'.map_smul c φ hφ)
    · intro φ hφ
      have hmul := integral_prod_mul (μ := μ) (ν := μ') (fun _ : Ω ↦ (1 : ℝ)) (W' φ)
      simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at hmul
      change ∫ p : Ω × Ω', W' φ p.2 ∂(μ.prod μ') = 0
      rw [hmul, hW'.integral_eq_zero φ hφ]
    · intro φ₁ φ₂ h₁ h₂
      have hmul := integral_prod_mul (μ := μ) (ν := μ')
        (fun _ : Ω ↦ (1 : ℝ)) (fun om' ↦ W' φ₁ om' * W' φ₂ om')
      simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at hmul
      change ∫ p : Ω × Ω', W' φ₁ p.2 * W' φ₂ p.2 ∂(μ.prod μ') = _
      rw [hmul]
      exact hW'.integral_mul_eq φ₁ φ₂ h₁ h₂
  have hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → Measurable[prodFiltration ℱ ℱ' t] (Wlift ψ) :=
    fun t ht ψ hψ hsupp ↦ (hcausal' t ht ψ hψ hsupp).comp (@measurable_snd Ω Ω' (ℱ t) (ℱ' t))
  have hind : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
      Indep (MeasurableSpace.comap (Wlift ψ) inferInstance) (prodFiltration ℱ ℱ' t) (μ.prod μ') :=
    fun t ht ψ hψ hsupp ↦ indep_comap_snd_prod ℱ ℱ' t (hW'm ψ) (hind' t ht ψ hψ hsupp)
  refine ⟨hWlift, hcausal, hind, exists_isLineWalshIntegralFor_of_causal (T := T) hWlift
    (fun t ht ψ hψ hsupp ↦ ⟨Wlift ψ, hcausal t ht ψ hψ hsupp, EventuallyEq.rfl⟩)
    (fun t ht ψ hψ hsupp A hA ↦
      indep_of_indep_of_le_right (hind t ht ψ hψ hsupp) (measurable_const.indicator hA).comap_le)⟩

end CausalWhiteNoiseLift

end ProbabilityTheory
