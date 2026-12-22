module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.Modification
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Fractional Brownian Motion: Harmonic Covariance Kernel and Locally Hölder Realization

This module defines the fractional Brownian motion (fBM) covariance kernel `fbmCov` for arbitrary
Hurst exponent `H : ℝ`, proves its positive semidefiniteness for every `0 < H ≤ 1` via a
harmonic Fourier-type integral representation on `(0, ∞)` (with `H = 1` handled directly by the
real inner product Gram kernel) together with a sharp negative witness at `H = 2`, introduces the
predicate `IsFractionalBrownianMotion` on canonical real-valued stochastic processes, proves its
equivalence with `IsBrownianReal` at `H = 1 / 2`, establishes marginal laws, stationary increment
variances, strict monotonicity of marginal variances and upper-tail exceedance probabilities, and
constructs an everywhere-continuous locally `γ`-Hölder (`0 < γ < H`) fractional Brownian motion
on the canonical path space `ℝ≥0 → ℝ` for every `0 < H ≤ 1` via Kolmogorov–Chentsov
modification.

## Main declarations

* `ProbabilityTheory.fbmCov`, `ProbabilityTheory.fbmCov_def`, `ProbabilityTheory.fbmCov_apply`,
  `ProbabilityTheory.fbmCov_symm`, `ProbabilityTheory.fbmCov_self`,
  `ProbabilityTheory.fbmCov_zero_left`, `ProbabilityTheory.fbmCov_zero_right`,
  `ProbabilityTheory.fbmCov_half`, `ProbabilityTheory.fbmCov_one`: fractional Brownian covariance
  kernel `C_H(s, t) = (s ^ (2 * H) + t ^ (2 * H) - |t - s| ^ (2 * H)) / 2` and its algebraic API.
* `ProbabilityTheory.isCovarianceKernel_fbmCov`,
  `ProbabilityTheory.not_isCovarianceKernel_fbmCov_two`: positive semidefiniteness of `fbmCov H`
  for `0 < H ≤ 1` and sharpness failure at `H = 2`.
* `ProbabilityTheory.IsFractionalBrownianMotion`,
  `ProbabilityTheory.IsFractionalBrownianMotion.isProbabilityMeasure`,
  `ProbabilityTheory.IsFractionalBrownianMotion.aemeasurable`,
  `ProbabilityTheory.IsFractionalBrownianMotion.integrable_eval`,
  `ProbabilityTheory.IsFractionalBrownianMotion.variance_eval`,
  `ProbabilityTheory.IsFractionalBrownianMotion.hasLaw_eval`,
  `ProbabilityTheory.IsFractionalBrownianMotion.eval_zero_ae_eq_zero`,
  `ProbabilityTheory.IsFractionalBrownianMotion.hasLaw_sub`,
  `ProbabilityTheory.IsFractionalBrownianMotion.integral_sub_sq`,
  `ProbabilityTheory.IsFractionalBrownianMotion.strictMono_variance_eval`,
  `ProbabilityTheory.IsFractionalBrownianMotion.strictMonoOn_measureReal_gt`,
  `ProbabilityTheory.IsFractionalBrownianMotion.congr`:
  fractional Brownian motion predicate, marginal and increment Gaussian laws, variance and tail
  monotonicity, and stability under continuous modification.
* `ProbabilityTheory.isBrownianReal_iff_isFractionalBrownianMotion_half`: equivalence between
  standard Brownian motion `IsBrownianReal` and fractional Brownian motion at `H = 1 / 2`.
* `ProbabilityTheory.exists_continuous_isFractionalBrownianMotion`,
  `ProbabilityTheory.not_isFractionalBrownianMotion_zero`: Kolmogorov–Chentsov existence of an
  everywhere-continuous locally `γ`-Hölder (`0 < γ < H`) fractional Brownian motion on
  `ℝ≥0 → ℝ` for every `0 < H ≤ 1`, and a nontrivial negative witness on `ℝ≥0 → ℝ`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Fractional Brownian covariance kernel -/

section FbmCovariance

/-- The **fractional Brownian motion covariance kernel** with Hurst exponent `H : ℝ`:
`fbmCov H s t = (1 / 2) * (s ^ (2 * H) + t ^ (2 * H) - |t - s| ^ (2 * H))`. -/
noncomputable def fbmCov (H : ℝ) (s t : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H))

/-- Definitional expansion of `fbmCov`. -/
theorem fbmCov_def (H : ℝ) :
    fbmCov H = fun s t : ℝ≥0 ↦
      (1 / 2 : ℝ) *
        ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) :=
  rfl

/-- Pointwise evaluation formula for `fbmCov`. -/
@[grind =]
theorem fbmCov_apply (H : ℝ) (s t : ℝ≥0) :
    fbmCov H s t =
      (1 / 2 : ℝ) *
        ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) :=
  rfl

/-- Symmetry of the fractional Brownian covariance kernel: `fbmCov H s t = fbmCov H t s`. -/
theorem fbmCov_symm (H : ℝ) (s t : ℝ≥0) : fbmCov H s t = fbmCov H t s := by
  simp only [fbmCov_apply, abs_sub_comm]
  ring

/-- Diagonal value of `fbmCov H`: for `H ≠ 0`, `fbmCov H t t = (t : ℝ) ^ (2 * H)`. -/
@[simp]
theorem fbmCov_self {H : ℝ} (hH : H ≠ 0) (t : ℝ≥0) :
    fbmCov H t t = (t : ℝ) ^ (2 * H) := by
  rw [fbmCov_apply, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  ring

/-- Left boundary value of `fbmCov H`: for `H ≠ 0`, `fbmCov H 0 t = 0`. -/
@[simp]
theorem fbmCov_zero_left {H : ℝ} (hH : H ≠ 0) (t : ℝ≥0) : fbmCov H 0 t = 0 := by
  rw [fbmCov_apply, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg,
    Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  ring

/-- Right boundary value of `fbmCov H`: for `H ≠ 0`, `fbmCov H s 0 = 0`. -/
@[simp]
theorem fbmCov_zero_right {H : ℝ} (hH : H ≠ 0) (s : ℝ≥0) : fbmCov H s 0 = 0 := by
  rw [fbmCov_symm, fbmCov_zero_left hH]

/-- At Hurst exponent `H = 1 / 2`, `fbmCov (1 / 2)` reduces to the standard Brownian covariance
kernel `(s, t) ↦ min (s : ℝ) (t : ℝ)`. -/
theorem fbmCov_half (s t : ℝ≥0) : fbmCov (1 / 2) s t = min (s : ℝ) (t : ℝ) := by
  rw [fbmCov_apply, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
    Real.rpow_one]
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · rw [min_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst)]; ring
  · rw [min_eq_right hts, abs_of_nonpos (sub_nonpos.mpr hts)]; ring

/-- At Hurst exponent `H = 1`, `fbmCov 1` equals the rank-one linear kernel `(s, t) ↦ s * t`. -/
@[simp]
theorem fbmCov_one (s t : ℝ≥0) : fbmCov 1 s t = (s : ℝ) * (t : ℝ) := by
  rw [fbmCov_apply, mul_one, Real.rpow_two, Real.rpow_two, Real.rpow_two, sq_abs]
  ring

/-! ### Harmonic integral representation and positive semidefiniteness -/

private lemma integrableOn_one_sub_cos_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H)) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (IntegrableOn.congr_set_ae (t := Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm)
    have hdom : IntegrableOn (fun y : ℝ ↦ (a ^ 2 / 2) * y ^ (1 - 2 * H)) (Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - 2 * H) (t := 1) zero_lt_one).mpr
        (by linarith)).const_mul (a ^ 2 / 2)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hcos : 0 ≤ 1 - Real.cos (a * y) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcos_le : 1 - Real.cos (a * y) ≤ (a * y) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := a * y)]
    rw [Real.norm_of_nonneg (mul_nonneg hcos (Real.rpow_nonneg hy0.le _))]
    calc (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))
        ≤ ((a * y) ^ 2 / 2) * y ^ (-(1 + 2 * H)) :=
          mul_le_mul_of_nonneg_right hcos_le (Real.rpow_nonneg hy0.le _)
      _ = (a ^ 2 / 2) * (y ^ (2 : ℝ) * y ^ (-(1 + 2 * H))) := by rw [Real.rpow_two]; ring
      _ = (a ^ 2 / 2) * y ^ (1 - 2 * H) := by
          rw [← Real.rpow_add hy0]; congr 2; ring
  · have hdom : IntegrableOn (fun y : ℝ ↦ 2 * y ^ (-(1 + 2 * H))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hcos : 0 ≤ 1 - Real.cos (a * y) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcos_le : 1 - Real.cos (a * y) ≤ 2 := by linarith [Real.neg_one_le_cos (a * y)]
    rw [Real.norm_of_nonneg (mul_nonneg hcos (Real.rpow_nonneg hy0.le _))]
    exact mul_le_mul_of_nonneg_right hcos_le (Real.rpow_nonneg hy0.le _)

private lemma harmonic_weight_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
  have hint :
      IntegrableOn (fun y : ℝ ↦ (1 - Real.cos y) * y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
    simpa [one_mul] using integrableOn_one_sub_cos_mul_rpow hH0 hH1 1
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun y hy ↦ zero_lt_one.trans_le hy.1
  have hlow : ∀ y ∈ Icc (1 : ℝ) 2,
      (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) ≤ (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
    intro y hy
    have hcos_le : Real.cos y ≤ Real.cos 1 := by
      have h2pi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨zero_le_one, by linarith⟩
        ⟨by linarith [hy.1], hy.2.trans h2pi⟩ hy.1
    have hpow_le : (2 : ℝ) ^ (-(1 + 2 * H)) ≤ y ^ (-(1 + 2 * H)) := by
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      rw [Real.rpow_neg zero_le_two, Real.rpow_neg hy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _)
        (Real.rpow_le_rpow hy_pos.le hy.2 (by linarith))
    exact mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg zero_le_two _)
      (sub_nonneg.mpr (Real.cos_le_one y))
  have hconst_pos : 0 < (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) := by
    have hcos1_lt : Real.cos 1 < 1 := by
      have h1pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hlt :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨zero_le_one, h1pi⟩ zero_lt_one
      simpa [Real.cos_zero] using hlt
    exact mul_pos (sub_pos.mpr hcos1_lt) (Real.rpow_pos_of_pos two_pos _)
  have hIcc : (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) ≤
      ∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
    calc (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H))
        = ∫ _ in Icc (1 : ℝ) 2, (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) := by
            simp; ring
      _ ≤ ∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H)) :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hint.mono_set hsub) measurableSet_Icc hlow
  have hmono : (∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H))) ≤
      ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (Real.rpow_nonneg (le_of_lt hy) _))
      (.of_forall hsub)
  exact hconst_pos.trans_le (hIcc.trans hmono)

private lemma harmonic_integral_scaling {H : ℝ} (hH0 : 0 < H) {a : ℝ} (ha : 0 ≤ a) :
    (∫ y in Ioi (0 : ℝ), (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) =
      (∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))) * a ^ (2 * H) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
  · have hscale : EqOn (fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H)))
        (fun y : ℝ ↦ a ^ (1 + 2 * H) * ((1 - Real.cos (a * y)) * (a * y) ^ (-(1 + 2 * H))))
        (Ioi (0 : ℝ)) := fun y hy ↦ by
      dsimp only
      rw [Real.mul_rpow ha_pos.le (le_of_lt hy), Real.rpow_neg ha_pos.le]
      have ha_pow : a ^ (1 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      field_simp [ha_pow]
    rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(1 + 2 * H))) 0 ha_pos
    rw [mul_zero, smul_eq_mul] at hchg
    rw [hchg, ← mul_assoc, mul_comm (a ^ (1 + 2 * H)) a⁻¹,
      ← Real.rpow_neg_one a, ← Real.rpow_add ha_pos,
      show (-1 : ℝ) + (1 + 2 * H) = 2 * H by ring, mul_comm]

private lemma harmonic_trig_ident (H : ℝ) (s t : ℝ≥0) (y : ℝ) :
    ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
        Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)) =
      (1 - Real.cos ((s : ℝ) * y)) * y ^ (-(1 + 2 * H)) +
        (1 - Real.cos ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)) -
        (1 - Real.cos (|(t : ℝ) - (s : ℝ)| * y)) * y ^ (-(1 + 2 * H)) := by
  have hcos_abs :
      Real.cos (|(t : ℝ) - (s : ℝ)| * y) = Real.cos (((t : ℝ) - (s : ℝ)) * y) := by
    rcases le_or_gt 0 ((t : ℝ) - (s : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  have hsub : Real.cos (((t : ℝ) - (s : ℝ)) * y) =
      Real.cos ((t : ℝ) * y) * Real.cos ((s : ℝ) * y) +
        Real.sin ((t : ℝ) * y) * Real.sin ((s : ℝ) * y) := by
    rw [sub_mul, Real.cos_sub]
  rw [hcos_abs, hsub]; ring

private lemma integrableOn_harmonic_cos_sin_term {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ≥0) :
    IntegrableOn
      (fun y : ℝ ↦ ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
        Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)))
      (Ioi (0 : ℝ)) := by
  rw [funext (harmonic_trig_ident H s t)]
  exact ((integrableOn_one_sub_cos_mul_rpow hH0 hH1 (s : ℝ)).add
    (integrableOn_one_sub_cos_mul_rpow hH0 hH1 (t : ℝ))).sub
    (integrableOn_one_sub_cos_mul_rpow hH0 hH1 |(t : ℝ) - (s : ℝ)|)

private lemma harmonic_fbmCov_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ≥0) :
    2 * (∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))) * fbmCov H s t =
      ∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
          Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)) := by
  have hs := integrableOn_one_sub_cos_mul_rpow hH0 hH1 (s : ℝ)
  have ht := integrableOn_one_sub_cos_mul_rpow hH0 hH1 (t : ℝ)
  have hst := integrableOn_one_sub_cos_mul_rpow hH0 hH1 |(t : ℝ) - (s : ℝ)|
  have hsplit :
      (∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
          Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H))) =
      (∫ y in Ioi (0 : ℝ), (1 - Real.cos ((s : ℝ) * y)) * y ^ (-(1 + 2 * H))) +
        (∫ y in Ioi (0 : ℝ), (1 - Real.cos ((t : ℝ) * y)) * y ^ (-(1 + 2 * H))) -
        (∫ y in Ioi (0 : ℝ),
          (1 - Real.cos (|(t : ℝ) - (s : ℝ)| * y)) * y ^ (-(1 + 2 * H))) := by
    rw [funext (harmonic_trig_ident H s t)]
    exact (integral_sub (hs.add ht) hst).trans (by
      dsimp only [Pi.add_apply]; rw [integral_add hs ht])
  rw [hsplit, harmonic_integral_scaling hH0 s.coe_nonneg,
    harmonic_integral_scaling hH0 t.coe_nonneg,
    harmonic_integral_scaling hH0 (abs_nonneg _), fbmCov_apply]
  ring

/-- **Positive semidefiniteness of the fractional Brownian covariance kernel**: for every Hurst
exponent `0 < H ≤ 1`, `fbmCov H` is a positive-semidefinite covariance kernel on `ℝ≥0`. -/
theorem isCovarianceKernel_fbmCov {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsCovarianceKernel (fbmCov H) := by
  rcases hH1.eq_or_lt with rfl | hH_lt
  · have heq : fbmCov 1 = fun s t : ℝ≥0 ↦ ⟪(s : ℝ), (t : ℝ)⟫ := by
      ext s t; rw [fbmCov_one, RCLike.inner_apply (𝕜 := ℝ), conj_trivial, mul_comm]
    exact heq ▸ isCovarianceKernel_inner (fun t : ℝ≥0 ↦ (t : ℝ))
  · set w : ℝ := ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))
    have hw_pos : 0 < w := harmonic_weight_pos hH0 hH_lt
    intro I
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by
        simpa only [Matrix.of_apply, star_trivial] using fbmCov_symm H j.val i.val) fun c ↦ ?_
    suffices h2w :
        0 ≤ (2 * w) * (star c ⬝ᵥ ((Matrix.of fun i j : I ↦ fbmCov H i j) *ᵥ c)) from
      nonneg_of_mul_nonneg_right h2w (by positivity)
    let f (i j : I) (y : ℝ) : ℝ :=
      c i * c j *
        (((1 - Real.cos ((i.val : ℝ) * y)) * (1 - Real.cos ((j.val : ℝ) * y)) +
          Real.sin ((i.val : ℝ) * y) * Real.sin ((j.val : ℝ) * y)) * y ^ (-(1 + 2 * H)))
    have hf_int (i j : I) : IntegrableOn (f i j) (Ioi (0 : ℝ)) :=
      (integrableOn_harmonic_cos_sin_term hH0 hH_lt i.val j.val).const_mul (c i * c j)
    have hsum_eq :
        (2 * w) * (star c ⬝ᵥ ((Matrix.of fun i j : I ↦ fbmCov H i j) *ᵥ c)) =
          ∫ y in Ioi (0 : ℝ), ∑ i : I, ∑ j : I, f i j y := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf_int i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hf_int i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∫ y in Ioi (0 : ℝ), f i j y =
          c i * c j * (2 * w * fbmCov H i.val j.val) := by
        simp only [f, integral_const_mul, ← harmonic_fbmCov_eq hH0 hH_lt i.val j.val]
        rfl
      rw [hterm]; ring
    rw [hsum_eq]
    refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
    have hsq : ∑ i : I, ∑ j : I, f i j y =
        ((∑ i : I, c i * (1 - Real.cos ((i.val : ℝ) * y))) ^ 2 +
          (∑ i : I, c i * Real.sin ((i.val : ℝ) * y)) ^ 2) * y ^ (-(1 + 2 * H)) := by
      simp only [f, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hy) _)

/-- **Sharpness witness**: at `H = 2` (outside `(0, 1]`), `fbmCov 2` is not positive semidefinite;
on `{1, 2}` the quadratic form evaluated at `(-2, 1)` equals `-12 < 0`. -/
theorem not_isCovarianceKernel_fbmCov_two : ¬ IsCovarianceKernel (fbmCov 2) := by
  intro hK
  classical
  let I : Finset ℝ≥0 := {1, 2}
  let i₁ : I := ⟨1, by simp [I]⟩
  let i₂ : I := ⟨2, by simp [I]⟩
  have hne : i₁ ≠ i₂ := by intro h; exact absurd (congrArg Subtype.val h) (by norm_num)
  have hpair : (Finset.univ : Finset I) = {i₁, i₂} := by
    ext ⟨x, hx⟩; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx; aesop
  let v : I → ℝ := fun i ↦ if i = i₁ then (-2 : ℝ) else 1
  have hv := (hK I).dotProduct_mulVec_nonneg v
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    hpair, Finset.sum_pair hne, v, ite_true,
    ite_eq_right_iff.mpr (fun h ↦ (hne.symm h).elim)] at hv
  have h11 : fbmCov 2 i₁.val i₁.val = 1 := by simp only [i₁, fbmCov_apply]; norm_num
  have h22 : fbmCov 2 i₂.val i₂.val = 16 := by simp only [i₂, fbmCov_apply]; norm_num
  have h12 : fbmCov 2 i₁.val i₂.val = 8 := by
    simp only [i₁, i₂, fbmCov_apply, NNReal.coe_one, NNReal.coe_ofNat]; norm_num
  have h21 : fbmCov 2 i₂.val i₁.val = 8 := by rw [fbmCov_symm]; exact h12
  rw [h11, h22, h12, h21] at hv
  norm_num at hv

end FbmCovariance

/-! ### Fractional Brownian motion predicate and distributional properties -/

section IsFractionalBrownianMotionDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `X : ℝ≥0 → Ω → ℝ` on `(Ω, P)` is a
**fractional Brownian motion** with Hurst parameter `H : ℝ` if it is a centered Gaussian process
with covariance kernel `fbmCov H` and `P`-almost surely continuous sample paths. -/
structure IsFractionalBrownianMotion (H : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `X` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess X P
  /-- `X t` has zero expectation under `P` for every `t : ℝ≥0`. -/
  integral_eval : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0
  /-- The covariance of `X s` and `X t` under `P` equals `fbmCov H s t`. -/
  covariance_eval : ∀ s t : ℝ≥0, cov[X s, X t; P] = fbmCov H s t
  /-- Sample paths `t ↦ X t ω` are `P`-almost surely continuous on `ℝ≥0`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (X · ω)

namespace IsFractionalBrownianMotion

variable {H : ℝ} {X Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a fractional Brownian motion is a probability measure. -/
theorem isProbabilityMeasure (hX : IsFractionalBrownianMotion H X P) :
    IsProbabilityMeasure P :=
  hX.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `X t` of a fractional Brownian motion is `P`-a.e. measurable. -/
theorem aemeasurable (hX : IsFractionalBrownianMotion H X P) (t : ℝ≥0) : AEMeasurable (X t) P :=
  hX.isGaussianProcess.aemeasurable t

/-- Each coordinate `X t` of a fractional Brownian motion is integrable under `P`. -/
theorem integrable_eval (hX : IsFractionalBrownianMotion H X P) (t : ℝ≥0) :
    Integrable (X t) P :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- The variance of `X t` equals `fbmCov H t t`, which is `(t : ℝ) ^ (2 * H)` for `H ≠ 0`. -/
theorem variance_eval (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0) (t : ℝ≥0) :
    Var[X t; P] = (t : ℝ) ^ (2 * H) := by
  rw [← covariance_self (hX.aemeasurable t), hX.covariance_eval t t, fbmCov_self hH]

/-- Marginal Gaussian law of `X t` for `H ≠ 0`: `X t ∼ N(0, t ^ (2 * H))`. -/
theorem hasLaw_eval (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0) (t : ℝ≥0) :
    HasLaw (X t) (gaussianReal 0 (((t : ℝ) ^ (2 * H)).toNNReal)) P where
  aemeasurable := hX.aemeasurable t
  map_eq := by
    rw [(hX.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, hX.integral_eval t,
      hX.variance_eval hH t]

/-- For `H ≠ 0`, a fractional Brownian motion starts at `0` `P`-almost surely. -/
theorem eval_zero_ae_eq_zero (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) :
    ∀ᵐ ω ∂P, X 0 ω = 0 := by
  have hlaw := hX.hasLaw_eval hH.ne' 0
  rw [NNReal.coe_zero, Real.zero_rpow (by positivity), Real.toNNReal_zero,
    gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

/-- Stationary Gaussian increment law for `H ≠ 0`: `X t - X s ∼ N(0, |t - s| ^ (2 * H))`. -/
theorem hasLaw_sub (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0) (s t : ℝ≥0) :
    HasLaw (X t - X s) (gaussianReal 0 ((|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hgauss : HasGaussianLaw (X t - X s) P := hX.isGaussianProcess.hasGaussianLaw_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ ω, (X t - X s) ω ∂P = 0 := by
    change ∫ ω, (X t ω - X s ω) ∂P = 0
    rw [integral_sub (hX.integrable_eval t) (hX.integrable_eval s), hX.integral_eval t,
      hX.integral_eval s, sub_self]
  have hvar : Var[X t - X s; P] = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
    rw [variance_sub (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two, hX.variance_eval hH t,
      hX.variance_eval hH s, hX.covariance_eval t s, fbmCov_symm, fbmCov_apply]
    ring
  rw [hmean, hvar]

/-- Second increment moment `∫ ω, (X t ω - X s ω) ^ 2 ∂P = |t - s| ^ (2 * H)` (`H ≠ 0`). -/
theorem integral_sub_sq (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0) (s t : ℝ≥0) :
    ∫ ω, (X t ω - X s ω) ^ 2 ∂P = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlaw := hX.hasLaw_sub hH s t
  have hvar :=
    variance_eq_sub (hX.isGaussianProcess.hasGaussianLaw_sub (s := t) (t := s)).memLp_two
  have hmean : ∫ ω, (X t ω - X s ω) ∂P = 0 := by
    rw [integral_sub (hX.integrable_eval t) (hX.integrable_eval s), hX.integral_eval t,
      hX.integral_eval s, sub_self]
  have hvar_eq : Var[X t - X s; P] = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
    rw [hlaw.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)]
  simp only [Pi.pow_apply, Pi.sub_apply] at hvar
  rw [hvar_eq, hmean] at hvar
  linarith

/-- For `0 < H`, the marginal variance `t ↦ Var[X t; P]` is strictly increasing on `ℝ≥0`. -/
theorem strictMono_variance_eval (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) :
    StrictMono (fun t : ℝ≥0 ↦ Var[X t; P]) := fun s t hst ↦ by
  dsimp only
  rw [hX.variance_eval hH.ne' s, hX.variance_eval hH.ne' t]
  exact Real.rpow_lt_rpow s.coe_nonneg (NNReal.coe_lt_coe.mpr hst) (by positivity)

/-- For `0 < H` and every positive threshold `b > 0`, the upper-tail exceedance probability
`t ↦ P.real {ω | b < X t ω}` equals `gaussianQ (b / (t : ℝ) ^ H)` on `(0, ∞)` and is
strictly increasing on `Set.Ioi (0 : ℝ≥0)`. -/
theorem strictMonoOn_measureReal_gt (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun t : ℝ≥0 ↦ P.real {ω | b < X t ω}) (Set.Ioi (0 : ℝ≥0)) := by
  have htail (t : ℝ≥0) (ht : 0 < t) :
      P.real {ω | b < X t ω} = gaussianQ (b / (t : ℝ) ^ H) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
    have hv_pos : (0 : ℝ) < (t : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos ht_pos _
    set v : ℝ≥0 := ((t : ℝ) ^ (2 * H)).toNNReal
    have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
    have hsqrt : √(v : ℝ) = (t : ℝ) ^ H := by
      rw [Real.coe_toNNReal _ hv_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le,
        show 2 * H * (1 / 2) = H by ring]
    have hlaw := hX.hasLaw_eval hH.ne' t
    rw [hlaw.measureReal_eq (p := fun y : ℝ ↦ b < y) measurableSet_Ioi]
    change (gaussianReal 0 v).real (Set.Ioi b) = gaussianQ (b / (t : ℝ) ^ H)
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne b, zero_sub, hsqrt,
      neg_div, gaussianQ_eq_cdf_neg]
  intro s hs t ht hst
  dsimp only
  rw [htail s hs, htail t ht]
  refine strictAnti_gaussianQ ?_
  have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs
  exact div_lt_div_of_pos_left hb (Real.rpow_pos_of_pos hs_pos H)
    (Real.rpow_lt_rpow hs_pos.le (NNReal.coe_lt_coe.mpr hst) hH)

private lemma covariance_eq_of_ae_eq {P : Measure Ω} {f₁ f₂ g₁ g₂ : Ω → ℝ}
    (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω hωf hωg
  rw [hωf, hωg]

/-- Any `P`-almost-surely continuous modification of a fractional Brownian motion is again a
fractional Brownian motion with the same Hurst parameter. -/
theorem congr (hX : IsFractionalBrownianMotion H X P) (hXY : IsModification P X Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) : IsFractionalBrownianMotion H Y P where
  isGaussianProcess := hX.isGaussianProcess.congr hXY
  integral_eval t := by rw [← integral_congr_ae (hXY t), hX.integral_eval t]
  covariance_eval s t := by
    rw [← covariance_eq_of_ae_eq (hXY s) (hXY t), hX.covariance_eval s t]
  ae_continuous := hY_cont

end IsFractionalBrownianMotion

/-- **Equivalence with standard Brownian motion at `H = 1 / 2`**: a process
`X : ℝ≥0 → Ω → ℝ` is a standard Brownian motion (`IsBrownianReal X P`) if and only if
it is a fractional Brownian motion with Hurst parameter `1 / 2`. -/
theorem isBrownianReal_iff_isFractionalBrownianMotion_half
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsBrownianReal X P ↔ IsFractionalBrownianMotion (1 / 2) X P where
  mp hB :=
    { isGaussianProcess := hB.isGaussianProcess
      integral_eval := hB.integral_eval
      covariance_eval := fun s t ↦ by rw [hB.covariance_eval s t, fbmCov_half, NNReal.coe_min]
      ae_continuous := hB.cont }
  mpr hX :=
    { toIsPreBrownianReal := hX.isGaussianProcess.isPreBrownianReal_of_covariance hX.integral_eval
        fun s t hst ↦ by
          rw [hX.covariance_eval s t, fbmCov_half, min_eq_left (by exact_mod_cast hst)]
      cont := hX.ae_continuous }

end IsFractionalBrownianMotionDef

/-! ### Canonical Kolmogorov–Chentsov construction and non-vacuity witnesses -/

section CanonicalFbmExistence

private lemma fbm_canonical_hasLaw_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (s t : ℝ≥0) :
    HasLaw (fun ω : ℝ≥0 → ℝ ↦ ω t - ω s)
      (gaussianReal 0 ((|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal))
      (gaussianProcessLaw 0 (fbmCov H) (isCovarianceKernel_fbmCov hH0 hH1)) := by
  set hK := isCovarianceKernel_fbmCov hH0 hH1
  set P := gaussianProcessLaw 0 (fbmCov H) hK
  have hgp : IsGaussianProcess (fun r (ω : ℝ≥0 → ℝ) ↦ ω r) P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (fbmCov H) hK
  have hgauss : HasGaussianLaw (fun ω : ℝ≥0 → ℝ ↦ ω t - ω s) P :=
    hgp.hasGaussianLaw_fun_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ ω, (ω t - ω s) ∂P = 0 := by
    rw [integral_sub (hgp.hasGaussianLaw_eval t).integrable (hgp.hasGaussianLaw_eval s).integrable,
      integral_eval_gaussianProcessLaw 0 (fbmCov H) hK t,
      integral_eval_gaussianProcessLaw 0 (fbmCov H) hK s]
    simp
  have hvar :
      Var[fun ω : ℝ≥0 → ℝ ↦ ω t - ω s; P] = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
    change Var[(fun ω : ℝ≥0 → ℝ ↦ ω t) - (fun ω : ℝ≥0 → ℝ ↦ ω s); P] = _
    rw [variance_sub (hgp.hasGaussianLaw_eval t).memLp_two (hgp.hasGaussianLaw_eval s).memLp_two,
      variance_eval_gaussianProcessLaw 0 (fbmCov H) hK t,
      variance_eval_gaussianProcessLaw 0 (fbmCov H) hK s,
      covariance_eval_gaussianProcessLaw 0 (fbmCov H) hK t s,
      fbmCov_self hH0.ne' t, fbmCov_self hH0.ne' s, fbmCov_symm, fbmCov_apply]
    ring
  rw [hmean, hvar]

private lemma fbm_canonical_integral_abs_sub_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {p : ℝ} (hp : 0 < p) (s t : ℝ≥0) :
    ∫ ω, |ω t - ω s| ^ p
        ∂gaussianProcessLaw 0 (fbmCov H) (isCovarianceKernel_fbmCov hH0 hH1) =
      stdGaussianAbsMoment p * dist s t ^ (p * H) := by
  set v : ℝ≥0 := (|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal
  have hlaw := fbm_canonical_hasLaw_sub hH0 hH1 s t
  have hcomp : ∫ ω, |ω t - ω s| ^ p
        ∂gaussianProcessLaw 0 (fbmCov H) (isCovarianceKernel_fbmCov hH0 hH1) =
      ∫ z, |z| ^ p ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
  rw [hcomp]
  have hv_coe : (v : ℝ) = dist s t ^ (2 * H) := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), NNReal.dist_eq, abs_sub_comm]
  by_cases hv : v = 0
  · have hd0 : dist s t = 0 := by
      have hpow0 : dist s t ^ (2 * H) = 0 := by rw [← hv_coe, hv, NNReal.coe_zero]
      exact (Real.rpow_eq_zero dist_nonneg (by positivity)).mp hpow0
    rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
      hd0, Real.zero_rpow (by positivity), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ dist s t ^ (p * H) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
        ← Real.rpow_mul dist_nonneg, show 2 * H * (1 / 2 * p) = p * H by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

private lemma fbm_canonical_isAEKolmogorovProcess {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {p : ℝ} (hp : 0 < p) :
    IsAEKolmogorovProcess (fun t (ω : ℝ≥0 → ℝ) ↦ ω t)
      (gaussianProcessLaw 0 (fbmCov H) (isCovarianceKernel_fbmCov hH0 hH1))
      p (p * H) (stdGaussianAbsMoment p).toNNReal := by
  set hK := isCovarianceKernel_fbmCov hH0 hH1
  set P := gaussianProcessLaw 0 (fbmCov H) hK
  refine ⟨fun t ω ↦ ω t, IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t ↦ measurable_pi_apply t) (fun s t ↦ ?_) hp (mul_pos hp hH0),
    fun _ ↦ EventuallyEq.rfl⟩
  have hlaw := fbm_canonical_hasLaw_sub hH0 hH1 t s
  have hint_real := dist_comm t s ▸ fbm_canonical_integral_abs_sub_rpow hH0 hH1 hp t s
  have hg := hlaw.map_eq ▸
    integrable_abs_rpow_gaussianReal ((|(s : ℝ) - (t : ℝ)| ^ (2 * H)).toNNReal) hp.le
  have hint_X : Integrable (fun ω : ℝ≥0 → ℝ ↦ |ω s - ω t| ^ p) P :=
    (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_X
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  refine le_of_eq ?_
  calc ∫⁻ ω, edist (ω s) (ω t) ^ p ∂P
      = ∫⁻ ω, ENNReal.ofReal (|ω s - ω t| ^ p) ∂P := lintegral_congr fun ω ↦ by
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    _ = ENNReal.ofReal (∫ ω, |ω s - ω t| ^ p ∂P) := hlint.symm
    _ = ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p * H) := by
          rw [hint_real, ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg p),
            ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl

/-- **Existence of everywhere-continuous locally Hölder fractional Brownian motion**: for every
Hurst parameter `0 < H ≤ 1`, there exist a probability measure `P` on the `[Nontrivial]` canonical
path space `ℝ≥0 → ℝ` and a fractional Brownian motion
`X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ` under `P` whose sample paths are everywhere continuous
on `ℝ≥0` and everywhere `γ`-Hölder on `Set.Icc 0 T` (hence locally `γ`-Hölder on
`ℝ≥0`) for every `0 < γ < H` and `T : ℝ≥0`. -/
theorem exists_continuous_isFractionalBrownianMotion {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion H X P ∧ (∀ ω, Continuous (X · ω)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
        ∀ T : ℝ≥0, MemHolderOn γ (X · ω) (Icc 0 T)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
        MemHolderLocally γ (X · ω)) := by
  classical
  set hK := isCovarianceKernel_fbmCov hH0 hH1
  set P : Measure (ℝ≥0 → ℝ) := gaussianProcessLaw 0 (fbmCov H) hK
  let coord : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
  have hseq (m : ℕ) : ∃ Xm : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsModification P coord Xm ∧ (∀ ω, Continuous (Xm · ω)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0),
        0 < (γ : ℝ) → (γ : ℝ) < H - H / ((m : ℝ) + 2) →
        ∀ T : ℝ≥0, MemHolderOn γ (Xm · ω) (Icc 0 T)) := by
    have hpm : 0 < ((m : ℝ) + 2) / H := div_pos (by positivity) hH0
    have hqm : 1 < ((m : ℝ) + 2) / H * H := by
      rw [div_mul_cancel₀ _ hH0.ne']; linarith
    obtain ⟨Xm, hXm_mod, hXm_cont, hXm_hold, _, _⟩ :=
      (fbm_canonical_isAEKolmogorovProcess hH0 hH1 hpm).exists_locallyHolder_modification_nnreal
        hqm
    refine ⟨Xm, hXm_mod, hXm_cont, fun ω γ hγ₀ hγ T ↦ hXm_hold ω γ hγ₀ ?_ T⟩
    have hthresh : (((m : ℝ) + 2) / H * H - 1) / (((m : ℝ) + 2) / H) =
        H - H / ((m : ℝ) + 2) := by
      field_simp [hH0.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
    rwa [hthresh]
  choose Xm hXm_mod hXm_cont hXm_hold using hseq
  let Good : (ℝ≥0 → ℝ) → Prop :=
    fun ω ↦ ∀ m : ℕ, ∀ t : ℝ≥0, Xm 0 t ω = Xm m t ω
  have hind_all : ∀ᵐ ω ∂P, Good ω :=
    ae_all_iff.mpr fun m ↦ ((hXm_mod 0).symm.trans (hXm_mod m)).indistinguishable_of_continuous
      (.of_forall (hXm_cont 0)) (.of_forall (hXm_cont m))
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ if Good ω then Xm 0 t ω else 0
  have hX_mod : IsModification P coord X := isModification_iff.mpr fun t ↦ by
    filter_upwards [hXm_mod 0 t, hind_all] with ω hω0 hgood
    simpa only [X, ite_eq_left hgood] using hω0
  have hX_cont (ω : ℝ≥0 → ℝ) : Continuous (X · ω) := by
    by_cases hgood : Good ω
    · rw [show (X · ω) = (Xm 0 · ω) by ext; simp [X, ite_eq_left hgood]]; exact hXm_cont 0 ω
    · rw [show (X · ω) = fun _ ↦ 0 by ext; simp [X, ite_eq_right hgood]]
      exact continuous_const
  have hX_hold (ω : ℝ≥0 → ℝ) (γ : ℝ≥0)
      (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < H) (T : ℝ≥0) :
      MemHolderOn γ (X · ω) (Icc 0 T) := by
    by_cases hgood : Good ω
    · have hgap : 0 < H - (γ : ℝ) := sub_pos.mpr hγ
      obtain ⟨m, hm⟩ := exists_nat_gt (H / (H - (γ : ℝ)))
      have hdiv_lt : H / ((m : ℝ) + 2) < H - (γ : ℝ) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
        have hm1 : H < (m : ℝ) * (H - (γ : ℝ)) := (div_lt_iff₀ hgap).mp hm
        nlinarith
      rw [show (X · ω) = (Xm m · ω) by ext t; simp only [X, ite_eq_left hgood]; exact hgood m t]
      exact hXm_hold m ω γ hγ₀ (by linarith) T
    · rw [show (X · ω) = fun _ ↦ 0 by ext; simp [X, ite_eq_right hgood]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc 0 T)⟩
  have hX_fbm : IsFractionalBrownianMotion H X P :=
    { isGaussianProcess := (isGaussianProcess_eval_gaussianProcessLaw 0 (fbmCov H) hK).congr hX_mod
      integral_eval := fun t ↦ by
        rw [← integral_congr_ae (hX_mod t), integral_eval_gaussianProcessLaw 0 (fbmCov H) hK t]
        rfl
      covariance_eval := fun s t ↦ by
        rw [← IsFractionalBrownianMotion.covariance_eq_of_ae_eq (hX_mod s) (hX_mod t),
          covariance_eval_gaussianProcessLaw 0 (fbmCov H) hK s t]
      ae_continuous := .of_forall hX_cont }
  exact ⟨P, inferInstance, X, hX_fbm, hX_cont, hX_hold,
    fun ω γ hγ₀ hγ ↦ memHolderLocally_nnreal_iff.mpr (hX_hold ω γ hγ₀ hγ)⟩

/-- **Non-tautology witness on the `[Nontrivial]` canonical path space `ℝ≥0 → ℝ`**: for any
nonzero Hurst parameter `H ≠ 0` and any probability measure `P` on `ℝ≥0 → ℝ` (for instance
the Dirac mass at the zero path), the identically zero process is not a fractional Brownian
motion because `Var[0; P] = 0 ≠ 1 = fbmCov H 1 1`. -/
theorem not_isFractionalBrownianMotion_zero {H : ℝ} (hH : H ≠ 0)
    (P : Measure (ℝ≥0 → ℝ)) :
    ¬ IsFractionalBrownianMotion H (fun _ _ ↦ (0 : ℝ)) P := fun hX ↦ by
  have hvar := hX.variance_eval hH 1
  change Var[(0 : (ℝ≥0 → ℝ) → ℝ); P] = ((1 : ℝ≥0) : ℝ) ^ (2 * H) at hvar
  rw [variance_zero, NNReal.coe_one, Real.one_rpow] at hvar
  exact zero_ne_one hvar

end CanonicalFbmExistence

end ProbabilityTheory
