module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized $p$-Trigonometric Functions

This module develops the generalized $p$-trigonometric functions $\pi_p$, $\arcsin_p$, $\sin_p$,
and $\cos_p$ for real exponents $p > 1$, which provide the canonical phase-plane parametrization
for one-dimensional half-linear ordinary differential equations and $p$-Laplacian eigenvalue
problems.

Starting from the generalized half-period $\pi_p = 2\pi / (p \sin(\pi / p))$ and the improper
integral $\arcsin_p(y) = \int_0^y (1 - |s|^p)^{-1/p}\,ds$, we establish the Beta-reflection
evaluation $\pi_p = \int_{-1}^1 (1 - |s|^p)^{-1/p}\,ds$, invert $\arcsin_p$ on $[-1, 1]$ onto
$[-\pi_p/2, \pi_p/2]$, and extend $\sin_p$ globally to $\mathbb{R}$ by reflection and
$2\pi_p$-periodicity via the continuous triangle-wave fold
$x \mapsto (\pi_p / \pi) \arcsin(\sin(\pi x / \pi_p))$. Setting $\cos_p(x) = \sin_p'(x)$, we prove
the generalized Pythagorean identity $|\sin_p(x)|^p + |\cos_p(x)|^p = 1$, global $C^1$ regularity
of both $\sin_p$ and the signed-power cosine $\Phi_p(\cos_p)$ with the half-linear ODE
$\bigl(\Phi_p(\cos_p)\bigr)' = -(p - 1)\,\Phi_p(\sin_p)$, global Lipschitz bounds for $\sin_p$,
$\Phi_p(\cos_p)$, and the $p$-Prüfer forcing function $\Phi_p(\cos_p)\,\sin_p$ together with its
sharp minimum on $[-\pi_p/2, 0]$, and global $p$-polar coordinate reconstruction on
$\mathbb{R}^2 \setminus \{(0, 0)\}$.

## Main declarations

* `Real.piP`, `Real.piP_def`, `Real.piP_pos`, `Real.piP_two`,
  `Real.piP_div_two_eq_integral`, `Real.piP_eq_integral`: generalized constant $\pi_p$ and its
  Euler Beta integral identities.
* `Real.arcsinP`, `Real.arcsinP_def`, `Real.arcsinP_zero`, `Real.arcsinP_neg`,
  `Real.arcsinP_one`, `Real.arcsinP_neg_one`, `Real.arcsinP_two`,
  `Real.continuousOn_arcsinP`, `Real.hasDerivAt_arcsinP`, `Real.strictMonoOn_arcsinP`,
  `Real.bijOn_arcsinP`: generalized arcsine and its analytic and order-bijective properties.
* `Real.sinP`, `Real.sinP_def`, `Real.cosP`, `Real.cosP_def`: global generalized $p$-sine and
  $p$-cosine functions on $\mathbb{R}$.
* `Real.sinP_two`, `Real.cosP_two`, `Real.sinP_zero`, `Real.cosP_zero`,
  `Real.sinP_piP_div_two`, `Real.sinP_neg_piP_div_two`, `Real.cosP_piP_div_two`,
  `Real.cosP_neg_piP_div_two`, `Real.sinP_piP`, `Real.cosP_piP`: Euclidean specialization and
  special values.
* `Real.sinP_neg`, `Real.cosP_neg`, `Real.sinP_piP_sub`, `Real.cosP_piP_sub`,
  `Real.sinP_add_piP`, `Real.cosP_add_piP`, `Real.sinP_add_two_piP`, `Real.cosP_add_two_piP`:
  parity, reflection, half-period antiperiodicity, and $2\pi_p$-periodicity.
* `Real.abs_sinP_le_one`, `Real.abs_cosP_le_one`, `Real.abs_sinP_rpow_add_abs_cosP_rpow`,
  `Real.sinP_pos_of_mem_Ioo`, `Real.sinP_neg_of_mem_Ioo`, `Real.cosP_pos_of_mem_Ioo`,
  `Real.strictMonoOn_sinP`, `Real.arcsinP_sinP`, `Real.sinP_arcsinP`: range bounds, generalized
  Pythagorean identity, sign intervals, strict monotonicity, and inverse laws.
* `Real.hasDerivAt_sinP`, `Real.contDiff_one_sinP`, `Real.continuous_cosP`,
  `Real.hasDerivAt_signedPower_cosP`, `Real.contDiff_one_signedPower_cosP`: global $C^1$ calculus
  and half-linear ODE for $\sin_p$ and $\Phi_p(\cos_p)$.
* `Real.lipschitzWith_one_sinP`, `Real.lipschitzWith_signedPower_cosP`,
  `Real.hasDerivAt_signedPower_cosP_mul_sinP`, `Real.abs_cosP_rpow_sub_mul_abs_sinP_rpow`,
  `Real.lipschitzWith_signedPower_cosP_mul_sinP`,
  `Real.continuous_signedPower_cosP_mul_sinP`, `Real.signedPower_cosP_mul_sinP_add_piP`,
  `Real.signedPower_cosP_mul_sinP_neg`, `Real.signedPower_cosP_mul_sinP_nonpos_of_mem_Icc`,
  `Real.signedPower_cosP_mul_sinP_nonneg_of_mem_Icc`,
  `Real.signedPower_cosP_mul_sinP_neg_of_mem_Ioo`,
  `Real.abs_signedPower_cosP_mul_sinP_le`, `Real.neg_le_signedPower_cosP_mul_sinP`,
  `Real.isLeast_signedPower_cosP_mul_sinP`: global Lipschitz constants and sharp extremal analysis
  of the $p$-Prüfer forcing product $\Phi_p(\cos_p)\,\sin_p$.
* `Real.exists_pPolar`: $p$-polar coordinate reconstruction on $\mathbb{R}^2 \setminus \{(0, 0)\}$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Manifold
open scoped Topology

namespace Real

/-! ### Private calculus helpers -/

/-- If `F` is continuous on `ℝ`, has derivative `g t` for every `t` with `0 < |t - x₀| < δ`,
and `g` is continuous at `x₀`, then `F` has derivative `g x₀` at `x₀`. -/
private lemma hasDerivAt_of_continuousAt_deriv {F g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hF : Continuous F)
    (hderiv : ∀ t, 0 < |t - x₀| → |t - x₀| < δ → HasDerivAt F (g t) t)
    (hg : ContinuousAt g x₀) :
    HasDerivAt F (g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη_pos, fun t ht hdist ↦ ?_⟩
  rw [mem_compl_singleton_iff] at ht
  rw [Real.dist_eq] at hdist ⊢
  have hdist_δ : |t - x₀| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_η : |t - x₀| < η := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hlt hF.continuousOn
      (fun y hy ↦ hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne)) (by
        rw [abs_of_neg (sub_neg.mpr hy.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hdist_δ
        linarith [hy.1]))
    have hslope' : slope F x₀ t = g c := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, hslope]
    rw [hslope']
    have hc_dist : dist c x₀ < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hdist_η
      linarith [hc.1]
    simpa [Real.dist_eq] using hη hc_dist
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hgt hF.continuousOn
      (fun y hy ↦ hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.1.ne')) (by
        rw [abs_of_pos (sub_pos.mpr hy.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hdist_δ
        linarith [hy.2]))
    rw [slope_def_field, ← hslope]
    have hc_dist : dist c x₀ < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdist_η
      linarith [hc.2]
    simpa [Real.dist_eq] using hη hc_dist

/-- For `1 < p`, `t ↦ |t| ^ p` is differentiable everywhere on `ℝ` with derivative
`p * signedPower p s`. -/
private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] (fun t : ℝ ↦ (-t) ^ p) := by
      filter_upwards [gt_mem_nhds hs] with t ht
      rw [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-s) ^ (p - 1) * (-1)) s := by
      have h := ((hasDerivAt_id s).neg).rpow_const (p := p) (Or.inl (neg_pos.mpr hs).ne')
      exact h.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    refine hneg.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [signedPower_of_neg p hs]
    ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mem_compl_singleton_iff] at ht
    have ht0 : 0 < |t| := abs_pos.mpr ht
    rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (rpow_nonneg ht0.le _)]
    calc |t| ^ p / |t| = |t| ^ (p - 1 + 1) / |t| := by ring_nf
      _ = |t| ^ (p - 1) * |t| / |t| := by rw [rpow_add_one ht0.ne']
      _ = |t| ^ (p - 1) := mul_div_cancel_right₀ _ ht0.ne'
      _ ≤ |t| ^ (p - 1) := le_rfl
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] (fun t : ℝ ↦ t ^ p) := by
      filter_upwards [lt_mem_nhds hs] with t ht
      rw [abs_of_pos ht]
    have hpos : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
      hasDerivAt_rpow_const (Or.inl hs.ne')
    refine hpos.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [signedPower_of_nonneg hp hs.le]

/-! ### The generalized constant `π_p` and its Beta integral -/

/-- The generalized constant $\pi_p = \frac{2\pi}{p \sin(\pi / p)}$ for $p \in \mathbb{R}$. -/
def piP (p : ℝ) : ℝ := 2 * π / (p * sin (π / p))

/-- Definitional unfolding of `Real.piP`. -/
theorem piP_def (p : ℝ) : piP p = 2 * π / (p * sin (π / p)) := by
  rw [piP]

/-- For every $p > 1$, the generalized constant $\pi_p$ is strictly positive. -/
theorem piP_pos {p : ℝ} (hp : 1 < p) : 0 < piP p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsin : 0 < sin (π / p) :=
    sin_pos_of_pos_of_lt_pi (div_pos pi_pos hp0) ((div_lt_iff₀ hp0).mpr (by nlinarith [pi_pos]))
  exact div_pos (by positivity) (mul_pos hp0 hsin)

/-- At $p = 2$, the generalized constant $\pi_2$ equals $\pi$. -/
@[simp, grind =]
theorem piP_two : piP 2 = π := by
  rw [piP_def, sin_pi_div_two, mul_one, mul_div_cancel_left₀ _ two_ne_zero]

/-- For $p > 1$, the improper integrand $(1 - |s|^p)^{-1/p}$ is interval-integrable on $[-1, 1]$. -/
private lemma intervalIntegrable_one_sub_abs_rpow_Icc {p : ℝ} (hp : 1 < p) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) volume (-1) 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have h01_raw : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ p) ^ (-(1 / p))) volume 0 1 := by
    convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hp0 hb using 1
    ext s; ring_nf
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) volume 0 1 := by
    refine h01_raw.congr fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    rw [abs_of_pos hs.1]
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) volume (-1) 0 := by
    have h := (h01.comp_sub_left 0).symm
    simpa only [zero_sub, abs_neg, sub_zero] using h
  exact hm10.trans h01

/-- Half-period integral representation: for $p > 1$,
$\pi_p / 2 = \int_0^1 (1 - s^p)^{-1/p}\,ds$. -/
theorem piP_div_two_eq_integral {p : ℝ} (hp : 1 < p) :
    piP p / 2 = ∫ s in (0 : ℝ)..1, (1 - s ^ p) ^ (-(1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hbeta := TauCeti.integral_one_sub_rpow_rpow hp0 hb
  have hexp : (1 - 1 / p) - 1 = -(1 / p) := by ring
  rw [hexp] at hbeta
  rw [hbeta, ProbabilityTheory.beta, one_div]
  have hadd : p⁻¹ + (1 - p⁻¹) = 1 := by ring
  rw [hadd, Gamma_one, div_one, Gamma_mul_Gamma_one_sub, piP_def]
  rw [show π * p⁻¹ = π / p from (div_eq_mul_inv π p).symm]
  ring

/-- Full-period integral representation: for $p > 1$,
$\pi_p = \int_{-1}^1 (1 - |s|^p)^{-1/p}\,ds$. -/
theorem piP_eq_integral {p : ℝ} (hp : 1 < p) :
    piP p = ∫ s in (-1 : ℝ)..1, (1 - |s| ^ p) ^ (-(1 / p)) := by
  have hI := intervalIntegrable_one_sub_abs_rpow_Icc hp
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) volume 0 1 :=
    hI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num) right_mem_uIcc)
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) volume (-1) 0 :=
    hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hm10 h01]
  have hsym : (∫ s in (-1 : ℝ)..0, (1 - |s| ^ p) ^ (-(1 / p))) =
      ∫ s in (0 : ℝ)..1, (1 - |s| ^ p) ^ (-(1 / p)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p)))
    simpa only [neg_zero, abs_neg] using h.symm
  have hpos : (∫ s in (0 : ℝ)..1, (1 - |s| ^ p) ^ (-(1 / p))) =
      ∫ s in (0 : ℝ)..1, (1 - s ^ p) ^ (-(1 / p)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [abs_of_nonneg hs.1]
  rw [hsym, hpos, ← piP_div_two_eq_integral hp]
  ring

/-! ### The generalized arcsine `arcsin_p` -/

/-- The generalized $p$-arcsine function $\arcsin_p(y) = \int_0^y (1 - |s|^p)^{-1/p}\,ds$. -/
def arcsinP (p y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, (1 - |s| ^ p) ^ (-(1 / p))

/-- Definitional unfolding of `Real.arcsinP`. -/
theorem arcsinP_def (p y : ℝ) :
    arcsinP p y = ∫ s in (0 : ℝ)..y, (1 - |s| ^ p) ^ (-(1 / p)) := by
  rw [arcsinP]

@[simp, grind =]
theorem arcsinP_zero (p : ℝ) : arcsinP p 0 = 0 := by
  simp [arcsinP_def]

@[simp, grind =]
theorem arcsinP_neg (p y : ℝ) : arcsinP p (-y) = -arcsinP p y := by
  rw [arcsinP_def, arcsinP_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := y)
    (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p)))
  simp only [neg_zero, abs_neg] at h
  rw [intervalIntegral.integral_symm (-y) 0, h]

/-- Value of $\arcsin_p$ at $1$: for $p > 1$, $\arcsin_p(1) = \pi_p / 2$. -/
theorem arcsinP_one {p : ℝ} (hp : 1 < p) : arcsinP p 1 = piP p / 2 := by
  rw [arcsinP_def, piP_div_two_eq_integral hp]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [abs_of_nonneg hs.1]

/-- Value of $\arcsin_p$ at $-1$: for $p > 1$, $\arcsin_p(-1) = -\pi_p / 2$. -/
theorem arcsinP_neg_one {p : ℝ} (hp : 1 < p) : arcsinP p (-1) = -(piP p / 2) := by
  rw [arcsinP_neg, arcsinP_one hp]

/-- For $p > 1$, $\arcsin_p$ is continuous on $[-1, 1]$. -/
theorem continuousOn_arcsinP {p : ℝ} (hp : 1 < p) : ContinuousOn (arcsinP p) (Icc (-1) 1) := by
  have hI := intervalIntegrable_one_sub_abs_rpow_Icc hp
  have h0 : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; norm_num
  have hcont := intervalIntegral.continuousOn_primitive_interval' hI h0
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hcont
  simpa only [← arcsinP_def] using hcont

/-- For $p > 1$ and $y \in (-1, 1)$, $\arcsin_p$ is differentiable at $y$ with derivative
$(1 - |y|^p)^{-1/p}$. -/
theorem hasDerivAt_arcsinP {p y : ℝ} (hp : 1 < p) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (arcsinP p) ((1 - |y| ^ p) ^ (-(1 / p))) y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hI := intervalIntegrable_one_sub_abs_rpow_Icc hp
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) volume 0 y := by
    refine hI.mono_set (uIcc_subset_uIcc ?_ ?_) <;>
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    · norm_num
    · exact Ioo_subset_Icc_self hy
  have hcontOn : ContinuousOn (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) (Ioo (-1) 1) := by
    refine (continuousOn_const.sub (continuous_abs.continuousOn.rpow_const fun s _ ↦
      Or.inr hp0.le)).rpow_const fun s hs ↦ Or.inl ?_
    have habs : |s| < 1 := abs_lt.mpr hs
    have hpow : |s| ^ p < 1 := by
      calc |s| ^ p < 1 ^ p := rpow_lt_rpow (abs_nonneg s) habs hp0
        _ = 1 := one_rpow p
    exact sub_ne_zero.mpr hpow.ne'
  have hcontAt : ContinuousAt (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) y :=
    hcontOn.continuousAt (Ioo_mem_nhds hy.1 hy.2)
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (1 - |s| ^ p) ^ (-(1 / p))) (𝓝 y) volume :=
    hcontOn.stronglyMeasurableAtFilter isOpen_Ioo y hy
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  simpa only [← arcsinP_def] using hderiv

/-- For $p > 1$, $\arcsin_p$ is strictly increasing on $[-1, 1]$. -/
theorem strictMonoOn_arcsinP {p : ℝ} (hp : 1 < p) : StrictMonoOn (arcsinP p) (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (continuousOn_arcsinP hp) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [(hasDerivAt_arcsinP hp hy).deriv]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |y| < 1 := abs_lt.mpr hy
  have h1 : 0 < 1 - |y| ^ p := by
    have hpow : |y| ^ p < 1 := by
      calc |y| ^ p < 1 ^ p := rpow_lt_rpow (abs_nonneg y) habs hp0
        _ = 1 := one_rpow p
    linarith
  exact rpow_pos_of_pos h1 _

/-- For $p > 1$, $\arcsin_p$ maps $[-1, 1]$ bijectively onto $[-\pi_p / 2, \pi_p / 2]$. -/
theorem bijOn_arcsinP {p : ℝ} (hp : 1 < p) :
    BijOn (arcsinP p) (Icc (-1) 1) (Icc (-(piP p / 2)) (piP p / 2)) := by
  refine ⟨fun y hy ↦ ?_, (strictMonoOn_arcsinP hp).injOn, fun x hx ↦ ?_⟩
  · constructor
    · rw [← arcsinP_neg_one hp]
      exact (strictMonoOn_arcsinP hp).monotoneOn (by norm_num) hy hy.1
    · rw [← arcsinP_one hp]
      exact (strictMonoOn_arcsinP hp).monotoneOn hy (by norm_num) hy.2
  · have hx' : x ∈ Icc (arcsinP p (-1)) (arcsinP p 1) := by
      rwa [arcsinP_neg_one hp, arcsinP_one hp]
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (continuousOn_arcsinP hp) hx'

/-- At $p = 2$, $\arcsin_2$ agrees with the classical $\arcsin$ on $[-1, 1]$. -/
theorem arcsinP_two {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : arcsinP 2 y = arcsin y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hgt
  · rw [arcsinP_neg_one one_lt_two, piP_two, arcsin_neg_one]
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · rw [arcsinP_one one_lt_two, piP_two, arcsin_one]
  have hdiff : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ arcsinP 2 s - arcsin s) 0 t := by
    intro t ht
    have h1 := hasDerivAt_arcsinP (p := 2) one_lt_two ht
    have h2 := hasDerivAt_arcsin (x := t) (by linarith [ht.1]) (by linarith [ht.2])
    have hsub : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have heq : (1 - |t| ^ (2 : ℝ)) ^ (-(1 / (2 : ℝ))) = 1 / √(1 - t ^ 2) := by
      rw [rpow_two, sq_abs, rpow_neg hsub.le, sqrt_eq_rpow, ← one_div]
    rw [heq] at h1
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hconst : arcsinP 2 y - arcsin y = arcsinP 2 0 - arcsin 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hdiff t ht).deriv) ⟨hgt, hlt⟩ (by norm_num)
  simp only [arcsinP_zero, arcsin_zero, sub_zero] at hconst
  linarith

/-! ### Private folding and principal-branch properties -/

/-- The triangle-wave fold `(piP p / π) * arcsin (sin (π * x / piP p))` lands in
`[-piP p / 2, piP p / 2]` for `1 < p`. -/
private lemma foldPiP_mem_Icc {p : ℝ} (hp : 1 < p) (x : ℝ) :
    (piP p / π) * arcsin (sin (π * x / piP p)) ∈ Icc (-(piP p / 2)) (piP p / 2) := by
  have hpos : 0 < piP p / π := div_pos (piP_pos hp) pi_pos
  have hlo := neg_pi_div_two_le_arcsin (sin (π * x / piP p))
  have hhi := arcsin_le_pi_div_two (sin (π * x / piP p))
  constructor
  · calc -(piP p / 2) = (piP p / π) * (-(π / 2)) := by field_simp [pi_ne_zero]
      _ ≤ (piP p / π) * arcsin (sin (π * x / piP p)) :=
        mul_le_mul_of_nonneg_left hlo hpos.le
  · calc (piP p / π) * arcsin (sin (π * x / piP p))
        ≤ (piP p / π) * (π / 2) := mul_le_mul_of_nonneg_left hhi hpos.le
      _ = piP p / 2 := by field_simp [pi_ne_zero]

/-- On `[-piP p / 2, piP p / 2]`, the triangle-wave fold is the identity. -/
private lemma foldPiP_eq_self {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Icc (-(piP p / 2)) (piP p / 2)) :
    (piP p / π) * arcsin (sin (π * x / piP p)) = x := by
  have hT : 0 < piP p := piP_pos hp
  have hlo : -(π / 2) ≤ π * x / piP p := by
    rw [le_div_iff₀ hT]
    have := mul_le_mul_of_nonneg_left hx.1 pi_pos.le
    linarith
  have hhi : π * x / piP p ≤ π / 2 := by
    rw [div_le_iff₀ hT]
    have := mul_le_mul_of_nonneg_left hx.2 pi_pos.le
    linarith
  rw [arcsin_sin hlo hhi]
  field_simp [pi_ne_zero, hT.ne']

/-- When `cos (π * x / piP p) ≠ 0`, the triangle-wave fold lands strictly inside
`(-piP p / 2, piP p / 2)`. -/
private lemma foldPiP_mem_Ioo_of_cos_ne_zero {p x : ℝ} (hp : 1 < p)
    (hcos : cos (π * x / piP p) ≠ 0) :
    (piP p / π) * arcsin (sin (π * x / piP p)) ∈ Ioo (-(piP p / 2)) (piP p / 2) := by
  have hpos : 0 < piP p / π := div_pos (piP_pos hp) pi_pos
  have hsq : sin (π * x / piP p) ^ 2 < 1 := by
    have hpyth := sin_sq_add_cos_sq (π * x / piP p)
    have hcpos : 0 < cos (π * x / piP p) ^ 2 := sq_pos_of_ne_zero hcos
    linarith
  have habs : |sin (π * x / piP p)| < 1 := by
    have hlt : |sin (π * x / piP p)| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (sin (π * x / piP p))]
  have hlo : -(π / 2) < arcsin (sin (π * x / piP p)) :=
    neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp habs).1
  have hhi : arcsin (sin (π * x / piP p)) < π / 2 :=
    arcsin_lt_pi_div_two.mpr (abs_lt.mp habs).2
  constructor
  · calc -(piP p / 2) = (piP p / π) * (-(π / 2)) := by field_simp [pi_ne_zero]
      _ < (piP p / π) * arcsin (sin (π * x / piP p)) :=
        mul_lt_mul_of_pos_left hlo hpos
  · calc (piP p / π) * arcsin (sin (π * x / piP p))
        < (piP p / π) * (π / 2) := mul_lt_mul_of_pos_left hhi hpos
      _ = piP p / 2 := by field_simp [pi_ne_zero]

/-- Derivative of the triangle-wave fold wherever `cos (π * x / piP p) ≠ 0`. -/
private lemma hasDerivAt_foldPiP {p x : ℝ} (hp : 1 < p) (hcos : cos (π * x / piP p) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (piP p / π) * arcsin (sin (π * t / piP p)))
      (if 0 ≤ cos (π * x / piP p) then 1 else -1) x := by
  have hT : 0 < piP p := piP_pos hp
  have hsq : sin (π * x / piP p) ^ 2 < 1 := by
    have hpyth := sin_sq_add_cos_sq (π * x / piP p)
    have hcpos : 0 < cos (π * x / piP p) ^ 2 := sq_pos_of_ne_zero hcos
    linarith
  have habs : |sin (π * x / piP p)| < 1 := by
    have hlt : |sin (π * x / piP p)| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (sin (π * x / piP p))]
  have hlin : HasDerivAt (fun t : ℝ ↦ π * t / piP p) (π / piP p) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul π).div_const (piP p))
  have hsin : HasDerivAt (fun t : ℝ ↦ sin (π * t / piP p))
      (cos (π * x / piP p) * (π / piP p)) x :=
    (hasDerivAt_sin _).comp x hlin
  have harcsin : HasDerivAt arcsin (1 / √(1 - sin (π * x / piP p) ^ 2)) (sin (π * x / piP p)) :=
    hasDerivAt_arcsin (x := sin (π * x / piP p))
      (by linarith [(abs_lt.mp habs).1]) (by linarith [(abs_lt.mp habs).2])
  have hcomp := (harcsin.comp x hsin).const_mul (piP p / π)
  refine hcomp.congr_deriv ?_
  have hsqrt : √(1 - sin (π * x / piP p) ^ 2) = |cos (π * x / piP p)| := by
    have hpyth : 1 - sin (π * x / piP p) ^ 2 = cos (π * x / piP p) ^ 2 := by
      linarith [sin_sq_add_cos_sq (π * x / piP p)]
    rw [hpyth, sqrt_sq_eq_abs]
  rw [hsqrt]
  split_ifs with hge
  · have hcpos : 0 < cos (π * x / piP p) := lt_of_le_of_ne hge (Ne.symm hcos)
    rw [abs_of_pos hcpos]
    field_simp [pi_ne_zero, hT.ne', hcpos.ne']
  · have hcneg : cos (π * x / piP p) < 0 := not_le.mp hge
    rw [abs_of_neg hcneg]
    field_simp [pi_ne_zero, hT.ne', hcneg.ne]

/-- Isolation of zeros of `t ↦ cos (π * t / piP p)`: if `cos (π * x / piP p) = 0` and
`0 < |t - x| < piP p / 2`, then `cos (π * t / piP p) ≠ 0`. -/
private lemma cos_ne_zero_of_abs_sub_lt {p x t : ℝ} (hp : 1 < p)
    (hcos : cos (π * x / piP p) = 0) (hpos : 0 < |t - x|) (hlt : |t - x| < piP p / 2) :
    cos (π * t / piP p) ≠ 0 := by
  have hT : 0 < piP p := piP_pos hp
  intro hcost
  rw [cos_eq_zero_iff] at hcos hcost
  obtain ⟨k, hk⟩ := hcos
  obtain ⟨m, hm⟩ := hcost
  have hsub : π * (t - x) / piP p = ((m : ℝ) - k) * π := by
    have : π * t / piP p - π * x / piP p = ((m : ℝ) - k) * π := by linarith
    linarith [show π * (t - x) / piP p = π * t / piP p - π * x / piP p by ring]
  have hmk : |((m : ℝ) - k)| * π < π / 2 := by
    have h1 : |π * (t - x) / piP p| = |((m : ℝ) - k)| * π := by
      rw [hsub, abs_mul, abs_of_pos pi_pos]
    rw [← h1, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hT]
    have := mul_lt_mul_of_pos_left hlt pi_pos
    rw [div_lt_iff₀ hT]
    linarith
  have hlt_half : |((m - k : ℤ) : ℝ)| < 1 / 2 := by
    push_cast
    nlinarith [pi_pos]
  have hzero : m - k = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  have htx : t - x = 0 := by
    have hm_eq : (m : ℝ) = k := by exact_mod_cast sub_eq_zero.mp hzero
    rw [hm_eq, sub_self, zero_mul] at hsub
    have hmul : π * (t - x) = 0 := by
      have := congrArg (· * piP p) hsub
      simpa [div_mul_cancel₀ _ hT.ne'] using this
    exact (mul_eq_zero.mp hmul).resolve_left pi_ne_zero
  rw [htx, abs_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Order isomorphism `Icc (-1) 1 ≃o Icc (-(piP p / 2)) (piP p / 2)` given by `arcsinP p`. -/
private def arcsinPOrderIso {p : ℝ} (hp : 1 < p) :
    Icc (-1 : ℝ) 1 ≃o Icc (-(piP p / 2)) (piP p / 2) where
  toFun y := ⟨arcsinP p y.val, (bijOn_arcsinP hp).mapsTo y.property⟩
  invFun u := ⟨Function.invFunOn (arcsinP p) (Icc (-1) 1) u.val,
    Function.invFunOn_mem ((bijOn_arcsinP hp).surjOn u.property)⟩
  left_inv y := Subtype.ext <|
    (bijOn_arcsinP hp).injOn
      (Function.invFunOn_mem ((bijOn_arcsinP hp).surjOn ((bijOn_arcsinP hp).mapsTo y.property)))
      y.property (Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn
          ((bijOn_arcsinP hp).mapsTo y.property)))
  right_inv u := Subtype.ext <| Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn u.property)
  map_rel_iff' {y₁ y₂} := by
    change arcsinP p y₁.val ≤ arcsinP p y₂.val ↔ y₁.val ≤ y₂.val
    exact (strictMonoOn_arcsinP hp).le_iff_le y₁.property y₂.property

/-- Continuity of the principal inverse of `arcsinP p` on `[-piP p / 2, piP p / 2]`. -/
private lemma continuousOn_invFunOn_arcsinP {p : ℝ} (hp : 1 < p) :
    ContinuousOn (Function.invFunOn (arcsinP p) (Icc (-1) 1)) (Icc (-(piP p / 2)) (piP p / 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp (arcsinPOrderIso hp).toHomeomorph.symm.continuous

/-- Oddness of the principal inverse of `arcsinP p` on `[-piP p / 2, piP p / 2]`. -/
private lemma invFunOn_arcsinP_neg {p u : ℝ} (hp : 1 < p)
    (hu : u ∈ Icc (-(piP p / 2)) (piP p / 2)) :
    Function.invFunOn (arcsinP p) (Icc (-1) 1) (-u) =
      -Function.invFunOn (arcsinP p) (Icc (-1) 1) u := by
  have hnegu : -u ∈ Icc (-(piP p / 2)) (piP p / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hy_mem := Function.invFunOn_mem ((bijOn_arcsinP hp).surjOn hu)
  have hnegy_mem : -Function.invFunOn (arcsinP p) (Icc (-1) 1) u ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
  have h1 := Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn hnegu)
  have h2 : arcsinP p (-Function.invFunOn (arcsinP p) (Icc (-1) 1) u) = -u := by
    rw [arcsinP_neg, Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn hu)]
  exact (bijOn_arcsinP hp).injOn
    (Function.invFunOn_mem ((bijOn_arcsinP hp).surjOn hnegu)) hnegy_mem (h1.trans h2.symm)

/-- Derivative of the principal inverse of `arcsinP p` on `(-piP p / 2, piP p / 2)`. -/
private lemma hasDerivAt_invFunOn_arcsinP {p u : ℝ} (hp : 1 < p)
    (hu : u ∈ Ioo (-(piP p / 2)) (piP p / 2)) :
    HasDerivAt (Function.invFunOn (arcsinP p) (Icc (-1) 1))
      ((1 - |Function.invFunOn (arcsinP p) (Icc (-1) 1) u| ^ p) ^ (1 / p)) u := by
  set y := Function.invFunOn (arcsinP p) (Icc (-1) 1) u
  have huIcc : u ∈ Icc (-(piP p / 2)) (piP p / 2) := Ioo_subset_Icc_self hu
  have hyIcc : y ∈ Icc (-1 : ℝ) 1 := Function.invFunOn_mem ((bijOn_arcsinP hp).surjOn huIcc)
  have hy_eq : arcsinP p y = u := Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn huIcc)
  have hyIoo : y ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne hyIcc.1 ?_
      rintro heq
      rw [← heq, arcsinP_neg_one hp] at hy_eq
      linarith [hu.1]
    · refine lt_of_le_of_ne hyIcc.2 ?_
      rintro heq
      rw [heq, arcsinP_one hp] at hy_eq
      linarith [hu.2]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1y : 0 < 1 - |y| ^ p := by
    have habs : |y| < 1 := abs_lt.mpr hyIoo
    have hpow : |y| ^ p < 1 := by
      calc |y| ^ p < 1 ^ p := rpow_lt_rpow (abs_nonneg y) habs hp0
        _ = 1 := one_rpow p
    linarith
  have hd_pos : 0 < (1 - |y| ^ p) ^ (-(1 / p)) := rpow_pos_of_pos h1y _
  have hcont : ContinuousAt (Function.invFunOn (arcsinP p) (Icc (-1) 1)) u :=
    (continuousOn_invFunOn_arcsinP hp).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hfg : ∀ᶠ t in 𝓝 u, arcsinP p (Function.invFunOn (arcsinP p) (Icc (-1) 1) t) = t := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with t ht
    exact Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn ht)
  have hinv := (hasDerivAt_arcsinP hp hyIoo).of_local_left_inverse hcont hd_pos.ne' hfg
  refine hinv.congr_deriv ?_
  rw [rpow_neg h1y.le, inv_inv]

/-! ### Generalized $p$-sine and $p$-cosine: definitions, symmetries, and calculus -/

/-- The generalized $p$-sine function $\sin_p : \mathbb{R} \to [-1, 1]$, inverting $\arcsin_p$ on
$[-\pi_p / 2, \pi_p / 2]$ and extended to $\mathbb{R}$ by reflection across $\pi_p / 2$ and
$2\pi_p$-periodicity. -/
def sinP (p x : ℝ) : ℝ :=
  Function.invFunOn (arcsinP p) (Icc (-1) 1) ((piP p / π) * arcsin (sin (π * x / piP p)))

/-- Definitional unfolding of `Real.sinP`. -/
theorem sinP_def (p x : ℝ) :
    sinP p x =
      Function.invFunOn (arcsinP p) (Icc (-1) 1) ((piP p / π) * arcsin (sin (π * x / piP p))) := by
  rw [sinP]

/-- The generalized $p$-cosine function $\cos_p(x) = \frac{d}{dx} \sin_p(x)$. -/
def cosP (p x : ℝ) : ℝ := deriv (sinP p) x

/-- Definitional unfolding of `Real.cosP`. -/
theorem cosP_def (p x : ℝ) : cosP p x = deriv (sinP p) x := by
  rw [cosP]

/-- For $p > 1$, $\sin_p$ is continuous on $\mathbb{R}$. -/
theorem continuous_sinP {p : ℝ} (hp : 1 < p) : Continuous (sinP p) := by
  have hfold : Continuous (fun x : ℝ ↦ (piP p / π) * arcsin (sin (π * x / piP p))) := by
    fun_prop
  have hcomp := (continuousOn_invFunOn_arcsinP hp).comp_continuous hfold (foldPiP_mem_Icc hp)
  have hfun : (Function.invFunOn (arcsinP p) (Icc (-1) 1) ∘
      fun x : ℝ ↦ (piP p / π) * arcsin (sin (π * x / piP p))) = sinP p :=
    funext fun x ↦ (sinP_def p x).symm
  rwa [hfun] at hcomp

/-- Range bound for $\sin_p$: for $p > 1$ and $x \in \mathbb{R}$, $|\sin_p(x)| \le 1$. -/
theorem abs_sinP_le_one {p : ℝ} (hp : 1 < p) (x : ℝ) : |sinP p x| ≤ 1 :=
  abs_le.mpr (Function.invFunOn_mem ((bijOn_arcsinP hp).surjOn (foldPiP_mem_Icc hp x)))

/-- Right-inverse identity: for $p > 1$ and $x \in [-\pi_p / 2, \pi_p / 2]$,
$\arcsin_p(\sin_p(x)) = x$. -/
theorem arcsinP_sinP {p x : ℝ} (hp : 1 < p) (hx : x ∈ Icc (-(piP p / 2)) (piP p / 2)) :
    arcsinP p (sinP p x) = x := by
  rw [sinP_def, foldPiP_eq_self hp hx]
  exact Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn hx)

/-- Left-inverse identity: for $p > 1$ and $y \in [-1, 1]$, $\sin_p(\arcsin_p(y)) = y$. -/
theorem sinP_arcsinP {p y : ℝ} (hp : 1 < p) (hy : y ∈ Icc (-1 : ℝ) 1) :
    sinP p (arcsinP p y) = y := by
  have hmem := (bijOn_arcsinP hp).mapsTo hy
  rw [sinP_def, foldPiP_eq_self hp hmem]
  exact (bijOn_arcsinP hp).injOn
    (Function.invFunOn_mem ((bijOn_arcsinP hp).surjOn hmem)) hy
    (Function.invFunOn_eq ((bijOn_arcsinP hp).surjOn hmem))

/-- Oddness of $\sin_p$: for $p > 1$ and $x \in \mathbb{R}$, $\sin_p(-x) = -\sin_p(x)$. -/
theorem sinP_neg {p : ℝ} (hp : 1 < p) (x : ℝ) : sinP p (-x) = -sinP p x := by
  rw [sinP_def, sinP_def, show π * (-x) / piP p = -(π * x / piP p) by ring,
    sin_neg, arcsin_neg, mul_neg]
  exact invFunOn_arcsinP_neg hp (foldPiP_mem_Icc hp x)

/-- Reflection symmetry of $\sin_p$: for $p > 1$ and $x \in \mathbb{R}$,
$\sin_p(\pi_p - x) = \sin_p(x)$. -/
theorem sinP_piP_sub {p : ℝ} (hp : 1 < p) (x : ℝ) : sinP p (piP p - x) = sinP p x := by
  have hT : piP p ≠ 0 := (piP_pos hp).ne'
  rw [sinP_def, sinP_def, show π * (piP p - x) / piP p = π - π * x / piP p by field_simp [hT],
    sin_pi_sub]

/-- Half-period antiperiodicity of $\sin_p$: for $p > 1$ and $x \in \mathbb{R}$,
$\sin_p(x + \pi_p) = -\sin_p(x)$. -/
theorem sinP_add_piP {p : ℝ} (hp : 1 < p) (x : ℝ) : sinP p (x + piP p) = -sinP p x := by
  have hT : piP p ≠ 0 := (piP_pos hp).ne'
  rw [sinP_def, sinP_def, show π * (x + piP p) / piP p = π * x / piP p + π by field_simp [hT],
    sin_add_pi, arcsin_neg, mul_neg]
  exact invFunOn_arcsinP_neg hp (foldPiP_mem_Icc hp x)

/-- Full-period periodicity of $\sin_p$: for $p > 1$ and $x \in \mathbb{R}$,
$\sin_p(x + 2\pi_p) = \sin_p(x)$. -/
theorem sinP_add_two_piP {p : ℝ} (hp : 1 < p) (x : ℝ) : sinP p (x + 2 * piP p) = sinP p x := by
  rw [show x + 2 * piP p = (x + piP p) + piP p by ring, sinP_add_piP hp, sinP_add_piP hp, neg_neg]

/-- Value of $\sin_p$ at $0$: for $p > 1$, $\sin_p(0) = 0$. -/
theorem sinP_zero {p : ℝ} (hp : 1 < p) : sinP p 0 = 0 := by
  simpa only [arcsinP_zero] using sinP_arcsinP hp (y := 0) (by norm_num)

/-- Value of $\sin_p$ at $\pi_p / 2$: for $p > 1$, $\sin_p(\pi_p / 2) = 1$. -/
theorem sinP_piP_div_two {p : ℝ} (hp : 1 < p) : sinP p (piP p / 2) = 1 := by
  simpa only [arcsinP_one hp] using sinP_arcsinP hp (y := 1) (by norm_num)

/-- Value of $\sin_p$ at $-\pi_p / 2$: for $p > 1$, $\sin_p(-\pi_p / 2) = -1$. -/
theorem sinP_neg_piP_div_two {p : ℝ} (hp : 1 < p) : sinP p (-(piP p / 2)) = -1 := by
  rw [sinP_neg hp, sinP_piP_div_two hp]

/-- Value of $\sin_p$ at $\pi_p$: for $p > 1$, $\sin_p(\pi_p) = 0$. -/
theorem sinP_piP {p : ℝ} (hp : 1 < p) : sinP p (piP p) = 0 := by
  simpa only [zero_add, neg_zero] using (sinP_add_piP hp 0).trans (by rw [sinP_zero hp, neg_zero])

/-- At $p = 2$, $\sin_2$ coincides with the classical sine function on all of $\mathbb{R}$. -/
@[simp, grind =]
theorem sinP_two (x : ℝ) : sinP 2 x = sin x := by
  have hmem : sin x ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_sin x, sin_le_one x⟩
  have hfold : (piP 2 / π) * arcsin (sin (π * x / piP 2)) = arcsinP 2 (sin x) := by
    rw [piP_two, div_self pi_ne_zero, one_mul, mul_div_cancel_left₀ _ pi_ne_zero, arcsinP_two hmem]
  have hsin := sinP_arcsinP one_lt_two hmem
  rw [sinP_def, foldPiP_eq_self one_lt_two ((bijOn_arcsinP one_lt_two).mapsTo hmem)] at hsin
  rw [sinP_def, hfold, hsin]

/-- For $p > 1$, $\sin_p$ is strictly increasing on $[-\pi_p / 2, \pi_p / 2]$. -/
theorem strictMonoOn_sinP {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (sinP p) (Icc (-(piP p / 2)) (piP p / 2)) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hmono : arcsinP p (sinP p y) ≤ arcsinP p (sinP p x) :=
    (strictMonoOn_arcsinP hp).monotoneOn
      (abs_le.mp (abs_sinP_le_one hp y)) (abs_le.mp (abs_sinP_le_one hp x)) hle
  rw [arcsinP_sinP hp hy, arcsinP_sinP hp hx] at hmono
  linarith

/-- For $p > 1$ and $x \in (0, \pi_p)$, $\sin_p(x) > 0$. -/
theorem sinP_pos_of_mem_Ioo {p x : ℝ} (hp : 1 < p) (hx : x ∈ Ioo 0 (piP p)) : 0 < sinP p x := by
  have hT : 0 < piP p := piP_pos hp
  rcases le_or_gt x (piP p / 2) with hle | hgt
  · rw [← sinP_zero hp]
    exact strictMonoOn_sinP hp ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], hle⟩ hx.1
  · rw [← sinP_piP_sub hp, ← sinP_zero hp]
    exact strictMonoOn_sinP hp ⟨by linarith, by linarith⟩
      ⟨by linarith [hx.2], by linarith⟩ (sub_pos.mpr hx.2)

/-- For $p > 1$ and $x \in (-\pi_p, 0)$, $\sin_p(x) < 0$. -/
theorem sinP_neg_of_mem_Ioo {p x : ℝ} (hp : 1 < p) (hx : x ∈ Ioo (-piP p) 0) : sinP p x < 0 := by
  have hneg : -x ∈ Ioo 0 (piP p) := ⟨neg_pos.mpr hx.2, neg_lt.mp hx.1⟩
  have hpos := sinP_pos_of_mem_Ioo hp hneg
  rw [sinP_neg hp] at hpos
  linarith

/-- When `cos (π * x / piP p) = 0`, we have `|sinP p x| = 1`. -/
private lemma abs_sinP_eq_one_of_cos_eq_zero {p x : ℝ} (hp : 1 < p)
    (hcos : cos (π * x / piP p) = 0) : |sinP p x| = 1 := by
  have habs_sin : |sin (π * x / piP p)| = 1 := by
    have hpyth := sin_sq_add_cos_sq (π * x / piP p)
    rw [hcos, zero_pow two_ne_zero, add_zero] at hpyth
    have hsq : |sin (π * x / piP p)| ^ 2 = 1 := by simpa [sq_abs] using hpyth
    nlinarith [abs_nonneg (sin (π * x / piP p))]
  rcases eq_or_eq_neg_of_abs_eq habs_sin with h1 | hm1
  · have hval : sinP p x = 1 := by
      rw [sinP_def, h1, arcsin_one,
        show (piP p / π) * (π / 2) = piP p / 2 by field_simp [pi_ne_zero]]
      have h := sinP_piP_div_two hp
      rw [sinP_def, foldPiP_eq_self hp ⟨by linarith [piP_pos hp], le_rfl⟩] at h
      exact h
    simp [hval]
  · have hval : sinP p x = -1 := by
      rw [sinP_def, hm1, arcsin_neg_one,
        show (piP p / π) * (-(π / 2)) = -(piP p / 2) by field_simp [pi_ne_zero]]
      have h := sinP_neg_piP_div_two hp
      rw [sinP_def, foldPiP_eq_self hp ⟨le_rfl, by linarith [piP_pos hp]⟩] at h
      exact h
    simp [hval]

/-- When `cos (π * x / piP p) ≠ 0`, we have `|sinP p x| < 1`. -/
private lemma abs_sinP_lt_one_of_cos_ne_zero {p x : ℝ} (hp : 1 < p)
    (hcos : cos (π * x / piP p) ≠ 0) : |sinP p x| < 1 := by
  have hT : 0 < piP p := piP_pos hp
  set u := (piP p / π) * arcsin (sin (π * x / piP p))
  have huIoo : u ∈ Ioo (-(piP p / 2)) (piP p / 2) := foldPiP_mem_Ioo_of_cos_ne_zero hp hcos
  have huIcc : u ∈ Icc (-(piP p / 2)) (piP p / 2) := Ioo_subset_Icc_self huIoo
  have hsin_eq : sinP p x = sinP p u := by
    rw [sinP_def, sinP_def, foldPiP_eq_self hp huIcc]
  rw [hsin_eq, abs_lt]
  constructor
  · rw [← sinP_neg_piP_div_two hp]
    exact strictMonoOn_sinP hp ⟨le_rfl, by linarith⟩ huIcc huIoo.1
  · rw [← sinP_piP_div_two hp]
    exact strictMonoOn_sinP hp huIcc ⟨by linarith, le_rfl⟩ huIoo.2

/-- Explicit formula for the derivative of `sinP p` at every point `x : ℝ`. -/
private lemma hasDerivAt_sinP_explicit {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (sinP p)
      ((if 0 ≤ cos (π * x / piP p) then (1 : ℝ) else -1) *
        (1 - |sinP p x| ^ p) ^ (1 / p)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hT : 0 < piP p := piP_pos hp
  let g : ℝ → ℝ := fun t ↦
    (if 0 ≤ cos (π * t / piP p) then (1 : ℝ) else -1) * (1 - |sinP p t| ^ p) ^ (1 / p)
  have haway : ∀ t, cos (π * t / piP p) ≠ 0 → HasDerivAt (sinP p) (g t) t := by
    intro t hcos
    have hu := foldPiP_mem_Ioo_of_cos_ne_zero hp hcos
    have h1 := hasDerivAt_invFunOn_arcsinP hp hu
    have h2 := hasDerivAt_foldPiP hp hcos
    have hcomp := h1.comp t h2
    have hfun : (Function.invFunOn (arcsinP p) (Icc (-1) 1) ∘
        fun s : ℝ ↦ (piP p / π) * arcsin (sin (π * s / piP p))) = sinP p :=
      funext fun s ↦ (sinP_def p s).symm
    rw [hfun] at hcomp
    exact hcomp.congr_deriv (by rw [← sinP_def, mul_comm])
  by_cases hcos : cos (π * x / piP p) = 0
  · have habs_sinP : |sinP p x| = 1 := abs_sinP_eq_one_of_cos_eq_zero hp hcos
    have hgx : g x = 0 := by
      simp [g, habs_sinP, one_rpow, Real.zero_rpow (inv_pos.mpr hp0).ne']
    have hg_cont : ContinuousAt g x := by
      rw [ContinuousAt, hgx, tendsto_zero_iff_norm_tendsto_zero]
      have hrad : ContinuousAt (fun t : ℝ ↦ (1 - |sinP p t| ^ p) ^ (1 / p)) x :=
        ((continuous_const.sub ((continuous_sinP hp).abs.rpow_const fun _ ↦
          Or.inr hp0.le)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le).continuousAt
      have hrad0 : (1 - |sinP p x| ^ p) ^ (1 / p) = 0 := by
        rw [habs_sinP, one_rpow, sub_self, Real.zero_rpow (one_div_pos.mpr hp0).ne']
      have hrad_tend : Tendsto (fun t : ℝ ↦ (1 - |sinP p t| ^ p) ^ (1 / p)) (𝓝 x) (𝓝 0) := by
        simpa only [hrad0] using hrad.tendsto
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hrad_tend
      have habs_if : |(if 0 ≤ cos (π * t / piP p) then (1 : ℝ) else -1)| = 1 := by
        split_ifs <;> norm_num
      have h1nonneg : 0 ≤ 1 - |sinP p t| ^ p := by
        have hle : |sinP p t| ^ p ≤ 1 := by
          calc |sinP p t| ^ p ≤ 1 ^ p := rpow_le_rpow (abs_nonneg _) (abs_sinP_le_one hp t) hp0.le
            _ = 1 := one_rpow p
        linarith
      simp only [g, Real.norm_eq_abs, abs_mul, habs_if, one_mul,
        abs_of_nonneg (rpow_nonneg h1nonneg _), le_rfl]
    refine hasDerivAt_of_continuousAt_deriv (half_pos hT) (continuous_sinP hp) (fun t hpos hlt ↦ ?_)
      hg_cont
    exact haway t (cos_ne_zero_of_abs_sub_lt hp hcos hpos hlt)
  · exact haway x hcos

/-- For $p > 1$, $\sin_p$ is differentiable everywhere on $\mathbb{R}$ with derivative $\cos_p$. -/
theorem hasDerivAt_sinP {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (sinP p) (cosP p x) x := by
  have h := hasDerivAt_sinP_explicit hp x
  rwa [cosP_def, h.deriv]

/-- Explicit representation of $\cos_p(x)$ in terms of $\sin_p(x)$ and the sign of
$\cos(\pi x / \pi_p)$. -/
private lemma cosP_eq_sign_mul {p : ℝ} (hp : 1 < p) (x : ℝ) :
    cosP p x =
      (if 0 ≤ cos (π * x / piP p) then (1 : ℝ) else -1) * (1 - |sinP p x| ^ p) ^ (1 / p) := by
  rw [cosP_def, (hasDerivAt_sinP_explicit hp x).deriv]

/-- Generalized Pythagorean identity: for $p > 1$ and $x \in \mathbb{R}$,
$|\sin_p(x)|^p + |\cos_p(x)|^p = 1$. -/
theorem abs_sinP_rpow_add_abs_cosP_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |sinP p x| ^ p + |cosP p x| ^ p = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1nonneg : 0 ≤ 1 - |sinP p x| ^ p := by
    have hle : |sinP p x| ^ p ≤ 1 := by
      calc |sinP p x| ^ p ≤ 1 ^ p := rpow_le_rpow (abs_nonneg _) (abs_sinP_le_one hp x) hp0.le
        _ = 1 := one_rpow p
    linarith
  have habs_cos : |cosP p x| = (1 - |sinP p x| ^ p) ^ (1 / p) := by
    rw [cosP_eq_sign_mul hp x, abs_mul]
    have habs_if : |(if 0 ≤ cos (π * x / piP p) then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    rw [habs_if, one_mul, abs_of_nonneg (rpow_nonneg h1nonneg _)]
  rw [habs_cos, ← rpow_mul h1nonneg, one_div_mul_cancel hp0.ne', rpow_one]
  ring

/-- Range bound for $\cos_p$: for $p > 1$ and $x \in \mathbb{R}$, $|\cos_p(x)| \le 1$. -/
theorem abs_cosP_le_one {p : ℝ} (hp : 1 < p) (x : ℝ) : |cosP p x| ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hle : |cosP p x| ^ p ≤ 1 ^ p := by
    rw [one_rpow]
    linarith [abs_sinP_rpow_add_abs_cosP_rpow hp x, rpow_nonneg (abs_nonneg (sinP p x)) p]
  by_contra hgt
  push Not at hgt
  have := rpow_lt_rpow zero_le_one hgt hp0
  linarith

/-- At $p = 2$, $\cos_2$ coincides with the classical cosine function on all of $\mathbb{R}$. -/
@[simp, grind =]
theorem cosP_two (x : ℝ) : cosP 2 x = cos x := by
  rw [cosP_def, show sinP 2 = sin from funext sinP_two, (hasDerivAt_sin x).deriv]

/-- Evenness of $\cos_p$: for $p > 1$ and $x \in \mathbb{R}$, $\cos_p(-x) = \cos_p(x)$. -/
theorem cosP_neg {p : ℝ} (hp : 1 < p) (x : ℝ) : cosP p (-x) = cosP p x := by
  have h1 : HasDerivAt (fun t ↦ sinP p (-t)) (cosP p (-x) * (-1)) x :=
    (hasDerivAt_sinP hp (-x)).comp x (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t ↦ sinP p (-t)) (-cosP p x) x := by
    have heq : (fun t ↦ sinP p (-t)) = fun t ↦ -sinP p t := funext (sinP_neg hp)
    rw [heq]
    exact (hasDerivAt_sinP hp x).neg
  linarith [h1.unique h2]

/-- Reflection antisymmetry of $\cos_p$: for $p > 1$ and $x \in \mathbb{R}$,
$\cos_p(\pi_p - x) = -\cos_p(x)$. -/
theorem cosP_piP_sub {p : ℝ} (hp : 1 < p) (x : ℝ) : cosP p (piP p - x) = -cosP p x := by
  have h1 : HasDerivAt (fun t ↦ sinP p (piP p - t)) (cosP p (piP p - x) * (-1)) x :=
    (hasDerivAt_sinP hp (piP p - x)).comp x ((hasDerivAt_const x (piP p)).sub (hasDerivAt_id x)
      |>.congr_deriv (by ring))
  have h2 : HasDerivAt (fun t ↦ sinP p (piP p - t)) (cosP p x) x := by
    have heq : (fun t ↦ sinP p (piP p - t)) = sinP p := funext (sinP_piP_sub hp)
    rw [heq]
    exact hasDerivAt_sinP hp x
  linarith [h1.unique h2]

/-- Half-period antiperiodicity of $\cos_p$: for $p > 1$ and $x \in \mathbb{R}$,
$\cos_p(x + \pi_p) = -\cos_p(x)$. -/
theorem cosP_add_piP {p : ℝ} (hp : 1 < p) (x : ℝ) : cosP p (x + piP p) = -cosP p x := by
  have h1 : HasDerivAt (fun t ↦ sinP p (t + piP p)) (cosP p (x + piP p)) x := by
    have h := (hasDerivAt_sinP hp (x + piP p)).comp x ((hasDerivAt_id x).add_const (piP p))
    exact h.congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun t ↦ sinP p (t + piP p)) (-cosP p x) x := by
    have heq : (fun t ↦ sinP p (t + piP p)) = fun t ↦ -sinP p t := funext (sinP_add_piP hp)
    rw [heq]
    exact (hasDerivAt_sinP hp x).neg
  exact h1.unique h2

/-- Full-period periodicity of $\cos_p$: for $p > 1$ and $x \in \mathbb{R}$,
$\cos_p(x + 2\pi_p) = \cos_p(x)$. -/
theorem cosP_add_two_piP {p : ℝ} (hp : 1 < p) (x : ℝ) : cosP p (x + 2 * piP p) = cosP p x := by
  rw [show x + 2 * piP p = (x + piP p) + piP p by ring, cosP_add_piP hp, cosP_add_piP hp, neg_neg]

/-- Value of $\cos_p$ at $0$: for $p > 1$, $\cos_p(0) = 1$. -/
theorem cosP_zero {p : ℝ} (hp : 1 < p) : cosP p 0 = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [cosP_eq_sign_mul hp 0]
  simp [sinP_zero hp, Real.zero_rpow hp0.ne']

/-- Value of $\cos_p$ at $\pi_p / 2$: for $p > 1$, $\cos_p(\pi_p / 2) = 0$. -/
theorem cosP_piP_div_two {p : ℝ} (hp : 1 < p) : cosP p (piP p / 2) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [cosP_eq_sign_mul hp (piP p / 2), sinP_piP_div_two hp]
  simp [Real.zero_rpow (inv_pos.mpr hp0).ne']

/-- Value of $\cos_p$ at $-\pi_p / 2$: for $p > 1$, $\cos_p(-\pi_p / 2) = 0$. -/
theorem cosP_neg_piP_div_two {p : ℝ} (hp : 1 < p) : cosP p (-(piP p / 2)) = 0 := by
  rw [cosP_neg hp, cosP_piP_div_two hp]

/-- Value of $\cos_p$ at $\pi_p$: for $p > 1$, $\cos_p(\pi_p) = -1$. -/
theorem cosP_piP {p : ℝ} (hp : 1 < p) : cosP p (piP p) = -1 := by
  simpa only [zero_add] using (cosP_add_piP hp 0).trans (by rw [cosP_zero hp])

/-- For $p > 1$ and $x \in (-\pi_p / 2, \pi_p / 2)$, $\cos_p(x) > 0$. -/
theorem cosP_pos_of_mem_Ioo {p x : ℝ} (hp : 1 < p) (hx : x ∈ Ioo (-(piP p / 2)) (piP p / 2)) :
    0 < cosP p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hT : 0 < piP p := piP_pos hp
  have hθ1 : -(π / 2) < π * x / piP p := by
    rw [lt_div_iff₀ hT]
    have := mul_lt_mul_of_pos_left hx.1 pi_pos
    linarith
  have hθ2 : π * x / piP p < π / 2 := by
    rw [div_lt_iff₀ hT]
    have := mul_lt_mul_of_pos_left hx.2 pi_pos
    linarith
  have hcos : 0 < cos (π * x / piP p) := cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
  have hlt1 : sinP p x < 1 := by
    rw [← sinP_piP_div_two hp]
    exact strictMonoOn_sinP hp (Ioo_subset_Icc_self hx) ⟨by linarith, le_rfl⟩ hx.2
  have hgt_m1 : -1 < sinP p x := by
    rw [← sinP_neg_piP_div_two hp]
    exact strictMonoOn_sinP hp ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hx) hx.1
  have habs : |sinP p x| < 1 := abs_lt.mpr ⟨hgt_m1, hlt1⟩
  have h1 : 0 < 1 - |sinP p x| ^ p := by
    have hpow : |sinP p x| ^ p < 1 := by
      calc |sinP p x| ^ p < 1 ^ p := rpow_lt_rpow (abs_nonneg _) habs hp0
        _ = 1 := one_rpow p
    linarith
  rw [cosP_eq_sign_mul hp x]
  simp only [hcos.le, ↓reduceIte, one_mul]
  exact rpow_pos_of_pos h1 _

/-- For $p > 1$, $\cos_p$ is continuous on $\mathbb{R}$. -/
theorem continuous_cosP {p : ℝ} (hp : 1 < p) : Continuous (cosP p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrad : Continuous (fun t : ℝ ↦ (1 - |sinP p t| ^ p) ^ (1 / p)) :=
    (continuous_const.sub ((continuous_sinP hp).abs.rpow_const fun _ ↦
      Or.inr hp0.le)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy (cos (π * x / piP p)) 0 with hneg | hzero | hpos
  · have hcont_cos : ContinuousAt (fun t : ℝ ↦ cos (π * t / piP p)) x := by fun_prop
    have hev : cosP p =ᶠ[𝓝 x] fun t ↦ -(1 - |sinP p t| ^ p) ^ (1 / p) := by
      filter_upwards [hcont_cos.eventually (gt_mem_nhds hneg)] with t ht
      rw [cosP_eq_sign_mul hp t]
      simp only [ht.not_ge, ↓reduceIte, neg_mul, one_mul]
    exact hrad.continuousAt.neg.congr hev.symm
  · have habs_sinP : |sinP p x| = 1 := abs_sinP_eq_one_of_cos_eq_zero hp hzero
    have hcosx : cosP p x = 0 := by
      rw [cosP_eq_sign_mul hp x, habs_sinP]
      simp [Real.zero_rpow (inv_pos.mpr hp0).ne']
    rw [ContinuousAt, hcosx, tendsto_zero_iff_norm_tendsto_zero]
    have hrad0 : (1 - |sinP p x| ^ p) ^ (1 / p) = 0 := by
      rw [habs_sinP, one_rpow, sub_self, Real.zero_rpow (one_div_pos.mpr hp0).ne']
    have htend : Tendsto (fun t : ℝ ↦ (1 - |sinP p t| ^ p) ^ (1 / p)) (𝓝 x) (𝓝 0) := by
      simpa only [hrad0] using (hrad.continuousAt (x := x)).tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) htend
    have h1nonneg : 0 ≤ 1 - |sinP p t| ^ p := by
      have hle : |sinP p t| ^ p ≤ 1 := by
        calc |sinP p t| ^ p ≤ 1 ^ p := rpow_le_rpow (abs_nonneg _) (abs_sinP_le_one hp t) hp0.le
          _ = 1 := one_rpow p
      linarith
    have habs_if : |(if 0 ≤ cos (π * t / piP p) then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    rw [cosP_eq_sign_mul hp t, Real.norm_eq_abs, abs_mul, habs_if, one_mul,
      abs_of_nonneg (rpow_nonneg h1nonneg _)]
  · have hcont_cos : ContinuousAt (fun t : ℝ ↦ cos (π * t / piP p)) x := by fun_prop
    have hev : cosP p =ᶠ[𝓝 x] fun t ↦ (1 - |sinP p t| ^ p) ^ (1 / p) := by
      filter_upwards [hcont_cos.eventually (lt_mem_nhds hpos)] with t ht
      rw [cosP_eq_sign_mul hp t]
      simp only [ht.le, ↓reduceIte, one_mul]
    exact hrad.continuousAt.congr hev.symm

/-- For $p > 1$, $\sin_p$ is continuously differentiable ($C^1$) on $\mathbb{R}$. -/
theorem contDiff_one_sinP {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (sinP p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_sinP hp x).differentiableAt, ?_⟩
  have hderiv : deriv (sinP p) = cosP p := funext fun x ↦ (hasDerivAt_sinP hp x).deriv
  rw [hderiv]
  exact continuous_cosP hp

/-- For `1 < p`, `cosP p x = 0` forces `cos (π * x / piP p) = 0`. -/
private lemma cos_eq_zero_of_cosP_eq_zero {p x : ℝ} (hp : 1 < p) (hcx : cosP p x = 0) :
    cos (π * x / piP p) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_contra hne
  have habs : |sinP p x| < 1 := abs_sinP_lt_one_of_cos_ne_zero hp hne
  have hpow : |sinP p x| ^ p < 1 := by
    calc |sinP p x| ^ p < 1 ^ p := rpow_lt_rpow (abs_nonneg _) habs hp0
      _ = 1 := one_rpow p
  have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp x
  rw [hcx, abs_zero, Real.zero_rpow hp0.ne', add_zero] at hpyth
  linarith

/-- Half-linear ODE for the generalized cosine: for $p > 1$ and every $x \in \mathbb{R}$
(including zeros of $\cos_p$),
$\frac{d}{dx} \Phi_p(\cos_p(x)) = -(p - 1)\,\Phi_p(\sin_p(x))$. -/
theorem hasDerivAt_signedPower_cosP {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t ↦ signedPower p (cosP p t))
      (-(p - 1) * signedPower p (sinP p x)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hT : 0 < piP p := piP_pos hp
  have hpos_case : ∀ t, 0 < cosP p t →
      HasDerivAt (fun s ↦ signedPower p (cosP p s))
        (-(p - 1) * signedPower p (sinP p t)) t := by
    intro t ht
    have hq_pos : 0 < 1 - |sinP p t| ^ p := by
      have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp t
      have hcp : 0 < |cosP p t| ^ p := rpow_pos_of_pos (abs_pos.mpr ht.ne') p
      linarith
    have hev : (fun s ↦ signedPower p (cosP p s)) =ᶠ[𝓝 t]
        fun s ↦ (1 - |sinP p s| ^ p) ^ ((p - 1) / p) := by
      filter_upwards [(continuous_cosP hp).continuousAt.eventually (lt_mem_nhds ht)] with s hs
      rw [signedPower_of_nonneg hp hs.le]
      have hcs : |cosP p s| ^ p = 1 - |sinP p s| ^ p := by
        linarith [abs_sinP_rpow_add_abs_cosP_rpow hp s]
      rw [← hcs, abs_of_pos hs, ← rpow_mul hs.le, mul_div_cancel₀ _ hp0.ne']
    have hq_deriv : HasDerivAt (fun s ↦ 1 - |sinP p s| ^ p)
        (-(p * signedPower p (sinP p t) * cosP p t)) t := by
      have h1 : HasDerivAt (fun s ↦ |sinP p s| ^ p)
          (p * signedPower p (sinP p t) * cosP p t) t :=
        (hasDerivAt_abs_rpow hp (sinP p t)).comp t (hasDerivAt_sinP hp t)
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub h1
      exact h2.congr_deriv (by ring)
    have hout : HasDerivAt (fun u : ℝ ↦ u ^ ((p - 1) / p))
        (((p - 1) / p) * (1 - |sinP p t| ^ p) ^ ((p - 1) / p - 1)) (1 - |sinP p t| ^ p) :=
      hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    refine (hout.comp t hq_deriv).congr_of_eventuallyEq hev |>.congr_deriv ?_
    have hq_eq : 1 - |sinP p t| ^ p = (cosP p t) ^ p := by
      have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp t
      rw [abs_of_pos ht] at hpyth
      linarith
    have hpow : (1 - |sinP p t| ^ p) ^ ((p - 1) / p - 1) = (cosP p t)⁻¹ := by
      rw [hq_eq, ← rpow_mul ht.le]
      have hexp : p * ((p - 1) / p - 1) = -1 := by field_simp [hp0.ne']; ring
      rw [hexp, rpow_neg_one]
    rw [hpow]
    field_simp [hp0.ne', ht.ne']
  have hne_case : ∀ t, cosP p t ≠ 0 →
      HasDerivAt (fun s ↦ signedPower p (cosP p s))
        (-(p - 1) * signedPower p (sinP p t)) t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hpos' : 0 < cosP p (t + piP p) := by rw [cosP_add_piP hp]; linarith
      have hshift : HasDerivAt (fun s ↦ signedPower p (cosP p (s + piP p)))
          (-(p - 1) * signedPower p (sinP p (t + piP p))) t := by
        have h := (hpos_case (t + piP p) hpos').comp t ((hasDerivAt_id t).add_const (piP p))
        exact h.congr_deriv (mul_one _)
      have hev : (fun s ↦ signedPower p (cosP p s)) =ᶠ[𝓝 t]
          fun s ↦ -signedPower p (cosP p (s + piP p)) :=
        Eventually.of_forall fun s ↦ by dsimp only; rw [cosP_add_piP hp, signedPower_neg, neg_neg]
      refine hshift.neg.congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [sinP_add_piP hp, signedPower_neg]
      ring
    · exact hpos_case t hpos
  by_cases hcx : cosP p x = 0
  · have hcos_zero : cos (π * x / piP p) = 0 := cos_eq_zero_of_cosP_eq_zero hp hcx
    have hF_cont : Continuous (fun t ↦ signedPower p (cosP p t)) :=
      (continuous_signedPower hp).comp (continuous_cosP hp)
    have hg_cont : ContinuousAt (fun t ↦ -(p - 1) * signedPower p (sinP p t)) x :=
      (continuous_const.mul ((continuous_signedPower hp).comp (continuous_sinP hp))).continuousAt
    refine hasDerivAt_of_continuousAt_deriv (half_pos hT) hF_cont (fun t hpos hlt ↦ ?_) hg_cont
    refine hne_case t fun hct ↦ ?_
    exact cos_ne_zero_of_abs_sub_lt hp hcos_zero hpos hlt (cos_eq_zero_of_cosP_eq_zero hp hct)
  · exact hne_case x hcx

/-- For $p > 1$, the signed-power generalized cosine $t \mapsto \Phi_p(\cos_p(t))$ is
continuously differentiable ($C^1$) on $\mathbb{R}$. -/
theorem contDiff_one_signedPower_cosP {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun t ↦ signedPower p (cosP p t)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_signedPower_cosP hp x).differentiableAt, ?_⟩
  have hderiv : deriv (fun t ↦ signedPower p (cosP p t)) =
      fun x ↦ -(p - 1) * signedPower p (sinP p x) :=
    funext fun x ↦ (hasDerivAt_signedPower_cosP hp x).deriv
  rw [hderiv]
  exact continuous_const.mul ((continuous_signedPower hp).comp (continuous_sinP hp))

/-! ### Global Lipschitz bounds and $p$-Prüfer forcing product -/

/-- For $p > 1$, $\sin_p$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_sinP {p : ℝ} (hp : 1 < p) : LipschitzWith 1 (sinP p) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_sinP hp x).differentiableAt)
    fun x ↦ ?_
  rw [(hasDerivAt_sinP hp x).deriv]
  exact_mod_cast abs_cosP_le_one hp x

/-- For $p > 1$, $t \mapsto \Phi_p(\cos_p(t))$ is $(p - 1)$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_signedPower_cosP {p : ℝ} (hp : 1 < p) :
    LipschitzWith (Real.toNNReal (p - 1)) (fun t ↦ signedPower p (cosP p t)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_signedPower_cosP hp x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_signedPower_cosP hp x).deriv]
  change |-(p - 1) * signedPower p (sinP p x)| ≤ Real.toNNReal (p - 1)
  rw [Real.coe_toNNReal _ hp1.le, abs_mul, abs_neg, abs_of_pos hp1, abs_signedPower hp]
  have hle : |sinP p x| ^ (p - 1) ≤ 1 := by
    calc |sinP p x| ^ (p - 1) ≤ 1 ^ (p - 1) :=
          rpow_le_rpow (abs_nonneg _) (abs_sinP_le_one hp x) hp1.le
      _ = 1 := one_rpow _
  nlinarith

/-- Derivative of the $p$-Prüfer forcing product $\Phi_p(\cos_p)\,\sin_p$: for $p > 1$ and
$x \in \mathbb{R}$,
$\frac{d}{dx}\bigl(\Phi_p(\cos_p(x))\,\sin_p(x)\bigr) = |\cos_p(x)|^p - (p - 1)|\sin_p(x)|^p
= 1 - p|\sin_p(x)|^p$. -/
theorem hasDerivAt_signedPower_cosP_mul_sinP {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t ↦ signedPower p (cosP p t) * sinP p t)
      (1 - p * |sinP p x| ^ p) x := by
  have h := (hasDerivAt_signedPower_cosP hp x).mul (hasDerivAt_sinP hp x)
  refine h.congr_deriv ?_
  have h1 : signedPower p (sinP p x) * sinP p x = |sinP p x| ^ p := signedPower_mul_self hp _
  have h2 : signedPower p (cosP p x) * cosP p x = |cosP p x| ^ p := signedPower_mul_self hp _
  have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp x
  calc -(p - 1) * signedPower p (sinP p x) * sinP p x + signedPower p (cosP p x) * cosP p x
      = -(p - 1) * (signedPower p (sinP p x) * sinP p x) +
          signedPower p (cosP p x) * cosP p x := by ring
    _ = -(p - 1) * |sinP p x| ^ p + |cosP p x| ^ p := by rw [h1, h2]
    _ = 1 - p * |sinP p x| ^ p := by linarith

/-- Equivalent form of the derivative of $\Phi_p(\cos_p)\,\sin_p$:
$|\cos_p(x)|^p - (p - 1)|\sin_p(x)|^p = 1 - p|\sin_p(x)|^p$. -/
theorem abs_cosP_rpow_sub_mul_abs_sinP_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |cosP p x| ^ p - (p - 1) * |sinP p x| ^ p = 1 - p * |sinP p x| ^ p := by
  linarith [abs_sinP_rpow_add_abs_cosP_rpow hp x]

/-- For $p > 1$, the $p$-Prüfer forcing product
$\varphi \mapsto \Phi_p(\cos_p(\varphi))\,\sin_p(\varphi)$ is globally Lipschitz on $\mathbb{R}$
with sharp Lipschitz constant $\max(1, p - 1)$. -/
theorem lipschitzWith_signedPower_cosP_mul_sinP {p : ℝ} (hp : 1 < p) :
    LipschitzWith (Real.toNNReal (max 1 (p - 1)))
      (fun φ ↦ signedPower p (cosP p φ) * sinP p φ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hM : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_signedPower_cosP_mul_sinP hp x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_signedPower_cosP_mul_sinP hp x).deriv]
  change |1 - p * |sinP p x| ^ p| ≤ Real.toNNReal (max 1 (p - 1))
  rw [Real.coe_toNNReal _ hM, abs_le]
  have h0 : 0 ≤ |sinP p x| ^ p := rpow_nonneg (abs_nonneg _) p
  have h1 : |sinP p x| ^ p ≤ 1 := by
    calc |sinP p x| ^ p ≤ 1 ^ p := rpow_le_rpow (abs_nonneg _) (abs_sinP_le_one hp x) hp0.le
      _ = 1 := one_rpow p
  constructor
  · have hle : p - 1 ≤ max 1 (p - 1) := le_max_right _ _
    nlinarith
  · have hle : 1 ≤ max 1 (p - 1) := le_max_left _ _
    nlinarith

/-- For $p > 1$, the $p$-Prüfer forcing product
$\varphi \mapsto \Phi_p(\cos_p(\varphi))\,\sin_p(\varphi)$ is continuous on $\mathbb{R}$. -/
theorem continuous_signedPower_cosP_mul_sinP {p : ℝ} (hp : 1 < p) :
    Continuous (fun φ ↦ signedPower p (cosP p φ) * sinP p φ) :=
  ((continuous_signedPower hp).comp (continuous_cosP hp)).mul (continuous_sinP hp)

/-- $\pi_p$-periodicity of the $p$-Prüfer forcing product for $p > 1$. -/
theorem signedPower_cosP_mul_sinP_add_piP {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    signedPower p (cosP p (φ + piP p)) * sinP p (φ + piP p) =
      signedPower p (cosP p φ) * sinP p φ := by
  rw [cosP_add_piP hp, sinP_add_piP hp, signedPower_neg, neg_mul_neg]

/-- Oddness of the $p$-Prüfer forcing product for $p > 1$. -/
theorem signedPower_cosP_mul_sinP_neg {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    signedPower p (cosP p (-φ)) * sinP p (-φ) = -(signedPower p (cosP p φ) * sinP p φ) := by
  rw [cosP_neg hp, sinP_neg hp, mul_neg]

/-- Nonpositivity of $\Phi_p(\cos_p)\,\sin_p$ on $[-\pi_p / 2, 0]$ for $p > 1$. -/
theorem signedPower_cosP_mul_sinP_nonpos_of_mem_Icc {p φ : ℝ} (hp : 1 < p)
    (hφ : φ ∈ Icc (-(piP p / 2)) 0) :
    signedPower p (cosP p φ) * sinP p φ ≤ 0 := by
  have hT : 0 < piP p := piP_pos hp
  have hcos : 0 ≤ cosP p φ := by
    rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · rw [cosP_neg_piP_div_two hp]
    · exact (cosP_pos_of_mem_Ioo hp ⟨hgt, by linarith [hφ.2]⟩).le
  have hsin : sinP p φ ≤ 0 := by
    rw [← sinP_zero hp]
    exact (strictMonoOn_sinP hp).monotoneOn ⟨hφ.1, by linarith [hφ.2]⟩
      ⟨by linarith, by linarith⟩ hφ.2
  exact mul_nonpos_of_nonneg_of_nonpos ((signedPower_nonneg_iff p _).mpr hcos) hsin

/-- Nonnegativity of $\Phi_p(\cos_p)\,\sin_p$ on $[0, \pi_p / 2]$ for $p > 1$. -/
theorem signedPower_cosP_mul_sinP_nonneg_of_mem_Icc {p φ : ℝ} (hp : 1 < p)
    (hφ : φ ∈ Icc 0 (piP p / 2)) :
    0 ≤ signedPower p (cosP p φ) * sinP p φ := by
  have hneg : -φ ∈ Icc (-(piP p / 2)) 0 := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have h := signedPower_cosP_mul_sinP_nonpos_of_mem_Icc hp hneg
  rw [signedPower_cosP_mul_sinP_neg hp] at h
  linarith

/-- Strict negativity of $\Phi_p(\cos_p)\,\sin_p$ on $(-\pi_p / 2, 0)$ for $p > 1$. -/
theorem signedPower_cosP_mul_sinP_neg_of_mem_Ioo {p φ : ℝ} (hp : 1 < p)
    (hφ : φ ∈ Ioo (-(piP p / 2)) 0) :
    signedPower p (cosP p φ) * sinP p φ < 0 := by
  have hT : 0 < piP p := piP_pos hp
  have hcos : 0 < cosP p φ := cosP_pos_of_mem_Ioo hp ⟨hφ.1, by linarith [hφ.2]⟩
  have hsp : 0 < signedPower p (cosP p φ) := by
    rw [signedPower_of_nonneg hp hcos.le]
    exact rpow_pos_of_pos hcos _
  have hsin : sinP p φ < 0 := sinP_neg_of_mem_Ioo hp ⟨by linarith [hφ.1], hφ.2⟩
  exact mul_neg_of_pos_of_neg hsp hsin

/-- Sharp global magnitude bound for the $p$-Prüfer forcing product: for $p > 1$ and
$\varphi \in \mathbb{R}$,
$|\Phi_p(\cos_p(\varphi))\,\sin_p(\varphi)| \le (p - 1)^{(p - 1) / p} / p$. -/
theorem abs_signedPower_cosP_mul_sinP_le {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    |signedPower p (cosP p φ) * sinP p φ| ≤ (p - 1) ^ ((p - 1) / p) / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw1 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hw2 : 0 ≤ (p - 1) / p := div_nonneg hp1.le hp0.le
  have hwsum : 1 / p + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
  have ha : 0 ≤ p * |sinP p φ| ^ p := mul_nonneg hp0.le (rpow_nonneg (abs_nonneg _) p)
  have hb : 0 ≤ (p / (p - 1)) * |cosP p φ| ^ p :=
    mul_nonneg (div_nonneg hp0.le hp1.le) (rpow_nonneg (abs_nonneg _) p)
  have hamgm := geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hwsum
  have hrhs : (1 / p) * (p * |sinP p φ| ^ p) + ((p - 1) / p) * ((p / (p - 1)) * |cosP p φ| ^ p) =
      1 := by
    have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp φ
    have h1 : (1 / p) * (p * |sinP p φ| ^ p) = |sinP p φ| ^ p := by field_simp [hp0.ne']
    have h2 : ((p - 1) / p) * ((p / (p - 1)) * |cosP p φ| ^ p) = |cosP p φ| ^ p := by
      field_simp [hp0.ne', hp1.ne']
    rw [h1, h2, hpyth]
  rw [hrhs] at hamgm
  have hlhs : (p * |sinP p φ| ^ p) ^ (1 / p) * ((p / (p - 1)) * |cosP p φ| ^ p) ^ ((p - 1) / p) =
      (p / (p - 1) ^ ((p - 1) / p)) * |signedPower p (cosP p φ) * sinP p φ| := by
    rw [mul_rpow hp0.le (rpow_nonneg (abs_nonneg _) p),
      mul_rpow (div_nonneg hp0.le hp1.le) (rpow_nonneg (abs_nonneg _) p),
      ← rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', rpow_one,
      ← rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne',
      div_rpow hp0.le hp1.le, abs_mul, abs_signedPower hp]
    have hpp : p ^ (1 / p) * p ^ ((p - 1) / p) = p := by
      rw [← rpow_add hp0, hwsum, rpow_one]
    calc p ^ (1 / p) * |sinP p φ| *
          (p ^ ((p - 1) / p) / (p - 1) ^ ((p - 1) / p) * |cosP p φ| ^ (p - 1))
        = (p ^ (1 / p) * p ^ ((p - 1) / p)) / (p - 1) ^ ((p - 1) / p) *
            (|cosP p φ| ^ (p - 1) * |sinP p φ|) := by ring
      _ = p / (p - 1) ^ ((p - 1) / p) * (|cosP p φ| ^ (p - 1) * |sinP p φ|) := by rw [hpp]
  rw [hlhs] at hamgm
  have hcoeff : 0 < (p - 1) ^ ((p - 1) / p) / p :=
    div_pos (rpow_pos_of_pos hp1 _) hp0
  have hmul := mul_le_mul_of_nonneg_left hamgm hcoeff.le
  rw [mul_one, ← mul_assoc,
    show (p - 1) ^ ((p - 1) / p) / p * (p / (p - 1) ^ ((p - 1) / p)) = 1 by
      field_simp [hp0.ne', (rpow_pos_of_pos hp1 ((p - 1) / p)).ne'],
    one_mul] at hmul
  exact hmul

/-- Sharp global lower bound for $\Phi_p(\cos_p)\,\sin_p$: for $p > 1$ and $\varphi \in \mathbb{R}$,
$-((p - 1)^{(p - 1) / p} / p) \le \Phi_p(\cos_p(\varphi))\,\sin_p(\varphi)$. -/
theorem neg_le_signedPower_cosP_mul_sinP {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    -((p - 1) ^ ((p - 1) / p) / p) ≤ signedPower p (cosP p φ) * sinP p φ :=
  (abs_le.mp (abs_signedPower_cosP_mul_sinP_le hp φ)).1

/-- For $p > 1$, the sharp minimum of $\Phi_p(\cos_p)\,\sin_p$ on $[-\pi_p / 2, 0]$ is
$-((p - 1)^{(p - 1) / p} / p)$, attained in the open interval $(-\pi_p / 2, 0)$. -/
theorem isLeast_signedPower_cosP_mul_sinP {p : ℝ} (hp : 1 < p) :
    IsLeast ((fun φ ↦ signedPower p (cosP p φ) * sinP p φ) '' Icc (-(piP p / 2)) 0)
      (-((p - 1) ^ ((p - 1) / p) / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨?_, ?_⟩
  · set y : ℝ := -((1 / p) ^ (1 / p))
    have hy_neg : y < 0 := neg_lt_zero.mpr (rpow_pos_of_pos (one_div_pos.mpr hp0) _)
    have hy_gt : -1 < y := by
      have h1p : 1 / p < 1 := (div_lt_one hp0).mpr hp
      have hpow : (1 / p) ^ (1 / p) < 1 := by
        calc (1 / p) ^ (1 / p) < 1 ^ (1 / p) :=
              rpow_lt_rpow (one_div_pos.mpr hp0).le h1p (one_div_pos.mpr hp0)
          _ = 1 := one_rpow _
      linarith
    have hyIcc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy_gt.le, by linarith⟩
    set φ : ℝ := arcsinP p y
    have hφ_Ioo : φ ∈ Ioo (-(piP p / 2)) 0 := by
      constructor
      · rw [← arcsinP_neg_one hp]
        exact strictMonoOn_arcsinP hp (by norm_num) hyIcc hy_gt
      · rw [← arcsinP_zero p]
        exact strictMonoOn_arcsinP hp hyIcc (by norm_num) hy_neg
    refine ⟨φ, Ioo_subset_Icc_self hφ_Ioo, ?_⟩
    dsimp only
    have hsin : sinP p φ = y := sinP_arcsinP hp hyIcc
    have hcos_pos : 0 < cosP p φ :=
      cosP_pos_of_mem_Ioo hp ⟨hφ_Ioo.1, by linarith [piP_pos hp, hφ_Ioo.2]⟩
    have hsin_pow : |sinP p φ| ^ p = 1 / p := by
      rw [hsin, abs_neg, abs_of_pos (rpow_pos_of_pos (one_div_pos.mpr hp0) _),
        ← rpow_mul (one_div_pos.mpr hp0).le, one_div_mul_cancel hp0.ne', rpow_one]
    have hcos_pow : (cosP p φ) ^ p = (p - 1) / p := by
      have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp φ
      rw [hsin_pow, abs_of_pos hcos_pos] at hpyth
      field_simp [hp0.ne'] at hpyth ⊢
      linarith
    have hsp : signedPower p (cosP p φ) = ((p - 1) / p) ^ ((p - 1) / p) := by
      calc signedPower p (cosP p φ) = (cosP p φ) ^ (p - 1) := signedPower_of_nonneg hp hcos_pos.le
        _ = (cosP p φ) ^ (p * ((p - 1) / p)) := by rw [mul_div_cancel₀ _ hp0.ne']
        _ = ((cosP p φ) ^ p) ^ ((p - 1) / p) := rpow_mul hcos_pos.le _ _
        _ = ((p - 1) / p) ^ ((p - 1) / p) := by rw [hcos_pow]
    have hpp : p ^ ((p - 1) / p) * p ^ (1 / p) = p := by
      rw [← rpow_add hp0, show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring, rpow_one]
    have hy_eq : (1 / p) ^ (1 / p) = (p ^ (1 / p))⁻¹ := by
      rw [one_div, inv_rpow hp0.le]
    rw [hsp, hsin, mul_neg, div_rpow hp1.le hp0.le, hy_eq, div_eq_mul_inv, mul_assoc, ← mul_inv,
      hpp, ← div_eq_mul_inv]
  · rintro _ ⟨φ, _, rfl⟩
    exact neg_le_signedPower_cosP_mul_sinP hp φ

/-! ### $p$-polar coordinate reconstruction -/

/-- $p$-polar coordinate representation: for $p > 1$ and every nonzero $(u, v) \in \mathbb{R}^2$,
letting $e = (|u|^p + |v|^p)^{1/p} > 0$, there exists an angle
$\varphi \in [-\pi_p / 2, 3\pi_p / 2)$ such that $u = e \sin_p(\varphi)$ and
$v = e \cos_p(\varphi)$. -/
theorem exists_pPolar {p u v : ℝ} (hp : 1 < p) (huv : (u, v) ≠ (0, 0)) :
    ∃ e > 0, e = (|u| ^ p + |v| ^ p) ^ (1 / p) ∧
      ∃ φ ∈ Ico (-(piP p / 2)) (3 * piP p / 2),
        u = e * sinP p φ ∧ v = e * cosP p φ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hT : 0 < piP p := piP_pos hp
  have huv' : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    exact huv (Prod.ext h.1 h.2)
  have hsum_pos : 0 < |u| ^ p + |v| ^ p := by
    rcases huv' with hu | hv
    · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos (abs_pos.mpr hu) p)
        (rpow_nonneg (abs_nonneg v) p)
    · exact add_pos_of_nonneg_of_pos (rpow_nonneg (abs_nonneg u) p)
        (rpow_pos_of_pos (abs_pos.mpr hv) p)
  set e : ℝ := (|u| ^ p + |v| ^ p) ^ (1 / p)
  have he_pos : 0 < e := rpow_pos_of_pos hsum_pos _
  have hep : e ^ p = |u| ^ p + |v| ^ p := by
    rw [← rpow_mul hsum_pos.le, one_div_mul_cancel hp0.ne', rpow_one]
  refine ⟨e, he_pos, rfl, ?_⟩
  set a : ℝ := u / e
  set b : ℝ := v / e
  have hab_pyth : |a| ^ p + |b| ^ p = 1 := by
    simp only [a, b, abs_div, abs_of_pos he_pos, div_rpow (abs_nonneg _) he_pos.le, hep]
    rw [← add_div, div_self hsum_pos.ne']
  have ha_abs : |a| ≤ 1 := by
    have hle : |a| ^ p ≤ 1 ^ p := by
      rw [one_rpow]
      linarith [rpow_nonneg (abs_nonneg b) p]
    by_contra hgt
    push Not at hgt
    linarith [rpow_lt_rpow zero_le_one hgt hp0]
  have haIcc : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp ha_abs
  set θ : ℝ := arcsinP p a
  have hθIcc : θ ∈ Icc (-(piP p / 2)) (piP p / 2) := (bijOn_arcsinP hp).mapsTo haIcc
  have hsinθ : sinP p θ = a := sinP_arcsinP hp haIcc
  have hcosθ_nonneg : 0 ≤ cosP p θ := by
    rcases eq_or_lt_of_le hθIcc.1 with h1 | h1
    · rw [← h1, cosP_neg_piP_div_two hp]
    · rcases eq_or_lt_of_le hθIcc.2 with h2 | h2
      · rw [h2, cosP_piP_div_two hp]
      · exact (cosP_pos_of_mem_Ioo hp ⟨h1, h2⟩).le
  have hcosθ_eq : cosP p θ = |b| := by
    have hcp : (cosP p θ) ^ p = |b| ^ p := by
      have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp θ
      rw [hsinθ, abs_of_nonneg hcosθ_nonneg] at hpyth
      linarith
    have h1 := congrArg (· ^ (1 / p)) hcp
    simpa only [← rpow_mul hcosθ_nonneg, ← rpow_mul (abs_nonneg b), mul_one_div_cancel hp0.ne',
      rpow_one] using h1
  rcases le_or_gt 0 v with hv | hv
  · refine ⟨θ, ⟨hθIcc.1, by linarith [hθIcc.2]⟩, ?_, ?_⟩
    · rw [hsinθ, mul_div_cancel₀ _ he_pos.ne']
    · have hb_nonneg : 0 ≤ b := div_nonneg hv he_pos.le
      rw [hcosθ_eq, abs_of_nonneg hb_nonneg, mul_div_cancel₀ _ he_pos.ne']
  · have hb_neg : b < 0 := div_neg_of_neg_of_pos hv he_pos
    have ha_lt : |a| < 1 := by
      have hbp : 0 < |b| ^ p := rpow_pos_of_pos (abs_pos.mpr hb_neg.ne) p
      have hlt : |a| ^ p < 1 ^ p := by rw [one_rpow]; linarith
      by_contra hge
      push Not at hge
      linarith [rpow_le_rpow zero_le_one hge hp0.le]
    have hθ_gt : -(piP p / 2) < θ := by
      rw [← arcsinP_neg_one hp]
      exact strictMonoOn_arcsinP hp (by norm_num) haIcc (abs_lt.mp ha_lt).1
    have hθ_lt : θ < piP p / 2 := by
      rw [← arcsinP_one hp]
      exact strictMonoOn_arcsinP hp haIcc (by norm_num) (abs_lt.mp ha_lt).2
    refine ⟨piP p - θ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [sinP_piP_sub hp, hsinθ, mul_div_cancel₀ _ he_pos.ne']
    · rw [cosP_piP_sub hp, hcosθ_eq, abs_of_neg hb_neg, neg_neg, mul_div_cancel₀ _ he_pos.ne']

end Real

end
