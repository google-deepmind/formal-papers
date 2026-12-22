/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Contributors
-/
module

public import Mathlib.Analysis.Complex.Poisson
public import PaperLib.Analysis.HarmonicMapping.Elliptic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import PaperLib.Analysis.HarmonicMapping.PoissonCircle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Poisson--Harnack Gradient Estimates and Maximum Principle for Harmonic Mappings

This module establishes the harmonic analysis estimates needed for the Partyka--Sakan--Kalaj
boundary bi-Lipschitz theorem on the open unit disk `Metric.ball (0 : ℂ) 1`:

1. **Complex Poisson representation** (`circleAverage_poissonKernel_smul_eq_of_harmonicOnNhd`):
   recovering a harmonic map `f : ℂ → ℂ` with continuous extension `F` on `closedBall 0 1` as
   `f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1`.
2. **Polar Poisson identity and boundary-distance identity**
   (`poissonKernel_polar_eq`, `one_sub_re_conj_mul_eq_poisson_chord_sq`):
   for unit-circle boundary data `F`,
   $$1 - \mathrm{Re}(\overline{F(e^{i\theta})} f(r e^{i\theta}))
     = \frac{1 - r^2}{4\pi} \int_{-\pi}^{\pi}
       \frac{\|F(e^{i(\theta + s)}) - F(e^{i\theta})\|^2}{(1 - r)^2 + 4 r \sin^2(s / 2)}\,ds.$$
3. **Sharp Harnack gradient bound** (`one_sub_norm_sq_mul_norm_fderiv_le_two_mul`):
   for every positive real-valued harmonic function `v` on `ball 0 1`,
   `(1 - ‖z‖ ^ 2) * ‖fderiv ℝ v z‖ ≤ 2 * v z`, proved via the Cayley transform into `ball 0 1`
   and the infinitesimal Schwarz--Pick lemma.
4. **Partyka--Sakan Poisson--Harnack gradient bound**
   (`norm_fderiv_le_K_div_two_pi_integral_chord_sq`):
   for a $K$-quasiconformal harmonic self-mapping of `ball 0 1` with boundary extension `F`,
   $$\|Df(r e^{i\theta})\| \le \frac{K}{2\pi} \int_{-\pi}^{\pi}
     \frac{\|F(e^{i(\theta + s)}) - F(e^{i\theta})\|^2}{(1 - r)^2 + 4 r \sin^2(s / 2)}\,ds.$$
5. **Maximum principle for `‖fderiv ℝ f z‖`** (`norm_fderiv_le_of_sphere_le`) and closed-disk
   Lipschitz extension (`norm_sub_le_mul_of_norm_fderiv_le_on_ball`).

## References

* P. Duren, *Harmonic Mappings in the Plane*, Cambridge Univ. Press, 2004, Ch. 1.
* D. Kalaj, *Quasiconformal and harmonic mappings between Jordan domains*, Math. Z. **260**
  (2008), no. 2, 237--252.
* D. Partyka and K.-I. Sakan, *On bi-Lipschitz type inequalities for quasiconformal harmonic
  mappings*, Ann. Acad. Sci. Fenn. Math. **32** (2007), no. 2, 579--594.
-/

public section

noncomputable section

namespace PaperLib

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Poisson kernel identities and complex Poisson representation -/

/-- The Poisson kernel has unit circle average on every disk `Metric.ball 0 R` containing `z`. -/
theorem circleAverage_poissonKernel_eq_one {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    Real.circleAverage (poissonKernel 0 z) 0 R = 1 := by
  have hdiff : DiffContOnCl ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) R) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have h1 := hdiff.circleAverage_poissonKernel_smul hz
  have hre := congrArg Complex.re h1
  have hci : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ • (1 : ℂ)) 0 R := by
    have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ • (1 : ℂ)) (sphere (0 : ℂ) |R|) := by
      have hz_not : z ∉ sphere (0 : ℂ) |R| := by
        intro hmem
        have hR : 0 < R := pos_of_mem_ball hz
        rw [abs_of_pos hR] at hmem
        exact Set.disjoint_left.mp sphere_disjoint_ball hmem hz
      have hpk : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |R|) := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        exact Complex.continuous_re.comp_continuousOn
          (continuousOn_herglotzRieszKernel_sphere hz_not)
      exact hpk.smul continuousOn_const
    exact hcont.circleIntegrable'
  rw [Real.circleAverage_def] at hre ⊢
  simp only [Complex.real_smul, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hre
  have hcongr : ∫ θ in (0 : ℝ)..2 * π,
        (poissonKernel 0 z • fun _ : ℂ ↦ (1 : ℂ)) (circleMap 0 R θ) =
      ∫ θ in (0 : ℝ)..2 * π, (poissonKernel 0 z (circleMap 0 R θ) : ℂ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp [Complex.real_smul]
  rw [hcongr] at hre
  have hre_int : (∫ θ in (0 : ℝ)..2 * π, (poissonKernel 0 z (circleMap 0 R θ) : ℂ)).re =
      ∫ θ in (0 : ℝ)..2 * π, poissonKernel 0 z (circleMap 0 R θ) := by
    have hci' : IntervalIntegrable
        (fun θ ↦ (poissonKernel 0 z (circleMap 0 R θ) : ℂ)) volume 0 (2 * π) := by
      simpa [CircleIntegrable] using hci
    simpa [Complex.ofReal_re] using
      (Complex.reCLM.intervalIntegral_comp_comm hci').symm
  rw [hre_int] at hre
  simpa [smul_eq_mul] using hre

/-- Complex Poisson representation on `Metric.ball 0 1` in `Real.circleAverage` form. -/
theorem circleAverage_poissonKernel_smul_eq_of_harmonicOnNhd {f F : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1 := by
  have hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1) := fun w hw ↦
    (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hF_eq)).mpr (hf w hw)
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hre_hc : HarmonicContOnCl (fun w ↦ (F w).re) (ball (0 : ℂ) 1) :=
    ⟨hF_harm.comp_CLM Complex.reCLM, hcl.symm ▸ Complex.continuous_re.comp_continuousOn hF_cont⟩
  have him_hc : HarmonicContOnCl (fun w ↦ (F w).im) (ball (0 : ℂ) 1) :=
    ⟨hF_harm.comp_CLM Complex.imCLM, hcl.symm ▸ Complex.continuous_im.comp_continuousOn hF_cont⟩
  have hre := hre_hc.circleAverage_poissonKernel_smul hz
  have him := him_hc.circleAverage_poissonKernel_smul hz
  have hz_not : z ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one]; exact Set.disjoint_right.mp sphere_disjoint_ball hz
  have hpk_cont : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hz_not)
  have hci : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1 := by
    have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ • F ζ) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      hpk_cont.smul (by rw [abs_one]; exact hF_cont.mono sphere_subset_closedBall)
    exact hcont.circleIntegrable'
  rw [← hF_eq hz]
  apply Complex.ext
  · rw [← hre, Real.circleAverage_def, Real.circleAverage_def]
    have hcomm := (Complex.reCLM.intervalIntegral_comp_comm hci).symm
    simp only [Complex.reCLM_apply, Complex.smul_re, smul_eq_mul] at hcomm ⊢
    rw [hcomm]
    rfl
  · rw [← him, Real.circleAverage_def, Real.circleAverage_def]
    have hcomm := (Complex.imCLM.intervalIntegral_comp_comm hci).symm
    simp only [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul] at hcomm ⊢
    rw [hcomm]
    rfl

/-- Exact polar formula for the Poisson kernel on the unit circle. -/
theorem poissonKernel_polar_eq (r θ s : ℝ) :
    poissonKernel 0 ((r : ℂ) * Complex.exp ((θ : ℂ) * I))
      (Complex.exp (((θ + s : ℝ) : ℂ) * I)) =
      (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero]
  have hζ : ‖Complex.exp (((θ + s : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ + s)
  have hz : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
      sq_abs]
  have hsub : ‖Complex.exp (((θ + s : ℝ) : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
    have hfact : Complex.exp (((θ + s : ℝ) : ℂ) * I) - (r : ℂ) * Complex.exp ((θ : ℂ) * I) =
        Complex.exp ((θ : ℂ) * I) * (Complex.exp ((s : ℂ) * I) - (r : ℂ)) := by
      rw [ofReal_add, add_mul, Complex.exp_add]; ring
    rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [sub_re, sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ofReal_re, ofReal_im, sub_zero]
    have hsc : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
    have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (s / 2)
      rw [show 2 * (s / 2) = s by ring] at h2
      nlinarith [Real.sin_sq_add_cos_sq (s / 2)]
    nlinarith
  rw [hζ, one_pow, hz, hsub]

/-- **Exact Poisson boundary-distance identity**: for a harmonic map `f` given by the Poisson
integral of unit-circle boundary data `F`,
$$1 - \mathrm{Re}(\overline{F(e^{i\theta})} f(r e^{i\theta}))
  = \frac{1 - r^2}{4\pi} \int_{-\pi}^{\pi}
    \frac{\|F(e^{i(\theta + s)}) - F(e^{i\theta})\|^2}{(1 - r)^2 + 4 r \sin^2(s / 2)}\,ds.$$ -/
theorem one_sub_re_conj_mul_eq_poisson_chord_sq {f F : ℂ → ℂ}
    (hF_cont : ContinuousOn F (sphere (0 : ℂ) 1))
    (hF_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1)
    (hP : ∀ z ∈ ball (0 : ℂ) 1,
      f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    1 - (conj (F (Complex.exp ((θ : ℂ) * I))) *
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re =
      (1 - r ^ 2) / (4 * π) *
        ∫ s in (-π)..π,
          ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
            ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) := by
  set u := F (Complex.exp ((θ : ℂ) * I))
  set z := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := hF_sph _ (by simp [Complex.norm_exp_ofReal_mul_I])
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hz_not : z ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one]; exact Set.disjoint_right.mp sphere_disjoint_ball hz_ball
  have hpk_cont : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hz_not)
  have hF_ci : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1 := by
    have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ • F ζ) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      hpk_cont.smul (by rwa [abs_one])
    exact hcont.circleIntegrable'
  have hpk_ci : CircleIntegrable (poissonKernel 0 z) 0 1 := hpk_cont.circleIntegrable'
  -- Express `1 - Re (conj u * f z)` as a circle average of `poissonKernel 0 z ζ * ‖F ζ - u‖² / 2`.
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mulLeftRight ℝ ℂ (conj u) 1)
  have hL_apply : ∀ w : ℂ, L w = (conj u * w).re := fun w ↦ by simp [L]
  have hre_fz : (conj u * f z).re =
      Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * (conj u * F ζ).re) 0 1 := by
    rw [hP z hz_ball, ← hL_apply, Real.circleAverage_def, Real.circleAverage_def]
    rw [map_smul, ← L.intervalIntegral_comp_comm hF_ci]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [map_smul, hL_apply, smul_eq_mul]
  have hchord_id : ∀ ζ ∈ sphere (0 : ℂ) 1,
      1 - (conj u * F ζ).re = ‖F ζ - u‖ ^ 2 / 2 := fun ζ hζ ↦ by
    have hFw : ‖F ζ‖ = 1 := hF_sph ζ hζ
    have hns : ‖F ζ - u‖ ^ 2 = 2 - 2 * (conj u * F ζ).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hFw, hu_norm]
      have hre_eq : (F ζ * conj u).re = (conj u * F ζ).re := by rw [mul_comm]
      rw [hre_eq]; ring
    linarith
  have hdiff_avg : 1 - (conj u * f z).re =
      (1 / (4 * π)) * ∫ t in (0 : ℝ)..2 * π,
        poissonKernel 0 z (Complex.exp ((t : ℂ) * I)) *
          ‖F (Complex.exp ((t : ℂ) * I)) - u‖ ^ 2 := by
    have hone := circleAverage_poissonKernel_eq_one hz_ball
    have hci2 : IntervalIntegrable
        (fun t ↦ poissonKernel 0 z (circleMap 0 1 t) * (conj u * F (circleMap 0 1 t)).re)
        volume 0 (2 * π) := by
      have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ * (conj u * F ζ).re)
          (sphere (0 : ℂ) |(1 : ℝ)|) := by
        refine hpk_cont.mul ?_
        rw [abs_one]
        exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hF_cont)
      exact hcont.circleIntegrable'
    have hcongr : ∫ t in (0 : ℝ)..2 * π,
          (poissonKernel 0 z (circleMap 0 1 t) -
            poissonKernel 0 z (circleMap 0 1 t) * (conj u * F (circleMap 0 1 t)).re) =
        ∫ t in (0 : ℝ)..2 * π,
          (1 / 2 : ℝ) * (poissonKernel 0 z (Complex.exp ((t : ℂ) * I)) *
            ‖F (Complex.exp ((t : ℂ) * I)) - u‖ ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcm : circleMap (0 : ℂ) 1 t = Complex.exp ((t : ℂ) * I) := by simp [circleMap]
      have hmem : Complex.exp ((t : ℂ) * I) ∈ sphere (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      rw [hcm, ← mul_one_sub, hchord_id _ hmem]; ring
    calc 1 - (conj u * f z).re
        = Real.circleAverage (poissonKernel 0 z) 0 1 -
            Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * (conj u * F ζ).re) 0 1 := by
          rw [hone, hre_fz]
      _ = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
            (poissonKernel 0 z (circleMap 0 1 t) -
              poissonKernel 0 z (circleMap 0 1 t) * (conj u * F (circleMap 0 1 t)).re) := by
          rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
            ← mul_sub, ← intervalIntegral.integral_sub hpk_ci hci2]
      _ = (2 * π)⁻¹ * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..2 * π,
            poissonKernel 0 z (Complex.exp ((t : ℂ) * I)) *
              ‖F (Complex.exp ((t : ℂ) * I)) - u‖ ^ 2) := by
          rw [hcongr, intervalIntegral.integral_const_mul]
      _ = (1 / (4 * π)) * ∫ t in (0 : ℝ)..2 * π,
            poissonKernel 0 z (Complex.exp ((t : ℂ) * I)) *
              ‖F (Complex.exp ((t : ℂ) * I)) - u‖ ^ 2 := by ring
  -- Shift the `2π`-periodic integral from `[0, 2π]` to `[θ - π, θ + π]` and substitute `t = θ + s`.
  let g : ℝ → ℝ := fun t ↦
    poissonKernel 0 z (Complex.exp ((t : ℂ) * I)) * ‖F (Complex.exp ((t : ℂ) * I)) - u‖ ^ 2
  have hg_per : Function.Periodic g (2 * π) := fun t ↦ by
    have hexp : Complex.exp (((t + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((t : ℂ) * I) := by
      rw [ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one]
    simp only [g, hexp]
  have hg_int : IntervalIntegrable g volume 0 (2 * π) := by
    have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ * ‖F ζ - u‖ ^ 2)
        (sphere (0 : ℂ) |(1 : ℝ)|) := by
      refine hpk_cont.mul ?_
      rw [abs_one]
      exact ((hF_cont.sub continuousOn_const).norm).pow 2
    have hci := hcont.circleIntegrable'
    simpa [CircleIntegrable, g, circleMap] using hci
  have hshift : ∫ t in (0 : ℝ)..2 * π, g t = ∫ s in (-π)..π, g (θ + s) := by
    have h1 := hg_per.intervalIntegral_add_eq (θ - π) 0
    rw [zero_add] at h1
    have h2 : θ - π + 2 * π = θ + π := by ring
    rw [h2] at h1
    rw [← h1]
    have hsub := intervalIntegral.integral_comp_add_left g θ (a := -π) (b := π)
    rw [sub_eq_add_neg, ← hsub]
  rw [hdiff_avg]
  change (1 / (4 * π)) * ∫ t in (0 : ℝ)..2 * π, g t = _
  rw [hshift]
  have heq_int : ∫ s in (-π)..π, g (θ + s) =
      (1 - r ^ 2) * ∫ s in (-π)..π,
        ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - u‖ ^ 2 /
          ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g, z]
    rw [poissonKernel_polar_eq r θ s]
    ring
  rw [heq_int]
  ring

/-! ### Sharp Harnack gradient bound via the Cayley transform and Schwarz--Pick -/

/-- **Sharp Harnack gradient inequality on the unit disk**: if `v : ℂ → ℝ` is harmonic and
strictly positive on `Metric.ball 0 1`, then `(1 - ‖z‖ ^ 2) * ‖fderiv ℝ v z‖ ≤ 2 * v z` for
every `z ∈ Metric.ball 0 1`. -/
theorem one_sub_norm_sq_mul_norm_fderiv_le_two_mul {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (ball (0 : ℂ) 1))
    (hv_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < v w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖fderiv ℝ v z‖ ≤ 2 * v z := by
  obtain ⟨H, hH_an, hH_re⟩ := hv.exists_analyticOnNhd_ball_re_eq
  set a : ℂ := H z
  have ha_re : a.re = v z := hH_re hz
  have ha_pos : 0 < a.re := ha_re.symm ▸ hv_pos z hz
  -- Cayley transform `Φ(w) = (H w - a) / (H w + conj a)` maps `ball 0 1` into `ball 0 1`.
  let Φ : ℂ → ℂ := fun w ↦ (H w - a) / (H w + conj a)
  have hden_ne : ∀ w ∈ ball (0 : ℂ) 1, H w + conj a ≠ 0 := fun w hw h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, conj_re, zero_re, hH_re hw] at hre
    linarith [hv_pos w hw]
  have hΦ_maps : MapsTo Φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    dsimp only [Φ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne w hw))]
    have hsq : ‖H w - a‖ ^ 2 < ‖H w + conj a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
      have hw_pos : 0 < (H w).re := by
        rw [show (H w).re = v w from hH_re hw]
        exact hv_pos w hw
      nlinarith
    nlinarith [norm_nonneg (H w - a), norm_nonneg (H w + conj a)]
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) :=
    (hH_an.differentiableOn.sub (differentiableOn_const a)).div
      (hH_an.differentiableOn.add (differentiableOn_const (conj a))) hden_ne
  have hΦ_z : Φ z = 0 := by simp [Φ, a]
  have hH_at : HasDerivAt H (deriv H z) z :=
    (hH_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hden_z : a + conj a = ((2 * v z : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [ha_re]; ring
    · simp
  have hΦ_deriv : HasDerivAt Φ (deriv H z / ((2 * v z : ℝ) : ℂ)) z := by
    have h1 := (hH_at.sub_const a).div (hH_at.add_const (conj a)) (hden_ne z hz)
    have hval : (deriv H z * (H z + conj a) - (H z - a) * deriv H z) / (H z + conj a) ^ 2 =
        deriv H z / ((2 * v z : ℝ) : ℂ) := by
      change (deriv H z * (a + conj a) - (a - a) * deriv H z) / (a + conj a) ^ 2 = _
      rw [sub_self, zero_mul, sub_zero, hden_z]
      have hne : ((2 * v z : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (2 * v z : ℝ) ≠ 0 by linarith [hv_pos z hz])
      field_simp [hne]
    rwa [hval] at h1
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hΦ_diff hΦ_maps hz
  rw [hΦ_z, norm_zero, sq, mul_zero, sub_zero, div_one, hΦ_deriv.deriv, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hv_pos z hz])] at hsp
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hH_bound : (1 - ‖z‖ ^ 2) * ‖deriv H z‖ ≤ 2 * v z := by
    rw [le_div_iff₀ hz_pos] at hsp
    have h2 : (1 - ‖z‖ ^ 2) * ‖deriv H z‖ / (2 * v z) ≤ 1 := by
      calc (1 - ‖z‖ ^ 2) * ‖deriv H z‖ / (2 * v z)
          = ‖deriv H z‖ / (2 * v z) * (1 - ‖z‖ ^ 2) := by ring
        _ ≤ 1 := hsp
    have h3 := (div_le_iff₀ (show (0 : ℝ) < 2 * v z by linarith [hv_pos z hz])).mp h2
    linarith
  -- Compare `‖fderiv ℝ v z‖` with `‖deriv H z‖` using `v = Re ∘ H` near `z`.
  have hv_ev : v =ᶠ[𝓝 z] fun w ↦ Complex.reCLM (H w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hH_re hw).symm
  have hH_fderiv : HasFDerivAt H ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv H z)).restrictScalars ℝ) z :=
    hH_at.hasFDerivAt.restrictScalars ℝ
  have hfd_v : fderiv ℝ v z = Complex.reCLM.comp (fderiv ℝ H z) := by
    rw [hv_ev.fderiv_eq, hH_fderiv.fderiv]
    exact (Complex.reCLM.hasFDerivAt.comp z hH_fderiv).fderiv
  have hnorm_v : ‖fderiv ℝ v z‖ ≤ ‖deriv H z‖ := by
    rw [hfd_v]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    calc ‖(Complex.reCLM.comp (fderiv ℝ H z)) w‖
        = |(fderiv ℝ H z w).re| := by simp
      _ ≤ ‖fderiv ℝ H z w‖ := Complex.abs_re_le_norm _
      _ = ‖deriv H z * w‖ := by
          have hfd_H : fderiv ℝ H z w = deriv H z * w := by
            rw [hH_fderiv.fderiv]
            simp [mul_comm]
          rw [hfd_H]
      _ = ‖deriv H z‖ * ‖w‖ := norm_mul _ _
  exact (mul_le_mul_of_nonneg_left hnorm_v hz_pos.le).trans hH_bound

/-! ### Partyka--Sakan Poisson--Harnack gradient bound -/

/-- **Partyka--Sakan Poisson--Harnack gradient estimate**: for a $K$-quasiconformal harmonic
self-mapping `f` of `Metric.ball 0 1` with continuous boundary extension `F`,
$$\|Df(r e^{i\theta})\| \le \frac{K}{2\pi} \int_{-\pi}^{\pi}
  \frac{\|F(e^{i(\theta + s)}) - F(e^{i\theta})\|^2}{(1 - r)^2 + 4 r \sin^2(s / 2)}\,ds.$$ -/
theorem norm_fderiv_le_K_div_two_pi_integral_chord_sq {K : ℝ} {f F : ℂ → ℂ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
      K / (2 * π) *
        ∫ s in (-π)..π,
          ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
            ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) := by
  set u := F (Complex.exp ((θ : ℂ) * I))
  set z := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := hF_sph _ (by simp [Complex.norm_exp_ofReal_mul_I])
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hz_norm : ‖z‖ = r := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  -- Construct positive harmonic function `v(w) = 1 - Re (conj u * f w)` on `ball 0 1`.
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mulLeftRight ℝ ℂ (conj u) 1)
  have hL_apply : ∀ w : ℂ, L w = (conj u * w).re := fun w ↦ by simp [L]
  let v : ℂ → ℝ := fun w ↦ 1 - L (f w)
  have hv_harm : HarmonicOnNhd v (ball (0 : ℂ) 1) := by
    have h1 : HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (ball (0 : ℂ) 1) := harmonicOnNhd_const 1
    have h2 : HarmonicOnNhd (fun w ↦ L (f w)) (ball (0 : ℂ) 1) := hf.1.2.2.1.comp_CLM L
    intro w hw
    exact (h1 w hw).sub (h2 w hw)
  have hv_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < v w := fun w hw ↦ by
    obtain ⟨e, he⟩ := hf.2
    have hfw : ‖f w‖ < 1 := by
      rw [← he ⟨w, hw⟩]
      exact mem_ball_zero_iff.mp (e ⟨w, hw⟩).property
    have hle : (conj u * f w).re ≤ ‖f w‖ := by
      calc (conj u * f w).re ≤ ‖conj u * f w‖ := Complex.re_le_norm _
        _ = ‖conj u‖ * ‖f w‖ := norm_mul _ _
        _ = ‖f w‖ := by rw [Complex.norm_conj, hu_norm, one_mul]
    dsimp only [v]
    rw [hL_apply]
    linarith
  have hharnack := one_sub_norm_sq_mul_norm_fderiv_le_two_mul hv_harm hv_pos hz_ball
  rw [hz_norm] at hharnack
  -- Relate `minDirectionalStretch f z` to `‖fderiv ℝ v z‖` via `w₀ = conj a * u - b * conj u`.
  set a := Complex.planarWirtingerDeriv f z
  set b := Complex.planarWirtingerDerivBar f z
  set w₀ : ℂ := conj a * u - b * conj u
  have hfd_w₀ : fderiv ℝ f z w₀ = ((Complex.complexJacobian f z : ℝ) : ℂ) * u := by
    rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      Complex.complexJacobian_apply]
    dsimp only [w₀]
    rw [map_sub, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
    have ha2 : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb2 : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [a, b] at ha2 hb2 ⊢
    push_cast at ha2 hb2 ⊢
    linear_combination u * ha2 - u * hb2
  have hf_diff : DifferentiableAt ℝ f z :=
    (hf.1.2.2.1 z hz_ball).1.differentiableAt (by simp)
  have hv_fderiv : fderiv ℝ v z = -(L.comp (fderiv ℝ f z)) := by
    have h2 : HasFDerivAt (fun w ↦ L (f w)) (L.comp (fderiv ℝ f z)) z :=
      L.hasFDerivAt.comp z hf_diff.hasFDerivAt
    exact (h2.const_sub 1).fderiv
  have hJ_pos : 0 < Complex.complexJacobian f z :=
    Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hf.1.2.1 z hz_ball
  have hL_val : |fderiv ℝ v z w₀| = Complex.complexJacobian f z := by
    rw [hv_fderiv, neg_apply, abs_neg, ContinuousLinearMap.comp_apply,
      hfd_w₀, hL_apply]
    have hu2 : conj u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; simp
    have hmul : conj u * (((Complex.complexJacobian f z : ℝ) : ℂ) * u) =
        ((Complex.complexJacobian f z : ℝ) : ℂ) := by
      calc conj u * (((Complex.complexJacobian f z : ℝ) : ℂ) * u)
          = ((Complex.complexJacobian f z : ℝ) : ℂ) * (conj u * u) := by ring
        _ = ((Complex.complexJacobian f z : ℝ) : ℂ) := by rw [hu2, mul_one]
    rw [hmul, Complex.ofReal_re, abs_of_pos hJ_pos]
  have hw₀_norm : ‖w₀‖ ≤ Complex.maxDirectionalStretch f z := by
    rw [Complex.maxDirectionalStretch_apply]
    calc ‖conj a * u - b * conj u‖
        ≤ ‖conj a * u‖ + ‖b * conj u‖ := norm_sub_le _ _
      _ = ‖a‖ + ‖b‖ := by
          simp only [norm_mul, Complex.norm_conj, hu_norm, mul_one]
  have hΛ_pos : 0 < Complex.maxDirectionalStretch f z := by
    rw [Complex.maxDirectionalStretch_apply]
    have hba : ‖b‖ < ‖a‖ := (Complex.complexJacobian_pos_iff_norm_lt f z).mp hJ_pos
    linarith [norm_nonneg b]
  have hmin_le : Complex.minDirectionalStretch f z ≤ ‖fderiv ℝ v z‖ := by
    have hfac : Complex.maxDirectionalStretch f z * Complex.minDirectionalStretch f z =
        Complex.complexJacobian f z :=
      Complex.maxDirectionalStretch_mul_minDirectionalStretch_eq_complexJacobian hJ_pos.le
    have h1 : Complex.maxDirectionalStretch f z * Complex.minDirectionalStretch f z ≤
        ‖fderiv ℝ v z‖ * Complex.maxDirectionalStretch f z := by
      calc Complex.maxDirectionalStretch f z * Complex.minDirectionalStretch f z
          = |fderiv ℝ v z w₀| := by rw [hfac, hL_val]
        _ ≤ ‖fderiv ℝ v z‖ * ‖w₀‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ v z) w₀
        _ ≤ ‖fderiv ℝ v z‖ * Complex.maxDirectionalStretch f z :=
            mul_le_mul_of_nonneg_left hw₀_norm (norm_nonneg _)
    nlinarith
  -- Combine `‖Df‖ = Λ ≤ K λ ≤ K ‖Dv‖ ≤ 2 K v / (1 - r²)` with the Poisson chord-square identity.
  have hK_ge1 : 1 ≤ K := hf.1.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hmax_le_Kmin : Complex.maxDirectionalStretch f z ≤ K * Complex.minDirectionalStretch f z :=
    hf.1.2.2.2 z hz_ball
  have hP : ∀ w ∈ ball (0 : ℂ) 1,
      f w = Real.circleAverage (fun ζ ↦ poissonKernel 0 w ζ • F ζ) 0 1 :=
    fun w hw ↦ circleAverage_poissonKernel_smul_eq_of_harmonicOnNhd hf.1.2.2.1 hF_cont hF_eq hw
  set Ival : ℝ :=
    ∫ s in (-π)..π,
      ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - u‖ ^ 2 /
        ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2)
  have hvz_eq : v z = (1 - r ^ 2) / (4 * π) * Ival := by
    dsimp only [v, Ival]
    rw [hL_apply]
    exact one_sub_re_conj_mul_eq_poisson_chord_sq (hF_cont.mono sphere_subset_closedBall)
      hF_sph hP hr0 hr1 θ
  rw [Complex.norm_fderiv_eq_maxDirectionalStretch]
  have hmul : (1 - r ^ 2) * Complex.maxDirectionalStretch f z ≤ 2 * K * v z := by
    calc (1 - r ^ 2) * Complex.maxDirectionalStretch f z
        ≤ (1 - r ^ 2) * (K * Complex.minDirectionalStretch f z) :=
          mul_le_mul_of_nonneg_left hmax_le_Kmin h1r2.le
      _ ≤ (1 - r ^ 2) * (K * ‖fderiv ℝ v z‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le hK_pos.le) h1r2.le
      _ = K * ((1 - r ^ 2) * ‖fderiv ℝ v z‖) := by ring
      _ ≤ K * (2 * v z) := mul_le_mul_of_nonneg_left hharnack hK_pos.le
      _ = 2 * K * v z := by ring
  rw [hvz_eq] at hmul
  have hrhs : 2 * K * ((1 - r ^ 2) / (4 * π) * Ival) =
      (1 - r ^ 2) * (K / (2 * π) * Ival) := by
    ring
  rw [hrhs] at hmul
  exact le_of_mul_le_mul_left hmul h1r2

/-! ### Maximum principle for `‖fderiv ℝ f z‖` and closed-disk Lipschitz extension -/

private lemma circleAverage_norm_poissonKernel_le {g : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hg : DiffContOnCl ℂ g (ball (0 : ℂ) R)) (hz : z ∈ ball (0 : ℂ) R) :
    ‖g z‖ ≤ Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖g ζ‖) 0 R := by
  have hR : 0 < R := pos_of_mem_ball hz
  have hz_not : z ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR]; exact Set.disjoint_right.mp sphere_disjoint_ball hz
  have hpk_nonneg : ∀ ζ ∈ sphere (0 : ℂ) R, 0 ≤ poissonKernel 0 z ζ := fun ζ hζ ↦ by
    rw [poissonKernel_def, sub_zero, sub_zero]
    have hζR : ‖ζ‖ = R := by simpa [mem_sphere] using hζ
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    exact div_nonneg (by rw [hζR]; nlinarith [norm_nonneg z]) (sq_nonneg _)
  have h1 := hg.circleAverage_poissonKernel_smul hz
  rw [← h1, Real.circleAverage_def, Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  calc ‖∫ t in (0 : ℝ)..2 * π, poissonKernel 0 z (circleMap 0 R t) • g (circleMap 0 R t)‖
      ≤ ∫ t in (0 : ℝ)..2 * π, ‖poissonKernel 0 z (circleMap 0 R t) • g (circleMap 0 R t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
    _ = ∫ t in (0 : ℝ)..2 * π, poissonKernel 0 z (circleMap 0 R t) * ‖g (circleMap 0 R t)‖ := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hmem : circleMap (0 : ℂ) R t ∈ sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR.le t
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpk_nonneg _ hmem)]

/-- **Maximum principle for the derivative operator norm of a harmonic map**: if `f : ℂ → ℂ` is
harmonic on `Metric.ball 0 1` and `‖fderiv ℝ f ζ‖ ≤ M` on `Metric.sphere 0 R` (`0 < R < 1`),
then `‖fderiv ℝ f z‖ ≤ M` for every `z ∈ Metric.ball 0 R`. -/
theorem norm_fderiv_le_of_sphere_le {f : ℂ → ℂ} {R M : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hR0 : 0 < R) (hR1 : R < 1)
    (hM : ∀ ζ ∈ sphere (0 : ℂ) R, ‖fderiv ℝ f ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ‖fderiv ℝ f z‖ ≤ M := by
  -- Canonical decomposition `f = h + conj g` on `ball 0 1`.
  obtain ⟨U, hU_an, hU_re⟩ := (hf.comp_CLM Complex.reCLM).exists_analyticOnNhd_ball_re_eq
  obtain ⟨V, hV_an, hV_re⟩ := (hf.comp_CLM Complex.imCLM).exists_analyticOnNhd_ball_re_eq
  let h : ℂ → ℂ := fun w ↦ (U w + I * V w) / 2
  let g : ℂ → ℂ := fun w ↦ (U w - I * V w) / 2
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (hU_an.add (analyticOnNhd_const.mul hV_an)).div analyticOnNhd_const fun _ _ ↦ two_ne_zero
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    (hU_an.sub (analyticOnNhd_const.mul hV_an)).div analyticOnNhd_const fun _ _ ↦ two_ne_zero
  have hfg : ∀ w ∈ ball (0 : ℂ) 1, f w = h w + conj (g w) := fun w hw ↦ by
    have hr : (U w).re = (f w).re := hU_re hw
    have hi : (V w).re = (f w).im := hV_re hw
    apply Complex.ext
    · simp only [h, g, add_re, div_ofNat_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
        conj_re, sub_re]
      linarith
    · simp only [h, g, add_im, div_ofNat_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
        conj_im, sub_im]
      linarith
  have hnorm_eq : ∀ w ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f w‖ = ‖deriv h w‖ + ‖deriv g w‖ := fun w hw ↦ by
    have hev : f =ᶠ[𝓝 w] fun u ↦ h u + conj (g u) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hfg
    rw [Complex.norm_fderiv_eq_maxDirectionalStretch, Complex.maxDirectionalStretch_apply,
      hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      Complex.planarWirtingerDeriv_add_conj (hh_an w hw).differentiableAt
        (hg_an w hw).differentiableAt,
      Complex.planarWirtingerDerivBar_add_conj (hh_an w hw).differentiableAt
        (hg_an w hw).differentiableAt,
      Complex.norm_conj]
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hR1)
  have hdh_diff : DiffContOnCl ℂ (deriv h) (ball (0 : ℂ) R) := by
    have hd : AnalyticOnNhd ℂ (deriv h) (ball (0 : ℂ) 1) := hh_an.deriv
    refine ⟨(hd.differentiableOn).mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball 0 hR0.ne']
    exact (hd.continuousOn).mono hsub
  have hdg_diff : DiffContOnCl ℂ (deriv g) (ball (0 : ℂ) R) := by
    have hd : AnalyticOnNhd ℂ (deriv g) (ball (0 : ℂ) 1) := hg_an.deriv
    refine ⟨(hd.differentiableOn).mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball 0 hR0.ne']
    exact (hd.continuousOn).mono hsub
  have h1 := circleAverage_norm_poissonKernel_le hdh_diff hz
  have h2 := circleAverage_norm_poissonKernel_le hdg_diff hz
  have hz_not : z ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR0]; exact Set.disjoint_right.mp sphere_disjoint_ball hz
  have hpk_cont : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |R|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hz_not)
  have hci_h : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ * ‖deriv h ζ‖) 0 R := by
    have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ * ‖deriv h ζ‖) (sphere (0 : ℂ) |R|) :=
      hpk_cont.mul ((hdh_diff.continuousOn.norm).mono
        (by rw [abs_of_pos hR0, closure_ball 0 hR0.ne']; exact sphere_subset_closedBall))
    exact hcont.circleIntegrable'
  have hci_g : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ * ‖deriv g ζ‖) 0 R := by
    have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ * ‖deriv g ζ‖) (sphere (0 : ℂ) |R|) :=
      hpk_cont.mul ((hdg_diff.continuousOn.norm).mono
        (by rw [abs_of_pos hR0, closure_ball 0 hR0.ne']; exact sphere_subset_closedBall))
    exact hcont.circleIntegrable'
  have hci_M : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ * M) 0 R :=
    (hpk_cont.mul continuousOn_const).circleIntegrable'
  have hpk_nonneg : ∀ ζ ∈ sphere (0 : ℂ) R, 0 ≤ poissonKernel 0 z ζ := fun ζ hζ ↦ by
    rw [poissonKernel_def, sub_zero, sub_zero]
    have hζR : ‖ζ‖ = R := by simpa [mem_sphere] using hζ
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    exact div_nonneg (by rw [hζR]; nlinarith [norm_nonneg z]) (sq_nonneg _)
  have hz_ball1 : z ∈ ball (0 : ℂ) 1 := hsub (ball_subset_closedBall hz)
  calc ‖fderiv ℝ f z‖
      = ‖deriv h z‖ + ‖deriv g z‖ := hnorm_eq z hz_ball1
    _ ≤ Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖deriv h ζ‖) 0 R +
          Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖deriv g ζ‖) 0 R := add_le_add h1 h2
    _ = Real.circleAverage
          (fun ζ ↦ poissonKernel 0 z ζ * (‖deriv h ζ‖ + ‖deriv g ζ‖)) 0 R := by
        rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_add,
          ← intervalIntegral.integral_add hci_h hci_g]
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        ring
    _ ≤ Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * M) 0 R := by
        rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (by
            have hadd := hci_h.add hci_g
            exact hadd.congr fun t _ ↦ by simp only [Pi.add_apply]; ring)
          hci_M fun t _ ↦ ?_
        have hmem : circleMap (0 : ℂ) R t ∈ sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR0.le t
        have hmem1 : circleMap (0 : ℂ) R t ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hmem)
        rw [← hnorm_eq _ hmem1]
        exact mul_le_mul_of_nonneg_left (hM _ hmem) (hpk_nonneg _ hmem)
    _ = M := by
        rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_mul_const]
        have h1 := circleAverage_poissonKernel_eq_one hz
        rw [Real.circleAverage_def, smul_eq_mul] at h1
        calc (2 * π)⁻¹ * ((∫ t in (0 : ℝ)..2 * π, poissonKernel 0 z (circleMap 0 R t)) * M)
            = ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, poissonKernel 0 z (circleMap 0 R t)) * M := by
              ring
          _ = M := by rw [h1, one_mul]

/-- A harmonic map on `Metric.ball 0 1` with `‖fderiv ℝ f z‖ ≤ M` extends to an `M`-Lipschitz
map on `Metric.closedBall 0 1`. -/
theorem norm_sub_le_mul_of_norm_fderiv_le_on_ball {f F : ℂ → ℂ} {M : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ M)
    {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖F z - F w‖ ≤ M * ‖z - w‖ := by
  have hball_lip : ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, ‖f u - f v‖ ≤ M * ‖u - v‖ :=
    fun u hu v hv ↦
      (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ (hf x hx).1.differentiableAt (by simp)) hbound hv hu
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa only [sub_zero] using hlim.congr fun n ↦ by
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      dsimp only [r]; field_simp [hn]; ring
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  have hr_lt1 : ∀ n, r n < 1 := fun n ↦ by
    dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
  have hmem_ball : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ n, (r n) • u ∈ ball (0 : ℂ) 1 := fun u hu n ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    nlinarith [norm_nonneg u, hr_pos n, hr_lt1 n, hu1]
  have ht_z : Tendsto (fun n ↦ (r n) • z) atTop (𝓝 z) := by
    simpa using hr_tend.smul (tendsto_const_nhds (x := z))
  have ht_w : Tendsto (fun n ↦ (r n) • w) atTop (𝓝 w) := by
    simpa using hr_tend.smul (tendsto_const_nhds (x := w))
  have ht_Fz : Tendsto (fun n ↦ F ((r n) • z)) atTop (𝓝 (F z)) :=
    (hF_cont.continuousWithinAt hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_z
        (Eventually.of_forall fun n ↦ ball_subset_closedBall (hmem_ball z hz n)))
  have ht_Fw : Tendsto (fun n ↦ F ((r n) • w)) atTop (𝓝 (F w)) :=
    (hF_cont.continuousWithinAt hw).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_w
        (Eventually.of_forall fun n ↦ ball_subset_closedBall (hmem_ball w hw n)))
  have ht_lhs : Tendsto (fun n ↦ ‖F ((r n) • z) - F ((r n) • w)‖) atTop (𝓝 ‖F z - F w‖) :=
    (ht_Fz.sub ht_Fw).norm
  have ht_rhs : Tendsto (fun n ↦ M * ‖(r n) • z - (r n) • w‖) atTop (𝓝 (M * ‖z - w‖)) :=
    ((ht_z.sub ht_w).norm).const_mul M
  refine le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hF_eq (hmem_ball z hz n), hF_eq (hmem_ball w hw n)]
  exact hball_lip _ (hmem_ball z hz n) _ (hmem_ball w hw n)

end PaperLib

end
