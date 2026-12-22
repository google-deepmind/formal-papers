module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bateman Rotated Gamma Integrals Along Complex Rays

This module establishes the complex rotated Gamma integral identity (Bateman & Erdélyi,
*Higher Transcendental Functions*, Vol. 1, §1.5, Eq. (31)): for $c > 0$,
$$
  \int_0^\infty t^{\gamma - 1} \mathrm{e}^{-c t \mathrm{e}^{\mathrm{i}\beta}}\,\mathrm{d}t
  = \Gamma(\gamma) c^{-\gamma} \mathrm{e}^{-\mathrm{i}\gamma\beta}
$$
both in the open sector $-\pi / 2 < \beta < \pi / 2$ with $\mathrm{Re}\,\gamma > 0$, and on the
critical imaginary rays $\beta = \pm \pi / 2$ with $0 < \mathrm{Re}\,\gamma < 1$ (as an improper
integral $\lim_{R \to \infty} \int_0^R$).

## Main declarations

* `Complex.integral_cpow_mul_exp_neg_mul_exp_I_mul`: improper integral formula for
  $-\pi / 2 < \beta < \pi / 2$ and $\mathrm{Re}\,\gamma > 0$.
* `Complex.tendsto_integral_cpow_mul_exp_neg_mul_exp_I_mul_of_re_pos`: improper integral
  convergence $\int_0^R \to \Gamma(\gamma) c^{-\gamma} \mathrm{e}^{-\mathrm{i}\gamma\beta}$
  for $-\pi / 2 < \beta < \pi / 2$ and $\mathrm{Re}\,\gamma > 0$.
* `Complex.tendsto_integral_cpow_mul_exp_neg_mul_exp_I_mul_pi_div_two` and
  `Complex.tendsto_integral_cpow_mul_exp_neg_mul_exp_I_mul_neg_pi_div_two`: Fresnel/Dirichlet
  critical-ray convergence for $\beta = \pm \pi / 2$ and $0 < \mathrm{Re}\,\gamma < 1$.

## References

* Viacheslav V. Saenko, *The calculation of the probability density of a strictly stable law at
  large $X$*, arXiv:2303.03016 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped Real Topology

namespace Complex

private lemma cpow_mul_exp_I_mul_neg_eq {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ1 : -(π / 2) < β)
    (hβ2 : β < π / 2) (γ : ℂ) :
    ((c : ℂ) * cexp (I * (β : ℂ))) ^ (-γ) = (c : ℂ) ^ (-γ) * cexp (-I * γ * (β : ℂ)) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hexp_ne : cexp (I * (β : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hlog_exp : Complex.log (cexp (I * (β : ℂ))) = I * (β : ℂ) :=
    Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])
  have harg : (cexp (I * (β : ℂ))).arg = β := by
    rw [← Complex.log_im, hlog_exp]
    simp
  have hlog : Complex.log ((c : ℂ) * cexp (I * (β : ℂ))) =
      Complex.log (c : ℂ) + Complex.log (cexp (I * (β : ℂ))) := by
    refine Complex.log_mul hc_ne hexp_ne ?_
    rw [Complex.arg_ofReal_of_nonneg hc.le, harg, zero_add]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc_ne hexp_ne), hlog, hlog_exp, add_mul,
    Complex.exp_add, Complex.cpow_def_of_ne_zero hc_ne]
  congr 1
  ring_nf

/-- **Bateman Rotated Gamma Integral (Sector Case)**: for `c > 0`, `-π / 2 < β < π / 2`, and
`0 < γ.re`,
`∫ t in Ioi 0, (t : ℂ) ^ (γ - 1) * cexp (-(c * cexp (I * β)) * t) =
  Gamma γ * c ^ (-γ) * cexp (-I * γ * β)`. -/
theorem integral_cpow_mul_exp_neg_mul_exp_I_mul {c β : ℝ} (hc : 0 < c) (hβ1 : -(π / 2) < β)
    (hβ2 : β < π / 2) {γ : ℂ} (hγ : 0 < γ.re) :
    (∫ t : ℝ in Ioi (0 : ℝ),
        (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (β : ℂ))) * (t : ℂ))) =
      Complex.Gamma γ * (c : ℂ) ^ (-γ) * cexp (-I * γ * (β : ℂ)) := by
  set w : ℂ := (c : ℂ) * cexp (I * (β : ℂ))
  have hw_re : 0 < w.re := by
    have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨hβ1, hβ2⟩
    simpa [w, mul_comm I (β : ℂ), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] using
      mul_pos hc hcos
  have hL := LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex hγ hw_re
  rw [hL, cpow_mul_exp_I_mul_neg_eq hc hβ1 hβ2 γ]
  ring

/-- **Improper Interval Form of Bateman's Rotated Gamma Integral (Sector Case)**: for `c > 0`,
`-π / 2 < β < π / 2`, and `0 < γ.re`,
`∫ t in 0..R, (t : ℂ) ^ (γ - 1) * cexp (-(c * cexp (I * β)) * t) →
  Gamma γ * c ^ (-γ) * cexp (-I * γ * β)`
as `R → ∞`. -/
theorem tendsto_integral_cpow_mul_exp_neg_mul_exp_I_mul_of_re_pos {c β : ℝ} (hc : 0 < c)
    (hβ1 : -(π / 2) < β) (hβ2 : β < π / 2) {γ : ℂ} (hγ : 0 < γ.re) :
    Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (β : ℂ))) * (t : ℂ)))
      atTop (𝓝 (Complex.Gamma γ * (c : ℂ) ^ (-γ) * cexp (-I * γ * (β : ℂ)))) := by
  set f : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (β : ℂ))) * (t : ℂ))
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨hβ1, hβ2⟩
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x (hx : 0 < x) ↦
      Or.inl (by simpa using hx)).mul (by fun_prop)
  have hint : IntegrableOn f (Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hγ (mul_pos hc hcos)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
      Complex.norm_exp]
    have hre : (-((c : ℂ) * cexp (I * (β : ℂ))) * (t : ℂ)).re = -(c * Real.cos β * t) := by
      rw [mul_comm I (β : ℂ)]
      simp [Complex.exp_ofReal_mul_I_re]
    rw [hre]
  rw [← integral_cpow_mul_exp_neg_mul_exp_I_mul hc hβ1 hβ2 hγ]
  exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id

private lemma integral_exp_sub_mul_deriv {c : ℝ} {γ : ℂ} (u₁ u₂ φ : ℝ) :
    ∫ u in u₁..u₂, cexp (γ * ((u : ℂ) + I * (φ : ℂ)) -
        (c : ℂ) * cexp ((u : ℂ) + I * (φ : ℂ))) =
      cexp (I * γ * (φ : ℂ)) *
        ∫ t in Real.exp u₁..Real.exp u₂,
          (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (φ : ℂ))) * (t : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (φ : ℂ))) * (t : ℂ))
  have hg_cont : ContinuousOn g (Real.exp '' uIcc u₁ u₂) := by
    refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_).mul
      (by fun_prop)
    rcases ht with ⟨u, _, rfl⟩
    exact Or.inl (by rw [Complex.ofReal_re]; exact Real.exp_pos u)
  have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := u₁) (b := u₂)
    (f := Real.exp) (f' := Real.exp) (g := g)
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hg_cont
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [Function.comp_def, g]
  rw [Complex.real_smul]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (γ - 1) = cexp ((γ - 1) * (u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
      Complex.ofReal_exp, Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_nonneg]),
      mul_comm]
  rw [hcpow, Complex.ofReal_exp]
  simp only [← Complex.exp_add]
  congr 1
  rw [Complex.exp_add]
  ring

private lemma integral_rotated_ray_segment {c : ℝ} {γ : ℂ} (ε R φ : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    cexp (I * γ * (φ : ℂ)) *
        (∫ t in ε..R, (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (φ : ℂ))) * (t : ℂ))) -
      (∫ t in ε..R, (t : ℂ) ^ (γ - 1) * cexp (-(c : ℂ) * (t : ℂ))) =
    I * ((∫ θ in (0 : ℝ)..φ,
          (R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ)))) -
        (∫ θ in (0 : ℝ)..φ,
          (ε : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (ε : ℂ) * cexp (I * (θ : ℂ))))) := by
  let H : ℂ → ℂ := fun w ↦ cexp (γ * w - (c : ℂ) * cexp w)
  have hH_diff : Differentiable ℂ H := by fun_prop
  obtain ⟨G, hG⟩ := hH_diff.isExactOn_univ
  have hG' : ∀ w : ℂ, HasDerivAt G (H w) w := fun w ↦ hG w (mem_univ w)
  set u₁ : ℝ := Real.log ε
  set u₂ : ℝ := Real.log R
  have hγ_top : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) + I * (φ : ℂ)) 1 u := fun u ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const (I * (φ : ℂ))
  have hγ_vert : ∀ u θ : ℝ, HasDerivAt (fun s : ℝ ↦ (u : ℂ) + I * (s : ℂ)) I θ := fun u θ ↦ by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I).const_add (u : ℂ)
  have hbot : ∫ u in u₁..u₂, H (u : ℂ) = G (u₂ : ℂ) - G (u₁ : ℂ) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hG' (u : ℂ)).comp_ofReal)
      ((hH_diff.continuous.comp Complex.continuous_ofReal).intervalIntegrable u₁ u₂)
  have htop : ∫ u in u₁..u₂, H ((u : ℂ) + I * (φ : ℂ)) =
      G ((u₂ : ℂ) + I * (φ : ℂ)) - G ((u₁ : ℂ) + I * (φ : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ by simpa using (hG' ((u : ℂ) + I * (φ : ℂ))).comp u (hγ_top u))
      ((by fun_prop : Continuous fun u : ℝ ↦ H ((u : ℂ) + I * (φ : ℂ))).intervalIntegrable u₁ u₂)
  have hvert : ∀ u : ℝ, ∫ θ in (0 : ℝ)..φ, H ((u : ℂ) + I * (θ : ℂ)) * I =
      G ((u : ℂ) + I * (φ : ℂ)) - G (u : ℂ) := fun u ↦ by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hG' ((u : ℂ) + I * (θ : ℂ))).comp θ (hγ_vert u θ))
      (((hH_diff.continuous.comp (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const).intervalIntegrable
        0 φ)
  have hrect : (∫ u in u₁..u₂, H ((u : ℂ) + I * (φ : ℂ))) - (∫ u in u₁..u₂, H (u : ℂ)) =
      (∫ θ in (0 : ℝ)..φ, H ((u₂ : ℂ) + I * (θ : ℂ)) * I) -
        (∫ θ in (0 : ℝ)..φ, H ((u₁ : ℂ) + I * (θ : ℂ)) * I) := by
    rw [htop, hbot, hvert u₂, hvert u₁]; ring
  have hbot_eq : ∫ u in u₁..u₂, H (u : ℂ) =
      ∫ t in ε..R, (t : ℂ) ^ (γ - 1) * cexp (-(c : ℂ) * (t : ℂ)) := by
    have h0 := integral_exp_sub_mul_deriv (c := c) (γ := γ) u₁ u₂ 0
    simpa [u₁, u₂, Real.exp_log hε, Real.exp_log hR] using h0
  have htop_eq : ∫ u in u₁..u₂, H ((u : ℂ) + I * (φ : ℂ)) =
      cexp (I * γ * (φ : ℂ)) *
        ∫ t in ε..R, (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (φ : ℂ))) * (t : ℂ)) := by
    have hφ := integral_exp_sub_mul_deriv (c := c) (γ := γ) u₁ u₂ φ
    simpa [u₁, u₂, Real.exp_log hε, Real.exp_log hR] using hφ
  have harc : ∀ (r : ℝ) (hr : 0 < r),
      ∫ θ in (0 : ℝ)..φ, H ((Real.log r : ℂ) + I * (θ : ℂ)) * I =
        I * ∫ θ in (0 : ℝ)..φ,
          (r : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (r : ℂ) * cexp (I * (θ : ℂ))) := by
    intro r hr
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [H]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log hr.le]
    simp only [← Complex.exp_add]
    rw [mul_comm _ I]
    congr 2
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    ring
  rw [htop_eq, hbot_eq, harc R hR, harc ε hε, ← mul_sub] at hrect
  exact hrect

private lemma norm_arc_integrand_le {r : ℝ} (c : ℝ) (hr : 0 < r) (γ : ℂ) (θ : ℝ) :
    ‖(r : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (r : ℂ) * cexp (I * (θ : ℂ)))‖ ≤
      r ^ γ.re * Real.exp (-γ.im * θ) * Real.exp (-(c * r * Real.cos θ)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp]
  have hre : (I * γ * (θ : ℂ) - (c : ℂ) * (r : ℂ) * cexp (I * (θ : ℂ))).re =
      -γ.im * θ - c * r * Real.cos θ := by
    rw [mul_comm I (θ : ℂ)]
    simp [Complex.exp_ofReal_mul_I_re]
  rw [hre, sub_eq_add_neg, Real.exp_add, ← mul_assoc]

private lemma tendsto_inner_arc_zero {c : ℝ} (hc : 0 < c) {γ : ℂ} (hγ : 0 < γ.re) (φ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..φ,
        (ε : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (ε : ℂ) * cexp (I * (θ : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
  set M : ℝ := Real.exp (|γ.im| * |φ|) * Real.exp c
  have hM : 0 ≤ M := by positivity
  have hlim : Tendsto (fun ε : ℝ ↦ (M * ε ^ γ.re) * |φ - 0|) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using (tendsto_const_nhds.mul
      ((Real.continuousAt_rpow_const 0 γ.re (Or.inr hγ.le)).tendsto.mono_left
        nhdsWithin_le_nhds)).mul_const |φ - 0|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε hε
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
  have hθ_abs : |θ| ≤ |φ| := by
    rcases le_total 0 φ with h0φ | hφ0
    · rw [uIoc_of_le h0φ] at hθ
      rw [abs_of_pos hθ.1, abs_of_nonneg h0φ]; exact hθ.2
    · rw [uIoc_of_ge hφ0] at hθ
      rw [abs_of_nonpos hθ.2, abs_of_nonpos hφ0]; linarith [hθ.1]
  refine (norm_arc_integrand_le c hε.1 γ θ).trans ?_
  have h1 : Real.exp (-γ.im * θ) ≤ Real.exp (|γ.im| * |φ|) := by
    refine Real.exp_le_exp.mpr ((le_abs_self (-γ.im * θ)).trans ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hθ_abs (abs_nonneg _)
  have h2 : Real.exp (-(c * ε * Real.cos θ)) ≤ Real.exp c := by
    refine Real.exp_le_exp.mpr ?_
    calc -(c * ε * Real.cos θ) = (c * ε) * (-Real.cos θ) := by ring
      _ ≤ (c * ε) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos θ]) (mul_nonneg hc.le hε.1.le)
      _ ≤ c * 1 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hε.2.le) zero_le_one
      _ = c := mul_one c
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hε.1.le _)) h2
    (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg hε.1.le _) (Real.exp_pos _).le)).trans_eq ?_
  simp only [M]; ring

private lemma tendsto_outer_arc_zero {c : ℝ} (hc : 0 < c) {γ : ℂ} (hγ1 : γ.re < 1)
    {φ : ℝ} (hφ : |φ| = π / 2) :
    Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..φ,
        (R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ))))
      atTop (𝓝 0) := by
  set C : ℝ := Real.exp (|γ.im| * (π / 2)) * (π / (2 * c))
  have hlim : Tendsto (fun R : ℝ ↦ C * R ^ (γ.re - 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hγ1) |>.congr
      fun R ↦ by rw [neg_sub])
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hint_pos : ∫ θ in (0 : ℝ)..(π / 2), Real.exp (-(c * R * Real.sin θ)) ≤ π / (2 * c * R) := by
    have hjor : ∀ θ ∈ Icc (0 : ℝ) (π / 2),
        Real.exp (-(c * R * Real.sin θ)) ≤ Real.exp (-(2 * c * R / π * θ)) := fun θ hθ ↦
      Real.exp_le_exp.mpr (by
        have hs := Real.mul_le_sin hθ.1 hθ.2
        have hcr : 0 ≤ c * R := mul_nonneg hc.le hR.le
        have h1 : 2 * c * R / π * θ = (c * R) * (2 / π * θ) := by ring
        rw [h1]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hs hcr))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ π / 2)
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)) hjor
    have hK : 0 < 2 * c * R / π := by positivity
    have hFTC : ∫ θ in (0 : ℝ)..(π / 2), Real.exp (-(2 * c * R / π * θ)) ≤ π / (2 * c * R) := by
      have hd : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ -(π / (2 * c * R)) *
          Real.exp (-(2 * c * R / π * s))) (Real.exp (-(2 * c * R / π * θ))) θ := fun θ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * c * R / π * s)) (-(2 * c * R / π)) θ := by
          simpa using (hasDerivAt_id θ).const_mul (-(2 * c * R / π))
        convert hlin.exp.const_mul (-(π / (2 * c * R))) using 1
        field_simp [pi_ne_zero, hc.ne', hR.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
        (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))]
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
      have hnonpos : -(π / (2 * c * R)) * Real.exp (-(2 * c * R / π * (π / 2))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
      linarith
    exact hmono.trans hFTC
  rcases eq_or_eq_neg_of_abs_eq hφ with rfl | hneg
  · refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (π / 2),
        ‖(R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ)))‖ ≤
          R ^ γ.re * Real.exp (|γ.im| * (π / 2)) *
            Real.exp (-(c * R * Real.sin (π / 2 - θ))) := fun θ hθ ↦ by
      refine (norm_arc_integrand_le c hR γ θ).trans ?_
      rw [Real.sin_pi_div_two_sub]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg hR.le _)) (Real.exp_pos _).le
      refine (le_abs_self (-γ.im * θ)).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonneg hθ.1]
      exact mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg _)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ π / 2)
      ((by fun_prop : Continuous fun θ : ℝ ↦ ‖(R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) -
        (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ)))‖).intervalIntegrable 0 (π / 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun s ↦ Real.exp (-(c * R * Real.sin s))) (π / 2), sub_zero, sub_self] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left hint_pos (by positivity)).trans_eq ?_)
    rw [Real.rpow_sub hR, Real.rpow_one]
    simp only [C]
    field_simp [hc.ne', hR.ne']
  · rw [hneg, intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith [pi_pos])).trans ?_
    have hpt : ∀ θ ∈ Icc (-(π / 2)) 0,
        ‖(R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ)))‖ ≤
          R ^ γ.re * Real.exp (|γ.im| * (π / 2)) *
            Real.exp (-(c * R * Real.sin (θ + π / 2))) := fun θ hθ ↦ by
      refine (norm_arc_integrand_le c hR γ θ).trans ?_
      rw [Real.sin_add_pi_div_two]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg hR.le _)) (Real.exp_pos _).le
      refine (le_abs_self (-γ.im * θ)).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonpos hθ.2]
      exact mul_le_mul_of_nonneg_left (by linarith [hθ.1]) (abs_nonneg _)
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith [pi_pos] : -(π / 2) ≤ 0)
      ((by fun_prop : Continuous fun θ : ℝ ↦ ‖(R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) -
        (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ)))‖).intervalIntegrable (-(π / 2)) 0)
      (Continuous.intervalIntegrable (by fun_prop) (-(π / 2)) 0) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
      (fun s ↦ Real.exp (-(c * R * Real.sin s))) (π / 2), neg_add_cancel, zero_add] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left hint_pos (by positivity)).trans_eq ?_)
    rw [Real.rpow_sub hR, Real.rpow_one]
    simp only [C]
    field_simp [hc.ne', hR.ne']

private lemma tendsto_integral_critical_ray {c : ℝ} (hc : 0 < c) {γ : ℂ} (hγ0 : 0 < γ.re)
    (hγ1 : γ.re < 1) {β : ℝ} (hβ : |β| = π / 2) :
    Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (β : ℂ))) * (t : ℂ)))
      atTop (𝓝 (Complex.Gamma γ * (c : ℂ) ^ (-γ) * cexp (-I * γ * (β : ℂ)))) := by
  let f : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * (β : ℂ))) * (t : ℂ))
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (γ - 1) * cexp (-(c : ℂ) * (t : ℂ))
  have hf_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab ↦
    ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
      Or.inl (by rw [Complex.ofReal_re]; exact lt_of_lt_of_le ha ht.1)).mul
      (by fun_prop)).intervalIntegrable_of_Icc hab
  have hf_int0 : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable f volume 0 R := fun R hR ↦ by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (γ.re - 1) * Real.exp (-(1 * t))) (Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hγ0 zero_lt_one
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 R)) :=
      ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Ioc 0 R) ↦
        Or.inl (by rw [Complex.ofReal_re]; exact ht.1)).mul (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioc
    have hint_Ioc : IntegrableOn f (Ioc 0 R) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (γ.re - 1) * Real.exp (-(1 * t))) (Ioc 0 R) :=
        hdom.mono_set Ioc_subset_Ioi_self
      refine (h1.const_mul (Real.exp R)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [f]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
        Complex.norm_exp]
      have hre : (-((c : ℂ) * cexp (I * (β : ℂ))) * (t : ℂ)).re = -(c * Real.cos β * t) := by
        rw [mul_comm I (β : ℂ)]
        simp [Complex.exp_ofReal_mul_I_re]
      have hcos0 : Real.cos β = 0 := by
        rcases eq_or_eq_neg_of_abs_eq hβ with rfl | rfl <;> simp
      rw [hre, hcos0, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
      rw [mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right (Real.rpow_nonneg ht.1.le _)
        (Real.one_le_exp_iff.mpr (by linarith [ht.2]))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hint_Ioc
  have hg_int0 : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable g volume 0 R := fun R hR ↦ by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (γ.re - 1) * Real.exp (-(c * t))) (Ioc 0 R) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hγ0 hc).mono_set Ioc_subset_Ioi_self
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)) :=
      ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Ioc 0 R) ↦
        Or.inl (by rw [Complex.ofReal_re]; exact ht.1)).mul (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioc
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hdom.mono' hmeas ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
      Complex.norm_exp]
    simp
  have hg_lim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, g t) atTop
      (𝓝 (Complex.Gamma γ * (c : ℂ) ^ (-γ))) := by
    have h0 := tendsto_integral_cpow_mul_exp_neg_mul_exp_I_mul_of_re_pos hc
      (neg_lt_zero.mpr Real.pi_div_two_pos) Real.pi_div_two_pos hγ0
    simpa [g] using h0
  have hdiff_lim : Tendsto (fun R : ℝ ↦
      cexp (I * γ * (β : ℂ)) * (∫ t in (0 : ℝ)..R, f t) - (∫ t in (0 : ℝ)..R, g t))
      atTop (𝓝 0) := by
    have h_eq : ∀ᶠ R in atTop,
        cexp (I * γ * (β : ℂ)) * (∫ t in (0 : ℝ)..R, f t) - (∫ t in (0 : ℝ)..R, g t) =
          I * ∫ θ in (0 : ℝ)..β,
            (R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hnhds : uIcc (0 : ℝ) R ∈ 𝓝[>] (0 : ℝ) :=
        mem_of_superset (Ioo_mem_nhdsGT hR) (Ioo_subset_Icc_self.trans (uIcc_of_le hR.le).superset)
      have hf0 : Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, f t)) :=
        by
        simpa only [← intervalIntegral.integral_symm] using
          ((intervalIntegral.continuousOn_primitive_interval' (hf_int0 R hR.le)
            right_mem_uIcc).continuousWithinAt left_mem_uIcc).tendsto.mono_left
            (nhdsWithin_le_of_mem hnhds) |>.neg
      have hg0 : Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, g t)) :=
        by
        simpa only [← intervalIntegral.integral_symm] using
          ((intervalIntegral.continuousOn_primitive_interval' (hg_int0 R hR.le)
            right_mem_uIcc).continuousWithinAt left_mem_uIcc).tendsto.mono_left
            (nhdsWithin_le_of_mem hnhds) |>.neg
      have h_eps : Tendsto (fun ε : ℝ ↦
          cexp (I * γ * (β : ℂ)) * (∫ t in ε..R, f t) - (∫ t in ε..R, g t))
          (𝓝[>] 0)
          (𝓝 (cexp (I * γ * (β : ℂ)) * (∫ t in (0 : ℝ)..R, f t) - (∫ t in (0 : ℝ)..R, g t))) :=
        (hf0.const_mul _).sub hg0
      have h_rhs : Tendsto (fun ε : ℝ ↦ I * ((∫ θ in (0 : ℝ)..β,
          (R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ)))) -
          (∫ θ in (0 : ℝ)..β,
            (ε : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (ε : ℂ) * cexp (I * (θ : ℂ))))))
          (𝓝[>] 0)
          (𝓝 (I * ∫ θ in (0 : ℝ)..β,
            (R : ℂ) ^ γ * cexp (I * γ * (θ : ℂ) - (c : ℂ) * (R : ℂ) * cexp (I * (θ : ℂ))))) := by
        simpa [sub_zero] using tendsto_const_nhds.mul
          (tendsto_const_nhds.sub (tendsto_inner_arc_zero hc hγ0 β))
      exact tendsto_nhds_unique h_eps
        (h_rhs.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
          exact (integral_rotated_ray_segment ε R β hε.1 hR).symm))
    refine Filter.Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_outer_arc_zero hc hγ1 hβ)
  have hmul : Tendsto (fun R : ℝ ↦ cexp (I * γ * (β : ℂ)) * (∫ t in (0 : ℝ)..R, f t))
      atTop (𝓝 (Complex.Gamma γ * (c : ℂ) ^ (-γ))) := by
    simpa [zero_add] using hdiff_lim.add hg_lim
  have hfinal := hmul.const_mul (cexp (-I * γ * (β : ℂ)))
  have h_eq_lim : cexp (-I * γ * (β : ℂ)) * (Complex.Gamma γ * (c : ℂ) ^ (-γ)) =
      Complex.Gamma γ * (c : ℂ) ^ (-γ) * cexp (-I * γ * (β : ℂ)) := by ring
  rw [← h_eq_lim]
  refine hfinal.congr fun R ↦ ?_
  rw [← mul_assoc, ← Complex.exp_add, show -I * γ * (β : ℂ) + I * γ * (β : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul]

/-- **Bateman Rotated Gamma Integral on the Positive Imaginary Ray (`β = π / 2`)**: for `c > 0`
and `0 < γ.re < 1`,
`∫ t in 0..R, (t : ℂ) ^ (γ - 1) * cexp (-(c * cexp (I * (π / 2))) * t) →
  Gamma γ * c ^ (-γ) * cexp (-I * γ * (π / 2))`
as `R → ∞`. -/
theorem tendsto_integral_cpow_mul_exp_neg_mul_exp_I_mul_pi_div_two {c : ℝ} (hc : 0 < c)
    {γ : ℂ} (hγ0 : 0 < γ.re) (hγ1 : γ.re < 1) :
    Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * ((π / 2 : ℝ) : ℂ))) * (t : ℂ)))
      atTop
      (𝓝 (Complex.Gamma γ * (c : ℂ) ^ (-γ) * cexp (-I * γ * ((π / 2 : ℝ) : ℂ)))) :=
  tendsto_integral_critical_ray hc hγ0 hγ1 (abs_of_pos Real.pi_div_two_pos)

/-- **Bateman Rotated Gamma Integral on the Negative Imaginary Ray (`β = -π / 2`)**: for `c > 0`
and `0 < γ.re < 1`,
`∫ t in 0..R, (t : ℂ) ^ (γ - 1) * cexp (-(c * cexp (I * (-π / 2))) * t) →
  Gamma γ * c ^ (-γ) * cexp (-I * γ * (-π / 2))`
as `R → ∞`. -/
theorem tendsto_integral_cpow_mul_exp_neg_mul_exp_I_mul_neg_pi_div_two {c : ℝ} (hc : 0 < c)
    {γ : ℂ} (hγ0 : 0 < γ.re) (hγ1 : γ.re < 1) :
    Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ (γ - 1) * cexp (-((c : ℂ) * cexp (I * ((-(π / 2) : ℝ) : ℂ))) * (t : ℂ)))
      atTop
      (𝓝 (Complex.Gamma γ * (c : ℂ) ^ (-γ) * cexp (-I * γ * ((-(π / 2) : ℝ) : ℂ)))) :=
  tendsto_integral_critical_ray hc hγ0 hγ1 (by rw [abs_neg, abs_of_pos Real.pi_div_two_pos])

end Complex

end
