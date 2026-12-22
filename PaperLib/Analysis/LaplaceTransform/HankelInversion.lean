module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.Analysis.Contour.HankelGamma
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Log-Polar Hankel Representations for `Γ⁻¹` and Sectorial Laplace Inversion

Proves doubly exponential ray integrability (`integrableOn_exp_superexp_Ioi`), Hankel's log-polar
representation of `(Complex.Gamma s)⁻¹` (`inv_Gamma_eq_hankel_logPolar`), horizontal shift
invariance (`hankel_logPolar_shift`), and sectorial Laplace inversion
(`eq_hankel_logPolar_of_laplace_sector`), all under standard Lean axioms.

## References

* Jules Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided
  Reflections*, arXiv:2604.27951 (2026) (source licensed under CC BY 4.0).
-/

open MeasureTheory Filter Topology Set
open scoped Real

public section

namespace LaplaceTransform

private lemma superexp_le_neg {κ : ℝ} (hκ : κ < 0) (M : ℝ) :
    ∀ u : ℝ, max 0 (4 * max 0 (M + 1) / (-κ)) ≤ u → κ * Real.exp u + M * u ≤ -u := fun u hu ↦ by
  have hu0 : 0 ≤ u := (le_max_left _ _).trans hu
  have hexp_ge : u ^ 2 / 4 ≤ Real.exp u := by
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ u / 2)
      (by linarith [Real.add_one_le_exp (u / 2)] : u / 2 ≤ Real.exp (u / 2)) 2
    have heq : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; ring_nf
    linarith
  have hbu := (div_le_iff₀ (neg_pos.mpr hκ)).mp ((le_max_right _ _).trans hu)
  have h1 := mul_le_mul_of_nonpos_left hexp_ge hκ.le
  have h2 := mul_le_mul_of_nonneg_right (le_max_right 0 (M + 1)) hu0
  nlinarith

/-- Doubly exponential decay on `(a, ∞)`: for `κ < 0`, the function
`u ↦ exp (κ * exp u + M * u)` is integrable on `Set.Ioi a`. -/
theorem integrableOn_exp_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi a) := by
  set b : ℝ := max a (max 0 (4 * max 0 (M + 1) / (-κ)))
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) := by fun_prop
  have h_loc : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioc a b) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_tail : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul]
    exact Real.exp_le_exp.mpr (superexp_le_neg hκ M u ((le_max_right a _).trans (le_of_lt hu)))
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a _)]
  exact h_loc.union h_tail

private abbrev ray (u θ : ℝ) : ℂ := (u : ℂ) + (θ : ℂ) * Complex.I

private lemma norm_exp_ray (u θ : ℝ) : ‖Complex.exp (ray u θ)‖ = Real.exp u := by
  rw [Complex.norm_exp]; simp [ray]

private lemma re_exp_ray (u θ : ℝ) : (Complex.exp (ray u θ)).re = Real.exp u * Real.cos θ := by
  rw [Complex.exp_re]; simp [ray]

private lemma arg_exp_ray {u θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (Complex.exp (ray u θ)).arg = θ := by
  rw [ray, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos u) hθ

private lemma re_ofReal_mul_exp (t u θ : ℝ) :
    ((t : ℂ) * Complex.exp (ray u θ)).re = t * (Real.exp u * Real.cos θ) := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_exp_ray]

private lemma re_ofReal_mul_exp_I (t θ : ℝ) :
    ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = t * Real.cos θ := by
  rw [show (θ : ℂ) * Complex.I = ray 0 θ by simp [ray], re_ofReal_mul_exp]; simp

private lemma ray_neg_eq (u φ : ℝ) : ray u (-φ) = (u : ℂ) - (φ : ℂ) * Complex.I := by
  simp only [ray]; push_cast; ring

/-! ### Log-Polar Hankel Representation of `(Complex.Gamma s)⁻¹` -/

private noncomputable abbrev gammaKernel (s w : ℂ) : ℂ := Complex.exp (Complex.exp w + (1 - s) * w)

private lemma norm_gammaKernel (s : ℂ) (u θ : ℝ) :
    ‖gammaKernel s (ray u θ)‖ =
      Real.exp (Real.cos θ * Real.exp u + (1 - s).re * u - (1 - s).im * θ) := by
  rw [gammaKernel, Complex.norm_exp, Complex.add_re, re_exp_ray, Complex.mul_re]
  simp only [ray, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]; congr 1; ring

private lemma integral_Ici_one_comp_exp (f : ℝ → ℂ) :
    (∫ r in Set.Ici (1 : ℝ), f r) =
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp u : ℂ) * f (Real.exp u) := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext r; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr hu,
      fun hr ↦ ⟨Real.log r, Real.log_pos hr, Real.exp_log (zero_lt_one.trans hr)⟩⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, ← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]

private lemma inv_Gamma_hankel_pi (s : ℂ) :
    (Complex.Gamma s)⁻¹ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ u in Set.Ioi (0 : ℝ), gammaKernel s (ray u Real.pi)) -
       (∫ u in Set.Ioi (0 : ℝ), gammaKernel s ((u : ℂ) - (Real.pi : ℂ) * Complex.I)) +
       Complex.I * ∫ θ in (-Real.pi)..Real.pi, gammaKernel s ((θ : ℂ) * Complex.I)) := by
  have hbase := Complex.hankelBranchIntegral_cpow_mul_exp_one (κ := 1) zero_lt_one (1 - s)
  rw [sub_sub_cancel, sub_sub_cancel_left] at hbase
  rw [← hbase, Complex.hankelBranchIntegral_def]; congr 1
  have hbank : ∀ σ : ℂ, Complex.exp σ = -1 → ∀ u : ℝ,
      (Real.exp u : ℂ) * (Complex.exp (-s * ((u : ℂ) + σ)) * Complex.exp (-(Real.exp u : ℂ))) =
        -gammaKernel s ((u : ℂ) + σ) := fun σ hσ u ↦ by
    have hexp : Complex.exp ((u : ℂ) + σ) = -(Real.exp u : ℂ) := by
      rw [Complex.exp_add, Complex.ofReal_exp, hσ, mul_neg_one]
    have h1 : -(Real.exp u : ℂ) + (1 - s) * ((u : ℂ) + σ) =
        (-(Real.exp u : ℂ) + -s * ((u : ℂ) + σ)) + ((u : ℂ) + σ) := by ring
    rw [gammaKernel, hexp, h1, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.ofReal_exp, hσ]; ring
  have hlo : (∫ r in Set.Ici (1 : ℝ),
      Complex.exp (-s * ((Real.log r : ℂ) - Real.pi * Complex.I)) * Complex.exp (-r : ℂ)) =
      -(∫ u in Set.Ioi (0 : ℝ), gammaKernel s ((u : ℂ) - (Real.pi : ℂ) * Complex.I)) := by
    rw [integral_Ici_one_comp_exp, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [Real.log_exp, sub_eq_add_neg]
      exact hbank _ (by rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]) u
  have hhi : (∫ r in Set.Ici (1 : ℝ), (-1 : ℂ) •
      (Complex.exp (-s * ((Real.log r : ℂ) + Real.pi * Complex.I)) * Complex.exp (-r : ℂ))) =
      ∫ u in Set.Ioi (0 : ℝ), gammaKernel s (ray u Real.pi) := by
    rw [integral_Ici_one_comp_exp]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [Real.log_exp, smul_eq_mul]; linear_combination -(hbank _ Complex.exp_pi_mul_I u)
  have harc : (∫ θ in (-Real.pi)..Real.pi,
      (Complex.I * ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
        (Complex.exp (-s * ((Real.log (1 : ℝ) : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
      Complex.I * ∫ θ in (-Real.pi)..Real.pi, gammaKernel s ((θ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [gammaKernel, Complex.ofReal_one, Real.log_one, Complex.ofReal_zero, zero_add,
      mul_one, one_mul, smul_eq_mul]
    rw [show (1 - s) * ((θ : ℂ) * Complex.I) = Complex.I * (θ : ℂ) + -s * (Complex.I * (θ : ℂ))
      by ring, mul_comm (θ : ℂ) Complex.I, Complex.exp_add, Complex.exp_add]; ring
  rw [hlo, hhi, harc]; ring

private lemma gamma_integrand_integrableOn {θ : ℝ} (hcos : Real.cos θ < 0) (s : ℂ) (a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ gammaKernel s (ray u θ)) (Set.Ioi a) := by
  refine ((integrableOn_exp_superexp_Ioi hcos (1 - s).re a).const_mul
    (Real.exp (-(1 - s).im * θ))).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_gammaKernel, ← Real.exp_add]; exact le_of_eq (congrArg Real.exp (by ring))

private lemma gamma_rect_deform {θ₁ θ₂ : ℝ} (hθ₁₂ : θ₁ ≤ θ₂)
    (hcos : ∀ θ ∈ Set.Icc θ₁ θ₂, Real.cos θ ≤ max (Real.cos θ₁) (Real.cos θ₂))
    (hneg : max (Real.cos θ₁) (Real.cos θ₂) < 0) (s : ℂ) :
    (∫ u in Set.Ioi (0 : ℝ), gammaKernel s (ray u θ₁)) -
      (∫ u in Set.Ioi (0 : ℝ), gammaKernel s (ray u θ₂)) -
      Complex.I * ∫ θ in θ₁..θ₂, gammaKernel s ((θ : ℂ) * Complex.I) = 0 := by
  set c := max (Real.cos θ₁) (Real.cos θ₂)
  set S : ℝ → ℂ := fun U ↦ (∫ u in (0 : ℝ)..U, gammaKernel s (ray u θ₁)) -
    (∫ u in (0 : ℝ)..U, gammaKernel s (ray u θ₂)) +
    Complex.I * (∫ θ in θ₁..θ₂, gammaKernel s (ray U θ)) -
    Complex.I * (∫ θ in θ₁..θ₂, gammaKernel s ((θ : ℂ) * Complex.I))
  have hrect : ∀ U : ℝ, S U = 0 := fun U ↦ by
    simpa [S, ray, smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (gammaKernel s) (⟨0, θ₁⟩ : ℂ) (⟨U, θ₂⟩ : ℂ)
      (by fun_prop : Differentiable ℂ (gammaKernel s)).differentiableOn
  have h1 := intervalIntegral_tendsto_integral_Ioi 0
    (gamma_integrand_integrableOn (lt_of_le_of_lt (le_max_left _ _) hneg) s 0) tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi 0
    (gamma_integrand_integrableOn (lt_of_le_of_lt (le_max_right _ _) hneg) s 0) tendsto_id
  have hright : Tendsto (fun U : ℝ ↦ ∫ θ in θ₁..θ₂, gammaKernel s (ray U θ)) atTop (𝓝 0) := by
    set K : ℝ := Real.exp (|(1 - s).im| * max |θ₁| |θ₂|) * (θ₂ - θ₁)
    have hbound : ∀ U : ℝ, ‖∫ θ in θ₁..θ₂, gammaKernel s (ray U θ)‖ ≤
        K * Real.exp (c * Real.exp U + (1 - s).re * U) := fun U ↦ by
      calc ‖∫ θ in θ₁..θ₂, gammaKernel s (ray U θ)‖
          ≤ (Real.exp (|(1 - s).im| * max |θ₁| |θ₂|) *
              Real.exp (c * Real.exp U + (1 - s).re * U)) * |θ₂ - θ₁| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
            rw [Set.uIoc_of_le hθ₁₂] at hθ; have hθ' := Set.Ioc_subset_Icc_self hθ
            rw [norm_gammaKernel, ← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hcθ := mul_le_mul_of_nonneg_right (hcos θ hθ') (Real.exp_nonneg U)
            have hθabs : |θ| ≤ max |θ₁| |θ₂| := abs_le.mpr
              ⟨by linarith [neg_abs_le θ₁, le_max_left |θ₁| |θ₂|, hθ'.1],
               by linarith [le_abs_self θ₂, le_max_right |θ₁| |θ₂|, hθ'.2]⟩
            have him : -(1 - s).im * θ ≤ |(1 - s).im| * max |θ₁| |θ₂| := (le_abs_self _).trans
              (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hθabs (abs_nonneg _))
            linarith
        _ = K * Real.exp (c * Real.exp U + (1 - s).re * U) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hθ₁₂)]; ring
    have hlim : Tendsto (fun U : ℝ ↦ c * Real.exp U + (1 - s).re * U) atTop atBot :=
      tendsto_atBot.mpr fun M ↦ by
        filter_upwards [Filter.eventually_ge_atTop
          (max (max 0 (4 * max 0 ((1 - s).re + 1) / (-c))) (-M))] with U hU
        linarith [superexp_le_neg hneg (1 - s).re U ((le_max_left _ _).trans hU),
          (le_max_right _ _).trans hU]
    exact squeeze_zero_norm hbound (by simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul K)
  have hcomb : Tendsto S atTop (𝓝 ((∫ u in Set.Ioi (0 : ℝ), gammaKernel s (ray u θ₁)) -
      (∫ u in Set.Ioi (0 : ℝ), gammaKernel s (ray u θ₂)) + Complex.I * 0 -
      Complex.I * ∫ θ in θ₁..θ₂, gammaKernel s ((θ : ℂ) * Complex.I))) :=
    (((h1.sub h2).add (hright.const_mul Complex.I)).sub tendsto_const_nhds)
  simpa using tendsto_nhds_unique hcomb (tendsto_const_nhds.congr fun U ↦ (hrect U).symm)

/-- **Log-polar Hankel representation of `(Complex.Gamma s)⁻¹`**: for any angle
`φ ∈ (π / 2, π)` and any `s : ℂ`, `(Complex.Gamma s)⁻¹` is given by the log-polar Hankel
contour integral with rays `u ± φ * I` (`u > 0`) and vertical segment `θ * I` (`θ ∈ [-φ, φ]`). -/
theorem inv_Gamma_eq_hankel_logPolar {φ : ℝ} (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi)
    (s : ℂ) :
    (Complex.Gamma s)⁻¹ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ u in Set.Ioi (0 : ℝ),
            Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
              (1 - s) * ((u : ℂ) + (φ : ℂ) * Complex.I))) -
         (∫ u in Set.Ioi (0 : ℝ),
            Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
              (1 - s) * ((u : ℂ) - (φ : ℂ) * Complex.I))) +
         Complex.I * ∫ θ in -φ..φ,
           Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) +
             (1 - s) * ((θ : ℂ) * Complex.I))) := by
  have hcosφ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hhi := gamma_rect_deform hφ₂.le (fun θ hθ ↦
    (Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], hφ₂.le⟩
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hθ.1).trans (le_max_left _ _))
    (by rw [Real.cos_pi]; exact max_lt hcosφ (by norm_num)) s
  have hlo := gamma_rect_deform (neg_le_neg hφ₂.le) (fun θ hθ ↦ by
    have hle := Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], hφ₂.le⟩
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩ (by linarith [hθ.2] : φ ≤ -θ)
    rw [Real.cos_neg] at hle; rw [Real.cos_neg φ]; exact hle.trans (le_max_right _ _))
    (by rw [Real.cos_neg, Real.cos_neg, Real.cos_pi]; exact max_lt (by norm_num) hcosφ) s
  have hcont : Continuous (fun θ : ℝ ↦ gammaKernel s ((θ : ℂ) * Complex.I)) := by fun_prop
  have hadj₁ := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) (-φ))
    (hcont.intervalIntegrable (μ := volume) (-φ) φ)
  have hadj₂ := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) φ)
    (hcont.intervalIntegrable (μ := volume) φ Real.pi)
  simp only [ray_neg_eq] at hlo; rw [inv_Gamma_hankel_pi s]; congr 1
  linear_combination -hhi - hlo - Complex.I * hadj₁ - Complex.I * hadj₂

private lemma integral_Ioi_sub_integral_Ioi {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntegrableOn f (Set.Ioi (min a b))) :
    (∫ u in Set.Ioi a, f u) - (∫ u in Set.Ioi b, f u) = ∫ u in a..b, f u := by
  have hstep : ∀ {c d : ℝ}, c ≤ d → IntegrableOn f (Set.Ioi c) →
      (∫ u in Set.Ioi c, f u) - (∫ u in Set.Ioi d, f u) = ∫ u in c..d, f u := by
    intro c d hcd hfc
    rw [← Ioc_union_Ioi_eq_Ioi hcd, setIntegral_union
      (Set.disjoint_left.mpr fun (_ : ℝ) (h1 : _ ∈ Set.Ioc c d) h2 ↦ not_lt.mpr h1.2 h2)
      measurableSet_Ioi (hfc.mono_set Ioc_subset_Ioi_self) (hfc.mono_set (Ioi_subset_Ioi hcd)),
      intervalIntegral.integral_of_le hcd]; ring
  rcases le_total a b with hab | hba
  · exact hstep hab (by rwa [min_eq_left hab] at hf)
  · rw [intervalIntegral.integral_symm b a, ← hstep hba (by rwa [min_eq_right hba] at hf)]; ring

/-- **Horizontal shift invariance of log-polar Hankel contours**: if `G : ℂ → ℂ` is holomorphic
on the horizontal strip `{w | |w.im| < ψ}` and integrable along the rays `u ± φ * I` for
`u > min a b` (where `0 < φ < ψ`), then shifting the vertical segment from `a` to `b` leaves the
log-polar Hankel contour integral unchanged. -/
theorem hankel_logPolar_shift {G : ℂ → ℂ} {φ ψ a b : ℝ}
    (hφ_pos : 0 < φ) (hφψ : φ < ψ) (hG : DifferentiableOn ℂ G {w : ℂ | |w.im| < ψ})
    (h_hi : IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) + (φ : ℂ) * Complex.I)) (Set.Ioi (min a b)))
    (h_lo : IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) - (φ : ℂ) * Complex.I)) (Set.Ioi (min a b))) :
    ((∫ u in Set.Ioi a, G ((u : ℂ) + (φ : ℂ) * Complex.I)) -
      (∫ u in Set.Ioi a, G ((u : ℂ) - (φ : ℂ) * Complex.I)) +
      Complex.I * ∫ θ in -φ..φ, G ((a : ℂ) + (θ : ℂ) * Complex.I)) =
    ((∫ u in Set.Ioi b, G ((u : ℂ) + (φ : ℂ) * Complex.I)) -
      (∫ u in Set.Ioi b, G ((u : ℂ) - (φ : ℂ) * Complex.I)) +
      Complex.I * ∫ θ in -φ..φ, G ((b : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hsub : Set.uIcc a b ×ℂ Set.uIcc (-φ) φ ⊆ {w : ℂ | |w.im| < ψ} := fun _ hw ↦ by
    have hw2 := hw.2; rw [Set.uIcc_of_le (by linarith : -φ ≤ φ)] at hw2
    exact lt_of_le_of_lt (abs_le.mpr hw2) hφψ
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    G (⟨a, -φ⟩ : ℂ) (⟨b, φ⟩ : ℂ) (hG.mono hsub)
  have hsub' : ∀ u : ℝ, (u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I = (u : ℂ) - (φ : ℂ) * Complex.I :=
    fun u ↦ ray_neg_eq u φ
  simp only [smul_eq_mul, hsub'] at hrect
  linear_combination -hrect + integral_Ioi_sub_integral_Ioi h_hi -
    integral_Ioi_sub_integral_Ioi h_lo

private noncomputable abbrev lapKernel (F : ℂ → ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.exp w) * F (Complex.exp w) * Complex.exp w

private noncomputable abbrev cauchyKernel (F : ℂ → ℂ) (x : ℝ) (w : ℂ) : ℂ :=
  F (Complex.exp w) * Complex.exp w / ((x : ℂ) - Complex.exp w)

private lemma differentiableOn_comp_exp_strip {F : ℂ → ℂ} {ψ : ℝ} (hψ_le : ψ ≤ Real.pi)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ}) :
    DifferentiableOn ℂ (fun w : ℂ ↦ F (Complex.exp w)) {w : ℂ | |w.im| < ψ} := by
  refine hF_holo.comp Complex.differentiable_exp.differentiableOn fun w hw ↦ ?_
  have habs := abs_lt.mp (lt_of_lt_of_le (show |w.im| < ψ from hw) hψ_le)
  have harg : (Complex.exp w).arg = w.im := by
    conv_lhs => rw [← Complex.re_add_im w]; exact arg_exp_ray ⟨habs.1, habs.2.le⟩
  exact ⟨Complex.exp_ne_zero w, by rwa [harg]⟩

private lemma ray_decay_bound {F : ℂ → ℂ} {ψ R M δ : ℝ} (θ : ℝ)
    (hψ_le : ψ ≤ Real.pi) (hθ : |θ| < ψ)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hR : 0 < R) (hM : 0 ≤ M)
    (hF_decay : ∀ s : ℂ, s ≠ 0 → |s.arg| < ψ → R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-δ)) (u_min : ℝ) :
    Continuous (fun u : ℝ ↦ F (Complex.exp (ray u θ))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, u_min ≤ u →
      ‖F (Complex.exp (ray u θ))‖ ≤ C * Real.exp (-δ * u) := by
  have hFcont : Continuous (fun u : ℝ ↦ F (Complex.exp (ray u θ))) :=
    (differentiableOn_comp_exp_strip hψ_le hF_holo).continuousOn.comp_continuous (by fun_prop)
      (fun _ ↦ by simpa [ray] using hθ)
  refine ⟨hFcont, ?_⟩
  set U := max u_min (Real.log R)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hFcont.norm.mul (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (δ * u))).continuousOn.mono
      (subset_refl (Set.Icc u_min U)))
  refine ⟨max M (max B 0), le_trans hM (le_max_left _ _), fun u hu ↦ ?_⟩
  rcases le_or_gt u U with huU | hUu
  · have h1 := hB u ⟨hu, huU⟩; dsimp only [Pi.mul_apply] at h1
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at h1
    calc ‖F (Complex.exp (ray u θ))‖
        = (‖F (Complex.exp (ray u θ))‖ * Real.exp (δ * u)) * Real.exp (-δ * u) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ max M (max B 0) * Real.exp (-δ * u) := mul_le_mul_of_nonneg_right
          (h1.trans ((le_max_left B 0).trans (le_max_right M _))) (Real.exp_nonneg _)
  · have hRle : R ≤ ‖Complex.exp (ray u θ)‖ := by
      rw [norm_exp_ray]; exact (Real.exp_log hR).symm.trans_le
        (Real.exp_le_exp.mpr ((le_max_right u_min _).trans hUu.le))
    have habs := abs_lt.mp (lt_of_lt_of_le hθ hψ_le)
    have hdec := hF_decay _ (Complex.exp_ne_zero _) (by rwa [arg_exp_ray ⟨habs.1, habs.2.le⟩]) hRle
    rw [norm_exp_ray, ← Real.exp_mul, mul_comm u (-δ)] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))

private lemma norm_lapKernel_ray_le {F : ℂ → ℂ} {θ t t_min u C δ : ℝ}
    (hcos : Real.cos θ < 0) (ht : t_min ≤ t)
    (hF : ‖F (Complex.exp (ray u θ))‖ ≤ C * Real.exp (-δ * u)) :
    ‖lapKernel F t (ray u θ)‖ ≤
      C * Real.exp ((t_min * Real.cos θ) * Real.exp u + (1 - δ) * u) := by
  rw [lapKernel, norm_mul, norm_mul, Complex.norm_exp, re_ofReal_mul_exp, norm_exp_ray]
  have htc : t * (Real.exp u * Real.cos θ) ≤ (t_min * Real.cos θ) * Real.exp u := by
    linarith [mul_le_mul_of_nonpos_right ht
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg u) hcos.le)]
  calc Real.exp (t * (Real.exp u * Real.cos θ)) * ‖F (Complex.exp (ray u θ))‖ * Real.exp u
      ≤ Real.exp ((t_min * Real.cos θ) * Real.exp u) * (C * Real.exp (-δ * u)) * Real.exp u := by
        gcongr
    _ = C * Real.exp ((t_min * Real.cos θ) * Real.exp u + (1 - δ) * u) := by
        rw [mul_comm (Real.exp _) (C * _), mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

private lemma ray_integrableOn {F : ℂ → ℂ} {C δ θ t u_min : ℝ} (hcos : Real.cos θ < 0) (ht : 0 < t)
    (hFcont : Continuous (fun u : ℝ ↦ F (Complex.exp (ray u θ))))
    (hC : ∀ u : ℝ, u_min ≤ u → ‖F (Complex.exp (ray u θ))‖ ≤ C * Real.exp (-δ * u)) :
    IntegrableOn (fun u : ℝ ↦ lapKernel F t (ray u θ)) (Set.Ioi u_min) := by
  refine ((integrableOn_exp_superexp_Ioi (mul_neg_of_pos_of_neg ht hcos) (1 - δ) u_min).const_mul
    C).mono' (((Continuous.mul (by fun_prop) hFcont).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_lapKernel_ray_le hcos le_rfl (hC u hu.le)

private lemma ray_kernel_integrableOn {F : ℂ → ℂ} {C δ θ x : ℝ}
    (hcos : Real.cos θ < 0) (hδ : 0 < δ) (hx : 1 < x) (hC0 : 0 ≤ C)
    (hFcont : Continuous (fun u : ℝ ↦ F (Complex.exp (ray u θ))))
    (hC : ∀ u : ℝ, 0 ≤ u → ‖F (Complex.exp (ray u θ))‖ ≤ C * Real.exp (-δ * u)) :
    IntegrableOn (fun u : ℝ ↦ cauchyKernel F x (ray u θ)) (Set.Ioi 0) := by
  have hne : ∀ u : ℝ, (x : ℂ) - Complex.exp (ray u θ) ≠ 0 := fun u h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.sub_re, Complex.ofReal_re, re_exp_ray, Complex.zero_re] at hre
    nlinarith [Real.exp_pos u]
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul (C / (-Real.cos θ))).mono'
    ((hFcont.mul (by fun_prop)).div (by fun_prop) hne).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [cauchyKernel, norm_div, norm_mul, norm_exp_ray]
  have hden_ge : (-Real.cos θ) * Real.exp u ≤ ‖(x : ℂ) - Complex.exp (ray u θ)‖ :=
    (show (-Real.cos θ) * Real.exp u ≤ ((x : ℂ) - Complex.exp (ray u θ)).re by
      rw [Complex.sub_re, Complex.ofReal_re, re_exp_ray]; linarith).trans (Complex.re_le_norm _)
  calc ‖F (Complex.exp (ray u θ))‖ * Real.exp u / ‖(x : ℂ) - Complex.exp (ray u θ)‖
      ≤ (C * Real.exp (-δ * u)) * Real.exp u / ((-Real.cos θ) * Real.exp u) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hC u hu.le) (Real.exp_nonneg u))
          (mul_pos (neg_pos.mpr hcos) (Real.exp_pos u)) hden_ge
    _ = (C / (-Real.cos θ)) * Real.exp (-δ * u) := by
        field_simp [(Real.exp_pos u).ne', (neg_pos.mpr hcos).ne']

private lemma cauchy_hankel_logPolar_real {F : ℂ → ℂ} {ψ φ R M δ x : ℝ}
    (hψ_le : ψ ≤ Real.pi) (hφ_gt : Real.pi / 2 < φ) (hφ_lt : φ < ψ)
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hR : 0 < R) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hF_decay : ∀ s : ℂ, s ≠ 0 → |s.arg| < ψ → R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-δ))
    (hx : 1 < x) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ u in Set.Ioi (0 : ℝ), cauchyKernel F x (ray u φ)) -
       (∫ u in Set.Ioi (0 : ℝ), cauchyKernel F x ((u : ℂ) - (φ : ℂ) * Complex.I)) +
       Complex.I * ∫ θ in -φ..φ, cauchyKernel F x ((θ : ℂ) * Complex.I)) = F (x : ℂ) := by
  set s₀ : ℂ := (Real.log x : ℂ)
  set d : ℂ → ℂ := dslope (fun z ↦ (x : ℂ) - Complex.exp z) s₀
  set H : ℂ → ℂ := fun w ↦ (F (Complex.exp w) * Complex.exp w) / d w
  have hx0 : 0 < x := zero_lt_one.trans hx; have hlogx : 0 < Real.log x := Real.log_pos hx
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hcosφ : Real.cos φ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hφ_gt (by linarith [lt_of_lt_of_le hφ_lt hψ_le])
  have hexp_s₀ : Complex.exp s₀ = (x : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hx0]
  have hd_diff : ∀ w : ℂ, DifferentiableAt ℂ d w := fun w ↦
    ((((differentiable_const (x : ℂ)).sub Complex.differentiable_exp).differentiableOn.analyticAt
      Filter.univ_mem).dslope s₀).differentiableAt
  have hd_s₀ : d s₀ = -(x : ℂ) := by
    dsimp only [d]; rw [dslope_same,
      (show HasDerivAt (fun z : ℂ ↦ (x : ℂ) - Complex.exp z) (0 - Complex.exp s₀) s₀ from
        (hasDerivAt_const s₀ (x : ℂ)).sub (Complex.hasDerivAt_exp s₀)).deriv, zero_sub, hexp_s₀]
  have hd_ne : ∀ w : ℂ, |w.im| < Real.pi → d w ≠ 0 := fun w hw ↦ by
    by_cases hws : w = s₀
    · subst hws; rw [hd_s₀]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx0.ne')
    · dsimp only [d]; rw [dslope_of_ne _ hws, slope_def_field, hexp_s₀, sub_self, sub_zero]
      refine div_ne_zero (fun hzero ↦ hws ?_) (sub_ne_zero.mpr hws)
      have hexp_eq : Complex.exp w = (x : ℂ) := (sub_eq_zero.mp hzero).symm
      have hre : w.re = Real.log x := by
        have h := congrArg (fun z : ℂ ↦ ‖z‖) hexp_eq
        rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hx0.le] at h
        rw [← h, Real.log_exp]
      have him : w.im = 0 := by
        have h := congrArg Complex.arg hexp_eq; have habs := abs_lt.mp hw
        have harg_w : (Complex.exp w).arg = w.im := by
          conv_lhs => rw [← Complex.re_add_im w]; exact arg_exp_ray ⟨habs.1, habs.2.le⟩
        rwa [harg_w, Complex.arg_ofReal_of_nonneg hx0.le] at h
      exact Complex.ext (by simpa [s₀] using hre) (by simpa [s₀] using him)
  have hinv_H : ∀ w : ℂ, w ≠ s₀ → (w - s₀)⁻¹ • H w = cauchyKernel F x w := fun w hws ↦ by
    simp only [H, cauchyKernel, d, dslope_of_ne _ hws, slope_def_field, hexp_s₀, sub_self,
      sub_zero, smul_eq_mul]; field_simp [sub_ne_zero.mpr hws]
  set S : ℝ → ℂ := fun U ↦ (∫ u in (0 : ℝ)..U, cauchyKernel F x (ray u φ)) -
    (∫ u in (0 : ℝ)..U, cauchyKernel F x ((u : ℂ) - (φ : ℂ) * Complex.I)) +
    Complex.I * (∫ θ in -φ..φ, cauchyKernel F x ((θ : ℂ) * Complex.I)) -
    Complex.I * (∫ θ in -φ..φ, cauchyKernel F x (ray U θ))
  have hrect : ∀ U : ℝ, Real.log x < U → S U = (2 * (Real.pi : ℂ) * Complex.I) * F (x : ℂ) := by
    intro U hU
    have hcauchy := Complex.integral_boundary_rect_sub_inv_smul
      (a := 0) (b := U) (c := -φ) (d := φ) (s₀ := s₀) (by simpa [s₀] using hlogx)
      (by simpa [s₀] using hU) (by simpa [s₀] using neg_lt_zero.mpr hφ_pos)
      (by simpa [s₀] using hφ_pos) (F := H) fun w hw ↦ by
        have hw_im : |w.im| ≤ φ := abs_le.mpr hw.2
        have hstrip : {z : ℂ | |z.im| < ψ} ∈ 𝓝 w :=
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
            (lt_of_le_of_lt hw_im hφ_lt)
        exact (((differentiableOn_comp_exp_strip hψ_le hF_holo).differentiableAt hstrip).mul
          Complex.differentiableAt_exp).div (hd_diff w)
          (hd_ne w (lt_of_le_of_lt hw_im (lt_of_lt_of_le hφ_lt hψ_le)))
    have hH_s₀ : H s₀ = -F (x : ℂ) := by
      simp only [H, hexp_s₀, hd_s₀]; field_simp [Complex.ofReal_ne_zero.mpr hx0.ne']
    have hne_im : ∀ (u y : ℝ), y ≠ 0 → ray u y ≠ s₀ := fun _ _ hy h ↦
      hy (by simpa [ray, s₀] using congrArg Complex.im h)
    have hne_re : ∀ (u y : ℝ), u ≠ Real.log x → ray u y ≠ s₀ := fun _ _ hu h ↦
      hu (by simpa [ray, s₀] using congrArg Complex.re h)
    have hlo : ∀ u : ℝ, (ray u (-φ) - s₀)⁻¹ • H (ray u (-φ)) =
        cauchyKernel F x ((u : ℂ) - (φ : ℂ) * Complex.I) := fun u ↦ by
      rw [hinv_H _ (hne_im u (-φ) (neg_ne_zero.mpr hφ_pos.ne')), ray_neg_eq]
    have hhi : ∀ u : ℝ, (ray u φ - s₀)⁻¹ • H (ray u φ) = cauchyKernel F x (ray u φ) := fun u ↦
      hinv_H _ (hne_im u φ hφ_pos.ne')
    have hrt : ∀ θ : ℝ, (ray U θ - s₀)⁻¹ • H (ray U θ) = cauchyKernel F x (ray U θ) := fun θ ↦
      hinv_H _ (hne_re U θ hU.ne')
    have hlf : ∀ θ : ℝ, (ray 0 θ - s₀)⁻¹ • H (ray 0 θ) = cauchyKernel F x ((θ : ℂ) * Complex.I) :=
      fun θ ↦ by rw [hinv_H _ (hne_re 0 θ hlogx.ne)]; simp [ray]
    simp only [ray] at hlo hhi hrt hlf; simp only [hH_s₀, hlo, hhi, hrt, hlf,
      smul_eq_mul] at hcauchy
    dsimp only [S]; linear_combination -hcauchy
  obtain ⟨hFc1, _, hC1_nn, hC1⟩ := ray_decay_bound φ hψ_le
    (by simpa [abs_of_pos hφ_pos] using hφ_lt) hF_holo hR hM hF_decay 0
  obtain ⟨hFc2, _, hC2_nn, hC2⟩ := ray_decay_bound (-φ) hψ_le
    (by simpa [abs_neg, abs_of_pos hφ_pos] using hφ_lt) hF_holo hR hM hF_decay 0
  have h1 := intervalIntegral_tendsto_integral_Ioi 0
    (ray_kernel_integrableOn hcosφ hδ hx hC1_nn hFc1 hC1) tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi 0
    (by simpa only [ray_neg_eq] using
      ray_kernel_integrableOn (by rwa [Real.cos_neg]) hδ hx hC2_nn hFc2 hC2) tendsto_id
  have hright : Tendsto (fun U : ℝ ↦ ∫ θ in -φ..φ, cauchyKernel F x (ray U θ)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ U : ℝ in atTop,
        ‖∫ θ in -φ..φ, cauchyKernel F x (ray U θ)‖ ≤ (4 * φ * M) * Real.exp (-δ * U) := by
      filter_upwards [Filter.eventually_ge_atTop (max (Real.log R) (Real.log (2 * x)))] with U hU
      have hRU : R ≤ Real.exp U := (Real.exp_log hR).symm.trans_le
        (Real.exp_le_exp.mpr ((le_max_left _ _).trans hU))
      have h2xU : 2 * x ≤ Real.exp U := (Real.exp_log (by linarith)).symm.trans_le
        (Real.exp_le_exp.mpr ((le_max_right _ _).trans hU))
      calc ‖∫ θ in -φ..φ, cauchyKernel F x (ray U θ)‖
          ≤ ((2 * M) * Real.exp (-δ * U)) * |φ - (-φ)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
            rw [Set.uIoc_of_le (by linarith)] at hθ; have hθ' := Set.Ioc_subset_Icc_self hθ
            rw [cauchyKernel, norm_div, norm_mul, norm_exp_ray]
            have harg : |(Complex.exp (ray U θ)).arg| < ψ := by
              rw [arg_exp_ray ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩]
              exact lt_of_le_of_lt (abs_le.mpr hθ') hφ_lt
            have hFbd := hF_decay _ (Complex.exp_ne_zero _) harg (by rwa [norm_exp_ray])
            rw [norm_exp_ray, ← Real.exp_mul, mul_comm U (-δ)] at hFbd
            have hden : Real.exp U / 2 ≤ ‖(x : ℂ) - Complex.exp (ray U θ)‖ := by
              have htri := norm_sub_norm_le (Complex.exp (ray U θ)) (x : ℂ)
              rw [norm_sub_rev, norm_exp_ray, Complex.norm_real,
                Real.norm_of_nonneg hx0.le] at htri; linarith
            calc ‖F (Complex.exp (ray U θ))‖ * Real.exp U / ‖(x : ℂ) - Complex.exp (ray U θ)‖
                ≤ (M * Real.exp (-δ * U)) * Real.exp U / (Real.exp U / 2) := div_le_div₀
                  (by positivity) (mul_le_mul_of_nonneg_right hFbd (Real.exp_nonneg U))
                  (by positivity) hden
              _ = (2 * M) * Real.exp (-δ * U) := by field_simp [(Real.exp_pos U).ne']
        _ = (4 * φ * M) * Real.exp (-δ * U) := by
            rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    exact squeeze_zero_norm' hbound (by
      have h0 := (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id)).const_mul
        (4 * φ * M)
      simpa using h0)
  have hcomb : Tendsto S atTop (𝓝 ((∫ u in Set.Ioi (0 : ℝ), cauchyKernel F x (ray u φ)) -
      (∫ u in Set.Ioi (0 : ℝ), cauchyKernel F x ((u : ℂ) - (φ : ℂ) * Complex.I)) +
      Complex.I * (∫ θ in -φ..φ, cauchyKernel F x ((θ : ℂ) * Complex.I)) - Complex.I * 0)) :=
    (((h1.sub h2).add tendsto_const_nhds).sub (hright.const_mul Complex.I))
  have heq := tendsto_nhds_unique hcomb (tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_gt_atTop (Real.log x)] with U hU; exact (hrect U hU).symm))
  simp only [mul_zero, sub_zero] at heq
  rw [heq, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])]

private lemma integral_lap_kernel_Ioi {F : ℂ → ℂ} {x : ℝ} {w : ℂ}
    (hre : (Complex.exp w).re < x) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (t : ℂ)) * lapKernel F t w) =
      cauchyKernel F x w := by
  simp_rw [show ∀ t : ℝ, Complex.exp (-(x : ℂ) * (t : ℂ)) * lapKernel F t w =
    Complex.exp ((Complex.exp w - (x : ℂ)) * (t : ℂ)) * (F (Complex.exp w) * Complex.exp w) from
    fun _ ↦ by simp only [lapKernel]; rw [sub_mul, Complex.exp_sub, div_eq_mul_inv,
      ← Complex.exp_neg]; ring_nf]
  rw [integral_mul_const, integral_exp_mul_complex_Ioi (by simp [hre])]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : (x : ℂ) - Complex.exp w ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hne' : Complex.exp w - (x : ℂ) ≠ 0 := fun h ↦ hne (by linear_combination -h)
  rw [cauchyKernel]; field_simp [hne, hne']; ring

private lemma continuousOn_ray_integral {F : ℂ → ℂ} {C δ θ : ℝ} (hcos : Real.cos θ < 0)
    (hFcont : Continuous (fun u : ℝ ↦ F (Complex.exp (ray u θ))))
    (hC : ∀ u : ℝ, 0 ≤ u → ‖F (Complex.exp (ray u θ))‖ ≤ C * Real.exp (-δ * u)) :
    ContinuousOn (fun t : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), lapKernel F t (ray u θ)) (Set.Ioi 0) :=
  fun t₀ ht₀ ↦ (MeasureTheory.continuousOn_of_dominated (s := Set.Icc (t₀ / 2) (2 * t₀))
    (bound := fun u : ℝ ↦ C * Real.exp ((t₀ / 2 * Real.cos θ) * Real.exp u + (1 - δ) * u))
    (fun _ _ ↦ ((Continuous.mul (by fun_prop) hFcont).mul (by fun_prop)).aestronglyMeasurable)
    (fun _ ht ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                   exact norm_lapKernel_ray_le hcos ht.1 (hC u hu.le))
    ((integrableOn_exp_superexp_Ioi (mul_neg_of_pos_of_neg (by linarith [Set.mem_Ioi.mp ht₀])
      hcos) (1 - δ) 0).const_mul C)
    (Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).continuousOn)
    |>.continuousAt (Icc_mem_nhds (by linarith [Set.mem_Ioi.mp ht₀])
      (by linarith [Set.mem_Ioi.mp ht₀]))).continuousWithinAt

private lemma laplace_ray_fubini {F : ℂ → ℂ} {C δ θ x : ℝ}
    (hcos : Real.cos θ < 0) (hδ : 0 < δ) (hx : 1 < x)
    (hFcont : Continuous (fun u : ℝ ↦ F (Complex.exp (ray u θ))))
    (hC : ∀ u : ℝ, 0 ≤ u → ‖F (Complex.exp (ray u θ))‖ ≤ C * Real.exp (-δ * u)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(x : ℂ) * (t : ℂ)) *
      ∫ u in Set.Ioi (0 : ℝ), lapKernel F t (ray u θ)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (t : ℂ)) *
      ∫ u in Set.Ioi (0 : ℝ), lapKernel F t (ray u θ)) =
    ∫ u in Set.Ioi (0 : ℝ), cauchyKernel F x (ray u θ) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  set Φ : ℝ → ℝ → ℂ := fun u t ↦ Complex.exp (-(x : ℂ) * (t : ℂ)) * lapKernel F t (ray u θ)
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(x : ℂ) * (p.2 : ℂ))).mul
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp ((p.2 : ℂ) * Complex.exp (ray p.1 θ))).mul
        (hFcont.comp continuous_fst)).mul (by fun_prop))
  have hΦ_norm : ∀ u t : ℝ, ‖Φ u t‖ = Real.exp ((Real.exp u * Real.cos θ - x) * t) *
      (‖F (Complex.exp (ray u θ))‖ * Real.exp u) := fun u t ↦ by
    dsimp only [Φ, lapKernel]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      re_ofReal_mul_exp, norm_exp_ray, show (-(x : ℂ) * (t : ℂ)).re = -x * t by simp,
      ← mul_assoc, ← mul_assoc, ← Real.exp_add, mul_assoc (Real.exp _)]; congr 1; ring_nf
  have hprod : Integrable (Function.uncurry Φ) (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff hΦ_cont.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact ((integrableOn_exp_mul_Ioi (by nlinarith [Real.exp_pos u]) 0).mul_const _).mono'
        ((hΦ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ le_of_eq (hΦ_norm u t))
    · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul
        (C / (-Real.cos θ))).mono' hΦ_cont.norm.aestronglyMeasurable.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hneg : Real.exp u * Real.cos θ - x < 0 := by nlinarith [Real.exp_pos u]
      change ‖∫ t : ℝ, ‖Φ u t‖ ∂μ‖ ≤ _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp_rw [hΦ_norm u]; rw [integral_mul_const, integral_exp_mul_Ioi hneg 0]
      simp only [mul_zero, Real.exp_zero, neg_div, one_div, ← inv_neg, neg_sub]
      calc (x - Real.exp u * Real.cos θ)⁻¹ * (‖F (Complex.exp (ray u θ))‖ * Real.exp u)
          ≤ ((-Real.cos θ) * Real.exp u)⁻¹ * ((C * Real.exp (-δ * u)) * Real.exp u) := by
            have : 0 < (-Real.cos θ) * Real.exp u := mul_pos (neg_pos.mpr hcos) (Real.exp_pos u)
            gcongr
            · linarith
            · exact hC u hu.le
        _ = (C / (-Real.cos θ)) * Real.exp (-δ * u) := by
            field_simp [(Real.exp_pos u).ne', (neg_pos.mpr hcos).ne']
  have hprod_swap : Integrable (Function.uncurry (fun t u ↦ Φ u t)) (μ.prod μ) := hprod.swap
  have hcongr_t : ∀ t : ℝ, Complex.exp (-(x : ℂ) * (t : ℂ)) *
      ∫ u : ℝ, lapKernel F t (ray u θ) ∂μ = ∫ u : ℝ, Φ u t ∂μ :=
    fun _ ↦ (integral_const_mul _ _).symm
  refine ⟨hprod_swap.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦
    (hcongr_t t).symm), ?_⟩
  simp_rw [hcongr_t]; rw [MeasureTheory.integral_integral_swap hprod_swap]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
    integral_lap_kernel_Ioi (by rw [re_exp_ray]; nlinarith [Real.exp_pos u])

private lemma laplace_arc_fubini {F : ℂ → ℂ} {φ x : ℝ} (hφ_pos : 0 < φ) (hx : 1 < x)
    (hFarc : ContinuousOn (fun θ : ℝ ↦
      F (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I))
      (Set.Icc (-φ) φ)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(x : ℂ) * (t : ℂ)) *
      ∫ θ in -φ..φ, lapKernel F t ((θ : ℂ) * Complex.I)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (t : ℂ)) *
      ∫ θ in -φ..φ, lapKernel F t ((θ : ℂ) * Complex.I)) =
    ∫ θ in -φ..φ, cauchyKernel F x ((θ : ℂ) * Complex.I) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hFarc
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  set ν : Measure ℝ := volume.restrict (Set.Ioc (-φ) φ)
  set Φ : ℝ → ℝ → ℂ := fun θ t ↦
    Complex.exp (-(x : ℂ) * (t : ℂ)) * lapKernel F t ((θ : ℂ) * Complex.I)
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (ν.prod μ) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        (Complex.exp (-(x : ℂ) * (p.2 : ℂ)) *
          Complex.exp ((p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I))) *
          (F (Complex.exp ((p.1 : ℂ) * Complex.I)) * Complex.exp ((p.1 : ℂ) * Complex.I)))
        (Set.Ioc (-φ) φ ×ˢ Set.Ioi 0) :=
      ((by fun_prop : Continuous _).continuousOn).mul
        ((hFarc.mono Set.Ioc_subset_Icc_self).comp continuousOn_fst (fun _ hp ↦ hp.1))
    exact (hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Function.uncurry, Φ, lapKernel]; ring)
  have hprod : Integrable (Function.uncurry Φ) (ν.prod μ) := by
    refine ((integrable_const (μ := ν) B).mul_prod
      (integrableOn_exp_mul_Ioi (a := 1 - x) (by linarith) 0)).mono' hΦ_meas ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)]
    refine Filter.Eventually.of_forall fun p hp ↦ ?_
    dsimp only [Function.uncurry, Φ, lapKernel]
    rw [mul_assoc (Complex.exp ((p.2 : ℂ) * _)), norm_mul, norm_mul, Complex.norm_exp,
      Complex.norm_exp, show (-(x : ℂ) * (p.2 : ℂ)).re = -x * p.2 by simp,
      re_ofReal_mul_exp_I, ← mul_assoc, ← Real.exp_add]
    have hcos_le : -x * p.2 + p.2 * Real.cos p.1 ≤ (1 - x) * p.2 := by
      nlinarith [Real.cos_le_one p.1, Set.mem_Ioi.mp hp.2]
    exact (mul_le_mul (Real.exp_le_exp.mpr hcos_le) (hB p.1 (Set.Ioc_subset_Icc_self hp.1))
      (norm_nonneg _) (Real.exp_nonneg _)).trans (le_of_eq (mul_comm _ _))
  have hprod_swap : Integrable (Function.uncurry (fun t θ ↦ Φ θ t)) (μ.prod ν) := hprod.swap
  have hcongr_t : ∀ t : ℝ, Complex.exp (-(x : ℂ) * (t : ℂ)) *
      ∫ θ in -φ..φ, lapKernel F t ((θ : ℂ) * Complex.I) = ∫ θ : ℝ, Φ θ t ∂ν := fun _ ↦ by
    rw [intervalIntegral.integral_of_le (by linarith : -φ ≤ φ), ← integral_const_mul]
  refine ⟨hprod_swap.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦
    (hcongr_t t).symm), ?_⟩
  simp_rw [hcongr_t]
  rw [MeasureTheory.integral_integral_swap hprod_swap,
    intervalIntegral.integral_of_le (by linarith : -φ ≤ φ)]
  exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ integral_lap_kernel_Ioi (by
    have h0 := re_exp_ray 0 θ
    simp only [ray, Complex.ofReal_zero, zero_add, Real.exp_zero, one_mul] at h0
    linarith [Real.cos_le_one θ])

/-! ### Sectorial Laplace Inversion Along Log-Polar Hankel Contours -/

/-- **Sectorial Laplace inversion on a log-polar Hankel contour**: if `f : ℝ → ℂ` is continuous
on `(0, ∞)` with `e^{-a t} f(t)` integrable on `(0, ∞)`, and its Laplace transform extends to a
holomorphic function `F` on the open sector `{s ≠ 0 | |arg s| < ψ}` (`ψ ≤ π`) with algebraic decay
`‖F s‖ ≤ M * ‖s‖ ^ (-δ)` (`δ > 0`) for large `‖s‖`, then for every angle `φ ∈ (π / 2, ψ)`, every
`t > 0`, and every horizontal offset `u₀ : ℝ`, `f t` equals the log-polar Hankel contour integral
of `e^{t s} F(s) ds`. -/
theorem eq_hankel_logPolar_of_laplace_sector
    {f : ℝ → ℂ} {F : ℂ → ℂ} {a ψ φ : ℝ}
    (ha : 0 < a) (hψ_le : ψ ≤ Real.pi)
    (hφ_gt : Real.pi / 2 < φ) (hφ_lt : φ < ψ)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ) * f t) (Set.Ioi 0))
    (hF_holo : DifferentiableOn ℂ F {s : ℂ | s ≠ 0 ∧ |s.arg| < ψ})
    (hF_lap : ∀ s : ℂ, a < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t)
    (hF_decay : ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℂ, s ≠ 0 → |s.arg| < ψ → R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-δ))
    {t : ℝ} (ht : 0 < t) (u₀ : ℝ) :
    f t =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ u in Set.Ioi u₀,
            Complex.exp ((t : ℂ) * Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) *
              F (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) *
              Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) -
         (∫ u in Set.Ioi u₀,
            Complex.exp ((t : ℂ) * Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I)) *
              F (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I)) *
              Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I)) +
         Complex.I * ∫ θ in -φ..φ,
           Complex.exp ((t : ℂ) * Complex.exp ((u₀ : ℂ) + (θ : ℂ) * Complex.I)) *
             F (Complex.exp ((u₀ : ℂ) + (θ : ℂ) * Complex.I)) *
             Complex.exp ((u₀ : ℂ) + (θ : ℂ) * Complex.I)) := by
  obtain ⟨R, hR, M, hM, δ, hδ, hdecay⟩ := hF_decay
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hcosφ : Real.cos φ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hφ_gt (by linarith [lt_of_lt_of_le hφ_lt hψ_le])
  obtain ⟨hFc1, C₁, _, hC1_min⟩ := ray_decay_bound φ hψ_le
    (by simpa [abs_of_pos hφ_pos] using hφ_lt) hF_holo hR hM hdecay (min 0 u₀)
  obtain ⟨hFc2, C₂, _, hC2_min⟩ := ray_decay_bound (-φ) hψ_le
    (by simpa [abs_neg, abs_of_pos hφ_pos] using hφ_lt) hF_holo hR hM hdecay (min 0 u₀)
  have hC1 : ∀ u : ℝ, 0 ≤ u → ‖F (Complex.exp (ray u φ))‖ ≤ C₁ * Real.exp (-δ * u) :=
    fun u hu ↦ hC1_min u ((min_le_left 0 u₀).trans hu)
  have hC2 : ∀ u : ℝ, 0 ≤ u → ‖F (Complex.exp (ray u (-φ)))‖ ≤ C₂ * Real.exp (-δ * u) :=
    fun u hu ↦ hC2_min u ((min_le_left 0 u₀).trans hu)
  have hFarc : ContinuousOn (fun θ : ℝ ↦
      F (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc (-φ) φ) :=
    ((differentiableOn_comp_exp_strip hψ_le hF_holo).continuousOn.comp (by fun_prop)
      (fun _ hθ ↦ by simpa using lt_of_le_of_lt (abs_le.mpr hθ) hφ_lt)).mul (by fun_prop)
  set I₁ : ℝ → ℂ := fun τ ↦ ∫ u in Set.Ioi (0 : ℝ), lapKernel F τ (ray u φ)
  set I₂ : ℝ → ℂ := fun τ ↦ ∫ u in Set.Ioi (0 : ℝ), lapKernel F τ ((u : ℂ) - (φ : ℂ) * Complex.I)
  set I₃ : ℝ → ℂ := fun τ ↦ ∫ θ in -φ..φ, lapKernel F τ ((θ : ℂ) * Complex.I)
  set g : ℝ → ℂ := fun τ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (I₁ τ - I₂ τ + Complex.I * I₃ τ)
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    have hc1 : ContinuousOn I₁ (Set.Ioi 0) := continuousOn_ray_integral hcosφ hFc1 hC1
    have hc2 : ContinuousOn I₂ (Set.Ioi 0) := by
      simpa only [I₂, ray_neg_eq] using
        continuousOn_ray_integral (by rwa [Real.cos_neg]) hFc2 hC2
    have hc3 : ContinuousOn I₃ (Set.Ioi 0) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hFarc
      rw [show I₃ = fun τ : ℝ ↦ ∫ θ in Set.Ioc (-φ) φ, lapKernel F τ ((θ : ℂ) * Complex.I) from
        funext fun _ ↦ intervalIntegral.integral_of_le (by linarith)]
      intro τ₀ _
      have hdom : ContinuousOn (fun τ : ℝ ↦ ∫ θ in Set.Ioc (-φ) φ,
          lapKernel F τ ((θ : ℂ) * Complex.I)) (Set.Icc (τ₀ - 1) (τ₀ + 1)) := by
        refine MeasureTheory.continuousOn_of_dominated
          (bound := fun _ : ℝ ↦ Real.exp (|τ₀| + 1) * B)
          (fun τ _ ↦ (((((by fun_prop : Continuous fun θ : ℝ ↦
            Complex.exp ((τ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).continuousOn).mul
            hFarc).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).congr
            (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply, lapKernel]; ring))
          (fun τ hτ ↦ by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
            rw [lapKernel, mul_assoc, norm_mul, Complex.norm_exp, re_ofReal_mul_exp_I]
            have h1 : τ * Real.cos θ ≤ |τ| * |Real.cos θ| := by rw [← abs_mul]; exact le_abs_self _
            have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg τ)
            have h3 : |τ| ≤ |τ₀| + 1 := abs_le.mpr
              ⟨by linarith [hτ.1, neg_abs_le τ₀], by linarith [hτ.2, le_abs_self τ₀]⟩
            exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hB θ (Set.Ioc_subset_Icc_self hθ))
              (norm_nonneg _) (Real.exp_nonneg _))
          (integrable_const _)
          (Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).continuousOn)
      exact (hdom.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
    exact continuousOn_const.mul ((hc1.sub hc2).add (continuousOn_const.mul hc3))
  have hg_lap : ∀ x : ℝ, 1 < x →
      IntegrableOn (fun τ : ℝ ↦ (Real.exp (-x * τ) : ℂ) * g τ) (Set.Ioi 0) ∧
      (∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-x * τ) : ℂ) * g τ) = F (x : ℂ) := fun x hx ↦ by
    obtain ⟨hi1, heq1⟩ := laplace_ray_fubini hcosφ hδ hx hFc1 hC1
    obtain ⟨hi2, heq2⟩ := laplace_ray_fubini (by rwa [Real.cos_neg]) hδ hx hFc2 hC2
    simp only [ray_neg_eq] at hi2 heq2
    obtain ⟨hi3, heq3⟩ := laplace_arc_fubini hφ_pos hx hFarc
    have hi12 : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(x : ℂ) * (τ : ℂ)) * I₁ τ -
        Complex.exp (-(x : ℂ) * (τ : ℂ)) * I₂ τ) (Set.Ioi 0) := hi1.sub hi2
    have hi3' : IntegrableOn (fun τ : ℝ ↦
        Complex.I * (Complex.exp (-(x : ℂ) * (τ : ℂ)) * I₃ τ)) (Set.Ioi 0) := hi3.const_mul _
    have hfun : ∀ τ : ℝ, (Real.exp (-x * τ) : ℂ) * g τ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((Complex.exp (-(x : ℂ) * (τ : ℂ)) * I₁ τ - Complex.exp (-(x : ℂ) * (τ : ℂ)) * I₂ τ) +
          Complex.I * (Complex.exp (-(x : ℂ) * (τ : ℂ)) * I₃ τ)) := fun τ ↦ by
      rw [Complex.ofReal_exp]; simp only [g, Complex.ofReal_mul, Complex.ofReal_neg]; ring
    refine ⟨((hi12.add hi3').const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr
      (Filter.Eventually.of_forall fun τ ↦ by dsimp only [Pi.add_apply]; exact (hfun τ).symm), ?_⟩
    simp_rw [hfun]
    rw [integral_const_mul, integral_add hi12 hi3', integral_sub hi1 hi2, integral_const_mul,
      heq1, heq2, heq3]
    exact cauchy_hankel_logPolar_real hψ_le hφ_gt hφ_lt hF_holo hR hM hδ hdecay hx
  set b : ℝ := max a 1 + 1
  have hab : a < b := by linarith [le_max_left a 1]
  have h1b : 1 < b := by linarith [le_max_right a 1]
  have hf_int_s : ∀ s : ℝ, b ≤ s →
      IntegrableOn (fun τ : ℝ ↦ (Real.exp (-s * τ) : ℂ) * f τ) (Set.Ioi 0) := fun s hs ↦ by
    have hle : a ≤ s := (lt_of_lt_of_le hab hs).le
    simp_rw [show ∀ τ : ℝ, (Real.exp (-s * τ) : ℂ) * f τ =
      (Real.exp (-(s - a) * τ) : ℂ) * ((Real.exp (-a * τ) : ℂ) * f τ) from fun _ ↦ by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring_nf]
    refine hf_int.norm.mono' ((by fun_prop : Continuous fun τ : ℝ ↦
      (Real.exp (-(s - a) * τ) : ℂ)).aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hτ]))
  have hlap_eq : ∀ s : ℝ, b ≤ s →
      (∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-s * τ) : ℂ) * f τ) =
      ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-s * τ) : ℂ) * g τ := fun s hs ↦ by
    rw [(hg_lap s (lt_of_lt_of_le h1b hs)).2, hF_lap (s : ℂ) (by simpa using lt_of_lt_of_le hab hs)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [Complex.ofReal_exp]; push_cast; rfl
  have hfg_clm : ∀ L : ℂ →L[ℝ] ℝ, EqOn (fun τ ↦ L (f τ)) (fun τ ↦ L (g τ)) (Set.Ioi 0) := by
    intro L
    have hLmul : ∀ (s τ : ℝ) (z : ℂ), L ((Real.exp (-s * τ) : ℂ) * z) =
        Real.exp (-(s * τ)) * L z := fun _ _ _ ↦ by
      rw [← Complex.real_smul, map_smul, smul_eq_mul, neg_mul]
    refine _root_.eq_of_laplace_eq_of_continuousOn (L.continuous.comp_continuousOn hf_cont)
      (L.continuous.comp_continuousOn hg_cont)
      ((L.integrable_comp (hf_int_s b le_rfl)).congr
        (Filter.Eventually.of_forall fun τ ↦ hLmul b τ (f τ)))
      ((L.integrable_comp (hg_lap b h1b).1).congr
        (Filter.Eventually.of_forall fun τ ↦ hLmul b τ (g τ))) fun s hs ↦ ?_
    have h1 := L.integral_comp_comm (hf_int_s s hs)
    have h2 := L.integral_comp_comm (hg_lap s (lt_of_lt_of_le h1b hs)).1
    simp_rw [hLmul] at h1 h2; exact h1.trans ((congrArg L (hlap_eq s hs)).trans h2.symm)
  rw [Complex.ext (hfg_clm Complex.reCLM ht) (hfg_clm Complex.imCLM ht)]
  dsimp only [g, I₁, I₂, I₃]; congr 1
  have hG_shift : DifferentiableOn ℂ (lapKernel F t) {w : ℂ | |w.im| < ψ} := by
    have h1 : Differentiable ℂ (fun w : ℂ ↦ Complex.exp ((t : ℂ) * Complex.exp w)) := by fun_prop
    exact (h1.differentiableOn.mul (differentiableOn_comp_exp_strip hψ_le hF_holo)).mul
      Complex.differentiable_exp.differentiableOn
  simpa only [Complex.ofReal_zero, zero_add] using hankel_logPolar_shift (a := 0) (b := u₀) hφ_pos
    hφ_lt hG_shift (ray_integrableOn hcosφ ht hFc1 hC1_min) (by
      simpa only [ray_neg_eq] using ray_integrableOn (by rwa [Real.cos_neg]) ht hFc2 hC2_min)

end LaplaceTransform

end
