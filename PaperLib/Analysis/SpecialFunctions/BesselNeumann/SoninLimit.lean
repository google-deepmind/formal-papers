module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Large-Argument Sonin–Pólya Energy Limit for Integer-Order Bessel Functions

This module proves the exact large-argument Sonin–Pólya energy limit for integer-order Bessel
functions of the first kind `Real.besselJ (n : ℝ)`:

$$(\sqrt{x}\,J_n(x))^2 + \bigl((\sqrt{\,\cdot\,}\,J_n)'(x)\bigr)^2 \longrightarrow \frac{2}{\pi}
\qquad (x \to \infty),$$

together with the weighted Sonin ratio form dividing the derivative term by
$1 - (n^2 - 1/4) / x^2$.

For `n = 0`, monotonicity of $E_0(x) = (1 + 1/(4x^2)) u_0(x)^2 + u_0'(x)^2$ guarantees the
existence of a nonnegative limit $L_0 = \lim_{x \to \infty} (u_0(x)^2 + u_0'(x)^2)$. Combining the
Laplace transform $\int_0^\infty e^{-sx} J_0(ax)\,dx = (s^2 + a^2)^{-1/2}$ with the averaging
identity $J_0(x)^2 = \frac{2}{\pi} \int_0^{\pi/2} J_0(2 x \sin t)\,dt$ yields
$\int_0^\infty e^{-sx} J_0(x)^2\,dx = \frac{2}{\pi} \int_0^{\pi/2} (s^2 + 4\sin^2 t)^{-1/2}\,dt$.
Comparing the $\log(s^{-1})$ asymptotics as $s \to 0^+$ identifies $L_0 / 2 = 1 / \pi$, so
$L_0 = 2 / \pi$. Induction on `n` transfers the limit to all $n \in \mathbb{N}$ via the
contiguous Bessel recurrences.

## Main declarations

* `Real.tendsto_sonin_besselJ_natCast_atTop`: exact limit `2 / π` of
  `(√x * J_n(x))^2 + ((√· * J_n)'(x))^2` as `x → ∞`.
* `Real.tendsto_soninRatio_besselJ_natCast_atTop`: exact limit `2 / π` of the weighted Sonin
  energy `(√x * J_n(x))^2 + ((√· * J_n)'(x))^2 / (1 - (n^2 - 1/4) / x^2)` as `x → ∞`.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Liouville derivatives and Laplace–Bessel identities -/

private lemma hasDerivAt_sqrt_mul_besselJ_nat (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ √y * besselJ (n : ℝ) y)
      (1 / (2 * √x) * besselJ (n : ℝ) x + √x * deriv (besselJ (n : ℝ)) x) x :=
  (hasDerivAt_sqrt hx.ne').fun_mul
    (analyticAt_besselJ_natCast n x).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_sqrt_mul_besselJ_nat (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y)
      (-(1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2) * (√x * besselJ (n : ℝ) x)) x := by
  have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * x * √x))) x := by
    refine ((((hasDerivAt_sqrt hx.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  refine ((hd_inv.fun_mul (analyticAt_besselJ_natCast n x).differentiableAt.hasDerivAt).fun_add
    ((hasDerivAt_sqrt hx.ne').fun_mul
      (analyticAt_besselJ_natCast n x).deriv.differentiableAt.hasDerivAt)).congr_deriv ?_
  have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) x; rw [Int.cast_natCast] at ho
  field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; linear_combination 8 * x * ho

private lemma integral_Ioi_exp_neg_mul_cos {s : ℝ} (hs : 0 < s) (b : ℝ) :
    ∫ x in Ioi (0 : ℝ), exp (-s * x) * cos (b * x) = s / (s ^ 2 + b ^ 2) := by
  have hden : 0 < s ^ 2 + b ^ 2 := by positivity
  let F : ℝ → ℝ := fun x ↦ -(exp (-s * x) * (s * cos (b * x) - b * sin (b * x))) / (s ^ 2 + b ^ 2)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (exp (-s * x) * cos (b * x)) x := fun x _ ↦ by
    have he : HasDerivAt (fun y ↦ exp (-s * y)) (-s * exp (-s * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-s)).exp
    have hc : HasDerivAt (fun y ↦ s * cos (b * y)) (-(s * b * sin (b * x))) x := by
      refine ((((hasDerivAt_id' x).const_mul b).cos).const_mul s).congr_deriv ?_; ring
    have hsi : HasDerivAt (fun y ↦ b * sin (b * y)) (b ^ 2 * cos (b * x)) x := by
      refine ((((hasDerivAt_id' x).const_mul b).sin).const_mul b).congr_deriv ?_; ring
    refine (((he.fun_mul (hc.fun_sub hsi)).neg).div_const (s ^ 2 + b ^ 2)).congr_deriv ?_
    field_simp [hden.ne']; ring
  have hint : IntegrableOn (fun x : ℝ ↦ exp (-s * x) * cos (b * x)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
      ((by fun_prop : Continuous fun x : ℝ ↦ exp (-s * x) * cos (b * x)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have htend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x ↦ exp (-s * x) * (s + |b|) / (s ^ 2 + b ^ 2))
      (fun x ↦ ?_) ?_
    · dsimp only [F]
      rw [norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hden]
      gcongr
      calc |s * cos (b * x) - b * sin (b * x)|
          ≤ |s * cos (b * x)| + |b * sin (b * x)| := abs_sub _ _
        _ = s * |cos (b * x)| + |b| * |sin (b * x)| := by
            rw [abs_mul, abs_mul, abs_of_pos hs]
        _ ≤ s * 1 + |b| * 1 := by
            gcongr
            · exact abs_cos_le_one _
            · exact abs_sin_le_one _
        _ = s + |b| := by ring
    · have hexp0 : Tendsto (fun x : ℝ ↦ exp (-s * x)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
      simpa using (hexp0.mul_const (s + |b|)).div_const (s ^ 2 + b ^ 2)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, mul_zero, exp_zero, one_mul, cos_zero, mul_one, sin_zero, sub_zero, zero_sub,
    neg_div, neg_neg] at hval
  exact hval

private lemma integral_div_sq_add_mul_sin_sq {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∫ θ in (0 : ℝ)..(π / 2), s / (s ^ 2 + a ^ 2 * sin θ ^ 2) = π / (2 * √(s ^ 2 + a ^ 2)) := by
  set r : ℝ := √(s ^ 2 + a ^ 2)
  have hr_pos : 0 < r := sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = s ^ 2 + a ^ 2 := sq_sqrt (by positivity)
  let f : ℝ → ℝ := fun θ ↦ s / (s ^ 2 + a ^ 2 * sin θ ^ 2)
  have hf_cont : Continuous f := by
    refine Continuous.div continuous_const (by fun_prop) fun θ ↦ ?_
    have : 0 < s ^ 2 + a ^ 2 * sin θ ^ 2 := by positivity
    exact this.ne'
  let F : ℝ → ℝ := fun θ ↦ r⁻¹ * arctan (r / s * tan θ)
  have hFTC : ∀ b ∈ Ico (0 : ℝ) (π / 2), ∫ θ in (0 : ℝ)..b, f θ = F b := fun b hb ↦ by
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) b, HasDerivAt F (f θ) θ := fun θ hθ ↦ by
      rw [uIcc_of_le hb.1] at hθ
      have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2.trans_lt hb.2⟩
      have htan : HasDerivAt (fun t ↦ r / s * tan t) (r / s * (1 / cos θ ^ 2)) θ :=
        (hasDerivAt_tan hcos.ne').const_mul (r / s)
      have hatan := (hasDerivAt_arctan (r / s * tan θ)).comp θ htan
      refine (hatan.const_mul r⁻¹).congr_deriv ?_
      dsimp only [f]
      rw [tan_eq_sin_div_cos]
      have hden1 : 1 + (r / s * (sin θ / cos θ)) ^ 2 =
          (s ^ 2 + a ^ 2 * sin θ ^ 2) / (s ^ 2 * cos θ ^ 2) := by
        have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
        field_simp [hs.ne', hcos.ne']
        linear_combination sin θ ^ 2 * hr_sq + s ^ 2 * hsc
      rw [hden1]
      have hpos_den : s ^ 2 + a ^ 2 * sin θ ^ 2 ≠ 0 := by positivity
      field_simp [hr_pos.ne', hs.ne', hcos.ne', hpos_den]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 b)
    simpa [F, tan_zero, arctan_zero] using h
  have hlhs : Tendsto (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, f θ) (𝓝[<] (π / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(π / 2), f θ)) := by
    have hcont : Continuous (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, f θ) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto F (𝓝[<] (π / 2)) (𝓝 (π / (2 * r))) := by
    have hcos_pos : ∀ᶠ b in 𝓝[<] (π / 2), 0 < cos b := by
      filter_upwards [Ioo_mem_nhdsLT (half_pos pi_pos)] with b hb
      exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hb.1], hb.2⟩
    have hcos0 : Tendsto cos (𝓝[<] (π / 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_cos.tendsto (π / 2)).mono_left nhdsWithin_le_nhds |>.trans
          (by rw [cos_pi_div_two]), hcos_pos⟩
    have hsin1 : Tendsto sin (𝓝[<] (π / 2)) (𝓝 1) := by
      simpa [sin_pi_div_two] using (continuous_sin.tendsto (π / 2)).mono_left nhdsWithin_le_nhds
    have htan_top : Tendsto tan (𝓝[<] (π / 2)) atTop := by
      have hteq : tan = fun x ↦ sin x * (cos x)⁻¹ := funext fun x ↦ by
        rw [tan_eq_sin_div_cos, div_eq_mul_inv]
      rw [hteq]
      exact hsin1.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos0)
    have hmul_top : Tendsto (fun b ↦ r / s * tan b) (𝓝[<] (π / 2)) atTop :=
      htan_top.const_mul_atTop (div_pos hr_pos hs)
    have hatan : Tendsto (fun b ↦ arctan (r / s * tan b)) (𝓝[<] (π / 2)) (𝓝 (π / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp hmul_top
    convert hatan.const_mul r⁻¹ using 1
    field_simp [hr_pos.ne']
  have hev : (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, f θ) =ᶠ[𝓝[<] (π / 2)] F := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos pi_pos)] with b hb
    exact hFTC b ⟨hb.1.le, hb.2⟩
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

private lemma integral_Ioi_exp_neg_mul_besselJ_zero {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 (a * x) = (√(s ^ 2 + a ^ 2))⁻¹ := by
  have hJ : ∀ x : ℝ, besselJ 0 (a * x) = π⁻¹ * ∫ θ in Ioc (0 : ℝ) π, cos (a * x * sin θ) :=
    fun x ↦ by
    have h := besselJ_int_eq_integral 0 (a * x)
    simp only [Int.cast_zero, zero_mul, sub_zero] at h
    rw [h, intervalIntegral.integral_of_le pi_pos.le]
  have hprod_int : Integrable (Function.uncurry fun x θ : ℝ ↦ exp (-s * x) * cos (a * x * sin θ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) π))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ exp (-s * p.1) * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) π))) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    refine hdom.mono'
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        exp (-s * p.1) * cos (a * p.1 * sin p.2)).aestronglyMeasurable) ?_
    filter_upwards with p
    dsimp only [Function.uncurry]
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_one]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  have hlhs : ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 (a * x) =
      π⁻¹ * ∫ θ in (0 : ℝ)..π, s / (s ^ 2 + a ^ 2 * sin θ ^ 2) := by
    calc ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 (a * x)
        = ∫ x in Ioi (0 : ℝ), π⁻¹ * ∫ θ in Ioc (0 : ℝ) π, exp (-s * x) * cos (a * x * sin θ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [hJ x, ← mul_assoc, mul_comm (exp (-s * x)) π⁻¹, mul_assoc, integral_const_mul]
      _ = π⁻¹ * ∫ x in Ioi (0 : ℝ), ∫ θ in Ioc (0 : ℝ) π, exp (-s * x) * cos (a * x * sin θ) :=
          integral_const_mul _ _
      _ = π⁻¹ * ∫ θ in Ioc (0 : ℝ) π, ∫ x in Ioi (0 : ℝ), exp (-s * x) * cos (a * x * sin θ) := by
          rw [hswap]
      _ = π⁻¹ * ∫ θ in (0 : ℝ)..π, s / (s ^ 2 + a ^ 2 * sin θ ^ 2) := by
          rw [intervalIntegral.integral_of_le pi_pos.le]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          have hcos := integral_Ioi_exp_neg_mul_cos hs (a * sin θ)
          have heq : (fun x : ℝ ↦ exp (-s * x) * cos (a * x * sin θ)) =
              fun x : ℝ ↦ exp (-s * x) * cos (a * sin θ * x) := by ext x; ring_nf
          rw [heq, hcos, mul_pow]
  have hcont : Continuous fun θ : ℝ ↦ s / (s ^ 2 + a ^ 2 * sin θ ^ 2) :=
    Continuous.div continuous_const (by fun_prop) fun θ ↦
      (by positivity : 0 < s ^ 2 + a ^ 2 * sin θ ^ 2).ne'
  have hsym : ∫ θ in (π / 2)..π, s / (s ^ 2 + a ^ 2 * sin θ ^ 2) =
      ∫ θ in (0 : ℝ)..(π / 2), s / (s ^ 2 + a ^ 2 * sin θ ^ 2) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ s / (s ^ 2 + a ^ 2 * sin θ ^ 2)) π (a := (0 : ℝ)) (b := π / 2)
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ ↦ by rw [sin_pi_sub]
  rw [hlhs, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (π / 2)) (hcont.intervalIntegrable (π / 2) π), hsym, ← two_mul,
    integral_div_sq_add_mul_sin_sq hs a]
  field_simp [pi_ne_zero, (sqrt_pos.mpr (by positivity : 0 < s ^ 2 + a ^ 2)).ne']

private lemma integral_neg_pi_pi_cos_mul_sin (y : ℝ) :
    ∫ θ in (-π)..π, cos (y * sin θ) = 2 * π * besselJ 0 y := by
  have hJ := besselJ_int_eq_integral 0 y
  simp only [Int.cast_zero, zero_mul, sub_zero] at hJ
  have hcont : Continuous fun θ : ℝ ↦ cos (y * sin θ) := by fun_prop
  have hsym : ∫ θ in (-π)..(0 : ℝ), cos (y * sin θ) = ∫ θ in (0 : ℝ)..π, cos (y * sin θ) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
      (fun θ ↦ cos (y * sin θ))).symm
    rw [neg_zero] at h; rw [h]
    refine intervalIntegral.integral_congr fun θ _ ↦ by rw [sin_neg, mul_neg, cos_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-π) 0) (hcont.intervalIntegrable 0 π), hsym, ← two_mul, hJ]
  field_simp [pi_ne_zero]

private lemma integral_neg_pi_pi_cos_mul_cos_add (y c : ℝ) :
    ∫ φ in (-π)..π, cos (y * cos (φ + c)) = 2 * π * besselJ 0 y := by
  have hper : Function.Periodic (fun φ : ℝ ↦ cos (y * sin φ)) (2 * π) := fun φ ↦ by
    simp [sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (t := -π) (s := c + π / 2 - π)
  rw [show -π + 2 * π = π by ring] at hshift
  calc ∫ φ in (-π)..π, cos (y * cos (φ + c))
      = ∫ φ in (-π)..π, cos (y * sin (φ + (c + π / 2))) := by
        refine intervalIntegral.integral_congr fun φ _ ↦ by
          rw [show φ + (c + π / 2) = (φ + c) + π / 2 by ring, sin_add_pi_div_two]
    _ = ∫ φ in (-π + (c + π / 2))..(π + (c + π / 2)), cos (y * sin φ) :=
        intervalIntegral.integral_comp_add_right (fun φ ↦ cos (y * sin φ)) (c + π / 2)
    _ = ∫ φ in (-π)..π, cos (y * sin φ) := by
        rw [show -π + (c + π / 2) = c + π / 2 - π by ring,
          show π + (c + π / 2) = (c + π / 2 - π) + 2 * π by ring]
        exact hshift.symm
    _ = 2 * π * besselJ 0 y := integral_neg_pi_pi_cos_mul_sin y

private lemma besselJ_zero_sq_eq_integral (x : ℝ) :
    besselJ 0 x ^ 2 = (2 / π) * ∫ t in (0 : ℝ)..(π / 2), besselJ 0 (2 * x * sin t) := by
  have hcos_int := integral_neg_pi_pi_cos_mul_sin x
  have hsin_zero : ∫ θ in (-π)..π, sin (x * sin θ) = 0 := by
    have hcont : Continuous fun θ : ℝ ↦ sin (x * sin θ) := by fun_prop
    have hsym : ∫ θ in (-π)..(0 : ℝ), sin (x * sin θ) = -(∫ θ in (0 : ℝ)..π, sin (x * sin θ)) := by
      have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
        (fun θ ↦ sin (x * sin θ))).symm
      rw [neg_zero] at h; rw [h, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ by rw [sin_neg, mul_neg, sin_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-π) 0) (hcont.intervalIntegrable 0 π), hsym, neg_add_cancel]
  have hsq : (2 * π * besselJ 0 x) ^ 2 =
      ∫ φ in (-π)..π, ∫ θ in (-π)..π, cos (x * (sin θ - sin φ)) := by
    have h1 : (2 * π * besselJ 0 x) ^ 2 =
        (∫ φ in (-π)..π, cos (x * sin φ)) * (∫ θ in (-π)..π, cos (x * sin θ)) +
        (∫ φ in (-π)..π, sin (x * sin φ)) * (∫ θ in (-π)..π, sin (x * sin θ)) := by
      rw [hcos_int, hsin_zero]; ring
    rw [h1]
    have hm1 : (∫ φ in (-π)..π, cos (x * sin φ)) * (∫ θ in (-π)..π, cos (x * sin θ)) =
        ∫ φ in (-π)..π, ∫ θ in (-π)..π, cos (x * sin θ) * cos (x * sin φ) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [mul_comm, ← intervalIntegral.integral_mul_const]
    have hm2 : (∫ φ in (-π)..π, sin (x * sin φ)) * (∫ θ in (-π)..π, sin (x * sin θ)) =
        ∫ φ in (-π)..π, ∫ θ in (-π)..π, sin (x * sin θ) * sin (x * sin φ) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [mul_comm, ← intervalIntegral.integral_mul_const]
    have hc1 : Continuous fun φ : ℝ ↦ ∫ θ in (-π)..π, cos (x * sin θ) * cos (x * sin φ) := by
      simpa only [intervalIntegral.integral_mul_const] using
        ((by fun_prop : Continuous fun φ : ℝ ↦ cos (x * sin φ)).const_mul
          (∫ θ in (-π)..π, cos (x * sin θ)))
    have hc2 : Continuous fun φ : ℝ ↦ ∫ θ in (-π)..π, sin (x * sin θ) * sin (x * sin φ) := by
      simpa only [intervalIntegral.integral_mul_const] using
        ((by fun_prop : Continuous fun φ : ℝ ↦ sin (x * sin φ)).const_mul
          (∫ θ in (-π)..π, sin (x * sin θ)))
    rw [hm1, hm2, ← intervalIntegral.integral_add
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦
        cos (x * sin θ) * cos (x * sin φ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        sin (x * sin θ) * sin (x * sin φ)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_sub, cos_sub]
  have hshift_inner : ∀ φ : ℝ,
      ∫ θ in (-π)..π, cos (x * (sin θ - sin φ)) =
        ∫ α in (-π)..π, cos (2 * x * sin (α / 2) * cos (φ + α / 2)) := fun φ ↦ by
    have hper : Function.Periodic (fun θ : ℝ ↦ cos (x * (sin θ - sin φ))) (2 * π) := fun θ ↦ by
      simp [sin_add_two_pi]
    have hsh := hper.intervalIntegral_add_eq (t := -π) (s := φ - π)
    rw [show -π + 2 * π = π by ring] at hsh
    calc ∫ θ in (-π)..π, cos (x * (sin θ - sin φ))
        = ∫ θ in (φ - π)..(φ - π + 2 * π), cos (x * (sin θ - sin φ)) := hsh
      _ = ∫ α in (-π)..π, cos (x * (sin (α + φ) - sin φ)) := by
          rw [show φ - π = -π + φ by ring, show -π + φ + 2 * π = π + φ by ring]
          exact (intervalIntegral.integral_comp_add_right _ φ).symm
      _ = ∫ α in (-π)..π, cos (2 * x * sin (α / 2) * cos (φ + α / 2)) := by
          refine intervalIntegral.integral_congr fun α _ ↦ ?_
          congr 1
          have hsd : sin (α + φ) - sin φ = 2 * sin (α / 2) * cos (φ + α / 2) := by
            rw [sin_sub_sin, show (α + φ - φ) / 2 = α / 2 by ring,
              show (α + φ + φ) / 2 = φ + α / 2 by ring]
          rw [hsd]; ring
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hprod_int : Integrable (Function.uncurry fun φ α : ℝ ↦
      cos (2 * x * sin (α / 2) * cos (φ + α / 2)))
      ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) := by
    have hdom : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ))
        ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) |>.congr
        (Eventually.of_forall fun _ ↦ mul_one 1)
    refine hdom.mono'
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        cos (2 * x * sin (p.2 / 2) * cos (p.1 + p.2 / 2))).aestronglyMeasurable) ?_
    filter_upwards with p
    dsimp only [Function.uncurry]
    rw [norm_eq_abs]; exact abs_cos_le_one _
  have hswap : (∫ φ in (-π)..π, ∫ α in (-π)..π, cos (2 * x * sin (α / 2) * cos (φ + α / 2))) =
      ∫ α in (-π)..π, ∫ φ in (-π)..π, cos (2 * x * sin (α / 2) * cos (φ + α / 2)) := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    exact MeasureTheory.integral_integral_swap hprod_int
  have hstep : (2 * π * besselJ 0 x) ^ 2 =
      2 * π * ∫ α in (-π)..π, besselJ 0 (2 * x * sin (α / 2)) := by
    rw [hsq]
    calc ∫ φ in (-π)..π, ∫ θ in (-π)..π, cos (x * (sin θ - sin φ))
        = ∫ φ in (-π)..π, ∫ α in (-π)..π, cos (2 * x * sin (α / 2) * cos (φ + α / 2)) :=
          intervalIntegral.integral_congr fun φ _ ↦ hshift_inner φ
      _ = ∫ α in (-π)..π, ∫ φ in (-π)..π, cos (2 * x * sin (α / 2) * cos (φ + α / 2)) := hswap
      _ = ∫ α in (-π)..π, 2 * π * besselJ 0 (2 * x * sin (α / 2)) :=
          intervalIntegral.integral_congr fun α _ ↦ integral_neg_pi_pi_cos_mul_cos_add _ _
      _ = 2 * π * ∫ α in (-π)..π, besselJ 0 (2 * x * sin (α / 2)) :=
          intervalIntegral.integral_const_mul _ _
  have hsub : ∫ α in (-π)..π, besselJ 0 (2 * x * sin (α / 2)) =
      4 * ∫ t in (0 : ℝ)..(π / 2), besselJ 0 (2 * x * sin t) := by
    have hmul := intervalIntegral.mul_integral_comp_mul_left
      (f := fun t : ℝ ↦ besselJ 0 (2 * x * sin t)) (a := -π) (b := π) (c := (1 / 2 : ℝ))
    have hhalf : ∫ α in (-π)..π, besselJ 0 (2 * x * sin (α / 2)) =
        2 * ∫ t in (-(π / 2))..(π / 2), besselJ 0 (2 * x * sin t) := by
      have hcongr : ∫ α in (-π)..π, besselJ 0 (2 * x * sin (α / 2)) =
          ∫ α in (-π)..π, besselJ 0 (2 * x * sin (1 / 2 * α)) :=
        intervalIntegral.integral_congr fun α _ ↦ by ring_nf
      rw [hcongr]
      have h1 : (1 / 2 : ℝ) * (-π) = -(π / 2) := by ring
      have h2 : (1 / 2 : ℝ) * π = π / 2 := by ring
      rw [h1, h2] at hmul
      linarith
    have hcontJ0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
    have hcont : Continuous fun t : ℝ ↦ besselJ 0 (2 * x * sin t) :=
      hcontJ0.comp (by fun_prop)
    have heven : ∫ t in (-(π / 2))..(0 : ℝ), besselJ 0 (2 * x * sin t) =
        ∫ t in (0 : ℝ)..(π / 2), besselJ 0 (2 * x * sin t) := by
      have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π / 2)
        (fun t ↦ besselJ 0 (2 * x * sin t))).symm
      rw [neg_zero] at h; rw [h]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sin_neg, mul_neg]
      simpa using besselJ_int_neg 0 (2 * x * sin t)
    rw [hhalf, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-(π / 2)) 0) (hcont.intervalIntegrable 0 (π / 2)), heven]
    ring
  rw [hsub] at hstep
  have hpi : π ≠ 0 := pi_ne_zero
  nlinarith [show (2 * π) ^ 2 * besselJ 0 x ^ 2 = (2 * π * besselJ 0 x) ^ 2 by ring,
    show 2 * π * (4 * ∫ t in (0 : ℝ)..(π / 2), besselJ 0 (2 * x * sin t)) =
      (2 * π) ^ 2 * ((2 / π) * ∫ t in (0 : ℝ)..(π / 2), besselJ 0 (2 * x * sin t)) by
      field_simp [hpi]; ring,
    show (0 : ℝ) < (2 * π) ^ 2 by positivity]

private lemma integral_Ioi_exp_neg_mul_besselJ_zero_sq {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2 =
      (2 / π) * ∫ t in (0 : ℝ)..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ := by
  have hpi2 : (0 : ℝ) ≤ π / 2 := (half_pos pi_pos).le
  have hcontJ0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hprod_int : Integrable (Function.uncurry fun x t : ℝ ↦
      exp (-s * x) * besselJ 0 (2 * x * sin t))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (π / 2)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ exp (-s * p.1) * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (π / 2)))) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hcont_p : Continuous fun p : ℝ × ℝ ↦ exp (-s * p.1) * besselJ 0 (2 * p.1 * sin p.2) :=
      Continuous.mul (by fun_prop) (hcontJ0.comp (by fun_prop))
    refine hdom.mono' hcont_p.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Function.uncurry]
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_one]
    exact mul_le_of_le_one_right (exp_pos _).le (by simpa using abs_besselJ_int_le_one 0 _)
  calc ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2
      = ∫ x in Ioi (0 : ℝ), (2 / π) * ∫ t in Ioc (0 : ℝ) (π / 2),
          exp (-s * x) * besselJ 0 (2 * x * sin t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [besselJ_zero_sq_eq_integral x, intervalIntegral.integral_of_le hpi2, ← mul_assoc,
          mul_comm (exp (-s * x)) (2 / π), mul_assoc, integral_const_mul]
    _ = (2 / π) * ∫ x in Ioi (0 : ℝ), ∫ t in Ioc (0 : ℝ) (π / 2),
          exp (-s * x) * besselJ 0 (2 * x * sin t) := integral_const_mul _ _
    _ = (2 / π) * ∫ t in Ioc (0 : ℝ) (π / 2), ∫ x in Ioi (0 : ℝ),
          exp (-s * x) * besselJ 0 (2 * x * sin t) := by
        rw [MeasureTheory.integral_integral_swap hprod_int]
    _ = (2 / π) * ∫ t in (0 : ℝ)..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ := by
        rw [intervalIntegral.integral_of_le hpi2]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        have h := integral_Ioi_exp_neg_mul_besselJ_zero hs (2 * sin t)
        have heq : (fun x : ℝ ↦ exp (-s * x) * besselJ 0 (2 * x * sin t)) =
            fun x : ℝ ↦ exp (-s * x) * besselJ 0 (2 * sin t * x) := by ext x; ring_nf
        rw [heq, h]
        congr 2; ring

/-! ### Logarithmic asymptotics as `s → 0⁺` -/

private lemma integral_inv_sqrt_sq_add_mul_sq {s c δ : ℝ} (hs : 0 < s) (hc : 0 < c) (hδ : 0 ≤ δ) :
    ∫ t in (0 : ℝ)..δ, (√(s ^ 2 + c ^ 2 * t ^ 2))⁻¹ =
      c⁻¹ * (log s⁻¹ + log (c * δ + √(s ^ 2 + c ^ 2 * δ ^ 2))) := by
  let F : ℝ → ℝ := fun t ↦ c⁻¹ * log (c * t + √(s ^ 2 + c ^ 2 * t ^ 2))
  have hpos_arg : ∀ t ∈ Icc (0 : ℝ) δ, 0 < c * t + √(s ^ 2 + c ^ 2 * t ^ 2) := fun t ht ↦ by
    have h1 : 0 ≤ c * t := mul_nonneg hc.le ht.1
    have h2 : 0 < √(s ^ 2 + c ^ 2 * t ^ 2) := sqrt_pos.mpr (by positivity)
    linarith
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) δ, HasDerivAt F ((√(s ^ 2 + c ^ 2 * t ^ 2))⁻¹) t := fun t ht ↦ by
    rw [uIcc_of_le hδ] at ht
    have hsq_pos : 0 < s ^ 2 + c ^ 2 * t ^ 2 := by positivity
    have hrt_pos : 0 < √(s ^ 2 + c ^ 2 * t ^ 2) := sqrt_pos.mpr hsq_pos
    have hpoly : HasDerivAt (fun y : ℝ ↦ s ^ 2 + c ^ 2 * y ^ 2) (2 * c ^ 2 * t) t := by
      refine ((((hasDerivAt_pow 2 t).const_mul (c ^ 2)).const_add (s ^ 2))).congr_deriv ?_; ring
    have hsqrt : HasDerivAt (fun y : ℝ ↦ √(s ^ 2 + c ^ 2 * y ^ 2))
        (c ^ 2 * t / √(s ^ 2 + c ^ 2 * t ^ 2)) t := by
      refine ((hasDerivAt_sqrt hsq_pos.ne').comp t hpoly).congr_deriv ?_
      field_simp [hrt_pos.ne']
    have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have hlog := (hlin.fun_add hsqrt).log (hpos_arg t ht).ne'
    refine (hlog.const_mul c⁻¹).congr_deriv ?_
    have harg_ne : c * t + √(s ^ 2 + c ^ 2 * t ^ 2) ≠ 0 := (hpos_arg t ht).ne'
    field_simp [hc.ne', hrt_pos.ne', harg_ne]
    ring
  have hcont : Continuous fun t : ℝ ↦ (√(s ^ 2 + c ^ 2 * t ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t ↦ (sqrt_pos.mpr (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 δ)]
  dsimp only [F]
  rw [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add, sqrt_sq hs.le,
    ← mul_sub, ← log_div (hpos_arg δ ⟨hδ, le_rfl⟩).ne' hs.ne', div_eq_mul_inv,
    log_mul (hpos_arg δ ⟨hδ, le_rfl⟩).ne' (inv_ne_zero hs.ne'), add_comm]

private lemma tendsto_inv_log_mul_elliptic :
    Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
      ((2 / π) * ∫ t in (0 : ℝ)..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹))
      (𝓝[>] 0) (𝓝 (1 / π)) := by
  have hlog_top : Tendsto (fun s : ℝ ↦ log s⁻¹) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hinv_log0 : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (1 / 2) (ε * π / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set δ : ℝ := min (1 / 2) (√(6 * η))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sqrt_pos.mpr (by positivity))
  have hδ_lt : δ < π / 2 := (min_le_left _ _).trans_lt (by linarith [two_le_pi])
  have hsin_lower : ∀ t ∈ Icc (0 : ℝ) δ, (1 - η) * t ≤ sin t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · have hsq : t ^ 2 ≤ 6 * η := by
        have hle : t ≤ √(6 * η) := ht.2.trans (min_le_right _ _)
        calc t ^ 2 ≤ (√(6 * η)) ^ 2 := sq_le_sq' (by linarith [sqrt_nonneg (6 * η)]) hle
          _ = 6 * η := sq_sqrt (by positivity)
      have hsub := sin_gt_sub_cube ht_pos
      nlinarith
  have hsin_delta_pos : 0 < sin δ :=
    sin_pos_of_pos_of_lt_pi hδ_pos (hδ_lt.trans (by linarith [pi_pos]))
  set c₁ : ℝ := 2 * (1 - η)
  have hc₁_pos : 0 < c₁ := by linarith
  have hlog_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < log s⁻¹ :=
    hlog_top.eventually (eventually_gt_atTop 0)
  have hlow_lim : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
      (2 / π * (2⁻¹ * (log s⁻¹ + log (2 * δ + √(s ^ 2 + 2 ^ 2 * δ ^ 2))))))
      (𝓝[>] 0) (𝓝 (1 / π)) := by
    have hlog_c : Tendsto (fun s : ℝ ↦ log (2 * δ + √(s ^ 2 + 2 ^ 2 * δ ^ 2)))
        (𝓝[>] 0) (𝓝 (log (2 * δ + √(0 ^ 2 + 2 ^ 2 * δ ^ 2)))) :=
      ((ContinuousAt.log (by fun_prop) (by positivity)).tendsto).mono_left nhdsWithin_le_nhds
    have hrew : (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
        (2 / π * (2⁻¹ * (log s⁻¹ + log (2 * δ + √(s ^ 2 + 2 ^ 2 * δ ^ 2)))))) =ᶠ[𝓝[>] 0]
        fun s : ℝ ↦ 1 / π + (1 / π) * ((log s⁻¹)⁻¹ * log (2 * δ + √(s ^ 2 + 2 ^ 2 * δ ^ 2))) := by
      filter_upwards [hlog_pos] with s hs
      have hne : log s⁻¹ ≠ 0 := hs.ne'
      rw [mul_add, mul_add, mul_add]
      have h1 : (log s⁻¹)⁻¹ * (2 / π * (2⁻¹ * log s⁻¹)) = 1 / π := by
        rw [show (log s⁻¹)⁻¹ * (2 / π * (2⁻¹ * log s⁻¹)) =
          ((log s⁻¹)⁻¹ * log s⁻¹) * (2 / π * 2⁻¹) by ring, inv_mul_cancel₀ hne, one_mul]
        field_simp [pi_ne_zero]
      rw [h1]; ring
    rw [tendsto_congr' hrew]
    simpa using tendsto_const_nhds.add ((hinv_log0.mul hlog_c).const_mul (1 / π))
  have hup_lim : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
      (2 / π * (c₁⁻¹ * (log s⁻¹ + log (c₁ * δ + √(s ^ 2 + c₁ ^ 2 * δ ^ 2))) +
        (π / 2 - δ) / (2 * sin δ))))
      (𝓝[>] 0) (𝓝 (1 / (π * (1 - η)))) := by
    have hlog_c : Tendsto (fun s : ℝ ↦ log (c₁ * δ + √(s ^ 2 + c₁ ^ 2 * δ ^ 2)))
        (𝓝[>] 0) (𝓝 (log (c₁ * δ + √(0 ^ 2 + c₁ ^ 2 * δ ^ 2)))) :=
      ((ContinuousAt.log (by fun_prop) (by positivity)).tendsto).mono_left nhdsWithin_le_nhds
    have hrew : (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
        (2 / π * (c₁⁻¹ * (log s⁻¹ + log (c₁ * δ + √(s ^ 2 + c₁ ^ 2 * δ ^ 2))) +
          (π / 2 - δ) / (2 * sin δ)))) =ᶠ[𝓝[>] 0]
        fun s : ℝ ↦ 1 / (π * (1 - η)) +
          (1 / (π * (1 - η))) * ((log s⁻¹)⁻¹ * log (c₁ * δ + √(s ^ 2 + c₁ ^ 2 * δ ^ 2))) +
          (2 / π * ((π / 2 - δ) / (2 * sin δ))) * (log s⁻¹)⁻¹ := by
      filter_upwards [hlog_pos] with s hs
      have hne : log s⁻¹ ≠ 0 := hs.ne'
      have h1η : 1 - η ≠ 0 := by linarith
      dsimp only [c₁]
      have h1 : (log s⁻¹)⁻¹ * (2 / π * ((2 * (1 - η))⁻¹ * log s⁻¹)) = 1 / (π * (1 - η)) := by
        rw [show (log s⁻¹)⁻¹ * (2 / π * ((2 * (1 - η))⁻¹ * log s⁻¹)) =
          ((log s⁻¹)⁻¹ * log s⁻¹) * (2 / π * (2 * (1 - η))⁻¹) by ring,
          inv_mul_cancel₀ hne, one_mul]
        field_simp [pi_ne_zero, h1η]
      have h2 : 2 / π * (2 * (1 - η))⁻¹ = 1 / (π * (1 - η)) := by
        field_simp [pi_ne_zero, h1η]
      linear_combination h1 +
        ((log s⁻¹)⁻¹ * log (2 * (1 - η) * δ + √(s ^ 2 + (2 * (1 - η)) ^ 2 * δ ^ 2))) * h2
    rw [tendsto_congr' hrew]
    simpa using (tendsto_const_nhds.add ((hinv_log0.mul hlog_c).const_mul _)).add
      (hinv_log0.const_mul _)
  have hgap : 1 / (π * (1 - η)) - 1 / π < ε := by
    have h1η : 1 / 2 ≤ 1 - η := by linarith [min_le_left (1 / 2) (ε * π / 4)]
    have hη_le : η ≤ ε * π / 4 := min_le_right _ _
    have h1η_pos : 0 < 1 - η := by linarith
    have heq : 1 / (π * (1 - η)) - 1 / π = η / (π * (1 - η)) := by
      field_simp [pi_ne_zero, h1η_pos.ne']; ring
    rw [heq, div_lt_iff₀ (mul_pos pi_pos h1η_pos)]
    nlinarith [pi_pos]
  filter_upwards [self_mem_nhdsWithin, hlog_pos,
    hlow_lim.eventually (Ioi_mem_nhds (by linarith : 1 / π - ε < 1 / π)),
    hup_lim.eventually (Iio_mem_nhds (by linarith : 1 / (π * (1 - η)) < 1 / π + ε))]
    with s (hs : 0 < s) hs_log hlow_ev hup_ev
  have hcont : Continuous fun t : ℝ ↦ (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t ↦ (sqrt_pos.mpr (by positivity)).ne'
  have hsplit : ∫ t in (0 : ℝ)..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ =
      (∫ t in (0 : ℝ)..δ, (√(s ^ 2 + 4 * sin t ^ 2))⁻¹) +
      (∫ t in δ..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ (π / 2))).symm
  have htail_nn : 0 ≤ ∫ t in δ..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ :=
    intervalIntegral.integral_nonneg hδ_lt.le fun t _ ↦ inv_nonneg.mpr (sqrt_nonneg _)
  have htail_le : ∫ t in δ..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ ≤
      (π / 2 - δ) / (2 * sin δ) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (g := fun _ : ℝ ↦ (2 * sin δ)⁻¹) hδ_lt.le
      (hcont.intervalIntegrable δ (π / 2)) intervalIntegrable_const fun t ht ↦ by
      have hsin_ge : sin δ ≤ sin t :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht.2 ht.1
      have hsq_ge : (2 * sin δ) ^ 2 ≤ s ^ 2 + 4 * sin t ^ 2 := by nlinarith
      have hrt_ge : 2 * sin δ ≤ √(s ^ 2 + 4 * sin t ^ 2) := by
        rw [← sqrt_sq (by positivity : 0 ≤ 2 * sin δ)]
        exact sqrt_le_sqrt hsq_ge
      exact inv_anti₀ (by positivity) hrt_ge
    exact hmono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hmain_ge : ∫ t in (0 : ℝ)..δ, (√(s ^ 2 + 2 ^ 2 * t ^ 2))⁻¹ ≤
      ∫ t in (0 : ℝ)..δ, (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_on hδ_pos.le
      ((Continuous.inv₀ (by fun_prop)
        fun t ↦ (sqrt_pos.mpr (by positivity)).ne').intervalIntegrable _ _)
      (hcont.intervalIntegrable 0 δ) fun t ht ↦ ?_
    have hsin_le : sin t ≤ t := sin_le ht.1
    have hsin_nn : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1
      (ht.2.trans (hδ_lt.le.trans (by linarith [pi_pos])))
    have hsq : 4 * sin t ^ 2 ≤ 2 ^ 2 * t ^ 2 := by nlinarith
    exact inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt (by linarith))
  have hmain_le : ∫ t in (0 : ℝ)..δ, (√(s ^ 2 + 4 * sin t ^ 2))⁻¹ ≤
      ∫ t in (0 : ℝ)..δ, (√(s ^ 2 + c₁ ^ 2 * t ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_on hδ_pos.le (hcont.intervalIntegrable 0 δ)
      ((Continuous.inv₀ (by fun_prop)
        fun t ↦ (sqrt_pos.mpr (by positivity)).ne').intervalIntegrable _ _)
      fun t ht ↦ ?_
    have hlow := hsin_lower t ht
    have h1 : 0 ≤ (1 - η) * t := mul_nonneg (by linarith) ht.1
    have hsq : c₁ ^ 2 * t ^ 2 ≤ 4 * sin t ^ 2 := by dsimp only [c₁]; nlinarith
    exact inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt (by linarith))
  rw [integral_inv_sqrt_sq_add_mul_sq hs two_pos hδ_pos.le] at hmain_ge
  rw [integral_inv_sqrt_sq_add_mul_sq hs hc₁_pos hδ_pos.le] at hmain_le
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : (log s⁻¹)⁻¹ * (2 / π * (2⁻¹ * (log s⁻¹ + log (2 * δ + √(s ^ 2 + 2 ^ 2 * δ ^ 2))))) ≤
        (log s⁻¹)⁻¹ * (2 / π * ∫ t in (0 : ℝ)..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (inv_nonneg.mpr hs_log.le)
    linarith
  · have h2 : (log s⁻¹)⁻¹ * (2 / π * ∫ t in (0 : ℝ)..(π / 2), (√(s ^ 2 + 4 * sin t ^ 2))⁻¹) ≤
        (log s⁻¹)⁻¹ * (2 / π * (c₁⁻¹ * (log s⁻¹ + log (c₁ * δ + √(s ^ 2 + c₁ ^ 2 * δ ^ 2))) +
          (π / 2 - δ) / (2 * sin δ))) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (inv_nonneg.mpr hs_log.le)
    linarith

private lemma integrableOn_exp_neg_div_Ioi {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ exp (-s * x) / x) (Ioi a) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) a).const_mul a⁻¹).mono' ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) continuousOn_id
      fun x hx ↦ (ha.trans hx).ne').aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : a < x)
    rw [norm_eq_abs, abs_div, abs_of_pos (exp_pos _), abs_of_pos (ha.trans hx), div_eq_mul_inv,
      mul_comm a⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hx.le) (exp_pos _).le

private lemma tendsto_inv_log_mul_integral_exp_neg_div :
    Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ * ∫ x in Ioi (1 : ℝ), exp (-s * x) / x)
      (𝓝[>] 0) (𝓝 1) := by
  have hlog_top : Tendsto (fun s : ℝ ↦ log s⁻¹) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hinv_log0 : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hbound : ∀ s ∈ Ioo (0 : ℝ) 1,
      |(∫ x in Ioi (1 : ℝ), exp (-s * x) / x) - log s⁻¹| ≤ 2 := fun s hs ↦ by
    have hint1 : IntegrableOn (fun u : ℝ ↦ exp (-u) / u) (Ioi s) := by
      simpa only [neg_one_mul] using integrableOn_exp_neg_div_Ioi zero_lt_one hs.1
    have hint2 : IntegrableOn (fun u : ℝ ↦ exp (-u) / u) (Ioi (1 : ℝ)) := by
      simpa only [neg_one_mul] using integrableOn_exp_neg_div_Ioi zero_lt_one zero_lt_one
    have hsub : ∫ x in Ioi (1 : ℝ), exp (-s * x) / x = ∫ u in Ioi s, exp (-u) / u := by
      have h := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ exp (-u) / u) (1 : ℝ) hs.1
      rw [mul_one, smul_eq_mul] at h
      calc ∫ x in Ioi (1 : ℝ), exp (-s * x) / x
          = s * ∫ x in Ioi (1 : ℝ), exp (-(s * x)) / (s * x) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            rw [neg_mul]; field_simp [hs.1.ne']
        _ = ∫ u in Ioi s, exp (-u) / u := by
            have := congrArg (s * ·) h
            rw [← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul] at this
            exact this
    have hsplit : ∫ u in Ioi s, exp (-u) / u =
        (∫ u in Ioc s 1, exp (-u) / u) + ∫ u in Ioi (1 : ℝ), exp (-u) / u := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint1.mono_set Ioc_subset_Ioi_self) hint2, Ioc_union_Ioi_eq_Ioi hs.2.le]
    have hlog_eq : ∫ u in Ioc s 1, (u : ℝ)⁻¹ = log s⁻¹ := by
      rw [← intervalIntegral.integral_of_le hs.2.le,
        integral_inv_of_pos hs.1 zero_lt_one, one_div]
    have hpart1 : |(∫ u in Ioc s 1, exp (-u) / u) - log s⁻¹| ≤ 1 := by
      have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc s 1) :=
        (ContinuousOn.inv₀ continuousOn_id
          fun u (hu : u ∈ Icc s 1) ↦ (hs.1.trans_le hu.1).ne').integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      rw [← hlog_eq, ← integral_sub (hint1.mono_set Ioc_subset_Ioi_self) hinv_int,
        ← intervalIntegral.integral_of_le hs.2.le]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := s) (b := 1) (f := fun u : ℝ ↦ exp (-u) / u - u⁻¹) fun u hu ↦ by
        rw [uIoc_of_le hs.2.le] at hu
        have hu0 : 0 < u := hs.1.trans hu.1
        rw [norm_eq_abs, show exp (-u) / u - u⁻¹ = -((1 - exp (-u)) / u) by
          field_simp [hu0.ne']; ring, abs_neg, abs_of_nonneg
          (div_nonneg (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)]) hu0.le),
          div_le_one hu0]
        linarith [add_one_le_exp (-u)]
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)] at hle
      linarith [hs.1]
    have hpart2_nn : 0 ≤ ∫ u in Ioi (1 : ℝ), exp (-u) / u :=
      setIntegral_nonneg measurableSet_Ioi fun u (hu : 1 < u) ↦
        div_nonneg (exp_pos _).le (zero_lt_one.trans hu).le
    have hpart2_le : ∫ u in Ioi (1 : ℝ), exp (-u) / u ≤ 1 := by
      have hmono := setIntegral_mono_on hint2
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1) measurableSet_Ioi
        fun u (hu : 1 < u) ↦ by
        rw [neg_one_mul]
        exact div_le_self (exp_pos _).le (le_of_lt hu)
      have hexp_int : ∫ u in Ioi (1 : ℝ), exp (-1 * u) = exp (-1) := by
        rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1]; ring_nf
      calc ∫ u in Ioi (1 : ℝ), exp (-u) / u
          ≤ ∫ u in Ioi (1 : ℝ), exp (-1 * u) := hmono
        _ = exp (-1) := hexp_int
        _ ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    rw [hsub, hsplit]
    have h1 := abs_le.mp hpart1
    rw [abs_le]
    constructor <;> linarith
  have hdiff0 : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
      ((∫ x in Ioi (1 : ℝ), exp (-s * x) / x) - log s⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ 2 * (log s⁻¹)⁻¹) ?_
      (by simpa using hinv_log0.const_mul 2)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlog_top.eventually (eventually_gt_atTop 0)]
      with s hs hlog
    rw [norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hlog), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hbound s hs) (inv_nonneg.mpr hlog.le)
  have hev : (fun s : ℝ ↦ (log s⁻¹)⁻¹ * ∫ x in Ioi (1 : ℝ), exp (-s * x) / x) =ᶠ[𝓝[>] 0]
      fun s : ℝ ↦ 1 + (log s⁻¹)⁻¹ * ((∫ x in Ioi (1 : ℝ), exp (-s * x) / x) - log s⁻¹) := by
    filter_upwards [hlog_top.eventually (eventually_gt_atTop 0)] with s hlog
    rw [mul_sub, inv_mul_cancel₀ hlog.ne']; ring
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.add hdiff0

/-! ### Order-zero Sonin limit via monotonicity and Laplace comparison -/

private def besselU0 (y : ℝ) : ℝ := √y * besselJ 0 y

private def besselU0' (y : ℝ) : ℝ := 1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y

private lemma hasDerivAt_besselU0 {x : ℝ} (hx : 0 < x) : HasDerivAt besselU0 (besselU0' x) x := by
  have h := hasDerivAt_sqrt_mul_besselJ_nat 0 hx
  rw [Nat.cast_zero] at h
  exact h

private lemma hasDerivAt_besselU0' {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselU0' (-(1 + 1 / (4 * x ^ 2)) * besselU0 x) x := by
  have h := hasDerivAt_deriv_sqrt_mul_besselJ_nat 0 hx
  rw [Nat.cast_zero] at h
  refine h.congr_deriv ?_
  dsimp only [besselU0]; field_simp [hx.ne']; ring

private lemma sonin_besselJ_zero_exists_limit :
    ∃ L₀ : ℝ, ∃ C ≥ 0,
      (∀ x : ℝ, 1 ≤ x → besselU0 x ^ 2 ≤ C ∧ besselU0' x ^ 2 ≤ C) ∧
      Tendsto (fun x : ℝ ↦ besselU0 x ^ 2 + besselU0' x ^ 2) atTop (𝓝 L₀) := by
  let q : ℝ → ℝ := fun y ↦ 1 + 1 / (4 * y ^ 2)
  let E : ℝ → ℝ := fun y ↦ q y * besselU0 y ^ 2 + besselU0' y ^ 2
  have hE_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt E (-(1 / (2 * y ^ 3)) * besselU0 y ^ 2) y :=
    fun y (hy : 0 < y) ↦ by
      have hq : HasDerivAt q (-(1 / (2 * y ^ 3))) y := by
        have hp : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * y) y := by
          refine ((hasDerivAt_pow 2 y).const_mul 4).congr_deriv ?_; ring
        refine (((hp.inv (by positivity)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ one_div _)).const_add 1).congr_deriv ?_
        field_simp [hy.ne']; ring
      have hu := hasDerivAt_besselU0 hy
      have hu' := hasDerivAt_besselU0' hy
      refine ((hq.fun_mul (hu.pow 2)).fun_add (hu'.pow 2)).congr_deriv ?_
      dsimp only [q, Pi.pow_apply]; ring
  have hE_anti : AntitoneOn E (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun y hy ↦ (hE_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hE_deriv y (interior_subset hy)).hasDerivWithinAt)
      fun y hy ↦ by
        have hy0 : 0 < y := interior_subset hy
        have : 0 ≤ (1 / (2 * y ^ 3)) * besselU0 y ^ 2 := by positivity
        linarith
  have hE_bdd : BddBelow (E '' Ioi (0 : ℝ)) := ⟨0, by
    rintro _ ⟨y, _, rfl⟩; dsimp only [E, q]; positivity⟩
  set L₀ : ℝ := sInf (E '' Ioi (0 : ℝ))
  have hE_tend : Tendsto E atTop (𝓝 L₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne : (E '' Ioi (0 : ℝ)).Nonempty := ⟨E 1, 1, zero_lt_one, rfl⟩
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt hne (show L₀ < L₀ + ε by linarith)
    refine ⟨x₀, fun x hx ↦ ?_⟩
    have hle : E x ≤ E x₀ := hE_anti hx₀ (hx₀.trans_le hx) hx
    have hge : L₀ ≤ E x := csInf_le hE_bdd ⟨x, hx₀.trans_le hx, rfl⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hE_bound : ∀ x : ℝ, 1 ≤ x → besselU0 x ^ 2 ≤ E 1 ∧ besselU0' x ^ 2 ≤ E 1 := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hEx : E x ≤ E 1 := hE_anti zero_lt_one hx0 hx
    have hq1 : 1 ≤ q x := by dsimp only [q]; linarith [show (0 : ℝ) ≤ 1 / (4 * x ^ 2) by positivity]
    exact ⟨by nlinarith [sq_nonneg (besselU0 x), sq_nonneg (besselU0' x)],
      by nlinarith [sq_nonneg (besselU0 x), sq_nonneg (besselU0' x)]⟩
  have hS_tend : Tendsto (fun x : ℝ ↦ besselU0 x ^ 2 + besselU0' x ^ 2) atTop (𝓝 L₀) := by
    have hdiff : Tendsto (fun x : ℝ ↦ (1 / (4 * x ^ 2)) * besselU0 x ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ E 1 / (4 * x ^ 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * x ^ 2)),
          abs_of_nonneg (sq_nonneg _), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hE_bound x hx).1 (by positivity)
      · have h2 : Tendsto (fun x : ℝ ↦ 4 * x ^ 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h2).const_mul (E 1)
    have heq : (fun x : ℝ ↦ besselU0 x ^ 2 + besselU0' x ^ 2) =
        fun x ↦ E x - (1 / (4 * x ^ 2)) * besselU0 x ^ 2 := by
      ext x; dsimp only [E, q]; ring
    rw [heq]; simpa using hE_tend.sub hdiff
  exact ⟨L₀, E 1, (sq_nonneg _).trans (hE_bound 1 le_rfl).1, hE_bound, hS_tend⟩

private lemma sonin_besselJ_zero_ibp_bound {C : ℝ} (hC_nn : 0 ≤ C)
    (hE_bound : ∀ x : ℝ, 1 ≤ x → besselU0 x ^ 2 ≤ C ∧ besselU0' x ^ 2 ≤ C) {s : ℝ} (hs : 0 < s) :
    |∫ x in Ioi (1 : ℝ), exp (-s * x) * (besselU0' x ^ 2 - besselU0 x ^ 2) / x| ≤ 4 * C := by
  have hu_abs : ∀ {x : ℝ}, 1 ≤ x → |besselU0 x| ≤ √C ∧ |besselU0' x| ≤ √C := fun hx ↦
    ⟨abs_le.mpr (abs_le_of_sq_le_sq'
        ((hE_bound _ hx).1.trans_eq (sq_sqrt hC_nn).symm) (sqrt_nonneg C)),
     abs_le.mpr (abs_le_of_sq_le_sq'
        ((hE_bound _ hx).2.trans_eq (sq_sqrt hC_nn).symm) (sqrt_nonneg C))⟩
  have hu_cont : ContinuousOn besselU0 (Ioi (0 : ℝ)) := fun x hx ↦
    (hasDerivAt_besselU0 hx).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn besselU0' (Ioi (0 : ℝ)) := fun x hx ↦
    (hasDerivAt_besselU0' hx).continuousAt.continuousWithinAt
  have hsub10 : Ioi (1 : ℝ) ⊆ Ioi 0 := fun _ hx ↦ zero_lt_one.trans hx
  have hint_rpow2 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hval_rpow2 : ∫ x in Ioi (1 : ℝ), x ^ (-2 : ℝ) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  let g : ℝ → ℝ := fun x ↦ exp (-s * x) * besselU0 x * besselU0' x / x
  let f1 : ℝ → ℝ := fun x ↦ exp (-s * x) * (besselU0' x ^ 2 - besselU0 x ^ 2) / x
  let f2 : ℝ → ℝ := fun x ↦ exp (-s * x) * besselU0 x ^ 2 / (4 * x ^ 3)
  let f3 : ℝ → ℝ := fun x ↦ s * (exp (-s * x) * besselU0 x * besselU0' x / x)
  let f4 : ℝ → ℝ := fun x ↦ exp (-s * x) * besselU0 x * besselU0' x / x ^ 2
  have hgd : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt g (f1 x - f2 x - f3 x - f4 x) x :=
    fun x (hx : 1 < x) ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    have he : HasDerivAt (fun y ↦ exp (-s * y)) (-s * exp (-s * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-s)).exp
    refine (((he.fun_mul (hasDerivAt_besselU0 hx0)).fun_mul
      (hasDerivAt_besselU0' hx0)).fun_div (hasDerivAt_id' x) hx0.ne').congr_deriv ?_
    dsimp only [f1, f2, f3, f4]; field_simp [hx0.ne']; ring
  have hg_cont : ContinuousOn g (Ici (1 : ℝ)) :=
    (((by fun_prop : ContinuousOn (fun y : ℝ ↦ exp (-s * y)) (Ici 1)).mul
      (hu_cont.mono fun _ (hx : 1 ≤ _) ↦ zero_lt_one.trans_le hx)).mul
      (hu'_cont.mono fun _ (hx : 1 ≤ _) ↦ zero_lt_one.trans_le hx)).div
      continuousOn_id fun x (hx : 1 ≤ x) ↦ (zero_lt_one.trans_le hx).ne'
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * exp (-s * x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      dsimp only [g]
      rw [norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hx0]
      calc exp (-s * x) * |besselU0 x| * |besselU0' x| / x
          ≤ exp (-s * x) * √C * √C / 1 := by
            have := (hu_abs hx).1; have := (hu_abs hx).2; gcongr
        _ = C * exp (-s * x) := by rw [div_one, mul_assoc, mul_self_sqrt hC_nn, mul_comm]
    · have hexp0 : Tendsto (fun x : ℝ ↦ exp (-s * x)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
      simpa using hexp0.const_mul C
  have hf1_int : IntegrableOn f1 (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).const_mul C).mono' ?_ ?_
    · exact ((ContinuousOn.mul (by fun_prop)
        (((hu'_cont.mono hsub10).pow 2).sub ((hu_cont.mono hsub10).pow 2))).div
        continuousOn_id fun x (hx : 1 < x) ↦ (zero_lt_one.trans hx).ne').aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have h1 := (hE_bound x hx.le).1; have h2 := (hE_bound x hx.le).2
      dsimp only [f1]
      rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (zero_lt_one.trans hx)]
      have hab : |besselU0' x ^ 2 - besselU0 x ^ 2| ≤ C :=
        abs_le.mpr ⟨by linarith [sq_nonneg (besselU0' x)], by linarith [sq_nonneg (besselU0 x)]⟩
      calc exp (-s * x) * |besselU0' x ^ 2 - besselU0 x ^ 2| / x
          ≤ exp (-s * x) * C / 1 := by gcongr
        _ = C * exp (-s * x) := by rw [div_one, mul_comm]
  have hf2_le : ∀ x ∈ Ioi (1 : ℝ), ‖f2 x‖ ≤ C * x ^ (-2 : ℝ) := fun x (hx : 1 < x) ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only [f2]
    rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0 < 4 * x ^ 3), show x ^ (-2 : ℝ) = (x ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hx0.le, rpow_natCast]]
    have hexp1 : exp (-s * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have hx3 : x ^ 2 ≤ 4 * x ^ 3 := by nlinarith
    calc exp (-s * x) * besselU0 x ^ 2 / (4 * x ^ 3)
        ≤ 1 * C / x ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul hexp1 (hE_bound x hx.le).1 (sq_nonneg _) zero_le_one) (by positivity) hx3
      _ = C * (x ^ 2)⁻¹ := by rw [one_mul, div_eq_mul_inv]
  have hf2_int : IntegrableOn f2 (Ioi 1) :=
    (hint_rpow2.const_mul C).mono'
      (((ContinuousOn.mul (by fun_prop) ((hu_cont.mono hsub10).pow 2)).div
        (by fun_prop) fun x (hx : 1 < x) ↦
          (by have : 0 < x := zero_lt_one.trans hx; positivity :
            0 < 4 * x ^ 3).ne').aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi hf2_le)
  have hf3_le : ∀ x ∈ Ioi (1 : ℝ), ‖f3 x‖ ≤ (s * C) * exp (-s * x) := fun x (hx : 1 < x) ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only [f3]
    rw [norm_eq_abs, abs_mul, abs_of_pos hs, abs_div, abs_mul, abs_mul,
      abs_of_pos (exp_pos _), abs_of_pos hx0]
    calc s * (exp (-s * x) * |besselU0 x| * |besselU0' x| / x)
        ≤ s * (exp (-s * x) * √C * √C / 1) := by
          have := (hu_abs hx.le).1; have := (hu_abs hx.le).2; gcongr
      _ = (s * C) * exp (-s * x) := by rw [div_one, mul_assoc, mul_self_sqrt hC_nn]; ring
  have hf3_int : IntegrableOn f3 (Ioi 1) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).const_mul (s * C)).mono'
      ((ContinuousOn.mul continuousOn_const
        (((ContinuousOn.mul (by fun_prop) (hu_cont.mono hsub10)).mul
          (hu'_cont.mono hsub10)).div continuousOn_id
          fun x (hx : 1 < x) ↦ (zero_lt_one.trans hx).ne')).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi hf3_le)
  have hf4_le : ∀ x ∈ Ioi (1 : ℝ), ‖f4 x‖ ≤ C * x ^ (-2 : ℝ) := fun x (hx : 1 < x) ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only [f4]
    rw [norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (by positivity : 0 < x ^ 2), show x ^ (-2 : ℝ) = (x ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hx0.le, rpow_natCast]]
    have hexp1 : exp (-s * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    calc exp (-s * x) * |besselU0 x| * |besselU0' x| / x ^ 2
        ≤ 1 * √C * √C / x ^ 2 := by
          have := (hu_abs hx.le).1; have := (hu_abs hx.le).2; gcongr
      _ = C * (x ^ 2)⁻¹ := by rw [one_mul, mul_self_sqrt hC_nn, div_eq_mul_inv]
  have hf4_int : IntegrableOn f4 (Ioi 1) :=
    (hint_rpow2.const_mul C).mono'
      ((((ContinuousOn.mul (by fun_prop) (hu_cont.mono hsub10)).mul
        (hu'_cont.mono hsub10)).div (by fun_prop)
        fun x (hx : 1 < x) ↦
          (by have : 0 < x := zero_lt_one.trans hx; positivity :
            0 < x ^ 2).ne').aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi hf4_le)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hg_cont 1 self_mem_Ici) hgd
    (((hf1_int.sub hf2_int).sub hf3_int).sub hf4_int) hg_tend
  have hsplit_int : ∫ x in Ioi (1 : ℝ), (f1 x - f2 x - f3 x - f4 x) =
      (∫ x in Ioi (1 : ℝ), f1 x) - (∫ x in Ioi (1 : ℝ), f2 x) -
      (∫ x in Ioi (1 : ℝ), f3 x) - (∫ x in Ioi (1 : ℝ), f4 x) := by
    have h12 : IntegrableOn (fun x ↦ f1 x - f2 x) (Ioi 1) := hf1_int.sub hf2_int
    have h123 : IntegrableOn (fun x ↦ f1 x - f2 x - f3 x) (Ioi 1) := h12.sub hf3_int
    rw [integral_sub h123 hf4_int, integral_sub h12 hf3_int, integral_sub hf1_int hf2_int]
  rw [hsplit_int, zero_sub] at hftc
  have hI2 : |∫ x in Ioi (1 : ℝ), f2 x| ≤ C := by
    calc |∫ x in Ioi (1 : ℝ), f2 x|
        = ‖∫ x in Ioi (1 : ℝ), f2 x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ioi (1 : ℝ), ‖f2 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), C * x ^ (-2 : ℝ) :=
          setIntegral_mono_on hf2_int.norm (hint_rpow2.const_mul C) measurableSet_Ioi hf2_le
      _ = C := by rw [integral_const_mul, hval_rpow2, mul_one]
  have hI3 : |∫ x in Ioi (1 : ℝ), f3 x| ≤ C := by
    have hexp_val : ∫ x in Ioi (1 : ℝ), exp (-s * x) = exp (-s) / s := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 1]; field_simp [hs.ne']
    calc |∫ x in Ioi (1 : ℝ), f3 x|
        = ‖∫ x in Ioi (1 : ℝ), f3 x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ioi (1 : ℝ), ‖f3 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), (s * C) * exp (-s * x) :=
          setIntegral_mono_on hf3_int.norm
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).const_mul (s * C))
            measurableSet_Ioi hf3_le
      _ = C * exp (-s) := by rw [integral_const_mul, hexp_val]; field_simp [hs.ne']
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith)) hC_nn
      _ = C := mul_one C
  have hI4 : |∫ x in Ioi (1 : ℝ), f4 x| ≤ C := by
    calc |∫ x in Ioi (1 : ℝ), f4 x|
        = ‖∫ x in Ioi (1 : ℝ), f4 x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ioi (1 : ℝ), ‖f4 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), C * x ^ (-2 : ℝ) :=
          setIntegral_mono_on hf4_int.norm (hint_rpow2.const_mul C) measurableSet_Ioi hf4_le
      _ = C := by rw [integral_const_mul, hval_rpow2, mul_one]
  have hg1 : |g 1| ≤ C := by
    dsimp only [g]
    rw [div_one, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hexp1 : exp (-s * 1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    calc exp (-s * 1) * |besselU0 1| * |besselU0' 1|
        ≤ 1 * √C * √C := by
          have := (hu_abs le_rfl).1; have := (hu_abs le_rfl).2; gcongr
      _ = C := by rw [one_mul, mul_self_sqrt hC_nn]
  have hI1_eq : ∫ x in Ioi (1 : ℝ), f1 x =
      -g 1 + (∫ x in Ioi (1 : ℝ), f2 x) + (∫ x in Ioi (1 : ℝ), f3 x) +
        (∫ x in Ioi (1 : ℝ), f4 x) := by linarith
  change |∫ x in Ioi (1 : ℝ), f1 x| ≤ 4 * C
  rw [hI1_eq]
  have h1 := abs_le.mp hg1; have h2 := abs_le.mp hI2
  have h3 := abs_le.mp hI3; have h4 := abs_le.mp hI4
  rw [abs_le]; constructor <;> linarith

private lemma tendsto_sonin_besselJ_zero_atTop :
    Tendsto (fun x : ℝ ↦ (√x * besselJ 0 x) ^ 2 +
      (deriv (fun y : ℝ ↦ √y * besselJ 0 y) x) ^ 2) atTop (𝓝 (2 / π)) := by
  obtain ⟨L₀, C, hC_nn, hE_bound, hS_tend⟩ := sonin_besselJ_zero_exists_limit
  have hu_cont : ContinuousOn besselU0 (Ioi (0 : ℝ)) := fun x hx ↦
    (hasDerivAt_besselU0 hx).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn besselU0' (Ioi (0 : ℝ)) := fun x hx ↦
    (hasDerivAt_besselU0' hx).continuousAt.continuousWithinAt
  have hsub10 : Ioi (1 : ℝ) ⊆ Ioi 0 := fun _ hx ↦ zero_lt_one.trans hx
  have hcontJ0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hlhs_lim : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
      ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) (𝓝[>] 0) (𝓝 (L₀ / 2)) := by
    have hlog_top : Tendsto (fun s : ℝ ↦ log s⁻¹) (𝓝[>] 0) atTop :=
      tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have hinv_log0 : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog_top
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hS_tend (ε / 2) (half_pos hε)
    set M' : ℝ := max M 1
    have hM'1 : 1 ≤ M' := le_max_right M 1
    have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'1
    have hM'_eps : ∀ x : ℝ, M' ≤ x → |(besselU0 x ^ 2 + besselU0' x ^ 2) - L₀| ≤ ε / 2 := fun x hx ↦
      (Real.dist_eq _ _ ▸ hM x ((le_max_left M 1).trans hx)).le
    have hlog_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < log s⁻¹ :=
      hlog_top.eventually (eventually_gt_atTop 0)
    have hK_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        |(log s⁻¹)⁻¹ * (∫ x in Ioi (1 : ℝ), exp (-s * x) / x) - 1| <
          min (1 / 2) (ε / (4 * (|L₀| + 1))) := by
      have hpos_d : 0 < min (1 / 2) (ε / (4 * (|L₀| + 1))) := lt_min (by norm_num) (by positivity)
      simpa [Real.dist_eq] using
        Metric.tendsto_nhds.mp tendsto_inv_log_mul_integral_exp_neg_div _ hpos_d
    set Kconst : ℝ := 1 + 2 * C + (2 * C + |L₀|) * M'
    have hKconst_nn : 0 ≤ Kconst := by positivity
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), (log s⁻¹)⁻¹ * Kconst < ε / 4 := by
      have hlim : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ * Kconst) (𝓝[>] 0) (𝓝 0) := by
        simpa using hinv_log0.mul_const Kconst
      exact hlim.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hlog_pos, hK_ev, hsmall] with s (hs : 0 < s) hs_log hK hsm
    have hint_J0 : IntegrableOn (fun x : ℝ ↦ exp (-s * x) * besselJ 0 x ^ 2) (Ioi 0) := by
      have hcont_f : Continuous fun x : ℝ ↦ exp (-s * x) * besselJ 0 x ^ 2 :=
        (by fun_prop : Continuous fun x : ℝ ↦ exp (-s * x)).mul (hcontJ0.pow 2)
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' hcont_f.aestronglyMeasurable ?_
      filter_upwards with x
      rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg _)]
      have h1 : |besselJ 0 x| ≤ 1 := by simpa using abs_besselJ_int_le_one 0 x
      have hsq1 : besselJ 0 x ^ 2 ≤ 1 := by
        nlinarith [sq_abs (besselJ 0 x), abs_nonneg (besselJ 0 x)]
      exact mul_le_of_le_one_right (exp_pos _).le hsq1
    have hsplit01 : ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2 =
        (∫ x in Ioc (0 : ℝ) 1, exp (-s * x) * besselJ 0 x ^ 2) +
        ∫ x in Ioi (1 : ℝ), exp (-s * x) * besselJ 0 x ^ 2 := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_J0.mono_set Ioc_subset_Ioi_self) (hint_J0.mono_set hsub10),
        Ioc_union_Ioi_eq_Ioi zero_le_one]
    have h01_le : |∫ x in Ioc (0 : ℝ) 1, exp (-s * x) * besselJ 0 x ^ 2| ≤ 1 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := (0 : ℝ)) (b := 1)
        (f := fun x : ℝ ↦ exp (-s * x) * besselJ 0 x ^ 2) fun x hx ↦ by
        rw [uIoc_of_le zero_le_one] at hx
        rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg _)]
        have h1 : |besselJ 0 x| ≤ 1 := by simpa using abs_besselJ_int_le_one 0 x
        have hsq1 : besselJ 0 x ^ 2 ≤ 1 := by
          nlinarith [sq_abs (besselJ 0 x), abs_nonneg (besselJ 0 x)]
        have he1 : exp (-s * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hx.1])
        nlinarith [exp_pos (-s * x), sq_nonneg (besselJ 0 x)]
      simpa [Real.norm_eq_abs] using hle
    have hsum_int : IntegrableOn (fun x : ℝ ↦
        exp (-s * x) * (besselU0 x ^ 2 + besselU0' x ^ 2) / x) (Ioi 1) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).const_mul (2 * C)).mono' ?_ ?_
      · exact ((ContinuousOn.mul (by fun_prop)
          (((hu_cont.mono hsub10).pow 2).add ((hu'_cont.mono hsub10).pow 2))).div
          continuousOn_id fun x (hx : 1 < x) ↦ (zero_lt_one.trans hx).ne').aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
        have h1 := (hE_bound x hx.le).1; have h2 := (hE_bound x hx.le).2
        have hsum_le : besselU0 x ^ 2 + besselU0' x ^ 2 ≤ 2 * C := by linarith
        rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _),
          abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), abs_of_pos (zero_lt_one.trans hx)]
        calc exp (-s * x) * (besselU0 x ^ 2 + besselU0' x ^ 2) / x
            ≤ exp (-s * x) * (2 * C) / 1 := by gcongr
          _ = 2 * C * exp (-s * x) := by rw [div_one, mul_comm]
    have hdiff_int : IntegrableOn (fun x : ℝ ↦
        exp (-s * x) * (besselU0' x ^ 2 - besselU0 x ^ 2) / x) (Ioi 1) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).const_mul C).mono' ?_ ?_
      · exact ((ContinuousOn.mul (by fun_prop)
          (((hu'_cont.mono hsub10).pow 2).sub ((hu_cont.mono hsub10).pow 2))).div
          continuousOn_id fun x (hx : 1 < x) ↦ (zero_lt_one.trans hx).ne').aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
        have h1 := (hE_bound x hx.le).1; have h2 := (hE_bound x hx.le).2
        rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _),
          abs_of_pos (zero_lt_one.trans hx)]
        have hab : |besselU0' x ^ 2 - besselU0 x ^ 2| ≤ C :=
          abs_le.mpr ⟨by linarith [sq_nonneg (besselU0' x)], by linarith [sq_nonneg (besselU0 x)]⟩
        calc exp (-s * x) * |besselU0' x ^ 2 - besselU0 x ^ 2| / x
            ≤ exp (-s * x) * C / 1 := by gcongr
          _ = C * exp (-s * x) := by rw [div_one, mul_comm]
    have h2J : 2 * ∫ x in Ioi (1 : ℝ), exp (-s * x) * besselJ 0 x ^ 2 =
        (∫ x in Ioi (1 : ℝ), exp (-s * x) * (besselU0 x ^ 2 + besselU0' x ^ 2) / x) -
        ∫ x in Ioi (1 : ℝ), exp (-s * x) * (besselU0' x ^ 2 - besselU0 x ^ 2) / x := by
      rw [← integral_sub hsum_int hdiff_int, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
      have hx0 : 0 < x := zero_lt_one.trans hx
      dsimp only [besselU0]; rw [mul_pow, sq_sqrt hx0.le]; field_simp [hx0.ne']; ring
    have htail_bound :
        |∫ x in Ioi (1 : ℝ), exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x| ≤
        (2 * C + |L₀|) * M' + (ε / 2) * ∫ x in Ioi (1 : ℝ), exp (-s * x) / x := by
      have hint_sub : IntegrableOn (fun x : ℝ ↦
          exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x) (Ioi 1) := by
        have hrew : (fun x : ℝ ↦ exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x) =
            fun x ↦ exp (-s * x) * (besselU0 x ^ 2 + besselU0' x ^ 2) / x -
              L₀ * (exp (-s * x) / x) := by
          ext x; ring
        rw [hrew]; exact hsum_int.sub ((integrableOn_exp_neg_div_Ioi hs zero_lt_one).const_mul L₀)
      conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hM'1]
      rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_sub.mono_set Ioc_subset_Ioi_self)
        (hint_sub.mono_set fun _ hx ↦ hM'1.trans_lt hx)]
      have h1M : |∫ x in Ioc (1 : ℝ) M',
          exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x| ≤ (2 * C + |L₀|) * M' := by
        rw [← intervalIntegral.integral_of_le hM'1]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * C + |L₀|)
          (a := 1) (b := M')
          (f := fun x : ℝ ↦ exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x)
          fun x hx ↦ by
          rw [uIoc_of_le hM'1] at hx
          have hx0 : 0 < x := zero_lt_one.trans hx.1
          have h1 := (hE_bound x hx.1.le).1; have h2 := (hE_bound x hx.1.le).2
          rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hx0]
          have he1 : exp (-s * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
          have hdiff : |(besselU0 x ^ 2 + besselU0' x ^ 2) - L₀| ≤ 2 * C + |L₀| :=
            (abs_sub _ _).trans
              (by rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; linarith)
          calc exp (-s * x) * |(besselU0 x ^ 2 + besselU0' x ^ 2) - L₀| / x
              ≤ 1 * (2 * C + |L₀|) / 1 := by gcongr; exact hx.1.le
            _ = 2 * C + |L₀| := by ring
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hM'1)] at hle
        nlinarith [show 0 ≤ 2 * C + |L₀| by positivity]
      have hM_inf : |∫ x in Ioi M',
          exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x| ≤
          (ε / 2) * ∫ x in Ioi (1 : ℝ), exp (-s * x) / x := by
        calc |∫ x in Ioi M', exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x|
            = ‖∫ x in Ioi M', exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in Ioi M', ‖exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ioi M', (ε / 2) * (exp (-s * x) / x) := by
              refine setIntegral_mono_on (hint_sub.mono_set fun _ hx ↦ hM'1.trans_lt hx).norm
                ((integrableOn_exp_neg_div_Ioi hs hM'_pos).const_mul (ε / 2))
                measurableSet_Ioi fun x (hx : M' < x) ↦ ?_
              have hx0 : 0 < x := hM'_pos.trans hx
              rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hx0]
              calc exp (-s * x) * |(besselU0 x ^ 2 + besselU0' x ^ 2) - L₀| / x
                  ≤ exp (-s * x) * (ε / 2) / x :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hM'_eps x hx.le) (exp_pos _).le) hx0.le
                _ = (ε / 2) * (exp (-s * x) / x) := by ring
          _ = (ε / 2) * ∫ x in Ioi M', exp (-s * x) / x := integral_const_mul _ _
          _ ≤ (ε / 2) * ∫ x in Ioi (1 : ℝ), exp (-s * x) / x :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set (integrableOn_exp_neg_div_Ioi hs zero_lt_one)
                  (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 1 < x) ↦
                    div_nonneg (exp_pos _).le (zero_lt_one.trans hx).le)
                  (Ioi_subset_Ioi hM'1).eventuallySubset)
                (by positivity)
      exact (abs_add_le _ _).trans (add_le_add h1M hM_inf)
    have hsplit_L0 : ∫ x in Ioi (1 : ℝ), exp (-s * x) * (besselU0 x ^ 2 + besselU0' x ^ 2) / x =
        L₀ * (∫ x in Ioi (1 : ℝ), exp (-s * x) / x) +
        ∫ x in Ioi (1 : ℝ), exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x := by
      rw [← integral_const_mul, ← integral_add
        ((integrableOn_exp_neg_div_Ioi hs zero_lt_one).const_mul L₀)
        (by
          have hrew : (fun x : ℝ ↦ exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x) =
              fun x ↦ exp (-s * x) * (besselU0 x ^ 2 + besselU0' x ^ 2) / x -
                L₀ * (exp (-s * x) / x) := by
            ext x; ring
          rw [hrew]
          exact hsum_int.sub ((integrableOn_exp_neg_div_Ioi hs zero_lt_one).const_mul L₀))]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    set Iexp : ℝ := ∫ x in Ioi (1 : ℝ), exp (-s * x) / x
    have htotal : |(∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) - (L₀ / 2) * Iexp| ≤
        Kconst + (ε / 4) * Iexp := by
      have hrew : (∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) - (L₀ / 2) * Iexp =
          (∫ x in Ioc (0 : ℝ) 1, exp (-s * x) * besselJ 0 x ^ 2) +
          (1 / 2) * (∫ x in Ioi (1 : ℝ),
            exp (-s * x) * ((besselU0 x ^ 2 + besselU0' x ^ 2) - L₀) / x) -
          (1 / 2) * (∫ x in Ioi (1 : ℝ),
            exp (-s * x) * (besselU0' x ^ 2 - besselU0 x ^ 2) / x) := by
        linarith [hsplit01, h2J, hsplit_L0]
      rw [hrew]
      have h1 := abs_le.mp h01_le
      have h2 := abs_le.mp htail_bound
      have h3 := abs_le.mp (sonin_besselJ_zero_ibp_bound hC_nn hE_bound hs)
      have hnn : 0 ≤ (2 * C + |L₀|) * M' := by positivity
      dsimp only [Kconst]
      rw [abs_le]; constructor <;> linarith
    have hK1 : |(log s⁻¹)⁻¹ * Iexp - 1| < 1 / 2 := hK.trans_le (min_le_left _ _)
    have hK2 : |(log s⁻¹)⁻¹ * Iexp - 1| < ε / (4 * (|L₀| + 1)) := hK.trans_le (min_le_right _ _)
    have hratio_le : (log s⁻¹)⁻¹ * Iexp ≤ 3 / 2 := by linarith [(abs_lt.mp hK1).2]
    rw [Real.dist_eq]
    have hrew2 : (log s⁻¹)⁻¹ * (∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) - L₀ / 2 =
        (log s⁻¹)⁻¹ * ((∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) - (L₀ / 2) * Iexp) +
        (L₀ / 2) * ((log s⁻¹)⁻¹ * Iexp - 1) := by ring
    rw [hrew2]
    have hterm1 : |(log s⁻¹)⁻¹ * ((∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) -
        (L₀ / 2) * Iexp)| ≤ (log s⁻¹)⁻¹ * Kconst + (ε / 4) * ((log s⁻¹)⁻¹ * Iexp) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs_log)]
      calc (log s⁻¹)⁻¹ * |(∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) - (L₀ / 2) * Iexp|
          ≤ (log s⁻¹)⁻¹ * (Kconst + (ε / 4) * Iexp) :=
            mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hs_log.le)
        _ = (log s⁻¹)⁻¹ * Kconst + (ε / 4) * ((log s⁻¹)⁻¹ * Iexp) := by ring
    have hterm2 : |(L₀ / 2) * ((log s⁻¹)⁻¹ * Iexp - 1)| < ε / 8 := by
      rw [abs_mul, abs_div, abs_two]
      calc |L₀| / 2 * |(log s⁻¹)⁻¹ * Iexp - 1|
          ≤ |L₀| / 2 * (ε / (4 * (|L₀| + 1))) :=
            mul_le_mul_of_nonneg_left hK2.le (by positivity)
        _ < (|L₀| + 1) / 2 * (ε / (4 * (|L₀| + 1))) := by gcongr; linarith
        _ = ε / 8 := by
            have hne : |L₀| + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
    calc |(log s⁻¹)⁻¹ * ((∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) - (L₀ / 2) * Iexp) +
            (L₀ / 2) * ((log s⁻¹)⁻¹ * Iexp - 1)|
        ≤ |(log s⁻¹)⁻¹ * ((∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) - (L₀ / 2) * Iexp)| +
            |(L₀ / 2) * ((log s⁻¹)⁻¹ * Iexp - 1)| := abs_add_le _ _
      _ < ε / 4 + (ε / 4) * (3 / 2) + ε / 8 := by nlinarith
      _ < ε := by linarith
  have hrhs_lim : Tendsto (fun s : ℝ ↦ (log s⁻¹)⁻¹ *
      ∫ x in Ioi (0 : ℝ), exp (-s * x) * besselJ 0 x ^ 2) (𝓝[>] 0) (𝓝 (1 / π)) := by
    refine tendsto_inv_log_mul_elliptic.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [integral_Ioi_exp_neg_mul_besselJ_zero_sq hs]
  have hL0 : L₀ = 2 / π := by
    have heq : L₀ / 2 = 1 / π := tendsto_nhds_unique hlhs_lim hrhs_lim
    calc L₀ = 2 * (L₀ / 2) := by ring
      _ = 2 * (1 / π) := by rw [heq]
      _ = 2 / π := by ring
  rw [hL0] at hS_tend
  refine hS_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change besselU0 x ^ 2 + besselU0' x ^ 2 =
    besselU0 x ^ 2 + deriv besselU0 x ^ 2
  rw [(hasDerivAt_besselU0 hx).deriv]

/-! ### Induction to all natural orders `n : ℕ` -/

/-- **Exact large-argument Sonin limit** for `Real.besselJ (n : ℝ)`: for every `n : ℕ`,
`(√x * J_n(x))^2 + ((√· * J_n)'(x))^2 → 2 / π` as `x → ∞`. -/
theorem tendsto_sonin_besselJ_natCast_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (√x * besselJ (n : ℝ) x) ^ 2 +
      (deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) x) ^ 2) atTop (𝓝 (2 / π)) := by
  induction n with
  | zero => simpa using tendsto_sonin_besselJ_zero_atTop
  | succ n ih =>
    let u : ℕ → ℝ → ℝ := fun m x ↦ √x * besselJ (m : ℝ) x
    let du : ℕ → ℝ → ℝ := fun m x ↦ deriv (u m) x
    have hrec1 : ∀ {x : ℝ}, 0 < x →
        u (n + 1) x = -du n x + ((n : ℝ) + 1 / 2) / x * u n x := fun {x} hx ↦ by
      have hdu : du n x = 1 / (2 * √x) * besselJ (n : ℝ) x + √x * deriv (besselJ (n : ℝ)) x :=
        (hasDerivAt_sqrt_mul_besselJ_nat n hx).deriv
      have hdJ := deriv_besselJ (n : ℝ) hx
      have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
      dsimp only [u]; rw [hdu, hdJ]; push_cast
      field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
    have hrec2 : ∀ {x : ℝ}, 0 < x →
        du (n + 1) x = u n x - ((n : ℝ) + 1 / 2) / x * u (n + 1) x := fun {x} hx ↦ by
      have hdu : du (n + 1) x =
          1 / (2 * √x) * besselJ ((n + 1 : ℕ) : ℝ) x + √x * deriv (besselJ ((n + 1 : ℕ) : ℝ)) x :=
        (hasDerivAt_sqrt_mul_besselJ_nat (n + 1) hx).deriv
      have hJ : deriv (besselJ ((n + 1 : ℕ) : ℝ)) x =
          besselJ (n : ℝ) x - ((n + 1 : ℕ) : ℝ) / x * besselJ ((n + 1 : ℕ) : ℝ) x := by
        rw [deriv_besselJ_eq_sub_div _ hx]
        have h2 := two_mul_self_mul_besselJ ((n + 1 : ℕ) : ℝ) x
        have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
        rw [hsub] at h2 ⊢
        field_simp [hx.ne']; linarith
      have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
      dsimp only [u]; rw [hdu, hJ]; push_cast
      field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
    have hbnd_n : ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → |u n x| ≤ C := by
      obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_le_rpow_neg_half_of_hankel
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 / 2 : ℝ) < (n : ℝ))
      refine ⟨C, hC, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have h1 := hbd x hx
      rw [rpow_neg hx0.le, ← sqrt_eq_rpow] at h1
      dsimp only [u]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg x)]
      calc √x * |besselJ (n : ℝ) x| ≤ √x * (C * (√x)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (sqrt_nonneg x)
        _ = C := by field_simp [(sqrt_pos.mpr hx0).ne']
    have hbnd_succ : ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → |u (n + 1) x| ≤ C := by
      obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_le_rpow_neg_half_of_hankel
        (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)] : (-1 / 2 : ℝ) < ((n + 1 : ℕ) : ℝ))
      refine ⟨C, hC, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have h1 := hbd x hx
      rw [rpow_neg hx0.le, ← sqrt_eq_rpow] at h1
      dsimp only [u]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg x)]
      calc √x * |besselJ ((n + 1 : ℕ) : ℝ) x| ≤ √x * (C * (√x)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (sqrt_nonneg x)
        _ = C := by field_simp [(sqrt_pos.mpr hx0).ne']
    obtain ⟨C₁, _, hbd1⟩ := hbnd_n
    obtain ⟨C₂, _, hbd2⟩ := hbnd_succ
    have hdu_ev : ∀ᶠ x in atTop, |du n x| ≤ √(2 / π + 1) := by
      filter_upwards [ih.eventually (Iio_mem_nhds (by linarith : 2 / π < 2 / π + 1))] with x hx
      have hsq : du n x ^ 2 ≤ (√(2 / π + 1)) ^ 2 := by
        rw [sq_sqrt (by positivity)]; linarith [sq_nonneg (u n x)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (sqrt_nonneg _))
    set K : ℝ := (n : ℝ) + 1 / 2
    have hK_nn : 0 ≤ K := by positivity
    have hterm1 : Tendsto (fun x : ℝ ↦ K / x * u n x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ (K * C₁) * x⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (K * C₁))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hK_nn, abs_of_pos (zero_lt_one.trans_le hx),
        div_eq_mul_inv, mul_assoc, mul_comm x⁻¹, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd1 x hx) hK_nn)
        (inv_nonneg.mpr (zero_lt_one.trans_le hx).le)
    have hterm2 : Tendsto (fun x : ℝ ↦ K / x * u (n + 1) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ (K * C₂) * x⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (K * C₂))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hK_nn, abs_of_pos (zero_lt_one.trans_le hx),
        div_eq_mul_inv, mul_assoc, mul_comm x⁻¹, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd2 x hx) hK_nn)
        (inv_nonneg.mpr (zero_lt_one.trans_le hx).le)
    have hdiff : Tendsto (fun x : ℝ ↦
        (u (n + 1) x ^ 2 + du (n + 1) x ^ 2) - (u n x ^ 2 + du n x ^ 2)) atTop (𝓝 0) := by
      have hev : (fun x : ℝ ↦
            (u (n + 1) x ^ 2 + du (n + 1) x ^ 2) - (u n x ^ 2 + du n x ^ 2)) =ᶠ[atTop]
          fun x : ℝ ↦ (-2 * du n x) * (K / x * u n x) + (K / x * u n x) ^ 2 -
            (2 * u n x) * (K / x * u (n + 1) x) + (K / x * u (n + 1) x) ^ 2 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have h1 := hrec1 hx; have h2 := hrec2 hx
        linear_combination (u (n + 1) x + (-du n x + K / x * u n x)) * h1 +
          (du (n + 1) x + (u n x - K / x * u (n + 1) x)) * h2
      rw [tendsto_congr' hev]
      have hp1 : Tendsto (fun x : ℝ ↦ (-2 * du n x) * (K / x * u n x)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun x : ℝ ↦ (2 * √(2 / π + 1)) * ‖K / x * u n x‖) ?_
          (by simpa using hterm1.norm.const_mul (2 * √(2 / π + 1)))
        filter_upwards [hdu_ev] with x hx
        rw [norm_mul, norm_mul, norm_neg, Real.norm_ofNat, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two) (norm_nonneg _)
      have hp2 : Tendsto (fun x : ℝ ↦ (2 * u n x) * (K / x * u (n + 1) x)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun x : ℝ ↦ (2 * C₁) * ‖K / x * u (n + 1) x‖) ?_
          (by simpa using hterm2.norm.const_mul (2 * C₁))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [norm_mul, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd1 x hx) zero_le_two)
          (norm_nonneg _)
      simpa using ((hp1.add (hterm1.pow 2)).sub hp2).add (hterm2.pow 2)
    simpa [u, du] using ih.add hdiff

/-- **Weighted Sonin energy limit** for `Real.besselJ (n : ℝ)`: for every `n : ℕ`,
`(√x * J_n(x))^2 + ((√· * J_n)'(x))^2 / (1 - (n^2 - 1/4) / x^2) → 2 / π` as `x → ∞`. -/
theorem tendsto_soninRatio_besselJ_natCast_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (√x * besselJ (n : ℝ) x) ^ 2 +
      (deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) x) ^ 2 /
        (1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2)) atTop (𝓝 (2 / π)) := by
  have hbase := tendsto_sonin_besselJ_natCast_atTop n
  have hq : Tendsto (fun x : ℝ ↦ 1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using tendsto_const_nhds.sub h0
  have hdiff : Tendsto (fun x : ℝ ↦
      (deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) x) ^ 2 *
        ((1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2)⁻¹ - 1)) atTop (𝓝 0) := by
    have hfac : Tendsto (fun x : ℝ ↦ (1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2)⁻¹ - 1) atTop (𝓝 0) := by
      simpa using (hq.inv₀ one_ne_zero).sub_const 1
    refine squeeze_zero_norm' (a := fun x : ℝ ↦
        (2 / π + 1) * ‖(1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2)⁻¹ - 1‖) ?_
      (by simpa using hfac.norm.const_mul (2 / π + 1))
    filter_upwards [hbase.eventually (Iio_mem_nhds (by linarith : 2 / π < 2 / π + 1))] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (√x * besselJ (n : ℝ) x)])
      (norm_nonneg _)
  have heq : (fun x : ℝ ↦ (√x * besselJ (n : ℝ) x) ^ 2 +
      (deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) x) ^ 2 /
        (1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2)) =
      fun x : ℝ ↦ ((√x * besselJ (n : ℝ) x) ^ 2 +
        (deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) x) ^ 2) +
        (deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) x) ^ 2 *
          ((1 - ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2)⁻¹ - 1) := by
    ext x; rw [div_eq_mul_inv]; ring
  rw [heq]; simpa using hbase.add hdiff

end Real

end
