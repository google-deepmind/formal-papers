module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Airy
import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Complex Poisson Representation and Right-Half-Plane Ray Asymptotics for `Complex.besselI`

Complex-variable integral representation, right-half-plane ray asymptotics, imaginary-axis
non-vanishing, and exponential decay bounds for `Complex.besselI` and the regularized
hypergeometric function `Complex.regularizedHGFun 0 {ν + 1}`:
1. **Complex Poisson integral representation** (`-1 / 2 < ν`, all `z : ℂ`): termwise integration
   of the exponential series against `(1 - s ^ 2) ^ (ν - 1 / 2)` on `[-1, 1]`.
2. **Complex Laplace--Gamma integral** (`0 < a`, `0 < w.re`): evaluation of
   `∫ t in Set.Ioi 0, exp (-w * t) * t ^ (a - 1) = Γ(a) / w ^ a`.
3. **Right-half-plane ray asymptotic** (all `ν : ℝ`, `0 < w.re`):
   `(2 * π * (r * w)) ^ (1 / 2) * exp (-(r * w)) * I_ν(r * w) → 1` as `r → ∞`, proved via
   dominated convergence on Poisson's integral for `-1 / 2 < ν` and extended to all `ν : ℝ` by
   downward induction using `Complex.two_mul_self_mul_besselI`.
4. **Imaginary-axis non-vanishing and quantitative decay bound** (`-1 < ν`): self-adjoint Lommel
   Wronskian integral showing `₀F̃₁(; ν + 1; w) ≠ 0` whenever `w.im ≠ 0` (and hence along the
   entire imaginary axis), connection to `I_ν((1 + i) √u)`, and the sharp decay estimate
   `‖(Γ(ν + 1) * ₀F̃₁(; ν + 1; i u / 2))⁻¹‖ ≤ C * u ^ (ν / 2 + 1 / 4) * exp (-√u)` for `1 ≤ u`.
5. **Half-integer and sharpness witnesses**: exact closed form
   `(2 * π * z) ^ (1 / 2) * exp (-z) * I_{1/2}(z) = 1 - exp (-2 * z)` for all `z ≠ 0`, yielding
   convergence along `w = 1 + I` and divergence along `w = -1`.

## Main declarations

* `Complex.intervalIntegrable_poissonBesselI`,
  `Complex.regularizedHGFun_zero_singleton_eq_poisson_integral`,
  `Complex.besselI_eq_poisson_integral`: complex Poisson integral representation for `-1 / 2 < ν`
  and every `z : ℂ`.
* `Complex.integral_cexp_neg_mul_rpow_Ioi`: complex Laplace--Gamma integral for `0 < a` and
  `0 < w.re`.
* `Complex.tendsto_cpow_half_mul_cexp_neg_mul_besselI`: right-half-plane ray asymptotic for
  `Complex.besselI` for every real order `ν : ℝ` and every `w : ℂ` with `0 < w.re`.
* `Complex.regularizedHGFun_zero_singleton_ne_zero_of_im_ne_zero`,
  `Complex.regularizedHGFun_zero_singleton_I_mul_ne_zero`,
  `Complex.besselI_one_add_I_mul_sqrt`,
  `Complex.exists_norm_inv_regularizedHGFun_I_mul_le`: Lommel non-vanishing off the real axis and
  on the imaginary axis, connection to `I_ν((1 + i) √u)`, and exponential decay bound for
  `(Γ(ν + 1) * ₀F̃₁(; ν + 1; i u / 2))⁻¹`.
* `Complex.besselI_one_half`, `Complex.cpow_half_mul_cexp_neg_mul_besselI_one_half`,
  `Complex.not_tendsto_cpow_half_mul_cexp_neg_mul_besselI_neg_one`: explicit half-integer closed
  form and right-half-plane sharpness witness at `w = -1`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Complex

/-! ### Complex Poisson integral representation (`-1 / 2 < ν`, all `z : ℂ`) -/

private lemma integrableOn_one_sub_sq_rpow {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith)
  rwa [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h

private lemma integral_pow_even_mul_one_sub_sq_rpow (j : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    ∫ s in (-1 : ℝ)..1, s ^ (2 * j) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      Real.Gamma ((j : ℝ) + 1 / 2) * Real.Gamma (ν + 1 / 2) / Real.Gamma ((j : ℝ) + ν + 1) := by
  have ha : 0 < (j : ℝ) + 1 / 2 := by positivity
  have hb : 0 < ν + 1 / 2 := by linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0,
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt hu0.le hu1⟩, Real.sq_sqrt hu0.le⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun u hu v hv huv ↦ by nlinarith [sq_nonneg (u - v), hu.1, hv.1])
    (fun u : ℝ ↦ u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1))
  rw [hsq_img, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (ν + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpow : t * (t ^ 2) ^ ((j : ℝ) - 1 / 2) = t ^ (2 * j) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht.1.le]
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht.1,
        show 1 + 2 * ((j : ℝ) - 1 / 2) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht.1), show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    linear_combination 2 * (1 - t ^ 2) ^ (ν - 1 / 2) * hpow
  rw [hcongr] at hsub
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2)
  have hw := integrableOn_one_sub_sq_rpow hν
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 <|
      hw.mono' ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (2 * j)).aestronglyMeasurable.mul
        hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1t]
    exact mul_le_of_le_one_left h1t (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le])))
      (hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)),
    hsym, ← two_mul, ← hsub, ProbabilityTheory.beta,
    show (j : ℝ) + 1 / 2 + (ν + 1 / 2) = (j : ℝ) + ν + 1 by ring]

private lemma integral_pow_odd_mul_one_sub_sq_rpow (j : ℕ) (ν : ℝ) :
    ∫ s in (-1 : ℝ)..1, (s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun s : ℝ ↦ (s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ))
  have hneg : ∫ s in (-1 : ℝ)..1,
      ((-s : ℝ) : ℂ) ^ (2 * j + 1) * (((1 - (-s) ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      -(∫ s in (-1 : ℝ)..1, (s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [ofReal_neg, neg_sq, pow_succ, pow_mul, neg_sq]; ring
  rw [neg_neg, hneg] at h
  exact neg_eq_self.mp h

/-- Interval integrability of the complex Poisson integrand
`s ↦ exp (z * s) * (1 - s ^ 2) ^ (ν - 1 / 2)` on `[-1, 1]` for `-1 / 2 < ν` and every `z : ℂ`. -/
theorem intervalIntegrable_poissonBesselI {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    IntervalIntegrable
      (fun s : ℝ ↦ exp (z * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ)) volume (-1) 1 := by
  have hw : IntervalIntegrable (fun s : ℝ ↦ (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ))
      volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (integrableOn_one_sub_sq_rpow hν).ofReal
  exact hw.continuousOn_mul (by fun_prop)

/-- **Complex Poisson integral representation** for `₀F̃₁(; ν + 1; (z / 2)^2)`:
for `-1 / 2 < ν` and every `z : ℂ`,
`₀F̃₁(; ν + 1; (z / 2)^2) = (Γ(ν + 1/2) * √π)⁻¹ * ∫ s in -1..1, exp (z * s) * (1 - s^2)^(ν - 1/2)`.
-/
theorem regularizedHGFun_zero_singleton_eq_poisson_integral {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    regularizedHGFun 0 {(ν : ℂ) + 1} ((z / 2) ^ 2) =
      (Gamma ((ν : ℂ) + 1 / 2) * (Real.sqrt Real.pi : ℂ))⁻¹ *
        ∫ s in (-1 : ℝ)..1, exp (z * s) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
  have hw_ioc : IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioc (-1) 1) :=
    (integrableOn_one_sub_sq_rpow hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℂ := fun k s ↦
    ((z * (s : ℂ)) ^ k / (k.factorial : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ)
  let bound : ℕ → ℝ → ℝ := fun k s ↦ (‖z‖ ^ k / (k.factorial : ℝ)) * (1 - s ^ 2) ^ (ν - 1 / 2)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      (z * (s : ℂ)) ^ k / (k.factorial : ℂ)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_ioc.aestronglyMeasurable)
  have hF_le (k : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F k s‖ ≤ bound k s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1s : 0 ≤ (1 - s ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    have hzs : (‖z‖ * |s|) ^ k ≤ ‖z‖ ^ k := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg s) (abs_le.mpr ⟨hs.1.le, hs.2⟩))
    dsimp only [F, bound]
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg h1s, Complex.norm_natCast]
    gcongr
  have hbound_int : Integrable (fun s ↦ ∑' k, bound k s) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [show (fun s ↦ ∑' k, bound k s) =
      fun s ↦ (∑' k : ℕ, ‖z‖ ^ k / (k.factorial : ℝ)) * (1 - s ^ 2) ^ (ν - 1 / 2) from
      funext fun _ ↦ tsum_mul_right]
    exact hw_ioc.const_mul _
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun k ↦ F k s) (exp (z * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ)) :=
    Eventually.of_forall fun s ↦ by
      have hexp : HasSum (fun k : ℕ ↦ (z * (s : ℂ)) ^ k / (k.factorial : ℂ))
          (exp (z * (s : ℂ))) := by
        simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * (s : ℂ))
      exact hexp.mul_right _
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun s ↦ (Real.summable_pow_div_factorial ‖z‖).mul_right _)
    hbound_int hlim).mul_left (Gamma ((ν : ℂ) + 1 / 2) * (Real.sqrt Real.pi : ℂ))⁻¹
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  have hodd : ∀ k ∉ Set.range (fun j : ℕ ↦ 2 * j),
      (Gamma ((ν : ℂ) + 1 / 2) * (Real.sqrt Real.pi : ℂ))⁻¹ * ∫ s in Ioc (-1 : ℝ) 1, F k s = 0 := by
    intro k hk
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd ⟨j, by ring⟩ hk
    have hFk : F (2 * j + 1) = fun s : ℝ ↦ (z ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
        ((s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ)) := by
      ext s; dsimp only [F]; rw [mul_pow]; ring
    rw [hFk, intervalIntegral.integral_const_mul, integral_pow_odd_mul_one_sub_sq_rpow,
      mul_zero, mul_zero]
  have heven := ((mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).hasSum_iff hodd).mpr hdom
  refine (hasSum_regularizedHGFun (a := 0) (b := {(ν : ℂ) + 1}) (by simp) ((z / 2) ^ 2)).unique
    (heven.congr_fun fun j ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hFj : F (2 * j) = fun s : ℝ ↦ (z ^ (2 * j) / ((2 * j).factorial : ℂ)) *
      (((s ^ (2 * j) * (1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ)) := by
    ext s; dsimp only [F]; rw [mul_pow]; push_cast; ring
  rw [hFj, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_pow_even_mul_one_sub_sq_rpow j hν, Real.Gamma_nat_add_half_eq_factorial j,
    regularizedHGFunCoeff_zero_singleton,
    show Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) by
      rw [← Gamma_ofReal]; push_cast; rfl,
    show Gamma ((ν : ℂ) + 1 + (j : ℂ)) = (Real.Gamma ((j : ℝ) + ν + 1) : ℂ) by
      rw [← Gamma_ofReal]; congr 1; push_cast; ring,
    ← pow_mul, div_pow, show ((2 : ℂ) ^ (2 * j)) = ((4 : ℝ) ^ j : ℂ) by
      rw [pow_mul]; push_cast; norm_num]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGν_c : (Real.Gamma ((ν * 2 + 1) / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGjν_c : (Real.Gamma ((j : ℝ) + ν + 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne'
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h2jf : ((2 * j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
  have h4 : ((4 : ℝ) ^ j : ℂ) ≠ 0 := by norm_num
  push_cast
  rw [show Real.Gamma (ν + 1 / 2) = Real.Gamma ((ν * 2 + 1) / 2) by congr 1; ring]
  field_simp [hpi, hGν_c, hGjν_c, hjf, h2jf, h4]

/-- **Complex Poisson integral representation** for `Complex.besselI`:
for `-1 / 2 < ν` and every `z : ℂ`,
`I_ν(z) = (z / 2)^ν / (Γ(ν + 1/2) * √π) * ∫ s in -1..1, exp (z * s) * (1 - s^2)^(ν - 1/2)`. -/
theorem besselI_eq_poisson_integral {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    besselI (ν : ℂ) z = (z / 2) ^ (ν : ℂ) / (Gamma ((ν : ℂ) + 1 / 2) * (Real.sqrt Real.pi : ℂ)) *
      ∫ s in (-1 : ℝ)..1, exp (z * s) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
  rw [besselI_def, regularizedHGFun_zero_singleton_eq_poisson_integral hν z, div_eq_mul_inv]
  ring

/-! ### Complex Laplace--Gamma integral (`0 < a`, `0 < w.re`) -/

/-- **Complex Laplace--Gamma integral**: for `0 < a` and `w : ℂ` with `0 < w.re`,
`∫ t in Set.Ioi 0, exp (-w * t) * t ^ (a - 1) = Γ(a) / w ^ a`. -/
theorem integral_cexp_neg_mul_rpow_Ioi {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), exp (-w * (t : ℂ)) * ((t ^ (a - 1) : ℝ) : ℂ) =
      Gamma (a : ℂ) / w ^ (a : ℂ) := by
  have h := integral_Ioi_cpow_mul_exp_neg_mul (z := (a : ℂ)) (c := w) (by simpa using ha) hw
  have hcongr : ∫ t in Ioi (0 : ℝ), exp (-w * (t : ℂ)) * ((t ^ (a - 1) : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * exp (-w * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ofReal_cpow (mem_Ioi.mp ht).le, ofReal_sub, ofReal_one, mul_comm]
  rw [hcongr, h, cpow_neg, div_eq_mul_inv, mul_comm]

/-! ### Right-half-plane ray asymptotic for `Complex.besselI` (all `ν : ℝ`, `0 < w.re`) -/

private lemma integrableOn_exp_neg_mul_rpow_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u) * u ^ (a - 1)) (Ioi 0) := by
  have hG := Real.GammaIntegral_convergent ha
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1)) (c := 0) hb).mpr (by simpa using hG)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (-(a - 1)))) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hu
  rw [Real.mul_rpow hb.le hu.le, neg_mul]
  have hbr : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  linear_combination Real.exp (-(b * u)) * u ^ (a - 1) * hbr

private lemma intervalIntegrable_one_sub_div_rpow {ν : ℝ} (hν : -1 / 2 < ν) (r : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * r)) ^ (ν - 1 / 2)) volume r (2 * r) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (ν - 1 / 2)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν - 1 / 2)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (ν - 1 / 2)) volume (1 / 2) 1 := by
    have h : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (ν - 1 / 2)) volume 1 (1 / 2) := by
      have hsub := hint.comp_sub_left 1
      rwa [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    exact h.symm
  have h2 :
      IntervalIntegrable (fun u : ℝ ↦ (1 - u * (2 * r)⁻¹) ^ (ν - 1 / 2)) volume r (2 * r) := by
    have h := h1.comp_mul_right (c := (2 * r)⁻¹)
    rwa [div_inv_eq_mul, div_inv_eq_mul, show (1 / 2 : ℝ) * (2 * r) = r by ring, one_mul] at h
  simpa only [div_eq_mul_inv] using h2

private lemma integrableOn_complex_laplace_besselI {ν r : ℝ} (hν : -1 / 2 < ν) (hr : 0 < r)
    (w : ℂ) :
    IntegrableOn (fun u : ℝ ↦ exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
      (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ)) (Ioc 0 (2 * r)) := by
  have hsplit : Ioc (0 : ℝ) (2 * r) = Ioc 0 r ∪ Ioc r (2 * r) :=
    (Ioc_union_Ioc_eq_Ioc hr.le (by linarith)).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun u : ℝ ↦ exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ))
        (Ioc 0 r) := by
      have hu_int : IntegrableOn (fun u : ℝ ↦ ((u ^ (ν - 1 / 2) : ℝ) : ℂ)) (Ioc 0 r) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν - 1 / 2))).ofReal
      have hexp_c : ContinuousOn (fun u : ℝ ↦ exp (-w * (u : ℂ))) (Icc 0 r) :=
        (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
      exact (hu_int.mul_continuousOn_of_subset hexp_c measurableSet_Ioc isCompact_Icc
        Ioc_subset_Icc_self).congr_fun (fun u _ ↦ mul_comm _ _) measurableSet_Ioc
    have hcont : ContinuousOn (fun u : ℝ ↦ (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ))
        (Icc 0 r) := by
      refine continuous_ofReal.continuousOn.comp
        (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_) (mapsTo_univ _ _)
      have : u / (2 * r) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * r)]; linarith [hu.2]
      linarith
    exact hg.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  · have hpow_on : IntegrableOn (fun u : ℝ ↦ (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ))
        (Ioc r (2 * r)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegrable_one_sub_div_rpow hν r)).ofReal
    have hcont : ContinuousOn
        (fun u : ℝ ↦ exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ)) (Icc r (2 * r)) := by
      refine (by fun_prop : Continuous fun u : ℝ ↦ exp (-w * (u : ℂ))).continuousOn.mul ?_
      exact continuous_ofReal.continuousOn.comp
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hr.trans_le hu.1).ne') (mapsTo_univ _ _)
    exact (hpow_on.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self).congr_fun (fun u _ ↦ mul_comm _ _) measurableSet_Ioc

private lemma scaled_besselI_eq_laplace_integral {ν r : ℝ} (hν : -1 / 2 < ν) (hr : 0 < r)
    {w : ℂ} (hw : 0 < w.re) :
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) =
      w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2) *
        ∫ u in (0 : ℝ)..(2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [besselI_eq_poisson_integral hν ((r : ℂ) * w)]
  have hsym : ∫ s in (-1 : ℝ)..1,
        exp (((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      ∫ s in (-1 : ℝ)..1,
        exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun s : ℝ ↦ exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ))
    simpa [neg_sq, mul_neg, neg_mul] using h
  rw [hsym]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ exp ((r : ℂ) * w - w * (u : ℂ)) *
      ((((2 * u / r) * (1 - u / (2 * r))) ^ (ν - 1 / 2) : ℝ) : ℂ)) hr.ne' r
  rw [show r * (-1 : ℝ) + r = 0 by ring, show r * (1 : ℝ) + r = 2 * r by ring, real_smul] at hsub
  have hmatch : ∫ s in (-1 : ℝ)..1,
        exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      ((r : ℂ)⁻¹) * ∫ u in (0 : ℝ)..(2 * r), exp ((r : ℂ) * w - w * (u : ℂ)) *
        ((((2 * u / r) * (1 - u / (2 * r))) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    rw [← ofReal_inv, ← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (r : ℂ) * w - w * ((r * s + r : ℝ) : ℂ) = -((r : ℂ) * w) * (s : ℂ) by push_cast; ring,
      show 2 * (r * s + r) / r * (1 - (r * s + r) / (2 * r)) = 1 - s ^ 2 by
        field_simp [hr.ne']; ring]
  have hcongr : ∫ u in (0 : ℝ)..(2 * r), exp ((r : ℂ) * w - w * (u : ℂ)) *
        ((((2 * u / r) * (1 - u / (2 * r))) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      (exp ((r : ℂ) * w) * (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ)) *
        ∫ u in (0 : ℝ)..(2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * r),
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * r),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 ≤ 1 - u / (2 * r) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2.le
    rw [exp_sub, div_eq_mul_inv, show exp ((r : ℂ) * w) * (exp (w * (u : ℂ)))⁻¹ =
        exp ((r : ℂ) * w) * exp (-w * (u : ℂ)) by rw [← exp_neg, neg_mul],
      show 2 * u / r = (2 / r) * u by ring,
      Real.mul_rpow (mul_nonneg (by positivity) hu.1.le) h1u,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / r) hu.1.le]
    push_cast; ring
  rw [hmatch, hcongr]
  have h2pirw : ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) =
      (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * ((r : ℂ) * w) = ((2 * Real.pi * r : ℝ) : ℂ) * w by
      push_cast; ring, ofReal_mul_cpow (by positivity), ofReal_cpow (by positivity)]
  have hrw2 : (((r : ℂ) * w / 2) ^ (ν : ℂ)) = (((r / 2) ^ ν : ℝ) : ℂ) * w ^ (ν : ℂ) := by
    rw [show (r : ℂ) * w / 2 = ((r / 2 : ℝ) : ℂ) * w by push_cast; ring,
      ofReal_mul_cpow (by positivity), ofReal_cpow (by positivity)]
  have hreal_pref :
      (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ ν * r⁻¹ * (2 / r) ^ (ν - 1 / 2) /
        Real.sqrt Real.pi = 1 := by
    have hpow : (r / 2) ^ ν * (2 / r) ^ (ν - 1 / 2) = (r / 2) ^ (1 / 2 : ℝ) := by
      rw [show (2 / r) ^ (ν - 1 / 2) = (r / 2) ^ (-(ν - 1 / 2)) by
        rw [← inv_div, Real.inv_rpow (half_pos hr).le, Real.rpow_neg (half_pos hr).le],
        ← Real.rpow_add (half_pos hr)]; ring_nf
    have hsqrt_prod : (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ (1 / 2 : ℝ) =
        Real.sqrt Real.pi * r := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 2 * Real.pi * r * (r / 2) = Real.pi * r ^ 2 by ring,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hr.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ ν * r⁻¹ * (2 / r) ^ (ν - 1 / 2) /
          Real.sqrt Real.pi
        = (2 * Real.pi * r) ^ (1 / 2 : ℝ) * ((r / 2) ^ ν * (2 / r) ^ (ν - 1 / 2)) *
            r⁻¹ / Real.sqrt Real.pi := by ring
      _ = (Real.sqrt Real.pi * r) * r⁻¹ / Real.sqrt Real.pi := by rw [hpow, hsqrt_prod]
      _ = 1 := by field_simp [hpi, hr.ne']
  have hreal_c :
      (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((r / 2) ^ ν : ℝ) : ℂ) * (r : ℂ)⁻¹ *
        (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ) = 1 := by
    exact_mod_cast hreal_pref
  have hw_pow : w ^ ((1 / 2 : ℝ) : ℂ) * w ^ (ν : ℂ) = w ^ ((ν + 1 / 2 : ℝ) : ℂ) := by
    rw [← cpow_add _ _ hw0]; congr 1; push_cast; ring
  have hexp_cancel : exp (-((r : ℂ) * w)) * exp ((r : ℂ) * w) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hpi_c : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG_c : Gamma ((ν : ℂ) + 1 / 2) ≠ 0 := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [h2pirw, hrw2]
  calc (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) *
        exp (-((r : ℂ) * w)) * ((((r / 2) ^ ν : ℝ) : ℂ) * w ^ (ν : ℂ) /
          (Gamma ((ν : ℂ) + 1 / 2) * (Real.sqrt Real.pi : ℂ)) *
          ((r : ℂ)⁻¹ * (exp ((r : ℂ) * w) * (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ) *
            ∫ u in (0 : ℝ)..(2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
              (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ))))
      = ((((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((r / 2) ^ ν : ℝ) : ℂ) * (r : ℂ)⁻¹ *
          (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ)) *
        (exp (-((r : ℂ) * w)) * exp ((r : ℂ) * w)) *
        (w ^ ((1 / 2 : ℝ) : ℂ) * w ^ (ν : ℂ)) / Gamma ((ν : ℂ) + 1 / 2) *
        ∫ u in (0 : ℝ)..(2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by field_simp [hpi_c, hG_c]
    _ = w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2) *
        ∫ u in (0 : ℝ)..(2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
        rw [hreal_c, hexp_cancel, hw_pow, one_mul, one_mul]

private lemma tendsto_laplace_besselI_tail {ν : ℝ} (hν : -1 / 2 < ν) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ ∫ u in Ioc r (2 * r),
        exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  let K : ℝ := max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * (2 * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2)))
  have hK_lim : Tendsto (fun r : ℝ ↦ K * (r ^ (ν + 1 / 2) * Real.exp (-w.re * r))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν + 1 / 2) w.re hw).const_mul K
  refine squeeze_zero_norm' ?_ hK_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow_on : IntegrableOn (fun u : ℝ ↦ (1 - u / (2 * r)) ^ (ν - 1 / 2)) (Ioc r (2 * r)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (intervalIntegrable_one_sub_div_rpow hν r)
  have hpow_val : ∫ u in Ioc r (2 * r), (1 - u / (2 * r)) ^ (ν - 1 / 2) =
      2 * r * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2)) := by
    rw [← intervalIntegral.integral_of_le (by linarith : r ≤ 2 * r)]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ ↦ t ^ (ν - 1 / 2)) (a := r) (b := 2 * r) (c := -(2 * r)⁻¹)
      (neg_ne_zero.mpr (inv_ne_zero (by positivity))) 1
    rw [show ∫ u in r..(2 * r), (1 - u / (2 * r)) ^ (ν - 1 / 2) =
          ∫ u in r..(2 * r), (-(2 * r)⁻¹ * u + 1) ^ (ν - 1 / 2) from
          intervalIntegral.integral_congr fun u _ ↦ by congr 1; ring,
      hcomp, show -(2 * r)⁻¹ * r + 1 = 1 / 2 by field_simp [hr.ne']; ring,
      show -(2 * r)⁻¹ * (2 * r) + 1 = 0 by field_simp [hr.ne']; ring, smul_eq_mul,
      intervalIntegral.integral_symm, integral_rpow (Or.inl (by linarith : -1 < ν - 1 / 2)),
      Real.zero_rpow (by linarith : ν - 1 / 2 + 1 ≠ 0), sub_zero,
      show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
    field_simp [hr.ne', show ν + 1 / 2 ≠ 0 by linarith]
  let B : ℝ := max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * r ^ (ν - 1 / 2) * Real.exp (-w.re * r)
  have hfg_2 := (integrableOn_complex_laplace_besselI hν hr w).mono_set (Ioc_subset_Ioc_left hr.le)
  have hbd2 : ∀ u ∈ Ioc r (2 * r),
      ‖exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
        (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ)‖ ≤
      B * (1 - u / (2 * r)) ^ (ν - 1 / 2) := fun u hu ↦ by
    have hu0 : 0 < u := hr.trans hu.1
    have h1u : 0 ≤ 1 - u / (2 * r) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2
    have hu_rpow : u ^ (ν - 1 / 2) ≤ max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * r ^ (ν - 1 / 2) := by
      have hpow_ur : (u / r) ^ (ν - 1 / 2) ≤ max 1 ((2 : ℝ) ^ (ν - 1 / 2)) := by
        rcases le_or_gt 0 (ν - 1 / 2) with hα | hα
        · exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hr).mpr hu.2) hα).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hr).mpr hu.1.le) hα.le).trans
            (le_max_left _ _)
      rw [show u ^ (ν - 1 / 2) = (u / r) ^ (ν - 1 / 2) * r ^ (ν - 1 / 2) by
        rw [Real.div_rpow hu0.le hr.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']]
      exact mul_le_mul_of_nonneg_right hpow_ur (Real.rpow_nonneg hr.le _)
    rw [norm_mul, norm_mul, Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1u _)]
    have hle1 : Real.exp (-w.re * u) * u ^ (ν - 1 / 2) ≤ B := by
      have hexp := Real.exp_le_exp.mpr (by nlinarith [hu.1] : -w.re * u ≤ -w.re * r)
      calc Real.exp (-w.re * u) * u ^ (ν - 1 / 2)
          ≤ Real.exp (-w.re * r) * (max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * r ^ (ν - 1 / 2)) :=
            mul_le_mul hexp hu_rpow (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
        _ = B := by dsimp [B]; ring
    exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg h1u _)
  calc ‖∫ u in Ioc r (2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ)‖
      ≤ ∫ u in Ioc r (2 * r), ‖exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioc r (2 * r), B * (1 - u / (2 * r)) ^ (ν - 1 / 2) :=
        setIntegral_mono_on hfg_2.norm (hpow_on.const_mul B) measurableSet_Ioc hbd2
    _ = B * ∫ u in Ioc r (2 * r), (1 - u / (2 * r)) ^ (ν - 1 / 2) := integral_const_mul B _
    _ = K * (r ^ (ν + 1 / 2) * Real.exp (-w.re * r)) := by
        rw [hpow_val]
        have hr_add : r ^ (ν - 1 / 2) * r = r ^ (ν + 1 / 2) := by
          rw [← Real.rpow_add_one hr.ne']; congr 1; ring
        dsimp [B, K]
        linear_combination max 1 ((2 : ℝ) ^ (ν - 1 / 2)) *
          (2 * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2))) * Real.exp (-w.re * r) * hr_add

private lemma tendsto_cpow_half_mul_cexp_neg_mul_besselI_of_gt {ν : ℝ} (hν : -1 / 2 < ν)
    {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w))
      atTop (𝓝 1) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hG_ne : Gamma ((ν : ℂ) + 1 / 2) ≠ 0 := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hw_cpow_ne : w ^ ((ν + 1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero hw0]; exact exp_ne_zero _
  let f : ℝ → ℂ := fun u ↦ exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ)
  let g : ℝ → ℝ → ℂ := fun r u ↦ (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ)
  let F₁ : ℝ → ℝ → ℂ := fun r u ↦ (Ioc 0 r).indicator (fun t ↦ f t * g r t) u
  let M : ℝ := max 1 ((2 : ℝ) ^ (1 / 2 - ν))
  let bound : ℝ → ℝ := fun u ↦ M * (Real.exp (-w.re * u) * u ^ (ν - 1 / 2))
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_rpow_Ioi (a := ν + 1 / 2) (b := w.re) (by linarith) hw).const_mul
        M)
      (fun u _ ↦ by dsimp [bound]; rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]) measurableSet_Ioi
  have hF₁_meas : ∀ᶠ r in atTop, AEStronglyMeasurable (F₁ r) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hint : IntegrableOn (fun t ↦ f t * g r t) (Ioc 0 r) (volume.restrict (Ioi 0)) := by
      have h0 := (integrableOn_complex_laplace_besselI hν hr w).mono_set
        (Ioc_subset_Ioc_right (by linarith : r ≤ 2 * r))
      rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) r ⊆ Ioi 0)]
    exact ((integrable_indicator_iff measurableSet_Ioc).2 hint).aestronglyMeasurable
  have hF₁_bound : ∀ᶠ r in atTop, ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F₁ r u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    by_cases hur : u ∈ Ioc (0 : ℝ) r
    · simp only [F₁, indicator_of_mem hur, f, g]
      have h1u_ge : (1 / 2 : ℝ) ≤ 1 - u / (2 * r) := by
        have : u / (2 * r) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * r)]; linarith [hur.2]
        linarith
      have h1u_le : 1 - u / (2 * r) ≤ 1 := sub_le_self _ (div_nonneg hu.le (by positivity))
      have h1u_pos : 0 < 1 - u / (2 * r) := by linarith
      have hgr : (1 - u / (2 * r)) ^ (ν - 1 / 2) ≤ M := by
        rcases le_or_gt 0 (ν - 1 / 2) with hα | hα
        · exact (Real.rpow_le_one h1u_pos.le h1u_le hα).trans (le_max_left _ _)
        · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1u_ge hα.le
          rw [show (1 / 2 : ℝ) ^ (ν - 1 / 2) = (2 : ℝ) ^ (1 / 2 - ν) by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]] at hle
          exact hle.trans (le_max_right _ _)
      rw [norm_mul, norm_mul, Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1u_pos.le _)]
      calc Real.exp (-w.re * u) * u ^ (ν - 1 / 2) * (1 - u / (2 * r)) ^ (ν - 1 / 2)
          ≤ Real.exp (-w.re * u) * u ^ (ν - 1 / 2) * M :=
            mul_le_mul_of_nonneg_left hgr
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
        _ = bound u := by dsimp [bound]; ring
    · simp only [F₁, indicator_of_notMem hur, norm_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
  have hF₁_lim : ∀ᵐ u ∂volume.restrict (Ioi 0), Tendsto (fun r ↦ F₁ r u) atTop (𝓝 (f u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hbase : Tendsto (fun r : ℝ ↦ 1 - u / (2 * r)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (u / 2))
    have hg_lim : Tendsto (fun r : ℝ ↦ g r u) atTop (𝓝 1) :=
      (continuous_ofReal.tendsto 1).comp
        (by simpa using hbase.rpow tendsto_const_nhds (Or.inl one_ne_zero))
    refine (by simpa using hg_lim.const_mul (f u) :
      Tendsto (fun r : ℝ ↦ f u * g r u) atTop (𝓝 (f u))).congr' ?_
    filter_upwards [eventually_ge_atTop u] with r hr
    exact (indicator_of_mem (⟨hu, hr⟩ : u ∈ Ioc (0 : ℝ) r) (fun t ↦ f t * g r t)).symm
  have hlim₁ : Tendsto (fun r : ℝ ↦ ∫ u in Ioc (0 : ℝ) r, f u * g r u) atTop
      (𝓝 (Gamma ((ν : ℂ) + 1 / 2) / w ^ ((ν + 1 / 2 : ℝ) : ℂ))) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence bound hF₁_meas hF₁_bound
      hbound_int hF₁_lim
    rw [show ∫ u in Ioi (0 : ℝ), f u = Gamma ((ν : ℂ) + 1 / 2) / w ^ ((ν + 1 / 2 : ℝ) : ℂ) by
      simpa only [f, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat,
        show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] using
        integral_cexp_neg_mul_rpow_Ioi (a := ν + 1 / 2) (by linarith) hw] at hdct
    refine hdct.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) r ⊆ Ioi 0)]
  have hsum := (hlim₁.add (tendsto_laplace_besselI_tail hν hw)).const_mul
    (w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2))
  rw [add_zero, div_mul_div_cancel₀ hG_ne, div_self hw_cpow_ne] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [scaled_besselI_eq_laplace_integral hν hr hw]
  congr 1
  have hfg_int := integrableOn_complex_laplace_besselI hν hr w
  rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * r),
    ← Ioc_union_Ioc_eq_Ioc hr.le (by linarith : r ≤ 2 * r),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hfg_int.mono_set (Ioc_subset_Ioc_right (by linarith : r ≤ 2 * r)))
      (hfg_int.mono_set (Ioc_subset_Ioc_left hr.le))]

/-- **Right-half-plane ray asymptotic for `Complex.besselI`**: for every real order `ν : ℝ` and
every `w : ℂ` with `0 < w.re`,
`(2 * π * (r * w)) ^ (1 / 2) * exp (-(r * w)) * I_ν(r * w) → 1` as `r → ∞`. -/
theorem tendsto_cpow_half_mul_cexp_neg_mul_besselI {ν : ℝ} {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w))
      atTop (𝓝 1) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  let S : ℝ → ℝ → ℂ := fun μ r ↦
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
      exp (-((r : ℂ) * w)) * besselI (μ : ℂ) ((r : ℂ) * w)
  have step_down : ∀ μ : ℝ,
      Tendsto (S (μ + 1)) atTop (𝓝 1) →
      Tendsto (S (μ + 2)) atTop (𝓝 1) →
      Tendsto (S μ) atTop (𝓝 1) := by
    intro μ h₁ h₂
    have hcoeff : Tendsto (fun r : ℝ ↦ 2 * ((μ : ℂ) + 1) / ((r : ℂ) * w)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
        (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      have hmul := hinv.const_mul (2 * ((μ : ℂ) + 1) / w)
      rw [mul_zero] at hmul
      refine hmul.congr fun r ↦ ?_
      rw [ofReal_inv]; ring
    have hcomb := (hcoeff.mul h₁).add h₂
    rw [zero_mul, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hrw0 : (r : ℂ) * w ≠ 0 := mul_ne_zero hr0 hw0
    have hrec := two_mul_self_mul_besselI ((μ : ℂ) + 1) ((r : ℂ) * w)
    rw [show (μ : ℂ) + 1 - 1 = (μ : ℂ) by ring,
      show (μ : ℂ) + 1 + 1 = ((μ + 2 : ℝ) : ℂ) by push_cast; ring] at hrec
    have hcast1 : ((μ + 1 : ℝ) : ℂ) = (μ : ℂ) + 1 := by push_cast; ring
    have hI : besselI (μ : ℂ) ((r : ℂ) * w) =
        2 * ((μ : ℂ) + 1) / ((r : ℂ) * w) * besselI ((μ + 1 : ℝ) : ℂ) ((r : ℂ) * w) +
          besselI ((μ + 2 : ℝ) : ℂ) ((r : ℂ) * w) := by
      apply mul_left_cancel₀ hrw0
      have h1 : (r : ℂ) * w * (2 * ((μ : ℂ) + 1) / ((r : ℂ) * w) *
          besselI ((μ + 1 : ℝ) : ℂ) ((r : ℂ) * w)) =
          2 * ((μ : ℂ) + 1) * besselI ((μ + 1 : ℝ) : ℂ) ((r : ℂ) * w) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hrw0]
      rw [mul_add, h1, hcast1]
      linear_combination -hrec
    dsimp only [S]
    rw [hI]; ring
  suffices h : ∀ k : ℕ, ∀ μ : ℝ, -(1 / 2 : ℝ) - k < μ → Tendsto (S μ) atTop (𝓝 1) by
    obtain ⟨k, hk⟩ := exists_nat_gt (-(1 / 2 : ℝ) - ν)
    exact h k ν (by linarith)
  intro k
  induction k with
  | zero => intro μ hμ; exact tendsto_cpow_half_mul_cexp_neg_mul_besselI_of_gt (by linarith) hw
  | succ k ih =>
    intro μ hμ
    exact step_down μ (ih (μ + 1) (by push_cast at hμ ⊢; linarith))
      (ih (μ + 2) (by push_cast at hμ ⊢; linarith))

/-! ### Imaginary-axis non-vanishing and quantitative decay bound (`-1 < ν`) -/

private lemma conj_regularizedHGFun_zero_singleton_ofReal (b : ℝ) (w : ℂ) :
    starRingEnd ℂ (regularizedHGFun 0 {(b : ℂ)} w) =
      regularizedHGFun 0 {(b : ℂ)} (starRingEnd ℂ w) := by
  have h1 := (hasSum_regularizedHGFun (a := 0) (b := {(b : ℂ)}) (by simp) w).map
    (starRingEnd ℂ) continuous_conj
  refine h1.unique ((hasSum_regularizedHGFun (a := 0) (b := {(b : ℂ)}) (by simp)
    (starRingEnd ℂ w)).congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, regularizedHGFunCoeff_zero_singleton, map_mul, map_inv₀, map_pow,
    map_natCast, show (b : ℂ) + (n : ℂ) = ((b + n : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
    conj_ofReal]

private lemma integral_rpow_mul_norm_sq_pos {α : ℝ} (hα : -1 < α) {u : ℝ → ℂ}
    (hu_c : Continuous u) (hu0 : u 0 ≠ 0) :
    0 < ∫ t in (0 : ℝ)..1, t ^ α * ‖u t‖ ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp <|
    hu_c.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hu0)))
  let ε : ℝ := min (δ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) zero_lt_one
  have hε_le : ε ≤ 1 := min_le_right _ _
  have htot_int : IntegrableOn (fun t : ℝ ↦ t ^ α * ‖u t‖ ^ 2) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' hα).mul_continuousOn
        (by fun_prop : Continuous fun t : ℝ ↦ ‖u t‖ ^ 2).continuousOn)
  have hsub_int : IntegrableOn (fun t : ℝ ↦ t ^ α * (‖u 0‖ / 2) ^ 2) (Ioc 0 ε) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)).mul_const _
  have hmono1 : ∫ t in Ioc (0 : ℝ) ε, t ^ α * (‖u 0‖ / 2) ^ 2 ≤
      ∫ t in Ioc (0 : ℝ) ε, t ^ α * ‖u t‖ ^ 2 := by
    refine setIntegral_mono_on hsub_int (htot_int.mono_set (Ioc_subset_Ioc_right hε_le))
      measurableSet_Ioc fun t ht ↦ ?_
    have hlt := hδ_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2, min_le_left (δ / 2) 1])
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (u t), norm_nonneg (u 0)]) hlt.le)
      (Real.rpow_nonneg ht.1.le _)
  have hmono2 : ∫ t in Ioc (0 : ℝ) ε, t ^ α * ‖u t‖ ^ 2 ≤
      ∫ t in Ioc (0 : ℝ) 1, t ^ α * ‖u t‖ ^ 2 :=
    setIntegral_mono_set htot_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _))
      (Ioc_subset_Ioc_right hε_le).eventuallySubset
  have hlow_val : 0 < ∫ t in Ioc (0 : ℝ) ε, t ^ α * (‖u 0‖ / 2) ^ 2 := by
    rw [← intervalIntegral.integral_of_le hε_pos.le, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl hα), Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]
    have hden : 0 < α + 1 := by linarith
    have hu0_pos : 0 < ‖u 0‖ / 2 := half_pos (norm_pos_iff.mpr hu0)
    positivity
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact hlow_val.trans_le (hmono1.trans hmono2)

/-- **Lommel non-vanishing theorem**: for `-1 < ν`, the entire function
`w ↦ ₀F̃₁(; ν + 1; w)` has no non-real zeros (`w.im ≠ 0 → ₀F̃₁(; ν + 1; w) ≠ 0`). -/
theorem regularizedHGFun_zero_singleton_ne_zero_of_im_ne_zero {ν : ℝ} (hν : -1 < ν)
    {w : ℂ} (hw : w.im ≠ 0) :
    regularizedHGFun 0 {(ν : ℂ) + 1} w ≠ 0 := by
  intro hzero
  let F : ℂ → ℂ := regularizedHGFun 0 {(ν : ℂ) + 1}
  let F₁ : ℂ → ℂ := regularizedHGFun 0 {(ν : ℂ) + 2}
  let F₂ : ℂ → ℂ := regularizedHGFun 0 {(ν : ℂ) + 3}
  have hF_deriv (z : ℂ) : HasDerivAt F (F₁ z) z := by
    simpa [F, F₁, show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring] using
      hasDerivAt_regularizedHGFun_zero_singleton ((ν : ℂ) + 1) z
  have hF₁_deriv (z : ℂ) : HasDerivAt F₁ (F₂ z) z := by
    simpa [F₁, F₂, show (ν : ℂ) + 2 + 1 = (ν : ℂ) + 3 by ring] using
      hasDerivAt_regularizedHGFun_zero_singleton ((ν : ℂ) + 2) z
  have hode (z : ℂ) : F z = ((ν : ℂ) + 1) * F₁ z + z * F₂ z := by
    simpa [F, F₁, F₂, show (ν : ℂ) + 1 + 1 = (ν : ℂ) + 2 by ring,
      show (ν : ℂ) + 1 + 2 = (ν : ℂ) + 3 by ring] using
      regularizedHGFun_zero_singleton_eq_mul_add_mul ((ν : ℂ) + 1) z
  have hF_c : Continuous F := continuous_iff_continuousAt.2 fun z ↦ (hF_deriv z).continuousAt
  have hF₁_c : Continuous F₁ := continuous_iff_continuousAt.2 fun z ↦ (hF₁_deriv z).continuousAt
  let wb : ℂ := starRingEnd ℂ w
  let u : ℝ → ℂ := fun t ↦ F (w * (t : ℂ) ^ 2)
  let v : ℝ → ℂ := fun t ↦ F (wb * (t : ℂ) ^ 2)
  let W : ℝ → ℂ := fun t ↦
    ((t ^ (2 * ν + 2) : ℝ) : ℂ) *
      (2 * w * F₁ (w * (t : ℂ) ^ 2) * v t - 2 * wb * u t * F₁ (wb * (t : ℂ) ^ 2))
  have hv_eq (t : ℝ) : v t = starRingEnd ℂ (u t) := by
    dsimp only [u, v, F, wb]
    rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
      conj_regularizedHGFun_zero_singleton_ofReal, map_mul, map_pow, conj_ofReal]
  have hW0 : W 0 = 0 := by simp [W, Real.zero_rpow (by linarith : 2 * ν + 2 ≠ 0)]
  have hW1 : W 1 = 0 := by
    have hu1 : u 1 = 0 := by simpa [u, F] using hzero
    simp [W, hu1, hv_eq 1]
  have hu_c : Continuous u := hF_c.comp (by fun_prop)
  have hW_cont : ContinuousOn W (Icc 0 1) := by
    have hpow_c : ContinuousOn (fun t : ℝ ↦ ((t ^ (2 * ν + 2) : ℝ) : ℂ)) (Icc 0 1) :=
      continuous_ofReal.continuousOn.comp
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith : 0 ≤ 2 * ν + 2))
        (mapsTo_univ _ _)
    exact hpow_c.mul (((continuous_const.mul (hF₁_c.comp (by fun_prop))).mul
      (hF_c.comp (by fun_prop))).sub
      ((continuous_const.mul hu_c).mul (hF₁_c.comp (by fun_prop)))).continuousOn
  have hW_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt W (4 * (w - wb) * ((t ^ (2 * ν + 1) : ℝ) : ℂ) * (u t * v t)) t := by
    intro t ht
    have hsq (c : ℂ) : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ) ^ 2) (2 * c * (t : ℂ)) t :=
      ((by simpa using (hasDerivAt_pow 2 (t : ℂ)).comp_ofReal :
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (t : ℂ)) t).const_mul c).congr_deriv (by ring)
    have hcomp {G G' : ℂ → ℂ} (hG : ∀ z, HasDerivAt G (G' z) z) (c : ℂ) :
        HasDerivAt (fun x : ℝ ↦ G (c * (x : ℂ) ^ 2)) (2 * c * (t : ℂ) * G' (c * (t : ℂ) ^ 2)) t :=
      (((hG (c * (t : ℂ) ^ 2)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hsq c)).congr_deriv
        (by simp [mul_comm, mul_left_comm, mul_assoc])
    have hpow_d : HasDerivAt (fun x : ℝ ↦ ((x ^ (2 * ν + 2) : ℝ) : ℂ))
        (((2 * ν + 2) * t ^ (2 * ν + 1) : ℝ) : ℂ) t := by
      have hr : HasDerivAt (fun x : ℝ ↦ x ^ (2 * ν + 2)) ((2 * ν + 2) * t ^ (2 * ν + 1)) t := by
        simpa [show 2 * ν + 2 - 1 = 2 * ν + 1 by ring] using
          (hasDerivAt_id' t).rpow_const (p := 2 * ν + 2) (Or.inl ht.1.ne')
      exact hr.ofReal_comp
    have hinner_d := ((((hcomp hF₁_deriv w).const_mul (2 * w)).mul (hcomp hF_deriv wb)).sub
      (((hcomp hF_deriv w).const_mul (2 * wb)).mul (hcomp hF₁_deriv wb)))
    refine (hpow_d.mul hinner_d).congr_deriv ?_
    have ht_pow : ((t ^ (2 * ν + 2) : ℝ) : ℂ) = ((t ^ (2 * ν + 1) : ℝ) : ℂ) * (t : ℂ) := by
      rw [← ofReal_mul, ← Real.rpow_add_one ht.1.ne', show 2 * ν + 1 + 1 = 2 * ν + 2 by ring]
    simp only [Pi.sub_apply, Pi.mul_apply]; push_cast; rw [ht_pow]
    linear_combination -4 * w * ((t ^ (2 * ν + 1) : ℝ) : ℂ) * v t * hode (w * (t : ℂ) ^ 2) +
      4 * wb * ((t ^ (2 * ν + 1) : ℝ) : ℂ) * u t * hode (wb * (t : ℂ) ^ 2)
  have hW'_int : IntervalIntegrable
      (fun t : ℝ ↦ 4 * (w - wb) * ((t ^ (2 * ν + 1) : ℝ) : ℂ) * (u t * v t)) volume 0 1 := by
    have hpow_int : IntervalIntegrable (fun t : ℝ ↦ ((t ^ (2 * ν + 1) : ℝ) : ℂ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * ν + 1))).ofReal
    have huv_c : Continuous fun t : ℝ ↦ 4 * (w - wb) * (u t * v t) :=
      continuous_const.mul (hu_c.mul (hF_c.comp (by fun_prop)))
    exact (hpow_int.continuousOn_mul huv_c.continuousOn).congr fun t _ ↦ by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hW_cont
    hW_deriv hW'_int
  rw [hW1, hW0, sub_zero] at hftc
  have hreal_int : ∫ t in (0 : ℝ)..1, t ^ (2 * ν + 1) * ‖u t‖ ^ 2 = 0 := by
    have hfactor : 4 * (w - wb) *
        (((∫ t in (0 : ℝ)..1, t ^ (2 * ν + 1) * ‖u t‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul, ← hftc]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show u t * v t = ((‖u t‖ ^ 2 : ℝ) : ℂ) by rw [hv_eq, mul_conj, normSq_eq_norm_sq]]
      push_cast; ring
    have hw_sub : 4 * (w - wb) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [wb, mul_im, sub_im, conj_im, sub_neg_eq_add, zero_im,
        show (4 : ℂ).re = 4 by rfl, show (4 : ℂ).im = 0 by rfl, zero_mul, add_zero] at him
      exact hw (by linarith)
    exact ofReal_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hw_sub)
  have hu0_ne : u 0 ≠ 0 := by
    dsimp only [u, F]
    rw [ofReal_zero, zero_pow two_ne_zero, mul_zero,
      show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
      regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero,
      Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Gamma_ofReal]
    exact inv_ne_zero (ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne')
  linarith [integral_rpow_mul_norm_sq_pos (by linarith : -1 < 2 * ν + 1) hu_c hu0_ne]

/-- Non-vanishing of `₀F̃₁(; ν + 1; i u)` along the entire imaginary axis for `-1 < ν` and all
`u : ℝ`. -/
theorem regularizedHGFun_zero_singleton_I_mul_ne_zero {ν : ℝ} (hν : -1 < ν) (u : ℝ) :
    regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ)) ≠ 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [ofReal_zero, mul_zero, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
      regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero,
      Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Gamma_ofReal]
    exact inv_ne_zero (ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne')
  · exact regularizedHGFun_zero_singleton_ne_zero_of_im_ne_zero hν (by simpa using hu)

/-- Exact connection between `Complex.besselI ν ((1 + I) * √u)` and
`₀F̃₁(; ν + 1; i u / 2)` for `0 ≤ u`. -/
theorem besselI_one_add_I_mul_sqrt {ν u : ℝ} (hu : 0 ≤ u) :
    besselI (ν : ℂ) ((1 + I) * (Real.sqrt u : ℂ)) =
      (((1 + I) * (Real.sqrt u : ℂ)) / 2) ^ (ν : ℂ) *
        regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2) := by
  rw [besselI_def]
  congr 2
  have hsq : (Real.sqrt u : ℂ) ^ 2 = (u : ℂ) := by rw [← ofReal_pow, Real.sq_sqrt hu]
  calc ((1 + I) * (Real.sqrt u : ℂ) / 2) ^ 2
      = (1 + I) ^ 2 * (Real.sqrt u : ℂ) ^ 2 / 4 := by ring
    _ = (2 * I) * (u : ℂ) / 4 := by rw [hsq]; ring_nf; rw [I_sq]; ring
    _ = I * (u : ℂ) / 2 := by ring

/-- **Quantitative exponential decay bound along the imaginary axis**: for `-1 < ν`, there exists
`C > 0` such that for all `u ≥ 1`,
`‖(Γ(ν + 1) * ₀F̃₁(; ν + 1; i u / 2))⁻¹‖ ≤ C * u ^ (ν / 2 + 1 / 4) * exp (-√u)`. -/
theorem exists_norm_inv_regularizedHGFun_I_mul_le {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ u : ℝ, 1 ≤ u →
      ‖(Gamma ((ν : ℂ) + 1) *
          regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2))⁻¹‖ ≤
        C * u ^ (ν / 2 + 1 / 4) * Real.exp (-Real.sqrt u) := by
  let w : ℂ := 1 + I
  have hw : 0 < w.re := by simp [w]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hw_norm : ‖w‖ = Real.sqrt 2 := by rw [Complex.norm_def, normSq_apply]; norm_num [w]
  let g : ℝ → ℂ := fun r ↦
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
      exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w)
  have hg_lim : Tendsto g atTop (𝓝 1) := tendsto_cpow_half_mul_cexp_neg_mul_besselI hw
  have hnorm_lim : Tendsto (fun r ↦ ‖g r‖) atTop (𝓝 1) := by simpa using hg_lim.norm
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hnorm_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let R₁ : ℝ := max 1 R
  have hg_ne (r : ℝ) (hr : 0 < r) : g r ≠ 0 := by
    have hrw_ne : (r : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hw0
    have h1 : ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) ≠ 0 := by
      rw [cpow_def_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (ofReal_ne_zero.mpr Real.pi_ne_zero)) hrw_ne)]
      exact exp_ne_zero _
    have h3 : ((r : ℂ) * w / 2) ^ (ν : ℂ) ≠ 0 := by
      rw [cpow_def_of_ne_zero (div_ne_zero hrw_ne two_ne_zero)]; exact exp_ne_zero _
    have h4 : regularizedHGFun 0 {(ν : ℂ) + 1} (((r : ℂ) * w / 2) ^ 2) ≠ 0 := by
      rw [show (((r : ℂ) * w / 2) ^ 2) = I * ((r ^ 2 / 2 : ℝ) : ℂ) by
        dsimp only [w]; push_cast; ring_nf; rw [I_sq]; ring]
      exact regularizedHGFun_zero_singleton_I_mul_ne_zero hν (r ^ 2 / 2)
    dsimp only [g]; rw [besselI_def]
    exact mul_ne_zero (mul_ne_zero h1 (exp_ne_zero _)) (mul_ne_zero h3 h4)
  have hg_cont : ContinuousOn (fun r ↦ ‖g r‖) (Icc 1 R₁) := by
    refine ContinuousOn.norm ?_
    have hcp1 : ContinuousOn
        (fun r : ℝ ↦ (2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) (Icc 1 R₁) :=
      ContinuousOn.cpow_const (by fun_prop) fun r hr ↦ mem_slitPlane_iff.mpr <| Or.inl <| by
        have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
        rw [show (2 * (Real.pi : ℂ) * ((r : ℂ) * w)).re = 2 * Real.pi * r by simp [w, mul_re]]
        positivity
    have hbi : ContinuousOn (fun r : ℝ ↦ besselI (ν : ℂ) ((r : ℂ) * w)) (Icc 1 R₁) :=
      (analyticOnNhd_besselI (ν : ℂ)).continuousOn.comp (by fun_prop) fun r hr ↦
        mem_slitPlane_iff.mpr <| Or.inl <| by
          have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
          simpa [w] using hr0
    exact (hcp1.mul (by fun_prop)).mul hbi
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, left_mem_Icc.mpr (le_max_left 1 R)⟩ hg_cont
  let c₀ : ℝ := min (1 / 2) ‖g r₀‖
  have hc₀ : 0 < c₀ := lt_min (by norm_num)
    (norm_pos_iff.mpr (hg_ne r₀ (lt_of_lt_of_le zero_lt_one hr₀_mem.1)))
  have hg_lower : ∀ r : ℝ, 1 ≤ r → c₀ ≤ ‖g r‖ := fun r hr1 ↦ by
    by_cases hrR : r ≤ R₁
    · exact (min_le_right _ _).trans (hr₀_min ⟨hr1, hrR⟩)
    · push Not at hrR
      exact (min_le_left _ _).trans (hR r ((le_max_right 1 R).trans hrR.le)).le
  let K₀ : ℝ := (2 * Real.pi * Real.sqrt 2) ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2) ^ ν
  have hK₀ : 0 < K₀ := by positivity
  have hGν : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨K₀ / (c₀ * Real.Gamma (ν + 1)), by positivity, fun u hu1 ↦ ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let r : ℝ := Real.sqrt u
  have hr1 : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt hu1
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hg_norm_eq : ‖g r‖ = K₀ * u ^ (ν / 2 + 1 / 4) * Real.exp (-Real.sqrt u) *
      ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖ := by
    have hbi_u : besselI (ν : ℂ) ((r : ℂ) * w) =
        ((r : ℂ) * w / 2) ^ (ν : ℂ) * regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2) := by
      simpa [w, r, mul_comm] using besselI_one_add_I_mul_sqrt (ν := ν) hu0.le
    dsimp only [g]
    rw [hbi_u, norm_mul, norm_mul, norm_mul, norm_cpow_real, norm_cpow_real, Complex.norm_exp,
      show (-((r : ℂ) * w)).re = -r by simp [w], norm_mul, norm_mul, norm_div, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hr0.le, hw_norm,
      show (2 * Real.pi * (r * Real.sqrt 2)) ^ (1 / 2 : ℝ) =
        (2 * Real.pi * Real.sqrt 2) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) by
        rw [show 2 * Real.pi * (r * Real.sqrt 2) = (2 * Real.pi * Real.sqrt 2) * r by ring,
          Real.mul_rpow (by positivity) hr0.le],
      show (r * Real.sqrt 2 / 2) ^ ν = (Real.sqrt 2 / 2) ^ ν * r ^ ν by
        rw [show r * Real.sqrt 2 / 2 = (Real.sqrt 2 / 2) * r by ring,
          Real.mul_rpow (by positivity) hr0.le]]
    have hr_u : r ^ (1 / 2 : ℝ) * r ^ ν = u ^ (ν / 2 + 1 / 4) := by
      rw [← Real.rpow_add hr0, show r = u ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow u,
        ← Real.rpow_mul hu0.le]; congr 1; ring
    dsimp only [K₀]
    linear_combination (2 * Real.pi * Real.sqrt 2) ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2) ^ ν *
      Real.exp (-Real.sqrt u) * ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖ * hr_u
  have hF_pos : 0 < ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖ := by
    rw [norm_pos_iff, show I * (u : ℂ) / 2 = I * ((u / 2 : ℝ) : ℂ) by push_cast; ring]
    exact regularizedHGFun_zero_singleton_I_mul_ne_zero hν (u / 2)
  have hlow := hg_lower r hr1
  rw [hg_norm_eq] at hlow
  have hG_norm : ‖Gamma ((ν : ℂ) + 1)‖ = Real.Gamma (ν + 1) := by
    rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg hGν.le]
  rw [norm_inv, norm_mul, hG_norm, ← one_div, div_le_iff₀ (mul_pos hGν hF_pos)]
  have hle : c₀ * Real.Gamma (ν + 1) ≤
      (K₀ * u ^ (ν / 2 + 1 / 4) * Real.exp (-Real.sqrt u)) *
        (Real.Gamma (ν + 1) * ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖) := by
    calc c₀ * Real.Gamma (ν + 1)
        ≤ K₀ * u ^ (ν / 2 + 1 / 4) * Real.exp (-Real.sqrt u) *
            ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖ * Real.Gamma (ν + 1) :=
          mul_le_mul_of_nonneg_right hlow hGν.le
      _ = (K₀ * u ^ (ν / 2 + 1 / 4) * Real.exp (-Real.sqrt u)) *
            (Real.Gamma (ν + 1) * ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖) := by ring
  rw [show K₀ / (c₀ * Real.Gamma (ν + 1)) * u ^ (ν / 2 + 1 / 4) * Real.exp (-Real.sqrt u) *
      (Real.Gamma (ν + 1) * ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖) =
      (K₀ * u ^ (ν / 2 + 1 / 4) * Real.exp (-Real.sqrt u)) *
        (Real.Gamma (ν + 1) * ‖regularizedHGFun 0 {(ν : ℂ) + 1} (I * (u : ℂ) / 2)‖) /
        (c₀ * Real.Gamma (ν + 1)) by ring]
  exact (one_le_div (mul_pos hc₀ hGν)).mpr hle

/-! ### Explicit half-integer closed form and right-half-plane sharpness witnesses -/

/-- Exact closed form for `Complex.besselI (1 / 2)` at every nonzero `z : ℂ`:
`I_{1/2}(z) = (2 * (z / 2) ^ (1 / 2) / (√π * z)) * sinh z`. -/
theorem besselI_one_half {z : ℂ} (hz : z ≠ 0) :
    besselI ((1 / 2 : ℝ) : ℂ) z =
      2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℂ) * z) * sinh z := by
  have hsinh_sum : HasSum (fun j : ℕ ↦ z ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) (sinh z) := by
    have hsin := hasSum_sin (z * I)
    have hmul := hsin.mul_left (-I)
    have hval : -I * sin (z * I) = sinh z := by
      rw [sin_mul_I]; ring_nf; rw [I_sq]; ring
    rw [hval] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    have hIpow : -I * ((-1 : ℂ) ^ j * (z * I) ^ (2 * j + 1)) = z ^ (2 * j + 1) := by
      rw [mul_pow, pow_succ I (2 * j), pow_mul I 2 j, I_sq]
      have h1 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
      calc -I * ((-1 : ℂ) ^ j * (z ^ (2 * j + 1) * ((-1 : ℂ) ^ j * I)))
          = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (-(I * I)) * z ^ (2 * j + 1) := by ring
        _ = z ^ (2 * j + 1) := by rw [h1, I_mul_I]; ring
    rw [← mul_div_assoc, hIpow]
  refine (hasSum_besselI ((1 / 2 : ℝ) : ℂ) z).unique
    ((hsinh_sum.mul_left (2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * z))).congr_fun fun j ↦ ?_)
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hpow : (z / 2) ^ (2 * (j : ℂ) + ((1 / 2 : ℝ) : ℂ)) =
      (z / 2) ^ ((1 / 2 : ℝ) : ℂ) * (z ^ (2 * j) / ((4 : ℝ) ^ j : ℂ)) := by
    rw [show 2 * (j : ℂ) + ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((2 * j : ℕ) : ℂ) by
        push_cast; ring,
      cpow_add _ _ hz2, cpow_natCast, div_pow, show (2 : ℂ) ^ (2 * j) = ((4 : ℝ) ^ j : ℂ) by
        rw [pow_mul]; push_cast; norm_num]
  have hgam : Gamma ((j : ℂ) + ((1 / 2 : ℝ) : ℂ) + 1) =
      (((2 * j + 1).factorial : ℂ) / (2 * ((4 : ℝ) ^ j : ℂ) * (j.factorial : ℂ))) *
        (Real.sqrt Real.pi : ℂ) := by
    have hr := Real.Gamma_nat_add_half_eq_factorial (j + 1)
    have hfac : ((2 * (j + 1)).factorial : ℝ) =
        2 * ((j + 1 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hreal : Real.Gamma ((j : ℝ) + 1 / 2 + 1) =
        ((2 * j + 1).factorial : ℝ) / (2 * (4 : ℝ) ^ j * (j.factorial : ℝ)) *
          Real.sqrt Real.pi := by
      rw [show (j : ℝ) + 1 / 2 + 1 = ((j + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring, hr, hfac,
        hfac1, pow_succ]
      have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have h2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h1, h2, h4]; ring
    rw [show (j : ℂ) + ((1 / 2 : ℝ) : ℂ) + 1 = (((j : ℝ) + 1 / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      Gamma_ofReal, hreal]
    push_cast; rfl
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h2jf : ((2 * j + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * j + 1).factorial_ne_zero
  have h4 : ((4 : ℝ) ^ j : ℂ) ≠ 0 := by norm_num
  rw [hpow, hgam, pow_succ]
  field_simp [hz, hpi, hjf, h2jf, h4]

/-- Exact normalized half-integer witness: for every nonzero `z : ℂ`,
`(2 * π * z) ^ (1 / 2) * exp (-z) * I_{1/2}(z) = 1 - exp (-2 * z)`.
In particular, along `w = 1 + I` the product equals `1 - exp (-2 * r * (1 + I)) → 1`, whereas
along `w = -1` it equals `1 - exp (2 * r)`. -/
theorem cpow_half_mul_cexp_neg_mul_besselI_one_half {z : ℂ} (hz : z ≠ 0) :
    ((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) * exp (-z) * besselI ((1 / 2 : ℝ) : ℂ) z =
      1 - exp (-2 * z) := by
  rw [besselI_one_half hz, Complex.sinh]
  have hcpow_prod : ((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) *
      ((z / 2) ^ ((1 / 2 : ℝ) : ℂ)) = (Real.sqrt Real.pi : ℂ) * z := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [show 2 * (Real.pi : ℂ) * z = ((2 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
      show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
      ofReal_mul_cpow h2pi_pos.le, ofReal_mul_cpow hhalf_pos.le,
      ← ofReal_cpow h2pi_pos.le, ← ofReal_cpow hhalf_pos.le]
    have hreal : (2 * Real.pi) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi := by
      rw [← Real.mul_rpow h2pi_pos.le hhalf_pos.le,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sqrt_eq_rpow]
    have hz_half : z ^ ((1 / 2 : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) = z := by
      rw [← cpow_add _ _ hz]; norm_num
    calc (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
          ((((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ))
        = ((((2 * Real.pi) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            (z ^ ((1 / 2 : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ)) := by push_cast; ring
      _ = (Real.sqrt Real.pi : ℂ) * z := by rw [hreal, hz_half]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : exp (-z) * (exp z - exp (-z)) = 1 - exp (-2 * z) := by
    rw [mul_sub, ← exp_add, ← exp_add, neg_add_cancel, exp_zero]; congr 2; ring
  calc ((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) * exp (-z) *
        (2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℂ) * z) *
          ((exp z - exp (-z)) / 2))
      = (((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) * ((z / 2) ^ ((1 / 2 : ℝ) : ℂ))) /
          ((Real.sqrt Real.pi : ℂ) * z) * (exp (-z) * (exp z - exp (-z))) := by ring
    _ = 1 - exp (-2 * z) := by rw [hcpow_prod, div_self (mul_ne_zero hpi hz), one_mul, hexp]

/-- Sharpness witness for `0 < w.re` in `tendsto_cpow_half_mul_cexp_neg_mul_besselI`: along the
negative real ray `w = -1`, the normalized half-integer product equals `1 - exp (2 * r)` and does
not tend to `1` as `r → ∞`. -/
theorem not_tendsto_cpow_half_mul_cexp_neg_mul_besselI_neg_one :
    ¬ Tendsto (fun r : ℝ ↦ ((2 * (Real.pi : ℂ) * ((r : ℂ) * (-1))) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * (-1))) * besselI ((1 / 2 : ℝ) : ℂ) ((r : ℂ) * (-1)))
      atTop (𝓝 1) := by
  intro hlim
  have hsub : Tendsto (fun r : ℝ ↦ ‖(1 : ℂ) - exp (2 * (r : ℂ))‖) atTop (𝓝 1) := by
    have hnorm : Tendsto (fun r : ℝ ↦
        ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * (-1))) ^ ((1 / 2 : ℝ) : ℂ)) *
          exp (-((r : ℂ) * (-1))) * besselI ((1 / 2 : ℝ) : ℂ) ((r : ℂ) * (-1))‖) atTop (𝓝 1) := by
      simpa using hlim.norm
    refine hnorm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrz : (r : ℂ) * (-1) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (by norm_num)
    rw [cpow_half_mul_cexp_neg_mul_besselI_one_half hrz]
    congr 2; ring_nf
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hsub.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let r₀ : ℝ := max R 2
  have hlt : ‖(1 : ℂ) - exp (2 * (r₀ : ℂ))‖ < 2 := hR r₀ (le_max_left R 2)
  have hge : (3 : ℝ) ≤ Real.exp (2 * r₀) := by
    have h1 : (2 : ℝ) ≤ r₀ := le_max_right R 2
    have := Real.add_one_le_exp (2 * r₀)
    linarith
  have hnorm_ge : 2 ≤ ‖(1 : ℂ) - exp (2 * (r₀ : ℂ))‖ := by
    have hreal : (1 : ℂ) - exp (2 * (r₀ : ℂ)) = ((1 - Real.exp (2 * r₀) : ℝ) : ℂ) := by
      rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_exp, ofReal_sub, ofReal_one]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  linarith

end Complex

end
