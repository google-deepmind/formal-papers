module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Bessel.I
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic

/-!
# Sector Asymptotics and Laplace Integral Representation for `Complex.besselI 0`

Laplace-type integral representation on `[0, 4]` for `Complex.besselI 0 (2 * z)` and uniform
sector asymptotic error bounds in `{z : ℂ | c * ‖z‖ ≤ z.re}` (`0 < c`, `1 ≤ ‖z‖`) for the
order-zero modified Bessel function `Complex.besselI 0`:

1. **Order-zero Laplace integral on `[0, 4]`**: interval integrability of
   `y ↦ exp (-z * y) / √(y * (4 - y))` on `[0, 4]` and the exact change-of-variables identity
   `I_0(2 * z) = π⁻¹ * exp (2 * z) * ∫ y in 0..4, exp (-z * y) / √(y * (4 - y))` obtained from
   Parseval's integral via `y = 2 * (1 - cos θ)` on `(0, π)`.
2. **Uniform sector error estimate for the Laplace integral**: for every `c > 0`, splitting
   `(0, ∞) = (0, 2] ∪ (2, 4] ∪ (4, ∞)` and comparing against `(1 / 2) * ∫_{Ioi 0} y^{-1/2} e^{-z y}`
   gives `‖I_lap(z) - √π / (2 * z ^ (1 / 2))‖ ≤ C * ‖z‖ ^ (-3 / 2)` uniformly for `c * ‖z‖ ≤ z.re`
   and `1 ≤ ‖z‖`.
3. **Uniform sector asymptotics for `Complex.besselI 0`**: uniform bounds
   `‖I_0(2 * z) - exp (2 * z) / (4 * π * z) ^ (1 / 2)‖ ≤ C * ‖exp (2 * z)‖ * ‖z‖ ^ (-3 / 2)` and
   `‖I_0(z) - exp z / (2 * π * z) ^ (1 / 2)‖ ≤ C * ‖exp z‖ * ‖z‖ ^ (-3 / 2)` across every closed
   sector `{z : ℂ | c * ‖z‖ ≤ z.re}` (`0 < c`, `1 ≤ ‖z‖`).
4. **Base-case and sharpness witnesses**: exact evaluation `I_lap(0) = π` and failure of the
   uniform right-half-plane sector asymptotic along the negative real axis `z = -r`.

## Main declarations

* `Complex.intervalIntegrable_laplaceBesselI0`, `Complex.besselI_zero_two_mul_eq_integral`:
  integrability and Laplace-type `[0, 4]` integral representation for `I_0(2 * z)`.
* `Complex.exists_norm_integral_laplaceBesselI0_sub_le_sector`: uniform `O(‖z‖ ^ (-3 / 2))` sector
  bound for the Laplace integral.
* `Complex.exists_norm_besselI_zero_two_mul_sub_le_sector`,
  `Complex.exists_norm_besselI_zero_sub_le_sector`: uniform sector asymptotics for `I_0(2 * z)`
  and `I_0(z)`.
* `Complex.integral_laplaceBesselI0_zero`,
  `Complex.not_exists_norm_besselI_zero_sub_le_neg_real`: zero-argument evaluation and negative
  real-axis sharpness witness under standard Lean axioms.

## References

* Miklos Bona, Ovidiu Costin, Boris Pittel, *The likely maximum size of twin subtrees in a large
  random tree*, arXiv:2312.01190 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Real

namespace Complex

/-! ### Order-zero Laplace integral representation on `[0, 4]` -/

/-- Interval integrability of the order-zero Laplace-type modified Bessel integrand
`y ↦ exp (-z * y) / √(y * (4 - y))` on `[0, 4]` for every `z : ℂ`. -/
theorem intervalIntegrable_laplaceBesselI0 (z : ℂ) :
    IntervalIntegrable
      (fun y : ℝ ↦ exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) volume 0 4 := by
  have hw_real : IntervalIntegrable (fun y : ℝ ↦ 1 / Real.sqrt (y * (4 - y))) volume 0 4 := by
    simpa only [sub_zero] using
      TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
  have hw_c : IntervalIntegrable
      (fun y : ℝ ↦ ((1 / Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) volume 0 4 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hw_real).ofReal
  have hmul : IntervalIntegrable
      (fun y : ℝ ↦ exp (-z * (y : ℂ)) * ((1 / Real.sqrt (y * (4 - y)) : ℝ) : ℂ))
      volume 0 4 :=
    hw_c.continuousOn_mul (by fun_prop : Continuous fun y : ℝ ↦ exp (-z * (y : ℂ))).continuousOn
  have heq : (fun y : ℝ ↦ exp (-z * (y : ℂ)) * ((1 / Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) =
      fun y : ℝ ↦ exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ) := by
    ext y
    push_cast
    ring
  rwa [heq] at hmul

/-- Laplace-type integral representation for `Complex.besselI 0 (2 * z)` on `[0, 4]`:
`I_0(2 z) = π⁻¹ * exp (2 z) * ∫ y in 0..4, exp (-z * y) / √(y * (4 - y))`. -/
theorem besselI_zero_two_mul_eq_integral (z : ℂ) :
    besselI 0 (2 * z) = (Real.pi : ℂ)⁻¹ * exp (2 * z) *
      ∫ y in (0 : ℝ)..4, exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ) := by
  rw [besselI_zero_eq_integral (2 * z)]
  have hpull : ∫ θ in (0 : ℝ)..Real.pi, exp ((2 * z) * cos (θ : ℂ)) =
      exp (2 * z) *
        ∫ θ in (0 : ℝ)..Real.pi, exp (-z * ((2 * (1 - Real.cos θ) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← exp_add, ← ofReal_cos]
    congr 1
    push_cast
    ring
  rw [hpull, one_div, mul_assoc]
  congr 2
  let φ : ℝ → ℝ := fun θ ↦ 2 * (1 - Real.cos θ)
  have hφ_img : φ '' Ioo 0 Real.pi = Ioo 0 4 := by
    ext y
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
      have hgt : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using
          Real.strictAntiOn_cos ⟨h0.le, hπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hπ
      have hlt : Real.cos θ < 1 := by
        simpa [Real.cos_zero] using
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hπ.le⟩ h0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy4⟩
      refine ⟨Real.arccos (1 - y / 2), ?_, ?_⟩
      · exact ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩
      · rw [Real.cos_arccos (by linarith) (by linarith)]
        ring
  have hφ_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt φ (2 * Real.sin θ) (Ioo 0 Real.pi) θ := fun θ _ ↦ by
    have h := (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul 2)
    convert h.hasDerivWithinAt using 1
    ring
  have hφ_inj : InjOn φ (Ioo 0 Real.pi) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by dsimp [φ] at heq; linarith
    exact Real.strictAntiOn_cos.injOn ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ hcos
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hφ_deriv hφ_inj
    (fun y : ℝ ↦ exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ))
  rw [hφ_img] at hsub
  have hrhs : ∫ θ in Ioo (0 : ℝ) Real.pi, |2 * Real.sin θ| •
        (exp (-z * (φ θ : ℂ)) / ((Real.sqrt (φ θ * (4 - φ θ)) : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..Real.pi, exp (-z * (φ θ : ℂ)) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    have hsq : φ θ * (4 - φ θ) = (2 * Real.sin θ) ^ 2 := by
      dsimp [φ]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsqrt : Real.sqrt (φ θ * (4 - φ θ)) = 2 * Real.sin θ := by
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hsin_ne : ((2 * Real.sin θ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (by positivity)
    rw [Complex.real_smul, abs_of_pos (by positivity : 0 < 2 * Real.sin θ), hsqrt,
      mul_div_cancel₀ _ hsin_ne]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
    integral_Ioc_eq_integral_Ioo, hsub, hrhs]

/-! ### Uniform sector asymptotic for the `[0, 4]` Laplace integral -/

private lemma integral_Ioi_exp_neg_mul_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-b * t) * t ^ (a - 1) = Real.Gamma a / b ^ a := by
  have hc := integral_cexp_neg_mul_rpow_Ioi ha (w := (b : ℂ)) (by simpa using hb)
  have hlhs : ∫ t in Ioi (0 : ℝ), exp (-(b : ℂ) * (t : ℂ)) * ((t ^ (a - 1) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-b * t) * t ^ (a - 1) : ℝ) : ℂ) := by
    calc ∫ t in Ioi (0 : ℝ), exp (-(b : ℂ) * (t : ℂ)) * ((t ^ (a - 1) : ℝ) : ℂ)
        = ∫ t in Ioi (0 : ℝ), ((Real.exp (-b * t) * t ^ (a - 1) : ℝ) : ℂ) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul]
      _ = ((∫ t in Ioi (0 : ℝ), Real.exp (-b * t) * t ^ (a - 1) : ℝ) : ℂ) := integral_ofReal
  have hrhs : Gamma (a : ℂ) / (b : ℂ) ^ (a : ℂ) = ((Real.Gamma a / b ^ a : ℝ) : ℂ) := by
    rw [Gamma_ofReal, ← ofReal_cpow hb.le, ofReal_div]
  exact ofReal_inj.mp (hlhs.symm.trans (hc.trans hrhs))

private lemma integrableOn_real_exp_neg_mul_rpow_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-b * y) * y ^ (a - 1)) (Ioi 0) := by
  have hG := Real.GammaIntegral_convergent ha
  have hcomp : IntegrableOn (fun y : ℝ ↦ Real.exp (-(b * y)) * (b * y) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1)) (c := 0) hb).mpr (by simpa using hG)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (-(a - 1)))) (fun y hy ↦ ?_)
    measurableSet_Ioi
  rw [mem_Ioi] at hy
  rw [Real.mul_rpow hb.le hy.le, neg_mul]
  have hbr : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  linear_combination Real.exp (-(b * y)) * y ^ (a - 1) * hbr

private lemma integrableOn_cexp_neg_mul_rpow_half_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ ↦ exp (-z * (y : ℂ)) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (Ioi 0) := by
  have hreal : IntegrableOn (fun y : ℝ ↦ Real.exp (-z.re * y) * y ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
    simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using
      integrableOn_real_exp_neg_mul_rpow_Ioi (a := 1 / 2) (b := z.re) (by norm_num) hz
  have hcont : ContinuousOn
      (fun y : ℝ ↦ exp (-z * (y : ℂ)) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (Ioi 0) := by
    refine (by fun_prop : Continuous fun y : ℝ ↦ exp (-z * (y : ℂ))).continuousOn.mul ?_
    exact continuous_ofReal.continuousOn.comp
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne') (mapsTo_univ _ _)
  refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [mem_Ioi] at hy
  rw [norm_mul, Complex.norm_exp, show (-z * (y : ℂ)).re = -z.re * y by simp,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]

private lemma laplace_main_term_eq {z : ℂ} (hz : 0 < z.re) :
    (2 : ℂ)⁻¹ * ∫ y in Ioi (0 : ℝ), exp (-z * (y : ℂ)) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ)) := by
  have hint := integral_cexp_neg_mul_rpow_Ioi (a := 1 / 2) (by norm_num) hz
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hint
  have hG : Gamma ((1 / 2 : ℝ) : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, Gamma_one_half_eq,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  rw [hint, hG]
  ring

/-- Uniform sector asymptotic error bound for the order-zero modified Bessel Laplace integral on
`[0, 4]`: for every `c > 0`, there exists `C > 0` such that for all `z : ℂ` with
`c * ‖z‖ ≤ z.re` and `1 ≤ ‖z‖`,
`‖(∫ y in 0..4, exp (-z * y) / √(y * (4 - y))) - √π / (2 * z ^ (1 / 2))‖ ≤ C * ‖z‖ ^ (-3 / 2)`. -/
theorem exists_norm_integral_laplaceBesselI0_sub_le_sector {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ z : ℂ, c * ‖z‖ ≤ z.re → 1 ≤ ‖z‖ →
      ‖(∫ y in (0 : ℝ)..4, exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) -
          (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ ≤
        C * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  let C₁ : ℝ := 1 / 4 * Real.Gamma (3 / 2) * c ^ (-(3 / 2 : ℝ))
  let C₂ : ℝ := (Real.pi + 1 + c⁻¹) * (2 * c ^ 2)⁻¹
  refine ⟨C₁ + C₂, by positivity, fun z hre hnorm ↦ ?_⟩
  have hz_pos : 0 < z.re := by nlinarith
  have hcz_le : c ≤ z.re := by nlinarith
  let F : ℝ → ℂ := fun y ↦ exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun y ↦
    (2 : ℂ)⁻¹ * (exp (-z * (y : ℂ)) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
  have hF_04 : IntegrableOn F (Ioc 0 4) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegrable_laplaceBesselI0 z)
  have hF_02 : IntegrableOn F (Ioc 0 2) := hF_04.mono_set (Ioc_subset_Ioc_right (by norm_num))
  have hF_24 : IntegrableOn F (Ioc 2 4) := hF_04.mono_set (Ioc_subset_Ioc_left (by norm_num))
  have hG_Ioi : IntegrableOn G (Ioi 0) :=
    (integrableOn_cexp_neg_mul_rpow_half_Ioi hz_pos).const_mul (2 : ℂ)⁻¹
  have hG_04 : IntegrableOn G (Ioc 0 4) := hG_Ioi.mono_set Ioc_subset_Ioi_self
  have hG_02 : IntegrableOn G (Ioc 0 2) := hG_Ioi.mono_set Ioc_subset_Ioi_self
  have hG_24 : IntegrableOn G (Ioc 2 4) :=
    hG_Ioi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))
  have hG_4 : IntegrableOn G (Ioi 4) := hG_Ioi.mono_set (Ioi_subset_Ioi (by norm_num))
  have hF_split : ∫ y in (0 : ℝ)..4, F y =
      (∫ y in Ioc 0 2, F y) + ∫ y in Ioc 2 4, F y := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hF_02 hF_24]
  have hG_split : ∫ y in Ioi (0 : ℝ), G y =
      (∫ y in Ioc 0 2, G y) + (∫ y in Ioc 2 4, G y) + ∫ y in Ioi 4, G y := by
    have h04 : ∫ y in Ioi (0 : ℝ), G y = (∫ y in Ioc 0 4, G y) + ∫ y in Ioi 4, G y := by
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 4),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hG_04 hG_4]
    have h024 : ∫ y in Ioc (0 : ℝ) 4, G y = (∫ y in Ioc 0 2, G y) + ∫ y in Ioc 2 4, G y := by
      rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hG_02 hG_24]
    rw [h04, h024]
  have hmain : (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ)) =
      ∫ y in Ioi (0 : ℝ), G y := by
    rw [← laplace_main_term_eq hz_pos, ← integral_const_mul]
  have hdiff_eq : (∫ y in (0 : ℝ)..4, F y) - (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ)) =
      (∫ y in Ioc 0 2, (F y - G y)) + (∫ y in Ioc 2 4, F y) -
        (∫ y in Ioc 2 4, G y) - ∫ y in Ioi 4, G y := by
    rw [hF_split, hmain, hG_split, integral_sub hF_02 hG_02]
    ring
  have htri : ‖(∫ y in (0 : ℝ)..4, F y) -
        (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ ≤
      ‖∫ y in Ioc 0 2, (F y - G y)‖ + ‖∫ y in Ioc 2 4, F y‖ +
        ‖∫ y in Ioc 2 4, G y‖ + ‖∫ y in Ioi 4, G y‖ := by
    rw [hdiff_eq]
    calc ‖(∫ y in Ioc 0 2, (F y - G y)) + (∫ y in Ioc 2 4, F y) -
            (∫ y in Ioc 2 4, G y) - ∫ y in Ioi 4, G y‖
        ≤ ‖(∫ y in Ioc 0 2, (F y - G y)) + (∫ y in Ioc 2 4, F y) -
            ∫ y in Ioc 2 4, G y‖ + ‖∫ y in Ioi 4, G y‖ := norm_sub_le _ _
      _ ≤ ‖(∫ y in Ioc 0 2, (F y - G y)) + ∫ y in Ioc 2 4, F y‖ +
            ‖∫ y in Ioc 2 4, G y‖ + ‖∫ y in Ioi 4, G y‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖∫ y in Ioc 0 2, (F y - G y)‖ + ‖∫ y in Ioc 2 4, F y‖ +
            ‖∫ y in Ioc 2 4, G y‖ + ‖∫ y in Ioi 4, G y‖ := by
          gcongr; exact norm_add_le _ _
  -- Bound 1: `Ioc 0 2`
  have hbd1 : ‖∫ y in Ioc 0 2, (F y - G y)‖ ≤ C₁ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
    let M₁ : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * (Real.exp (-z.re * y) * y ^ ((3 / 2 : ℝ) - 1))
    have hM₁_Ioi : IntegrableOn M₁ (Ioi 0) :=
      (integrableOn_real_exp_neg_mul_rpow_Ioi (a := 3 / 2) (b := z.re)
        (by norm_num) hz_pos).const_mul (1 / 4)
    have hM₁_02 : IntegrableOn M₁ (Ioc 0 2) := hM₁_Ioi.mono_set Ioc_subset_Ioi_self
    have hpt1 : ∀ y ∈ Ioc (0 : ℝ) 2, ‖F y - G y‖ ≤ M₁ y := fun y hy ↦ by
      have hy0 : 0 < y := hy.1
      have h4y : 0 < 4 - y := by linarith [hy.2]
      have hsq_eq : (Real.sqrt (y * (4 - y)))⁻¹ - (2 * Real.sqrt y)⁻¹ =
          Real.sqrt y / (2 * Real.sqrt (4 - y) * (2 + Real.sqrt (4 - y))) := by
        have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
        have hs4 : Real.sqrt (4 - y) ≠ 0 := (Real.sqrt_pos.mpr h4y).ne'
        have h2s : 2 + Real.sqrt (4 - y) ≠ 0 := by positivity
        rw [Real.sqrt_mul hy0.le]
        field_simp [hsy, hs4, h2s]
        rw [show (2 - Real.sqrt (4 - y)) * (2 + Real.sqrt (4 - y)) =
            4 - Real.sqrt (4 - y) * Real.sqrt (4 - y) by ring,
          Real.mul_self_sqrt h4y.le, Real.sq_sqrt hy0.le]
        ring
      have hs4_ge : 1 ≤ Real.sqrt (4 - y) := by
        simpa using Real.sqrt_le_sqrt (by linarith [hy.2] : (1 : ℝ) ≤ 4 - y)
      have hdenom_ge : 4 ≤ 2 * Real.sqrt (4 - y) * (2 + Real.sqrt (4 - y)) := by
        nlinarith [Real.sqrt_nonneg (4 - y)]
      have hdiff_nn : 0 ≤ (Real.sqrt (y * (4 - y)))⁻¹ - (2 * Real.sqrt y)⁻¹ := by
        rw [hsq_eq]; positivity
      have hdiff_le :
          (Real.sqrt (y * (4 - y)))⁻¹ - (2 * Real.sqrt y)⁻¹ ≤ (1 / 4 : ℝ) * Real.sqrt y := by
        rw [hsq_eq, show (1 / 4 : ℝ) * Real.sqrt y = Real.sqrt y / 4 by ring]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg y) (by norm_num) hdenom_ge
      have hFG : F y - G y = exp (-z * (y : ℂ)) *
          (((Real.sqrt (y * (4 - y)))⁻¹ - (2 * Real.sqrt y)⁻¹ : ℝ) : ℂ) := by
        dsimp [F, G]
        rw [Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow]
        push_cast
        ring
      rw [hFG, norm_mul, Complex.norm_exp, show (-z * (y : ℂ)).re = -z.re * y by simp,
        Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      have hsqrt_rpow : Real.sqrt y = y ^ ((3 / 2 : ℝ) - 1) := by
        rw [Real.sqrt_eq_rpow]; congr 1; norm_num
      calc Real.exp (-z.re * y) * ((Real.sqrt (y * (4 - y)))⁻¹ - (2 * Real.sqrt y)⁻¹)
          ≤ Real.exp (-z.re * y) * ((1 / 4 : ℝ) * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos _).le
        _ = M₁ y := by dsimp [M₁]; rw [hsqrt_rpow]; ring
    have hM₁_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] M₁ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      dsimp [M₁]
      exact mul_nonneg (by norm_num)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp hy).le _))
    have hM₁_val :
        ∫ y in Ioi (0 : ℝ), M₁ y = (1 / 4 * Real.Gamma (3 / 2)) * z.re ^ (-(3 / 2 : ℝ)) := by
      dsimp [M₁]
      rw [integral_const_mul, integral_Ioi_exp_neg_mul_rpow (a := 3 / 2) (b := z.re)
        (by norm_num) hz_pos, Real.rpow_neg hz_pos.le]
      ring
    have hzre_rpow : z.re ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(3 / 2 : ℝ)) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.mul_rpow hc.le (norm_nonneg z)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hre (by norm_num)
    calc ‖∫ y in Ioc 0 2, (F y - G y)‖
        ≤ ∫ y in Ioc 0 2, ‖F y - G y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioc 0 2, M₁ y :=
          setIntegral_mono_on (hF_02.sub hG_02).norm hM₁_02 measurableSet_Ioc hpt1
      _ ≤ ∫ y in Ioi 0, M₁ y :=
          setIntegral_mono_set hM₁_Ioi hM₁_nn Ioc_subset_Ioi_self.eventuallySubset
      _ = (1 / 4 * Real.Gamma (3 / 2)) * z.re ^ (-(3 / 2 : ℝ)) := hM₁_val
      _ ≤ (1 / 4 * Real.Gamma (3 / 2)) * (c ^ (-(3 / 2 : ℝ)) * ‖z‖ ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = C₁ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by dsimp [C₁]; ring
  -- Exponential decay bound `exp (-2 * c * ‖z‖) ≤ (2 * c ^ 2)⁻¹ * ‖z‖ ^ (-3 / 2)`
  have hexp_decay : Real.exp (-2 * c * ‖z‖) ≤ (2 * c ^ 2)⁻¹ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
    have ht_pos : 0 < 2 * c * ‖z‖ := by positivity
    have hpow : (2 * c * ‖z‖) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ Real.exp (2 * c * ‖z‖) :=
      Real.pow_div_factorial_le_exp (2 * c * ‖z‖) ht_pos.le 2
    have hsq_pos : 0 < (2 * c * ‖z‖) ^ 2 / 2 := by positivity
    have hinv : Real.exp (-2 * c * ‖z‖) ≤ ((2 * c * ‖z‖) ^ 2 / 2)⁻¹ := by
      rw [show -2 * c * ‖z‖ = -(2 * c * ‖z‖) by ring, Real.exp_neg]
      exact inv_anti₀ hsq_pos (by simpa using hpow)
    have hrpow : ‖z‖ ^ (-2 : ℝ) ≤ ‖z‖ ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hnorm (by norm_num)
    calc Real.exp (-2 * c * ‖z‖)
        ≤ ((2 * c * ‖z‖) ^ 2 / 2)⁻¹ := hinv
      _ = (2 * c ^ 2)⁻¹ * ‖z‖ ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
            show (‖z‖ ^ (2 : ℤ))⁻¹ = (‖z‖ ^ 2)⁻¹ by norm_cast]
          field_simp [hc.ne', (by positivity : ‖z‖ ≠ 0)]
      _ ≤ (2 * c ^ 2)⁻¹ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by gcongr
  -- Bound 2: `Ioc 2 4` for `F`
  have hbd2 : ‖∫ y in Ioc 2 4, F y‖ ≤ Real.pi * Real.exp (-2 * c * ‖z‖) := by
    let w : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (y * (4 - y))
    have hw_04 : IntegrableOn w (Ioc 0 4) := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp ?_
      simpa only [w, sub_zero] using
        TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
    have hw_24 : IntegrableOn w (Ioc 2 4) := hw_04.mono_set (Ioc_subset_Ioc_left (by norm_num))
    have hw_val : ∫ y in Ioc 0 4, w y = Real.pi := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
      simpa only [w, sub_zero] using
        TauCeti.integral_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4) (by norm_num)
    have hpt2 : ∀ y ∈ Ioc (2 : ℝ) 4, ‖F y‖ ≤ Real.exp (-2 * c * ‖z‖) * w y := fun y hy ↦ by
      have hexp_le : Real.exp (-z.re * y) ≤ Real.exp (-2 * c * ‖z‖) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.1])
      dsimp [F, w]
      rw [norm_div, Complex.norm_exp, show (-z * (y : ℂ)).re = -z.re * y by simp,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, one_div]
      exact mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hw_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 4)] w :=
      Filter.Eventually.of_forall fun y ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _)
    calc ‖∫ y in Ioc 2 4, F y‖
        ≤ ∫ y in Ioc 2 4, ‖F y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioc 2 4, Real.exp (-2 * c * ‖z‖) * w y :=
          setIntegral_mono_on hF_24.norm (hw_24.const_mul _) measurableSet_Ioc hpt2
      _ = Real.exp (-2 * c * ‖z‖) * ∫ y in Ioc 2 4, w y := integral_const_mul _ _
      _ ≤ Real.exp (-2 * c * ‖z‖) * ∫ y in Ioc 0 4, w y :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hw_04 hw_nn (Ioc_subset_Ioc_left (by norm_num)).eventuallySubset)
            (Real.exp_pos _).le
      _ = Real.pi * Real.exp (-2 * c * ‖z‖) := by rw [hw_val, mul_comm]
  -- Bound 3: `Ioc 2 4` for `G`
  have hbd3 : ‖∫ y in Ioc 2 4, G y‖ ≤ Real.exp (-2 * c * ‖z‖) := by
    let B₃ : ℝ := (1 / 2 : ℝ) * Real.exp (-2 * c * ‖z‖)
    have hpt3 : ∀ y ∈ Ioc (2 : ℝ) 4, ‖G y‖ ≤ B₃ := fun y hy ↦ by
      have hy1 : 1 ≤ y := by linarith [hy.1]
      have hy_rpow : y ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
      have hexp_le : Real.exp (-z.re * y) ≤ Real.exp (-2 * c * ‖z‖) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.1])
      dsimp [G, B₃]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_exp,
        show (-z * (y : ℂ)).re = -z.re * y by simp, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)]
      calc (2 : ℝ)⁻¹ * (Real.exp (-z.re * y) * y ^ (-(1 / 2 : ℝ)))
          ≤ (2 : ℝ)⁻¹ * (Real.exp (-2 * c * ‖z‖) * 1) := by
            gcongr
        _ = B₃ := by dsimp [B₃]; ring
    have hvol : (volume (Ioc (2 : ℝ) 4)).toReal = 2 := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    calc ‖∫ y in Ioc 2 4, G y‖
        ≤ ∫ y in Ioc 2 4, ‖G y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc (2 : ℝ) 4, B₃ :=
          setIntegral_mono_on hG_24.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc hpt3
      _ = B₃ * (volume (Ioc (2 : ℝ) 4)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          simp [Measure.real]
      _ = Real.exp (-2 * c * ‖z‖) := by rw [hvol]; dsimp [B₃]; ring
  -- Bound 4: `Ioi 4` for `G`
  have hbd4 : ‖∫ y in Ioi 4, G y‖ ≤ c⁻¹ * Real.exp (-2 * c * ‖z‖) := by
    let M₄ : ℝ → ℝ :=
      fun y ↦ ((1 / 2 : ℝ) * Real.exp (-2 * c * ‖z‖)) * Real.exp (-(c / 2) * y)
    have hexp_Ioi : IntegrableOn (fun y : ℝ ↦ Real.exp (-(c / 2) * y)) (Ioi 0) := by
      simpa only [sub_self, Real.rpow_zero, mul_one] using
        integrableOn_real_exp_neg_mul_rpow_Ioi (a := 1) (b := c / 2) one_pos (half_pos hc)
    have hM₄_Ioi : IntegrableOn M₄ (Ioi 0) :=
      hexp_Ioi.const_mul ((1 / 2 : ℝ) * Real.exp (-2 * c * ‖z‖))
    have hM₄_4 : IntegrableOn M₄ (Ioi 4) := hM₄_Ioi.mono_set (Ioi_subset_Ioi (by norm_num))
    have hpt4 : ∀ y ∈ Ioi (4 : ℝ), ‖G y‖ ≤ M₄ y := fun y hy ↦ by
      have hy4 : 4 < y := mem_Ioi.mp hy
      have hy1 : 1 ≤ y := by linarith
      have hy_rpow : y ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
      have hexp_le : Real.exp (-z.re * y) ≤
          Real.exp (-2 * c * ‖z‖) * Real.exp (-(c / 2) * y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      dsimp [G, M₄]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_exp,
        show (-z * (y : ℂ)).re = -z.re * y by simp, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      calc (2 : ℝ)⁻¹ * (Real.exp (-z.re * y) * y ^ (-(1 / 2 : ℝ)))
          ≤ (2 : ℝ)⁻¹ * ((Real.exp (-2 * c * ‖z‖) * Real.exp (-(c / 2) * y)) * 1) := by
            gcongr
        _ = M₄ y := by dsimp [M₄]; ring
    have hM₄_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] M₄ :=
      Filter.Eventually.of_forall fun y ↦ by dsimp [M₄]; positivity
    have hexp_val : ∫ y in Ioi (0 : ℝ), Real.exp (-(c / 2) * y) = 2 / c := by
      have h := integral_Ioi_exp_neg_mul_rpow (a := 1) (b := c / 2) one_pos (half_pos hc)
      simpa only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, Real.rpow_one, one_div,
        inv_div] using h
    calc ‖∫ y in Ioi 4, G y‖
        ≤ ∫ y in Ioi 4, ‖G y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi 4, M₄ y := setIntegral_mono_on hG_4.norm hM₄_4 measurableSet_Ioi hpt4
      _ ≤ ∫ y in Ioi 0, M₄ y :=
          setIntegral_mono_set hM₄_Ioi hM₄_nn (Ioi_subset_Ioi (by norm_num)).eventuallySubset
      _ = (1 / 2 : ℝ) * Real.exp (-2 * c * ‖z‖) * ∫ y in Ioi (0 : ℝ), Real.exp (-(c / 2) * y) := by
          dsimp [M₄]; rw [← integral_const_mul]
      _ = c⁻¹ * Real.exp (-2 * c * ‖z‖) := by rw [hexp_val]; field_simp [hc.ne']
  calc ‖(∫ y in (0 : ℝ)..4, F y) - (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖
      ≤ ‖∫ y in Ioc 0 2, (F y - G y)‖ + ‖∫ y in Ioc 2 4, F y‖ +
          ‖∫ y in Ioc 2 4, G y‖ + ‖∫ y in Ioi 4, G y‖ := htri
    _ ≤ C₁ * ‖z‖ ^ (-(3 / 2 : ℝ)) + Real.pi * Real.exp (-2 * c * ‖z‖) +
          Real.exp (-2 * c * ‖z‖) + c⁻¹ * Real.exp (-2 * c * ‖z‖) := by gcongr
    _ = C₁ * ‖z‖ ^ (-(3 / 2 : ℝ)) + (Real.pi + 1 + c⁻¹) * Real.exp (-2 * c * ‖z‖) := by ring
    _ ≤ C₁ * ‖z‖ ^ (-(3 / 2 : ℝ)) +
          (Real.pi + 1 + c⁻¹) * ((2 * c ^ 2)⁻¹ * ‖z‖ ^ (-(3 / 2 : ℝ))) := by gcongr
    _ = (C₁ + C₂) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by dsimp [C₂]; ring

/-! ### Uniform sector asymptotics for `Complex.besselI 0` -/

/-- Uniform sector asymptotic error bound for `Complex.besselI 0 (2 * z)`: for every `c > 0`,
there exists `C > 0` such that for all `z : ℂ` with `c * ‖z‖ ≤ z.re` and `1 ≤ ‖z‖`,
`‖I_0(2 * z) - exp (2 * z) / (4 * π * z) ^ (1 / 2)‖ ≤ C * ‖exp (2 * z)‖ * ‖z‖ ^ (-3 / 2)`. -/
theorem exists_norm_besselI_zero_two_mul_sub_le_sector {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ z : ℂ, c * ‖z‖ ≤ z.re → 1 ≤ ‖z‖ →
      ‖besselI 0 (2 * z) - exp (2 * z) / (4 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
        C * ‖exp (2 * z)‖ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_integral_laplaceBesselI0_sub_le_sector hc
  refine ⟨C₀ / Real.pi, by positivity, fun z hre hnorm ↦ ?_⟩
  have h4pi : (4 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ) =
      2 * (Real.sqrt Real.pi : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [show 4 * (Real.pi : ℂ) * z = ((4 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
      ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
      ← ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
    push_cast
    ring
  have hlead :
      (Real.pi : ℂ)⁻¹ * exp (2 * z) * ((Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ))) =
        exp (2 * z) / (4 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ) := by
    have hsq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [h4pi, ← hsq]
    field_simp [hsqrt_ne]
  rw [besselI_zero_two_mul_eq_integral z, ← hlead, ← mul_sub, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi⁻¹ * ‖exp (2 * z)‖ *
        ‖(∫ y in (0 : ℝ)..4, exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) -
          (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖
      ≤ Real.pi⁻¹ * ‖exp (2 * z)‖ * (C₀ * ‖z‖ ^ (-(3 / 2 : ℝ))) := by gcongr; exact hbd z hre hnorm
    _ = C₀ / Real.pi * ‖exp (2 * z)‖ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by ring

/-- Uniform sector asymptotic error bound for `Complex.besselI 0 z`: for every `c > 0`,
there exists `C > 0` such that for all `z : ℂ` with `c * ‖z‖ ≤ z.re` and `1 ≤ ‖z‖`,
`‖I_0(z) - exp z / (2 * π * z) ^ (1 / 2)‖ ≤ C * ‖exp z‖ * ‖z‖ ^ (-3 / 2)`. -/
theorem exists_norm_besselI_zero_sub_le_sector {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ z : ℂ, c * ‖z‖ ≤ z.re → 1 ≤ ‖z‖ →
      ‖besselI 0 z - exp z / (2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
        C * ‖exp z‖ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_besselI_zero_two_mul_sub_le_sector hc
  let C₁ : ℝ := C₀ * (2 : ℝ) ^ (3 / 2 : ℝ)
  let C₂ : ℝ := (1 + (2 * Real.pi) ^ (-(1 / 2 : ℝ))) * (2 : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity) (le_max_left C₁ C₂), fun z hre hnorm ↦ ?_⟩
  by_cases h2 : 2 ≤ ‖z‖
  · have hw_norm : 1 ≤ ‖z / 2‖ := by rw [norm_div, norm_ofNat]; linarith
    have hw_re : c * ‖z / 2‖ ≤ (z / 2).re := by
      rw [norm_div, norm_ofNat, show (z / 2).re = z.re / 2 by simp]
      linarith
    have hstep := hbd (z / 2) hw_re hw_norm
    have hhalf : (‖z‖ / 2) ^ (-(3 / 2 : ℝ)) = ‖z‖ ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
    rw [show 2 * (z / 2) = z by ring,
      show 4 * (Real.pi : ℂ) * (z / 2) = 2 * (Real.pi : ℂ) * z by ring,
      norm_div, norm_ofNat] at hstep
    rw [hhalf] at hstep
    calc ‖besselI 0 z - exp z / (2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)‖
        ≤ C₀ * ‖exp z‖ * (‖z‖ ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ)) := hstep
      _ = C₁ * ‖exp z‖ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by dsimp [C₁]; ring
      _ ≤ max C₁ C₂ * ‖exp z‖ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by gcongr; exact le_max_left _ _
  · have hlt2 : ‖z‖ ≤ 2 := le_of_not_ge h2
    have hz_pos : 0 < z.re := by nlinarith
    have hI_bd : ‖besselI 0 z‖ ≤ ‖exp z‖ := by
      have h := norm_besselI_zero_le_exp_abs_re z
      rwa [abs_of_pos hz_pos, ← Complex.norm_exp] at h
    have hdenom :
        (2 * Real.pi) ^ (1 / 2 : ℝ) ≤ ‖(2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_cpow_real, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hle : 2 * Real.pi ≤ 2 * Real.pi * ‖z‖ := le_mul_of_one_le_right (by positivity) hnorm
      exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
    have hlead_bd : ‖exp z / (2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ‖exp z‖ := by
      rw [norm_div, div_eq_mul_inv, mul_comm, Real.rpow_neg (by positivity)]
      gcongr
    have h1_le : 1 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
      have hpow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖z‖ ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlt2 (by norm_num)
      calc (1 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by gcongr
    calc ‖besselI 0 z - exp z / (2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)‖
        ≤ ‖besselI 0 z‖ + ‖exp z / (2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖exp z‖ + (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ‖exp z‖ := by gcongr
      _ = (1 + (2 * Real.pi) ^ (-(1 / 2 : ℝ))) * ‖exp z‖ * 1 := by ring
      _ ≤ (1 + (2 * Real.pi) ^ (-(1 / 2 : ℝ))) * ‖exp z‖ *
            ((2 : ℝ) ^ (3 / 2 : ℝ) * ‖z‖ ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = C₂ * ‖exp z‖ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by dsimp [C₂]; ring
      _ ≤ max C₁ C₂ * ‖exp z‖ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by gcongr; exact le_max_right _ _

/-! ### Base-case evaluation and negative real-axis sharpness witness -/

/-- Exact evaluation of the order-zero Laplace integral at `z = 0`:
`∫ y in 0..4, exp (-0 * y) / √(y * (4 - y)) = π`. -/
theorem integral_laplaceBesselI0_zero :
    ∫ y in (0 : ℝ)..4, exp (-(0 : ℂ) * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ) =
      Real.pi := by
  have h := besselI_zero_two_mul_eq_integral 0
  rw [mul_zero, besselI_zero, exp_zero, mul_one] at h
  simp only [↓reduceIte] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h' := congrArg ((Real.pi : ℂ) * ·) h
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at h'
  exact h'.symm

/-- Sharpness witness for the sector condition `c * ‖z‖ ≤ z.re`: no constant `C > 0` makes the
sector asymptotic estimate hold along the negative real ray `z = -r` (`1 ≤ r`). -/
theorem not_exists_norm_besselI_zero_sub_le_neg_real :
    ¬ ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖besselI 0 (-r : ℂ) -
          exp (-r : ℂ) / (2 * (Real.pi : ℂ) * (-r : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
        C * ‖exp (-r : ℂ)‖ * r ^ (-(3 / 2 : ℝ)) := by
  rintro ⟨C, hC, h⟩
  let r : ℝ := max 2 (2 * C)
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr1 : 1 ≤ r := by linarith
  have hrC : 2 * C ≤ r := le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hbd := h r hr1
  have hI_ge : 1 ≤ ‖besselI 0 (-r : ℂ)‖ := by
    rw [besselI_zero_neg, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl,
      ← Real.ofReal_besselI_of_nonneg 0 hr0.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.besselI_zero_left_pos r)]
    exact Real.one_le_besselI_zero_left r
  have hexp_norm : ‖exp (-r : ℂ)‖ = Real.exp (-r) := by
    rw [Complex.norm_exp]; simp
  have hexp_le : Real.exp (-r) ≤ 1 / 3 := by
    have h1 : 3 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hexp_inv : Real.exp (-r) ≤ r⁻¹ := by
    have h1 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    rw [Real.exp_neg]
    exact inv_anti₀ hr0 h1
  have hdenom_ge : 1 ≤ ‖(2 * (Real.pi : ℂ) * (-r : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_cpow_real, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    have hge1 : 1 ≤ 2 * Real.pi * r := by nlinarith [Real.two_le_pi]
    exact Real.one_le_rpow hge1 (by norm_num)
  have hlead_le : ‖exp (-r : ℂ) / (2 * (Real.pi : ℂ) * (-r : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤
      1 / 3 := by
    rw [norm_div, hexp_norm]
    calc Real.exp (-r) / ‖(2 * (Real.pi : ℂ) * (-r : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)‖
        ≤ Real.exp (-r) / 1 := by gcongr
      _ = Real.exp (-r) := div_one _
      _ ≤ 1 / 3 := hexp_le
  have hlhs_ge : (2 / 3 : ℝ) ≤
      ‖besselI 0 (-r : ℂ) - exp (-r : ℂ) / (2 * (Real.pi : ℂ) * (-r : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)‖ := by
    have hrev := norm_sub_norm_le (besselI 0 (-r : ℂ))
      (exp (-r : ℂ) / (2 * (Real.pi : ℂ) * (-r : ℂ)) ^ ((1 / 2 : ℝ) : ℂ))
    linarith
  have hrhs_le : C * ‖exp (-r : ℂ)‖ * r ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
    have hrpow : r ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
    rw [hexp_norm]
    calc C * Real.exp (-r) * r ^ (-(3 / 2 : ℝ))
        ≤ C * r⁻¹ * 1 := by gcongr
      _ = C / r := by ring
      _ ≤ C / (2 * C) := div_le_div_of_nonneg_left hC.le (by positivity) hrC
      _ = 1 / 2 := by field_simp [hC.ne']
  linarith

end Complex

end
