module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Complex-Order Poisson Integral and Right-Half-Plane Hankel Ray Asymptotic for `besselI`

Laplace--Poisson integral representation and leading right-half-plane Hankel ray asymptotic for
`Complex.besselI ν z` at arbitrary complex order `ν : ℂ`.

## Main declarations

* `Complex.besselI_eq_poisson_integral_of_re_gt`: complex-order Poisson integral for
  `-1 / 2 < ν.re`.
* `Complex.tendsto_cpow_half_mul_cexp_neg_mul_besselI_complex`: leading ray asymptotic
  `(2 * π * (r * w))^(1/2) * exp (-(r * w)) * I_ν(r * w) → 1` for all `ν : ℂ` and `0 < w.re`.

## References

* Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, R. G. G.
  Amorin, *Quantum motion of a point particle in the presence of the Aharonov--Bohm potential in
  curved space*, arXiv:1502.07151 (2015) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Complex

private lemma ae_Ioo_of_Ioc {a b : ℝ} : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioo a b := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem measurableSet_Ioo

private lemma integrableOn_one_sub_sq_rpow_complex {ν : ℂ} (hν : -1 / 2 < ν.re) :
    IntegrableOn (fun s : ℝ ↦ ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have hreal : IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν.re - 1 / 2)) (Ioo (-1) 1) := by
    have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν.re + 1 / 2) (by linarith)
    rwa [show ν.re + 1 / 2 - 1 = ν.re - 1 / 2 by ring] at h
  have hcont : ContinuousOn (fun s : ℝ ↦ ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioo (-1) 1) :=
    ContinuousOn.cpow_const (by fun_prop) fun s hs ↦
      ofReal_mem_slitPlane.mpr (by nlinarith [hs.1, hs.2])
  refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_cpow_eq_rpow_re_of_pos (by nlinarith [hs.1, hs.2]) _, sub_re, div_ofNat_re, one_re]

private lemma integral_pow_even_mul_one_sub_sq_rpow_complex (j : ℕ) {ν : ℂ}
    (hν : -1 / 2 < ν.re) :
    ∫ s in (-1 : ℝ)..1, (s : ℂ) ^ (2 * j) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) =
      Gamma ((j : ℂ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma ((j : ℂ) + ν + 1) := by
  have ha : 0 < ((j : ℂ) + 1 / 2).re := by
    rw [add_re, natCast_re, div_ofNat_re, one_re]; positivity
  have hb : 0 < (ν + 1 / 2).re := by rw [add_re, div_ofNat_re, one_re]; linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0,
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt hu0.le hu1⟩, Real.sq_sqrt hu0.le⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun u hu v hv huv ↦ by nlinarith [sq_nonneg (u - v), hu.1, hv.1])
    (fun u : ℝ ↦ (u : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) * (1 - (u : ℂ)) ^ (ν + 1 / 2 - 1))
  rw [hsq_img, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    show ∫ x : ℝ in 0..1, (x : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) * (1 - (x : ℂ)) ^ (ν + 1 / 2 - 1) =
      betaIntegral ((j : ℂ) + 1 / 2) (ν + 1 / 2) from rfl,
    betaIntegral_eq_Gamma_mul_div _ _ ha hb,
    show (j : ℂ) + 1 / 2 + (ν + 1 / 2) = (j : ℂ) + ν + 1 by ring] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        (((t ^ 2 : ℝ) : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) *
          (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (ν + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (2 * j) * (((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hpow : (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ ((j : ℂ) - 1 / 2) = (t : ℂ) ^ (2 * j) := by
      have hlog : log ((t ^ 2 : ℝ) : ℂ) = 2 * log (t : ℂ) := by
        rw [← ofReal_log (sq_nonneg t), Real.log_pow, ← ofReal_log ht0.le]; push_cast; ring
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 ht0.ne')), hlog,
        show 2 * log (t : ℂ) * ((j : ℂ) - 1 / 2) = log (t : ℂ) * (((2 * j : ℕ) : ℂ) - 1) by
          push_cast; ring, ← cpow_def_of_ne_zero ht_ne]
      conv_rhs => rw [← cpow_natCast (t : ℂ) (2 * j),
        show ((2 * j : ℕ) : ℂ) = 1 + (((2 * j : ℕ) : ℂ) - 1) by ring, cpow_add _ _ ht_ne, cpow_one]
    rw [real_smul, abs_of_pos (by simp [ht0]),
      show (1 - ((t ^ 2 : ℝ) : ℂ)) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (j : ℂ) + 1 / 2 - 1 = (j : ℂ) - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    push_cast; push_cast at hpow; rw [pow_one]
    linear_combination 2 * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * hpow
  rw [hcongr] at hsub
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (2 * j) * (((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))
  have hw := integrableOn_one_sub_sq_rpow_complex hν
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 (hw.norm.mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ (2 * j)).aestronglyMeasurable.mul
        hw.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le])))
      (hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)),
    hsym, ← two_mul, hsub]

private lemma integral_pow_odd_mul_one_sub_sq_rpow_complex (j : ℕ) (ν : ℂ) :
    ∫ s in (-1 : ℝ)..1, (s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun s : ℝ ↦ (s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)))
  have hneg : ∫ s in (-1 : ℝ)..1,
      ((-s : ℝ) : ℂ) ^ (2 * j + 1) * (((1 - (-s) ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) =
      -(∫ s in (-1 : ℝ)..1, (s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [ofReal_neg, neg_sq, pow_succ, pow_mul, neg_sq]; ring
  rw [neg_neg, hneg] at h; exact neg_eq_self.mp h

/-- **Complex Poisson integral representation** for `Complex.besselI` at complex order `ν` with
`-1 / 2 < ν.re` and every `z : ℂ`:
`I_ν(z) = (z / 2)^ν / (Γ(ν + 1/2) * √π) * ∫ s in -1..1, exp (z * s) * (1 - s^2)^(ν - 1/2)`. -/
theorem besselI_eq_poisson_integral_of_re_gt {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselI ν z = (z / 2) ^ ν / (Gamma (ν + 1 / 2) * (Real.sqrt Real.pi : ℂ)) *
      ∫ s in (-1 : ℝ)..1, exp (z * (s : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
  have hw_ioc : IntegrableOn (fun s : ℝ ↦ ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioc (-1) 1) :=
    (integrableOn_one_sub_sq_rpow_complex hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℂ := fun k s ↦
    ((z * (s : ℂ)) ^ k / (k.factorial : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))
  let bound : ℕ → ℝ → ℝ := fun k s ↦
    (‖z‖ ^ k / (k.factorial : ℝ)) * ‖((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)‖
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      (z * (s : ℂ)) ^ k / (k.factorial : ℂ)).aestronglyMeasurable).mul
      hw_ioc.aestronglyMeasurable
  have hF_le (k : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F k s‖ ≤ bound k s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hzs : (‖z‖ * |s|) ^ k ≤ ‖z‖ ^ k := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg s) (abs_le.mpr ⟨hs.1.le, hs.2⟩))
    dsimp only [F, bound]
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    gcongr
  have hbound_int : Integrable (fun s ↦ ∑' k, bound k s) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [show (fun s ↦ ∑' k, bound k s) = fun s ↦
      (∑' k : ℕ, ‖z‖ ^ k / (k.factorial : ℝ)) * ‖((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)‖ from
      funext fun _ ↦ tsum_mul_right]
    exact hw_ioc.norm.const_mul _
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun k ↦ F k s) (exp (z * (s : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))) :=
    Eventually.of_forall fun s ↦ by
      have hexp : HasSum (fun k : ℕ ↦ (z * (s : ℂ)) ^ k / (k.factorial : ℂ))
          (exp (z * (s : ℂ))) := by
        simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * (s : ℂ))
      exact hexp.mul_right _
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun s ↦ (Real.summable_pow_div_factorial ‖z‖).mul_right _)
    hbound_int hlim).mul_left (Gamma (ν + 1 / 2) * (Real.sqrt Real.pi : ℂ))⁻¹
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  have hodd : ∀ k ∉ Set.range (fun j : ℕ ↦ 2 * j),
      (Gamma (ν + 1 / 2) * (Real.sqrt Real.pi : ℂ))⁻¹ * ∫ s in Ioc (-1 : ℝ) 1, F k s = 0 := by
    intro k hk
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd ⟨j, by ring⟩ hk
    have hFk : F (2 * j + 1) = fun s : ℝ ↦ (z ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
        ((s : ℂ) ^ (2 * j + 1) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))) :=
      funext fun s ↦ by dsimp only [F]; rw [mul_pow]; ring
    rw [hFk, intervalIntegral.integral_const_mul, integral_pow_odd_mul_one_sub_sq_rpow_complex,
      mul_zero, mul_zero]
  have heven := ((mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).hasSum_iff hodd).mpr hdom
  have hHGF : regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) =
      (Gamma (ν + 1 / 2) * (Real.sqrt Real.pi : ℂ))⁻¹ *
        ∫ s in (-1 : ℝ)..1, exp (z * (s : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
    refine (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) ((z / 2) ^ 2)).unique
      (heven.congr_fun fun j ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hFj : F (2 * j) = fun s : ℝ ↦ (z ^ (2 * j) / ((2 * j).factorial : ℂ)) *
        ((s : ℂ) ^ (2 * j) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))) :=
      funext fun s ↦ by dsimp only [F]; rw [mul_pow]; ring
    rw [hFj, intervalIntegral.integral_const_mul,
      integral_pow_even_mul_one_sub_sq_rpow_complex j hν,
      show (j : ℂ) + 1 / 2 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
      Real.Gamma_nat_add_half_eq_factorial j, regularizedHGFunCoeff_zero_singleton,
      ← pow_mul, div_pow, show (2 : ℂ) ^ (2 * j) = ((4 : ℝ) ^ j : ℂ) by
        rw [pow_mul]; push_cast; norm_num,
      show ν + 1 + (j : ℂ) = (j : ℂ) + ν + 1 by ring]
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hGν_c : Gamma (ν + 1 / 2) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by rw [add_re, div_ofNat_re, one_re]; linarith)
    have hGν_c' : Gamma ((ν * 2 + 1) / 2) ≠ 0 := by rwa [show (ν * 2 + 1) / 2 = ν + 1 / 2 by ring]
    have hGjν_c : Gamma ((j : ℂ) + ν + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      rw [add_re, add_re, natCast_re, one_re]; linarith [j.cast_nonneg (α := ℝ)])
    have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have h2jf : ((2 * j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
    have h4 : ((4 : ℝ) ^ j : ℂ) ≠ 0 := by norm_num
    push_cast; field_simp [hpi, hGν_c, hGν_c', hGjν_c, hjf, h2jf, h4]
  rw [besselI_def, hHGF, div_eq_mul_inv]; ring

private lemma integrableOn_exp_neg_mul_rpow_Ioi_c {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u) * u ^ (a - 1)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1)) (c := 0) hb).mpr
      (by simpa using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (-(a - 1)))) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hu; rw [Real.mul_rpow hb.le hu.le, neg_mul]
  linear_combination Real.exp (-(b * u)) * u ^ (a - 1) *
    (by rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero] : b ^ (-(a - 1)) * b ^ (a - 1) = 1)

private lemma intervalIntegrable_one_sub_div_rpow_c {α : ℝ} (hα : -1 < α) (r : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * r)) ^ α) volume r (2 * r) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ α) volume (1 / 2) 1 := by
    have h := hint.comp_sub_left 1
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; exact h.symm
  have h2 := h1.comp_mul_right (c := (2 * r)⁻¹)
  rw [div_inv_eq_mul, div_inv_eq_mul, show (1 / 2 : ℝ) * (2 * r) = r by ring, one_mul] at h2
  simpa only [div_eq_mul_inv] using h2

private lemma integrableOn_complex_laplace_besselI_c {ν : ℂ} {r : ℝ} (hν : -1 / 2 < ν.re)
    (hr : 0 < r) (w : ℂ) :
    IntegrableOn (fun u : ℝ ↦ exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
      ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioc 0 (2 * r)) := by
  rw [← (Ioc_union_Ioc_eq_Ioc hr.le (by linarith : r ≤ 2 * r)), integrableOn_union]
  constructor
  · have hu_int : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (ν - 1 / 2)) (Ioc 0 r) := by
      have hreal := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν.re - 1 / 2))
      have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (ν - 1 / 2)) (Ioo 0 r) :=
        ContinuousOn.cpow_const (by fun_prop) fun u hu ↦ ofReal_mem_slitPlane.mpr hu.1
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hreal ⊢
      refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [norm_cpow_eq_rpow_re_of_pos hu.1 _, sub_re, div_ofNat_re, one_re]
    have hg := (hu_int.mul_continuousOn_of_subset
      (by fun_prop : Continuous fun u : ℝ ↦ exp (-w * (u : ℂ))).continuousOn
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun
      (fun u _ ↦ mul_comm _ _) measurableSet_Ioc
    refine hg.mul_continuousOn_of_subset (ContinuousOn.cpow_const (by fun_prop) fun u hu ↦
      ofReal_mem_slitPlane.mpr ?_) measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
    have : u / (2 * r) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity : 0 < 2 * r)]; linarith [hu.2]
    linarith
  · have hpow_on : IntegrableOn (fun u : ℝ ↦ ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2))
        (Ioc r (2 * r)) := by
      have hreal := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegrable_one_sub_div_rpow_c (by linarith : -1 < ν.re - 1 / 2) r)
      have hcont : ContinuousOn (fun u : ℝ ↦ ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2))
          (Ioo r (2 * r)) := ContinuousOn.cpow_const (by fun_prop) fun u hu ↦
        ofReal_mem_slitPlane.mpr (by rw [sub_pos, div_lt_one (by positivity)]; exact hu.2)
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hreal ⊢
      refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1u : 0 < 1 - u / (2 * r) := by rw [sub_pos, div_lt_one (by positivity)]; exact hu.2
      rw [norm_cpow_eq_rpow_re_of_pos h1u _, sub_re, div_ofNat_re, one_re]
    have hcont : ContinuousOn (fun u : ℝ ↦ exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2))
        (Icc r (2 * r)) :=
      (by fun_prop : Continuous fun u : ℝ ↦ exp (-w * (u : ℂ))).continuousOn.mul
        (ContinuousOn.cpow_const (by fun_prop) fun u hu ↦
          ofReal_mem_slitPlane.mpr (hr.trans_le hu.1))
    exact (hpow_on.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self).congr_fun (fun u _ ↦ mul_comm _ _) measurableSet_Ioc

private lemma scaled_besselI_eq_laplace_integral_complex {ν : ℂ} {r : ℝ} (hν : -1 / 2 < ν.re)
    (hr : 0 < r) {w : ℂ} (hw : 0 < w.re) :
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI ν ((r : ℂ) * w) =
      w ^ (ν + 1 / 2) / Gamma (ν + 1 / 2) *
        ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
          ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [besselI_eq_poisson_integral_of_re_gt hν ((r : ℂ) * w)]
  have hsym : ∫ s in (-1 : ℝ)..1,
        exp (((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) =
      ∫ s in (-1 : ℝ)..1,
        exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (1 : ℝ))
      (fun s : ℝ ↦ exp (((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)))
    rw [neg_neg] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [ofReal_neg, neg_sq, mul_neg, neg_mul]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ exp ((r : ℂ) * w - w * (u : ℂ)) *
      ((((2 * u / r) * (1 - u / (2 * r)) : ℝ) : ℂ) ^ (ν - 1 / 2))) hr.ne' r
  rw [show r * (-1 : ℝ) + r = 0 by ring, show r * (1 : ℝ) + r = 2 * r by ring, real_smul] at hsub
  have hmatch : ∫ s in (-1 : ℝ)..1,
        exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) =
      ((r : ℂ)⁻¹) * ∫ u in (0 : ℝ)..(2 * r), exp ((r : ℂ) * w - w * (u : ℂ)) *
        ((((2 * u / r) * (1 - u / (2 * r)) : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
    rw [← ofReal_inv, ← hsub]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (r : ℂ) * w - w * ((r * s + r : ℝ) : ℂ) = -((r : ℂ) * w) * (s : ℂ) by push_cast; ring,
      show 2 * (r * s + r) / r * (1 - (r * s + r) / (2 * r)) = 1 - s ^ 2 by
        field_simp [hr.ne']; ring]
  have hcongr : ∫ u in (0 : ℝ)..(2 * r), exp ((r : ℂ) * w - w * (u : ℂ)) *
        ((((2 * u / r) * (1 - u / (2 * r)) : ℝ) : ℂ) ^ (ν - 1 / 2)) =
      (exp ((r : ℂ) * w) * ((2 / r : ℝ) : ℂ) ^ (ν - 1 / 2)) *
        ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
          ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    rw [← integral_const_mul, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * r),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [exp_sub, div_eq_mul_inv, show exp ((r : ℂ) * w) * (exp (w * (u : ℂ)))⁻¹ =
        exp ((r : ℂ) * w) * exp (-w * (u : ℂ)) by rw [← exp_neg, neg_mul],
      show 2 * u / r = (2 / r) * u by ring, ofReal_mul,
      ofReal_mul_cpow (mul_nonneg (by positivity) hu.1.le), ofReal_mul,
      ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ 2 / r)]; ring
  have h2pirw : ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) =
      (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * ((r : ℂ) * w) = ((2 * Real.pi * r : ℝ) : ℂ) * w by
        push_cast; ring,
      ofReal_mul_cpow (by positivity), ofReal_cpow (by positivity)]
  have hrw2 : (((r : ℂ) * w / 2) ^ ν) = ((r / 2 : ℝ) : ℂ) ^ ν * w ^ ν := by
    rw [show (r : ℂ) * w / 2 = ((r / 2 : ℝ) : ℂ) * w by push_cast; ring,
      ofReal_mul_cpow (by positivity)]
  have hpow_half : ((r / 2 : ℝ) : ℂ) ^ ν * ((2 / r : ℝ) : ℂ) ^ (ν - 1 / 2) =
      (((r / 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr2 : 0 < r / 2 := half_pos hr
    have hr2_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr2.ne'
    have hinv : ((2 / r : ℝ) : ℂ) ^ (ν - 1 / 2) = ((r / 2 : ℝ) : ℂ) ^ (-(ν - 1 / 2)) := by
      rw [show (2 / r : ℝ) = (r / 2)⁻¹ by rw [inv_div],
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero hr2.ne')),
        cpow_def_of_ne_zero hr2_ne, ← ofReal_log (inv_nonneg.mpr hr2.le), Real.log_inv,
        ← ofReal_log hr2.le]; congr 1; push_cast; ring
    rw [hinv, ← cpow_add _ _ hr2_ne, show ν + -(ν - 1 / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hr2.le]
  have hreal_c : (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (((r / 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (r : ℂ)⁻¹ / (Real.sqrt Real.pi : ℂ) = 1 := by
    have hsqrt : (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ (1 / 2 : ℝ) =
        Real.sqrt Real.pi * r := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 2 * Real.pi * r * (r / 2) = Real.pi * r ^ 2 by ring,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hr.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    exact_mod_cast (by rw [hsqrt]; field_simp [hpi, hr.ne'] :
      (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ (1 / 2 : ℝ) * r⁻¹ / Real.sqrt Real.pi = 1)
  have hpi_c : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG_c : Gamma (ν + 1 / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re, div_ofNat_re, one_re]; linarith)
  rw [hsym, hmatch, hcongr, h2pirw, hrw2]
  calc _ = ((((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (((r / 2 : ℝ) : ℂ) ^ ν * ((2 / r : ℝ) : ℂ) ^ (ν - 1 / 2)) * (r : ℂ)⁻¹ /
          (Real.sqrt Real.pi : ℂ)) * (exp (-((r : ℂ) * w)) * exp ((r : ℂ) * w)) *
        (w ^ ((1 / 2 : ℝ) : ℂ) * w ^ ν) / Gamma (ν + 1 / 2) *
        ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
          ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2) := by field_simp [hpi_c, hG_c]
    _ = _ := by
      rw [hpow_half, hreal_c, ← exp_add, neg_add_cancel, exp_zero, ← cpow_add _ _ hw0,
        show ((1 / 2 : ℝ) : ℂ) + ν = ν + 1 / 2 by push_cast; ring, one_mul, one_mul]

private lemma tendsto_laplace_besselI_tail_complex {ν : ℂ} (hν : -1 / 2 < ν.re)
    {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ ∫ u in Ioc r (2 * r), exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
      ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2)) atTop (𝓝 0) := by
  let K : ℝ := max 1 ((2 : ℝ) ^ (ν.re - 1 / 2)) *
    (2 * ((1 / 2 : ℝ) ^ (ν.re + 1 / 2) / (ν.re + 1 / 2)))
  refine squeeze_zero_norm' ?_ (by simpa [one_div, neg_mul] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν.re + 1 / 2) w.re hw).const_mul K)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow_on : IntegrableOn (fun u : ℝ ↦ (1 - u / (2 * r)) ^ (ν.re - 1 / 2)) (Ioc r (2 * r)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (intervalIntegrable_one_sub_div_rpow_c (by linarith : -1 < ν.re - 1 / 2) r)
  have hpow_val : ∫ u in Ioc r (2 * r), (1 - u / (2 * r)) ^ (ν.re - 1 / 2) =
      2 * r * ((1 / 2 : ℝ) ^ (ν.re + 1 / 2) / (ν.re + 1 / 2)) := by
    rw [← intervalIntegral.integral_of_le (by linarith : r ≤ 2 * r)]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ ↦ t ^ (ν.re - 1 / 2)) (a := r) (b := 2 * r) (c := -(2 * r)⁻¹)
      (neg_ne_zero.mpr (inv_ne_zero (by positivity))) 1
    rw [show ∫ u in r..(2 * r), (1 - u / (2 * r)) ^ (ν.re - 1 / 2) =
          ∫ u in r..(2 * r), (-(2 * r)⁻¹ * u + 1) ^ (ν.re - 1 / 2) from
          intervalIntegral.integral_congr fun u _ ↦ by congr 1; ring,
      hcomp, show -(2 * r)⁻¹ * r + 1 = 1 / 2 by field_simp [hr.ne']; ring,
      show -(2 * r)⁻¹ * (2 * r) + 1 = 0 by field_simp [hr.ne']; ring, smul_eq_mul,
      intervalIntegral.integral_symm, integral_rpow (Or.inl (by linarith : -1 < ν.re - 1 / 2)),
      Real.zero_rpow (by linarith : ν.re - 1 / 2 + 1 ≠ 0), sub_zero,
      show ν.re - 1 / 2 + 1 = ν.re + 1 / 2 by ring]
    field_simp [hr.ne', show ν.re + 1 / 2 ≠ 0 by linarith]
  let B : ℝ := max 1 ((2 : ℝ) ^ (ν.re - 1 / 2)) * r ^ (ν.re - 1 / 2) * Real.exp (-w.re * r)
  have hbd2 : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioc r (2 * r)),
      ‖exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
        ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2)‖ ≤ B * (1 - u / (2 * r)) ^ (ν.re - 1 / 2) := by
    filter_upwards [ae_Ioo_of_Ioc] with u hu
    have hu0 : 0 < u := hr.trans hu.1
    have h1u : 0 < 1 - u / (2 * r) := by rw [sub_pos, div_lt_one (by positivity)]; exact hu.2
    have hu_rpow : u ^ (ν.re - 1 / 2) ≤ max 1 ((2 : ℝ) ^ (ν.re - 1 / 2)) * r ^ (ν.re - 1 / 2) := by
      have hpow_ur : (u / r) ^ (ν.re - 1 / 2) ≤ max 1 ((2 : ℝ) ^ (ν.re - 1 / 2)) := by
        rcases le_or_gt 0 (ν.re - 1 / 2) with hα | hα
        · exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hr).mpr hu.2.le) hα).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hr).mpr hu.1.le) hα.le).trans
            (le_max_left _ _)
      rw [show u ^ (ν.re - 1 / 2) = (u / r) ^ (ν.re - 1 / 2) * r ^ (ν.re - 1 / 2) by
        rw [Real.div_rpow hu0.le hr.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']]
      exact mul_le_mul_of_nonneg_right hpow_ur (Real.rpow_nonneg hr.le _)
    rw [norm_mul, norm_mul, Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp,
      norm_cpow_eq_rpow_re_of_pos hu0 _, norm_cpow_eq_rpow_re_of_pos h1u _,
      sub_re, div_ofNat_re, one_re]
    have hle1 : Real.exp (-w.re * u) * u ^ (ν.re - 1 / 2) ≤ B := by
      calc Real.exp (-w.re * u) * u ^ (ν.re - 1 / 2)
          ≤ Real.exp (-w.re * r) * (max 1 ((2 : ℝ) ^ (ν.re - 1 / 2)) * r ^ (ν.re - 1 / 2)) :=
            mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hu.1] : -w.re * u ≤ -w.re * r))
              hu_rpow (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
        _ = B := by dsimp [B]; ring
    exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg h1u.le _)
  have hcalc : ‖∫ u in Ioc r (2 * r), exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
        ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2)‖ ≤
      K * (r ^ (ν.re + 1 / 2) * Real.exp (-w.re * r)) := by
    calc ‖∫ u in Ioc r (2 * r), _‖
        ≤ ∫ u in Ioc r (2 * r), ‖exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2) *
            ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioc r (2 * r), B * (1 - u / (2 * r)) ^ (ν.re - 1 / 2) :=
          integral_mono_ae ((integrableOn_complex_laplace_besselI_c hν hr w).mono_set
            (Ioc_subset_Ioc_left hr.le)).norm (hpow_on.const_mul B) hbd2
      _ = K * (r ^ (ν.re + 1 / 2) * Real.exp (-w.re * r)) := by
          rw [integral_const_mul, hpow_val]
          have hr_add : r ^ (ν.re - 1 / 2) * r = r ^ (ν.re + 1 / 2) := by
            rw [← Real.rpow_add_one hr.ne']; congr 1; ring
          dsimp [B, K]
          linear_combination max 1 ((2 : ℝ) ^ (ν.re - 1 / 2)) *
            (2 * ((1 / 2 : ℝ) ^ (ν.re + 1 / 2) / (ν.re + 1 / 2))) * Real.exp (-w.re * r) * hr_add
  refine hcalc.trans_eq (by simp only [one_div, neg_mul])

private lemma tendsto_cpow_half_mul_cexp_neg_mul_besselI_of_re_gt {ν : ℂ} (hν : -1 / 2 < ν.re)
    {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI ν ((r : ℂ) * w)) atTop (𝓝 1) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hG_ne : Gamma (ν + 1 / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re, div_ofNat_re, one_re]; linarith)
  have hw_cpow_ne : w ^ (ν + 1 / 2) ≠ 0 := by rw [cpow_def_of_ne_zero hw0]; exact exp_ne_zero _
  let f : ℝ → ℂ := fun u ↦ exp (-w * (u : ℂ)) * (u : ℂ) ^ (ν - 1 / 2)
  let g : ℝ → ℝ → ℂ := fun r u ↦ ((1 - u / (2 * r) : ℝ) : ℂ) ^ (ν - 1 / 2)
  let F₁ : ℝ → ℝ → ℂ := fun r u ↦ (Ioc 0 r).indicator (fun t ↦ f t * g r t) u
  let M : ℝ := max 1 ((2 : ℝ) ^ (1 / 2 - ν.re))
  let bound : ℝ → ℝ := fun u ↦ M * (Real.exp (-w.re * u) * u ^ (ν.re - 1 / 2))
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow_Ioi_c (a := ν.re + 1 / 2)
      (b := w.re) (by linarith) hw).const_mul M)
      (fun u _ ↦ by dsimp [bound]; rw [show ν.re + 1 / 2 - 1 = ν.re - 1 / 2 by ring])
      measurableSet_Ioi
  have hF₁_meas : ∀ᶠ r in atTop, AEStronglyMeasurable (F₁ r) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hint : IntegrableOn (fun t ↦ f t * g r t) (Ioc 0 r) (volume.restrict (Ioi 0)) := by
      have h0 := (integrableOn_complex_laplace_besselI_c hν hr w).mono_set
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
      have h1u_pos : 0 < 1 - u / (2 * r) := by linarith
      have hgr : (1 - u / (2 * r)) ^ (ν.re - 1 / 2) ≤ M := by
        rcases le_or_gt 0 (ν.re - 1 / 2) with hα | hα
        · exact (Real.rpow_le_one h1u_pos.le
            (sub_le_self _ (div_nonneg hu.le (by positivity))) hα).trans (le_max_left _ _)
        · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1u_ge hα.le
          rw [show (1 / 2 : ℝ) ^ (ν.re - 1 / 2) = (2 : ℝ) ^ (1 / 2 - ν.re) by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]] at hle
          exact hle.trans (le_max_right _ _)
      rw [norm_mul, norm_mul, Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp,
        norm_cpow_eq_rpow_re_of_pos hu _, norm_cpow_eq_rpow_re_of_pos h1u_pos _,
        sub_re, div_ofNat_re, one_re]
      calc Real.exp (-w.re * u) * u ^ (ν.re - 1 / 2) * (1 - u / (2 * r)) ^ (ν.re - 1 / 2)
          ≤ Real.exp (-w.re * u) * u ^ (ν.re - 1 / 2) * M :=
            mul_le_mul_of_nonneg_left hgr
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
        _ = bound u := by dsimp [bound]; ring
    · simp only [F₁, indicator_of_notMem hur, norm_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
  have hF₁_lim : ∀ᵐ u ∂volume.restrict (Ioi 0), Tendsto (fun r ↦ F₁ r u) atTop (𝓝 (f u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hbase : Tendsto (fun r : ℝ ↦ ((1 - u / (2 * r) : ℝ) : ℂ)) atTop (𝓝 1) :=
      (continuous_ofReal.tendsto 1).comp (by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (u / 2)))
    have hg_lim : Tendsto (fun r : ℝ ↦ g r u) atTop (𝓝 1) := by
      have hc : ContinuousAt (fun z : ℂ ↦ z ^ (ν - 1 / 2)) 1 :=
        ContinuousAt.cpow continuousAt_id continuousAt_const one_mem_slitPlane
      simpa [g, Function.comp_def] using (hc.tendsto.comp hbase)
    refine (by simpa using hg_lim.const_mul (f u) :
      Tendsto (fun r : ℝ ↦ f u * g r u) atTop (𝓝 (f u))).congr' ?_
    filter_upwards [eventually_ge_atTop u] with r hr
    exact (indicator_of_mem (⟨hu, hr⟩ : u ∈ Ioc (0 : ℝ) r) (fun t ↦ f t * g r t)).symm
  have hlim₁ : Tendsto (fun r : ℝ ↦ ∫ u in Ioc (0 : ℝ) r, f u * g r u) atTop
      (𝓝 (Gamma (ν + 1 / 2) / w ^ (ν + 1 / 2))) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence bound hF₁_meas hF₁_bound
      hbound_int hF₁_lim
    have hlap : ∫ u in Ioi (0 : ℝ), f u = Gamma (ν + 1 / 2) / w ^ (ν + 1 / 2) := by
      have h := integral_Ioi_cpow_mul_exp_neg_mul (z := ν + 1 / 2) (c := w)
        (by rw [add_re, div_ofNat_re, one_re]; linarith) hw
      have hcongr : ∫ u in Ioi (0 : ℝ), f u =
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (ν + 1 / 2 - 1) * exp (-w * (u : ℂ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          dsimp only [f]; rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring, mul_comm]
      rw [hcongr, h, cpow_neg, mul_comm, ← div_eq_mul_inv]
    rw [hlap] at hdct
    refine hdct.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) r ⊆ Ioi 0)]
  have hsum := (hlim₁.add (tendsto_laplace_besselI_tail_complex hν hw)).const_mul
    (w ^ (ν + 1 / 2) / Gamma (ν + 1 / 2))
  rw [add_zero, div_mul_div_cancel₀ hG_ne, div_self hw_cpow_ne] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [scaled_besselI_eq_laplace_integral_complex hν hr hw]; congr 1
  have hfg_int := integrableOn_complex_laplace_besselI_c hν hr w
  rw [← Ioc_union_Ioc_eq_Ioc hr.le (by linarith : r ≤ 2 * r),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hfg_int.mono_set (Ioc_subset_Ioc_right (by linarith : r ≤ 2 * r)))
      (hfg_int.mono_set (Ioc_subset_Ioc_left hr.le))]

/-- **Right-half-plane ray asymptotic for `Complex.besselI`** at arbitrary complex order `ν : ℂ`:
for every `ν : ℂ` and `w : ℂ` with `0 < w.re`,
`(2 * π * (r * w)) ^ (1 / 2) * exp (-(r * w)) * I_ν(r * w) → 1` as `r → ∞`. -/
theorem tendsto_cpow_half_mul_cexp_neg_mul_besselI_complex (ν : ℂ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI ν ((r : ℂ) * w)) atTop (𝓝 1) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  let S : ℂ → ℝ → ℂ := fun μ r ↦
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
      exp (-((r : ℂ) * w)) * besselI μ ((r : ℂ) * w)
  have step_down : ∀ μ : ℂ, Tendsto (S (μ + 1)) atTop (𝓝 1) →
      Tendsto (S (μ + 2)) atTop (𝓝 1) → Tendsto (S μ) atTop (𝓝 1) := fun μ h₁ h₂ ↦ by
    have hinv : Tendsto (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have hcoeff : Tendsto (fun r : ℝ ↦ 2 * (μ + 1) / ((r : ℂ) * w)) atTop (𝓝 0) := by
      have hmul := hinv.const_mul (2 * (μ + 1) / w)
      rw [mul_zero] at hmul
      exact hmul.congr fun r ↦ by rw [ofReal_inv]; ring
    have hcomb := (hcoeff.mul h₁).add h₂
    rw [zero_mul, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrw0 : (r : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hw0
    have hrec := two_mul_self_mul_besselI (μ + 1) ((r : ℂ) * w)
    rw [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at hrec
    have hI : besselI μ ((r : ℂ) * w) =
        2 * (μ + 1) / ((r : ℂ) * w) * besselI (μ + 1) ((r : ℂ) * w) +
          besselI (μ + 2) ((r : ℂ) * w) := by
      apply mul_left_cancel₀ hrw0
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hrw0]; linear_combination -hrec
    dsimp only [S]; rw [hI]; ring
  suffices h : ∀ k : ℕ, ∀ μ : ℂ, -(1 / 2 : ℝ) - k < μ.re → Tendsto (S μ) atTop (𝓝 1) by
    obtain ⟨k, hk⟩ := exists_nat_gt (-(1 / 2 : ℝ) - ν.re); exact h k ν (by linarith)
  intro k
  induction k with
  | zero => intro μ hμ; exact tendsto_cpow_half_mul_cexp_neg_mul_besselI_of_re_gt (by linarith) hw
  | succ k ih =>
    intro μ hμ
    exact step_down μ (ih (μ + 1) (by rw [add_re, one_re]; push_cast at hμ; linarith))
      (ih (μ + 2) (by rw [add_re]; simp; push_cast at hμ; linarith))

end Complex

end
