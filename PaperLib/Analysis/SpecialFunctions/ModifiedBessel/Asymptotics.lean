module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Asymptotics and Global Bounds for the Modified Bessel Function `I_ν`

Complete real-variable asymptotic theory and global two-sided comparability for `Real.besselI`,
valid across all real orders:
1. **Poisson integral representation** (`-1 / 2 < ν`, `0 < x`).
2. **Small-argument asymptotic and error bound** (`-1 < ν`, `x ∈ (0, 1]`).
3. **Large-argument asymptotic and error bound** (all `ν : ℝ`, `1 ≤ x`): Laplace's method on
   Poisson's integral for `-1 / 2 < ν`, extended to all `ν` via `Real.besselI_sub_besselI`.
4. **Global two-sided comparability** (`-1 < ν`, `0 < x`):
   `I_ν(x) ≍ x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x`.
5. **Half-integer and sharpness witnesses**: exact identities at `ν = ±1 / 2` and `I_{-3/2}(1) < 0`.

## Main declarations

* `Real.intervalIntegrable_poissonBesselI`, `Real.besselI_eq_poisson_integral_cosh`,
  `Real.besselI_eq_poisson_integral`: Poisson's integral representation for `-1 / 2 < ν`, `0 < x`.
* `Real.exists_abs_besselI_sub_leading_le_small`,
  `Real.exists_abs_rpow_neg_mul_besselI_sub_le_small`,
  `Real.tendsto_rpow_neg_mul_besselI_nhdsGT`: small-argument asymptotic bounds and right limit.
* `Real.exists_abs_besselI_sub_leading_le_large`,
  `Real.tendsto_sqrt_mul_exp_neg_mul_besselI`: large-argument asymptotic error bound and limit.
* `Real.exists_besselI_bounds`: global two-sided comparability for `-1 < ν` and `0 < x`.
* `Real.sqrt_mul_exp_neg_mul_besselI_neg_one_half`,
  `Real.sqrt_mul_exp_neg_mul_besselI_one_half`, `Real.besselI_neg_three_halves_one_neg`,
  `Real.not_exists_besselI_lower_bound_neg_three_halves`: half-integer and sharpness witnesses.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Real

/-! ### Poisson integral representation of `Real.besselI` -/

private lemma integrableOn_one_sub_sq_rpow {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith)
  rwa [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h

private lemma integral_pow_even_mul_one_sub_sq_rpow (j : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    ∫ s in (-1 : ℝ)..1, s ^ (2 * j) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      Gamma ((j : ℝ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma ((j : ℝ) + ν + 1) := by
  have ha : 0 < (j : ℝ) + 1 / 2 := by positivity
  have hb : 0 < ν + 1 / 2 := by linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨sqrt u, ⟨sqrt_pos.mpr hu0, ?_⟩, sq_sqrt hu0.le⟩⟩
    rw [← sqrt_one]; exact sqrt_lt_sqrt hu0.le hu1
  have hsq_inj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hsq_inj
    (fun u : ℝ ↦ u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (ν + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow : t * (t ^ 2) ^ ((j : ℝ) - 1 / 2) = t ^ (2 * j) := by
      rw [← rpow_two, ← rpow_mul ht0.le]
      nth_rw 1 [← rpow_one t]
      rw [← rpow_add ht0, show 1 + 2 * ((j : ℝ) - 1 / 2) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
        rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    linear_combination 2 * (1 - t ^ 2) ^ (ν - 1 / 2) * hpow
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1) =
      ProbabilityTheory.beta ((j : ℝ) + 1 / 2) (ν + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [hbeta, hcongr] at hsub
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2)
  have hw := integrableOn_one_sub_sq_rpow hν
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 ?_
    refine hw.mono' ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (2 * j)).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1t]
    exact mul_le_of_le_one_left h1t (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have hIL : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hIR : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul, ← hsub,
    ProbabilityTheory.beta, show (j : ℝ) + 1 / 2 + (ν + 1 / 2) = (j : ℝ) + ν + 1 by ring]

/-- Interval integrability of the Poisson integrand `s ↦ exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)`
on `[-1, 1]` for `-1 / 2 < ν` and every real `x`. -/
theorem intervalIntegrable_poissonBesselI {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) volume (-1) 1 := by
  have hw : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν - 1 / 2)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (integrableOn_one_sub_sq_rpow hν)
  exact hw.continuousOn_mul (by fun_prop)

/-- **Poisson's integral representation** (hyperbolic cosine form) for `-1 / 2 < ν`, `0 < x`:
`I_ν(x) = (x / 2)^ν / (Γ(ν + 1/2) * √π) * ∫ s in -1..1, cosh(x * s) * (1 - s^2)^(ν - 1/2)`.
-/
theorem besselI_eq_poisson_integral_cosh {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    besselI ν x = (x / 2) ^ ν / (Gamma (ν + 1 / 2) * sqrt π) *
      ∫ s in (-1 : ℝ)..1, cosh (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
  have hw_ioc : IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioc (-1) 1) :=
    (integrableOn_one_sub_sq_rpow hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℝ := fun j s ↦
    ((x * s) ^ (2 * j) / (2 * j).factorial) * (1 - s ^ 2) ^ (ν - 1 / 2)
  let bound : ℕ → ℝ → ℝ := fun j s ↦
    (x ^ (2 * j) / (2 * j).factorial) * (1 - s ^ 2) ^ (ν - 1 / 2)
  have hsum_x : Summable (fun j : ℕ ↦ x ^ (2 * j) / (2 * j).factorial) :=
    (summable_pow_div_factorial x).comp_injective (mul_right_injective₀ two_ne_zero)
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      (x * s) ^ (2 * j) / (2 * j).factorial).aestronglyMeasurable).mul
      hw_ioc.aestronglyMeasurable
  have hF_le (j : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F j s‖ ≤ bound j s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1s : 0 ≤ (1 - s ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    have hxs : (|x| * |s|) ^ (2 * j) ≤ x ^ (2 * j) := by
      rw [mul_pow, abs_of_pos hx]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg s) (abs_le.mpr ⟨hs.1.le, hs.2⟩))
    simp only [F, bound, norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg h1s]
    gcongr
  have hbound_int : Integrable (fun s ↦ ∑' j, bound j s) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [show (fun s ↦ ∑' j, bound j s) =
      fun s ↦ (∑' j : ℕ, x ^ (2 * j) / (2 * j).factorial) * (1 - s ^ 2) ^ (ν - 1 / 2) from
      funext fun _ ↦ tsum_mul_right]
    exact hw_ioc.const_mul _
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun j ↦ F j s) (cosh (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) :=
    Eventually.of_forall fun s ↦ by
      simpa [F] using (hasSum_cosh (x * s)).mul_right ((1 - s ^ 2) ^ (ν - 1 / 2))
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun s ↦ hsum_x.mul_right _) hbound_int hlim).mul_left
    ((x / 2) ^ ν / (Gamma (ν + 1 / 2) * sqrt π))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  refine (hasSum_besselI ν x).unique (hdom.congr_fun fun j ↦ ?_)
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hFj : F j = fun s : ℝ ↦ (x ^ (2 * j) / (2 * j).factorial) *
      (s ^ (2 * j) * (1 - s ^ 2) ^ (ν - 1 / 2)) := by ext s; dsimp [F]; rw [mul_pow]; ring
  rw [hFj, intervalIntegral.integral_const_mul, integral_pow_even_mul_one_sub_sq_rpow j hν]
  have hpow : (x / 2) ^ (2 * (j : ℝ) + ν) = (x / 2) ^ ν * (x ^ (2 * j) / 4 ^ j) := by
    rw [show 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      rpow_add (half_pos hx), rpow_natCast, div_pow, pow_mul 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [hpow, Gamma_nat_add_half_eq_factorial j]
  have hGν : Gamma (ν + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hGjν : Gamma ((j : ℝ) + ν + 1) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2jf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  have hGeq : Gamma (ν + 1 / 2) = Gamma ((2 * ν + 1) / 2) := by congr 1; ring
  rw [hGeq] at hGν ⊢
  field_simp [hpi, hGν, hGjν, hjf, h2jf, h4]

/-- **Poisson's integral representation** for `-1 / 2 < ν` and `0 < x`:
`I_ν(x) = (x / 2)^ν / (Γ(ν + 1/2) * √π) * ∫ s in -1..1, exp(-x * s) * (1 - s^2)^(ν - 1/2)`.
-/
theorem besselI_eq_poisson_integral {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    besselI ν x = (x / 2) ^ ν / (Gamma (ν + 1 / 2) * sqrt π) *
      ∫ s in (-1 : ℝ)..1, exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
  rw [besselI_eq_poisson_integral_cosh hν hx]
  congr 1
  have hint_neg := intervalIntegrable_poissonBesselI hν x
  have hint_pos : IntervalIntegrable (fun s : ℝ ↦ exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
      volume (-1) 1 := by
    simpa [neg_neg] using intervalIntegrable_poissonBesselI hν (-x)
  have hsym : ∫ s in (-1 : ℝ)..1, exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      ∫ s in (-1 : ℝ)..1, exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun s : ℝ ↦ exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
    simpa [neg_sq, mul_neg, neg_mul] using h
  have hadd : ∫ s in (-1 : ℝ)..1, (exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) +
        exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) =
      2 * ∫ s in (-1 : ℝ)..1, exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_add hint_pos hint_neg, hsym, two_mul]
  have hcosh : (fun s : ℝ ↦ cosh (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) +
        exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) := by
    ext s; rw [cosh_eq, neg_mul]; ring
  rw [hcosh, intervalIntegral.integral_const_mul, hadd]
  ring

/-! ### Small-argument asymptotic and error bound (`-1 < ν`) -/

/-- Small-argument asymptotic error bound for `Real.besselI`: for `-1 < ν`, there exists `C > 0`
such that `|I_ν(x) - (Γ(ν + 1))⁻¹ * (x / 2)^ν| ≤ C * x^(ν + 2)` for all `x ∈ (0, 1]`. -/
theorem exists_abs_besselI_sub_leading_le_small {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ x ∈ Ioc (0 : ℝ) 1,
      |besselI ν x - (Gamma (ν + 1))⁻¹ * (x / 2) ^ ν| ≤ C * x ^ (ν + 2) := by
  refine ⟨besselI ν 1, besselI_pos hν zero_lt_one, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx0, hx1⟩
  let f : ℝ → ℕ → ℝ := fun y j ↦ (y / 2) ^ (2 * (j : ℝ) + ν) / (j ! * Gamma (j + ν + 1))
  have hf_nn {y : ℝ} (hy : 0 < y) (j : ℕ) : 0 ≤ f y j := by
    have := Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] : 0 < (j : ℝ) + ν + 1)
    dsimp [f]; positivity
  have h0 (y : ℝ) : f y 0 = (Gamma (ν + 1))⁻¹ * (y / 2) ^ ν := by simp [f, div_eq_inv_mul]
  have hsx : HasSum (fun k : ℕ ↦ f x (k + 1))
      (besselI ν x - (Gamma (ν + 1))⁻¹ * (x / 2) ^ ν) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_besselI ν x)
    simpa [f, Finset.sum_range_one, h0 x, div_eq_inv_mul, add_comm] using h
  have hs1 : HasSum (fun k : ℕ ↦ f 1 (k + 1))
      (besselI ν 1 - (Gamma (ν + 1))⁻¹ * (1 / 2) ^ ν) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_besselI ν 1)
    simpa [f, Finset.sum_range_one, h0 1, div_eq_inv_mul, add_comm] using h
  have hterm_le (k : ℕ) : f x (k + 1) ≤ x ^ (ν + 2) * f 1 (k + 1) := by
    have hpow : (x / 2) ^ (2 * ((k + 1 : ℕ) : ℝ) + ν) =
        x ^ (2 * (k : ℝ)) * (x ^ (ν + 2) * (1 / 2) ^ (2 * ((k + 1 : ℕ) : ℝ) + ν)) := by
      have hexp : 2 * ((k + 1 : ℕ) : ℝ) + ν = 2 * (k : ℝ) + (ν + 2) := by push_cast; ring
      rw [show x / 2 = x * (1 / 2) by ring, mul_rpow hx0.le (by positivity), hexp,
        rpow_add hx0, mul_assoc]
    have hxk : x ^ (2 * (k : ℝ)) ≤ 1 := by
      rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
      exact pow_le_one₀ hx0.le hx1
    rw [show f x (k + 1) = x ^ (2 * (k : ℝ)) * (x ^ (ν + 2) * f 1 (k + 1)) by
      dsimp [f]; rw [hpow]; ring]
    exact mul_le_of_le_one_left (mul_nonneg (rpow_nonneg hx0.le _) (hf_nn zero_lt_one _)) hxk
  have hle := hasSum_le hterm_le hsx (hs1.mul_left (x ^ (ν + 2)))
  have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have htail : besselI ν 1 - (Gamma (ν + 1))⁻¹ * (1 / 2) ^ ν ≤ besselI ν 1 := by
    have : 0 ≤ (Gamma (ν + 1))⁻¹ * (1 / 2 : ℝ) ^ ν := by positivity
    linarith
  rw [abs_of_nonneg (hsx.nonneg fun k ↦ hf_nn hx0 (k + 1))]
  exact hle.trans ((mul_le_mul_of_nonneg_left htail (rpow_nonneg hx0.le _)).trans (mul_comm _ _).le)

/-- Scaled small-argument asymptotic error bound for `Real.besselI`: for `-1 < ν`, there exists
`C > 0` such that `|x ^ (-ν) * I_ν(x) - (2 ^ ν * Γ(ν + 1))⁻¹| ≤ C * x ^ 2` for all `x ∈ (0, 1]`. -/
theorem exists_abs_rpow_neg_mul_besselI_sub_le_small {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ x ∈ Ioc (0 : ℝ) 1,
      |x ^ (-ν) * besselI ν x - (2 ^ ν * Gamma (ν + 1))⁻¹| ≤ C * x ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselI_sub_leading_le_small hν
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hlead : x ^ (-ν) * ((Gamma (ν + 1))⁻¹ * (x / 2) ^ ν) = (2 ^ ν * Gamma (ν + 1))⁻¹ := by
    rw [div_rpow hx0.le zero_le_two,
      show x ^ (-ν) * ((Gamma (ν + 1))⁻¹ * (x ^ ν / 2 ^ ν)) =
        (x ^ (-ν) * x ^ ν) * (2 ^ ν)⁻¹ * (Gamma (ν + 1))⁻¹ by ring,
      ← rpow_add hx0, neg_add_cancel, rpow_zero, one_mul, mul_inv, mul_comm (2 ^ ν)⁻¹]
  have heq : x ^ (-ν) * besselI ν x - (2 ^ ν * Gamma (ν + 1))⁻¹ =
      x ^ (-ν) * (besselI ν x - (Gamma (ν + 1))⁻¹ * (x / 2) ^ ν) := by
    rw [mul_sub, hlead]
  rw [heq, abs_mul, abs_of_pos (rpow_pos_of_pos hx0 _)]
  calc x ^ (-ν) * |besselI ν x - (Gamma (ν + 1))⁻¹ * (x / 2) ^ ν|
      ≤ x ^ (-ν) * (C * x ^ (ν + 2)) := mul_le_mul_of_nonneg_left (hbd x hx) (rpow_nonneg hx0.le _)
    _ = C * (x ^ (-ν) * x ^ (ν + 2)) := by ring
    _ = C * x ^ 2 := by
        rw [← rpow_add hx0, show -ν + (ν + 2) = (2 : ℕ) by norm_num, rpow_natCast]

/-- Right limit at `0`: `x ^ (-ν) * I_ν(x) → (2 ^ ν * Γ(ν + 1))⁻¹` as `x → 0⁺`, for every real
order `ν`. -/
theorem tendsto_rpow_neg_mul_besselI_nhdsGT (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-ν) * besselI ν x) (𝓝[>] 0)
      (𝓝 (2 ^ ν * Gamma (ν + 1))⁻¹) := by
  have h := (tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).const_mul (2 ^ (-ν : ℝ))
  have hlim : (2 : ℝ) ^ (-ν) * (Gamma (ν + 1))⁻¹ = (2 ^ ν * Gamma (ν + 1))⁻¹ := by
    rw [rpow_neg zero_le_two, mul_inv, mul_comm]
  rw [hlim] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [div_rpow hx.le zero_le_two, ← mul_assoc]
  congr 1
  rw [show (2 : ℝ) ^ (-ν) * (x ^ (-ν) / 2 ^ (-ν)) =
    x ^ (-ν) * (2 ^ (-ν) / 2 ^ (-ν)) by ring,
    div_self (rpow_pos_of_pos zero_lt_two _).ne', mul_one]

/-! ### Large-argument asymptotic and error bound (all `ν : ℝ`) -/

private lemma abs_one_sub_rpow_sub_one_le (α : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(1 - t) ^ α - 1| ≤ |α| * max 1 ((2 : ℝ) ^ (1 - α)) * t := by
  let M : ℝ := |α| * max 1 ((2 : ℝ) ^ (1 - α))
  let h : ℝ → ℝ := fun s ↦ (1 - s) ^ α
  have hderiv : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt h (-α * (1 - s) ^ (α - 1)) s := fun s hs ↦ by
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    have hd := ((hasDerivAt_id' s).const_sub 1).rpow_const (p := α) (Or.inl h1s)
    exact hd.congr_deriv (by ring)
  have hbound : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ‖-α * (1 - s) ^ (α - 1)‖ ≤ M := fun s hs ↦ by
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
    have h1s_ge : (1 / 2 : ℝ) ≤ 1 - s := by linarith [hs.2]
    have hrpow : (1 - s) ^ (α - 1) ≤ max 1 ((2 : ℝ) ^ (1 - α)) := by
      rcases le_or_gt 0 (α - 1) with hα | hα
      · exact (rpow_le_one h1s_pos.le h1s_le hα).trans (le_max_left _ _)
      · have hle := rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1s_ge hα.le
        have hhalf : (1 / 2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (1 - α) := by
          rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_sub]
        rw [hhalf] at hle
        exact hle.trans (le_max_right _ _)
    rw [norm_eq_abs, abs_mul, abs_neg, abs_of_pos (rpow_pos_of_pos h1s_pos _)]
    exact mul_le_mul_of_nonneg_left hrpow (abs_nonneg α)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h)
    (f' := fun s ↦ -α * (1 - s) ^ (α - 1)) (s := Icc (0 : ℝ) (1 / 2)) (C := M)
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound (convex_Icc _ _)
    (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Icc 0 (1 / 2)) ⟨ht0, ht1⟩
  simpa [h, norm_eq_abs, sub_zero, one_rpow, abs_of_nonneg ht0] using hmv

private lemma besselI_eq_laplace_integral {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    besselI ν x = (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) *
      ∫ u in (0 : ℝ)..(2 * x), exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2) := by
  rw [besselI_eq_poisson_integral hν hx]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ exp (x - u) * ((2 * u / x) * (1 - u / (2 * x))) ^ (ν - 1 / 2))
    hx.ne' x
  have hbounds : x * (-1 : ℝ) + x = 0 ∧ x * (1 : ℝ) + x = 2 * x := by constructor <;> ring
  rw [hbounds.1, hbounds.2, smul_eq_mul] at hsub
  have hmatch : ∫ s in (-1 : ℝ)..1, exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      x⁻¹ * ∫ u in (0 : ℝ)..(2 * x),
        exp (x - u) * ((2 * u / x) * (1 - u / (2 * x))) ^ (ν - 1 / 2) := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have he1 : x - (x * s + x) = -x * s := by ring
    have he2 : 2 * (x * s + x) / x * (1 - (x * s + x) / (2 * x)) = 1 - s ^ 2 := by
      field_simp [hx.ne']; ring
    rw [he1, he2]
  have hcongr : ∫ u in (0 : ℝ)..(2 * x),
        exp (x - u) * ((2 * u / x) * (1 - u / (2 * x))) ^ (ν - 1 / 2) =
      (exp x * (2 / x) ^ (ν - 1 / 2)) * ∫ u in (0 : ℝ)..(2 * x),
        exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * x),
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * x),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1.le
    have h1u : 0 ≤ 1 - u / (2 * x) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2.le
    rw [exp_sub, div_eq_mul_inv, show exp x * (exp u)⁻¹ = exp x * exp (-u) by rw [exp_neg],
      show 2 * u / x = (2 / x) * u by ring,
      mul_rpow (mul_nonneg (by positivity) hu0) h1u,
      mul_rpow (by positivity : (0 : ℝ) ≤ 2 / x) hu0]
    ring
  rw [hmatch, hcongr]
  have hpref : (x / 2) ^ ν / (Gamma (ν + 1 / 2) * sqrt π) *
        (x⁻¹ * (exp x * (2 / x) ^ (ν - 1 / 2))) =
      (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) := by
    have h2x : (2 / x) ^ (ν - 1 / 2) = (x / 2) ^ (-(ν - 1 / 2)) := by
      rw [← inv_div, inv_rpow (half_pos hx).le, rpow_neg (half_pos hx).le]
    have hpow : (x / 2) ^ ν * (2 / x) ^ (ν - 1 / 2) = (x / 2) ^ (1 / 2 : ℝ) := by
      rw [h2x, ← rpow_add (half_pos hx)]; ring_nf
    have hsqrt_eq : (x / 2) ^ (1 / 2 : ℝ) * x⁻¹ / sqrt π = (2 * π * x) ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * x), ← sqrt_eq_rpow, ← sqrt_eq_rpow,
        div_eq_mul_inv, sqrt_div hx.le]
      have hsq : sqrt (2 * π * x) = sqrt 2 * sqrt π * sqrt x := by
        rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsq]
      have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
      have hp : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have hsx : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
      have hxsq : x = sqrt x * sqrt x := (mul_self_sqrt hx.le).symm
      calc sqrt x / sqrt 2 * x⁻¹ / sqrt π
          = sqrt x / sqrt 2 * (sqrt x * sqrt x)⁻¹ / sqrt π := by nth_rw 2 [hxsq]
        _ = (sqrt 2 * sqrt π * sqrt x)⁻¹ := by field_simp [h2, hp, hsx]
    have hG : Gamma (ν + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hp : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    calc (x / 2) ^ ν / (Gamma (ν + 1 / 2) * sqrt π) * (x⁻¹ * (exp x * (2 / x) ^ (ν - 1 / 2)))
        = ((x / 2) ^ ν * (2 / x) ^ (ν - 1 / 2) * x⁻¹ / sqrt π) * exp x / Gamma (ν + 1 / 2) := by
            field_simp [hG, hp]
      _ = (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) := by rw [hpow, hsqrt_eq]
  rw [← hpref]; ring

private lemma intervalIntegrable_one_sub_div_rpow {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2)) volume x (2 * x) := by
  have hint : IntervalIntegrable (fun w : ℝ ↦ w ^ (ν - 1 / 2)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν - 1 / 2)
  have h1 : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (ν - 1 / 2)) volume (1 / 2) 1 := by
    have h : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (ν - 1 / 2)) volume 1 (1 / 2) := by
      have hsub := hint.comp_sub_left 1
      rwa [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    exact h.symm
  have h2 :
      IntervalIntegrable (fun u : ℝ ↦ (1 - u * (2 * x)⁻¹) ^ (ν - 1 / 2)) volume x (2 * x) := by
    have h := h1.comp_mul_right (c := (2 * x)⁻¹)
    rwa [div_inv_eq_mul, div_inv_eq_mul, show (1 / 2 : ℝ) * (2 * x) = x by ring, one_mul] at h
  simpa only [div_eq_mul_inv] using h2

private lemma integrableOn_laplace_besselI {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2))
      (Ioc 0 (2 * x)) := by
  have hsplit : Ioc (0 : ℝ) (2 * x) = Ioc 0 x ∪ Ioc x (2 * x) :=
    (Ioc_union_Ioc_eq_Ioc hx.le (by linarith)).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (ν - 1 / 2)) (Ioc 0 x) := by
      have h := (Real.GammaIntegral_convergent (s := ν + 1 / 2) (by linarith)).mono_set
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) x ⊆ Ioi 0)
      refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
      rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2)) (Icc 0 x) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
      have : u / (2 * x) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * x)]; linarith [hu.2]
      linarith
    exact hg.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  · have hpow_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2))
        volume x (2 * x) := intervalIntegrable_one_sub_div_rpow hν x
    have hpow_on : IntegrableOn (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2)) (Ioc x (2 * x)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hpow_int
    have hcont : ContinuousOn (fun u : ℝ ↦ exp (-u) * u ^ (ν - 1 / 2)) (Icc x (2 * x)) :=
      (continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hx.trans_le hu.1).ne')
    exact hpow_on.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self |>.congr_fun (fun u _ ↦ mul_comm _ _) measurableSet_Ioc

private lemma exists_laplace_error_bound {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ K > 0, ∀ x : ℝ, 1 ≤ x →
      |(∫ u in (0 : ℝ)..(2 * x),
          exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2)) -
        Gamma (ν + 1 / 2)| ≤ K * x⁻¹ := by
  have hν_pos : 0 < ν + 1 / 2 := by linarith
  have hν3_pos : 0 < ν + 3 / 2 := by linarith
  have hG1 : Gamma (ν + 1 / 2) = ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (ν - 1 / 2) := by
    rw [Gamma_eq_integral hν_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
  have hG3 : Gamma (ν + 3 / 2) = ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (ν + 1 / 2) := by
    rw [Gamma_eq_integral hν3_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show ν + 3 / 2 - 1 = ν + 1 / 2 by ring]
  have hI1 : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (ν - 1 / 2)) (Ioi 0) :=
    (GammaIntegral_convergent hν_pos).congr_fun
      (fun u _ ↦ by rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]) measurableSet_Ioi
  have hI3 : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (ν + 1 / 2)) (Ioi 0) :=
    (GammaIntegral_convergent hν3_pos).congr_fun
      (fun u _ ↦ by rw [show ν + 3 / 2 - 1 = ν + 1 / 2 by ring]) measurableSet_Ioi
  let M₁ : ℝ := |ν - 1 / 2| * max 1 ((2 : ℝ) ^ (1 - (ν - 1 / 2)))
  let C₁ : ℝ := M₁ / 2 * Gamma (ν + 3 / 2)
  let k : ℕ := Nat.ceil (max 0 (ν + 3 / 2))
  let C₂ : ℝ := max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * (2 * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2))) *
    (k.factorial : ℝ)
  let C₃ : ℝ := Gamma (ν + 3 / 2)
  have hC₁ : 0 ≤ C₁ := by
    have : 0 < Gamma (ν + 3 / 2) := Gamma_pos_of_pos hν3_pos
    have : 0 ≤ M₁ := mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    positivity
  have hC₂ : 0 < C₂ := by
    have hmax : (0 : ℝ) < max 1 ((2 : ℝ) ^ (ν - 1 / 2)) := lt_max_of_lt_left zero_lt_one
    positivity
  have hC₃ : 0 < C₃ := Gamma_pos_of_pos hν3_pos
  refine ⟨C₁ + C₂ + C₃, by linarith, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let f : ℝ → ℝ := fun u ↦ exp (-u) * u ^ (ν - 1 / 2)
  let g : ℝ → ℝ := fun u ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2)
  have hfg_int : IntegrableOn (fun u ↦ f u * g u) (Ioc 0 (2 * x)) :=
    integrableOn_laplace_besselI hν hx
  have hfg_1 : IntegrableOn (fun u ↦ f u * g u) (Ioc 0 x) :=
    hfg_int.mono_set (Ioc_subset_Ioc_right (by linarith))
  have hfg_2 : IntegrableOn (fun u ↦ f u * g u) (Ioc x (2 * x)) :=
    hfg_int.mono_set (Ioc_subset_Ioc_left hx.le)
  have hf_1 : IntegrableOn f (Ioc 0 x) := hI1.mono_set Ioc_subset_Ioi_self
  have hf_tail : IntegrableOn f (Ioi x) := hI1.mono_set (Ioi_subset_Ioi hx.le)
  have hsplit_fg : ∫ u in (0 : ℝ)..(2 * x), f u * g u =
      (∫ u in Ioc (0 : ℝ) x, f u * g u) + ∫ u in Ioc x (2 * x), f u * g u := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * x),
      ← Ioc_union_Ioc_eq_Ioc hx.le (by linarith : x ≤ 2 * x),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hfg_1 hfg_2]
  have hsplit_f : Gamma (ν + 1 / 2) =
      (∫ u in Ioc (0 : ℝ) x, f u) + ∫ u in Ioi x, f u := by
    rw [hG1, ← Ioc_union_Ioi_eq_Ioi hx.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_1 hf_tail]
  have hdiff : (∫ u in (0 : ℝ)..(2 * x), f u * g u) - Gamma (ν + 1 / 2) =
      (∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)) +
      (∫ u in Ioc x (2 * x), f u * g u) - ∫ u in Ioi x, f u := by
    rw [hsplit_fg, hsplit_f,
      show (∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)) =
        (∫ u in Ioc (0 : ℝ) x, f u * g u) - ∫ u in Ioc (0 : ℝ) x, f u by
        rw [← integral_sub hfg_1 hf_1]; congr 1; ext u; ring]
    ring
  -- Bound Term 1 on (0, x]: |∫ f (g - 1)| ≤ C₁ / x
  have hT1 : |∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)| ≤ C₁ * x⁻¹ := by
    have hbd1 : ∀ u ∈ Ioc (0 : ℝ) x,
        ‖f u * (g u - 1)‖ ≤ (M₁ / (2 * x)) * (exp (-u) * u ^ (ν + 1 / 2)) := fun u hu ↦ by
      have hu0 : 0 < u := hu.1
      have ht0 : 0 ≤ u / (2 * x) := div_nonneg hu0.le (by positivity)
      have ht1 : u / (2 * x) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * x)]; linarith [hu.2]
      have hg_sub := abs_one_sub_rpow_sub_one_le (ν - 1 / 2) ht0 ht1
      have hf_nn : 0 ≤ f u := mul_nonneg (exp_pos _).le (rpow_nonneg hu0.le _)
      rw [norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc f u * |g u - 1|
          ≤ f u * (M₁ * (u / (2 * x))) := mul_le_mul_of_nonneg_left hg_sub hf_nn
        _ = (M₁ / (2 * x)) * (exp (-u) * (u ^ (ν - 1 / 2) * u)) := by dsimp [f]; ring
        _ = (M₁ / (2 * x)) * (exp (-u) * u ^ (ν + 1 / 2)) := by
            congr 2; rw [← rpow_add_one hu0.ne', show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
    have hmaj_int : IntegrableOn (fun u ↦ (M₁ / (2 * x)) * (exp (-u) * u ^ (ν + 1 / 2)))
        (Ioc 0 x) := (hI3.mono_set Ioc_subset_Ioi_self).const_mul _
    have hint_diff : IntegrableOn (fun u ↦ f u * (g u - 1)) (Ioc 0 x) := by
      refine (hfg_1.sub hf_1).congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
      dsimp only [Pi.sub_apply]; ring
    calc |∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)|
        ≤ ∫ u in Ioc (0 : ℝ) x, ‖f u * (g u - 1)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u ↦ f u * (g u - 1)) (μ := volume.restrict (Ioc 0 x))
      _ ≤ ∫ u in Ioc (0 : ℝ) x, (M₁ / (2 * x)) * (exp (-u) * u ^ (ν + 1 / 2)) :=
          setIntegral_mono_on hint_diff.norm hmaj_int measurableSet_Ioc hbd1
      _ = (M₁ / (2 * x)) * ∫ u in Ioc (0 : ℝ) x, exp (-u) * u ^ (ν + 1 / 2) :=
          integral_const_mul _ _
      _ ≤ (M₁ / (2 * x)) * ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (ν + 1 / 2) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hI3 ?_ Ioc_subset_Ioi_self.eventuallySubset)
            (div_nonneg (mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
              (by positivity))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (exp_pos _).le (rpow_nonneg hu.le _)
      _ = C₁ * x⁻¹ := by rw [← hG3]; dsimp [C₁]; ring
  -- Bound Term 3 on (x, ∞): 0 ≤ ∫_{x}^∞ f ≤ x⁻¹ ∫_{0}^∞ exp(-u) u^{ν + 1/2} = C₃ * x⁻¹
  have hT3_nn : 0 ≤ ∫ u in Ioi x, f u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (exp_pos _).le (rpow_nonneg (hx.trans hu).le _)
  have hT3 : ∫ u in Ioi x, f u ≤ C₃ * x⁻¹ := by
    have hbd3 : ∀ u ∈ Ioi x, f u ≤ x⁻¹ * (exp (-u) * u ^ (ν + 1 / 2)) := fun u hu ↦ by
      have hu0 : 0 < u := hx.trans hu
      have hx_le : 1 ≤ x⁻¹ * u := by
        rw [← div_eq_inv_mul, one_le_div hx]; exact hu.le
      calc f u
          = 1 * f u := (one_mul _).symm
        _ ≤ (x⁻¹ * u) * f u :=
            mul_le_mul_of_nonneg_right hx_le (mul_nonneg (exp_pos _).le (rpow_nonneg hu0.le _))
        _ = x⁻¹ * (exp (-u) * (u ^ (ν - 1 / 2) * u)) := by dsimp [f]; ring
        _ = x⁻¹ * (exp (-u) * u ^ (ν + 1 / 2)) := by
            congr 2; rw [← rpow_add_one hu0.ne', show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
    have hI3_tail : IntegrableOn (fun u ↦ x⁻¹ * (exp (-u) * u ^ (ν + 1 / 2))) (Ioi x) :=
      (hI3.mono_set (Ioi_subset_Ioi hx.le)).const_mul _
    calc ∫ u in Ioi x, f u
        ≤ ∫ u in Ioi x, x⁻¹ * (exp (-u) * u ^ (ν + 1 / 2)) :=
          setIntegral_mono_on hf_tail hI3_tail measurableSet_Ioi hbd3
      _ = x⁻¹ * ∫ u in Ioi x, exp (-u) * u ^ (ν + 1 / 2) := integral_const_mul _ _
      _ ≤ x⁻¹ * ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (ν + 1 / 2) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hI3 ?_ (Ioi_subset_Ioi hx.le).eventuallySubset)
              (inv_nonneg.mpr hx.le)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (exp_pos _).le (rpow_nonneg hu.le _)
      _ = C₃ * x⁻¹ := by rw [← hG3, mul_comm]
  -- Bound Term 2 on (x, 2x]: 0 ≤ ∫_x^{2x} f(u) g(u) du ≤ C₂ * x⁻¹
  have hT2_nn : 0 ≤ ∫ u in Ioc x (2 * x), f u * g u := by
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ mul_nonneg
      (mul_nonneg (exp_pos _).le (rpow_nonneg (hx.trans hu.1).le _))
      (rpow_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2) _)
  have hT2 : ∫ u in Ioc x (2 * x), f u * g u ≤ C₂ * x⁻¹ := by
    have hk_ge : ν + 3 / 2 ≤ (k : ℝ) :=
      le_trans (le_max_right (0 : ℝ) (ν + 3 / 2)) (Nat.le_ceil _)
    have hexp_le {u : ℝ} (hu0 : 0 < u) : exp (-u) ≤ (k.factorial : ℝ) * u ^ (-(k : ℝ)) := by
      have hpow_le : u ^ k / k.factorial ≤ exp u := Real.pow_div_factorial_le_exp u hu0.le k
      have hk_pos : (0 : ℝ) < k.factorial := by positivity
      have hu_pos : 0 < u ^ k := pow_pos hu0 k
      calc exp (-u)
          = (exp u)⁻¹ := exp_neg u
        _ ≤ (u ^ k / k.factorial)⁻¹ := (inv_anti₀ (div_pos hu_pos hk_pos) hpow_le)
        _ = (k.factorial : ℝ) * u ^ (-(k : ℝ)) := by
            rw [inv_div, div_eq_mul_inv, rpow_neg hu0.le, rpow_natCast, mul_comm]
    have hpow_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2))
        volume x (2 * x) := intervalIntegrable_one_sub_div_rpow hν x
    have hpow_val : ∫ u in Ioc x (2 * x), (1 - u / (2 * x)) ^ (ν - 1 / 2) =
        2 * x * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2)) := by
      rw [← intervalIntegral.integral_of_le (by linarith : x ≤ 2 * x)]
      have hc_ne : -(2 * x)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun w : ℝ ↦ w ^ (ν - 1 / 2)) (a := x) (b := 2 * x) hc_ne 1
      have h0 : -(2 * x)⁻¹ * x + 1 = 1 / 2 := by field_simp [hx.ne']; ring
      have h1 : -(2 * x)⁻¹ * (2 * x) + 1 = 0 := by field_simp [hx.ne']; ring
      have hcongr : ∫ u in x..(2 * x), (1 - u / (2 * x)) ^ (ν - 1 / 2) =
          ∫ u in x..(2 * x), (-(2 * x)⁻¹ * u + 1) ^ (ν - 1 / 2) :=
        intervalIntegral.integral_congr fun u _ ↦ by congr 1; ring
      rw [hcongr, hcomp, h0, h1, smul_eq_mul, intervalIntegral.integral_symm,
        integral_rpow (Or.inl (by linarith : -1 < ν - 1 / 2)),
        zero_rpow (by linarith : ν - 1 / 2 + 1 ≠ 0), sub_zero,
        show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
      field_simp [hx.ne', show ν + 1 / 2 ≠ 0 by linarith]
    let B : ℝ := max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * (k.factorial : ℝ) * x ^ (ν - 1 / 2 - k)
    have hbd2 : ∀ u ∈ Ioc x (2 * x), f u * g u ≤ B * g u := fun u hu ↦ by
      have hu0 : 0 < u := hx.trans hu.1
      have hg_nn : 0 ≤ g u :=
        rpow_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2) _
      have hu_rpow : u ^ (ν - 1 / 2 - k) ≤ max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * x ^ (ν - 1 / 2 - k) := by
        have h_eq : u ^ (ν - 1 / 2 - k) = (u / x) ^ (ν - 1 / 2 - k) * x ^ (ν - 1 / 2 - k) := by
          rw [div_rpow hu0.le hx.le, div_mul_cancel₀ _ (rpow_pos_of_pos hx _).ne']
        have hux_ge : 1 ≤ u / x := (one_le_div hx).mpr hu.1.le
        have hux_le : u / x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith [hu.2])
        have hpow_ux : (u / x) ^ (ν - 1 / 2 - k) ≤ max 1 ((2 : ℝ) ^ (ν - 1 / 2)) := by
          rcases le_or_gt 0 (ν - 1 / 2 - k) with h_e | h_e
          · have h1 : (u / x) ^ (ν - 1 / 2 - k) ≤ 2 ^ (ν - 1 / 2 - k) :=
              rpow_le_rpow (by positivity) hux_le h_e
            have h2 : (2 : ℝ) ^ (ν - 1 / 2 - k) ≤ 2 ^ (ν - 1 / 2) :=
              rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            exact (h1.trans h2).trans (le_max_right _ _)
          · exact (rpow_le_one_of_one_le_of_nonpos hux_ge h_e.le).trans (le_max_left _ _)
        rw [h_eq]
        exact mul_le_mul_of_nonneg_right hpow_ux (rpow_nonneg hx.le _)
      have hf_le : f u ≤ B := by
        calc f u
            = exp (-u) * u ^ (ν - 1 / 2) := rfl
          _ ≤ ((k.factorial : ℝ) * u ^ (-(k : ℝ))) * u ^ (ν - 1 / 2) :=
              mul_le_mul_of_nonneg_right (hexp_le hu0) (rpow_nonneg hu0.le _)
          _ = (k.factorial : ℝ) * u ^ (ν - 1 / 2 - k) := by
              rw [mul_assoc, ← rpow_add hu0]; congr 2; ring
          _ ≤ (k.factorial : ℝ) * (max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * x ^ (ν - 1 / 2 - k)) :=
              mul_le_mul_of_nonneg_left hu_rpow (by positivity)
          _ = B := by dsimp [B]; ring
      exact mul_le_mul_of_nonneg_right hf_le hg_nn
    have hg_on : IntegrableOn g (Ioc x (2 * x)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hpow_int
    have hx_neg : x ^ (ν + 1 / 2 - k) ≤ x⁻¹ := by
      have hexp : ν + 1 / 2 - (k : ℝ) ≤ -1 := by linarith
      calc x ^ (ν + 1 / 2 - k)
          ≤ x ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le hx1 hexp
        _ = x⁻¹ := rpow_neg_one x
    calc ∫ u in Ioc x (2 * x), f u * g u
        ≤ ∫ u in Ioc x (2 * x), B * g u :=
          setIntegral_mono_on hfg_2 (hg_on.const_mul B) measurableSet_Ioc hbd2
      _ = B * ∫ u in Ioc x (2 * x), g u := integral_const_mul B _
      _ = max 1 ((2 : ℝ) ^ (ν - 1 / 2)) * (2 * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2))) *
            (k.factorial : ℝ) * (x ^ (ν - 1 / 2 - k) * x) := by
          rw [hpow_val]; dsimp [B]; ring
      _ = C₂ * x ^ (ν + 1 / 2 - k) := by
          dsimp [C₂]; rw [← rpow_add_one hx.ne']; congr 2; ring
      _ ≤ C₂ * x⁻¹ := mul_le_mul_of_nonneg_left hx_neg hC₂.le
  have hdiff' : (∫ u in (0 : ℝ)..(2 * x),
        exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2)) - Gamma (ν + 1 / 2) =
      (∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)) +
      (∫ u in Ioc x (2 * x), f u * g u) - ∫ u in Ioi x, f u := by
    exact hdiff
  change |(∫ u in (0 : ℝ)..(2 * x), f u * g u) - Gamma (ν + 1 / 2)| ≤ (C₁ + C₂ + C₃) * x⁻¹
  rw [hdiff]
  have htri : |(∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)) +
      (∫ u in Ioc x (2 * x), f u * g u) - ∫ u in Ioi x, f u| ≤
      |∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)| +
      |∫ u in Ioc x (2 * x), f u * g u| + |∫ u in Ioi x, f u| := by
    calc |(∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)) +
          (∫ u in Ioc x (2 * x), f u * g u) - ∫ u in Ioi x, f u|
        ≤ |(∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)) +
            ∫ u in Ioc x (2 * x), f u * g u| + |∫ u in Ioi x, f u| := abs_sub _ _
      _ ≤ |∫ u in Ioc (0 : ℝ) x, f u * (g u - 1)| +
            |∫ u in Ioc x (2 * x), f u * g u| + |∫ u in Ioi x, f u| := by
          gcongr; exact abs_add_le _ _
  rw [abs_of_nonneg hT2_nn, abs_of_nonneg hT3_nn] at htri
  linarith

private lemma exists_abs_besselI_sub_leading_le_large_of_gt {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤ C * x ^ (-(3 / 2 : ℝ)) * exp x := by
  obtain ⟨K, hK, hbd⟩ := exists_laplace_error_bound hν
  have hG : 0 < Gamma (ν + 1 / 2) := Gamma_pos_of_pos (by linarith)
  refine ⟨K / Gamma (ν + 1 / 2) / (2 * π) ^ (1 / 2 : ℝ), by positivity, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [besselI_eq_laplace_integral hν hx]
  let I : ℝ := ∫ u in (0 : ℝ)..(2 * x),
    exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2)
  have hpref : (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * I -
      (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x =
      (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * (I - Gamma (ν + 1 / 2)) := by
    have h1 : (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x =
        (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * Gamma (ν + 1 / 2) := by
      rw [div_mul_cancel₀ _ hG.ne']
    nth_rw 2 [h1]
    rw [← mul_sub]
  have hpow : (2 * π * x) ^ (-(1 / 2 : ℝ)) * x⁻¹ =
      (2 * π) ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
    rw [mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) hx.le, mul_assoc,
      ← rpow_neg_one x, ← rpow_add hx]
    congr 2; norm_num
  have hI_bd : |I - Gamma (ν + 1 / 2)| ≤ K * x⁻¹ := by simpa [I] using hbd x hx1
  calc |(2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * I -
        (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x|
      = (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) *
          |I - Gamma (ν + 1 / 2)| := by
        rw [hpref, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * (K * x⁻¹) := by gcongr
    _ = K / Gamma (ν + 1 / 2) / (2 * π) ^ (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * exp x := by
        rw [show (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * (K * x⁻¹) =
            K / Gamma (ν + 1 / 2) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * x⁻¹) * exp x by ring,
          hpow, rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π)]
        ring

/-- Large-argument asymptotic error bound for `Real.besselI`: for EVERY real order `ν : ℝ`,
there exists `C > 0` such that
`|I_ν(x) - (2 * π * x) ^ (-1 / 2) * exp x| ≤ C * x ^ (-3 / 2) * exp x` for all `1 ≤ x`. -/
theorem exists_abs_besselI_sub_leading_le_large (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
        C * x ^ (-(3 / 2 : ℝ)) * exp x := by
  have step_down : ∀ μ : ℝ,
      (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselI (μ + 1) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
          C * x ^ (-(3 / 2 : ℝ)) * exp x) →
      (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselI (μ + 2) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
          C * x ^ (-(3 / 2 : ℝ)) * exp x) →
      (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselI μ x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
          C * x ^ (-(3 / 2 : ℝ)) * exp x) := by
    intro μ ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
    let D : ℝ := 2 * |μ + 1| * ((2 * π) ^ (-(1 / 2 : ℝ)) + C₁) + C₂
    refine ⟨D, by positivity, fun x hx1 ↦ ?_⟩
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hrec := besselI_sub_besselI (μ + 1) hx.ne'
    rw [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at hrec
    have hI : besselI μ x = 2 * (μ + 1) / x * besselI (μ + 1) x + besselI (μ + 2) x := by
      linarith
    have hI₁_bd : |besselI (μ + 1) x| ≤
        ((2 * π) ^ (-(1 / 2 : ℝ)) + C₁) * x ^ (-(1 / 2 : ℝ)) * exp x := by
      have h1' := h₁ x hx1
      have hlead_eq : (2 * π * x) ^ (-(1 / 2 : ℝ)) =
          (2 * π) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) :=
        mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) hx.le
      have hx_pow : x ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
        rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      calc |besselI (μ + 1) x|
          = |(besselI (μ + 1) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) +
              (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| := by ring_nf
        _ ≤ C₁ * x ^ (-(3 / 2 : ℝ)) * exp x + (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x := by
            have := abs_add_le (besselI (μ + 1) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x)
              ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x)
            rw [abs_of_pos (by positivity : 0 < (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x)] at this
            linarith
        _ ≤ ((2 * π) ^ (-(1 / 2 : ℝ)) + C₁) * x ^ (-(1 / 2 : ℝ)) * exp x := by
            rw [hlead_eq]
            have hle : C₁ * x ^ (-(3 / 2 : ℝ)) * exp x ≤ C₁ * x ^ (-(1 / 2 : ℝ)) * exp x := by
              gcongr
            linarith
    have hx_32 : x⁻¹ * x ^ (-(1 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_neg_one x, ← rpow_add hx]; congr 1; norm_num
    rw [hI, add_sub_assoc]
    calc |2 * (μ + 1) / x * besselI (μ + 1) x +
          (besselI (μ + 2) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x)|
        ≤ (2 * |μ + 1| * x⁻¹) *
            (((2 * π) ^ (-(1 / 2 : ℝ)) + C₁) * x ^ (-(1 / 2 : ℝ)) * exp x) +
            C₂ * x ^ (-(3 / 2 : ℝ)) * exp x := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (h₂ x hx1))
          rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hx, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hI₁_bd (by positivity)
      _ = D * x ^ (-(3 / 2 : ℝ)) * exp x := by
          have h1 : (2 * |μ + 1| * x⁻¹) * (((2 * π) ^ (-(1 / 2 : ℝ)) + C₁) *
              x ^ (-(1 / 2 : ℝ)) * exp x) + C₂ * x ^ (-(3 / 2 : ℝ)) * exp x =
              (2 * |μ + 1| * ((2 * π) ^ (-(1 / 2 : ℝ)) + C₁) *
                (x⁻¹ * x ^ (-(1 / 2 : ℝ))) + C₂ * x ^ (-(3 / 2 : ℝ))) * exp x := by ring
          rw [h1, hx_32]; dsimp [D]; ring
  suffices h : ∀ k : ℕ, ∀ ν : ℝ, -(1 / 2 : ℝ) - k < ν →
      ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
          C * x ^ (-(3 / 2 : ℝ)) * exp x by
    obtain ⟨k, hk⟩ := exists_nat_gt (-(1 / 2 : ℝ) - ν)
    exact h k ν (by linarith)
  intro k
  induction k with
  | zero => intro ν hν; exact exists_abs_besselI_sub_leading_le_large_of_gt (by linarith)
  | succ k ih =>
    intro ν hν
    exact step_down ν (ih (ν + 1) (by push_cast at hν ⊢; linarith))
      (ih (ν + 2) (by push_cast at hν ⊢; linarith))

/-- Large-argument limit for `Real.besselI`: for every real order `ν : ℝ`,
`√(2 * π * x) * exp (-x) * I_ν(x) → 1` as `x → ∞`. -/
theorem tendsto_sqrt_mul_exp_neg_mul_besselI (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ sqrt (2 * π * x) * exp (-x) * besselI ν x) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselI_sub_leading_le_large ν
  have hlim : Tendsto (fun x : ℝ ↦ C * sqrt (2 * π) * x⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (C * sqrt (2 * π)))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlead : sqrt (2 * π * x) * exp (-x) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) = 1 := by
    rw [rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * x), ← sqrt_eq_rpow,
      mul_mul_mul_comm, mul_inv_cancel₀ (sqrt_pos.mpr (by positivity)).ne',
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hpow : sqrt (2 * π * x) * x ^ (-(3 / 2 : ℝ)) = sqrt (2 * π) * x⁻¹ := by
    rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_eq_rpow x, mul_assoc,
      ← rpow_add hx, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]
  rw [norm_eq_abs, ← hlead, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc sqrt (2 * π * x) * exp (-x) *
        |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x|
      ≤ sqrt (2 * π * x) * exp (-x) * (C * x ^ (-(3 / 2 : ℝ)) * exp x) :=
        mul_le_mul_of_nonneg_left (hbd x hx1) (by positivity)
    _ = C * (sqrt (2 * π * x) * x ^ (-(3 / 2 : ℝ))) * (exp (-x) * exp x) := by ring
    _ = C * sqrt (2 * π) * x⁻¹ := by
        rw [hpow, ← exp_add, neg_add_cancel, exp_zero, mul_one]; ring

/-! ### Global two-sided comparability (`-1 < ν`, `0 < x`) -/

/-- Global two-sided comparability for `Real.besselI`: for `-1 < ν`, there exist constants
`0 < c₁, c₂` such that for all `x > 0`,
`c₁ * x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x ≤ I_ν(x)` and
`I_ν(x) ≤ c₂ * x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x`.
-/
theorem exists_besselI_bounds {ν : ℝ} (hν : -1 < ν) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, 0 < x →
      c₁ * x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x ≤ besselI ν x ∧
        besselI ν x ≤ c₂ * x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-ν) * (1 + x) ^ (ν + 1 / 2) * exp (-x) * besselI ν x
  have hg_pos : ∀ x : ℝ, 0 < x → 0 < g x := fun x hx ↦
    mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos (by linarith) _))
      (exp_pos _)) (besselI_pos hν hx)
  have hg_cont : ContinuousOn g (Ioi 0) := by
    refine (((ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (mem_Ioi.mp hx).ne').mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by change (1 : ℝ) + x ≠ 0; linarith [mem_Ioi.mp hx]))).mul
      (continuous_exp.comp continuous_neg).continuousOn).mul fun x hx ↦
        (continuousAt_besselI (Or.inl (mem_Ioi.mp hx).ne')).comp
          (continuous_const.prodMk continuous_id).continuousAt |>.continuousWithinAt
  let L0 : ℝ := (2 ^ ν * Gamma (ν + 1))⁻¹
  have hL0 : 0 < L0 := by have := Gamma_pos_of_pos (by linarith : 0 < ν + 1); positivity
  have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 L0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (ν + 1 / 2) * exp (-x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (ν + 1 / 2) * exp (-x)) 0 :=
        ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
          (Or.inl (by norm_num))).mul (continuous_exp.comp continuous_neg).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := h1.mul (tendsto_rpow_neg_mul_besselI_nhdsGT ν)
    rw [one_mul] at hmul
    exact hmul.congr fun x ↦ by dsimp [g]; ring
  let Linf : ℝ := (2 * π) ^ (-(1 / 2 : ℝ))
  have hLinf : 0 < Linf := by positivity
  have hlim_inf : Tendsto g atTop (𝓝 Linf) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 + x⁻¹) ^ (ν + 1 / 2)) atTop (𝓝 1) := by
      have hbase : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      simpa using (hbase.rpow tendsto_const_nhds (Or.inl one_ne_zero))
    have h2 : Tendsto (fun x : ℝ ↦ Linf * (sqrt (2 * π * x) * exp (-x) * besselI ν x))
        atTop (𝓝 Linf) := by
      simpa using (tendsto_sqrt_mul_exp_neg_mul_besselI ν).const_mul Linf
    have hmul := h1.mul h2
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h1x : 1 + x⁻¹ = (1 + x) / x := by field_simp [hx.ne']; ring
    have hsqrt_x : Linf * sqrt (2 * π * x) = x ^ (1 / 2 : ℝ) := by
      dsimp [Linf]
      rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_eq_rpow (2 * π), sqrt_eq_rpow x,
        ← mul_assoc, rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π),
        inv_mul_cancel₀ (rpow_pos_of_pos (by positivity) _).ne', one_mul]
    calc (1 + x⁻¹) ^ (ν + 1 / 2) * (Linf * (sqrt (2 * π * x) * exp (-x) * besselI ν x))
        = ((1 + x) / x) ^ (ν + 1 / 2) * (x ^ (1 / 2 : ℝ) * exp (-x) * besselI ν x) := by
          rw [h1x, ← hsqrt_x]; ring
      _ = ((1 + x) ^ (ν + 1 / 2) * (x ^ (-(ν + 1 / 2)) * x ^ (1 / 2 : ℝ))) *
            exp (-x) * besselI ν x := by
          rw [div_rpow (by linarith) hx.le, div_eq_mul_inv, rpow_neg hx.le]; ring
      _ = g x := by
          dsimp [g]
          rw [← rpow_add hx, show -(ν + 1 / 2) + 1 / 2 = -ν by ring]; ring
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 (L0 / 2) (by linarith)
  have hinf_mem : Ioo (Linf / 2) (2 * Linf) ∈ 𝓝 Linf :=
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨R, hR_bd⟩ := eventually_atTop.mp (hlim_inf.eventually hinf_mem)
  let a : ℝ := min (δ / 2) 1
  let b : ℝ := max 1 R
  have ha : 0 < a := lt_min (half_pos hδ) zero_lt_one
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_left _ _)
  have hIcc_ne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have hg_cont_Icc : ContinuousOn g (Icc a b) := hg_cont.mono fun x hx ↦ ha.trans_le hx.1
  obtain ⟨xmin, hxmin, hmin_bd⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont_Icc
  obtain ⟨xmax, hxmax, hmax_bd⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont_Icc
  have hgxmin : 0 < g xmin := hg_pos xmin (ha.trans_le hxmin.1)
  have hgxmax : 0 < g xmax := hg_pos xmax (ha.trans_le hxmax.1)
  let c₁ : ℝ := min (min (L0 / 2) (Linf / 2)) (g xmin)
  let c₂ : ℝ := max (max (2 * L0) (2 * Linf)) (g xmax)
  refine ⟨c₁, c₂, by positivity, by positivity, fun x hx ↦ ?_⟩
  have hg_bd : c₁ ≤ g x ∧ g x ≤ c₂ := by
    by_cases hxa : x < a
    · have hxδ : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx]; linarith [min_le_left (δ / 2) 1]
      have hdist := Real.dist_eq (g x) L0 ▸ hδ_bd hx hxδ
      exact ⟨(min_le_left _ _).trans
          ((min_le_left _ _).trans (by linarith [(abs_lt.mp hdist).1])),
        (by linarith [(abs_lt.mp hdist).2] : g x ≤ 2 * L0).trans
          ((le_max_left _ _).trans (le_max_left _ _))⟩
    · push Not at hxa
      by_cases hxb : b < x
      · have hR := hR_bd x ((le_max_right 1 R).trans hxb.le)
        exact ⟨(min_le_left _ _).trans ((min_le_right _ _).trans hR.1.le),
          hR.2.le.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
      · push Not at hxb
        exact ⟨(min_le_right _ _).trans (hmin_bd ⟨hxa, hxb⟩),
          (hmax_bd ⟨hxa, hxb⟩).trans (le_max_right _ _)⟩
  have hpos_fac : 0 < x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x := by
    have : 0 < 1 + x := by linarith
    positivity
  have hmul_g : g x * (x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x) = besselI ν x := by
    dsimp [g]
    have h1x : 0 < 1 + x := by linarith
    rw [show x ^ (-ν) * (1 + x) ^ (ν + 1 / 2) * exp (-x) * besselI ν x *
          (x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x) =
        (x ^ (-ν) * x ^ ν) * ((1 + x) ^ (ν + 1 / 2) * (1 + x) ^ (-ν - 1 / 2)) *
          (exp (-x) * exp x) * besselI ν x by ring,
      ← rpow_add hx, neg_add_cancel, rpow_zero, one_mul,
      ← rpow_add h1x, show ν + 1 / 2 + (-ν - 1 / 2) = 0 by ring, rpow_zero, one_mul,
      ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hfac (c : ℝ) : c * x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x =
      c * (x ^ ν * (1 + x) ^ (-ν - 1 / 2) * exp x) := by ring
  exact ⟨by rw [hfac c₁, ← hmul_g]; exact mul_le_mul_of_nonneg_right hg_bd.1 hpos_fac.le,
    by rw [hfac c₂, ← hmul_g]; exact mul_le_mul_of_nonneg_right hg_bd.2 hpos_fac.le⟩

/-! ### Explicit half-integer and sharpness witnesses -/

/-- Exact asymptotic normalization witness at `ν = -1 / 2`:
`√(2 * π * x) * exp (-x) * I_{-1/2}(x) = 1 + exp (-2 * x)` for `0 < x`. -/
theorem sqrt_mul_exp_neg_mul_besselI_neg_one_half {x : ℝ} (hx : 0 < x) :
    sqrt (2 * π * x) * exp (-x) * besselI (-1 / 2) x = 1 + exp (-2 * x) := by
  rw [besselI_neg_one_half hx, cosh_eq]
  have hsqrt : sqrt (2 * π * x) * sqrt (2 / (π * x)) = 2 := by
    rw [← sqrt_mul (by positivity : 0 ≤ 2 * π * x),
      show 2 * π * x * (2 / (π * x)) = 2 ^ 2 by field_simp [pi_ne_zero, hx.ne'],
      sqrt_sq zero_le_two]
  calc sqrt (2 * π * x) * exp (-x) * (sqrt (2 / (π * x)) * ((exp x + exp (-x)) / 2))
      = (sqrt (2 * π * x) * sqrt (2 / (π * x)) / 2) * (exp (-x) * exp x + exp (-x) * exp (-x)) :=
        by ring
    _ = 1 + exp (-2 * x) := by
        rw [hsqrt, div_self two_ne_zero, one_mul, ← exp_add, ← exp_add, neg_add_cancel, exp_zero]
        ring_nf

/-- Exact asymptotic normalization witness at `ν = 1 / 2`:
`√(2 * π * x) * exp (-x) * I_{1/2}(x) = 1 - exp (-2 * x)` for `0 < x`. -/
theorem sqrt_mul_exp_neg_mul_besselI_one_half {x : ℝ} (hx : 0 < x) :
    sqrt (2 * π * x) * exp (-x) * besselI (1 / 2) x = 1 - exp (-2 * x) := by
  rw [besselI_one_half hx, sinh_eq]
  have hsqrt : sqrt (2 * π * x) * sqrt (2 / (π * x)) = 2 := by
    rw [← sqrt_mul (by positivity : 0 ≤ 2 * π * x),
      show 2 * π * x * (2 / (π * x)) = 2 ^ 2 by field_simp [pi_ne_zero, hx.ne'],
      sqrt_sq zero_le_two]
  calc sqrt (2 * π * x) * exp (-x) * (sqrt (2 / (π * x)) * ((exp x - exp (-x)) / 2))
      = (sqrt (2 * π * x) * sqrt (2 / (π * x)) / 2) * (exp (-x) * exp x - exp (-x) * exp (-x)) :=
        by ring
    _ = 1 - exp (-2 * x) := by
        rw [hsqrt, div_self two_ne_zero, one_mul, ← exp_add, ← exp_add, neg_add_cancel, exp_zero]
        ring_nf

/-- Sharpness witness for `-1 < ν`: at `ν = -3 / 2` and `x = 1`, `I_{-3/2}(1) < 0`. -/
theorem besselI_neg_three_halves_one_neg : besselI (-3 / 2) 1 < 0 := by
  have hrec := besselI_sub_besselI (-1 / 2 : ℝ) (x := 1) one_ne_zero
  rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring,
    besselI_neg_one_half zero_lt_one, besselI_one_half zero_lt_one] at hrec
  have hlt : sinh 1 < cosh 1 := by rw [sinh_eq, cosh_eq]; linarith [exp_pos (-1 : ℝ)]
  rw [show besselI (-3 / 2) 1 = sqrt (2 / (π * 1)) * (sinh 1 - cosh 1) by linarith]
  exact mul_neg_of_pos_of_neg (sqrt_pos.mpr (by positivity)) (sub_neg.mpr hlt)

/-- Sharpness of `-1 < ν` for the global two-sided positivity bound: at `ν = -3 / 2`, no
positive constant `c₁` satisfies `c₁ * x ^ (-3 / 2) * (1 + x) * exp x ≤ I_{-3/2}(x)` for all
`x > 0`. -/
theorem not_exists_besselI_lower_bound_neg_three_halves :
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 0 < x →
      c₁ * x ^ (-3 / 2 : ℝ) * (1 + x) ^ (-(-3 / 2 : ℝ) - 1 / 2) * exp x ≤
        besselI (-3 / 2) x := by
  rintro ⟨c₁, hc₁, hbd⟩
  have h1 := hbd 1 zero_lt_one
  have hlhs : 0 < c₁ * (1 : ℝ) ^ (-3 / 2 : ℝ) *
      (1 + 1) ^ (-(-3 / 2 : ℝ) - 1 / 2) * exp 1 := by
    positivity
  linarith [besselI_neg_three_halves_one_neg]

end Real

end
