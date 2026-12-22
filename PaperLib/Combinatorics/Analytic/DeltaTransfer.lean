module

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flajolet–Odlyzko $\Delta$-Domain Singularity Transfer

This module develops the Flajolet–Odlyzko big-$O$, little-$o$, and asymptotic equivalence
singularity transfer theorems on the $\Delta$-domains of
`PaperLib.Combinatorics.Analytic.DeltaDomain`:

1. **Flajolet–Odlyzko transfer (`isBigO_iteratedDeriv_div_factorial_of_deltaDomain`,
   `isLittleO_iteratedDeriv_div_factorial_of_deltaDomain`)**: converts `O(|1 - z / ρ| ^ (-α))` and
   `o(|1 - z / ρ| ^ (-α))` bounds as `z → ρ` in `rescaledDeltaDomain ρ φ R` into
   `O(n ^ (α - 1) * (‖ρ‖ ^ n)⁻¹)` and `o(n ^ (α - 1) * (‖ρ‖ ^ n)⁻¹)` coefficient estimates.
2. **Asymptotic equivalence transfer (`isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain`,
   `isEquivalent_coeff_of_deltaDomain_real`)**: transfers expansions `a₀ + c * (1 - z / ρ) ^ (-α) +
   o(|1 - z / ρ| ^ (-α.re))` on `rescaledDeltaDomain ρ φ R` into `c / Γ(α) * n ^ (α - 1) *
   (ρ ^ n)⁻¹`, together with non-trivial transfer and `α = -1` sharpness witnesses.

## Main declarations

- `Combinatorics.Analytic.isBigO_iteratedDeriv_div_factorial_of_deltaDomain`,
  `Combinatorics.Analytic.isLittleO_iteratedDeriv_div_factorial_of_deltaDomain`.
- `Combinatorics.Analytic.isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain`,
  `Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real`,
  `Combinatorics.Analytic.exists_deltaDomain_transfer_witness_complex`,
  `Combinatorics.Analytic.alpha_neg_one_sharpness_witness`.
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Topology Asymptotics

namespace Combinatorics.Analytic

/-! ### Flajolet–Odlyzko Big-O and Little-o Transfer -/

private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [show x / 2 = x * (1 / 2 : ℝ) by ring]
  calc Real.exp (x * (1 / 2 : ℝ)) ≤ (1 - x) + x * Real.exp (1 / 2 : ℝ) := hconv
    _ ≤ (1 - x) + x * 2 := by gcongr
    _ = 1 + x := by ring

private lemma rpow_neg_radial_decay {n : ℕ} (hn : 3 ≤ n) {M θ r : ℝ}
    (hM : 0 ≤ M) (hr_eq : r = 1 - 1 / (n : ℝ) + M * |θ|) (hr_le : r ≤ 3 / 2) :
    (r ^ (n + 1))⁻¹ ≤ (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * (n : ℝ) * |θ|) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1n_le : 1 / (n : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn3
  have hr_ge_sub : 1 - 1 / (n : ℝ) ≤ r := by linarith [mul_nonneg hM (abs_nonneg θ)]
  have hr_half : 1 / 2 < r := by linarith
  have hr_pos : 0 < r := by linarith
  rcases le_or_gt (M * |θ|) (1 / (n : ℝ)) with hle | hgt
  · have hr_inv : r⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hr_pos).mpr (by linarith)
    have h1mn_pos : 0 < 1 - 1 / (n : ℝ) := by linarith
    have hpow_le : (r ^ n)⁻¹ ≤ ((1 - 1 / (n : ℝ)) ^ n)⁻¹ := by
      rw [inv_le_inv₀ (pow_pos hr_pos n) (pow_pos h1mn_pos n)]
      exact pow_le_pow_left₀ h1mn_pos.le hr_ge_sub n
    have h1mn_inv : (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hexp_n : ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ Real.exp 2 := by
      rw [← inv_pow, h1mn_inv]
      have h1mn_pos2 : 0 ≤ 1 + 1 / ((n : ℝ) - 1) :=
        add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
      calc (1 + 1 / ((n : ℝ) - 1)) ^ n
          ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ n :=
            pow_le_pow_left₀ h1mn_pos2
              (by rw [add_comm (1 : ℝ)]; exact Real.add_one_le_exp _) n
        _ = Real.exp ((n : ℝ) / ((n : ℝ) - 1)) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp 2 := by gcongr; rw [div_le_iff₀ (by linarith)]; linarith
    have htheta_exp : 1 ≤ Real.exp (1 / 2) * Real.exp (-(M / 2) * (n : ℝ) * |θ|) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left hle hn_pos.le
      rw [mul_one_div, div_self hn_pos.ne'] at this; linarith
    calc (r ^ (n + 1))⁻¹ = r⁻¹ * (r ^ n)⁻¹ := by rw [pow_succ', mul_inv]
      _ ≤ 2 * Real.exp 2 := mul_le_mul hr_inv (hpow_le.trans hexp_n) (by positivity) (by positivity)
      _ ≤ (2 * Real.exp 2) * (Real.exp (1 / 2) * Real.exp (-(M / 2) * (n : ℝ) * |θ|)) :=
          le_mul_of_one_le_right (by positivity) htheta_exp
      _ = (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * (n : ℝ) * |θ|) := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.exp_add]; ring
  · let x : ℝ := M * |θ| - 1 / (n : ℝ)
    have hr1x : r = 1 + x := by rw [hr_eq]; dsimp only [x]; ring
    have hr_inv_exp : r⁻¹ ≤ Real.exp (-(x / 2)) := by
      rw [Real.exp_neg, inv_le_inv₀ hr_pos (Real.exp_pos _), hr1x]
      exact exp_half_le_one_add (sub_pos.mpr hgt).le (by linarith)
    have hpow_exp : (r ^ n)⁻¹ ≤ Real.exp (1 / 2) * Real.exp (-(M / 2) * (n : ℝ) * |θ|) := by
      rw [← inv_pow]
      calc (r⁻¹) ^ n ≤ (Real.exp (-(x / 2))) ^ n := pow_le_pow_left₀ (by positivity) hr_inv_exp n
        _ = Real.exp (-((n : ℝ) * x / 2)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ = Real.exp (1 / 2) * Real.exp (-(M / 2) * (n : ℝ) * |θ|) := by
            rw [← Real.exp_add]; congr 1; dsimp only [x]
            have : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
            linarith
    have h2exp2 : (1 : ℝ) ≤ 2 * Real.exp 2 := by
      have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith
    calc (r ^ (n + 1))⁻¹ = r⁻¹ * (r ^ n)⁻¹ := by rw [pow_succ', mul_inv]
      _ ≤ 1 * (Real.exp (1 / 2) * Real.exp (-(M / 2) * (n : ℝ) * |θ|)) :=
          mul_le_mul ((inv_le_one_iff₀).mpr (Or.inr (by linarith))) hpow_exp (by positivity)
            zero_le_one
      _ ≤ (2 * Real.exp 2) * (Real.exp (1 / 2) * Real.exp (-(M / 2) * (n : ℝ) * |θ|)) := by gcongr
      _ = (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * (n : ℝ) * |θ|) := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.exp_add]; ring

private lemma abs_sin_ge_two_div_pi {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    2 / Real.pi * |t| ≤ |Real.sin t| := by
  have hpi : |t| ≤ Real.pi := ht.trans (by linarith [Real.pi_pos])
  have hsin_eq : |Real.sin t| = Real.sin |t| := by
    rcases le_total t 0 with h | h
    · have hpi' : -t ≤ Real.pi := by simpa [abs_of_nonpos h] using hpi
      rw [abs_of_nonpos h,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith only [hpi'])),
        Real.sin_neg]
    · have hpi' : t ≤ Real.pi := by simpa [abs_of_nonneg h] using hpi
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hpi')]
  rw [hsin_eq]
  exact Real.mul_le_sin (abs_nonneg t) ht

private lemma delta_ramp_mem_and_norm
    {φ' R' M r₁ θ_star : ℝ} {n : ℕ}
    (hφ'0 : 0 < φ') (hφ'π : φ' < Real.pi / 2) (hR'32 : R' ≤ 3 / 2)
    (hr₁1 : 1 < r₁) (hr₁R' : r₁ < R')
    (hM0 : 0 < M) (hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ'))
    (hθ_pos : 0 < θ_star) (hθ_pi : θ_star < Real.pi / 3)
    (hn3 : 3 ≤ n) (hθ_eq : r₁ = 1 - 1 / (n : ℝ) + M * θ_star) :
    let r : ℝ → ℝ := fun θ ↦ min (1 - 1 / (n : ℝ) + M * |θ|) r₁
    let c₁ : ℝ := min (1 / (2 + 1 / M)) (1 / (Real.pi * (1 + 2 * M)))
    (∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      1 / 2 < r θ ∧ r θ ≤ r₁ ∧ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ' R') ∧
    (∀ θ : ℝ, |θ| ≤ θ_star →
      c₁ * (1 / (n : ℝ) + |θ|) ≤ ‖1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
      ‖1 - (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ (M + 1) * (1 / (n : ℝ) + |θ|)) := by
  intro r c₁
  have hφ'π' : φ' < Real.pi := hφ'π.trans (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin φ' := Real.sin_pos_of_pos_of_lt_pi hφ'0 hφ'π'
  have hcos_pos : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'π⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_half : 1 / (n : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt zero_lt_two (by exact_mod_cast (by omega : 2 < n))
  have hr_ge_half : ∀ θ : ℝ, 1 / 2 < r θ := fun θ ↦
    lt_min (by linarith [mul_nonneg hM0.le (abs_nonneg θ)]) (by linarith)
  have hr_le_r₁ : ∀ θ : ℝ, r θ ≤ r₁ := fun θ ↦ min_le_right _ _
  refine ⟨fun θ hθ ↦ ⟨hr_ge_half θ, hr_le_r₁ θ, ?_⟩, fun θ hθ ↦ ?_⟩
  · rw [mem_deltaDomain_iff_re_lt_cos_mul_norm hφ'0.le hφ'π']
    have hrθ_pos : 0 < r θ := by linarith [hr_ge_half θ]
    have hw_norm : ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r θ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrθ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨by rw [hw_norm]; exact (hr_le_r₁ θ).trans_lt hr₁R', ?_⟩
    set w : ℂ := (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_re : (w - 1).re = r θ * Real.cos θ - 1 := by simp [w, Complex.exp_ofReal_mul_I_re]
    have hw_im : (w - 1).im = r θ * Real.sin θ := by simp [w, Complex.exp_ofReal_mul_I_im]
    rcases eq_or_ne θ 0 with rfl | hθ0
    · have hr0 : r 0 = 1 - 1 / (n : ℝ) := by
        simp only [r, abs_zero, mul_zero, add_zero]
        exact min_eq_left (by linarith [mul_pos hM0 hθ_pos])
      rw [hw_re, hr0, Real.cos_zero, mul_one]
      have : 1 - 1 / (n : ℝ) - 1 < 0 := by linarith [show (0 : ℝ) < 1 / n by positivity]
      exact this.trans_le (mul_nonneg hcos_pos.le (norm_nonneg _))
    have habs_le : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1, hθ.2⟩
    rcases lt_or_ge (Real.pi / 3) |θ| with hpi3 | hpi3
    · have hcos_lt : Real.cos θ < 1 / 2 := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨abs_nonneg θ, habs_le⟩ hpi3
      have hprod : r θ * Real.cos θ < (3 / 2 : ℝ) * (1 / 2) := by
        rcases le_or_gt (Real.cos θ) 0 with hc0 | hc0
        · exact (mul_nonpos_of_nonneg_of_nonpos hrθ_pos.le hc0).trans_lt (by norm_num)
        · exact mul_lt_mul' ((hr_le_r₁ θ).trans_lt (hr₁R'.trans_le hR'32)).le hcos_lt hc0.le
            (by positivity)
      exact (by rw [hw_re]; linarith : (w - 1).re < 0).trans_le
        (mul_nonneg hcos_pos.le (norm_nonneg _))
    · rcases lt_or_ge (w - 1).re 0 with hre_neg | hre_nn
      · exact hre_neg.trans_le (mul_nonneg hcos_pos.le (norm_nonneg _))
      have hx_lt : (w - 1).re < M * |θ| := by
        have : r θ ≤ 1 - 1 / (n : ℝ) + M * |θ| := min_le_left _ _
        have := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hrθ_pos.le
        rw [hw_re]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
      have hsin_lb : 2 / Real.pi * |θ| ≤ |Real.sin θ| :=
        abs_sin_ge_two_div_pi (hpi3.trans (by linarith [Real.pi_pos]))
      have hy_gt : (1 / Real.pi) * |θ| < |(w - 1).im| := by
        rw [hw_im, abs_mul, abs_of_pos hrθ_pos]
        calc (1 / Real.pi) * |θ| = (1 / 2) * (2 / Real.pi * |θ|) := by ring
          _ ≤ (1 / 2) * |Real.sin θ| := mul_le_mul_of_nonneg_left hsin_lb (by norm_num)
          _ < r θ * |Real.sin θ| :=
              mul_lt_mul_of_pos_right (hr_ge_half θ)
                (lt_of_lt_of_le (by positivity) hsin_lb)
      have hcot_lt : (w - 1).re * Real.sin φ' < |(w - 1).im| * Real.cos φ' := by
        have h14pi : (1 / 4 : ℝ) < 1 / Real.pi :=
          one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_four
        calc (w - 1).re * Real.sin φ' < (M * |θ|) * Real.sin φ' :=
              mul_lt_mul_of_pos_right hx_lt hsin_pos
          _ ≤ ((1 / 4) * (Real.cos φ' / Real.sin φ') * |θ|) * Real.sin φ' := by gcongr
          _ = (1 / 4 : ℝ) * |θ| * Real.cos φ' := by field_simp [hsin_pos.ne']
          _ < (1 / Real.pi) * |θ| * Real.cos φ' := by gcongr
          _ < |(w - 1).im| * Real.cos φ' := mul_lt_mul_of_pos_right hy_gt hcos_pos
      have hsq_lt : (w - 1).re ^ 2 < (Real.cos φ' * ‖w - 1‖) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hcot_lt (mul_nonneg hre_nn hsin_pos.le) two_ne_zero
        have hw_sq : ‖w - 1‖ ^ 2 = (w - 1).re ^ 2 + |(w - 1).im| ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, ← sq, ← sq]
        have htrig : Real.sin φ' ^ 2 + Real.cos φ' ^ 2 = 1 := Real.sin_sq_add_cos_sq φ'
        rw [mul_pow, hw_sq]; nlinarith [sq_nonneg (w - 1).re, sq_nonneg (Real.cos φ')]
      nlinarith [hre_nn, mul_nonneg hcos_pos.le (norm_nonneg (w - 1))]
  · have hrθ_eq : r θ = 1 - 1 / (n : ℝ) + M * |θ| := min_eq_left (by rw [hθ_eq]; gcongr)
    have hrθ_pos : 0 < r θ := by linarith [hr_ge_half θ]
    rw [norm_sub_rev]
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (2 * M * |θ|) (1 / (n : ℝ)) with hle | hgt
      · have h2n : M * |θ| ≤ (1 / (n : ℝ)) / 2 := by linarith
        have hr_ub : r θ ≤ 1 - (1 / (n : ℝ)) / 2 := by rw [hrθ_eq]; linarith
        rw [show (1 / (n : ℝ)) / 2 = 1 / (2 * (n : ℝ)) by ring] at hr_ub
        have htri : 1 / (2 * (n : ℝ)) ≤ ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          have h2 : ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r θ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrθ_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [norm_sub_rev, norm_one, h2] at h1; linarith
        have hsum_le : 1 / (n : ℝ) + |θ| ≤ (2 + 1 / M) * (1 / (2 * (n : ℝ))) := by
          have h1 : |θ| ≤ (1 / M) * (1 / (2 * (n : ℝ))) := by
            calc |θ| = (2 * M * |θ|) / (2 * M) := by field_simp [hM0.ne']
              _ ≤ (1 / (n : ℝ)) / (2 * M) := div_le_div_of_nonneg_right hle (by positivity)
              _ = (1 / M) * (1 / (2 * (n : ℝ))) := by ring
          linarith [show 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) by ring]
        calc c₁ * (1 / (n : ℝ) + |θ|) ≤ (1 / (2 + 1 / M)) * (1 / (n : ℝ) + |θ|) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ (1 / (2 + 1 / M)) * ((2 + 1 / M) * (1 / (2 * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 / (2 * (n : ℝ)) := by field_simp [show 2 + 1 / M ≠ 0 by positivity]
          _ ≤ ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := htri
      · have hsin_lb : 2 / Real.pi * |θ| ≤ |Real.sin θ| :=
          abs_sin_ge_two_div_pi (hθ.trans (hθ_pi.le.trans (by linarith [Real.pi_pos])))
        have him_le : (1 / Real.pi) * |θ| ≤
            ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
          have h1 := Complex.abs_im_le_norm ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
          have h2 : ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1).im = r θ * Real.sin θ := by
            simp [Complex.exp_ofReal_mul_I_im]
          rw [h2, abs_mul, abs_of_pos hrθ_pos] at h1
          calc (1 / Real.pi) * |θ| = (1 / 2) * (2 / Real.pi * |θ|) := by ring
            _ ≤ (1 / 2) * |Real.sin θ| := mul_le_mul_of_nonneg_left hsin_lb (by norm_num)
            _ ≤ r θ * |Real.sin θ| :=
                mul_le_mul_of_nonneg_right (hr_ge_half θ).le (abs_nonneg _)
            _ ≤ ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := h1
        calc c₁ * (1 / (n : ℝ) + |θ|) ≤ (1 / (Real.pi * (1 + 2 * M))) * (1 / (n : ℝ) + |θ|) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ ≤ (1 / (Real.pi * (1 + 2 * M))) * ((1 + 2 * M) * |θ|) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (1 / Real.pi) * |θ| := by
              field_simp [Real.pi_pos.ne', show 1 + 2 * M ≠ 0 by positivity]
          _ ≤ ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := him_le
    · have hdecomp : (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1 =
          ((r θ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
            (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by push_cast; ring
      have hexp_sub : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
        simpa [mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      have hr_sub : |r θ - 1| ≤ 1 / (n : ℝ) + M * |θ| := by
        rw [hrθ_eq, show 1 - 1 / (n : ℝ) + M * |θ| - 1 = M * |θ| - 1 / (n : ℝ) by ring]
        have h1 : |1 / (n : ℝ)| = 1 / (n : ℝ) := abs_of_nonneg (by positivity)
        calc |M * |θ| - 1 / (n : ℝ)| ≤ |M * |θ| - 0| + |0 - 1 / (n : ℝ)| := abs_sub_le _ 0 _
          _ = 1 / (n : ℝ) + M * |θ| := by
              rw [sub_zero, zero_sub, abs_neg,
                abs_of_nonneg (mul_nonneg hM0.le (abs_nonneg θ)), h1, add_comm]
      calc ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1‖
          ≤ ‖((r θ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ +
              ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by rw [hdecomp]; exact norm_add_le _ _
        _ ≤ |r θ - 1| + |θ| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact add_le_add le_rfl hexp_sub
        _ ≤ 1 / (n : ℝ) + (M + 1) * |θ| := by linarith
        _ ≤ (M + 1) * (1 / (n : ℝ) + |θ|) := by
            nlinarith [hM0.le, show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

private lemma integrableOn_one_add_rpow_mul_exp_neg (α : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-α) * Real.exp (-b * t)) (Set.Ioi 0) := by
  have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
      (by norm_num) zero_lt_one hb
  have haes : AEStronglyMeasurable (fun t : ℝ ↦ (1 + t) ^ (-α) * Real.exp (-b * t))
      (volume.restrict (Set.Ioi 0)) :=
    (((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [Set.mem_Ioi.mp ht])).mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  rcases le_or_gt 0 α with hα0 | hα0
  · refine hint0.mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hrpow_le : (1 + t) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hα0)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hrpow_le
  · have hint_negα : IntegrableOn (fun t : ℝ ↦ t ^ (-α) * Real.exp (-b * t)) (Set.Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -α)
        (by linarith) zero_lt_one hb
    refine ((hint0.add hint_negα).const_mul ((2 : ℝ) ^ (-α))).mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1t : 1 + t ≤ 2 * max 1 t := by
      linarith [le_max_left 1 t, le_max_right 1 t]
    have hrpow_le : (1 + t) ^ (-α) ≤ (2 : ℝ) ^ (-α) * (1 + t ^ (-α)) := by
      calc (1 + t) ^ (-α) ≤ (2 * max 1 t) ^ (-α) :=
            Real.rpow_le_rpow (by linarith) h1t (neg_pos.mpr hα0).le
        _ = (2 : ℝ) ^ (-α) * (max 1 t) ^ (-α) :=
            Real.mul_rpow zero_le_two (le_trans zero_le_one (le_max_left 1 t))
        _ ≤ (2 : ℝ) ^ (-α) * (1 + t ^ (-α)) := by
            gcongr; rcases le_total 1 t with h1 | h1
            · rw [max_eq_right h1]; linarith [Real.rpow_nonneg ht0.le (-α)]
            · rw [max_eq_left h1, Real.one_rpow]; linarith [Real.rpow_nonneg ht0.le (-α)]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    calc (1 + t) ^ (-α) * Real.exp (-b * t)
        ≤ ((2 : ℝ) ^ (-α) * (1 + t ^ (-α))) * Real.exp (-b * t) :=
          mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
      _ = (2 : ℝ) ^ (-α) * (Real.exp (-b * t) + t ^ (-α) * Real.exp (-b * t)) := by ring

private lemma delta_inner_piece_bound
    {φ φ' R R' M r₁ θ_star α K δ₀ : ℝ} {n : ℕ}
    (hφ_lt_φ' : φ < φ') (hφ'0 : 0 < φ') (hφ'π : φ' < Real.pi / 2)
    (hR'R : R' < R) (hR'32 : R' ≤ 3 / 2)
    (hr₁1 : 1 < r₁) (hr₁R' : r₁ < R')
    (hM0 : 0 < M) (hM14 : M ≤ 1 / 4) (hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ'))
    (hθ_pos : 0 < θ_star) (hθ_pi3 : θ_star < Real.pi / 3) (hθ_pi : θ_star < Real.pi)
    (hn3 : 3 ≤ n) (hθ_eq : r₁ = 1 - 1 / (n : ℝ) + M * θ_star) (hK : 0 ≤ K)
    {δ₁ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁_ub : δ₁ ≤ δ₀ / (4 + 4 * M))
    (hθ_lt_δ₁ : θ_star < δ₁) (h1n_lt : 1 / (n : ℝ) < M * δ₁ / 4)
    {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (deltaDomain φ R))
    (hE_bd : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < δ₀ → ‖E w‖ ≤ K * ‖1 - w‖ ^ (-α))
    {s : ℝ} (hs : |s| = 1) :
    ‖∫ θ in (0 : ℝ)..θ_star,
      (E (((min (1 - 1 / (n : ℝ) + M * |θ|) r₁ : ℝ) : ℂ) *
          Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) /
        (((min (1 - 1 / (n : ℝ) + M * |θ|) r₁ : ℝ) : ℂ) *
          Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
      ((((s * M : ℝ) : ℂ) +
          Complex.I * ((min (1 - 1 / (n : ℝ) + M * |θ|) r₁ : ℝ) : ℂ)) *
        Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I))‖ ≤
      K * (2 * Real.exp (5 / 2) * Real.sqrt (M ^ 2 + 9 / 4) *
        max ((min (1 / (2 + 1 / M)) (1 / (Real.pi * (1 + 2 * M)))) ^ (-α)) ((M + 1) ^ (-α)) *
        ((∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-α) * Real.exp (-(M / 2) * t)) + 1)) *
        (n : ℝ) ^ (α - 1) := by
  let r : ℝ → ℝ := fun θ ↦ min (1 - 1 / (n : ℝ) + M * |θ|) r₁
  let c₁ : ℝ := min (1 / (2 + 1 / M)) (1 / (Real.pi * (1 + 2 * M)))
  let C_α : ℝ := max (c₁ ^ (-α)) ((M + 1) ^ (-α))
  let I_α : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-α) * Real.exp (-(M / 2) * t)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hsub_dom : deltaDomain φ' R' ⊆ deltaDomain φ R := deltaDomain_mono hφ_lt_φ'.le hR'R.le
  have hgeo := delta_ramp_mem_and_norm hφ'0 hφ'π hR'32 hr₁1 hr₁R' hM0 hMcot
    hθ_pos hθ_pi3 hn3 hθ_eq
  have hI_int : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-α) * Real.exp (-(M / 2) * t)) (Set.Ioi 0) :=
    integrableOn_one_add_rpow_mul_exp_neg α (by positivity)
  let h_int : ℝ → ℂ := fun θ ↦
    (E ((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) /
      ((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
    ((((s * M : ℝ) : ℂ) + Complex.I * (r θ : ℂ)) *
      Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I))
  have hsθ_mem_pi : ∀ θ ∈ Set.Icc 0 θ_star, s * θ ∈ Set.Icc (-Real.pi) Real.pi := by
    intro θ hθ
    exact abs_le.mp (by rw [abs_mul, hs, one_mul, abs_of_nonneg hθ.1]; exact hθ.2.trans hθ_pi.le)
  have hsr_eq : ∀ θ : ℝ, r (s * θ) = r θ := fun θ ↦ by
    dsimp only [r]; rw [abs_mul, hs, one_mul]
  have h_cont : ContinuousOn h_int (Set.Icc 0 θ_star) := by
    have hr_on : ContinuousOn r (Set.Icc 0 θ_star) := by
      have : Set.EqOn r (fun θ ↦ 1 - 1 / (n : ℝ) + M * θ) (Set.Icc 0 θ_star) := fun θ hθ ↦ by
        dsimp only [r]; rw [abs_of_nonneg hθ.1]
        exact min_eq_left (by rw [hθ_eq]; nlinarith [hM0.le, hθ.2])
      exact ContinuousOn.congr (by fun_prop) this
    have hmap : ContinuousOn (fun θ ↦ (r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I))
        (Set.Icc 0 θ_star) :=
      (Complex.continuous_ofReal.comp_continuousOn hr_on).mul (by fun_prop)
    have hE_on : ContinuousOn
        (fun θ ↦ E ((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)))
        (Set.Icc 0 θ_star) := hE.continuousOn.comp hmap fun θ hθ ↦ by
      have hmem := (hgeo.1 (s * θ) (hsθ_mem_pi θ hθ)).2.2
      change (r (s * θ) : ℂ) * _ ∈ deltaDomain φ' R' at hmem
      rw [hsr_eq θ] at hmem; exact hsub_dom hmem
    have hden_ne : ∀ θ ∈ Set.Icc 0 θ_star,
        ((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1) ≠ 0 := by
      intro θ hθ
      have hrpos : 0 < r θ := by
        have h1 := (hgeo.1 (s * θ) (hsθ_mem_pi θ hθ)).1
        change 1 / 2 < r (s * θ) at h1
        rw [hsr_eq θ] at h1; linarith
      exact pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne')
        (Complex.exp_ne_zero _))
    exact (hE_on.div (hmap.pow _) hden_ne).mul
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hr_on))).mul (by fun_prop))
  let C_piece : ℝ := K * (2 * Real.exp (5 / 2) * Real.sqrt (M ^ 2 + 9 / 4) * C_α)
  have hpt_bd : ∀ θ ∈ Set.Icc 0 θ_star,
      ‖h_int θ‖ ≤ C_piece * (1 / (n : ℝ) + θ) ^ (-α) * Real.exp (-(M / 2) * (n : ℝ) * θ) := by
    intro θ hθ
    have hsθ_abs : |s * θ| = θ := by rw [abs_mul, hs, one_mul, abs_of_nonneg hθ.1]
    have hsθ_pi := hsθ_mem_pi θ hθ
    have hgeo_s := hgeo.2 (s * θ) (by rw [hsθ_abs]; exact hθ.2)
    have hmem_s := (hgeo.1 (s * θ) hsθ_pi).2.2
    have hr_s := (hgeo.1 (s * θ) hsθ_pi).1
    have hr_s2 := (hgeo.1 (s * θ) hsθ_pi).2.1
    change c₁ * (1 / (n : ℝ) + |s * θ|) ≤ ‖1 - (r (s * θ) : ℂ) * _‖ ∧
      ‖1 - (r (s * θ) : ℂ) * _‖ ≤ (M + 1) * (1 / (n : ℝ) + |s * θ|) at hgeo_s
    change (r (s * θ) : ℂ) * _ ∈ deltaDomain φ' R' at hmem_s
    change 1 / 2 < r (s * θ) at hr_s
    change r (s * θ) ≤ r₁ at hr_s2
    rw [hsr_eq θ] at hgeo_s hmem_s hr_s hr_s2
    rw [hsθ_abs] at hgeo_s
    have hw_dist : ‖1 - (r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)‖ < δ₀ := by
      have hMδ : M * δ₁ ≤ (1 / 4) * δ₁ := mul_le_mul_of_nonneg_right hM14 hδ₁0.le
      have h1n : 1 / (n : ℝ) < δ₁ := by linarith only [h1n_lt, hMδ, hδ₁0]
      have h4M : (4 + 4 * M) * δ₁ ≤ δ₀ := by
        rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 4 + 4 * M)).mp hδ₁_ub
      calc ‖1 - (r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)‖
          ≤ (M + 1) * (1 / (n : ℝ) + θ) := hgeo_s.2
        _ < (M + 1) * (δ₁ + δ₁) := by gcongr; exact hθ.2.trans_lt hθ_lt_δ₁
        _ ≤ (4 + 4 * M) * δ₁ := by nlinarith [hM0.le, hδ₁0.le]
        _ ≤ δ₀ := h4M
    have h1n_th_pos : 0 < 1 / (n : ℝ) + θ := add_pos_of_pos_of_nonneg (one_div_pos.mpr hn_pos) hθ.1
    have hrpow_nn : 0 ≤ (1 / (n : ℝ) + θ) ^ (-α) := Real.rpow_nonneg h1n_th_pos.le _
    have hCα_nn : 0 ≤ C_α := le_trans (Real.rpow_nonneg hc₁0.le _) (le_max_left _ _)
    have hE_pt : ‖E ((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I))‖ ≤
        K * (C_α * (1 / (n : ℝ) + θ) ^ (-α)) := by
      have hbd := hE_bd _ (hsub_dom hmem_s) hw_dist
      have hw_pos : 0 < ‖1 - (r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)‖ :=
        lt_of_lt_of_le (mul_pos hc₁0 h1n_th_pos) hgeo_s.1
      have hrpow_bd : ‖1 - (r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)‖ ^ (-α) ≤
          C_α * (1 / (n : ℝ) + θ) ^ (-α) := by
        rcases le_or_gt 0 (-α) with hα_nn | hα_neg
        · calc _ ≤ ((M + 1) * (1 / (n : ℝ) + θ)) ^ (-α) :=
              Real.rpow_le_rpow hw_pos.le hgeo_s.2 hα_nn
            _ = (M + 1) ^ (-α) * (1 / (n : ℝ) + θ) ^ (-α) :=
              Real.mul_rpow (by positivity) h1n_th_pos.le
            _ ≤ C_α * (1 / (n : ℝ) + θ) ^ (-α) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn
        · calc _ ≤ (c₁ * (1 / (n : ℝ) + θ)) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hc₁0 h1n_th_pos) hgeo_s.1 hα_neg.le
            _ = c₁ ^ (-α) * (1 / (n : ℝ) + θ) ^ (-α) := Real.mul_rpow hc₁0.le h1n_th_pos.le
            _ ≤ C_α * (1 / (n : ℝ) + θ) ^ (-α) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn
      exact hbd.trans (mul_le_mul_of_nonneg_left hrpow_bd hK)
    have hrθ_eq : r θ = 1 - 1 / (n : ℝ) + M * |θ| :=
      min_eq_left (by rw [abs_of_nonneg hθ.1, hθ_eq]; gcongr; exact hθ.2)
    have hrθ_pos : 0 < r θ := by linarith
    have hrθ_le32 : r θ ≤ 3 / 2 := hr_s2.trans (hr₁R'.le.trans hR'32)
    have hden_bd : ‖((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)‖⁻¹ ≤
        (2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * (n : ℝ) * θ) := by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrθ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa [abs_of_nonneg hθ.1] using rpow_neg_radial_decay hn3 hM0.le hrθ_eq hrθ_le32
    have hsl_bd : ‖(((s * M : ℝ) : ℂ) + Complex.I * (r θ : ℂ))‖ ≤ Real.sqrt (M ^ 2 + 9 / 4) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, zero_mul, sub_zero,
        add_zero, zero_add, mul_zero, one_mul]
      have hs_sq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      have hr_sq : r θ ^ 2 ≤ 9 / 4 := by nlinarith [hrθ_pos, hrθ_le32]
      calc s * M * (s * M) + r θ * r θ = s ^ 2 * M ^ 2 + r θ ^ 2 := by ring
        _ ≤ 1 * M ^ 2 + 9 / 4 := by rw [hs_sq]; linarith
        _ = M ^ 2 + 9 / 4 := by ring
    have hnorm_h : ‖h_int θ‖ =
        ‖E ((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I))‖ *
          ‖((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)‖⁻¹ *
          ‖(((s * M : ℝ) : ℂ) + Complex.I * (r θ : ℂ))‖ := by
      dsimp only [h_int]
      rw [norm_mul, norm_mul, norm_div, div_eq_mul_inv, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm_h]
    have h12 : ‖E ((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I))‖ *
          ‖((r θ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)‖⁻¹ ≤
        (K * (C_α * (1 / (n : ℝ) + θ) ^ (-α))) *
          ((2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * (n : ℝ) * θ)) :=
      mul_le_mul hE_pt hden_bd (by positivity) (mul_nonneg hK (mul_nonneg hCα_nn hrpow_nn))
    calc _ ≤ ((K * (C_α * (1 / (n : ℝ) + θ) ^ (-α))) *
          ((2 * Real.exp (5 / 2)) * Real.exp (-(M / 2) * (n : ℝ) * θ))) *
          Real.sqrt (M ^ 2 + 9 / 4) := mul_le_mul h12 hsl_bd (norm_nonneg _) (by positivity)
      _ = C_piece * (1 / (n : ℝ) + θ) ^ (-α) * Real.exp (-(M / 2) * (n : ℝ) * θ) := by
          dsimp only [C_piece]; ring
  have hrhs_int : IntervalIntegrable
      (fun θ ↦ C_piece * (1 / (n : ℝ) + θ) ^ (-α) * Real.exp (-(M / 2) * (n : ℝ) * θ))
      volume 0 θ_star := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hθ_pos.le]
    exact ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun θ hθ ↦ Or.inl (by dsimp; linarith [hθ.1, show (0 : ℝ) < 1 / n by positivity]))).mul
      (by fun_prop))
  have hint_mono : (∫ θ in (0 : ℝ)..θ_star, ‖h_int θ‖) ≤
      ∫ θ in (0 : ℝ)..θ_star,
        C_piece * (1 / (n : ℝ) + θ) ^ (-α) * Real.exp (-(M / 2) * (n : ℝ) * θ) :=
    intervalIntegral.integral_mono_on hθ_pos.le
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hθ_pos.le]; exact h_cont.norm))
      hrhs_int hpt_bd
  have hsubst : ∫ θ in (0 : ℝ)..θ_star,
        C_piece * (1 / (n : ℝ) + θ) ^ (-α) * Real.exp (-(M / 2) * (n : ℝ) * θ) =
      C_piece * (n : ℝ) ^ (α - 1) *
        ∫ t in (0 : ℝ)..((n : ℝ) * θ_star), (1 + t) ^ (-α) * Real.exp (-(M / 2) * t) := by
    have hcongr : ∫ θ in (0 : ℝ)..θ_star,
          C_piece * (1 / (n : ℝ) + θ) ^ (-α) * Real.exp (-(M / 2) * (n : ℝ) * θ) =
        ∫ θ in (0 : ℝ)..θ_star,
          C_piece * (n : ℝ) ^ α *
            ((1 + (n : ℝ) * θ) ^ (-α) * Real.exp (-(M / 2) * ((n : ℝ) * θ))) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hθ_pos.le] at hθ
      have h1 : 1 / (n : ℝ) + θ = (1 + (n : ℝ) * θ) / (n : ℝ) := by field_simp [hn_pos.ne']
      have hnn : 0 ≤ 1 + (n : ℝ) * θ := add_nonneg zero_le_one (mul_nonneg hn_pos.le hθ.1)
      have h2 : (1 / (n : ℝ) + θ) ^ (-α) = (n : ℝ) ^ α * (1 + (n : ℝ) * θ) ^ (-α) := by
        rw [h1, Real.div_rpow hnn hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg,
          mul_comm]
      rw [h2, mul_assoc (-(M / 2))]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left
        (fun t ↦ (1 + t) ^ (-α) * Real.exp (-(M / 2) * t)) hn_pos.ne']
    simp only [mul_zero, smul_eq_mul]
    have hpow : (n : ℝ) ^ α * (n : ℝ)⁻¹ = (n : ℝ) ^ (α - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one]
    calc _ = C_piece * ((n : ℝ) ^ α * (n : ℝ)⁻¹) *
            ∫ t in (0 : ℝ)..((n : ℝ) * θ_star), (1 + t) ^ (-α) * Real.exp (-(M / 2) * t) := by ring
      _ = _ := by rw [hpow]
  have hI_le : ∫ t in (0 : ℝ)..((n : ℝ) * θ_star),
      (1 + t) ^ (-α) * Real.exp (-(M / 2) * t) ≤ I_α + 1 := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hnonneg : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        0 ≤ (1 + t) ^ (-α) * Real.exp (-(M / 2) * t) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _) (Real.exp_pos _).le
    exact (MeasureTheory.setIntegral_mono_set hI_int hnonneg
      (Filter.Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioi_self h)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine (intervalIntegral.norm_integral_le_integral_norm hθ_pos.le).trans (hint_mono.trans ?_)
  rw [hsubst]
  have hC_nn : 0 ≤ C_piece * (n : ℝ) ^ (α - 1) := by dsimp only [C_piece]; positivity
  calc _ ≤ C_piece * (n : ℝ) ^ (α - 1) * (I_α + 1) := mul_le_mul_of_nonneg_left hI_le hC_nn
    _ = _ := by dsimp only [C_piece, c₁, C_α, I_α]; ring

private lemma delta_outer_piece_bound
    {φ φ' R r₁ M_sup a b : ℝ} {n : ℕ}
    (hφ'0 : 0 < φ') (hφ'π : φ' < Real.pi / 2)
    (hr₁1 : 1 < r₁) (hab : a ≤ b)
    (ha_pi : -Real.pi ≤ a) (hb_pi : b ≤ Real.pi)
    {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (deltaDomain φ R))
    (hMsup_bd : ∀ w : ℂ, ‖w‖ = r₁ → (w - 1).re ≤ Real.cos φ' * ‖w - 1‖ → ‖E w‖ ≤ M_sup)
    {r : ℝ → ℝ}
    (hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < r θ ∧ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R)
    (hr_eq : ∀ θ ∈ Set.Icc a b, r θ = r₁)
    (hr_dom' : ∀ θ ∈ Set.Icc a b,
      (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ' (r₁ + 1)) :
    ‖∫ θ in a..b,
      (E ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
      (((0 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      M_sup * (r₁ ^ n)⁻¹ * (b - a) := by
  have hφ'π' : φ' < Real.pi := hφ'π.trans (half_lt_self Real.pi_pos)
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  calc (∫ θ in a..b,
        ‖(E ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
        (((0 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      ≤ ∫ _ in a..b, M_sup * (r₁ ^ n)⁻¹ := by
        refine intervalIntegral.integral_mono_on hab ?_ continuousOn_const.intervalIntegrable
          fun θ hθ ↦ ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hab]
          have hr_cont : ContinuousOn r (Set.Icc a b) :=
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ r₁) (Set.Icc a b)).congr
              fun θ' hθ' ↦ hr_eq θ' hθ'
          have hmap : ContinuousOn (fun θ' ↦ (r θ' : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))
              (Set.Icc a b) :=
            (Complex.continuous_ofReal.comp_continuousOn hr_cont).mul (by fun_prop)
          have hE_on : ContinuousOn
              (fun θ' ↦ E ((r θ' : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))) (Set.Icc a b) :=
            hE.continuousOn.comp hmap fun θ' hθ' ↦
              (hr_mem θ' (Set.Icc_subset_Icc ha_pi hb_pi hθ')).2
          have hden_ne : ∀ θ' ∈ Set.Icc a b,
              ((r θ' : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)) ^ (n + 1) ≠ 0 :=
            fun θ' hθ' ↦ pow_ne_zero _ (mul_ne_zero
              (Complex.ofReal_ne_zero.mpr (hr_mem θ' (Set.Icc_subset_Icc ha_pi hb_pi hθ')).1.ne')
              (Complex.exp_ne_zero _))
          exact ((hE_on.div (hmap.pow _) hden_ne).mul
            ((continuousOn_const.add (continuousOn_const.mul
              (Complex.continuous_ofReal.comp_continuousOn hr_cont))).mul (by fun_prop))).norm
        · have hθ_pi : θ ∈ Set.Icc (-Real.pi) Real.pi := Set.Icc_subset_Icc ha_pi hb_pi hθ
          have hrθ : r θ = r₁ := hr_eq θ hθ
          have hw_norm : ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r₁ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_mem θ hθ_pi).1.le,
              Complex.norm_exp_ofReal_mul_I, mul_one, hrθ]
          have hw_re : ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1).re ≤
              Real.cos φ' * ‖(r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
            have hmem := hr_dom' θ hθ
            rw [mem_deltaDomain_iff_re_lt_cos_mul_norm hφ'0.le hφ'π'] at hmem
            exact hmem.2.le
          have hE_bd := hMsup_bd _ hw_norm hw_re
          rw [hrθ] at hE_bd
          rw [zero_add, norm_mul, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            norm_mul, Complex.norm_I, one_mul, norm_pow, hw_norm, Complex.norm_real,
            Real.norm_of_nonneg (hr_mem θ hθ_pi).1.le, hrθ]
          have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁1
          calc ‖E ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ / r₁ ^ (n + 1) * r₁
              = ‖E ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ * (r₁ ^ n)⁻¹ := by
                rw [pow_succ]; field_simp [hr₁_pos.ne']
            _ ≤ M_sup * (r₁ ^ n)⁻¹ := mul_le_mul_of_nonneg_right hE_bd (by positivity)
    _ = M_sup * (r₁ ^ n)⁻¹ * (b - a) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma deltaDomain_quantitative_one
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R) (α : ℝ)
    {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (deltaDomain φ R)) :
    ∃ C_in > 0, ∀ ε > 0, ∀ K ≥ 0, ∀ δ₀ > 0,
      (∀ w ∈ deltaDomain φ R, ‖1 - w‖ < δ₀ → ‖E w‖ ≤ K * ‖1 - w‖ ^ (-α)) →
      ∀ᶠ n : ℕ in atTop,
        ‖iteratedDeriv n E 0 / (n.factorial : ℂ)‖ ≤ (K * C_in + ε) * (n : ℝ) ^ (α - 1) := by
  let φ' : ℝ := (φ + Real.pi / 2) / 2
  have hφ_lt_φ' : φ < φ' := by dsimp only [φ']; linarith
  have hφ'0 : 0 < φ' := hφ0.trans hφ_lt_φ'
  have hφ'π : φ' < Real.pi / 2 := by dsimp only [φ']; linarith
  have hφ'π' : φ' < Real.pi := hφ'π.trans (half_lt_self Real.pi_pos)
  let R' : ℝ := min ((1 + R) / 2) (3 / 2)
  have hR'1 : 1 < R' := lt_min (by linarith) (by norm_num)
  have hR'R : R' < R := (min_le_left _ _).trans_lt (by linarith)
  have hR'32 : R' ≤ 3 / 2 := min_le_right _ _
  have hsin_pos : 0 < Real.sin φ' := Real.sin_pos_of_pos_of_lt_pi hφ'0 hφ'π'
  have hcos_pos : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'π⟩
  let M : ℝ := (1 / 4) * min 1 (Real.cos φ' / Real.sin φ')
  have hM0 : 0 < M := mul_pos (by norm_num) (lt_min zero_lt_one (div_pos hcos_pos hsin_pos))
  have hM14 : M ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq
    (mul_one _)
  have hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ') :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  let c₁ : ℝ := min (1 / (2 + 1 / M)) (1 / (Real.pi * (1 + 2 * M)))
  have hc₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  let C_α : ℝ := max (c₁ ^ (-α)) ((M + 1) ^ (-α))
  have hCα_pos : 0 < C_α := lt_max_of_lt_left (Real.rpow_pos_of_pos hc₁0 _)
  let I_α : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-α) * Real.exp (-(M / 2) * t)
  have hI_nn : 0 ≤ I_α := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _) (Real.exp_pos _).le
  let C_in : ℝ := Real.pi⁻¹ * (2 * Real.exp (5 / 2)) * Real.sqrt (M ^ 2 + 9 / 4) * C_α * (I_α + 1)
  refine ⟨C_in, by positivity, fun ε hε K hK δ₀ hδ₀ hE_bd ↦ ?_⟩
  let δ₁ : ℝ := min (Real.pi / 4) (δ₀ / (4 + 4 * M))
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁pi3 : δ₁ < Real.pi / 3 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  let r₁ : ℝ := min ((1 + R') / 2) (1 + M * δ₁ / 2)
  have hr₁1 : 1 < r₁ := lt_min (by linarith) (by linarith [mul_pos hM0 hδ₁0])
  have hr₁R' : r₁ < R' := (min_le_left _ _).trans_lt (by linarith)
  have hsub_dom : deltaDomain φ' R' ⊆ deltaDomain φ R := deltaDomain_mono hφ_lt_φ'.le hR'R.le
  let K_out : Set ℂ :=
    Metric.sphere (0 : ℂ) r₁ ∩ {w : ℂ | (w - 1).re ≤ Real.cos φ' * ‖w - 1‖}
  have hKout_cpt : IsCompact K_out :=
    (isCompact_sphere 0 r₁).inter_right <|
      isClosed_le (Complex.continuous_re.comp (continuous_id.sub continuous_const))
        (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))
  have hKout_sub : K_out ⊆ deltaDomain φ R := by
    intro w hw
    have hw_norm : ‖w‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hw.1
    have hw_ne1 : w ≠ 1 := fun h ↦ by subst h; simp at hw_norm; linarith
    have hcos_lt : Real.cos φ' < Real.cos φ :=
      Real.strictAntiOn_cos ⟨hφ0.le, by linarith [Real.pi_pos]⟩ ⟨hφ'0.le, hφ'π'.le⟩ hφ_lt_φ'
    rw [mem_deltaDomain_iff_re_lt_cos_mul_norm hφ0.le (hφ_lt_φ'.trans hφ'π')]
    exact ⟨hw_norm ▸ hr₁R'.trans hR'R,
      hw.2.trans_lt (mul_lt_mul_of_pos_right hcos_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne1)))⟩
  obtain ⟨M_sup, hMsup_nn, hMsup_bd⟩ :
      ∃ M_sup : ℝ, 0 ≤ M_sup ∧ ∀ w ∈ K_out, ‖E w‖ ≤ M_sup := by
    rcases K_out.eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨0, le_rfl, fun w hw ↦ by simp [h_emp] at hw⟩
    · obtain ⟨w₀, _, hw₀_max⟩ :=
        hKout_cpt.exists_isMaxOn h_ne (hE.continuousOn.norm.mono hKout_sub)
      exact ⟨‖E w₀‖, norm_nonneg _, fun w hw ↦ hw₀_max hw⟩
  have hev_small : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < min (1 / 2) (M * δ₁ / 4) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  have hev_out : ∀ᶠ n : ℕ in atTop, M_sup * (r₁ ^ n)⁻¹ ≤ ε * (n : ℝ) ^ (α - 1) := by
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α) * Real.exp (-Real.log r₁ * (n : ℝ)))
        atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - α) (Real.log r₁) (Real.log_pos hr₁1)).comp
        tendsto_natCast_atTop_atTop
    have htend' : Tendsto (fun n : ℕ ↦ M_sup * ((n : ℝ) ^ (1 - α) * (r₁ ^ n)⁻¹))
        atTop (𝓝 0) := by
      have hcongr : Tendsto
          (fun n : ℕ ↦ (n : ℝ) ^ (1 - α) * (r₁ ^ n)⁻¹) atTop (𝓝 0) :=
        htend.congr' (Eventually.of_forall fun n ↦ by
          congr 1
          rw [neg_mul, Real.exp_neg, show Real.log r₁ * (n : ℝ) = (n : ℝ) * Real.log r₁ by ring,
            Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans hr₁1)])
      simpa only [mul_zero] using tendsto_const_nhds.mul hcongr
    filter_upwards [eventually_ge_atTop 1, htend'.eventually (gt_mem_nhds hε)] with n hn hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_pos : 0 < (n : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hn_pos _
    have hmul : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hn_pos]; simp
    have h1 := mul_lt_mul_of_pos_right hlt hrpow_pos
    calc M_sup * (r₁ ^ n)⁻¹
        = M_sup * ((n : ℝ) ^ (1 - α) * (r₁ ^ n)⁻¹) * (n : ℝ) ^ (α - 1) := by
          linear_combination -M_sup * (r₁ ^ n)⁻¹ * hmul
      _ ≤ ε * (n : ℝ) ^ (α - 1) := h1.le
  filter_upwards [hev_small, hev_out, eventually_ge_atTop 3] with n hn_small hn_out hn3
  let θ_star : ℝ := (r₁ - 1 + 1 / (n : ℝ)) / M
  have hθ_pos : 0 < θ_star :=
    div_pos (by linarith [hr₁1, show (0 : ℝ) < 1 / (n : ℝ) by positivity]) hM0
  have h1n_lt : 1 / (n : ℝ) < M * δ₁ / 4 := hn_small.trans_le (min_le_right _ _)
  have hθ_lt_δ₁ : θ_star < δ₁ := by
    have : r₁ ≤ 1 + M * δ₁ / 2 := min_le_right _ _
    rw [div_lt_iff₀ hM0, mul_comm δ₁ M]; linarith only [this, h1n_lt, mul_pos hM0 hδ₁0]
  have hθ_pi3 : θ_star < Real.pi / 3 := hθ_lt_δ₁.trans hδ₁pi3
  have hθ_pi : θ_star < Real.pi := hθ_pi3.trans (by linarith [Real.pi_pos])
  have hθ_eq : r₁ = 1 - 1 / (n : ℝ) + M * θ_star := by
    dsimp only [θ_star]; field_simp [hM0.ne']; ring
  let r : ℝ → ℝ := fun θ ↦ min (1 - 1 / (n : ℝ) + M * |θ|) r₁
  have hr_def : ∀ θ : ℝ, r θ = min (1 - 1 / (n : ℝ) + M * |θ|) r₁ := fun _ ↦ rfl
  have hgeo := delta_ramp_mem_and_norm hφ'0 hφ'π hR'32 hr₁1 hr₁R' hM0 hMcot
    hθ_pos hθ_pi3 hn3 hθ_eq
  let ϑ : Fin 5 → ℝ := ![-Real.pi, -θ_star, 0, θ_star, Real.pi]
  let slope : Fin 4 → ℝ := ![0, -M, M, 0]
  have hϑ0 : ϑ 0 = -Real.pi := rfl
  have hϑ1 : ϑ 1 = -θ_star := rfl
  have hϑ2 : ϑ 2 = 0 := rfl
  have hϑ3 : ϑ 3 = θ_star := rfl
  have hϑ4 : ϑ 4 = Real.pi := rfl
  have hϑ_mono : Monotone ϑ := by
    have hstep : ∀ k : Fin 4, ϑ k.castSucc ≤ ϑ k.succ := fun k ↦ by
      fin_cases k
      · change -Real.pi ≤ -θ_star; linarith only [hθ_pi]
      · change -θ_star ≤ 0; linarith only [hθ_pos]
      · change (0 : ℝ) ≤ θ_star; linarith only [hθ_pos]
      · change θ_star ≤ Real.pi; linarith only [hθ_pi]
    exact Fin.monotone_iff_le_succ.mpr hstep
  have hr_per : r (-Real.pi) = r Real.pi := by simp [r, abs_neg]
  have hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < r θ ∧ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R := fun θ hθ ↦
    ⟨by linarith only [(hgeo.1 θ hθ).1], hsub_dom (hgeo.1 θ hθ).2.2⟩
  have hr_aff : ∀ j : Fin 4, ∀ θ ∈ Set.Icc (ϑ j.castSucc) (ϑ j.succ),
      r θ = r (ϑ j.castSucc) + slope j * (θ - ϑ j.castSucc) := by
    intro j θ hθ
    fin_cases j
    · change θ ∈ Set.Icc (-Real.pi) (-θ_star) at hθ
      have hm : M * θ_star ≤ M * (-θ) := mul_le_mul_of_nonneg_left (by linarith only [hθ.2]) hM0.le
      have hm2 : M * θ_star ≤ M * Real.pi := mul_le_mul_of_nonneg_left hθ_pi.le hM0.le
      have h1 : r θ = r₁ := min_eq_right (by
        rw [abs_of_nonpos (by linarith only [hθ.2, hθ_pos]), hθ_eq]; linarith only [hm])
      have h2 : r (-Real.pi) = r₁ := min_eq_right (by
        rw [abs_of_nonpos (by linarith only [Real.pi_pos]), hθ_eq]; linarith only [hm2])
      change r θ = r (-Real.pi) + 0 * (θ - -Real.pi); rw [h1, h2]; ring
    · change θ ∈ Set.Icc (-θ_star) 0 at hθ
      have hm : M * (-θ) ≤ M * θ_star := mul_le_mul_of_nonneg_left (by linarith only [hθ.1]) hM0.le
      have h1 : r θ = 1 - 1 / (n : ℝ) - M * θ := by
        rw [hr_def, abs_of_nonpos hθ.2, min_eq_left (by rw [hθ_eq]; linarith only [hm])]; ring
      have h2 : r (-θ_star) = r₁ := min_eq_right (by
        rw [abs_of_nonpos (by linarith only [hθ_pos]), hθ_eq]; linarith only)
      change r θ = r (-θ_star) + -M * (θ - -θ_star); rw [h1, h2, hθ_eq]; ring
    · change θ ∈ Set.Icc 0 θ_star at hθ
      have hm : M * θ ≤ M * θ_star := mul_le_mul_of_nonneg_left hθ.2 hM0.le
      have h1 : r θ = 1 - 1 / (n : ℝ) + M * θ := by
        rw [hr_def, abs_of_nonneg hθ.1, min_eq_left (by rw [hθ_eq]; linarith only [hm])]
      have h2 : r 0 = 1 - 1 / (n : ℝ) := by
        rw [hr_def, abs_zero, mul_zero, add_zero]
        exact min_eq_left (by linarith only [mul_pos hM0 hθ_pos, hθ_eq])
      change r θ = r 0 + M * (θ - 0); rw [h1, h2]; ring
    · change θ ∈ Set.Icc θ_star Real.pi at hθ
      have hm : M * θ_star ≤ M * θ := mul_le_mul_of_nonneg_left hθ.1 hM0.le
      have h1 : r θ = r₁ := min_eq_right (by
        rw [abs_of_nonneg (by linarith only [hθ.1, hθ_pos]), hθ_eq]; linarith only [hm])
      have h2 : r θ_star = r₁ := min_eq_right (by
        rw [abs_of_nonneg hθ_pos.le, hθ_eq])
      change r θ = r θ_star + 0 * (θ - θ_star); rw [h1, h2]; ring
  have hcauchy := deltaDomain_iteratedDeriv_div_factorial_eq_polar_integral hφ0 hφπ hR hE n
    hϑ_mono rfl rfl hr_per hr_mem hr_aff
  let g_int : Fin 4 → ℝ → ℂ := fun j θ ↦
    (E ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
      ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
    (((slope j : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))
  have hMsup_bd' : ∀ w : ℂ, ‖w‖ = r₁ → (w - 1).re ≤ Real.cos φ' * ‖w - 1‖ → ‖E w‖ ≤ M_sup :=
    fun w hw1 hw2 ↦ hMsup_bd w ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hw1, hw2⟩
  have hdom'_sub : deltaDomain φ' R' ⊆ deltaDomain φ' (r₁ + 1) :=
    deltaDomain_mono le_rfl (by linarith only [hR'32, hr₁1])
  have hnorm0 : ‖∫ θ in (ϑ 0)..(ϑ 1), g_int 0 θ‖ ≤ M_sup * (r₁ ^ n)⁻¹ * (Real.pi - θ_star) := by
    have h := delta_outer_piece_bound (n := n) hφ'0 hφ'π hr₁1
      (by linarith only [hθ_pi] : -Real.pi ≤ -θ_star) le_rfl
      (by linarith only [hθ_pos, Real.pi_pos]) hE hMsup_bd' hr_mem
      (fun θ hθ ↦ min_eq_right (by
        have hm := mul_le_mul_of_nonneg_left (by linarith only [hθ.2] : θ_star ≤ -θ) hM0.le
        rw [abs_of_nonpos (by linarith only [hθ.2, hθ_pos]), hθ_eq]; linarith only [hm]))
      (fun θ hθ ↦ hdom'_sub (hgeo.1 θ ⟨hθ.1, by linarith only [hθ.2, hθ_pos, Real.pi_pos]⟩).2.2)
    have hrhs_eq : M_sup * (r₁ ^ n)⁻¹ * (-θ_star - -Real.pi) =
        M_sup * (r₁ ^ n)⁻¹ * (Real.pi - θ_star) := by ring
    simpa only [g_int, slope, Fin.isValue, Matrix.cons_val_zero, Complex.ofReal_zero,
      hϑ0, hϑ1] using h.trans_eq hrhs_eq
  have hnorm3 : ‖∫ θ in (ϑ 3)..(ϑ 4), g_int 3 θ‖ ≤ M_sup * (r₁ ^ n)⁻¹ * (Real.pi - θ_star) := by
    have h := delta_outer_piece_bound (n := n) hφ'0 hφ'π hr₁1
      (by linarith only [hθ_pi] : θ_star ≤ Real.pi) (by linarith only [hθ_pos, Real.pi_pos]) le_rfl
      hE hMsup_bd' hr_mem
      (fun θ hθ ↦ min_eq_right (by
        have hm := mul_le_mul_of_nonneg_left hθ.1 hM0.le
        rw [abs_of_nonneg (by linarith only [hθ.1, hθ_pos]), hθ_eq]; linarith only [hm]))
      (fun θ hθ ↦ hdom'_sub (hgeo.1 θ ⟨by linarith only [hθ.1, hθ_pos, Real.pi_pos], hθ.2⟩).2.2)
    have hs3 : slope 3 = 0 := rfl
    simpa only [g_int, hs3, Complex.ofReal_zero, hϑ3, hϑ4] using h
  have hinner_bd := fun s hs ↦ delta_inner_piece_bound hφ_lt_φ' hφ'0 hφ'π
    hR'R hR'32 hr₁1 hr₁R' hM0 hM14 hMcot hθ_pos hθ_pi3 hθ_pi hn3 hθ_eq hK hδ₁0
    (min_le_right _ _) hθ_lt_δ₁ h1n_lt hE hE_bd (s := s) hs
  have hnorm2 : ‖∫ θ in (ϑ 2)..(ϑ 3), g_int 2 θ‖ ≤
      K * (2 * Real.exp (5 / 2) * Real.sqrt (M ^ 2 + 9 / 4) * C_α * (I_α + 1)) *
        (n : ℝ) ^ (α - 1) := by
    have hs2 : slope 2 = (1 : ℝ) * M := by simp [slope]
    rw [hϑ2, hϑ3]
    simpa only [g_int, hs2, one_mul] using hinner_bd 1 (by norm_num)
  have hnorm1 : ‖∫ θ in (ϑ 1)..(ϑ 2), g_int 1 θ‖ ≤
      K * (2 * Real.exp (5 / 2) * Real.sqrt (M ^ 2 + 9 / 4) * C_α * (I_α + 1)) *
        (n : ℝ) ^ (α - 1) := by
    have hcomp : ∫ θ in (ϑ 1)..(ϑ 2), g_int 1 θ = ∫ θ in (0 : ℝ)..θ_star, g_int 1 (-θ) := by
      rw [hϑ1, hϑ2, ← neg_zero, ← intervalIntegral.integral_comp_neg]; simp
    rw [hcomp]
    have hcongr : ∫ θ in (0 : ℝ)..θ_star, g_int 1 (-θ) =
        ∫ θ in (0 : ℝ)..θ_star,
          (E ((r θ : ℂ) * Complex.exp ((((-1 : ℝ) * θ : ℝ) : ℂ) * Complex.I)) /
            ((r θ : ℂ) * Complex.exp ((((-1 : ℝ) * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
          (((((-1 : ℝ) * M : ℝ) : ℂ) + Complex.I * (r θ : ℂ)) *
            Complex.exp ((((-1 : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hrneg : r (-θ) = r θ := by simp only [r, abs_neg]
      have hs1 : slope 1 = (-1 : ℝ) * M := by simp [slope]
      simp only [g_int, hs1, hrneg, Complex.ofReal_neg, neg_mul, one_mul]
    rw [hcongr]
    exact hinner_bd (-1) (by norm_num)
  have hsum_bd : ‖∑ j : Fin 4, ∫ θ in (ϑ j.castSucc)..(ϑ j.succ), g_int j θ‖ ≤
      (2 * Real.pi) * (K * C_in * (n : ℝ) ^ (α - 1) + M_sup * (r₁ ^ n)⁻¹) := by
    have htri : ‖∑ j : Fin 4, ∫ θ in (ϑ j.castSucc)..(ϑ j.succ), g_int j θ‖ ≤
        ‖∫ θ in (ϑ 0)..(ϑ 1), g_int 0 θ‖ + ‖∫ θ in (ϑ 1)..(ϑ 2), g_int 1 θ‖ +
          ‖∫ θ in (ϑ 2)..(ϑ 3), g_int 2 θ‖ + ‖∫ θ in (ϑ 3)..(ϑ 4), g_int 3 θ‖ := by
      calc ‖∑ j : Fin 4, ∫ θ in (ϑ j.castSucc)..(ϑ j.succ), g_int j θ‖
          ≤ ∑ j : Fin 4, ‖∫ θ in (ϑ j.castSucc)..(ϑ j.succ), g_int j θ‖ := norm_sum_le _ _
        _ = ‖∫ θ in (ϑ 0)..(ϑ 1), g_int 0 θ‖ + ‖∫ θ in (ϑ 1)..(ϑ 2), g_int 1 θ‖ +
              ‖∫ θ in (ϑ 2)..(ϑ 3), g_int 2 θ‖ + ‖∫ θ in (ϑ 3)..(ϑ 4), g_int 3 θ‖ := by
            rw [Fin.sum_univ_four]; rfl
    have hC_eq : 2 * Real.pi * C_in =
        2 * (2 * Real.exp (5 / 2) * Real.sqrt (M ^ 2 + 9 / 4) * C_α * (I_α + 1)) := by
      dsimp only [C_in]; field_simp [Real.pi_pos.ne']
    calc _ ≤ M_sup * (r₁ ^ n)⁻¹ * (Real.pi - θ_star) +
          K * (2 * Real.exp (5 / 2) * Real.sqrt (M ^ 2 + 9 / 4) * C_α * (I_α + 1)) *
            (n : ℝ) ^ (α - 1) +
          K * (2 * Real.exp (5 / 2) * Real.sqrt (M ^ 2 + 9 / 4) * C_α * (I_α + 1)) *
            (n : ℝ) ^ (α - 1) +
          M_sup * (r₁ ^ n)⁻¹ * (Real.pi - θ_star) := htri.trans (by gcongr)
      _ = 2 * (Real.pi - θ_star) * (M_sup * (r₁ ^ n)⁻¹) +
          K * (2 * Real.pi * C_in) * (n : ℝ) ^ (α - 1) := by rw [hC_eq]; ring
      _ ≤ (2 * Real.pi) * (M_sup * (r₁ ^ n)⁻¹) +
            (2 * Real.pi) * (K * C_in * (n : ℝ) ^ (α - 1)) := by
          have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * (Real.pi - θ_star) ≤ 2 * Real.pi)
            (by positivity : 0 ≤ M_sup * (r₁ ^ n)⁻¹)
          linarith [show K * (2 * Real.pi * C_in) * (n : ℝ) ^ (α - 1) =
            (2 * Real.pi) * (K * C_in * (n : ℝ) ^ (α - 1)) by ring]
      _ = (2 * Real.pi) * (K * C_in * (n : ℝ) ^ (α - 1) + M_sup * (r₁ ^ n)⁻¹) := by ring
  have hnorm_2pi : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hcauchy, norm_mul, hnorm_2pi]
  calc (2 * Real.pi)⁻¹ * ‖∑ j : Fin 4, ∫ θ in (ϑ j.castSucc)..(ϑ j.succ), g_int j θ‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (K * C_in * (n : ℝ) ^ (α - 1) + M_sup * (r₁ ^ n)⁻¹)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = K * C_in * (n : ℝ) ^ (α - 1) + M_sup * (r₁ ^ n)⁻¹ := by field_simp [Real.pi_pos.ne']
    _ ≤ K * C_in * (n : ℝ) ^ (α - 1) + ε * (n : ℝ) ^ (α - 1) := add_le_add le_rfl hn_out
    _ = (K * C_in + ε) * (n : ℝ) ^ (α - 1) := by ring

private lemma iteratedDeriv_comp_const_mul_eq {U : Set ℂ} (hU : IsOpen U) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E U) (ρ : ℂ) :
    ∀ n : ℕ, ∀ w : ℂ, ρ * w ∈ U →
      iteratedDeriv n (fun u ↦ E (ρ * u)) w = ρ ^ n * iteratedDeriv n E (ρ * w) := by
  intro n
  induction n generalizing E with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have hopen : IsOpen {u : ℂ | ρ * u ∈ U} := hU.preimage (continuous_const.mul continuous_id)
    have hev : deriv (fun u ↦ E (ρ * u)) =ᶠ[𝓝 w] fun u ↦ ρ * deriv E (ρ * u) := by
      filter_upwards [hopen.mem_nhds hw] with u hu
      have hEat := (hE.differentiableAt (hU.mem_nhds hu)).hasDerivAt
      have hmul : HasDerivAt (fun x ↦ ρ * x) ρ u := by simpa using (hasDerivAt_id u).const_mul ρ
      simpa [Function.comp_def, mul_comm] using (hEat.comp u hmul).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_const_mul_field]
    exact (congrArg (ρ * ·) (ih (hE.analyticOnNhd hU).deriv.differentiableOn w hw)).trans
      (by rw [pow_succ']; ring)

private lemma tendsto_mul_deltaDomain_to_rescaledDeltaDomain {φ R : ℝ}
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    Tendsto (fun w : ℂ ↦ ρ * w) (𝓝[deltaDomain φ R] 1) (𝓝[rescaledDeltaDomain ρ φ R] ρ) := by
  have hc : ContinuousAt (fun w : ℂ ↦ ρ * w) 1 :=
    (continuous_const.mul continuous_id).continuousAt
  have htend0 : Tendsto (fun w : ℂ ↦ ρ * w) (𝓝[deltaDomain φ R] 1) (𝓝 ρ) := by
    simpa [mul_one] using hc.mono_left nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨htend0, eventually_nhdsWithin_of_forall fun w hw ↦ by
    rw [mem_rescaledDeltaDomain_iff, mul_div_cancel_left₀ w hρ]; exact hw⟩

private lemma rescaled_to_unit_deltaDomain_isBigO {φ R α : ℝ}
    {ρ : ℂ} (hρ : ρ ≠ 0) {E : ℂ → ℂ}
    (hE_O : E =O[𝓝[rescaledDeltaDomain ρ φ R] ρ] (fun z ↦ ‖1 - z / ρ‖ ^ (-α))) :
    (fun w ↦ E (ρ * w)) =O[𝓝[deltaDomain φ R] 1] (fun w ↦ ‖1 - w‖ ^ (-α)) :=
  (hE_O.comp_tendsto (tendsto_mul_deltaDomain_to_rescaledDeltaDomain hρ)).congr_right fun w ↦ by
    simp only [Function.comp_def, mul_div_cancel_left₀ w hρ]

private lemma rescaled_to_unit_deltaDomain_isLittleO {φ R α : ℝ}
    {ρ : ℂ} (hρ : ρ ≠ 0) {E : ℂ → ℂ}
    (hE_o : E =o[𝓝[rescaledDeltaDomain ρ φ R] ρ] (fun z ↦ ‖1 - z / ρ‖ ^ (-α))) :
    (fun w ↦ E (ρ * w)) =o[𝓝[deltaDomain φ R] 1] (fun w ↦ ‖1 - w‖ ^ (-α)) :=
  (hE_o.comp_tendsto (tendsto_mul_deltaDomain_to_rescaledDeltaDomain hρ)).congr_right fun w ↦ by
    simp only [Function.comp_def, mul_div_cancel_left₀ w hρ]

/-- **Flajolet–Odlyzko big-$O$ transfer theorem.** If `0 < φ < π / 2`, `1 < R`, `ρ ≠ 0`, `E` is
holomorphic on `rescaledDeltaDomain ρ φ R`, and `E z = O(|1 - z / ρ| ^ (-α))` as `z → ρ` in
`rescaledDeltaDomain ρ φ R`, then `iteratedDeriv n E 0 / n! = O(n ^ (α - 1) * (‖ρ‖ ^ n)⁻¹)` as
`n → ∞`. -/
theorem isBigO_iteratedDeriv_div_factorial_of_deltaDomain
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    {ρ : ℂ} (hρ : ρ ≠ 0) {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (rescaledDeltaDomain ρ φ R))
    (α : ℝ) (hE_O : E =O[𝓝[rescaledDeltaDomain ρ φ R] ρ] (fun z ↦ ‖1 - z / ρ‖ ^ (-α))) :
    (fun n : ℕ ↦ iteratedDeriv n E 0 / (n.factorial : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * (‖ρ‖ ^ n)⁻¹) := by
  have hφπ' : φ < Real.pi := hφπ.trans (half_lt_self Real.pi_pos)
  let E₁ : ℂ → ℂ := fun w ↦ E (ρ * w)
  have hE₁ : DifferentiableOn ℂ E₁ (deltaDomain φ R) :=
    hE.comp (differentiableOn_const ρ |>.mul differentiableOn_id) fun w hw ↦ by
      rw [mem_rescaledDeltaDomain_iff, mul_div_cancel_left₀ w hρ]; exact hw
  have hE₁_O := rescaled_to_unit_deltaDomain_isBigO hρ hE_O
  obtain ⟨K, hK, hev_O⟩ := hE₁_O.exists_nonneg
  have hev_ball : ∀ᶠ w in 𝓝[deltaDomain φ R] (1 : ℂ), ‖E₁ w‖ ≤ K * ‖1 - w‖ ^ (-α) := by
    filter_upwards [hev_O.bound] with w hw
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hw
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ball
  obtain ⟨δ₀, hδ₀, hbd⟩ := hev_ball
  obtain ⟨C_in, _, hquant⟩ := deltaDomain_quantitative_one hφ0 hφπ hR α hE₁
  have hquant1 := hquant 1 zero_lt_one K hK δ₀ hδ₀ fun w hw hdist ↦
    hbd (by simpa [dist_eq_norm, norm_sub_rev] using hdist) hw
  have hres_open : IsOpen (rescaledDeltaDomain ρ φ R) := isOpen_rescaledDeltaDomain hφ0.le hφπ'
  have hzero_res : (0 : ℂ) ∈ rescaledDeltaDomain ρ φ R := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain hφπ' (zero_lt_one.trans hR)
  refine IsBigO.of_bound (K * C_in + 1) ?_
  filter_upwards [hquant1, eventually_ge_atTop 1] with n hn hge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
  have hcomp : iteratedDeriv n E₁ 0 = ρ ^ n * iteratedDeriv n E 0 := by
    simpa [E₁, mul_zero] using
      iteratedDeriv_comp_const_mul_eq hres_open hE ρ n 0 (by simpa using hzero_res)
  have hfac_eq : iteratedDeriv n E 0 / (n.factorial : ℂ) =
      (ρ ^ n)⁻¹ * (iteratedDeriv n E₁ 0 / (n.factorial : ℂ)) := by
    rw [hcomp, mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hρ), one_mul]
  have hrhs_nn : 0 ≤ (n : ℝ) ^ (α - 1) * (‖ρ‖ ^ n)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) (by positivity)
  rw [hfac_eq, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hrhs_nn]
  calc (‖ρ‖ ^ n)⁻¹ * ‖iteratedDeriv n E₁ 0 / (n.factorial : ℂ)‖
      ≤ (‖ρ‖ ^ n)⁻¹ * ((K * C_in + 1) * (n : ℝ) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (K * C_in + 1) * ((n : ℝ) ^ (α - 1) * (‖ρ‖ ^ n)⁻¹) := by ring

/-- **Flajolet–Odlyzko little-$o$ transfer theorem.** If `0 < φ < π / 2`, `1 < R`, `ρ ≠ 0`, `E` is
holomorphic on `rescaledDeltaDomain ρ φ R`, and `E z = o(|1 - z / ρ| ^ (-α))` as `z → ρ` in
`rescaledDeltaDomain ρ φ R`, then `iteratedDeriv n E 0 / n! = o(n ^ (α - 1) * (‖ρ‖ ^ n)⁻¹)` as
`n → ∞`. -/
theorem isLittleO_iteratedDeriv_div_factorial_of_deltaDomain
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    {ρ : ℂ} (hρ : ρ ≠ 0) {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (rescaledDeltaDomain ρ φ R))
    (α : ℝ) (hE_o : E =o[𝓝[rescaledDeltaDomain ρ φ R] ρ] (fun z ↦ ‖1 - z / ρ‖ ^ (-α))) :
    (fun n : ℕ ↦ iteratedDeriv n E 0 / (n.factorial : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * (‖ρ‖ ^ n)⁻¹) := by
  have hφπ' : φ < Real.pi := hφπ.trans (half_lt_self Real.pi_pos)
  have hres_open : IsOpen (rescaledDeltaDomain ρ φ R) := isOpen_rescaledDeltaDomain hφ0.le hφπ'
  have hzero_res : (0 : ℂ) ∈ rescaledDeltaDomain ρ φ R := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain hφπ' (zero_lt_one.trans hR)
  let E₁ : ℂ → ℂ := fun w ↦ E (ρ * w)
  have hE₁ : DifferentiableOn ℂ E₁ (deltaDomain φ R) :=
    hE.comp (differentiableOn_const ρ |>.mul differentiableOn_id) fun w hw ↦ by
      rw [mem_rescaledDeltaDomain_iff, mul_div_cancel_left₀ w hρ]; exact hw
  have hE₁_o := rescaled_to_unit_deltaDomain_isLittleO hρ hE_o
  obtain ⟨C_in, hCin_pos, hquant⟩ := deltaDomain_quantitative_one hφ0 hφπ hR α hE₁
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev_o := (hE₁_o.bound (by positivity : 0 < c / (2 * C_in)))
  have hev_ball : ∀ᶠ w in 𝓝[deltaDomain φ R] (1 : ℂ),
      ‖E₁ w‖ ≤ (c / (2 * C_in)) * ‖1 - w‖ ^ (-α) := by
    filter_upwards [hev_o] with w hw
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hw
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ball
  obtain ⟨δ₀, hδ₀, hbd⟩ := hev_ball
  have hquant_c := hquant (c / 2) (by positivity) (c / (2 * C_in)) (by positivity) δ₀ hδ₀
    fun w hw hdist ↦ hbd (by simpa [dist_eq_norm, norm_sub_rev] using hdist) hw
  filter_upwards [hquant_c, eventually_ge_atTop 1] with n hn hge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
  have hcomp : iteratedDeriv n E₁ 0 = ρ ^ n * iteratedDeriv n E 0 := by
    simpa [E₁, mul_zero] using
      iteratedDeriv_comp_const_mul_eq hres_open hE ρ n 0 (by simpa using hzero_res)
  have hfac_eq : iteratedDeriv n E 0 / (n.factorial : ℂ) =
      (ρ ^ n)⁻¹ * (iteratedDeriv n E₁ 0 / (n.factorial : ℂ)) := by
    rw [hcomp, mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hρ), one_mul]
  have hrhs_nn : 0 ≤ (n : ℝ) ^ (α - 1) * (‖ρ‖ ^ n)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) (by positivity)
  have hC_eq : c / (2 * C_in) * C_in + c / 2 = c := by field_simp [hCin_pos.ne']; ring
  rw [hfac_eq, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hrhs_nn]
  calc (‖ρ‖ ^ n)⁻¹ * ‖iteratedDeriv n E₁ 0 / (n.factorial : ℂ)‖
      ≤ (‖ρ‖ ^ n)⁻¹ * ((c / (2 * C_in) * C_in + c / 2) * (n : ℝ) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = c * ((n : ℝ) ^ (α - 1) * (‖ρ‖ ^ n)⁻¹) := by rw [hC_eq]; ring

/-! ### Asymptotic Equivalence Transfer and Witnesses -/

private lemma hasFPowerSeriesOnBall_of_hasSum_ball
    {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℂ, ‖y‖ < R → HasSum (fun n : ℕ ↦ c n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
      exact hr'
    have hs := hsum (r' : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg r'.val_nonneg] using hr'_lt)
    have hbd : Tendsto (fun n : ℕ ↦ ‖c n * (r' : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ ‖c n * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c n * (r' : ℂ) ^ n‖ ≤ C := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖c k * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.val_nonneg] using hle
  · have hy_lt : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hy
      exact hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hsum y hy_lt

private lemma hasFPowerSeriesOnBall_iteratedDeriv_div_factorial {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = c n := by
  have hfac := hf.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

private lemma hasFPowerSeriesOnBall_const_mul_one_sub_div_cpow {c ρ α : ℂ} (hρ : ρ ≠ 0) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ c * (1 - z / ρ) ^ (-α))
      (.ofScalars ℂ fun n : ℕ ↦ c * Ring.multichoose α n * (ρ ^ n)⁻¹) 0
      (ENNReal.ofReal ‖ρ‖) := by
  have hball := Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose α
  refine hasFPowerSeriesOnBall_of_hasSum_ball (norm_pos_iff.mpr hρ) fun y hy ↦ ?_
  have hyρ : ‖y / ρ‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hρ)]; exact hy
  have hyρ_eb : y / ρ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]; exact hyρ
  have h1y : 1 / (1 - y / ρ) ^ α = (1 - y / ρ) ^ (-α) := by rw [one_div, Complex.cpow_neg]
  have hsum1 := (hball.hasSum hyρ_eb).mul_left c
  rw [zero_add, h1y] at hsum1
  refine hsum1.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_pow, inv_eq_one_div]
  ring

/-- **Complex $\Delta$-domain asymptotic equivalence transfer.** If `0 < φ < π / 2`, `1 < R`,
`c ≠ 0`, `ρ ≠ 0`, `α : ℂ` avoids nonpositive integers (`∀ k : ℕ, α ≠ -k`), `f` is holomorphic on
`rescaledDeltaDomain ρ φ R`, and `f z - a₀ - c * (1 - z / ρ) ^ (-α) = o(|1 - z / ρ| ^ (-α.re))`
as `z → ρ` in `rescaledDeltaDomain ρ φ R`, then
`(n ↦ iteratedDeriv n f 0 / n!) ~[atTop] (n ↦ c / Γ(α) * n ^ (α - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    {c ρ α a₀ : ℂ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℂ))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (rescaledDeltaDomain ρ φ R))
    (hf_exp : (fun z : ℂ ↦ f z - a₀ - c * (1 - z / ρ) ^ (-α))
      =o[𝓝[rescaledDeltaDomain ρ φ R] ρ] (fun z ↦ ‖1 - z / ρ‖ ^ (-α.re))) :
    (fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)) ~[atTop]
      (fun n : ℕ ↦ c / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹) := by
  have hφπ' : φ < Real.pi := hφπ.trans (half_lt_self Real.pi_pos)
  have hres_open : IsOpen (rescaledDeltaDomain ρ φ R) := isOpen_rescaledDeltaDomain hφ0.le hφπ'
  have hzero_res : (0 : ℂ) ∈ rescaledDeltaDomain ρ φ R := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain hφπ' (zero_lt_one.trans hR)
  let g : ℂ → ℂ := fun z ↦ c * (1 - z / ρ) ^ (-α)
  let E : ℂ → ℂ := fun z ↦ f z - a₀ - g z
  have hg_diff : DifferentiableOn ℂ g (rescaledDeltaDomain ρ φ R) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.div_const ρ) |>.cpow_const
      fun z hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0.le hz).const_mul c
  have hE_diff : DifferentiableOn ℂ E (rescaledDeltaDomain ρ φ R) :=
    (hf.sub (differentiableOn_const a₀)).sub hg_diff
  have hE_o :=
    isLittleO_iteratedDeriv_div_factorial_of_deltaDomain hφ0 hφπ hR hρ hE_diff α.re hf_exp
  have hE_o' : (fun n : ℕ ↦ iteratedDeriv n E 0 / (n.factorial : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹) := by
    refine hE_o.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [one_mul, norm_mul, norm_inv, norm_pow,
      show ((n : ℂ) ^ (α - 1)) = ((n : ℝ) : ℂ) ^ (α - 1) from rfl,
      norm_mul, norm_inv, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.sub_re, Complex.one_re, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (norm_nonneg ρ)]
  have hg_fps := hasFPowerSeriesOnBall_const_mul_one_sub_div_cpow (c := c) (α := α) hρ
  have hg_coeff : ∀ n : ℕ, iteratedDeriv n g 0 / (n.factorial : ℂ) =
      c * Ring.multichoose α n * (ρ ^ n)⁻¹ :=
    fun n ↦ hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hg_fps n
  have ha0_an : AnalyticAt ℂ (fun _ : ℂ ↦ a₀) 0 := analyticAt_const
  have hg_an : AnalyticAt ℂ g 0 := hg_fps.analyticAt
  have hE_an : AnalyticAt ℂ E 0 := (hE_diff.analyticOnNhd hres_open) 0 hzero_res
  let r' : ℕ → ℂ := fun n ↦
    if n = 0 then iteratedDeriv 0 f 0 - c else iteratedDeriv n E 0 / (n.factorial : ℂ)
  have ha_eq : ∀ n : ℕ, iteratedDeriv n f 0 / (n.factorial : ℂ) =
      c * Ring.multichoose α n * (ρ ^ n)⁻¹ + r' n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [r']
    · have hid : iteratedDeriv n f 0 = iteratedDeriv n g 0 + iteratedDeriv n E 0 := by
        have hf_eq : f = ((fun _ : ℂ ↦ a₀) + g) + E := funext fun z ↦ by
          change f z = (a₀ + g z) + (f z - a₀ - g z); ring
        rw [hf_eq, iteratedDeriv_add ((ha0_an.add hg_an).contDiffAt (n := n))
          (hE_an.contDiffAt (n := n)), iteratedDeriv_add (ha0_an.contDiffAt (n := n))
          (hg_an.contDiffAt (n := n)), iteratedDeriv_const]
        simp [hn0]
      simp only [r', hn0, ↓reduceIte]
      rw [hid, add_div, hg_coeff n]
  have hr'_o : r' =o[atTop] (fun n : ℕ ↦ (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹) :=
    hE_o'.congr' (eventually_ne_atTop 0 |>.mono fun n hn ↦ by simp [r', hn]) EventuallyEq.rfl
  exact Complex.isEquivalent_of_eq_multichoose_mul_inv_pow_add_isLittleO hc hρ hα ha_eq hr'_o

/-- **Real $\Delta$-domain asymptotic equivalence transfer.** If `0 < φ < π / 2`, `1 < R`,
`c ≠ 0`, `0 < ρ`, `α : ℝ` avoids nonpositive integers (`∀ k : ℕ, α ≠ -k`), `(a : ℕ → ℝ)` has a
generating function `f` on a complex neighborhood of `0` that extends holomorphically to
`rescaledDeltaDomain ρ φ R`, and `f z - a₀ - c * (1 - z / ρ) ^ (-α) = o(|1 - z / ρ| ^ (-α))`
as `z → ρ` in `rescaledDeltaDomain ρ φ R`, then
`a ~[atTop] (n ↦ c / Γ(α) * n ^ (α - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_coeff_of_deltaDomain_real
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    {c ρ α a₀ : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ) (hα : ∀ k : ℕ, α ≠ -(k : ℝ))
    {a : ℕ → ℝ} {f : ℂ → ℂ}
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (f z))
    (hf : DifferentiableOn ℂ f (rescaledDeltaDomain (ρ : ℂ) φ R))
    (hf_exp : (fun z : ℂ ↦ f z - (a₀ : ℂ) - (c : ℂ) * (1 - z / (ρ : ℂ)) ^ (-(α : ℂ)))
      =o[𝓝[rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)] (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-α))) :
    a ~[atTop] (fun n : ℕ ↦ c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹) := by
  rw [Metric.eventually_nhds_iff] at ha
  obtain ⟨r₀, hr₀, hsum_ball⟩ := ha
  have hfps : HasFPowerSeriesOnBall f (.ofScalars ℂ fun n : ℕ ↦ (a n : ℂ)) 0
      (ENNReal.ofReal (r₀ / 2)) :=
    hasFPowerSeriesOnBall_of_hasSum_ball (half_pos hr₀) fun y hy ↦
      hsum_ball (by simpa [dist_zero_right] using hy.trans (half_lt_self hr₀))
  have ha_eq : ∀ n : ℕ, (a n : ℂ) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
    fun n ↦ (hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hfps n).symm
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hα' : ∀ k : ℕ, (α : ℂ) ≠ -(k : ℂ) := fun k hk ↦ hα k (by exact_mod_cast hk)
  have heq_C := isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain hφ0 hφπ hR hc' hρ' hα' hf
    (by simpa using hf_exp)
  have heq_C' : (fun n : ℕ ↦ ((a n : ℝ) : ℂ)) ~[atTop]
      (fun n : ℕ ↦ ((c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹ : ℝ) : ℂ)) := by
    refine (heq_C.congr_left (Eventually.of_forall fun n ↦ (ha_eq n).symm)).congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.Gamma_ofReal,
      Complex.ofReal_cpow hn_nn, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_pow]
  have hlo := heq_C'.isLittleO
  change (fun n : ℕ ↦ a n - c / Real.Gamma α * (n : ℝ) ^ (α - 1) * (ρ ^ n)⁻¹) =o[atTop] _
  rw [Asymptotics.isLittleO_iff] at hlo ⊢
  intro ε hε
  filter_upwards [hlo hε] with n hn
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hn

/-- **Positive $\Delta$-domain transfer witness.** The complex function
`f z = 1 + 3 * (1 - z / 2) ^ (-1 / 2) + (1 - z / 3)⁻¹` is holomorphic on
`rescaledDeltaDomain 2 (π / 4) (5 / 4)`, admits the asymptotic expansion
`4 + 3 * (1 - z / 2) ^ (-1 / 2) + o(|1 - z / 2| ^ (-1 / 2))` as `z → 2` in that $\Delta$-domain,
and satisfies `iteratedDeriv n f 0 / n! ~ 3 / Γ(1 / 2) * n ^ (-1 / 2) * (2 ^ n)⁻¹`. -/
theorem exists_deltaDomain_transfer_witness_complex :
    ∃ (f : ℂ → ℂ),
      DifferentiableOn ℂ f (rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)) ∧
      ((fun z ↦ f z - 4 - 3 * (1 - z / 2) ^ (-(1 / 2 : ℂ)))
        =o[𝓝[rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)] 2]
        (fun z ↦ ‖1 - z / 2‖ ^ (-(1 / 2 : ℝ)))) ∧
      ((fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)) ~[atTop]
        (fun n : ℕ ↦ 3 / Complex.Gamma (1 / 2 : ℂ) * (n : ℂ) ^ ((1 / 2 : ℂ) - 1) *
          ((2 : ℂ) ^ n)⁻¹)) := by
  let f : ℂ → ℂ := fun z ↦ 1 + 3 * (1 - z / 2) ^ (-(1 / 2 : ℂ)) + (1 - z / 3)⁻¹
  have hdiff : DifferentiableOn ℂ f (rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z / 2) ^ (-(1 / 2 : ℂ)))
        (rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)) :=
      ((differentiableOn_const 1).sub (differentiableOn_id.div_const 2)).cpow_const
        fun z hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz
    have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z / 3)⁻¹)
        (rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)) := by
      refine ((differentiableOn_const 1).sub (differentiableOn_id.div_const 3)).inv fun z hz ↦ ?_
      rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff, norm_div] at hz
      have hz2 : ‖z‖ < 5 / 2 := by have := hz.1; norm_num at this; linarith
      intro h0
      have : ‖z / 3‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_div] at this; norm_num at this; linarith
    exact ((differentiableOn_const 1).add (h1.const_mul 3)).add h2
  have hexp : (fun z ↦ f z - 4 - 3 * (1 - z / 2) ^ (-(1 / 2 : ℂ)))
      =o[𝓝[rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)] 2]
      (fun z ↦ ‖1 - z / 2‖ ^ (-(1 / 2 : ℝ))) := by
    have hrem : ∀ z : ℂ, f z - 4 - 3 * (1 - z / 2) ^ (-(1 / 2 : ℂ)) = (1 - z / 3)⁻¹ - 3 :=
      fun z ↦ by dsimp only [f]; ring
    simp_rw [hrem]
    have htend0 : Tendsto (fun z : ℂ ↦ ‖(1 - z / 3)⁻¹ - 3‖)
        (𝓝[rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)] 2) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ ‖(1 - z / 3)⁻¹ - 3‖) 2 :=
        ((ContinuousAt.inv₀ (by fun_prop) (by norm_num)).sub continuousAt_const).norm
      simpa [show (1 - (2 : ℂ) / 3)⁻¹ - 3 = 0 by norm_num] using
        hcont.mono_left nhdsWithin_le_nhds
    have hnorm_tend : Tendsto (fun z : ℂ ↦ ‖1 - z / 2‖)
        (𝓝[rescaledDeltaDomain 2 (Real.pi / 4) (5 / 4)] 2) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ ‖1 - z / 2‖) 2 := by fun_prop
      simpa [show (1 - (2 : ℂ) / 2) = 0 by norm_num] using hcont.mono_left nhdsWithin_le_nhds
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [htend0.eventually (gt_mem_nhds hc),
      hnorm_tend.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz0 hz1 hmem
    have hne : 0 < ‖1 - z / 2‖ := by
      rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hmem
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hmem.2.1))
    have hrpow_ge : 1 ≤ ‖1 - z / 2‖ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hne.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos hne _) |>.mpr
        (Real.rpow_le_one hne.le hz1.le (by norm_num))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hne.le _)]
    calc ‖(1 - z / 3)⁻¹ - 3‖ ≤ c := hz0.le
      _ = c * 1 := (mul_one c).symm
      _ ≤ c * ‖1 - z / 2‖ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrpow_ge hc.le
  have hα : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := by
    intro k hk; have := congrArg Complex.re hk; norm_num at this
    linarith [show (0 : ℝ) ≤ k by positivity]
  refine ⟨f, hdiff, hexp, ?_⟩
  simpa [show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num] using
    isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain (by positivity)
      (by linarith [Real.pi_pos]) (by norm_num) (by norm_num) (by norm_num) hα hdiff
      (by simpa [show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num] using hexp)

/-- **Sharpness witness at `α = -1`.** For `f z = 1 - z`, the expansion
`f z - 0 - 1 * (1 - z / 1) ^ (-(-1 : ℂ)) = 0 = o(|1 - z| ^ 1)` holds on
`rescaledDeltaDomain 1 (π / 4) 2`, yet `α = -1` lies at a nonpositive integer (`k = 1`),
`iteratedDeriv n f 0 / n! = 0` for all `n ≥ 2`, and no nonzero constant `C ≠ 0` can satisfy
`iteratedDeriv n f 0 / n! ~ C * n ^ (-2)`. -/
theorem alpha_neg_one_sharpness_witness :
    let f : ℂ → ℂ := fun z ↦ 1 - z
    DifferentiableOn ℂ f (rescaledDeltaDomain 1 (Real.pi / 4) 2) ∧
    ((fun z : ℂ ↦ f z - 0 - 1 * (1 - z / 1) ^ (-(-1 : ℂ)))
      =o[𝓝[rescaledDeltaDomain 1 (Real.pi / 4) 2] 1] (fun z : ℂ ↦ ‖1 - z / 1‖ ^ (-(-1 : ℝ)))) ∧
    (¬ ∀ k : ℕ, (-1 : ℂ) ≠ -(k : ℂ)) ∧
    (∀ n : ℕ, 2 ≤ n → iteratedDeriv n f 0 / (n.factorial : ℂ) = 0) ∧
    (∀ C : ℂ, C ≠ 0 →
      ¬ ((fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)) ~[atTop]
        (fun n : ℕ ↦ C * (n : ℂ) ^ ((-1 : ℂ) - 1)))) := by
  intro f
  have hzero_rem : ∀ z : ℂ, f z - 0 - 1 * (1 - z / 1) ^ (-(-1 : ℂ)) = 0 := fun z ↦ by simp [f]
  have hvanish : ∀ n : ℕ, 2 ≤ n → iteratedDeriv n f 0 / (n.factorial : ℂ) = 0 := by
    intro n hn
    have hd1 : deriv f = fun _ : ℂ ↦ (-1 : ℂ) := by
      ext z; exact ((hasDerivAt_id z).const_sub 1).deriv
    rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
    rw [show k + 2 = (k + 1) + 1 by ring, iteratedDeriv_succ', hd1, iteratedDeriv_const]
    simp
  refine ⟨(differentiable_const 1 |>.sub differentiable_id).differentiableOn, ?_, ?_, hvanish, ?_⟩
  · simp_rw [hzero_rem]; exact Asymptotics.isLittleO_zero _ _
  · intro h; exact h 1 (by norm_num)
  · intro C hC heq
    have hlim := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact mul_ne_zero hC fun h0 ↦ by
        rw [Complex.cpow_eq_zero_iff] at h0; exact Nat.cast_ne_zero.mpr hn h0.1)).mp heq
    have hzero_lim : Tendsto
        (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℂ)) / (C * (n : ℂ) ^ ((-1 : ℂ) - 1)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ by simp [hvanish n hn])
    exact one_ne_zero (tendsto_nhds_unique hlim hzero_lim)

end Combinatorics.Analytic
