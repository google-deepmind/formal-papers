module

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.CosinePower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Euler Trigonometric Beta Integrals and Full-Period Wallis Cosine Moments

This module establishes Euler's trigonometric Beta integral over `[0, π / 2]` for complex and real
exponents and evaluates the full-period even cosine-power moments over `[-π, π]` in terms of the
normalized central binomial sequence `Real.centralBinomHalf`:

1. **Euler trigonometric Beta integrals on `[0, π / 2]`**:
   - `Complex.integral_sin_cpow_mul_cos_cpow` and `Real.integral_sin_rpow_mul_cos_rpow`:
     evaluation of `∫ θ in 0..(π / 2), sin θ ^ α * cos θ ^ β` as
     `Gamma ((α + 1) / 2) * Gamma ((β + 1) / 2) / (2 * Gamma ((α + β + 2) / 2))` whenever
     `-1 < Re α` and `-1 < Re β` (respectively `-1 < α` and `-1 < β`), together with the origin
     benchmark `Real.integral_sin_rpow_mul_cos_rpow_zero_zero`.
2. **Full-period Wallis cosine-power moments on `[-π, π]`**:
   - `Real.integral_cos_pow_two_mul` and `Complex.integral_cos_pow_two_mul`:
     evaluation of `∫ θ in (-π)..π, cos θ ^ (2 * n)` as `2 * π * Real.centralBinomHalf n`,
     together with the quadratic specialization `Real.integral_cos_sq_neg_pi_pi` and the matching
     sine-power moment `Real.integral_sin_pow_two_mul`.

## Main declarations

* `Complex.integral_sin_cpow_mul_cos_cpow`, `Real.integral_sin_rpow_mul_cos_rpow`,
  `Real.integral_sin_rpow_mul_cos_rpow_zero_zero`.
* `Real.integral_cos_pow_two_mul`, `Complex.integral_cos_pow_two_mul`,
  `Real.integral_sin_pow_two_mul`, `Real.integral_cos_sq_neg_pi_pi`.

## References

* M. A. Pathan, M. I. Qureshi, Javid Majid, *Analytical expression for the exact curved surface
  area of a frustum of hemiellipsoid, through hypergeometric function approach*,
  arXiv:2210.07964 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Interval Real Topology

section Helpers

private lemma ofReal_sq_cpow {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r ^ 2 : ℝ) : ℂ) ^ w = (r : ℂ) ^ (2 * w) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsq_ne : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hr).ne'
  rw [Complex.cpow_def_of_ne_zero hsq_ne, Complex.cpow_def_of_ne_zero hr_ne,
    ← Complex.ofReal_log (sq_nonneg r), Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ← Complex.ofReal_log hr.le]
  congr 1
  ring

private lemma sin_pos_of_mem_Ioo_zero_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma cos_pos_of_mem_Ioo_zero_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma injOn_sin_sq_Ioo : InjOn (fun θ : ℝ ↦ Real.sin θ ^ 2) (Ioo 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hs1 : 0 ≤ Real.sin θ₁ := (sin_pos_of_mem_Ioo_zero_pi_div_two hθ₁).le
  have hs2 : 0 ≤ Real.sin θ₂ := (sin_pos_of_mem_Ioo_zero_pi_div_two hθ₂).le
  have hsin : Real.sin θ₁ = Real.sin θ₂ := (sq_eq_sq₀ hs1 hs2).mp heq
  exact Real.strictMonoOn_sin.injOn ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
    ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ hsin

private lemma image_sin_sq_Ioo :
    (fun θ : ℝ ↦ Real.sin θ ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hs_pos : 0 < Real.sin θ := sin_pos_of_mem_Ioo_zero_pi_div_two hθ
    have hs_lt : Real.sin θ < 1 := by
      have hmono := Real.strictMonoOn_sin ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
      simpa [Real.sin_pi_div_two] using hmono
    exact ⟨sq_pos_of_pos hs_pos, sq_lt_one_iff₀ hs_pos.le |>.mpr hs_lt⟩
  · intro hx
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hsqrt_lt : Real.sqrt x < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hx.2)
    refine ⟨Real.arcsin (Real.sqrt x), ⟨?_, ?_⟩, ?_⟩
    · have hmono := Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩ hsqrt_pos
      simpa [Real.arcsin_zero] using hmono
    · have hmono := Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hsqrt_lt
      simpa [Real.arcsin_one] using hmono
    · dsimp only
      rw [Real.sin_arcsin (by linarith) (by linarith), Real.sq_sqrt hx.1.le]

private lemma intervalIntegral_neg_pi_pi_comp_sub_pi_div_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hf_per : ∀ θ : ℝ, f (θ - 2 * Real.pi) = f θ) :
    (∫ θ in (-Real.pi)..Real.pi, f (θ - Real.pi / 2)) = ∫ θ in (-Real.pi)..Real.pi, f θ := by
  have hcomp : (∫ θ in (-Real.pi)..Real.pi, f (θ - Real.pi / 2)) =
      ∫ u in (-Real.pi - Real.pi / 2)..(Real.pi - Real.pi / 2), f u :=
    intervalIntegral.integral_comp_sub_right f (Real.pi / 2)
  have hshift : (∫ v in (Real.pi / 2)..Real.pi, f v) =
      ∫ u in (-Real.pi - Real.pi / 2)..(-Real.pi), f u := by
    have h : (∫ v in (Real.pi / 2)..Real.pi, f (v - 2 * Real.pi)) =
        ∫ u in (Real.pi / 2 - 2 * Real.pi)..(Real.pi - 2 * Real.pi), f u :=
      intervalIntegral.integral_comp_sub_right f (2 * Real.pi)
    have hcongr : (∫ v in (Real.pi / 2)..Real.pi, f (v - 2 * Real.pi)) =
        ∫ v in (Real.pi / 2)..Real.pi, f v :=
      intervalIntegral.integral_congr fun v _ ↦ hf_per v
    rw [hcongr] at h
    rw [h, show Real.pi / 2 - 2 * Real.pi = -Real.pi - Real.pi / 2 by ring,
      show Real.pi - 2 * Real.pi = -Real.pi by ring]
  have h1 := hf_int (-Real.pi - Real.pi / 2) (-Real.pi)
  have h2 := hf_int (-Real.pi) (Real.pi - Real.pi / 2)
  have h3 := hf_int (-Real.pi) (Real.pi / 2)
  have h4 := hf_int (Real.pi / 2) Real.pi
  rw [hcomp, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hshift,
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, add_comm,
    intervalIntegral.integral_add_adjacent_intervals h3 h4]

end Helpers

/-! ### 1. Euler Trigonometric Beta Integrals on `[0, π / 2]` -/

namespace Complex

/-- **Complex Euler trigonometric Beta integral**: for `α, β : ℂ` with `-1 < α.re` and `-1 < β.re`,
`∫ θ in 0..(π / 2), (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β =`
`Gamma ((α + 1) / 2) * Gamma ((β + 1) / 2) / (2 * Gamma ((α + β + 2) / 2))`. -/
theorem integral_sin_cpow_mul_cos_cpow {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β =
      Gamma ((α + 1) / 2) * Gamma ((β + 1) / 2) / (2 * Gamma ((α + β + 2) / 2)) := by
  have hu : 0 < ((α + 1) / 2).re := by simp only [add_re, one_re, div_ofNat_re]; linarith
  have hv : 0 < ((β + 1) / 2).re := by simp only [add_re, one_re, div_ofNat_re]; linarith
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((α + 1) / 2 - 1) * (1 - (x : ℂ)) ^ ((β + 1) / 2 - 1)
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun θ : ℝ ↦ Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ)
        (Ioo 0 (Real.pi / 2)) θ := by
    intro θ _
    convert ((Real.hasDerivAt_sin θ).pow 2).hasDerivWithinAt using 1
    ring
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hderiv injOn_sin_sq_Ioo g
  have hcongr : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      |2 * Real.sin θ * Real.cos θ| • g (Real.sin θ ^ 2) =
        2 * ((Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ := sin_pos_of_mem_Ioo_zero_pi_div_two hθ
    have hcos : 0 < Real.cos θ := cos_pos_of_mem_Ioo_zero_pi_div_two hθ
    have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin.ne'
    have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos.ne'
    have hsin_pow : ((Real.sin θ ^ 2 : ℝ) : ℂ) ^ ((α + 1) / 2 - 1) =
        (Real.sin θ : ℂ) ^ (α - 1) := by
      rw [ofReal_sq_cpow hsin]
      congr 1
      ring
    have hcos_pow : (1 - ((Real.sin θ ^ 2 : ℝ) : ℂ)) ^ ((β + 1) / 2 - 1) =
        (Real.cos θ : ℂ) ^ (β - 1) := by
      rw [← ofReal_one, ← ofReal_sub, ← Real.cos_sq', ofReal_sq_cpow hcos]
      congr 1
      ring
    have hsin_mul : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) ^ (α - 1) = (Real.sin θ : ℂ) ^ α := by
      conv_lhs => lhs; rw [← cpow_one (Real.sin θ : ℂ)]
      rw [← cpow_add _ _ hsin_ne, add_sub_cancel]
    have hcos_mul : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) ^ (β - 1) = (Real.cos θ : ℂ) ^ β := by
      conv_lhs => lhs; rw [← cpow_one (Real.cos θ : ℂ)]
      rw [← cpow_add _ _ hcos_ne, add_sub_cancel]
    rw [abs_of_pos (by positivity), real_smul]
    dsimp only [g]
    rw [hsin_pow, hcos_pow, ofReal_mul, ofReal_mul, ofReal_ofNat]
    calc (2 : ℂ) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
          ((Real.sin θ : ℂ) ^ (α - 1) * (Real.cos θ : ℂ) ^ (β - 1))
        = 2 * (((Real.sin θ : ℂ) * (Real.sin θ : ℂ) ^ (α - 1)) *
            ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) ^ (β - 1))) := by ring
      _ = 2 * ((Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β) := by rw [hsin_mul, hcos_mul]
  rw [image_sin_sq_Ioo, setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_const_mul] at hchange
  have hL : (∫ x in Ioo (0 : ℝ) 1, g x) = ∫ x in (0 : ℝ)..1, g x := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le zero_le_one]
  have hR : (∫ θ in Ioo (0 : ℝ) (Real.pi / 2), (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [hL, hR] at hchange
  have hbeta : betaIntegral ((α + 1) / 2) ((β + 1) / 2) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β :=
    hchange
  rw [betaIntegral_eq_Gamma_mul_div ((α + 1) / 2) ((β + 1) / 2) hu hv,
    show (α + 1) / 2 + (β + 1) / 2 = (α + β + 2) / 2 by ring] at hbeta
  have heq : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β =
      Gamma ((α + 1) / 2) * Gamma ((β + 1) / 2) / Gamma ((α + β + 2) / 2) / 2 := by
    rw [hbeta]
    ring
  rw [heq, div_div, mul_comm (Gamma ((α + β + 2) / 2)) 2]

end Complex

namespace Real

/-- **Real Euler trigonometric Beta integral**: for `α, β : ℝ` with `-1 < α` and `-1 < β`,
`∫ θ in 0..(π / 2), Real.sin θ ^ α * Real.cos θ ^ β =`
`Real.Gamma ((α + 1) / 2) * Real.Gamma ((β + 1) / 2) / (2 * Real.Gamma ((α + β + 2) / 2))`. -/
theorem integral_sin_rpow_mul_cos_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ α * Real.cos θ ^ β =
      Real.Gamma ((α + 1) / 2) * Real.Gamma ((β + 1) / 2) /
        (2 * Real.Gamma ((α + β + 2) / 2)) := by
  have hC := Complex.integral_sin_cpow_mul_cos_cpow
    (α := (α : ℂ)) (β := (β : ℂ)) (by simpa) (by simpa)
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hint : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin θ ^ α * Real.cos θ ^ β : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin θ : ℂ) ^ (α : ℂ) * (Real.cos θ : ℂ) ^ (β : ℂ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hpi] at hθ
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hsin_nn, Complex.ofReal_cpow hcos_nn]
  rw [intervalIntegral.integral_ofReal] at hint
  rw [← hint] at hC
  have hrhs : Complex.Gamma (((α : ℂ) + 1) / 2) * Complex.Gamma (((β : ℂ) + 1) / 2) /
        (2 * Complex.Gamma (((α : ℂ) + (β : ℂ) + 2) / 2)) =
      ((Real.Gamma ((α + 1) / 2) * Real.Gamma ((β + 1) / 2) /
        (2 * Real.Gamma ((α + β + 2) / 2)) : ℝ) : ℂ) := by
    rw [show ((α : ℂ) + 1) / 2 = (((α + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((β : ℂ) + 1) / 2 = (((β + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((α : ℂ) + (β : ℂ) + 2) / 2 = (((α + β + 2) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hrhs] at hC
  exact Complex.ofReal_injective hC

/-- Specialization of `Real.integral_sin_rpow_mul_cos_rpow` at `(α, β) = (0, 0)` recovering
`π / 2` from `Gamma (1 / 2) = √π`. -/
theorem integral_sin_rpow_mul_cos_rpow_zero_zero :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (0 : ℝ) * Real.cos θ ^ (0 : ℝ) =
      Real.pi / 2 := by
  rw [integral_sin_rpow_mul_cos_rpow (by norm_num) (by norm_num)]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  exact Real.mul_self_sqrt Real.pi_pos.le

/-! ### 2. Full-Period Wallis Cosine and Sine Power Moments on `[-π, π]` -/

private lemma beta_nat_add_one_half_one_half (n : ℕ) :
    ProbabilityTheory.beta ((n : ℝ) + 1 / 2) (1 / 2) = Real.pi * Real.centralBinomHalf n := by
  induction n with
  | zero =>
    simpa using ProbabilityTheory.beta_one_half_one_half
  | succ n ih =>
    have hstep := ProbabilityTheory.beta_add_one_left
      (a := (n : ℝ) + 1 / 2) (b := 1 / 2) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hratio : ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2 + 1 / 2) =
        (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [show (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 by ring]
      field_simp [hn1]
    rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 1 / 2 + 1 by push_cast; ring, hstep, hratio,
      ih, Real.centralBinomHalf_succ]
    ring

private lemma integral_cos_pow_two_mul_add_right (n : ℕ) (a b c : ℝ)
    (hc : ∀ θ : ℝ, Real.cos (θ + c) ^ (2 * n) = Real.cos θ ^ (2 * n)) :
    (∫ θ in a..b, Real.cos θ ^ (2 * n)) = ∫ u in (a + c)..(b + c), Real.cos u ^ (2 * n) := by
  have h : (∫ θ in a..b, Real.cos (θ + c) ^ (2 * n)) =
      ∫ u in (a + c)..(b + c), Real.cos u ^ (2 * n) :=
    intervalIntegral.integral_comp_add_right (fun θ : ℝ ↦ Real.cos θ ^ (2 * n)) c
  have hcongr : (∫ θ in a..b, Real.cos (θ + c) ^ (2 * n)) = ∫ θ in a..b, Real.cos θ ^ (2 * n) :=
    intervalIntegral.integral_congr fun θ _ ↦ hc θ
  rw [hcongr] at h
  exact h

/-- **Real Wallis cosine-power moment over `[-π, π]`**:
for every `n : ℕ`, `∫ θ in (-π)..π, Real.cos θ ^ (2 * n) = 2 * π * Real.centralBinomHalf n`. -/
theorem integral_cos_pow_two_mul (n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * n) = 2 * Real.pi * Real.centralBinomHalf n := by
  have hmid : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) =
      Real.pi * Real.centralBinomHalf n := by
    have hpow : (fun θ : ℝ ↦ Real.cos θ ^ (2 * n)) =
        fun θ : ℝ ↦ Real.cos θ ^ ((2 * n : ℕ) : ℝ) := funext fun θ ↦ (Real.rpow_natCast _ _).symm
    have hgt : (-1 : ℝ) < ((2 * n : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
    rw [hpow, Real.integral_cos_rpow_neg_pi_div_two_pi_div_two hgt,
      show (((2 * n : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 by push_cast; ring,
      beta_nat_add_one_half_one_half]
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos θ ^ (2 * n)) := by fun_prop
  have hneg : (∫ θ in (-Real.pi / 2)..(0 : ℝ), Real.cos θ ^ (2 * n)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * n) := by
    have h : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (-θ) ^ (2 * n)) =
        ∫ θ in (-(Real.pi / 2))..(-(0 : ℝ)), Real.cos θ ^ (2 * n) :=
      intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ Real.cos θ ^ (2 * n))
    simp only [Real.cos_neg, neg_zero] at h
    rw [show -(Real.pi / 2) = -Real.pi / 2 by ring] at h
    exact h.symm
  have hadj_mid : (∫ θ in (-Real.pi / 2)..(0 : ℝ), Real.cos θ ^ (2 * n)) +
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * n)) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi / 2) 0) (hcont.intervalIntegrable 0 (Real.pi / 2))
  have hhalf_pos : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * n)) =
      (1 / 2) * (Real.pi * Real.centralBinomHalf n) := by
    linarith
  have hhalf_neg : (∫ θ in (-Real.pi / 2)..(0 : ℝ), Real.cos θ ^ (2 * n)) =
      (1 / 2) * (Real.pi * Real.centralBinomHalf n) := by
    linarith
  have hleft : (∫ θ in (-Real.pi)..(-Real.pi / 2), Real.cos θ ^ (2 * n)) =
      (1 / 2) * (Real.pi * Real.centralBinomHalf n) := by
    have h := integral_cos_pow_two_mul_add_right n (-Real.pi) (-Real.pi / 2) Real.pi
      (fun θ ↦ by rw [Real.cos_add_pi, pow_mul, pow_mul, neg_sq])
    rw [h, show -Real.pi + Real.pi = 0 by ring, show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring,
      hhalf_pos]
  have hright : (∫ θ in (Real.pi / 2)..Real.pi, Real.cos θ ^ (2 * n)) =
      (1 / 2) * (Real.pi * Real.centralBinomHalf n) := by
    have h := integral_cos_pow_two_mul_add_right n (Real.pi / 2) Real.pi (-Real.pi)
      (fun θ ↦ by rw [← sub_eq_add_neg, Real.cos_sub_pi, pow_mul, pow_mul, neg_sq])
    rw [h, show Real.pi / 2 + -Real.pi = -Real.pi / 2 by ring,
      show Real.pi + -Real.pi = 0 by ring, hhalf_neg]
  have hadj1 : (∫ θ in (-Real.pi)..(-Real.pi / 2), Real.cos θ ^ (2 * n)) +
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n)) =
      ∫ θ in (-Real.pi)..(Real.pi / 2), Real.cos θ ^ (2 * n) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (-Real.pi / 2))
      (hcont.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
  have hadj2 : (∫ θ in (-Real.pi)..(Real.pi / 2), Real.cos θ ^ (2 * n)) +
      (∫ θ in (Real.pi / 2)..Real.pi, Real.cos θ ^ (2 * n)) =
      ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * n) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
  rw [← hadj2, ← hadj1, hleft, hmid, hright]
  ring

/-- **Real Wallis sine-power moment over `[-π, π]`**:
for every `n : ℕ`, `∫ θ in (-π)..π, Real.sin θ ^ (2 * n) = 2 * π * Real.centralBinomHalf n`. -/
theorem integral_sin_pow_two_mul (n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (2 * n) = 2 * Real.pi * Real.centralBinomHalf n := by
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos θ ^ (2 * n)) := by fun_prop
  have hshift := intervalIntegral_neg_pi_pi_comp_sub_pi_div_two
    (fun θ : ℝ ↦ Real.cos θ ^ (2 * n))
    (fun a b ↦ hcont.intervalIntegrable a b)
    (fun θ ↦ by rw [Real.cos_sub_two_pi])
  have hcongr : (fun θ : ℝ ↦ Real.cos (θ - Real.pi / 2) ^ (2 * n)) =
      fun θ : ℝ ↦ Real.sin θ ^ (2 * n) := by
    ext θ
    rw [Real.cos_sub_pi_div_two]
  rw [← hcongr, hshift, integral_cos_pow_two_mul]

/-- Quadratic cosine moment `∫ θ in (-π)..π, Real.cos θ ^ 2 = π`. -/
theorem integral_cos_sq_neg_pi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 = Real.pi := by
  have h := integral_cos_pow_two_mul 1
  rw [Nat.mul_one, Real.centralBinomHalf_succ, Real.centralBinomHalf_zero] at h
  linarith

end Real

namespace Complex

/-- **Complex Wallis cosine-power moment over `[-π, π]`**: for every `n : ℕ`,
`∫ θ in (-π)..π, (Real.cos θ : ℂ) ^ (2 * n) = 2 * π * Real.centralBinomHalf n`. -/
theorem integral_cos_pow_two_mul (n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) ^ (2 * n) =
      2 * (Real.pi : ℂ) * (Real.centralBinomHalf n : ℂ) := by
  have h := congrArg (Complex.ofReal : ℝ → ℂ) (Real.integral_cos_pow_two_mul n)
  rw [← intervalIntegral.integral_ofReal] at h
  push_cast at h ⊢
  exact h

end Complex

end
