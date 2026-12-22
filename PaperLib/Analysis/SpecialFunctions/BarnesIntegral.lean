module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct

/-!
# Barnes's First Lemma Corollaries and Witnesses

This module builds on `TauCeti`'s complex Euler second Beta integral
(`Complex.integral_cpow_mul_one_add_cpow_neg`) and Barnes's first lemma
(`Complex.integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma`) to establish the conjugate-square
specialization of Barnes's first lemma, the concrete $a = b = c = d = 1$ evaluation ($\pi / 3$),
and the boundary-pole non-integrability witness at $a = 0$, $b = c = d = 1$.

It also temporarily retains the `Complex.betaIntegral` wrappers
`Complex.integrableOn_Ioi_cpow_mul_one_add_cpow` and `Complex.integral_Ioi_cpow_mul_one_add_cpow`
(proved directly from `TauCeti`) for downstream `PaperLib` callers outside this shard.

## Main declarations

* `Complex.integrableOn_Ioi_cpow_mul_one_add_cpow`,
  `Complex.integral_Ioi_cpow_mul_one_add_cpow`: complex Euler's second Beta integral
  $\int_0^\infty t^{u - 1}(1 + t)^{-(u + v)}\,dt = B(u, v)$ for $\mathrm{Re}\,u > 0$,
  $\mathrm{Re}\,v > 0$.
* `Complex.integrable_barnes_gamma_prod_conj_sq`,
  `Complex.integral_barnes_gamma_prod_conj_sq`: squared-modulus specialization
  $\int_{\mathbb{R}} |\Gamma(a + i x)\,\Gamma(b + i x)|^2\,dx$ for $\mathrm{Re}\,a > 0$,
  $\mathrm{Re}\,b > 0$.
* `Complex.integral_barnes_gamma_prod_one_witness`,
  `Complex.not_integrable_barnes_gamma_prod_zero`: concrete evaluation at $a = b = c = d = 1$
  ($\pi / 3$) and boundary sharpness counterexample at $a = 0$, $b = c = d = 1$.

## References

* Michael A. Baeder, Howard S. Cohl, Hans Volkmer, *Generalizations of generating functions for
  higher continuous hypergeometric orthogonal polynomials in the Askey scheme*, arXiv:1405.1918
  (2014) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Complex

section EulerSecondBeta

/-- Complex Euler's second Beta integrand `t ↦ (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v))`
is integrable on `(0, ∞)` whenever `0 < u.re` and `0 < v.re`. -/
theorem integrableOn_Ioi_cpow_mul_one_add_cpow {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v))) (Set.Ioi 0) :=
  integrableOn_cpow_mul_one_add_cpow_neg hu (by simp; linarith)

/-- **Euler's second Beta integral for complex parameters**: for `u, v : ℂ` with `0 < u.re` and
`0 < v.re`,
`∫ t in Set.Ioi 0, (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v)) = Complex.betaIntegral u v`. -/
theorem integral_Ioi_cpow_mul_one_add_cpow {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v)) =
      betaIntegral u v := by
  rw [integral_cpow_mul_one_add_cpow_neg hu (by simp; linarith), add_sub_cancel_left,
    betaIntegral_eq_Gamma_mul_div u v hu hv]

end EulerSecondBeta

section BarnesFirstLemma

private lemma norm_sq_gamma_prod_eq (a b : ℂ) (x : ℝ) :
    ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      Gamma (a + (x : ℂ) * I) * Gamma (b + (x : ℂ) * I) *
        Gamma (starRingEnd ℂ a - (x : ℂ) * I) * Gamma (starRingEnd ℂ b - (x : ℂ) * I) := by
  have hconj (w : ℂ) :
      starRingEnd ℂ (Gamma (w + I * (x : ℂ))) = Gamma (starRingEnd ℂ w - (x : ℂ) * I) := by
    rw [← Gamma_conj]
    congr 1
    simp [sub_eq_add_neg, mul_comm]
  have hnorm : ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))) *
        starRingEnd ℂ (Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))) := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [hnorm, map_mul, hconj a, hconj b, mul_comm I (x : ℂ)]
  ring

/-- Integrability of the squared-modulus vertical Gamma product
`x ↦ ((‖Gamma (a + I * x) * Gamma (b + I * x)‖ ^ 2 : ℝ) : ℂ)` for `0 < a.re` and `0 < b.re`. -/
theorem integrable_barnes_gamma_prod_conj_sq {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Integrable (fun x : ℝ ↦
      ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) volume := by
  have hne {z : ℂ} (hz : 0 < z.re) : ∀ n : ℕ, z.re ≠ -(n : ℝ) := fun n h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (integrable_Gamma_mul_Gamma_mul_Gamma_mul_Gamma
    (a := a) (b := b) (c := starRingEnd ℂ a) (d := starRingEnd ℂ b)
    (hne ha) (hne hb) (hne (by simpa using ha)) (hne (by simpa using hb))).congr
    (.of_forall fun x ↦ (norm_sq_gamma_prod_eq a b x).symm)

/-- **Conjugate-square specialization of Barnes's first lemma**: for `a, b : ℂ` with `0 < a.re`
and `0 < b.re`,
`∫ x : ℝ, ((‖Gamma (a + I * x) * Gamma (b + I * x)‖ ^ 2 : ℝ) : ℂ) =
  (2 * Real.pi : ℂ) * (Gamma (a + starRingEnd ℂ a) * Gamma (a + starRingEnd ℂ b) *
    Gamma (starRingEnd ℂ a + b) * Gamma (b + starRingEnd ℂ b) /
    Gamma (a + starRingEnd ℂ a + b + starRingEnd ℂ b))`. -/
theorem integral_barnes_gamma_prod_conj_sq {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ x : ℝ, ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) *
        (Gamma (a + starRingEnd ℂ a) * Gamma (a + starRingEnd ℂ b) *
          Gamma (starRingEnd ℂ a + b) * Gamma (b + starRingEnd ℂ b) /
          Gamma (a + starRingEnd ℂ a + b + starRingEnd ℂ b)) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h := integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma
    (a := a) (b := b) (c := starRingEnd ℂ a) (d := starRingEnd ℂ b)
    ha hb (by simpa using ha) (by simpa using hb)
  have hmul := congrArg ((2 * Real.pi : ℂ) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at hmul
  have hint :
      (∫ x : ℝ, ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      ∫ x : ℝ,
        Gamma (a + (x : ℂ) * I) * Gamma (b + (x : ℂ) * I) *
          Gamma (starRingEnd ℂ a - (x : ℂ) * I) * Gamma (starRingEnd ℂ b - (x : ℂ) * I) :=
    integral_congr_ae (.of_forall fun x ↦ norm_sq_gamma_prod_eq a b x)
  rw [hint, hmul, add_comm b (starRingEnd ℂ a), add_right_comm a b (starRingEnd ℂ a)]

end BarnesFirstLemma

section Witnesses

/-- Concrete non-vacuity witness for Barnes's first lemma: at `a = b = c = d = 1`,
`∫ x : ℝ, Gamma (1 + x * I) * Gamma (1 + x * I) * Gamma (1 - x * I) * Gamma (1 - x * I) =
  Real.pi / 3`. -/
theorem integral_barnes_gamma_prod_one_witness :
    ∫ x : ℝ,
        Gamma ((1 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
          Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I) =
      (Real.pi / 3 : ℂ) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h := integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma
    (a := (1 : ℂ)) (b := (1 : ℂ)) (c := (1 : ℂ)) (d := (1 : ℂ))
    (by simp) (by simp) (by simp) (by simp)
  have hmul := congrArg ((2 * Real.pi : ℂ) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at hmul
  have h2 : Gamma (2 : ℂ) = 1 := by simp
  have h4 : Gamma (4 : ℂ) = 6 := by
    rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial_succ]
  rw [hmul, show (1 : ℂ) + 1 = 2 by norm_num,
    show (2 : ℂ) + 1 + 1 = 4 by norm_num, h2, h4]
  ring

/-- Boundary sharpness witness for Barnes's first lemma: at `a = 0`, `b = c = d = 1`, the
vertical Gamma product fails to be Lebesgue integrable because `Γ(i x)` has a `1 / |x|` pole at
`x = 0`. -/
theorem not_integrable_barnes_gamma_prod_zero :
    ¬ Integrable (fun x : ℝ ↦
      Gamma ((0 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
        Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I)) volume := by
  intro hint
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine ((hint.norm.integrableOn (s := Set.Ioo (0 : ℝ) 1)).const_mul
      (Real.exp (2 * Real.pi))).mono'
      ((measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hxi_ne : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hx0.ne') I_ne_zero
    have h1x : ‖Gamma ((1 : ℂ) + (x : ℂ) * I)‖ = x * ‖Gamma ((x : ℂ) * I)‖ := by
      rw [add_comm (1 : ℂ), Gamma_add_one _ hxi_ne, norm_mul, norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos hx0, norm_I, mul_one]
    have h1mx : ‖Gamma ((1 : ℂ) - (x : ℂ) * I)‖ = x * ‖Gamma ((x : ℂ) * I)‖ := by
      have hconj : (1 : ℂ) - (x : ℂ) * I = starRingEnd ℂ ((1 : ℂ) + (x : ℂ) * I) := by
        simp [sub_eq_add_neg]
      rw [hconj, Gamma_conj, RCLike.norm_conj, h1x]
    have hrefl : x * ‖Gamma ((x : ℂ) * I)‖ ^ 2 = Real.pi / Real.sinh (Real.pi * x) := by
      rw [Real.norm_Gamma_mul_I_sq]
      field_simp [hx0.ne']
    have hsinh_le : Real.sinh (Real.pi * x) ≤ Real.pi * x * Real.exp (Real.pi * x) := by
      have hexp := Real.add_one_le_exp (-2 * (Real.pi * x))
      have h1 : 1 - Real.exp (-2 * (Real.pi * x)) ≤ 2 * (Real.pi * x) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Real.pi * x)).le
      have hlhs : Real.exp (Real.pi * x) * (1 - Real.exp (-2 * (Real.pi * x))) =
          2 * Real.sinh (Real.pi * x) := by
        rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
        ring_nf
      linarith
    have hsinh_pi : Real.sinh (Real.pi * x) ≤ Real.pi * x * Real.exp Real.pi := by
      have hexp_le : Real.exp (Real.pi * x) ≤ Real.exp Real.pi :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact hsinh_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hsinh_pos : 0 < Real.sinh (Real.pi * x) := by
      rw [Real.sinh_eq]
      exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos]))) two_pos
    have hquot : Real.exp (-Real.pi) * x⁻¹ ≤ Real.pi / Real.sinh (Real.pi * x) := by
      rw [Real.exp_neg, ← mul_inv, ← one_div,
        div_le_div_iff₀ (mul_pos (Real.exp_pos Real.pi) hx0) hsinh_pos, one_mul]
      calc Real.sinh (Real.pi * x) ≤ Real.pi * x * Real.exp Real.pi := hsinh_pi
        _ = Real.pi * (Real.exp Real.pi * x) := by ring
    have hnorm_eq :
        ‖Gamma ((0 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
            Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I)‖ =
          x * (x * ‖Gamma ((x : ℂ) * I)‖ ^ 2) ^ 2 := by
      rw [zero_add, norm_mul, norm_mul, norm_mul, h1x, h1mx]
      ring
    have hlow : Real.exp (-2 * Real.pi) * x⁻¹ ≤
        ‖Gamma ((0 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
            Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I)‖ := by
      rw [hnorm_eq, hrefl]
      have hsq : (Real.exp (-Real.pi) * x⁻¹) ^ 2 ≤ (Real.pi / Real.sinh (Real.pi * x)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hquot 2
      have hexp2 : Real.exp (-2 * Real.pi) = (Real.exp (-Real.pi)) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      calc Real.exp (-2 * Real.pi) * x⁻¹ = x * (Real.exp (-Real.pi) * x⁻¹) ^ 2 := by
            rw [hexp2, mul_pow]
            field_simp [hx0.ne']
        _ ≤ x * (Real.pi / Real.sinh (Real.pi * x)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hx0.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg_one]
    have hexp_cancel : Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi) = 1 := by
      rw [← Real.exp_add, show 2 * Real.pi + -2 * Real.pi = 0 by ring, Real.exp_zero]
    calc x⁻¹ = (Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi)) * x⁻¹ := by
          rw [hexp_cancel, one_mul]
      _ = Real.exp (2 * Real.pi) * (Real.exp (-2 * Real.pi) * x⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one (s := -1)).mp hint_Ioo
  norm_num at hiff

end Witnesses

end Complex
