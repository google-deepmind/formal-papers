module

public import PaperLib.Analysis.Nevanlinna.AttainedRamification
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import TauCeti.Analysis.Meromorphic.Order

/-!
# Sinusoidal Classification of Order-`≤ 1` Entire Functions with Two Attained Ramified Values

This module proves that any entire function `f : ℂ → ℂ` of order at most `1` admitting two
distinct attained totally ramified values `a ≠ b` has the sinusoidal form
`f(z) = (a - b) / 2 * Complex.sin (c * z + d) + (a + b) / 2` with `c ≠ 0`.

## Main declarations

* `Complex.exists_eq_sin_of_orderLE_one_of_two_attainedTotallyRamified`

## References

* Oleg Mushkarov, Nikolai Nikolov, *A Picard little theorem for entire functions of matrices*,
  arXiv:2412.08678 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Bornology Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology

namespace Complex

section SineClassification

private lemma not_natDegree_pos_of_deriv_sq_eq_poly_mul {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hnc : ¬ ∃ c₀ : ℂ, ∀ z, g z = c₀)
    (hode : ∀ z : ℂ, (deriv g z) ^ 2 + Q.eval z * (g z) ^ 2 = Q.eval z)
    (hord : TauCeti.OrderLE g 1) :
    False := by
  set d := Q.natDegree
  have hQ0 : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < d)
  set q_d := Q.leadingCoeff
  have hqd_ne : q_d ≠ 0 := Q.leadingCoeff_ne_zero.mpr hQ0
  have hqd_pos : 0 < ‖q_d‖ := norm_pos_iff.mpr hqd_ne
  let R : ℂ[X] := Q - Polynomial.monomial d q_d
  have hR_deg : R.natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp only [R, q_d, d]
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hnd : n = Q.natDegree
    · subst hnd
      simp
    · rw [ite_eq_right hnd, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  set C_R : ℝ := ∑ i ∈ R.support, ‖R.coeff i‖
  have hR_bound : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖R.eval z‖ ≤ C_R * ‖z‖ ^ (d - 1) := fun z hz1 ↦ by
    rw [Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [C_R]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz1 ((Polynomial.le_natDegree_of_mem_supp i hi).trans hR_deg))
      (norm_nonneg _)
  let w₀ : ℂ := -q_d
  have hw₀_norm : ‖w₀‖ = ‖q_d‖ := norm_neg q_d
  set u : ℂ :=
    Complex.exp (((-(Complex.arg w₀ / ((d + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu_pow : u ^ (d + 2) * (-q_d) = (‖q_d‖ : ℂ) := by
    dsimp only [u]
    rw [← Complex.exp_natCast_mul]
    have hd2_ne : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
    have hexp_eq : ((d + 2 : ℕ) : ℂ) *
        (((-(Complex.arg w₀ / ((d + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
        -((Complex.arg w₀ : ℂ) * Complex.I) := by
      push_cast; field_simp [hd2_ne]
    rw [hexp_eq]
    have hw₀_polar : (‖w₀‖ : ℂ) * Complex.exp ((Complex.arg w₀ : ℂ) * Complex.I) = w₀ :=
      Complex.norm_mul_exp_arg_mul_I w₀
    calc Complex.exp (-((Complex.arg w₀ : ℂ) * Complex.I)) * (-q_d)
        = Complex.exp (-((Complex.arg w₀ : ℂ) * Complex.I)) *
            ((‖w₀‖ : ℂ) * Complex.exp ((Complex.arg w₀ : ℂ) * Complex.I)) := by
          dsimp only [w₀]; rw [hw₀_polar]
      _ = (‖w₀‖ : ℂ) * (Complex.exp (-((Complex.arg w₀ : ℂ) * Complex.I)) *
            Complex.exp ((Complex.arg w₀ : ℂ) * Complex.I)) := by ring
      _ = (‖q_d‖ : ℂ) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, hw₀_norm]
  let W : ℝ → ℂ := fun t ↦ -u ^ 2 * Q.eval (u * (t : ℂ))
  have hW_decomp : ∀ t : ℝ,
      W t = (‖q_d‖ : ℂ) * (t : ℂ) ^ d - u ^ 2 * R.eval (u * (t : ℂ)) := by
    intro t
    have hQ_split :
        Q.eval (u * (t : ℂ)) = q_d * (u * (t : ℂ)) ^ d + R.eval (u * (t : ℂ)) := by
      have h1 : Q = Polynomial.monomial d q_d + R := by dsimp [R]; ring
      conv_lhs => rw [h1]
      simp [Polynomial.eval_add, Polynomial.eval_monomial]
    dsimp only [W]; rw [hQ_split]
    calc -u ^ 2 * (q_d * (u * (t : ℂ)) ^ d + R.eval (u * (t : ℂ)))
        = (u ^ (d + 2) * (-q_d)) * (t : ℂ) ^ d - u ^ 2 * R.eval (u * (t : ℂ)) := by
          rw [pow_add]; ring
      _ = (‖q_d‖ : ℂ) * (t : ℂ) ^ d - u ^ 2 * R.eval (u * (t : ℂ)) := by rw [hu_pow]
  set T₁ : ℝ := max 1 (4 * C_R / ‖q_d‖ + 2)
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hW_est : ∀ t : ℝ, T₁ < t →
      (3 * ‖q_d‖ / 4) * t ^ d ≤ (W t).re ∧ 0 < (W t).re ∧ W t ∈ Complex.slitPlane := by
    intro t ht
    have ht1 : 1 < t := hT₁_ge1.trans_lt ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hut_norm : ‖u * (t : ℂ)‖ = t := by
      rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hrem : ‖u ^ 2 * R.eval (u * (t : ℂ))‖ ≤ (‖q_d‖ / 4) * t ^ d := by
      rw [norm_mul, norm_pow, hu_norm, one_pow, one_mul]
      have hR1 := hR_bound (u * (t : ℂ)) (by rw [hut_norm]; exact ht1.le)
      rw [hut_norm] at hR1
      have hpow_eq : t * t ^ (d - 1) = t ^ d := by
        conv_rhs => rw [← Nat.sub_add_cancel hQ, pow_succ']
      have hCR_le : C_R ≤ (‖q_d‖ / 4) * t := by
        have hlt3 : 4 * C_R / ‖q_d‖ < t := by linarith [(le_max_right _ _).trans_lt ht]
        rw [div_lt_iff₀ hqd_pos] at hlt3; linarith
      calc ‖R.eval (u * (t : ℂ))‖
          ≤ C_R * t ^ (d - 1) := hR1
        _ ≤ ((‖q_d‖ / 4) * t) * t ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hCR_le (pow_nonneg ht_pos.le _)
        _ = (‖q_d‖ / 4) * t ^ d := by rw [← hpow_eq]; ring
    have hre_ge : (3 * ‖q_d‖ / 4) * t ^ d ≤ (W t).re := by
      rw [hW_decomp t, Complex.sub_re]
      have hlead_re : (((‖q_d‖ : ℂ) * (t : ℂ) ^ d)).re = ‖q_d‖ * t ^ d := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hrem_re : (u ^ 2 * R.eval (u * (t : ℂ))).re ≤ (‖q_d‖ / 4) * t ^ d :=
        (Complex.re_le_norm _).trans hrem
      linarith
    have hre_pos : 0 < (W t).re := (by positivity : 0 < (3 * ‖q_d‖ / 4) * t ^ d).trans_le hre_ge
    exact ⟨hre_ge, hre_pos, Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)⟩
  have hW_hasDeriv : ∀ t : ℝ, HasDerivAt W
      (-u ^ 2 * ((Polynomial.derivative Q).eval (u * (t : ℂ)) * u)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ u * (s : ℂ)) (u * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul u
    simpa [W, Function.comp_def, smul_eq_mul, mul_comm] using
      (HasDerivAt.scomp t (Q.hasDerivAt (u * (t : ℂ))) hlin).const_mul (-u ^ 2)
  have hW_diff : Differentiable ℝ W := fun t ↦ (hW_hasDeriv t).differentiableAt
  let μ : ℝ → ℂ := fun t ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (W t))
  have hμ_hasDeriv : ∀ t ∈ Ioi T₁, HasDerivAt μ ((1 / 2 : ℂ) * (deriv W t / W t) * μ t) t := by
    intro t ht
    have hlogW : HasDerivAt (fun s : ℝ ↦ Complex.log (W s))
        ((W t)⁻¹ * (-u ^ 2 * ((Polynomial.derivative Q).eval (u * (t : ℂ)) * u))) t := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm, div_eq_mul_inv] using
        HasDerivAt.scomp t (HasDerivAt.clog (hasDerivAt_id (W t)) (hW_est t ht).2.2)
          (hW_hasDeriv t)
    have h1 : HasDerivAt μ (Complex.exp ((1 / 2 : ℂ) * Complex.log (W t)) *
        ((1 / 2 : ℂ) * ((W t)⁻¹ *
          (-u ^ 2 * ((Polynomial.derivative Q).eval (u * (t : ℂ)) * u))))) t :=
      (hlogW.const_mul (1 / 2 : ℂ)).cexp
    rw [(hW_hasDeriv t).deriv]
    convert h1 using 1; dsimp only [μ]; ring
  have hμ_diff : ∀ t ∈ Ioi T₁, DifferentiableAt ℝ μ t := fun t ht ↦
    (hμ_hasDeriv t ht).differentiableAt
  have hμ_sq : ∀ t ∈ Ioi T₁, μ t ^ 2 = W t := fun t ht ↦ by
    have hW0 : W t ≠ 0 := fun h0 ↦ by have := (hW_est t ht).2.1; simp [h0] at this
    dsimp only [μ]
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (W t)) =
      Complex.log (W t) by norm_num; ring, Complex.exp_log hW0]
  have hμ_ne : ∀ t ∈ Ioi T₁, μ t ≠ 0 := fun _ _ ↦ Complex.exp_ne_zero _
  set c₀ : ℝ := (1 / 2) * Real.sqrt (3 * ‖q_d‖ / 4)
  have hc₀_pos : 0 < c₀ := by positivity
  have hμ_re : ∀ t ∈ Ioi T₁, c₀ * t ^ (1 / 2 : ℝ) ≤ (μ t).re := by
    intro t ht
    have ht1 : 1 < t := hT₁_ge1.trans_lt ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    obtain ⟨hre_ge, hre_pos, _⟩ := hW_est t ht
    have hW_norm_ge : (3 * ‖q_d‖ / 4) * t ≤ ‖W t‖ := by
      have hpow : t ≤ t ^ d := by
        simpa using pow_le_pow_right₀ ht1.le (by omega : 1 ≤ d)
      calc (3 * ‖q_d‖ / 4) * t ≤ (3 * ‖q_d‖ / 4) * t ^ d := by gcongr
        _ ≤ (W t).re := hre_ge
        _ ≤ ‖W t‖ := Complex.re_le_norm _
    have hW_norm_pos : 0 < ‖W t‖ :=
      (by positivity : 0 < (3 * ‖q_d‖ / 4) * t).trans_le hW_norm_ge
    have harg_lt : |Complex.arg (W t)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hcos_ge : 1 / 2 ≤ Real.cos (Complex.arg (W t) / 2) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (Complex.arg (W t) / 2)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have harg_le : |Complex.arg (W t)| ≤ Real.pi / 2 := harg_lt.le
      linarith [Real.pi_pos]
    have hμ_re_eq : (μ t).re = Real.sqrt ‖W t‖ * Real.cos (Complex.arg (W t) / 2) := by
      dsimp only [μ]
      have hexp_arg : (1 / 2 : ℂ) * Complex.log (W t) =
          (((1 / 2 : ℝ) * Real.log ‖W t‖ : ℝ) : ℂ) +
            (((Complex.arg (W t) / 2 : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]; ring
      rw [hexp_arg, Complex.exp_add, Complex.exp_ofReal_mul_I, mul_add, Complex.add_re]
      simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← mul_assoc, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_self, add_zero]
      have h12 : (1 / 2 : ℝ) * Real.log ‖W t‖ = Real.log ‖W t‖ * (1 / 2) := mul_comm _ _
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hW_norm_pos, h12]
    have hsqrt_ge : Real.sqrt (3 * ‖q_d‖ / 4) * t ^ (1 / 2 : ℝ) ≤ Real.sqrt ‖W t‖ := by
      calc Real.sqrt (3 * ‖q_d‖ / 4) * t ^ (1 / 2 : ℝ)
          = Real.sqrt ((3 * ‖q_d‖ / 4) * t) := by
            rw [Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
        _ ≤ Real.sqrt ‖W t‖ := Real.sqrt_le_sqrt hW_norm_ge
    rw [hμ_re_eq]
    calc c₀ * t ^ (1 / 2 : ℝ) = (Real.sqrt (3 * ‖q_d‖ / 4) * t ^ (1 / 2 : ℝ)) * (1 / 2) := by
          dsimp [c₀]; ring
      _ ≤ Real.sqrt ‖W t‖ * Real.cos (Complex.arg (W t) / 2) :=
          mul_le_mul hsqrt_ge hcos_ge (by positivity) (Real.sqrt_nonneg _)
  let h : ℝ → ℂ := fun t ↦ g (u * (t : ℂ))
  have hh_hasDeriv : ∀ t : ℝ, HasDerivAt h (deriv g (u * (t : ℂ)) * u) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ u * (s : ℂ)) (u * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul u
    simpa [h, Function.comp_def, smul_eq_mul, mul_comm] using
      HasDerivAt.scomp t (hg.differentiableAt.hasDerivAt) h1
  have hh_deriv : ∀ t : ℝ, deriv h t = deriv g (u * (t : ℂ)) * u := fun t ↦
    (hh_hasDeriv t).deriv
  have hh_ode : ∀ t : ℝ, (deriv h t) ^ 2 = W t * (h t ^ 2 - 1) := fun t ↦ by
    rw [hh_deriv t]
    have hg_eq := hode (u * (t : ℂ))
    dsimp only [W, h]
    calc (deriv g (u * (t : ℂ)) * u) ^ 2
        = u ^ 2 * (deriv g (u * (t : ℂ)) ^ 2 + Q.eval (u * (t : ℂ)) * g (u * (t : ℂ)) ^ 2) -
            u ^ 2 * Q.eval (u * (t : ℂ)) * g (u * (t : ℂ)) ^ 2 := by ring
      _ = u ^ 2 * Q.eval (u * (t : ℂ)) -
            u ^ 2 * Q.eval (u * (t : ℂ)) * g (u * (t : ℂ)) ^ 2 := by rw [hg_eq]
      _ = -u ^ 2 * Q.eval (u * (t : ℂ)) * (g (u * (t : ℂ)) ^ 2 - 1) := by ring
  have hdh_hasDeriv :
      ∀ t : ℝ, HasDerivAt (deriv h) (deriv (deriv g) (u * (t : ℂ)) * u ^ 2) t := by
    intro t
    have heq : deriv h = fun s : ℝ ↦ deriv g (u * (s : ℂ)) * u := funext hh_deriv
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ u * (s : ℂ)) (u * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul u
    simpa [Function.comp_def, smul_eq_mul, sq, mul_assoc, mul_left_comm, mul_comm] using
      (HasDerivAt.scomp t (hg.deriv.differentiableAt.hasDerivAt) hlin).mul_const u
  have hdh_diff : Differentiable ℝ (deriv h) := fun t ↦ (hdh_hasDeriv t).differentiableAt
  let ψ : ℝ → ℂ := fun t ↦ μ t * deriv (deriv h) t - deriv μ t * deriv h t - μ t ^ 3 * h t
  have hψ_prod : ∀ t ∈ Ioi T₁, deriv h t * ψ t = 0 := by
    intro t ht
    have hμt := hμ_diff t ht
    have hd_lhs : HasDerivAt (fun s : ℝ ↦ (deriv h s) ^ 2)
        (2 * deriv h t * deriv (deriv h) t) t := by
      convert (hdh_hasDeriv t).fun_pow 2 using 1
      rw [(hdh_hasDeriv t).deriv]; ring
    have hd_rhs : HasDerivAt (fun s : ℝ ↦ μ s ^ 2 * (h s ^ 2 - 1))
        (2 * μ t * deriv μ t * (h t ^ 2 - 1) + μ t ^ 2 * (2 * h t * deriv h t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ μ s ^ 2) (2 * μ t * deriv μ t) t := by
        convert hμt.hasDerivAt.fun_pow 2 using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ h s ^ 2 - 1) (2 * h t * deriv h t) t := by
        convert ((hh_hasDeriv t).fun_pow 2).sub_const 1 using 1
        rw [hh_deriv t]; ring
      convert h1.fun_mul h2 using 1
    have hcongr_rhs : (fun s : ℝ ↦ (deriv h s) ^ 2) =ᶠ[𝓝 t]
        fun s : ℝ ↦ μ s ^ 2 * (h s ^ 2 - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hh_ode s, hμ_sq s hs]
    have hd_eq : 2 * deriv h t * deriv (deriv h) t =
        2 * μ t * deriv μ t * (h t ^ 2 - 1) + μ t ^ 2 * (2 * h t * deriv h t) :=
      hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hcongr_rhs)
    have hsq_t : (deriv h t) ^ 2 = μ t ^ 2 * (h t ^ 2 - 1) := by rw [hh_ode t, hμ_sq t ht]
    dsimp only [ψ]
    linear_combination (1 / 2 : ℂ) * μ t * hd_eq - deriv μ t * hsq_t
  have hψ_cont : ContinuousOn ψ (Ioi T₁) := by
    have hμ_cont : ContinuousOn μ (Ioi T₁) := fun t ht ↦
      (hμ_diff t ht).continuousAt.continuousWithinAt
    have hdμ_cont : ContinuousOn (deriv μ) (Ioi T₁) := by
      refine ContinuousOn.congr ?_ fun t ht ↦ (hμ_hasDeriv t ht).deriv
      have hdW_cont : Continuous (deriv W) := by
        rw [show deriv W = fun t : ℝ ↦
            -u ^ 2 * ((Polynomial.derivative Q).eval (u * (t : ℂ)) * u) from
          funext fun t ↦ (hW_hasDeriv t).deriv]
        fun_prop
      refine ((continuousOn_const.mul (hdW_cont.continuousOn.div hW_diff.continuous.continuousOn
        fun t ht ↦ ?_)).mul hμ_cont)
      intro h0; have := (hW_est t ht).2.1; simp [h0] at this
    have hd2h_cont : Continuous (deriv (deriv h)) := by
      rw [show deriv (deriv h) = fun t : ℝ ↦ deriv (deriv g) (u * (t : ℂ)) * u ^ 2 from
        funext fun t ↦ (hdh_hasDeriv t).deriv]
      exact (hg.deriv.deriv.continuous.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
    have hh_cont : Continuous h :=
      hg.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
    exact ((hμ_cont.mul hd2h_cont.continuousOn).sub
      (hdμ_cont.mul hdh_diff.continuous.continuousOn)).sub
        ((hμ_cont.pow 3).mul hh_cont.continuousOn)
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hψ_zero : ∀ t ∈ Ioi T₁, ψ t = 0 := by
    intro t₀ ht₀
    by_contra hψ0
    have hnhds := ((hψ_cont.continuousAt (Ioi_mem_nhds ht₀)).eventually_ne hψ0).and
      (Ioi_mem_nhds ht₀)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hdh_ball : ∀ t ∈ Metric.ball t₀ δ, deriv g (u * (t : ℂ)) = 0 := fun t ht ↦ by
      have h2 := (mul_eq_zero.mp (hψ_prod t (hball ht).2)).resolve_right (hball ht).1
      rw [hh_deriv t, mul_eq_zero] at h2
      exact h2.resolve_right hu_ne
    let F₁ : ℂ → ℂ := fun z ↦ deriv g (u * z)
    have hF₁_diff : Differentiable ℂ F₁ := hg.deriv.comp (differentiable_id.const_mul u)
    have hF₁_freq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), F₁ z = 0 := by
      rw [Filter.frequently_iff_seq_forall]
      refine ⟨fun n : ℕ ↦ ((t₀ + δ / ((n : ℝ) + 2) : ℝ) : ℂ), ?_, fun n ↦ ?_⟩
      · rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · have hlim : Tendsto (fun n : ℕ ↦ t₀ + δ / ((n : ℝ) + 2)) atTop (𝓝 (t₀ + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at hlim
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
        · intro h_eq
          have h_eq' : t₀ + δ / ((n : ℝ) + 2) = t₀ := Complex.ofReal_inj.mp h_eq
          have : 0 < δ / ((n : ℝ) + 2) := by positivity
          linarith
      · apply hdh_ball
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (by positivity : 0 < δ / ((n : ℝ) + 2))]
        exact div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hF₁_zero : ∀ z : ℂ, F₁ z = 0 := fun z ↦
      (hF₁_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
        (analyticOnNhd_const (v := (0 : ℂ))) isConnected_univ.isPreconnected
        (mem_univ (t₀ : ℂ)) hF₁_freq (mem_univ z)
    have hdg_zero : ∀ w : ℂ, deriv g w = 0 := fun w ↦ by
      have h1 := hF₁_zero (u⁻¹ * w); dsimp only [F₁] at h1
      rwa [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul] at h1
    exact hnc ⟨g 0, fun w ↦ is_const_of_deriv_eq_zero hg hdg_zero w 0⟩
  let U_plus : ℝ → ℂ := fun t ↦ h t + deriv h t / μ t
  let U_minus : ℝ → ℂ := fun t ↦ h t - deriv h t / μ t
  have hU_prod : ∀ t ∈ Ioi T₁, U_plus t * U_minus t = 1 := fun t ht ↦ by
    dsimp only [U_plus, U_minus]
    have hsq : (deriv h t) ^ 2 = μ t ^ 2 * (h t ^ 2 - 1) := by rw [hh_ode t, hμ_sq t ht]
    have hμ0 := hμ_ne t ht
    calc (h t + deriv h t / μ t) * (h t - deriv h t / μ t)
        = h t ^ 2 - (deriv h t) ^ 2 / μ t ^ 2 := by ring
      _ = h t ^ 2 - (μ t ^ 2 * (h t ^ 2 - 1)) / μ t ^ 2 := by rw [hsq]
      _ = 1 := by field_simp [hμ0]; ring
  have hU_deriv : ∀ t ∈ Ioi T₁, HasDerivAt U_plus (μ t * U_plus t) t := fun t ht ↦ by
    have hμ0 := hμ_ne t ht
    have hd_all : HasDerivAt U_plus
        (deriv h t + (deriv (deriv h) t * μ t - deriv h t * deriv μ t) / μ t ^ 2) t := by
      have hd1 : HasDerivAt h (deriv h t) t := by rw [hh_deriv t]; exact hh_hasDeriv t
      have hd2 : HasDerivAt (deriv h) (deriv (deriv h) t) t := by
        rw [(hdh_hasDeriv t).deriv]; exact hdh_hasDeriv t
      exact hd1.fun_add (hd2.fun_div (hμ_diff t ht).hasDerivAt hμ0)
    have hψt := hψ_zero t ht; dsimp only [ψ] at hψt
    have heq_val : deriv h t + (deriv (deriv h) t * μ t - deriv h t * deriv μ t) / μ t ^ 2 =
        μ t * U_plus t := by
      dsimp only [U_plus]; field_simp [hμ0]; linear_combination hψt
    rwa [heq_val] at hd_all
  set T₀ : ℝ := T₁ + 1
  have hT₀_mem : T₀ ∈ Ioi T₁ := by change T₁ < T₁ + 1; linarith
  have hT₀_ge1 : 1 ≤ T₀ := by linarith
  have hU₀_ne : U_plus T₀ ≠ 0 := left_ne_zero_of_mul_eq_one (hU_prod T₀ hT₀_mem)
  have hU₀_pos : 0 < ‖U_plus T₀‖ := norm_pos_iff.mpr hU₀_ne
  let M : ℝ → ℂ := fun t ↦ ∫ s in T₀..t, μ s
  have hμ_cont_Ici : ContinuousOn μ (Ici T₀) := fun t ht ↦
    (hμ_diff t (lt_of_lt_of_le hT₀_mem ht)).continuousAt.continuousWithinAt
  have hM_deriv : ∀ t ∈ Ioi T₀, HasDerivAt M (μ t) t := fun t ht ↦ by
    have ht_T₁ : t ∈ Ioi T₁ := hT₀_mem.trans ht
    have hsub : uIcc T₀ t ⊆ Ici T₀ := by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self
    have ht_ioo : t ∈ Ioo T₁ (t + 1) := ⟨ht_T₁, lt_add_one t⟩
    have hmeas : StronglyMeasurableAtFilter μ (𝓝 t) volume :=
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        fun s hs ↦ (hμ_diff s hs.1).continuousAt.continuousWithinAt) t ht_ioo
    exact intervalIntegral.integral_hasDerivAt_right (hμ_cont_Ici.mono hsub).intervalIntegrable
      hmeas (hμ_diff t ht_T₁).continuousAt
  let V : ℝ → ℂ := fun t ↦ U_plus t * Complex.exp (-M t)
  have hV_deriv : ∀ t ∈ Ioi T₀, deriv V t = 0 := fun t ht ↦ by
    have hd : HasDerivAt V
        (μ t * U_plus t * Complex.exp (-M t) + U_plus t * (Complex.exp (-M t) * -μ t)) t :=
      (hU_deriv t (hT₀_mem.trans ht)).fun_mul (hM_deriv t ht).fun_neg.cexp
    rw [hd.deriv]; ring
  have hV_cont : ContinuousOn V (Ici T₀) := by
    have hU_cont : ContinuousOn U_plus (Ici T₀) := fun t ht ↦
      (hU_deriv t (lt_of_lt_of_le hT₀_mem ht)).continuousAt.continuousWithinAt
    have hM_cont : ContinuousOn M (Ici T₀) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · have hsub : uIcc T₀ (T₀ + 1) ⊆ Ici T₀ := by
          rw [uIcc_of_le (by linarith)]; exact Icc_subset_Ici_self
        have hint1 : IntervalIntegrable μ volume T₀ (T₀ + 1) :=
          (hμ_cont_Ici.mono hsub).intervalIntegrable
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          hint1 (left_mem_uIcc (a := T₀) (b := T₀ + 1))
        rw [uIcc_of_le (by linarith)] at hprim
        exact (hprim T₀ ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE (by linarith))
      · exact (hM_deriv t hgt).continuousAt.continuousWithinAt
    exact hU_cont.mul hM_cont.neg.cexp
  have hV_eq : ∀ t : ℝ, T₀ ≤ t → U_plus t = U_plus T₀ * Complex.exp (M t) := by
    intro t ht
    have hVt : V t = V T₀ := by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · rfl
      · have hconst_Ioi : ∀ s ∈ Ioi T₀, V s = V (T₀ + 1) := fun s hs ↦
          isOpen_Ioi.is_const_of_deriv_eq_zero isConnected_Ioi.isPreconnected
            (fun x hx ↦ ((hU_deriv x (hT₀_mem.trans hx)).fun_mul
              (hM_deriv x hx).fun_neg.cexp).differentiableAt.differentiableWithinAt)
            hV_deriv hs (by simp)
        have hlim : Tendsto V (𝓝[>] T₀) (𝓝 (V T₀)) :=
          (hV_cont T₀ le_rfl).mono_left (nhdsWithin_mono T₀ Ioi_subset_Ici_self)
        have hlim2 : Tendsto V (𝓝[>] T₀) (𝓝 (V (T₀ + 1))) :=
          tendsto_const_nhds.congr'
            (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ (hconst_Ioi s hs).symm)
        rw [hconst_Ioi t hgt, tendsto_nhds_unique hlim2 hlim]
    have hVT₀ : V T₀ = U_plus T₀ := by simp [V, M]
    rw [hVT₀] at hVt
    calc U_plus t = V t * Complex.exp (M t) := by
          dsimp only [V]
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = U_plus T₀ * Complex.exp (M t) := by rw [hVt]
  have hM_re : ∀ t : ℝ, T₀ ≤ t →
      (2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ)) ≤ (M t).re := by
    intro t ht
    have hsub : uIcc T₀ t ⊆ Ici T₀ := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
    have hint : IntervalIntegrable μ volume T₀ t := (hμ_cont_Ici.mono hsub).intervalIntegrable
    have hre_comm : (M t).re = ∫ s in T₀..t, (μ s).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_comm]
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ c₀ * s ^ (1 / 2 : ℝ)) volume T₀ t :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul c₀
    have hre_int : IntervalIntegrable (fun s : ℝ ↦ (μ s).re) volume T₀ t :=
      (Complex.continuous_re.comp_continuousOn (hμ_cont_Ici.mono hsub)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on ht hpow_int hre_int fun s hs ↦
      hμ_re s (lt_of_lt_of_le hT₀_mem hs.1)
    have hpow_val : ∫ s in T₀..t, c₀ * s ^ (1 / 2 : ℝ) =
        (2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      norm_num; ring
    linarith
  obtain ⟨C_ord, hCord_pos, hCord⟩ :=
    hord.exists_norm_le_mul_exp_rpow hg.continuous (by norm_num : (1 : ℝ) < 5 / 4)
  have hcontra : ∀ᶠ t : ℝ in atTop, False := by
    have hlim_diff : Tendsto (fun t : ℝ ↦
        (2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ)) - t ^ (5 / 4 : ℝ))
        atTop atTop := by
      have hquad : Tendsto (fun t : ℝ ↦ (2 * c₀ / 3) * t ^ (3 / 2 : ℝ) - t ^ (5 / 4 : ℝ))
          atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop
            (by positivity : 0 < c₀ / 3))
        obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (3 / c₀))
        filter_upwards [eventually_ge_atTop (max R₂ 1)] with t ht
        have ht1 : 1 ≤ t := (le_max_right R₂ 1).trans ht
        have ht_pos : 0 < t := zero_lt_one.trans_le ht1
        have h14 : 3 / c₀ ≤ t ^ (1 / 4 : ℝ) := hR₂ t ((le_max_left R₂ 1).trans ht)
        have hpow_add : t ^ (5 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add ht_pos]; norm_num
        have h1 : t ^ (5 / 4 : ℝ) ≤ (c₀ / 3) * t ^ (3 / 2 : ℝ) := by
          calc t ^ (5 / 4 : ℝ) = (c₀ / 3) * (t ^ (5 / 4 : ℝ) * (3 / c₀)) := by
                field_simp [hc₀_pos.ne']
            _ ≤ (c₀ / 3) * (t ^ (5 / 4 : ℝ) * t ^ (1 / 4 : ℝ)) := by gcongr
            _ = (c₀ / 3) * t ^ (3 / 2 : ℝ) := by rw [hpow_add]
        linarith
      exact (hquad.atTop_add
        (tendsto_const_nhds (x := -((2 * c₀ / 3) * T₀ ^ (3 / 2 : ℝ))))).congr fun t ↦ by ring
    filter_upwards [eventually_ge_atTop T₀,
      hlim_diff.eventually_gt_atTop
        (Real.log (2 * (C_ord + ‖U_plus T₀‖⁻¹) / ‖U_plus T₀‖) + 1)]
      with t ht hgt
    have ht_pos : 0 < t := (zero_lt_one.trans_le hT₀_ge1).trans_le ht
    have ht_T₁ : t ∈ Ioi T₁ := lt_of_lt_of_le hT₀_mem ht
    have hUp_norm :
        ‖U_plus T₀‖ * Real.exp ((2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ))) ≤
          ‖U_plus t‖ := by
      rw [hV_eq t ht, norm_mul, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM_re t ht)) hU₀_pos.le
    have hUp_ge1 : ‖U_plus T₀‖ ≤ ‖U_plus t‖ :=
      (le_mul_of_one_le_right hU₀_pos.le (Real.one_le_exp (by
        have hpow_le : T₀ ^ (3 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ht (by norm_num)
        positivity))).trans hUp_norm
    have hUm_norm : ‖U_minus t‖ ≤ ‖U_plus T₀‖⁻¹ := by
      have hprod1 := congr_arg norm (hU_prod t ht_T₁)
      rw [norm_mul, norm_one] at hprod1
      rw [eq_inv_of_mul_eq_one_right hprod1]
      exact inv_anti₀ hU₀_pos hUp_ge1
    have hh_low : (‖U_plus t‖ - ‖U_minus t‖) / 2 ≤ ‖g (u * (t : ℂ))‖ := by
      have hh_eq : g (u * (t : ℂ)) = (U_plus t + U_minus t) / 2 := by
        dsimp only [h, U_plus, U_minus]; ring
      rw [hh_eq, norm_div, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      calc ‖U_plus t‖ - ‖U_minus t‖ = ‖U_plus t‖ - ‖-U_minus t‖ := by rw [norm_neg]
        _ ≤ ‖U_plus t - (-U_minus t)‖ := norm_sub_norm_le _ _
        _ = ‖U_plus t + U_minus t‖ := by rw [sub_neg_eq_add]
    have hut_norm : ‖u * (t : ℂ)‖ = t := by
      rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hg_upp := hCord (u * (t : ℂ))
    rw [hut_norm] at hg_upp
    have hexp_gt : 2 * (C_ord + ‖U_plus T₀‖⁻¹) / ‖U_plus T₀‖ <
        Real.exp ((2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ)) - t ^ (5 / 4 : ℝ)) := by
      have hpos_rhs : 0 < 2 * (C_ord + ‖U_plus T₀‖⁻¹) / ‖U_plus T₀‖ := by positivity
      calc 2 * (C_ord + ‖U_plus T₀‖⁻¹) / ‖U_plus T₀‖
          = Real.exp (Real.log (2 * (C_ord + ‖U_plus T₀‖⁻¹) / ‖U_plus T₀‖)) :=
            (Real.exp_log hpos_rhs).symm
        _ < Real.exp
              ((2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ)) - t ^ (5 / 4 : ℝ)) :=
            Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_sub, lt_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
      div_lt_iff₀ hU₀_pos] at hexp_gt
    have hmul_exp : 2 * C_ord * Real.exp (t ^ (5 / 4 : ℝ)) +
        2 * (‖U_plus T₀‖⁻¹ * Real.exp (t ^ (5 / 4 : ℝ))) <
        ‖U_plus T₀‖ * Real.exp ((2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ))) := by
      linarith [mul_comm (Real.exp ((2 * c₀ / 3) * (t ^ (3 / 2 : ℝ) - T₀ ^ (3 / 2 : ℝ))))
          ‖U_plus T₀‖,
        show 2 * (C_ord + ‖U_plus T₀‖⁻¹) * Real.exp (t ^ (5 / 4 : ℝ)) =
          2 * C_ord * Real.exp (t ^ (5 / 4 : ℝ)) +
            2 * (‖U_plus T₀‖⁻¹ * Real.exp (t ^ (5 / 4 : ℝ))) by ring]
    have h54_ge1 : 1 ≤ Real.exp (t ^ (5 / 4 : ℝ)) :=
      Real.one_le_exp (Real.rpow_nonneg ht_pos.le _)
    have hUm_exp : ‖U_minus t‖ ≤ ‖U_plus T₀‖⁻¹ * Real.exp (t ^ (5 / 4 : ℝ)) :=
      hUm_norm.trans (le_mul_of_one_le_right (inv_nonneg.mpr hU₀_pos.le) h54_ge1)
    have hUm_nn : 0 ≤ ‖U_minus t‖ := norm_nonneg _
    have h2_low : ‖U_plus t‖ - ‖U_minus t‖ ≤ 2 * C_ord * Real.exp (t ^ (5 / 4 : ℝ)) := by
      linarith
    linarith
  exact hcontra.exists.elim fun _ hfalse ↦ hfalse

private lemma exists_eq_sin_of_deriv_sq_eq_const_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hnc : ¬ ∃ c₀ : ℂ, ∀ z, g z = c₀) {c : ℂ} (hc : c ≠ 0)
    (hode : ∀ z : ℂ, (deriv g z) ^ 2 + c ^ 2 * (g z) ^ 2 = c ^ 2) :
    ∃ d : ℂ, ∀ z : ℂ, g z = Complex.sin (c * z + d) := by
  have hd2_eq : ∀ z : ℂ, deriv (deriv g) z + c ^ 2 * g z = 0 := by
    have hprod : ∀ z : ℂ, deriv g z * (deriv (deriv g) z + c ^ 2 * g z) = 0 := fun z ↦ by
      have hd1 : HasDerivAt (fun w ↦ (deriv g w) ^ 2 + c ^ 2 * (g w) ^ 2)
          (2 * deriv g z * deriv (deriv g) z + c ^ 2 * (2 * g z * deriv g z)) z := by
        convert (hg.deriv.differentiableAt.hasDerivAt.fun_pow 2).fun_add
          ((hg.differentiableAt.hasDerivAt.fun_pow 2).const_mul (c ^ 2)) using 1; ring
      have hd0 : deriv (fun w ↦ (deriv g w) ^ 2 + c ^ 2 * (g w) ^ 2) z = 0 := by
        rw [show (fun w ↦ (deriv g w) ^ 2 + c ^ 2 * (g w) ^ 2) = fun _ ↦ c ^ 2 from funext hode]
        simp
      rw [hd1.deriv] at hd0
      linear_combination (1 / 2 : ℂ) * hd0
    have hdg_ne : ∃ z₀ : ℂ, deriv g z₀ ≠ 0 := by
      by_contra! hall; exact hnc ⟨g 0, fun z ↦ is_const_of_deriv_eq_zero hg hall z 0⟩
    have hdf_mer : MeromorphicOn (deriv g) univ := fun z _ ↦ (hg.deriv.analyticAt z).meromorphicAt
    have hdg_cod : ∀ᶠ z : ℂ in codiscrete ℂ, deriv g z ≠ 0 :=
      hdf_mer.codiscreteWithin_setOfPred_ne_zero fun z _ ↦
        (hg.deriv.differentiableOn.analyticOnNhd
          isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
          (let ⟨w, hw⟩ := hdg_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
    intro z
    have hnhds : (fun w ↦ deriv (deriv g) w + c ^ 2 * g w) =ᶠ[𝓝[≠] z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hdg_cod z] with w hdw
      exact (mul_eq_zero.mp (hprod w)).resolve_left hdw
    have hcont : ContinuousAt (fun w ↦ deriv (deriv g) w + c ^ 2 * g w) z :=
      DifferentiableAt.continuousAt ((hg.deriv.deriv.add (hg.const_mul (c ^ 2))) z)
    exact (hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp hnhds |>.eq_of_nhds
  let E₁ : ℂ → ℂ := fun z ↦
    Complex.exp (-Complex.I * c * z) * (g z - Complex.I * c⁻¹ * deriv g z)
  let E₂ : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * c * z) * (g z + Complex.I * c⁻¹ * deriv g z)
  have hE₁_diff : Differentiable ℂ E₁ :=
    (((differentiable_id.const_mul (-Complex.I * c)).cexp).mul
      (hg.sub (hg.deriv.const_mul (Complex.I * c⁻¹))))
  have hE₂_diff : Differentiable ℂ E₂ :=
    (((differentiable_id.const_mul (Complex.I * c)).cexp).mul
      (hg.add (hg.deriv.const_mul (Complex.I * c⁻¹))))
  have hE₁_deriv : ∀ z : ℂ, deriv E₁ z = 0 := fun z ↦ by
    have hd1 : HasDerivAt (fun w ↦ Complex.exp (-Complex.I * c * w))
        (Complex.exp (-Complex.I * c * z) * (-Complex.I * c)) z := by
      simpa using ((hasDerivAt_id z).const_mul (-Complex.I * c)).cexp
    have hd2 : HasDerivAt (fun w ↦ g w - Complex.I * c⁻¹ * deriv g w)
        (deriv g z - Complex.I * c⁻¹ * deriv (deriv g) z) z :=
      hg.differentiableAt.hasDerivAt.fun_sub
        (hg.deriv.differentiableAt.hasDerivAt.const_mul (Complex.I * c⁻¹))
    rw [(hd1.fun_mul hd2).deriv]
    have hd2z : deriv (deriv g) z = -c ^ 2 * g z := by linear_combination hd2_eq z
    rw [hd2z]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    calc Complex.exp (-Complex.I * c * z) * (-Complex.I * c) *
            (g z - Complex.I * c⁻¹ * deriv g z) +
          Complex.exp (-Complex.I * c * z) * (deriv g z - Complex.I * c⁻¹ * (-c ^ 2 * g z))
        = Complex.exp (-Complex.I * c * z) *
            (-Complex.I * c * g z + Complex.I ^ 2 * (c * c⁻¹) * deriv g z +
              deriv g z + Complex.I * (c * c⁻¹) * c * g z) := by ring
      _ = 0 := by rw [hI2, hcc]; ring
  have hE₂_deriv : ∀ z : ℂ, deriv E₂ z = 0 := fun z ↦ by
    have hd1 : HasDerivAt (fun w ↦ Complex.exp (Complex.I * c * w))
        (Complex.exp (Complex.I * c * z) * (Complex.I * c)) z := by
      simpa using ((hasDerivAt_id z).const_mul (Complex.I * c)).cexp
    have hd2 : HasDerivAt (fun w ↦ g w + Complex.I * c⁻¹ * deriv g w)
        (deriv g z + Complex.I * c⁻¹ * deriv (deriv g) z) z :=
      hg.differentiableAt.hasDerivAt.fun_add
        (hg.deriv.differentiableAt.hasDerivAt.const_mul (Complex.I * c⁻¹))
    rw [(hd1.fun_mul hd2).deriv]
    have hd2z : deriv (deriv g) z = -c ^ 2 * g z := by linear_combination hd2_eq z
    rw [hd2z]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    calc Complex.exp (Complex.I * c * z) * (Complex.I * c) *
            (g z + Complex.I * c⁻¹ * deriv g z) +
          Complex.exp (Complex.I * c * z) * (deriv g z + Complex.I * c⁻¹ * (-c ^ 2 * g z))
        = Complex.exp (Complex.I * c * z) *
            (Complex.I * c * g z + Complex.I ^ 2 * (c * c⁻¹) * deriv g z +
              deriv g z - Complex.I * (c * c⁻¹) * c * g z) := by ring
      _ = 0 := by rw [hI2, hcc]; ring
  set α := E₁ 0
  set β := E₂ 0
  have hE₁_eq : ∀ z : ℂ, E₁ z = α := fun z ↦ is_const_of_deriv_eq_zero hE₁_diff hE₁_deriv z 0
  have hE₂_eq : ∀ z : ℂ, E₂ z = β := fun z ↦ is_const_of_deriv_eq_zero hE₂_diff hE₂_deriv z 0
  have hαβ : α * β = 1 := by
    have h0 := congr_arg₂ (· * ·) (hE₁_eq 0).symm (hE₂_eq 0).symm
    dsimp only [E₁, E₂] at h0
    simp only [mul_zero, Complex.exp_zero, one_mul] at h0
    have hode0 := hode 0
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hcc : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp [hc]
    have hstep1 : α * β = g 0 ^ 2 - Complex.I ^ 2 * c⁻¹ ^ 2 * deriv g 0 ^ 2 := by
      rw [h0]; ring
    rw [hI2] at hstep1
    calc α * β = c⁻¹ ^ 2 * (deriv g 0 ^ 2 + c ^ 2 * g 0 ^ 2) := by
          rw [hstep1]; field_simp [hc]; ring
      _ = 1 := by rw [hode0, hcc]
  have hα_ne : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hβ_eq : β = α⁻¹ := (inv_eq_of_mul_eq_one_right hαβ).symm
  set d : ℂ := -Complex.I * Complex.log (Complex.I * α)
  have hd_exp : Complex.exp (Complex.I * d) = Complex.I * α := by
    have hIα_ne : Complex.I * α ≠ 0 := mul_ne_zero Complex.I_ne_zero hα_ne
    have hId : Complex.I * d = Complex.log (Complex.I * α) := by
      calc Complex.I * d = (Complex.I * -Complex.I) * Complex.log (Complex.I * α) := by
            dsimp only [d]; ring
        _ = Complex.log (Complex.I * α) := by simp
    rw [hId, Complex.exp_log hIα_ne]
  have hα_form : α = -Complex.I * Complex.exp (Complex.I * d) := by
    calc α = (-Complex.I * Complex.I) * α := by simp
      _ = -Complex.I * Complex.exp (Complex.I * d) := by rw [hd_exp]; ring
  have hβ_form : β = Complex.I * Complex.exp (-Complex.I * d) := by
    have hnegI_inv : (-Complex.I)⁻¹ = Complex.I := inv_eq_of_mul_eq_one_right (by simp)
    rw [hβ_eq, hα_form, mul_inv, hnegI_inv, ← Complex.exp_neg]; ring_nf
  refine ⟨d, fun z ↦ ?_⟩
  have h1 := hE₁_eq z; have h2 := hE₂_eq z
  dsimp only [E₁, E₂] at h1 h2
  have h1' : g z - Complex.I * c⁻¹ * deriv g z = α * Complex.exp (Complex.I * c * z) := by
    calc g z - Complex.I * c⁻¹ * deriv g z
        = Complex.exp (Complex.I * c * z) *
            (Complex.exp (-Complex.I * c * z) * (g z - Complex.I * c⁻¹ * deriv g z)) := by
          rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
      _ = α * Complex.exp (Complex.I * c * z) := by rw [h1]; ring
  have h2' : g z + Complex.I * c⁻¹ * deriv g z = β * Complex.exp (-Complex.I * c * z) := by
    calc g z + Complex.I * c⁻¹ * deriv g z
        = Complex.exp (-Complex.I * c * z) *
            (Complex.exp (Complex.I * c * z) * (g z + Complex.I * c⁻¹ * deriv g z)) := by
          rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
      _ = β * Complex.exp (-Complex.I * c * z) := by rw [h2]; ring
  have hg_comb : 2 * g z =
      -Complex.I * Complex.exp ((c * z + d) * Complex.I) +
        Complex.I * Complex.exp (-(c * z + d) * Complex.I) := by
    have he1 : Complex.I * d + Complex.I * c * z = (c * z + d) * Complex.I := by ring
    have he2 : -Complex.I * d + -Complex.I * c * z = -(c * z + d) * Complex.I := by ring
    calc 2 * g z
        = (g z - Complex.I * c⁻¹ * deriv g z) + (g z + Complex.I * c⁻¹ * deriv g z) := by ring
      _ = α * Complex.exp (Complex.I * c * z) + β * Complex.exp (-Complex.I * c * z) := by
          rw [h1', h2']
      _ = -Complex.I * (Complex.exp (Complex.I * d) * Complex.exp (Complex.I * c * z)) +
            Complex.I * (Complex.exp (-Complex.I * d) * Complex.exp (-Complex.I * c * z)) := by
          rw [hα_form, hβ_form]; ring
      _ = -Complex.I * Complex.exp ((c * z + d) * Complex.I) +
            Complex.I * Complex.exp (-(c * z + d) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, he1, he2]
  rw [Complex.sin]
  calc g z = (2 * g z) / 2 := by ring
    _ = (-Complex.I * Complex.exp ((c * z + d) * Complex.I) +
          Complex.I * Complex.exp (-(c * z + d) * Complex.I)) / 2 := by rw [hg_comb]
    _ = (Complex.exp (-(c * z + d) * Complex.I) -
          Complex.exp ((c * z + d) * Complex.I)) * Complex.I / 2 := by ring

private lemma meromorphicOrderAt_deriv_sq_div_nonneg_of_ramified {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b) (ha : IsAttainedTotallyRamified f a)
    (z : ℂ) (hz : f z = a) (hfa_ne : meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤) :
    0 ≤ meromorphicOrderAt (fun w ↦ (deriv f w) ^ 2 / ((f w - a) * (f w - b))) z := by
  let fa : ℂ → ℂ := fun w ↦ f w - a
  let fb : ℂ → ℂ := fun w ↦ f w - b
  have hfa_an : AnalyticAt ℂ fa z := (hf.sub_const a).analyticAt z
  have hfb_an : AnalyticAt ℂ fb z := (hf.sub_const b).analyticAt z
  have hdf_an : AnalyticAt ℂ (deriv f) z := hf.deriv.analyticAt z
  have hfb_ne0 : fb z ≠ 0 := by change f z - b ≠ 0; rw [hz]; exact sub_ne_zero.mpr hab
  have hord_fb : meromorphicOrderAt fb z = 0 := by
    rw [hfb_an.meromorphicOrderAt_eq, hfb_an.analyticOrderAt_eq_zero.mpr hfb_ne0]; simp
  have hfa_ord_ge : 2 ≤ analyticOrderAt fa z :=
    ((isAttainedTotallyRamified_iff_analyticOrderAt hf a).mp ha).2 z hz
  have hfa_ord_ne_top : analyticOrderAt fa z ≠ ⊤ := fun htop ↦ by
    apply hfa_ne; rw [hfa_an.meromorphicOrderAt_eq, htop]; rfl
  set m : ℕ := analyticOrderNatAt fa z
  have hfa_ord_eq : analyticOrderAt fa z = m := (Nat.cast_analyticOrderNatAt hfa_ord_ne_top).symm
  have hm_ge : 2 ≤ m := by rw [hfa_ord_eq] at hfa_ord_ge; exact_mod_cast hfa_ord_ge
  have hderiv_fa : deriv fa = deriv f := funext fun _ ↦ deriv_sub_const a
  have hdf_ord_eq : analyticOrderAt (deriv f) z = ↑(m - 1) := by
    rw [← hderiv_fa]
    exact analyticOrderAt_deriv_of_pos hfa_an (by
      rw [hfa_ord_eq]
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm)
  have hmer_fa : meromorphicOrderAt fa z = ((m : ℤ) : WithTop ℤ) := by
    rw [hfa_an.meromorphicOrderAt_eq, hfa_ord_eq]; rfl
  have hmer_df : meromorphicOrderAt (deriv f) z = (((m - 1 : ℕ) : ℤ) : WithTop ℤ) := by
    rw [hdf_an.meromorphicOrderAt_eq, hdf_ord_eq]; rfl
  change 0 ≤ meromorphicOrderAt (deriv f ^ 2 / (fa * fb)) z
  rw [meromorphicOrderAt_div (hdf_an.meromorphicAt.pow 2)
      (hfa_an.meromorphicAt.mul hfb_an.meromorphicAt),
    meromorphicOrderAt_pow hdf_an.meromorphicAt,
    meromorphicOrderAt_mul hfa_an.meromorphicAt hfb_an.meromorphicAt,
    hmer_df, hmer_fa, hord_fb, add_zero]
  change ((0 : ℤ) : WithTop ℤ) ≤
    ((2 : ℤ) : WithTop ℤ) * (((m - 1 : ℕ) : ℤ) : WithTop ℤ) - ((m : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_mul]
  exact WithTop.coe_le_coe.mpr (by omega)

private lemma exists_entire_mul_sub_eq_deriv_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b : ℂ} (hab : a ≠ b) (ha : IsAttainedTotallyRamified f a)
    (hb : IsAttainedTotallyRamified f b) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∃ z : ℂ, H z ≠ 0) ∧
      ∀ z : ℂ, H z * ((f z - a) * (f z - b)) = (deriv f z) ^ 2 := by
  let fa : ℂ → ℂ := fun w ↦ f w - a
  let fb : ℂ → ℂ := fun w ↦ f w - b
  have hfa_diff : Differentiable ℂ fa := hf.sub_const a
  have hfb_diff : Differentiable ℂ fb := hf.sub_const b
  have hnc := nonconst_of_two_attainedTotallyRamified hab ha hb
  have hfa_ne_top : ∀ z : ℂ, meromorphicOrderAt fa z ≠ ⊤ := fun z ↦ by
    obtain ⟨w, hw⟩ := (isAttainedTotallyRamified_iff.mp hb).1
    exact (hfa_diff.differentiableOn.analyticOnNhd
      isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨w, mem_univ w, by change f w - a ≠ 0; rw [hw]; exact sub_ne_zero.mpr hab.symm⟩ (mem_univ z)
  have hfb_ne_top : ∀ z : ℂ, meromorphicOrderAt fb z ≠ ⊤ := fun z ↦ by
    obtain ⟨w, hw⟩ := (isAttainedTotallyRamified_iff.mp ha).1
    exact (hfb_diff.differentiableOn.analyticOnNhd
      isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨w, mem_univ w, by change f w - b ≠ 0; rw [hw]; exact sub_ne_zero.mpr hab⟩ (mem_univ z)
  let Q₀ : ℂ → ℂ := fun w ↦ (deriv f w) ^ 2 / (fa w * fb w)
  have hQ₀_mer : MeromorphicOn Q₀ univ := fun z _ ↦
    ((hf.deriv.analyticAt z).meromorphicAt.pow 2).div
      ((hfa_diff.analyticAt z).meromorphicAt.mul (hfb_diff.analyticAt z).meromorphicAt)
  have hQ₀_nonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt Q₀ z := by
    intro z
    by_cases hza : f z = a
    · exact meromorphicOrderAt_deriv_sq_div_nonneg_of_ramified hf hab ha z hza (hfa_ne_top z)
    · by_cases hzb : f z = b
      · have hcomm : Q₀ = fun w ↦ (deriv f w) ^ 2 / ((f w - b) * (f w - a)) :=
          funext fun w ↦ by dsimp only [Q₀, fa, fb]; rw [mul_comm]
        rw [hcomm]
        exact meromorphicOrderAt_deriv_sq_div_nonneg_of_ramified hf hab.symm hb z hzb (hfb_ne_top z)
      · exact (((hf.deriv.analyticAt z).pow 2).div
          ((hfa_diff.analyticAt z).mul (hfb_diff.analyticAt z))
          (mul_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb))).meromorphicOrderAt_nonneg
  let H : ℂ → ℂ := toMeromorphicNFOn Q₀ univ
  have hH_diff : Differentiable ℂ H := fun z ↦ by
    have hnf : MeromorphicNFAt H z := meromorphicNFOn_toMeromorphicNFOn Q₀ univ (mem_univ z)
    have hord : 0 ≤ meromorphicOrderAt H z := by
      rw [meromorphicOrderAt_toMeromorphicNFOn hQ₀_mer (mem_univ z)]
      exact hQ₀_nonneg z
    exact (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hord).differentiableAt
  have hfa_cod : ∀ᶠ z : ℂ in codiscrete ℂ, fa z ≠ 0 :=
    MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
      (fun z _ ↦ (hfa_diff.analyticAt z).meromorphicAt) fun z _ ↦ hfa_ne_top z
  have hfb_cod : ∀ᶠ z : ℂ in codiscrete ℂ, fb z ≠ 0 :=
    MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
      (fun z _ ↦ (hfb_diff.analyticAt z).meromorphicAt) fun z _ ↦ hfb_ne_top z
  have hHQ_cod : Q₀ =ᶠ[codiscrete ℂ] H := toMeromorphicNFOn_eqOn_codiscrete hQ₀_mer
  have hH_eq : ∀ z : ℂ, H z * (fa z * fb z) = (deriv f z) ^ 2 := by
    intro z
    have hnhds : (fun w ↦ H w * (fa w * fb w)) =ᶠ[𝓝[≠] z] fun w ↦ (deriv f w) ^ 2 := by
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hHQ_cod z,
        mem_codiscrete_iff_forall_mem_nhdsNE.mp hfa_cod z,
        mem_codiscrete_iff_forall_mem_nhdsNE.mp hfb_cod z] with w hw ha0 hb0
      rw [← hw]; exact div_mul_cancel₀ _ (mul_ne_zero ha0 hb0)
    have hcont1 : ContinuousAt (fun w ↦ H w * (fa w * fb w)) z :=
      (hH_diff.continuous.mul (hfa_diff.continuous.mul hfb_diff.continuous)).continuousAt
    have hcont2 : ContinuousAt (fun w ↦ (deriv f w) ^ 2) z :=
      (hf.deriv.continuous.pow 2).continuousAt
    exact (hcont1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont2).mp hnhds |>.eq_of_nhds
  have hH_nz : ∃ z : ℂ, H z ≠ 0 := by
    by_contra! hall
    have hdg : ∀ z : ℂ, deriv f z = 0 := fun z ↦ by
      have h1 := hH_eq z; rw [hall z, zero_mul] at h1
      exact sq_eq_zero_iff.mp h1.symm
    exact hnc ⟨f 0, fun z ↦ is_const_of_deriv_eq_zero hf hdg z 0⟩
  exact ⟨H, hH_diff, hH_nz, hH_eq⟩

private lemma proximity_deriv_sub_div_le_of_orderLE_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : TauCeti.OrderLE f 1) (c : ℂ) :
    ∃ A : ℝ, ∀ r : ℝ, 1 ≤ r →
      ValueDistribution.proximity (fun z ↦ deriv (fun w ↦ f w - c) z / (f z - c)) ⊤ r ≤
        A + 4 * Real.log r := by
  let g : ℂ → ℂ := fun w ↦ f w - c
  have hg : Differentiable ℂ g := hf.sub_const c
  have hg_mer : Meromorphic g := fun z ↦ (hg.analyticAt z).meromorphicAt
  obtain ⟨C₀, _, hC₀⟩ := PaperLib.ValueDistribution.proximity_deriv_div_le hg_mer
  obtain ⟨C_f, hCf_pos, hCf⟩ :=
    hord.exists_norm_le_mul_exp_rpow hf.continuous (by norm_num : (1 : ℝ) < 2)
  set K : ℝ := (C_f + ‖c‖).posLog + 4
  have hK_pos : 0 < K := by linarith [Real.posLog_nonneg (x := C_f + ‖c‖)]
  refine ⟨C₀ + 2 * (2 : ℝ).posLog + 2 * K.posLog, fun r hr ↦ ?_⟩
  have hT_nonneg : 0 ≤ ValueDistribution.characteristic g ⊤ (2 * r) := by
    rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hg (2 * r),
      ValueDistribution.proximity_top, ← Real.circleAverage_const (0 : ℝ) (0 : ℂ) (2 * r)]
    exact Real.circleAverage_mono (circleIntegrable_const 0 0 (2 * r))
      ((Real.continuous_posLog.comp hg.continuous.norm).continuousOn.circleIntegrable
        (by linarith)) fun _ _ ↦ Real.posLog_nonneg
  have hT_le : ValueDistribution.characteristic g ⊤ (2 * r) ≤ K * r ^ 2 := by
    rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hg (2 * r),
      ValueDistribution.proximity_top]
    have havg : Real.circleAverage (fun x ↦ ‖g x‖.posLog) 0 (2 * r) ≤
        (C_f + ‖c‖).posLog + 4 * r ^ 2 := by
      rw [← Real.circleAverage_const ((C_f + ‖c‖).posLog + 4 * r ^ 2) (0 : ℂ) (2 * r)]
      refine Real.circleAverage_mono
        ((Real.continuous_posLog.comp hg.continuous.norm).continuousOn.circleIntegrable
          (by linarith))
        (circleIntegrable_const _ 0 (2 * r)) fun x hx ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * r)] at hx
      have hsq : ‖x‖ ^ (2 : ℝ) = 4 * r ^ 2 := by
        rw [hx, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have h1_le_exp : 1 ≤ Real.exp (4 * r ^ 2) := Real.one_le_exp (by positivity)
      have hgx : ‖g x‖ ≤ (C_f + ‖c‖) * Real.exp (4 * r ^ 2) := by
        calc ‖f x - c‖ ≤ ‖f x‖ + ‖c‖ := norm_sub_le _ _
          _ ≤ C_f * Real.exp (‖x‖ ^ (2 : ℝ)) + ‖c‖ := add_le_add (hCf x) le_rfl
          _ = C_f * Real.exp (4 * r ^ 2) + ‖c‖ := by rw [hsq]
          _ ≤ C_f * Real.exp (4 * r ^ 2) + ‖c‖ * Real.exp (4 * r ^ 2) := by
              gcongr; exact le_mul_of_one_le_right (norm_nonneg c) h1_le_exp
          _ = (C_f + ‖c‖) * Real.exp (4 * r ^ 2) := by ring
      have hexp_pl : (Real.exp (4 * r ^ 2)).posLog = 4 * r ^ 2 := by
        rw [Real.posLog_eq_log (by rw [abs_of_pos (Real.exp_pos _)]; exact h1_le_exp),
          Real.log_exp]
      calc ‖g x‖.posLog ≤ ((C_f + ‖c‖) * Real.exp (4 * r ^ 2)).posLog :=
            Real.posLog_le_posLog (by linarith [norm_nonneg (g x)]) hgx
        _ ≤ (C_f + ‖c‖).posLog + (Real.exp (4 * r ^ 2)).posLog := Real.posLog_mul
        _ = (C_f + ‖c‖).posLog + 4 * r ^ 2 := by rw [hexp_pl]
    have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
    calc Real.circleAverage (fun x ↦ ‖g x‖.posLog) 0 (2 * r)
        ≤ (C_f + ‖c‖).posLog + 4 * r ^ 2 := havg
      _ ≤ (C_f + ‖c‖).posLog * r ^ 2 + 4 * r ^ 2 := by
          gcongr; exact le_mul_of_one_le_right Real.posLog_nonneg hr2
      _ = K * r ^ 2 := by dsimp [K]; ring
  have hlogT : (ValueDistribution.characteristic g ⊤ (2 * r)).posLog ≤
      K.posLog + 2 * Real.log r := by
    have hr_pl : r.posLog = Real.log r :=
      Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hr)
    calc (ValueDistribution.characteristic g ⊤ (2 * r)).posLog
        ≤ (K * r ^ 2).posLog := Real.posLog_le_posLog (by linarith) hT_le
      _ ≤ K.posLog + (r ^ 2).posLog := Real.posLog_mul
      _ = K.posLog + 2 * Real.log r := by rw [Real.posLog_pow, hr_pl]; norm_num
  have hstep := hC₀ hr (by linarith : r < 2 * r)
  have h2r : 2 * r / (2 * r - r) = 2 := by
    have hr0 : r ≠ 0 := by linarith
    field_simp [hr0]; ring
  rw [h2r] at hstep
  linarith

private lemma exists_poly_mul_sub_eq_deriv_sq_of_orderLE_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : TauCeti.OrderLE f 1) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∀ z : ℂ, P.eval z * ((f z - a) * (f z - b)) = (deriv f z) ^ 2 := by
  obtain ⟨H, hH_diff, hH_nz, hH_eq⟩ := exists_entire_mul_sub_eq_deriv_sq hf hab ha hb
  obtain ⟨Aa, hAa⟩ := proximity_deriv_sub_div_le_of_orderLE_one hf hord a
  obtain ⟨Ab, hAb⟩ := proximity_deriv_sub_div_le_of_orderLE_one hf hord b
  let fa : ℂ → ℂ := fun w ↦ f w - a
  let fb : ℂ → ℂ := fun w ↦ f w - b
  have hfa_diff : Differentiable ℂ fa := hf.sub_const a
  have hfb_diff : Differentiable ℂ fb := hf.sub_const b
  have hfa_cod : ∀ᶠ z : ℂ in codiscrete ℂ, fa z ≠ 0 :=
    MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
      (fun z _ ↦ (hfa_diff.analyticAt z).meromorphicAt) fun z _ ↦ by
        obtain ⟨w, hw⟩ := (isAttainedTotallyRamified_iff.mp hb).1
        exact (hfa_diff.differentiableOn.analyticOnNhd
          isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
          ⟨w, mem_univ w, by change f w - a ≠ 0; rw [hw]; exact sub_ne_zero.mpr hab.symm⟩
          (mem_univ z)
  have hfb_cod : ∀ᶠ z : ℂ in codiscrete ℂ, fb z ≠ 0 :=
    MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
      (fun z _ ↦ (hfb_diff.analyticAt z).meromorphicAt) fun z _ ↦ by
        obtain ⟨w, hw⟩ := (isAttainedTotallyRamified_iff.mp ha).1
        exact (hfb_diff.differentiableOn.analyticOnNhd
          isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
          ⟨w, mem_univ w, by change f w - b ≠ 0; rw [hw]; exact sub_ne_zero.mpr hab⟩
          (mem_univ z)
  have hH_cod : H =ᶠ[codiscrete ℂ]
      (fun z ↦ deriv fa z / fa z) * (fun z ↦ deriv fb z / fb z) := by
    filter_upwards [hfa_cod, hfb_cod] with z ha0 hb0
    have h1 := hH_eq z
    have hda : deriv fa z = deriv f z := deriv_sub_const a
    have hdb : deriv fb z = deriv f z := deriv_sub_const b
    dsimp only [Pi.mul_apply]; rw [hda, hdb]
    apply mul_right_cancel₀ (mul_ne_zero ha0 hb0)
    calc H z * (fa z * fb z) = (deriv f z) ^ 2 := h1
      _ = deriv f z / fa z * (deriv f z / fb z) * (fa z * fb z) := by field_simp [ha0, hb0]
  have hT_le : ∀ r : ℝ, 1 ≤ r →
      ValueDistribution.characteristic H ⊤ r ≤ (Aa + Ab) + 8 * Real.log r := fun r hr ↦ by
    have hma : Meromorphic (fun z ↦ deriv fa z / fa z) := fun z ↦
      (hfa_diff.deriv.analyticAt z).meromorphicAt.div (hfa_diff.analyticAt z).meromorphicAt
    have hmb : Meromorphic (fun z ↦ deriv fb z / fb z) := fun z ↦
      (hfb_diff.deriv.analyticAt z).meromorphicAt.div (hfb_diff.analyticAt z).meromorphicAt
    rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hH_diff r,
      ValueDistribution.proximity_congr_codiscrete hH_cod (by linarith)]
    calc ValueDistribution.proximity
          ((fun z ↦ deriv fa z / fa z) * (fun z ↦ deriv fb z / fb z)) ⊤ r
        ≤ ValueDistribution.proximity (fun z ↦ deriv fa z / fa z) ⊤ r +
            ValueDistribution.proximity (fun z ↦ deriv fb z / fb z) ⊤ r :=
          ValueDistribution.proximity_mul_top_le hma hmb r
      _ ≤ (Aa + 4 * Real.log r) + (Ab + 4 * Real.log r) := add_le_add (hAa r hr) (hAb r hr)
      _ = (Aa + Ab) + 8 * Real.log r := by ring
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hH_diff with ⟨P, hP⟩ | htr
  · refine ⟨P, ?_, fun z ↦ by rw [← congr_fun hP z]; exact hH_eq z⟩
    intro hP0
    obtain ⟨z, hz⟩ := hH_nz
    apply hz; rw [congr_fun hP z, hP0, Polynomial.eval_zero]
  · exfalso
    set M : ℝ := |Aa + Ab| + 9
    have hM_pos : 0 < M := by positivity
    have hev : ∀ᶠ r : ℝ in atTop, False := by
      filter_upwards [eventually_ge_atTop (Real.exp 1), htr.2.1,
        htr.2.2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / M))]
        with r hr hTpos hlt
      have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr
      have hlog1 : 1 ≤ Real.log r := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr
      have hTr_le : ValueDistribution.characteristic H ⊤ r ≤ M * Real.log r := by
        have h1 := hT_le r hr1
        have hab_le : Aa + Ab ≤ |Aa + Ab| * Real.log r :=
          (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
        dsimp [M]; linarith
      have h1M : 1 / M ≤ Real.log r / ValueDistribution.characteristic H ⊤ r := by
        rw [div_le_div_iff₀ hM_pos hTpos]; linarith
      linarith
    exact hev.exists.elim fun _ hfalse ↦ hfalse

/-- **Order-`≤ 1` sinusoidal classification**: if `f : ℂ → ℂ` is entire of order at most `1`
(`TauCeti.OrderLE f 1`) and admits two distinct attained totally ramified values `a ≠ b`, then there
exist `c d : ℂ` with `c ≠ 0` such that
`f z = (a - b) / 2 * Complex.sin (c * z + d) + (a + b) / 2` for all `z : ℂ`. -/
theorem exists_eq_sin_of_orderLE_one_of_two_attainedTotallyRamified {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hord : TauCeti.OrderLE f 1) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b) :
    ∃ c d : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, f z = (a - b) / 2 * Complex.sin (c * z + d) + (a + b) / 2 := by
  have hnc := nonconst_of_two_attainedTotallyRamified hab ha hb
  obtain ⟨P, hP0, hPode⟩ := exists_poly_mul_sub_eq_deriv_sq_of_orderLE_one hf hord hab ha hb
  set A : ℂ := (a - b) / 2
  set B : ℂ := (a + b) / 2
  have hA_ne : A ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero
  let g : ℂ → ℂ := fun z ↦ (f z - B) / A
  have hg_diff : Differentiable ℂ g := (hf.sub_const B).div_const A
  have hg_nc : ¬ ∃ c₀ : ℂ, ∀ z, g z = c₀ := by
    rintro ⟨c₀, hc₀⟩
    exact hnc ⟨A * c₀ + B, fun z ↦ by
      have hz := hc₀ z; dsimp only [g] at hz
      have hz' := (div_eq_iff hA_ne).mp hz
      linear_combination hz'⟩
  have hg_ord : TauCeti.OrderLE g 1 := by
    have hgeq : g = fun z ↦ A⁻¹ * (f z - B) := funext fun z ↦ by
      dsimp only [g]; rw [div_eq_inv_mul]
    rw [hgeq]
    exact (hord.sub (TauCeti.orderLE_const B 1)).const_mul A⁻¹
  have hg_ode : ∀ z : ℂ, (deriv g z) ^ 2 + (-P).eval z * (g z) ^ 2 = (-P).eval z := by
    intro z
    have hdg : deriv g z = deriv f z / A := by
      dsimp only [g]; rw [deriv_div_const, deriv_sub_const]
    have hfa : f z - a = A * (g z - 1) := by
      dsimp only [g, A, B]; field_simp [two_ne_zero]; ring
    have hfb : f z - b = A * (g z + 1) := by
      dsimp only [g, A, B]; field_simp [two_ne_zero]; ring
    have hp := hPode z; rw [hfa, hfb] at hp
    rw [hdg]; simp only [Polynomial.eval_neg]
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA_ne
    apply mul_left_cancel₀ hA2
    have hA_id : A ^ 2 * ((deriv f z / A) ^ 2 + -P.eval z * g z ^ 2 - -P.eval z) =
        (deriv f z) ^ 2 - P.eval z * (A * (g z - 1) * (A * (g z + 1))) := by
      field_simp [hA_ne]; ring
    have h0 : A ^ 2 * ((deriv f z / A) ^ 2 + -P.eval z * g z ^ 2 - -P.eval z) = 0 := by
      rw [hA_id, hp, sub_self]
    linear_combination h0
  have hP_deg0 : (-P).natDegree = 0 := by
    by_contra! hpos
    exact not_natDegree_pos_of_deriv_sq_eq_poly_mul (by omega) hg_diff hg_nc hg_ode hg_ord
  set c₀ : ℂ := (-P).coeff 0
  have hc₀_eq : ∀ z : ℂ, (-P).eval z = c₀ := fun z ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP_deg0]; simp [c₀]
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hP0 (neg_eq_zero.mp (by
    have hnegP : -P = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
    rw [hnegP, h0, map_zero]))
  set c : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log c₀)
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hc_sq : c ^ 2 = c₀ := by
    dsimp only [c]
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log c₀) =
      Complex.log c₀ by norm_num; ring, Complex.exp_log hc₀_ne]
  obtain ⟨d, hd⟩ := exists_eq_sin_of_deriv_sq_eq_const_mul hg_diff hg_nc hc_ne fun z ↦ by
    have h1 := hg_ode z; rwa [hc₀_eq z, ← hc_sq] at h1
  refine ⟨c, d, hc_ne, fun z ↦ ?_⟩
  have hgz := hd z; dsimp only [g] at hgz
  have h1 := (div_eq_iff hA_ne).mp hgz
  dsimp only [A, B] at h1 ⊢; linear_combination h1

end SineClassification

end Complex
