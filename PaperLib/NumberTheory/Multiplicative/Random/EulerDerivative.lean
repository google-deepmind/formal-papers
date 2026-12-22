module

public import PaperLib.NumberTheory.Multiplicative.Random.EulerTilt

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.NumberTheory.Multiplicative.Random.Orthogonality

/-!
# Derivative Second-Moment Bounds for Finite-Prime Euler Products

Second-moment upper bounds for the $t$-derivatives of finite-prime-set Steinhaus and Rademacher
Euler products along the critical line $\mathrm{Re}(s) = 1/2$, used together with the 1D
complex Sobolev inequality in `EulerTilt.lean` to control suprema over short vertical intervals.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory RandomMultiplicative Set
open scoped ENNReal NNReal Real

namespace PaperLib.RandomMultiplicative

/-- Second-moment upper bound for the derivative of a finite-prime-set Steinhaus Euler product
over primes $p \ge 11$. -/
theorem IsSteinhausRandomMult.integral_norm_steinhausProdDeriv_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (t : ℝ) :
    ∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ ≤
      (400 * ∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) +
        400 * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2) * steinhausMeanSqSet S := by
  classical
  have := hf.isProbabilityMeasure
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  let z : ℕ → Ω → ℂ := fun p ω ↦ f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))
  let a : ℕ → Ω → ℂ := fun p ω ↦ (1 - z p ω)⁻¹
  let d : ℕ → Ω → ℂ := fun p ω ↦
    -((Real.log (p : ℝ) : ℂ) * Complex.I) * z p ω * (1 - z p ω) ^ (-2 : ℤ)
  have hz_norm : ∀ p ∈ S, ∀ ω, ‖z p ω‖ = (Real.sqrt (p : ℝ))⁻¹ := fun p hp ω ↦ by
    simp only [z, norm_mul, hf.norm_prime (hS_prime p hp) ω, one_mul,
      norm_prime_cpow_half p (hS_prime p hp) t]
  have hz_le_third : ∀ p ∈ S, ∀ ω, ‖z p ω‖ ≤ 1 / 3 := fun p hp ω ↦ by
    rw [hz_norm p hp ω]
    have h11 : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 9 ≤ p by have := (hS p hp).2; omega)
    have hsq : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)]; linarith
    exact (inv_anti₀ (by norm_num) hsq).trans_eq (by norm_num)
  have h1mz_ge : ∀ p ∈ S, ∀ ω, 2 / 3 ≤ ‖1 - z p ω‖ := fun p hp ω ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (z p ω)
    rw [norm_one] at htri
    linarith [hz_le_third p hp ω]
  have ha_le : ∀ p ∈ S, ∀ ω, ‖a p ω‖ ≤ 3 / 2 := fun p hp ω ↦ by
    simp only [a, norm_inv]
    exact (inv_anti₀ (by norm_num) (h1mz_ge p hp ω)).trans_eq (by norm_num)
  have hd_norm : ∀ p ∈ S, ∀ ω, ‖d p ω‖ ≤ (9 / 4 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ) :=
    fun p hp ω ↦ by
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hS_prime p hp).one_le)
      have h1 : ‖d p ω‖ = Real.log (p : ℝ) * ‖z p ω‖ * ‖1 - z p ω‖ ^ (-2 : ℤ) := by
        simp only [d, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hlog_nn, norm_zpow]
      rw [h1, hz_norm p hp ω, zpow_neg, zpow_two, ← sq, ← inv_pow]
      have hinv : ‖1 - z p ω‖⁻¹ ≤ 3 / 2 :=
        (inv_anti₀ (by norm_num) (h1mz_ge p hp ω)).trans_eq (by norm_num)
      have hsq : (‖1 - z p ω‖⁻¹) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      calc Real.log (p : ℝ) * (Real.sqrt (p : ℝ))⁻¹ * (‖1 - z p ω‖⁻¹) ^ 2
          ≤ Real.log (p : ℝ) * (Real.sqrt (p : ℝ))⁻¹ * (3 / 2 : ℝ) ^ 2 := by gcongr
        _ = (9 / 4 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by ring
  -- Single-prime cross-term bound: |E[d(p) * conj(a(p))]| ≤ 20 * log(p) / p
  have hcross_p : ∀ p ∈ S, ‖∫ ω, d p ω * starRingEnd ℂ (a p ω) ∂μ‖ ≤
      20 * Real.log (p : ℝ) / (p : ℝ) := fun p hp ↦ by
    have hp_prime := hS_prime p hp
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    let c : ℂ := -((Real.log (p : ℝ) : ℂ) * Complex.I)
    have hsplit : ∀ ω, d p ω * starRingEnd ℂ (a p ω) =
        c * z p ω + c * (z p ω * ((1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1)) :=
      fun ω ↦ by
        simp only [d, a, c, map_inv₀]
        ring
    have hz_mean : ∫ ω, z p ω ∂μ = 0 := by
      simp only [z, integral_mul_const, hf.isRandomMultiplicative.integral_prime_eq_zero hp_prime,
        zero_mul]
    have hrem_bd : ∀ ω, ‖z p ω * ((1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1)‖ ≤
        20 / (p : ℝ) := fun ω ↦ by
      have hne : 1 - z p ω ≠ 0 := by
        intro h0; have := h1mz_ge p hp ω; rw [h0, norm_zero] at this; linarith
      have hne' : starRingEnd ℂ (1 - z p ω) ≠ 0 := by
        rw [ne_eq, map_eq_zero]; exact hne
      have hdiff : (1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1 =
          (1 - (1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)) /
            ((1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)) := by
        rw [zpow_neg, zpow_two, map_inv₀]
        field_simp [hne, hne']
      rw [hdiff, norm_mul, norm_div]
      have hnum : ‖1 - (1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)‖ ≤ 5 * ‖z p ω‖ := by
        have halg : 1 - (1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω) =
            2 * z p ω + starRingEnd ℂ (z p ω) - z p ω ^ 2 -
              2 * z p ω * starRingEnd ℂ (z p ω) + z p ω ^ 2 * starRingEnd ℂ (z p ω) := by
          simp only [map_sub, map_one]; ring
        rw [halg]
        have hr := hz_le_third p hp ω
        have hr0 := norm_nonneg (z p ω)
        calc ‖2 * z p ω + starRingEnd ℂ (z p ω) - z p ω ^ 2 -
                2 * z p ω * starRingEnd ℂ (z p ω) + z p ω ^ 2 * starRingEnd ℂ (z p ω)‖
            ≤ ‖2 * z p ω‖ + ‖starRingEnd ℂ (z p ω)‖ + ‖z p ω ^ 2‖ +
                ‖2 * z p ω * starRingEnd ℂ (z p ω)‖ + ‖z p ω ^ 2 * starRingEnd ℂ (z p ω)‖ := by
              have h1 := norm_add_le
                (2 * z p ω + starRingEnd ℂ (z p ω) - z p ω ^ 2 - 2 * z p ω * starRingEnd ℂ (z p ω))
                (z p ω ^ 2 * starRingEnd ℂ (z p ω))
              have h2 := norm_sub_le
                (2 * z p ω + starRingEnd ℂ (z p ω) - z p ω ^ 2)
                (2 * z p ω * starRingEnd ℂ (z p ω))
              have h3 := norm_sub_le (2 * z p ω + starRingEnd ℂ (z p ω)) (z p ω ^ 2)
              have h4 := norm_add_le (2 * z p ω) (starRingEnd ℂ (z p ω))
              linarith
          _ = 2 * ‖z p ω‖ + ‖z p ω‖ + ‖z p ω‖ ^ 2 + 2 * ‖z p ω‖ ^ 2 + ‖z p ω‖ ^ 3 := by
              simp only [norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_ofNat]; ring
          _ ≤ 5 * ‖z p ω‖ := by nlinarith
      have hden : (8 / 27 : ℝ) ≤ ‖(1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)‖ := by
        rw [norm_mul, norm_pow, RCLike.norm_conj]
        have h := h1mz_ge p hp ω
        nlinarith [sq_nonneg ‖1 - z p ω‖]
      have hdiv_le : ‖1 - (1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)‖ /
          ‖(1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)‖ ≤ 20 * ‖z p ω‖ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (z p ω)]
      calc ‖z p ω‖ * (‖1 - (1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)‖ /
              ‖(1 - z p ω) ^ 2 * starRingEnd ℂ (1 - z p ω)‖)
          ≤ ‖z p ω‖ * (20 * ‖z p ω‖) := mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
        _ = 20 * ‖z p ω‖ ^ 2 := by ring
        _ = 20 / (p : ℝ) := by
            rw [hz_norm p hp ω, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p), div_eq_mul_inv]
    have hrem_meas : Measurable (fun ω ↦
        z p ω * ((1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1)) := by
      have hzm : Measurable (z p) := (hf.measurable p).mul_const _
      exact hzm.mul ((((measurable_const.sub hzm).pow_const (-2 : ℤ)).mul
        (Complex.continuous_conj.measurable.comp (measurable_const.sub hzm).inv)).sub
          measurable_const)
    have hrem_int : Integrable (fun ω ↦
        c * (z p ω * ((1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1))) μ :=
      (Integrable.of_bound hrem_meas.aestronglyMeasurable (20 / (p : ℝ))
        (Eventually.of_forall hrem_bd)).const_mul c
    have hz_int : Integrable (fun ω ↦ c * z p ω) μ :=
      ((hf.isRandomMultiplicative.integrable p).mul_const _).const_mul c
    simp_rw [hsplit]
    rw [integral_add hz_int hrem_int, integral_const_mul, hz_mean, mul_zero, zero_add]
    calc ‖∫ ω, c * (z p ω * ((1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1)) ∂μ‖
        ≤ ∫ ω, ‖c * (z p ω * ((1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, (20 * Real.log (p : ℝ) / (p : ℝ)) ∂μ := by
          refine integral_mono hrem_int.norm (integrable_const _) fun ω ↦ ?_
          rw [norm_mul]
          have hc : ‖c‖ = Real.log (p : ℝ) := by
            simp only [c, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hlog_nn]
          rw [hc]
          calc Real.log (p : ℝ) *
                ‖z p ω * ((1 - z p ω) ^ (-2 : ℤ) * starRingEnd ℂ (1 - z p ω)⁻¹ - 1)‖
              ≤ Real.log (p : ℝ) * (20 / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left (hrem_bd ω) hlog_nn
            _ = 20 * Real.log (p : ℝ) / (p : ℝ) := by ring
      _ = 20 * Real.log (p : ℝ) / (p : ℝ) := by simp
  -- Expand ‖∑_{p ∈ S} T_p‖² = ∑_{p, q} T_p * conj(T_q) and integrate termwise
  let T : ℕ → Ω → ℂ := fun p ω ↦ d p ω * ∏ r ∈ S.erase p, a r ω
  have hT_eq : ∀ ω, steinhausProdDeriv f S t ω = ∑ p ∈ S, T p ω := fun ω ↦
    Finset.sum_congr rfl fun p _ ↦ by simp only [T, d, a, z]
  have hexpand : ∀ ω, ((‖steinhausProdDeriv f S t ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, T p ω * starRingEnd ℂ (T q ω) := fun ω ↦ by
    rw [hT_eq ω, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, _root_.map_sum,
      Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hT_meas : ∀ p ∈ S, Measurable (T p) := fun p _ ↦ by
    have hzm : ∀ r, Measurable (z r) := fun r ↦ (hf.measurable r).mul_const _
    have hdm : Measurable (d p) :=
      (measurable_const.mul (hzm p)).mul ((measurable_const.sub (hzm p)).pow_const (-2 : ℤ))
    exact hdm.mul (Finset.measurable_prod _ fun r _ ↦ (measurable_const.sub (hzm r)).inv)
  have hT_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖T p ω‖ ≤ M := fun p hp ↦ by
    refine ⟨((9 / 4 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
        (3 / 2 : ℝ) ^ (S.erase p).card, by positivity, fun ω ↦ ?_⟩
    rw [norm_mul, norm_prod]
    have hprod_le : ∏ r ∈ S.erase p, ‖a r ω‖ ≤ (3 / 2 : ℝ) ^ (S.erase p).card := by
      calc ∏ r ∈ S.erase p, ‖a r ω‖
          ≤ ∏ _r ∈ S.erase p, (3 / 2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r hr ↦
              ha_le r (Finset.mem_of_mem_erase hr) ω
        _ = (3 / 2 : ℝ) ^ (S.erase p).card := by rw [Finset.prod_const]
    exact mul_le_mul (hd_norm p hp ω) hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (by
        have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS_prime p hp).one_le)
        positivity)
  have hpair_int : ∀ p ∈ S, ∀ q ∈ S, Integrable (fun ω ↦ T p ω * starRingEnd ℂ (T q ω)) μ :=
    fun p hp q hq ↦ by
      obtain ⟨Mp, hMp, hbp⟩ := hT_bd p hp
      obtain ⟨Mq, hMq, hbq⟩ := hT_bd q hq
      refine Integrable.of_bound
        ((hT_meas p hp).mul
          (Complex.continuous_conj.measurable.comp (hT_meas q hq))).aestronglyMeasurable
        (Mp * Mq) (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hbp ω) (hbq ω) (norm_nonneg _) hMp
  -- Bound norm of each (p, q) expectation
  have hpair_norm : ∀ p ∈ S, ∀ q ∈ S,
      ‖∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ‖ ≤
        (if p = q then 400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
         else 400 * (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) *
        steinhausMeanSqSet S := fun p hp q hq ↦ by
    have hmean_ge1 : ∀ r ∈ S, (1 : ℝ) ≤ (1 - 1 / (r : ℝ))⁻¹ := fun r hr ↦ by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hS_prime r hr).two_le
      have hinv_le : 1 / (r : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hr2
      have hinv_pos : 0 < 1 / (r : ℝ) := by positivity
      exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
    have hmean_pos : ∀ r ∈ S, 0 < (1 - 1 / (r : ℝ))⁻¹ := fun r hr ↦
      lt_of_lt_of_le zero_lt_one (hmean_ge1 r hr)
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hfactor : (fun ω ↦ T p ω * starRingEnd ℂ (T p ω)) =
          fun ω ↦ ∏ r ∈ S, (if r = p then d r ω * starRingEnd ℂ (d r ω)
            else a r ω * starRingEnd ℂ (a r ω)) := funext fun ω ↦ by
        simp only [T, map_mul, map_prod]
        rw [← Finset.mul_prod_erase S _ hp]
        simp only [↓reduceIte]
        have hrest : ∏ r ∈ S.erase p, (if r = p then d r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) =
            (∏ r ∈ S.erase p, a r ω) * ∏ r ∈ S.erase p, starRingEnd ℂ (a r ω) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
        rw [hrest]; ring
      let a_fn : ℕ → ℂ → ℂ := fun r w ↦
        (1 - w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹
      let d_fn : ℕ → ℂ → ℂ := fun r w ↦
        -((Real.log (r : ℝ) : ℂ) * Complex.I) *
          (w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) *
          (1 - w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ)
      rw [hfactor, integral_prod_complex_of_iIndepFun hf.measurable hf.iIndepFun_prime hS_prime
        (g := fun r w ↦ if r = p then d_fn r w * starRingEnd ℂ (d_fn r w)
          else a_fn r w * starRingEnd ℂ (a_fn r w))]
      · rw [norm_prod, ← Finset.mul_prod_erase S _ hp]
        have hdiag_p : ‖∫ ω, (if p = p then d p ω * starRingEnd ℂ (d p ω)
            else a p ω * starRingEnd ℂ (a p ω)) ∂μ‖ ≤
            400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
          simp only [↓reduceIte]
          calc ‖∫ ω, d p ω * starRingEnd ℂ (d p ω) ∂μ‖
              ≤ ∫ ω, ‖d p ω * starRingEnd ℂ (d p ω)‖ ∂μ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ω, (400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) ∂μ := by
                have hint_dp : Integrable (fun ω ↦ ‖d p ω * starRingEnd ℂ (d p ω)‖) μ := by
                  have hzm : Measurable (z p) := (hf.measurable p).mul_const _
                  have hdm : Measurable (d p) :=
                    (measurable_const.mul hzm).mul
                      ((measurable_const.sub hzm).pow_const (-2 : ℤ))
                  refine Integrable.of_bound
                    ((hdm.mul
                      (Complex.continuous_conj.measurable.comp hdm)).norm).aestronglyMeasurable
                    (((9 / 4 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ^ 2)
                    (Eventually.of_forall fun ω ↦ ?_)
                  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, RCLike.norm_conj, ← sq]
                  exact pow_le_pow_left₀ (norm_nonneg _) (hd_norm p hp ω) 2
                refine integral_mono hint_dp (integrable_const _) fun ω ↦ ?_
                rw [norm_mul, RCLike.norm_conj, ← sq]
                have hsq := pow_le_pow_left₀ (norm_nonneg _) (hd_norm p hp ω) 2
                have hsimp : ((9 / 4 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ^ 2 =
                    (81 / 16 : ℝ) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
                  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
                rw [hsimp] at hsq
                have hnn : 0 ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by positivity
                have hrhs : 400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) =
                    400 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by ring
                linarith
            _ = 400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by simp
        have hrest_eq : ∏ r ∈ S.erase p,
            ‖∫ ω, (if r = p then d r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) ∂μ‖ =
            ∏ r ∈ S.erase p, (1 - 1 / (r : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : r ≠ p := Finset.ne_of_mem_erase hr
          have hrS : r ∈ S := Finset.mem_of_mem_erase hr
          simp only [hne, ↓reduceIte]
          have hreal : (fun ω ↦ a r ω * starRingEnd ℂ (a r ω)) =
              fun ω ↦ ((‖a r ω‖ ^ 2 : ℝ) : ℂ) := funext fun ω ↦ by
            rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          have hof : (∫ ω, ((‖a r ω‖ ^ 2 : ℝ) : ℂ) ∂μ) =
              ((∫ ω, ‖a r ω‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
          rw [hreal, hof, Complex.norm_real, Real.norm_eq_abs,
            IsSteinhausRandomMult.integral_inv_norm_sq_prime hf (hS_prime r hrS) t,
            abs_of_pos (hmean_pos r hrS)]
        rw [hrest_eq]
        have hsub_le : ∏ r ∈ S.erase p, (1 - 1 / (r : ℝ))⁻¹ ≤ steinhausMeanSqSet S := by
          rw [steinhausMeanSqSet_def, ← Finset.mul_prod_erase S _ hp]
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun r hr ↦
            (hmean_pos r (Finset.mem_of_mem_erase hr)).le) (hmean_ge1 p hp)
        exact mul_le_mul hdiag_p hsub_le (Finset.prod_nonneg fun r hr ↦
          (hmean_pos r (Finset.mem_of_mem_erase hr)).le) (by positivity)
      · intro r hr
        by_cases hrp : r = p
        · subst hrp
          have hzm : Measurable (fun w : ℂ ↦
              w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
            measurable_id.mul_const _
          have hdm : Measurable (d_fn r) :=
            (measurable_const.mul hzm).mul ((measurable_const.sub hzm).pow_const (-2 : ℤ))
          simp only [↓reduceIte]
          exact hdm.mul (Complex.continuous_conj.measurable.comp hdm)
        · have ham : Measurable (a_fn r) :=
            (measurable_const.sub (measurable_id.mul_const _)).inv
          simp only [hrp, ↓reduceIte]
          exact ham.mul (Complex.continuous_conj.measurable.comp ham)
      · intro r hr
        by_cases hrp : r = p
        · subst hrp
          refine ⟨((9 / 4 : ℝ) * Real.log (r : ℝ) / Real.sqrt (r : ℝ)) ^ 2, by positivity,
            fun ω ↦ ?_⟩
          simp only [↓reduceIte, norm_mul, RCLike.norm_conj, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hd_norm r hr ω) 2
        · refine ⟨(3 / 2 : ℝ) ^ 2, by positivity, fun ω ↦ ?_⟩
          simp only [hrp, ↓reduceIte, norm_mul, RCLike.norm_conj, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (ha_le r hr ω) 2
    · simp only [hpq, ↓reduceIte]
      have hfactor : (fun ω ↦ T p ω * starRingEnd ℂ (T q ω)) =
          fun ω ↦ ∏ r ∈ S, (if r = p then d r ω * starRingEnd ℂ (a r ω)
            else if r = q then a r ω * starRingEnd ℂ (d r ω)
            else a r ω * starRingEnd ℂ (a r ω)) := funext fun ω ↦ by
        simp only [T, map_mul, map_prod]
        have hq_mem : q ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
        have hp_mem : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
        have hrest_eq : (S.erase p).erase q = (S.erase q).erase p := Finset.erase_right_comm
        conv_rhs =>
          rw [← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase (S.erase p) _ hq_mem]
        have h1 : (if p = p then d p ω * starRingEnd ℂ (a p ω)
            else if p = q then a p ω * starRingEnd ℂ (d p ω)
            else a p ω * starRingEnd ℂ (a p ω)) = d p ω * starRingEnd ℂ (a p ω) := by simp
        have h2 : (if q = p then d q ω * starRingEnd ℂ (a q ω)
            else if q = q then a q ω * starRingEnd ℂ (d q ω)
            else a q ω * starRingEnd ℂ (a q ω)) = a q ω * starRingEnd ℂ (d q ω) := by
          simp [Ne.symm hpq]
        have h3 : ∏ r ∈ (S.erase p).erase q, (if r = p then d r ω * starRingEnd ℂ (a r ω)
              else if r = q then a r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) =
            (∏ r ∈ (S.erase p).erase q, a r ω) *
              ∏ r ∈ (S.erase p).erase q, starRingEnd ℂ (a r ω) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne_q : r ≠ q := Finset.ne_of_mem_erase hr
          have hne_p : r ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [hne_p, hne_q]
        rw [h1, h2, h3, ← Finset.mul_prod_erase (S.erase p) (fun r ↦ a r ω) hq_mem,
          ← Finset.mul_prod_erase (S.erase q) (fun r ↦ starRingEnd ℂ (a r ω)) hp_mem, hrest_eq]
        ring
      let a_fn : ℕ → ℂ → ℂ := fun r w ↦
        (1 - w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹
      let d_fn : ℕ → ℂ → ℂ := fun r w ↦
        -((Real.log (r : ℝ) : ℂ) * Complex.I) *
          (w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) *
          (1 - w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ)
      rw [hfactor, integral_prod_complex_of_iIndepFun hf.measurable hf.iIndepFun_prime hS_prime
        (g := fun r w ↦ if r = p then d_fn r w * starRingEnd ℂ (a_fn r w)
          else if r = q then a_fn r w * starRingEnd ℂ (d_fn r w)
          else a_fn r w * starRingEnd ℂ (a_fn r w))]
      · have hq_mem : q ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
        rw [norm_prod, ← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase (S.erase p) _ hq_mem]
        have hp_bd : ‖∫ ω, (if p = p then d p ω * starRingEnd ℂ (a p ω)
            else if p = q then a p ω * starRingEnd ℂ (d p ω)
            else a p ω * starRingEnd ℂ (a p ω)) ∂μ‖ ≤ 20 * Real.log (p : ℝ) / (p : ℝ) := by
          simpa using hcross_p p hp
        have hq_bd : ‖∫ ω, (if q = p then d q ω * starRingEnd ℂ (a q ω)
            else if q = q then a q ω * starRingEnd ℂ (d q ω)
            else a q ω * starRingEnd ℂ (a q ω)) ∂μ‖ ≤ 20 * Real.log (q : ℝ) / (q : ℝ) := by
          simp only [Ne.symm hpq, ↓reduceIte]
          have hconj_eq : (∫ ω, a q ω * starRingEnd ℂ (d q ω) ∂μ) =
              starRingEnd ℂ (∫ ω, d q ω * starRingEnd ℂ (a q ω) ∂μ) := by
            rw [← integral_conj]
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            simp [mul_comm]
          rw [hconj_eq, RCLike.norm_conj]
          exact hcross_p q hq
        have hrest_eq : ∏ r ∈ (S.erase p).erase q,
            ‖∫ ω, (if r = p then d r ω * starRingEnd ℂ (a r ω)
              else if r = q then a r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) ∂μ‖ =
            ∏ r ∈ (S.erase p).erase q, (1 - 1 / (r : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne_q : r ≠ q := Finset.ne_of_mem_erase hr
          have hne_p : r ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          have hrS : r ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp only [hne_p, hne_q, ↓reduceIte]
          have hreal : (fun ω ↦ a r ω * starRingEnd ℂ (a r ω)) =
              fun ω ↦ ((‖a r ω‖ ^ 2 : ℝ) : ℂ) := funext fun ω ↦ by
            rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          have hof : (∫ ω, ((‖a r ω‖ ^ 2 : ℝ) : ℂ) ∂μ) =
              ((∫ ω, ‖a r ω‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
          rw [hreal, hof, Complex.norm_real, Real.norm_eq_abs,
            IsSteinhausRandomMult.integral_inv_norm_sq_prime hf (hS_prime r hrS) t,
            abs_of_pos (hmean_pos r hrS)]
        rw [hrest_eq]
        have hsub_le : ∏ r ∈ (S.erase p).erase q, (1 - 1 / (r : ℝ))⁻¹ ≤ steinhausMeanSqSet S := by
          rw [steinhausMeanSqSet_def, ← Finset.mul_prod_erase S _ hp,
            ← Finset.mul_prod_erase (S.erase p) _ hq_mem]
          have hnn : 0 ≤ ∏ r ∈ (S.erase p).erase q, (1 - 1 / (r : ℝ))⁻¹ :=
            Finset.prod_nonneg fun r hr ↦
              (hmean_pos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).le
          have h12 : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ * (1 - 1 / (q : ℝ))⁻¹ :=
            one_le_mul_of_one_le_of_one_le (hmean_ge1 p hp) (hmean_ge1 q hq)
          nlinarith
        have hlogp : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (hS_prime p hp).one_le)
        have hlogq : 0 ≤ Real.log (q : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (hS_prime q hq).one_le)
        have hprod_pq :
            ‖∫ ω, (if p = p then d p ω * starRingEnd ℂ (a p ω)
              else if p = q then a p ω * starRingEnd ℂ (d p ω)
              else a p ω * starRingEnd ℂ (a p ω)) ∂μ‖ *
            ‖∫ ω, (if q = p then d q ω * starRingEnd ℂ (a q ω)
              else if q = q then a q ω * starRingEnd ℂ (d q ω)
              else a q ω * starRingEnd ℂ (a q ω)) ∂μ‖ ≤
            400 * (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ)) := by
          calc _ ≤ (20 * Real.log (p : ℝ) / (p : ℝ)) * (20 * Real.log (q : ℝ) / (q : ℝ)) :=
                mul_le_mul hp_bd hq_bd (norm_nonneg _) (by positivity)
            _ = 400 * (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ)) := by ring
        rw [← mul_assoc]
        exact mul_le_mul hprod_pq hsub_le
          (Finset.prod_nonneg fun r hr ↦
            (hmean_pos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).le)
          (by positivity)
      · intro r hr
        have hzm : Measurable (fun w : ℂ ↦ w * (r : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
          measurable_id.mul_const _
        have ham : Measurable (a_fn r) :=
          (measurable_const.sub hzm).inv
        have hdm : Measurable (d_fn r) :=
          (measurable_const.mul hzm).mul ((measurable_const.sub hzm).pow_const (-2 : ℤ))
        by_cases hrp : r = p
        · subst hrp
          simp only [↓reduceIte]
          exact hdm.mul (Complex.continuous_conj.measurable.comp ham)
        · by_cases hrq : r = q
          · subst hrq
            simp only [hrp, ↓reduceIte]
            exact ham.mul (Complex.continuous_conj.measurable.comp hdm)
          · simp only [hrp, hrq, ↓reduceIte]
            exact ham.mul (Complex.continuous_conj.measurable.comp ham)
      · intro r hr
        by_cases hrp : r = p
        · subst hrp
          refine ⟨((9 / 4 : ℝ) * Real.log (r : ℝ) / Real.sqrt (r : ℝ)) * (3 / 2),
            by
              have : 0 ≤ Real.log (r : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (hS_prime r hr).one_le)
              positivity,
            fun ω ↦ ?_⟩
          simp only [↓reduceIte, norm_mul, RCLike.norm_conj]
          exact mul_le_mul (hd_norm r hr ω) (ha_le r hr ω) (norm_nonneg _) (by
            have : 0 ≤ Real.log (r : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (hS_prime r hr).one_le)
            positivity)
        · by_cases hrq : r = q
          · subst hrq
            refine ⟨(3 / 2 : ℝ) * ((9 / 4 : ℝ) * Real.log (r : ℝ) / Real.sqrt (r : ℝ)),
              by
                have : 0 ≤ Real.log (r : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast (hS_prime r hr).one_le)
                positivity,
              fun ω ↦ ?_⟩
            simp only [hrp, ↓reduceIte, norm_mul, RCLike.norm_conj]
            exact mul_le_mul (ha_le r hr ω) (hd_norm r hr ω) (norm_nonneg _) (by norm_num)
          · refine ⟨(3 / 2 : ℝ) ^ 2, by positivity, fun ω ↦ ?_⟩
            simp only [hrp, hrq, ↓reduceIte, norm_mul, RCLike.norm_conj, ← sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (ha_le r hr ω) 2
  have hsum_eq : (((∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ : ℝ) : ℂ)) =
      ∑ p ∈ S, ∑ q ∈ S, ∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ := by
    have hof : (((∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ : ℝ) : ℂ)) =
        ∫ ω, ((‖steinhausProdDeriv f S t ω‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      (integral_ofReal (f := fun ω ↦ ‖steinhausProdDeriv f S t ω‖ ^ 2)).symm
    rw [hof]
    simp_rw [hexpand]
    rw [integral_finsetSum S fun p hp ↦ integrable_finsetSum S fun q hq ↦ hpair_int p hp q hq]
    exact Finset.sum_congr rfl fun p hp ↦ integral_finsetSum S fun q hq ↦ hpair_int p hp q hq
  have hnorm_lhs : ∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ =
      ‖(((∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ : ℝ) : ℂ))‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm_lhs, hsum_eq]
  calc ‖∑ p ∈ S, ∑ q ∈ S, ∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ‖
      ≤ ∑ p ∈ S, ∑ q ∈ S, ‖∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _)
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
          (if p = q then 400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
           else 400 * (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) *
          steinhausMeanSqSet S :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair_norm p hp q hq
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
          ((if p = q then 400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) else 0) +
            400 * (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) *
          steinhausMeanSqSet S := by
        have hms_nn : 0 ≤ steinhausMeanSqSet S := Finset.prod_nonneg fun r hr ↦ by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hS_prime r hr).two_le
          have : 1 / (r : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hr2
          exact inv_nonneg.mpr (by linarith)
        refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
          mul_le_mul_of_nonneg_right ?_ hms_nn
        have hlogp : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (hS_prime p hp).one_le)
        have hlogq : 0 ≤ Real.log (q : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (hS_prime q hq).one_le)
        by_cases hpq : p = q
        · simp only [hpq, ↓reduceIte]; linarith [show 0 ≤ 400 * (Real.log (q : ℝ) / (q : ℝ)) *
            (Real.log (q : ℝ) / (q : ℝ)) by positivity]
        · simp only [hpq, ↓reduceIte, zero_add, le_rfl]
    _ = (400 * ∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) +
          400 * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2) * steinhausMeanSqSet S := by
        simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
        congr 1
        have hdiag : (∑ p ∈ S, ∑ q ∈ S,
            if p = q then 400 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) else 0) =
            400 * ∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ by simp [hp]; ring
        have hoff : (∑ p ∈ S, ∑ q ∈ S,
            400 * (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) =
            400 * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hdiag, hoff]

/-- Second-moment upper bound for the derivative of a finite-prime-set Rademacher Euler product
over any finite set of primes $S$. -/
theorem IsRademacherRandomMult.integral_norm_rademacherProdDeriv_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ ≤
      (∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) +
        (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2) * rademacherMeanSqSet S := by
  classical
  have := hf.isProbabilityMeasure
  let z : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))
  let a : ℕ → Ω → ℂ := fun p ω ↦ 1 + f p ω * z p
  let d : ℕ → Ω → ℂ := fun p ω ↦ -((Real.log (p : ℝ) : ℂ) * Complex.I) * (f p ω * z p)
  let T : ℕ → Ω → ℂ := fun p ω ↦ d p ω * ∏ r ∈ S.erase p, a r ω
  have hz_norm : ∀ p ∈ S, ‖z p‖ = (Real.sqrt (p : ℝ))⁻¹ := fun p hp ↦
    norm_prime_cpow_half p (hS p hp) t
  have ha_le : ∀ p ∈ S, ∀ ω, ‖a p ω‖ ≤ 2 := fun p hp ω ↦ by
    calc ‖1 + f p ω * z p‖ ≤ ‖(1 : ℂ)‖ + ‖f p ω * z p‖ := norm_add_le _ _
      _ = 1 + (Real.sqrt (p : ℝ))⁻¹ := by
          rw [norm_one, norm_mul, hf.norm_prime (hS p hp) ω, one_mul, hz_norm p hp]
      _ ≤ 2 := by
          have : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (hS p hp).one_le))
          linarith
  have hd_norm : ∀ p ∈ S, ∀ ω, ‖d p ω‖ = Real.log (p : ℝ) / Real.sqrt (p : ℝ) := fun p hp ω ↦ by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS p hp).one_le)
    simp only [d, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog_nn, hf.norm_prime (hS p hp) ω, one_mul, hz_norm p hp, div_eq_mul_inv]
  have hcross_p : ∀ p ∈ S, ‖∫ ω, d p ω * starRingEnd ℂ (a p ω) ∂μ‖ =
      Real.log (p : ℝ) / (p : ℝ) := fun p hp ↦ by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS p hp).one_le)
    have hpt : ∀ ω, d p ω * starRingEnd ℂ (a p ω) =
        -((Real.log (p : ℝ) : ℂ) * Complex.I) * (f p ω * z p + z p * starRingEnd ℂ (z p)) :=
      fun ω ↦ by
        simp only [d, a, map_add, map_one, map_mul, hf.conj_eq_self p ω]
        have hsq : f p ω * f p ω = 1 := by
          simpa [sq] using hf.sq_prime (hS p hp) ω
        calc -((Real.log (p : ℝ) : ℂ) * Complex.I) * (f p ω * z p) *
              (1 + f p ω * starRingEnd ℂ (z p))
            = -((Real.log (p : ℝ) : ℂ) * Complex.I) *
                (f p ω * z p + (f p ω * f p ω) * (z p * starRingEnd ℂ (z p))) := by ring
          _ = -((Real.log (p : ℝ) : ℂ) * Complex.I) *
              (f p ω * z p + z p * starRingEnd ℂ (z p)) := by
              rw [hsq, one_mul]
    simp_rw [hpt]
    rw [integral_const_mul, integral_add ((hf.isRandomMultiplicative.integrable p).mul_const _)
      (integrable_const _), integral_mul_const, hf.integral_prime_eq_zero (hS p hp), zero_mul,
      zero_add, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, norm_mul, norm_neg,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      RCLike.norm_conj, hz_norm p hp, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      div_eq_mul_inv]
  have hexpand : ∀ ω, ((‖rademacherProdDeriv f S t ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, T p ω * starRingEnd ℂ (T q ω) := fun ω ↦ by
    have hT_eq : rademacherProdDeriv f S t ω = ∑ p ∈ S, T p ω :=
      Finset.sum_congr rfl fun p _ ↦ by simp only [T, d, a, z]
    rw [hT_eq]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, _root_.map_sum,
      Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hT_meas : ∀ p ∈ S, Measurable (T p) := fun p _ ↦
    (measurable_const.mul ((hf.measurable p).mul_const _)).mul
      (Finset.measurable_prod _ fun r _ ↦ measurable_const.add ((hf.measurable r).mul_const _))
  have hT_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖T p ω‖ ≤ M := fun p hp ↦ by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS p hp).one_le)
    refine ⟨(Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (2 : ℝ) ^ (S.erase p).card,
      by positivity, fun ω ↦ ?_⟩
    rw [norm_mul, norm_prod, hd_norm p hp ω]
    have hprod_le : ∏ r ∈ S.erase p, ‖a r ω‖ ≤ (2 : ℝ) ^ (S.erase p).card := by
      calc ∏ r ∈ S.erase p, ‖a r ω‖
          ≤ ∏ _r ∈ S.erase p, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r hr ↦
              ha_le r (Finset.mem_of_mem_erase hr) ω
        _ = (2 : ℝ) ^ (S.erase p).card := by simp
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hpair_int : ∀ p ∈ S, ∀ q ∈ S, Integrable (fun ω ↦ T p ω * starRingEnd ℂ (T q ω)) μ :=
    fun p hp q hq ↦ by
      obtain ⟨Mp, hMp, hbp⟩ := hT_bd p hp
      obtain ⟨Mq, hMq, hbq⟩ := hT_bd q hq
      refine Integrable.of_bound
        ((hT_meas p hp).mul
          (Complex.continuous_conj.measurable.comp (hT_meas q hq))).aestronglyMeasurable
        (Mp * Mq) (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hbp ω) (hbq ω) (norm_nonneg _) hMp
  have hpair_norm : ∀ p ∈ S, ∀ q ∈ S,
      ‖∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ‖ ≤
        (if p = q then (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
         else (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) *
        rademacherMeanSqSet S := fun p hp q hq ↦ by
    have hmean_ge1 : ∀ r ∈ S, (1 : ℝ) ≤ 1 + 1 / (r : ℝ) := fun r _ ↦ by
      linarith [show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hfactor : (fun ω ↦ T p ω * starRingEnd ℂ (T p ω)) =
          fun ω ↦ ∏ r ∈ S, (if r = p then d r ω * starRingEnd ℂ (d r ω)
            else a r ω * starRingEnd ℂ (a r ω)) := funext fun ω ↦ by
        simp only [T, map_mul, map_prod]
        rw [← Finset.mul_prod_erase S _ hp]
        simp only [↓reduceIte]
        have hrest : ∏ r ∈ S.erase p, (if r = p then d r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) =
            (∏ r ∈ S.erase p, a r ω) * ∏ r ∈ S.erase p, starRingEnd ℂ (a r ω) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
        rw [hrest]; ring
      rw [hfactor, integral_prod_complex_of_iIndepFun hf.measurable hf.iIndepFun_prime hS
        (g := fun r w ↦ if r = p then
            (-((Real.log (r : ℝ) : ℂ) * Complex.I) * (w * z r)) *
              starRingEnd ℂ (-((Real.log (r : ℝ) : ℂ) * Complex.I) * (w * z r))
          else (1 + w * z r) * starRingEnd ℂ (1 + w * z r))]
      · rw [norm_prod, ← Finset.mul_prod_erase S _ hp]
        have hdiag_p : ‖∫ ω, (if p = p then d p ω * starRingEnd ℂ (d p ω)
            else a p ω * starRingEnd ℂ (a p ω)) ∂μ‖ = (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
          simp only [↓reduceIte]
          have hconst : ∀ ω, d p ω * starRingEnd ℂ (d p ω) =
              (((Real.log (p : ℝ)) ^ 2 / (p : ℝ) : ℝ) : ℂ) := fun ω ↦ by
            rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
              hd_norm p hp ω, div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          simp_rw [hconst]
          rw [integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ))]
        have hrest_eq : ∏ r ∈ S.erase p,
            ‖∫ ω, (if r = p then d r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) ∂μ‖ =
            ∏ r ∈ S.erase p, (1 + 1 / (r : ℝ)) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : r ≠ p := Finset.ne_of_mem_erase hr
          have hrS : r ∈ S := Finset.mem_of_mem_erase hr
          simp only [hne, ↓reduceIte]
          have hreal : (fun ω ↦ a r ω * starRingEnd ℂ (a r ω)) =
              fun ω ↦ ((‖a r ω‖ ^ 2 : ℝ) : ℂ) := funext fun ω ↦ by
            rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          have hof : (∫ ω, ((‖a r ω‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ ω, ‖a r ω‖ ^ 2 ∂μ : ℝ) : ℂ) :=
            integral_ofReal
          rw [hreal, hof, Complex.norm_real, Real.norm_eq_abs,
            IsRademacherRandomMult.integral_norm_sq_prime hf (hS r hrS) t,
            abs_of_pos (by positivity)]
        rw [hdiag_p, hrest_eq]
        have hsub_le : ∏ r ∈ S.erase p, (1 + 1 / (r : ℝ)) ≤ rademacherMeanSqSet S := by
          rw [rademacherMeanSqSet_def, ← Finset.mul_prod_erase S _ hp]
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun r _ ↦ by positivity) (hmean_ge1 p hp)
        exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
      · intro r _
        by_cases hrp : r = p
        · subst hrp
          have hdm : Measurable (fun w : ℂ ↦
              -((Real.log (r : ℝ) : ℂ) * Complex.I) * (w * z r)) :=
            measurable_const.mul (measurable_id.mul_const _)
          simp only [↓reduceIte]
          exact hdm.mul (Complex.continuous_conj.measurable.comp hdm)
        · have ham : Measurable (fun w : ℂ ↦ 1 + w * z r) :=
            measurable_const.add (measurable_id.mul_const _)
          simp only [hrp, ↓reduceIte]
          exact ham.mul (Complex.continuous_conj.measurable.comp ham)
      · intro r hr
        by_cases hrp : r = p
        · subst hrp
          refine ⟨(Real.log (r : ℝ)) ^ 2 / (r : ℝ), by positivity, fun ω ↦ ?_⟩
          simp only [↓reduceIte]
          change ‖d r ω * starRingEnd ℂ (d r ω)‖ ≤ _
          rw [norm_mul, RCLike.norm_conj, hd_norm r hr ω, ← sq, div_pow,
            Real.sq_sqrt (Nat.cast_nonneg r)]
        · refine ⟨4, by norm_num, fun ω ↦ ?_⟩
          simp only [hrp, ↓reduceIte, norm_mul, RCLike.norm_conj, ← sq]
          have := ha_le r hr ω
          nlinarith [norm_nonneg (a r ω)]
    · simp only [hpq, ↓reduceIte]
      have hfactor : (fun ω ↦ T p ω * starRingEnd ℂ (T q ω)) =
          fun ω ↦ ∏ r ∈ S, (if r = p then d r ω * starRingEnd ℂ (a r ω)
            else if r = q then a r ω * starRingEnd ℂ (d r ω)
            else a r ω * starRingEnd ℂ (a r ω)) := funext fun ω ↦ by
        simp only [T, map_mul, map_prod]
        have hq_mem : q ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
        have hp_mem : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
        have hrest_eq : (S.erase p).erase q = (S.erase q).erase p := Finset.erase_right_comm
        conv_rhs =>
          rw [← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase (S.erase p) _ hq_mem]
        have h1 : (if p = p then d p ω * starRingEnd ℂ (a p ω)
            else if p = q then a p ω * starRingEnd ℂ (d p ω)
            else a p ω * starRingEnd ℂ (a p ω)) = d p ω * starRingEnd ℂ (a p ω) := by simp
        have h2 : (if q = p then d q ω * starRingEnd ℂ (a q ω)
            else if q = q then a q ω * starRingEnd ℂ (d q ω)
            else a q ω * starRingEnd ℂ (a q ω)) = a q ω * starRingEnd ℂ (d q ω) := by
          simp [Ne.symm hpq]
        have h3 : ∏ r ∈ (S.erase p).erase q, (if r = p then d r ω * starRingEnd ℂ (a r ω)
              else if r = q then a r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) =
            (∏ r ∈ (S.erase p).erase q, a r ω) *
              ∏ r ∈ (S.erase p).erase q, starRingEnd ℂ (a r ω) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne_q : r ≠ q := Finset.ne_of_mem_erase hr
          have hne_p : r ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [hne_p, hne_q]
        rw [h1, h2, h3, ← Finset.mul_prod_erase (S.erase p) (fun r ↦ a r ω) hq_mem,
          ← Finset.mul_prod_erase (S.erase q) (fun r ↦ starRingEnd ℂ (a r ω)) hp_mem, hrest_eq]
        ring
      rw [hfactor, integral_prod_complex_of_iIndepFun hf.measurable hf.iIndepFun_prime hS
        (g := fun r w ↦ if r = p then
            (-((Real.log (r : ℝ) : ℂ) * Complex.I) * (w * z r)) * starRingEnd ℂ (1 + w * z r)
          else if r = q then
            (1 + w * z r) * starRingEnd ℂ (-((Real.log (r : ℝ) : ℂ) * Complex.I) * (w * z r))
          else (1 + w * z r) * starRingEnd ℂ (1 + w * z r))]
      · have hq_mem : q ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
        rw [norm_prod, ← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase (S.erase p) _ hq_mem]
        have hp_eq : ‖∫ ω, (if p = p then d p ω * starRingEnd ℂ (a p ω)
            else if p = q then a p ω * starRingEnd ℂ (d p ω)
            else a p ω * starRingEnd ℂ (a p ω)) ∂μ‖ = Real.log (p : ℝ) / (p : ℝ) := by
          simpa using hcross_p p hp
        have hq_eq : ‖∫ ω, (if q = p then d q ω * starRingEnd ℂ (a q ω)
            else if q = q then a q ω * starRingEnd ℂ (d q ω)
            else a q ω * starRingEnd ℂ (a q ω)) ∂μ‖ = Real.log (q : ℝ) / (q : ℝ) := by
          simp only [Ne.symm hpq, ↓reduceIte]
          have hconj_eq : (∫ ω, a q ω * starRingEnd ℂ (d q ω) ∂μ) =
              starRingEnd ℂ (∫ ω, d q ω * starRingEnd ℂ (a q ω) ∂μ) := by
            rw [← integral_conj]
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            simp [mul_comm]
          rw [hconj_eq, RCLike.norm_conj]
          exact hcross_p q hq
        have hrest_eq : ∏ r ∈ (S.erase p).erase q,
            ‖∫ ω, (if r = p then d r ω * starRingEnd ℂ (a r ω)
              else if r = q then a r ω * starRingEnd ℂ (d r ω)
              else a r ω * starRingEnd ℂ (a r ω)) ∂μ‖ =
            ∏ r ∈ (S.erase p).erase q, (1 + 1 / (r : ℝ)) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne_q : r ≠ q := Finset.ne_of_mem_erase hr
          have hne_p : r ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          have hrS : r ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp only [hne_p, hne_q, ↓reduceIte]
          have hreal : (fun ω ↦ a r ω * starRingEnd ℂ (a r ω)) =
              fun ω ↦ ((‖a r ω‖ ^ 2 : ℝ) : ℂ) := funext fun ω ↦ by
            rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          have hof : (∫ ω, ((‖a r ω‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ ω, ‖a r ω‖ ^ 2 ∂μ : ℝ) : ℂ) :=
            integral_ofReal
          rw [hreal, hof, Complex.norm_real, Real.norm_eq_abs,
            IsRademacherRandomMult.integral_norm_sq_prime hf (hS r hrS) t,
            abs_of_pos (by positivity)]
        rw [hp_eq, hq_eq, hrest_eq, ← mul_assoc]
        have hsub_le : ∏ r ∈ (S.erase p).erase q, (1 + 1 / (r : ℝ)) ≤ rademacherMeanSqSet S := by
          rw [rademacherMeanSqSet_def, ← Finset.mul_prod_erase S _ hp,
            ← Finset.mul_prod_erase (S.erase p) _ hq_mem]
          have hnn : 0 ≤ ∏ r ∈ (S.erase p).erase q, (1 + 1 / (r : ℝ)) :=
            Finset.prod_nonneg fun r _ ↦ by positivity
          have h12 : 1 ≤ (1 + 1 / (p : ℝ)) * (1 + 1 / (q : ℝ)) :=
            one_le_mul_of_one_le_of_one_le (hmean_ge1 p hp) (hmean_ge1 q hq)
          nlinarith
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS p hp).one_le)
        have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (hS q hq).one_le)
        exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
      · intro r _
        have ham : Measurable (fun w : ℂ ↦ 1 + w * z r) :=
          measurable_const.add (measurable_id.mul_const _)
        have hdm : Measurable (fun w : ℂ ↦
            -((Real.log (r : ℝ) : ℂ) * Complex.I) * (w * z r)) :=
          measurable_const.mul (measurable_id.mul_const _)
        by_cases hrp : r = p
        · subst hrp
          simp only [↓reduceIte]
          exact hdm.mul (Complex.continuous_conj.measurable.comp ham)
        · by_cases hrq : r = q
          · subst hrq
            simp only [hrp, ↓reduceIte]
            exact ham.mul (Complex.continuous_conj.measurable.comp hdm)
          · simp only [hrp, hrq, ↓reduceIte]
            exact ham.mul (Complex.continuous_conj.measurable.comp ham)
      · intro r hr
        have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (hS r hr).one_le)
        by_cases hrp : r = p
        · subst hrp
          refine ⟨(Real.log (r : ℝ) / Real.sqrt (r : ℝ)) * 2, by positivity, fun ω ↦ ?_⟩
          simp only [↓reduceIte]
          change ‖d r ω * starRingEnd ℂ (a r ω)‖ ≤ _
          rw [norm_mul, RCLike.norm_conj, hd_norm r hr ω]
          exact mul_le_mul_of_nonneg_left (ha_le r hr ω) (by positivity)
        · by_cases hrq : r = q
          · subst hrq
            refine ⟨2 * (Real.log (r : ℝ) / Real.sqrt (r : ℝ)), by positivity, fun ω ↦ ?_⟩
            simp only [hrp, ↓reduceIte]
            change ‖a r ω * starRingEnd ℂ (d r ω)‖ ≤ _
            rw [norm_mul, RCLike.norm_conj, hd_norm r hr ω]
            exact mul_le_mul_of_nonneg_right (ha_le r hr ω) (by positivity)
          · refine ⟨4, by norm_num, fun ω ↦ ?_⟩
            simp only [hrp, hrq, ↓reduceIte, norm_mul, RCLike.norm_conj, ← sq]
            have := ha_le r hr ω
            nlinarith [norm_nonneg (a r ω)]
  have hsum_eq : (((∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ : ℝ) : ℂ)) =
      ∑ p ∈ S, ∑ q ∈ S, ∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ := by
    have hof : (((∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ : ℝ) : ℂ)) =
        ∫ ω, ((‖rademacherProdDeriv f S t ω‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      (integral_ofReal (f := fun ω ↦ ‖rademacherProdDeriv f S t ω‖ ^ 2)).symm
    rw [hof]
    simp_rw [hexpand]
    rw [integral_finsetSum S fun p hp ↦ integrable_finsetSum S fun q hq ↦ hpair_int p hp q hq]
    exact Finset.sum_congr rfl fun p hp ↦ integral_finsetSum S fun q hq ↦ hpair_int p hp q hq
  have hnorm_lhs : ∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ =
      ‖(((∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ : ℝ) : ℂ))‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm_lhs, hsum_eq]
  calc ‖∑ p ∈ S, ∑ q ∈ S, ∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ‖
      ≤ ∑ p ∈ S, ∑ q ∈ S, ‖∫ ω, T p ω * starRingEnd ℂ (T q ω) ∂μ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _)
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
          (if p = q then (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
           else (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) *
          rademacherMeanSqSet S :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair_norm p hp q hq
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
          ((if p = q then (Real.log (p : ℝ)) ^ 2 / (p : ℝ) else 0) +
            (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) *
          rademacherMeanSqSet S := by
        have hms_nn : 0 ≤ rademacherMeanSqSet S := by
          exact Finset.prod_nonneg fun r _ ↦ by positivity
        refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
          mul_le_mul_of_nonneg_right ?_ hms_nn
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS p hp).one_le)
        have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (hS q hq).one_le)
        by_cases hpq : p = q
        · simp only [hpq, ↓reduceIte]
          have hnn : 0 ≤ (Real.log (q : ℝ) / (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ)) := by
            positivity
          linarith
        · simp only [hpq, ↓reduceIte, zero_add, le_rfl]
    _ = (∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) +
          (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2) * rademacherMeanSqSet S := by
        simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
        congr 1
        have hdiag : (∑ p ∈ S, ∑ q ∈ S, if p = q then (Real.log (p : ℝ)) ^ 2 / (p : ℝ) else 0) =
            ∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [hp]
        have hoff : (∑ p ∈ S, ∑ q ∈ S,
            (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) =
            (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        rw [hdiag, hoff]

end PaperLib.RandomMultiplicative

end

end
