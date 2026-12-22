module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringRH
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StechkinZeroFree
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Master Explicit Upper Bound for Chebyshev's `ψ(x) / x - 1`

This module combines the unconditional smoothed explicit formula `explicit_formula_psi_upper`,
the verified Riemann Hypothesis up to `T = 671` (`TuringRH`), the explicit Stechkin zero-free
region (`StechkinZeroFree`), and Backlund's explicit zero-counting bound (`BacklundZeroCount`)
via a layer-cake bound on `∑_{|Im ρ| > T₀} |Im ρ|⁻⁴` to establish the master explicit upper
bound `Complex.psi_div_x_sub_one_le`, together with fixed-point exponential/logarithm certification
helpers built on `ZetaFixedPoint.expNegSplit`.
-/

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Complex

/-! ### 1. Fixed-Point Exponential and Logarithm Helpers -/

public section

/-- Upper bound `exp (-n / fpS) ≤ (expNegSplit n + 25) / fpS` from `ZetaFixedPoint`. -/
theorem exp_neg_le_of_expNegSplit (n : ℕ) :
    Real.exp (-((n : ℝ) / (fpS : ℝ))) ≤ ((expNegSplit n + 25 : ℤ) : ℝ) / (fpS : ℝ) := by
  have h := abs_le.mp (abs_fpVal_expNegSplit_sub_le n)
  rw [fpVal_def] at h
  push_cast
  rw [add_div]
  linarith

/-- Lower bound `(expNegSplit n - 25) / fpS ≤ exp (-n / fpS)` from `ZetaFixedPoint`. -/
theorem expNegSplit_sub_le_exp_neg (n : ℕ) :
    ((expNegSplit n - 25 : ℤ) : ℝ) / (fpS : ℝ) ≤ Real.exp (-((n : ℝ) / (fpS : ℝ))) := by
  have h := abs_le.mp (abs_fpVal_expNegSplit_sub_le n)
  rw [fpVal_def] at h
  push_cast
  rw [sub_div]
  linarith

/-- Upper bound `log y ≤ n / fpS` certified by `y * (expNegSplit n + 25) / fpS ≤ 1`. -/
theorem log_le_of_expNegSplit {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hcert : y * (((expNegSplit n + 25 : ℤ) : ℝ) / (fpS : ℝ)) ≤ 1) :
    Real.log y ≤ (n : ℝ) / (fpS : ℝ) := by
  rw [Real.log_le_iff_le_exp hy]
  have hexp := exp_neg_le_of_expNegSplit n
  have hmul : y * Real.exp (-((n : ℝ) / (fpS : ℝ))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hexp hy.le).trans hcert
  have hpos := Real.exp_pos ((n : ℝ) / (fpS : ℝ))
  calc y = y * Real.exp (-((n : ℝ) / (fpS : ℝ))) * Real.exp ((n : ℝ) / (fpS : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((n : ℝ) / (fpS : ℝ)) := by gcongr
    _ = Real.exp ((n : ℝ) / (fpS : ℝ)) := one_mul _

/-- Lower bound `n / fpS ≤ log y` certified by `1 ≤ y * (expNegSplit n - 25) / fpS`. -/
theorem le_log_of_expNegSplit {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hcert : 1 ≤ y * (((expNegSplit n - 25 : ℤ) : ℝ) / (fpS : ℝ))) :
    (n : ℝ) / (fpS : ℝ) ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le hy]
  have hexp := expNegSplit_sub_le_exp_neg n
  have hmul : 1 ≤ y * Real.exp (-((n : ℝ) / (fpS : ℝ))) :=
    hcert.trans (mul_le_mul_of_nonneg_left hexp hy.le)
  have hpos := Real.exp_pos ((n : ℝ) / (fpS : ℝ))
  calc Real.exp ((n : ℝ) / (fpS : ℝ))
      = 1 * Real.exp ((n : ℝ) / (fpS : ℝ)) := (one_mul _).symm
    _ ≤ (y * Real.exp (-((n : ℝ) / (fpS : ℝ)))) * Real.exp ((n : ℝ) / (fpS : ℝ)) := by gcongr
    _ = y := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end

/-! ### 2. Layer-Cake Bounds on `∑_{|Im ρ| > T₀} |Im ρ|⁻⁴` -/

private lemma summable_inv_abs_im_pow_four :
    Summable (fun i : ZetaZeroIdx ↦ (|(zetaZeroVal i).im|⁻¹ : ℝ) ^ 4) := by
  have hsum4 := summable_zetaZeroVal_norm_rpow (p := 4) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) (hsum4.mul_left 2)
  have h14 := fourteen_lt_abs_im_zetaZeroVal i
  have hstrip := zetaZeroVal_mem_criticalStrip i
  have hpos_im : 0 < |(zetaZeroVal i).im| := by linarith
  have hpos_n : 0 < ‖zetaZeroVal i‖ := lt_of_lt_of_le hpos_im (Complex.abs_im_le_norm _)
  have h2 : ‖zetaZeroVal i‖ ^ 4 ≤ 2 * |(zetaZeroVal i).im| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Complex.sq_norm, Complex.normSq_apply,
      sq_abs]
    have hre1 : (zetaZeroVal i).re ^ 2 ≤ 1 := by nlinarith [hstrip.1, hstrip.2.1]
    have him2 : 196 ≤ (zetaZeroVal i).im ^ 2 := by
      have hsq : 196 ≤ |(zetaZeroVal i).im| ^ 2 := by nlinarith
      rwa [sq_abs] at hsq
    nlinarith
  rw [inv_pow, Real.rpow_neg hpos_n.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma tail4_pos_core {T0 c0 : ℝ} (hT0 : 671 ≤ T0)
    (hcnt : ∀ t : ℝ, T0 < t →
      ((zetaZeroCount t : ℝ) - (zetaZeroCount T0 : ℝ)) ≤
        (riemannVonMangoldtMain t - riemannVonMangoldtMain T0) + 5 * Real.log t + c0) :
    ∑' i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im},
        ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 ≤
      (1 / (6 * Real.pi * T0 ^ 3)) *
        (Real.log (T0 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
      (5 * Real.log T0 + 5 / 4 + c0) / T0 ^ 4 := by
  have hT0_pos : 0 < T0 := by linarith
  have hK_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hsumm : Summable (fun i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im} ↦
      ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4) := by
    refine (summable_inv_abs_im_pow_four.comp_injective Subtype.val_injective).congr fun i ↦ ?_
    rw [Function.comp_apply, abs_of_pos (lt_trans hT0_pos i.property)]
  refine hsumm.tsum_le_of_sum_le fun S ↦ ?_
  let K : ℝ := 2 * Real.pi * Real.exp 1
  let M0 : ℝ := (T0 / (2 * Real.pi)) * Real.log (T0 / K)
  let G : ℝ → ℝ := fun t ↦
    -(1 / (2 * Real.pi)) * ((4 / 3) * t ^ (-(3 : ℝ)) * Real.log (t / K) +
      (4 / 9) * t ^ (-(3 : ℝ))) +
    (M0 - c0 - 5 * Real.log t - 5 / 4) * t ^ (-(4 : ℝ))
  let g : ℝ → ℝ := fun t ↦
    4 * t ^ (-(5 : ℝ)) *
      ((riemannVonMangoldtMain t - riemannVonMangoldtMain T0) + 5 * Real.log t + c0)
  have hG_deriv : ∀ t : ℝ, T0 ≤ t → HasDerivAt G (g t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT0_pos ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hlog_t : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_ne
    have hlog_div : HasDerivAt (fun y : ℝ ↦ Real.log (y / K)) t⁻¹ t := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y / K) (1 / K) t := (hasDerivAt_id t).div_const K
      have h2 := (Real.hasDerivAt_log (div_ne_zero ht_ne hK_pos.ne')).comp t h1
      refine h2.congr_deriv ?_
      simp only [K]; field_simp [ht_ne, hK_pos.ne']
    have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ (-(3 : ℝ))) (-(3 : ℝ) * t ^ (-(3 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_ne)
    have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ (-(4 : ℝ))) (-(4 : ℝ) * t ^ (-(4 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_ne)
    have hA1 : HasDerivAt (fun y : ℝ ↦ (4 / 3) * y ^ (-(3 : ℝ)) * Real.log (y / K))
        (((4 / 3) * (-(3 : ℝ) * t ^ (-(3 : ℝ) - 1))) * Real.log (t / K) +
          ((4 / 3) * t ^ (-(3 : ℝ))) * t⁻¹) t :=
      (hp3.const_mul (4 / 3)).mul hlog_div
    have hA2 : HasDerivAt (fun y : ℝ ↦ (4 / 9) * y ^ (-(3 : ℝ)))
        ((4 / 9) * (-(3 : ℝ) * t ^ (-(3 : ℝ) - 1))) t :=
      hp3.const_mul (4 / 9)
    have hA : HasDerivAt (fun y : ℝ ↦ -(1 / (2 * Real.pi)) *
        ((4 / 3) * y ^ (-(3 : ℝ)) * Real.log (y / K) + (4 / 9) * y ^ (-(3 : ℝ))))
        (-(1 / (2 * Real.pi)) *
          ((((4 / 3) * (-(3 : ℝ) * t ^ (-(3 : ℝ) - 1))) * Real.log (t / K) +
            ((4 / 3) * t ^ (-(3 : ℝ))) * t⁻¹) +
           (4 / 9) * (-(3 : ℝ) * t ^ (-(3 : ℝ) - 1)))) t :=
      (hA1.add hA2).const_mul (-(1 / (2 * Real.pi)))
    have hB1 : HasDerivAt (fun y : ℝ ↦ M0 - c0 - 5 * Real.log y - 5 / 4) (-(5 * t⁻¹)) t := by
      have h1 : HasDerivAt (fun y : ℝ ↦ M0 - c0 - 5 * Real.log y) (0 - 5 * t⁻¹) t :=
        (hasDerivAt_const t (M0 - c0)).sub (hlog_t.const_mul 5)
      simpa using h1.sub_const (5 / 4)
    have hB : HasDerivAt (fun y : ℝ ↦ (M0 - c0 - 5 * Real.log y - 5 / 4) * y ^ (-(4 : ℝ)))
        (-(5 * t⁻¹) * t ^ (-(4 : ℝ)) +
          (M0 - c0 - 5 * Real.log t - 5 / 4) * (-(4 : ℝ) * t ^ (-(4 : ℝ) - 1))) t :=
      hB1.mul hp4
    refine (hA.add hB).congr_deriv ?_
    have hr3 : t ^ (-(3 : ℝ)) = t ^ (-(5 : ℝ)) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; norm_num
    have hr4 : t ^ (-(3 : ℝ) - 1) = t ^ (-(5 : ℝ)) * t := by
      rw [show -(3 : ℝ) - 1 = -(5 : ℝ) + 1 by norm_num, Real.rpow_add ht_pos, Real.rpow_one]
    have hr4' : t ^ (-(4 : ℝ)) = t ^ (-(5 : ℝ)) * t := by
      rw [show -(4 : ℝ) = -(5 : ℝ) + 1 by norm_num, Real.rpow_add ht_pos, Real.rpow_one]
    have hr5 : t ^ (-(4 : ℝ) - 1) = t ^ (-(5 : ℝ)) := by norm_num
    simp only [g, riemannVonMangoldtMain_eq, M0, K]
    rw [hr3, hr4, hr4', hr5]
    field_simp [ht_ne, Real.pi_ne_zero]
    ring
  have hg_cont : ∀ R : ℝ, T0 ≤ R → ContinuousOn g (uIcc T0 R) := by
    intro R hR t ht
    rw [uIcc_of_le hR] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT0_pos ht.1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have h1 : ContinuousAt (fun y : ℝ ↦ 4 * y ^ (-(5 : ℝ))) t :=
      continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht_ne))
    have h2 : ContinuousAt riemannVonMangoldtMain t := by
      have heq : riemannVonMangoldtMain = fun y : ℝ ↦
          (y / (2 * Real.pi)) * Real.log (y / K) + 7 / 8 :=
        funext fun y ↦ riemannVonMangoldtMain_eq y
      rw [heq]
      have hdiv : ContinuousAt (fun y : ℝ ↦ y / K) t := continuousAt_id.div_const K
      have hlogK : ContinuousAt (fun y : ℝ ↦ Real.log (y / K)) t :=
        hdiv.log (div_ne_zero ht_ne hK_pos.ne')
      exact ((continuousAt_id.div_const _).mul hlogK).add continuousAt_const
    exact (h1.mul (((h2.sub continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log ht_ne))).add
        continuousAt_const)).continuousWithinAt
  have hS_bound : ∀ R : ℝ, (∀ i ∈ S, (zetaZeroVal i.val).im < R) → T0 < R →
      ∑ i ∈ S, (((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 - R⁻¹ ^ 4) ≤ G R - G T0 := by
    intro R hSR hT0R
    have hpiece : ∀ i ∈ S,
        ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 - R⁻¹ ^ 4 =
          ∫ t in T0..R, if (zetaZeroVal i.val).im < t then 4 * t ^ (-(5 : ℝ)) else 0 := by
      intro i hi
      set γ : ℝ := (zetaZeroVal i.val).im
      have hT0γ : T0 < γ := i.property
      have hγR : γ < R := hSR i hi
      have hγ_pos : 0 < γ := lt_trans hT0_pos hT0γ
      have hR_pos : 0 < R := lt_trans hγ_pos hγR
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ if γ < t then 4 * t ^ (-(5 : ℝ)) else 0)
          volume T0 γ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0γ.le]
        exact (integrableOn_const (C := (0 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun t ht ↦ by simp only [not_lt.mpr ht.2, ↓reduceIte]) measurableSet_Ioc
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ if γ < t then 4 * t ^ (-(5 : ℝ)) else 0)
          volume γ R := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hγR.le]
        have hc : ContinuousOn (fun t : ℝ ↦ 4 * t ^ (-(5 : ℝ))) (Icc γ R) := fun t ht ↦
          (continuousAt_const.mul (Real.continuousAt_rpow_const t _
            (Or.inl (lt_of_lt_of_le hγ_pos ht.1).ne'))).continuousWithinAt
        exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun t ht ↦ by simp only [ht.1, ↓reduceIte]) measurableSet_Ioc
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hz1 : ∫ t in T0..γ, (if γ < t then 4 * t ^ (-(5 : ℝ)) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hT0γ.le]
        have heq : ∫ t in Ioc T0 γ, (if γ < t then 4 * t ^ (-(5 : ℝ)) else 0) =
            ∫ _ in Ioc T0 γ, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc
            (fun t ht ↦ by simp only [not_lt.mpr ht.2, ↓reduceIte])
        rw [heq, integral_zero]
      have hz2 : ∫ t in γ..R, (if γ < t then 4 * t ^ (-(5 : ℝ)) else 0) =
          ∫ t in γ..R, 4 * t ^ (-(5 : ℝ)) := by
        rw [intervalIntegral.integral_of_le hγR.le, intervalIntegral.integral_of_le hγR.le]
        exact setIntegral_congr_fun measurableSet_Ioc
          (fun t ht ↦ by simp only [ht.1, ↓reduceIte])
      rw [hz1, zero_add, hz2]
      have hFTC : ∫ t in γ..R, 4 * t ^ (-(5 : ℝ)) = (-R ^ (-(4 : ℝ))) - (-γ ^ (-(4 : ℝ))) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ -t ^ (-(4 : ℝ))) (fun t ht ↦ ?_) ?_
        · rw [uIcc_of_le hγR.le] at ht
          have ht_ne : t ≠ 0 := (lt_of_lt_of_le hγ_pos ht.1).ne'
          refine (Real.hasDerivAt_rpow_const (p := -(4 : ℝ)) (Or.inl ht_ne)).neg.congr_deriv ?_
          norm_num
        · refine (ContinuousOn.intervalIntegrable fun t ht ↦ ?_)
          rw [uIcc_of_le hγR.le] at ht
          exact (continuousAt_const.mul (Real.continuousAt_rpow_const t _
            (Or.inl (lt_of_lt_of_le hγ_pos ht.1).ne'))).continuousWithinAt
      rw [hFTC, Real.rpow_neg hR_pos.le, Real.rpow_neg hγ_pos.le,
        show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow]
      ring
    have hint_i : ∀ i ∈ S,
        IntervalIntegrable
          (fun t : ℝ ↦ if (zetaZeroVal i.val).im < t then 4 * t ^ (-(5 : ℝ)) else 0)
          volume T0 R := by
      intro i hi
      set γ : ℝ := (zetaZeroVal i.val).im
      have hT0γ : T0 < γ := i.property
      have hγR : γ < R := hSR i hi
      have hγ_pos : 0 < γ := lt_trans hT0_pos hT0γ
      refine IntervalIntegrable.trans (b := γ) ?_ ?_
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0γ.le]
        exact (integrableOn_const (C := (0 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun t ht ↦ by simp only [not_lt.mpr ht.2, ↓reduceIte]) measurableSet_Ioc
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hγR.le]
        have hc : ContinuousOn (fun t : ℝ ↦ 4 * t ^ (-(5 : ℝ))) (Icc γ R) := fun t ht ↦
          (continuousAt_const.mul (Real.continuousAt_rpow_const t _
            (Or.inl (lt_of_lt_of_le hγ_pos ht.1).ne'))).continuousWithinAt
        exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun t ht ↦ by simp only [ht.1, ↓reduceIte]) measurableSet_Ioc
    calc ∑ i ∈ S, (((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 - R⁻¹ ^ 4)
        = ∑ i ∈ S, ∫ t in T0..R,
            if (zetaZeroVal i.val).im < t then 4 * t ^ (-(5 : ℝ)) else 0 :=
          Finset.sum_congr rfl hpiece
      _ = ∫ t in T0..R, ∑ i ∈ S,
            if (zetaZeroVal i.val).im < t then 4 * t ^ (-(5 : ℝ)) else 0 :=
          (intervalIntegral.integral_finsetSum hint_i).symm
      _ ≤ ∫ t in T0..R, g t := by
          rw [intervalIntegral.integral_of_le hT0R.le, intervalIntegral.integral_of_le hT0R.le]
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht ↦ ?_
          · have hsum_int : IntervalIntegrable
                (fun t : ℝ ↦ ∑ i ∈ S, if (zetaZeroVal i.val).im < t then 4 * t ^ (-(5 : ℝ)) else 0)
                volume T0 R := by
              have h0 := IntervalIntegrable.sum S hint_i
              convert h0 using 1
              funext t; simp only [Finset.sum_apply]
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0R.le).mp hsum_int
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0R.le).mp
              (hg_cont R hT0R.le).intervalIntegrable
          · have hsum_eq :
                (∑ i ∈ S, if (zetaZeroVal i.val).im < t then 4 * t ^ (-(5 : ℝ)) else 0) =
                ((S.filter (fun i ↦ (zetaZeroVal i.val).im < t)).card : ℝ) *
                  (4 * t ^ (-(5 : ℝ))) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            rw [hsum_eq]
            have hcard_le : (S.filter (fun i ↦ (zetaZeroVal i.val).im < t)).card ≤
                zetaZeroCount t - zetaZeroCount T0 := by
              rw [zetaZeroCount_eq_card, zetaZeroCount_eq_card]
              set Ft := (finite_zetaZeroIdx_im_mem_Ioo 0 t).toFinset
              set F0 := (finite_zetaZeroIdx_im_mem_Ioo 0 T0).toFinset
              have hsub0 : F0 ⊆ Ft := fun j hj ↦ by
                have hj' := (finite_zetaZeroIdx_im_mem_Ioo 0 T0).mem_toFinset.mp hj
                exact (finite_zetaZeroIdx_im_mem_Ioo 0 t).mem_toFinset.mpr
                  ⟨hj'.1, hj'.2.trans ht.1⟩
              rw [← Finset.card_sdiff_of_subset hsub0]
              refine Finset.card_le_card_of_injOn Subtype.val (fun i hi ↦ ?_)
                (fun _ _ _ _ h ↦ Subtype.ext h)
              simp only [Finset.mem_coe, Finset.mem_filter] at hi
              rw [Finset.mem_coe, Finset.mem_sdiff]
              refine ⟨(finite_zetaZeroIdx_im_mem_Ioo 0 t).mem_toFinset.mpr
                ⟨lt_trans hT0_pos i.property, hi.2⟩, fun h ↦ ?_⟩
              have h' := (finite_zetaZeroIdx_im_mem_Ioo 0 T0).mem_toFinset.mp h
              exact not_lt.mpr h'.2.le i.property
            have hmono : zetaZeroCount T0 ≤ zetaZeroCount t := zetaZeroCount_mono ht.1.le
            have hcardR : ((S.filter (fun i ↦ (zetaZeroVal i.val).im < t)).card : ℝ) ≤
                (zetaZeroCount t : ℝ) - (zetaZeroCount T0 : ℝ) := by
              rw [← Nat.cast_sub hmono]
              exact_mod_cast hcard_le
            have ht_pos : 0 < t := lt_trans hT0_pos ht.1
            have h4pos : 0 ≤ 4 * t ^ (-(5 : ℝ)) := by positivity
            calc ((S.filter (fun i ↦ (zetaZeroVal i.val).im < t)).card : ℝ) *
                    (4 * t ^ (-(5 : ℝ)))
                ≤ ((riemannVonMangoldtMain t - riemannVonMangoldtMain T0) +
                    5 * Real.log t + c0) * (4 * t ^ (-(5 : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hcardR.trans (hcnt t ht.1)) h4pos
              _ = g t := by simp only [g]; ring
      _ = G R - G T0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
            rw [uIcc_of_le hT0R.le] at ht; exact hG_deriv t ht.1)
            (hg_cont R hT0R.le).intervalIntegrable
  -- Send `R → ∞` to drop `R⁻¹ ^ 4` and `G R`.
  have hR_exists : ∃ R0 : ℝ, T0 < R0 ∧ ∀ i ∈ S, (zetaZeroVal i.val).im < R0 := by
    by_cases hS : S.Nonempty
    · refine ⟨max T0 (S.sup' hS (fun i ↦ (zetaZeroVal i.val).im)) + 1, by
        linarith [le_max_left T0 (S.sup' hS (fun i ↦ (zetaZeroVal i.val).im))], fun i hi ↦ ?_⟩
      have hle := Finset.le_sup'
        (fun j : {j : ZetaZeroIdx // T0 < (zetaZeroVal j).im} ↦ (zetaZeroVal j.val).im) hi
      linarith [le_max_right T0 (S.sup' hS (fun j ↦ (zetaZeroVal j.val).im))]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; exact ⟨T0 + 1, by linarith, by simp⟩
  obtain ⟨R0, hR0_gt, hR0_S⟩ := hR_exists
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have hr3_tend : Tendsto (fun R : ℝ ↦ R ^ (-(3 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hr4_tend : Tendsto (fun R : ℝ ↦ R ^ (-(4 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hlog3 : Tendsto (fun R : ℝ ↦ R ^ (-(3 : ℝ)) * Real.log (R / K)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ ↦ R ^ (-(2 : ℝ))) ?_
        (tendsto_rpow_neg_atTop (by norm_num))
      filter_upwards [eventually_ge_atTop (max K 1)] with R hR
      have hRK : K ≤ R := (le_max_left K 1).trans hR
      have hR1 : 1 ≤ R := (le_max_right K 1).trans hR
      have hRpos : 0 < R := by linarith
      have hlog_nn : 0 ≤ Real.log (R / K) := Real.log_nonneg ((one_le_div hK_pos).mpr hRK)
      have hlog_le : Real.log (R / K) ≤ R := by
        have h1 : Real.log (R / K) ≤ R / K := by
          have := Real.log_le_sub_one_of_pos (div_pos hRpos hK_pos); linarith
        have hK1 : 1 ≤ K := by
          have hpi := Real.pi_gt_three; have he := Real.exp_one_gt_d9; nlinarith
        exact h1.trans (div_le_self hRpos.le hK1)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc R ^ (-(3 : ℝ)) * Real.log (R / K) ≤ R ^ (-(3 : ℝ)) * R := by gcongr
        _ = R ^ (-(3 : ℝ)) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = R ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hRpos]; norm_num
    have hlog4 : Tendsto (fun R : ℝ ↦ Real.log R * R ^ (-(4 : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ ↦ R ^ (-(3 : ℝ))) ?_
        (tendsto_rpow_neg_atTop (by norm_num))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hRpos : 0 < R := by linarith
      have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
      have hlog_le : Real.log R ≤ R := by
        have := Real.log_le_sub_one_of_pos hRpos; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc Real.log R * R ^ (-(4 : ℝ)) ≤ R * R ^ (-(4 : ℝ)) := by gcongr
        _ = R ^ (1 : ℝ) * R ^ (-(4 : ℝ)) := by rw [Real.rpow_one]
        _ = R ^ (-(3 : ℝ)) := by rw [← Real.rpow_add hRpos]; norm_num
    have hGeq : G = fun R : ℝ ↦
        -(1 / (2 * Real.pi)) * ((4 / 3) * (R ^ (-(3 : ℝ)) * Real.log (R / K)) +
          (4 / 9) * R ^ (-(3 : ℝ))) +
        ((M0 - c0 - 5 / 4) * R ^ (-(4 : ℝ)) - 5 * (Real.log R * R ^ (-(4 : ℝ)))) := by
      funext R; simp only [G]; ring
    rw [hGeq]
    simpa using (((hlog3.const_mul (4 / 3)).add (hr3_tend.const_mul (4 / 9))).const_mul
      (-(1 / (2 * Real.pi)))).add
        ((hr4_tend.const_mul (M0 - c0 - 5 / 4)).sub (hlog4.const_mul 5))
  have hlhs_tend : Tendsto (fun R : ℝ ↦ ∑ i ∈ S, (((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 - R⁻¹ ^ 4))
      atTop (𝓝 (∑ i ∈ S, ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4)) := by
    have hinv : Tendsto (fun R : ℝ ↦ (R⁻¹ : ℝ) ^ 4) atTop (𝓝 0) := by
      have h : Tendsto (fun R : ℝ ↦ (R⁻¹ : ℝ) ^ 4) atTop (𝓝 ((0 : ℝ) ^ 4)) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 4
      rwa [show (0 : ℝ) ^ 4 = 0 by norm_num] at h
    have hsum : Tendsto (fun R : ℝ ↦
        (∑ i ∈ S, ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4) - (S.card : ℝ) * (R⁻¹ ^ 4))
        atTop (𝓝 (∑ i ∈ S, ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4)) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (S.card : ℝ))
    refine hsum.congr fun R ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hle_negGT0 : ∑ i ∈ S, ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 ≤ -G T0 := by
    have hrhs_tend : Tendsto (fun R : ℝ ↦ G R - G T0) atTop (𝓝 (-G T0)) := by
      simpa using hG_tend.sub tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (by
      filter_upwards [eventually_ge_atTop R0] with R hR
      exact hS_bound R (fun i hi ↦ lt_of_lt_of_le (hR0_S i hi) hR) (lt_of_lt_of_le hR0_gt hR))
  refine hle_negGT0.trans_eq ?_
  simp only [G, M0, K]
  rw [Real.rpow_neg hT0_pos.le, Real.rpow_neg hT0_pos.le,
    show (3 : ℝ) = (3 : ℕ) by norm_num, show (4 : ℝ) = (4 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  field_simp [hT0_pos.ne', Real.pi_ne_zero]
  ring

private lemma tail4_abs_eq_two_mul_pos {T0 : ℝ} (hT0 : 0 ≤ T0) :
    ∑' i : {i : ZetaZeroIdx // T0 < |(zetaZeroVal i).im|},
        (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4 =
      2 * ∑' i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im},
        ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 := by
  have hsumm_abs : Summable (fun i : {i : ZetaZeroIdx // T0 < |(zetaZeroVal i).im|} ↦
      (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4) :=
    summable_inv_abs_im_pow_four.comp_injective Subtype.val_injective
  let e : {i : ZetaZeroIdx // T0 < |(zetaZeroVal i).im|} ≃
      {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im} ⊕
      {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im} :=
    { toFun := fun ⟨i, hi⟩ ↦
        if hpos : 0 < (zetaZeroVal i).im then
          Sum.inl ⟨i, by rwa [abs_of_pos hpos] at hi⟩
        else
          Sum.inr ⟨zetaZeroConj i, by
            have hne := (zetaZeroVal_mem_criticalStrip i).2.2
            have hneg : (zetaZeroVal i).im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
            rw [zetaZeroVal_zetaZeroConj, conj_im]
            rwa [abs_of_neg hneg] at hi⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨i, hi⟩ => ⟨i, by rw [abs_of_pos (lt_of_le_of_lt hT0 hi)]; exact hi⟩
        | Sum.inr ⟨i, hi⟩ => ⟨zetaZeroConj.symm i, by
            have hv : zetaZeroVal (zetaZeroConj.symm i) = starRingEnd ℂ (zetaZeroVal i) := by
              have h := zetaZeroVal_zetaZeroConj (zetaZeroConj.symm i)
              rw [zetaZeroConj.apply_symm_apply] at h
              simpa using (congrArg (starRingEnd ℂ) h).symm
            rw [hv, conj_im, abs_neg, abs_of_pos (lt_of_le_of_lt hT0 hi)]
            exact hi⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        dsimp only
        split_ifs with hpos
        · rfl
        · exact Subtype.ext (zetaZeroConj.symm_apply_apply i)
      right_inv := fun s ↦ by
        rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
        · dsimp only
          simp only [lt_of_le_of_lt hT0 hi, ↓reduceDIte]
        · dsimp only
          have hv : zetaZeroVal (zetaZeroConj.symm i) = starRingEnd ℂ (zetaZeroVal i) := by
            have h := zetaZeroVal_zetaZeroConj (zetaZeroConj.symm i)
            rw [zetaZeroConj.apply_symm_apply] at h
            simpa using (congrArg (starRingEnd ℂ) h).symm
          have hneg : ¬ 0 < (zetaZeroVal (zetaZeroConj.symm i)).im := by
            rw [hv, conj_im]; linarith
          simp only [hneg, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext (zetaZeroConj.apply_symm_apply i)) }
  rw [← e.symm.tsum_eq]
  have hsumm_sum : Summable (fun s : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im} ⊕
      {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im} ↦
      (|(zetaZeroVal (e.symm s).val).im|⁻¹ : ℝ) ^ 4) :=
    hsumm_abs.comp_injective e.symm.injective
  rw [(hsumm_sum.comp_injective Sum.inl_injective).tsum_sum
    (hsumm_sum.comp_injective Sum.inr_injective)]
  have hl : (∑' i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im},
      (|(zetaZeroVal (e.symm (Sum.inl i)).val).im|⁻¹ : ℝ) ^ 4) =
      ∑' i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im}, ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 := by
    refine tsum_congr fun i ↦ ?_
    simp only [e, Equiv.coe_fn_symm_mk, abs_of_pos (lt_of_le_of_lt hT0 i.property)]
  have hr : (∑' i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im},
      (|(zetaZeroVal (e.symm (Sum.inr i)).val).im|⁻¹ : ℝ) ^ 4) =
      ∑' i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im}, ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4 := by
    refine tsum_congr fun i ↦ ?_
    have hv : zetaZeroVal (zetaZeroConj.symm i.val) = starRingEnd ℂ (zetaZeroVal i.val) := by
      have h := zetaZeroVal_zetaZeroConj (zetaZeroConj.symm i.val)
      rw [zetaZeroConj.apply_symm_apply] at h
      simpa using (congrArg (starRingEnd ℂ) h).symm
    simp only [e, Equiv.coe_fn_symm_mk, hv, conj_im, abs_neg,
      abs_of_pos (lt_of_le_of_lt hT0 i.property)]
  rw [hl, hr, two_mul]

private lemma tsum_inv_pow_four_gt_le {T0 : ℝ} (hT0 : 671 ≤ T0) :
    ∑' i : {i : ZetaZeroIdx // T0 < |(zetaZeroVal i).im|},
        (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4 ≤
      (1 / (3 * Real.pi * T0 ^ 3)) *
        (Real.log (T0 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
      (20 * Real.log T0 + 92) / T0 ^ 4 := by
  rw [tail4_abs_eq_two_mul_pos (by linarith)]
  have hpos := tail4_pos_core hT0 (c0 := 5 * Real.log T0 + 44) fun t ht ↦ by
    have h1 := abs_le.mp (abs_zetaZeroCount_sub_main_le (by linarith : 10 ≤ t))
    have h2 := abs_le.mp (abs_zetaZeroCount_sub_main_le (by linarith : 10 ≤ T0))
    linarith
  calc 2 * ∑' i : {i : ZetaZeroIdx // T0 < (zetaZeroVal i).im}, ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4
      ≤ 2 * ((1 / (6 * Real.pi * T0 ^ 3)) *
          (Real.log (T0 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (5 * Real.log T0 + 5 / 4 + (5 * Real.log T0 + 44)) / T0 ^ 4) := by gcongr
    _ ≤ (1 / (3 * Real.pi * T0 ^ 3)) *
          (Real.log (T0 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
        (20 * Real.log T0 + 92) / T0 ^ 4 := by
        have hT04 : 0 < T0 ^ 4 := by positivity
        have h2 : 2 * ((5 * Real.log T0 + 5 / 4 + (5 * Real.log T0 + 44)) / T0 ^ 4) ≤
            (20 * Real.log T0 + 92) / T0 ^ 4 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) hT04.le
        linarith [show 2 * ((1 / (6 * Real.pi * T0 ^ 3)) *
          (Real.log (T0 / (2 * Real.pi * Real.exp 1)) + 4 / 3)) =
          (1 / (3 * Real.pi * T0 ^ 3)) *
          (Real.log (T0 / (2 * Real.pi * Real.exp 1)) + 4 / 3) by ring]

private lemma tsum_inv_pow_four_gt_671_le :
    ∑' i : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|},
        (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4 ≤ 235 / 10 ^ 11 := by
  have hlog671 : Real.log 671 ≤ 65088 / 10000 := by
    have hcert : (671 : ℤ) * (expNegSplit 6508800000 + 25) ≤ (fpS : ℤ) := by decide
    have h1 := log_le_of_expNegSplit (y := (671 : ℝ)) (by norm_num) (n := 6508800000) (by
      have hR : (671 : ℝ) * ((expNegSplit 6508800000 + 25 : ℤ) : ℝ) ≤ (fpS : ℝ) := by
        exact_mod_cast hcert
      rw [mul_div_assoc', div_le_one (by norm_num [fpS_def])]; exact hR)
    have heq : (6508800000 : ℝ) / (fpS : ℝ) = 65088 / 10000 := by norm_num [fpS_def]
    linarith
  have hlogK : (28378 / 10000 : ℝ) ≤ Real.log (2 * Real.pi * Real.exp 1) := by
    have h2pie : (170794 / 10000 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      have hpi := Real.pi_gt_d6; have he := Real.exp_one_gt_d9; nlinarith
    have hcert : (10000 : ℤ) * (fpS : ℤ) ≤ 170794 * (expNegSplit 2837800000 - 25) := by decide
    have h1 := le_log_of_expNegSplit (y := (170794 / 10000 : ℝ)) (by norm_num) (n := 2837800000) (by
      have hR : (10000 : ℝ) * (fpS : ℝ) ≤ 170794 * ((expNegSplit 2837800000 - 25 : ℤ) : ℝ) := by
        exact_mod_cast hcert
      rw [div_mul_div_comm, one_le_div (by norm_num [fpS_def])]; exact hR)
    have heq : (2837800000 : ℝ) / (fpS : ℝ) = 28378 / 10000 := by norm_num [fpS_def]
    exact (by linarith : (28378 / 10000 : ℝ) ≤ Real.log (170794 / 10000)).trans
      (Real.log_le_log (by norm_num) h2pie)
  have hlog_div : Real.log (671 / (2 * Real.pi * Real.exp 1)) ≤ 3671 / 1000 := by
    rw [Real.log_div (by norm_num) (by positivity)]; linarith
  have hM671_le : riemannVonMangoldtMain 671 ≤ (zetaZeroCount 671 : ℝ) := by
    rw [zetaZeroCount_671, riemannVonMangoldtMain_eq]
    have hpi := Real.pi_gt_d6
    have h1 : (671 : ℝ) / (2 * Real.pi) ≤ 671 / (2 * 3.14159) := by gcongr; linarith
    have h2 : 0 ≤ Real.log (671 / (2 * Real.pi * Real.exp 1)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      have hpi' := Real.pi_lt_d2; have he' := Real.exp_one_lt_d9; nlinarith
    have h3 : (671 : ℝ) / (2 * Real.pi) * Real.log (671 / (2 * Real.pi * Real.exp 1)) ≤
        (671 / (2 * 3.14159)) * (3671 / 1000) := mul_le_mul h1 hlog_div h2 (by positivity)
    norm_num at h3 ⊢
    linarith
  rw [tail4_abs_eq_two_mul_pos (by norm_num)]
  have hpos := tail4_pos_core (T0 := 671) (c0 := 22) (by norm_num) fun t ht ↦ by
    have h1 := abs_le.mp (abs_zetaZeroCount_sub_main_le (by linarith : 10 ≤ t))
    linarith
  have hpi := Real.pi_gt_d4
  have hterm1 : (1 / (6 * Real.pi * (671 : ℝ) ^ 3)) *
      (Real.log (671 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤
      (1 / (6 * 3.1415 * 671 ^ 3)) * (368 / 100 + 4 / 3) := by
    refine mul_le_mul (by gcongr) (by linarith) ?_ (by positivity)
    have hlog_nn : 0 ≤ Real.log (671 / (2 * Real.pi * Real.exp 1)) := by
      apply Real.log_nonneg; rw [one_le_div (by positivity)]
      have hpi' := Real.pi_lt_d2; have he' := Real.exp_one_lt_d9; nlinarith
    linarith
  have hterm2 : (5 * Real.log 671 + 5 / 4 + 22) / (671 : ℝ) ^ 4 ≤
      (5 * (65088 / 10000) + 5 / 4 + 22) / 671 ^ 4 := by gcongr
  calc 2 * ∑' i : {i : ZetaZeroIdx // (671 : ℝ) < (zetaZeroVal i).im},
          ((zetaZeroVal i.val).im⁻¹ : ℝ) ^ 4
      ≤ 2 * ((1 / (6 * 3.1415 * 671 ^ 3)) * (368 / 100 + 4 / 3) +
          (5 * (65088 / 10000) + 5 / 4 + 22) / 671 ^ 4) := by linarith
    _ ≤ 235 / 10 ^ 11 := by norm_num

/-! ### 3. Master Explicit Upper Bound for `ψ(x) / x - 1` -/

private lemma boxcar_main_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) :
    ((Real.exp η - 1) / η) ^ 3 ≤ 1 + (3 / 2) * η + (3 / 2) * η ^ 2 := by
  have hexp : Real.exp η ≤ 1 + η + η ^ 2 / 2 + η ^ 3 / 5 := by
    have hbound := Real.exp_bound (x := η) (n := 4) (by rw [abs_of_pos hη0]; linarith)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, div_one, pow_one, zero_add] at hbound
    rw [abs_of_pos hη0] at hbound
    have hle := (abs_le.mp hbound).2
    norm_num [Nat.factorial] at hle
    have hpow3 : 0 < η ^ 3 := pow_pos hη0 3
    have hrem : η ^ 3 / 6 + η ^ 4 * (5 / 96) ≤ η ^ 3 / 5 := by
      have h4 : η ^ 4 = η ^ 3 * η := by ring
      rw [h4]
      nlinarith
    linarith
  have hquot : (Real.exp η - 1) / η ≤ 1 + η / 2 + η ^ 2 / 5 := by
    rw [div_le_iff₀ hη0]; nlinarith
  have hnn : 0 ≤ (Real.exp η - 1) / η :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp hη0.le)) hη0.le
  calc ((Real.exp η - 1) / η) ^ 3
      ≤ (1 + η / 2 + η ^ 2 / 5) ^ 3 := pow_le_pow_left₀ hnn hquot 3
    _ ≤ 1 + (3 / 2) * η + (3 / 2) * η ^ 2 := by
        nlinarith [sq_nonneg η, pow_nonneg hη0.le 3, pow_nonneg hη0.le 4]

private lemma exp_three_half_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) :
    Real.exp (3 * η / 2) ≤ 1 + 2 * η := by
  have h := Real.exp_bound (x := 3 * η / 2) (n := 2) (by rw [abs_of_pos (by linarith)]; linarith)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, pow_one, zero_add] at h
  have hle := (abs_le.mp h).2
  rw [abs_of_pos (by linarith : 0 < 3 * η / 2)] at hle
  norm_num [Nat.factorial] at hle
  nlinarith

private lemma exp_add_one_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) :
    Real.exp η + 1 ≤ 2 + 2 * η := by
  have h := exp_three_half_le hη0 hη1
  have hle : Real.exp η ≤ Real.exp (3 * η / 2) := Real.exp_le_exp.mpr (by linarith)
  linarith

public section

/-- Master explicit upper bound for `ψ(x) / x - 1` parameterized by smoothing width `η` and
zero-height cutoff `T1 > 671`. -/
theorem psi_div_x_sub_one_le {x η T1 : ℝ} (hx : Real.exp 10 ≤ x)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) (hT1 : 671 < T1) :
    let L := Real.log x
    Chebyshev.psi x / x - 1 ≤
      (3 / 2) * η + (3 / 2) * η ^ 2 +
      (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) +
      ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) +
        ((1 / (3 * Real.pi * T1 ^ 3)) *
          (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log T1 + 92) / T1 ^ 4)) * ((2 + 2 * η) / η) ^ 3 +
      12 * Real.exp (-L) + 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L) := by
  intro L
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hL10 : 10 ≤ L := (Real.le_log_iff_exp_le hx0).mpr hx
  have hlogT1_pos : 0 < Real.log T1 := Real.log_pos (by linarith)
  have hexpL : Real.exp L = x := Real.exp_log hx0
  have hexp_negL : Real.exp (-L) = x⁻¹ := by rw [Real.exp_neg, hexpL]
  have hexp_neg2L : Real.exp (-2 * L) = (x ^ 2)⁻¹ := by
    rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, show 2 * L = L + L by ring,
      Real.exp_add, hexpL, sq]
  have hmain := explicit_formula_psi_upper hx hη0 hη1
  let term : ZetaZeroIdx → ℝ := fun i ↦
    ‖(x : ℂ) ^ (zetaZeroVal i - 1) / zetaZeroVal i * boxcarKernel η (zetaZeroVal i)‖
  have hsumm_term : Summable term := by
    have h4 := summable_inv_abs_im_pow_four
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (h4.mul_left (((2 + 2 * η) / η) ^ 3))
    have hstrip := zetaZeroVal_mem_criticalStrip i
    have h14 := fourteen_lt_abs_im_zetaZeroVal i
    have hγ_pos : 0 < |(zetaZeroVal i).im| := by linarith
    have hi0 : zetaZeroVal i ≠ 0 := by
      intro h; rw [h, zero_im, abs_zero] at hγ_pos; exact lt_irrefl 0 hγ_pos
    have hγ_le_n : |(zetaZeroVal i).im| ≤ ‖zetaZeroVal i‖ := Complex.abs_im_le_norm _
    have hx_le : x ^ ((zetaZeroVal i).re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hstrip.2.1])
    have hexp_re : Real.exp (η * (zetaZeroVal i).re) ≤ Real.exp η :=
      Real.exp_le_exp.mpr (by nlinarith [hstrip.2.1])
    have hker := norm_boxcarKernel_le_div hη0 hi0
    have hker' : ‖boxcarKernel η (zetaZeroVal i)‖ ≤
        ((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i).im|⁻¹) ^ 3 := by
      calc ‖boxcarKernel η (zetaZeroVal i)‖
          ≤ ((Real.exp (η * (zetaZeroVal i).re) + 1) / (η * ‖zetaZeroVal i‖)) ^ 3 := hker
        _ ≤ ((2 + 2 * η) / (η * |(zetaZeroVal i).im|)) ^ 3 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 3
            exact div_le_div₀ (by positivity) (by linarith [exp_add_one_le hη0 hη1])
              (by positivity) (mul_le_mul_of_nonneg_left hγ_le_n hη0.le)
        _ = ((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i).im|⁻¹) ^ 3 := by
            field_simp [hη0.ne', hγ_pos.ne']
    simp only [term, norm_mul, norm_div, norm_cpow_ofReal_pos hx0, sub_re, one_re]
    calc x ^ ((zetaZeroVal i).re - 1) / ‖zetaZeroVal i‖ * ‖boxcarKernel η (zetaZeroVal i)‖
        ≤ 1 / |(zetaZeroVal i).im| * (((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i).im|⁻¹) ^ 3) :=
          mul_le_mul (div_le_div₀ zero_le_one hx_le hγ_pos hγ_le_n) hker' (norm_nonneg _)
            (by positivity)
      _ = ((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i).im|⁻¹) ^ 4 := by
          rw [one_div]; ring
  let F671 : Finset ZetaZeroIdx := (finite_zetaZeroIdx_im_mem_Icc (-671) 671).toFinset
  have hsplit1 : ∑' i : ZetaZeroIdx, term i =
      (∑ i ∈ F671, term i) +
      ∑' i : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|}, term i.val := by
    have h := hsumm_term.sum_add_tsum_compl (s := F671)
    rw [← h]
    congr 1
    let e : {i : ZetaZeroIdx // i ∈ (F671 : Set ZetaZeroIdx)ᶜ} ≃
        {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|} :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i, by
          refine lt_of_not_ge fun hle ↦ hi ?_
          exact (finite_zetaZeroIdx_im_mem_Icc (-671) 671).mem_toFinset.mpr (abs_le.mp hle)⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i, fun h ↦ by
          have h' := (finite_zetaZeroIdx_im_mem_Icc (-671) 671).mem_toFinset.mp h
          linarith [abs_le.mpr h']⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq (fun i ↦ term i.val)
  -- Bound Part A: `|γ| ≤ 671`
  have hpartA : ∑ i ∈ F671, term i ≤ (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) := by
    have hpt : ∀ i ∈ F671, term i ≤
        (1 + 2 * η) * Real.exp (-L / 2) * (1 / |(zetaZeroVal i).im|) := by
      intro i hi
      have hi' := (finite_zetaZeroIdx_im_mem_Icc (-671) 671).mem_toFinset.mp hi
      have habs671 : |(zetaZeroVal i).im| ≤ 671 := abs_le.mpr hi'
      have hre : (zetaZeroVal i).re = 1 / 2 := zetaZeroVal_re_eq_half_of_abs_im_le_671 habs671
      have h14 := fourteen_lt_abs_im_zetaZeroVal i
      have hγ_pos : 0 < |(zetaZeroVal i).im| := by linarith
      have hγ_le_n : |(zetaZeroVal i).im| ≤ ‖zetaZeroVal i‖ := Complex.abs_im_le_norm _
      have hker := norm_boxcarKernel_le_exp hη0 (zetaZeroVal i)
      rw [hre, max_eq_right (by linarith : (0 : ℝ) ≤ η * (1 / 2)), ← Real.exp_natCast_mul,
        show (3 : ℕ) * (η * (1 / 2)) = 3 * η / 2 by push_cast; ring] at hker
      have hxpow : x ^ ((zetaZeroVal i).re - 1) = Real.exp (-L / 2) := by
        rw [hre, Real.rpow_def_of_pos hx0]; congr 1; ring
      simp only [term, norm_mul, norm_div, norm_cpow_ofReal_pos hx0, sub_re, one_re, hxpow]
      calc Real.exp (-L / 2) / ‖zetaZeroVal i‖ * ‖boxcarKernel η (zetaZeroVal i)‖
          ≤ Real.exp (-L / 2) / |(zetaZeroVal i).im| * (1 + 2 * η) :=
            mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le hγ_pos hγ_le_n)
              (hker.trans (exp_three_half_le hη0 hη1)) (norm_nonneg _) (by positivity)
        _ = (1 + 2 * η) * Real.exp (-L / 2) * (1 / |(zetaZeroVal i).im|) := by ring
    calc ∑ i ∈ F671, term i
        ≤ ∑ i ∈ F671, (1 + 2 * η) * Real.exp (-L / 2) * (1 / |(zetaZeroVal i).im|) :=
          Finset.sum_le_sum hpt
      _ = (1 + 2 * η) * Real.exp (-L / 2) * ∑ i ∈ F671, (1 / |(zetaZeroVal i).im|) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + 2 * η) * Real.exp (-L / 2) * (7 / 2) :=
          mul_le_mul_of_nonneg_left sum_inv_abs_im_zetaZeroVal_le_seven_halves (by positivity)
      _ = (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) := by ring
  -- Bound Parts B + C: `671 < |γ|`.
  have hpartBC :
      ∑' i : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|}, term i.val ≤
        ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) +
          ((1 / (3 * Real.pi * T1 ^ 3)) *
            (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
            (20 * Real.log T1 + 92) / T1 ^ 4)) * ((2 + 2 * η) / η) ^ 3 := by
    let majB : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|} → ℝ := fun i ↦
      Real.exp (-L / ((97 / 10) * Real.log T1)) * ((2 + 2 * η) / η) ^ 3 *
        (|(zetaZeroVal i.val).im|⁻¹) ^ 4
    let majC : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|} → ℝ := fun i ↦
      if T1 < |(zetaZeroVal i.val).im| then
        ((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i.val).im|⁻¹) ^ 4
      else 0
    have h4_sub : Summable (fun i : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|} ↦
        (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4) :=
      summable_inv_abs_im_pow_four.comp_injective Subtype.val_injective
    have hsB : Summable majB := h4_sub.mul_left _
    have hsC : Summable majC := by
      refine Summable.of_nonneg_of_le (fun i ↦ by dsimp only [majC]; split_ifs <;> positivity)
        (fun i ↦ by dsimp only [majC]; split_ifs <;> [exact le_rfl; positivity])
        (h4_sub.mul_left _)
    have hle_BC : ∀ i : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|},
        term i.val ≤ majB i + majC i := by
      intro i
      have hstrip := zetaZeroVal_mem_criticalStrip i.val
      have hγ_pos : 0 < |(zetaZeroVal i.val).im| := by linarith [i.property]
      have hi0 : zetaZeroVal i.val ≠ 0 := by
        intro h; rw [h, zero_im, abs_zero] at hγ_pos; exact lt_irrefl 0 hγ_pos
      have hγ_le_n : |(zetaZeroVal i.val).im| ≤ ‖zetaZeroVal i.val‖ := Complex.abs_im_le_norm _
      have hexp_re : Real.exp (η * (zetaZeroVal i.val).re) ≤ Real.exp η :=
        Real.exp_le_exp.mpr (by nlinarith [hstrip.2.1])
      have hker' : ‖boxcarKernel η (zetaZeroVal i.val)‖ ≤
          ((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i.val).im|⁻¹) ^ 3 := by
        calc ‖boxcarKernel η (zetaZeroVal i.val)‖
            ≤ ((Real.exp (η * (zetaZeroVal i.val).re) + 1) / (η * ‖zetaZeroVal i.val‖)) ^ 3 :=
              norm_boxcarKernel_le_div hη0 hi0
          _ ≤ ((2 + 2 * η) / (η * |(zetaZeroVal i.val).im|)) ^ 3 := by
              refine pow_le_pow_left₀ (by positivity) ?_ 3
              exact div_le_div₀ (by positivity) (by linarith [exp_add_one_le hη0 hη1])
                (by positivity) (mul_le_mul_of_nonneg_left hγ_le_n hη0.le)
          _ = ((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i.val).im|⁻¹) ^ 3 := by
              field_simp [hη0.ne', hγ_pos.ne']
      simp only [term, norm_mul, norm_div, norm_cpow_ofReal_pos hx0, sub_re, one_re]
      by_cases hgt : T1 < |(zetaZeroVal i.val).im|
      · have hx_le : x ^ ((zetaZeroVal i.val).re - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hstrip.2.1])
        have hC : x ^ ((zetaZeroVal i.val).re - 1) / ‖zetaZeroVal i.val‖ *
            ‖boxcarKernel η (zetaZeroVal i.val)‖ ≤ majC i := by
          simp only [majC, hgt, ↓reduceIte]
          calc x ^ ((zetaZeroVal i.val).re - 1) / ‖zetaZeroVal i.val‖ *
                ‖boxcarKernel η (zetaZeroVal i.val)‖
              ≤ 1 / |(zetaZeroVal i.val).im| *
                  (((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i.val).im|⁻¹) ^ 3) :=
                mul_le_mul (div_le_div₀ zero_le_one hx_le hγ_pos hγ_le_n) hker' (norm_nonneg _)
                  (by positivity)
            _ = ((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i.val).im|⁻¹) ^ 4 := by rw [one_div]; ring
        have hBnn : 0 ≤ majB i := by dsimp only [majB]; positivity
        linarith
      · have hleT1 : |(zetaZeroVal i.val).im| ≤ T1 := not_lt.mp hgt
        have hst := zetaZeroVal_re_lt_stechkin i.val (by linarith [i.property])
        have hlog_le : Real.log |(zetaZeroVal i.val).im| ≤ Real.log T1 :=
          Real.log_le_log hγ_pos hleT1
        have hlog_pos : 0 < Real.log |(zetaZeroVal i.val).im| :=
            Real.log_pos (by linarith [i.property])
        have hre_le : (zetaZeroVal i.val).re - 1 ≤ -1 / ((97 / 10 : ℝ) * Real.log T1) := by
          have hinv : 1 / ((97 / 10 : ℝ) * Real.log T1) ≤
              1 / ((97 / 10 : ℝ) * Real.log |(zetaZeroVal i.val).im|) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
          rw [neg_div]
          linarith
        have hx_le : x ^ ((zetaZeroVal i.val).re - 1) ≤
            Real.exp (-L / ((97 / 10) * Real.log T1)) := by
          rw [Real.rpow_def_of_pos hx0]
          apply Real.exp_le_exp.mpr
          have : L * ((zetaZeroVal i.val).re - 1) ≤ L * (-1 / ((97 / 10) * Real.log T1)) :=
            mul_le_mul_of_nonneg_left hre_le (by linarith)
          linarith [show L * (-1 / ((97 / 10) * Real.log T1)) =
            -L / ((97 / 10) * Real.log T1) by ring]
        have hB : x ^ ((zetaZeroVal i.val).re - 1) / ‖zetaZeroVal i.val‖ *
            ‖boxcarKernel η (zetaZeroVal i.val)‖ ≤ majB i := by
          simp only [majB]
          calc x ^ ((zetaZeroVal i.val).re - 1) / ‖zetaZeroVal i.val‖ *
                ‖boxcarKernel η (zetaZeroVal i.val)‖
              ≤ Real.exp (-L / ((97 / 10) * Real.log T1)) / |(zetaZeroVal i.val).im| *
                  (((2 + 2 * η) / η) ^ 3 * (|(zetaZeroVal i.val).im|⁻¹) ^ 3) :=
                mul_le_mul (div_le_div₀ (Real.exp_pos _).le hx_le hγ_pos hγ_le_n) hker'
                  (norm_nonneg _) (by positivity)
            _ = Real.exp (-L / ((97 / 10) * Real.log T1)) * ((2 + 2 * η) / η) ^ 3 *
                  (|(zetaZeroVal i.val).im|⁻¹) ^ 4 := by rw [div_eq_mul_inv]; ring
        have hCnn : 0 ≤ majC i := by simp only [majC, hgt, ↓reduceIte]; exact le_rfl
        linarith
    have hsum_majC : ∑' i, majC i = ((2 + 2 * η) / η) ^ 3 *
        ∑' i : {i : ZetaZeroIdx // T1 < |(zetaZeroVal i).im|},
          (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4 := by
      rw [← tsum_mul_left]
      let inc : {i : ZetaZeroIdx // T1 < |(zetaZeroVal i).im|} →
          {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|} :=
        fun ⟨i, hi⟩ ↦ ⟨i, lt_trans hT1 hi⟩
      have hinc_inj : Function.Injective inc := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (by simpa [inc] using congrArg Subtype.val h)
      have hsupp : Function.support majC ⊆ Set.range inc := by
        intro i hi
        simp only [Function.mem_support, majC] at hi
        have hgt : T1 < |(zetaZeroVal i.val).im| := by
          by_contra h; exact hi (by simp only [h, ↓reduceIte])
        exact ⟨⟨i.val, hgt⟩, rfl⟩
      rw [← hinc_inj.tsum_eq hsupp]
      refine tsum_congr fun i ↦ ?_
      simp only [majC, inc, i.property, ↓reduceIte]
    calc ∑' i : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|}, term i.val
        ≤ ∑' i, (majB i + majC i) :=
          (hsumm_term.comp_injective Subtype.val_injective).tsum_le_tsum hle_BC (hsB.add hsC)
      _ = (∑' i, majB i) + (∑' i, majC i) := hsB.tsum_add hsC
      _ = Real.exp (-L / ((97 / 10) * Real.log T1)) * ((2 + 2 * η) / η) ^ 3 *
            (∑' i : {i : ZetaZeroIdx // (671 : ℝ) < |(zetaZeroVal i).im|},
              (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4) +
          ((2 + 2 * η) / η) ^ 3 *
            (∑' i : {i : ZetaZeroIdx // T1 < |(zetaZeroVal i).im|},
              (|(zetaZeroVal i.val).im|⁻¹ : ℝ) ^ 4) := by
          rw [hsum_majC, tsum_mul_left]
      _ ≤ Real.exp (-L / ((97 / 10) * Real.log T1)) * ((2 + 2 * η) / η) ^ 3 * (235 / 10 ^ 11) +
          ((2 + 2 * η) / η) ^ 3 *
            ((1 / (3 * Real.pi * T1 ^ 3)) *
              (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
              (20 * Real.log T1 + 92) / T1 ^ 4) := by
          gcongr
          · exact tsum_inv_pow_four_gt_671_le
          · exact tsum_inv_pow_four_gt_le hT1.le
      _ = _ := by ring
  have hbox := boxcar_main_le hη0 hη1
  rw [hsplit1] at hmain
  rw [hexp_negL, hexp_neg2L, ← div_eq_mul_inv, ← div_eq_mul_inv]
  linarith

end

end Complex
