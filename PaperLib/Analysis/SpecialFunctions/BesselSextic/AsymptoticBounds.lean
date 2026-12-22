module

public import PaperLib.Analysis.SpecialFunctions.BesselSextic.VirialBounds

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Quantitative Asymptotic Bounds for Mixed Sextic Radial Bessel Integrals

This module proves explicit, fully effective quantitative upper bounds for mixed and separated-order
sextic radial Bessel integrals `Real.besselSexticDiag` under standard Lean axioms, building on the
Virial diagonal bound in `PaperLib.Analysis.SpecialFunctions.BesselSextic.VirialBounds`:

1. **Order-zero mixed bound** (`Real.besselSexticDiag_nat_zero_zero_le`):
   `I(n, 0, 0) ≤ 2 / (π^2 * n)` for `1 ≤ n`.
2. **Logarithmic mixed bound on `I(n, n, 0)`** (`Real.besselSexticDiag_nat_nat_zero_le`):
   `I(n, n, 0) ≤ (4 / (π^3 * n)) * log (1 + 4 * n ^ (2 / 3)) + 1 / (3 * n)` for `20 ≤ n`.
3. **Separated-order `O(1 / n)` and `O(n ^ (-5 / 6))` bounds**
   (`Real.besselSexticDiag_le_of_two_mul_le_eight`, `Real.besselSexticDiag_le_of_two_mul_le`,
   `Real.besselSexticDiag_nat_nat_le_of_two_mul_le`):
   `I(n, m, k) ≤ (45 / 100) / n` for `8 ≤ n` (`2 * m ≤ n`, `2 * k ≤ n`),
   `I(n, m, k) ≤ (41 / 100) / n` for `20 ≤ n`, and
   `I(n, n, k) ≤ (35 / 100) * n ^ (-5 / 6)` for `20 ≤ n` (`2 * k ≤ n`).

## Main declarations

* `Real.besselSexticDiag_nat_zero_zero_le`.
* `Real.besselSexticDiag_nat_nat_zero_le`.
* `Real.besselSexticDiag_le_of_two_mul_le_eight`, `Real.besselSexticDiag_le_of_two_mul_le`,
  `Real.besselSexticDiag_nat_nat_le_of_two_mul_le`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Order-`0` mixed sextic bound -/

/-- Order-`0` mixed sextic upper bound: for `1 ≤ n`,
`besselSexticDiag n 0 0 ≤ 2 / (π^2 * n)`. -/
theorem besselSexticDiag_nat_zero_zero_le {n : ℕ} (hn : 1 ≤ n) :
    besselSexticDiag n 0 0 ≤ 2 / (π ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpt : ∀ r ∈ Ioi (0 : ℝ), besselJ ((n : ℤ) : ℝ) r ^ 2 * besselJ ((0 : ℤ) : ℝ) r ^ 2 *
      besselJ ((0 : ℤ) : ℝ) r ^ 2 * r ≤ (4 / π ^ 2) * (besselJ (n : ℝ) r ^ 2 / r) :=
    fun r (hr : 0 < r) ↦ by
      have h0_sq : besselJ 0 r ^ 4 ≤ 4 / (π ^ 2 * r ^ 2) :=
        (show besselJ 0 r ^ 4 = (besselJ 0 r ^ 2) ^ 2 by ring).trans_le
          ((pow_le_pow_left₀ (sq_nonneg _)
            (besselJ_zero_sq_le_two_div_pi_mul hr) 2).trans_eq (by ring))
      simp only [Int.cast_natCast, Int.cast_zero]
      calc besselJ (n : ℝ) r ^ 2 * besselJ 0 r ^ 2 * besselJ 0 r ^ 2 * r
          = besselJ (n : ℝ) r ^ 2 * besselJ 0 r ^ 4 * r := by ring
        _ ≤ besselJ (n : ℝ) r ^ 2 * (4 / (π ^ 2 * r ^ 2)) * r := by gcongr
        _ = (4 / π ^ 2) * (besselJ (n : ℝ) r ^ 2 / r) := by field_simp [pi_ne_zero, hr.ne']
  have hmono := setIntegral_mono_on (integrableOn_besselSexticDiag n 0 0)
    ((integrableOn_besselJ_sq_div hn).const_mul (4 / π ^ 2)) measurableSet_Ioi hpt
  rw [integral_const_mul, integral_Ioi_besselJ_sq_div hn] at hmono
  rw [besselSexticDiag_def]
  exact hmono.trans_eq (by field_simp [pi_ne_zero, hn_pos.ne']; ring)

private lemma setIntegral_split_two {g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : IntegrableOn g (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), g r =
      (∫ r in Ioc (0 : ℝ) a, g r) + (∫ r in Ioc a b, g r) + ∫ r in Ioi b, g r := by
  rw [show Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b from (Ioc_union_Ioi_eq_Ioi (ha.trans hab)).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi (ha.trans hab))),
    show Ioc (0 : ℝ) b = Ioc 0 a ∪ Ioc a b from (Ioc_union_Ioc_eq_Ioc ha hab).symm,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg.mono_set Ioc_subset_Ioi_self)
      (hg.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))]

/-! ### Logarithmic `I(n, n, 0)` and separated-order `I(n, m, k)` asymptotic bounds -/

/-- Explicit asymptotic upper bound on `besselSexticDiag n n 0`: for `20 ≤ n`,
`besselSexticDiag n n 0 ≤ (4 / (π^3 * n)) * log (1 + 4 * n^(2/3)) + 1 / (3 * n)`. -/
theorem besselSexticDiag_nat_nat_zero_le {n : ℕ} (hn : 20 ≤ n) :
    besselSexticDiag n n 0 ≤
      (4 / (π ^ 3 * (n : ℝ))) * log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3)) + 1 / (3 * (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set a : ℝ := (11 / 10 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  set R : ℝ := √((n : ℝ) ^ 2 + a ^ 2)
  have hR_sq : R ^ 2 = (n : ℝ) ^ 2 + a ^ 2 := sq_sqrt (by positivity)
  have hn_lt_R : (n : ℝ) < R := by
    rw [← sqrt_sq hn_pos.le]; exact sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos ha_pos])
  let g : ℝ → ℝ := fun r ↦ besselJ (n : ℝ) r ^ 4 * besselJ 0 r ^ 2 * r
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_besselSexticDiag n n 0).congr_fun
      (fun r _ ↦ by simp only [Int.cast_natCast, Int.cast_zero, g]; ring) measurableSet_Ioi
  have hhead : ∫ r in Ioc (0 : ℝ) (n : ℝ), g r ≤
      ((2 / π) * (60 / 100 : ℝ) ^ 4 * (5 / 8 : ℝ)) / (n : ℝ) := by
    have hm1 : ∫ r in Ioc (0 : ℝ) (n : ℝ), g r ≤
        ∫ r in Ioc (0 : ℝ) (n : ℝ), (2 / π) * besselJ (n : ℝ) r ^ 4 :=
      setIntegral_mono_on (hg_int.mono_set Ioc_subset_Ioi_self)
        ((((continuous_besselJ_natCast n).pow 4).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).const_mul (2 / π)) measurableSet_Ioc fun r hr ↦ by
        have h0 := besselJ_zero_sq_le_two_div_pi_mul hr.1
        dsimp only [g]
        calc besselJ (n : ℝ) r ^ 4 * besselJ 0 r ^ 2 * r
            ≤ besselJ (n : ℝ) r ^ 4 * (2 / (π * r)) * r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h0 (by positivity)) hr.1.le
          _ = (2 / π) * besselJ (n : ℝ) r ^ 4 := by field_simp [pi_ne_zero, hr.1.ne']
    rw [integral_const_mul] at hm1
    have hexp_ub : exp (-((8 / 3 : ℝ) / 8)) ≤ 3 / 4 := by
      rw [show -((8 / 3 : ℝ) / 8) = -(1 / 3 : ℝ) by norm_num, exp_neg]
      exact (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr (by linarith [add_one_le_exp (1 / 3 : ℝ)])
    have h4 := integral_Ioc_besselJ_pow_exp_le (n := n) (by omega) 4 (κ := 8 / 3) (by norm_num)
      (by omega)
    have hp1 : (n : ℝ) ^ ((1 - (4 : ℕ)) / 3 : ℝ) = ((n : ℝ))⁻¹ := by
      rw [show ((1 - (4 : ℕ)) / 3 : ℝ) = -1 by norm_num, rpow_neg_one]
    have hmul : 1 / 4 + exp (-((8 / 3 : ℝ) / 8)) / (3 * (8 / 3 : ℝ) / 4) ≤ 5 / 8 := by linarith
    refine (hm1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))).trans ?_
    rw [hp1]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul (by positivity)) (by positivity)) (by positivity)
      ).trans_eq (by rw [div_eq_mul_inv]; ring)
  have hmid : ∫ r in Ioc (n : ℝ) R, g r ≤
      ((2 / π) * (85 / 100 : ℝ) ^ 4 * (121 / 200 : ℝ)) / (n : ℝ) := by
    set C : ℝ := (2 / π) * (85 / 100 : ℝ) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / 3)
    have hpt : ∀ r ∈ Ioc (n : ℝ) R, g r ≤ C := fun r hr ↦ by
      have hr0 : 0 < r := hn_pos.trans hr.1
      have h0 := besselJ_zero_sq_le_two_div_pi_mul hr0
      have h4 : besselJ (n : ℝ) r ^ 4 ≤ (85 / 100 : ℝ) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / 3) := by
        rw [show besselJ (n : ℝ) r ^ 4 = (|besselJ (n : ℝ) r| ^ 2) ^ 2 by rw [sq_abs]; ring]
        refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _)
          (abs_besselJ_natCast_le_rpow_neg_third hn r) 2) 2).trans_eq ?_
        rw [← pow_mul, mul_pow, ← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
      dsimp only [g, C]
      calc besselJ (n : ℝ) r ^ 4 * besselJ 0 r ^ 2 * r
          ≤ besselJ (n : ℝ) r ^ 4 * (2 / (π * r)) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (by positivity)) hr0.le
        _ = (2 / π) * besselJ (n : ℝ) r ^ 4 := by field_simp [pi_ne_zero, hr0.ne']
        _ ≤ (2 / π) * ((85 / 100 : ℝ) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = C := by dsimp only [C]; ring
    have hmono := setIntegral_mono_on
      (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hn_pos.le)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hn_lt_R.le)] at hmono
    have hRn : R - (n : ℝ) ≤ (121 / 200 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hdiff : (R - (n : ℝ)) * (R + (n : ℝ)) = (121 / 100 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [show (R - (n : ℝ)) * (R + (n : ℝ)) = R ^ 2 - (n : ℝ) ^ 2 by ring, hR_sq,
          add_sub_cancel_left]
        dsimp only [a]; rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
      have hle : R - (n : ℝ) ≤ ((121 / 100 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3)) / (2 * (n : ℝ)) := by
        rw [← hdiff]; exact (le_div_iff₀ (by positivity)).mpr
          (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hn_lt_R.le))
      refine hle.trans_eq ?_
      have hp : (n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        nth_rw 2 [← rpow_one (n : ℝ)]; rw [← rpow_sub hn_pos]; norm_num
      rw [show ((121 / 100 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3)) / (2 * (n : ℝ)) =
        (121 / 200 : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ)) by ring, hp]
    have hcomb : (n : ℝ) ^ (-(4 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = ((n : ℝ))⁻¹ := by
      rw [← rpow_add hn_pos, show -(4 : ℝ) / 3 + 1 / 3 = -1 by norm_num, rpow_neg_one]
    exact (hmono.trans (mul_le_mul_of_nonneg_right hRn (by dsimp [C]; positivity))).trans_eq
      (by dsimp [C]; rw [show (121 / 200 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) *
        (2 / π * (85 / 100) ^ 4 * (n : ℝ) ^ (-(4 : ℝ) / 3)) =
        ((2 / π) * (85 / 100 : ℝ) ^ 4 * (121 / 200 : ℝ)) *
          ((n : ℝ) ^ (-(4 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) by ring, hcomb, ← div_eq_mul_inv])
  have htail : ∫ r in Ioi R, g r ≤
      (4 / (π ^ 3 * (n : ℝ))) * log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    let P : ℝ → ℝ := fun r ↦ (4 / (π ^ 3 * (n : ℝ))) * log ((r - (n : ℝ)) / (r + (n : ℝ)))
    let p : ℝ → ℝ := fun r ↦ (8 / π ^ 3) / (r ^ 2 - (n : ℝ) ^ 2)
    have hP_d : ∀ r ∈ Ici R, HasDerivAt P (p r) r := fun r (hr : R ≤ r) ↦ by
      have hr_gt : (n : ℝ) < r := hn_lt_R.trans_le hr
      have hsub_pos : 0 < r - (n : ℝ) := sub_pos.mpr hr_gt
      have hadd_pos : 0 < r + (n : ℝ) := by linarith
      have hd_q : HasDerivAt (fun y : ℝ ↦ (y - (n : ℝ)) / (y + (n : ℝ)))
          (2 * (n : ℝ) / (r + (n : ℝ)) ^ 2) r :=
        (((hasDerivAt_id' r).sub_const (n : ℝ)).fun_div
          ((hasDerivAt_id' r).add_const (n : ℝ)) hadd_pos.ne').congr_deriv
          (by field_simp [hadd_pos.ne']; ring)
      refine ((hd_q.log (div_pos hsub_pos hadd_pos).ne').const_mul
        (4 / (π ^ 3 * (n : ℝ)))).congr_deriv ?_
      have hsq : r ^ 2 - (n : ℝ) ^ 2 ≠ 0 := (by nlinarith : 0 < r ^ 2 - (n : ℝ) ^ 2).ne'
      dsimp only [p]; field_simp [pi_ne_zero, hn_pos.ne', hsub_pos.ne', hadd_pos.ne', hsq]; ring
    have hP_tend : Tendsto P atTop (𝓝 0) := by
      have hq : Tendsto (fun r : ℝ ↦ (r - (n : ℝ)) / (r + (n : ℝ))) atTop (𝓝 1) := by
        have hev : (fun r : ℝ ↦ (r - (n : ℝ)) / (r + (n : ℝ))) =ᶠ[atTop]
            fun r : ℝ ↦ (1 - (n : ℝ) / r) / (1 + (n : ℝ) / r) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; field_simp [hr.ne']
        rw [tendsto_congr' hev]
        have h0 : Tendsto (fun r : ℝ ↦ (n : ℝ) / r) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa [Pi.div_def] using (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0 :
          Tendsto (fun r : ℝ ↦ 1 - (n : ℝ) / r) atTop (𝓝 1)).div
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0) one_ne_zero
      simpa [P, Function.comp_def] using
        ((ContinuousAt.tendsto (continuousAt_log one_ne_zero)).comp hq).const_mul
          (4 / (π ^ 3 * (n : ℝ)))
    have hp_int := integrableOn_Ioi_deriv_of_nonneg' hP_d (fun r hr ↦ by
      have : 0 < r ^ 2 - (n : ℝ) ^ 2 := by have := hn_lt_R.trans hr; nlinarith
      dsimp [p]; positivity) hP_tend
    have hp_val := integral_Ioi_of_hasDerivAt_of_tendsto' hP_d hp_int hP_tend
    have hmono := setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi (hn_pos.trans hn_lt_R).le))
      hp_int measurableSet_Ioi fun r (hr : R < r) ↦ show g r ≤ p r from by
        have hr_gt : (n : ℝ) < r := hn_lt_R.trans hr; have hr0 : 0 < r := hn_pos.trans hr_gt
        have hsq_pos : 0 < r ^ 2 - (n : ℝ) ^ 2 := by nlinarith
        have h4 : besselJ (n : ℝ) r ^ 4 ≤ 4 / (π ^ 2 * (r ^ 2 - (n : ℝ) ^ 2)) :=
          (show besselJ (n : ℝ) r ^ 4 = (besselJ (n : ℝ) r ^ 2) ^ 2 by ring).trans_le
            ((pow_le_pow_left₀ (sq_nonneg _) (besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub hn1
              hr_gt) 2).trans_eq (by rw [div_pow, mul_pow, sq_sqrt hsq_pos.le]; ring))
        have h0 := besselJ_zero_sq_le_two_div_pi_mul hr0; dsimp only [g, p]
        calc besselJ (n : ℝ) r ^ 4 * besselJ 0 r ^ 2 * r
            ≤ (4 / (π ^ 2 * (r ^ 2 - (n : ℝ) ^ 2))) * (2 / (π * r)) * r := by gcongr
          _ = (8 / π ^ 3) / (r ^ 2 - (n : ℝ) ^ 2) := by
              field_simp [pi_ne_zero, hr0.ne', hsq_pos.ne']; ring
    have hPR_le : 0 - P R ≤ (4 / (π ^ 3 * (n : ℝ))) * log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hsub_pos : 0 < R - (n : ℝ) := sub_pos.mpr hn_lt_R
      have hadd_pos : 0 < R + (n : ℝ) := by linarith
      rw [show 0 - P R = (4 / (π ^ 3 * (n : ℝ))) * log ((R + (n : ℝ)) / (R - (n : ℝ))) by
        dsimp only [P]; rw [zero_sub, ← mul_neg, ← log_inv, inv_div]]
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos hadd_pos hsub_pos) ?_) (by positivity)
      have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn23_gt : (7 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
        by_contra! hlt
        have h3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le] at h3; norm_num at h3; nlinarith
      have ha2 : a ^ 2 = (121 / 100 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
        dsimp only [a]; rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
      have ha_le : a ^ 2 ≤ (121 / 700 : ℝ) * (n : ℝ) ^ 2 := by
        have hp : (n : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ 2 := by
          rw [← rpow_add hn_pos]; norm_num
        rw [ha2]; linarith [(mul_le_mul_of_nonneg_right hn23_gt (rpow_nonneg hn_pos.le _)).trans_eq
          (by rw [mul_comm, hp])]
      have hR_le : R ≤ (11 / 10 : ℝ) * (n : ℝ) := by
        rw [← sqrt_sq (by positivity : 0 ≤ (11 / 10 : ℝ) * (n : ℝ))]
        exact sqrt_le_sqrt (by nlinarith)
      have hquot : (R + (n : ℝ)) / (R - (n : ℝ)) = (R + (n : ℝ)) ^ 2 / a ^ 2 := by
        rw [div_eq_div_iff hsub_pos.ne' (pow_ne_zero 2 ha_pos.ne')]
        calc (R + (n : ℝ)) * a ^ 2 = (R + (n : ℝ)) * (R ^ 2 - (n : ℝ) ^ 2) := by rw [hR_sq]; ring
          _ = (R + (n : ℝ)) ^ 2 * (R - (n : ℝ)) := by ring
      have hnum_le : (R + (n : ℝ)) ^ 2 ≤ (21 / 10 : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
        (pow_le_pow_left₀ hadd_pos.le (by linarith : R + (n : ℝ) ≤ (21 / 10 : ℝ) * (n : ℝ)) 2
          ).trans_eq (by ring)
      have hdiv_n : (n : ℝ) ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← rpow_natCast (n : ℝ), ← rpow_sub hn_pos]; norm_num
      rw [hquot]
      calc (R + (n : ℝ)) ^ 2 / a ^ 2 ≤ ((21 / 10 : ℝ) ^ 2 * (n : ℝ) ^ 2) / a ^ 2 :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (441 / 121 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [ha2, ← hdiv_n]; ring
        _ ≤ 1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith [rpow_nonneg hn_pos.le ((2 : ℝ) / 3)]
    exact hmono.trans (hp_val.trans_le hPR_le)
  have h2pi : 2 / π ≤ 2 / 3.1415 := div_le_div_of_nonneg_left zero_le_two (by norm_num) pi_gt_d4.le
  have hrem_le : ((2 / π) * (60 / 100 : ℝ) ^ 4 * (5 / 8 : ℝ)) / (n : ℝ) +
      ((2 / π) * (85 / 100 : ℝ) ^ 4 * (121 / 200 : ℝ)) / (n : ℝ) ≤ 1 / (3 * (n : ℝ)) := by
    have hsum : (2 / π) * ((60 / 100 : ℝ) ^ 4 * (5 / 8 : ℝ) +
        (85 / 100 : ℝ) ^ 4 * (121 / 200 : ℝ)) ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_right h2pi (by norm_num)).trans (by norm_num)
    rw [← add_div, show 1 / (3 * (n : ℝ)) = (1 / 3 : ℝ) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  calc besselSexticDiag n n 0 = ∫ r in Ioi (0 : ℝ), g r := by
        rw [besselSexticDiag_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
          simp only [Int.cast_natCast, Int.cast_zero, g]; ring
    _ = (∫ r in Ioc (0 : ℝ) (n : ℝ), g r) + (∫ r in Ioc (n : ℝ) R, g r) + ∫ r in Ioi R, g r :=
        setIntegral_split_two hn_pos.le hn_lt_R.le hg_int
    _ ≤ (4 / (π ^ 3 * (n : ℝ))) * log (1 + 4 * (n : ℝ) ^ ((2 : ℝ) / 3)) + 1 / (3 * (n : ℝ)) := by
        linarith

private lemma exp_one_fifth_pow_bounds :
    (1 / 3 : ℝ) * exp (4 / 5 : ℝ) ≤ 3 / 4 ∧ (1 / 2 : ℝ) * exp (3 / 5 : ℝ) ≤ 23 / 25 := by
  have hb := Real.exp_bound (x := -(1 / 5 : ℝ)) (by norm_num) (n := 4) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hb
  norm_num [Nat.factorial] at hb
  have h1 : exp (1 / 5 : ℝ) ≤ 12000 / 9823 := by
    rw [← inv_inv (exp (1 / 5 : ℝ)), ← exp_neg, show (12000 / 9823 : ℝ) = (9823 / 12000)⁻¹ by
      norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [(abs_sub_le_iff.mp hb).2])
  constructor
  · exact (mul_le_mul_of_nonneg_left ((show exp (4 / 5 : ℝ) = (exp (1 / 5 : ℝ)) ^ 4 by
      rw [← exp_natCast_mul]; congr 1; norm_num).trans_le (pow_le_pow_left₀ (exp_pos _).le h1 4))
      (by norm_num)).trans (by norm_num)
  · exact (mul_le_mul_of_nonneg_left ((show exp (3 / 5 : ℝ) = (exp (1 / 5 : ℝ)) ^ 3 by
      rw [← exp_natCast_mul]; congr 1; norm_num).trans_le (pow_le_pow_left₀ (exp_pos _).le h1 3))
      (by norm_num)).trans (by norm_num)

private lemma integral_Ioc_besselJ_sq_mul_r_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1) :
    ∫ r in Ioc (0 : ℝ) (p * (n : ℝ)), besselJ (n : ℝ) r ^ 2 * r ≤
      (p ^ 2 / (2 * q)) * (n : ℝ) * besselJ (n : ℝ) (p * (n : ℝ)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp_lt : p < 1 := by nlinarith [sq_pos_of_pos hq]
  set r₀ : ℝ := p * (n : ℝ)
  have hr₀_pos : 0 < r₀ := mul_pos hp hn_pos
  have hr₀_lt : r₀ < (n : ℝ) := by dsimp [r₀]; nlinarith
  let H : ℝ → ℝ := fun r ↦ r ^ 2 * besselJ (n : ℝ) r ^ 2 / (2 * q * (n : ℝ))
  let h : ℝ → ℝ := fun r ↦ (2 * r * besselJ (n : ℝ) r ^ 2 +
    2 * r ^ 2 * besselJ (n : ℝ) r * deriv (besselJ (n : ℝ)) r) / (2 * q * (n : ℝ))
  have hH_d : ∀ r ∈ uIcc (0 : ℝ) r₀, HasDerivAt H (h r) r := fun r _ ↦
    (((hasDerivAt_pow 2 r).fun_mul
      ((analyticAt_besselJ_natCast n r).differentiableAt.hasDerivAt.pow 2)).div_const
      (2 * q * (n : ℝ))).congr_deriv (by dsimp only [h]; simp only [Pi.pow_apply]; ring)
  have hh_cont : Continuous h := (((by fun_prop : Continuous fun r : ℝ ↦ 2 * r).mul
    ((continuous_besselJ_natCast n).pow 2)).add (((by fun_prop : Continuous fun r : ℝ ↦
    2 * r ^ 2).mul (continuous_besselJ_natCast n)).mul (continuous_iff_continuousAt.mpr fun z ↦
    (analyticAt_besselJ_natCast n z).deriv.continuousAt))).div_const _
  have hmono : ∫ r in (0 : ℝ)..r₀, (besselJ (n : ℝ) r ^ 2 * r) ≤ ∫ r in (0 : ℝ)..r₀, h r := by
    rw [intervalIntegral.integral_of_le hr₀_pos.le, intervalIntegral.integral_of_le hr₀_pos.le]
    refine setIntegral_mono_on
      ((((continuous_besselJ_natCast n).pow 2).mul continuous_id).continuousOn.integrableOn_Icc
        |>.mono_set Ioc_subset_Icc_self)
      (hh_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      fun r hr ↦ ?_
    have hJ_pos := besselJ_natCast_pos_le_self hn hr.1 (hr.2.trans hr₀_lt.le)
    have hrt_ge : q * (n : ℝ) ≤ √((n : ℝ) ^ 2 - r ^ 2) := by
      rw [← sqrt_sq (by positivity : 0 ≤ q * (n : ℝ))]
      refine sqrt_le_sqrt ?_
      have hr2 := pow_le_pow_left₀ hr.1.le hr.2 2
      dsimp only [r₀] at hr2
      have hid : (n : ℝ) ^ 2 - (p * (n : ℝ)) ^ 2 = (q * (n : ℝ)) ^ 2 := by
        linear_combination -(n : ℝ) ^ 2 * hpq
      linarith
    have hprod_ge : q * (n : ℝ) * besselJ (n : ℝ) r ≤ r * deriv (besselJ (n : ℝ)) r := by
      have := (le_div_iff₀ hJ_pos).mp (hrt_ge.trans (besselJ_riccati_ge_sqrt hn hr.1
        (hr.2.trans_lt hr₀_lt))); linarith
    dsimp only [h]; rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hprod_ge
      (mul_nonneg (mul_nonneg zero_le_two hr.1.le) hJ_pos.le)
    have hid1 : 2 * r * besselJ (n : ℝ) r * (q * (n : ℝ) * besselJ (n : ℝ) r) =
        besselJ (n : ℝ) r ^ 2 * r * (2 * q * (n : ℝ)) := by ring
    have hid2 : 2 * r * besselJ (n : ℝ) r * (r * deriv (besselJ (n : ℝ)) r) =
        2 * r ^ 2 * besselJ (n : ℝ) r * deriv (besselJ (n : ℝ)) r := by ring
    have hnn : 0 ≤ 2 * r * besselJ (n : ℝ) r ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_two hr.1.le) (sq_nonneg _)
    linarith
  rw [← intervalIntegral.integral_of_le hr₀_pos.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_d (hh_cont.intervalIntegrable 0 r₀),
    show H 0 = 0 by simp [H], sub_zero] at hmono
  exact hmono.trans_eq (by dsimp [H, r₀]; field_simp [hq.ne', hn_pos.ne'])

private lemma besselSexticDiag_le_forty_one_of_eight {n m k : ℕ} (hn : 8 ≤ n) (hm : 2 * m ≤ n)
    (hk : 2 * k ≤ n) : besselSexticDiag n m k ≤ (41 / 100 : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set r₁ : ℝ := (3 / 5 : ℝ) * (n : ℝ)
  set r₂ : ℝ := (4 / 5 : ℝ) * (n : ℝ)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  let g : ℝ → ℝ := fun r ↦ besselJ (n : ℝ) r ^ 2 * besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2 * r
  have hg_int : IntegrableOn g (Ioi 0) := (integrableOn_besselSexticDiag n m k).congr_fun
    (fun r _ ↦ by simp only [Int.cast_natCast, g]) measurableSet_Ioi
  have hz1 : ∫ r in Ioc (0 : ℝ) r₁, g r ≤ (13 / 1000 : ℝ) / (n : ℝ) := by
    have hseq : ∀ p : ℕ, 8 ≤ p → (p : ℝ) ^ ((4 : ℝ) / 3) * (3 / 4 : ℝ) ^ (2 * p) ≤
        16 * (3 / 4 : ℝ) ^ 16 := fun p hp ↦ by
      induction p, hp using Nat.le_induction with
      | base =>
        push_cast
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      | succ p hp ih =>
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
        have h8 : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hq_le : (((p + 1 : ℕ) : ℝ) / (p : ℝ)) ^ ((4 : ℝ) / 3) ≤ (4 / 3 : ℝ) ^ 2 :=
          (rpow_le_rpow_of_exponent_le (by rw [one_le_div hp_pos]; push_cast; linarith)
            (by norm_num : (4 : ℝ) / 3 ≤ 2)).trans_eq (rpow_natCast _ 2) |>.trans
            ((pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hp_pos]; push_cast; linarith :
              ((p + 1 : ℕ) : ℝ) / (p : ℝ) ≤ 9 / 8) 2).trans (by norm_num))
        have hrew : ((p + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) =
            (((p + 1 : ℕ) : ℝ) / (p : ℝ)) ^ ((4 : ℝ) / 3) * (p : ℝ) ^ ((4 : ℝ) / 3) := by
          rw [div_rpow (by positivity) hp_pos.le]; field_simp [(rpow_pos_of_pos hp_pos _).ne']
        rw [hrew, show 2 * (p + 1) = 2 * p + 2 by omega, pow_add]
        calc ((((p + 1 : ℕ) : ℝ) / (p : ℝ)) ^ ((4 : ℝ) / 3) * (p : ℝ) ^ ((4 : ℝ) / 3)) *
              ((3 / 4 : ℝ) ^ (2 * p) * (3 / 4 : ℝ) ^ 2)
            = ((((p + 1 : ℕ) : ℝ) / (p : ℝ)) ^ ((4 : ℝ) / 3) * (3 / 4 : ℝ) ^ 2) *
                ((p : ℝ) ^ ((4 : ℝ) / 3) * (3 / 4 : ℝ) ^ (2 * p)) := by ring
          _ ≤ ((4 / 3 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 2) *
                ((p : ℝ) ^ ((4 : ℝ) / 3) * (3 / 4 : ℝ) ^ (2 * p)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_le (by positivity))
                (by positivity)
          _ = (p : ℝ) ^ ((4 : ℝ) / 3) * (3 / 4 : ℝ) ^ (2 * p) := by norm_num
          _ ≤ 16 * (3 / 4 : ℝ) ^ 16 := ih
    have hm1 : ∫ r in Ioc (0 : ℝ) r₁, g r ≤ ∫ r in Ioc (0 : ℝ) r₁, (besselJ (n : ℝ) r ^ 2 * r) :=
      setIntegral_mono_on (hg_int.mono_set Ioc_subset_Ioi_self)
        ((((continuous_besselJ_natCast n).pow 2).mul continuous_id).continuousOn.integrableOn_Icc
          |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun r hr ↦ by
        have hm1 : besselJ (m : ℝ) r ^ 2 ≤ 1 := by
          have := abs_besselJ_int_le_one (m : ℤ) r; rw [Int.cast_natCast] at this
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        have hk1 : besselJ (k : ℝ) r ^ 2 ≤ 1 := by
          have := abs_besselJ_int_le_one (k : ℤ) r; rw [Int.cast_natCast] at this
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        have hmk : besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (besselJ (m : ℝ) r), sq_nonneg (besselJ (k : ℝ) r)]
        dsimp only [g]
        calc besselJ (n : ℝ) r ^ 2 * besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2 * r
            = (besselJ (n : ℝ) r ^ 2 * r) * (besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2) := by
              ring
          _ ≤ (besselJ (n : ℝ) r ^ 2 * r) * 1 :=
              mul_le_mul_of_nonneg_left hmk (mul_nonneg (sq_nonneg _) hr.1.le)
          _ = besselJ (n : ℝ) r ^ 2 * r := mul_one _
    have hJr₁ : besselJ (n : ℝ) r₁ ^ 2 ≤
        (60 / 100 : ℝ) ^ 2 * (n : ℝ) ^ (-(2 : ℝ) / 3) * (3 / 4 : ℝ) ^ (2 * n) := by
      have hpos := besselJ_natCast_pos_le_self hn1 hr₁_pos (by dsimp [r₁]; linarith)
      have hbase : ((3 / 5 : ℝ) / (1 + 4 / 5)) * exp (4 / 5 : ℝ) ≤ 3 / 4 := by
        rw [show (3 / 5 : ℝ) / (1 + 4 / 5) = 1 / 3 by norm_num]
        exact exp_one_fifth_pow_bounds.1
      have hdec := (besselJ_mul_le_of_sq_add_sq_eq_one hn1 (p := 3 / 5) (q := 4 / 5)
        (by norm_num) (by norm_num) (by norm_num)).trans
        (mul_le_mul (besselJ_natCast_self_le_sixty_div_hundred hn)
          (pow_le_pow_left₀ (by positivity) hbase n) (by positivity) (by positivity))
      have hp : ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
      exact (pow_le_pow_left₀ hpos.le hdec 2).trans_eq
        (by rw [mul_pow, mul_pow, hp, ← pow_mul, mul_comm n 2])
    have hn_comb : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) := by
      have h1 : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        nth_rw 1 [← rpow_one (n : ℝ)]; rw [← rpow_add hn_pos]; norm_num
      have h2 : (n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        nth_rw 2 [← rpow_one (n : ℝ)]; rw [← rpow_sub hn_pos]; norm_num
      rw [h1, h2]
    refine (hm1.trans (integral_Ioc_besselJ_sq_mul_r_le hn1 (p := 3 / 5) (q := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num))).trans ?_
    calc ((3 / 5 : ℝ) ^ 2 / (2 * (4 / 5 : ℝ))) * (n : ℝ) * besselJ (n : ℝ) r₁ ^ 2
        ≤ (9 / 40 : ℝ) * (n : ℝ) * ((60 / 100 : ℝ) ^ 2 * (n : ℝ) ^ (-(2 : ℝ) / 3) *
            (3 / 4 : ℝ) ^ (2 * n)) := by
          rw [show (3 / 5 : ℝ) ^ 2 / (2 * (4 / 5 : ℝ)) = 9 / 40 by norm_num]
          exact mul_le_mul_of_nonneg_left hJr₁ (by positivity)
      _ = ((9 / 40 : ℝ) * (60 / 100 : ℝ) ^ 2) *
            (((n : ℝ) ^ ((4 : ℝ) / 3) * (3 / 4 : ℝ) ^ (2 * n)) / (n : ℝ)) := by
          rw [show (9 / 40 : ℝ) * (n : ℝ) * ((60 / 100 : ℝ) ^ 2 * (n : ℝ) ^ (-(2 : ℝ) / 3) *
              (3 / 4 : ℝ) ^ (2 * n)) = ((9 / 40 : ℝ) * (60 / 100 : ℝ) ^ 2) *
              (((n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3)) * (3 / 4 : ℝ) ^ (2 * n)) by ring,
            hn_comb]; ring
      _ ≤ ((9 / 40 : ℝ) * (60 / 100 : ℝ) ^ 2) * ((16 * (3 / 4 : ℝ) ^ 16) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hseq n hn) hn_pos.le) (by norm_num)
      _ ≤ (13 / 1000 : ℝ) / (n : ℝ) := by rw [← mul_div_assoc]; gcongr; norm_num
  have hmk_wkb : ∀ r : ℝ, r₁ < r →
      besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2 ≤ 4 / (π ^ 2 * (r ^ 2 - ((n : ℝ) / 2) ^ 2)) :=
    fun r hr ↦ by
      have hr0 : 0 < r := hr₁_pos.trans hr
      have h2m : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
      have h2k : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      have hden_pos : 0 < r ^ 2 - ((n : ℝ) / 2) ^ 2 := by dsimp [r₁] at hr; nlinarith
      have hbd (j : ℕ) (hj : (2 * j : ℝ) ≤ (n : ℝ)) :
          besselJ (j : ℝ) r ^ 2 ≤ 2 / (π * √(r ^ 2 - ((n : ℝ) / 2) ^ 2)) :=
        (besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub_all j hr0
          (by dsimp [r₁] at hr; linarith)).trans
          (div_le_div_of_nonneg_left zero_le_two (mul_pos pi_pos (sqrt_pos.mpr hden_pos))
            (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
              pi_pos.le))
      exact (mul_le_mul (hbd m h2m) (hbd k h2k) (sq_nonneg _) (by positivity)).trans_eq
        (by rw [div_mul_div_comm, mul_mul_mul_comm, mul_self_sqrt hden_pos.le]; ring)
  have hz2 : ∫ r in Ioc r₁ r₂, g r ≤ (47 / 1000 : ℝ) / (n : ℝ) := by
    set C₂ : ℝ := 400 / (11 * π ^ 2 * (n : ℝ) ^ 2)
    have hm1 : ∫ r in Ioc r₁ r₂, g r ≤ ∫ r in Ioc r₁ r₂, C₂ * (besselJ (n : ℝ) r ^ 2 * r) :=
      setIntegral_mono_on (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hr₁_pos.le)))
        (((((continuous_besselJ_natCast n).pow 2).mul continuous_id).continuousOn.integrableOn_Icc
          |>.mono_set Ioc_subset_Icc_self).const_mul C₂) measurableSet_Ioc fun r hr ↦ by
        have hr2 := pow_le_pow_left₀ hr₁_pos.le hr.1.le 2
        have hden : (11 / 100 : ℝ) * (n : ℝ) ^ 2 ≤ r ^ 2 - ((n : ℝ) / 2) ^ 2 := by
          dsimp [r₁] at hr2; linarith
        have hmk := (hmk_wkb r hr.1).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hden (by positivity)))
        dsimp only [g, C₂]
        calc besselJ (n : ℝ) r ^ 2 * besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2 * r
            = (besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2) * (besselJ (n : ℝ) r ^ 2 * r) := by
              ring
          _ ≤ (4 / (π ^ 2 * ((11 / 100 : ℝ) * (n : ℝ) ^ 2))) * (besselJ (n : ℝ) r ^ 2 * r) :=
              mul_le_mul_of_nonneg_right hmk (mul_nonneg (sq_nonneg _) (hr₁_pos.trans hr.1).le)
          _ = (400 / (11 * π ^ 2 * (n : ℝ) ^ 2)) * (besselJ (n : ℝ) r ^ 2 * r) := by ring
    rw [integral_const_mul] at hm1
    have hsub_int : ∫ r in Ioc r₁ r₂, (besselJ (n : ℝ) r ^ 2 * r) ≤
        ∫ r in Ioc (0 : ℝ) r₂, (besselJ (n : ℝ) r ^ 2 * r) :=
      setIntegral_mono_set
        ((((continuous_besselJ_natCast n).pow 2).mul continuous_id).continuousOn.integrableOn_Icc
          |>.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1.le)
        (Filter.Eventually.of_forall fun r hr ↦ ⟨hr₁_pos.trans hr.1, hr.2⟩)
    have hJr₂ : besselJ (n : ℝ) r₂ ^ 2 ≤ (60 / 100 : ℝ) ^ 2 * (1 / 4 : ℝ) * (23 / 25 : ℝ) ^ 16 := by
      have hpos := besselJ_natCast_pos_le_self hn1 (hr₁_pos.trans hr₁₂) (by dsimp [r₂]; linarith)
      have hbase : ((4 / 5 : ℝ) / (1 + 3 / 5)) * exp (3 / 5 : ℝ) ≤ 23 / 25 := by
        rw [show (4 / 5 : ℝ) / (1 + 3 / 5) = 1 / 2 by norm_num]
        exact exp_one_fifth_pow_bounds.2
      have hdec := (besselJ_mul_le_of_sq_add_sq_eq_one hn1 (p := 4 / 5) (q := 3 / 5)
        (by norm_num) (by norm_num) (by norm_num)).trans
        (mul_le_mul (besselJ_natCast_self_le_sixty_div_hundred hn)
          (pow_le_pow_left₀ (by positivity) hbase n) (by positivity) (by positivity))
      have hn_rpow : (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 4 := by
        rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, rpow_neg hn_pos.le,
          show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
        refine inv_anti₀ (by norm_num) ?_
        calc (4 : ℝ) = (8 : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num)]
              norm_num
          _ ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := rpow_le_rpow (by norm_num) hn8 (by norm_num)
      have hpow16 : (23 / 25 : ℝ) ^ (2 * n) ≤ (23 / 25 : ℝ) ^ 16 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hp : ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
      exact (pow_le_pow_left₀ hpos.le hdec 2).trans (by
        rw [mul_pow, mul_pow, hp, ← pow_mul, mul_comm n 2]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow (by norm_num)) hpow16
          (by positivity) (by positivity))
    have h4pi : 1 / π ^ 2 ≤ 1 / (3.1415 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_lt_pow_left₀ pi_gt_d4 (by norm_num) two_ne_zero).le
    refine (hm1.trans (mul_le_mul_of_nonneg_left (hsub_int.trans
      (integral_Ioc_besselJ_sq_mul_r_le hn1 (p := 4 / 5) (q := 3 / 5)
        (by norm_num) (by norm_num) (by norm_num))) (by dsimp [C₂]; positivity))).trans ?_
    dsimp only [C₂]
    calc (400 / (11 * π ^ 2 * (n : ℝ) ^ 2)) *
          (((4 / 5 : ℝ) ^ 2 / (2 * (3 / 5 : ℝ))) * (n : ℝ) * besselJ (n : ℝ) r₂ ^ 2)
        ≤ (400 / (11 * π ^ 2 * (n : ℝ) ^ 2)) *
            ((8 / 15 : ℝ) * (n : ℝ) * ((60 / 100 : ℝ) ^ 2 * (1 / 4 : ℝ) *
              (23 / 25 : ℝ) ^ 16)) := by
          rw [show (4 / 5 : ℝ) ^ 2 / (2 * (3 / 5 : ℝ)) = 8 / 15 by norm_num]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJr₂ (by positivity))
            (by positivity)
      _ = ((400 / 11 : ℝ) * (8 / 15) * (60 / 100) ^ 2 * (1 / 4) * (23 / 25) ^ 16 *
            (1 / π ^ 2)) / (n : ℝ) := by field_simp [pi_ne_zero, hn_pos.ne']
      _ ≤ (47 / 1000 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h4pi (by norm_num)).trans (by norm_num)) hn_pos.le
  have hz3 : ∫ r in Ioi r₂, g r ≤ (333 / 1000 : ℝ) / (n : ℝ) := by
    set C₃ : ℝ := (4 / π ^ 2) * (64 / 39 : ℝ)
    have hC_int : IntegrableOn (fun r ↦ C₃ * (besselJ (n : ℝ) r ^ 2 / r)) (Ioi 0) :=
      (integrableOn_besselJ_sq_div hn1).const_mul C₃
    have hmono := setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi (hr₁_pos.trans hr₁₂).le))
      (hC_int.mono_set (Ioi_subset_Ioi (hr₁_pos.trans hr₁₂).le)) measurableSet_Ioi
      fun r (hr : r₂ < r) ↦ by
        have hr0 : 0 < r := (hr₁_pos.trans hr₁₂).trans hr
        have hden_pos : 0 < r ^ 2 - ((n : ℝ) / 2) ^ 2 := by dsimp [r₂] at hr; nlinarith
        have hmk := hmk_wkb r (hr₁₂.trans hr)
        have hrat : r ^ 2 / (r ^ 2 - ((n : ℝ) / 2) ^ 2) ≤ 64 / 39 := by
          rw [div_le_iff₀ hden_pos]
          have hr2 := pow_le_pow_left₀ (hr₁_pos.trans hr₁₂).le hr.le 2
          dsimp [r₂] at hr2; nlinarith
        dsimp only [g, C₃]
        calc besselJ (n : ℝ) r ^ 2 * besselJ (m : ℝ) r ^ 2 * besselJ (k : ℝ) r ^ 2 * r
            ≤ besselJ (n : ℝ) r ^ 2 * (4 / (π ^ 2 * (r ^ 2 - ((n : ℝ) / 2) ^ 2))) * r := by
              rw [mul_assoc (besselJ (n : ℝ) r ^ 2)]; gcongr
          _ = (4 / π ^ 2) * (r ^ 2 / (r ^ 2 - ((n : ℝ) / 2) ^ 2)) *
                (besselJ (n : ℝ) r ^ 2 / r) := by field_simp [pi_ne_zero, hr0.ne', hden_pos.ne']
          _ ≤ C₃ * (besselJ (n : ℝ) r ^ 2 / r) := by dsimp [C₃]; gcongr
    have hfull : ∫ r in Ioi r₂, C₃ * (besselJ (n : ℝ) r ^ 2 / r) ≤ C₃ * (1 / (2 * (n : ℝ))) :=
      (setIntegral_mono_set hC_int (ae_restrict_of_forall_mem measurableSet_Ioi
        fun r (hr : 0 < r) ↦ by dsimp [C₃]; positivity)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi (hr₁_pos.trans hr₁₂).le))).trans_eq
        (by rw [integral_const_mul, integral_Ioi_besselJ_sq_div hn1])
    have h4pi : 4 / π ^ 2 ≤ 4 / (3.1415 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_lt_pow_left₀ pi_gt_d4 (by norm_num) two_ne_zero).le
    have hC_num : C₃ / 2 ≤ 333 / 1000 := by
      dsimp only [C₃]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4pi (by norm_num))
        zero_le_two).trans (by norm_num)
    calc ∫ r in Ioi r₂, g r ≤ C₃ * (1 / (2 * (n : ℝ))) := hmono.trans hfull
      _ = (C₃ / 2) / (n : ℝ) := by ring
      _ ≤ (333 / 1000 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hC_num hn_pos.le
  calc besselSexticDiag n m k = ∫ r in Ioi (0 : ℝ), g r := by
        rw [besselSexticDiag_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by simp only [Int.cast_natCast, g]
    _ = (∫ r in Ioc (0 : ℝ) r₁, g r) + (∫ r in Ioc r₁ r₂, g r) + ∫ r in Ioi r₂, g r :=
        setIntegral_split_two hr₁_pos.le hr₁₂.le hg_int
    _ ≤ (13 / 1000 : ℝ) / (n : ℝ) + (47 / 1000 : ℝ) / (n : ℝ) + (333 / 1000 : ℝ) / (n : ℝ) :=
        add_le_add (add_le_add hz1 hz2) hz3
    _ ≤ (41 / 100 : ℝ) / (n : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le

/-- Explicit asymptotic upper bound on `besselSexticDiag n m k` when both `2 * m ≤ n` and
`2 * k ≤ n`: for `8 ≤ n`, `besselSexticDiag n m k ≤ (45 / 100) / n`. -/
theorem besselSexticDiag_le_of_two_mul_le_eight {n m k : ℕ} (hn : 8 ≤ n) (hm : 2 * m ≤ n)
    (hk : 2 * k ≤ n) : besselSexticDiag n m k ≤ (45 / 100 : ℝ) / (n : ℝ) :=
  (besselSexticDiag_le_forty_one_of_eight hn hm hk).trans
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n))

/-- Explicit asymptotic upper bound on `besselSexticDiag n m k` when both `2 * m ≤ n` and
`2 * k ≤ n`: for `20 ≤ n`, `besselSexticDiag n m k ≤ (41 / 100) / n`. -/
theorem besselSexticDiag_le_of_two_mul_le {n m k : ℕ} (hn : 20 ≤ n) (hm : 2 * m ≤ n)
    (hk : 2 * k ≤ n) : besselSexticDiag n m k ≤ (41 / 100 : ℝ) / (n : ℝ) :=
  besselSexticDiag_le_forty_one_of_eight (by omega) hm hk

/-- Explicit asymptotic upper bound on `besselSexticDiag n n k` independent of `k` when
`2 * k ≤ n`: for `20 ≤ n`, `besselSexticDiag n n k ≤ (35 / 100) * n ^ (-5 / 6)`. -/
theorem besselSexticDiag_nat_nat_le_of_two_mul_le {n k : ℕ} (hn : 20 ≤ n) (hk : 2 * k ≤ n) :
    besselSexticDiag n n k ≤ (35 / 100 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcs : besselSexticDiag n n k ^ 2 ≤ besselSexticDiag n n n * besselSexticDiag n k k := by
    calc besselSexticDiag n n k ^ 2 = besselSexticDiag n k n ^ 2 := by
          rw [besselSexticDiag_comm_mid_right]
      _ ≤ besselSexticDiag n n n * besselSexticDiag k k n := besselSexticDiag_sq_le n k n
      _ = besselSexticDiag n n n * besselSexticDiag n k k := by
          rw [besselSexticDiag_comm_left_right k k n]
  have hp : (n : ℝ) ^ (-(2 : ℝ) / 3) * ((n : ℝ))⁻¹ = ((n : ℝ) ^ (-(5 : ℝ) / 6)) ^ 2 := by
    rw [← rpow_neg_one (n : ℝ), ← rpow_add hn_pos, ← rpow_natCast ((n : ℝ) ^ _),
      ← rpow_mul hn_pos.le]; norm_num
  have hprod : besselSexticDiag n n n * besselSexticDiag n k k ≤
      ((35 / 100 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6)) ^ 2 :=
    calc besselSexticDiag n n n * besselSexticDiag n k k
        ≤ ((29 / 100 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3)) * ((41 / 100 : ℝ) / (n : ℝ)) :=
          mul_le_mul (besselSexticDiag_self_le_tight hn)
            (besselSexticDiag_le_of_two_mul_le hn hk hk)
            (besselSexticDiag_nonneg n k k) (by positivity)
      _ = ((29 / 100 : ℝ) * (41 / 100 : ℝ)) * ((n : ℝ) ^ (-(5 : ℝ) / 6)) ^ 2 := by
          rw [div_eq_mul_inv, ← hp]; ring
      _ ≤ ((35 / 100 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 6)) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hrt := sqrt_le_sqrt (hcs.trans hprod)
  rwa [sqrt_sq (besselSexticDiag_nonneg n n k), sqrt_sq (by positivity)] at hrt

end Real

end
