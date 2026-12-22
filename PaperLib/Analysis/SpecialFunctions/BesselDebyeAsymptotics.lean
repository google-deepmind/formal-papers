module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Large-Order Debye Asymptotics of Bessel Functions

This module defines Debye's large-order asymptotic approximation `Real.debyeBesselApprox` for
Bessel functions of the first kind `Real.besselJ` in the sub-turning-point regime `0 < z < α`
and establishes its exact asymptotic equivalence under standard Lean axioms in the regime
`α → +∞` with `z ^ 2 / α → 4 * c`:

1. **Debye large-order approximation**: `Real.debyeBesselApprox α z` and its unfolding
   `Real.debyeBesselApprox_def`, together with strict positivity `Real.debyeBesselApprox_pos` for
   `0 < z < α`.
2. **Main asymptotic theorem**: `Real.tendsto_besselJ_div_debyeApprox` proves that along any
   filter `F` where `α → +∞`, eventually `0 < z`, and `z ^ 2 / α → 4 * c`, the ratio
   `Real.besselJ (α t) (z t) / Real.debyeBesselApprox (α t) (z t)` converges to `1`. The proof
   combines dominated convergence on the Bessel power series (yielding `exp (-c)`), continuous
   Stirling bounds (`PaperLib.Analysis.SpecialFunctions.StirlingGamma`), and an exact hyperbolic
   expansion of `√(α ^ 2 - z ^ 2) - α * arcosh (α / z)` (yielding `exp c`).
3. **Specializations and prefactor-sharpness witnesses**: fixed-argument (`c = 0`) and parabolic
   (`z = 2 √α`, `c = 1`) corollaries (`Real.tendsto_besselJ_div_debyeApprox_const` and
   `Real.tendsto_besselJ_div_debyeApprox_sqrt`), together with exact non-unit limits
   (`√π ≠ 1` and `(√π)⁻¹ ≠ 1`) showing that replacing `√(2 * π)` by `π * √2` breaks the unit
   asymptotic ratio (`Real.tendsto_besselJ_div_pi_sqrt_two_debye`,
   `Real.not_tendsto_besselJ_div_pi_sqrt_two_debye`,
   `Real.tendsto_pi_sqrt_two_debye_div_besselJ`,
   `Real.not_tendsto_pi_sqrt_two_debye_div_besselJ`).

## Main declarations

* `Real.debyeBesselApprox`, `Real.debyeBesselApprox_def`, `Real.debyeBesselApprox_pos`:
  Debye's large-order Bessel approximation and positivity on `0 < z < α`.
* `Real.tendsto_besselJ_div_debyeApprox`: general filter limit `J_α(z) / debyeBesselApprox α z → 1`
  under `α → +∞`, `0 < z`, and `z ^ 2 / α → 4 * c`.
* `Real.tendsto_besselJ_div_debyeApprox_const`, `Real.tendsto_besselJ_div_debyeApprox_sqrt`:
  fixed-argument (`c = 0`) and parabolic (`c = 1`) specializations.
* `Real.tendsto_besselJ_div_pi_sqrt_two_debye`,
  `Real.not_tendsto_besselJ_div_pi_sqrt_two_debye`,
  `Real.tendsto_pi_sqrt_two_debye_div_besselJ`,
  `Real.not_tendsto_pi_sqrt_two_debye_div_besselJ`: prefactor-sharpness limits at `z = 1`
  demonstrating `√π ≠ 1` and `(√π)⁻¹ ≠ 1` when `√(2 * π)` is replaced by `π * √2`.

## Source correspondence

* Watson, *A Treatise on the Theory of Bessel Functions*, Cambridge University Press (1944),
  Chapter VIII, Section 8.4 (Debye's large-order expansions).

## References

* S. M. Nagiyev, A. M. Jafarova, E. I. Jafarov, *The Wigner function of a semiconfined harmonic
  oscillator model with a position-dependent effective mass*, arXiv:2302.12673 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Debye's large-order Bessel approximation -/

/-- Debye's large-order asymptotic approximation to `Real.besselJ α z` in the sub-turning-point
regime `0 < z < α`:
`(√(2 * π) * (α ^ 2 - z ^ 2) ^ (1 / 4 : ℝ))⁻¹ * exp (√(α ^ 2 - z ^ 2) - α * arcosh (α / z))`. -/
def debyeBesselApprox (α z : ℝ) : ℝ :=
  (sqrt (2 * π) * (α ^ 2 - z ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
    exp (sqrt (α ^ 2 - z ^ 2) - α * arcosh (α / z))

/-- Unfolding formula for `Real.debyeBesselApprox`. -/
theorem debyeBesselApprox_def (α z : ℝ) :
    debyeBesselApprox α z =
      (sqrt (2 * π) * (α ^ 2 - z ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
        exp (sqrt (α ^ 2 - z ^ 2) - α * arcosh (α / z)) := by rfl

/-- Strict positivity of `Real.debyeBesselApprox α z` for `0 < z < α`. -/
theorem debyeBesselApprox_pos {α z : ℝ} (hz : 0 < z) (hza : z < α) :
    0 < debyeBesselApprox α z := by
  have hdiff : 0 < α ^ 2 - z ^ 2 := by nlinarith
  rw [debyeBesselApprox_def]
  exact mul_pos (inv_pos.mpr (mul_pos (sqrt_pos.mpr two_pi_pos) (rpow_pos_of_pos hdiff _)))
    (exp_pos _)

/-! ### Series, Stirling, and hyperbolic-phase limits -/

private noncomputable def besselSeriesFactor (a w : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (j.factorial : ℝ) * ∏ m ∈ Finset.range j, (w ^ 2 / 4 / (a + 1 + m))

private lemma besselJ_eq_leading_mul_besselSeriesFactor {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    besselJ a w = (w / 2) ^ a / Gamma (a + 1) * besselSeriesFactor a w := by
  have hw2 : 0 < w / 2 := half_pos hw
  have hGa : Gamma (a + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hsum := hasSum_besselJ a w
  have hterm (j : ℕ) :
      (-1 : ℝ) ^ j * (w / 2) ^ (2 * j + a) / (j.factorial * Gamma (j + a + 1)) =
        ((w / 2) ^ a / Gamma (a + 1)) *
          ((-1 : ℝ) ^ j / (j.factorial : ℝ) * ∏ m ∈ Finset.range j, (w ^ 2 / 4 / (a + 1 + m))) := by
    have hpow : (w / 2) ^ (2 * j + a) = (w / 2) ^ a * (w ^ 2 / 4) ^ j := by
      rw [show (2 : ℝ) * j + a = a + ((2 * j : ℕ) : ℝ) by push_cast; ring, rpow_add hw2,
        rpow_natCast, div_pow, pow_mul 2, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_mul, ← div_pow]
    have hgam : Gamma ((j : ℝ) + a + 1) = (∏ m ∈ Finset.range j, (a + 1 + m)) * Gamma (a + 1) := by
      rw [show (j : ℝ) + a + 1 = (a + 1) + j by ring]
      exact (prod_range_add_mul_Gamma (by linarith : 0 < a + 1) j).symm
    have hprod_div :
        (w ^ 2 / 4) ^ j / ∏ m ∈ Finset.range j, (a + 1 + m) =
          ∏ m ∈ Finset.range j, (w ^ 2 / 4 / (a + 1 + m)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hprod_ne : ∏ m ∈ Finset.range j, (a + 1 + (m : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ by linarith [m.cast_nonneg (α := ℝ)]
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [hpow, hgam, ← hprod_div]
    field_simp [hGa, hprod_ne, hjf]
  rw [← hsum.tsum_eq]
  simp_rw [hterm, tsum_mul_left]
  rfl

private lemma tendsto_besselSeriesFactor {ι : Type*} {F : Filter ι} {α z : ι → ℝ} (c : ℝ)
    (hα : Tendsto α F atTop) (hz : ∀ᶠ t in F, 0 < z t)
    (hlim : Tendsto (fun t ↦ (z t) ^ 2 / α t) F (𝓝 (4 * c))) :
    Tendsto (fun t ↦ besselSeriesFactor (α t) (z t)) F (𝓝 (exp (-c))) := by
  let M : ℝ := |c| + 1
  have hM_pos : 0 < M := by positivity
  have hα_pos : ∀ᶠ t in F, 0 < α t := hα.eventually (eventually_gt_atTop 0)
  have hbd_sq : ∀ᶠ t in F, (z t) ^ 2 / α t < 4 * c + 1 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  have h_bound :
      ∀ᶠ t in F, ∀ j : ℕ,
        ‖(-1 : ℝ) ^ j / (j.factorial : ℝ) *
            ∏ m ∈ Finset.range j, (z t ^ 2 / 4 / (α t + 1 + m))‖ ≤
          M ^ j / (j.factorial : ℝ) := by
    filter_upwards [hα_pos, hz, hbd_sq] with t htα htz htsq j
    have hratio : z t ^ 2 / (4 * α t) ≤ M := by
      have hc : 4 * c + 1 ≤ 4 * M := by dsimp only [M]; linarith [le_abs_self c]
      rw [div_mul_eq_div_div, div_right_comm, div_le_iff₀ (by positivity : (0 : ℝ) < 4)]
      linarith
    have hfac (m : ℕ) : 0 ≤ z t ^ 2 / 4 / (α t + 1 + m) ∧ z t ^ 2 / 4 / (α t + 1 + m) ≤ M := by
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      refine ⟨by positivity, ?_⟩
      calc z t ^ 2 / 4 / (α t + 1 + m)
          ≤ z t ^ 2 / 4 / α t :=
            div_le_div_of_nonneg_left (by positivity) htα (by linarith)
        _ = z t ^ 2 / (4 * α t) := by ring
        _ ≤ M := hratio
    have hprod_le : (∏ m ∈ Finset.range j, (z t ^ 2 / 4 / (α t + 1 + m))) ≤ M ^ j := by
      induction j with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (hfac k).2 (hfac k).1 (pow_nonneg hM_pos.le k)
    have hprod_nn : 0 ≤ ∏ m ∈ Finset.range j, (z t ^ 2 / 4 / (α t + 1 + m)) :=
      Finset.prod_nonneg fun m _ ↦ (hfac m).1
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast,
      Real.norm_of_nonneg hprod_nn, one_div]
    calc (j.factorial : ℝ)⁻¹ * ∏ m ∈ Finset.range j, (z t ^ 2 / 4 / (α t + 1 + m))
        ≤ (j.factorial : ℝ)⁻¹ * M ^ j := by gcongr
      _ = M ^ j / (j.factorial : ℝ) := by ring
  have h_pt (j : ℕ) :
      Tendsto (fun t ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ) *
          ∏ m ∈ Finset.range j, (z t ^ 2 / 4 / (α t + 1 + m)))
        F (𝓝 ((-c) ^ j / (j.factorial : ℝ))) := by
    have hfac_lim (m : ℕ) :
        Tendsto (fun t ↦ z t ^ 2 / 4 / (α t + 1 + m)) F (𝓝 c) := by
      have hnum : Tendsto (fun t ↦ (z t ^ 2 / α t) / 4) F (𝓝 c) := by
        simpa [show 4 * c / 4 = c by ring] using hlim.div_const 4
      have hden : Tendsto (fun t ↦ (1 : ℝ) + (1 + (m : ℝ)) / α t) F (𝓝 1) := by
        have hinv : Tendsto (fun t ↦ (1 + (m : ℝ)) * (α t)⁻¹) F (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp hα).const_mul (1 + (m : ℝ))
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hα_pos] with t htα
      simp only [Pi.div_apply]
      field_simp [htα.ne', (by linarith [m.cast_nonneg (α := ℝ)] : α t + 1 + m ≠ 0)]
      ring
    have hprod :
        Tendsto (fun t ↦ ∏ m ∈ Finset.range j, (z t ^ 2 / 4 / (α t + 1 + m)))
          F (𝓝 (c ^ j)) := by
      induction j with
      | zero => simp [tendsto_const_nhds]
      | succ j ih =>
        simp_rw [Finset.prod_range_succ, pow_succ]
        exact ih.mul (hfac_lim j)
    have hmul := hprod.const_mul ((-1 : ℝ) ^ j / (j.factorial : ℝ))
    have hc : (-1 : ℝ) ^ j / (j.factorial : ℝ) * c ^ j = (-c) ^ j / (j.factorial : ℝ) := by
      rw [← mul_div_right_comm, ← mul_pow, neg_one_mul]
    rw [hc] at hmul
    exact hmul
  have hexp : ∑' j : ℕ, (-c) ^ j / (j.factorial : ℝ) = exp (-c) := by
    simpa [exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (-c)).tsum_eq
  rw [← hexp]
  exact tendsto_tsum_of_dominated_convergence (summable_pow_div_factorial M) h_pt h_bound

private lemma tendsto_stirling_div_Gamma_add_one {ι : Type*} {F : Filter ι} {α : ι → ℝ}
    (hα : Tendsto α F atTop) :
    Tendsto (fun t ↦ sqrt (2 * π) * (α t) ^ (α t + 1 / 2) * exp (-α t) / Gamma (α t + 1))
      F (𝓝 1) := by
  have hα_pos : ∀ᶠ t in F, 0 < α t := hα.eventually (eventually_gt_atTop 0)
  have hlow : ∀ᶠ t in F,
      exp (-(1 / (12 * α t))) ≤
        sqrt (2 * π) * (α t) ^ (α t + 1 / 2) * exp (-α t) / Gamma (α t + 1) := by
    filter_upwards [hα_pos] with t ht
    have hup := Gamma_lt_sqrt_two_pi_mul_rpow_exp ht
    have hG_pos : 0 < Gamma (α t + 1) := Gamma_pos_of_pos (by linarith)
    have hpow : α t * α t ^ (α t - 1 / 2) = α t ^ (α t + 1 / 2) := by
      nth_rw 1 [← rpow_one (α t)]
      rw [← rpow_add ht, show 1 + (α t - 1 / 2) = α t + 1 / 2 by ring]
    have hG1 : Gamma (α t + 1) <
        sqrt (2 * π) * α t ^ (α t + 1 / 2) * exp (-α t) * exp (1 / (12 * α t)) := by
      rw [Gamma_add_one ht.ne']
      calc α t * Gamma (α t)
          < α t * (sqrt (2 * π) * α t ^ (α t - 1 / 2) * exp (-α t) * exp (1 / (12 * α t))) :=
            mul_lt_mul_of_pos_left hup ht
        _ = sqrt (2 * π) * (α t * α t ^ (α t - 1 / 2)) * exp (-α t) * exp (1 / (12 * α t)) := by
            ring
        _ = sqrt (2 * π) * α t ^ (α t + 1 / 2) * exp (-α t) * exp (1 / (12 * α t)) := by
            rw [hpow]
    have hexp_pos : 0 < exp (1 / (12 * α t)) := exp_pos _
    rw [exp_neg, le_div_iff₀ hG_pos]
    calc (exp (1 / (12 * α t)))⁻¹ * Gamma (α t + 1)
        ≤ (exp (1 / (12 * α t)))⁻¹ *
            (sqrt (2 * π) * α t ^ (α t + 1 / 2) * exp (-α t) * exp (1 / (12 * α t))) := by
          gcongr
      _ = sqrt (2 * π) * α t ^ (α t + 1 / 2) * exp (-α t) := by
          field_simp [hexp_pos.ne']
  have hhigh : ∀ᶠ t in F,
      sqrt (2 * π) * (α t) ^ (α t + 1 / 2) * exp (-α t) / Gamma (α t + 1) ≤ 1 := by
    filter_upwards [hα_pos] with t ht
    have hlo := sqrt_two_pi_mul_rpow_lt_Gamma ht
    have hG_pos : 0 < Gamma (α t + 1) := Gamma_pos_of_pos (by linarith)
    have hpow : α t * α t ^ (α t - 1 / 2) = α t ^ (α t + 1 / 2) := by
      nth_rw 1 [← rpow_one (α t)]
      rw [← rpow_add ht, show 1 + (α t - 1 / 2) = α t + 1 / 2 by ring]
    have hG1 : sqrt (2 * π) * α t ^ (α t + 1 / 2) * exp (-α t) < Gamma (α t + 1) := by
      rw [Gamma_add_one ht.ne']
      calc sqrt (2 * π) * α t ^ (α t + 1 / 2) * exp (-α t)
          = α t * (sqrt (2 * π) * α t ^ (α t - 1 / 2) * exp (-α t)) := by rw [← hpow]; ring
        _ < α t * Gamma (α t) := mul_lt_mul_of_pos_left hlo ht
    exact (div_le_one hG_pos).mpr hG1.le
  have hlim_lo : Tendsto (fun t ↦ exp (-(1 / (12 * α t)))) F (𝓝 1) := by
    have harg : Tendsto (fun t ↦ -(1 / (12 * α t))) F (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp hα).const_mul (-(1 / 12 : ℝ))
      rw [mul_zero] at h
      refine h.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    simpa [Function.comp_def, exp_zero] using continuous_exp.continuousAt.tendsto.comp harg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlow hhigh

private lemma besselJ_div_debyeApprox_eq {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (hwa : w < a) :
    besselJ a w / debyeBesselApprox a w =
      besselSeriesFactor a w *
        (sqrt (2 * π) * a ^ (a + 1 / 2) * exp (-a) / Gamma (a + 1)) *
        (1 - (w / a) ^ 2) ^ (1 / 4 : ℝ) *
        exp ((a - sqrt (a ^ 2 - w ^ 2)) + a * log ((1 + sqrt (1 - (w / a) ^ 2)) / 2)) := by
  have hdiff_pos : 0 < a ^ 2 - w ^ 2 := by nlinarith
  have hrat_pos : 0 < 1 - (w / a) ^ 2 := by
    rw [sub_pos, div_pow, div_lt_one (sq_pos_of_pos ha)]
    nlinarith
  have hsqrt_diff : sqrt (a ^ 2 - w ^ 2) = a * sqrt (1 - (w / a) ^ 2) := by
    rw [show a ^ 2 - w ^ 2 = a ^ 2 * (1 - (w / a) ^ 2) by field_simp [ha.ne'],
      sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  have harcosh :
      arcosh (a / w) = log (2 * a / w) + log ((1 + sqrt (1 - (w / a) ^ 2)) / 2) := by
    have hge : 1 ≤ a / w := (one_le_div hw).mpr hwa.le
    have hexp := congrArg log (exp_arcosh hge)
    rw [log_exp] at hexp
    have hsqrt_w : sqrt ((a / w) ^ 2 - 1) = a * sqrt (1 - (w / a) ^ 2) / w := by
      rw [← hsqrt_diff, show (a / w) ^ 2 - 1 = (a ^ 2 - w ^ 2) / w ^ 2 by field_simp [hw.ne'],
        sqrt_div hdiff_pos.le, sqrt_sq hw.le]
    have hprod :
        a / w + sqrt ((a / w) ^ 2 - 1) =
          (2 * a / w) * ((1 + sqrt (1 - (w / a) ^ 2)) / 2) := by
      rw [hsqrt_w]
      field_simp [hw.ne']
    rw [hexp, hprod, log_mul (by positivity) (by positivity)]
  have hpow_ratio :
      (a ^ 2 - w ^ 2) ^ (1 / 4 : ℝ) / a ^ (1 / 2 : ℝ) = (1 - (w / a) ^ 2) ^ (1 / 4 : ℝ) := by
    have ha2 : a ^ (1 / 2 : ℝ) = (a ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← rpow_two a, ← rpow_mul ha.le]
      norm_num
    rw [ha2, ← div_rpow hdiff_pos.le (sq_nonneg a), div_pow,
      show (a ^ 2 - w ^ 2) / a ^ 2 = 1 - w ^ 2 / a ^ 2 by field_simp [ha.ne']]
  have hpow_exp :
      (w / 2) ^ a / (a ^ a * exp (-a)) * exp (-(sqrt (a ^ 2 - w ^ 2) - a * arcosh (a / w))) =
        exp ((a - sqrt (a ^ 2 - w ^ 2)) + a * log ((1 + sqrt (1 - (w / a) ^ 2)) / 2)) := by
    have hwa_pos : 0 < w / (2 * a) := by positivity
    have hlog_inv : log (w / (2 * a)) = -log (2 * a / w) := by
      rw [← log_inv, inv_div]
    have hdiv_pow : (w / 2) ^ a / a ^ a = exp (a * log (w / (2 * a))) := by
      rw [← div_rpow (half_pos hw).le ha.le, show w / 2 / a = w / (2 * a) by ring,
        rpow_def_of_pos hwa_pos, mul_comm]
    rw [div_mul_eq_div_div, hdiv_pow, div_eq_mul_inv, ← exp_neg (-a), neg_neg, ← exp_add,
      ← exp_add]
    congr 1
    rw [hlog_inv, harcosh]
    ring
  have hGa : Gamma (a + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hpi : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr two_pi_pos).ne'
  have ha_pow : a ^ (a + 1 / 2) = a ^ a * a ^ (1 / 2 : ℝ) := rpow_add ha a (1 / 2)
  have haa : a ^ a ≠ 0 := (rpow_pos_of_pos ha a).ne'
  have ha_half : a ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos ha (1 / 2)).ne'
  have hexp_na : exp (-a) ≠ 0 := (exp_pos (-a)).ne'
  have hdeb_pos : 0 < debyeBesselApprox a w := debyeBesselApprox_pos hw hwa
  rw [besselJ_eq_leading_mul_besselSeriesFactor ha hw, debyeBesselApprox_def, ha_pow]
  calc ((w / 2) ^ a / Gamma (a + 1) * besselSeriesFactor a w) /
        ((sqrt (2 * π) * (a ^ 2 - w ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
          exp (sqrt (a ^ 2 - w ^ 2) - a * arcosh (a / w)))
      = besselSeriesFactor a w *
          (sqrt (2 * π) * (a ^ a * a ^ (1 / 2 : ℝ)) * exp (-a) / Gamma (a + 1)) *
          ((a ^ 2 - w ^ 2) ^ (1 / 4 : ℝ) / a ^ (1 / 2 : ℝ)) *
          ((w / 2) ^ a / (a ^ a * exp (-a)) *
            exp (-(sqrt (a ^ 2 - w ^ 2) - a * arcosh (a / w)))) := by
        rw [exp_neg]
        field_simp [hGa, hpi, haa, ha_half, hexp_na,
          (rpow_pos_of_pos hdiff_pos (1 / 4 : ℝ)).ne',
          (exp_pos (sqrt (a ^ 2 - w ^ 2) - a * arcosh (a / w))).ne']
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ = _ := by rw [hpow_ratio, hpow_exp]

/-! ### Main Debye large-order asymptotic theorem -/

/-- **Debye's large-order asymptotic equivalence**: along any filter `F` where `α → +∞`,
eventually `0 < z`, and `z ^ 2 / α → 4 * c`,
`Real.besselJ (α t) (z t) / Real.debyeBesselApprox (α t) (z t) → 1`. -/
theorem tendsto_besselJ_div_debyeApprox {ι : Type*} {F : Filter ι} {α z : ι → ℝ} (c : ℝ)
    (hα : Tendsto α F atTop) (hz : ∀ᶠ t in F, 0 < z t)
    (hlim : Tendsto (fun t ↦ (z t) ^ 2 / α t) F (𝓝 (4 * c))) :
    Tendsto (fun t ↦ besselJ (α t) (z t) / debyeBesselApprox (α t) (z t)) F (𝓝 1) := by
  have hα_pos : ∀ᶠ t in F, 0 < α t := hα.eventually (eventually_gt_atTop 0)
  have hα_inv : Tendsto (fun t ↦ (α t)⁻¹) F (𝓝 0) := tendsto_inv_atTop_zero.comp hα
  have hr_sq : Tendsto (fun t ↦ (z t / α t) ^ 2) F (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ (z t ^ 2 / α t) * (α t)⁻¹) F (𝓝 ((4 * c) * 0)) :=
      hlim.mul hα_inv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hα_pos] with t htα
    field_simp [htα.ne']
  have hsqrt_rad : Tendsto (fun t ↦ sqrt (1 - (z t / α t) ^ 2)) F (𝓝 1) := by
    have hrad : Tendsto (fun t ↦ (1 : ℝ) - (z t / α t) ^ 2) F (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_sq
    simpa [Function.comp_def, sqrt_one] using continuous_sqrt.continuousAt.tendsto.comp hrad
  have hr_lt_one : ∀ᶠ t in F, (z t / α t) ^ 2 < 1 := hr_sq.eventually (Iio_mem_nhds zero_lt_one)
  have hz_lt_α : ∀ᶠ t in F, z t < α t := by
    filter_upwards [hα_pos, hz, hr_lt_one] with t htα htz hsq
    have hquot : z t / α t < 1 := by nlinarith [div_pos htz htα]
    exact (div_lt_one htα).mp hquot
  have h_pref : Tendsto (fun t ↦ (1 - (z t / α t) ^ 2) ^ (1 / 4 : ℝ)) F (𝓝 1) := by
    have hrad : Tendsto (fun t ↦ (1 : ℝ) - (z t / α t) ^ 2) F (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_sq
    simpa [Function.comp_def, one_rpow] using
      (continuousAt_rpow_const (1 : ℝ) (1 / 4 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hrad
  have h_exp1 : Tendsto (fun t ↦ α t - sqrt (α t ^ 2 - z t ^ 2)) F (𝓝 (2 * c)) := by
    have hden : Tendsto (fun t ↦ (1 : ℝ) + sqrt (1 - (z t / α t) ^ 2)) F (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt_rad
      norm_num at h
      exact h
    have hdiv : Tendsto (fun t ↦ (z t ^ 2 / α t) / (1 + sqrt (1 - (z t / α t) ^ 2)))
        F (𝓝 (2 * c)) := by
      have h := hlim.div hden two_ne_zero
      rw [show (4 * c) / 2 = 2 * c by ring] at h
      exact h
    refine hdiv.congr' ?_
    filter_upwards [hα_pos, hz, hz_lt_α] with t htα htz hza
    have hdiff_nn : 0 ≤ α t ^ 2 - z t ^ 2 := by nlinarith
    have hrad_nn : 0 ≤ 1 - (z t / α t) ^ 2 := by
      rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_pos htα)]
      nlinarith
    have hsqrt_eq : sqrt (α t ^ 2 - z t ^ 2) = α t * sqrt (1 - (z t / α t) ^ 2) := by
      rw [show α t ^ 2 - z t ^ 2 = α t ^ 2 * (1 - (z t / α t) ^ 2) by field_simp [htα.ne'],
        sqrt_mul (sq_nonneg (α t)), sqrt_sq htα.le]
    have hden_pos : 0 < α t + sqrt (α t ^ 2 - z t ^ 2) := by positivity
    have hden1_pos : 0 < 1 + sqrt (1 - (z t / α t) ^ 2) := by positivity
    have hconj :
        (α t - sqrt (α t ^ 2 - z t ^ 2)) * (α t + sqrt (α t ^ 2 - z t ^ 2)) = z t ^ 2 := by
      rw [mul_comm, ← pow_two_sub_pow_two, sq_sqrt hdiff_nn]
      ring
    rw [div_eq_iff hden1_pos.ne', eq_comm]
    have hscale : α t * (1 + sqrt (1 - (z t / α t) ^ 2)) = α t + sqrt (α t ^ 2 - z t ^ 2) := by
      rw [hsqrt_eq]
      ring
    calc (α t - sqrt (α t ^ 2 - z t ^ 2)) * (1 + sqrt (1 - (z t / α t) ^ 2))
        = (α t - sqrt (α t ^ 2 - z t ^ 2)) * (α t * (1 + sqrt (1 - (z t / α t) ^ 2))) / α t := by
          field_simp [htα.ne']
      _ = (α t - sqrt (α t ^ 2 - z t ^ 2)) * (α t + sqrt (α t ^ 2 - z t ^ 2)) / α t := by
          rw [hscale]
      _ = z t ^ 2 / α t := by rw [hconj]
  have h_exp2 :
      Tendsto (fun t ↦ α t * log ((1 + sqrt (1 - (z t / α t) ^ 2)) / 2)) F (𝓝 (-c)) := by
    let u : ι → ℝ := fun t ↦ (1 - sqrt (1 - (z t / α t) ^ 2)) / 2
    have hu_lim : Tendsto u F (𝓝 0) := by
      simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt_rad).div_const 2
    have hu_pos : ∀ᶠ t in F, 0 < u t := by
      filter_upwards [hα_pos, hz, hz_lt_α] with t htα htz hza
      have hrad_lt : 1 - (z t / α t) ^ 2 < 1 := by
        have hpos : 0 < (z t / α t) ^ 2 := sq_pos_of_pos (div_pos htz htα)
        linarith
      have hrad_nn : 0 ≤ 1 - (z t / α t) ^ 2 := by
        rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_pos htα)]
        nlinarith
      have hsqrt_lt : sqrt (1 - (z t / α t) ^ 2) < 1 := by
        simpa [sqrt_one] using sqrt_lt_sqrt hrad_nn hrad_lt
      dsimp only [u]
      linarith
    have hu_ne : ∀ᶠ t in F, u t ≠ 0 := hu_pos.mono fun _ h ↦ h.ne'
    have hu_within : Tendsto u F (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim hu_ne
    have hderiv : HasDerivAt (fun x : ℝ ↦ log (1 - x)) (-1) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have hlog := (hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 h1
      simpa [Function.comp_def, sub_zero] using hlog
    have hslope : Tendsto (fun x : ℝ ↦ log (1 - x) / x) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hs := hderiv.tendsto_slope_zero
      refine hs.congr fun x ↦ ?_
      simp [sub_zero, log_one, div_eq_inv_mul]
    have hslope_u : Tendsto (fun t ↦ log (1 - u t) / u t) F (𝓝 (-1)) := hslope.comp hu_within
    have hαu : Tendsto (fun t ↦ α t * u t) F (𝓝 c) := by
      have hden : Tendsto (fun t ↦ 2 * ((1 : ℝ) + sqrt (1 - (z t / α t) ^ 2))) F (𝓝 4) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt_rad).const_mul 2
        norm_num at h
        exact h
      have hdiv : Tendsto (fun t ↦ (z t ^ 2 / α t) / (2 * (1 + sqrt (1 - (z t / α t) ^ 2))))
          F (𝓝 c) := by
        have h := hlim.div hden (by norm_num)
        rw [show (4 * c) / 4 = c by ring] at h
        exact h
      refine hdiv.congr' ?_
      filter_upwards [hα_pos, hz, hz_lt_α] with t htα htz hza
      have hrad_nn : 0 ≤ 1 - (z t / α t) ^ 2 := by
        rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_pos htα)]
        nlinarith
      have hden_pos : 0 < 2 * (1 + sqrt (1 - (z t / α t) ^ 2)) := by positivity
      have hconj :
          (1 - sqrt (1 - (z t / α t) ^ 2)) * (1 + sqrt (1 - (z t / α t) ^ 2)) =
            (z t / α t) ^ 2 := by
        rw [mul_comm, ← pow_two_sub_pow_two, one_pow, sq_sqrt hrad_nn]
        ring
      rw [div_eq_iff hden_pos.ne', eq_comm]
      dsimp only [u]
      calc α t * ((1 - sqrt (1 - (z t / α t) ^ 2)) / 2) * (2 * (1 + sqrt (1 - (z t / α t) ^ 2)))
          = α t * ((1 - sqrt (1 - (z t / α t) ^ 2)) * (1 + sqrt (1 - (z t / α t) ^ 2))) := by ring
        _ = α t * (z t / α t) ^ 2 := by rw [hconj]
        _ = z t ^ 2 / α t := by field_simp [htα.ne']
    have hmul := hαu.mul hslope_u
    rw [mul_neg_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hu_ne] with t htu
    have h1u : 1 - u t = (1 + sqrt (1 - (z t / α t) ^ 2)) / 2 := by
      dsimp only [u]
      ring
    rw [h1u]
    field_simp [htu]
  have h_exp :
      Tendsto (fun t ↦
          exp ((α t - sqrt (α t ^ 2 - z t ^ 2)) +
            α t * log ((1 + sqrt (1 - (z t / α t) ^ 2)) / 2)))
        F (𝓝 (exp c)) := by
    have hsum := h_exp1.add h_exp2
    rw [show 2 * c + -c = c by ring] at hsum
    simpa [Function.comp_def] using continuous_exp.continuousAt.tendsto.comp hsum
  have h_prod :=
    (((tendsto_besselSeriesFactor c hα hz hlim).mul
      (tendsto_stirling_div_Gamma_add_one hα)).mul h_pref).mul h_exp
  have h_val : exp (-c) * 1 * 1 * exp c = 1 := by
    rw [mul_one, mul_one, ← exp_add, neg_add_cancel, exp_zero]
  rw [h_val] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [hα_pos, hz, hz_lt_α] with t htα htz hza
  exact (besselJ_div_debyeApprox_eq htα htz hza).symm

/-! ### Specializations and prefactor-sharpness witnesses -/

/-- Fixed-argument specialization (`c = 0`): for every fixed `z > 0`,
`besselJ α z / debyeBesselApprox α z → 1` as `α → +∞`. -/
theorem tendsto_besselJ_div_debyeApprox_const {z : ℝ} (hz : 0 < z) :
    Tendsto (fun α : ℝ ↦ besselJ α z / debyeBesselApprox α z) atTop (𝓝 1) := by
  refine tendsto_besselJ_div_debyeApprox 0 tendsto_id (Eventually.of_forall fun _ ↦ hz) ?_
  simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (z ^ 2)).congr fun α ↦ by
    rw [div_eq_mul_inv]

/-- Parabolic-regime specialization (`c = 1`): with `z(α) = 2 √α`, `z(α)^2 / α = 4` eventually and
`besselJ α (2 * √α) / debyeBesselApprox α (2 * √α) → 1` as `α → +∞`. -/
theorem tendsto_besselJ_div_debyeApprox_sqrt :
    Tendsto (fun α : ℝ ↦ besselJ α (2 * sqrt α) / debyeBesselApprox α (2 * sqrt α))
      atTop (𝓝 1) := by
  refine tendsto_besselJ_div_debyeApprox 1 tendsto_id ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact mul_pos two_pos (sqrt_pos.mpr hα)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [mul_pow, sq_sqrt hα.le, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_cancel_right₀ _ hα.ne',
      mul_one]

/-- Prefactor-sharpness limit: replacing `√(2 * π)` by `π * √2` in `Real.debyeBesselApprox` at
`z = 1` shifts the asymptotic limit of `J_α(1) / D_wrong(α)` from `1` to `√π`. -/
theorem tendsto_besselJ_div_pi_sqrt_two_debye :
    Tendsto (fun α : ℝ ↦
        besselJ α 1 /
          ((π * sqrt 2 * (α ^ 2 - 1 ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
            exp (sqrt (α ^ 2 - 1 ^ 2) - α * arcosh (α / 1))))
      atTop (𝓝 (sqrt π)) := by
  have h1 := (tendsto_besselJ_div_debyeApprox_const one_pos).mul_const (sqrt π)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
  have hdiff : 0 < α ^ 2 - 1 ^ 2 := by nlinarith
  have hpow : (α ^ 2 - 1 ^ 2) ^ (1 / 4 : ℝ) ≠ 0 := (rpow_pos_of_pos hdiff (1 / 4 : ℝ)).ne'
  have hexp : exp (sqrt (α ^ 2 - 1 ^ 2) - α * arcosh (α / 1)) ≠ 0 := (exp_pos _).ne'
  have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2pi : sqrt (2 * π) = sqrt 2 * sqrt π := sqrt_mul zero_le_two π
  rw [debyeBesselApprox_def, h2pi]
  field_simp [hpow, hexp, h2, hpi, pi_ne_zero]
  rw [sq_sqrt pi_pos.le]
  ring

/-- Prefactor-sharpness negation: with the wrong prefactor `(π * √2)⁻¹`, the ratio
`J_α(1) / D_wrong(α)` does not converge to `1` because `√π ≠ 1`. -/
theorem not_tendsto_besselJ_div_pi_sqrt_two_debye :
    ¬ Tendsto (fun α : ℝ ↦
        besselJ α 1 /
          ((π * sqrt 2 * (α ^ 2 - 1 ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
            exp (sqrt (α ^ 2 - 1 ^ 2) - α * arcosh (α / 1))))
      atTop (𝓝 1) := by
  intro h
  have heq : sqrt π = 1 := tendsto_nhds_unique tendsto_besselJ_div_pi_sqrt_two_debye h
  have hlt : 1 < sqrt π := by
    rw [lt_sqrt zero_le_one]
    norm_num
    exact lt_of_lt_of_le one_lt_two two_le_pi
  exact hlt.ne' heq

/-- Reciprocal prefactor-sharpness limit: with `(π * √2)⁻¹`, the reciprocal ratio
`D_wrong(α) / J_α(1)` converges to `(√π)⁻¹`. -/
theorem tendsto_pi_sqrt_two_debye_div_besselJ :
    Tendsto (fun α : ℝ ↦
        ((π * sqrt 2 * (α ^ 2 - 1 ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
          exp (sqrt (α ^ 2 - 1 ^ 2) - α * arcosh (α / 1))) /
          besselJ α 1)
      atTop (𝓝 (sqrt π)⁻¹) := by
  have hne : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  simpa only [inv_div] using tendsto_besselJ_div_pi_sqrt_two_debye.inv₀ hne

/-- Reciprocal prefactor-sharpness negation: with `(π * √2)⁻¹`, `D_wrong(α) / J_α(1)` does not
converge to `1` because `(√π)⁻¹ ≠ 1`. -/
theorem not_tendsto_pi_sqrt_two_debye_div_besselJ :
    ¬ Tendsto (fun α : ℝ ↦
        ((π * sqrt 2 * (α ^ 2 - 1 ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
          exp (sqrt (α ^ 2 - 1 ^ 2) - α * arcosh (α / 1))) /
          besselJ α 1)
      atTop (𝓝 1) := by
  intro h
  have heq : (sqrt π)⁻¹ = 1 := tendsto_nhds_unique tendsto_pi_sqrt_two_debye_div_besselJ h
  have hlt : (sqrt π)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    rw [lt_sqrt zero_le_one]
    norm_num
    exact lt_of_lt_of_le one_lt_two two_le_pi
  exact hlt.ne heq

end Real

end
