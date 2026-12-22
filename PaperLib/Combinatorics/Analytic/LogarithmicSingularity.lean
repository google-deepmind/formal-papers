module

public import PaperLib.Combinatorics.Analytic.SingularityTransfer
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Flajolet–Odlyzko Logarithmic Singularity Transfer

Logarithmic singularity transfer for `(1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m` and uniform
Cauchy-product transfers against holomorphic prefactors `g`.

## Main declarations
- `Complex.deriv_inv_gamma_zero`, `Complex.norm_multichoose_sub_cpow_mul_inv_gamma_le`,
  `Complex.iteratedDeriv_one_sub_cpow_mul_neg_log_pow`, `Complex.iteratedDeriv_cpow_mul_inv_gamma`.
- `Combinatorics.Analytic.norm_cauchyProd_cpow_log_pow_sub_le`,
  `Combinatorics.Analytic.norm_iteratedDeriv_one_sub_cpow_mul_neg_log_pow_sub_le`,
  `Combinatorics.Analytic.isEquivalent_coeff_cauchyProd_cpow_log_pow`,
  `Combinatorics.Analytic.isEquivalent_coeff_one_sub_cpow_mul_log_pow`,
  `Combinatorics.Analytic.isEquivalent_coeff_log_pow`,
  `Combinatorics.Analytic.exists_logarithmicSingularity_coeff_witness`,
  `Combinatorics.Analytic.logarithmicSingularity_alpha_zero_witness`.

## References

* Torin Greenwood, Tristan Larson, *Asymptotics of bivariate algebraico-logarithmic generating
  functions*, arXiv:2405.08133 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Nat Topology Asymptotics Real

namespace Complex

/-- The derivative of `s ↦ (Complex.Gamma s)⁻¹` at `0` equals `1`. -/
theorem deriv_inv_gamma_zero : deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 0 = 1 := by
  have hg := (Complex.differentiable_one_div_Gamma ((0 : ℂ) + 1)).hasDerivAt.comp (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).add_const 1)
  have hprod := ((hasDerivAt_id (0 : ℂ)).fun_mul hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one)
  simpa [Function.comp_def, Complex.Gamma_one] using hprod.deriv

private lemma natCast_cpow_ne_zero {n : ℕ} (hn : n ≠ 0) (s : ℂ) : (n : ℂ) ^ s ≠ 0 := by
  intro h; rw [Complex.cpow_eq_zero_iff] at h; exact Nat.cast_ne_zero.mpr hn h.1

private lemma norm_natCast_cpow_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  simpa only [Complex.ofReal_natCast] using
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn) s

private lemma neg_re_le_norm (z : ℂ) : -z.re ≤ ‖z‖ :=
  (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)

private lemma rpow_sub_one_mul_inv {n : ℕ} (hn : (0 : ℝ) < n) (x : ℝ) :
    (n : ℝ) ^ (x - 1) * (n : ℝ)⁻¹ = (n : ℝ) ^ (x - 2) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hn]; congr 1; ring

private lemma inv_gamma_bdd_on_closedBall (R : ℝ) :
    ∃ M_Γ > 0, ∀ t ∈ Metric.closedBall (0 : ℂ) R, ‖(Complex.Gamma t)⁻¹‖ ≤ M_Γ := by
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn.norm).bddAbove
  exact ⟨max M₀ 1, by positivity, fun t ht ↦ (hM₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩

private lemma rpow_sub_two_le_shift {R : ℝ} {n k : ℕ} {t : ℂ} (ht : ‖t‖ ≤ R)
    (hnk : 1 ≤ n - k) (hk2 : k ≤ n / 2) :
    ((n - k : ℕ) : ℝ) ^ (t.re - 2) ≤ (2 : ℝ) ^ (R + 2) * (n : ℝ) ^ (t.re - 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk_half : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
    linarith [show (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) by exact_mod_cast (by omega : n ≤ 2 * (n - k))]
  rcases le_or_gt (t.re - 2) 0 with hle | hgt
  · calc ((n - k : ℕ) : ℝ) ^ (t.re - 2) ≤ ((n : ℝ) / 2) ^ (t.re - 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hnk_half hle
      _ = (2 : ℝ) ^ (2 - t.re) * (n : ℝ) ^ (t.re - 2) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ (R + 2) * (n : ℝ) ^ (t.re - 2) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [neg_re_le_norm t]))
        (by positivity)
  · exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le n k) hgt.le).trans
      (le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow (by norm_num) (by linarith [norm_nonneg t])))

private lemma neg_two_mul_le_log_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ |Real.log (1 - u)| ≤ 2 * u := by
  have hp : 0 < 1 - u := by linarith
  have hinv : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [show (1 - u)⁻¹ - 1 = u / (1 - u) by field_simp [hp.ne']; ring, div_le_iff₀ hp]; nlinarith
  have hquad : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := (div_le_iff₀ hp).mpr (by nlinarith)
  have h1 : 1 - (1 - u)⁻¹ = -u - u ^ 2 / (1 - u) := by field_simp [hp.ne']; ring
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  refine ⟨by linarith, ?_⟩
  rw [abs_of_nonpos (Real.log_nonpos hp.le (by linarith))]; linarith

private theorem norm_one_sub_ofReal_cpow_sub_one_le {B u : ℝ} (hB : 0 ≤ B)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ B) :
    ‖((1 - u : ℝ) : ℂ) ^ w - 1‖ ≤ 2 * ((2 : ℝ) ^ B + 2) * B * u := by
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have heq : ((1 - u : ℝ) : ℂ) ^ w = Complex.exp (w * (Real.log (1 - u) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
  have hz_le : ‖w * (Real.log (1 - u) : ℂ)‖ ≤ 2 * B * u := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hw (neg_two_mul_le_log_one_sub hu0 hu1).2 (abs_nonneg _) hB).trans_eq
      (by ring)
  have h2B : (1 : ℝ) ≤ (2 : ℝ) ^ B := Real.one_le_rpow (by norm_num) hB
  rw [heq]; by_cases hz1 : ‖w * (Real.log (1 - u) : ℂ)‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le hz1).trans (by nlinarith [hz_le, h2B, mul_nonneg hB hu0])
  · have hlt : 1 ≤ 2 * B * u := (not_le.mp hz1).le.trans hz_le
    have hexp : ‖Complex.exp (w * (Real.log (1 - u) : ℂ))‖ ≤ (2 : ℝ) ^ B := by
      rw [← heq, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      refine (Real.rpow_le_rpow_of_exponent_ge hpos (by linarith)
        (neg_le.mp ((neg_re_le_norm w).trans hw))).trans ?_
      rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
      exact Real.rpow_le_rpow (by positivity) ((inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)) hB
    have hsub := norm_sub_le (Complex.exp (w * (Real.log (1 - u) : ℂ))) (1 : ℂ)
    rw [norm_one] at hsub; nlinarith [hlt, hexp, hsub]

private lemma norm_sub_natCast_cpow_sub_le {B : ℝ} (hB : 0 ≤ B) {n k : ℕ} (hk : 2 * k ≤ n)
    (hn : 1 ≤ n) {s : ℂ} (hs : ‖s‖ ≤ B) :
    ‖((n - k : ℕ) : ℂ) ^ s - (n : ℂ) ^ s‖ ≤
      2 * ((2 : ℝ) ^ B + 2) * B * (k : ℝ) * (n : ℝ) ^ (s.re - 1) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hkn : k ≤ n := by omega
  have hnk_real : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub hkn]; field_simp
  have hsub_pow : ((n - k : ℕ) : ℂ) ^ s - (n : ℂ) ^ s =
      (n : ℂ) ^ s * (((1 - (k : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ s - 1) := by
    rw [← Complex.ofReal_natCast, hnk_real, Complex.ofReal_mul, Complex.ofReal_mul_cpow hn_pos.le]
    push_cast; ring
  have hbd := norm_one_sub_ofReal_cpow_sub_one_le (u := (k : ℝ) / (n : ℝ)) hB (by positivity)
    ((div_le_div_iff₀ hn_pos zero_lt_two).mpr (by exact_mod_cast (by omega : k * 2 ≤ 1 * n))) hs
  rw [hsub_pow, norm_mul, norm_natCast_cpow_eq hn]
  calc _ ≤ (n : ℝ) ^ s.re * (2 * ((2 : ℝ) ^ B + 2) * B * ((k : ℝ) / (n : ℝ))) := by gcongr
    _ = 2 * ((2 : ℝ) ^ B + 2) * B * (k : ℝ) * ((n : ℝ) ^ s.re * (n : ℝ)⁻¹) := by ring
    _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← sub_eq_add_neg]

private lemma abs_exp_neg_sub_one_sub_div_pow_le {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : 1 ≤ n) :
    |Real.exp (-x) - if x ≤ (n : ℝ) then (1 - x / (n : ℝ)) ^ n else 0| ≤
      4 / (n : ℝ) * (x ^ 2 * Real.exp (-x)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  by_cases hhalf : x ≤ (n : ℝ) / 2
  · have hxn : x ≤ (n : ℝ) := by linarith
    have hux : x / (n : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hn_pos zero_lt_two).mpr (by linarith)
    have h1u : 0 < 1 - x / (n : ℝ) := by linarith
    have hlog := (neg_two_mul_le_log_one_sub (by positivity) hux).1
    have hpow_ge : Real.exp (-x) * (1 - 2 * x ^ 2 / (n : ℝ)) ≤ (1 - x / (n : ℝ)) ^ n := by
      rw [← Real.exp_log h1u, ← Real.exp_natCast_mul]
      calc _ ≤ Real.exp (-x) * Real.exp (-(2 * x ^ 2 / (n : ℝ))) := by
            gcongr; linarith [Real.add_one_le_exp (-(2 * x ^ 2 / (n : ℝ)))]
        _ = Real.exp (-x - 2 * x ^ 2 / (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((n : ℝ) * Real.log (1 - x / (n : ℝ))) := Real.exp_le_exp.mpr <| by
            have := mul_le_mul_of_nonneg_left hlog hn_pos.le
            have heq : (n : ℝ) * (-(x / (n : ℝ)) - 2 * (x / (n : ℝ)) ^ 2) =
                -x - 2 * x ^ 2 / (n : ℝ) := by field_simp
            linarith
    simp only [hxn, ↓reduceIte,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_sub_div_pow_le_exp_neg hxn))]
    have h2le : Real.exp (-x) - (1 - x / (n : ℝ)) ^ n ≤
        2 / (n : ℝ) * (x ^ 2 * Real.exp (-x)) := by
      rw [show 2 / (n : ℝ) * (x ^ 2 * Real.exp (-x)) =
        Real.exp (-x) - Real.exp (-x) * (1 - 2 * x ^ 2 / (n : ℝ)) by ring]; linarith
    exact h2le.trans (by gcongr; norm_num)
  · have h1 : 1 ≤ 4 / (n : ℝ) * x ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div hn_pos]
      nlinarith [not_le.mp hhalf, show (n : ℝ) ≤ (n : ℝ) ^ 2 by
        nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]]
    have hbd : |Real.exp (-x) - if x ≤ (n : ℝ) then (1 - x / (n : ℝ)) ^ n else 0| ≤
        Real.exp (-x) := by
      split_ifs with hxn
      · have hnn := pow_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr hxn)) n
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_sub_div_pow_le_exp_neg hxn))]; linarith
      · simp
    calc |Real.exp (-x) - if x ≤ (n : ℝ) then (1 - x / (n : ℝ)) ^ n else 0|
        ≤ Real.exp (-x) := hbd
      _ ≤ (4 / (n : ℝ) * x ^ 2) * Real.exp (-x) := by
          simpa using mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 4 / (n : ℝ) * (x ^ 2 * Real.exp (-x)) := by ring

private theorem norm_multichoose_sub_cpow_mul_inv_gamma_re_ge_half {R' : ℝ} (hR' : 1 ≤ R') :
    ∃ (N₁ : ℕ) (C₁ : ℝ), 2 ≤ N₁ ∧ 0 < C₁ ∧
      ∀ {w : ℂ}, 1 / 2 ≤ w.re → ‖w‖ ≤ R' → ∀ {n : ℕ}, N₁ ≤ n →
        ‖Ring.multichoose w n - (n : ℂ) ^ (w - 1) * (Complex.Gamma w)⁻¹‖ ≤
          C₁ * (n : ℝ) ^ (w.re - 2) := by
  obtain ⟨M_Γ, hM_Γ_pos, hM_Γ⟩ := inv_gamma_bdd_on_closedBall R'
  obtain ⟨M_I, hM_I⟩ := ((isCompact_Icc (a := (5 / 2 : ℝ)) (b := R' + 2)).image_of_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx ↦
      Set.mem_Ioi.mpr (by linarith [hx.1]))).bddAbove
  let M' : ℝ := max M_I 1; let C_gs : ℝ := 8 * M' * M_Γ
  refine ⟨max 2 (Nat.ceil C_gs + 1), M_Γ * (C_gs + R'), le_max_left _ _, by positivity,
    fun {w} hwre hwR {n} hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hw_pos : 0 < w.re := by linarith
  have hΓ_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_pos
  have hΓ_lb : 1 / M_Γ ≤ ‖Complex.Gamma w‖ := by
    rw [one_div, inv_le_comm₀ hM_Γ_pos (norm_pos_iff.mpr hΓ_ne), ← norm_inv]
    exact hM_Γ w (by simpa using hwR)
  let g_n : ℝ → ℂ := fun x ↦
    (Set.indicator (Set.Ioc 0 (n : ℝ)) (fun y ↦ (↑((1 - y / n) ^ n) : ℂ)) x) * (x : ℂ) ^ (w - 1)
  have hgs_int : Complex.GammaSeq w n = ∫ x in Set.Ioi (0 : ℝ), g_n x := by
    rw [Complex.GammaSeq_eq_approx_Gamma_integral hw_pos (by omega),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n),
      ← Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      by_cases hx : x ∈ Set.Ioc 0 (n : ℝ) <;> simp [g_n, hx]
  have hg_int : IntegrableOn g_n (Set.Ioi (0 : ℝ)) := by
    have hc : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1)) (Set.Ioi 0) := fun x hx ↦
      (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.2 hx)).continuousWithinAt
    refine (Real.GammaIntegral_convergent hw_pos).mono'
      (((Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_id.div_const _)).pow n)
        ).aestronglyMeasurable.indicator measurableSet_Ioc).mul
        (hc.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx; dsimp only [g_n]
    by_cases hxi : x ∈ Set.Ioc 0 (n : ℝ)
    · rw [Set.indicator_of_mem hxi, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr hxi.2)) n),
        Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg hxi.2) (by positivity)
    · rw [Set.indicator_of_notMem hxi]; simp only [zero_mul, norm_zero]; positivity
  have hdiff_int : ‖Complex.Gamma w - Complex.GammaSeq w n‖ ≤ 4 * M' / (n : ℝ) := by
    rw [Complex.Gamma_eq_integral hw_pos, Complex.GammaIntegral, hgs_int,
      ← integral_sub (Complex.GammaIntegral_convergent hw_pos) hg_int]
    have hmono := setIntegral_mono_on (Complex.GammaIntegral_convergent hw_pos |>.sub hg_int).norm
      ((Real.GammaIntegral_convergent (by linarith : 0 < w.re + 2)).const_mul (4 / (n : ℝ)))
      measurableSet_Ioi fun x hx ↦ by
        rw [Set.mem_Ioi] at hx
        have heq_f : ↑(-x).exp * (x : ℂ) ^ (w - 1) - g_n x =
            ((Real.exp (-x) - if x ≤ (n : ℝ) then (1 - x / (n : ℝ)) ^ n else 0 : ℝ) : ℂ) *
              (x : ℂ) ^ (w - 1) := by
          dsimp only [g_n]; by_cases hxn : x ≤ (n : ℝ)
          · simp [Set.mem_Ioc.mpr ⟨hx, hxn⟩, hxn, sub_mul]
          · simp [show ¬(x ∈ Set.Ioc 0 (n : ℝ)) from fun h ↦ hxn h.2, hxn]
        have hrp : x ^ 2 * Real.exp (-x) * x ^ (w.re - 1) =
            Real.exp (-x) * x ^ (w.re + 2 - 1) := by
          calc _ = Real.exp (-x) * (x ^ (2 : ℝ) * x ^ (w.re - 1)) := by norm_cast; ring
            _ = _ := by rw [← Real.rpow_add hx]; congr 2; ring
        change ‖↑(-x).exp * (x : ℂ) ^ (w - 1) - g_n x‖ ≤ _
        rw [heq_f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
        exact (mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_sub_div_pow_le hx hn1)
          (by positivity)).trans_eq (by rw [mul_assoc, hrp])
    have hM_gam : Real.Gamma (w.re + 2) ≤ M' :=
      (hM_I ⟨w.re + 2, ⟨by linarith, by linarith [(Complex.re_le_norm w).trans hwR]⟩, rfl⟩).trans
        (le_max_left _ _)
    calc _ ≤ ∫ x in Set.Ioi (0 : ℝ), ‖↑(-x).exp * (x : ℂ) ^ (w - 1) - g_n x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ (4 / (n : ℝ)) * Real.Gamma (w.re + 2) :=
          hmono.trans_eq (by rw [integral_const_mul, ← Real.Gamma_eq_integral (by linarith)])
      _ ≤ 4 * M' / (n : ℝ) := by rw [div_mul_eq_mul_div]; gcongr
  have hgs_lb : 1 / (2 * M_Γ) ≤ ‖Complex.GammaSeq w n‖ := by
    have hceil : C_gs ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hn))
    have hhalf : ‖Complex.Gamma w - Complex.GammaSeq w n‖ ≤ 1 / (2 * M_Γ) := hdiff_int.trans <| by
      rw [div_le_div_iff₀ hn_pos (by positivity)]; dsimp only [C_gs] at hceil; linarith
    have hsub := norm_sub_norm_le (Complex.Gamma w) (Complex.Gamma w - Complex.GammaSeq w n)
    rw [sub_sub_cancel] at hsub
    have hdiv : 1 / M_Γ - 1 / (2 * M_Γ) = 1 / (2 * M_Γ) := by field_simp; ring
    linarith
  have hgs_ne : Complex.GammaSeq w n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hgs_lb)
  have hgs_bd : ‖Complex.Gamma w / Complex.GammaSeq w n - 1‖ ≤ C_gs / (n : ℝ) := by
    rw [show Complex.Gamma w / Complex.GammaSeq w n - 1 =
        (Complex.Gamma w - Complex.GammaSeq w n) / Complex.GammaSeq w n by field_simp, norm_div]
    exact (div_le_div₀ (by positivity) hdiff_int (by positivity) hgs_lb).trans_eq
      (by dsimp only [C_gs]; field_simp; ring)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwn_ne : w + (n : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this; linarith
  have hprod_ne : (∏ j ∈ Finset.range n, (w + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ hj ↦ by
      have := congrArg Complex.re hj
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hmc_eq : Ring.multichoose w n =
      (n : ℂ) ^ (w - 1) * ((n : ℂ) / (w + n)) * (Complex.GammaSeq w n)⁻¹ := by
    have hpow : (n : ℂ) ^ w = (n : ℂ) ^ (w - 1) * (n : ℂ) := by
      conv_lhs => rw [show w = (w - 1) + 1 by ring, Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
    have hcp_ne := natCast_cpow_ne_zero (by omega : n ≠ 0) (w - 1)
    have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Ring.multichoose_eq_prod_range_div_factorial, Complex.GammaSeq,
      Finset.prod_range_succ (fun j ↦ w + (j : ℂ)) n, hpow]; field_simp
  have hwn_norm : (n : ℝ) ≤ ‖w + (n : ℂ)‖ := by
    have := Complex.re_le_norm (w + (n : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at this; linarith
  have hbracket : ‖(n : ℂ) / (w + n) * (Complex.Gamma w / Complex.GammaSeq w n) - 1‖ ≤
      (C_gs + R') / (n : ℝ) := by
    have hfrac1 : ‖(n : ℂ) / (w + n)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]; exact (div_le_one (by linarith)).mpr hwn_norm
    have hfrac2 : ‖(n : ℂ) / (w + n) - 1‖ ≤ R' / (n : ℝ) := by
      rw [show (n : ℂ) / (w + n) - 1 = -w / (w + n) by field_simp; ring, norm_div, norm_neg]
      exact div_le_div₀ (by linarith) hwR hn_pos hwn_norm
    rw [show (n : ℂ) / (w + n) * (Complex.Gamma w / Complex.GammaSeq w n) - 1 =
      (n : ℂ) / (w + n) * (Complex.Gamma w / Complex.GammaSeq w n - 1) + ((n : ℂ) / (w + n) - 1)
      by ring]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul hfrac1 hgs_bd (norm_nonneg _) zero_le_one)) hfrac2).trans_eq (by ring))
  have hdiff_eq : Ring.multichoose w n - (n : ℂ) ^ (w - 1) * (Complex.Gamma w)⁻¹ =
      (n : ℂ) ^ (w - 1) * (Complex.Gamma w)⁻¹ *
        ((n : ℂ) / (w + n) * (Complex.Gamma w / Complex.GammaSeq w n) - 1) := by
    rw [hmc_eq]; field_simp
  rw [hdiff_eq, norm_mul, norm_mul, norm_natCast_cpow_eq hn1 (w - 1), Complex.sub_re,
    Complex.one_re]
  calc _ ≤ (n : ℝ) ^ (w.re - 1) * M_Γ * ((C_gs + R') / (n : ℝ)) := by
        have := hM_Γ w (by simpa using hwR); gcongr
    _ = M_Γ * (C_gs + R') * (n : ℝ) ^ (w.re - 2) := by
        rw [div_eq_mul_inv, ← rpow_sub_one_mul_inv hn_pos]; ring

private lemma inv_gamma_shift (t : ℂ) (K : ℕ) :
    (Complex.Gamma t)⁻¹ =
      (∏ j ∈ Finset.range K, (t + (j : ℂ))) * (Complex.Gamma (t + (K : ℂ)))⁻¹ := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc, ih]; congr 1; push_cast; rw [← add_assoc]
    exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (t + (k : ℂ))

private lemma shifted_fac_ratio_bounds {n K : ℕ} (hK1 : 1 ≤ K) (hn2K : 2 * K ≤ n)
    (hnK2 : 2 * (K : ℝ) ^ 2 ≤ n) :
    ((n - K)! : ℝ) / (n ! : ℝ) ≤ ((n - K : ℕ) : ℝ) ^ (-(K : ℝ)) ∧
      |((n - K)! : ℝ) / (n ! : ℝ) * (n : ℝ) ^ K - 1| ≤ 4 * (K : ℝ) ^ 2 / (n : ℝ) := by
  have hKn : K ≤ n := by omega
  have hnk_pos : (0 : ℝ) < (n - K : ℕ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcard : (Finset.Ico (n - K) n).card = K := by rw [Nat.card_Ico, Nat.sub_sub_self hKn]
  have hfac : (n ! : ℝ) / ((n - K)! : ℝ) = ∏ i ∈ Finset.Ico (n - K) n, ((i : ℝ) + 1) := by
    rw [div_eq_iff (by positivity : ((n - K)! : ℝ) ≠ 0), mul_comm]
    have hp : ((n - K)! : ℝ) * ∏ i ∈ Finset.Ico (n - K) n, ((i : ℝ) + 1) =
        ((n - K)! * ∏ i ∈ Finset.Ico (n - K) n, (i + 1) : ℕ) := by push_cast; rfl
    rw [hp, ← Finset.prod_range_add_one_eq_factorial (n - K),
      Finset.prod_range_mul_prod_Ico (fun i ↦ i + 1) (Nat.sub_le n K),
      Finset.prod_range_add_one_eq_factorial n]
  refine ⟨?_, ?_⟩
  · have hge : ((n - K : ℕ) : ℝ) ^ K ≤ (n ! : ℝ) / ((n - K)! : ℝ) := by
      rw [hfac, show ((n - K : ℕ) : ℝ) ^ K =
        ∏ _i ∈ Finset.Ico (n - K) n, ((n - K : ℕ) : ℝ) by rw [Finset.prod_const, hcard]]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
        exact_mod_cast (by have := (Finset.mem_Ico.mp hi).1; omega : n - K ≤ i + 1)
    rw [Real.rpow_neg hnk_pos.le, Real.rpow_natCast, le_inv_comm₀ (by positivity) (by positivity)]
    simpa [inv_div] using hge
  · have hQ₁ : ((n - K)! : ℝ) / (n ! : ℝ) * (n : ℝ) ^ K =
        ∏ i ∈ Finset.Ico (n - K) n, ((n : ℝ) / ((i : ℝ) + 1)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard, ← hfac]
      field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
        Nat.cast_ne_zero.mpr (n - K).factorial_ne_zero]
    have hge1 : 1 ≤ ((n - K)! : ℝ) / (n ! : ℝ) * (n : ℝ) ^ K := by
      rw [hQ₁]; exact Finset.one_le_prod₀ fun i hi ↦ (one_le_div (by positivity)).mpr <| by
        exact_mod_cast (Finset.mem_Ico.mp hi).2
    have hle_exp : ((n - K)! : ℝ) / (n ! : ℝ) * (n : ℝ) ^ K ≤
        Real.exp (2 * (K : ℝ) ^ 2 / (n : ℝ)) := by
      rw [hQ₁]
      have hfac_i : ∀ i ∈ Finset.Ico (n - K) n, (n : ℝ) / ((i : ℝ) + 1) ≤
          Real.exp (2 * (K : ℝ) / (n : ℝ)) := fun i hi ↦ by
        have hi1 : n - K ≤ i := (Finset.mem_Ico.mp hi).1
        have hden : (n : ℝ) / 2 ≤ (i : ℝ) + 1 := by
          linarith [show (n : ℝ) ≤ 2 * ((i : ℝ) + 1) by exact_mod_cast (by omega : n ≤ 2 * (i + 1))]
        have hnum : (n : ℝ) - 1 - (i : ℝ) ≤ (K : ℝ) := by
          have : (n : ℝ) - (K : ℝ) ≤ i := by rw [← Nat.cast_sub hKn]; exact_mod_cast hi1
          linarith
        have hstep : (n : ℝ) / ((i : ℝ) + 1) ≤ 1 + 2 * (K : ℝ) / (n : ℝ) := by
          rw [show (n : ℝ) / ((i : ℝ) + 1) = 1 + ((n : ℝ) - 1 - (i : ℝ)) / ((i : ℝ) + 1) by
            field_simp; ring]
          exact add_le_add le_rfl
            ((div_le_div₀ (Nat.cast_nonneg K) hnum (by positivity) hden).trans_eq (by ring))
        exact hstep.trans (by linarith [Real.add_one_le_exp (2 * (K : ℝ) / (n : ℝ))])
      calc _ ≤ ∏ _i ∈ Finset.Ico (n - K) n, Real.exp (2 * (K : ℝ) / (n : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_i
        _ = Real.exp (2 * (K : ℝ) ^ 2 / (n : ℝ)) := by
            rw [Finset.prod_const, hcard, ← Real.exp_natCast_mul]; congr 1; ring
    have hK2_nn : 0 ≤ 2 * (K : ℝ) ^ 2 / (n : ℝ) := by positivity
    have hexp_sub := Real.abs_exp_sub_one_le (by
      rwa [abs_of_nonneg hK2_nn, div_le_one hn_pos] : |2 * (K : ℝ) ^ 2 / n| ≤ 1)
    have hle2 := (le_abs_self _).trans hexp_sub; rw [abs_of_nonneg hK2_nn] at hle2
    have h4 : 2 * (2 * (K : ℝ) ^ 2 / (n : ℝ)) = 4 * (K : ℝ) ^ 2 / (n : ℝ) := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr hge1)]; linarith

/-- **Uniform binomial-Gamma approximation on closed discs.** -/
theorem norm_multichoose_sub_cpow_mul_inv_gamma_le {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ n ≥ N₀,
      ‖Ring.multichoose t n - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹‖ ≤
        C * (n : ℝ) ^ (t.re - 2) := by
  let K : ℕ := Nat.ceil R + 1; have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  let R' : ℝ := R + K
  obtain ⟨N₁, C₁, _, hC₁, hhalf⟩ := norm_multichoose_sub_cpow_mul_inv_gamma_re_ge_half
    (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1] : 1 ≤ R')
  obtain ⟨M_Γ, _, hM_Γ⟩ := inv_gamma_bdd_on_closedBall R'
  let B_P : ℝ := ∏ j ∈ Finset.range K, (R + (j : ℝ))
  have hB_P : 0 ≤ B_P := Finset.prod_nonneg fun _ _ ↦ by positivity
  let C_mvt : ℝ := 2 * ((2 : ℝ) ^ (R' + 1) + 2) * (R' + 1)
  let C_q : ℝ := 4 * (K : ℝ) ^ 2 * (2 : ℝ) ^ (R' + 1) + C_mvt * (K : ℝ)
  let C_all : ℝ := B_P * (C₁ * (2 : ℝ) ^ (R' + 2) + M_Γ * C_q) + 1
  refine ⟨C_all, by positivity, max (max (2 * K) (2 * N₁)) (Nat.ceil (2 * (K : ℝ) ^ 2) + 1),
    fun t ht n hn ↦ ?_⟩
  have ht_norm : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
  have hn2K : 2 * K ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2N₁ : 2 * N₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnK2 : Nat.ceil (2 * (K : ℝ) ^ 2) + 1 ≤ n := (le_max_right _ _).trans hn
  have hKn : K ≤ n := by omega
  have hnk1 : 1 ≤ n - K := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnk_pos : (0 : ℝ) < (n - K : ℕ) := Nat.cast_pos.mpr hnk1
  let w : ℂ := t + (K : ℂ)
  have hwre : 1 / 2 ≤ w.re := by
    have hK_eq : (K : ℝ) = (⌈R⌉₊ : ℝ) + 1 := by exact_mod_cast rfl
    simp only [w, Complex.add_re, Complex.natCast_re]
    linarith [neg_re_le_norm t, ht_norm, Nat.le_ceil R]
  have hwR : ‖w‖ ≤ R' := (norm_add_le t (K : ℂ)).trans (by simpa [R'])
  have hP_bd : ‖∏ j ∈ Finset.range K, (t + (j : ℂ))‖ ≤ B_P := by
    rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
      (norm_add_le t (j : ℂ)).trans (by simp [ht_norm])
  let rK : ℝ := ((n - K)! : ℝ) / (n ! : ℝ)
  have hmc_shift : Ring.multichoose t n =
      (∏ j ∈ Finset.range K, (t + (j : ℂ))) * (rK : ℂ) * Ring.multichoose w (n - K) := by
    have hfac1 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hfac2 : ((n - K)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - K).factorial_ne_zero
    rw [Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial]
    have hprod_add : ∏ j ∈ Finset.range n, (t + (j : ℂ)) =
        (∏ j ∈ Finset.range K, (t + (j : ℂ))) *
          ∏ j ∈ Finset.range (n - K), (t + (K : ℂ) + (j : ℂ)) := by
      conv_lhs => rw [show n = K + (n - K) by omega, Finset.prod_range_add]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [hprod_add]; simp only [w, rK, Complex.ofReal_div, Complex.ofReal_natCast]; field_simp
  have hrK_eq : Ring.multichoose t n - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹ =
      (∏ j ∈ Finset.range K, (t + (j : ℂ))) * ((rK : ℂ) * (Ring.multichoose w (n - K) -
          ((n - K : ℕ) : ℂ) ^ (w - 1) * (Complex.Gamma w)⁻¹) +
        ((rK : ℂ) * ((n - K : ℕ) : ℂ) ^ (w - 1) - (n : ℂ) ^ (t - 1)) * (Complex.Gamma w)⁻¹) := by
    rw [hmc_shift, inv_gamma_shift t K]; simp only [w]; ring
  obtain ⟨hrK_le, hQ₁⟩ := shifted_fac_ratio_bounds hK1 hn2K
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * (K : ℝ) ^ 2⌉₊ ≤ n)))
  have hterm1 : ‖(rK : ℂ) * (Ring.multichoose w (n - K) -
        ((n - K : ℕ) : ℂ) ^ (w - 1) * (Complex.Gamma w)⁻¹)‖ ≤
      C₁ * (2 : ℝ) ^ (R' + 2) * (n : ℝ) ^ (t.re - 2) := by
    have hcomb : ((n - K : ℕ) : ℝ) ^ (-(K : ℝ)) * ((n - K : ℕ) : ℝ) ^ (w.re - 2) =
        ((n - K : ℕ) : ℝ) ^ (t.re - 2) := by
      rw [← Real.rpow_add hnk_pos]; congr 1; simp only [w, Complex.add_re, Complex.natCast_re]; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ((n - K : ℕ) : ℝ) ^ (-(K : ℝ)) * (C₁ * ((n - K : ℕ) : ℝ) ^ (w.re - 2)) :=
          mul_le_mul hrK_le (hhalf hwre hwR (by omega : N₁ ≤ n - K)) (norm_nonneg _) (by positivity)
      _ = C₁ * ((n - K : ℕ) : ℝ) ^ (t.re - 2) := by rw [← hcomb]; ring
      _ ≤ C₁ * (2 : ℝ) ^ (R' + 2) * (n : ℝ) ^ (t.re - 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (rpow_sub_two_le_shift
            (ht_norm.trans (le_add_of_nonneg_right (Nat.cast_nonneg K))) hnk1 (by omega)) hC₁.le
  let Q₁ : ℝ := rK * (n : ℝ) ^ K
  let Q₂ : ℂ := ((1 - (K : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (w - 1)
  have hQ₂_sub : ‖Q₂ - 1‖ ≤ C_mvt * ((K : ℝ) / (n : ℝ)) :=
    norm_one_sub_ofReal_cpow_sub_one_le (by positivity) (by positivity)
      ((div_le_div_iff₀ hn_pos zero_lt_two).mpr (by exact_mod_cast (by omega : K * 2 ≤ 1 * n)))
      ((norm_sub_le w 1).trans (by simpa using hwR))
  have hQ₂_norm : ‖Q₂‖ ≤ (2 : ℝ) ^ (R' + 1) := by
    have h1m : (1 : ℝ) / 2 ≤ 1 - (K : ℝ) / (n : ℝ) := by
      have : (K : ℝ) / (n : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hn_pos zero_lt_two).mpr
        (by exact_mod_cast (by omega : K * 2 ≤ 1 * n))
      linarith
    have hpos : 0 < 1 - (K : ℝ) / (n : ℝ) := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    calc (1 - (K : ℝ) / (n : ℝ)) ^ (w - 1).re
        ≤ (1 - (K : ℝ) / (n : ℝ)) ^ (-(R' + 1)) := Real.rpow_le_rpow_of_exponent_ge hpos
          (by linarith [show 0 ≤ (K : ℝ) / (n : ℝ) by positivity])
          (neg_le.mp ((neg_re_le_norm (w - 1)).trans
            ((norm_sub_le w 1).trans (by simpa using hwR))))
      _ = ((1 - (K : ℝ) / (n : ℝ))⁻¹) ^ (R' + 1) := by
          rw [Real.rpow_neg hpos.le, Real.inv_rpow hpos.le]
      _ ≤ (2 : ℝ) ^ (R' + 1) := Real.rpow_le_rpow (by positivity)
          ((inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)) (by positivity)
  have hprod_Q : ‖(Q₁ : ℂ) * Q₂ - 1‖ ≤ C_q / (n : ℝ) := by
    rw [show (Q₁ : ℂ) * Q₂ - 1 = ((Q₁ - 1 : ℝ) : ℂ) * Q₂ + (Q₂ - 1) by simp; ring]
    calc _ ≤ ‖((Q₁ - 1 : ℝ) : ℂ)‖ * ‖Q₂‖ + ‖Q₂ - 1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ (4 * (K : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ (R' + 1) + C_mvt * ((K : ℝ) / (n : ℝ)) := by
          rw [Complex.norm_real, Real.norm_eq_abs]; gcongr
      _ = C_q / (n : ℝ) := by dsimp only [C_q]; ring
  have hQ_eq : (rK : ℂ) * ((n - K : ℕ) : ℂ) ^ (w - 1) - (n : ℂ) ^ (t - 1) =
      (n : ℂ) ^ (t - 1) * ((Q₁ : ℂ) * Q₂ - 1) := by
    have hnk_real : ((n - K : ℕ) : ℝ) = (n : ℝ) * (1 - (K : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_sub hKn]; field_simp
    have hcpow_split : ((n - K : ℕ) : ℂ) ^ (w - 1) = (n : ℂ) ^ (w - 1) * Q₂ := by
      rw [← Complex.ofReal_natCast, hnk_real, Complex.ofReal_mul,
        Complex.ofReal_mul_cpow hn_pos.le]; simp [Q₂]
    have hnK_eq : (n : ℂ) ^ (w - 1) = (n : ℂ) ^ (t - 1) * ((n : ℝ) ^ K : ℂ) := by
      rw [show w - 1 = (t - 1) + (K : ℂ) by simp [w]; ring,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), Complex.cpow_natCast]; norm_cast
    rw [hcpow_split, hnK_eq]
    simp only [Q₁, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]; ring
  have hterm2 : ‖((rK : ℂ) * ((n - K : ℕ) : ℂ) ^ (w - 1) - (n : ℂ) ^ (t - 1)) *
        (Complex.Gamma w)⁻¹‖ ≤ (M_Γ * C_q) * (n : ℝ) ^ (t.re - 2) := by
    rw [hQ_eq, norm_mul, norm_mul, norm_natCast_cpow_eq hn1 (t - 1), Complex.sub_re, Complex.one_re]
    calc _ ≤ (n : ℝ) ^ (t.re - 1) * (C_q / (n : ℝ)) * M_Γ := by
          have := hM_Γ w (by simpa using hwR); gcongr
      _ = M_Γ * C_q * (n : ℝ) ^ (t.re - 2) := by
          rw [div_eq_mul_inv, ← rpow_sub_one_mul_inv hn_pos]; ring
  rw [hrK_eq, norm_mul]
  calc _ ≤ B_P * (C₁ * (2 : ℝ) ^ (R' + 2) + M_Γ * C_q) * (n : ℝ) ^ (t.re - 2) :=
        (mul_le_mul hP_bd ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
          (norm_nonneg _) hB_P).trans_eq (by ring)
    _ ≤ C_all * (n : ℝ) ^ (t.re - 2) := by gcongr; dsimp only [C_all]; linarith

/-! ### Higher exponent derivatives and Cauchy-integral representation -/

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    1 - z ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane (by simpa [Metric.mem_ball, dist_eq_norm] using hz)

private theorem circleIntegral_one_div_pow_mul_one_sub_cpow (t : ℂ) (n : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), ((z : ℂ) ^ (n + 1))⁻¹ * (1 - z) ^ (-t) =
      Ring.multichoose t n := by
  let f : ℂ → ℂ := fun z ↦ (1 - z) ^ (-t)
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 2)) :=
    ((differentiableOn_const 1).sub differentiableOn_id).cpow_const fun z hz ↦
      one_sub_mem_slitPlane_of_mem_ball (Metric.closedBall_subset_ball (by norm_num) hz)
  have hcauchy :=
    hf_diff.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1 / 2) n
  simp only [sub_zero, smul_eq_mul] at hcauchy
  have hfac :=
    (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose t).factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hid_eq : iteratedDeriv n f 0 = iteratedDeriv n (fun z : ℂ ↦ 1 / (1 - z) ^ t) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq n <|
      Filter.Eventually.of_forall fun z ↦ by simp [f, Complex.cpow_neg, one_div]
  have hpi := Complex.two_pi_I_ne_zero
  have hfn := (Nat.cast_ne_zero (R := ℂ)).mpr n.factorial_ne_zero
  rw [show (fun z ↦ ((z : ℂ) ^ (n + 1))⁻¹ * f z) = fun z ↦ (1 / (z : ℂ) ^ (n + 1)) * f z by
    ext z; simp [one_div], hcauchy, hid_eq, ← hfac, nsmul_eq_mul]; field_simp

private theorem iteratedDeriv_circleIntegral_one_sub_cpow (n m : ℕ) (α : ℂ) :
    iteratedDeriv m (fun t : ℂ ↦
      ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), ((z : ℂ) ^ (n + 1))⁻¹ * (1 - z) ^ (-t)) α =
      ∮ z in C((0 : ℂ), (1 / 2 : ℝ)),
        ((z : ℂ) ^ (n + 1))⁻¹ * ((-Complex.log (1 - z)) ^ m * (1 - z) ^ (-α)) := by
  induction m generalizing α with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m _ = fun t : ℂ ↦
      ∮ z in C((0 : ℂ), (1 / 2 : ℝ)),
        ((z : ℂ) ^ (n + 1))⁻¹ * ((-Complex.log (1 - z)) ^ m * (1 - z) ^ (-t)) from funext ih]
    let F : ℕ → ℂ → ℂ → ℂ := fun k t z ↦
      ((z : ℂ) ^ (n + 1))⁻¹ * ((-Complex.log (1 - z)) ^ k * (1 - z) ^ (-t))
    have hsp_slit : ∀ z ∈ Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|, 1 - z ∈ Complex.slitPlane :=
      fun z hz ↦ one_sub_mem_slitPlane_of_mem_ball <| by
        rw [Metric.mem_sphere, dist_zero_right, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hz
        rw [Metric.mem_ball, dist_zero_right, hz]; norm_num
    have hcont_log : ContinuousOn (fun z : ℂ ↦ Complex.log (1 - z))
        (Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|) := fun z hz ↦
      (continuous_const.sub continuous_id).continuousAt.clog (hsp_slit z hz) |>.continuousWithinAt
    have hinv_cont : ContinuousOn (fun z : ℂ ↦ ((z : ℂ) ^ (n + 1))⁻¹)
        (Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|) :=
      ContinuousOn.inv₀ (continuousOn_id.pow _) fun z hz h0 ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hz
        exact (norm_pos_iff.mp (by rw [hz]; positivity)) (eq_zero_of_pow_eq_zero h0)
    have hcont_F : ∀ k t, ContinuousOn (F k t) (Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|) := fun k t ↦
      hinv_cont.mul ((hcont_log.neg.pow k).mul
        (ContinuousOn.cpow (continuousOn_const.sub continuousOn_id) continuousOn_const hsp_slit))
    obtain ⟨M_log, hM_log⟩ := ((isCompact_sphere (0 : ℂ) |(1 / 2 : ℝ)|).image_of_continuousOn
      hcont_log.norm).bddAbove
    let B : ℝ := (2 : ℝ) ^ (n + 1) * (max M_log 1) ^ (m + 1) *
      Real.exp ((‖α‖ + 1) * max M_log 1)
    have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|, ∀ t ∈ Metric.ball α 1,
        ‖F (m + 1) t z‖ ≤ B := fun z hz t ht ↦ by
      have hz_norm : ‖z‖ = 1 / 2 := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hz
      have hlog_bd : ‖-Complex.log (1 - z)‖ ≤ max M_log 1 :=
        (norm_neg _).trans_le ((hM_log ⟨z, hz, rfl⟩).trans (le_max_left _ _))
      have ht_norm : ‖t‖ ≤ ‖α‖ + 1 := by
        have := (Metric.mem_ball.mp ht).le; rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le t α]
      have hcp_bd : ‖(1 - z) ^ (-t)‖ ≤ Real.exp ((‖α‖ + 1) * max M_log 1) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hsp_slit z hz)),
          Complex.norm_exp]
        refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul, norm_neg, ← norm_neg (Complex.log (1 - z)), mul_comm]
        exact mul_le_mul ht_norm hlog_bd (norm_nonneg _) (by positivity)
      have hz_inv : ‖((z : ℂ) ^ (n + 1))⁻¹‖ = (2 : ℝ) ^ (n + 1) := by
        rw [norm_inv, norm_pow, hz_norm, one_div, inv_pow, inv_inv]
      dsimp only [F, B]; rw [norm_mul, norm_mul, norm_pow, hz_inv, ← mul_assoc]; gcongr
    have hdiff : ∀ z ∈ Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|, ∀ t ∈ Metric.ball α 1,
        HasDerivAt (fun s ↦ F m s z) (F (m + 1) t z) t := fun z hz t _ ↦ by
      have hpow_eq : ∀ s : ℂ, (1 - z) ^ (-s) = Complex.exp (-Complex.log (1 - z) * s) := fun s ↦ by
        rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hsp_slit z hz))]; ring_nf
      have hd1 : HasDerivAt (fun s : ℂ ↦ Complex.exp (-Complex.log (1 - z) * s))
          (Complex.exp (-Complex.log (1 - z) * t) * (-Complex.log (1 - z))) t := by
        simpa using ((hasDerivAt_id t).const_mul (-Complex.log (1 - z))).cexp
      refine ((hd1.const_mul ((-Complex.log (1 - z)) ^ m)).const_mul ((z ^ (n + 1))⁻¹)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          simp only [F, hpow_eq])).congr_deriv ?_
      simp only [F, hpow_eq t, pow_succ]; ring
    have hcont_F_sp : ContinuousOn (F m α) (Metric.sphere (0 : ℂ) (1 / 2)) := by
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hcont_F m α
    exact (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le (c := 0) (R := 1 / 2)
      (bound := fun _ ↦ B) (Metric.ball_mem_nhds α zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦ ((hcont_F m t).comp_continuous
        (continuous_circleMap 0 (1 / 2))
        (fun θ ↦ circleMap_mem_sphere' 0 (1 / 2) θ)).aestronglyMeasurable)
      (hcont_F_sp.circleIntegrable (by norm_num))
      (((hcont_F (m + 1) α).comp_continuous (continuous_circleMap 0 (1 / 2))
        (fun θ ↦ circleMap_mem_sphere' 0 (1 / 2) θ)).aestronglyMeasurable)
      hbound (circleIntegrable_const B 0 (1 / 2)) hdiff).2.deriv

/-- **Logarithmic power Taylor coefficient formula.** -/
theorem iteratedDeriv_one_sub_cpow_mul_neg_log_pow (α : ℂ) (m n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m) 0 / (n ! : ℂ) =
      iteratedDeriv m (fun t : ℂ ↦ Ring.multichoose t n) α := by
  let g : ℂ → ℂ := fun z ↦ (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 (1 / 2)) :=
    (((differentiableOn_const 1).sub differentiableOn_id).cpow_const fun z hz ↦
      one_sub_mem_slitPlane_of_mem_ball (Metric.closedBall_subset_ball (by norm_num) hz)).mul
      ((((differentiableOn_const 1).sub differentiableOn_id).clog fun z hz ↦
        one_sub_mem_slitPlane_of_mem_ball
          (Metric.closedBall_subset_ball (by norm_num) hz)).neg.pow m)
  have hcauchy :=
    hg_diff.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1 / 2) n
  simp only [sub_zero, smul_eq_mul] at hcauchy
  have hpi := Complex.two_pi_I_ne_zero
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hg_coeff : iteratedDeriv n g 0 / (n ! : ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), ((z : ℂ) ^ (n + 1))⁻¹ * g z := by
    rw [show (fun z ↦ ((z : ℂ) ^ (n + 1))⁻¹ * g z) = fun z ↦ (1 / (z : ℂ) ^ (n + 1)) * g z by
      ext z; simp [one_div], hcauchy]; field_simp
  have hmc_eq : (fun t : ℂ ↦ Ring.multichoose t n) = fun t : ℂ ↦
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), ((z : ℂ) ^ (n + 1))⁻¹ * (1 - z) ^ (-t) :=
    funext fun t ↦ (circleIntegral_one_div_pow_mul_one_sub_cpow t n).symm
  rw [hmc_eq, iteratedDeriv_const_mul_field, iteratedDeriv_circleIntegral_one_sub_cpow, hg_coeff]
  congr 1; exact circleIntegral.integral_congr (by norm_num) fun z _ ↦ by dsimp only [g]; ring

/-- **Leibniz expansion for `t ↦ n ^ (t - 1) * (Complex.Gamma t)⁻¹`.** -/
theorem iteratedDeriv_cpow_mul_inv_gamma (α : ℂ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv m (fun t : ℂ ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α =
      (n : ℂ) ^ (α - 1) * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (Real.log n : ℂ) ^ (m - j) *
          iteratedDeriv j (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_eq : (fun t : ℂ ↦ (n : ℂ) ^ (t - 1)) =
      fun t : ℂ ↦ (n : ℂ)⁻¹ * Complex.exp ((Real.log n : ℂ) * t) := funext fun t ↦ by
    rw [Complex.cpow_def_of_ne_zero hn_ne, mul_sub, mul_one, Complex.exp_sub,
      Complex.exp_log hn_ne, Complex.natCast_log, div_eq_inv_mul]
  have hcd1 : ContDiffAt ℂ m (fun t : ℂ ↦ (n : ℂ) ^ (t - 1)) α :=
    ((differentiable_id.sub_const 1).const_cpow (Or.inl hn_ne)).contDiff.contDiffAt
  have hcd2 : ContDiffAt ℂ m (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α :=
    Complex.differentiable_one_div_Gamma.contDiff.contDiffAt
  have hpow_deriv : ∀ i : ℕ, iteratedDeriv i (fun t : ℂ ↦ (n : ℂ) ^ (t - 1)) α =
      (Real.log n : ℂ) ^ i * (n : ℂ) ^ (α - 1) := fun i ↦ by
    rw [hpow_eq, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
    have hα := congrFun hpow_eq α; dsimp only at hα ⊢; rw [mul_left_comm, ← hα]
  rw [show (fun t : ℂ ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) =
      (fun t : ℂ ↦ (n : ℂ) ^ (t - 1)) * (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) from rfl,
    iteratedDeriv_mul hcd1 hcd2]
  simp_rw [hpow_deriv]
  rw [← Finset.sum_range_reflect (fun j ↦ (m.choose j : ℂ) *
      ((Real.log n : ℂ) ^ j * (n : ℂ) ^ (α - 1)) *
      iteratedDeriv (m - j) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α) (m + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show m + 1 - 1 - j = m - j by omega, Nat.sub_sub_self hjm, Nat.choose_symm hjm]; ring

end Complex

/-! ### Logarithmic singularity transfer and Cauchy-product bounds -/

namespace Combinatorics.Analytic

private lemma differentiable_multichoose (n : ℕ) :
    Differentiable ℂ (fun t : ℂ ↦ Ring.multichoose t n) := by
  rw [show (fun t : ℂ ↦ Ring.multichoose t n) =
      fun t : ℂ ↦ (∏ j ∈ Finset.range n, (t + (j : ℂ))) / (n ! : ℂ) from
    funext fun t ↦ Ring.multichoose_eq_prod_range_div_factorial t n]
  exact (Differentiable.fun_finsetProd fun _ _ ↦ differentiable_id.add_const _).div_const _

private theorem iteratedDeriv_comp_const_mul_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (c : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ f (c * z)) 0 = c ^ j * iteratedDeriv j f 0 := by
  suffices ∀ k : ℕ,
      (fun z ↦ iteratedDeriv k (fun w : ℂ ↦ f (c * w)) z) =ᶠ[𝓝 (0 : ℂ)]
        (fun z ↦ c ^ k * iteratedDeriv k f (c * z)) from (this j).eq_of_nhds.trans (by simp)
  intro k; induction k with
  | zero => exact Filter.Eventually.of_forall fun z ↦ by simp
  | succ k ih =>
    have hlim : Tendsto (fun z : ℂ ↦ c * z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using ((continuous_const_mul c).continuousAt (x := (0 : ℂ))).tendsto
    have hev_an : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (iteratedDeriv k f) (c * z) :=
      hlim.eventually <| hf.eventually_analyticAt.mono fun (x : ℂ) hy ↦ by
        rw [iteratedDeriv_eq_iterate]; exact hy.iterated_deriv k
    filter_upwards [ih.deriv, hev_an] with z hz hfz
    rw [iteratedDeriv_succ, hz, iteratedDeriv_succ]
    have hcomp : HasDerivAt (fun w : ℂ ↦ c ^ k * iteratedDeriv k f (c * w))
        (c ^ k * (deriv (iteratedDeriv k f) (c * z) * c)) z :=
      (hfz.differentiableAt.hasDerivAt.comp z
        (by simpa using (hasDerivAt_id z).const_mul c)).const_mul (c ^ k)
    rw [hcomp.deriv, pow_succ]; ring

private theorem taylorCoeff_mul_cpow_log_pow {R₁ : ℝ} {g : ℂ → ℂ} {ρ α : ℂ} (hR₁ : 0 < R₁)
    (hρ : ρ ≠ 0) (hg : DifferentiableOn ℂ g (Metric.ball 0 R₁)) (m n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ g z * (1 - z / ρ) ^ (-α) * (-Complex.log (1 - z / ρ)) ^ m) 0 /
        (n ! : ℂ) =
      (ρ ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k g 0 / (k ! : ℂ) * ρ ^ k) *
          iteratedDeriv m (fun t : ℂ ↦ Ring.multichoose t (n - k)) α := by
  let f : ℂ → ℂ := fun w ↦ (1 - w) ^ (-α) * (-Complex.log (1 - w)) ^ m
  have hg_an : AnalyticAt ℂ g 0 := hg.analyticAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₁))
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (((differentiableOn_const 1).sub differentiableOn_id).cpow_const fun w hw ↦
      Complex.one_sub_mem_slitPlane_of_mem_ball hw).mul
      ((((differentiableOn_const 1).sub differentiableOn_id).clog fun w hw ↦
        Complex.one_sub_mem_slitPlane_of_mem_ball hw).neg.pow m)
  have hf_an : AnalyticAt ℂ f 0 :=
    hf_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hH_an : AnalyticAt ℂ (fun z ↦ f (ρ⁻¹ * z)) 0 :=
    hf_an.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  rw [show (fun z : ℂ ↦ g z * (1 - z / ρ) ^ (-α) * (-Complex.log (1 - z / ρ)) ^ m) =
      g * (fun z ↦ f (ρ⁻¹ * z)) from funext fun z ↦ by
        simp only [Pi.mul_apply, f, div_eq_inv_mul, mul_assoc],
    iteratedDeriv_mul hg_an.contDiffAt hH_an.contDiffAt, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcoeff : iteratedDeriv (n - k) f 0 =
      ((n - k)! : ℂ) * iteratedDeriv m (fun t : ℂ ↦ Ring.multichoose t (n - k)) α := by
    rw [← Complex.iteratedDeriv_one_sub_cpow_mul_neg_log_pow α m (n - k)]
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero)).symm
  have hpow_eq : (ρ⁻¹) ^ (n - k) = (ρ ^ n)⁻¹ * ρ ^ k := by
    have hρn : ρ ^ n = ρ ^ (n - k) * ρ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [inv_pow, hρn]; field_simp [pow_ne_zero (n - k) hρ, pow_ne_zero k hρ]
  have hchoose : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [iteratedDeriv_comp_const_mul_analytic hf_an ρ⁻¹ (n - k), hcoeff, hpow_eq]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  calc (n.choose k : ℂ) * iteratedDeriv k g 0 * ((ρ ^ n)⁻¹ * ρ ^ k * (((n - k)! : ℂ) *
        iteratedDeriv m (fun t : ℂ ↦ Ring.multichoose t (n - k)) α)) / (n ! : ℂ)
      = ((n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) / (n ! : ℂ)) * ((ρ ^ n)⁻¹ *
          ((iteratedDeriv k g 0 / (k ! : ℂ) * ρ ^ k) *
            iteratedDeriv m (fun t : ℂ ↦ Ring.multichoose t (n - k)) α)) := by field_simp
    _ = _ := by rw [hchoose, div_self hn_ne, one_mul]

private lemma iteratedDeriv_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (m : ℕ) (x : ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    iteratedDeriv m (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv m (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [iteratedDeriv_fun_add (hf a (Finset.mem_insert_self a s)).contDiff.contDiffAt
      (Differentiable.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).contDiff.contDiffAt,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem exists_norm_multichoose_poly_bound {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ) (K : ℕ), 0 < B ∧ R ≤ K ∧ ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ {n j : ℕ},
      1 ≤ n → j ≤ n → ‖Ring.multichoose t j‖ ≤ B * (n : ℝ) ^ K := by
  let K : ℕ := Nat.ceil R + 1
  have hRK : R ≤ (K : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨((K + 1 : ℕ) : ℝ) ^ K, K, by positivity, hRK, fun t ht {n j} hn1 hjn ↦ ?_⟩
  have ht_norm : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
  have hmc_nat : ‖Ring.multichoose t j‖ ≤ ((j + K).choose K : ℝ) := by
    rw [Ring.multichoose_eq_prod_range_div_factorial, norm_div, norm_prod, Complex.norm_natCast]
    have hprod : (∏ i ∈ Finset.range j, ‖t + (i : ℂ)‖) ≤
        ∏ i ∈ Finset.range j, ((K : ℝ) + 1 + (i : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        (norm_add_le t (i : ℂ)).trans (by simp; linarith [hRK])
    have h1 : Ring.multichoose ((K + 1 : ℕ) : ℝ) j = ((j + K).choose K : ℝ) := by
      rw [Ring.multichoose_eq, Nat.cast_add, Nat.cast_one, add_right_comm, add_sub_cancel_right,
        ← Nat.cast_add, Ring.choose_natCast, add_comm j K, Nat.choose_symm_add]
    rw [Ring.multichoose_eq_prod_range_div_factorial] at h1
    exact (div_le_div_of_nonneg_right hprod (by positivity)).trans_eq
      (by simpa [Nat.cast_add, Nat.cast_one] using h1)
  have hjn_le : (j + K : ℕ) ≤ (K + 1) * n := by
    have : K ≤ K * n := Nat.le_mul_of_pos_right K hn1; nlinarith
  calc ‖Ring.multichoose t j‖ ≤ ((j + K : ℕ) : ℝ) ^ K :=
        hmc_nat.trans (by exact_mod_cast Nat.choose_le_pow (j + K) K)
    _ ≤ (((K + 1) * n : ℕ) : ℝ) ^ K := by gcongr
    _ = ((K + 1 : ℕ) : ℝ) ^ K * (n : ℝ) ^ K := by rw [Nat.cast_mul, mul_pow]

private theorem tendsto_pow_mul_pow_div_two_zero (K : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * q ^ (n / 2)) atTop (𝓝 0) := by
  have hb : 0 < -Real.log q / 2 := by linarith [Real.log_neg hq0 hq1]
  have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K : ℝ) (-Real.log q / 2) hb).comp
    tendsto_natCast_atTop_atTop
  have hle : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ K * q ^ (n / 2) ∧ (n : ℝ) ^ K * q ^ (n / 2) ≤
      q⁻¹ * ((n : ℝ) ^ (K : ℝ) * Real.exp (-(-Real.log q / 2) * (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by positivity, ?_⟩; rw [Real.rpow_natCast]
    have h1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have hq_le : q ^ (n / 2) ≤ q⁻¹ * Real.exp (-(-Real.log q / 2) * (n : ℝ)) := by
      rw [show q ^ (n / 2) = Real.exp (((n / 2 : ℕ) : ℝ) * Real.log q) by
          rw [Real.exp_natCast_mul, Real.exp_log hq0],
        show q⁻¹ * Real.exp (-(-Real.log q / 2) * (n : ℝ)) =
            Real.exp (((n : ℝ) / 2 - 1) * Real.log q) by
          rw [show q⁻¹ = Real.exp (-Real.log q) by rw [Real.exp_neg, Real.exp_log hq0],
            ← Real.exp_add]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_neg hq0 hq1])
    exact (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq (by ring)
  exact squeeze_zero' (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
    (by simpa using (tendsto_const_nhds (x := q⁻¹)).mul hexp)

private lemma norm_taylorCoeff_mul_pow_le {M q R₁ : ℝ} {g : ℂ → ℂ} {ρ : ℂ} (hR₁ : 0 < R₁)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 R₁))
    (hg_bdd : ∀ z ∈ Metric.closedBall (0 : ℂ) R₁, ‖g z‖ ≤ M) (hρ_le : ‖ρ‖ ≤ q * R₁) (k : ℕ) :
    ‖iteratedDeriv k g 0 / (k ! : ℂ) * ρ ^ k‖ ≤ M * q ^ k := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg_bdd 0 (Metric.mem_closedBall_self hR₁.le))
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR₁ hg
    fun z hz ↦ hg_bdd z (Metric.sphere_subset_closedBall hz)
  have hcoeff : ‖iteratedDeriv k g 0 / (k ! : ℂ)‖ ≤ M * R₁⁻¹ ^ k := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)]
    exact hcauchy.trans_eq (by rw [inv_pow]; ring)
  calc _ = ‖iteratedDeriv k g 0 / (k ! : ℂ)‖ * ‖ρ‖ ^ k := by rw [norm_mul, norm_pow]
    _ ≤ (M * R₁⁻¹ ^ k) * (q * R₁) ^ k :=
        mul_le_mul hcoeff (pow_le_pow_left₀ (norm_nonneg _) hρ_le k) (by positivity) (by positivity)
    _ = M * q ^ k := by
        rw [mul_pow, mul_assoc, mul_left_comm (R₁⁻¹ ^ k), ← mul_pow,
          inv_mul_cancel₀ hR₁.ne', one_pow, mul_one]

private lemma sum_Ico_q_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), q ^ k ≤ q ^ (n / 2) / (1 - q) := by
  have hsum_q : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0.le hq1
  have hcongr : ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), q ^ k =
      ∑ j ∈ Finset.range (n - n / 2), q ^ (j + (n / 2 + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr (by congr 1; omega) fun _ _ ↦ by congr 1; omega
  have htsum : ∑' j : ℕ, q ^ (j + (n / 2 + 1)) = q ^ (n / 2 + 1) / (1 - q) := by
    rw [show (fun j : ℕ ↦ q ^ (j + (n / 2 + 1))) = fun j ↦ q ^ (n / 2 + 1) * q ^ j by
        ext j; rw [pow_add, mul_comm],
      tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
  calc _ ≤ ∑' j : ℕ, q ^ (j + (n / 2 + 1)) :=
        hcongr ▸ ((summable_nat_add_iff (n / 2 + 1)).mpr hsum_q).sum_le_tsum _
          fun _ _ ↦ pow_nonneg hq0.le _
    _ = q ^ (n / 2 + 1) / (1 - q) := htsum
    _ ≤ q ^ (n / 2) / (1 - q) := div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ _)) (sub_pos.mpr hq1).le

/-- **Uniform Cauchy-product logarithmic transfer bound.** -/
theorem norm_cauchyProd_cpow_log_pow_sub_le {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ {R₁ : ℝ} {g : ℂ → ℂ} {ρ : ℂ},
      0 < R₁ → DiffContOnCl ℂ g (Metric.ball 0 R₁) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R₁, ‖g z‖ ≤ M) →
      0 < ‖ρ‖ → ‖ρ‖ ≤ q * R₁ → ∀ n ≥ N₀,
        ‖iteratedDeriv n (fun z : ℂ ↦
            g z * (1 - z / ρ) ^ (-α) * (-Complex.log (1 - z / ρ)) ^ m) 0 / (n ! : ℂ) -
          g ρ * (ρ ^ n)⁻¹ *
            iteratedDeriv m (fun t : ℂ ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α‖ ≤
          C * M * (‖ρ‖ ^ n)⁻¹ * (n : ℝ) ^ (α.re - 2 + δ) := by
  let R : ℝ := ‖α‖ + δ + 1
  obtain ⟨C₁, hC₁, N₁, hmc_bd⟩ :=
    Complex.norm_multichoose_sub_cpow_mul_inv_gamma_le (by positivity : 0 < R)
  obtain ⟨B_p, K, hB_p, hRK, hpoly⟩ := exists_norm_multichoose_poly_bound (by positivity : 0 < R)
  obtain ⟨M_Γ, hM_Γ_pos, hM_Γ⟩ := Complex.inv_gamma_bdd_on_closedBall R
  have hsum_q : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0.le hq1
  have hsum_kq : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [abs_of_pos hq0] using hq1)).summable
  let S_kq : ℝ := ∑' k : ℕ, (k : ℝ) * q ^ k
  have hS_kq_nn : 0 ≤ S_kq := tsum_nonneg fun _ ↦ by positivity
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  let C_u : ℝ := 2 * ((2 : ℝ) ^ (R + 1) + 2) * (R + 1)
  let C_head : ℝ := C₁ * (2 : ℝ) ^ (R + 2) / (1 - q) + C_u * M_Γ * S_kq
  let C' : ℝ := C_head + (B_p + 2 * M_Γ) / (1 - q) + 1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_pow_mul_pow_div_two_zero (2 * K + 2) hq0 hq1).eventually_le_const zero_lt_one)
  refine ⟨(m ! : ℝ) * C' / δ ^ m, by positivity, max (2 * N₁) (max N₂ 2),
    fun {R₁ g ρ} hR₁ hg hg_bdd hρ0 hρ_le n hn ↦ ?_⟩
  have hn2N₁ : 2 * N₁ ≤ n := (le_max_left _ _).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by have := (le_max_right _ _).trans ((le_max_right _ _).trans hn); omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℕ → ℂ := fun k ↦ iteratedDeriv k g 0 / (k ! : ℂ) * ρ ^ k
  have hc_bd : ∀ k : ℕ, ‖c k‖ ≤ M * q ^ k := norm_taylorCoeff_mul_pow_le hR₁ hg hg_bdd hρ_le
  have hsum_c : Summable c := Summable.of_norm_bounded (hsum_q.mul_left M) hc_bd
  have hgρ_eq : ∑' k : ℕ, c k = g ρ := by
    have hρ_ball : ρ ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hρ_le.trans_lt (by nlinarith)
    simpa [c, div_eq_mul_inv, mul_comm] using
      Complex.taylorSeries_eq_on_ball' hρ_ball hg.differentiableOn
  let Φ : ℂ → ℂ := fun t ↦ (∑ k ∈ Finset.range (n + 1), c k * Ring.multichoose t (n - k)) -
    g ρ * ((n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹)
  have hΦ_diff : Differentiable ℂ Φ :=
    (Differentiable.fun_sum fun k _ ↦ (differentiable_multichoose (n - k)).const_mul (c k)).sub
      ((((differentiable_id.sub_const 1).const_cpow (Or.inl hn_ne)).mul
        Complex.differentiable_one_div_Gamma).const_mul (g ρ))
  have hΦ_deriv : iteratedDeriv m Φ α =
      (∑ k ∈ Finset.range (n + 1), c k * iteratedDeriv m (fun t ↦ Ring.multichoose t (n - k)) α) -
        g ρ * iteratedDeriv m (fun t ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α := by
    have hcd1 : ContDiffAt ℂ m
        (fun t ↦ ∑ k ∈ Finset.range (n + 1), c k * Ring.multichoose t (n - k)) α :=
      (Differentiable.fun_sum fun k _ ↦
        (differentiable_multichoose (n - k)).const_mul (c k)).contDiff.contDiffAt
    have hcd2 : ContDiffAt ℂ m (fun t ↦ g ρ * ((n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹)) α :=
      ((((differentiable_id.sub_const 1).const_cpow (Or.inl hn_ne)).mul
        Complex.differentiable_one_div_Gamma).const_mul (g ρ)).contDiff.contDiffAt
    rw [show Φ = (fun t ↦ ∑ k ∈ Finset.range (n + 1), c k * Ring.multichoose t (n - k)) -
        (fun t ↦ g ρ * ((n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹)) from rfl,
      iteratedDeriv_sub hcd1 hcd2,
      iteratedDeriv_fun_sum _ _ m α fun k _ ↦ (differentiable_multichoose (n - k)).const_mul (c k)]
    simp only [iteratedDeriv_const_mul_field]
  have hsp_Φ : ∀ t ∈ Metric.sphere α δ, ‖Φ t‖ ≤ C' * M * (n : ℝ) ^ (α.re - 2 + δ) := fun t ht ↦ by
    have hdist : ‖t - α‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using ht
    have ht_mem : t ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_le_norm_sub_add t α]
    have ht_norm : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ht_mem
    have hpow_α : (n : ℝ) ^ (t.re - 2) ≤ (n : ℝ) ^ (α.re - 2 + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (by have := Complex.re_le_norm (t - α); rw [Complex.sub_re, hdist] at this; linarith)
    have hΦ_eq : Φ t = (∑ k ∈ Finset.range (n + 1),
        c k * (Ring.multichoose t (n - k) - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹)) -
        (∑' k : ℕ, c (k + (n + 1))) * ((n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) := by
      rw [show Φ t = (∑ k ∈ Finset.range (n + 1), c k * Ring.multichoose t (n - k)) -
          (∑' k : ℕ, c k) * ((n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) by rw [hgρ_eq],
        ← hsum_c.sum_add_tsum_nat_add (n + 1), add_mul, Finset.sum_mul, ← sub_sub,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hq_exp : (n : ℝ) ^ K * q ^ (n / 2) ≤ (n : ℝ) ^ (α.re - 2 + δ) := by
      have hα_lo : -(α.re - 2 + δ) ≤ (K : ℝ) + 2 := by linarith [Complex.neg_re_le_norm α]
      have hpow_cmp : (n : ℝ) ^ ((K : ℝ) - (α.re - 2 + δ)) ≤ (n : ℝ) ^ (2 * K + 2) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by push_cast; linarith)).trans_eq
          (Real.rpow_natCast _ _)
      have hsplit : (n : ℝ) ^ K =
          (n : ℝ) ^ (α.re - 2 + δ) * (n : ℝ) ^ ((K : ℝ) - (α.re - 2 + δ)) := by
        rw [← Real.rpow_natCast (n : ℝ) K, ← Real.rpow_add hn_pos]; congr 1; ring
      calc (n : ℝ) ^ K * q ^ (n / 2)
          = (n : ℝ) ^ (α.re - 2 + δ) * ((n : ℝ) ^ ((K : ℝ) - (α.re - 2 + δ)) * q ^ (n / 2)) := by
            rw [hsplit, mul_assoc]
        _ ≤ (n : ℝ) ^ (α.re - 2 + δ) * ((n : ℝ) ^ (2 * K + 2) * q ^ (n / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_cmp (by positivity))
              (by positivity)
        _ ≤ (n : ℝ) ^ (α.re - 2 + δ) * 1 := mul_le_mul_of_nonneg_left (hN₂ n hnN₂) (by positivity)
        _ = (n : ℝ) ^ (α.re - 2 + δ) := mul_one _
    have hpow_t_bd : ‖(n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹‖ ≤ M_Γ * (n : ℝ) ^ K := by
      rw [norm_mul, Complex.norm_natCast_cpow_eq hn1, Complex.sub_re, Complex.one_re, mul_comm]
      have hre : (n : ℝ) ^ (t.re - 1) ≤ (n : ℝ) ^ K :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          (by linarith [Complex.re_le_norm t, hRK, ht_norm])).trans_eq (Real.rpow_natCast _ K)
      exact mul_le_mul (hM_Γ t ht_mem) hre (by positivity) hM_Γ_pos.le
    have hhead : ‖∑ k ∈ Finset.range (n / 2 + 1),
        c k * (Ring.multichoose t (n - k) - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹)‖ ≤
        C_head * M * (n : ℝ) ^ (α.re - 2 + δ) := by
      have hterm : ∀ k ∈ Finset.range (n / 2 + 1),
          ‖Ring.multichoose t (n - k) - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹‖ ≤
            (C₁ * (2 : ℝ) ^ (R + 2) + C_u * M_Γ * (k : ℝ)) * (n : ℝ) ^ (t.re - 2) := fun k hk ↦ by
        have hk2 : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpart1 : ‖Ring.multichoose t (n - k) -
            ((n - k : ℕ) : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹‖ ≤
            C₁ * (2 : ℝ) ^ (R + 2) * (n : ℝ) ^ (t.re - 2) :=
          (hmc_bd t ht_mem (n - k) (by omega)).trans <| (mul_le_mul_of_nonneg_left
            (Complex.rpow_sub_two_le_shift ht_norm (by omega) hk2) hC₁.le).trans_eq (by ring)
        have hpart2 : ‖(((n - k : ℕ) : ℂ) ^ (t - 1) - (n : ℂ) ^ (t - 1)) * (Complex.Gamma t)⁻¹‖ ≤
            C_u * M_Γ * (k : ℝ) * (n : ℝ) ^ (t.re - 2) := by
          have hpow := Complex.norm_sub_natCast_cpow_sub_le (by positivity : 0 ≤ R + 1)
            (by omega : 2 * k ≤ n) hn1
            ((norm_sub_le t 1).trans (by simpa using add_le_add_right ht_norm 1))
          rw [norm_mul]
          rw [Complex.sub_re, Complex.one_re] at hpow
          have hpow' : ‖((n - k : ℕ) : ℂ) ^ (t - 1) - (n : ℂ) ^ (t - 1)‖ ≤
              C_u * (k : ℝ) * (n : ℝ) ^ (t.re - 2) :=
            hpow.trans_eq (by dsimp [C_u]; rw [show t.re - 1 - 1 = t.re - 2 by ring])
          calc _ ≤ (C_u * (k : ℝ) * (n : ℝ) ^ (t.re - 2)) * M_Γ :=
                mul_le_mul hpow' (hM_Γ t ht_mem) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        rw [show Ring.multichoose t (n - k) - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹ =
            (Ring.multichoose t (n - k) - ((n - k : ℕ) : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) +
            (((n - k : ℕ) : ℂ) ^ (t - 1) - (n : ℂ) ^ (t - 1)) * (Complex.Gamma t)⁻¹ by ring]
        exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
      calc _ ≤ ∑ k ∈ Finset.range (n / 2 + 1), (M * q ^ k) *
              ((C₁ * (2 : ℝ) ^ (R + 2) + C_u * M_Γ * (k : ℝ)) * (n : ℝ) ^ (t.re - 2)) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k hk ↦ (norm_mul _ _).trans_le
              (mul_le_mul (hc_bd k) (hterm k hk) (norm_nonneg _) (by positivity))
        _ = M * C₁ * (2 : ℝ) ^ (R + 2) * (n : ℝ) ^ (t.re - 2) *
              ∑ k ∈ Finset.range (n / 2 + 1), q ^ k + M * C_u * M_Γ * (n : ℝ) ^ (t.re - 2) *
              ∑ k ∈ Finset.range (n / 2 + 1), (k : ℝ) * q ^ k := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ M * C₁ * (2 : ℝ) ^ (R + 2) * (n : ℝ) ^ (t.re - 2) * (1 - q)⁻¹ +
              M * C_u * M_Γ * (n : ℝ) ^ (t.re - 2) * S_kq := by
            have h1 := hsum_q.sum_le_tsum (Finset.range (n / 2 + 1)) fun _ _ ↦ by positivity
            rw [tsum_geometric_of_lt_one hq0.le hq1] at h1
            have h2 := hsum_kq.sum_le_tsum (Finset.range (n / 2 + 1)) fun _ _ ↦ by positivity
            gcongr
        _ ≤ C_head * M * (n : ℝ) ^ (α.re - 2 + δ) :=
            (le_of_eq (by simp only [C_head, div_eq_mul_inv]; ring)).trans
              (mul_le_mul_of_nonneg_left hpow_α (by positivity))
    have hq_tail := sum_Ico_q_pow_le hq0 hq1 n
    have hmid : ‖∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1),
        c k * (Ring.multichoose t (n - k) - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹)‖ ≤
        ((B_p + M_Γ) / (1 - q)) * M * (n : ℝ) ^ (α.re - 2 + δ) := by
      have hterm : ∀ k ∈ Finset.Ico (n / 2 + 1) (n + 1),
          ‖Ring.multichoose t (n - k) - (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹‖ ≤
            (B_p + M_Γ) * (n : ℝ) ^ K := fun k hk ↦
        (norm_sub_le _ _).trans <| add_le_add (hpoly t ht_mem hn1 (by
          have := (Finset.mem_Ico.mp hk).2; omega)) hpow_t_bd |>.trans_eq (by ring)
      calc _ ≤ ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (M * q ^ k) * ((B_p + M_Γ) * (n : ℝ) ^ K) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k hk ↦ (norm_mul _ _).trans_le
              (mul_le_mul (hc_bd k) (hterm k hk) (norm_nonneg _) (by positivity))
        _ = M * (B_p + M_Γ) * (n : ℝ) ^ K * ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), q ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ((B_p + M_Γ) / (1 - q)) * M * ((n : ℝ) ^ K * q ^ (n / 2)) := by
            calc _ ≤ M * (B_p + M_Γ) * (n : ℝ) ^ K * (q ^ (n / 2) / (1 - q)) := by gcongr
              _ = _ := by ring
        _ ≤ ((B_p + M_Γ) / (1 - q)) * M * (n : ℝ) ^ (α.re - 2 + δ) := by gcongr
    have htail : ‖(∑' k : ℕ, c (k + (n + 1))) * ((n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹)‖ ≤
        (M_Γ / (1 - q)) * M * (n : ℝ) ^ (α.re - 2 + δ) := by
      have hsum_t := (summable_nat_add_iff (n + 1)).mpr hsum_c
      have hts : ∑' k : ℕ, M * q ^ (k + (n + 1)) = M * (q ^ (n + 1) / (1 - q)) := by
        rw [show (fun k : ℕ ↦ M * q ^ (k + (n + 1))) = fun k ↦ M * q ^ (n + 1) * q ^ k by
            ext k; rw [pow_add, mul_comm (q ^ k), mul_assoc],
          tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]; ring
      have hts_bd : ‖∑' k : ℕ, c (k + (n + 1))‖ ≤ M * (q ^ (n / 2) / (1 - q)) :=
        (norm_tsum_le_tsum_norm hsum_t.norm).trans <|
          (hsum_t.norm.tsum_le_tsum (fun k ↦ hc_bd _)
            ((summable_nat_add_iff (n + 1)).mpr (hsum_q.mul_left M))).trans <|
          hts.le.trans <| mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) h1mq.le) hM
      rw [norm_mul]
      calc _ ≤ (M * (q ^ (n / 2) / (1 - q))) * (M_Γ * (n : ℝ) ^ K) :=
            mul_le_mul hts_bd hpow_t_bd (norm_nonneg _) (by positivity)
        _ = (M_Γ / (1 - q)) * M * ((n : ℝ) ^ K * q ^ (n / 2)) := by ring
        _ ≤ (M_Γ / (1 - q)) * M * (n : ℝ) ^ (α.re - 2 + δ) := by gcongr
    have hsplit : Finset.range (n + 1) =
        Finset.range (n / 2 + 1) ∪ Finset.Ico (n / 2 + 1) (n + 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ico (n / 2 + 1) (n + 1)) :=
      Finset.disjoint_left.mpr fun _ hk1 hk2 ↦
        (Nat.not_le_of_gt (Finset.mem_range.mp hk1)) (Finset.mem_Ico.mp hk2).1
    rw [hΦ_eq]
    calc _ ≤ ‖∑ k ∈ Finset.range (n + 1), _‖ + ‖(∑' k : ℕ, c (k + (n + 1))) * _‖ := norm_sub_le _ _
      _ ≤ ‖∑ k ∈ Finset.range (n / 2 + 1), _‖ + ‖∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), _‖ +
            ‖(∑' k : ℕ, c (k + (n + 1))) * _‖ := by
          rw [hsplit, Finset.sum_union hdisj]; gcongr; exact norm_add_le _ _
      _ ≤ (C_head + (B_p + 2 * M_Γ) / (1 - q)) * M * (n : ℝ) ^ (α.re - 2 + δ) :=
          (add_le_add (add_le_add hhead hmid) htail).trans_eq (by ring)
      _ ≤ C' * M * (n : ℝ) ^ (α.re - 2 + δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C']; linarith) hM) (by positivity)
  have hcauchy_Φ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hδ
    hΦ_diff.differentiableOn.diffContOnCl hsp_Φ
  have hmain_eq : iteratedDeriv n (fun z : ℂ ↦
        g z * (1 - z / ρ) ^ (-α) * (-Complex.log (1 - z / ρ)) ^ m) 0 / (n ! : ℂ) -
      g ρ * (ρ ^ n)⁻¹ *
        iteratedDeriv m (fun t : ℂ ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α =
      (ρ ^ n)⁻¹ * iteratedDeriv m Φ α := by
    rw [taylorCoeff_mul_cpow_log_pow hR₁ (norm_pos_iff.mp hρ0) hg.differentiableOn m n,
      hΦ_deriv]
    ring
  rw [hmain_eq, norm_mul, norm_inv, norm_pow]
  calc (‖ρ‖ ^ n)⁻¹ * ‖iteratedDeriv m Φ α‖
      ≤ (‖ρ‖ ^ n)⁻¹ * ((m ! : ℝ) * (C' * M * (n : ℝ) ^ (α.re - 2 + δ)) / δ ^ m) := by gcongr
    _ = ((m ! : ℝ) * C' / δ ^ m) * M * (‖ρ‖ ^ n)⁻¹ * (n : ℝ) ^ (α.re - 2 + δ) := by ring

/-- **Quantitative Flajolet–Odlyzko logarithmic transfer bound.** -/
theorem norm_iteratedDeriv_one_sub_cpow_mul_neg_log_pow_sub_le (α : ℂ) (m : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ‖iteratedDeriv n (fun z : ℂ ↦ (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m) 0 / (n ! : ℂ) -
        iteratedDeriv m (fun t : ℂ ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α‖ ≤
        C * (n : ℝ) ^ (α.re - 2 + δ) := by
  obtain ⟨C, hC, N₀, hbd⟩ := norm_cauchyProd_cpow_log_pow_sub_le (M := 1) (q := 1 / 2)
    zero_le_one (by norm_num) (by norm_num) α m hδ
  exact ⟨C, hC, N₀, fun n hn ↦ by
    simpa using hbd (R₁ := 2) (g := fun _ ↦ 1) (ρ := 1) (by norm_num) diffContOnCl_const
      (fun _ _ ↦ by simp) (by norm_num) (by norm_num) n hn⟩

/-! ### Asymptotic equivalences and non-vacuity witnesses -/

private lemma one_le_log_natCast_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (n : ℝ) :=
    Real.exp_one_lt_d9.trans (by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn])
  exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) hexp.le

private lemma tendsto_finset_sum_inv_log_zero {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (p : ι → ℕ) (hp : ∀ i ∈ s, 1 ≤ p i) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, c i / (Real.log (n : ℝ) : ℂ) ^ p i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hinv : Tendsto (fun n : ℕ ↦ ((Real.log (n : ℝ)) ^ p a)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by have := hp a (Finset.mem_insert_self a s); omega)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
    have h1 : Tendsto (fun n : ℕ ↦ c a * (((Real.log (n : ℝ) ^ p a)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 (c a * ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)
    rw [Complex.ofReal_zero, mul_zero] at h1
    have ha_lim : Tendsto (fun n : ℕ ↦ c a / (Real.log (n : ℝ) : ℂ) ^ p a) atTop (𝓝 0) :=
      h1.congr fun n ↦ by push_cast [div_eq_mul_inv]; rfl
    simpa only [add_zero] using ha_lim.add (ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))

private lemma isLittleO_of_norm_sub_le_rpow_log (a b scale : ℕ → ℂ) (d : ℕ → ℝ)
    (C c r : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (k N₀ : ℕ) (hd : ∀ n, 0 < d n)
    (hbd : ∀ n ≥ N₀, ‖a n - b n‖ ≤ C * d n * (n : ℝ) ^ (r - 1 / 2))
    (hsc_ne : ∀ᶠ n : ℕ in atTop, scale n ≠ 0)
    (hsc_norm : ∀ n ≥ 3, ‖scale n‖ = c * (n : ℝ) ^ r * (Real.log (n : ℝ)) ^ k * d n) :
    (fun n ↦ a n - b n) =o[atTop] scale := by
  rw [Asymptotics.isLittleO_iff_tendsto' (hsc_ne.mono fun _ h h0 ↦ absurd h0 h)]
  have hlim_n : Tendsto (fun n : ℕ ↦ (C / c) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim_n
  filter_upwards [eventually_ge_atTop (max N₀ 3)] with n hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdn_pos := hd n
  have hdn : d n ≠ 0 := hdn_pos.ne'
  have h1_logk : 1 ≤ (Real.log (n : ℝ)) ^ k := one_le_pow₀ (one_le_log_natCast_of_three_le hn3)
  have hrpow_eq : (n : ℝ) ^ (r - 1 / 2) / (n : ℝ) ^ r = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  rw [norm_div, hsc_norm n hn3]
  calc ‖a n - b n‖ / (c * (n : ℝ) ^ r * (Real.log (n : ℝ)) ^ k * d n)
      ≤ (C * d n * (n : ℝ) ^ (r - 1 / 2)) / (c * (n : ℝ) ^ r * (Real.log (n : ℝ)) ^ k * d n) :=
        div_le_div_of_nonneg_right (hbd n ((le_max_left _ _).trans hn)) (by positivity)
    _ = (C / c) * ((n : ℝ) ^ (r - 1 / 2) / (n : ℝ) ^ r) / (Real.log (n : ℝ)) ^ k := by field_simp
    _ ≤ (C / c) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hrpow_eq]; exact div_le_self (by positivity) h1_logk

/-- **Asymptotic equivalence for Cauchy-product logarithmic singularities (`α ∉ -ℕ`).** -/
theorem isEquivalent_coeff_cauchyProd_cpow_log_pow
    {R₁ : ℝ} {g : ℂ → ℂ} {ρ α : ℂ} (hρ0 : 0 < ‖ρ‖) (hρR : ‖ρ‖ < R₁)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R₁)) (hgρ : g ρ ≠ 0)
    (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) (m : ℕ) :
    (fun n : ℕ ↦ iteratedDeriv n (fun z : ℂ ↦
        g z * (1 - z / ρ) ^ (-α) * (-Complex.log (1 - z / ρ)) ^ m) 0 / (n ! : ℂ)) ~[atTop]
      (fun n : ℕ ↦ g ρ / Complex.Gamma α * (n : ℂ) ^ (α - 1) *
        (Real.log n : ℂ) ^ m * (ρ ^ n)⁻¹) := by
  let R' : ℝ := (‖ρ‖ + R₁) / 2
  have hR'0 : 0 < R' := by dsimp only [R']; linarith
  have hR'lt : R' < R₁ := by dsimp only [R']; linarith
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) R').image_of_continuousOn
    (hg.continuousOn.mono (Metric.closedBall_subset_ball hR'lt)).norm).bddAbove
  let M : ℝ := max M₀ 1
  obtain ⟨C, hC, N₀, hbd⟩ := norm_cauchyProd_cpow_log_pow_sub_le (by positivity : 0 ≤ M)
    (div_pos hρ0 hR'0) ((div_lt_one hR'0).mpr (by dsimp only [R']; linarith)) α m
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hΓ_ne : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hA_ne : g ρ / Complex.Gamma α ≠ 0 := div_ne_zero hgρ hΓ_ne
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp hρ0
  let scale : ℕ → ℂ :=
    fun n ↦ g ρ / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (Real.log n : ℂ) ^ m * (ρ ^ n)⁻¹
  have hsc_ne : ∀ᶠ n : ℕ in atTop, scale n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_pos : (0 : ℝ) < Real.log n := by linarith [one_le_log_natCast_of_three_le hn]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA_ne (Complex.natCast_cpow_ne_zero (by omega) _))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlog_pos.ne'))) (inv_ne_zero (pow_ne_zero _ hρ_ne))
  have herr_o := isLittleO_of_norm_sub_le_rpow_log _ _ scale (fun n ↦ (‖ρ‖ ^ n)⁻¹)
    (C * M) ‖g ρ / Complex.Gamma α‖ (α.re - 1) (by positivity) (norm_pos_iff.mpr hA_ne) m N₀
    (fun n ↦ inv_pos.mpr (pow_pos hρ0 n))
    (fun n hn ↦ (hbd hR'0 (hg.diffContOnCl_ball (Metric.closedBall_subset_ball hR'lt))
      (fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)) hρ0
      (by rw [div_mul_cancel₀ _ hR'0.ne']) n hn).trans_eq
        (by rw [show α.re - 2 + (1 / 2 : ℝ) = α.re - 1 - 1 / 2 by ring]))
    hsc_ne (fun n hn ↦ by
      have hlog : 0 ≤ Real.log n := by linarith [one_le_log_natCast_of_three_le hn]
      simp only [scale, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlog,
        Complex.norm_natCast_cpow_eq (by omega : 1 ≤ n), Complex.sub_re, Complex.one_re])
  have h1_lim : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ∑ j ∈ Finset.Ico 1 (m + 1),
      (m.choose j : ℂ) * Complex.Gamma α *
        iteratedDeriv j (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α / (Real.log n : ℂ) ^ j)
      atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_finset_sum_inv_log_zero _ _ _ fun j hj ↦ (Finset.mem_Ico.mp hj).1)
  have hmain_eq : (fun n : ℕ ↦ g ρ * (ρ ^ n)⁻¹ *
      iteratedDeriv m (fun t : ℂ ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α) ~[atTop] scale := by
    refine Asymptotics.isEquivalent_of_tendsto_one (h1_lim.congr' ?_)
    filter_upwards [eventually_ge_atTop 3, hsc_ne] with n hn _
    have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [one_le_log_natCast_of_three_le hn])
    have hpow_ne := Complex.natCast_cpow_ne_zero (by omega : n ≠ 0) (α - 1)
    rw [Pi.div_apply, Complex.iteratedDeriv_cpow_mul_inv_gamma α m (by omega : 1 ≤ n),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
      Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, iteratedDeriv_zero]
    have hsc1 : (g ρ * (ρ ^ n)⁻¹ * ((n : ℂ) ^ (α - 1) * ((1 : ℂ) * (Real.log n : ℂ) ^ m *
        (Complex.Gamma α)⁻¹))) / scale n = 1 := by
      dsimp only [scale]; field_simp [hΓ_ne, hgρ, hρ_ne, hpow_ne, pow_ne_zero m hlog_ne]
    symm; rw [mul_add, mul_add, add_div, hsc1, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hlog_pow : (Real.log n : ℂ) ^ m = (Real.log n : ℂ) ^ (m - j) * (Real.log n : ℂ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjm]
    dsimp only [scale]; rw [hlog_pow]
    field_simp [pow_ne_zero _ hlog_ne, hΓ_ne, hgρ, hρ_ne, hpow_ne]
  exact (Asymptotics.IsEquivalent.add_isLittleO hmain_eq herr_o).congr_left
    (Filter.Eventually.of_forall fun n ↦ by simp only [Pi.add_apply]; ring)

/-- **Flajolet–Odlyzko logarithmic transfer (`α ∉ -ℕ`).** -/
theorem isEquivalent_coeff_one_sub_cpow_mul_log_pow {α : ℂ} (hα : ∀ k : ℕ, α ≠ -(k : ℂ))
    (m : ℕ) :
    (fun n : ℕ ↦ iteratedDeriv n (fun z : ℂ ↦
        (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m) 0 / (n ! : ℂ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (α - 1) * (Real.log n : ℂ) ^ m / Complex.Gamma α) := by
  simpa [one_div, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
    isEquivalent_coeff_cauchyProd_cpow_log_pow (R₁ := 2) (g := fun _ ↦ 1) (ρ := 1)
      (by norm_num) (by norm_num) (differentiableOn_const 1) one_ne_zero hα m

/-- **Flajolet–Odlyzko logarithmic transfer at `α = 0` (`m ≥ 1`).** -/
theorem isEquivalent_coeff_log_pow {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦ iteratedDeriv n (fun z : ℂ ↦ (-Complex.log (1 - z)) ^ m) 0 / (n ! : ℂ)) ~[atTop]
      (fun n : ℕ ↦ (m : ℂ) * (Real.log n : ℂ) ^ (m - 1) / (n : ℂ)) := by
  obtain ⟨C, hC, N₀, hbd⟩ :=
    norm_iteratedDeriv_one_sub_cpow_mul_neg_log_pow_sub_le 0 m (by norm_num : (0 : ℝ) < 1 / 2)
  let scale : ℕ → ℂ := fun n ↦ (m : ℂ) * (Real.log n : ℂ) ^ (m - 1) / (n : ℂ)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsc_ne : ∀ᶠ n : ℕ in atTop, scale n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_pos : (0 : ℝ) < Real.log n := by linarith [one_le_log_natCast_of_three_le hn]
    exact div_ne_zero (mul_ne_zero hm_ne (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlog_pos.ne')))
      (Nat.cast_ne_zero.mpr (by omega))
  have herr_o := isLittleO_of_norm_sub_le_rpow_log _ _ scale (fun _ ↦ (1 : ℝ))
    C (m : ℝ) (-1 : ℝ) hC.le (by exact_mod_cast hm) (m - 1) N₀ (fun _ ↦ zero_lt_one)
    (fun n hn ↦ by
      have h := hbd n hn
      simp only [neg_zero, Complex.cpow_zero, one_mul, Complex.zero_re] at h
      exact h.trans_eq (by ring_nf))
    hsc_ne (fun n hn ↦ by
      have hlog : 0 ≤ Real.log n := by linarith [one_le_log_natCast_of_three_le hn]
      simp only [scale, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hlog]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_one]; ring)
  have h1_lim : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ∑ j ∈ Finset.Ico 2 (m + 1),
      ((m.choose j : ℂ) / (m : ℂ)) *
        iteratedDeriv j (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) 0 / (Real.log n : ℂ) ^ (j - 1))
      atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_finset_sum_inv_log_zero _ _ _ fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; omega)
  have hmain_eq : (fun n : ℕ ↦
      iteratedDeriv m (fun t : ℂ ↦ (n : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) 0) ~[atTop]
      scale := by
    refine Asymptotics.isEquivalent_of_tendsto_one (h1_lim.congr' ?_)
    filter_upwards [eventually_ge_atTop 3, hsc_ne] with n hn _
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [one_le_log_natCast_of_three_le hn])
    rw [Pi.div_apply, Complex.iteratedDeriv_cpow_mul_inv_gamma 0 m (by omega : 1 ≤ n),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1), iteratedDeriv_zero,
      Complex.Gamma_zero, inv_zero, mul_zero, zero_add, Nat.choose_one_right,
      iteratedDeriv_one, Complex.deriv_inv_gamma_zero, mul_one, zero_sub, Complex.cpow_neg_one]
    have h1 : (n : ℂ)⁻¹ * ((m : ℂ) * (Real.log n : ℂ) ^ (m - 1)) / scale n = 1 := by
      dsimp only [scale]; field_simp [hn_ne, hm_ne, pow_ne_zero _ hlog_ne]
    symm; rw [mul_add, add_div, h1, Finset.mul_sum, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hlog_pow : (Real.log n : ℂ) ^ (m - 1) =
        (Real.log n : ℂ) ^ (m - j) * (Real.log n : ℂ) ^ (j - 1) := by
      rw [← pow_add, show m - j + (j - 1) = m - 1 by omega]
    dsimp only [scale]; rw [hlog_pow]; field_simp [hn_ne, hm_ne, pow_ne_zero _ hlog_ne]
  exact (Asymptotics.IsEquivalent.add_isLittleO hmain_eq herr_o).congr_left
    (Filter.Eventually.of_forall fun n ↦ by simp only [Pi.add_apply]; ring)

/-- **Non-vacuity witness for Cauchy-product logarithmic singularity transfer.** -/
theorem exists_logarithmicSingularity_coeff_witness :
    ∃ (R₁ : ℝ) (g : ℂ → ℂ) (ρ α : ℂ) (m : ℕ),
      0 < ‖ρ‖ ∧ ‖ρ‖ < R₁ ∧ DifferentiableOn ℂ g (Metric.ball 0 R₁) ∧ g ρ ≠ 0 ∧
      (∀ k : ℕ, α ≠ -(k : ℂ)) ∧
      (fun n : ℕ ↦ iteratedDeriv n (fun z : ℂ ↦
          g z * (1 - z / ρ) ^ (-α) * (-Complex.log (1 - z / ρ)) ^ m) 0 / (n ! : ℂ)) ~[atTop]
        (fun n : ℕ ↦ g ρ / Complex.Gamma α * (n : ℂ) ^ (α - 1) *
          (Real.log n : ℂ) ^ m * (ρ ^ n)⁻¹) := by
  let g : ℂ → ℂ := fun z ↦ 1 + z
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiable_const 1 |>.add differentiable_id).differentiableOn
  have hα : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have := congrArg Complex.re hk
    have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    simp only [hre, Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨1, g, 1 / 2, 1 / 2, 1, by norm_num, by norm_num, hg, by norm_num [g], hα,
    isEquivalent_coeff_cauchyProd_cpow_log_pow (by norm_num) (by norm_num) hg
      (by norm_num [g]) hα 1⟩

/-- **Sharpness witness at `α = 0`.** -/
theorem logarithmicSingularity_alpha_zero_witness :
    (Complex.Gamma 0)⁻¹ = 0 ∧ deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 0 = 1 ∧
      (fun n : ℕ ↦ iteratedDeriv n (fun z : ℂ ↦ (-Complex.log (1 - z)) ^ 2) 0 / (n ! : ℂ)) ~[atTop]
        (fun n : ℕ ↦ (2 : ℂ) * (Real.log n : ℂ) / (n : ℂ)) := by
  refine ⟨by simp [Complex.Gamma_zero], Complex.deriv_inv_gamma_zero, ?_⟩
  simpa using isEquivalent_coeff_log_pow (m := 2) (by norm_num)

end Combinatorics.Analytic
