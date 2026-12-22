module

public import PaperLib.Analysis.SpecialFunctions.BesselZero

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zero Spacing and Square-Contour Lower Bounds for the First-Order Bessel Function

This module establishes quantitative spacing and nonvanishing estimates for the nonnegative zeros
`Real.besselJNatZero 1 r` of the real Bessel function $J_1$, together with a uniform exponential
lower bound for $|J_1(z)|$ along expanding square contours
$\max(|\mathrm{Re}\,z|, |\mathrm{Im}\,z|) = (N + \tfrac{3}{4})\pi$ in the complex plane via
analytic continuation of Watson's Laplace-type integral representation.

## Main declarations

* `Real.besselJ_one_besselJNatZero`: every `Real.besselJNatZero 1 r` ($r \in \mathbb{N}$,
  including $j_{1,0} = 0$) is a zero of $J_1$.
* `Real.besselJ_zero_besselJNatZero_one_ne_zero`: $J_0(j_{1,r}) \ne 0$ for every $r \in \mathbb{N}$.
* `Real.pi_mul_le_besselJNatZero_one`: linear spacing bound $r \pi \le j_{1,r}$ for all
  $r \in \mathbb{N}$.
* `Real.besselJ_zero_sq_at_zero_ge`, `Real.inv_besselJ_zero_sq_besselJNatZero_one_le`: quantitative
  lower bound $\frac{1}{4 j_{1,r}} < J_0(j_{1,r})^2$ (and reciprocal upper bound
  $J_0(j_{1,r})^{-2} \le 4 j_{1,r}$) for $r \ge 1$.
* `Complex.besselJ_one_lower_bound_on_square`: for every $N \ge 2$ and $z \in \mathbb{C}$ on the
  square $\max(|\mathrm{Re}\,z|, |\mathrm{Im}\,z|) = (N + \tfrac{3}{4})\pi$,
  $e^{|\mathrm{Im}\,z|} / (8 \sqrt{\pi \|z\|}) \le \|J_1(z)\|$.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Metric
open scoped Nat Topology Real ComplexConjugate

namespace Real

/-! ### 1. Nonnegative Zeros of `J_1` and Quantitative `J_0` Bounds -/

/-- Every `Real.besselJNatZero 1 r` (`r : ℕ`, with `r = 0` giving `0`) is a zero of `J_1`. -/
@[simp, grind =]
theorem besselJ_one_besselJNatZero (r : ℕ) : besselJ 1 (besselJNatZero 1 r) = 0 := by
  cases r with
  | zero =>
    rw [besselJNatZero_zero, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      besselJ_natCast_eq_pow_mul_besselJReduced]
    simp
  | succ k => simpa using besselJ_besselJNatZero 1 (Nat.succ_pos k)

/-- `J_0` does not vanish at any nonnegative zero `Real.besselJNatZero 1 r` of `J_1`. -/
theorem besselJ_zero_besselJNatZero_one_ne_zero (r : ℕ) :
    besselJ 0 (besselJNatZero 1 r) ≠ 0 := by
  cases r with
  | zero =>
    rw [besselJNatZero_zero, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
      besselJ_natCast_eq_pow_mul_besselJReduced]
    simp
  | succ k =>
    have hpos : 0 < besselJNatZero 1 (k + 1) := besselJNatZero_pos 1 (Nat.succ_pos k)
    have hderiv : deriv (besselJ 0) (besselJNatZero 1 (k + 1)) = 0 := by
      rw [deriv_besselJ_zero_eq_neg_besselJ_one, besselJ_one_besselJNatZero, neg_zero]
    have hlow := abs_besselJ_gt_inv_two_sqrt (n := 0) hpos
      (by simp only [Nat.cast_zero, mul_zero]; exact hpos.le)
      (by simpa only [Nat.cast_zero] using hderiv)
    simp only [Nat.cast_zero] at hlow
    exact abs_pos.mp (lt_trans (by positivity) hlow)

private lemma besselJ_one_pos_of_le_seven_halves {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 7 / 2) :
    0 < besselJ 1 x := by
  have hsum := hasSum_besselJ_natCast 1 x
  let t : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 1) / (j ! * (j + 1)!)
  have ht_eq (j : ℕ) : t j = (-1 : ℝ) ^ j * (x / 2) * ((x / 2) ^ 2) ^ j / (j ! * (j + 1)!) := by
    dsimp only [t]; rw [pow_succ, pow_mul]; ring
  have hy_le : (x / 2) ^ 2 ≤ 49 / 16 := by nlinarith
  have h03 : 0 < t 0 + t 1 + t 2 + t 3 := by
    rw [ht_eq 0, ht_eq 1, ht_eq 2, ht_eq 3]; set y : ℝ := (x / 2) ^ 2
    have hfac : (-1 : ℝ) ^ 0 * (x / 2) * y ^ 0 / (((0 : ℕ)! : ℝ) * ((0 + 1 : ℕ)! : ℝ)) +
        (-1 : ℝ) ^ 1 * (x / 2) * y ^ 1 / (((1 : ℕ)! : ℝ) * ((1 + 1 : ℕ)! : ℝ)) +
        (-1 : ℝ) ^ 2 * (x / 2) * y ^ 2 / (((2 : ℕ)! : ℝ) * ((2 + 1 : ℕ)! : ℝ)) +
        (-1 : ℝ) ^ 3 * (x / 2) * y ^ 3 / (((3 : ℕ)! : ℝ) * ((3 + 1 : ℕ)! : ℝ)) =
        (x / 2) * (1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144) := by norm_num [Nat.factorial]; ring
    rw [hfac]; refine mul_pos (half_pos hx0) ?_
    have h1 : y ^ 2 * (12 - y) ≥ y ^ 2 * (12 - 49 / 16) := by nlinarith
    nlinarith [sq_nonneg (y - 3)]
  have htail : HasSum (fun k : ℕ ↦ t (k + 4)) (besselJ 1 x - (t 0 + t 1 + t 2 + t 3)) := by
    simpa [t, Finset.sum_range_succ, add_assoc] using (hasSum_nat_add_iff' 4).mpr hsum
  have hse : Summable (fun k : ℕ ↦ t (2 * k + 4)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun k : ℕ ↦ t (2 * k + 1 + 4)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hpair_nn (k : ℕ) : 0 ≤ t (2 * k + 4) + t (2 * k + 1 + 4) := by
    set m : ℕ := 2 * (k + 2); set y : ℝ := (x / 2) ^ 2
    have hev : 2 * k + 4 = m := by omega
    have hodd : 2 * k + 1 + 4 = m + 1 := by omega
    have hs1 : (-1 : ℝ) ^ m = 1 := by dsimp [m]; simp [pow_mul]
    have hs2 : (-1 : ℝ) ^ (m + 1) = -1 := by dsimp [m]; simp [pow_add, pow_mul]
    have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
    have hfac1 : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hfac2 : ((m + 1 + 1)! : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    rw [ht_eq (2 * k + 4), ht_eq (2 * k + 1 + 4), hev, hodd, hs1, hs2, pow_succ y m, hfac2, hfac1]
    have hden1 : (m ! : ℝ) ≠ 0 := by positivity
    have hden2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden3 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrew : 1 * (x / 2) * y ^ m / ((m ! : ℝ) * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ))) +
        -1 * (x / 2) * (y ^ m * y) /
          ((((m + 1 : ℕ) : ℝ) * (m ! : ℝ)) *
            (((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)))) =
        ((x / 2) * y ^ m / ((m ! : ℝ) * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)))) *
          (1 - y / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := by
      field_simp [hden1, hden2, hden3]; ring
    rw [hrew]; refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rw [div_le_one (by positivity),
      show ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) by
        push_cast; ring]
    dsimp [y]; nlinarith
  have htail_nn : 0 ≤ besselJ 1 x - (t 0 + t 1 + t 2 + t 3) := by
    rw [← htail.tsum_eq, ← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
    exact tsum_nonneg hpair_nn
  linarith

/-- Linear lower bound `r * π ≤ besselJNatZero 1 r` for all `r : ℕ`. -/
theorem pi_mul_le_besselJNatZero_one (r : ℕ) : (r : ℝ) * π ≤ besselJNatZero 1 r := by
  induction r with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, Nat.cast_one, one_mul]
      have hj_gt : (7 / 2 : ℝ) < besselJNatZero 1 1 := by
        by_contra! hle
        have hpos := besselJ_one_pos_of_le_seven_halves (besselJNatZero_pos 1 le_rfl) hle
        rw [besselJ_one_besselJNatZero 1] at hpos; exact hpos.false
      linarith [pi_lt_d2]
    | succ m =>
      have hgap := pi_le_besselJOrderZero_succ_sub (ν := 1) (by norm_num) (Nat.succ_pos m)
      rw [show besselJOrderZero 1 (m + 1) = besselJNatZero 1 (m + 1) by
          simpa using besselJOrderZero_natCast 1 (m + 1),
        show besselJOrderZero 1 (m + 2) = besselJNatZero 1 (m + 2) by
          simpa using besselJOrderZero_natCast 1 (m + 2)] at hgap
      push_cast at ih ⊢; linarith

/-- At every positive zero `besselJNatZero 1 r` (`r ≥ 1`) of `J_1`, `J_0` satisfies
`1 / (4 * besselJNatZero 1 r) < besselJ 0 (besselJNatZero 1 r) ^ 2`. -/
theorem besselJ_zero_sq_at_zero_ge {r : ℕ} (hr : 1 ≤ r) :
    1 / (4 * besselJNatZero 1 r) < besselJ 0 (besselJNatZero 1 r) ^ 2 := by
  have hpos := besselJNatZero_pos 1 hr
  have hderiv : deriv (besselJ 0) (besselJNatZero 1 r) = 0 := by
    rw [deriv_besselJ_zero_eq_neg_besselJ_one, besselJ_one_besselJNatZero, neg_zero]
  have hlow := abs_besselJ_gt_inv_two_sqrt (n := 0) hpos
    (by simp only [Nat.cast_zero, mul_zero]; exact hpos.le)
    (by simpa only [Nat.cast_zero] using hderiv)
  simp only [Nat.cast_zero] at hlow
  have hsq := pow_lt_pow_left₀ hlow (by positivity) two_ne_zero
  rw [sq_abs, div_pow, one_pow, mul_pow, sq_sqrt hpos.le] at hsq; linarith

/-- At every positive zero `besselJNatZero 1 r` (`r ≥ 1`) of `J_1`, the reciprocal weight
satisfies `1 / besselJ 0 (besselJNatZero 1 r) ^ 2 ≤ 4 * besselJNatZero 1 r`. -/
theorem inv_besselJ_zero_sq_besselJNatZero_one_le {r : ℕ} (hr : 1 ≤ r) :
    1 / besselJ 0 (besselJNatZero 1 r) ^ 2 ≤ 4 * besselJNatZero 1 r := by
  have hpos := besselJNatZero_pos 1 hr
  have h := besselJ_zero_sq_at_zero_ge hr
  rw [div_le_iff₀ (sq_pos_of_ne_zero (besselJ_zero_besselJNatZero_one_ne_zero r))]
  have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * besselJNatZero 1 r)).mp h
  linarith

end Real

/-! ### 2. Complex Watson Representation of `J_1(z)` and Square-Boundary Lower Bound -/

namespace Complex

private lemma one_add_sign_I_mul_div_mem_slitPlane (s : ℝ) (hs : s ≠ 0) {z : ℂ} (hz : 0 < z.re)
    {u : ℝ} (hu : 0 < u) : 1 + (s : ℂ) * I * (u : ℂ) / (2 * z) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hden : 0 < 2 * normSq z := mul_pos two_pos (normSq_pos.mpr hz0)
  have hdiv : (s : ℂ) * I * (u : ℂ) / (2 * z) =
      (((s * u * z.im) / (2 * normSq z) : ℝ) : ℂ) +
        (((s * u * z.re) / (2 * normSq z) : ℝ) : ℂ) * I := by
    rw [div_eq_mul_inv, mul_inv, inv_def z]
    apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
  rw [hdiv]
  simp only [add_im, one_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_add]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hs hu.ne') hz.ne') hden.ne'

private def watsonAmpOne (s : ℝ) (z : ℂ) : ℂ :=
  (Gamma (3 / 2 : ℂ))⁻¹ *
    ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
      (1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ)

private lemma norm_cpow_half_sub_one_le (v : ℂ) : ‖(1 + v) ^ (2⁻¹ : ℂ) - 1‖ ≤ ‖v‖ := by
  have hge1 : 1 ≤ ‖(1 + v) ^ (2⁻¹ : ℂ) + 1‖ := by
    have hre : 0 ≤ ((1 + v) ^ (2⁻¹ : ℂ)).re := by rw [cpow_inv_two_re]; exact Real.sqrt_nonneg _
    exact (show 1 ≤ ((1 + v) ^ (2⁻¹ : ℂ) + 1).re by simp [hre]).trans (re_le_norm _)
  have hsq : ((1 + v) ^ (2⁻¹ : ℂ)) ^ 2 = 1 + v := by
    by_cases h0 : 1 + v = 0
    · rw [h0, zero_cpow (by norm_num), zero_pow two_ne_zero]
    · rw [sq, ← cpow_add _ _ h0, show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num, cpow_one]
  have hmul : ‖(1 + v) ^ (2⁻¹ : ℂ) - 1‖ * ‖(1 + v) ^ (2⁻¹ : ℂ) + 1‖ = ‖v‖ := by
    rw [← norm_mul]; congr 1; linear_combination hsq
  nlinarith [norm_nonneg ((1 + v) ^ (2⁻¹ : ℂ) - 1)]

private lemma integrableOn_exp_neg_mul_rpow_quad {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) :=
  (Real.GammaIntegral_convergent (s := s + 1) (by linarith)).congr_fun
    (fun _ _ ↦ by simp [add_sub_cancel_right]) measurableSet_Ioi

private lemma integrableOn_watsonAmpOne_integrand {s : ℝ} (hs : s ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
      (1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ)) (Ioi 0) := by
  have hc1 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (2⁻¹ : ℂ)) (Ioi 0) := fun _ (hu : 0 < _) ↦
    ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ ↦ (1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ))
      (Ioi 0) := fun _ (hu : 0 < _) ↦
    (ContinuousAt.cpow
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + (s : ℂ) * I * (t : ℂ) / (2 * z)).continuousAt
      continuousAt_const (one_add_sign_I_mul_div_mem_slitPlane s hs hz hu)).continuousWithinAt
  have hcont : ContinuousOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
      (1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ)) (Ioi 0) :=
    (((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn).mul hc1).mul
      hc2
  refine ((integrableOn_exp_neg_mul_rpow_quad (s := 2⁻¹) (by norm_num)).add
    ((integrableOn_exp_neg_mul_rpow_quad (s := 3 / 2) (by norm_num)).const_mul
      (|s| / (2 * ‖z‖)))).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← ofReal_cpow hu.le, norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]
  have hle : ‖(1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ)‖ ≤ 1 + |s| * u / (2 * ‖z‖) := by
    have h1 := norm_sub_norm_le ((1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ)) 1
    have h2 := norm_cpow_half_sub_one_le ((s : ℂ) * I * (u : ℂ) / (2 * z))
    have hvn : ‖(s : ℂ) * I * (u : ℂ) / (2 * z)‖ = |s| * u / (2 * ‖z‖) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, Complex.norm_ofNat]
    rw [norm_one] at h1; rw [hvn] at h2; linarith
  have hpow : u ^ (2⁻¹ : ℝ) * u = u ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 2⁻¹ + 1 by norm_num, Real.rpow_add_one hu.ne']
  calc Real.exp (-u) * u ^ (2⁻¹ : ℝ) *
          ‖(1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ ((2⁻¹ : ℝ) : ℂ)‖
      ≤ Real.exp (-u) * u ^ (2⁻¹ : ℝ) * (1 + |s| * u / (2 * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (by simpa using hle) (by positivity)
    _ = Real.exp (-u) * u ^ (2⁻¹ : ℝ) +
          (|s| / (2 * ‖z‖)) * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by
        rw [← hpow]; ring

private lemma norm_watsonAmpOne_sub_one_le {s : ℝ} (hs : s ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    ‖watsonAmpOne s z - 1‖ ≤ (3 / 4) * |s| / ‖z‖ := by
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hGC : Gamma (3 / 2 : ℂ) = (Real.Gamma (3 / 2) : ℂ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Gamma_ofReal]
  have h1_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ))) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_rpow_quad (s := 2⁻¹) (by norm_num)).ofReal (𝕜 := ℂ)).congr_fun
      (fun u (hu : 0 < u) ↦ by
        dsimp only
        rw [RCLike.ofReal_eq_complex_ofReal, ofReal_mul, ofReal_cpow hu.le, ofReal_inv,
          ofReal_ofNat]) measurableSet_Ioi
  have h1_val : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) =
      Gamma (3 / 2 : ℂ) := by
    have hcongr : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) =
        ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * u ^ (2⁻¹ : ℝ) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        rw [ofReal_mul, ofReal_cpow hu.le, ofReal_inv, ofReal_ofNat]
    have hG1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (2⁻¹ : ℝ) = Real.Gamma (3 / 2) := by
      rw [Real.Gamma_eq_integral (s := 3 / 2) (by norm_num)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by norm_num
    rw [hcongr, integral_complex_ofReal, hG1, hGC]
  have hsub : watsonAmpOne s z - 1 = (Gamma (3 / 2 : ℂ))⁻¹ *
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
        ((1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ) - 1) := by
    have hGne : Gamma (3 / 2 : ℂ) ≠ 0 := by rw [hGC]; exact ofReal_ne_zero.mpr hG_pos.ne'
    calc watsonAmpOne s z - 1
        = (Gamma (3 / 2 : ℂ))⁻¹ *
            ((∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
              (1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ)) -
              ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ))) := by
          rw [watsonAmpOne, h1_val, mul_sub, inv_mul_cancel₀ hGne]
      _ = (Gamma (3 / 2 : ℂ))⁻¹ *
            ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
              ((1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ) - 1) := by
          rw [← integral_sub (integrableOn_watsonAmpOne_integrand hs hz) h1_int]
          congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hsub, norm_mul, norm_inv, hGC, norm_real, Real.norm_eq_abs, abs_of_pos hG_pos]
  have hdom := (integrableOn_exp_neg_mul_rpow_quad (s := 3 / 2) (by norm_num)).const_mul
    (|s| / (2 * ‖z‖))
  have hint_sub : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
      ((1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ) - 1)) (Ioi 0) :=
    ((integrableOn_watsonAmpOne_integrand hs hz).sub h1_int).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hG52 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (3 / 2 : ℝ) =
      (3 / 2) * Real.Gamma (3 / 2) := by
    rw [show (3 / 2) * Real.Gamma (3 / 2) = Real.Gamma (5 / 2) by
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)],
      Real.Gamma_eq_integral (s := 5 / 2) (by norm_num)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by norm_num
  have hint_le : ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
        ((1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ) - 1)‖ ≤
      (|s| / (2 * ‖z‖)) * ((3 / 2) * Real.Gamma (3 / 2)) := by
    calc ‖∫ u in Ioi (0 : ℝ), _‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖(Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
            ((1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), (|s| / (2 * ‖z‖)) * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by
          refine setIntegral_mono_on hint_sub.norm hdom measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← ofReal_cpow hu.le, norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]
          have hle := norm_cpow_half_sub_one_le ((s : ℂ) * I * (u : ℂ) / (2 * z))
          have hvn : ‖(s : ℂ) * I * (u : ℂ) / (2 * z)‖ = |s| * u / (2 * ‖z‖) := by
            rw [norm_div, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, Complex.norm_ofNat]
          rw [hvn] at hle
          have hpow : u ^ (2⁻¹ : ℝ) * u = u ^ (3 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 2⁻¹ + 1 by norm_num, Real.rpow_add_one hu.ne']
          calc Real.exp (-u) * u ^ (2⁻¹ : ℝ) *
                  ‖(1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ ((2⁻¹ : ℝ) : ℂ) - 1‖
              ≤ Real.exp (-u) * u ^ (2⁻¹ : ℝ) * (|s| * u / (2 * ‖z‖)) :=
                mul_le_mul_of_nonneg_left (by simpa using hle) (by positivity)
            _ = (|s| / (2 * ‖z‖)) * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by rw [← hpow]; ring
      _ = (|s| / (2 * ‖z‖)) * ((3 / 2) * Real.Gamma (3 / 2)) := by rw [integral_const_mul, hG52]
  calc (Real.Gamma (3 / 2))⁻¹ *
        ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
          ((1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ) - 1)‖
      ≤ (Real.Gamma (3 / 2))⁻¹ * ((|s| / (2 * ‖z‖)) * ((3 / 2) * Real.Gamma (3 / 2))) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hG_pos.le)
    _ = (3 / 4) * |s| / ‖z‖ := by field_simp [hG_pos.ne']; ring

private lemma differentiableOn_watsonAmpOne {s : ℝ} (hs : s ≠ 0) :
    DifferentiableOn ℂ (watsonAmpOne s) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set ε : ℝ := z₀.re / 2; have hε : 0 < ε := half_pos hz₀_re
  have hball_re : ∀ z ∈ ball z₀ ε, ε < z.re := fun z hz ↦ by
    have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by simpa [sub_re] using abs_re_le_norm (z - z₀)
    have h3 := (abs_lt.mp (h1.trans_lt (by simpa [dist_eq_norm] using hz))).1
    dsimp only [ε] at h3 ⊢; linarith
  let F : ℂ → ℝ → ℂ := fun z u ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
      (1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (2⁻¹ : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z u ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)) *
      ((2⁻¹ : ℂ) * (1 + (s : ℂ) * I * (u : ℂ) / (2 * z)) ^ (-(2⁻¹ : ℂ)) *
        (-((s : ℂ) * I * (u : ℂ) / (2 * z ^ 2))))
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ ball z₀ ε,
      HasDerivAt (F · u) (F' z u) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
    have hz_re : 0 < z.re := hε.trans (hball_re z hz)
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
    have hinner : HasDerivAt (fun w : ℂ ↦ 1 + (s : ℂ) * I * (u : ℂ) / (2 * w))
        (-((s : ℂ) * I * (u : ℂ) / (2 * z ^ 2))) z :=
      (((hasDerivAt_inv hz0).const_mul ((s : ℂ) * I * (u : ℂ) / 2)).const_add 1)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
        |>.congr_deriv (by field_simp [hz0])
    have hcp := (hinner.cpow_const (c := (2⁻¹ : ℂ))
      (one_add_sign_I_mul_div_mem_slitPlane s hs hz_re hu)).congr_deriv
      (by rw [show (2⁻¹ : ℂ) - 1 = -(2⁻¹ : ℂ) by norm_num])
    exact hcp.const_mul ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ (2⁻¹ : ℂ)))
  set M₀ : ℝ := ‖z₀‖ + ε; have hM₀ : 0 < M₀ := by positivity
  set B : ℝ := (2⁻¹ : ℝ) * (ε / M₀) ^ (-(2⁻¹ : ℝ)) * (|s| / (2 * ε ^ 2))
  have hbound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ ball z₀ ε,
      ‖F' z u‖ ≤ B * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
    have hz_re : ε < z.re := hball_re z hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re; linarith
    have hz_n : ε < ‖z‖ := hz_re.trans_le (re_le_norm z)
    have hz_le : ‖z‖ ≤ M₀ := by
      have h1 := norm_sub_norm_le z z₀; have h2 : ‖z - z₀‖ < ε := by simpa [dist_eq_norm] using hz
      dsimp only [M₀]; linarith
    have hlow_arg : ε / M₀ ≤ ‖1 + (s : ℂ) * I * (u : ℂ) / (2 * z)‖ := by
      rw [show 1 + (s : ℂ) * I * (u : ℂ) / (2 * z) = (2 * z + (s : ℂ) * I * (u : ℂ)) / (2 * z) by
        field_simp [hz0], norm_div, norm_mul, Complex.norm_ofNat]
      have hnum : 2 * ε ≤ ‖2 * z + (s : ℂ) * I * (u : ℂ)‖ :=
        (show 2 * ε ≤ (2 * z + (s : ℂ) * I * (u : ℂ)).re by simp; linarith).trans (re_le_norm _)
      have hden_pos : 0 < 2 * ‖z‖ := mul_pos two_pos (norm_pos_iff.mpr hz0)
      calc ε / M₀ = (2 * ε) / (2 * M₀) := by field_simp
        _ ≤ (2 * ε) / (2 * ‖z‖) := div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
        _ ≤ ‖2 * z + (s : ℂ) * I * (u : ℂ)‖ / (2 * ‖z‖) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
    have hw0 : 1 + (s : ℂ) * I * (u : ℂ) / (2 * z) ≠ 0 :=
      slitPlane_ne_zero (one_add_sign_I_mul_div_mem_slitPlane s hs (hε.trans hz_re) hu)
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _),
      norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      show -((2⁻¹ : ℝ) : ℂ) = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) by push_cast; ring, norm_cpow_of_ne_zero hw0]
    simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
    have hcp_le : ‖1 + (s : ℂ) * I * (u : ℂ) / (2 * z)‖ ^ (-(2⁻¹ : ℝ)) ≤
        (ε / M₀) ^ (-(2⁻¹ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hε hM₀) hlow_arg (by norm_num)
    have hfrac_le : ‖(s : ℂ) * I * (u : ℂ) / (2 * z ^ 2)‖ ≤ |s| * u / (2 * ε ^ 2) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, Complex.norm_ofNat, norm_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hpow : u ^ (2⁻¹ : ℝ) * u = u ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 2⁻¹ + 1 by norm_num, Real.rpow_add_one hu.ne']
    calc Real.exp (-u) * u ^ (2⁻¹ : ℝ) *
          (2⁻¹ * ‖1 + (s : ℂ) * I * (u : ℂ) / (2 * z)‖ ^ (-(2⁻¹ : ℝ)) *
            ‖(s : ℂ) * I * (u : ℂ) / (2 * z ^ 2)‖)
        ≤ Real.exp (-u) * u ^ (2⁻¹ : ℝ) *
          (2⁻¹ * (ε / M₀) ^ (-(2⁻¹ : ℝ)) * (|s| * u / (2 * ε ^ 2))) := by gcongr
      _ = B * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by rw [← hpow]; dsimp only [B]; ring
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [ball_mem_nhds z₀ hε] with z hz
    exact (integrableOn_watsonAmpOne_integrand hs (hε.trans (hball_re z hz))).1
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (0 : ℝ))) := by
    have hc1 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (2⁻¹ : ℂ)) (Ioi (0 : ℝ)) :=
      fun _ (hu : 0 < _) ↦ ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
        continuous_ofReal.continuousAt).continuousWithinAt
    have hc2 : ContinuousOn
        (fun u : ℝ ↦ (1 + (s : ℂ) * I * (u : ℂ) / (2 * z₀)) ^ (-(2⁻¹ : ℂ))) (Ioi (0 : ℝ)) :=
      fun _ (hu : 0 < _) ↦ (ContinuousAt.cpow
        (by fun_prop : Continuous fun t : ℝ ↦ 1 + (s : ℂ) * I * (t : ℂ) / (2 * z₀)).continuousAt
        continuousAt_const (one_add_sign_I_mul_div_mem_slitPlane s hs hz₀_re hu)).continuousWithinAt
    exact ((((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn).mul
      hc1).mul ((continuousOn_const.mul hc2).mul (by fun_prop : Continuous fun t : ℝ ↦
        -((s : ℂ) * I * (t : ℂ) / (2 * z₀ ^ 2))).continuousOn)).aestronglyMeasurable
      measurableSet_Ioi
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hε)
    hF_meas (integrableOn_watsonAmpOne_integrand hs hz₀_re) hF'_meas hbound
    ((integrableOn_exp_neg_mul_rpow_quad (s := 3 / 2) (by norm_num)).const_mul B) hdiff).2
  exact (hd.const_mul (Gamma (3 / 2 : ℂ))⁻¹).differentiableAt.differentiableWithinAt

private lemma besselJ_one_eq_watson_rightHalfPlane {z : ℂ} (hz : 0 < z.re) :
    besselJ 1 z = ((2 / ((π : ℂ) * z)) ^ (2⁻¹ : ℂ) / 2) *
      (exp (I * (z - 3 * (π : ℂ) / 4)) * watsonAmpOne 1 z +
       exp (-I * (z - 3 * (π : ℂ) / 4)) * watsonAmpOne (-1) z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let rhs : ℂ → ℂ := fun w ↦ ((2 / ((π : ℂ) * w)) ^ (2⁻¹ : ℂ) / 2) *
      (exp (I * (w - 3 * (π : ℂ) / 4)) * watsonAmpOne 1 w +
       exp (-I * (w - 3 * (π : ℂ) / 4)) * watsonAmpOne (-1) w)
  have hrhs_diff : DifferentiableOn ℂ rhs U := by
    have hpre : DifferentiableOn ℂ (fun w : ℂ ↦ (2 / ((π : ℂ) * w)) ^ (2⁻¹ : ℂ)) U := by
      intro w hw
      have hw_re : 0 < w.re := hw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
      have hre_pos : 0 < (2 / ((π : ℂ) * w)).re := by
        rw [div_eq_mul_inv, mul_inv, inv_def w,
          show (2 : ℂ) * ((π : ℂ)⁻¹ * (conj w * ((normSq w)⁻¹ : ℝ))) =
            (((2 : ℝ) / (π * normSq w) : ℝ) : ℂ) * conj w by push_cast; ring,
          re_ofReal_mul, conj_re]
        exact mul_pos (div_pos two_pos (mul_pos Real.pi_pos (normSq_pos.mpr hw0))) hw_re
      have hdiv' : HasDerivAt (fun t : ℂ ↦ 2 / ((π : ℂ) * t))
          ((2 / (π : ℂ)) * (-(w ^ 2)⁻¹)) w :=
        ((hasDerivAt_inv hw0).const_mul (2 / (π : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by ring)
      exact (hdiv'.cpow_const (mem_slitPlane_iff.mpr (Or.inl hre_pos))).differentiableAt
        |>.differentiableWithinAt
    refine (hpre.div_const 2).mul
      (((DifferentiableOn.cexp ((differentiableOn_const _).mul
        (differentiableOn_id.sub (differentiableOn_const _)))).mul
        (differentiableOn_watsonAmpOne one_ne_zero)).add
      ((DifferentiableOn.cexp ((differentiableOn_const _).mul
        (differentiableOn_id.sub (differentiableOn_const _)))).mul
        (differentiableOn_watsonAmpOne (by norm_num))))
  have heq_pos : ∀ x : ℝ, 0 < x → besselJ 1 (x : ℂ) = rhs (x : ℂ) := fun x hx ↦ by
    have h1 := Real.ofReal_besselJ_eq_hankelAmplitude_add_conj (ν := 1) (by norm_num) hx
    rw [show (Real.besselJ 1 x : ℂ) = besselJ 1 (x : ℂ) by
      simpa using Real.ofReal_besselJ_intCast 1 x] at h1
    rw [h1]; dsimp only [rhs]
    have hphase : (Real.hankelPhase 1 x : ℂ) = (x : ℂ) - 3 * (π : ℂ) / 4 := by
      rw [Real.hankelPhase_def]; push_cast; ring
    have hpre : ((Real.sqrt (2 / (π * x)) / 2 : ℝ) : ℂ) =
        (2 / ((π : ℂ) * (x : ℂ))) ^ (2⁻¹ : ℂ) / 2 := by
      rw [ofReal_div, ofReal_ofNat, Real.sqrt_eq_rpow,
        ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 / (π * x))]; push_cast; norm_num
    have hA1 : hankelAmplitude 1 x = watsonAmpOne 1 (x : ℂ) := by
      rw [hankelAmplitude_def, watsonAmpOne, show ((1 : ℝ) : ℂ) + 1 / 2 = (3 / 2 : ℂ) by norm_num,
        show ((1 : ℝ) : ℂ) - 1 / 2 = (2⁻¹ : ℂ) by norm_num]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
    have hA2 : conj (hankelAmplitude 1 x) = watsonAmpOne (-1) (x : ℂ) := by
      rw [hankelAmplitude_def, watsonAmpOne, map_mul, map_inv₀,
        show ((1 : ℝ) : ℂ) + 1 / 2 = (3 / 2 : ℂ) by norm_num,
        show ((1 : ℝ) : ℂ) - 1 / 2 = (2⁻¹ : ℂ) by norm_num,
        show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Gamma_ofReal, conj_ofReal,
        ← integral_conj]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [map_mul, map_mul, conj_ofReal, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
        ← ofReal_cpow hu.le, conj_ofReal]
      congr 1
      have harg : arg (1 + I * (u : ℂ) / (2 * (x : ℂ))) ≠ π := by
        have hre : 0 < (1 + I * (u : ℂ) / (2 * (x : ℂ))).re := by
          rw [show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + ((u / (2 * x) : ℝ) : ℂ) * I by
            push_cast; ring, add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; norm_num
        exact (arg_lt_pi_div_two_iff.mpr (Or.inl hre)).trans (by linarith [Real.pi_pos]) |>.ne
      rw [← conj_ofReal (2⁻¹ : ℝ), ← conj_cpow _ _ harg]
      exact congrArg₂ (· ^ ·) (by simp [map_div₀, map_mul, map_ofNat, conj_ofReal])
        (conj_ofReal _).symm
    rw [hphase, hpre, hA2, hA1]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), besselJ 1 w = rhs w := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    refine ⟨((1 + δ / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, heq_pos (1 + δ / 2) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ((1 + δ / 2 : ℝ) : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith
    · intro heq; have := congrArg Complex.re heq; simp only [ofReal_re, one_re] at this; linarith
  have hlhs_an : AnalyticOnNhd ℂ (besselJ 1) U := fun w _ ↦ by
    simpa using analyticAt_besselJ_int 1 w
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq
    (hrhs_diff.analyticOnNhd (isOpen_lt continuous_const continuous_re))
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) hfreq hz

private lemma norm_exp_I_phase_add_exp_neg_I_phase_ge {N : ℕ} {z : ℂ}
    (hsq : max |z.re| |z.im| = ((N : ℝ) + 3 / 4) * π) (hre : 0 ≤ z.re) :
    Real.exp |z.im| / 2 ≤
      ‖exp (I * (z - 3 * (π : ℂ) / 4)) + exp (-I * (z - 3 * (π : ℂ) / 4))‖ := by
  have hcos_eq : exp (I * (z - 3 * (π : ℂ) / 4)) + exp (-I * (z - 3 * (π : ℂ) / 4)) =
      2 * Complex.cos (z - 3 * (π : ℂ) / 4) := by rw [Complex.cos]; ring_nf
  rw [hcos_eq, norm_mul, Complex.norm_ofNat]
  set w : ℂ := z - 3 * (π : ℂ) / 4
  have hw_re : w.re = z.re - 3 * π / 4 := by simp [w]
  have hw_im : w.im = z.im := by simp [w]
  have hnormSq : ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
    rw [← normSq_eq_norm_sq, show w = (w.re : ℂ) + (w.im : ℂ) * I from (re_add_im w).symm,
      Complex.cos_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh,
      ← ofReal_mul, ← ofReal_mul, sub_eq_add_neg, ← neg_mul, ← ofReal_neg, normSq_add_mul_I]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    linear_combination Real.cos w.re ^ 2 * Real.cosh_sq_sub_sinh_sq w.im +
      Real.sinh w.im ^ 2 * Real.sin_sq_add_cos_sq w.re
  have hsinh_abs : Real.sinh w.im ^ 2 = Real.sinh |z.im| ^ 2 := by
    rw [hw_im]; rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinh_neg, neg_sq]
  rcases max_choice |z.re| |z.im| with hmax | hmax
  · have hz_re : z.re = ((N : ℝ) + 3 / 4) * π := by
      have := hmax.symm.trans hsq; rwa [abs_of_nonneg hre] at this
    have hcos_sq : Real.cos w.re ^ 2 = 1 := by
      rw [hw_re, hz_re, show ((N : ℝ) + 3 / 4) * π - 3 * π / 4 = (N : ℝ) * π by ring,
        Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hcosh_eq : ‖Complex.cos w‖ = Real.cosh |z.im| := by
      have hsq' : ‖Complex.cos w‖ ^ 2 = Real.cosh |z.im| ^ 2 := by
        rw [hnormSq, hcos_sq, hsinh_abs]; linarith [Real.cosh_sq_sub_sinh_sq |z.im|]
      nlinarith [norm_nonneg (Complex.cos w), Real.cosh_pos |z.im|]
    rw [hcosh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-|z.im|), Real.exp_pos |z.im|]
  · have hz_im : |z.im| = ((N : ℝ) + 3 / 4) * π := hmax.symm.trans hsq
    have hy : 1 ≤ |z.im| := by
      rw [hz_im]; nlinarith [Real.two_le_pi, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hexp_neg : Real.exp (-|z.im|) ≤ Real.exp |z.im| / 2 := by
      rw [le_div_iff₀ zero_lt_two]
      have hmul : Real.exp (2 * |z.im|) * Real.exp (-|z.im|) = Real.exp |z.im| := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-|z.im|) * 2 = 2 * Real.exp (-|z.im|) := mul_comm _ _
        _ ≤ Real.exp (2 * |z.im|) * Real.exp (-|z.im|) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * |z.im|)])
              (Real.exp_pos _).le
        _ = Real.exp |z.im| := hmul
    have hsinh_ge : Real.exp |z.im| / 4 ≤ Real.sinh |z.im| := by rw [Real.sinh_eq]; linarith
    have hsq' : Real.sinh |z.im| ^ 2 ≤ ‖Complex.cos w‖ ^ 2 := by
      rw [hnormSq, hsinh_abs]; linarith [sq_nonneg (Real.cos w.re)]
    nlinarith [norm_nonneg (Complex.cos w), (by positivity : 0 ≤ Real.exp |z.im| / 4), hsinh_ge]

/-- Uniform exponential lower bound for `‖besselJ 1 z‖` along the expanding square contour
`max |z.re| |z.im| = ((N : ℝ) + 3 / 4) * π` (`N ≥ 2`):
`Real.exp |z.im| / (8 * Real.sqrt (π * ‖z‖)) ≤ ‖besselJ 1 z‖`. -/
theorem besselJ_one_lower_bound_on_square {N : ℕ} (hN : 2 ≤ N) {z : ℂ}
    (hsq : max |z.re| |z.im| = ((N : ℝ) + 3 / 4) * π) :
    Real.exp |z.im| / (8 * Real.sqrt (π * ‖z‖)) ≤ ‖besselJ 1 z‖ := by
  suffices hpos_re : ∀ w : ℂ, max |w.re| |w.im| = ((N : ℝ) + 3 / 4) * π → 0 < w.re →
      Real.exp |w.im| / (8 * Real.sqrt (π * ‖w‖)) ≤ ‖besselJ 1 w‖ by
    rcases lt_trichotomy 0 z.re with hlt | heq | hgt
    · exact hpos_re z hsq hlt
    · have hz_im : |z.im| = ((N : ℝ) + 3 / 4) * π := by simpa [← heq] using hsq
      have hR_pos : 0 < ((N : ℝ) + 3 / 4) * π := by positivity
      let seq : ℕ → ℂ := fun k ↦ z + (((1 / ((k : ℝ) + 1) : ℝ) : ℂ))
      have hseq_tend : Tendsto seq atTop (𝓝 z) := by
        simpa [seq] using tendsto_const_nhds.add
          ((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      have hseq_bound : ∀ᶠ k : ℕ in atTop,
          Real.exp |(seq k).im| / (8 * Real.sqrt (π * ‖seq k‖)) ≤ ‖besselJ 1 (seq k)‖ := by
        filter_upwards [eventually_ge_atTop 1] with k _
        have hre_k : (seq k).re = 1 / ((k : ℝ) + 1) := by
          dsimp only [seq]; rw [add_re, ofReal_re, ← heq, zero_add]
        have him_k : (seq k).im = z.im := by dsimp only [seq]; rw [add_im, ofReal_im, add_zero]
        refine hpos_re (seq k) ?_ (by rw [hre_k]; positivity)
        have hle_k : |(seq k).re| ≤ |(seq k).im| := by
          rw [hre_k, him_k, hz_im, abs_of_pos (by positivity)]
          have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          nlinarith [Real.two_le_pi, (by exact_mod_cast hN : (2 : ℝ) ≤ N)]
        rw [max_eq_right hle_k, him_k, hz_im]
      have hL : Tendsto (fun k : ℕ ↦ Real.exp |(seq k).im| / (8 * Real.sqrt (π * ‖seq k‖)))
          atTop (𝓝 (Real.exp |z.im| / (8 * Real.sqrt (π * ‖z‖)))) := by
        have hcont_at :
            ContinuousAt (fun w : ℂ ↦ Real.exp |w.im| / (8 * Real.sqrt (π * ‖w‖))) z := by
          have hz0 : ‖z‖ ≠ 0 := fun h0 ↦ by rw [norm_eq_zero] at h0; simp [h0] at hz_im; linarith
          refine ((Real.continuous_exp.comp (continuous_abs.comp continuous_im)).continuousAt).div
            ((continuous_const.mul (Real.continuous_sqrt.comp
              (continuous_const.mul continuous_norm))).continuousAt) ?_
          have : 0 < Real.sqrt (π * ‖z‖) :=
            Real.sqrt_pos.mpr (mul_pos Real.pi_pos (lt_of_le_of_ne (norm_nonneg z) hz0.symm))
          positivity
        exact hcont_at.tendsto.comp hseq_tend
      have hR : Tendsto (fun k : ℕ ↦ ‖besselJ 1 (seq k)‖) atTop (𝓝 ‖besselJ 1 z‖) :=
        ((continuous_norm.comp (continuous_iff_continuousAt.mpr fun w ↦ by
          simpa using (analyticAt_besselJ_int 1 w).continuousAt)).tendsto z).comp hseq_tend
      exact le_of_tendsto_of_tendsto hL hR hseq_bound
    · have hneg := hpos_re (-z) (by simpa using hsq) (by simp [hgt])
      have hodd : ‖besselJ 1 (-z)‖ = ‖besselJ 1 z‖ := by
        have := besselJ_int_neg 1 z; simp only [Int.cast_one, zpow_one, neg_one_mul] at this
        rw [this, norm_neg]
      simpa [hodd] using hneg
  intro w hw_sq hw_re
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  have hnorm_ge : 6 ≤ ‖w‖ := by
    have h1 : ((N : ℝ) + 3 / 4) * π ≤ ‖w‖ :=
      hw_sq ▸ max_le (abs_re_le_norm w) (abs_im_le_norm w)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_gt_three]
  rw [besselJ_one_eq_watson_rightHalfPlane hw_re, norm_mul, norm_div, Complex.norm_ofNat]
  have hpre : ‖(2 / ((π : ℂ) * w)) ^ (2⁻¹ : ℂ)‖ = Real.sqrt (2 / (π * ‖w‖)) := by
    have hne : 2 / ((π : ℂ) * w) ≠ 0 :=
      div_ne_zero two_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hw0)
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, norm_cpow_of_ne_zero hne]
    simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one, norm_div,
      Complex.norm_ofNat, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hpre]
  set E1 : ℂ := exp (I * (w - 3 * (π : ℂ) / 4))
  set E2 : ℂ := exp (-I * (w - 3 * (π : ℂ) / 4))
  have hE1_le : ‖E1‖ ≤ Real.exp |w.im| := by
    dsimp only [E1]; rw [norm_exp, show (I * (w - 3 * (π : ℂ) / 4)).re = -w.im by simp]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hE2_le : ‖E2‖ ≤ Real.exp |w.im| := by
    dsimp only [E2]; rw [norm_exp, show (-I * (w - 3 * (π : ℂ) / 4)).re = w.im by simp]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  have hA1 : ‖watsonAmpOne 1 w - 1‖ ≤ 1 / 8 := by
    have h := norm_watsonAmpOne_sub_one_le one_ne_zero hw_re
    rw [abs_one, mul_one] at h; exact h.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hA2 : ‖watsonAmpOne (-1) w - 1‖ ≤ 1 / 8 := by
    have h := norm_watsonAmpOne_sub_one_le (s := -1) (by norm_num) hw_re
    rw [abs_neg, abs_one, mul_one] at h
    exact h.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have herr : ‖E1 * (watsonAmpOne 1 w - 1) + E2 * (watsonAmpOne (-1) w - 1)‖ ≤
      Real.exp |w.im| / 4 := by
    calc ‖E1 * (watsonAmpOne 1 w - 1) + E2 * (watsonAmpOne (-1) w - 1)‖
        ≤ ‖E1 * (watsonAmpOne 1 w - 1)‖ + ‖E2 * (watsonAmpOne (-1) w - 1)‖ := norm_add_le _ _
      _ = ‖E1‖ * ‖watsonAmpOne 1 w - 1‖ + ‖E2‖ * ‖watsonAmpOne (-1) w - 1‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Real.exp |w.im| * (1 / 8) + Real.exp |w.im| * (1 / 8) := by gcongr
      _ = Real.exp |w.im| / 4 := by ring
  have hsum_ge :
      Real.exp |w.im| / 4 ≤ ‖E1 * watsonAmpOne 1 w + E2 * watsonAmpOne (-1) w‖ := by
    have hrew : E1 * watsonAmpOne 1 w + E2 * watsonAmpOne (-1) w =
        (E1 + E2) + (E1 * (watsonAmpOne 1 w - 1) + E2 * (watsonAmpOne (-1) w - 1)) := by ring
    rw [hrew]
    have htri := norm_sub_norm_le (E1 + E2)
      (-(E1 * (watsonAmpOne 1 w - 1) + E2 * (watsonAmpOne (-1) w - 1)))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith [norm_exp_I_phase_add_exp_neg_I_phase_ge hw_sq hw_re.le]
  have hsqrt_ge : 1 / Real.sqrt (π * ‖w‖) ≤ Real.sqrt (2 / (π * ‖w‖)) := by
    rw [Real.sqrt_div zero_le_two]
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr one_le_two) (Real.sqrt_nonneg _)
  calc Real.exp |w.im| / (8 * Real.sqrt (π * ‖w‖))
      = (1 / Real.sqrt (π * ‖w‖)) / 2 * (Real.exp |w.im| / 4) := by ring
    _ ≤ Real.sqrt (2 / (π * ‖w‖)) / 2 * ‖E1 * watsonAmpOne 1 w + E2 * watsonAmpOne (-1) w‖ := by
        gcongr

end Complex

end
