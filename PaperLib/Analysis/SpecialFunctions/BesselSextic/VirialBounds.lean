module

public import PaperLib.Analysis.SpecialFunctions.BesselSextic.Integrals

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Virial Oscillatory Tightening of the Diagonal Sextic Bessel Integral

This module establishes the tightened `O(n^{-2/3})` upper bound for the diagonal sextic radial
Bessel integral `Real.besselSexticDiag n n n` under standard Lean axioms, combining sub-turning
Riccati power integration, Poisson transition-layer bounds near `r = n`, and a sextic polynomial
Virial identity on the Liouville–Green WKB system:

1. **Sub-turning power integral bound** (`Real.integral_Ioc_besselJ_pow_exp_le`):
   explicit `O(n^{(1 - p) / 3})` bound on `∫_{0 < r ≤ n} J_n(r)^p dr` for `8 ≤ n` and `p ≠ 0`.
2. **Virial oscillatory tightening of `I(n, n, n)`**
   (`Real.besselSexticDiag_self_le_tight`, `Real.besselSexticDiag_self_le`):
   `I(n, n, n) ≤ (29 / 100) * n ^ (-2 / 3)` for `20 ≤ n`, capturing the `5 / 16` oscillatory
   cancellation factor `∫_0^{2π} cos^6 θ dθ / (2π) = 5 / 16` via an explicit sextic Virial
   antiderivative on the Liouville–Green phase variables.

## Main declarations

* `Real.integral_Ioc_besselJ_pow_exp_le`: sub-turning `L^p` integral bound on `(0, n]`.
* `Real.besselSexticDiag_self_le_tight`, `Real.besselSexticDiag_self_le`: Virial-tightened
  `O(n^{-2/3})` upper bound on `Real.besselSexticDiag n n n`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Sub-turning Riccati power integral bounds -/

private lemma integral_Ioc_exp_sub_turning_le {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    ∫ r in Ioc (0 : ℝ) (n : ℝ), exp (-(κ / √(n : ℝ)) * ((n : ℝ) - r) ^ ((3 : ℝ) / 2)) ≤
      (1 / 4 + exp (-(κ / 8)) / (3 * κ / 4)) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set s : ℝ := (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)
  have hs_pos : 0 < s := by
    have := rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) / 3 ≤ 1)
    rw [rpow_one] at this; dsimp only [s]; linarith
  have hsn : s < (n : ℝ) := by
    have h4 : 0 < (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    dsimp only [s]; linarith
  let f : ℝ → ℝ := fun r ↦ exp (-(κ / √(n : ℝ)) * ((n : ℝ) - r) ^ ((3 : ℝ) / 2))
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_const.mul
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)))
  have hright : ∫ r in s..(n : ℝ), f r ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hsn.le
      (hf_cont.intervalIntegrable s (n : ℝ)) (continuous_const.intervalIntegrable s (n : ℝ))
      fun r hr ↦ exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hκ.le (sqrt_nonneg _))) (rpow_nonneg (sub_nonneg.mpr hr.2) _))
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
    exact hm.trans_eq (by dsimp only [s]; ring)
  set A : ℝ := κ / √(n : ℝ); have hA_pos : 0 < A := div_pos hκ (sqrt_pos.mpr hn_pos)
  let H : ℝ → ℝ := fun r ↦ (2 / (3 * A * √((n : ℝ) - r))) * f r
  let h : ℝ → ℝ := fun r ↦ f r * (1 + 1 / (3 * A * ((n : ℝ) - r) ^ ((3 : ℝ) / 2)))
  have hH_d : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt H (h r) r := fun r hr ↦ by
    rw [uIcc_of_le hs_pos.le] at hr; have hnr : 0 < (n : ℝ) - r := by linarith [hr.2]
    have hrt : 0 < √((n : ℝ) - r) := sqrt_pos.mpr hnr
    have hsub : HasDerivAt (fun y : ℝ ↦ (n : ℝ) - y) (-1) r := by
      simpa using (hasDerivAt_id' r).const_sub (n : ℝ)
    have hd_den : HasDerivAt (fun y : ℝ ↦ 3 * A * √((n : ℝ) - y))
        (-(3 * A / (2 * √((n : ℝ) - r)))) r :=
      (((hasDerivAt_sqrt hnr.ne').comp r hsub).const_mul (3 * A)).congr_deriv
        (by field_simp [hrt.ne'])
    have hd_inv : HasDerivAt (fun y : ℝ ↦ 2 / (3 * A * √((n : ℝ) - y)))
        (1 / (3 * A * ((n : ℝ) - r) * √((n : ℝ) - r))) r :=
      ((hasDerivAt_const r (2 : ℝ)).fun_div hd_den (by positivity)).congr_deriv
        (by field_simp [hA_pos.ne', hrt.ne', hnr.ne']; rw [sq_sqrt hnr.le]; ring)
    have hp : HasDerivAt (fun y : ℝ ↦ -(A * ((n : ℝ) - y) ^ ((3 : ℝ) / 2)))
        ((3 / 2 : ℝ) * A * √((n : ℝ) - r)) r :=
      ((((hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hnr.ne')).comp r hsub).const_mul A).neg
        ).congr_deriv (by rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by ring, ← sqrt_eq_rpow]; ring)
    have hd_f : HasDerivAt f ((3 / 2 : ℝ) * A * √((n : ℝ) - r) * f r) r :=
      (hp.exp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp [f]; rw [neg_mul])
        ).congr_deriv (by dsimp [f]; rw [neg_mul]; ring)
    refine (hd_inv.fun_mul hd_f).congr_deriv ?_
    have hp32 : ((n : ℝ) - r) ^ ((3 : ℝ) / 2) = ((n : ℝ) - r) * √((n : ℝ) - r) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, rpow_add hnr, rpow_one, sqrt_eq_rpow]
    dsimp only [h]; rw [hp32]; field_simp [hA_pos.ne', hnr.ne', hrt.ne']; ring
  have hh_cont : ContinuousOn h (Icc 0 s) := hf_cont.continuousOn.mul
    (continuousOn_const.add (ContinuousOn.div continuousOn_const (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num)))
      fun r hr ↦ (mul_pos (mul_pos (by norm_num) hA_pos)
        (rpow_pos_of_pos (by linarith [hr.2]) _)).ne'))
  have hleft : ∫ r in (0 : ℝ)..s, f r ≤
      (exp (-(κ / 8)) / (3 * κ / 4)) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hmono : ∫ r in (0 : ℝ)..s, f r ≤ ∫ r in (0 : ℝ)..s, h r :=
      intervalIntegral.integral_mono_on hs_pos.le (hf_cont.intervalIntegrable 0 s)
        (hh_cont.intervalIntegrable_of_Icc hs_pos.le) fun r hr ↦ by
          have hnr : 0 < (n : ℝ) - r := by linarith [hr.2]
          have hf_nn : 0 ≤ f r := (exp_pos _).le
          have : 0 ≤ f r * (1 / (3 * A * ((n : ℝ) - r) ^ ((3 : ℝ) / 2))) := by positivity
          dsimp only [h]; linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_d
      (hh_cont.intervalIntegrable_of_Icc hs_pos.le)
    have hH0 : 0 ≤ H 0 := by dsimp only [H, f]; positivity
    have hns : (n : ℝ) - s = (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by dsimp only [s]; ring
    have hrt_ns : √((n : ℝ) - s) = (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [hns, sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)],
        sqrt_eq_rpow, ← rpow_mul hn_pos.le]; norm_num
    have hp32_ns : ((n : ℝ) - s) ^ ((3 : ℝ) / 2) = (1 / 8 : ℝ) * √(n : ℝ) := by
      rw [hns, mul_rpow (by norm_num) (rpow_nonneg hn_pos.le _),
        show (1 / 4 : ℝ) ^ ((3 : ℝ) / 2) = 1 / 8 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← rpow_natCast,
            ← rpow_mul (by norm_num)]; norm_num,
        ← rpow_mul hn_pos.le, show (1 : ℝ) / 3 * (3 / 2) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    have hfs : f s = exp (-(κ / 8)) := by
      dsimp only [f]; rw [hp32_ns]; congr 1; field_simp [(sqrt_pos.mpr hn_pos).ne']
    have hpow_eq : √(n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [sqrt_eq_rpow, ← rpow_sub hn_pos]; norm_num
    have hHs : H s = (exp (-(κ / 8)) / (3 * κ / 4)) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp only [H, A]; rw [hrt_ns, hfs, ← hpow_eq]
      field_simp [hκ.ne', (sqrt_pos.mpr hn_pos).ne', (rpow_pos_of_pos hn_pos _).ne']; ring
    linarith
  rw [← intervalIntegral.integral_of_le hn_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 s) (hf_cont.intervalIntegrable s (n : ℝ))]
  linarith

/-- Explicit sub-turning power integral bound: for `8 ≤ n`, `p ≠ 0`, and `κ = (2 / 3) * p`,
`∫_{0 < r ≤ n} J_n(r)^p dr ≤ (60 / 100)^p * (1 / 4 + exp (-κ / 8) / (3 * κ / 4)) * n^((1-p)/3)`. -/
theorem integral_Ioc_besselJ_pow_exp_le {n : ℕ} (hn : 8 ≤ n) (p : ℕ) {κ : ℝ}
    (hκ : κ = 2 / 3 * (p : ℝ)) (hp0 : p ≠ 0) :
    ∫ r in Ioc (0 : ℝ) (n : ℝ), besselJ (n : ℝ) r ^ p ≤
      (60 / 100 : ℝ) ^ p * (1 / 4 + exp (-(κ / 8)) / (3 * κ / 4)) *
        (n : ℝ) ^ ((1 - (p : ℝ)) / 3) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hκ_pos : 0 < κ := by rw [hκ]; positivity
  let f_exp : ℝ → ℝ := fun r ↦ exp (-(κ / √(n : ℝ)) * ((n : ℝ) - r) ^ ((3 : ℝ) / 2))
  have hf_int : IntegrableOn f_exp (Ioc 0 (n : ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.sub continuous_id
      ).rpow_const fun _ ↦ Or.inr (by norm_num)))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hpt : ∀ r ∈ Ioc (0 : ℝ) (n : ℝ),
      besselJ (n : ℝ) r ^ p ≤ ((60 / 100 : ℝ) ^ p * (n : ℝ) ^ (-(p : ℝ) / 3)) * f_exp r := by
    intro r hr
    obtain ⟨hpos, hdec⟩ := besselJ_natCast_le_exp_sub_turning hn1 hr.1 hr.2
    have hle := pow_le_pow_left₀ hpos.le (hdec.trans (mul_le_mul_of_nonneg_right
      (besselJ_natCast_self_le_sixty_div_hundred hn) (exp_pos _).le)) p
    have hpn : ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ p = (n : ℝ) ^ (-(p : ℝ) / 3) := by
      rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; congr 1; ring
    have he : (exp (-(2 / (3 * √(n : ℝ))) * ((n : ℝ) - r) ^ ((3 : ℝ) / 2))) ^ p = f_exp r := by
      rw [← exp_natCast_mul]; dsimp only [f_exp]; congr 1; rw [hκ]
      field_simp [(sqrt_pos.mpr hn_pos).ne']
    exact hle.trans_eq (by rw [mul_pow, mul_pow, hpn, he])
  have hg_int : IntegrableOn (fun r ↦ besselJ (n : ℝ) r ^ p) (Ioc 0 (n : ℝ)) :=
    ((continuous_besselJ_natCast n).pow p).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on hg_int (hf_int.const_mul _) measurableSet_Ioc hpt
  rw [integral_const_mul] at hmono
  have hcomb : (n : ℝ) ^ (-(p : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) =
      (n : ℝ) ^ ((1 - (p : ℝ)) / 3) := by rw [← rpow_add hn_pos]; congr 1; ring
  calc ∫ r in Ioc (0 : ℝ) (n : ℝ), besselJ (n : ℝ) r ^ p
      ≤ ((60 / 100 : ℝ) ^ p * (n : ℝ) ^ (-(p : ℝ) / 3)) *
          ((1 / 4 + exp (-(κ / 8)) / (3 * κ / 4)) * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
        hmono.trans (mul_le_mul_of_nonneg_left (integral_Ioc_exp_sub_turning_le hn1 hκ_pos)
          (by positivity))
    _ = (60 / 100 : ℝ) ^ p * (1 / 4 + exp (-(κ / 8)) / (3 * κ / 4)) *
          (n : ℝ) ^ ((1 - (p : ℝ)) / 3) := by rw [← hcomb]; ring

/-! ### Polynomial Virial algebra and oscillatory tightening of `besselSexticDiag n n n` -/

private def virialW (v w P : ℝ) : ℝ :=
  11 * v ^ 5 * w / P + (40 / 3 : ℝ) * v ^ 3 * w ^ 3 / P ^ 2 + 5 * v * w ^ 5 / P ^ 3

private def virialWt (v w P : ℝ) : ℝ :=
  11 * v ^ 5 * w / P + (80 / 3 : ℝ) * v ^ 3 * w ^ 3 / P ^ 2 + 15 * v * w ^ 5 / P ^ 3

private lemma abs_pow_five_mul_le (x y : ℝ) :
    |x ^ 5 * y| ≤ (13 / 50 : ℝ) * (x ^ 2 + y ^ 2) ^ 3 := by
  have hsq : |x ^ 5 * y| ^ 2 ≤ ((13 / 50 : ℝ) * (x ^ 2 + y ^ 2) ^ 3) ^ 2 := by
    rw [sq_abs]
    set u : ℝ := x ^ 2; set v : ℝ := y ^ 2
    have hu : 0 ≤ u := sq_nonneg x; have hv : 0 ≤ v := sq_nonneg y
    have hsos : 0 ≤ (u - 5 * v) ^ 2 * ((3125 / 46656 : ℝ) * u ^ 4 + (209 / 2916 : ℝ) * u ^ 3 * v +
        (365 / 7776 : ℝ) * u ^ 2 * v ^ 2 + (25 / 1458 : ℝ) * u * v ^ 3 +
        (125 / 46656 : ℝ) * v ^ 4) := by positivity
    have hid : (3125 / 46656 : ℝ) * (u + v) ^ 6 - u ^ 5 * v =
        (u - 5 * v) ^ 2 * ((3125 / 46656 : ℝ) * u ^ 4 + (209 / 2916 : ℝ) * u ^ 3 * v +
          (365 / 7776 : ℝ) * u ^ 2 * v ^ 2 + (25 / 1458 : ℝ) * u * v ^ 3 +
          (125 / 46656 : ℝ) * v ^ 4) := by ring
    have h6 : 0 ≤ (u + v) ^ 6 := by positivity
    have hxy : (x ^ 5 * y) ^ 2 = u ^ 5 * v := by dsimp only [u, v]; ring
    have hrhs : ((13 / 50 : ℝ) * (u + v) ^ 3) ^ 2 = (169 / 2500 : ℝ) * (u + v) ^ 6 := by ring
    dsimp only [u, v] at hid hrhs hsos h6 ⊢
    linarith
  have hrt := sqrt_le_sqrt hsq
  rwa [sqrt_sq (abs_nonneg _), sqrt_sq (by positivity)] at hrt

private lemma abs_cube_mul_cube_le (x y : ℝ) :
    |x ^ 3 * y ^ 3| ≤ (1 / 8 : ℝ) * (x ^ 2 + y ^ 2) ^ 3 := by
  have hxy : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    have := sq_nonneg (|x| - |y|); rw [abs_mul]; nlinarith [sq_abs x, sq_abs y]
  calc |x ^ 3 * y ^ 3| = |x * y| ^ 3 := by rw [← mul_pow, abs_pow]
    _ ≤ ((x ^ 2 + y ^ 2) / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hxy 3
    _ = (1 / 8 : ℝ) * (x ^ 2 + y ^ 2) ^ 3 := by ring

private lemma virial_poly_bounds {v w P : ℝ} (hP : 1 ≤ P)
    (hE : v ^ 2 + w ^ 2 / P ≤ 2 / π) :
    |virialW v w P| ≤ (59 / 10 : ℝ) * (8 / π ^ 3) ∧
      |virialWt v w P| ≤ (101 / 10 : ℝ) * (8 / π ^ 3) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hrt1 : 1 ≤ √P := by rw [← sqrt_one]; exact sqrt_le_sqrt hP
  have hrt0 : 0 < √P := zero_lt_one.trans_le hrt1
  set y : ℝ := w / √P
  have hy2 : y ^ 2 = w ^ 2 / P := by dsimp [y]; rw [div_pow, sq_sqrt hP0.le]
  have hE3 : (v ^ 2 + y ^ 2) ^ 3 ≤ 8 / π ^ 3 := by
    rw [hy2]; exact (pow_le_pow_left₀ (by positivity) hE 3).trans_eq (by ring)
  set A : ℝ := v ^ 5 * w / P
  set B : ℝ := v ^ 3 * w ^ 3 / P ^ 2
  set C : ℝ := v * w ^ 5 / P ^ 3
  have hm1 : |A| ≤ (13 / 50 : ℝ) * (8 / π ^ 3) := by
    have heq : A = (v ^ 5 * y) / √P := by
      dsimp [A, y]; field_simp [hrt0.ne', hP0.ne']; rw [sq_sqrt hP0.le]
    rw [heq, abs_div, abs_of_pos hrt0]
    exact (div_le_self (abs_nonneg _) hrt1).trans
      ((abs_pow_five_mul_le v y).trans (mul_le_mul_of_nonneg_left hE3 (by norm_num)))
  have hm2 : |B| ≤ (1 / 8 : ℝ) * (8 / π ^ 3) := by
    have heq : B = (v ^ 3 * y ^ 3) / √P := by
      dsimp [B, y]; field_simp [hrt0.ne', hP0.ne']; rw [show (√P) ^ 4 = (√P ^ 2) ^ 2 by ring,
        sq_sqrt hP0.le]
    rw [heq, abs_div, abs_of_pos hrt0]
    exact (div_le_self (abs_nonneg _) hrt1).trans
      ((abs_cube_mul_cube_le v y).trans (mul_le_mul_of_nonneg_left hE3 (by norm_num)))
  have hm3 : |C| ≤ (13 / 50 : ℝ) * (8 / π ^ 3) := by
    have heq : C = (y ^ 5 * v) / √P := by
      dsimp [C, y]; field_simp [hrt0.ne', hP0.ne']; rw [show (√P) ^ 6 = (√P ^ 2) ^ 3 by ring,
        sq_sqrt hP0.le]
    rw [heq, abs_div, abs_of_pos hrt0]
    exact (div_le_self (abs_nonneg _) hrt1).trans
      ((abs_pow_five_mul_le y v).trans
        (by rw [add_comm (y ^ 2)]; exact mul_le_mul_of_nonneg_left hE3 (by norm_num)))
  have h1 : |virialW v w P| ≤ (59 / 10 : ℝ) * (8 / π ^ 3) := by
    have heq : virialW v w P = 11 * A + (40 / 3 : ℝ) * B + 5 * C := by
      dsimp [virialW, A, B, C]; ring
    rw [heq]
    calc |11 * A + (40 / 3 : ℝ) * B + 5 * C|
        ≤ |11 * A + (40 / 3 : ℝ) * B| + |5 * C| := abs_add_le _ _
      _ ≤ |11 * A| + |(40 / 3 : ℝ) * B| + |5 * C| := add_le_add (abs_add_le _ _) le_rfl
      _ = 11 * |A| + (40 / 3 : ℝ) * |B| + 5 * |C| := by
          rw [abs_mul, abs_mul, abs_mul]; norm_num
      _ ≤ (59 / 10 : ℝ) * (8 / π ^ 3) := by linarith [show (0 : ℝ) < 8 / π ^ 3 by positivity]
  have h2 : |virialWt v w P| ≤ (101 / 10 : ℝ) * (8 / π ^ 3) := by
    have heq : virialWt v w P = 11 * A + (80 / 3 : ℝ) * B + 15 * C := by
      dsimp [virialWt, A, B, C]; ring
    rw [heq]
    calc |11 * A + (80 / 3 : ℝ) * B + 15 * C|
        ≤ |11 * A + (80 / 3 : ℝ) * B| + |15 * C| := abs_add_le _ _
      _ ≤ |11 * A| + |(80 / 3 : ℝ) * B| + |15 * C| := add_le_add (abs_add_le _ _) le_rfl
      _ = 11 * |A| + (80 / 3 : ℝ) * |B| + 15 * |C| := by
          rw [abs_mul, abs_mul, abs_mul]; norm_num
      _ ≤ (101 / 10 : ℝ) * (8 / π ^ 3) := by linarith [show (0 : ℝ) < 8 / π ^ 3 by positivity]
  exact ⟨h1, h2⟩

private lemma hasDerivAt_virialW {v w P : ℝ → ℝ} {s P' r : ℝ}
    (hv : HasDerivAt v (s * w r) r) (hw : HasDerivAt w (-(s * P r * v r)) r)
    (hP : HasDerivAt P P' r) (hP0 : P r ≠ 0) :
    HasDerivAt (fun y ↦ virialW (v y) (w y) (P y))
      (s * (5 * (v r ^ 2 + w r ^ 2 / P r) ^ 3 - 16 * v r ^ 6) -
        (P' / P r) * virialWt (v r) (w r) (P r)) r := by
  have ht1 := (((hv.pow 5).const_mul 11).fun_mul hw).fun_div hP hP0
  have ht2 := (((hv.pow 3).const_mul (40 / 3 : ℝ)).fun_mul (hw.pow 3)).fun_div
    (hP.pow 2) (pow_ne_zero 2 hP0)
  have ht3 := ((hv.const_mul 5).fun_mul (hw.pow 5)).fun_div
    (hP.pow 3) (pow_ne_zero 3 hP0)
  exact (((ht1.fun_add ht2).fun_add ht3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp only [Pi.pow_apply, virialW, virialWt]; field_simp [hP0]; ring)

private lemma integral_Ioc_r_mul_pow_six_le {n : ℕ} {A B M : ℝ} (hn_pos : 0 < (n : ℝ))
    (hAB : A < B) (hnA : (n : ℝ) ≤ A)
    (hbd : ∀ r ∈ Ioc A B, |besselJ (n : ℝ) r| ≤ M * (n : ℝ) ^ (-(1 : ℝ) / 3)) :
    ∫ r in Ioc A B, besselJ (n : ℝ) r ^ 6 * r ≤
      M ^ 6 * ((B ^ 2 - A ^ 2) / 2) * (n : ℝ) ^ (-2 : ℝ) := by
  let g_lin : ℝ → ℝ := fun r ↦ (M ^ 6 * (n : ℝ) ^ (-2 : ℝ)) * r
  have hg_int : IntegrableOn (fun r ↦ besselJ (n : ℝ) r ^ 6 * r) (Ioc A B) :=
    (((continuous_besselJ_natCast n).pow 6).mul continuous_id).continuousOn.integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hmono : ∫ r in A..B, (besselJ (n : ℝ) r ^ 6 * r) ≤ ∫ r in A..B, g_lin r := by
    rw [intervalIntegral.integral_of_le hAB.le, intervalIntegral.integral_of_le hAB.le]
    refine setIntegral_mono_on hg_int
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) measurableSet_Ioc fun r hr ↦ ?_
    have h6 : besselJ (n : ℝ) r ^ 6 ≤ (M * (n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 6 := by
      rw [show besselJ (n : ℝ) r ^ 6 = (|besselJ (n : ℝ) r| ^ 2) ^ 3 by rw [sq_abs]; ring]
      exact (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _)
        (hbd r hr) 2) 3).trans_eq (by ring)
    have hp6 : ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 6 = (n : ℝ) ^ (-2 : ℝ) := by
      rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
    exact (mul_le_mul_of_nonneg_right h6 (hn_pos.trans_le (hnA.trans hr.1.le)).le).trans_eq
      (by dsimp [g_lin]; rw [mul_pow, hp6])
  rw [← intervalIntegral.integral_of_le hAB.le]
  dsimp only [g_lin] at hmono
  rw [intervalIntegral.integral_const_mul, integral_id] at hmono
  exact hmono.trans_eq (by ring)

private lemma setIntegral_split_five {g : ℝ → ℝ} {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hg : IntegrableOn g (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), g r =
      (∫ r in Ioc (0 : ℝ) a, g r) + (∫ r in Ioc a b, g r) + (∫ r in Ioc b c, g r) +
        (∫ r in Ioc c d, g r) + ∫ r in Ioi d, g r := by
  have h0b : 0 ≤ b := ha.trans hab
  have h0c : 0 ≤ c := h0b.trans hbc
  have h0d : 0 ≤ d := h0c.trans hcd
  rw [show Ioi (0 : ℝ) = Ioc 0 d ∪ Ioi d from (Ioc_union_Ioi_eq_Ioi h0d).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi h0d)),
    show Ioc (0 : ℝ) d = Ioc 0 c ∪ Ioc c d from (Ioc_union_Ioc_eq_Ioc h0c hcd).symm,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg.mono_set Ioc_subset_Ioi_self)
      (hg.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h0c))),
    show Ioc (0 : ℝ) c = Ioc 0 b ∪ Ioc b c from (Ioc_union_Ioc_eq_Ioc h0b hbc).symm,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg.mono_set Ioc_subset_Ioi_self)
      (hg.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h0b))),
    show Ioc (0 : ℝ) b = Ioc 0 a ∪ Ioc a b from (Ioc_union_Ioc_eq_Ioc ha hab).symm,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg.mono_set Ioc_subset_Ioi_self)
      (hg.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))]

private lemma one_le_besselWkbWeight {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : (n : ℝ) ^ 2 - 1 / 4 < r ^ 2) : 1 ≤ besselWkbWeight n r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_pos : 0 < (n : ℝ) ^ 2 - 1 / 4 := by nlinarith
  have hsq : 0 < r ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) := sub_pos.mpr hr
  rw [besselWkbWeight_def]
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg ha_pos.le (by linarith)) (by positivity))

private lemma integral_Ioi_besselJ_six_virial_le {n : ℕ} (hn : 20 ≤ n) :
    let R₂ : ℝ := √((n : ℝ) ^ 2 + (81 / 25 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3))
    let M_W : ℝ := (59 / 10 : ℝ) * (8 / π ^ 3)
    let M_Wt : ℝ := (101 / 10 : ℝ) * (8 / π ^ 3)
    ∫ r in Ioi R₂, besselJ (n : ℝ) r ^ 6 * r ≤ ((25 / 18 : ℝ) / π ^ 3 +
      (1 / 114 : ℝ) * (2 * M_W + (3 / 50 : ℝ) * M_Wt)) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  intro R₂ M_W M_Wt
  have hn1 : 1 ≤ n := by omega
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn23_ge : (7 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    by_contra! hlt
    have h3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
    rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le] at h3; norm_num at h3; nlinarith
  set n43 : ℝ := (n : ℝ) ^ ((4 : ℝ) / 3)
  have hn43_pos : 0 < n43 := rpow_pos_of_pos hn_pos _
  have hR₂_sq : R₂ ^ 2 = (n : ℝ) ^ 2 + (81 / 25 : ℝ) * n43 := sq_sqrt (by positivity)
  have hrt_n43 : √n43 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [n43]; rw [sqrt_eq_rpow, ← rpow_mul hn_pos.le]; norm_num
  let g : ℝ → ℝ := fun r ↦ besselJ (n : ℝ) r ^ 6 * r
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_besselSexticDiag n n n).congr_fun
      (fun r _ ↦ by simp only [Int.cast_natCast, g]; ring) measurableSet_Ioi
  set a : ℝ := (n : ℝ) ^ 2 - 1 / 4
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  have hR₂_gt_a : √a < R₂ := by
    refine sqrt_lt_sqrt ha_pos.le ?_; dsimp [a]; linarith
  let K : ℝ → ℝ := fun r ↦ r ^ 2 / (16 * (r ^ 2 - a) ^ 2)
  let K' : ℝ → ℝ := fun r ↦ -(r * (r ^ 2 + a) / (8 * (r ^ 2 - a) ^ 3))
  let v : ℝ → ℝ := fun r ↦ besselWkbScale n r * (√r * besselJ (n : ℝ) r)
  let w : ℝ → ℝ := besselWkbAuxDeriv n
  let P : ℝ → ℝ := besselWkbWeight n
  let P' : ℝ → ℝ := fun r ↦ -(2 * r * a * (12 * r ^ 2 + 3 * a) / (4 * (r ^ 2 - a) ^ 4))
  let W : ℝ → ℝ := fun r ↦ virialW (v r) (w r) (P r)
  let Wt : ℝ → ℝ := fun r ↦ virialWt (v r) (w r) (P r)
  let Φ : ℝ → ℝ := fun r ↦
    -((5 / 2 : ℝ) / (π ^ 3 * √(r ^ 2 - a))) - K r * W r - K r * M_W - K R₂ * (P r - 1) * M_Wt
  let φ_d : ℝ → ℝ := fun r ↦
    (5 / 2 : ℝ) / π ^ 3 * (r / (√(r ^ 2 - a)) ^ 3) -
      (K' r * W r + K r * (besselWkbScale n r ^ 2 *
        (5 * (v r ^ 2 + w r ^ 2 / P r) ^ 3 - 16 * v r ^ 6) - (P' r / P r) * Wt r)) -
      K' r * M_W - K R₂ * P' r * M_Wt
  have hK_d : ∀ r : ℝ, √a < r → HasDerivAt K (K' r) r := fun r hr ↦ by
    have hsq : 0 < r ^ 2 - a := sub_pos.mpr (by
      have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hr; rwa [sq_sqrt ha_pos.le] at h)
    exact ((hasDerivAt_pow 2 r).fun_div
      ((((hasDerivAt_pow 2 r).sub_const a).pow 2).const_mul 16)
      (mul_pos (by norm_num) (pow_pos hsq 2)).ne').congr_deriv
      (by dsimp only [K', Pi.pow_apply]; field_simp [hsq.ne']; ring)
  have hΦ_d : ∀ r ∈ Ici R₂, HasDerivAt Φ (φ_d r) r := fun r (hr : R₂ ≤ r) ↦ by
    have hra : √a < r := hR₂_gt_a.trans_le hr
    have hsq : 0 < r ^ 2 - a := sub_pos.mpr (by
      have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hra; rwa [sq_sqrt ha_pos.le] at h)
    have hrt : 0 < √(r ^ 2 - a) := sqrt_pos.mpr hsq
    have hPr : 1 ≤ P r := one_le_besselWkbWeight hn1 (sub_pos.mp hsq)
    have hPr0 : P r ≠ 0 := (zero_lt_one.trans_le hPr).ne'
    have hd_main : HasDerivAt (fun y : ℝ ↦ -((5 / 2 : ℝ) / (π ^ 3 * √(y ^ 2 - a))))
        ((5 / 2 : ℝ) / π ^ 3 * (r / (√(r ^ 2 - a)) ^ 3)) r := by
      have hd_rt : HasDerivAt (fun y : ℝ ↦ π ^ 3 * √(y ^ 2 - a))
          (π ^ 3 * r / √(r ^ 2 - a)) r :=
        (((hasDerivAt_sqrt hsq.ne').comp r
          (by simpa using (hasDerivAt_pow 2 r).sub_const a)).const_mul (π ^ 3)).congr_deriv
          (by field_simp [hrt.ne'])
      exact (((hasDerivAt_const r (5 / 2 : ℝ)).fun_div hd_rt
        (mul_pos (pow_pos pi_pos 3) hrt).ne').neg).congr_deriv
        (by field_simp [pi_ne_zero, hrt.ne']; ring)
    have hv_d := hasDerivAt_besselWkbScale_mul hn1 hra
    have hw_d := hasDerivAt_besselWkbAuxDeriv hn1 hra
    have hP_d : HasDerivAt P (P' r) r := hasDerivAt_besselWkbWeight hsq
    have hW_d : HasDerivAt W (besselWkbScale n r ^ 2 *
        (5 * (v r ^ 2 + w r ^ 2 / P r) ^ 3 - 16 * v r ^ 6) - (P' r / P r) * Wt r) r :=
      hasDerivAt_virialW hv_d hw_d hP_d hPr0
    exact (((hd_main.fun_sub ((hK_d r hra).fun_mul hW_d)).fun_sub
      ((hK_d r hra).mul_const M_W)).fun_sub
      (((hP_d.sub_const 1).const_mul (K R₂)).mul_const M_Wt)).congr_deriv rfl
  have hK_anti : AntitoneOn K (Ici R₂) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici R₂)
    (fun r hr ↦ (hK_d r (hR₂_gt_a.trans_le hr)).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hK_d r (hR₂_gt_a.trans_le (interior_subset hr))).hasDerivWithinAt)
    fun r hr ↦ by
      have hra : √a < r := hR₂_gt_a.trans_le (interior_subset hr)
      have hr0 : 0 < r := (sqrt_pos.mpr ha_pos).trans hra
      have hsq : 0 < r ^ 2 - a := sub_pos.mpr (by
        have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hra; rwa [sq_sqrt ha_pos.le] at h)
      dsimp only [K']; exact neg_nonpos.mpr (by positivity)
  have hpt_le : ∀ r : ℝ, R₂ ≤ r → g r ≤ φ_d r := fun r hr ↦ by
    have hra : √a < r := hR₂_gt_a.trans_le hr
    have hr0 : 0 < r := (sqrt_pos.mpr ha_pos).trans hra
    have hsq : 0 < r ^ 2 - a := sub_pos.mpr (by
      have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hra; rwa [sq_sqrt ha_pos.le] at h)
    have hrt : 0 < √(r ^ 2 - a) := sqrt_pos.mpr hsq
    have hPr : 1 ≤ P r := one_le_besselWkbWeight hn1 (sub_pos.mp hsq)
    have hE := besselWkbEnergy_le_two_div_pi hn1 hr0 (sub_pos.mp hsq)
    rw [besselWkbEnergy_def] at hE
    obtain ⟨hWb, hWtb⟩ := virial_poly_bounds hPr hE
    have hs_eq : besselWkbScale n r ^ 2 = √(r ^ 2 - a) / r := by
      rw [besselWkbScale_def, sq_sqrt (sqrt_nonneg _),
        show 1 - a / r ^ 2 = (r ^ 2 - a) / r ^ 2 by field_simp [hr0.ne'],
        sqrt_div hsq.le, sqrt_sq hr0.le]
    have hv2_eq : v r ^ 2 = √(r ^ 2 - a) * besselJ (n : ℝ) r ^ 2 := by
      dsimp only [v]; rw [mul_pow, hs_eq, mul_pow, sq_sqrt hr0.le]; field_simp [hr0.ne']
    have hid_g : K r * (besselWkbScale n r ^ 2 * (16 * v r ^ 6)) = g r := by
      have hv6 : v r ^ 6 = (√(r ^ 2 - a)) ^ 3 * besselJ (n : ℝ) r ^ 6 := by
        calc v r ^ 6 = (v r ^ 2) ^ 3 := by ring
          _ = (√(r ^ 2 - a) * besselJ (n : ℝ) r ^ 2) ^ 3 := by rw [hv2_eq]
          _ = (√(r ^ 2 - a)) ^ 3 * besselJ (n : ℝ) r ^ 6 := by ring
      have hrt4 : (√(r ^ 2 - a)) ^ 4 = (r ^ 2 - a) ^ 2 := by
        calc (√(r ^ 2 - a)) ^ 4 = ((√(r ^ 2 - a)) ^ 2) ^ 2 := by ring
          _ = (r ^ 2 - a) ^ 2 := by rw [sq_sqrt hsq.le]
      dsimp only [K, g]; rw [hv6, hs_eq]
      field_simp [hr0.ne', hsq.ne']; rw [hrt4]
    have hid_5 : K r * (besselWkbScale n r ^ 2 * (5 * (v r ^ 2 + w r ^ 2 / P r) ^ 3)) =
        (5 / 16 : ℝ) * (v r ^ 2 + w r ^ 2 / P r) ^ 3 * (r / (√(r ^ 2 - a)) ^ 3) := by
      have h5 : 5 * K r * besselWkbScale n r ^ 2 = (5 / 16 : ℝ) * (r / (√(r ^ 2 - a)) ^ 3) := by
        dsimp only [K]; rw [hs_eq, show (r ^ 2 - a) ^ 2 = (√(r ^ 2 - a)) ^ 4 by
          rw [show (√(r ^ 2 - a)) ^ 4 = ((√(r ^ 2 - a)) ^ 2) ^ 2 by ring, sq_sqrt hsq.le]]
        field_simp [hr0.ne', hrt.ne']
      have hassoc : ∀ x y z : ℝ, x * (y * (5 * z)) = (5 * x * y) * z := fun _ _ _ ↦ by ring
      rw [hassoc, h5, mul_right_comm]
    have hE3 : (v r ^ 2 + w r ^ 2 / P r) ^ 3 ≤ 8 / π ^ 3 :=
      (pow_le_pow_left₀ (by positivity) hE 3).trans_eq (by ring)
    have hterm1 : (5 / 16 : ℝ) * (v r ^ 2 + w r ^ 2 / P r) ^ 3 * (r / (√(r ^ 2 - a)) ^ 3) ≤
        (5 / 2 : ℝ) / π ^ 3 * (r / (√(r ^ 2 - a)) ^ 3) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE3 (by norm_num : (0 : ℝ) ≤ 5 / 16))
        (by positivity : 0 ≤ r / (√(r ^ 2 - a)) ^ 3)
      linarith [show (5 / 16 : ℝ) * (8 / π ^ 3) * (r / (√(r ^ 2 - a)) ^ 3) =
        (5 / 2 : ℝ) / π ^ 3 * (r / (√(r ^ 2 - a)) ^ 3) by ring]
    have hK'_np : K' r ≤ 0 := by dsimp only [K']; exact neg_nonpos.mpr (by positivity)
    have hterm2 : 0 ≤ -(K' r * W r + K' r * M_W) := by
      rw [← mul_add, neg_nonneg]
      exact mul_nonpos_of_nonpos_of_nonneg hK'_np (neg_le_iff_add_nonneg.mp (neg_le_of_abs_le hWb))
    have hP'_np : P' r ≤ 0 := by dsimp only [P']; exact neg_nonpos.mpr (by positivity)
    have hKr_le : K r ≤ K R₂ := hK_anti self_mem_Ici hr hr
    have hKr_nn : 0 ≤ K r := by dsimp only [K]; positivity
    have hterm3 : 0 ≤ K r * ((P' r / P r) * Wt r) - K R₂ * P' r * M_Wt := by
      have h1 : |K r * ((P' r / P r) * Wt r)| ≤ K R₂ * (-P' r) * M_Wt := by
        rw [abs_mul, abs_mul, abs_of_nonneg hKr_nn, abs_div,
          abs_of_nonpos hP'_np, abs_of_pos (zero_lt_one.trans_le hPr), ← mul_assoc]
        have hp_div : -P' r / P r ≤ -P' r := div_le_self (neg_nonneg.mpr hP'_np) hPr
        have hp_nn : 0 ≤ -P' r / P r :=
          div_nonneg (neg_nonneg.mpr hP'_np) (zero_lt_one.trans_le hPr).le
        exact mul_le_mul (mul_le_mul hKr_le hp_div hp_nn (hKr_nn.trans hKr_le))
          hWtb (abs_nonneg _) (mul_nonneg (hKr_nn.trans hKr_le) (neg_nonneg.mpr hP'_np))
      have hlo := neg_le_of_abs_le h1
      rw [mul_neg, neg_mul, neg_neg] at hlo
      exact sub_nonneg.mpr hlo
    dsimp only [φ_d]
    rw [mul_sub (besselWkbScale n r ^ 2), mul_sub (K r), mul_sub (K r), hid_5, hid_g,
      ← sub_nonneg]
    refine (add_nonneg (add_nonneg (sub_nonneg.mpr hterm1) hterm2) hterm3).trans_eq ?_
    abel
  have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
    have hden : Tendsto (fun r : ℝ ↦ √(r ^ 2 - a)) atTop atTop :=
      tendsto_sqrt_atTop.comp ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds)
    have ht1 : Tendsto (fun r : ℝ ↦ -((5 / 2 : ℝ) / (π ^ 3 * √(r ^ 2 - a)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop (hden.const_mul_atTop (by positivity))).neg
    have hK_tend : Tendsto K atTop (𝓝 0) := by
      have hev : K =ᶠ[atTop] fun r : ℝ ↦ 1 / (16 * (1 - a / r ^ 2) ^ 2 * r ^ 2) := by
        filter_upwards [eventually_gt_atTop (√a)] with r hr
        have hr0 : 0 < r := (sqrt_pos.mpr ha_pos).trans hr
        dsimp only [K]; field_simp [hr0.ne']
      rw [tendsto_congr' hev]
      have hq : Tendsto (fun r : ℝ ↦ 16 * (1 - a / r ^ 2) ^ 2) atTop (𝓝 16) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).pow 2).const_mul 16
      exact tendsto_const_nhds.div_atTop
        (hq.pos_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero))
    have hKW_tend : Tendsto (fun r : ℝ ↦ K r * W r) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r : ℝ ↦ M_W * |K r|) ?_
        (by simpa using hK_tend.abs.const_mul M_W)
      filter_upwards [eventually_ge_atTop R₂] with r hr
      have hra : √a < r := hR₂_gt_a.trans_le hr
      have hr0 : 0 < r := (sqrt_pos.mpr ha_pos).trans hra
      have hsq : 0 < r ^ 2 - a := sub_pos.mpr (by
        have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hra; rwa [sq_sqrt ha_pos.le] at h)
      have hPr : 1 ≤ P r := one_le_besselWkbWeight hn1 (sub_pos.mp hsq)
      have hE := besselWkbEnergy_le_two_div_pi hn1 hr0 (sub_pos.mp hsq)
      rw [besselWkbEnergy_def] at hE
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (virial_poly_bounds hPr hE).1 (abs_nonneg _)
    have hP_sub_tend : Tendsto (fun r : ℝ ↦ P r - 1) atTop (𝓝 0) := by
      have hev : (fun r : ℝ ↦ P r - 1) =ᶠ[atTop]
          fun r : ℝ ↦ (a * (6 - a / r ^ 2)) / ((1 - a / r ^ 2) ^ 3 * (4 * r ^ 4)) := by
        filter_upwards [eventually_gt_atTop (√a)] with r hr
        have hr0 : 0 < r := (sqrt_pos.mpr ha_pos).trans hr
        have hsq : 0 < r ^ 2 - a := sub_pos.mpr (by
          have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hr; rwa [sq_sqrt ha_pos.le] at h)
        have hP_eq : P r = 1 + a * (6 * r ^ 2 - a) / (4 * (r ^ 2 - a) ^ 3) :=
          besselWkbWeight_def n r
        rw [hP_eq, add_sub_cancel_left]; field_simp [hr0.ne', hsq.ne']
      rw [tendsto_congr' hev]
      have hnum : Tendsto (fun r : ℝ ↦ a * (6 - a / r ^ 2)) atTop (𝓝 (a * 6)) := by
        simpa using ((tendsto_const_nhds (x := (6 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).const_mul a
      have hq : Tendsto (fun r : ℝ ↦ (1 - a / r ^ 2) ^ 3) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).pow 3
      exact hnum.div_atTop (hq.pos_mul_atTop zero_lt_one
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop (by norm_num)))
    simpa [Φ] using ((ht1.sub hKW_tend).sub (hK_tend.mul_const M_W)).sub
      ((hP_sub_tend.const_mul (K R₂)).mul_const M_Wt)
  have hφ_int := integrableOn_Ioi_deriv_of_nonneg' hΦ_d (fun r hr ↦ by
    have hr0 : 0 < r := (sqrt_pos.mpr ha_pos).trans (hR₂_gt_a.trans hr)
    exact (by dsimp [g]; positivity : 0 ≤ g r).trans (hpt_le r hr.le)) hΦ_tend
  have hφ_val := integral_Ioi_of_hasDerivAt_of_tendsto' hΦ_d hφ_int hΦ_tend
  have hmono := setIntegral_mono_on
    (hg_int.mono_set (Ioi_subset_Ioi ((sqrt_pos.mpr ha_pos).trans hR₂_gt_a).le)) hφ_int
    measurableSet_Ioi fun r hr ↦ hpt_le r hr.le
  have hsq_R₂ : (81 / 25 : ℝ) * n43 ≤ R₂ ^ 2 - a := by dsimp [a]; linarith [hR₂_sq]
  have hn43_le : n43 ≤ (1 / 7 : ℝ) * (n : ℝ) ^ 2 := by
    have hp : n43 * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ 2 := by
      dsimp [n43]; rw [← rpow_add hn_pos]; norm_num
    nlinarith
  have hR₂_le_n2 : R₂ ^ 2 ≤ (256 / 175 : ℝ) * (n : ℝ) ^ 2 := by linarith [hR₂_sq]
  have hKR₂ : K R₂ ≤ (1 / 114 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    dsimp only [K]
    have hden : 16 * ((81 / 25 : ℝ) * n43) ^ 2 ≤ 16 * (R₂ ^ 2 - a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq_R₂ 2) (by norm_num)
    have hp : (n : ℝ) ^ 2 / n43 ^ 2 = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      dsimp [n43]; rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le,
        ← rpow_natCast (n : ℝ), ← rpow_sub hn_pos]; norm_num
    calc R₂ ^ 2 / (16 * (R₂ ^ 2 - a) ^ 2)
        ≤ ((256 / 175 : ℝ) * (n : ℝ) ^ 2) / (16 * ((81 / 25 : ℝ) * n43) ^ 2) :=
          div_le_div₀ (by positivity) hR₂_le_n2 (by positivity) hden
      _ = (400 / 45927 : ℝ) * ((n : ℝ) ^ 2 / n43 ^ 2) := by ring
      _ ≤ (1 / 114 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [hp]; exact mul_le_mul_of_nonneg_right (by norm_num) (rpow_nonneg hn_pos.le _)
  have hPR₂_ge1 : 1 ≤ P R₂ :=
    one_le_besselWkbWeight hn1 (by dsimp [a] at hsq_R₂; linarith)
  have hPR₂_sub : P R₂ - 1 ≤ 3 / 50 := by
    dsimp only [P]; rw [besselWkbWeight_def, add_sub_cancel_left]
    have hnum : a * (6 * R₂ ^ 2 - a) ≤ 8 * (n : ℝ) ^ 4 := by
      have h6R : 6 * R₂ ^ 2 - a ≤ 8 * (n : ℝ) ^ 2 := by
        dsimp [a]; nlinarith [hn20]
      have ha_le : a ≤ (n : ℝ) ^ 2 := by dsimp [a]; linarith
      calc a * (6 * R₂ ^ 2 - a) ≤ (n : ℝ) ^ 2 * (8 * (n : ℝ) ^ 2) :=
            mul_le_mul ha_le h6R (by dsimp [a]; linarith [hR₂_sq]) (by positivity)
        _ = 8 * (n : ℝ) ^ 4 := by ring
    have hden : 4 * ((81 / 25 : ℝ) ^ 3 * (n : ℝ) ^ 4) ≤ 4 * (R₂ ^ 2 - a) ^ 3 := by
      have hp3 : n43 ^ 3 = (n : ℝ) ^ 4 := by
        dsimp [n43]; rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
      calc 4 * ((81 / 25 : ℝ) ^ 3 * (n : ℝ) ^ 4) = 4 * ((81 / 25 : ℝ) * n43) ^ 3 := by
            rw [mul_pow, hp3]
        _ ≤ 4 * (R₂ ^ 2 - a) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq_R₂ 3) (by norm_num)
    calc a * (6 * R₂ ^ 2 - a) / (4 * (R₂ ^ 2 - a) ^ 3)
        ≤ (8 * (n : ℝ) ^ 4) / (4 * ((81 / 25 : ℝ) ^ 3 * (n : ℝ) ^ 4)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 31250 / 531441 := by field_simp [hn_pos.ne']; ring
      _ ≤ 3 / 50 := by norm_num
  have hWR₂ : W R₂ ≤ M_W := by
    have hr0 : 0 < R₂ := (sqrt_pos.mpr ha_pos).trans hR₂_gt_a
    have hE := besselWkbEnergy_le_two_div_pi hn1 hr0 (by dsimp [a] at hsq_R₂; linarith)
    rw [besselWkbEnergy_def] at hE
    exact (le_abs_self _).trans (virial_poly_bounds hPR₂_ge1 hE).1
  have hmain_R₂ : (5 / 2 : ℝ) / (π ^ 3 * √(R₂ ^ 2 - a)) ≤
      ((25 / 18 : ℝ) / π ^ 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hrt_ge : (9 / 5 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ √(R₂ ^ 2 - a) := by
      rw [← hrt_n43, ← show √(81 / 25 : ℝ) = 9 / 5 by
        rw [show (81 / 25 : ℝ) = (9 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)],
        ← sqrt_mul (by norm_num)]
      exact sqrt_le_sqrt hsq_R₂
    calc (5 / 2 : ℝ) / (π ^ 3 * √(R₂ ^ 2 - a))
        ≤ (5 / 2 : ℝ) / (π ^ 3 * ((9 / 5 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hrt_ge (by positivity))
      _ = ((25 / 18 : ℝ) / π ^ 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, rpow_neg hn_pos.le]
          field_simp [pi_ne_zero, (rpow_pos_of_pos hn_pos _).ne']; ring
  have hKR₂_nn : 0 ≤ K R₂ := by dsimp [K]; positivity
  have hΦR₂ : 0 - Φ R₂ ≤ ((25 / 18 : ℝ) / π ^ 3 +
      (1 / 114 : ℝ) * (2 * M_W + (3 / 50 : ℝ) * M_Wt)) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    dsimp only [Φ]
    have hrem : K R₂ * W R₂ + K R₂ * M_W + K R₂ * (P R₂ - 1) * M_Wt ≤
        (1 / 114 : ℝ) * (2 * M_W + (3 / 50 : ℝ) * M_Wt) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      have h1 : K R₂ * W R₂ ≤ K R₂ * M_W := mul_le_mul_of_nonneg_left hWR₂ hKR₂_nn
      have h2 : K R₂ * (P R₂ - 1) * M_Wt ≤ K R₂ * ((3 / 50 : ℝ) * M_Wt) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hPR₂_sub (by dsimp [M_Wt]; positivity)) hKR₂_nn
      have h3 := mul_le_mul_of_nonneg_right hKR₂
        (by dsimp [M_W, M_Wt]; positivity : 0 ≤ 2 * M_W + (3 / 50 : ℝ) * M_Wt)
      linarith
    linarith
  exact hmono.trans (hφ_val.trans_le hΦR₂)

/-- **Virial-tightened asymptotic self-bound on `I(n, n, n)`**: for `20 ≤ n`,
`besselSexticDiag n n n ≤ (29 / 100) * n ^ (-2 / 3)`. -/
theorem besselSexticDiag_self_le_tight {n : ℕ} (hn : 20 ≤ n) :
    besselSexticDiag n n n ≤ (29 / 100 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hn1 : 1 ≤ n := by omega
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set n43 : ℝ := (n : ℝ) ^ ((4 : ℝ) / 3)
  have hn43_pos : 0 < n43 := rpow_pos_of_pos hn_pos _
  set R_m : ℝ := √((n : ℝ) ^ 2 + (1 / 2 : ℝ) * n43)
  set R₁ : ℝ := √((n : ℝ) ^ 2 + n43)
  set R₂ : ℝ := √((n : ℝ) ^ 2 + (81 / 25 : ℝ) * n43)
  have hRm_sq : R_m ^ 2 = (n : ℝ) ^ 2 + (1 / 2 : ℝ) * n43 := sq_sqrt (by positivity)
  have hR₁_sq : R₁ ^ 2 = (n : ℝ) ^ 2 + n43 := sq_sqrt (by positivity)
  have hR₂_sq : R₂ ^ 2 = (n : ℝ) ^ 2 + (81 / 25 : ℝ) * n43 := sq_sqrt (by positivity)
  have hn_lt_Rm : (n : ℝ) < R_m := by
    rw [← sqrt_sq hn_pos.le]; exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hRm_lt_R₁ : R_m < R₁ := sqrt_lt_sqrt (by positivity) (by linarith)
  have hR₁_lt_R₂ : R₁ < R₂ := sqrt_lt_sqrt (by positivity) (by linarith)
  have hp_div : n43 / (2 * (n : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : n43 / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp [n43]; nth_rw 2 [← rpow_one (n : ℝ)]; rw [← rpow_sub hn_pos]; norm_num
    rw [show n43 / (2 * (n : ℝ)) = (1 / 2 : ℝ) * (n43 / (n : ℝ)) by ring, h1]
  have hRm_hi : R_m ≤ (n : ℝ) + (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (R_m - (n : ℝ)) * (2 * (n : ℝ)) ≤ (1 / 2 : ℝ) * n43 := by nlinarith [hRm_sq]
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr h1
    rw [mul_div_assoc, hp_div] at h2; linarith
  have hR₁_hi : R₁ ≤ (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (R₁ - (n : ℝ)) * (2 * (n : ℝ)) ≤ n43 := by nlinarith [hR₁_sq]
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr h1
    rw [hp_div] at h2; linarith
  let g : ℝ → ℝ := fun r ↦ besselJ (n : ℝ) r ^ 6 * r
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_besselSexticDiag n n n).congr_fun
      (fun r _ ↦ by simp only [Int.cast_natCast, g]; ring) measurableSet_Ioi
  have hz1 : ∫ r in Ioc (0 : ℝ) (n : ℝ), g r ≤
      ((60 / 100 : ℝ) ^ 6 * (1 / 4 + (8 / 13 : ℝ) / 3)) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hm1 := setIntegral_mono_on (hg_int.mono_set Ioc_subset_Ioi_self)
      ((((continuous_besselJ_natCast n).pow 6).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).const_mul (n : ℝ)) measurableSet_Ioc
      fun r hr ↦ show besselJ (n : ℝ) r ^ 6 * r ≤ (n : ℝ) * besselJ (n : ℝ) r ^ 6 by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr.2 (by positivity)
    rw [integral_const_mul] at hm1
    have hexp_ub : exp (-(4 / 8 : ℝ)) ≤ 8 / 13 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
      norm_num [Finset.sum_range_succ] at h
      rw [show -(4 / 8 : ℝ) = -(1 / 2 : ℝ) by norm_num, exp_neg]
      exact (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr (by linarith)
    have hcomb : (n : ℝ) * (n : ℝ) ^ ((1 - (6 : ℕ)) / 3 : ℝ) = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      nth_rw 1 [← rpow_one (n : ℝ)]; rw [← rpow_add hn_pos]; norm_num
    have h6 := integral_Ioc_besselJ_pow_exp_le (n := n) (by omega) 6 (κ := 4) (by norm_num)
      (by omega)
    have hmul : 1 / 4 + exp (-(4 / 8 : ℝ)) / (3 * 4 / 4) ≤ 1 / 4 + (8 / 13 : ℝ) / 3 := by linarith
    refine (hm1.trans (mul_le_mul_of_nonneg_left h6 hn_pos.le)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul (by positivity)) (rpow_nonneg hn_pos.le _)) hn_pos.le
      ).trans_eq (by rw [← hcomb]; ring)
  have hcomb_43 : n43 * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    dsimp [n43]; rw [← rpow_add hn_pos]; norm_num
  have hz2 : ∫ r in Ioc (n : ℝ) R_m, g r ≤ ((685 / 1000 : ℝ) ^ 6 / 4) * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
    (integral_Ioc_r_mul_pow_six_le hn_pos hn_lt_Rm le_rfl fun r hr ↦
      abs_besselJ_natCast_le_of_le_add_quarter hn (hn_pos.trans hr.1) (hr.2.trans hRm_hi)
      ).trans_eq (by rw [hRm_sq, add_sub_cancel_left, show (685 / 1000 : ℝ) ^ 6 *
        ((1 / 2 * n43) / 2) * (n : ℝ) ^ (-2 : ℝ) = ((685 / 1000 : ℝ) ^ 6 / 4) *
        (n43 * (n : ℝ) ^ (-2 : ℝ)) by ring, hcomb_43])
  have hz3 : ∫ r in Ioc R_m R₁, g r ≤ ((772 / 1000 : ℝ) ^ 6 / 4) * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
    (integral_Ioc_r_mul_pow_six_le hn_pos hRm_lt_R₁ hn_lt_Rm.le fun r hr ↦
      abs_besselJ_natCast_le_of_le_add_half hn (hn_pos.trans (hn_lt_Rm.trans hr.1))
        (hr.2.trans hR₁_hi)).trans_eq (by rw [hR₁_sq, hRm_sq, show (772 / 1000 : ℝ) ^ 6 *
          (((n : ℝ) ^ 2 + n43 - ((n : ℝ) ^ 2 + 1 / 2 * n43)) / 2) * (n : ℝ) ^ (-2 : ℝ) =
          ((772 / 1000 : ℝ) ^ 6 / 4) * (n43 * (n : ℝ) ^ (-2 : ℝ)) by ring, hcomb_43])
  have hrt_n43 : √n43 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [n43]; rw [sqrt_eq_rpow, ← rpow_mul hn_pos.le]; norm_num
  have hz4 : ∫ r in Ioc R₁ R₂, g r ≤ (32 / (9 * π ^ 3)) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    let P₀ : ℝ → ℝ := fun r ↦ -((8 / π ^ 3) / √(r ^ 2 - (n : ℝ) ^ 2))
    let p₀ : ℝ → ℝ := fun r ↦ (8 / π ^ 3) * (r / (√(r ^ 2 - (n : ℝ) ^ 2)) ^ 3)
    have hP₀_d : ∀ r ∈ uIcc R₁ R₂, HasDerivAt P₀ (p₀ r) r := fun r hr ↦ by
      rw [uIcc_of_le hR₁_lt_R₂.le] at hr
      have hsq : 0 < r ^ 2 - (n : ℝ) ^ 2 := by
        have := hn_lt_Rm.trans (hRm_lt_R₁.trans_le hr.1); nlinarith
      have hrt : 0 < √(r ^ 2 - (n : ℝ) ^ 2) := sqrt_pos.mpr hsq
      have hd_rt : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - (n : ℝ) ^ 2))
          (r / √(r ^ 2 - (n : ℝ) ^ 2)) r :=
        ((hasDerivAt_sqrt hsq.ne').comp r
          (by simpa using (hasDerivAt_pow 2 r).sub_const ((n : ℝ) ^ 2))).congr_deriv
          (by field_simp [hrt.ne'])
      exact (((hasDerivAt_const r (8 / π ^ 3)).fun_div hd_rt hrt.ne').neg).congr_deriv
        (by dsimp [p₀]; field_simp [hrt.ne']; ring)
    have hp₀_cont : ContinuousOn p₀ (Icc R₁ R₂) := continuousOn_const.mul (continuousOn_id.div
      ((continuous_sqrt.comp (by fun_prop)).pow 3).continuousOn fun r hr ↦ pow_ne_zero 3
        (sqrt_pos.mpr (by have := hn_lt_Rm.trans (hRm_lt_R₁.trans_le hr.1); nlinarith)).ne')
    have hmono : ∫ r in R₁..R₂, g r ≤ ∫ r in R₁..R₂, p₀ r := by
      rw [intervalIntegral.integral_of_le hR₁_lt_R₂.le,
        intervalIntegral.integral_of_le hR₁_lt_R₂.le]
      refine setIntegral_mono_on
        (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi
          (hn_pos.trans (hn_lt_Rm.trans hRm_lt_R₁)).le)))
        (hp₀_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun r hr ↦ ?_
      have hr_gt : (n : ℝ) < r := hn_lt_Rm.trans (hRm_lt_R₁.trans hr.1)
      have hcube := pow_le_pow_left₀ (sq_nonneg _)
        (besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub hn1 hr_gt) 3
      dsimp only [g, p₀]
      calc besselJ (n : ℝ) r ^ 6 * r = (besselJ (n : ℝ) r ^ 2) ^ 3 * r := by ring
        _ ≤ (2 / (π * √(r ^ 2 - (n : ℝ) ^ 2))) ^ 3 * r :=
            mul_le_mul_of_nonneg_right hcube (hn_pos.trans hr_gt).le
        _ = (8 / π ^ 3) * (r / (√(r ^ 2 - (n : ℝ) ^ 2)) ^ 3) := by ring
    rw [← intervalIntegral.integral_of_le hR₁_lt_R₂.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP₀_d
      (hp₀_cont.intervalIntegrable_of_Icc hR₁_lt_R₂.le)] at hmono
    refine hmono.trans_eq ?_
    dsimp only [P₀]
    rw [hR₁_sq, hR₂_sq, add_sub_cancel_left, add_sub_cancel_left, sqrt_mul (by norm_num),
      show √(81 / 25 : ℝ) = 9 / 5 by
        rw [show (81 / 25 : ℝ) = (9 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)],
      hrt_n43, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, rpow_neg hn_pos.le]
    field_simp [pi_ne_zero, (rpow_pos_of_pos hn_pos _).ne']; ring
  set M_W : ℝ := (59 / 10 : ℝ) * (8 / π ^ 3)
  set M_Wt : ℝ := (101 / 10 : ℝ) * (8 / π ^ 3)
  have hz5 : ∫ r in Ioi R₂, g r ≤ ((25 / 18 : ℝ) / π ^ 3 +
      (1 / 114 : ℝ) * (2 * M_W + (3 / 50 : ℝ) * M_Wt)) * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
    integral_Ioi_besselJ_six_virial_le hn
  have hsplit := setIntegral_split_five hn_pos.le hn_lt_Rm.le hRm_lt_R₁.le hR₁_lt_R₂.le hg_int
  have hpi3 : (3.1415 : ℝ) ^ 3 ≤ π ^ 3 := (pow_lt_pow_left₀ pi_gt_d4 (by norm_num) three_ne_zero).le
  have hinv_pi3 : 1 / π ^ 3 ≤ 1 / (3.1415 : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hpi3
  have hnum_le : (60 / 100 : ℝ) ^ 6 * (1 / 4 + (8 / 13 : ℝ) / 3) + (685 / 1000 : ℝ) ^ 6 / 4 +
      (772 / 1000 : ℝ) ^ 6 / 4 + 32 / (9 * π ^ 3) +
      ((25 / 18 : ℝ) / π ^ 3 + (1 / 114 : ℝ) * (2 * M_W + (3 / 50 : ℝ) * M_Wt)) ≤ 29 / 100 := by
    dsimp only [M_W, M_Wt]
    have hcoeff : 32 / (9 * π ^ 3) + ((25 / 18 : ℝ) / π ^ 3 +
        (1 / 114 : ℝ) * (2 * ((59 / 10 : ℝ) * (8 / π ^ 3)) +
          (3 / 50 : ℝ) * ((101 / 10 : ℝ) * (8 / π ^ 3)))) =
        (32 / 9 + 25 / 18 + (1 / 114 : ℝ) * (2 * (59 / 10) * 8 +
          (3 / 50) * (101 / 10) * 8)) * (1 / π ^ 3) := by ring
    have hm := mul_le_mul_of_nonneg_left hinv_pi3
      (by norm_num : (0 : ℝ) ≤ 32 / 9 + 25 / 18 + (1 / 114) *
        (2 * (59 / 10) * 8 + (3 / 50) * (101 / 10) * 8))
    linarith [hcoeff, hm, show (60 / 100 : ℝ) ^ 6 * (1 / 4 + (8 / 13 : ℝ) / 3) +
      (685 / 1000 : ℝ) ^ 6 / 4 + (772 / 1000 : ℝ) ^ 6 / 4 +
      (32 / 9 + 25 / 18 + (1 / 114 : ℝ) * (2 * (59 / 10) * 8 +
        (3 / 50) * (101 / 10) * 8)) * (1 / (3.1415 : ℝ) ^ 3) ≤ 29 / 100 by norm_num]
  calc besselSexticDiag n n n = ∫ r in Ioi (0 : ℝ), g r := by
        rw [besselSexticDiag_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
          simp only [Int.cast_natCast, g]; ring
    _ ≤ ((60 / 100 : ℝ) ^ 6 * (1 / 4 + (8 / 13 : ℝ) / 3) + (685 / 1000 : ℝ) ^ 6 / 4 +
          (772 / 1000 : ℝ) ^ 6 / 4 + 32 / (9 * π ^ 3) +
          ((25 / 18 : ℝ) / π ^ 3 + (1 / 114 : ℝ) * (2 * M_W + (3 / 50 : ℝ) * M_Wt))) *
          (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [hsplit]; linear_combination hz1 + hz2 + hz3 + hz4 + hz5
    _ ≤ (29 / 100 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hnum_le (rpow_nonneg hn_pos.le _)

/-- Explicit asymptotic upper bound on the diagonal sextic integral `I(n, n, n)`:
for `20 ≤ n`, `besselSexticDiag n n n ≤ (29 / 100) * n ^ (-2 / 3)`. -/
theorem besselSexticDiag_self_le {n : ℕ} (hn : 20 ≤ n) :
    besselSexticDiag n n n ≤ (29 / 100 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
  besselSexticDiag_self_le_tight hn

end Real

end
