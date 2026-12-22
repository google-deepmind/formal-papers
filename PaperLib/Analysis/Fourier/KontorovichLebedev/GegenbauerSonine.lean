module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Weber's Exponential Integral and the Gegenbauer–Sonine Integral Representation

This module establishes Weber's first exponential integral for Bessel functions of the first
kind, Schläfli's `u`-integral substitution for complex-order Macdonald integrals, and the
Gegenbauer–Sonine integral representation:

1. **Majorization by `I_ν` and Weber's first exponential integral**: for `-1 < ν` and `0 ≤ x`,
   `|J_ν(x)| ≤ I_ν(x)`, and for `0 < x`, `0 < t`, and `-1 < ν`, termwise integration of the
   Bessel power series yields
   `∫ y in Ioi 0, y ^ (ν + 1) * J_ν(x * y) * exp (-t * y ^ 2) =`
   `x ^ ν / (2 * t) ^ (ν + 1) * exp (-x ^ 2 / (4 * t))`
   together with the corresponding non-alternating `I_ν` identity.
2. **Schläfli's `u`-integral representation**: for `0 < x` and `μ : ℂ`, evenness and the
   substitution `u = (x / 2) * exp t` rewrite
   `∫ t in Ioi 0, exp (-x * cosh t) * cosh (μ * t)` as
   `(1 / 2) * (x / 2) ^ (-μ) * ∫ u in Ioi 0, u ^ (μ - 1) * exp (-u - x ^ 2 / (4 * u))`.
3. **Gegenbauer–Sonine integral representation**: for `0 < x`, `-1 < ν`, and
   `ν + 3 / 2 < 2 * ρ.re`, Fubini's theorem on `(0, ∞) × (0, ∞)` applied to Euler's Gamma
   representation of `(1 + y ^ 2) ^ (-ρ)` and Weber's exponential integral establishes absolute
   integrability on `(0, ∞)` and the identity
   `∫ t in Ioi 0, exp (-x * cosh t) * cosh ((ν - ρ + 1) * t) =`
   `(2 / x) ^ (ρ - 1) * Γ(ρ) * ∫ y in Ioi 0, y ^ (ν + 1) * J_ν(x * y) * (1 + y ^ 2) ^ (-ρ)`,
   along with its real-parameter specialization.

## Main declarations

* `PaperLib.Real.abs_besselJ_le_besselI`: pointwise majorization `|J_ν(x)| ≤ I_ν(x)` for `-1 < ν`
  and `0 ≤ x`.
* `PaperLib.Real.integrableOn_rpow_mul_besselI_mul_exp_neg_mul_sq`,
  `PaperLib.Real.integral_rpow_mul_besselI_mul_exp_neg_mul_sq`: Weber's exponential integral for
  `I_ν`.
* `PaperLib.Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq`,
  `PaperLib.Real.integral_rpow_mul_besselJ_mul_exp_neg_mul_sq`: Weber's first exponential integral
  for `J_ν`.
* `PaperLib.Complex.integral_cexp_neg_mul_cosh_eq_integral_rpow`: Schläfli's `u`-integral
  representation for complex orders `μ : ℂ`.
* `PaperLib.Complex.integrableOn_gegenbauer_sonine`,
  `PaperLib.Complex.integral_cexp_neg_mul_cosh_eq_gegenbauer_sonine`,
  `PaperLib.Real.integral_exp_neg_mul_cosh_eq_gegenbauer_sonine`: Gegenbauer–Sonine integral
  representation and absolute integrability on `(0, ∞)`.

## References

* S. Yakubovich, *Upper bounds and asymptotic expansion for Macdonald's function and the
  summability of the Kontorovich-Lebedev integrals*, arXiv:2211.03435 (2022) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

/-! ### 1. Majorization by `I_ν` and Weber's first exponential integral -/

namespace PaperLib.Real

open _root_.Real

/-- For `-1 < ν` and `0 ≤ x`, the Bessel function of the first kind is bounded in absolute value
by the modified Bessel function of the first kind: `|J_ν(x)| ≤ I_ν(x)`. -/
theorem abs_besselJ_le_besselI {ν x : ℝ} (hν : -1 < ν) (hx : 0 ≤ x) :
    |besselJ ν x| ≤ besselI ν x := by
  let a : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + ν) /
    (j.factorial * Gamma ((j : ℝ) + ν + 1))
  let b : ℕ → ℝ := fun j ↦ (x / 2) ^ (2 * (j : ℝ) + ν) /
    (j.factorial * Gamma ((j : ℝ) + ν + 1))
  have hb_nonneg (j : ℕ) : 0 ≤ b j := by
    have hgam : 0 < Gamma ((j : ℝ) + ν + 1) :=
      Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])
    have hx2 : 0 ≤ x / 2 := by positivity
    dsimp [b]; positivity
  have hnorm (j : ℕ) : ‖a j‖ = b j := by
    rw [Real.norm_eq_abs, ← abs_of_nonneg (hb_nonneg j)]
    dsimp [a, b]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div]
  have hsum_a : HasSum a (besselJ ν x) := hasSum_besselJ ν x
  have hsum_b : HasSum b (besselI ν x) := hasSum_besselI ν x
  have hnorm_sum : Summable fun j ↦ ‖a j‖ := hsum_b.summable.congr fun j ↦ (hnorm j).symm
  rw [← hsum_a.tsum_eq, ← hsum_b.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr hnorm)

private lemma factorial_two_mul_le (j : ℕ) :
    ((2 * j).factorial : ℝ) ≤ (4 : ℝ) ^ j * ((j.factorial : ℝ) ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hfac : ((2 * (j + 1)).factorial : ℝ) =
        ((2 * j).factorial : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ)) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hstep : ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) ≤
        (4 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2) := by
      have hj : 0 ≤ (j : ℝ) := j.cast_nonneg
      push_cast; nlinarith
    calc ((2 * (j + 1)).factorial : ℝ)
        = ((2 * j).factorial : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ)) := hfac
      _ ≤ ((4 : ℝ) ^ j * ((j.factorial : ℝ) ^ 2)) *
            ((4 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = (4 : ℝ) ^ (j + 1) * (((j + 1).factorial : ℝ) ^ 2) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; ring

private lemma min_one_pow_mul_factorial_mul_gamma_le {ν : ℝ} (hν : -1 < ν) (j : ℕ) :
    (min 1 (ν + 1)) ^ j * (j.factorial : ℝ) * Gamma (ν + 1) ≤ Gamma ((j : ℝ) + ν + 1) := by
  set c : ℝ := min 1 (ν + 1)
  have hc_pos : 0 < c := lt_min zero_lt_one (by linarith)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_leν : c ≤ ν + 1 := min_le_right _ _
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : 0 ≤ (j : ℝ) := j.cast_nonneg
    have hlin : c * ((j + 1 : ℕ) : ℝ) ≤ (j : ℝ) + ν + 1 := by
      push_cast
      nlinarith
    have hgam : Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) =
        ((j : ℝ) + ν + 1) * Gamma ((j : ℝ) + ν + 1) := by
      rw [show (((j + 1 : ℕ) : ℝ) + ν + 1) = ((j : ℝ) + ν + 1) + 1 by push_cast; ring,
        Gamma_add_one (by linarith)]
    have hG0 : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
    calc c ^ (j + 1) * ((j + 1).factorial : ℝ) * Gamma (ν + 1)
        = (c * ((j + 1 : ℕ) : ℝ)) * (c ^ j * (j.factorial : ℝ) * Gamma (ν + 1)) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; ring
      _ ≤ ((j : ℝ) + ν + 1) * Gamma ((j : ℝ) + ν + 1) :=
          mul_le_mul hlin ih (by positivity) (by linarith)
      _ = Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) := hgam.symm

private lemma besselI_le_rpow_mul_exp {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    besselI ν z ≤ (z / 2) ^ ν / Gamma (ν + 1) *
      exp (z / Real.sqrt (min 1 (ν + 1))) := by
  set c : ℝ := min 1 (ν + 1)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hG0 : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hcosh : HasSum (fun j : ℕ ↦ (z / Real.sqrt c) ^ (2 * j) / ((2 * j).factorial : ℝ))
      (cosh (z / Real.sqrt c)) :=
    (hasSum_cosh (z / Real.sqrt c)).congr_fun fun j ↦ by rw [mul_comm 2 j, pow_mul]
  have hrhs := hcosh.mul_left ((z / 2) ^ ν / Gamma (ν + 1))
  refine (hasSum_le (fun j ↦ ?_) (hasSum_besselI ν z) hrhs).trans ?_
  · have hgam : 0 < Gamma ((j : ℝ) + ν + 1) :=
      Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])
    have hpow : (z / 2) ^ (2 * (j : ℝ) + ν) = (z / 2) ^ ν * (z ^ (2 * j) / (4 : ℝ) ^ j) := by
      rw [show 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) by push_cast; ring,
        rpow_add (half_pos hz), rpow_natCast, div_rpow hz.le zero_le_two,
        div_eq_mul_inv, ← rpow_neg zero_le_two, div_pow, pow_mul 2,
        show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
    have hpow_c : (z / Real.sqrt c) ^ (2 * j) = z ^ (2 * j) / c ^ j := by
      rw [div_pow, pow_mul (Real.sqrt c), Real.sq_sqrt hc.le]
    rw [hpow, hpow_c, div_mul_div_comm]
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    have h1 := factorial_two_mul_le j
    have h2 := min_one_pow_mul_factorial_mul_gamma_le hν j
    have h12 : Gamma (ν + 1) * ((2 * j).factorial : ℝ) * c ^ j ≤
        (4 : ℝ) ^ j * (j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1) := by
      calc Gamma (ν + 1) * ((2 * j).factorial : ℝ) * c ^ j
          ≤ Gamma (ν + 1) * ((4 : ℝ) ^ j * ((j.factorial : ℝ) ^ 2)) * c ^ j := by gcongr
        _ = (4 : ℝ) ^ j * (j.factorial : ℝ) *
              (c ^ j * (j.factorial : ℝ) * Gamma (ν + 1)) := by ring
        _ ≤ (4 : ℝ) ^ j * (j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1) := by gcongr
    calc (z / 2) ^ ν * (z ^ (2 * j) / (4 : ℝ) ^ j) * (Gamma (ν + 1) * ((2 * j).factorial : ℝ))
        = (z / 2) ^ ν * (z ^ (2 * j) / c ^ j / (4 : ℝ) ^ j) *
            (Gamma (ν + 1) * ((2 * j).factorial : ℝ) * c ^ j) := by
          field_simp [(by positivity : c ^ j ≠ 0)]
      _ ≤ (z / 2) ^ ν * (z ^ (2 * j) / c ^ j / (4 : ℝ) ^ j) *
            ((4 : ℝ) ^ j * (j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1)) := by gcongr
      _ = (z / 2) ^ ν * (z ^ (2 * j) / c ^ j) *
            ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1)) := by
          field_simp [(by positivity : (4 : ℝ) ^ j ≠ 0)]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [cosh_eq]
    set w : ℝ := z / Real.sqrt c
    linarith [exp_le_exp.mpr (by linarith [show 0 ≤ w by positivity] : -w ≤ w)]

/-- Integrability on `(0, ∞)` of `y ↦ y ^ (ν + 1) * I_ν(x * y) * exp (-t * y ^ 2)` for `0 < x`,
`0 < t`, and `-1 < ν`. -/
theorem integrableOn_rpow_mul_besselI_mul_exp_neg_mul_sq {x t ν : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hν : -1 < ν) :
    IntegrableOn (fun y : ℝ ↦ y ^ (ν + 1) * besselI ν (x * y) * exp (-t * y ^ 2)) (Ioi 0) := by
  set c : ℝ := min 1 (ν + 1)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  set x' : ℝ := x / Real.sqrt c
  have hx' : 0 < x' := div_pos hx (Real.sqrt_pos.mpr hc)
  set C : ℝ := (x / 2) ^ ν / Gamma (ν + 1) * exp (x' ^ 2 / (2 * t))
  have hG0 : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdom :
      IntegrableOn (fun y : ℝ ↦ C * (y ^ (2 * ν + 1) * exp (-(t / 2) * y ^ 2))) (Ioi 0) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * ν + 1) (b := t / 2)
      (by linarith) two_pos (half_pos ht)).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi).const_mul C
    rw [rpow_two]
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (ν + 1) * besselI ν (x * y) * exp (-t * y ^ 2))
      (Ioi 0) := by
    refine ((continuousOn_id.rpow_const fun _ hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul ?_).mul
      (by fun_prop)
    intro y (hy : 0 < y)
    exact ((hasDerivAt_besselI ν (mul_pos hx hy).ne').continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hxy : 0 < x * y := mul_pos hx hy
  rw [norm_eq_abs, abs_of_pos (mul_pos (mul_pos (rpow_pos_of_pos hy _) (besselI_pos hν hxy))
    (exp_pos _))]
  have hI := besselI_le_rpow_mul_exp hν hxy
  have hpow : y ^ (ν + 1) * ((x * y / 2) ^ ν / Gamma (ν + 1)) =
      ((x / 2) ^ ν / Gamma (ν + 1)) * y ^ (2 * ν + 1) := by
    rw [show x * y / 2 = (x / 2) * y by ring, mul_rpow (half_pos hx).le hy.le,
      show y ^ (ν + 1) * ((x / 2) ^ ν * y ^ ν / Gamma (ν + 1)) =
        ((x / 2) ^ ν / Gamma (ν + 1)) * (y ^ (ν + 1) * y ^ ν) by ring,
      ← rpow_add hy, show ν + 1 + ν = 2 * ν + 1 by ring]
  have hexp_sq : x' * y - t * y ^ 2 ≤ x' ^ 2 / (2 * t) + -(t / 2) * y ^ 2 := by
    have hsq : 0 ≤ (t / 2) * (y - x' / t) ^ 2 := mul_nonneg (half_pos ht).le (sq_nonneg _)
    have hid : (t / 2) * (y - x' / t) ^ 2 =
        (x' ^ 2 / (2 * t) + -(t / 2) * y ^ 2) - (x' * y - t * y ^ 2) := by
      field_simp [ht.ne']; ring
    linarith
  have hxy_div : x * y / Real.sqrt c = x' * y := by dsimp [x']; ring
  calc y ^ (ν + 1) * besselI ν (x * y) * exp (-t * y ^ 2)
      ≤ y ^ (ν + 1) * ((x * y / 2) ^ ν / Gamma (ν + 1) * exp (x' * y)) * exp (-t * y ^ 2) := by
        rw [← hxy_div]; gcongr
    _ = ((x / 2) ^ ν / Gamma (ν + 1)) * y ^ (2 * ν + 1) * exp (x' * y - t * y ^ 2) := by
        rw [← mul_assoc, hpow, mul_assoc, ← exp_add, sub_eq_add_neg]; ring_nf
    _ ≤ ((x / 2) ^ ν / Gamma (ν + 1)) * y ^ (2 * ν + 1) *
          exp (x' ^ 2 / (2 * t) + -(t / 2) * y ^ 2) := by
        gcongr
    _ = C * (y ^ (2 * ν + 1) * exp (-(t / 2) * y ^ 2)) := by
        rw [exp_add]; dsimp [C]; ring

private lemma weber_term_rpow_identity {x t ν : ℝ} (hx : 0 < x) (ht : 0 < t) (hν : -1 < ν)
    (j : ℕ) :
    (x / 2) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1)) *
      (t ^ (-((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2)) * (1 / 2) *
        Gamma ((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2)) =
      x ^ ν / (2 * t) ^ (ν + 1) * ((x ^ 2 / (4 * t)) ^ j / (j.factorial : ℝ)) := by
  have hj_eq : (2 * (j : ℝ) + 2 * ν + 1 + 1) / 2 = (j : ℝ) + ν + 1 := by ring
  rw [hj_eq]
  have hgam : Gamma ((j : ℝ) + ν + 1) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hpow_x : (x / 2) ^ (2 * (j : ℝ) + ν) =
      x ^ ν * (2 : ℝ) ^ (-ν) * (x ^ 2 / 4) ^ j := by
    rw [show 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      rpow_add (half_pos hx), rpow_natCast, div_rpow hx.le zero_le_two, div_eq_mul_inv,
      ← rpow_neg zero_le_two, div_pow, pow_mul x, pow_mul 2, div_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
  have hpow_t : t ^ (-((j : ℝ) + ν + 1)) =
      t ^ (-(ν + 1)) * (t⁻¹) ^ j := by
    have htj_pow : t ^ (-((j : ℕ) : ℝ)) = (t⁻¹) ^ j := by
      rw [rpow_neg ht.le, rpow_natCast, ← inv_pow]
    rw [show -((j : ℝ) + ν + 1) = -(ν + 1) + -((j : ℕ) : ℝ) by ring,
      rpow_add ht, htj_pow]
  have hpow_2t : (2 * t) ^ (ν + 1) = (2 : ℝ) ^ (ν + 1) * t ^ (ν + 1) :=
    mul_rpow zero_le_two ht.le
  rw [hpow_x, hpow_t, hpow_2t, rpow_neg two_pos.le, rpow_neg ht.le]
  have h2_pos : (2 : ℝ) ^ (ν + 1) ≠ 0 := by positivity
  have ht_pos : t ^ (ν + 1) ≠ 0 := by positivity
  have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
  have htj : t ^ j ≠ 0 := by positivity
  rw [div_pow, div_pow, inv_pow, mul_pow, ← pow_mul]
  field_simp [hgam, hjf, h2_pos, ht_pos, h4j, htj]
  rw [rpow_add two_pos, rpow_one]

private lemma weber_term_integral {t ν : ℝ} (ht : 0 < t) (hν : -1 < ν) (j : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * (j : ℝ) + 2 * ν + 1) * exp (-t * y ^ 2) =
      t ^ (-((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2)) * (1 / 2) *
        Gamma ((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2) := by
  have hq : -1 < 2 * (j : ℝ) + 2 * ν + 1 := by linarith [j.cast_nonneg (α := ℝ)]
  calc ∫ y in Ioi (0 : ℝ), y ^ (2 * (j : ℝ) + 2 * ν + 1) * exp (-t * y ^ 2)
      = ∫ y in Ioi (0 : ℝ), y ^ (2 * (j : ℝ) + 2 * ν + 1) * exp (-t * y ^ (2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [rpow_two]
    _ = _ := by
        rw [integral_rpow_mul_exp_neg_mul_rpow two_pos hq ht]
        congr 3; ring

/-- **Weber's exponential integral for `I_ν`**: for `0 < x`, `0 < t`, and `-1 < ν`,
`∫ y in Ioi 0, y ^ (ν + 1) * I_ν(x * y) * exp (-t * y ^ 2) =`
`x ^ ν / (2 * t) ^ (ν + 1) * exp (x ^ 2 / (4 * t))`. -/
theorem integral_rpow_mul_besselI_mul_exp_neg_mul_sq {x t ν : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hν : -1 < ν) :
    ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * besselI ν (x * y) * exp (-t * y ^ 2) =
      x ^ ν / (2 * t) ^ (ν + 1) * exp (x ^ 2 / (4 * t)) := by
  let F : ℕ → ℝ → ℝ := fun j y ↦
    ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1))) *
      (y ^ (2 * (j : ℝ) + 2 * ν + 1) * exp (-t * y ^ 2))
  have hF_nonneg (j : ℕ) {y : ℝ} (hy : 0 < y) : 0 ≤ F j y := by
    have hgam : 0 < Gamma ((j : ℝ) + ν + 1) :=
      Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])
    dsimp [F]; positivity
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (F j) (Ioi 0) :=
      continuousOn_const.mul
        ((continuousOn_id.rpow_const fun _ hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul (by fun_prop))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hlim : ∀ᵐ y ∂volume.restrict (Ioi 0),
      HasSum (fun j ↦ F j y) (y ^ (ν + 1) * besselI ν (x * y) * exp (-t * y ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    refine (((hasSum_besselI ν (x * y)).mul_left (y ^ (ν + 1))).mul_right
      (exp (-t * y ^ 2))).congr_fun fun j ↦ ?_
    dsimp [F]
    rw [show x * y / 2 = (x / 2) * y by ring, mul_rpow (half_pos hx).le hy.le]
    have hpow : y ^ (ν + 1) * y ^ (2 * (j : ℝ) + ν) = y ^ (2 * (j : ℝ) + 2 * ν + 1) := by
      rw [← rpow_add hy]; congr 1; ring
    rw [← hpow]
    ring
  have hsum_y : ∀ᵐ y ∂volume.restrict (Ioi 0), Summable fun j ↦ F j y := by
    filter_upwards [hlim] with y hy using hy.summable
  have hbound_int : Integrable (fun y ↦ ∑' j, F j y) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_rpow_mul_besselI_mul_exp_neg_mul_sq hx ht hν).congr ?_
    filter_upwards [hlim] with y hy using hy.tsum_eq.symm
  have hdom := hasSum_integral_of_dominated_convergence F hF_meas
    (fun j ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg j hy)])
    hsum_y hbound_int hlim
  have hexp_sum : HasSum (fun j : ℕ ↦
      x ^ ν / (2 * t) ^ (ν + 1) * ((x ^ 2 / (4 * t)) ^ j / (j.factorial : ℝ)))
      (x ^ ν / (2 * t) ^ (ν + 1) * exp (x ^ 2 / (4 * t))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / (4 * t))
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  refine hdom.unique (hexp_sum.congr_fun fun j ↦ ?_)
  dsimp [F]
  rw [integral_const_mul, weber_term_integral ht hν j, weber_term_rpow_identity hx ht hν j]

/-- Integrability on `(0, ∞)` of `y ↦ y ^ (ν + 1) * J_ν(x * y) * exp (-t * y ^ 2)` for `0 < x`,
`0 < t`, and `-1 < ν`. -/
theorem integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq {x t ν : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hν : -1 < ν) :
    IntegrableOn (fun y : ℝ ↦ y ^ (ν + 1) * besselJ ν (x * y) * exp (-t * y ^ 2)) (Ioi 0) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (ν + 1) * besselJ ν (x * y) * exp (-t * y ^ 2))
      (Ioi 0) := by
    refine ((continuousOn_id.rpow_const fun _ hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul ?_).mul
      (by fun_prop)
    intro y (hy : 0 < y)
    exact ((hasDerivAt_besselJ ν (mul_pos hx hy)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  refine (integrableOn_rpow_mul_besselI_mul_exp_neg_mul_sq hx ht hν).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hxy : 0 ≤ x * y := (mul_pos hx hy).le
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hy _), abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_besselJ_le_besselI hν hxy) (rpow_nonneg hy.le _))
    (exp_pos _).le

/-- **Weber's first exponential integral**: for `0 < x`, `0 < t`, and `-1 < ν`,
`∫ y in Ioi 0, y ^ (ν + 1) * J_ν(x * y) * exp (-t * y ^ 2) =`
`x ^ ν / (2 * t) ^ (ν + 1) * exp (-x ^ 2 / (4 * t))`. -/
theorem integral_rpow_mul_besselJ_mul_exp_neg_mul_sq {x t ν : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hν : -1 < ν) :
    ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * besselJ ν (x * y) * exp (-t * y ^ 2) =
      x ^ ν / (2 * t) ^ (ν + 1) * exp (-x ^ 2 / (4 * t)) := by
  let F : ℕ → ℝ → ℝ := fun j y ↦
    ((-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + ν) /
      ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1))) *
      (y ^ (2 * (j : ℝ) + 2 * ν + 1) * exp (-t * y ^ 2))
  let bound : ℕ → ℝ → ℝ := fun j y ↦
    ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1))) *
      (y ^ (2 * (j : ℝ) + 2 * ν + 1) * exp (-t * y ^ 2))
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (F j) (Ioi 0) :=
      continuousOn_const.mul
        ((continuousOn_id.rpow_const fun _ hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul (by fun_prop))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_le (j : ℕ) : ∀ᵐ y ∂volume.restrict (Ioi 0), ‖F j y‖ ≤ bound j y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hgam : 0 < Gamma ((j : ℝ) + ν + 1) :=
      Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])
    change |F j y| ≤ bound j y
    dsimp [F, bound]
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : 0 < (x / 2) ^ (2 * (j : ℝ) + ν)),
      abs_of_pos (by positivity : 0 < (j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1)),
      abs_of_pos (by positivity : 0 < y ^ (2 * (j : ℝ) + 2 * ν + 1) * exp (-t * y ^ 2))]
  have hlim_bound : ∀ᵐ y ∂volume.restrict (Ioi 0),
      HasSum (fun j ↦ bound j y) (y ^ (ν + 1) * besselI ν (x * y) * exp (-t * y ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    refine (((hasSum_besselI ν (x * y)).mul_left (y ^ (ν + 1))).mul_right
      (exp (-t * y ^ 2))).congr_fun fun j ↦ ?_
    dsimp [bound]
    rw [show x * y / 2 = (x / 2) * y by ring, mul_rpow (half_pos hx).le hy.le]
    have hpow : y ^ (ν + 1) * y ^ (2 * (j : ℝ) + ν) = y ^ (2 * (j : ℝ) + 2 * ν + 1) := by
      rw [← rpow_add hy]; congr 1; ring
    rw [← hpow]
    ring
  have hsum_bound : ∀ᵐ y ∂volume.restrict (Ioi 0), Summable fun j ↦ bound j y := by
    filter_upwards [hlim_bound] with y hy using hy.summable
  have hbound_int : Integrable (fun y ↦ ∑' j, bound j y) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_rpow_mul_besselI_mul_exp_neg_mul_sq hx ht hν).congr ?_
    filter_upwards [hlim_bound] with y hy using hy.tsum_eq.symm
  have hlim : ∀ᵐ y ∂volume.restrict (Ioi 0),
      HasSum (fun j ↦ F j y) (y ^ (ν + 1) * besselJ ν (x * y) * exp (-t * y ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    refine (((hasSum_besselJ ν (x * y)).mul_left (y ^ (ν + 1))).mul_right
      (exp (-t * y ^ 2))).congr_fun fun j ↦ ?_
    dsimp [F]
    rw [show x * y / 2 = (x / 2) * y by ring, mul_rpow (half_pos hx).le hy.le]
    have hpow : y ^ (ν + 1) * y ^ (2 * (j : ℝ) + ν) = y ^ (2 * (j : ℝ) + 2 * ν + 1) := by
      rw [← rpow_add hy]; congr 1; ring
    rw [← hpow]
    ring
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    hsum_bound hbound_int hlim
  have hexp_sum : HasSum (fun j : ℕ ↦
      x ^ ν / (2 * t) ^ (ν + 1) * ((-x ^ 2 / (4 * t)) ^ j / (j.factorial : ℝ)))
      (x ^ ν / (2 * t) ^ (ν + 1) * exp (-x ^ 2 / (4 * t))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-x ^ 2 / (4 * t))
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  refine hdom.unique (hexp_sum.congr_fun fun j ↦ ?_)
  dsimp [F]
  rw [integral_const_mul, weber_term_integral ht hν j]
  have hterm : (-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + ν) /
      ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1)) *
      (t ^ (-((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2)) * (1 / 2) *
        Gamma ((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2)) =
      (-1 : ℝ) ^ j * ((x / 2) ^ (2 * (j : ℝ) + ν) /
        ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1)) *
        (t ^ (-((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2)) * (1 / 2) *
          Gamma ((2 * (j : ℝ) + 2 * ν + 1 + 1) / 2))) := by ring
  rw [hterm, weber_term_rpow_identity hx ht hν j,
    show -x ^ 2 / (4 * t) = (-1 : ℝ) * (x ^ 2 / (4 * t)) by ring, mul_pow]
  ring

end PaperLib.Real

/-! ### 2. Schläfli's `u`-integral substitution and the Gegenbauer–Sonine representation -/

namespace PaperLib.Complex

open _root_.Complex

private lemma real_exp_abs_le_two_mul_cosh (t : ℝ) : Real.exp |t| ≤ 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t)]
  · rw [abs_of_neg ht]; linarith [Real.exp_pos t]

private lemma integrable_real_exp_neg_abs : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Ioi 0) :=
    hpos.congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Iic 0) := by
    have hIci : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Ici 0) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_cexp_neg_mul_cosh_add_mul {x : ℝ} (hx : 0 < x) (μ : ℂ) :
    Integrable (fun t : ℝ ↦ exp (-(x : ℂ) * Real.cosh t + μ * t)) := by
  set a : ℝ := |μ.re| + 1
  have ha : 0 < a := by positivity
  set M : ℝ := Real.log (2 * a / x)
  have hexpM : (x / 2) * Real.exp M = a := by
    rw [Real.exp_log (by positivity)]; field_simp [hx.ne']
  refine (integrable_real_exp_neg_abs.const_mul
    (Real.exp (a * (M - 1)))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_exp, show (-(x : ℂ) * Real.cosh t + μ * t).re = -x * Real.cosh t + μ.re * t by simp]
  have hlin : a * (1 + |t| - M) ≤ x * Real.cosh t := by
    have h1 : 1 + (|t| - M) ≤ Real.exp (|t| - M) := by linarith [Real.add_one_le_exp (|t| - M)]
    have h2 : a * (1 + |t| - M) ≤ a * (Real.exp |t| / Real.exp M) := by
      rw [Real.exp_sub] at h1
      exact mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h3 : a * (Real.exp |t| / Real.exp M) = (x / 2) * Real.exp |t| := by
      rw [← hexpM]; field_simp [(Real.exp_pos M).ne']
    have h4 : (x / 2) * Real.exp |t| ≤ x * Real.cosh t := by
      nlinarith [real_exp_abs_le_two_mul_cosh t]
    linarith
  have hμ : μ.re * t ≤ |μ.re| * |t| := (le_abs_self (μ.re * t)).trans_eq (abs_mul μ.re t)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [a] at hlin ⊢; linarith)

/-- **Schläfli's `u`-integral representation** for complex order `μ : ℂ` and `0 < x`:
`∫ t in Ioi 0, exp (-x * cosh t) * cosh (μ * t) =`
`(1 / 2) * (x / 2) ^ (-μ) * ∫ u in Ioi 0, u ^ (μ - 1) * exp (-u - x ^ 2 / (4 * u))`. -/
theorem integral_cexp_neg_mul_cosh_eq_integral_rpow {x : ℝ} (hx : 0 < x) (μ : ℂ) :
    ∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t) =
      (1 / 2 : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-μ) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (μ - 1) *
          exp (-(u : ℂ) - ((x ^ 2 / (4 * u) : ℝ) : ℂ)) := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hx2_ne : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx2.ne'
  have hf_pos := integrable_cexp_neg_mul_cosh_add_mul hx μ
  have hf_neg := integrable_cexp_neg_mul_cosh_add_mul hx (-μ)
  have hneg_eq : (∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t + (-μ) * t)) =
      ∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t + μ * t) := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map measurable_neg.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Real.cosh_neg]; congr 1; push_cast; ring
  have hadd : (∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t + μ * t)) +
      (∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t + (-μ) * t)) =
      2 * ∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t) := by
    rw [← integral_add hf_pos hf_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [exp_add, exp_add, Complex.cosh]
    ring_nf
  have heven : (∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t)) =
      2 * ∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t) := by
    have hf : Integrable (fun t : ℝ ↦ exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t)) := by
      refine ((hf_pos.add hf_neg).const_mul (1 / 2 : ℂ)).congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [exp_add, exp_add, Complex.cosh]
      ring_nf
    have hsub_neg := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn
      (fun t : ℝ ↦ exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t))
    have himg_neg : (fun t : ℝ ↦ -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext u; simp only [mem_image, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ neg_lt_zero.mpr ht,
        fun hu ↦ ⟨-u, neg_pos.mpr hu, neg_neg u⟩⟩
    rw [himg_neg] at hsub_neg
    have hIic : (∫ t in Iic (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t)) =
        ∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t) := by
      rw [← setIntegral_congr_set Iio_ae_eq_Iic, hsub_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [abs_neg, abs_one, one_smul, Real.cosh_neg, ofReal_neg, mul_neg, cosh_neg]
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
      hIic, two_mul]
  have hhalf : ∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh (μ * t) =
      (1 / 2 : ℂ) * ∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t + μ * t) := by
    rw [hneg_eq, heven] at hadd
    linear_combination -hadd / 4
  have himg : (fun t : ℝ ↦ (x / 2) * Real.exp t) '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ mul_pos hx2 (Real.exp_pos t), fun hu ↦ ?_⟩
    refine ⟨Real.log (u / (x / 2)), ?_⟩
    rw [Real.exp_log (div_pos hu hx2), mul_div_cancel₀ _ hx2.ne']
  have hderiv : ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ (x / 2) * Real.exp s) ((x / 2) * Real.exp t) univ t :=
    fun t _ ↦ ((Real.hasDerivAt_exp t).const_mul (x / 2)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ (x / 2) * Real.exp t) univ :=
    fun _ _ _ _ h ↦ Real.exp_injective (mul_left_cancel₀ hx2.ne' h)
  have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
    (fun u : ℝ ↦ (u : ℂ) ^ (μ - 1) * exp (-(u : ℂ) - ((x ^ 2 / (4 * u) : ℝ) : ℂ)))
  rw [himg, setIntegral_univ] at hsub
  have hsub_eval : (∫ t : ℝ, |(x / 2) * Real.exp t| •
        ((((x / 2) * Real.exp t : ℝ) : ℂ) ^ (μ - 1) *
          exp (-(((x / 2) * Real.exp t : ℝ) : ℂ) -
            ((x ^ 2 / (4 * ((x / 2) * Real.exp t)) : ℝ) : ℂ)))) =
      ((x / 2 : ℝ) : ℂ) ^ μ * ∫ t : ℝ, exp (-(x : ℂ) * Real.cosh t + μ * t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.real_smul, abs_of_pos (mul_pos hx2 (Real.exp_pos t)), ofReal_mul,
      ofReal_mul_cpow hx2.le, ofReal_exp,
      ← ofReal_exp, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← ofReal_log (Real.exp_pos t).le, Real.log_exp, ofReal_exp]
    have hx_pow : ((x / 2 : ℝ) : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (μ - 1) = ((x / 2 : ℝ) : ℂ) ^ μ := by
      conv_rhs => rw [show μ = 1 + (μ - 1) by ring, cpow_add _ _ hx2_ne, cpow_one]
    have hexp_t : exp (t : ℂ) * exp ((t : ℂ) * (μ - 1)) = exp ((t : ℂ) * μ) := by
      rw [← exp_add]; congr 1; ring
    have hexp_cosh : -(((x / 2 : ℝ) : ℂ) * exp t) -
        ((x ^ 2 / (4 * ((x / 2) * Real.exp t)) : ℝ) : ℂ) = -(x : ℂ) * Real.cosh t := by
      have hreal : -(x / 2) * Real.exp t - x ^ 2 / (4 * ((x / 2) * Real.exp t)) =
          -x * Real.cosh t := by
        rw [Real.cosh_eq, Real.exp_neg]; field_simp [hx.ne', (Real.exp_pos t).ne']; ring
      have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      push_cast at hc ⊢
      linear_combination hc
    rw [hexp_cosh]
    calc ((x / 2 : ℝ) : ℂ) * exp t *
          (((x / 2 : ℝ) : ℂ) ^ (μ - 1) * exp ((t : ℂ) * (μ - 1)) * exp (-(x : ℂ) * Real.cosh t))
        = (((x / 2 : ℝ) : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (μ - 1)) *
            ((exp t * exp ((t : ℂ) * (μ - 1))) * exp (-(x : ℂ) * Real.cosh t)) := by ring
      _ = ((x / 2 : ℝ) : ℂ) ^ μ * exp (-(x : ℂ) * Real.cosh t + μ * t) := by
          rw [hx_pow, hexp_t, ← exp_add]; congr 2; ring
  rw [hhalf, hsub, hsub_eval, mul_assoc (1 / 2 : ℂ), ← mul_assoc (((x / 2 : ℝ) : ℂ) ^ (-μ)),
    ← cpow_add _ _ hx2_ne, neg_add_cancel, cpow_zero, one_mul]

private lemma gegenbauer_sonine_inner_t {x ν : ℝ} {ρ : ℂ} (hρ_re : 0 < ρ.re) (y : ℝ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
        ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ)) =
      Gamma ρ * ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ) *
        ((1 + y ^ 2 : ℝ) : ℂ) ^ (-ρ)) := by
  have hy1 : 0 < 1 + y ^ 2 := by positivity
  have harg : (((1 + y ^ 2 : ℝ) : ℂ)).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hy1.le]; exact Real.pi_pos.ne
  have hgam := integral_cpow_mul_exp_neg_mul_Ioi hρ_re hy1
  rw [one_div, inv_cpow _ _ harg, ← cpow_neg] at hgam
  rw [integral_mul_const, show (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 1) *
      exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ)))) =
      fun t : ℝ ↦ (t : ℂ) ^ (ρ - 1) * exp (-(((1 + y ^ 2 : ℝ) : ℂ) * (t : ℂ))) from
    funext fun t ↦ by ring_nf, hgam]
  ring

private lemma integrable_gegenbauer_sonine_prod {x ν : ℝ} {ρ : ℂ}
    (hx : 0 < x) (hν : -1 < ν) (hρ : ν + 3 / 2 < 2 * ρ.re) :
    Integrable
      (Function.uncurry fun t y : ℝ ↦
        (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
          ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hρ_re : 0 < ρ.re := by linarith
  have hmeas_bessel : AEStronglyMeasurable (fun y : ℝ ↦ Real.besselJ ν (x * y))
      (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ Real.besselJ ν (x * y)) (Ioi 0) :=
      fun y (hy : 0 < y) ↦ ((Real.hasDerivAt_besselJ ν (mul_pos hx hy)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hmeas_F : AEStronglyMeasurable
      (Function.uncurry fun t y : ℝ ↦
        (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
          ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : AEStronglyMeasurable
        (Function.uncurry fun t y : ℝ ↦
          (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
            (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    have h2 : AEStronglyMeasurable
        (Function.uncurry fun _ y : ℝ ↦ (Real.besselJ ν (x * y) : ℂ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (continuous_ofReal.measurable.comp_aemeasurable
        hmeas_bessel.aemeasurable).aestronglyMeasurable.comp_snd
    exact (h1.mul h2).congr (Eventually.of_forall fun ⟨t, y⟩ ↦ by
      simp only [Function.uncurry_apply_pair, Pi.mul_apply]; ring)
  rw [integrable_prod_iff hmeas_F]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hcont_y : ContinuousOn
        (fun y : ℝ ↦ Function.uncurry (fun t y : ℝ ↦
          (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
            ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ))) (t, y))
        (Ioi 0) := by
      simp only [Function.uncurry_apply_pair]
      refine ((continuousOn_const.mul (by fun_prop)).mul
        ((continuous_ofReal.continuousOn.cpow_const
          fun _ hy ↦ Or.inl (by simp [mem_Ioi.mp hy])).mul ?_))
      intro y (hy : 0 < y)
      exact continuous_ofReal.continuousAt.comp_continuousWithinAt
        (((Real.hasDerivAt_besselJ ν (mul_pos hx hy)).continuousAt.comp
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
    refine ((Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq hx ht hν).norm.const_mul
      (t ^ (ρ.re - 1) * Real.exp (-t))).mono' (hcont_y.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    dsimp only [Function.uncurry_apply_pair]
    rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht,
      norm_cpow_eq_rpow_re_of_pos hy, norm_exp, norm_real, Real.norm_eq_abs,
      sub_re, one_re, ofReal_re,
      show (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))).re = -t + -t * y ^ 2 by norm_cast; ring,
      Real.exp_add, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _),
      abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)
  · obtain ⟨C_sp, hC_sp_pos, hJ_sp⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all ν
    set c : ℝ := min 1 (ν + 1)
    have hc : 0 < c := lt_min zero_lt_one (by linarith)
    set x' : ℝ := x / Real.sqrt c
    have hx' : 0 < x' := div_pos hx (Real.sqrt_pos.mpr hc)
    have hG0 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hν2 : 0 < 2 * ν + 2 := by linarith
    set C_sp' : ℝ := max C_sp
      (max ((1 / 2 : ℝ) ^ ν) ((x / 2) ^ ν) / Real.Gamma (ν + 1) * Real.exp (1 / Real.sqrt c))
    have hC_sp' : 0 ≤ C_sp' := le_trans hC_sp_pos.le (le_max_left _ _)
    set C_sm : ℝ := (x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp x' / (2 * ν + 2)
    set C_lg : ℝ := C_sp' * x ^ (-(1 / 2 : ℝ)) * (1 / 2) * Real.Gamma ((ν + 3 / 2) / 2)
    set C_hi : ℝ := x ^ ν / (2 : ℝ) ^ (ν + 1) * Real.exp (x ^ 2 / 4)
    have hC_sm : 0 ≤ C_sm := by dsimp [C_sm]; positivity
    have hC_lg : 0 ≤ C_lg := by
      have hgam_lg : 0 < Real.Gamma ((ν + 3 / 2) / 2) := Real.Gamma_pos_of_pos (by linarith)
      dsimp [C_lg]; positivity
    have hC_hi : 0 ≤ C_hi := by dsimp [C_hi]; positivity
    have hIoc_int : IntegrableOn
        (fun t : ℝ ↦ C_sm * t ^ (ρ.re - 1) + C_lg * t ^ (ρ.re - 1 - (ν + 3 / 2) / 2))
        (Ioc 0 1) := by
      refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Ioc.symm
      refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith)).const_mul C_sm).add
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith)).const_mul C_lg)
    have hIoi_int : IntegrableOn
        (fun t : ℝ ↦ C_hi * (t ^ (ρ.re - ν - 2) * Real.exp (-t))) (Ioi 1) := by
      obtain ⟨m, hm⟩ := exists_nat_ge (ρ.re - ν - 2)
      have hm_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (m : ℝ)) (Ioi 0) := by
        simpa [add_sub_cancel_right] using
          Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
      refine ((hm_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C_hi).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht.le hm)
          (Real.exp_pos _).le).trans_eq (by ring))
        hC_hi
    have hdom_all : IntegrableOn
        (fun t : ℝ ↦ if t ≤ 1 then
          C_sm * t ^ (ρ.re - 1) + C_lg * t ^ (ρ.re - 1 - (ν + 3 / 2) / 2)
        else C_hi * (t ^ (ρ.re - ν - 2) * Real.exp (-t))) (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      refine IntegrableOn.union ?_ ?_
      · refine hIoc_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
        exact (ite_eq_left_iff.mpr fun hn ↦ absurd ht.2 hn).symm
      · refine hIoi_int.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
        exact (ite_eq_right_iff.mpr fun hle ↦ absurd ht (not_lt.mpr hle)).symm
    have houter_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ ∫ y in Ioi (0 : ℝ),
          ‖Function.uncurry (fun t y : ℝ ↦
            (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
              ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ))) (t, y)‖)
        (volume.restrict (Ioi 0)) :=
      hmeas_F.norm.integral_prod_right'
    refine hdom_all.mono' houter_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hnorm_inner : (∫ y in Ioi (0 : ℝ),
        ‖Function.uncurry (fun t y : ℝ ↦
          (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
            ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ))) (t, y)‖) =
        t ^ (ρ.re - 1) * Real.exp (-t) *
          ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      dsimp only [Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht,
        norm_cpow_eq_rpow_re_of_pos hy, norm_exp, norm_real, Real.norm_eq_abs,
        sub_re, one_re, ofReal_re,
        show (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))).re = -t + -t * y ^ 2 by norm_cast; ring,
        Real.exp_add]
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_inner]
    by_cases ht1 : t ≤ 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ht1 hn]
      have hsplit : (∫ y in Ioi (0 : ℝ),
          y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) =
          (∫ y in Ioc (0 : ℝ) 1,
            y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) +
          (∫ y in Ioi (1 : ℝ),
            y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) := by
        rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            ((IntegrableOn.congr_fun
              (Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq hx ht hν).norm
              (fun y (hy : 0 < y) ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _),
                  abs_of_pos (Real.exp_pos _)]) measurableSet_Ioi).mono_set
              Ioc_subset_Ioi_self)
            ((IntegrableOn.congr_fun
              (Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq hx ht hν).norm
              (fun y (hy : 0 < y) ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _),
                  abs_of_pos (Real.exp_pos _)]) measurableSet_Ioi).mono_set
              (Ioi_subset_Ioi zero_le_one))]
      have hpart1 : (∫ y in Ioc (0 : ℝ) 1,
          y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) ≤ C_sm := by
        have hdom1 : IntegrableOn
            (fun y : ℝ ↦ ((x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp x') * y ^ (2 * ν + 1))
            (Ioc 0 1) := by
          refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Ioc.symm
          exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
            (by linarith)).const_mul _
        have hle1 : (∫ y in Ioc (0 : ℝ) 1,
            y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) ≤
            ∫ y in Ioc (0 : ℝ) 1,
              ((x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp x') * y ^ (2 * ν + 1) := by
          refine setIntegral_mono_on
            ((IntegrableOn.congr_fun
              (Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq hx ht hν).norm
              (fun y (hy : 0 < y) ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _),
                  abs_of_pos (Real.exp_pos _)]) measurableSet_Ioi).mono_set
              Ioc_subset_Ioi_self)
            hdom1 measurableSet_Ioc fun y hy ↦ ?_
          have hy0 : 0 < y := hy.1
          have hy1 : y ≤ 1 := hy.2
          have hxy : 0 < x * y := mul_pos hx hy0
          have hI := (Real.abs_besselJ_le_besselI hν hxy.le).trans
            (Real.besselI_le_rpow_mul_exp hν hxy)
          have hpow : y ^ (ν + 1) * ((x * y / 2) ^ ν / Real.Gamma (ν + 1)) =
              ((x / 2) ^ ν / Real.Gamma (ν + 1)) * y ^ (2 * ν + 1) := by
            rw [show x * y / 2 = (x / 2) * y by ring, Real.mul_rpow (half_pos hx).le hy0.le,
              show y ^ (ν + 1) * ((x / 2) ^ ν * y ^ ν / Real.Gamma (ν + 1)) =
                ((x / 2) ^ ν / Real.Gamma (ν + 1)) * (y ^ (ν + 1) * y ^ ν) by ring,
              ← Real.rpow_add hy0, show ν + 1 + ν = 2 * ν + 1 by ring]
          have hxy_div : x * y / Real.sqrt c = x' * y := by dsimp [x']; ring
          calc y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)
              ≤ y ^ (ν + 1) * ((x * y / 2) ^ ν / Real.Gamma (ν + 1) *
                  Real.exp (x' * y)) * 1 := by
                rw [← hxy_div]
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hy0.le _))
                  (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))
                  (Real.exp_pos _).le (by positivity)
            _ ≤ ((x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp x') * y ^ (2 * ν + 1) := by
                rw [mul_one, ← mul_assoc, hpow]
                have hexp_le : Real.exp (x' * y) ≤ Real.exp x' :=
                  Real.exp_le_exp.mpr (by nlinarith)
                calc ((x / 2) ^ ν / Real.Gamma (ν + 1)) * y ^ (2 * ν + 1) * Real.exp (x' * y)
                    ≤ ((x / 2) ^ ν / Real.Gamma (ν + 1)) * y ^ (2 * ν + 1) * Real.exp x' := by
                      gcongr
                  _ = ((x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp x') * y ^ (2 * ν + 1) := by ring
        have heval1 : (∫ y in Ioc (0 : ℝ) 1,
            ((x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp x') * y ^ (2 * ν + 1)) = C_sm := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith : -1 < 2 * ν + 1)), Real.one_rpow,
            Real.zero_rpow (by linarith : 2 * ν + 1 + 1 ≠ 0), sub_zero]
          dsimp [C_sm]; ring
        exact hle1.trans_eq heval1
      have hpart2 : (∫ y in Ioi (1 : ℝ),
          y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) ≤
          C_lg * t ^ (-((ν + 3 / 2) / 2)) := by
        have hdom2 : IntegrableOn
            (fun y : ℝ ↦ (C_sp' * x ^ (-(1 / 2 : ℝ))) * (y ^ (ν + 1 / 2) * Real.exp (-t * y ^ 2)))
            (Ioi 0) := by
          refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := ν + 1 / 2) (b := t)
            (by linarith) two_pos ht).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi).const_mul _
          rw [Real.rpow_two]
        have hle2 : (∫ y in Ioi (1 : ℝ),
            y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) ≤
            ∫ y in Ioi (0 : ℝ),
              (C_sp' * x ^ (-(1 / 2 : ℝ))) * (y ^ (ν + 1 / 2) * Real.exp (-t * y ^ 2)) := by
          refine (setIntegral_mono_on
            ((IntegrableOn.congr_fun
              (Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq hx ht hν).norm
              (fun y (hy : 0 < y) ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _),
                  abs_of_pos (Real.exp_pos _)]) measurableSet_Ioi).mono_set
              (Ioi_subset_Ioi zero_le_one))
            (hdom2.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
            fun y (hy : 1 < y) ↦ ?_).trans
            (setIntegral_mono_set hdom2
              (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ by positivity)
              (Ioi_subset_Ioi zero_le_one).eventuallySubset)
          have hy0 : 0 < y := zero_lt_one.trans hy
          have hxy : 0 < x * y := mul_pos hx hy0
          have hJ : |Real.besselJ ν (x * y)| ≤ C_sp' * (x * y) ^ (-(1 / 2 : ℝ)) := by
            by_cases hxy1 : 1 ≤ x * y
            · exact (hJ_sp (x * y) hxy1).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            · push Not at hxy1
              have hxy_ge : x ≤ x * y := by nlinarith
              have hI := (Real.abs_besselJ_le_besselI hν hxy.le).trans
                (Real.besselI_le_rpow_mul_exp hν hxy)
              have hpow_max : (x * y / 2) ^ ν ≤ max ((1 / 2 : ℝ) ^ ν) ((x / 2) ^ ν) := by
                rcases le_or_gt 0 ν with hν0 | hν0
                · exact (Real.rpow_le_rpow (by positivity) (by linarith) hν0).trans
                    (le_max_left _ _)
                · exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hν0.le).trans
                    (le_max_right _ _)
              have hexp_1 : Real.exp (x * y / Real.sqrt c) ≤ Real.exp (1 / Real.sqrt c) := by
                refine Real.exp_le_exp.mpr ?_
                exact div_le_div_of_nonneg_right hxy1.le (Real.sqrt_nonneg c)
              have hrpow_ge1 : (1 : ℝ) ≤ (x * y) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_neg hxy.le, one_le_inv₀ (by positivity)]
                exact (Real.rpow_le_rpow hxy.le hxy1.le (by norm_num)).trans_eq (Real.one_rpow _)
              calc |Real.besselJ ν (x * y)|
                  ≤ (x * y / 2) ^ ν / Real.Gamma (ν + 1) *
                      Real.exp (x * y / Real.sqrt c) := hI
                _ ≤ max ((1 / 2 : ℝ) ^ ν) ((x / 2) ^ ν) / Real.Gamma (ν + 1) *
                      Real.exp (1 / Real.sqrt c) * 1 := by
                    rw [mul_one]
                    exact mul_le_mul (div_le_div_of_nonneg_right hpow_max hG0.le) hexp_1
                      (Real.exp_pos _).le (by positivity)
                _ ≤ C_sp' * (x * y) ^ (-(1 / 2 : ℝ)) :=
                    mul_le_mul (le_max_right _ _) hrpow_ge1 zero_le_one hC_sp'
          rw [Real.mul_rpow hx.le hy0.le] at hJ
          have hpow : y ^ (ν + 1) * y ^ (-(1 / 2 : ℝ)) = y ^ (ν + 1 / 2) := by
            rw [← Real.rpow_add hy0]; congr 1; ring
          calc y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)
              ≤ y ^ (ν + 1) * (C_sp' * (x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)))) *
                  Real.exp (-t * y ^ 2) := by gcongr
            _ = (C_sp' * x ^ (-(1 / 2 : ℝ))) * (y ^ (ν + 1) * y ^ (-(1 / 2 : ℝ))) *
                  Real.exp (-t * y ^ 2) := by ring
            _ = (C_sp' * x ^ (-(1 / 2 : ℝ))) * (y ^ (ν + 1 / 2) * Real.exp (-t * y ^ 2)) := by
                rw [hpow, mul_assoc]
        have heval2 : (∫ y in Ioi (0 : ℝ),
            (C_sp' * x ^ (-(1 / 2 : ℝ))) * (y ^ (ν + 1 / 2) * Real.exp (-t * y ^ 2))) =
            C_lg * t ^ (-((ν + 3 / 2) / 2)) := by
          rw [integral_const_mul]
          have hg := _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos
            (by linarith : -1 < ν + 1 / 2) ht
          have hcongr : (∫ y in Ioi (0 : ℝ), y ^ (ν + 1 / 2) * Real.exp (-t * y ^ 2)) =
              ∫ y in Ioi (0 : ℝ), y ^ (ν + 1 / 2) * Real.exp (-t * y ^ (2 : ℝ)) :=
            setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [Real.rpow_two]
          rw [hcongr, hg, show (ν + 1 / 2 + 1) / 2 = (ν + 3 / 2) / 2 by ring]
          dsimp [C_lg]; ring_nf
        exact hle2.trans_eq heval2
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpow_t : t ^ (ρ.re - 1) * t ^ (-((ν + 3 / 2) / 2)) =
          t ^ (ρ.re - 1 - (ν + 3 / 2) / 2) := by
        rw [← Real.rpow_add ht]; congr 1
      calc t ^ (ρ.re - 1) * Real.exp (-t) *
            ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)
          ≤ t ^ (ρ.re - 1) * 1 * (C_sm + C_lg * t ^ (-((ν + 3 / 2) / 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg ht.le _))
              (hsplit ▸ add_le_add hpart1 hpart2)
              (setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ by positivity)
              (mul_nonneg (Real.rpow_nonneg ht.le _) zero_le_one)
        _ = C_sm * t ^ (ρ.re - 1) + C_lg * (t ^ (ρ.re - 1) * t ^ (-((ν + 3 / 2) / 2))) := by ring
        _ = C_sm * t ^ (ρ.re - 1) + C_lg * t ^ (ρ.re - 1 - (ν + 3 / 2) / 2) := by rw [hpow_t]
    · push Not at ht1
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd ht1 (not_lt.mpr hle)]
      have hJ_int : (∫ y in Ioi (0 : ℝ),
          y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)) ≤
          ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * Real.besselI ν (x * y) * Real.exp (-t * y ^ 2) := by
        refine setIntegral_mono_on
          (IntegrableOn.congr_fun
            (Real.integrableOn_rpow_mul_besselJ_mul_exp_neg_mul_sq hx ht hν).norm
            (fun y (hy : 0 < y) ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _),
                abs_of_pos (Real.exp_pos _)]) measurableSet_Ioi)
          (Real.integrableOn_rpow_mul_besselI_mul_exp_neg_mul_sq hx ht hν)
          measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.abs_besselJ_le_besselI hν (mul_pos hx hy).le)
            (Real.rpow_nonneg hy.le _))
          (Real.exp_pos _).le
      rw [Real.integral_rpow_mul_besselI_mul_exp_neg_mul_sq hx ht hν] at hJ_int
      have hbound_hi : x ^ ν / (2 * t) ^ (ν + 1) * Real.exp (x ^ 2 / (4 * t)) ≤
          C_hi * t ^ (-(ν + 1)) := by
        rw [Real.mul_rpow zero_le_two ht.le, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg ht.le]
        have hexp_le : Real.exp (x ^ 2 / (4 * t)) ≤ Real.exp (x ^ 2 / 4) := by
          refine Real.exp_le_exp.mpr ?_
          rw [div_le_div_iff₀ (by positivity) zero_lt_four]
          nlinarith [sq_nonneg x]
        calc x ^ ν * (((2 : ℝ) ^ (ν + 1))⁻¹ * t ^ (-(ν + 1))) * Real.exp (x ^ 2 / (4 * t))
            ≤ x ^ ν * (((2 : ℝ) ^ (ν + 1))⁻¹ * t ^ (-(ν + 1))) * Real.exp (x ^ 2 / 4) := by
              gcongr
          _ = C_hi * t ^ (-(ν + 1)) := by dsimp [C_hi, div_eq_mul_inv]; ring
      have hpow_t : t ^ (ρ.re - 1) * t ^ (-(ν + 1)) = t ^ (ρ.re - ν - 2) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      calc t ^ (ρ.re - 1) * Real.exp (-t) *
            ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * |Real.besselJ ν (x * y)| * Real.exp (-t * y ^ 2)
          ≤ t ^ (ρ.re - 1) * Real.exp (-t) * (C_hi * t ^ (-(ν + 1))) :=
            mul_le_mul_of_nonneg_left (hJ_int.trans hbound_hi) (by positivity)
        _ = C_hi * ((t ^ (ρ.re - 1) * t ^ (-(ν + 1))) * Real.exp (-t)) := by ring
        _ = C_hi * (t ^ (ρ.re - ν - 2) * Real.exp (-t)) := by rw [hpow_t]

/-- Integrability on `(0, ∞)` of the Gegenbauer–Sonine integrand
`y ↦ (y : ℂ) ^ (ν + 1) * (Real.besselJ ν (x * y) : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-ρ)` for
`0 < x`, `-1 < ν`, and `ν + 3 / 2 < 2 * ρ.re`. -/
theorem integrableOn_gegenbauer_sonine {x ν : ℝ} {ρ : ℂ}
    (hx : 0 < x) (hν : -1 < ν) (hρ : ν + 3 / 2 < 2 * ρ.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ) *
      ((1 + y ^ 2 : ℝ) : ℂ) ^ (-ρ)) (Ioi 0) := by
  have hρ_re : 0 < ρ.re := by linarith
  have hG_ne : Gamma ρ ≠ 0 := Gamma_ne_zero_of_re_pos hρ_re
  have hprod := (integrable_gegenbauer_sonine_prod hx hν hρ).integral_prod_right
  have hdiv := hprod.div_const (Gamma ρ)
  refine hdiv.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  simp only [Function.uncurry_apply_pair]
  rw [gegenbauer_sonine_inner_t hρ_re y, mul_div_cancel_left₀ _ hG_ne]

/-- **Gegenbauer–Sonine integral representation**: for `0 < x`, `-1 < ν`, and
`ν + 3 / 2 < 2 * ρ.re`,
`∫ t in Ioi 0, exp (-x * cosh t) * cosh ((ν - ρ + 1) * t) =`
`(2 / x) ^ (ρ - 1) * Γ(ρ) * ∫ y in Ioi 0, y ^ (ν + 1) * J_ν(x * y) * (1 + y ^ 2) ^ (-ρ)`. -/
theorem integral_cexp_neg_mul_cosh_eq_gegenbauer_sonine {x ν : ℝ} {ρ : ℂ}
    (hx : 0 < x) (hν : -1 < ν) (hρ : ν + 3 / 2 < 2 * ρ.re) :
    ∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh ((ν - ρ + 1) * t) =
      (2 / (x : ℂ)) ^ (ρ - 1) * Gamma ρ *
        ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ) *
          ((1 + y ^ 2 : ℝ) : ℂ) ^ (-ρ) := by
  have hρ_re : 0 < ρ.re := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hx2 : 0 < x / 2 := half_pos hx
  have hx2_ne : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx2.ne'
  have hswap := integral_integral_swap (integrable_gegenbauer_sonine_prod hx hν hρ)
  have hlhs : (∫ y in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
        ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ))) =
      Gamma ρ * ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ) *
        ((1 + y ^ 2 : ℝ) : ℂ) ^ (-ρ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ gegenbauer_sonine_inner_t hρ_re y
  have hrhs_inner (t : ℝ) (ht : 0 < t) :
      (∫ y in Ioi (0 : ℝ),
        (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
          ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ))) =
      ((t : ℂ) ^ (ρ - 1) * exp (-(t : ℂ))) *
        ((x ^ ν / (2 * t) ^ (ν + 1) * Real.exp (-x ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    have hcongr : (∫ y in Ioi (0 : ℝ),
        (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
          ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ))) =
        ∫ y in Ioi (0 : ℝ), ((t : ℂ) ^ (ρ - 1) * exp (-(t : ℂ))) *
          ((y ^ (ν + 1) * Real.besselJ ν (x * y) * Real.exp (-t * y ^ 2) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have hy_pow : (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) = ((y ^ (ν + 1) : ℝ) : ℂ) :=
        (ofReal_cpow hy.le (ν + 1)).symm
      have hexp : exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) =
          exp (-(t : ℂ)) * ((Real.exp (-t * y ^ 2) : ℝ) : ℂ) := by
        rw [ofReal_exp, ← exp_add]; congr 1; push_cast; ring
      rw [hy_pow, hexp]
      push_cast
      ring
    rw [hcongr, integral_const_mul, integral_complex_ofReal,
      Real.integral_rpow_mul_besselJ_mul_exp_neg_mul_sq hx ht hν]
  have harg_x : (x : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne
  have harg_2 : (2 : ℂ).arg ≠ Real.pi := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg zero_le_two]
    exact Real.pi_pos.ne
  have h2x : (2 / (x : ℂ)) ^ (ρ - 1) = (2 : ℂ) ^ (ρ - 1) * (x : ℂ) ^ (1 - ρ) := by
    have hdiv : 2 / (x : ℂ) = ((2 * x⁻¹ : ℝ) : ℂ) := by push_cast; rw [div_eq_mul_inv]
    rw [hdiv, ofReal_mul, ofReal_mul_cpow zero_le_two, ofReal_inv,
      inv_cpow (x : ℂ) (ρ - 1) harg_x, ← cpow_neg]
    norm_num
  have h2x_comb : (2 : ℂ) ^ (ρ - 1) / (2 : ℂ) ^ ((ν : ℂ) + 1) *
      ((x : ℂ) ^ (1 - ρ) * (x : ℂ) ^ (ν : ℂ)) =
      (1 / 2 : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-((ρ - ν - 1))) := by
    rw [← cpow_sub _ _ two_ne_zero, ← cpow_add _ _ hx_ne,
      show (ρ - 1) - ((ν : ℂ) + 1) = -1 + (ρ - ν - 1) by ring, cpow_add _ _ two_ne_zero,
      cpow_neg_one, show -((ρ - ν - 1)) = ν - ρ + 1 by ring,
      show (1 - ρ) + (ν : ℂ) = ν - ρ + 1 by ring,
      show ((x / 2 : ℝ) : ℂ) = ((x * 2⁻¹ : ℝ) : ℂ) by ring_nf,
      ofReal_mul, ofReal_mul_cpow hx.le, ofReal_inv, ofReal_ofNat,
      inv_cpow (2 : ℂ) (ν - ρ + 1) harg_2, ← cpow_neg,
      show -(ν - ρ + 1) = ρ - ν - 1 by ring]
    ring
  have hrhs : (2 / (x : ℂ)) ^ (ρ - 1) * ∫ t in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
        ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ)) =
      (1 / 2 : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-(ρ - ν - 1)) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((ρ - ν - 1) - 1) *
          exp (-(t : ℂ) - ((x ^ 2 / (4 * t) : ℝ) : ℂ)) := by
    calc (2 / (x : ℂ)) ^ (ρ - 1) * ∫ t in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
            ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ))
        = ∫ t in Ioi (0 : ℝ), (2 / (x : ℂ)) ^ (ρ - 1) *
            ∫ y in Ioi (0 : ℝ), (t : ℂ) ^ (ρ - 1) * exp (-((t : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ))) *
              ((y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (Real.besselJ ν (x * y) : ℂ)) :=
          (integral_const_mul _ _).symm
      _ = ∫ t in Ioi (0 : ℝ), (1 / 2 : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-(ρ - ν - 1)) *
            ((t : ℂ) ^ ((ρ - ν - 1) - 1) * exp (-(t : ℂ) - ((x ^ 2 / (4 * t) : ℝ) : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
          have hx_pow : ((x ^ ν : ℝ) : ℂ) = (x : ℂ) ^ (ν : ℂ) := ofReal_cpow hx.le ν
          have h2t_pow : (((2 * t) ^ (ν + 1) : ℝ) : ℂ) =
              (2 : ℂ) ^ ((ν : ℂ) + 1) * (t : ℂ) ^ ((ν : ℂ) + 1) := by
            have h := ofReal_cpow (by positivity : 0 ≤ 2 * t) (ν + 1)
            push_cast at h
            rw [h, ← ofReal_ofNat, ofReal_mul_cpow zero_le_two]
          rw [hrhs_inner t ht, h2x, ofReal_mul, ofReal_div, hx_pow, h2t_pow, ofReal_exp]
          have ht_comb : (t : ℂ) ^ (ρ - 1) / (t : ℂ) ^ ((ν : ℂ) + 1) =
              (t : ℂ) ^ ((ρ - ν - 1) - 1) := by
            rw [← cpow_sub _ _ ht_ne]; congr 1; ring
          have hexp_comb : exp (-(t : ℂ)) * exp (((-x ^ 2 / (4 * t) : ℝ) : ℂ)) =
              exp (-(t : ℂ) - ((x ^ 2 / (4 * t) : ℝ) : ℂ)) := by
            rw [← exp_add]; congr 1; push_cast; ring
          calc (2 : ℂ) ^ (ρ - 1) * (x : ℂ) ^ (1 - ρ) *
                (((t : ℂ) ^ (ρ - 1) * exp (-(t : ℂ))) *
                  ((x : ℂ) ^ (ν : ℂ) / ((2 : ℂ) ^ ((ν : ℂ) + 1) * (t : ℂ) ^ ((ν : ℂ) + 1)) *
                    exp (((-x ^ 2 / (4 * t) : ℝ) : ℂ))))
              = ((2 : ℂ) ^ (ρ - 1) / (2 : ℂ) ^ ((ν : ℂ) + 1) *
                  ((x : ℂ) ^ (1 - ρ) * (x : ℂ) ^ (ν : ℂ))) *
                ((t : ℂ) ^ (ρ - 1) / (t : ℂ) ^ ((ν : ℂ) + 1)) *
                (exp (-(t : ℂ)) * exp (((-x ^ 2 / (4 * t) : ℝ) : ℂ))) := by ring
            _ = (1 / 2 : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-(ρ - ν - 1)) *
                ((t : ℂ) ^ ((ρ - ν - 1) - 1) * exp (-(t : ℂ) - ((x ^ 2 / (4 * t) : ℝ) : ℂ))) := by
                rw [h2x_comb, ht_comb, hexp_comb]; ring
      _ = _ := integral_const_mul _ _
  have hcos_symm : (∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh ((ν - ρ + 1) * t)) =
      ∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * Real.cosh t) * cosh ((ρ - ν - 1) * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show (ν - ρ + 1) * t = -((ρ - ν - 1) * t) by ring, cosh_neg]
  rw [hcos_symm, integral_cexp_neg_mul_cosh_eq_integral_rpow hx (ρ - ν - 1), ← hrhs, hswap,
    hlhs, mul_assoc]

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- **Gegenbauer–Sonine integral representation (real parameters)**: for `0 < x`, `-1 < ν`, and
`ν + 3 / 2 < 2 * ρ`,
`∫ t in Ioi 0, exp (-x * cosh t) * cosh ((ν - ρ + 1) * t) =`
`(2 / x) ^ (ρ - 1) * Γ(ρ) * ∫ y in Ioi 0, y ^ (ν + 1) * J_ν(x * y) * (1 + y ^ 2) ^ (-ρ)`. -/
theorem integral_exp_neg_mul_cosh_eq_gegenbauer_sonine {x ν ρ : ℝ}
    (hx : 0 < x) (hν : -1 < ν) (hρ : ν + 3 / 2 < 2 * ρ) :
    ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * cosh ((ν - ρ + 1) * t) =
      (2 / x) ^ (ρ - 1) * Gamma ρ *
        ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * besselJ ν (x * y) * (1 + y ^ 2) ^ (-ρ) := by
  have hρ_pos : 0 < ρ := by linarith
  have hc := congrArg Complex.re
    (Complex.integral_cexp_neg_mul_cosh_eq_gegenbauer_sonine (ρ := (ρ : ℂ)) hx hν
      (by simpa using hρ))
  have hlhs : (∫ t in Ioi (0 : ℝ),
      Complex.exp (-(x : ℂ) * cosh t) * Complex.cosh (((ν : ℂ) - (ρ : ℂ) + 1) * t)).re =
      ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * cosh ((ν - ρ + 1) * t) := by
    have hcongr : (∫ t in Ioi (0 : ℝ),
        Complex.exp (-(x : ℂ) * cosh t) * Complex.cosh (((ν : ℂ) - (ρ : ℂ) + 1) * t)) =
        ∫ t in Ioi (0 : ℝ), ((exp (-x * cosh t) * cosh ((ν - ρ + 1) * t) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [Complex.ofReal_exp, Complex.ofReal_cosh]
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  have hrhs : ((2 / (x : ℂ)) ^ ((ρ : ℂ) - 1) * Complex.Gamma ρ *
      ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (besselJ ν (x * y) : ℂ) *
        ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(ρ : ℂ))).re =
      (2 / x) ^ (ρ - 1) * Gamma ρ *
        ∫ y in Ioi (0 : ℝ), y ^ (ν + 1) * besselJ ν (x * y) * (1 + y ^ 2) ^ (-ρ) := by
    have hpref : (2 / (x : ℂ)) ^ ((ρ : ℂ) - 1) * Complex.Gamma ρ =
        (((2 / x) ^ (ρ - 1) * Gamma ρ : ℝ) : ℂ) := by
      have h2x : (2 / (x : ℂ)) ^ ((ρ : ℂ) - 1) = (((2 / x) ^ (ρ - 1) : ℝ) : ℂ) := by
        have h := (Complex.ofReal_cpow (by positivity : 0 ≤ 2 / x) (ρ - 1)).symm
        push_cast at h ⊢; exact h
      rw [h2x, Complex.Gamma_ofReal, ← Complex.ofReal_mul]
    have hint : (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) * (besselJ ν (x * y) : ℂ) *
        ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(ρ : ℂ))) =
        ∫ y in Ioi (0 : ℝ), ((y ^ (ν + 1) * besselJ ν (x * y) * (1 + y ^ 2) ^ (-ρ) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have hy_pow : (y : ℂ) ^ ((ν + 1 : ℝ) : ℂ) = ((y ^ (ν + 1) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow hy.le (ν + 1)).symm
      have h1y_pow : ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(ρ : ℂ)) = (((1 + y ^ 2) ^ (-ρ) : ℝ) : ℂ) := by
        have h := (Complex.ofReal_cpow (by positivity : 0 ≤ 1 + y ^ 2) (-ρ)).symm
        push_cast at h ⊢; exact h
      rw [hy_pow, h1y_pow]
      push_cast; rfl
    rw [hpref, hint, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hc
  exact hc

end PaperLib.Real

end
