module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Basic
public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import PaperLib.NumberTheory.Transcendental.BakerAuxiliary
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.NumberTheory.Height.House
import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Field

/-!
# Inductive Extrapolation for Baker's Theorem

This module carries out the inductive extrapolation step of Baker's qualitative proof of the
inhomogeneous theorem on linear forms in logarithms, combining:

- the auxiliary function and Siegel construction from
  `PaperLib.NumberTheory.Transcendental.BakerAuxiliary`,
- Schwarz's lemma (`TauCeti.norm_le_mul_three_mul_div_pow`),
- Liouville's inequality (`NumberField.one_le_norm_mul_house_pow`), and
- the confluent Vandermonde non-vanishing contradiction (`Complex.bakerVal_eq_zero_contradiction`).

## Main declarations

- `Complex.baker_linear_relation_false`: a $\mathbb{Q}$-linearly independent tuple
  $\ell : \mathrm{Fin}\,(m + 1) \to \mathbb{C}$ in `TauCeti.algebraicLogs` cannot satisfy an
  algebraic linear relation $\ell_0 = \beta_0 + \sum_{j=0}^{m-1} \beta_j \ell_{j+1}$.
-/

public section

open Finset Metric

namespace Complex

private lemma one_le_log_of_three_le {h : ℕ} (hh : 3 ≤ h) : 1 ≤ Real.log (h : ℝ) := by
  have hexp3 : Real.exp 1 ≤ (h : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h3 : (3 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (h : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp3

private lemma log_le_two_mul_sqrt {h : ℕ} (hh : 1 ≤ h) : Real.log (h : ℝ) ≤ 2 * √(h : ℝ) := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hspos : 0 < √(h : ℝ) := Real.sqrt_pos.mpr hpos
  have h1 : Real.log (√(h : ℝ)) ≤ √(h : ℝ) - 1 := Real.log_le_sub_one_of_pos hspos
  have h2 : Real.log (h : ℝ) = 2 * Real.log (√(h : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hpos.le]
    rw [Real.log_pow]
    norm_num
  linarith

private lemma pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (a : ℕ) :
    x ^ a = Real.exp ((a : ℝ) * Real.log x) := by
  rw [Real.exp_natCast_mul, Real.exp_log hx]

private lemma inv_three_le_exp_neg_one : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos 1) hexp3.le

private lemma two_mul_L_le {n h : ℕ} (hh3 : 3 ≤ h) :
    (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ≤ (h : ℝ) ^ (2 * n + 4) := by
  have h2h : (2 : ℝ) ≤ h := by exact_mod_cast (by omega : 2 ≤ h)
  push_cast
  calc (2 : ℝ) * (h : ℝ) ^ (2 * n + 3)
      ≤ (h : ℝ) * (h : ℝ) ^ (2 * n + 3) := mul_le_mul_of_nonneg_right h2h (by positivity)
    _ = (h : ℝ) ^ (2 * n + 4) := by rw [← pow_succ']

private lemma L_add_one_le {n h : ℕ} (hh3 : 3 ≤ h) :
    ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ≤ (h : ℝ) ^ (2 * n + 4) := by
  have h1 : (1 : ℝ) ≤ (h ^ (2 * n + 3) : ℕ) := by
    exact_mod_cast Nat.one_le_pow (2 * n + 3) h (by omega)
  have h2 : (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ≤ (h : ℝ) ^ (2 * n + 4) := two_mul_L_le hh3
  linarith

/-- Cardinality condition for applying Siegel's lemma in `BakerAuxiliary`. -/
private lemma baker_siegel_card_le {n d Jmax h : ℕ} (hh1 : 1 ≤ h)
    (hh_siegel : 2 * d * 2 ^ (n * (Jmax + 1)) ≤ h) :
    2 * (d * ((2 ^ Jmax * h ^ (2 * n + 5) + 1) ^ n * h)) ≤ (h ^ (2 * n + 3) + 1) ^ (n + 1) := by
  have hk0_pos : 1 ≤ 2 ^ Jmax * h ^ (2 * n + 5) :=
    Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hh1 _)
  have hk0_succ : 2 ^ Jmax * h ^ (2 * n + 5) + 1 ≤ 2 ^ (Jmax + 1) * h ^ (2 * n + 5) := by
    calc 2 ^ Jmax * h ^ (2 * n + 5) + 1
        ≤ 2 * (2 ^ Jmax * h ^ (2 * n + 5)) := by omega
      _ = 2 ^ (Jmax + 1) * h ^ (2 * n + 5) := by ring
  have hpow_k : (2 ^ Jmax * h ^ (2 * n + 5) + 1) ^ n ≤
      2 ^ (n * (Jmax + 1)) * h ^ (n * (2 * n + 5)) := by
    calc (2 ^ Jmax * h ^ (2 * n + 5) + 1) ^ n
        ≤ (2 ^ (Jmax + 1) * h ^ (2 * n + 5)) ^ n := Nat.pow_le_pow_left hk0_succ n
      _ = 2 ^ (n * (Jmax + 1)) * h ^ (n * (2 * n + 5)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (Jmax + 1) n, mul_comm (2 * n + 5) n]
  have hh_sq : h ≤ h ^ 2 := by nlinarith
  have hexp : 2 + (n * (2 * n + 5) + 1) = (2 * n + 3) * (n + 1) := by ring
  calc 2 * (d * ((2 ^ Jmax * h ^ (2 * n + 5) + 1) ^ n * h))
      ≤ 2 * (d * (2 ^ (n * (Jmax + 1)) * h ^ (n * (2 * n + 5)) * h)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d (Nat.mul_le_mul_right h hpow_k))
    _ = (2 * d * 2 ^ (n * (Jmax + 1))) * h ^ (n * (2 * n + 5) + 1) := by rw [pow_succ]; ring
    _ ≤ h ^ 2 * h ^ (n * (2 * n + 5) + 1) := Nat.mul_le_mul_right _ (hh_siegel.trans hh_sq)
    _ = h ^ ((2 * n + 3) * (n + 1)) := by rw [← pow_add, hexp]
    _ = (h ^ (2 * n + 3)) ^ (n + 1) := by rw [pow_mul]
    _ ≤ (h ^ (2 * n + 3) + 1) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _

/-- Exponential upper bound on the Siegel coefficient height parameter `P`. -/
private lemma baker_P_le_exp {n Jmax h : ℕ} {H : ℝ} (hh3 : 3 ≤ h) (hH1 : 1 ≤ H) :
    3 * ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) *
      ((2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ (n * (2 ^ Jmax * h ^ (2 * n + 5))) *
        (h : ℝ) ^ (h ^ (2 * n + 3)) *
        H ^ (n * (2 ^ Jmax * h ^ (2 * n + 5)) + n * (h ^ (2 * n + 3)) * h)) ≤
      Real.exp ((((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) +
          (2 * n + 4) * (n : ℝ) * (2 : ℝ) ^ Jmax + 1 +
          (n : ℝ) * ((2 : ℝ) ^ Jmax + 1) * Real.log H) *
        (h : ℝ) ^ (2 * n + 5) * Real.log (h : ℝ)) := by
  have hhr3 : (3 : ℝ) ≤ h := by exact_mod_cast hh3
  have hhr1 : (1 : ℝ) ≤ h := by linarith
  have hhr_pos : (0 : ℝ) < h := by linarith
  have hlog1 : 1 ≤ Real.log (h : ℝ) := one_le_log_of_three_le hh3
  have hlogH_nn : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hpow_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ (2 * n + 5) := one_le_pow₀ hhr1
  have hL1_le : ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ≤ (h : ℝ) ^ (2 * n + 4) := L_add_one_le hh3
  have h2L_le : (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ≤ (h : ℝ) ^ (2 * n + 4) := two_mul_L_le hh3
  have hf1 : 3 * ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) ≤
      Real.exp (((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + 5) *
        Real.log (h : ℝ)) := by
    calc 3 * ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1)
        ≤ (h : ℝ) * ((h : ℝ) ^ (2 * n + 4)) ^ (n + 1) :=
          mul_le_mul hhr3 (pow_le_pow_left₀ (by positivity) hL1_le _) (by positivity) hhr_pos.le
      _ = (h : ℝ) ^ (1 + (2 * n + 4) * (n + 1)) := by rw [← pow_mul, pow_add, pow_one]
      _ = Real.exp (((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) * Real.log (h : ℝ)) :=
          pow_eq_exp_mul_log hhr_pos _
      _ ≤ Real.exp (((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + 5) *
            Real.log (h : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : ((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) * 1 ≤
              ((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + 5) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
          have h2 : ((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) ≤
              ((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + 5) := by linarith
          exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hf2 : (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ (n * (2 ^ Jmax * h ^ (2 * n + 5))) ≤
      Real.exp (((2 * n + 4) * (n : ℝ) * (2 : ℝ) ^ Jmax) * (h : ℝ) ^ (2 * n + 5) *
        Real.log (h : ℝ)) := by
    calc (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ (n * (2 ^ Jmax * h ^ (2 * n + 5)))
        ≤ ((h : ℝ) ^ (2 * n + 4)) ^ (n * (2 ^ Jmax * h ^ (2 * n + 5))) :=
          pow_le_pow_left₀ (by positivity) h2L_le _
      _ = (h : ℝ) ^ ((2 * n + 4) * (n * (2 ^ Jmax * h ^ (2 * n + 5)))) := by rw [← pow_mul]
      _ = Real.exp ((((2 * n + 4) * (n * (2 ^ Jmax * h ^ (2 * n + 5))) : ℕ) : ℝ) *
            Real.log (h : ℝ)) := pow_eq_exp_mul_log hhr_pos _
      _ = Real.exp (((2 * n + 4) * (n : ℝ) * (2 : ℝ) ^ Jmax) * (h : ℝ) ^ (2 * n + 5) *
            Real.log (h : ℝ)) := by
          congr 1; push_cast; ring
  have hf3 : (h : ℝ) ^ (h ^ (2 * n + 3)) ≤
      Real.exp ((1 : ℝ) * (h : ℝ) ^ (2 * n + 5) * Real.log (h : ℝ)) := by
    rw [pow_eq_exp_mul_log hhr_pos]
    refine Real.exp_le_exp.mpr ?_
    have hLh : ((h ^ (2 * n + 3) : ℕ) : ℝ) ≤ (h : ℝ) ^ (2 * n + 5) := by
      push_cast
      exact pow_le_pow_right₀ hhr1 (by omega)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hLh (by linarith)
  have hf4 : H ^ (n * (2 ^ Jmax * h ^ (2 * n + 5)) + n * (h ^ (2 * n + 3)) * h) ≤
      Real.exp (((n : ℝ) * ((2 : ℝ) ^ Jmax + 1) * Real.log H) * (h : ℝ) ^ (2 * n + 5) *
        Real.log (h : ℝ)) := by
    rw [pow_eq_exp_mul_log (by linarith : (0 : ℝ) < H)]
    refine Real.exp_le_exp.mpr ?_
    have hLh : (h : ℝ) ^ (2 * n + 3) * (h : ℝ) ≤ (h : ℝ) ^ (2 * n + 5) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hhr1 (by omega)
    have hsum_le : ((n * (2 ^ Jmax * h ^ (2 * n + 5)) + n * (h ^ (2 * n + 3)) * h : ℕ) : ℝ) ≤
        ((n : ℝ) * ((2 : ℝ) ^ Jmax + 1)) * (h : ℝ) ^ (2 * n + 5) := by
      push_cast
      have hterm : (n : ℝ) * ((h : ℝ) ^ (2 * n + 3) * (h : ℝ)) ≤
          (n : ℝ) * (h : ℝ) ^ (2 * n + 5) := mul_le_mul_of_nonneg_left hLh (by positivity)
      linarith
    have h1 : ((n * (2 ^ Jmax * h ^ (2 * n + 5)) + n * (h ^ (2 * n + 3)) * h : ℕ) : ℝ) *
        Real.log H ≤ ((n : ℝ) * ((2 : ℝ) ^ Jmax + 1) * Real.log H) * (h : ℝ) ^ (2 * n + 5) := by
      calc _ ≤ ((n : ℝ) * ((2 : ℝ) ^ Jmax + 1)) * (h : ℝ) ^ (2 * n + 5) * Real.log H :=
            mul_le_mul_of_nonneg_right hsum_le hlogH_nn
        _ = ((n : ℝ) * ((2 : ℝ) ^ Jmax + 1) * Real.log H) * (h : ℝ) ^ (2 * n + 5) := by ring
    have h2 : ((n : ℝ) * ((2 : ℝ) ^ Jmax + 1) * Real.log H) * (h : ℝ) ^ (2 * n + 5) * 1 ≤
        ((n : ℝ) * ((2 : ℝ) ^ Jmax + 1) * Real.log H) * (h : ℝ) ^ (2 * n + 5) *
          Real.log (h : ℝ) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
    linarith
  have hm1 : (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ (n * (2 ^ Jmax * h ^ (2 * n + 5))) *
      (h : ℝ) ^ (h ^ (2 * n + 3)) *
      H ^ (n * (2 ^ Jmax * h ^ (2 * n + 5)) + n * (h ^ (2 * n + 3)) * h) ≤
      Real.exp (((2 * n + 4) * (n : ℝ) * (2 : ℝ) ^ Jmax) * (h : ℝ) ^ (2 * n + 5) *
        Real.log (h : ℝ)) *
      Real.exp ((1 : ℝ) * (h : ℝ) ^ (2 * n + 5) * Real.log (h : ℝ)) *
      Real.exp (((n : ℝ) * ((2 : ℝ) ^ Jmax + 1) * Real.log H) * (h : ℝ) ^ (2 * n + 5) *
        Real.log (h : ℝ)) := by
    gcongr
  have hprod := mul_le_mul hf1 hm1 (by positivity) (Real.exp_pos _).le
  refine hprod.trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma baker_H_pow_Nden_le {n Jmax J h : ℕ} {H : ℝ} (hh3 : 3 ≤ h) (hH1 : 1 ≤ H) :
    H ^ (2 ^ Jmax * h ^ (2 * n + 5) + n * h ^ (2 * n + 3) * h ^ (J + 2)) ≤
      Real.exp ((((2 : ℝ) ^ Jmax + n) * Real.log H) *
        ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) := by
  have hhr1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hlog1 : 1 ≤ Real.log (h : ℝ) := one_le_log_of_three_le hh3
  have hlogH_nn : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hpow_J : (h : ℝ) ^ (2 * n + 5) ≤ (h : ℝ) ^ (2 * n + J + 5) :=
    pow_le_pow_right₀ hhr1 (by omega)
  rw [pow_eq_exp_mul_log (by linarith : (0 : ℝ) < H)]
  refine Real.exp_le_exp.mpr ?_
  have hN_le : ((2 ^ Jmax * h ^ (2 * n + 5) + n * h ^ (2 * n + 3) * h ^ (J + 2) : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ Jmax + n) * (h : ℝ) ^ (2 * n + J + 5) := by
    push_cast
    have hmul : (h : ℝ) ^ (2 * n + 3) * (h : ℝ) ^ (J + 2) = (h : ℝ) ^ (2 * n + J + 5) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (2 : ℝ) ^ Jmax * (h : ℝ) ^ (2 * n + 5) ≤
        (2 : ℝ) ^ Jmax * (h : ℝ) ^ (2 * n + J + 5) :=
      mul_le_mul_of_nonneg_left hpow_J (by positivity)
    have h2 : (n : ℝ) * (h : ℝ) ^ (2 * n + 3) * (h : ℝ) ^ (J + 2) =
        (n : ℝ) * (h : ℝ) ^ (2 * n + J + 5) := by rw [mul_assoc, hmul]
    linarith
  have h1 : ((2 ^ Jmax * h ^ (2 * n + 5) + n * h ^ (2 * n + 3) * h ^ (J + 2) : ℕ) : ℝ) *
      Real.log H ≤ ((2 : ℝ) ^ Jmax + n) * Real.log H * (h : ℝ) ^ (2 * n + J + 5) := by
    calc _ ≤ ((2 : ℝ) ^ Jmax + n) * (h : ℝ) ^ (2 * n + J + 5) * Real.log H :=
          mul_le_mul_of_nonneg_right hN_le hlogH_nn
      _ = ((2 : ℝ) ^ Jmax + n) * Real.log H * (h : ℝ) ^ (2 * n + J + 5) := by ring
  have h2 : ((2 : ℝ) ^ Jmax + n) * Real.log H * (h : ℝ) ^ (2 * n + J + 5) * 1 ≤
      ((2 : ℝ) ^ Jmax + n) * Real.log H * (h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ) :=
    mul_le_mul_of_nonneg_left hlog1 (by positivity)
  linarith

private lemma baker_L1_pow_le {n J h : ℕ} (hh3 : 3 ≤ h) :
    ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) ≤
      Real.exp ((((2 * n + 4) * (n + 1) : ℕ) : ℝ) *
        ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) := by
  have hhr1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hhr_pos : (0 : ℝ) < h := by linarith
  have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hhr1
  have h1_le_J : (1 : ℝ) ≤ (h : ℝ) ^ (2 * n + J + 5) := one_le_pow₀ hhr1
  calc ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1)
      ≤ ((h : ℝ) ^ (2 * n + 4)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (L_add_one_le hh3) _
    _ = (h : ℝ) ^ ((2 * n + 4) * (n + 1)) := by rw [← pow_mul]
    _ = Real.exp ((((2 * n + 4) * (n + 1) : ℕ) : ℝ) * Real.log (h : ℝ)) :=
        pow_eq_exp_mul_log hhr_pos _
    _ ≤ Real.exp ((((2 * n + 4) * (n + 1) : ℕ) : ℝ) *
          ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (((2 * n + 4) * (n + 1) : ℕ) : ℝ) * 1 ≤
            (((2 * n + 4) * (n + 1) : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + J + 5) :=
          mul_le_mul_of_nonneg_left h1_le_J (by positivity)
        have h2 : (((2 * n + 4) * (n + 1) : ℕ) : ℝ) ≤
            (((2 * n + 4) * (n + 1) : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + J + 5) := by linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 hlog_nn

private lemma baker_twoL_pow_le {n Jmax J h sσ : ℕ} (hh3 : 3 ≤ h)
    (hsσ : sσ ≤ 2 ^ Jmax * h ^ (2 * n + 5)) :
    (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ sσ ≤
      Real.exp (((2 * n + 4) * (2 : ℝ) ^ Jmax) *
        ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) := by
  have hhr1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hhr_pos : (0 : ℝ) < h := by linarith
  have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hhr1
  have hpow_J : (h : ℝ) ^ (2 * n + 5) ≤ (h : ℝ) ^ (2 * n + J + 5) :=
    pow_le_pow_right₀ hhr1 (by omega)
  have h2L_ge1 : (1 : ℝ) ≤ 2 * (h ^ (2 * n + 3) : ℕ) := by
    have hL1 : (1 : ℝ) ≤ (h ^ (2 * n + 3) : ℕ) := by
      exact_mod_cast Nat.one_le_pow (2 * n + 3) h (by omega)
    linarith
  calc (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ sσ
      ≤ (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ (2 ^ Jmax * h ^ (2 * n + 5)) :=
        pow_le_pow_right₀ h2L_ge1 hsσ
    _ ≤ ((h : ℝ) ^ (2 * n + 4)) ^ (2 ^ Jmax * h ^ (2 * n + 5)) :=
        pow_le_pow_left₀ (by positivity) (two_mul_L_le hh3) _
    _ = (h : ℝ) ^ ((2 * n + 4) * (2 ^ Jmax * h ^ (2 * n + 5))) := by rw [← pow_mul]
    _ = Real.exp ((((2 * n + 4) * (2 ^ Jmax * h ^ (2 * n + 5)) : ℕ) : ℝ) * Real.log (h : ℝ)) :=
        pow_eq_exp_mul_log hhr_pos _
    _ ≤ Real.exp (((2 * n + 4) * (2 : ℝ) ^ Jmax) *
          ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have h1 : ((2 * n + 4) * (2 : ℝ) ^ Jmax) * (h : ℝ) ^ (2 * n + 5) ≤
            ((2 * n + 4) * (2 : ℝ) ^ Jmax) * (h : ℝ) ^ (2 * n + J + 5) :=
          mul_le_mul_of_nonneg_left hpow_J (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
        linarith

private lemma baker_base_pow_k0_le {n Jmax J h : ℕ} {X : ℝ} (hh3 : 3 ≤ h) (hX1 : 1 ≤ X) :
    X ^ (2 ^ Jmax * h ^ (2 * n + 5)) ≤
      Real.exp (((2 : ℝ) ^ Jmax * Real.log X) *
        ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) := by
  have hhr1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hlog1 : 1 ≤ Real.log (h : ℝ) := one_le_log_of_three_le hh3
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hpow_J : (h : ℝ) ^ (2 * n + 5) ≤ (h : ℝ) ^ (2 * n + J + 5) :=
    pow_le_pow_right₀ hhr1 (by omega)
  rw [pow_eq_exp_mul_log (by linarith : (0 : ℝ) < X)]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have h1 : ((2 : ℝ) ^ Jmax * Real.log X) * (h : ℝ) ^ (2 * n + 5) ≤
      ((2 : ℝ) ^ Jmax * Real.log X) * (h : ℝ) ^ (2 * n + J + 5) :=
    mul_le_mul_of_nonneg_left hpow_J (by positivity)
  have h2 : ((2 : ℝ) ^ Jmax * Real.log X) * (h : ℝ) ^ (2 * n + J + 5) * 1 ≤
      ((2 : ℝ) ^ Jmax * Real.log X) * (h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ) :=
    mul_le_mul_of_nonneg_left hlog1 (by positivity)
  linarith

/-- Analytic exponential upper bound at extrapolation stage `J < Jmax`. -/
private lemma baker_extrap_analytic_bound {n Jmax J h sσ : ℕ} {H B Binv C_P P : ℝ}
    (hh3 : 3 ≤ h) (hJlt : J < Jmax) (hH1 : 1 ≤ H) (hB1 : 1 ≤ B) (hBinv1 : 1 ≤ Binv)
    (hCP_nn : 0 ≤ C_P) (hP_nn : 0 ≤ P)
    (hP_exp : P ≤ Real.exp (C_P * (h : ℝ) ^ (2 * n + 5) * Real.log (h : ℝ)))
    (hsσ : sσ ≤ 2 ^ Jmax * h ^ (2 * n + 5)) :
    H ^ (2 ^ Jmax * h ^ (2 * n + 5) + n * h ^ (2 * n + 3) * h ^ (J + 2)) *
      Binv ^ (2 ^ Jmax * h ^ (2 * n + 5)) *
      (((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) * P *
        (2 * (h ^ (2 * n + 3) : ℕ) * B : ℝ) ^ sσ *
        (9 * (h ^ (J + 2) : ℕ) : ℝ) ^ (h ^ (2 * n + 3)) *
        Real.exp ((h ^ (2 * n + 3) : ℕ) * B * (9 * (h ^ (J + 2) : ℕ)))) *
      ((1 : ℝ) / 3) ^ (h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5))) ≤
    Real.exp ((((2 : ℝ) ^ Jmax + n) * Real.log H + (2 : ℝ) ^ Jmax * Real.log Binv +
        ((2 * n + 4) * (n + 1) : ℕ) + C_P + (2 * n + 4 + Real.log B) * (2 : ℝ) ^ Jmax +
        (Jmax + 3 : ℕ) + 9 * B) * ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ)) -
      (h : ℝ) ^ (2 * n + J + 6)) := by
  let Ebase : ℝ := (h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ)
  have hhr3 : (3 : ℝ) ≤ h := by exact_mod_cast hh3
  have hhr1 : (1 : ℝ) ≤ h := by linarith
  have hhr_pos : (0 : ℝ) < h := by linarith
  have hlog1 : 1 ≤ Real.log (h : ℝ) := one_le_log_of_three_le hh3
  have hlog_nn : 0 ≤ Real.log (h : ℝ) := by linarith
  have hpow_J : (h : ℝ) ^ (2 * n + 5) ≤ (h : ℝ) ^ (2 * n + J + 5) :=
    pow_le_pow_right₀ hhr1 (by omega)
  have hL_le_J : ((h ^ (2 * n + 3) : ℕ) : ℝ) ≤ (h : ℝ) ^ (2 * n + J + 5) := by
    push_cast
    exact pow_le_pow_right₀ hhr1 (by omega)
  have hHNden := baker_H_pow_Nden_le (n := n) (Jmax := Jmax) (J := J) hh3 hH1
  have hBinv_exp := baker_base_pow_k0_le (n := n) (Jmax := Jmax) (J := J) hh3 hBinv1
  have hL1_pow := baker_L1_pow_le (n := n) (J := J) hh3
  have hP_exp_J : P ≤ Real.exp (C_P * Ebase) := by
    refine hP_exp.trans (Real.exp_le_exp.mpr ?_)
    have h1 : C_P * (h : ℝ) ^ (2 * n + 5) ≤ C_P * (h : ℝ) ^ (2 * n + J + 5) :=
      mul_le_mul_of_nonneg_left hpow_J hCP_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
    simpa only [Ebase, mul_assoc] using h2
  have h2LB_exp : (2 * (h ^ (2 * n + 3) : ℕ) * B : ℝ) ^ sσ ≤
      Real.exp (((2 * n + 4 + Real.log B) * (2 : ℝ) ^ Jmax) * Ebase) := by
    rw [mul_pow]
    have h2L := baker_twoL_pow_le (J := J) hh3 hsσ
    have hBpow : B ^ sσ ≤ Real.exp (((2 : ℝ) ^ Jmax * Real.log B) * Ebase) :=
      (pow_le_pow_right₀ hB1 hsσ).trans (baker_base_pow_k0_le (n := n) (J := J) hh3 hB1)
    refine (mul_le_mul h2L hBpow (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hTL_exp : (9 * (h ^ (J + 2) : ℕ) : ℝ) ^ (h ^ (2 * n + 3)) ≤
      Real.exp (((Jmax + 3 : ℕ) : ℝ) * Ebase) := by
    have hT_le : (9 * (h ^ (J + 2) : ℕ) : ℝ) ≤ (h : ℝ) ^ (Jmax + 3) := by
      have h9 : (9 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
      push_cast
      calc (9 : ℝ) * (h : ℝ) ^ (J + 2)
          ≤ (h : ℝ) ^ 2 * (h : ℝ) ^ (J + 2) := mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = (h : ℝ) ^ (J + 4) := by rw [← pow_add]; congr 1; omega
        _ ≤ (h : ℝ) ^ (Jmax + 3) := pow_le_pow_right₀ hhr1 (by omega)
    calc (9 * (h ^ (J + 2) : ℕ) : ℝ) ^ (h ^ (2 * n + 3))
        ≤ ((h : ℝ) ^ (Jmax + 3)) ^ (h ^ (2 * n + 3)) :=
          pow_le_pow_left₀ (by positivity) hT_le _
      _ = (h : ℝ) ^ ((Jmax + 3) * h ^ (2 * n + 3)) := by rw [← pow_mul]
      _ = Real.exp ((((Jmax + 3) * h ^ (2 * n + 3) : ℕ) : ℝ) * Real.log (h : ℝ)) :=
          pow_eq_exp_mul_log hhr_pos _
      _ ≤ Real.exp (((Jmax + 3 : ℕ) : ℝ) * Ebase) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Nat.cast_mul]
          have h1 : ((Jmax + 3 : ℕ) : ℝ) * ((h ^ (2 * n + 3) : ℕ) : ℝ) ≤
              ((Jmax + 3 : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + J + 5) :=
            mul_le_mul_of_nonneg_left hL_le_J (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
          simpa only [Ebase, mul_assoc] using h2
  have hexp_LBT : Real.exp ((h ^ (2 * n + 3) : ℕ) * B * (9 * (h ^ (J + 2) : ℕ))) ≤
      Real.exp ((9 * B) * Ebase) := by
    refine Real.exp_le_exp.mpr ?_
    have heq : ((h ^ (2 * n + 3) : ℕ) : ℝ) * B * (9 * ((h ^ (J + 2) : ℕ) : ℝ)) =
        (9 * B) * (h : ℝ) ^ (2 * n + J + 5) := by
      push_cast
      have hmul : (h : ℝ) ^ (2 * n + 3) * (h : ℝ) ^ (J + 2) = (h : ℝ) ^ (2 * n + J + 5) := by
        rw [← pow_add]; congr 1; omega
      calc (h : ℝ) ^ (2 * n + 3) * B * (9 * (h : ℝ) ^ (J + 2))
          = (9 * B) * ((h : ℝ) ^ (2 * n + 3) * (h : ℝ) ^ (J + 2)) := by ring
        _ = (9 * B) * (h : ℝ) ^ (2 * n + J + 5) := by rw [hmul]
    rw [heq]
    have h1 : (9 * B) * (h : ℝ) ^ (2 * n + J + 5) * 1 ≤
        (9 * B) * (h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ) :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    simpa only [Ebase, mul_assoc, mul_one] using h1
  have hschwarz_exp :
      ((1 : ℝ) / 3) ^ (h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5))) ≤
        Real.exp (-((h : ℝ) ^ (2 * n + J + 6))) := by
    have hexp_ge : h ^ (2 * n + J + 6) ≤
        h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5)) := by
      have h2pow : 1 ≤ 2 ^ (Jmax - (J + 1)) := Nat.one_le_pow _ _ (by norm_num)
      calc h ^ (2 * n + J + 6)
          = h ^ (J + 1) * (1 * h ^ (2 * n + 5)) := by rw [one_mul, ← pow_add]; congr 1; omega
        _ ≤ h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2pow)
    calc ((1 : ℝ) / 3) ^ (h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5)))
        ≤ (Real.exp (-1)) ^ (h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5))) :=
          pow_le_pow_left₀ (by norm_num) inv_three_le_exp_neg_one _
      _ = Real.exp (-((h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5)) : ℕ) : ℝ)) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-((h : ℝ) ^ (2 * n + J + 6))) := by
          refine Real.exp_le_exp.mpr ?_
          have hle_r : (h : ℝ) ^ (2 * n + J + 6) ≤
              ((h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5)) : ℕ) : ℝ) := by
            exact_mod_cast hexp_ge
          linarith
  have hMan_exp : ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) * P *
      (2 * (h ^ (2 * n + 3) : ℕ) * B : ℝ) ^ sσ *
      (9 * (h ^ (J + 2) : ℕ) : ℝ) ^ (h ^ (2 * n + 3)) *
      Real.exp ((h ^ (2 * n + 3) : ℕ) * B * (9 * (h ^ (J + 2) : ℕ))) ≤
      Real.exp ((((2 * n + 4) * (n + 1) : ℕ) : ℝ) * Ebase) *
      Real.exp (C_P * Ebase) *
      Real.exp (((2 * n + 4 + Real.log B) * (2 : ℝ) ^ Jmax) * Ebase) *
      Real.exp (((Jmax + 3 : ℕ) : ℝ) * Ebase) *
      Real.exp ((9 * B) * Ebase) := by
    gcongr
  have htot : H ^ (2 ^ Jmax * h ^ (2 * n + 5) + n * h ^ (2 * n + 3) * h ^ (J + 2)) *
      Binv ^ (2 ^ Jmax * h ^ (2 * n + 5)) *
      (((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) * P *
        (2 * (h ^ (2 * n + 3) : ℕ) * B : ℝ) ^ sσ *
        (9 * (h ^ (J + 2) : ℕ) : ℝ) ^ (h ^ (2 * n + 3)) *
        Real.exp ((h ^ (2 * n + 3) : ℕ) * B * (9 * (h ^ (J + 2) : ℕ)))) *
      ((1 : ℝ) / 3) ^ (h ^ (J + 1) * (2 ^ (Jmax - (J + 1)) * h ^ (2 * n + 5))) ≤
      Real.exp ((((2 : ℝ) ^ Jmax + n) * Real.log H) * Ebase) *
      Real.exp (((2 : ℝ) ^ Jmax * Real.log Binv) * Ebase) *
      (Real.exp ((((2 * n + 4) * (n + 1) : ℕ) : ℝ) * Ebase) *
        Real.exp (C_P * Ebase) *
        Real.exp (((2 * n + 4 + Real.log B) * (2 : ℝ) ^ Jmax) * Ebase) *
        Real.exp (((Jmax + 3 : ℕ) : ℝ) * Ebase) *
        Real.exp ((9 * B) * Ebase)) *
      Real.exp (-((h : ℝ) ^ (2 * n + J + 6))) := by
    gcongr
  refine htot.trans_eq ?_
  repeat rw [← Real.exp_add]
  congr 1
  dsimp only [Ebase]
  ring

/-- House exponential upper bound at extrapolation stage `J < Jmax`. -/
private lemma baker_extrap_house_bound {n Jmax J h sσ l' : ℕ} {H C_P P : ℝ}
    (hh3 : 3 ≤ h) (hJlt : J < Jmax) (hH1 : 1 ≤ H) (hCP_nn : 0 ≤ C_P) (hP_nn : 0 ≤ P)
    (hP_exp : P ≤ Real.exp (C_P * (h : ℝ) ^ (2 * n + 5) * Real.log (h : ℝ)))
    (hsσ : sσ ≤ 2 ^ Jmax * h ^ (2 * n + 5)) (hl'2 : l' ≤ h ^ (J + 2)) :
    ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) * P *
      (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ sσ *
      (l' : ℝ) ^ (h ^ (2 * n + 3)) *
      H ^ (2 ^ Jmax * h ^ (2 * n + 5) + n * h ^ (2 * n + 3) * h ^ (J + 2)) ≤
    Real.exp ((((2 * n + 4) * (n + 1) : ℕ) + C_P + (2 * n + 4) * (2 : ℝ) ^ Jmax +
        (Jmax + 1 : ℕ) + ((2 : ℝ) ^ Jmax + n) * Real.log H) *
      ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) := by
  let Ebase : ℝ := (h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ)
  have hhr1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hhr_pos : (0 : ℝ) < h := by linarith
  have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hhr1
  have hpow_J : (h : ℝ) ^ (2 * n + 5) ≤ (h : ℝ) ^ (2 * n + J + 5) :=
    pow_le_pow_right₀ hhr1 (by omega)
  have hL_le_J : ((h ^ (2 * n + 3) : ℕ) : ℝ) ≤ (h : ℝ) ^ (2 * n + J + 5) := by
    push_cast
    exact pow_le_pow_right₀ hhr1 (by omega)
  have hL1_pow := baker_L1_pow_le (n := n) (J := J) hh3
  have h2L_pow := baker_twoL_pow_le (J := J) hh3 hsσ
  have hHNden := baker_H_pow_Nden_le (n := n) (Jmax := Jmax) (J := J) hh3 hH1
  have hP_exp_J : P ≤ Real.exp (C_P * Ebase) := by
    refine hP_exp.trans (Real.exp_le_exp.mpr ?_)
    have h1 : C_P * (h : ℝ) ^ (2 * n + 5) ≤ C_P * (h : ℝ) ^ (2 * n + J + 5) :=
      mul_le_mul_of_nonneg_left hpow_J hCP_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
    simpa only [Ebase, mul_assoc] using h2
  have hl'_pow : (l' : ℝ) ^ (h ^ (2 * n + 3)) ≤ Real.exp (((Jmax + 1 : ℕ) : ℝ) * Ebase) := by
    have hl'_le : (l' : ℝ) ≤ (h : ℝ) ^ (Jmax + 1) := by
      calc (l' : ℝ) ≤ ((h ^ (J + 2) : ℕ) : ℝ) := by exact_mod_cast hl'2
        _ = (h : ℝ) ^ (J + 2) := by push_cast; rfl
        _ ≤ (h : ℝ) ^ (Jmax + 1) := pow_le_pow_right₀ hhr1 (by omega)
    calc (l' : ℝ) ^ (h ^ (2 * n + 3))
        ≤ ((h : ℝ) ^ (Jmax + 1)) ^ (h ^ (2 * n + 3)) :=
          pow_le_pow_left₀ (by positivity) hl'_le _
      _ = (h : ℝ) ^ ((Jmax + 1) * h ^ (2 * n + 3)) := by rw [← pow_mul]
      _ = Real.exp ((((Jmax + 1) * h ^ (2 * n + 3) : ℕ) : ℝ) * Real.log (h : ℝ)) :=
          pow_eq_exp_mul_log hhr_pos _
      _ ≤ Real.exp (((Jmax + 1 : ℕ) : ℝ) * Ebase) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Nat.cast_mul]
          have h1 : ((Jmax + 1 : ℕ) : ℝ) * ((h ^ (2 * n + 3) : ℕ) : ℝ) ≤
              ((Jmax + 1 : ℕ) : ℝ) * (h : ℝ) ^ (2 * n + J + 5) :=
            mul_le_mul_of_nonneg_left hL_le_J (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
          simpa only [Ebase, mul_assoc] using h2
  have htot : ((h ^ (2 * n + 3) : ℕ) + 1 : ℝ) ^ (n + 1) * P *
      (2 * (h ^ (2 * n + 3) : ℕ) : ℝ) ^ sσ *
      (l' : ℝ) ^ (h ^ (2 * n + 3)) *
      H ^ (2 ^ Jmax * h ^ (2 * n + 5) + n * h ^ (2 * n + 3) * h ^ (J + 2)) ≤
      Real.exp ((((2 * n + 4) * (n + 1) : ℕ) : ℝ) * Ebase) *
      Real.exp (C_P * Ebase) *
      Real.exp (((2 * n + 4) * (2 : ℝ) ^ Jmax) * Ebase) *
      Real.exp (((Jmax + 1 : ℕ) : ℝ) * Ebase) *
      Real.exp ((((2 : ℝ) ^ Jmax + n) * Real.log H) * Ebase) := by
    gcongr
  refine htot.trans_eq ?_
  repeat rw [← Real.exp_add]
  congr 1
  dsimp only [Ebase]
  ring

/-- Liouville vanishing criterion: an algebraic integer whose image and house satisfy the
extrapolation exponential bounds must be zero. -/
private lemma baker_liouville_eq_zero {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {n J h : ℕ} {C_an C_alg : ℝ} {x : K} (hh1 : 1 ≤ h) (hx_int : IsIntegral ℤ x)
    (hCtot_nn : 0 ≤ C_an + (Module.finrank ℚ K - 1 : ℕ) * C_alg)
    (hh_gt : (2 * (C_an + (Module.finrank ℚ K - 1 : ℕ) * C_alg)) ^ 2 < (h : ℝ))
    (hφx : ‖φ x‖ ≤ Real.exp (C_an * ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ)) -
      (h : ℝ) ^ (2 * n + J + 6)))
    (hhouse : NumberField.house x ≤
      Real.exp (C_alg * ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ)))) :
    x = 0 := by
  by_contra hx_ne
  let d : ℕ := Module.finrank ℚ K
  let Ebase : ℝ := (h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ)
  let C_tot : ℝ := C_an + (d - 1 : ℕ) * C_alg
  have hhr_pos : (0 : ℝ) < h := by exact_mod_cast hh1
  have hliouv := NumberField.one_le_norm_mul_house_pow hx_int hx_ne φ
  have hhouse_pow : NumberField.house x ^ (d - 1) ≤
      Real.exp (((d - 1 : ℕ) : ℝ) * (C_alg * Ebase)) := by
    calc NumberField.house x ^ (d - 1)
        ≤ (Real.exp (C_alg * Ebase)) ^ (d - 1) :=
          pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse _
      _ = Real.exp (((d - 1 : ℕ) : ℝ) * (C_alg * Ebase)) := (Real.exp_natCast_mul _ _).symm
  have hprod_lt : ‖φ x‖ * NumberField.house x ^ (d - 1) < 1 := by
    calc ‖φ x‖ * NumberField.house x ^ (d - 1)
        ≤ Real.exp (C_an * Ebase - (h : ℝ) ^ (2 * n + J + 6)) *
            Real.exp (((d - 1 : ℕ) : ℝ) * (C_alg * Ebase)) :=
          mul_le_mul hφx hhouse_pow (pow_nonneg (NumberField.house_nonneg _) _)
            (Real.exp_pos _).le
      _ = Real.exp (C_tot * Ebase - (h : ℝ) ^ (2 * n + J + 6)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [C_tot]
          ring
      _ < 1 := by
          rw [Real.exp_lt_one_iff]
          have hsqrt_gt : 2 * C_tot < √(h : ℝ) := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * C_tot)]
            exact Real.sqrt_lt_sqrt (by positivity) hh_gt
          have hlog_lt : C_tot * Real.log (h : ℝ) < (h : ℝ) := by
            have h1 : C_tot * Real.log (h : ℝ) ≤ (2 * C_tot) * √(h : ℝ) := by
              have hle := log_le_two_mul_sqrt hh1
              have hmul := mul_le_mul_of_nonneg_left hle hCtot_nn
              linarith
            have h2 : (2 * C_tot) * √(h : ℝ) < √(h : ℝ) * √(h : ℝ) :=
              mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.mpr hhr_pos)
            rw [Real.mul_self_sqrt hhr_pos.le] at h2
            linarith
          have hpow_pos : (0 : ℝ) < (h : ℝ) ^ (2 * n + J + 5) := pow_pos hhr_pos _
          have hmul_lt : (C_tot * Real.log (h : ℝ)) * (h : ℝ) ^ (2 * n + J + 5) <
              (h : ℝ) * (h : ℝ) ^ (2 * n + J + 5) :=
            mul_lt_mul_of_pos_right hlog_lt hpow_pos
          have hpow_succ : (h : ℝ) * (h : ℝ) ^ (2 * n + J + 5) =
              (h : ℝ) ^ (2 * n + J + 6) := by rw [← pow_succ']
          dsimp only [Ebase]
          linarith
  linarith

/-- Core contradiction over an explicit number field `K` containing `exp ∘ ℓ`, `β₀`, and `β`. -/
private theorem baker_linear_relation_false_of_numberField
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {m : ℕ} {ℓ : Fin (m + 1) → ℂ} (hli : LinearIndependent ℚ ℓ)
    {β₀ : ℂ} (hβ₀ : IsAlgebraic ℚ β₀) {β : Fin m → ℂ}
    (hrel : ℓ 0 = β₀ + ∑ j : Fin m, β j * ℓ j.succ)
    (α : Fin (m + 1) → K) (β₀' : K) (β' : Fin m → K)
    (hα : ∀ i, φ (α i) = Complex.exp (ℓ i)) (hβ₀' : φ β₀' = β₀) (hβ' : ∀ j, φ (β' j) = β j) :
    False := by
  let n : ℕ := m + 1
  let d : ℕ := Module.finrank ℚ K
  let Jmax : ℕ := (n + 1) * (2 * n + 3) + 1
  let K0 : ℝ := (2 : ℝ) ^ Jmax
  obtain ⟨c₀, H, hc₀, hH1, hc₀H, hterm⟩ := exists_denom_house_bakerTerm α β₀' β'
  let B : ℝ := bakerRadius ℓ β₀ β
  have hB1 : 1 ≤ B := one_le_bakerRadius ℓ β₀ β
  let Binv : ℝ := 1 + ∑ j : Fin m, ‖ℓ j.succ‖⁻¹
  have hBinv1 : 1 ≤ Binv := by
    have hnn : 0 ≤ ∑ j : Fin m, ‖ℓ j.succ‖⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp only [Binv]
    linarith
  have hℓ_ne (i : Fin (m + 1)) : ℓ i ≠ 0 := hli.ne_zero i
  have hinv_le (j : Fin m) : ‖ℓ j.succ‖⁻¹ ≤ Binv := by
    have hle : ‖ℓ j.succ‖⁻¹ ≤ ∑ j' : Fin m, ‖ℓ j'.succ‖⁻¹ :=
      Finset.single_le_sum (f := fun j' : Fin m ↦ ‖ℓ j'.succ‖⁻¹)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    dsimp only [Binv]
    linarith
  have hlogH_nn : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogBinv_nn : 0 ≤ Real.log Binv := Real.log_nonneg hBinv1
  let C_P : ℝ := ((1 + (2 * n + 4) * (n + 1) : ℕ) : ℝ) +
    (2 * n + 4) * (n : ℝ) * K0 + 1 + (n : ℝ) * (K0 + 1) * Real.log H
  let C_an : ℝ := (K0 + n) * Real.log H + K0 * Real.log Binv +
    ((2 * n + 4) * (n + 1) : ℕ) + C_P + (2 * n + 4 + Real.log B) * K0 +
    (Jmax + 3 : ℕ) + 9 * B
  let C_alg : ℝ := ((2 * n + 4) * (n + 1) : ℕ) + C_P + (2 * n + 4) * K0 +
    (Jmax + 1 : ℕ) + (K0 + n) * Real.log H
  let C_tot : ℝ := C_an + (d - 1 : ℕ) * C_alg
  have hCP_nn : 0 ≤ C_P := by positivity
  have hCan_nn : 0 ≤ C_an := by positivity
  have hCalg_nn : 0 ≤ C_alg := by positivity
  have hCtot_nn : 0 ≤ C_tot := by positivity
  obtain ⟨h₀, hh₀⟩ := exists_nat_gt ((2 * C_tot) ^ 2)
  let h : ℕ := max (max 3 (2 ^ (n + 1))) (max (2 * d * 2 ^ (n * (Jmax + 1))) h₀)
  have hh3 : 3 ≤ h := (le_max_left 3 _).trans (le_max_left _ _)
  have hh1 : 1 ≤ h := by omega
  have hh_pow2 : 2 ^ (n + 1) ≤ h := (le_max_right 3 _).trans (le_max_left _ _)
  have hh_siegel : 2 * d * 2 ^ (n * (Jmax + 1)) ≤ h := (le_max_left _ _).trans (le_max_right _ _)
  have hh_real_gt : (2 * C_tot) ^ 2 < (h : ℝ) :=
    hh₀.trans_le (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)))
  let L : ℕ := h ^ (2 * n + 3)
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ hh1
  let k : ℕ → ℕ := fun J ↦ 2 ^ (Jmax - J) * h ^ (2 * n + 5)
  let hJ : ℕ → ℕ := fun J ↦ h ^ (J + 1)
  have hcard : 2 * (d * ((k 0 + 1) ^ n * h)) ≤ (L + 1) ^ (n + 1) :=
    baker_siegel_card_le hh1 hh_siegel
  obtain ⟨p, hp0, hp_zero, hp_bound⟩ :=
    exists_baker_aux_coeffs (m := m) (L := L) (k₀ := k 0) (h := h) hc₀ hH1 hterm hL1 hh1 hcard
  let P : ℝ := 3 * (L + 1 : ℝ) ^ (m + 2) *
    ((2 * L : ℝ) ^ ((m + 1) * k 0) * (h : ℝ) ^ L *
      H ^ ((m + 1) * k 0 + (m + 1) * L * h))
  have hP_nn : 0 ≤ P := by positivity
  have hP_exp : P ≤ Real.exp (C_P * (h : ℝ) ^ (2 * n + 5) * Real.log (h : ℝ)) :=
    baker_P_le_exp (n := n) (Jmax := Jmax) hh3 hH1
  -- Inductive extrapolation: for all `J ≤ Jmax`, `bakerVal` vanishes for `∑ σ ≤ k J`,
  -- `l ∈ [1, hJ J]`.
  have hextrap : ∀ J ≤ Jmax, ∀ σ : Fin (m + 1) → ℕ, ∑ i, σ i ≤ k J →
      ∀ l ∈ Finset.Icc 1 (hJ J), bakerVal α β₀' β' p σ l = 0 := by
    intro J hJle
    induction J with
    | zero =>
      intro σ hσ l hl
      refine hp_zero σ (fun i ↦ ?_) l (by simpa [hJ] using hl)
      exact (Finset.single_le_sum (f := fun i' ↦ σ i') (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hσ
    | succ J ih =>
      have hJlt : J < Jmax := hJle
      have hih := ih hJlt.le
      intro σ hσ l' hl'
      have hl'1 : 1 ≤ l' := (Finset.mem_Icc.mp hl').1
      have hl'2 : l' ≤ hJ (J + 1) := (Finset.mem_Icc.mp hl').2
      let f : ℂ → ℂ := fun w ↦ TauCeti.Baker.mDeriv σ (bakerAuxFun ℓ β₀ β p) (fun _ ↦ w)
      have hf_diff : Differentiable ℂ f :=
        (TauCeti.Baker.differentiable_mDeriv (differentiable_bakerAuxFun ℓ β₀ β p) σ).comp
          (differentiable_pi.mpr fun _ ↦ differentiable_id)
      have hf_anal : ∀ z : ℂ, AnalyticAt ℂ f z := fun z ↦ hf_diff.analyticAt z
      have hk_step : k J = 2 * k (J + 1) := by
        dsimp only [k]
        have hsub : Jmax - J = (Jmax - (J + 1)) + 1 := by omega
        rw [hsub, pow_succ', mul_assoc]
      have hk_le_k0 : k (J + 1) ≤ k 0 := by
        dsimp only [k]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
      have hσ_le_k0 : ∑ i, σ i ≤ k 0 := hσ.trans hk_le_k0
      have hzero_deriv : ∀ t < k (J + 1), ∀ l ∈ Finset.Icc 1 (hJ J),
          iteratedDeriv t f (l : ℂ) = 0 := by
        intro t ht l hl
        refine iteratedDeriv_comp_diag_eq_zero
          (TauCeti.Baker.differentiable_mDeriv (differentiable_bakerAuxFun ℓ β₀ β p) σ)
          fun τ hτ ↦ ?_
        rw [TauCeti.Baker.mDeriv_mDeriv (differentiable_bakerAuxFun ℓ β₀ β p),
          mDeriv_bakerAuxFun_diag_nat hrel]
        have hsum_le : ∑ i, (τ + σ) i ≤ k J := by
          rw [Finset.sum_congr rfl (fun i _ ↦ Pi.add_apply τ σ i), Finset.sum_add_distrib, hτ]
          omega
        have hval0 : bakerVal α β₀' β' p (τ + σ) l = 0 := hih (τ + σ) hsum_le l hl
        have hvalC : bakerVal (Complex.exp ∘ ℓ) β₀ β p (τ + σ) l = 0 := by
          have hmap := congrArg φ hval0
          rw [map_bakerVal, map_zero] at hmap
          have hαf : φ ∘ α = Complex.exp ∘ ℓ := funext hα
          have hβf : φ ∘ β' = β := funext hβ'
          rwa [hαf, hβ₀', hβf] at hmap
        rw [hvalC, mul_zero]
      -- Apply Schwarz's lemma on `R = hJ (J + 1)`, `T = 9 * R`.
      let R : ℝ := (hJ (J + 1) : ℝ)
      let T : ℝ := 9 * R
      have hR1 : 1 ≤ R := by
        dsimp only [R, hJ]
        exact_mod_cast Nat.one_le_pow _ _ hh1
      have hT1 : 1 ≤ T := by dsimp only [T]; linarith
      let s : Finset ℂ := (Finset.Icc 1 (hJ J)).image fun l : ℕ ↦ (l : ℂ)
      have hs_sub : (s : Set ℂ) ⊆ closedBall (0 : ℂ) R := by
        intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        rcases hz with ⟨l, hl, rfl⟩
        rw [mem_closedBall, dist_zero_right, Complex.norm_natCast]
        have h1 : l ≤ hJ J := (Finset.mem_Icc.mp hl).2
        have h2 : hJ J ≤ hJ (J + 1) := Nat.pow_le_pow_right hh1 (by omega)
        dsimp only [R]
        exact_mod_cast h1.trans h2
      have hk_ord : ∀ z ∈ s, ((k (J + 1) : ℕ) : ℕ∞) ≤ analyticOrderAt f z := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨l, hl, rfl⟩
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf_anal _)).mpr
          fun t ht ↦ hzero_deriv t ht l hl
      let Man : ℝ := (L + 1 : ℝ) ^ (m + 2) * P * (2 * L * B) ^ (∑ i, σ i) * T ^ L *
        Real.exp (L * B * T)
      have hM_sphere : ∀ w ∈ sphere (0 : ℂ) T, ‖f w‖ ≤ Man := by
        intro w hw
        rw [mem_sphere_zero_iff_norm] at hw
        exact norm_mDeriv_bakerAuxFun_diag_le hrel p hP_nn hp_bound hL1 hT1 σ hw.le
      have hl'_ball : (l' : ℂ) ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall, dist_zero_right, Complex.norm_natCast]
        dsimp only [R]
        exact_mod_cast hl'2
      have hschwarz := TauCeti.norm_le_mul_three_mul_div_pow
        (fun z _ ↦ hf_anal z) hk_ord hs_sub (by dsimp only [T]; linarith : 3 * R ≤ T)
        hM_sphere hl'_ball
      have hcard_s : s.card = hJ J := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]
      have hsum_k : ∑ _z ∈ s, k (J + 1) = hJ J * k (J + 1) := by
        rw [Finset.sum_const, hcard_s, smul_eq_mul]
      have hratio : 3 * R / T = 1 / 3 := by
        dsimp only [T]
        have hRpos : 0 < R := by linarith
        field_simp [hRpos.ne']
        norm_num
      rw [hsum_k, hratio] at hschwarz
      -- Clear denominators and bound `‖φ x‖` and `NumberField.house x`.
      let Nden : ℕ := k 0 + n * L * hJ (J + 1)
      let x : K := (c₀ : K) ^ Nden * bakerVal α β₀' β' p σ l'
      have hNden_le : ∑ i, σ i + (m + 1) * L * l' ≤ Nden :=
        Nat.add_le_add hσ_le_k0 (Nat.mul_le_mul_left _ hl'2)
      obtain ⟨hx_int, hx_house⟩ := isIntegral_and_house_bakerVal hterm p hP_nn hp_bound σ hL1
        hl'1 hNden_le
      have hnorm_val : ‖φ (bakerVal α β₀' β' p σ l')‖ ≤ Binv ^ (k 0) * ‖f (l' : ℂ)‖ := by
        have hval_eq : (∏ j : Fin m, ℓ j.succ ^ σ j.succ) * φ (bakerVal α β₀' β' p σ l') =
            f (l' : ℂ) := by
          have hmap := mDeriv_bakerAuxFun_diag_nat hrel p σ l'
          have hαf : φ ∘ α = Complex.exp ∘ ℓ := funext hα
          have hβf : φ ∘ β' = β := funext hβ'
          rw [map_bakerVal, hαf, hβ₀', hβf]
          exact hmap.symm
        have hprod_ne : (∏ j : Fin m, ℓ j.succ ^ σ j.succ) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hℓ_ne j.succ)
        have h1 : ‖∏ j : Fin m, ℓ j.succ ^ σ j.succ‖ * ‖φ (bakerVal α β₀' β' p σ l')‖ =
            ‖f (l' : ℂ)‖ := by rw [← norm_mul, hval_eq]
        have hpos_p : 0 < ‖∏ j : Fin m, ℓ j.succ ^ σ j.succ‖ := norm_pos_iff.mpr hprod_ne
        have hinv_eq : ‖φ (bakerVal α β₀' β' p σ l')‖ =
            ‖∏ j : Fin m, ℓ j.succ ^ σ j.succ‖⁻¹ * ‖f (l' : ℂ)‖ := by
          apply mul_left_cancel₀ hpos_p.ne'
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hpos_p.ne', one_mul]
        rw [hinv_eq]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hprod_inv : ‖∏ j : Fin m, ℓ j.succ ^ σ j.succ‖⁻¹ =
            ∏ j : Fin m, ‖ℓ j.succ‖⁻¹ ^ σ j.succ := by
          rw [norm_prod, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_pow, inv_pow]
        rw [hprod_inv]
        calc ∏ j : Fin m, ‖ℓ j.succ‖⁻¹ ^ σ j.succ
            ≤ ∏ j : Fin m, Binv ^ σ j.succ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
                pow_le_pow_left₀ (by positivity) (hinv_le j) _
          _ = Binv ^ (∑ j : Fin m, σ j.succ) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ Binv ^ (k 0) := by
              refine pow_le_pow_right₀ hBinv1 ?_
              have hle : ∑ j : Fin m, σ j.succ ≤ ∑ i : Fin (m + 1), σ i := by
                rw [Fin.sum_univ_succ]; omega
              exact hle.trans hσ_le_k0
      have hφx_le : ‖φ x‖ ≤
          H ^ Nden * Binv ^ (k 0) * Man * ((1 : ℝ) / 3) ^ (hJ J * k (J + 1)) := by
        have h1 : ‖φ x‖ = |(c₀ : ℝ)| ^ Nden * ‖φ (bakerVal α β₀' β' p σ l')‖ := by
          dsimp only [x]
          rw [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast]
        rw [h1]
        have hc0_pow : |(c₀ : ℝ)| ^ Nden ≤ H ^ Nden := pow_le_pow_left₀ (abs_nonneg _) hc₀H _
        calc |(c₀ : ℝ)| ^ Nden * ‖φ (bakerVal α β₀' β' p σ l')‖
            ≤ H ^ Nden * (Binv ^ (k 0) * ‖f (l' : ℂ)‖) :=
              mul_le_mul hc0_pow hnorm_val (norm_nonneg _) (by positivity)
          _ ≤ H ^ Nden * (Binv ^ (k 0) * (Man * ((1 : ℝ) / 3) ^ (hJ J * k (J + 1)))) := by
              gcongr
          _ = H ^ Nden * Binv ^ (k 0) * Man * ((1 : ℝ) / 3) ^ (hJ J * k (J + 1)) := by ring
      have hφx_bound : ‖φ x‖ ≤
          Real.exp (C_an * ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ)) -
            (h : ℝ) ^ (2 * n + J + 6)) :=
        hφx_le.trans (baker_extrap_analytic_bound hh3 hJlt hH1 hB1 hBinv1 hCP_nn hP_nn hP_exp
          hσ_le_k0)
      have hhouse_bound : NumberField.house x ≤
          Real.exp (C_alg * ((h : ℝ) ^ (2 * n + J + 5) * Real.log (h : ℝ))) :=
        hx_house.trans (baker_extrap_house_bound hh3 hJlt hH1 hCP_nn hP_nn hP_exp hσ_le_k0 hl'2)
      have hx0 : x = 0 := baker_liouville_eq_zero φ hh1 hx_int hCtot_nn hh_real_gt hφx_bound
        hhouse_bound
      exact (mul_eq_zero.mp hx0).resolve_left (pow_ne_zero _ (Int.cast_ne_zero.mpr hc₀))
  -- Apply the final extrapolation stage `J = Jmax` to derive `p = 0`.
  have hL_le_kJmax : L ≤ k Jmax := by
    dsimp only [L, k]
    rw [Nat.sub_self, pow_zero, one_mul]
    exact Nat.pow_le_pow_right hh1 (by omega)
  have hcard_le_hJmax : (L + 1) ^ (m + 2) ≤ hJ Jmax := by
    have hLsucc : L + 1 ≤ 2 * L := by omega
    have hsq : h ≤ h ^ 2 := by nlinarith
    calc (L + 1) ^ (n + 1)
        ≤ (2 * L) ^ (n + 1) := Nat.pow_le_pow_left hLsucc _
      _ = 2 ^ (n + 1) * L ^ (n + 1) := mul_pow 2 L (n + 1)
      _ ≤ h ^ 2 * h ^ ((n + 1) * (2 * n + 3)) := by
          refine Nat.mul_le_mul (hh_pow2.trans hsq) ?_
          dsimp only [L]
          rw [← pow_mul, mul_comm]
      _ = hJ Jmax := by
          dsimp only [hJ, Jmax]
          rw [← pow_add]
          congr 1
          omega
  have hp_eq_zero : p = 0 := by
    refine bakerVal_eq_zero_contradiction hli hβ₀ hrel p fun σ _ hσL l hl ↦ ?_
    have hl_mem : l ∈ Finset.Icc 1 (hJ Jmax) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2.trans hcard_le_hJmax⟩
    have hval0 := hextrap Jmax le_rfl σ (hσL.trans hL_le_kJmax) l hl_mem
    have hmap := congrArg φ hval0
    rw [map_bakerVal, map_zero] at hmap
    have hαf : φ ∘ α = Complex.exp ∘ ℓ := funext hα
    have hβf : φ ∘ β' = β := funext hβ'
    rwa [hαf, hβ₀', hβf] at hmap
  exact hp0 hp_eq_zero

/-- **Main Baker contradiction**: a $\mathbb{Q}$-linearly independent tuple
`ℓ : Fin (m + 1) → ℂ` in `TauCeti.algebraicLogs` cannot satisfy an algebraic linear relation
$\ell_0 = \beta_0 + \sum_{j=0}^{m-1} \beta_j \ell_{j+1}$. -/
theorem baker_linear_relation_false {m : ℕ} {ℓ : Fin (m + 1) → ℂ}
    (hℓ : ∀ i, ℓ i ∈ TauCeti.algebraicLogs) (hli : LinearIndependent ℚ ℓ)
    {β₀ : ℂ} (hβ₀ : IsAlgebraic ℚ β₀) {β : Fin m → ℂ} (hβ : ∀ j, IsAlgebraic ℚ (β j))
    (hrel : ℓ 0 = β₀ + ∑ j : Fin m, β j * ℓ j.succ) : False := by
  let c : Fin (m + 1) → ℂ := Fin.cons 0 β
  have hc : ∀ i : Fin (m + 1), IsAlgebraic ℚ (c i) := Fin.cases isAlgebraic_zero hβ
  let K := TauCeti.waldschmidtField ℓ β₀ c
  have hβ_mem : ∀ j : Fin m, β j ∈ K := fun j ↦ by
    have h := TauCeti.coeff_mem_waldschmidtField (l := ℓ) (c₀ := β₀) (c := c) j.succ
    simpa only [c, Fin.cons_succ] using h
  exact @baker_linear_relation_false_of_numberField K _
    (TauCeti.numberField_waldschmidtField hℓ hβ₀ hc) K.val.toRingHom m ℓ hli β₀ hβ₀ β hrel
    (fun i ↦ ⟨Complex.exp (ℓ i), TauCeti.exp_mem_waldschmidtField i⟩)
    ⟨β₀, TauCeti.const_mem_waldschmidtField⟩
    (fun j ↦ ⟨β j, hβ_mem j⟩)
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl)

end Complex
