/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Jacobsthal.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.PrimeCounting

/-!
# Asymptotic Equivalence for the n-th Prime and Primorial Logarithm

This module relates the zero-indexed primorial product `Nat.primorialProd` to `primorial` and
Chebyshev's first prime-counting function `Chebyshev.theta` at the $k$-th prime, and deduces the
Prime Number Theorem asymptotic equivalences $p_k \sim k \log k$ (for both one-indexed and
zero-indexed prime enumerations) and $\log P_k \sim k \log k$ as $k \to \infty$.

## Main declarations

- `PaperLib.Nat.primorialProd_eq_primorial_nth`: identity
  `Nat.primorialProd k = primorial (Nat.nth Nat.Prime (k - 1))` for $1 \le k$.
- `PaperLib.Nat.log_primorialProd_eq_theta_nth`: logarithmic identity
  `Real.log (Nat.primorialProd k : ℝ) = Chebyshev.theta (Nat.nth Nat.Prime (k - 1) : ℝ)`
  for $1 \le k$.
- `PaperLib.Nat.nth_prime_isEquivalent_mul_log`: asymptotic equivalence
  `Nat.nth Nat.Prime (k - 1) ~ k * Real.log k` as $k \to \infty$.
- `PaperLib.Nat.nth_prime_zero_indexed_isEquivalent_mul_log`: asymptotic equivalence
  `Nat.nth Nat.Prime k ~ k * Real.log k` as $k \to \infty$.
- `PaperLib.Nat.log_primorialProd_isEquivalent_mul_log`: asymptotic equivalence
  `Real.log (Nat.primorialProd k) ~ k * Real.log k` as $k \to \infty$.

## References

* Asaf Cohen Antonir, Asaf Shapira, *An Elementary Proof of a Theorem of Hardy and Ramanujan*,
  arXiv:2207.09410 (2022) (source licensed under CC BY 4.0).
-/

public section

open Nat Real Filter Asymptotics

namespace PaperLib.Nat

/-- For `1 ≤ k`, the product of the first `k` primes equals the primorial of the `k`-th prime. -/
theorem primorialProd_eq_primorial_nth {k : ℕ} (hk : 1 ≤ k) :
    primorialProd k = primorial (Nat.nth Nat.Prime (k - 1)) := by
  rw [primorial_eq_prod_primesLE, prod_primesLE_eq_prod_range_nth, primeCounting_nth_prime,
    Nat.sub_add_cancel hk, primorialProd_def]

/-- For `1 ≤ k`, the real logarithm of `Nat.primorialProd k` equals Chebyshev's $\vartheta$
function evaluated at the `k`-th prime. -/
theorem log_primorialProd_eq_theta_nth {k : ℕ} (hk : 1 ≤ k) :
    Real.log (primorialProd k : ℝ) = Chebyshev.theta (Nat.nth Nat.Prime (k - 1) : ℝ) := by
  rw [primorialProd_eq_primorial_nth hk, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

private lemma tendsto_nth_prime_sub_one_atTop :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime (k - 1) : ℝ)) Filter.atTop Filter.atTop := by
  have hp_ge : ∀ k : ℕ, k - 1 ≤ Nat.nth Nat.Prime (k - 1) :=
    fun k ↦ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (k - 1)
  refine Filter.tendsto_atTop_mono (fun k ↦ Nat.cast_le.mpr (hp_ge k)) ?_
  exact tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)

/-- The $k$-th prime $p_k$ (one-indexed as `Nat.nth Nat.Prime (k - 1)`) satisfies
$p_k \sim k \log k$ as $k \to \infty$. -/
theorem nth_prime_isEquivalent_mul_log :
    (fun k : ℕ ↦ (Nat.nth Nat.Prime (k - 1) : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) := by
  let p : ℕ → ℝ := fun k ↦ (Nat.nth Nat.Prime (k - 1) : ℝ)
  have hp_tend : Filter.Tendsto p Filter.atTop Filter.atTop := tendsto_nth_prime_sub_one_atTop
  have hpi : (fun k : ℕ ↦ (Nat.primeCounting ⌊p k⌋₊ : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ p k / Real.log (p k)) :=
    ArithmeticFunction.primeCounting_floor_isEquivalent_div_log.comp_tendsto hp_tend
  have hpi_eq : (fun k : ℕ ↦ (Nat.primeCounting ⌊p k⌋₊ : ℝ)) =ᶠ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    dsimp [p]
    rw [Nat.floor_natCast, Nat.primeCounting_nth_prime, Nat.sub_add_cancel hk]
  have hk_equiv : (fun k : ℕ ↦ (k : ℝ)) ~[Filter.atTop] (fun k : ℕ ↦ p k / Real.log (p k)) :=
    hpi.congr_left hpi_eq
  have hne_div : ∀ᶠ k : ℕ in Filter.atTop, p k / Real.log (p k) ≠ 0 := by
    filter_upwards [hp_tend.eventually_gt_atTop 1] with k hpk
    exact (_root_.div_pos (by linarith) (Real.log_pos hpk)).ne'
  have hp_div_tend : Filter.Tendsto (fun k : ℕ ↦ p k / ((k : ℝ) * Real.log (p k)))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / (p k / Real.log (p k)))
        Filter.atTop (nhds 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one hne_div).mp hk_equiv
    have hinv := h1.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hp_tend.eventually_gt_atTop 1] with k hk hpk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : Real.log (p k) ≠ 0 := (Real.log_pos hpk).ne'
    have hp_ne : p k ≠ 0 := by linarith
    field_simp
  have hlog_p_tend : Filter.Tendsto (fun k : ℕ ↦ Real.log (p k)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hp_tend
  have hlog_ratio_inv :
      Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (p k)) Filter.atTop (nhds 1) := by
    have hlog_err : Filter.Tendsto
        (fun k : ℕ ↦ Real.log (p k / ((k : ℝ) * Real.log (p k))) / Real.log (p k))
        Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto (fun k : ℕ ↦ Real.log (p k / ((k : ℝ) * Real.log (p k))))
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hp_div_tend
      simpa [div_eq_mul_inv] using hnum.mul (tendsto_inv_atTop_zero.comp hlog_p_tend)
    have hloglog : Filter.Tendsto
        (fun k : ℕ ↦ Real.log (Real.log (p k)) / Real.log (p k)) Filter.atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_p_tend
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hloglog).sub hlog_err
    rw [sub_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hp_tend.eventually_gt_atTop 1] with k hk hpk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlog_pos : 0 < Real.log (p k) := Real.log_pos hpk
    have hp_pos : 0 < p k := by linarith
    have hlog_eq : Real.log (p k / ((k : ℝ) * Real.log (p k))) =
        Real.log (p k) - Real.log (k : ℝ) - Real.log (Real.log (p k)) := by
      rw [Real.log_div hp_pos.ne' (mul_pos hk_pos hlog_pos).ne',
        Real.log_mul hk_pos.ne' hlog_pos.ne']
      ring
    rw [hlog_eq]
    have hlog_ne : Real.log (p k) ≠ 0 := hlog_pos.ne'
    field_simp
    ring
  have hlog_ratio :
      Filter.Tendsto (fun k : ℕ ↦ Real.log (p k) / Real.log (k : ℝ)) Filter.atTop (nhds 1) := by
    have hinv := hlog_ratio_inv.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun k ↦ inv_div _ _
  have hprod := hp_div_tend.mul hlog_ratio
  rw [mul_one] at hprod
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hp_tend.eventually_gt_atTop 1] with k hk hpk
  have hlogp_ne : Real.log (p k) ≠ 0 := (Real.log_pos hpk).ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  change p k / ((k : ℝ) * Real.log (p k)) * (Real.log (p k) / Real.log (k : ℝ)) =
    p k / ((k : ℝ) * Real.log (k : ℝ))
  field_simp

/-- The zero-indexed $k$-th prime `Nat.nth Nat.Prime k` satisfies
$p_{k+1} \sim k \log k$ as $k \to \infty$. -/
theorem nth_prime_zero_indexed_isEquivalent_mul_log :
    (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) := by
  have hshift : (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    simpa only [Function.comp_def, Nat.add_sub_cancel] using
      nth_prime_isEquivalent_mul_log.comp_tendsto (tendsto_add_atTop_nat 1)
  have hinv_tend : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio_tend :
      Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hinv_tend
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  have hsucc_equiv :
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) ~[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) :=
    Asymptotics.isEquivalent_of_tendsto_one hratio_tend
  have hlog_k_tend : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_succ_equiv :
      (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ)) ~[Filter.atTop]
        (fun k : ℕ ↦ Real.log (k : ℝ)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hlog_div_tend : Filter.Tendsto
        (fun k : ℕ ↦ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) / Real.log (k : ℝ))
        Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto (fun k : ℕ ↦ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_tend
      simpa [div_eq_mul_inv] using hnum.mul (tendsto_inv_atTop_zero.comp hlog_k_tend)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hlog_div_tend
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).ne'
    simp only [Pi.div_apply]
    rw [Real.log_div hk1_pos.ne' hk_pos.ne']
    field_simp
    ring
  exact hshift.trans (hsucc_equiv.mul hlog_succ_equiv)

/-- The real logarithm of the primorial product `Nat.primorialProd k` satisfies
$\log P_k \sim k \log k$ as $k \to \infty$. -/
theorem log_primorialProd_isEquivalent_mul_log :
    (fun k : ℕ ↦ Real.log (primorialProd k : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) := by
  let p : ℕ → ℝ := fun k ↦ (Nat.nth Nat.Prime (k - 1) : ℝ)
  have hθ_comp : (fun k : ℕ ↦ Chebyshev.theta (p k)) ~[Filter.atTop] p :=
    ArithmeticFunction.theta_isEquivalent_id.comp_tendsto tendsto_nth_prime_sub_one_atTop
  have hlog_eq : (fun k : ℕ ↦ Real.log (primorialProd k : ℝ)) =ᶠ[Filter.atTop]
      (fun k : ℕ ↦ Chebyshev.theta (p k)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact log_primorialProd_eq_theta_nth hk
  exact (hlog_eq.isEquivalent.trans hθ_comp).trans nth_prime_isEquivalent_mul_log

end PaperLib.Nat
