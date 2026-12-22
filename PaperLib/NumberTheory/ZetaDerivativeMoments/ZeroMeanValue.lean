/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import PaperLib.NumberTheory.ZetaDerivativeMoments.GonekLandauPillar

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conditional Discrete Dirichlet Polynomial Mean-Value Inequalities over Zeta Zeros

This module establishes the Steinhaus polytorus Parseval identity for bivariate and univariate
Dirichlet polynomials, proves divisor-weighted von Mangoldt reciprocal bounds in Lean with
standard Lean axioms, and deduces from `gonek_kirila_landau_zero_exp_sum` the conditional
bivariate and univariate discrete mean-value inequalities over nontrivial zeros `T < γ ≤ 2T`
under `RiemannHypothesis`.

## Main declarations

* `RiemannZeta.DerivativeMoments.sum_divisors_mul_Icc_vonMangoldt_div_le`: divisor-weighted
  von Mangoldt reciprocal bound `∑_{d₁ ∣ n} ∑_{1 ≤ d₂ ≤ M} Λ(d₁ d₂) / d₂ ≪ log(n M + 2)`,
  proved with standard Lean axioms.
* `RiemannZeta.DerivativeMoments.steinhaus_bivariate_integral_eq`: exact Parseval identity on the
  Steinhaus polytorus `ℕ → Circle` reducing the `L^2` norm of a bivariate Steinhaus polynomial to
  the sum of squared norms over reduced coprime pairs, proved with standard Lean axioms.
* `RiemannZeta.DerivativeMoments.steinhaus_univariate_integral_eq`: exact Parseval identity on
  `ℕ → Circle` for univariate Steinhaus Dirichlet polynomials, proved with standard Lean axioms.
* `RiemannZeta.DerivativeMoments.sum_Ioc_norm_bivariateDirichletPoly_sq_le`:
  conditional bivariate discrete Dirichlet polynomial mean-value
  inequality over `T < γ ≤ 2T` under `RiemannHypothesis`.
* `RiemannZeta.DerivativeMoments.sum_Ioc_norm_dirichletPoly_sq_le`:
  conditional univariate discrete Dirichlet polynomial mean-value inequality over `T < γ ≤ 2T`
  under `RiemannHypothesis`.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Divisor-Weighted von Mangoldt Sums and Steinhaus Polytorus Parseval Identities -/

private lemma sum_Icc_vonMangoldt_div_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, Λ m / (m : ℝ) ≤
      (2 * (Real.log 4 + 4) * (2 / Real.log 2)) * Real.log ((M : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmaps : ∀ m ∈ Finset.Icc 1 M, Nat.log 2 m ∈ Finset.range (Nat.log 2 M + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Icc.mp hm).2))
  have hdyadic : ∀ k : ℕ,
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ Nat.log 2 m = k), Λ m / (m : ℝ) ≤
        2 * (Real.log 4 + 4) := fun k ↦ by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hsub_Ico : (Finset.Icc 1 M).filter (fun m ↦ Nat.log 2 m = k) ⊆
        Finset.Ico (2 ^ k) (2 ^ (k + 1)) := fun m hm ↦ by
      obtain ⟨hm_Icc, rfl⟩ := Finset.mem_filter.mp hm
      have hm1 := (Finset.mem_Icc.mp hm_Icc).1
      exact Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two m⟩
    have hsub_Ioc : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Ioc 0 (2 ^ (k + 1)) := fun m hm ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
      exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le Nat.one_pos (Nat.one_le_two_pow.trans h1), h2.le⟩
    have hterm : ∀ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ m / (m : ℝ) ≤ Λ m / (2 : ℝ) ^ k :=
      fun m hm ↦ div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg h2k_pos
        (by exact_mod_cast (Finset.mem_Ico.mp hm).1)
    have hpsi_bd := Chebyshev.psi_le_const_mul_self (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at hpsi_bd
    calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ Nat.log 2 m = k), Λ m / (m : ℝ)
        ≤ ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ m / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ ↦ by positivity
      _ ≤ (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ m) / (2 : ℝ) ^ k :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.sum_div _ _ _).symm
      _ ≤ (∑ m ∈ Finset.Ioc 0 (2 ^ (k + 1)), Λ m) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) h2k_pos.le
      _ ≤ ((Real.log 4 + 4) * ((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right hpsi_bd h2k_pos.le
      _ = 2 * (Real.log 4 + 4) := by push_cast; rw [pow_succ']; field_simp [h2k_pos.ne']
  have hcnt_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log ((M : ℝ) + 2) := by
    have hpow : ((2 ^ Nat.log 2 M : ℕ) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
    have h1 : ((Nat.log 2 M : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((M : ℝ) + 2) := by
      have hlog_eq : ((Nat.log 2 M : ℕ) : ℝ) * Real.log 2 =
          Real.log (((2 ^ Nat.log 2 M : ℕ) : ℝ)) := by push_cast; rw [Real.log_pow]
      exact hlog_eq.trans_le (Real.log_le_log (by positivity) (by linarith))
    have h2 := (le_div_iff₀ hlog2).mpr h1
    have h3 : (1 : ℝ) ≤ Real.log ((M : ℝ) + 2) / Real.log 2 :=
      (one_le_div hlog2).mpr (Real.log_le_log zero_lt_two
        (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]))
    push_cast; linarith [show (2 / Real.log 2) * Real.log ((M : ℝ) + 2) =
      Real.log ((M : ℝ) + 2) / Real.log 2 + Real.log ((M : ℝ) + 2) / Real.log 2 by ring]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m ↦ Λ m / (m : ℝ))]
  calc ∑ k ∈ Finset.range (Nat.log 2 M + 1),
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ Nat.log 2 m = k), Λ m / (m : ℝ)
      ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) * (2 * (Real.log 4 + 4)) :=
        (Finset.sum_le_sum fun k _ ↦ hdyadic k).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    _ ≤ (2 / Real.log 2) * Real.log ((M : ℝ) + 2) * (2 * (Real.log 4 + 4)) :=
        mul_le_mul_of_nonneg_right hcnt_le (by positivity)
    _ = (2 * (Real.log 4 + 4) * (2 / Real.log 2)) * Real.log ((M : ℝ) + 2) := by ring

private lemma sum_Icc_vonMangoldt_mul_div_le {d₁ M : ℕ} (hd₁ : 2 ≤ d₁) :
    ∑ d₂ ∈ Finset.Icc 1 M, Λ (d₁ * d₂) / (d₂ : ℝ) ≤ 2 * Λ d₁ := by
  set p : ℕ := d₁.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  have hterm : ∀ d₂ ∈ Finset.Icc 1 M, Λ (d₁ * d₂) / (d₂ : ℝ) ≤
      ∑ r ∈ Finset.range (M + 1), if d₂ = p ^ r then Λ d₁ / (d₂ : ℝ) else 0 := fun d₂ hd₂ ↦ by
    have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd₂).1
    by_cases h0 : Λ (d₁ * d₂) = 0
    · rw [h0, zero_div]; exact Finset.sum_nonneg fun r _ ↦ by
        split_ifs <;> [exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd₂_pos.le; rfl]
    · obtain ⟨q, k, hq, hk, hqk⟩ :=
        (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h0)
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp (hqk ▸ dvd_mul_right d₁ d₂)
      have hj_pos : 1 ≤ j := by
        by_contra hj0; have hjz : j = 0 := by omega
        subst hjz; simp at hj; omega
      have hmin : p = q := by dsimp only [p]; rw [hj, hq.pow_minFac (by omega)]
      have hr : d₂ = p ^ (k - j) := by
        rw [hmin]; refine mul_left_cancel₀ (pow_ne_zero j hq.ne_zero) ?_
        rw [← pow_add, Nat.add_sub_of_le (by omega), hqk, hj]
      have hr_mem : k - j ∈ Finset.range (M + 1) := by
        rw [Finset.mem_range]
        have := Nat.lt_pow_self one_lt_two (n := k - j)
        have := Nat.pow_le_pow_left hp.two_le (k - j)
        have := (Finset.mem_Icc.mp hd₂).2; omega
      have hvm : Λ (d₁ * d₂) = Λ d₁ := by
        rw [← hqk, hj, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
          ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hq]
      rw [hvm]; refine (Finset.single_le_sum (fun r _ ↦ ?_) hr_mem).trans_eq' (by simp [hr])
      split_ifs <;> [exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd₂_pos.le; rfl]
  have hswap : (∑ d₂ ∈ Finset.Icc 1 M, ∑ r ∈ Finset.range (M + 1),
        if d₂ = p ^ r then Λ d₁ / (d₂ : ℝ) else 0) ≤
        ∑ r ∈ Finset.range (M + 1), Λ d₁ * (1 / 2 : ℝ) ^ r := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun r _ ↦ ?_; rw [Finset.sum_ite_eq']
    split_ifs
    · rw [div_eq_mul_one_div, Nat.cast_pow, ← one_div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le zero_lt_two hp2) r)
        ArithmeticFunction.vonMangoldt_nonneg
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hgeom : ∑ r ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ r ≤ 2 := by
    suffices h : ∀ n : ℕ, ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r ≤ 2 from h (M + 1)
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']; simp only [pow_zero, pow_succ', ← Finset.mul_sum]; linarith
  exact (Finset.sum_le_sum hterm).trans (hswap.trans ((Finset.mul_sum _ _ _).symm.le.trans
    ((mul_le_mul_of_nonneg_left hgeom ArithmeticFunction.vonMangoldt_nonneg).trans_eq
      (mul_comm _ 2))))

/-- Divisor-weighted von Mangoldt reciprocal bound: for `1 ≤ n` and `1 ≤ M`,
`∑_{d₁ ∣ n} ∑_{1 ≤ d₂ ≤ M} Λ(d₁ d₂) / d₂ ≤ (4 (log 4 + 4) / log 2 + 2) log(n M + 2)`. -/
theorem sum_divisors_mul_Icc_vonMangoldt_div_le (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) :
    ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ Finset.Icc 1 M, Λ (d₁ * d₂) / (d₂ : ℝ) ≤
      (2 * (Real.log 4 + 4) * (2 / Real.log 2) + 2) * Real.log ((n * M : ℕ) + 2 : ℝ) := by
  set C₀ : ℝ := 2 * (Real.log 4 + 4) * (2 / Real.log 2)
  rw [← Finset.add_sum_erase n.divisors _ (Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩)]
  have hfirst : (∑ d₂ ∈ Finset.Icc 1 M, Λ (1 * d₂) / (d₂ : ℝ)) ≤
      C₀ * Real.log ((n * M : ℕ) + 2 : ℝ) := by
    simp_rw [one_mul]; refine (sum_Icc_vonMangoldt_div_le M hM).trans ?_
    have hle := Nat.le_mul_of_pos_left M hn
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast (by omega : M + 2 ≤ n * M + 2))) (by positivity)
  have hrest : (∑ d₁ ∈ n.divisors.erase 1, ∑ d₂ ∈ Finset.Icc 1 M, Λ (d₁ * d₂) / (d₂ : ℝ)) ≤
      2 * Real.log ((n * M : ℕ) + 2 : ℝ) := by
    have hterm : ∀ d₁ ∈ n.divisors.erase 1,
        (∑ d₂ ∈ Finset.Icc 1 M, Λ (d₁ * d₂) / (d₂ : ℝ)) ≤ 2 * Λ d₁ := fun d₁ hd₁ ↦ by
      have := (Finset.mem_erase.mp hd₁).1
      have := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd₁).2) hn
      exact sum_Icc_vonMangoldt_mul_div_le (by omega)
    have hle := Nat.le_mul_of_pos_right n hM
    calc ∑ d₁ ∈ n.divisors.erase 1, ∑ d₂ ∈ Finset.Icc 1 M, Λ (d₁ * d₂) / (d₂ : ℝ)
        ≤ 2 * ∑ d₁ ∈ n.divisors.erase 1, Λ d₁ :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ d₁ ∈ n.divisors, Λ d₁ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 1 _)
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) zero_le_two
      _ = 2 * Real.log (n : ℝ) := by rw [ArithmeticFunction.vonMangoldt_sum]
      _ ≤ 2 * Real.log ((n * M : ℕ) + 2 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n * M + 2)))
          zero_le_two
  linarith

private lemma coprime_pair_eq_of_cross_mul_eq {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : Nat.Coprime a₁ b₁) (h2 : Nat.Coprime a₂ b₂) (heq : a₁ * b₂ = a₂ * b₁) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain rfl := Nat.dvd_antisymm (h1.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩)
    (h2.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩)
  rcases eq_or_ne a₁ 0 with rfl | ha0
  · simp only [Nat.coprime_zero_left] at h1 h2; exact ⟨rfl, h1.trans h2.symm⟩
  · exact ⟨rfl, (mul_left_cancel₀ ha0 heq).symm⟩

private lemma coprime_pair_factor_of_cross_mul_eq {a₁ b₁ a₂ b₂ m : ℕ}
    (hb₁ : 1 ≤ b₁) (ha₂ : 1 ≤ a₂)
    (h1 : Nat.Coprime a₁ b₁) (h2 : Nat.Coprime a₂ b₂) (heq : a₁ * b₂ = m * (a₂ * b₁)) :
    a₁ = (a₁ / a₂) * a₂ ∧ b₂ = (b₂ / b₁) * b₁ ∧ m = (a₁ / a₂) * (b₂ / b₁) := by
  have ha1_eq := (Nat.div_mul_cancel (h2.dvd_of_dvd_mul_right ⟨m * b₁, by rw [heq]; ring⟩)).symm
  have hb2_eq := (Nat.div_mul_cancel
    (h1.symm.dvd_of_dvd_mul_right ⟨m * a₂, by rw [mul_comm b₂ a₁, heq]; ring⟩)).symm
  refine ⟨ha1_eq, hb2_eq, (mul_right_cancel₀ (Nat.mul_pos ha₂ hb₁).ne' ?_).symm⟩
  calc (a₁ / a₂) * (b₂ / b₁) * (a₂ * b₁) = ((a₁ / a₂) * a₂) * ((b₂ / b₁) * b₁) := by ring
    _ = m * (a₂ * b₁) := by rw [← ha1_eq, ← hb2_eq, heq]

private lemma reducedPair_mapsTo {U V : ℕ} {uv : ℕ × ℕ}
    (huv : uv ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 V) :
    (uv.1 / Nat.gcd uv.1 uv.2, uv.2 / Nat.gcd uv.1 uv.2) ∈
      (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun q ↦ Nat.Coprime q.1 q.2) := by
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hu1 := (Finset.mem_Icc.mp hu).1; have huU := (Finset.mem_Icc.mp hu).2
  have hv1 := (Finset.mem_Icc.mp hv).1; have hvV := (Finset.mem_Icc.mp hv).2
  have hg := Nat.gcd_pos_of_pos_left uv.2 hu1
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu1 (Nat.gcd_dvd_left _ _)) hg,
      (Nat.div_le_self _ _).trans huU⟩,
     Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv1 (Nat.gcd_dvd_right _ _)) hg,
      (Nat.div_le_self _ _).trans hvV⟩⟩, Nat.coprime_div_gcd_div_gcd hg⟩

private lemma reducedPair_mul_gcd {uv q : ℕ × ℕ}
    (hred : (uv.1 / Nat.gcd uv.1 uv.2, uv.2 / Nat.gcd uv.1 uv.2) = q) :
    uv.1 = q.1 * Nat.gcd uv.1 uv.2 ∧ uv.2 = q.2 * Nat.gcd uv.1 uv.2 := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hred
  exact ⟨by rw [← h1, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)],
    by rw [← h2, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]⟩

/-- **Bivariate Steinhaus Parseval identity**: on `(ℕ → Circle, haarProb)`, the `L^2` norm squared
of `∑_{1 ≤ u ≤ U} ∑_{1 ≤ v ≤ V} d(u, v) χ_u(x) conj(χ_v(x))` equals `∑_{q ∈ Q} ‖B(q)‖^2`, where
`Q` ranges over coprime pairs in `Icc 1 U ×ˢ Icc 1 V` and `B(q)` sums `d(u, v)` along the fiber
with reduced fraction `(u / gcd(u, v), v / gcd(u, v)) = q`. -/
theorem steinhaus_bivariate_integral_eq (U V : ℕ) (d : ℕ → ℕ → ℂ) :
    let Q := (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun q ↦ Nat.Coprime q.1 q.2)
    let red : ℕ × ℕ → ℕ × ℕ := fun uv ↦ (uv.1 / Nat.gcd uv.1 uv.2, uv.2 / Nat.gcd uv.1 uv.2)
    let B : ℕ × ℕ → ℂ := fun q ↦
      ∑ uv ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun uv ↦ red uv = q), d uv.1 uv.2
    (∫ x : ℕ → Circle,
      ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
        d u v * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ)‖ ^ 2
      ∂TauCeti.haarProb (ℕ → Circle)) = ∑ q ∈ Q, ‖B q‖ ^ 2 := by
  intro Q red B
  let ψ : ℕ × ℕ → PontryaginDual (ℕ → Circle) := fun q ↦
    SteinhausMultiplicative.steinhausChar q.1 * (SteinhausMultiplicative.steinhausChar q.2)⁻¹
  have hQ_pos : ∀ q ∈ Q, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h2).1⟩
  have hψ_inj : Set.InjOn ψ (Q : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    obtain ⟨ha₁, hb₁⟩ := hQ_pos (a₁, b₁) h1
    obtain ⟨ha₂, hb₂⟩ := hQ_pos (a₂, b₂) h2
    dsimp only at ha₁ hb₁ ha₂ hb₂
    have hchar : SteinhausMultiplicative.steinhausChar (a₁ * b₂) =
        SteinhausMultiplicative.steinhausChar (a₂ * b₁) := by
      rw [SteinhausMultiplicative.steinhausChar_mul (by omega) (by omega),
        SteinhausMultiplicative.steinhausChar_mul (by omega) (by omega)]
      have heq' : SteinhausMultiplicative.steinhausChar a₁ *
            (SteinhausMultiplicative.steinhausChar b₁)⁻¹ =
          SteinhausMultiplicative.steinhausChar a₂ *
            (SteinhausMultiplicative.steinhausChar b₂)⁻¹ := heq
      calc SteinhausMultiplicative.steinhausChar a₁ * SteinhausMultiplicative.steinhausChar b₂
          = (SteinhausMultiplicative.steinhausChar a₁ *
              (SteinhausMultiplicative.steinhausChar b₁)⁻¹) *
            SteinhausMultiplicative.steinhausChar b₁ *
            SteinhausMultiplicative.steinhausChar b₂ := by
              rw [mul_assoc _ _ (SteinhausMultiplicative.steinhausChar b₁), inv_mul_cancel,
                mul_one]
        _ = (SteinhausMultiplicative.steinhausChar a₂ *
              (SteinhausMultiplicative.steinhausChar b₂)⁻¹) *
            SteinhausMultiplicative.steinhausChar b₁ *
            SteinhausMultiplicative.steinhausChar b₂ := by rw [heq']
        _ = SteinhausMultiplicative.steinhausChar a₂ *
              ((SteinhausMultiplicative.steinhausChar b₂)⁻¹ *
                SteinhausMultiplicative.steinhausChar b₂) *
              SteinhausMultiplicative.steinhausChar b₁ := by simp only [mul_left_comm, mul_comm]
        _ = SteinhausMultiplicative.steinhausChar a₂ *
              SteinhausMultiplicative.steinhausChar b₁ := by rw [inv_mul_cancel, mul_one]
    obtain ⟨rfl, rfl⟩ := coprime_pair_eq_of_cross_mul_eq (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h2).2
      ((SteinhausMultiplicative.steinhausChar_eq_iff (Nat.mul_pos ha₁ hb₂)
        (Nat.mul_pos ha₂ hb₁)).mp hchar)
    rfl
  have hsum_eq : ∀ x : ℕ → Circle,
      (∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
        d u v * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ)) =
        ∑ q ∈ Q, B q * ((ψ q x : Circle) : ℂ) := fun x ↦ by
    rw [← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (fun _ huv ↦ reducedPair_mapsTo huv)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hψ_apply : ((ψ q x : Circle) : ℂ) =
        (SteinhausMultiplicative.steinhausChar q.1 x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar q.2 x : ℂ) := by
      dsimp only [ψ]
      rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul,
        Circle.coe_inv_eq_conj, Complex.star_def]
    rw [hψ_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    obtain ⟨huv_mem, huv_red⟩ := Finset.mem_filter.mp huv
    have hu1 := (Finset.mem_Icc.mp (Finset.mem_product.mp huv_mem).1).1
    obtain ⟨hu_eq, hv_eq⟩ := reducedPair_mul_gcd huv_red
    set g := Nat.gcd uv.1 uv.2
    have hg := Nat.gcd_pos_of_pos_left uv.2 hu1
    obtain ⟨hq1, hq2⟩ := hQ_pos q hq
    have hχ1 : (SteinhausMultiplicative.steinhausChar uv.1 x : ℂ) =
        (SteinhausMultiplicative.steinhausChar q.1 x : ℂ) *
          (SteinhausMultiplicative.steinhausChar g x : ℂ) := by
      rw [hu_eq, SteinhausMultiplicative.steinhausChar_mul (by omega) hg.ne']
      exact Circle.coe_mul _ _
    have hχ2 : (SteinhausMultiplicative.steinhausChar uv.2 x : ℂ) =
        (SteinhausMultiplicative.steinhausChar q.2 x : ℂ) *
          (SteinhausMultiplicative.steinhausChar g x : ℂ) := by
      rw [hv_eq, SteinhausMultiplicative.steinhausChar_mul (by omega) hg.ne']
      exact Circle.coe_mul _ _
    have hunit : (SteinhausMultiplicative.steinhausChar g x : ℂ) *
        star (SteinhausMultiplicative.steinhausChar g x : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [hχ1, hχ2, star_mul]
    calc d uv.1 uv.2 *
          ((SteinhausMultiplicative.steinhausChar q.1 x : ℂ) *
            (SteinhausMultiplicative.steinhausChar g x : ℂ)) *
          (star (SteinhausMultiplicative.steinhausChar g x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar q.2 x : ℂ))
        = d uv.1 uv.2 *
            ((SteinhausMultiplicative.steinhausChar q.1 x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar q.2 x : ℂ)) *
            ((SteinhausMultiplicative.steinhausChar g x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar g x : ℂ)) := by ring
      _ = d uv.1 uv.2 *
            ((SteinhausMultiplicative.steinhausChar q.1 x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar q.2 x : ℂ)) := by rw [hunit, mul_one]
  classical
  let S_dual : Finset (PontryaginDual (ℕ → Circle)) := Q.image ψ
  let c : PontryaginDual (ℕ → Circle) → ℂ := fun γ ↦ ∑ q ∈ Q.filter (fun q ↦ ψ q = γ), B q
  have hc_apply : ∀ q ∈ Q, c (ψ q) = B q := fun q hq ↦ by
    have hfilt : Q.filter (fun q' ↦ ψ q' = ψ q) = {q} := by
      ext q'; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hq', heq⟩ ↦ hψ_inj hq' hq heq, by rintro rfl; exact ⟨hq, rfl⟩⟩
    dsimp only [c]; rw [hfilt, Finset.sum_singleton]
  have hint_eq : (fun x : ℕ → Circle ↦
      ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
        d u v * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ)‖ ^ 2) =
      fun x : ℕ → Circle ↦ ‖(∑ γ ∈ S_dual, c γ • PontryaginDual.toContinuousMap γ :
        C(ℕ → Circle, ℂ)) x‖ ^ 2 := by
    ext x; rw [hsum_eq x]; congr 2
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      PontryaginDual.toContinuousMap_apply, smul_eq_mul, S_dual]
    rw [Finset.sum_image hψ_inj]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [hc_apply q hq]
  rw [hint_eq, PaperLib.PontryaginDual.integral_norm_sq_sum_smul_toContinuousMap S_dual c]
  dsimp only [S_dual]; rw [Finset.sum_image hψ_inj]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [hc_apply q hq]

/-- **Univariate Steinhaus Parseval identity**: on `(ℕ → Circle, haarProb)`, the `L^2` norm
squared of `∑_{1 ≤ u ≤ U} c(u) χ_u(x)` equals `∑_{1 ≤ u ≤ U} ‖c(u)‖^2`. -/
theorem steinhaus_univariate_integral_eq (U : ℕ) (c : ℕ → ℂ) :
    (∫ x : ℕ → Circle,
      ‖∑ u ∈ Finset.Icc 1 U, c u * (SteinhausMultiplicative.steinhausChar u x : ℂ)‖ ^ 2
      ∂TauCeti.haarProb (ℕ → Circle)) = ∑ u ∈ Finset.Icc 1 U, ‖c u‖ ^ 2 := by
  have hbiv := steinhaus_bivariate_integral_eq U 1 (fun u _ ↦ c u)
  dsimp only at hbiv
  have hfun : (fun x : ℕ → Circle ↦
      ‖∑ u ∈ Finset.Icc 1 U, c u * (SteinhausMultiplicative.steinhausChar u x : ℂ)‖ ^ 2) =
      fun x : ℕ → Circle ↦ ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc (1 : ℕ) 1,
        c u * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ)‖ ^ 2 := by
    ext x; congr 2; exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Finset.Icc_self, Finset.sum_singleton, SteinhausMultiplicative.steinhausChar_one,
        PontryaginDual.one_apply, Circle.coe_one, star_one, mul_one]
  rw [hfun, hbiv]
  have hQ : ((Finset.Icc 1 U ×ˢ Finset.Icc (1 : ℕ) 1).filter (fun q ↦ Nat.Coprime q.1 q.2)) =
      (Finset.Icc 1 U).image (fun u ↦ (u, (1 : ℕ))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.Icc_self, Finset.mem_singleton,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha, rfl⟩, _⟩ ↦ ⟨a, ha, rfl, rfl⟩,
      fun ⟨a', ha', h1, h2⟩ ↦ ⟨⟨h1 ▸ ha', h2.symm⟩, by simp [h2.symm]⟩⟩
  rw [hQ, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfib : ((Finset.Icc 1 U ×ˢ Finset.Icc (1 : ℕ) 1).filter
      (fun uv ↦ (uv.1 / Nat.gcd uv.1 uv.2, uv.2 / Nat.gcd uv.1 uv.2) = (u, 1))) = {(u, 1)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.Icc_self, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, rfl⟩, h1, _⟩; rw [Nat.gcd_one_right, Nat.div_one] at h1; exact ⟨h1, rfl⟩
    · rintro ⟨rfl, rfl⟩; simp [hu]
  rw [hfib, Finset.sum_singleton]

/-! ## Section 2: Conditional Bivariate and Univariate Zero Mean-Value Inequalities -/

private lemma bivariate_zero_sum_eq_reduced {U V : ℕ} (d : ℕ → ℕ → ℂ) (t : ℝ) :
    let Q := (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun q ↦ Nat.Coprime q.1 q.2)
    let red : ℕ × ℕ → ℕ × ℕ := fun uv ↦ (uv.1 / Nat.gcd uv.1 uv.2, uv.2 / Nat.gcd uv.1 uv.2)
    let B : ℕ × ℕ → ℂ := fun q ↦
      ∑ uv ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun uv ↦ red uv = q), d uv.1 uv.2
    (∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
      d u v * (u : ℂ) ^ (-(t : ℂ) * Complex.I) * (v : ℂ) ^ ((t : ℂ) * Complex.I)) =
      ∑ q ∈ Q, B q * (q.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (q.2 : ℂ) ^ ((t : ℂ) * Complex.I) := by
  intro Q red B
  rw [← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (fun _ huv ↦ reducedPair_mapsTo huv)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [B, Finset.sum_mul]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  obtain ⟨huv_mem, huv_red⟩ := Finset.mem_filter.mp huv
  have hu1 := (Finset.mem_Icc.mp (Finset.mem_product.mp huv_mem).1).1
  obtain ⟨hu_eq, hv_eq⟩ := reducedPair_mul_gcd huv_red
  set g := Nat.gcd uv.1 uv.2
  have hg := Nat.gcd_pos_of_pos_left uv.2 hu1
  have hcpow_mul : ∀ (m : ℕ) (s : ℂ),
      ((m * g : ℕ) : ℂ) ^ s = (m : ℂ) ^ s * (g : ℂ) ^ s := fun m s ↦ by
    push_cast; rw [← Complex.ofReal_natCast m]
    exact Complex.ofReal_mul_cpow (Nat.cast_nonneg m) (g : ℂ) s
  have hu_pow : (uv.1 : ℂ) ^ (-(t : ℂ) * Complex.I) =
      (q.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (g : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    rw [hu_eq, hcpow_mul]
  have hv_pow : (uv.2 : ℂ) ^ ((t : ℂ) * Complex.I) =
      (q.2 : ℂ) ^ ((t : ℂ) * Complex.I) * (g : ℂ) ^ ((t : ℂ) * Complex.I) := by
    rw [hv_eq, hcpow_mul]
  have hg_cancel : (g : ℂ) ^ (-(t : ℂ) * Complex.I) * (g : ℂ) ^ ((t : ℂ) * Complex.I) = 1 := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
      show -(t : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 by ring, Complex.cpow_zero]
  rw [hu_pow, hv_pow]
  calc d uv.1 uv.2 *
        ((q.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (g : ℂ) ^ (-(t : ℂ) * Complex.I)) *
        ((q.2 : ℂ) ^ ((t : ℂ) * Complex.I) * (g : ℂ) ^ ((t : ℂ) * Complex.I))
      = d uv.1 uv.2 * (q.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (q.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
          ((g : ℂ) ^ (-(t : ℂ) * Complex.I) * (g : ℂ) ^ ((t : ℂ) * Complex.I)) := by ring
    _ = d uv.1 uv.2 * (q.1 : ℂ) ^ (-(t : ℂ) * Complex.I) *
          (q.2 : ℂ) ^ ((t : ℂ) * Complex.I) := by rw [hg_cancel, mul_one]

private lemma star_term_mul_term {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁)
    (ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂) (t : ℝ) :
    star ((a₁ : ℂ) ^ (-(t : ℂ) * Complex.I) * (b₁ : ℂ) ^ ((t : ℂ) * Complex.I)) *
      ((a₂ : ℂ) ^ (-(t : ℂ) * Complex.I) * (b₂ : ℂ) ^ ((t : ℂ) * Complex.I)) =
      (((a₁ * b₂ : ℕ) : ℂ) / ((a₂ * b₁ : ℕ) : ℂ)) ^ (Complex.I * t) := by
  have hcpow_conj : ∀ (m : ℕ) (s : ℂ), 1 ≤ m →
      star ((m : ℂ) ^ s) = (m : ℂ) ^ (star s) := fun m s _ ↦ by
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hm0, Complex.cpow_def_of_ne_zero hm0,
      ← Complex.ofReal_natCast m, ← Complex.ofReal_log (Nat.cast_nonneg m),
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have hpow_exp : ∀ (m : ℕ) (s : ℂ), 1 ≤ m →
      (m : ℂ) ^ s = Complex.exp ((Real.log m : ℂ) * s) := fun m s _ ↦ by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      ← Complex.ofReal_natCast m, ← Complex.ofReal_log (Nat.cast_nonneg m)]
  rw [star_mul, hcpow_conj a₁ _ ha₁, hcpow_conj b₁ _ hb₁,
    show star (-(t : ℂ) * Complex.I) = (t : ℂ) * Complex.I by simp [Complex.conj_ofReal],
    show star ((t : ℂ) * Complex.I) = -(t : ℂ) * Complex.I by simp [Complex.conj_ofReal],
    hpow_exp a₁ _ ha₁, hpow_exp b₁ _ hb₁, hpow_exp a₂ _ ha₂, hpow_exp b₂ _ hb₂]
  have hnum : (0 : ℝ) < ((a₁ * b₂ : ℕ) : ℝ) := by positivity
  have hden : (0 : ℝ) < ((a₂ * b₁ : ℕ) : ℝ) := by positivity
  have hdiv : (0 : ℝ) < ((a₁ * b₂ : ℕ) : ℝ) / ((a₂ * b₁ : ℕ) : ℝ) := div_pos hnum hden
  have hrhs : (((a₁ * b₂ : ℕ) : ℂ) / ((a₂ * b₁ : ℕ) : ℂ)) ^ (Complex.I * t) =
      Complex.exp (((Real.log ((a₁ * b₂ : ℕ) : ℝ) - Real.log ((a₂ * b₁ : ℕ) : ℝ) : ℝ) : ℂ) *
        (Complex.I * t)) := by
    rw [← Complex.ofReal_natCast (a₁ * b₂), ← Complex.ofReal_natCast (a₂ * b₁),
      ← Complex.ofReal_div, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv.ne'),
      ← Complex.ofReal_log hdiv.le, Real.log_div hnum.ne' hden.ne']
  rw [hrhs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  push_cast; ring

private lemma sum_cross_dvd_left_le {U V : ℕ} (hV : 1 ≤ V) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ q ∈ Q, 1 ≤ q.1 ∧ q.1 ≤ U ∧ 1 ≤ q.2 ∧ q.2 ≤ V ∧ Nat.Coprime q.1 q.2)
    {q₁ : ℕ × ℕ} (hq₁ : q₁ ∈ Q) :
    (∑ q₂ ∈ Q.filter (fun q₂ ↦ q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧ q₂.1 * q₁.2 < q₁.1 * q₂.2),
      Λ ((q₁.1 * q₂.2) / (q₂.1 * q₁.2)) / (((q₂.2 / q₁.2 : ℕ) : ℝ))) ≤
      (2 * (Real.log 4 + 4) * (2 / Real.log 2) + 2) * Real.log (U * V + 2) := by
  obtain ⟨ha₁, ha₁U, hb₁, _, hcop₁⟩ := hQ q₁ hq₁
  have hinj : Set.InjOn (fun q₂ : ℕ × ℕ ↦ (q₁.1 / q₂.1, q₂.2 / q₁.2))
      ((Q.filter (fun q₂ ↦ q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧ q₂.1 * q₁.2 < q₁.1 * q₂.2)) :
        Set (ℕ × ℕ)) := by
    rintro ⟨a₂, b₂⟩ hx ⟨a₂', b₂'⟩ hy heq
    obtain ⟨hxQ, ⟨mx, hmx⟩, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, ⟨my, hmy⟩, _⟩ := Finset.mem_filter.mp hy
    obtain ⟨ha₂, _, _, _, hcop₂⟩ := hQ (a₂, b₂) hxQ
    obtain ⟨ha₂', _, _, _, hcop₂'⟩ := hQ (a₂', b₂') hyQ
    obtain ⟨hax, hbx, _⟩ := coprime_pair_factor_of_cross_mul_eq hb₁ ha₂ hcop₁ hcop₂
      (by rw [hmx, mul_comm])
    obtain ⟨hay, hby, _⟩ := coprime_pair_factor_of_cross_mul_eq hb₁ ha₂' hcop₁ hcop₂'
      (by rw [hmy, mul_comm])
    obtain ⟨hf1, hf2⟩ := Prod.mk.inj heq
    have hd1_pos : 0 < q₁.1 / a₂ := by
      by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, zero_mul] at hax; omega
    exact Prod.ext (mul_left_cancel₀ hd1_pos.ne' (by rw [← hax, hf1, ← hay]))
      (by rw [hbx, hf2, ← hby])
  have hmaps : ∀ q₂ ∈ Q.filter (fun q₂ ↦ q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧ q₂.1 * q₁.2 < q₁.1 * q₂.2),
      (q₁.1 / q₂.1, q₂.2 / q₁.2) ∈ q₁.1.divisors ×ˢ Finset.Icc 1 V := fun q₂ hq₂ ↦ by
    obtain ⟨hq₂Q, ⟨m, hm⟩, _⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨ha₂, _, _, hb₂V, hcop₂⟩ := hQ q₂ hq₂Q
    obtain ⟨hax, hbx, _⟩ := coprime_pair_factor_of_cross_mul_eq hb₁ ha₂ hcop₁ hcop₂
      (by rw [hm, mul_comm])
    have hd₂_pos : 0 < q₂.2 / q₁.2 := by
      by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, zero_mul] at hbx; omega
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q₂.1, hax⟩, by omega⟩,
      Finset.mem_Icc.mpr ⟨hd₂_pos, (Nat.div_le_self _ _).trans hb₂V⟩⟩
  have hsum_le :
      (∑ q₂ ∈ Q.filter (fun q₂ ↦ q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧ q₂.1 * q₁.2 < q₁.1 * q₂.2),
        Λ ((q₁.1 * q₂.2) / (q₂.1 * q₁.2)) / (((q₂.2 / q₁.2 : ℕ) : ℝ))) ≤
        ∑ d₁ ∈ q₁.1.divisors, ∑ d₂ ∈ Finset.Icc 1 V, Λ (d₁ * d₂) / (d₂ : ℝ) := by
    rw [← Finset.sum_product']
    refine Finset.sum_le_sum_of_injOn (fun q₂ : ℕ × ℕ ↦ (q₁.1 / q₂.1, q₂.2 / q₁.2))
      hinj (Finset.image_subset_iff.mpr hmaps) (fun q₂ hq₂ ↦ ?_) (fun _ _ _ ↦ by positivity)
    obtain ⟨hq₂Q, ⟨m, hm⟩, _⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨ha₂, _, _, _, hcop₂⟩ := hQ q₂ hq₂Q
    obtain ⟨_, _, hm_eq⟩ := coprime_pair_factor_of_cross_mul_eq hb₁ ha₂ hcop₁ hcop₂
      (by rw [hm, mul_comm])
    rw [show (q₁.1 * q₂.2) / (q₂.1 * q₁.2) = m from
      by rw [hm, Nat.mul_div_cancel_left _ (Nat.mul_pos ha₂ hb₁)], hm_eq]
  refine hsum_le.trans ((sum_divisors_mul_Icc_vonMangoldt_div_le q₁.1 V ha₁ hV).trans ?_)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
  have hle : q₁.1 * V ≤ U * V := Nat.mul_le_mul_right V ha₁U
  exact_mod_cast (by omega : q₁.1 * V + 2 ≤ U * V + 2)

private lemma sum_cross_dvd_right_le {U V : ℕ} (hU : 1 ≤ U) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ q ∈ Q, 1 ≤ q.1 ∧ q.1 ≤ U ∧ 1 ≤ q.2 ∧ q.2 ≤ V ∧ Nat.Coprime q.1 q.2)
    {q₂ : ℕ × ℕ} (hq₂ : q₂ ∈ Q) :
    (∑ q₁ ∈ Q.filter (fun q₁ ↦ q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧ q₂.1 * q₁.2 < q₁.1 * q₂.2),
      Λ ((q₁.1 * q₂.2) / (q₂.1 * q₁.2)) / (((q₁.1 / q₂.1 : ℕ) : ℝ))) ≤
      (2 * (Real.log 4 + 4) * (2 / Real.log 2) + 2) * Real.log (U * V + 2) := by
  let Q' : Finset (ℕ × ℕ) := Q.image Prod.swap
  have hQ' : ∀ q ∈ Q', 1 ≤ q.1 ∧ q.1 ≤ V ∧ 1 ≤ q.2 ∧ q.2 ≤ U ∧ Nat.Coprime q.1 q.2 := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hQ p hp; exact ⟨h3, h4, h1, h2, h5.symm⟩
  have hleft := sum_cross_dvd_left_le hU Q' hQ' (Finset.mem_image_of_mem Prod.swap hq₂)
  rw [mul_comm (V : ℝ) (U : ℝ)] at hleft
  refine hleft.trans_eq' ?_
  have hfilt : Q'.filter (fun q₁ ↦ q₁.1 * q₂.swap.2 ∣ q₂.swap.1 * q₁.2 ∧
      q₁.1 * q₂.swap.2 < q₂.swap.1 * q₁.2) =
      (Q.filter (fun q₁ ↦ q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧
        q₂.1 * q₁.2 < q₁.1 * q₂.2)).image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Q', Finset.mem_filter, Finset.mem_image, Prod.swap_prod_mk, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a', b', hmem, rfl, rfl⟩, hdvd, hlt⟩
      dsimp only [Prod.swap] at hdvd hlt
      exact ⟨a', b', ⟨hmem, by rwa [mul_comm q₂.1 b', mul_comm a' q₂.2], by linarith⟩, rfl, rfl⟩
    · rintro ⟨a', b', ⟨hmem, hdvd, hlt⟩, rfl, rfl⟩
      dsimp only [Prod.swap]
      exact ⟨⟨a', b', hmem, rfl, rfl⟩, by rwa [mul_comm b' q₂.1, mul_comm q₂.2 a'], by linarith⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
  exact Finset.sum_congr rfl fun q₁ _ ↦ by
    dsimp only [Prod.swap]; rw [mul_comm q₂.2 q₁.1, mul_comm q₁.2 q₂.1]

private lemma half_div_sqrt_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (1 / 2 : ℝ) * (c / Real.sqrt (a * b)) * Real.sqrt (a / b) = (1 / 2 : ℝ) * (c / b) := by
  rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
  rw [Real.sq_sqrt hb.le]

private lemma bivariate_zero_moment_expand {T : ℝ} {U V : ℕ} (d : ℕ → ℕ → ℂ) :
    let Q := (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun q ↦ Nat.Coprime q.1 q.2)
    let red : ℕ × ℕ → ℕ × ℕ := fun uv ↦ (uv.1 / Nat.gcd uv.1 uv.2, uv.2 / Nat.gcd uv.1 uv.2)
    let B : ℕ × ℕ → ℂ := fun q ↦
      ∑ uv ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun uv ↦ red uv = q), d uv.1 uv.2
    let S_z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
      RiemannZeta.PairCorrelation.zetaZerosIoc T
    let Z : ℕ → ℕ → ℂ := fun A B' ↦
      ∑ ρ ∈ S_z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
        ((A : ℂ) / (B' : ℂ)) ^ (Complex.I * ρ.im)
    (∑ ρ ∈ S_z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
      ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
        d u v * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
          (v : ℂ) ^ ((ρ.im : ℂ) * Complex.I)‖ ^ 2) =
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re := by
  intro Q red B S_z Z
  have hQ_pos : ∀ q ∈ Q, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h2).1⟩
  have hterm : ∀ ρ ∈ S_z,
      ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
        ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
          d u v * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
            (v : ℂ) ^ ((ρ.im : ℂ) * Complex.I)‖ ^ 2) =
        (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, star (B q₁) * B q₂ *
          ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            (((q₁.1 * q₂.2 : ℕ) : ℂ) / ((q₂.1 * q₁.2 : ℕ) : ℂ)) ^
              (Complex.I * ρ.im))).re := fun ρ _ ↦ by
    rw [bivariate_zero_sum_eq_reduced d ρ.im]
    set S := ∑ q ∈ Q, B q * (q.1 : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
      (q.2 : ℂ) ^ ((ρ.im : ℂ) * Complex.I)
    have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hre : ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖S‖ ^ 2) =
        ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (star S * S)).re := by
      rw [← hsq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]; congr 1; rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
    obtain ⟨ha₁, hb₁⟩ := hQ_pos q₁ hq₁; obtain ⟨ha₂, hb₂⟩ := hQ_pos q₂ hq₂
    have hprod := star_term_mul_term ha₁ hb₁ ha₂ hb₂ ρ.im
    calc _ = (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            (star (B q₁) * B q₂ *
              (star ((q₁.1 : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
                  (q₁.2 : ℂ) ^ ((ρ.im : ℂ) * Complex.I)) *
                ((q₂.1 : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
                  (q₂.2 : ℂ) ^ ((ρ.im : ℂ) * Complex.I)))) := by simp only [star_mul]; ring
      _ = star (B q₁) * B q₂ *
            ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
              (((q₁.1 * q₂.2 : ℕ) : ℂ) / ((q₂.1 * q₁.2 : ℕ) : ℂ)) ^ (Complex.I * ρ.im)) := by
          rw [hprod]; ring
  rw [Finset.sum_congr rfl hterm, ← Complex.re_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  congr 1; simp_rw [Z, Finset.mul_sum]

private lemma bivariate_offdiag_main_le {T : ℝ} {U V : ℕ} (hT : 0 ≤ T) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (Q : Finset (ℕ × ℕ)) (B : ℕ × ℕ → ℂ)
    (hQ : ∀ q ∈ Q, 1 ≤ q.1 ∧ q.1 ≤ U ∧ 1 ≤ q.2 ∧ q.2 ≤ V ∧ Nat.Coprime q.1 q.2) :
    let M_main : ℕ → ℕ → ℝ := fun A B' ↦
      if B' < A then -(T / (2 * Real.pi)) *
        (vonMangoldtReal ((A : ℝ) / (B' : ℝ)) / Real.sqrt ((A : ℝ) / (B' : ℝ)))
      else -(T / (2 * Real.pi)) *
        (vonMangoldtReal ((B' : ℝ) / (A : ℝ)) / Real.sqrt ((B' : ℝ) / (A : ℝ)))
    (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, if q₁ = q₂ then 0 else
      ‖B q₁‖ * ‖B q₂‖ * |M_main (q₁.1 * q₂.2) (q₂.1 * q₁.2)|) ≤
      ((2 * (Real.log 4 + 4) * (2 / Real.log 2) + 2) / Real.pi) *
        T * Real.log (U * V + 2) * (∑ q ∈ Q, ‖B q‖ ^ 2) := by
  intro M_main
  set C_div : ℝ := 2 * (Real.log 4 + 4) * (2 / Real.log 2) + 2
  set W : ℝ := ∑ q ∈ Q, ‖B q‖ ^ 2
  let g_main : ℕ × ℕ → ℕ × ℕ → ℝ := fun q₁ q₂ ↦
    if q₂.1 * q₁.2 < q₁.1 * q₂.2 then
      ‖B q₁‖ * ‖B q₂‖ *
        (vonMangoldtReal (((q₁.1 * q₂.2 : ℕ) : ℝ) / ((q₂.1 * q₁.2 : ℕ) : ℝ)) /
          Real.sqrt (((q₁.1 * q₂.2 : ℕ) : ℝ) / ((q₂.1 * q₁.2 : ℕ) : ℝ)))
    else 0
  let w₁ : ℕ × ℕ → ℕ × ℕ → ℝ := fun q₁ q₂ ↦
    if q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧ q₂.1 * q₁.2 < q₁.1 * q₂.2 then
      Λ ((q₁.1 * q₂.2) / (q₂.1 * q₁.2)) / (((q₂.2 / q₁.2 : ℕ) : ℝ)) else 0
  let w₂ : ℕ × ℕ → ℕ × ℕ → ℝ := fun q₁ q₂ ↦
    if q₂.1 * q₁.2 ∣ q₁.1 * q₂.2 ∧ q₂.1 * q₁.2 < q₁.1 * q₂.2 then
      Λ ((q₁.1 * q₂.2) / (q₂.1 * q₁.2)) / (((q₁.1 / q₂.1 : ℕ) : ℝ)) else 0
  have hterm_eq : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      (if q₁ = q₂ then (0 : ℝ) else ‖B q₁‖ * ‖B q₂‖ * |M_main (q₁.1 * q₂.2) (q₂.1 * q₁.2)|) =
        (T / (2 * Real.pi)) * (g_main q₁ q₂ + g_main q₂ q₁) := fun q₁ hq₁ q₂ hq₂ ↦ by
    obtain ⟨_, _, _, _, hcop₁⟩ := hQ q₁ hq₁; obtain ⟨_, _, _, _, hcop₂⟩ := hQ q₂ hq₂
    by_cases heq : q₁ = q₂
    · subst heq; simp [g_main]
    · have hcross_ne : q₁.1 * q₂.2 ≠ q₂.1 * q₁.2 := fun h ↦
        heq (Prod.ext (coprime_pair_eq_of_cross_mul_eq hcop₁ hcop₂ h).1
          (coprime_pair_eq_of_cross_mul_eq hcop₁ hcop₂ h).2)
      rcases lt_or_gt_of_ne hcross_ne with hlt | hgt
      · have hnot : ¬ (q₂.1 * q₁.2 < q₁.1 * q₂.2) := by omega
        simp only [heq, ↓reduceIte, M_main, hnot, g_main, hlt, zero_add]
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ T / (2 * Real.pi)),
          abs_of_nonneg (div_nonneg (vonMangoldtReal_nonneg _) (Real.sqrt_nonneg _))]; ring
      · have hnot : ¬ (q₁.1 * q₂.2 < q₂.1 * q₁.2) := by omega
        simp only [heq, ↓reduceIte, M_main, hgt, g_main, hnot, add_zero]
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ T / (2 * Real.pi)),
          abs_of_nonneg (div_nonneg (vonMangoldtReal_nonneg _) (Real.sqrt_nonneg _))]; ring
  have hg_le : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      g_main q₁ q₂ ≤ (1 / 2 : ℝ) * (w₁ q₁ q₂ * ‖B q₁‖ ^ 2 + w₂ q₁ q₂ * ‖B q₂‖ ^ 2) :=
    fun q₁ hq₁ q₂ hq₂ ↦ by
      obtain ⟨ha₁, _, hb₁, _, hcop₁⟩ := hQ q₁ hq₁; obtain ⟨ha₂, _, hb₂, _, hcop₂⟩ := hQ q₂ hq₂
      dsimp only [g_main, w₁, w₂]
      by_cases hlt : q₂.1 * q₁.2 < q₁.1 * q₂.2
      · simp only [hlt, ↓reduceIte]
        by_cases hdvd : q₂.1 * q₁.2 ∣ q₁.1 * q₂.2
        · simp only [hdvd, and_self, ↓reduceIte]
          set m : ℕ := (q₁.1 * q₂.2) / (q₂.1 * q₁.2)
          have hm_mul : q₁.1 * q₂.2 = m * (q₂.1 * q₁.2) := (Nat.div_mul_cancel hdvd).symm
          obtain ⟨ha_eq, hb_eq, hm_eq⟩ :=
            coprime_pair_factor_of_cross_mul_eq hb₁ ha₂ hcop₁ hcop₂ hm_mul
          set d₁ : ℕ := q₁.1 / q₂.1; set d₂ : ℕ := q₂.2 / q₁.2
          have hd₁_pos : 0 < d₁ := by
            by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, zero_mul] at ha_eq; omega
          have hd₂_pos : 0 < d₂ := by
            by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, zero_mul] at hb_eq; omega
          have hvm_eq : vonMangoldtReal (((q₁.1 * q₂.2 : ℕ) : ℝ) / ((q₂.1 * q₁.2 : ℕ) : ℝ)) =
              Λ m := by
            have hdiv_eq : ((q₁.1 * q₂.2 : ℕ) : ℝ) / ((q₂.1 * q₁.2 : ℕ) : ℝ) = (m : ℝ) := by
              rw [hm_mul]; push_cast; field_simp [(Nat.mul_pos ha₂ hb₁).ne']
            rw [hdiv_eq, vonMangoldtReal_natCast]
          have hsqrt_eq : Real.sqrt (((q₁.1 * q₂.2 : ℕ) : ℝ) / ((q₂.1 * q₁.2 : ℕ) : ℝ)) =
              Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
            congr 1; rw [hm_mul, hm_eq]; push_cast; field_simp [(Nat.mul_pos ha₂ hb₁).ne']
          have hamgm : 2 * ‖B q₁‖ * ‖B q₂‖ ≤
              Real.sqrt ((d₁ : ℝ) / (d₂ : ℝ)) * ‖B q₁‖ ^ 2 +
              Real.sqrt ((d₂ : ℝ) / (d₁ : ℝ)) * ‖B q₂‖ ^ 2 := by
            set u := Real.sqrt (Real.sqrt ((d₁ : ℝ) / (d₂ : ℝ)))
            set v := Real.sqrt (Real.sqrt ((d₂ : ℝ) / (d₁ : ℝ)))
            have huv : u * v = 1 := by
              dsimp only [u, v]
              rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity),
                div_mul_div_cancel₀ (by positivity), div_self (by positivity),
                Real.sqrt_one, Real.sqrt_one]
            have hsq : 0 ≤ (u * ‖B q₁‖ - v * ‖B q₂‖) ^ 2 := sq_nonneg _
            have hexp : (u * ‖B q₁‖ - v * ‖B q₂‖) ^ 2 =
                u ^ 2 * ‖B q₁‖ ^ 2 + v ^ 2 * ‖B q₂‖ ^ 2 -
                2 * (u * v) * (‖B q₁‖ * ‖B q₂‖) := by ring
            rw [hexp, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
              huv] at hsq
            linarith
          have hw1 := half_div_sqrt_mul_sqrt_div
            (Nat.cast_pos.mpr hd₁_pos) (Nat.cast_pos.mpr hd₂_pos) (Λ m)
          have hw2 : (1 / 2 : ℝ) * (Λ m / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ))) *
              Real.sqrt ((d₂ : ℝ) / (d₁ : ℝ)) = (1 / 2 : ℝ) * (Λ m / (d₁ : ℝ)) := by
            rw [mul_comm (d₁ : ℝ) (d₂ : ℝ)]
            exact half_div_sqrt_mul_sqrt_div
              (Nat.cast_pos.mpr hd₂_pos) (Nat.cast_pos.mpr hd₁_pos) (Λ m)
          rw [hvm_eq, hsqrt_eq]
          have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (Λ m / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ))) :=
            mul_nonneg (by positivity)
              (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
          calc ‖B q₁‖ * ‖B q₂‖ * (Λ m / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)))
              = (1 / 2 : ℝ) * (Λ m / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ))) *
                  (2 * ‖B q₁‖ * ‖B q₂‖) := by ring
            _ ≤ (1 / 2 : ℝ) * (Λ m / Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ))) *
                  (Real.sqrt ((d₁ : ℝ) / (d₂ : ℝ)) * ‖B q₁‖ ^ 2 +
                    Real.sqrt ((d₂ : ℝ) / (d₁ : ℝ)) * ‖B q₂‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hamgm hcoef_nn
            _ = (1 / 2 : ℝ) * ((Λ m / (d₂ : ℝ)) * ‖B q₁‖ ^ 2 +
                  (Λ m / (d₁ : ℝ)) * ‖B q₂‖ ^ 2) := by
                rw [mul_add, ← mul_assoc, hw1, ← mul_assoc, hw2]; ring
        · have hnot_nat : ¬ ∃ m : ℕ, (m : ℝ) =
              ((q₁.1 * q₂.2 : ℕ) : ℝ) / ((q₂.1 * q₁.2 : ℕ) : ℝ) := by
            rintro ⟨m, hm⟩; apply hdvd; refine ⟨m, ?_⟩
            have hpos : (0 : ℝ) < ((q₂.1 * q₁.2 : ℕ) : ℝ) := by positivity
            have heq_real : ((q₁.1 * q₂.2 : ℕ) : ℝ) = ((q₂.1 * q₁.2 * m : ℕ) : ℝ) := by
              have h1 := (div_eq_iff hpos.ne').mp hm.symm; push_cast at h1 ⊢; linarith
            exact Nat.cast_injective heq_real
          simp only [hdvd, false_and, ↓reduceIte, zero_mul, add_zero, mul_zero,
            vonMangoldtReal_of_not_exists_natCast hnot_nat, zero_div, le_rfl]
      · simp only [hlt, ↓reduceIte, and_false, zero_mul, add_zero, mul_zero, le_rfl]
  have hsum1 : (∑ q₁ ∈ Q, ‖B q₁‖ ^ 2 * ∑ q₂ ∈ Q, w₁ q₁ q₂) ≤
      C_div * Real.log (U * V + 2) * W := by
    rw [show W = ∑ q ∈ Q, ‖B q‖ ^ 2 from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ hq₁ ↦ ?_
    rw [mul_comm (‖B q₁‖ ^ 2) _]; dsimp only [w₁]; rw [← Finset.sum_filter]
    exact mul_le_mul_of_nonneg_right (sum_cross_dvd_left_le hV Q hQ hq₁) (sq_nonneg _)
  have hsum2 : (∑ q₂ ∈ Q, ‖B q₂‖ ^ 2 * ∑ q₁ ∈ Q, w₂ q₁ q₂) ≤
      C_div * Real.log (U * V + 2) * W := by
    rw [show W = ∑ q ∈ Q, ‖B q‖ ^ 2 from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
    rw [mul_comm (‖B q₂‖ ^ 2) _]; dsimp only [w₂]; rw [← Finset.sum_filter]
    exact mul_le_mul_of_nonneg_right (sum_cross_dvd_right_le hU Q hQ hq₂) (sq_nonneg _)
  have hg_sum_le : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, g_main q₁ q₂) ≤ C_div * Real.log (U * V + 2) * W := by
    have hstep1 := Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦ hg_le q₁ hq₁ q₂ hq₂
    have hsplit : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        (1 / 2 : ℝ) * (w₁ q₁ q₂ * ‖B q₁‖ ^ 2 + w₂ q₁ q₂ * ‖B q₂‖ ^ 2)) =
        (1 / 2 : ℝ) * ((∑ q₁ ∈ Q, ‖B q₁‖ ^ 2 * ∑ q₂ ∈ Q, w₁ q₁ q₂) +
          (∑ q₂ ∈ Q, ‖B q₂‖ ^ 2 * ∑ q₁ ∈ Q, w₂ q₁ q₂)) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hstep1, hsplit, hsum1, hsum2]
  calc ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        (if q₁ = q₂ then (0 : ℝ) else ‖B q₁‖ * ‖B q₂‖ * |M_main (q₁.1 * q₂.2) (q₂.1 * q₁.2)|)
      = ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (T / (2 * Real.pi)) * (g_main q₁ q₂ + g_main q₂ q₁) :=
        Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦
          hterm_eq q₁ hq₁ q₂ hq₂
    _ = (T / Real.pi) * (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, g_main q₁ q₂) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun q₁ q₂ ↦ g_main q₂ q₁)]; ring
    _ ≤ (T / Real.pi) * (C_div * Real.log (U * V + 2) * W) :=
        mul_le_mul_of_nonneg_left hg_sum_le (by positivity)
    _ = (C_div / Real.pi) * T * Real.log (U * V + 2) * W := by ring

/-- **Conditional bivariate discrete Dirichlet polynomial mean-value inequality under RH**:
assuming `RiemannHypothesis`, there exists `C > 0` such that for all `2 ≤ T`, `1 ≤ U, V`, and
coefficients `d : ℕ → ℕ → ℂ`, the dyadic zero second moment of
`∑_{1 ≤ u ≤ U} ∑_{1 ≤ v ≤ V} d(u, v) u^{-i γ} v^{i γ}` over `T < γ ≤ 2T` is bounded by
`(N(2T) - N(T) + C (T log(U V + 2) + U^2 V^2 (log T)^2))` times the Steinhaus polytorus `L^2`
expectation `∫_{ℕ → Circle} ‖∑_{u, v} d(u, v) χ_u(x) conj(χ_v(x))‖^2 dμ(x)`. -/
theorem sum_Ioc_norm_bivariateDirichletPoly_sq_le (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T : ℝ} {U V : ℕ} (d : ℕ → ℕ → ℂ),
      2 ≤ T → 1 ≤ U → 1 ≤ V →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
            d u v * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
              (v : ℂ) ^ ((ρ.im : ℂ) * Complex.I)‖ ^ 2 ≤
        (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T +
          C * (T * Real.log (U * V + 2) + (U : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Real.log T) ^ 2)) *
          ∫ x : ℕ → Circle,
            ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
              d u v * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
                star (SteinhausMultiplicative.steinhausChar v x : ℂ)‖ ^ 2
            ∂TauCeti.haarProb (ℕ → Circle) := by
  obtain ⟨C₁, hC₁, hGL⟩ := gonek_kirila_landau_zero_exp_sum hRH
  set C_div : ℝ := 2 * (Real.log 4 + 4) * (2 / Real.log 2) + 2
  have hC_div : 0 < C_div := by
    have := Real.log_pos one_lt_two; have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity
  set C : ℝ := max (C_div / Real.pi) C₁
  refine ⟨C, lt_max_of_lt_left (by positivity), fun {T U V} d hT hU hV ↦ ?_⟩
  let Q : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun q ↦ Nat.Coprime q.1 q.2)
  let red : ℕ × ℕ → ℕ × ℕ := fun uv ↦ (uv.1 / Nat.gcd uv.1 uv.2, uv.2 / Nat.gcd uv.1 uv.2)
  let B : ℕ × ℕ → ℂ := fun q ↦
    ∑ uv ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).filter (fun uv ↦ red uv = q), d uv.1 uv.2
  have hQ_mem : ∀ q ∈ Q, 1 ≤ q.1 ∧ q.1 ≤ U ∧ 1 ≤ q.2 ∧ q.2 ≤ V ∧ Nat.Coprime q.1 q.2 :=
    fun q hq ↦ by
      obtain ⟨hprod, hcop⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2,
        (Finset.mem_Icc.mp h2).1, (Finset.mem_Icc.mp h2).2, hcop⟩
  set W : ℝ := ∑ q ∈ Q, ‖B q‖ ^ 2
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [steinhaus_bivariate_integral_eq U V d, bivariate_zero_moment_expand d]
  set S_z : Finset ℂ := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
    RiemannZeta.PairCorrelation.zetaZerosIoc T
  let Z : ℕ → ℕ → ℂ := fun A B' ↦
    ∑ ρ ∈ S_z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
      ((A : ℂ) / (B' : ℂ)) ^ (Complex.I * ρ.im)
  let M_main : ℕ → ℕ → ℝ := fun A B' ↦
    if B' < A then -(T / (2 * Real.pi)) *
      (vonMangoldtReal ((A : ℝ) / (B' : ℝ)) / Real.sqrt ((A : ℝ) / (B' : ℝ)))
    else -(T / (2 * Real.pi)) *
      (vonMangoldtReal ((B' : ℝ) / (A : ℝ)) / Real.sqrt ((B' : ℝ) / (A : ℝ)))
  have hdiag_sum :
      (∑ q₁ ∈ Q, (star (B q₁) * B q₁ * Z (q₁.1 * q₁.2) (q₁.1 * q₁.2)).re) =
        (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
          RiemannZeta.PairCorrelation.zeroCount T) * W := by
    rw [show W = ∑ q ∈ Q, ‖B q‖ ^ 2 from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    obtain ⟨ha₁, _, hb₁, _, _⟩ := hQ_mem q₁ hq₁
    have hdiag := gonek_kirila_landau_zero_exp_sum_diag T (Nat.mul_pos ha₁ hb₁)
    change Z (q₁.1 * q₁.2) (q₁.1 * q₁.2) =
      ((RiemannZeta.PairCorrelation.zeroCount (2 * T) -
        RiemannZeta.PairCorrelation.zeroCount T : ℝ) : ℂ) at hdiag
    have hbb : star (B q₁) * B q₁ = ((‖B q₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hdiag, hbb, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hoff_pair : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
      (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re ≤
        ‖B q₁‖ * ‖B q₂‖ * |M_main (q₁.1 * q₂.2) (q₂.1 * q₁.2)| +
        C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (‖B q₁‖ * ‖B q₂‖) := by
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨ha₁, ha₁U, hb₁, hb₁V, hcop₁⟩ := hQ_mem q₁ hq₁
    obtain ⟨ha₂, ha₂U, hb₂, hb₂V, hcop₂⟩ := hQ_mem q₂ hq₂
    have hcross_ne : q₁.1 * q₂.2 ≠ q₂.1 * q₁.2 := fun heq ↦
      hne (Prod.ext (coprime_pair_eq_of_cross_mul_eq hcop₁ hcop₂ heq).1
        (coprime_pair_eq_of_cross_mul_eq hcop₁ hcop₂ heq).2)
    have hGL_q := hGL hT (Nat.mul_pos ha₁ hb₂) (Nat.mul_pos ha₂ hb₁)
    simp only [hcross_ne, ↓reduceIte] at hGL_q
    set A := q₁.1 * q₂.2; set B' := q₂.1 * q₁.2
    have hGL_bd : ‖Z A B' - (M_main A B' : ℂ)‖ ≤
        C₁ * Real.sqrt ((A : ℝ) * (B' : ℝ)) * (Real.log T) ^ 2 := by
      have hite : (if B' < A then
            ((-(T / (2 * Real.pi)) *
              (vonMangoldtReal ((A : ℝ) / (B' : ℝ)) / Real.sqrt ((A : ℝ) / (B' : ℝ))) : ℝ) : ℂ)
          else
            ((-(T / (2 * Real.pi)) *
              (vonMangoldtReal ((B' : ℝ) / (A : ℝ)) / Real.sqrt ((B' : ℝ) / (A : ℝ))) : ℝ) : ℂ)) =
          (M_main A B' : ℂ) := by dsimp only [M_main]; split_ifs <;> rfl
      simpa only [Z, S_z, A, B', hite] using hGL_q
    have hsqrt_le : Real.sqrt ((A : ℝ) * (B' : ℝ)) ≤ (U : ℝ) * (V : ℝ) := by
      have hprod : (A : ℝ) * (B' : ℝ) ≤ ((U : ℝ) * (V : ℝ)) ^ 2 := by
        dsimp only [A, B']; push_cast
        calc (q₁.1 : ℝ) * q₂.2 * ((q₂.1 : ℝ) * q₁.2)
            ≤ (U : ℝ) * V * ((U : ℝ) * V) := by gcongr
          _ = ((U : ℝ) * (V : ℝ)) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    have hre_split : (star (B q₁) * B q₂ * Z A B').re =
        (star (B q₁) * B q₂ * (M_main A B' : ℂ)).re +
          (star (B q₁) * B q₂ * (Z A B' - (M_main A B' : ℂ))).re := by
      rw [← Complex.add_re]; congr 1; ring
    have hb12 : ‖star (B q₁) * B q₂‖ = ‖B q₁‖ * ‖B q₂‖ := by rw [norm_mul, norm_star]
    have ht1 : (star (B q₁) * B q₂ * (M_main A B' : ℂ)).re ≤
        ‖B q₁‖ * ‖B q₂‖ * |M_main A B'| :=
      (Complex.re_le_norm _).trans_eq
        (by rw [norm_mul, hb12, Complex.norm_real, Real.norm_eq_abs])
    have ht2 : (star (B q₁) * B q₂ * (Z A B' - (M_main A B' : ℂ))).re ≤
        C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (‖B q₁‖ * ‖B q₂‖) := by
      refine (Complex.re_le_norm _).trans ?_; rw [norm_mul, hb12]
      calc ‖B q₁‖ * ‖B q₂‖ * ‖Z A B' - (M_main A B' : ℂ)‖
          ≤ ‖B q₁‖ * ‖B q₂‖ * (C₁ * Real.sqrt ((A : ℝ) * (B' : ℝ)) * (Real.log T) ^ 2) :=
            mul_le_mul_of_nonneg_left hGL_bd (by positivity)
        _ ≤ ‖B q₁‖ * ‖B q₂‖ * (C₁ * ((U : ℝ) * (V : ℝ)) * (Real.log T) ^ 2) := by gcongr
        _ = C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (‖B q₁‖ * ‖B q₂‖) := by ring
    linarith
  have herr_sum :
      (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (‖B q₁‖ * ‖B q₂‖)) ≤
        C₁ * (U : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Real.log T) ^ 2 * W := by
    have hcs : (∑ q ∈ Q, ‖B q‖) ^ 2 ≤ (Q.card : ℝ) * W := by
      simpa [W] using sq_sum_le_card_mul_sum_sq (s := Q) (f := fun q ↦ ‖B q‖)
    have hcard : (Q.card : ℝ) ≤ (U : ℝ) * (V : ℝ) := by
      have hnat : Q.card ≤ (Finset.Icc 1 U ×ˢ Finset.Icc 1 V).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hnat
      simpa using (Nat.cast_le (α := ℝ).mpr hnat)
    calc ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (‖B q₁‖ * ‖B q₂‖)
        = C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (∑ q ∈ Q, ‖B q‖) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * ((U : ℝ) * (V : ℝ) * W) := by
          gcongr; exact hcs.trans (mul_le_mul_of_nonneg_right hcard hW_nn)
      _ = C₁ * (U : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Real.log T) ^ 2 * W := by ring
  have hmain_bound := bivariate_offdiag_main_le (T := T) (by linarith) hU hV Q B hQ_mem
  have hfull_split :
      (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re) ≤
        (∑ q₁ ∈ Q, (star (B q₁) * B q₁ * Z (q₁.1 * q₁.2) (q₁.1 * q₁.2)).re) +
        (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, if q₁ = q₂ then 0 else
          ‖B q₁‖ * ‖B q₂‖ * |M_main (q₁.1 * q₂.2) (q₂.1 * q₁.2)|) +
        (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (‖B q₁‖ * ‖B q₂‖)) := by
    have h1 : ∀ q₁ ∈ Q,
        (∑ q₂ ∈ Q, (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re) ≤
          (star (B q₁) * B q₁ * Z (q₁.1 * q₁.2) (q₁.1 * q₁.2)).re +
          (∑ q₂ ∈ Q, if q₁ = q₂ then 0 else
            ‖B q₁‖ * ‖B q₂‖ * |M_main (q₁.1 * q₂.2) (q₂.1 * q₁.2)|) +
          (∑ q₂ ∈ Q, C₁ * (U : ℝ) * (V : ℝ) * (Real.log T) ^ 2 * (‖B q₁‖ * ‖B q₂‖)) := by
      intro q₁ hq₁
      have hsingle : (star (B q₁) * B q₁ * Z (q₁.1 * q₁.2) (q₁.1 * q₁.2)).re =
          ∑ q₂ ∈ Q, if q₁ = q₂ then
            (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re else 0 := by
        rw [Finset.sum_ite_eq]; simp [hq₁]
      have hdiag_split :
          (∑ q₂ ∈ Q, (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re) =
            (star (B q₁) * B q₁ * Z (q₁.1 * q₁.2) (q₁.1 * q₁.2)).re +
            ∑ q₂ ∈ Q, if q₁ = q₂ then 0 else
              (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re := by
        rw [hsingle, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q₂ _ ↦ by
          split_ifs with heq <;> [subst heq; skip] <;> ring
      rw [hdiag_split, add_assoc]; refine add_le_add le_rfl ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
      split_ifs with heq
      · positivity
      · exact hoff_pair q₁ hq₁ q₂ hq₂ heq
    simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum h1
  have hUV2_nn : 0 ≤ Real.log ((U : ℝ) * V + 2) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (U : ℝ) * V by exact_mod_cast Nat.mul_pos hU hV])
  calc ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (star (B q₁) * B q₂ * Z (q₁.1 * q₂.2) (q₂.1 * q₁.2)).re
      ≤ (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
          RiemannZeta.PairCorrelation.zeroCount T) * W +
          (C_div / Real.pi) * T * Real.log (U * V + 2) * W +
          C₁ * (U : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Real.log T) ^ 2 * W := by
        linarith [hfull_split, hdiag_sum, hmain_bound, herr_sum]
    _ ≤ (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
          RiemannZeta.PairCorrelation.zeroCount T) * W +
          C * T * Real.log (U * V + 2) * W +
          C * (U : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Real.log T) ^ 2 * W := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
          RiemannZeta.PairCorrelation.zeroCount T +
          C * (T * Real.log (U * V + 2) + (U : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Real.log T) ^ 2)) * W := by
        ring

/-- **Conditional univariate discrete Dirichlet polynomial mean-value inequality under RH**:
univariate specialization (`V = 1`) of `sum_Ioc_norm_bivariateDirichletPoly_sq_le`. -/
theorem sum_Ioc_norm_dirichletPoly_sq_le (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T : ℝ} {U : ℕ} (c : ℕ → ℂ),
      2 ≤ T → 1 ≤ U →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖∑ u ∈ Finset.Icc 1 U, c u * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2 ≤
        (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T +
          C * (T * Real.log (U + 2) + (U : ℝ) ^ 2 * (Real.log T) ^ 2)) *
          ∑ u ∈ Finset.Icc 1 U, ‖c u‖ ^ 2 := by
  obtain ⟨C, hC, hbiv⟩ := sum_Ioc_norm_bivariateDirichletPoly_sq_le hRH
  refine ⟨C, hC, fun {T U} c hT hU ↦ ?_⟩
  have hspec := hbiv (fun u _ ↦ c u) hT hU le_rfl
  have hlhs :
      (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc (1 : ℕ) 1,
            c u * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
              (v : ℂ) ^ ((ρ.im : ℂ) * Complex.I)‖ ^ 2) =
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖∑ u ∈ Finset.Icc 1 U, c u * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    congr 3; exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Finset.Icc_self, Finset.sum_singleton]; simp
  have hint :
      (∫ x : ℕ → Circle,
        ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc (1 : ℕ) 1,
          c u * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar v x : ℂ)‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) = ∑ u ∈ Finset.Icc 1 U, ‖c u‖ ^ 2 := by
    have hfun : (fun x : ℕ → Circle ↦
        ‖∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc (1 : ℕ) 1,
          c u * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar v x : ℂ)‖ ^ 2) =
        fun x : ℕ → Circle ↦
          ‖∑ u ∈ Finset.Icc 1 U, c u * (SteinhausMultiplicative.steinhausChar u x : ℂ)‖ ^ 2 := by
      ext x; congr 2; exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.Icc_self, Finset.sum_singleton, SteinhausMultiplicative.steinhausChar_one,
          PontryaginDual.one_apply, Circle.coe_one, star_one, mul_one]
    rw [hfun, steinhaus_univariate_integral_eq]
  rw [hlhs, hint] at hspec
  simpa only [Nat.cast_one, mul_one, one_pow] using hspec

end RiemannZeta.DerivativeMoments
