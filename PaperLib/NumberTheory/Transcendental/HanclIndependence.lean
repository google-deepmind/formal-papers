module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hančl's $\mathbb{Q}$-Linear Independence Criterion for Fast-Converging Rational Series

This module formalizes Jaroslav Hančl's criterion for the $\mathbb{Q}$-linear independence of
$1$ together with $d \ge 1$ rapidly converging rational series
$\sum_{n=0}^\infty b_{i, n} / a_{i, n}$ ($i \in \mathrm{Fin}\ d$).

## Main declarations

- `NumberTheory.hancl_rpow_growth_of_nat_pow`: bridges natural-number growth inequalities
  $a_{0, n} \cdot 2^{(d+1)^{n-1}} \le a_{0, n+1}$ to the real `rpow` lower bound
  $2^{(d+1)^{n-1}} \le a_{0, n+1} / a_{0, n}$.
- `NumberTheory.hancl_summable`: summability of $\sum_{n=0}^\infty b_{i, n} / a_{i, n}$ for
  each index $i \in \mathrm{Fin}\ d$.
- `NumberTheory.hancl_not_exists_int_linearCombination_of_dvd`,
  `NumberTheory.hancl_linearIndependent_real_of_dvd`: absence of nontrivial integer linear
  relations and $\mathbb{Q}$-linear independence over $\mathbb{R}$ when $a_{i, n} \mid a_{0, n}$
  eventually for every $i \in \mathrm{Fin}\ d$.
- `NumberTheory.hancl_not_exists_int_linearCombination`,
  `NumberTheory.hancl_not_exists_int_linearCombination_succ`,
  `NumberTheory.hancl_linearIndependent_real`,
  `NumberTheory.hancl_linearIndependent_real_succ`: absence of nontrivial integer linear
  relations and $\mathbb{Q}$-linear independence over $\mathbb{R}$ for both $0$-indexed and
  $1$-indexed series under Hančl's general growth and proximity conditions.
- `NumberTheory.irrational_tsum_one_div_two_pow_two_pow`,
  `NumberTheory.irrational_tsum_one_div_two_pow_two_pow_succ`,
  `NumberTheory.linearIndependent_rat_two_pow_three_pow_pair`: base-case irrationality of the
  Kempner–Fredholm series $\sum_{n=0}^\infty 2^{-2^n}$ and $\sum_{n=1}^\infty 2^{-2^n}$, and a
  $d = 2$ $\mathbb{Q}$-linear independence example.

## References

* Philipp Kunde, *There is no complete numerical invariant for smooth conjugacy of circle
  diffeomorphisms*, arXiv:2209.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace NumberTheory

private noncomputable def hanclExp (d : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  (d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)

private lemma hanclExp_pos (d : ℕ) (ε : ℝ) (n : ℕ) : 0 < hanclExp d ε n :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma one_lt_natCast_add_one {d : ℕ} (hd : 1 ≤ d) : (1 : ℝ) < (d + 1 : ℝ) := by
  linarith [Nat.one_le_cast (α := ℝ).mpr hd]

private lemma two_le_natCast_add_one {d : ℕ} (hd : 1 ≤ d) : (2 : ℝ) ≤ (d + 1 : ℝ) := by
  linarith [Nat.one_le_cast (α := ℝ).mpr hd]

private lemma summable_shift_add {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    Summable (fun k : ℕ ↦ f (m + k)) := by
  simpa only [Nat.add_comm m] using (summable_nat_add_iff m).mpr hf

private lemma tendsto_const_rpow_atTop {b : ℝ} (hb : 1 < b) :
    Tendsto (fun y : ℝ ↦ b ^ y) atTop atTop := by
  have hrew : (fun y : ℝ ↦ b ^ y) = (fun y : ℝ ↦ Real.exp (Real.log b * y)) := by
    ext y; rw [Real.rpow_def_of_pos (zero_lt_one.trans hb), mul_comm]
  rw [hrew]
  exact Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (Real.log_pos hb) tendsto_id)

private lemma tendsto_const_rpow_atBot {b : ℝ} (hb : 1 < b) :
    Tendsto (fun y : ℝ ↦ b ^ y) atBot (nhds 0) := by
  have hrew : (fun y : ℝ ↦ b ^ y) = (fun y : ℝ ↦ Real.exp (Real.log b * y)) := by
    ext y; rw [Real.rpow_def_of_pos (zero_lt_one.trans hb), mul_comm]
  rw [hrew]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos hb) tendsto_id)

private lemma tendsto_two_rpow_neg_mul_atTop {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(c * f n))) atTop (nhds 0) := by
  have hrew : (fun n : ℕ ↦ (2 : ℝ) ^ (-(c * f n))) = fun n : ℕ ↦ ((2 : ℝ) ^ (c * f n))⁻¹ := by
    ext n; rw [Real.rpow_neg (by norm_num)]
  rw [hrew]; exact ((tendsto_const_rpow_atTop (by norm_num : (1 : ℝ) < 2)).comp
    (Tendsto.const_mul_atTop hc hf)).inv_tendsto_atTop

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sub_mul_sqrt_atTop (α : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - α * Real.sqrt n) atTop atTop := by
  have hsq_tendsto := tendsto_sqrt_natCast_atTop
  rw [Filter.tendsto_atTop] at hsq_tendsto ⊢
  intro B
  filter_upwards [hsq_tendsto (max (max B 1) (α + 1))] with n hn
  have h1 : B ≤ Real.sqrt (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2 : 1 ≤ Real.sqrt (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h3 : 1 ≤ Real.sqrt (n : ℝ) - α := by linarith [le_trans (le_max_right _ _) hn]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hprod : Real.sqrt (n : ℝ) * 1 ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) - α) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

private lemma tendsto_hanclExp_atTop {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    Tendsto (hanclExp d ε) atTop atTop :=
  (tendsto_const_rpow_atTop (one_lt_natCast_add_one hd)).comp
    (tendsto_sub_mul_sqrt_atTop (Real.sqrt 2 + ε))

private lemma eventually_natCast_lt_hanclExp {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) < hanclExp d ε n := by
  have hlog_pos : 0 < Real.log (d + 1 : ℝ) := Real.log_pos (one_lt_natCast_add_one hd)
  have hsub := tendsto_sub_mul_sqrt_atTop (Real.sqrt 2 + ε)
  have harg : Tendsto
      (fun n : ℕ ↦ Real.log (d + 1 : ℝ) * ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))
      atTop atTop :=
    Tendsto.const_mul_atTop hlog_pos hsub
  filter_upwards [((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp harg).eventually
      (gt_mem_nhds (by positivity : 0 < Real.log (d + 1 : ℝ) / 2)),
    tendsto_sqrt_natCast_atTop.eventually (eventually_ge_atTop (2 * (Real.sqrt 2 + ε)))] with
    n hn_lim hsn_ge
  set y : ℝ := (n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n
  have hexp_bound : Real.log (d + 1 : ℝ) * y * Real.exp (-(Real.log (d + 1 : ℝ) * y)) <
      Real.log (d + 1 : ℝ) / 2 := by simpa [y] using hn_lim
  have hdiv_lt : y < (1 / 2 : ℝ) * Real.exp (Real.log (d + 1 : ℝ) * y) := by
    have hexp_pos : 0 < Real.exp (Real.log (d + 1 : ℝ) * y) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hexp_bound hexp_pos
    rw [mul_assoc (Real.log (d + 1 : ℝ) * y), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at hmul
    exact lt_of_mul_lt_mul_left (by linarith) hlog_pos.le
  have hhancl : hanclExp d ε n = Real.exp (Real.log (d + 1 : ℝ) * y) := by
    unfold hanclExp; rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  have hn_le_2y : (n : ℝ) ≤ 2 * y := by
    have hsn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hy_def : y = (n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n := rfl
    nlinarith
  linarith

private lemma tendsto_hanclExp_div_rpow_sub_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ hanclExp d ε (n + 1) / (d + 1 : ℝ) ^ ((n : ℝ) - 1))
      atTop (nhds 0) := by
  have hbase_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hrew : (fun n : ℕ ↦ hanclExp d ε (n + 1) / (d + 1 : ℝ) ^ ((n : ℝ) - 1)) =
      (fun n : ℕ ↦ (d + 1 : ℝ) ^ (2 - (Real.sqrt 2 + ε) * Real.sqrt (n + 1 : ℕ))) := by
    ext n; unfold hanclExp; rw [← Real.rpow_sub hbase_pos]; congr 1; push_cast; ring
  rw [hrew]
  have hα : 0 < Real.sqrt 2 + ε := by positivity
  have hmul : Tendsto (fun n : ℕ ↦ (Real.sqrt 2 + ε) * Real.sqrt (n + 1 : ℕ)) atTop atTop :=
    Tendsto.const_mul_atTop hα (tendsto_sqrt_natCast_atTop.comp (tendsto_add_atTop_nat 1))
  have hexp : Tendsto (fun n : ℕ ↦ 2 - (Real.sqrt 2 + ε) * Real.sqrt (n + 1 : ℕ))
      atTop atBot := by
    rw [Filter.tendsto_atTop] at hmul
    rw [Filter.tendsto_atBot]
    intro B
    filter_upwards [hmul (2 - B)] with n hn
    linarith
  exact (tendsto_const_rpow_atBot (one_lt_natCast_add_one hd)).comp hexp

private lemma eventually_mul_hanclExp_le_rpow {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * hanclExp d ε (n + 1) ≤ (d + 1 : ℝ) ^ ((n : ℝ) - 1) := by
  filter_upwards [(tendsto_hanclExp_div_rpow_sub_one hd hε).eventually
    (gt_mem_nhds (inv_pos.mpr hC))] with n hn
  have hden_pos : (0 : ℝ) < (d + 1 : ℝ) ^ ((n : ℝ) - 1) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [div_lt_iff₀ hden_pos] at hn
  have hmul := mul_le_mul_of_nonneg_left hn.le hC.le
  rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hmul

private lemma hanclExp_le_of_sq_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) {n N : ℕ}
    (hN : (Real.sqrt 2 + ε) ^ 2 ≤ (N : ℝ)) (hnN : n ≤ N) :
    hanclExp d ε n ≤ hanclExp d ε N := by
  unfold hanclExp
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_natCast_add_one hd).le ?_
  have hα : 0 ≤ Real.sqrt 2 + ε := by positivity
  have hsN_ge : Real.sqrt 2 + ε ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hα]; exact Real.sqrt_le_sqrt hN
  have hsn_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hnN)
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hsq_N : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hdiff : (0 : ℝ) ≤ (Real.sqrt (N : ℝ) - Real.sqrt (n : ℝ)) *
      (Real.sqrt (N : ℝ) + Real.sqrt (n : ℝ) - (Real.sqrt 2 + ε)) :=
    mul_nonneg (sub_nonneg.mpr hsn_le) (by linarith [Real.sqrt_nonneg (n : ℝ)])
  nlinarith

private lemma eventually_natCast_mul_hanclExp_le_rpow {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * ((N + 1 : ℝ) * hanclExp d ε N) ≤ (d + 1 : ℝ) ^ ((N : ℝ) - 1) := by
  have hα : 0 < Real.sqrt 2 + ε := by positivity
  have hc : 0 < (Real.sqrt 2 + ε) * Real.log 2 := mul_pos hα (Real.log_pos (by norm_num))
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Tendsto.const_mul_atTop hc tendsto_sqrt_natCast_atTop)
  set K : ℝ := 2 * C * ((d + 1 : ℝ) ^ (1 : ℝ)) / (((Real.sqrt 2 + ε) * Real.log 2) ^ 2)
  have hK : 0 < K := by positivity
  filter_upwards [eventually_ge_atTop 1,
    hcomp.eventually (gt_mem_nhds (inv_pos.mpr hK))] with N hN1 hN_lim
  have hN1_le : (N + 1 : ℝ) ≤ 2 * (N : ℝ) := by
    linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hexp_eq : (2 : ℝ) ^ (-((Real.sqrt 2 + ε) * Real.sqrt (N : ℝ))) =
      Real.exp (-(((Real.sqrt 2 + ε) * Real.log 2) * Real.sqrt (N : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  have hbase_le : (d + 1 : ℝ) ^ (1 - (Real.sqrt 2 + ε) * Real.sqrt (N : ℝ)) ≤
      (d + 1 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((Real.sqrt 2 + ε) * Real.sqrt (N : ℝ))) := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num), inv_le_inv₀
      (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)]
    exact Real.rpow_le_rpow (by norm_num) (two_le_natCast_add_one hd) (by positivity)
  have hhancl_eq : hanclExp d ε N = (d + 1 : ℝ) ^ ((N : ℝ) - 1) *
      (d + 1 : ℝ) ^ (1 - (Real.sqrt 2 + ε) * Real.sqrt (N : ℝ)) := by
    unfold hanclExp; rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hprod_lt : C * ((N + 1 : ℝ) *
      ((d + 1 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((Real.sqrt 2 + ε) * Real.sqrt (N : ℝ))))) < 1 := by
    have h1 : C * ((N + 1 : ℝ) *
        ((d + 1 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((Real.sqrt 2 + ε) * Real.sqrt (N : ℝ))))) ≤
        K * ((((Real.sqrt 2 + ε) * Real.log 2) * Real.sqrt (N : ℝ)) ^ 2 *
          Real.exp (-(((Real.sqrt 2 + ε) * Real.log 2) * Real.sqrt (N : ℝ)))) := by
      rw [← hexp_eq, mul_pow, hsq]
      have hK_eq : K * ((((Real.sqrt 2 + ε) * Real.log 2) ^ 2 * (N : ℝ)) *
          (2 : ℝ) ^ (-((Real.sqrt 2 + ε) * Real.sqrt (N : ℝ)))) =
          C * ((2 * (N : ℝ)) * ((d + 1 : ℝ) ^ (1 : ℝ) *
            (2 : ℝ) ^ (-((Real.sqrt 2 + ε) * Real.sqrt (N : ℝ))))) := by dsimp [K]; field_simp
      rw [hK_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN1_le (by positivity)) hC.le
    exact (h1.trans_lt (mul_lt_mul_of_pos_left hN_lim hK)).trans_eq (mul_inv_cancel₀ hK.ne')
  rw [hhancl_eq]
  have hstep : C * ((N + 1 : ℝ) * (d + 1 : ℝ) ^ (1 - (Real.sqrt 2 + ε) * Real.sqrt (N : ℝ))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase_le (by positivity)) hC.le).trans
      hprod_lt.le
  calc C * ((N + 1 : ℝ) * ((d + 1 : ℝ) ^ ((N : ℝ) - 1) *
        (d + 1 : ℝ) ^ (1 - (Real.sqrt 2 + ε) * Real.sqrt (N : ℝ))))
      = (d + 1 : ℝ) ^ ((N : ℝ) - 1) *
          (C * ((N + 1 : ℝ) * (d + 1 : ℝ) ^ (1 - (Real.sqrt 2 + ε) * Real.sqrt (N : ℝ)))) := by ring
    _ ≤ (d + 1 : ℝ) ^ ((N : ℝ) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (by positivity) _)
    _ = (d + 1 : ℝ) ^ ((N : ℝ) - 1) := mul_one _

private lemma a0_mul_two_rpow_le_of_step {d N₀ : ℕ} {a0 : ℕ → ℕ}
    (ha0_pos : ∀ m, N₀ ≤ m → 0 < a0 m)
    (ha0_step : ∀ m, N₀ ≤ m →
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((m : ℝ) - 1)) ≤ (a0 (m + 1) : ℝ) / (a0 m : ℝ))
    {N : ℕ} (hN : N₀ ≤ N) (k : ℕ) :
    (a0 (N + 1) : ℝ) *
        (2 : ℝ) ^ (∑ j ∈ Finset.range k, (d + 1 : ℝ) ^ ((N + j : ℕ) : ℝ)) ≤
      (a0 (N + 1 + k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Real.rpow_add (by norm_num), ← mul_assoc]
    have hm : N₀ ≤ N + 1 + k := by omega
    have hstep := ha0_step (N + 1 + k) hm
    rw [le_div_iff₀ (Nat.cast_pos.mpr (ha0_pos _ hm)), mul_comm] at hstep
    have hcast : ((N + 1 + k : ℕ) : ℝ) - 1 = ((N + k : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    have hadd : N + 1 + (k + 1) = N + 1 + k + 1 := by omega
    rw [hadd]
    exact le_trans (mul_le_mul_of_nonneg_right ih (Real.rpow_nonneg (by norm_num) _)) hstep

private lemma term_le_geometric_tail {d N : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {a0 ai bi : ℕ → ℕ}
    (ha0_pos : ∀ m, N ≤ m → 0 < a0 m) (hai_pos : ∀ m, N ≤ m → 0 < ai m)
    (ha0_step : ∀ m, N ≤ m →
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((m : ℝ) - 1)) ≤ (a0 (m + 1) : ℝ) / (a0 m : ℝ))
    (hb_le : ∀ m, N ≤ m → (bi m : ℝ) ≤ (2 : ℝ) ^ hanclExp d ε m)
    (hai_ge : ∀ m, N ≤ m → (a0 m : ℝ) ≤ (ai m : ℝ) * (2 : ℝ) ^ hanclExp d ε m)
    (hexp_le : ∀ m, N ≤ m → 2 * hanclExp d ε (m + 1) ≤ (1 / 2 : ℝ) * (d + 1 : ℝ) ^ ((m : ℝ) - 1))
    (k : ℕ) :
    (bi (N + 1 + k) : ℝ) / (ai (N + 1 + k) : ℝ) ≤
      ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a0 (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ k := by
  have hm : N ≤ N + 1 + k := by omega
  have ha0_m_pos : (0 : ℝ) < (a0 (N + 1 + k) : ℝ) := Nat.cast_pos.mpr (ha0_pos _ hm)
  have hai_m_pos : (0 : ℝ) < (ai (N + 1 + k) : ℝ) := Nat.cast_pos.mpr (hai_pos _ hm)
  have ha0_N1_pos : (0 : ℝ) < (a0 (N + 1) : ℝ) := Nat.cast_pos.mpr (ha0_pos _ (by omega))
  have hstep1 : (bi (N + 1 + k) : ℝ) / (ai (N + 1 + k) : ℝ) ≤
      (2 : ℝ) ^ (2 * hanclExp d ε (N + 1 + k)) / (a0 (N + 1 + k) : ℝ) := by
    rw [div_le_div_iff₀ hai_m_pos ha0_m_pos]
    have hpow : (2 : ℝ) ^ (2 * hanclExp d ε (N + 1 + k)) =
        (2 : ℝ) ^ hanclExp d ε (N + 1 + k) * (2 : ℝ) ^ hanclExp d ε (N + 1 + k) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (bi (N + 1 + k) : ℝ) * (a0 (N + 1 + k) : ℝ)
        ≤ (2 : ℝ) ^ hanclExp d ε (N + 1 + k) *
            ((ai (N + 1 + k) : ℝ) * (2 : ℝ) ^ hanclExp d ε (N + 1 + k)) :=
          mul_le_mul (hb_le _ hm) (hai_ge _ hm) (Nat.cast_nonneg _)
            (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (2 * hanclExp d ε (N + 1 + k)) * (ai (N + 1 + k) : ℝ) := by rw [hpow]; ring
  cases k with
  | zero => simp only [Nat.add_zero, pow_zero, mul_one] at hstep1 ⊢; exact hstep1
  | succ k' =>
    have hle_exp : k' + 1 ≤ N + k' := by omega
    have ha0_grow := a0_mul_two_rpow_le_of_step ha0_pos ha0_step le_rfl (k' + 1)
    have hsum_ge : (d + 1 : ℝ) ^ ((N + k' : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range (k' + 1), (d + 1 : ℝ) ^ ((N + j : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (d + 1 : ℝ) ^ ((N + j : ℕ) : ℝ))
        (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        (Finset.mem_range.mpr (Nat.lt_succ_self k'))
    have hexp_k := hexp_le (N + k' + 1) (by omega)
    have hadd_eq : N + k' + 1 + 1 = N + 1 + (k' + 1) := by omega
    have hsub_eq : ((N + k' + 1 : ℕ) : ℝ) - 1 = ((N + k' : ℕ) : ℝ) := by push_cast; ring
    rw [hadd_eq, hsub_eq] at hexp_k
    have hhalf_ge : ((k' + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (d + 1 : ℝ) ^ ((N + k' : ℕ) : ℝ) := by
      have hpow_ge : (2 : ℝ) ^ (k' + 1) ≤ (d + 1 : ℝ) ^ ((N + k' : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast]
        calc (2 : ℝ) ^ ((k' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N + k' : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_le (α := ℝ).mpr hle_exp)
          _ ≤ (d + 1 : ℝ) ^ ((N + k' : ℕ) : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (two_le_natCast_add_one hd) (Nat.cast_nonneg _)
      have hnat_le : 2 * (k' + 1) ≤ 2 ^ (k' + 1) := by
        have hk2 : k' + 1 ≤ 2 ^ k' := Nat.succ_le_of_lt k'.lt_two_pow_self
        have hpow_succ : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
        omega
      have hnat_le' : (2 : ℝ) * ((k' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k' + 1) := by exact_mod_cast hnat_le
      linarith
    have hexp_diff : 2 * hanclExp d ε (N + 1 + (k' + 1)) -
        ∑ j ∈ Finset.range (k' + 1), (d + 1 : ℝ) ^ ((N + j : ℕ) : ℝ) ≤
        -((k' + 1 : ℕ) : ℝ) := by linarith
    have hpow_neg : (2 : ℝ) ^ (-((k' + 1 : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ (k' + 1) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) :=
      Real.one_le_rpow (by norm_num) (by have := hanclExp_pos d ε (N + 1); linarith)
    have hden_pos : (0 : ℝ) < (a0 (N + 1) : ℝ) *
        (2 : ℝ) ^ (∑ j ∈ Finset.range (k' + 1), (d + 1 : ℝ) ^ ((N + j : ℕ) : ℝ)) := by
      positivity
    calc (bi (N + 1 + (k' + 1)) : ℝ) / (ai (N + 1 + (k' + 1)) : ℝ)
        ≤ (2 : ℝ) ^ (2 * hanclExp d ε (N + 1 + (k' + 1))) / (a0 (N + 1 + (k' + 1)) : ℝ) :=
          hstep1
      _ ≤ (2 : ℝ) ^ (2 * hanclExp d ε (N + 1 + (k' + 1))) /
            ((a0 (N + 1) : ℝ) *
              (2 : ℝ) ^ (∑ j ∈ Finset.range (k' + 1), (d + 1 : ℝ) ^ ((N + j : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) hden_pos ha0_grow
      _ = ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1 + (k' + 1)) -
            ∑ j ∈ Finset.range (k' + 1), (d + 1 : ℝ) ^ ((N + j : ℕ) : ℝ))) /
            (a0 (N + 1) : ℝ) := by rw [Real.rpow_sub (by norm_num)]; ring
      _ ≤ ((2 : ℝ) ^ (-((k' + 1 : ℕ) : ℝ))) / (a0 (N + 1) : ℝ) :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_diff) ha0_N1_pos.le
      _ ≤ ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) * (2 : ℝ) ^ (-((k' + 1 : ℕ) : ℝ))) /
            (a0 (N + 1) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ ha0_N1_pos.le
          simpa using mul_le_mul_of_nonneg_right hge1 (Real.rpow_nonneg (by norm_num) _)
      _ = ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a0 (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ (k' + 1) := by
          rw [hpow_neg]; ring

/-- Natural-exponent bridge for Hančl's super-doubly-exponential growth condition on `a 0`:
if `a 0 n * 2 ^ ((d + 1) ^ (n - 1)) ≤ a 0 (n + 1)` eventually and `0 < a 0 n` for all `n`,
then `(2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤ (a 0 (n + 1) : ℝ) / (a 0 n : ℝ)` eventually. -/
theorem hancl_rpow_growth_of_nat_pow {d : ℕ} {a0 : ℕ → ℕ}
    (ha0_pos : ∀ n, 0 < a0 n)
    (ha0_nat : ∀ᶠ n : ℕ in atTop, a0 n * 2 ^ ((d + 1) ^ (n - 1)) ≤ a0 (n + 1)) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤ (a0 (n + 1) : ℝ) / (a0 n : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, ha0_nat] with n hn1 hn
  have hcast : (a0 n : ℝ) * (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤ (a0 (n + 1) : ℝ) := by
    have hnat_cast : ((a0 n * 2 ^ ((d + 1) ^ (n - 1)) : ℕ) : ℝ) ≤ (a0 (n + 1) : ℝ) :=
      Nat.cast_le.mpr hn
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
      Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast ((d : ℝ) + 1),
      Nat.cast_sub hn1, Nat.cast_one] at hnat_cast
    exact hnat_cast
  rw [le_div_iff₀ (Nat.cast_pos.mpr (ha0_pos n)), mul_comm]
  exact hcast

private lemma summable_and_eventually_tail_bound {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a0 ai bi : ℕ → ℕ}
    (ha0_pos : ∀ n, 0 < a0 n) (hai_pos : ∀ n, 0 < ai n)
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤ (a0 (n + 1) : ℝ) / (a0 n : ℝ))
    (hb_bound : ∀ᶠ n : ℕ in atTop, (bi n : ℝ) < (2 : ℝ) ^ hanclExp d ε n)
    (ha_lower : ∀ᶠ n : ℕ in atTop, (a0 n : ℝ) < (ai n : ℝ) * (2 : ℝ) ^ hanclExp d ε n) :
    Summable (fun n : ℕ ↦ (bi n : ℝ) / (ai n : ℝ)) ∧
      ∀ᶠ N : ℕ in atTop,
        ∑' k : ℕ, (bi (N + 1 + k) : ℝ) / (ai (N + 1 + k) : ℝ) ≤
          2 * ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a0 (N + 1) : ℝ)) := by
  have hev := (eventually_ge_atTop 1).and (ha0_growth.and (hb_bound.and (ha_lower.and
    (eventually_mul_hanclExp_le_rpow hd hε (by norm_num : (0 : ℝ) < 4)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hdom : ∀ M : ℕ, N₀ ≤ M → ∀ k : ℕ,
      (bi (M + 1 + k) : ℝ) / (ai (M + 1 + k) : ℝ) ≤
        ((2 : ℝ) ^ (2 * hanclExp d ε (M + 1)) / (a0 (M + 1) : ℝ)) * (1 / 2 : ℝ) ^ k :=
    fun M hM k ↦ term_le_geometric_tail hd (le_trans (hN₀ N₀ le_rfl).1 hM)
      (fun m _ ↦ ha0_pos m) (fun m _ ↦ hai_pos m) (fun m hm ↦ (hN₀ m (le_trans hM hm)).2.1)
      (fun m hm ↦ (hN₀ m (le_trans hM hm)).2.2.1.le)
      (fun m hm ↦ (hN₀ m (le_trans hM hm)).2.2.2.1.le)
      (fun m hm ↦ by linarith [(hN₀ m (le_trans hM hm)).2.2.2.2]) k
  have hdom_shift : ∀ k : ℕ,
      (bi (k + (N₀ + 1)) : ℝ) / (ai (k + (N₀ + 1)) : ℝ) ≤
        ((2 : ℝ) ^ (2 * hanclExp d ε (N₀ + 1)) / (a0 (N₀ + 1) : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k; rw [Nat.add_comm]; exact hdom N₀ le_rfl k
  have hsum : Summable (fun n : ℕ ↦ (bi n : ℝ) / (ai n : ℝ)) :=
    (summable_nat_add_iff (N₀ + 1)).mp
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom_shift
        (summable_geometric_two.mul_left _))
  refine ⟨hsum, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  generalize hCN : ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a0 (N + 1) : ℝ)) = C_N
  have hdom' : ∀ k : ℕ, (bi (N + 1 + k) : ℝ) / (ai (N + 1 + k) : ℝ) ≤ C_N * (1 / 2 : ℝ) ^ k := by
    rw [← hCN]; exact hdom N hN
  calc ∑' k : ℕ, (bi (N + 1 + k) : ℝ) / (ai (N + 1 + k) : ℝ)
      ≤ ∑' k : ℕ, C_N * (1 / 2 : ℝ) ^ k :=
        (summable_shift_add hsum (N + 1)).tsum_le_tsum hdom' (summable_geometric_two.mul_left _)
    _ = C_N * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = 2 * C_N := by rw [tsum_geometric_two]; ring

/-- Summability of the rational series $\sum_{n=0}^\infty b_{i, n} / a_{i, n}$ for every
index $i \in \mathrm{Fin}\ d$ under Hančl's growth and proximity hypotheses. -/
theorem hancl_summable {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n)
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (i : Fin d) :
    Summable (fun n : ℕ ↦ (b i n : ℝ) / (a i n : ℝ)) :=
  (summable_and_eventually_tail_bound hd hε (ha_pos ⟨0, hd⟩) (ha_pos i) ha0_growth
    (hb_bound i) (ha_lower i)).1

private lemma partial_sum_mul_dvd_is_int {N : ℕ} {a b : ℕ → ℕ} {L : ℕ}
    (ha_pos : ∀ n ∈ Finset.range (N + 1), 0 < a n)
    (hdvd : ∀ n ∈ Finset.range (N + 1), a n ∣ L) :
    ∃ z : ℤ, (L : ℝ) * ∑ n ∈ Finset.range (N + 1), (b n : ℝ) / (a n : ℝ) = (z : ℝ) := by
  refine ⟨∑ n ∈ Finset.range (N + 1), ((b n * (L / a n) : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hpos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (ha_pos n hn)
  have hL : (L : ℝ) = (a n : ℝ) * ((L / a n : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast (Nat.mul_div_cancel' (hdvd n hn)).symm
  rw [Int.cast_natCast, Nat.cast_mul, hL]
  field_simp [hpos.ne']

private lemma abs_sum_tails_step {d : ℕ} (hd : 1 ≤ d) {c : Fin d → ℤ} {i₀ : Fin d}
    (hi₀_ne : c i₀ ≠ 0) (hi₀_max : ∀ j : Fin d, c j ≠ 0 → j ≤ i₀)
    {M B : ℝ} (hM_ge : ∑ i : Fin d, |(c i : ℝ)| ≤ M)
    {T : Fin d → ℝ} (hT_nonneg : ∀ i, 0 ≤ T i) (hTi₀_pos : 0 < T i₀)
    (hdom_j : ∀ j : Fin d, j < i₀ → |(c j : ℝ)| * T j ≤ (1 / (2 * (d : ℝ))) * T i₀)
    (htail_le : ∀ i : Fin d, T i ≤ B) :
    0 < |∑ i : Fin d, (c i : ℝ) * T i| ∧
      |∑ i : Fin d, (c i : ℝ) * T i| ≤ M * B := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hci₀_ge : (1 : ℝ) ≤ |(c i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀_ne
  have hsum_split : ∑ i : Fin d, (c i : ℝ) * T i =
      (c i₀ : ℝ) * T i₀ + ∑ j ∈ Finset.univ.erase i₀, (c j : ℝ) * T j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have herase_le : |∑ j ∈ Finset.univ.erase i₀, (c j : ℝ) * T j| ≤ (1 / 2 : ℝ) * T i₀ := by
    have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Finset.card_erase_le.trans_eq (Fintype.card_fin d)
    calc |∑ j ∈ Finset.univ.erase i₀, (c j : ℝ) * T j|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |(c j : ℝ)| * T j :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hT_nonneg j)])
      _ ≤ ∑ _j ∈ Finset.univ.erase i₀, (1 / (2 * (d : ℝ))) * T i₀ :=
          Finset.sum_le_sum fun j hj ↦ by
            by_cases hcj : c j = 0
            · rw [hcj, Int.cast_zero, abs_zero, zero_mul]; positivity
            · exact hdom_j j (lt_of_le_of_ne (hi₀_max j hcj) (Finset.mem_erase.mp hj).1)
      _ = ((Finset.univ.erase i₀).card : ℝ) * ((1 / (2 * (d : ℝ))) * T i₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((1 / (2 * (d : ℝ))) * T i₀) := by gcongr
      _ = (1 / 2 : ℝ) * T i₀ := by field_simp [hd_pos.ne']
  have hlower : (1 / 2 : ℝ) * T i₀ ≤ |∑ i : Fin d, (c i : ℝ) * T i| := by
    rw [hsum_split]
    have hrev := abs_sub_abs_le_abs_sub ((c i₀ : ℝ) * T i₀)
      (-(∑ j ∈ Finset.univ.erase i₀, (c j : ℝ) * T j))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (hT_nonneg i₀)] at hrev
    linarith [mul_le_mul_of_nonneg_right hci₀_ge (hT_nonneg i₀)]
  have hupper : |∑ i : Fin d, (c i : ℝ) * T i| ≤ M * B := by
    calc |∑ i : Fin d, (c i : ℝ) * T i|
        ≤ ∑ i : Fin d, |(c i : ℝ)| * T i :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hT_nonneg i)])
      _ ≤ (∑ i : Fin d, |(c i : ℝ)|) * B := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (htail_le i) (abs_nonneg _)
      _ ≤ M * B := mul_le_mul_of_nonneg_right hM_ge ((hT_nonneg i₀).trans (htail_le i₀))
  exact ⟨lt_of_lt_of_le (by positivity) hlower, hupper⟩

private lemma abs_tail_linear_comb_bounds {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop, (b i n : ℝ) < (2 : ℝ) ^ hanclExp d ε n)
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) * (2 : ℝ) ^ hanclExp d ε n)
    {c : Fin d → ℤ} (hc : ∃ i, c i ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      0 < |∑ i : Fin d, (c i : ℝ) * ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ)| ∧
        |∑ i : Fin d, (c i : ℝ) * ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ)| ≤
          (1 + ∑ i : Fin d, |(c i : ℝ)|) *
            (2 * ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ))) := by
  classical
  have hsum : ∀ i : Fin d, Summable (fun n : ℕ ↦ (b i n : ℝ) / (a i n : ℝ)) :=
    fun i ↦ (summable_and_eventually_tail_bound hd hε (ha_pos ⟨0, hd⟩) (ha_pos i) ha0_growth
      (hb_bound i) (ha_lower i)).1
  have htail_all : ∀ᶠ N : ℕ in atTop, ∀ i : Fin d,
      ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ) ≤
        2 * ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ)) := by
    rw [eventually_all]
    exact fun i ↦ (summable_and_eventually_tail_bound hd hε (ha_pos ⟨0, hd⟩) (ha_pos i)
      ha0_growth (hb_bound i) (ha_lower i)).2
  let S_idx : Finset (Fin d) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hS_ne : S_idx.Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin d := S_idx.max' hS_ne
  have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2
  have hi₀_max : ∀ j : Fin d, c j ≠ 0 → j ≤ i₀ :=
    fun j hj ↦ Finset.le_max' S_idx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  generalize hM_def : (1 + ∑ i : Fin d, |(c i : ℝ)|) = M
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, |(c i : ℝ)| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < 1 / (2 * (d : ℝ) * M) := by positivity
  have hratio_ev : ∀ᶠ n : ℕ in atTop, ∀ j : Fin d, j < i₀ →
      (b j n : ℝ) / (a j n : ℝ) ≤
        (1 / (2 * (d : ℝ) * M)) * ((b i₀ n : ℝ) / (a i₀ n : ℝ)) := by
    rw [eventually_all]
    intro j
    by_cases hji : j < i₀
    · filter_upwards [(hdom i₀ j hji).eventually (gt_mem_nhds hη_pos), hb_pos i₀] with n hlim hbi₀
      intro _
      have hai₀_pos : (0 : ℝ) < (a i₀ n : ℝ) := Nat.cast_pos.mpr (ha_pos i₀ n)
      have haj_pos : (0 : ℝ) < (a j n : ℝ) := Nat.cast_pos.mpr (ha_pos j n)
      have hbi₀_pos : (0 : ℝ) < (b i₀ n : ℝ) := Nat.cast_pos.mpr hbi₀
      have hratio_eq : ((a i₀ n : ℝ) * (b j n : ℝ)) / ((b i₀ n : ℝ) * (a j n : ℝ)) =
          ((b j n : ℝ) / (a j n : ℝ)) / ((b i₀ n : ℝ) / (a i₀ n : ℝ)) := by
        field_simp [hai₀_pos.ne', haj_pos.ne', hbi₀_pos.ne']
      rw [hratio_eq, div_lt_iff₀ (div_pos hbi₀_pos hai₀_pos)] at hlim
      exact hlim.le
    · exact Eventually.of_forall fun _ h ↦ False.elim (hji h)
  have hb_succ : ∀ᶠ N : ℕ in atTop, ∀ i : Fin d, 0 < b i (N + 1) :=
    eventually_all.mpr fun i ↦ (tendsto_add_atTop_nat 1).eventually (hb_pos i)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hratio_ev
  filter_upwards [eventually_ge_atTop N₁, htail_all, hb_succ] with N hN_ge htail hb_pos_N1
  refine abs_sum_tails_step hd hi₀_ne hi₀_max (by linarith)
    (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) ?_ ?_ htail
  · refine Summable.tsum_pos (summable_shift_add (hsum i₀) (N + 1)) (fun _ ↦ by positivity) 0 ?_
    have hb_N1 : 0 < b i₀ (N + 1) := hb_pos_N1 i₀
    have ha_N1 : 0 < a i₀ (N + 1) := ha_pos i₀ (N + 1)
    positivity
  · intro j hji
    generalize hTi₀ : (∑' k : ℕ, (b i₀ (N + 1 + k) : ℝ) / (a i₀ (N + 1 + k) : ℝ)) = Ti₀
    have hTj_le : (∑' k : ℕ, (b j (N + 1 + k) : ℝ) / (a j (N + 1 + k) : ℝ)) ≤
        (1 / (2 * (d : ℝ) * M)) * Ti₀ := by
      rw [← hTi₀]
      calc ∑' k : ℕ, (b j (N + 1 + k) : ℝ) / (a j (N + 1 + k) : ℝ)
          ≤ ∑' k : ℕ, (1 / (2 * (d : ℝ) * M)) *
              ((b i₀ (N + 1 + k) : ℝ) / (a i₀ (N + 1 + k) : ℝ)) :=
            (summable_shift_add (hsum j) (N + 1)).tsum_le_tsum
              (fun k ↦ hN₁ (N + 1 + k) (by omega) j hji)
              ((summable_shift_add (hsum i₀) (N + 1)).mul_left _)
        _ = (1 / (2 * (d : ℝ) * M)) *
              (∑' k : ℕ, (b i₀ (N + 1 + k) : ℝ) / (a i₀ (N + 1 + k) : ℝ)) := tsum_mul_left
    have hcj_le : |(c j : ℝ)| ≤ M := by
      have hle_sum : |(c j : ℝ)| ≤ ∑ i : Fin d, |(c i : ℝ)| :=
        Finset.single_le_sum (f := fun i : Fin d ↦ |(c i : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      linarith
    have hcoeff_le : M * (1 / (2 * (d : ℝ) * M)) = 1 / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne', hM_pos.ne']
    calc |(c j : ℝ)| * (∑' k : ℕ, (b j (N + 1 + k) : ℝ) / (a j (N + 1 + k) : ℝ))
        ≤ M * ((1 / (2 * (d : ℝ) * M)) * Ti₀) :=
          mul_le_mul hcj_le hTj_le (tsum_nonneg fun _ ↦ by positivity) hM_pos.le
      _ = (M * (1 / (2 * (d : ℝ) * M))) * Ti₀ := by ring
      _ = (1 / (2 * (d : ℝ))) * Ti₀ := by rw [hcoeff_le]

private lemma contradiction_of_exists_denom_seq {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop, (b i n : ℝ) < (2 : ℝ) ^ hanclExp d ε n)
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) * (2 : ℝ) ^ hanclExp d ε n)
    (L : ℕ → ℕ) (hL_pos : ∀ᶠ N : ℕ in atTop, 0 < L N)
    (hL_dvd : ∀ᶠ N : ℕ in atTop, ∀ i : Fin d, ∀ n ∈ Finset.range (N + 1), a i n ∣ L N)
    (hL_freq : ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
      (L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ) < η) :
    ¬ ∃ (c₀ : ℤ) (c : Fin d → ℤ), (c₀ ≠ 0 ∨ ∃ i, c i ≠ 0) ∧
      (c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) * (∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ)) = 0 := by
  rintro ⟨c₀, c, hne, hrel⟩
  by_cases hc : ∃ i, c i ≠ 0
  · have hsum : ∀ i : Fin d, Summable (fun n : ℕ ↦ (b i n : ℝ) / (a i n : ℝ)) :=
      fun i ↦ (summable_and_eventually_tail_bound hd hε (ha_pos ⟨0, hd⟩) (ha_pos i) ha0_growth
        (hb_bound i) (ha_lower i)).1
    set M : ℝ := 1 + ∑ i : Fin d, |(c i : ℝ)|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin d, |(c i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hfreq_scaled : ∃ᶠ N : ℕ in atTop,
        2 * M *
          ((L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ)) < 1 := by
      refine (hL_freq (1 / (2 * M)) (by positivity)).mono fun N hN ↦ ?_
      have hmul := mul_lt_mul_of_pos_left hN (by positivity : 0 < 2 * M)
      rwa [mul_one_div_cancel (by positivity)] at hmul
    have hbounds := abs_tail_linear_comb_bounds hd hε ha_pos hb_pos ha0_growth hb_bound
      hdom ha_lower hc
    obtain ⟨N, hN_lt, hN_pos, hN_dvd, hN_bnd⟩ :=
      (hfreq_scaled.and_eventually (hL_pos.and (hL_dvd.and hbounds))).exists
    have hsplit_rel :
        ((L N : ℝ) * ((c₀ : ℝ) +
          ∑ i : Fin d, (c i : ℝ) * ∑ n ∈ Finset.range (N + 1), (b i n : ℝ) / (a i n : ℝ))) +
        ((L N : ℝ) * ∑ i : Fin d, (c i : ℝ) *
          ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ)) = 0 := by
      have hdecomp : ∀ i : Fin d,
          ∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ) =
            (∑ n ∈ Finset.range (N + 1), (b i n : ℝ) / (a i n : ℝ)) +
              ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ) := by
        intro i
        have h1 := ((hsum i).sum_add_tsum_nat_add (N + 1)).symm
        simpa only [Nat.add_comm _ (N + 1)] using h1
      have hlin : (c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) * (∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ)) =
          ((c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) *
            ∑ n ∈ Finset.range (N + 1), (b i n : ℝ) / (a i n : ℝ)) +
          ∑ i : Fin d, (c i : ℝ) *
            ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ) := by
        simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]; ring
      rw [← mul_add, ← hlin, hrel, mul_zero]
    have hint_part : ∃ z : ℤ,
        (L N : ℝ) * ((c₀ : ℝ) +
          ∑ i : Fin d, (c i : ℝ) * ∑ n ∈ Finset.range (N + 1), (b i n : ℝ) / (a i n : ℝ)) =
        (z : ℝ) := by
      choose z_i hz_i using fun i : Fin d ↦
        partial_sum_mul_dvd_is_int (b := b i) (fun n _ ↦ ha_pos i n) (hN_dvd i)
      refine ⟨(L N : ℤ) * c₀ + ∑ i : Fin d, c i * z_i i, ?_⟩
      push_cast; rw [mul_add, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← hz_i i]; ring
    obtain ⟨z, hz⟩ := hint_part
    have hLN_pos : (0 : ℝ) < (L N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz, hz0, Int.cast_zero, zero_add, mul_eq_zero] at hsplit_rel
      rcases hsplit_rel with hL0 | htail0
      · exact hLN_pos.ne' hL0
      · rw [htail0, abs_zero] at hN_bnd; exact lt_irrefl 0 hN_bnd.1
    have hz_ge : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      exact_mod_cast this
    have hz_eq_tail : |(z : ℝ)| =
        (L N : ℝ) * |∑ i : Fin d, (c i : ℝ) *
          ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ)| := by
      have hneg : (z : ℝ) = -((L N : ℝ) * ∑ i : Fin d, (c i : ℝ) *
          ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ)) := by linarith
      rw [hneg, abs_neg, abs_mul, abs_of_pos hLN_pos]
    have hupper : |(z : ℝ)| ≤
        2 * M *
          ((L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ)) := by
      rw [hz_eq_tail]
      calc (L N : ℝ) * |∑ i : Fin d, (c i : ℝ) *
              ∑' k : ℕ, (b i (N + 1 + k) : ℝ) / (a i (N + 1 + k) : ℝ)|
          ≤ (L N : ℝ) * (M *
              (2 * ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hN_bnd.2 hLN_pos.le
        _ = 2 * M *
              ((L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ)) := by
            ring
    linarith
  · push Not at hc
    rcases hne with hc₀ | ⟨i, hi⟩
    · simp only [hc, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Int.cast_eq_zero] at hrel
      exact hc₀ hrel
    · exact False.elim (hi (hc i))

private lemma dvd_of_step_dvd {N₀ : ℕ} {f : ℕ → ℕ} (hstep : ∀ m, N₀ ≤ m → f m ∣ f (m + 1))
    {n N : ℕ} (hn : N₀ ≤ n) (hnN : n ≤ N) : f n ∣ f N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : n + (k + 1) = n + k + 1 := by omega
    rw [hadd]
    exact dvd_trans (ih (by omega)) (hstep (n + k) (by omega))

/-- Absence of nontrivial integer linear relations among $1$ and the $d$ fast-converging
rational series $\sum_{n=0}^\infty b_{i, n} / a_{i, n}$ when $a_{i, n} \mid a_{0, n}$
eventually for every $i \in \mathrm{Fin}\ d$. In this divisibility-aligned case, no upper
growth bound on $a_{0, n}$ is required. -/
theorem hancl_not_exists_int_linearCombination_of_dvd {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1))
    (ha_dvd : ∀ i, ∀ᶠ n : ℕ in atTop, a i n ∣ a ⟨0, hd⟩ n)
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) :
    ¬ ∃ (c₀ : ℤ) (c : Fin d → ℤ), (c₀ ≠ 0 ∨ ∃ i, c i ≠ 0) ∧
      (c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) * (∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ)) = 0 := by
  have hev := (eventually_ge_atTop 1).and (ha0_dvd.and ((eventually_all.mpr ha_dvd).and
    (ha0_growth.and (eventually_mul_hanclExp_le_rpow hd hε (by norm_num : (0 : ℝ) < 4)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let C₀ : ℕ := ∏ i : Fin d, ∏ n ∈ Finset.range N₀, a i n
  have hC₀_pos : 0 < C₀ := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun n _ ↦ ha_pos i n
  let L : ℕ → ℕ := fun N ↦ C₀ * a ⟨0, hd⟩ N
  refine contradiction_of_exists_denom_seq hd hε ha_pos hb_pos ha0_growth hb_bound
    hdom ha_lower L (Eventually.of_forall fun N ↦ Nat.mul_pos hC₀_pos (ha_pos ⟨0, hd⟩ N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with N hN i n hn
    have hn_lt : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    by_cases hn_small : n < N₀
    · exact dvd_mul_of_dvd_left (dvd_trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hn_small))
        (Finset.dvd_prod_of_mem (fun j ↦ ∏ m ∈ Finset.range N₀, a j m) (Finset.mem_univ i))) _
    · push Not at hn_small
      exact dvd_mul_of_dvd_right (dvd_trans ((hN₀ n hn_small).2.2.1 i)
        (dvd_of_step_dvd (fun m hm ↦ (hN₀ m hm).2.1) hn_small hn_lt)) _
  · have hbound_ev : ∀ᶠ N : ℕ in atTop,
        0 ≤ (L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ) ∧
          (L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ) ≤
            (C₀ : ℝ) * (2 : ℝ) ^ (-((1 / 2 : ℝ) * (d + 1 : ℝ) ^ ((N : ℝ) - 1))) := by
      filter_upwards [eventually_ge_atTop N₀] with N hN
      refine ⟨by positivity, ?_⟩
      have ha0N_pos : (0 : ℝ) < (a ⟨0, hd⟩ N : ℝ) := Nat.cast_pos.mpr (ha_pos ⟨0, hd⟩ N)
      have hgrow := (hN₀ N hN).2.2.2.1
      rw [le_div_iff₀ ha0N_pos] at hgrow
      have hgrow' : (a ⟨0, hd⟩ N : ℝ) * (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((N : ℝ) - 1)) ≤
          (a ⟨0, hd⟩ (N + 1) : ℝ) := by linarith
      have hexp_diff : 2 * hanclExp d ε (N + 1) - (d + 1 : ℝ) ^ ((N : ℝ) - 1) ≤
          -((1 / 2 : ℝ) * (d + 1 : ℝ) ^ ((N : ℝ) - 1)) := by linarith [(hN₀ N hN).2.2.2.2]
      have hden_pos : (0 : ℝ) < (a ⟨0, hd⟩ N : ℝ) * (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((N : ℝ) - 1)) := by
        positivity
      have hquot_eq : (L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) /
            ((a ⟨0, hd⟩ N : ℝ) * (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((N : ℝ) - 1))) =
          (C₀ : ℝ) * ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1) - (d + 1 : ℝ) ^ ((N : ℝ) - 1))) := by
        have hL_def : L N = C₀ * a ⟨0, hd⟩ N := rfl
        rw [hL_def, Nat.cast_mul, mul_comm (C₀ : ℝ) (a ⟨0, hd⟩ N : ℝ), mul_assoc,
          mul_div_mul_left _ _ ha0N_pos.ne', mul_div_assoc,
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      calc (L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ)
          ≤ (L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) /
              ((a ⟨0, hd⟩ N : ℝ) * (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((N : ℝ) - 1))) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hgrow'
        _ = (C₀ : ℝ) * ((2 : ℝ) ^ (2 * hanclExp d ε (N + 1) - (d + 1 : ℝ) ^ ((N : ℝ) - 1))) :=
            hquot_eq
        _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ (-((1 / 2 : ℝ) * (d + 1 : ℝ) ^ ((N : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_diff) (Nat.cast_nonneg _)
    have hrhs_lim : Tendsto
        (fun N : ℕ ↦ (C₀ : ℝ) * (2 : ℝ) ^ (-((1 / 2 : ℝ) * (d + 1 : ℝ) ^ ((N : ℝ) - 1))))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (d + 1 : ℝ) ^ ((N : ℝ) - 1)) atTop atTop :=
        (tendsto_const_rpow_atTop (one_lt_natCast_add_one hd)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_two_rpow_neg_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) h1).const_mul
        (C₀ : ℝ)
    have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (hbound_ev.mono fun _ h ↦ h.1) (hbound_ev.mono fun _ h ↦ h.2)
    intro η hη
    exact (hlim.eventually (gt_mem_nhds hη)).frequently

private lemma prod_two_rpow {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∏ x ∈ s, (2 : ℝ) ^ f x) = (2 : ℝ) ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Real.rpow_add (by norm_num), ih]

private lemma natCast_eq_two_rpow_log_div {m : ℕ} (hm : 0 < m) :
    (m : ℝ) = (2 : ℝ) ^ (Real.log (m : ℝ) / Real.log 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2, Real.exp_log hm_pos]

private lemma prod_other_indices_le_two_rpow {d N₀ N : ℕ} {ε : ℝ} (hd : 1 < d) (hε : 0 < ε)
    (hM₀ : (Real.sqrt 2 + ε) ^ 2 ≤ (N : ℝ)) {a : Fin d → ℕ → ℕ}
    (ha0_pos : ∀ m, 0 < a ⟨0, by omega⟩ m)
    (hain_le : ∀ i : Fin d, ∀ m, N₀ ≤ m →
      (a i m : ℝ) ≤ (a ⟨0, by omega⟩ m : ℝ) * (2 : ℝ) ^ hanclExp d ε m) :
    (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), ∏ n ∈ Finset.Icc N₀ N, (a i n : ℝ)) ≤
      (2 : ℝ) ^ (((d : ℝ) - 1) *
          (∑ n ∈ Finset.Icc N₀ N, Real.log (a ⟨0, by omega⟩ n : ℝ) / Real.log 2) +
        (d : ℝ) * ((N + 1 : ℝ) * hanclExp d ε N)) := by
  have hd1 : 1 ≤ d := by omega
  let u : ℕ → ℝ := fun n ↦ Real.log (a ⟨0, by omega⟩ n : ℝ) / Real.log 2
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ div_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr (ha0_pos n))) (Real.log_pos (by norm_num)).le
  have hprod_a0 : (∏ n ∈ Finset.Icc N₀ N, (a ⟨0, by omega⟩ n : ℝ)) =
      (2 : ℝ) ^ (∑ n ∈ Finset.Icc N₀ N, u n) := by
    rw [← prod_two_rpow]
    exact Finset.prod_congr rfl fun n _ ↦ natCast_eq_two_rpow_log_div (ha0_pos n)
  have hprod_exp : (∏ n ∈ Finset.Icc N₀ N, (2 : ℝ) ^ hanclExp d ε n) ≤
      (2 : ℝ) ^ ((N + 1 : ℝ) * hanclExp d ε N) := by
    rw [prod_two_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : (∑ n ∈ Finset.Icc N₀ N, hanclExp d ε n) ≤
        ∑ _n ∈ Finset.Icc N₀ N, hanclExp d ε N :=
      Finset.sum_le_sum fun n hn ↦ hanclExp_le_of_sq_le hd1 hε hM₀ (Finset.mem_Icc.mp hn).2
    have hcard_le : ((Finset.Icc N₀ N).card : ℝ) ≤ (N + 1 : ℝ) := by
      have : (Finset.Icc N₀ N).card ≤ N + 1 :=
        (Finset.card_le_card fun n hn ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)).trans_eq
            (Finset.card_range (N + 1))
      exact_mod_cast this
    calc (∑ n ∈ Finset.Icc N₀ N, hanclExp d ε n)
        ≤ ((Finset.Icc N₀ N).card : ℝ) * hanclExp d ε N := by simpa using h1
      _ ≤ (N + 1 : ℝ) * hanclExp d ε N :=
          mul_le_mul_of_nonneg_right hcard_le (hanclExp_pos d ε N).le
  have hprod_i : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
      (∏ n ∈ Finset.Icc N₀ N, (a i n : ℝ)) ≤
        (2 : ℝ) ^ (∑ n ∈ Finset.Icc N₀ N, u n) * (2 : ℝ) ^ ((N + 1 : ℝ) * hanclExp d ε N) := by
    intro i _
    have hstep_i : (∏ n ∈ Finset.Icc N₀ N, (a i n : ℝ)) ≤
        ∏ n ∈ Finset.Icc N₀ N, ((a ⟨0, by omega⟩ n : ℝ) * (2 : ℝ) ^ hanclExp d ε n) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        (fun n hn ↦ hain_le i n (Finset.mem_Icc.mp hn).1)
    rw [Finset.prod_mul_distrib, hprod_a0] at hstep_i
    exact hstep_i.trans (mul_le_mul_of_nonneg_left hprod_exp (Real.rpow_nonneg (by norm_num) _))
  have hcard_erase : (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have houter := Finset.prod_le_prod₀
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hprod_i
  rw [Finset.prod_const, hcard_erase, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num), Nat.cast_sub hd1, Nat.cast_one] at houter
  refine houter.trans ?_
  rw [← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hnn : 0 ≤ (N + 1 : ℝ) * hanclExp d ε N := by
    have := hanclExp_pos d ε N; positivity
  nlinarith

private lemma frequently_hancl_gap {d N₀ : ℕ} (hd : 1 ≤ d) {u : ℕ → ℝ}
    (hu_nn : ∀ n, 0 ≤ u n)
    (hu_step : ∀ n, N₀ ≤ n → (d + 1 : ℝ) ^ ((n : ℝ) - 1) ≤ u (n + 1) - u n) :
    ∃ᶠ N : ℕ in atTop,
      (1 / (2 * (d + 1 : ℝ))) * (∑ n ∈ Finset.Icc N₀ N, u n) ≤
        u (N + 1) - u N - ((d : ℝ) - 1) * (∑ n ∈ Finset.Icc N₀ N, u n) := by
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range (N + 1), if N₀ ≤ n then u n else 0
  have hS_eq : ∀ N : ℕ, ∑ n ∈ Finset.Icc N₀ N, u n = S N := fun N ↦ by
    dsimp [S]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  simp_rw [hS_eq]
  have hS_nn : ∀ N, 0 ≤ S N := fun N ↦ Finset.sum_nonneg fun n _ ↦ by
    split_ifs; exacts [hu_nn n, le_rfl]
  have hS_succ : ∀ m, N₀ ≤ m → S (m + 1) - S m = u (m + 1) := fun m hm ↦ by
    have hm1 : N₀ ≤ m + 1 := by omega
    dsimp [S]; rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]; ring
  let δ : ℝ := 1 / (2 * (d + 1 : ℝ))
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hnot
  let M : ℕ := max N₁ (N₀ + 1)
  have hd2 : (2 : ℝ) ≤ (d + 1 : ℝ) := two_le_natCast_add_one hd
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let α : ℝ := (d + 1 : ℝ) - δ
  let β : ℝ := α⁻¹
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_gt1 : 1 < α := by dsimp [α]; linarith
  have hα_lt : α < (d + 1 : ℝ) := by dsimp [α]; linarith
  have hβ_lt1 : β < 1 := inv_lt_one_of_one_lt₀ hα_gt1
  have hαβ : α * β = 1 := mul_inv_cancel₀ hα_pos.ne'
  have hsum_αβ : (d + 1 : ℝ) + δ ≤ α + β := by
    have hinv_lt : (d + 1 : ℝ)⁻¹ < β := inv_strictAnti₀ hα_pos hα_lt
    have h2δ : 2 * δ = (d + 1 : ℝ)⁻¹ := by dsimp [δ]; field_simp
    have hα_eq : (d + 1 : ℝ) + δ = α + 2 * δ := by dsimp [α]; ring
    linarith
  have hrec : ∀ N : ℕ, M ≤ N → S (N + 1) - β * S N ≤ α * (S N - β * S (N - 1)) := by
    intro N hNM
    have hN_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNM
    have hN_N₀ : N₀ + 1 ≤ N := le_trans (le_max_right _ _) hNM
    have hlt := hN₁ N hN_N₁
    change u (N + 1) - u N - ((d : ℝ) - 1) * S N < δ * S N at hlt
    have hu1 : u (N + 1) = S (N + 1) - S N := (hS_succ N (by omega)).symm
    have hu0 : u N = S N - S (N - 1) := by
      have hsub := hS_succ (N - 1) (by omega)
      have hN_eq : N - 1 + 1 = N := by omega
      rw [hN_eq] at hsub; exact hsub.symm
    have hmul_S : ((d + 1 : ℝ) + δ) * S N ≤ (α + β) * S N :=
      mul_le_mul_of_nonneg_right hsum_αβ (hS_nn N)
    have hid : α * (S N - β * S (N - 1)) = α * S N - S (N - 1) := by
      rw [mul_sub, ← mul_assoc, hαβ, one_mul]
    rw [hid]; linarith
  let C_M : ℝ := S (M + 1) - β * S M
  have hind : ∀ k : ℕ, S (M + k + 1) - β * S (M + k) ≤ α ^ k * C_M := by
    intro k; induction k with
    | zero => simp [C_M]
    | succ k ih =>
      have hstep := hrec (M + k + 1) (by omega)
      have hsub : M + k + 1 - 1 = M + k := by omega
      rw [hsub] at hstep
      have hadd : M + (k + 1) + 1 = M + k + 1 + 1 := by omega
      have hadd' : M + (k + 1) = M + k + 1 := by omega
      rw [hadd, hadd', pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hα_pos.le)
  have h_le : ∀ k : ℕ,
      (d + 1 : ℝ) ^ ((M : ℝ) - 1) ≤ C_M * (α / (d + 1 : ℝ)) ^ k := fun k ↦ by
    have hM_N₀ : N₀ ≤ M + k := by have : N₀ + 1 ≤ M := le_max_right _ _; omega
    have hstep_u := hu_step (M + k) hM_N₀
    have hu_le : u (M + k + 1) ≤ S (M + k + 1) - β * S (M + k) := by
      have hs := hS_succ (M + k) hM_N₀
      have h1 : 0 ≤ (1 - β) * S (M + k) := mul_nonneg (by linarith) (hS_nn _)
      linarith
    have h1 : (d + 1 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) ≤ α ^ k * C_M := by
      linarith [hu_nn (M + k), hind k]
    have hexp : ((M + k : ℕ) : ℝ) - 1 = ((M : ℝ) - 1) + (k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add (by positivity), Real.rpow_natCast] at h1
    have hdk_pos : 0 < (d + 1 : ℝ) ^ k := pow_pos (by positivity) k
    rw [div_pow, mul_div_assoc', le_div_iff₀ hdk_pos, mul_comm C_M]
    exact h1
  have hlim : Tendsto (fun k : ℕ ↦ C_M * (α / (d + 1 : ℝ)) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr hα_lt)).const_mul C_M
  have hle0 : (d + 1 : ℝ) ^ ((M : ℝ) - 1) ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall h_le)
  exact not_lt_of_ge hle0 (Real.rpow_pos_of_pos (by positivity) _)

/-- Hančl's irrationality and $\mathbb{Q}$-linear independence criterion: there do not exist
integers $c_0 \in \mathbb{Z}$ and $c : \mathrm{Fin}\ d \to \mathbb{Z}$, not all zero, such that
$c_0 + \sum_{i : \mathrm{Fin}\ d} c_i \sum_{n=0}^\infty b_{i, n} / a_{i, n} = 0$. -/
theorem hancl_not_exists_int_linearCombination {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1))
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_upper : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a i n : ℝ) *
        (2 : ℝ) ^ (-((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) <
        (a ⟨0, hd⟩ n : ℝ))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) :
    ¬ ∃ (c₀ : ℤ) (c : Fin d → ℤ), (c₀ ≠ 0 ∨ ∃ i, c i ≠ 0) ∧
      (c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) * (∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ)) = 0 := by
  by_cases hd1 : d = 1
  · subst hd1
    refine hancl_not_exists_int_linearCombination_of_dvd le_rfl hε ha_pos hb_pos ha0_dvd
      (fun i ↦ by fin_cases i; exact Eventually.of_forall fun _ ↦ dvd_rfl)
      ha0_growth hb_bound hdom ha_lower
  · have hd2 : 1 < d := by omega
    let δ : ℝ := 1 / (2 * (d + 1 : ℝ))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hC1_pos : (0 : ℝ) < 6 * (d + 1 : ℝ) / δ := by positivity
    have hC2_pos : (0 : ℝ) < 3 * (d + 1 : ℝ) * (d : ℝ) / δ := by positivity
    have hev := (eventually_ge_atTop 1).and (ha0_dvd.and (ha0_growth.and
      ((eventually_all.mpr ha_upper).and
        ((eventually_mul_hanclExp_le_rpow hd hε hC1_pos).and
          (eventually_natCast_mul_hanclExp_le_rpow hd hε hC2_pos)))))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let C₀ : ℕ := ∏ i : Fin d, ∏ n ∈ Finset.range N₀, a i n
    have hC₀_pos : 0 < C₀ := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun n _ ↦ ha_pos i n
    let L : ℕ → ℕ := fun N ↦
      C₀ * a ⟨0, hd⟩ N * ∏ i ∈ Finset.univ.erase ⟨0, hd⟩, ∏ n ∈ Finset.Icc N₀ N, a i n
    refine contradiction_of_exists_denom_seq hd hε ha_pos hb_pos ha0_growth hb_bound
      hdom ha_lower L ?_ ?_ ?_
    · exact Eventually.of_forall fun N ↦
        Nat.mul_pos (Nat.mul_pos hC₀_pos (ha_pos ⟨0, hd⟩ N))
          (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun n _ ↦ ha_pos i n)
    · filter_upwards [eventually_ge_atTop N₀] with N _ i n hn
      have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      by_cases hn_small : n < N₀
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hn_small))
          (Finset.dvd_prod_of_mem (fun j ↦ ∏ m ∈ Finset.range N₀, a j m) (Finset.mem_univ i))) _) _
      · push Not at hn_small
        by_cases hi0 : i = ⟨0, hd⟩
        · subst hi0
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (dvd_of_step_dvd (fun m hm ↦ (hN₀ m hm).2.1) hn_small hn_le) _) _
        · exact dvd_mul_of_dvd_right (dvd_trans
            (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hn_small, hn_le⟩))
            (Finset.dvd_prod_of_mem (fun j ↦ ∏ m ∈ Finset.Icc N₀ N, a j m)
              (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩))) _
    · intro η hη
      let u : ℕ → ℝ := fun n ↦ Real.log (a ⟨0, hd⟩ n : ℝ) / Real.log 2
      have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ div_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr (ha_pos ⟨0, hd⟩ n)))
        (Real.log_pos (by norm_num)).le
      have hu_step : ∀ n, N₀ ≤ n → (d + 1 : ℝ) ^ ((n : ℝ) - 1) ≤ u (n + 1) - u n := by
        intro n hn
        have hgrow := (hN₀ n hn).2.2.1
        rw [natCast_eq_two_rpow_log_div (ha_pos ⟨0, hd⟩ (n + 1)),
          natCast_eq_two_rpow_log_div (ha_pos ⟨0, hd⟩ n), ← Real.rpow_sub (by norm_num)] at hgrow
        exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hgrow
      have hfreq := frequently_hancl_gap hd hu_nn hu_step
      let B : ℝ := |Real.log ((C₀ : ℝ) / η) / Real.log 2| + 1
      have hB_lim : Tendsto (fun N : ℕ ↦ (δ / 3) * (d + 1 : ℝ) ^ ((N : ℝ) - 2)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((tendsto_const_rpow_atTop (one_lt_natCast_add_one hd)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      obtain ⟨k_sq, hk_sq⟩ := exists_nat_ge ((Real.sqrt 2 + ε) ^ 2)
      let M₀ : ℕ := max (N₀ + 1) k_sq
      refine (hfreq.and_eventually ((eventually_ge_atTop M₀).and
        (hB_lim.eventually (eventually_ge_atTop B)))).mono ?_
      rintro N ⟨hgap, hNM₀, hBN⟩
      have hN_N₀ : N₀ ≤ N := by have : N₀ + 1 ≤ M₀ := le_max_left _ _; omega
      have hN_sq : (Real.sqrt 2 + ε) ^ 2 ≤ (N : ℝ) :=
        hk_sq.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hNM₀))
      have hain_le : ∀ i : Fin d, ∀ m, N₀ ≤ m →
          (a i m : ℝ) ≤ (a ⟨0, hd⟩ m : ℝ) * (2 : ℝ) ^ hanclExp d ε m := by
        intro i m hm_ge
        have hup := (hN₀ m hm_ge).2.2.2.1 i
        have hpos_r : (0 : ℝ) < (2 : ℝ) ^ hanclExp d ε m := Real.rpow_pos_of_pos (by norm_num) _
        have hmul := mul_le_mul_of_nonneg_right hup.le hpos_r.le
        unfold hanclExp at hmul
        rwa [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
          mul_one] at hmul
      have hprod_other := prod_other_indices_le_two_rpow hd2 hε hN_sq (ha_pos ⟨0, hd⟩) hain_le
      set S_N : ℝ := ∑ n ∈ Finset.Icc N₀ N, u n
      have hSN_ge : (d + 1 : ℝ) ^ ((N : ℝ) - 2) ≤ S_N := by
        have hN_sub : N₀ ≤ N - 1 := by have : N₀ + 1 ≤ M₀ := le_max_left _ _; omega
        have hstep_prev := hu_step (N - 1) hN_sub
        have hN_eq : N - 1 + 1 = N := by have : N₀ + 1 ≤ M₀ := le_max_left _ _; omega
        have hcast_eq : ((N - 1 : ℕ) : ℝ) - 1 = (N : ℝ) - 2 := by
          have : 1 ≤ N := by omega
          rw [Nat.cast_sub this]; ring
        rw [hN_eq, hcast_eq] at hstep_prev
        have huN_le : u N ≤ S_N := Finset.single_le_sum (fun n _ ↦ hu_nn n)
          (Finset.mem_Icc.mpr ⟨hN_N₀, le_rfl⟩)
        linarith [hu_nn (N - 1)]
      have hrpow_split : (d + 1 : ℝ) ^ ((N : ℝ) - 1) =
          (d + 1 : ℝ) * (d + 1 : ℝ) ^ ((N : ℝ) - 2) := by
        have hrew : (N : ℝ) - 1 = 1 + ((N : ℝ) - 2) := by ring
        rw [hrew, Real.rpow_add (by positivity), Real.rpow_one]
      have he1 : 2 * hanclExp d ε (N + 1) ≤ (δ / 3) * S_N := by
        have hb1 := (hN₀ N hN_N₀).2.2.2.2.1
        rw [hrpow_split, div_mul_eq_mul_div, div_le_iff₀ hδ_pos] at hb1
        have : 2 * hanclExp d ε (N + 1) ≤ (δ / 3) * (d + 1 : ℝ) ^ ((N : ℝ) - 2) := by
          have : 0 < (d + 1 : ℝ) := by positivity
          nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hSN_ge (by positivity))
      have he2 : (d : ℝ) * ((N + 1 : ℝ) * hanclExp d ε N) ≤ (δ / 3) * S_N := by
        have hb2 := (hN₀ N hN_N₀).2.2.2.2.2
        rw [hrpow_split, div_mul_eq_mul_div, div_le_iff₀ hδ_pos] at hb2
        have : (d : ℝ) * ((N + 1 : ℝ) * hanclExp d ε N) ≤
            (δ / 3) * (d + 1 : ℝ) ^ ((N : ℝ) - 2) := by
          have : 0 < (d + 1 : ℝ) := by positivity
          nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hSN_ge (by positivity))
      have he3 : B ≤ (δ / 3) * S_N :=
        hBN.trans (mul_le_mul_of_nonneg_left hSN_ge (by positivity))
      have hexp_le_negB :
          u N + (((d : ℝ) - 1) * S_N + (d : ℝ) * ((N + 1 : ℝ) * hanclExp d ε N)) +
            2 * hanclExp d ε (N + 1) - u (N + 1) ≤ -B := by linarith
      have ha0_N : (a ⟨0, hd⟩ N : ℝ) = (2 : ℝ) ^ u N :=
        natCast_eq_two_rpow_log_div (ha_pos ⟨0, hd⟩ N)
      have ha0_N1 : (a ⟨0, hd⟩ (N + 1) : ℝ) = (2 : ℝ) ^ u (N + 1) :=
        natCast_eq_two_rpow_log_div (ha_pos ⟨0, hd⟩ (N + 1))
      have hquot_le :
          (L N : ℝ) * (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (a ⟨0, hd⟩ (N + 1) : ℝ) ≤
            (C₀ : ℝ) * (2 : ℝ) ^ (-B) := by
        have hC0_nn : (0 : ℝ) ≤ (C₀ : ℝ) := Nat.cast_nonneg _
        have hL_def : L N = C₀ * a ⟨0, hd⟩ N *
            ∏ i ∈ Finset.univ.erase ⟨0, hd⟩, ∏ n ∈ Finset.Icc N₀ N, a i n := rfl
        rw [hL_def, Nat.cast_mul, Nat.cast_mul]
        generalize (C₀ : ℝ) = C₀_r at hC0_nn ⊢
        rw [Nat.cast_prod]
        simp_rw [Nat.cast_prod]
        rw [ha0_N, ha0_N1]
        calc C₀_r * (2 : ℝ) ^ u N *
              (∏ i ∈ Finset.univ.erase ⟨0, hd⟩, ∏ n ∈ Finset.Icc N₀ N, (a i n : ℝ)) *
              (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (2 : ℝ) ^ u (N + 1)
            ≤ C₀_r * (2 : ℝ) ^ u N *
              (2 : ℝ) ^ (((d : ℝ) - 1) * S_N + (d : ℝ) * ((N + 1 : ℝ) * hanclExp d ε N)) *
              (2 : ℝ) ^ (2 * hanclExp d ε (N + 1)) / (2 : ℝ) ^ u (N + 1) := by gcongr
          _ = C₀_r * (2 : ℝ) ^ (u N +
              (((d : ℝ) - 1) * S_N + (d : ℝ) * ((N + 1 : ℝ) * hanclExp d ε N)) +
              2 * hanclExp d ε (N + 1) - u (N + 1)) := by
              rw [mul_assoc C₀_r, mul_assoc C₀_r, ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num), mul_div_assoc, ← Real.rpow_sub (by norm_num)]
          _ ≤ C₀_r * (2 : ℝ) ^ (-B) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_negB) hC0_nn
      have hC0_div_pos : 0 < (C₀ : ℝ) / η := div_pos (Nat.cast_pos.mpr hC₀_pos) hη
      have hlog_lt : Real.log ((C₀ : ℝ) / η) / Real.log 2 < B := by
        dsimp [B]; linarith [le_abs_self (Real.log ((C₀ : ℝ) / η) / Real.log 2)]
      have htwo_B : (C₀ : ℝ) / η < (2 : ℝ) ^ B := by
        have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog_lt
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        rwa [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2,
          Real.exp_log hC0_div_pos] at h1
      have hlt_η : (C₀ : ℝ) * (2 : ℝ) ^ (-B) < η := by
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
          div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) B)]
        exact (div_lt_iff₀ hη).mp htwo_B |>.trans_eq (mul_comm _ _)
      exact hquot_le.trans_lt hlt_η

/-- $1$-indexed tail corollary of `hancl_not_exists_int_linearCombination`: there do not exist
integers $c_0 \in \mathbb{Z}$ and $c : \mathrm{Fin}\ d \to \mathbb{Z}$, not all zero, such that
$c_0 + \sum_{i : \mathrm{Fin}\ d} c_i \sum_{n=0}^\infty b_{i, n+1} / a_{i, n+1} = 0$. -/
theorem hancl_not_exists_int_linearCombination_succ {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1))
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_upper : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a i n : ℝ) *
        (2 : ℝ) ^ (-((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) <
        (a ⟨0, hd⟩ n : ℝ))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) :
    ¬ ∃ (c₀ : ℤ) (c : Fin d → ℤ), (c₀ ≠ 0 ∨ ∃ i, c i ≠ 0) ∧
      (c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) *
        (∑' n : ℕ, (b i (n + 1) : ℝ) / (a i (n + 1) : ℝ)) = 0 := by
  rintro ⟨c₀, c, hne, hrel⟩
  have hsum : ∀ i : Fin d, Summable (fun n : ℕ ↦ (b i n : ℝ) / (a i n : ℝ)) :=
    fun i ↦ hancl_summable hd hε ha_pos ha0_growth hb_bound ha_lower i
  let D : ℕ := ∏ i : Fin d, a i 0
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ ha_pos i 0
  have hD_dvd : ∀ i : Fin d, a i 0 ∣ D := fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let t₀ : Fin d → ℕ := fun i ↦ b i 0 * (D / a i 0)
  let c'₀ : ℤ := (D : ℤ) * c₀ - ∑ i : Fin d, c i * (t₀ i : ℤ)
  let c' : Fin d → ℤ := fun i ↦ (D : ℤ) * c i
  have hne' : c'₀ ≠ 0 ∨ ∃ i, c' i ≠ 0 := by
    by_cases hc : ∃ i, c i ≠ 0
    · obtain ⟨i, hi⟩ := hc
      exact Or.inr ⟨i, mul_ne_zero (Int.natCast_ne_zero.mpr hD_pos.ne') hi⟩
    · push Not at hc
      rcases hne with hc₀ | ⟨i, hi⟩
      · left
        have hsum0 : ∑ i : Fin d, c i * (t₀ i : ℤ) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hc i]
        change (D : ℤ) * c₀ - ∑ i : Fin d, c i * (t₀ i : ℤ) ≠ 0
        rw [hsum0, sub_zero]
        exact mul_ne_zero (Int.natCast_ne_zero.mpr hD_pos.ne') hc₀
      · exact False.elim (hi (hc i))
  have hrel' : (c'₀ : ℝ) +
      ∑ i : Fin d, (c' i : ℝ) * (∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ)) = 0 := by
    have hshift : ∀ i : Fin d,
        ∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ) =
          (b i 0 : ℝ) / (a i 0 : ℝ) + ∑' n : ℕ, (b i (n + 1) : ℝ) / (a i (n + 1) : ℝ) := by
      intro i
      have h1 := ((hsum i).sum_add_tsum_nat_add 1).symm
      rw [Finset.sum_range_one] at h1
      simpa only [Nat.add_comm _ 1] using h1
    have hterm : ∀ i : Fin d, (D : ℝ) * ((b i 0 : ℝ) / (a i 0 : ℝ)) = (t₀ i : ℝ) := by
      intro i
      have ha0_pos : (0 : ℝ) < (a i 0 : ℝ) := Nat.cast_pos.mpr (ha_pos i 0)
      have hD_eq : (D : ℝ) = (a i 0 : ℝ) * ((D / a i 0 : ℕ) : ℝ) := by
        rw [← Nat.cast_mul]; exact_mod_cast (Nat.mul_div_cancel' (hD_dvd i)).symm
      dsimp [t₀]; rw [Nat.cast_mul, hD_eq]; field_simp [ha0_pos.ne']
    have hterm' : ∀ i : Fin d,
        ((D : ℝ) * (c i : ℝ)) * (∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ)) =
          (c i : ℝ) * (t₀ i : ℝ) +
            (D : ℝ) * ((c i : ℝ) * ∑' n : ℕ, (b i (n + 1) : ℝ) / (a i (n + 1) : ℝ)) := by
      intro i
      rw [hshift i, mul_add, mul_assoc (D : ℝ), mul_left_comm (D : ℝ) (c i : ℝ), hterm i]
      ring
    have hc'₀ : (c'₀ : ℝ) = (D : ℝ) * (c₀ : ℝ) - ∑ i : Fin d, (c i : ℝ) * (t₀ i : ℝ) := by
      dsimp [c'₀]; push_cast; rfl
    have hc' : ∀ i : Fin d, (c' i : ℝ) = (D : ℝ) * (c i : ℝ) := fun i ↦ by
      dsimp [c']; push_cast; rfl
    rw [hc'₀]; simp_rw [hc', hterm', Finset.sum_add_distrib, ← Finset.mul_sum]
    calc (D : ℝ) * (c₀ : ℝ) - (∑ i : Fin d, (c i : ℝ) * (t₀ i : ℝ)) +
          ((∑ i : Fin d, (c i : ℝ) * (t₀ i : ℝ)) +
            (D : ℝ) * ∑ i : Fin d, (c i : ℝ) * ∑' n : ℕ, (b i (n + 1) : ℝ) / (a i (n + 1) : ℝ))
        = (D : ℝ) * ((c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) *
            ∑' n : ℕ, (b i (n + 1) : ℝ) / (a i (n + 1) : ℝ)) := by ring
      _ = (D : ℝ) * 0 := by rw [hrel]
      _ = 0 := mul_zero _
  exact hancl_not_exists_int_linearCombination hd hε ha_pos hb_pos ha0_dvd ha0_growth
    hb_bound hdom ha_upper ha_lower ⟨c'₀, c', hne', hrel'⟩

private lemma linearIndependent_rat_of_not_int_rel {d : ℕ} {S : Fin d → ℝ}
    (hnot : ¬ ∃ (c₀ : ℤ) (c : Fin d → ℤ), (c₀ ≠ 0 ∨ ∃ i, c i ≠ 0) ∧
      (c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) * S i = 0) :
    LinearIndependent ℚ (fun x : Option (Fin d) ↦ Option.elim x (1 : ℝ) S) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let M : ℕ := ∏ x : Option (Fin d), (g x).den
  have hM_pos : 0 < M := Finset.prod_pos fun x _ ↦ (g x).pos
  have hM_dvd : ∀ x : Option (Fin d), (g x).den ∣ M :=
    fun x ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  let c_opt : Option (Fin d) → ℤ := fun x ↦ (g x).num * ((M / (g x).den : ℕ) : ℤ)
  have hc_cast : ∀ x : Option (Fin d), (c_opt x : ℝ) = (M : ℝ) * ((g x : ℝ)) := by
    intro x
    have hden_pos : (0 : ℝ) < ((g x).den : ℝ) := Nat.cast_pos.mpr (g x).pos
    have hM_eq : (M : ℝ) = ((g x).den : ℝ) * ((M / (g x).den : ℕ) : ℝ) := by
      rw [← Nat.cast_mul]; exact_mod_cast (Nat.mul_div_cancel' (hM_dvd x)).symm
    have hgx : ((g x : ℝ)) = ((g x).num : ℝ) / ((g x).den : ℝ) := Rat.cast_def (g x)
    calc (c_opt x : ℝ)
        = ((g x).num : ℝ) * ((M / (g x).den : ℕ) : ℝ) := by dsimp [c_opt]; push_cast; rfl
      _ = (((g x).num : ℝ) / ((g x).den : ℝ)) *
            (((g x).den : ℝ) * ((M / (g x).den : ℕ) : ℝ)) := by field_simp [hden_pos.ne']
      _ = (M : ℝ) * (g x : ℝ) := by rw [← hM_eq, ← hgx, mul_comm]
  have hsum_opt : (c_opt none : ℝ) + ∑ i : Fin d, (c_opt (some i) : ℝ) * S i = 0 := by
    have hg_split : (g none : ℝ) + ∑ i : Fin d, (g (some i) : ℝ) * S i = 0 := by
      simpa [Fintype.sum_option, Rat.smul_def] using hg
    calc (c_opt none : ℝ) + ∑ i : Fin d, (c_opt (some i) : ℝ) * S i
        = (M : ℝ) * ((g none : ℝ) + ∑ i : Fin d, (g (some i) : ℝ) * S i) := by
          simp_rw [hc_cast, mul_add, Finset.mul_sum, mul_assoc]
      _ = (M : ℝ) * 0 := by rw [hg_split]
      _ = 0 := mul_zero _
  have hall_zero : ∀ x : Option (Fin d), c_opt x = 0 := by
    by_contra hne; push Not at hne
    rcases hne with ⟨none | i, hi⟩
    · exact hnot ⟨c_opt none, fun i ↦ c_opt (some i), Or.inl hi, hsum_opt⟩
    · exact hnot ⟨c_opt none, fun j ↦ c_opt (some j), Or.inr ⟨i, hi⟩, hsum_opt⟩
  intro x
  have hcx0 := hall_zero x
  dsimp [c_opt] at hcx0
  rcases mul_eq_zero.mp hcx0 with hnum0 | hdiv0
  · exact Rat.num_eq_zero.mp hnum0
  · have hpos_div : 0 < M / (g x).den := Nat.div_pos (Nat.le_of_dvd hM_pos (hM_dvd x)) (g x).pos
    exact absurd hdiv0 (Int.natCast_ne_zero.mpr hpos_div.ne')

/-- $\mathbb{Q}$-linear independence of $1$ and the $d$ series
$\sum_{n=0}^\infty b_{i, n} / a_{i, n}$ ($i \in \mathrm{Fin}\ d$) over $\mathbb{R}$ when
$a_{i, n} \mid a_{0, n}$ eventually for every $i$. -/
theorem hancl_linearIndependent_real_of_dvd {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1))
    (ha_dvd : ∀ i, ∀ᶠ n : ℕ in atTop, a i n ∣ a ⟨0, hd⟩ n)
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) :
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ) (fun i : Fin d ↦ ∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ))) :=
  linearIndependent_rat_of_not_int_rel
    (hancl_not_exists_int_linearCombination_of_dvd hd hε ha_pos hb_pos ha0_dvd ha_dvd
      ha0_growth hb_bound hdom ha_lower)

/-- Hančl's $\mathbb{Q}$-linear independence theorem: the family consisting of $1$ together
with the $d$ fast-converging rational series $\sum_{n=0}^\infty b_{i, n} / a_{i, n}$
($i \in \mathrm{Fin}\ d$) is `ℚ`-linearly independent over `ℝ`. -/
theorem hancl_linearIndependent_real {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1))
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_upper : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a i n : ℝ) *
        (2 : ℝ) ^ (-((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) <
        (a ⟨0, hd⟩ n : ℝ))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) :
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ) (fun i : Fin d ↦ ∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ))) :=
  linearIndependent_rat_of_not_int_rel
    (hancl_not_exists_int_linearCombination hd hε ha_pos hb_pos ha0_dvd ha0_growth
      hb_bound hdom ha_upper ha_lower)

/-- $1$-indexed tail corollary of `hancl_linearIndependent_real`: the family consisting of $1$
together with $\sum_{n=0}^\infty b_{i, n+1} / a_{i, n+1}$ ($i \in \mathrm{Fin}\ d$) is
`ℚ`-linearly independent over `ℝ`. -/
theorem hancl_linearIndependent_real_succ {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1))
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0))
    (ha_upper : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a i n : ℝ) *
        (2 : ℝ) ^ (-((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) <
        (a ⟨0, hd⟩ n : ℝ))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) :
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ)
          (fun i : Fin d ↦ ∑' n : ℕ, (b i (n + 1) : ℝ) / (a i (n + 1) : ℝ))) :=
  linearIndependent_rat_of_not_int_rel
    (hancl_not_exists_int_linearCombination_succ hd hε ha_pos hb_pos ha0_dvd ha0_growth
      hb_bound hdom ha_upper ha_lower)

private lemma irrational_of_linearIndependent_option_fin_one {S : Fin 1 → ℝ}
    (hli : LinearIndependent ℚ (fun x : Option (Fin 1) ↦ Option.elim x (1 : ℝ) S)) :
    Irrational (S 0) := by
  classical
  rw [Irrational]; rintro ⟨q, hq⟩; rw [Fintype.linearIndependent_iff] at hli
  have hrel : ∑ x : Option (Fin 1), (Option.elim x (-q) (fun _ : Fin 1 ↦ (1 : ℚ))) •
      (Option.elim x (1 : ℝ) S) = 0 := by simp [Fintype.sum_option, Rat.smul_def, hq]
  have h1 : Option.elim (some (0 : Fin 1)) (-q) (fun _ : Fin 1 ↦ (1 : ℚ)) = 0 :=
    hli _ hrel (some 0)
  norm_num at h1

private lemma hancl_two_pow_d_plus_one_pow_linearIndependent {d : ℕ} (hd : 1 ≤ d)
    {b : Fin d → ℕ → ℕ} (hb_pos : ∀ i n, 0 < b i n)
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop, (b i n : ℝ) < (2 : ℝ) ^ hanclExp d (1 / 4) n)
    (hdom : ∀ i j : Fin d, j < i → Tendsto (fun n ↦ (b j n : ℝ) / (b i n : ℝ)) atTop (nhds 0)) :
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ)
          (fun i : Fin d ↦ ∑' n : ℕ, (b i n : ℝ) / (2 : ℝ) ^ ((d + 1) ^ n))) ∧
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ)
          (fun i : Fin d ↦ ∑' n : ℕ, (b i (n + 1) : ℝ) / (2 : ℝ) ^ ((d + 1) ^ (n + 1)))) := by
  let a : Fin d → ℕ → ℕ := fun _ n ↦ 2 ^ ((d + 1) ^ n)
  have ha_pos : ∀ i n, 0 < a i n := fun _ _ ↦ pow_pos (by norm_num) _
  have ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1) :=
    Eventually.of_forall fun n ↦ pow_dvd_pow 2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
  have ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ) :=
    hancl_rpow_growth_of_nat_pow (ha_pos ⟨0, hd⟩)
      (Eventually.of_forall fun n ↦ by
        dsimp [a]; rw [← pow_add]; refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : (d + 1) ^ (n - 1) ≤ (d + 1) ^ n :=
          Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
        have h2 : (d + 1) ^ (n + 1) = (d + 1) * (d + 1) ^ n := by ring
        have h3 : 2 * (d + 1) ^ n ≤ (d + 1) * (d + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
        omega)
  have ha_upper : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a i n : ℝ) *
        (2 : ℝ) ^ (-((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n))) <
        (a ⟨0, hd⟩ n : ℝ) := by
    intro i; refine Eventually.of_forall fun n ↦ ?_
    have hlt1 : (2 : ℝ) ^ (-hanclExp d (1 / 4) n) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (hanclExp_pos _ _ _))
    have hpos : (0 : ℝ) < (a ⟨0, hd⟩ n : ℝ) := Nat.cast_pos.mpr (ha_pos ⟨0, hd⟩ n)
    simpa [a, hanclExp] using mul_lt_of_lt_one_right hpos hlt1
  have ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n)) := by
    intro i; refine Eventually.of_forall fun n ↦ ?_
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ hanclExp d (1 / 4) n :=
      Real.one_lt_rpow (by norm_num) (hanclExp_pos _ _ _)
    have hpos : (0 : ℝ) < (a ⟨0, hd⟩ n : ℝ) := Nat.cast_pos.mpr (ha_pos ⟨0, hd⟩ n)
    simpa [a, hanclExp] using lt_mul_of_one_lt_right hpos hgt1
  have hdom' : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (nhds 0) := by
    intro i j hji
    have hrew : (fun n : ℕ ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ))) =
        (fun n : ℕ ↦ (b j n : ℝ) / (b i n : ℝ)) := by
      ext n; have hap : (0 : ℝ) < (a i n : ℝ) := Nat.cast_pos.mpr (ha_pos i n)
      dsimp [a] at hap ⊢; field_simp [hap.ne']
    rw [hrew]; exact hdom i j hji
  refine ⟨?_, ?_⟩
  · simpa [a] using hancl_linearIndependent_real hd (by norm_num : (0 : ℝ) < 1 / 4) ha_pos
      (fun i ↦ Eventually.of_forall (hb_pos i)) ha0_dvd ha0_growth hb_bound hdom'
      ha_upper ha_lower
  · simpa [a] using hancl_linearIndependent_real_succ hd (by norm_num : (0 : ℝ) < 1 / 4) ha_pos
      (fun i ↦ Eventually.of_forall (hb_pos i)) ha0_dvd ha0_growth hb_bound hdom'
      ha_upper ha_lower

/-- Base-case specialization ($d = 1$, $a_{0, n} = 2^{2^n}$, $b_{0, n} = 1$): the Kempner–Fredholm
series $\sum_{n=0}^\infty 2^{-2^n}$ is irrational. -/
theorem irrational_tsum_one_div_two_pow_two_pow :
    Irrational (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ n)) := by
  have hli := (hancl_two_pow_d_plus_one_pow_linearIndependent (d := 1) le_rfl
    (b := fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun i ↦ by
      fin_cases i
      filter_upwards [(tendsto_hanclExp_atTop (d := 1) le_rfl (1 / 4)).eventually
        (eventually_gt_atTop 1)] with n hn
      simpa using Real.one_lt_rpow (by norm_num) (lt_trans zero_lt_one hn))
    (fun i j hji ↦ by fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ hji))).1
  simpa using irrational_of_linearIndependent_option_fin_one hli

/-- $1$-indexed base-case specialization ($d = 1$, $a_{0, n} = 2^{2^n}$, $b_{0, n} = 1$): the
series $\sum_{n=0}^\infty 2^{-2^{n+1}}$ is irrational. -/
theorem irrational_tsum_one_div_two_pow_two_pow_succ :
    Irrational (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1))) := by
  have hli := (hancl_two_pow_d_plus_one_pow_linearIndependent (d := 1) le_rfl
    (b := fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun i ↦ by
      fin_cases i
      filter_upwards [(tendsto_hanclExp_atTop (d := 1) le_rfl (1 / 4)).eventually
        (eventually_gt_atTop 1)] with n hn
      simpa using Real.one_lt_rpow (by norm_num) (lt_trans zero_lt_one hn))
    (fun i j hji ↦ by fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ hji))).2
  simpa using irrational_of_linearIndependent_option_fin_one hli

/-- Non-vacuity witness for $d = 2$: the three real numbers $1$, $\sum_{n=0}^\infty 2^{-3^n}$,
and $\sum_{n=0}^\infty 2^{n - 3^n}$ are $\mathbb{Q}$-linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_rat_two_pow_three_pow_pair :
    LinearIndependent ℚ (fun x : Option (Fin 2) ↦ Option.elim x (1 : ℝ)
      (![∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (3 ^ n),
         ∑' n : ℕ, (2 : ℝ) ^ n / (2 : ℝ) ^ (3 ^ n)] : Fin 2 → ℝ)) := by
  let b : Fin 2 → ℕ → ℕ := ![fun _ ↦ 1, fun n ↦ 2 ^ n]
  have hb_pos : ∀ i n, 0 < b i n := fun i n ↦ by
    fin_cases i; exacts [zero_lt_one, Nat.two_pow_pos n]
  have hli := (hancl_two_pow_d_plus_one_pow_linearIndependent (d := 2) (by omega) hb_pos
    (fun i ↦ by
      fin_cases i
      · filter_upwards [(tendsto_hanclExp_atTop (d := 2) (by omega) (1 / 4)).eventually
          (eventually_gt_atTop 1)] with n hn
        simpa [b] using Real.one_lt_rpow (by norm_num) (lt_trans zero_lt_one hn)
      · filter_upwards [eventually_natCast_lt_hanclExp (d := 2) (by omega) (1 / 4)] with n hn
        simpa [b] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn)
    (fun i j hji ↦ by
      fin_cases i <;> fin_cases j <;> simp at hji
      dsimp
      have hrew : (fun n : ℕ ↦ (b 0 n : ℝ) / (b 1 n : ℝ)) = (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by
        ext n; dsimp [b]; simp [one_div]
      rw [hrew]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).1
  have heq : (fun x : Option (Fin 2) ↦ Option.elim x (1 : ℝ)
        (fun i : Fin 2 ↦ ∑' n : ℕ, (b i n : ℝ) / (2 : ℝ) ^ ((2 + 1) ^ n))) =
      (fun x : Option (Fin 2) ↦ Option.elim x (1 : ℝ)
        (![∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (3 ^ n),
           ∑' n : ℕ, (2 : ℝ) ^ n / (2 : ℝ) ^ (3 ^ n)] : Fin 2 → ℝ)) := by
    ext x; cases x with
    | none => rfl
    | some i => fin_cases i <;> simp [b]
  rwa [heq] at hli

end NumberTheory
