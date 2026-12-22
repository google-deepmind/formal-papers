/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Random.SobolevMajorant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import PaperLib.NumberTheory.Multiplicative.Random.BallotBarrier
import PaperLib.NumberTheory.Multiplicative.Random.PrimeOscillation
import PaperLib.NumberTheory.Multiplicative.Random.SinglePrimeTilt

/-!
# Critical Multiplicative Chaos Core: Sobolev-Majorant Barrier and Tail Moments

This module establishes the core critical multiplicative chaos tail-interval fractional-moment
bounds for Steinhaus and Rademacher random Euler products on prime ranges $(X_0, y]$, proved
completely under standard Lean axioms:

- an abstract Sobolev-majorant barrier and tilted ballot-theorem reduction to
  `logarithmic_barrier_ballot_bound` and `integral_rpow_le_of_barrier_family`;
- concrete instantiations `steinhaus_tail_interval_moment` and `rademacher_tail_interval_moment`
  on short intervals $[a_0, b_0]$ of length $\le 1 / \log X_0$.

## Main results

- `PaperLib.RandomMultiplicative.steinhaus_tail_interval_moment`: tail-interval $q$-th moment
  bound for Steinhaus Euler products over $(X_0, y]$ ($X_0 > 0$, $\log X_0 \ge e^2$, $y \ge 1$)
  on $[a_0, b_0]$ ($a_0 < b_0$, $(b_0 - a_0)\log X_0 \le 1$) with
  $\log\log X_0 + \Delta \le \log\log y$ and $2/3 \le q < 1$.
- `PaperLib.RandomMultiplicative.rademacher_tail_interval_moment`: tail-interval $q$-th moment
  bound for Rademacher Euler products over $(X_0, y]$ ($X_0 > 0$, $\log X_0 \ge e^2$, $y \ge 1$)
  on $[a_0, b_0]$ ($a_0 < b_0$, $(b_0 - a_0)\log X_0 \le 1$) with frequency bounds
  $|t|^{-1}, (1 + |t|)^{1/10} \le \log X_0$, $\log\log X_0 + \Delta \le \log\log y$, and
  $2/3 \le q < 1$.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace PaperLib.RandomMultiplicative

open _root_.RandomMultiplicative

/-! ### 1. Abstract Sobolev-Barrier Critical Chaos Tail Theorem -/

private lemma sum_inv_succ_sq_le_one (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have htele : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        1 - 1 / ((m : ℝ) + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        have hI : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihr]
        push_cast; ring
    calc ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          have hk1' : (0 : ℝ) < (k : ℝ) + 1 := by linarith
          rw [div_sub_div _ _ hk0.ne' hk1'.ne', one_mul, mul_one,
            show (k : ℝ) + 1 - (k : ℝ) = 1 by ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := htele (n + 1)
      _ ≤ 1 := by linarith [show (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1) by positivity]

private lemma abstract_tail_interval_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ)
    {X₀ y a₀ b₀ Δ R_mert D_drift v_max C_bal : ℝ}
    (_hX₀ : 2 ≤ X₀) (hlogX₀ : 1 ≤ Real.log X₀) (hab : a₀ < b₀)
    (hlen : (b₀ - a₀) * Real.log X₀ ≤ 1)
    (hΔ : 1 ≤ Δ) (hRm : 1 ≤ R_mert) (hD_nn : 0 ≤ D_drift) (_hvmax : 1 ≤ v_max) (hCbal : 0 < C_bal)
    {K : ℕ} (hK : 1 ≤ K)
    (hzK_le : Real.exp (Real.exp (Real.log (Real.log X₀) + (K : ℝ) * Δ)) ≤ y)
    {q : ℝ} (hq_lo : 2 / 3 ≤ q) (hq_hi : q < 1)
    (prod : Finset ℕ → ℝ → Ω → ℂ) (sobolevMaj : Finset ℕ → ℝ → ℝ → Ω → ℝ)
    (meanSq : Finset ℕ → ℝ) (tiltW : ℝ → ℕ → ℂ → ℝ) (logC : ℝ → ℕ → ℂ → ℝ)
    (hprod_meas : ∀ S : Finset ℕ, ∃ φ : (S → ℂ) → ℝ → ℂ, Measurable (Function.uncurry φ) ∧
      ∀ t ω, prod S t ω = φ (fun p ↦ f p.val ω) t)
    (hprod_bd : ∀ S, (∀ p ∈ S, p.Prime) → ∃ M : ℝ, 0 ≤ M ∧ ∀ ω t, ‖prod S t ω‖ ^ 2 ≤ M)
    (hprod_union : ∀ S₁ S₂, Disjoint S₁ S₂ → ∀ t ω, prod (S₁ ∪ S₂) t ω = prod S₁ t ω * prod S₂ t ω)
    (hmeanSq_pos : ∀ S, (∀ p ∈ S, p.Prime) → 0 < meanSq S)
    (hmeanSq_union : ∀ S₁ S₂, Disjoint S₁ S₂ → meanSq (S₁ ∪ S₂) = meanSq S₁ * meanSq S₂)
    (hmeanSq_int : ∀ S, (∀ p ∈ S, p.Prime) → ∀ t, ∫ ω, ‖prod S t ω‖ ^ 2 ∂μ = meanSq S)
    (hmeanSq_mert : ∀ k ∈ Finset.Icc 1 K,
      meanSq (primesBetween X₀ (Real.exp (Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ)))) ≤
        R_mert * Real.exp ((k : ℝ) * Δ))
    (hsob_coord : ∀ S : Finset ℕ, ∀ a b, ∃ φ : (S → ℂ) → ℝ, Measurable φ ∧
      ∀ ω, sobolevMaj S a b ω = φ (fun p ↦ f p.val ω))
    (hsob_nn : ∀ S a b, a < b → ∀ ω, 0 ≤ sobolevMaj S a b ω)
    (hsob_dom : ∀ S, (∀ p ∈ S, p.Prime) → ∀ a b t, a < b → t ∈ Set.Icc a b → ∀ ω,
      ‖prod S t ω‖ ^ 2 ≤ sobolevMaj S a b ω)
    (hsob_int : ∀ k ∈ Finset.Icc 1 K, ∀ a b, a < b →
      (b - a) * Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ) ≤ 1 →
      let z_k := Real.exp (Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ))
      Integrable (sobolevMaj (primesBetween X₀ z_k) a b) μ ∧
        ∫ ω, sobolevMaj (primesBetween X₀ z_k) a b ω ∂μ ≤ 9000 * meanSq (primesBetween X₀ z_k))
    (htilt_meas : ∀ t p, Measurable (tiltW t p))
    (_hlog_meas : ∀ t p, Measurable (logC t p))
    (htilt_eq : ∀ S, (∀ p ∈ S, p.Prime ∧ 11 ≤ p) → ∀ t ω,
      ‖prod S t ω‖ ^ 2 = meanSq S * ∏ p ∈ S, tiltW t p (f p ω))
    (hlog_eq : ∀ S, (∀ p ∈ S, p.Prime ∧ 11 ≤ p) → ∀ t ω,
      Real.log (‖prod S t ω‖ ^ 2) = ∑ p ∈ S, logC t p (f p ω))
    (hprod_pos : ∀ S, (∀ p ∈ S, p.Prime ∧ 11 ≤ p) → ∀ t ω, 0 < ‖prod S t ω‖ ^ 2)
    (hX₀_ge11 : 11 ≤ X₀)
    (hblock_ballot : ∀ t ∈ Set.Icc a₀ b₀,
      let z : ℕ → ℝ := fun k ↦ Real.exp (Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ))
      let S_K := primesBetween X₀ (z K)
      let B : ℕ → Finset ℕ := fun j ↦ primesBetween (z j) (z (j + 1))
      let m : ℕ → ℝ := fun p ↦ ∫ ω, tiltW t p (f p ω) * logC t p (f p ω) ∂μ
      let ξ : ℕ → Ω → ℝ := fun j ω ↦ ∑ p ∈ B j, (logC t p (f p ω) - m p)
      let ν := primeTiltMeasure μ f S_K (tiltW t)
      (∀ p ∈ S_K, ∀ ω, 0 ≤ tiltW t p (f p ω)) ∧
      (∀ p ∈ S_K, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, tiltW t p (f p ω) ≤ M) ∧
      (∀ p ∈ S_K, ∫ ω, tiltW t p (f p ω) ∂μ = 1) ∧
      (∀ k ∈ Finset.Icc 1 K, 2 * (k : ℝ) * Δ - D_drift ≤ ∑ p ∈ primesBetween X₀ (z k), m p) ∧
      (∀ a' : ℝ, 0 ≤ a' →
        ν.real {ω | ∀ k ≤ K, ∑ j ∈ Finset.range k, ξ j ω ≤ a' + 2 * Real.log ((k : ℝ) + 1)} ≤
          C_bal * (a' + 1) / Real.sqrt (K : ℝ))) :
    let C₁ := C_bal * (Real.log (2 * R_mert) + D_drift + 1)
    ∫ ω, (∫ t in Set.Icc a₀ b₀, ‖prod (primesBetween X₀ y) t ω‖ ^ 2) ^ q ∂μ ≤
      (4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) *
        ((b₀ - a₀) * meanSq (primesBetween X₀ y)) ^ q *
        (1 / ((1 - q) * Real.sqrt (K : ℝ))) ^ q := by
  classical
  dsimp only
  set z : ℕ → ℝ := fun k ↦ Real.exp (Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ))
  have hz0 : z 0 = X₀ := by
    simp only [z, Nat.cast_zero, zero_mul, add_zero]
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have hz_mono : ∀ {i j : ℕ}, i ≤ j → z i ≤ z j := fun {i j} hij ↦ by
    refine Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_)
    have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith
  have hX₀_le_y : X₀ ≤ y := hz0 ▸ (hz_mono (Nat.zero_le K)).trans hzK_le
  have hlogz : ∀ k : ℕ, Real.log (z k) = Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ) :=
    fun k ↦ Real.log_exp _
  have hlogz_eq : ∀ k : ℕ, Real.log (z k) = Real.log X₀ * Real.exp ((k : ℝ) * Δ) := fun k ↦ by
    rw [hlogz, Real.exp_add, Real.exp_log (by linarith)]
  have hL : 0 < b₀ - a₀ := sub_pos.mpr hab
  set S_all := primesBetween X₀ y
  set S_K := primesBetween X₀ (z K)
  set S_tail := primesBetween (z K) y
  have hSall_prime : ∀ p ∈ S_all, p.Prime := fun p hp ↦ primesBetween_prime hp
  have hSK_prime : ∀ p ∈ S_K, p.Prime := fun p hp ↦ primesBetween_prime hp
  have hStail_prime : ∀ p ∈ S_tail, p.Prime := fun p hp ↦ primesBetween_prime hp
  have hS_ge11 : ∀ k : ℕ, ∀ p ∈ primesBetween X₀ (z k), p.Prime ∧ 11 ≤ p := fun k p hp ↦ by
    have hmem := (mem_primesBetween (by linarith)).mp hp
    refine ⟨hmem.1, ?_⟩
    have : (11 : ℝ) < (p : ℝ) := by linarith [hmem.2.1]
    exact_mod_cast this.le
  have hM_all_pos : 0 < meanSq S_all := hmeanSq_pos S_all hSall_prime
  have hden_pos : 0 < (b₀ - a₀) * meanSq S_all := mul_pos hL hM_all_pos
  set H : Ω → ℝ := fun ω ↦
    (1 / ((b₀ - a₀) * meanSq S_all)) * ∫ t in Set.Icc a₀ b₀, ‖prod S_all t ω‖ ^ 2
  obtain ⟨φ_all, hφ_all_meas, hφ_all_eq⟩ := hprod_meas S_all
  have hF_all_meas : Measurable (Function.uncurry fun ω t ↦ ‖prod S_all t ω‖ ^ 2) := by
    have h := (hφ_all_meas.norm.pow_const 2).comp
      ((Measurable.of_eval fun p : S_all ↦ (hf_meas p.val).comp measurable_fst).prodMk
        measurable_snd)
    convert h using 1; ext ⟨ω, t⟩; simp [hφ_all_eq]
  have hH_meas : Measurable H :=
    measurable_const.mul (measurable_setIntegral_Icc_of_joint hF_all_meas a₀ b₀)
  have hH_nn : ∀ ω, 0 ≤ H ω := fun ω ↦
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  set C_shift : ℝ := Real.log (2 * R_mert) + D_drift
  have hCshift_nn : 0 ≤ C_shift :=
    add_nonneg (Real.log_nonneg (by linarith)) hD_nn
  set C₁ : ℝ := C_bal * (C_shift + 1)
  have hC₁_pos : 0 < C₁ := mul_pos hCbal (by linarith)
  have hbarrier : ∀ a : ℝ, 1 ≤ a → ∃ G : Set Ω, MeasurableSet G ∧
      IntegrableOn H G μ ∧
      ∫ ω in G, H ω ∂μ ≤ C₁ * (a + 1) / Real.sqrt (K : ℝ) ∧
      μ.real Gᶜ ≤ 9000 * Real.exp (-a) := by
    intro a ha1
    let M_nat : ℕ → ℕ := fun k ↦ max 1 ⌈(b₀ - a₀) * Real.log (z k)⌉₊
    have hM_pos : ∀ k : ℕ, 1 ≤ M_nat k := fun k ↦ le_max_left 1 _
    let u_end : ℕ → ℕ → ℝ := fun k m ↦ a₀ + (m : ℝ) * ((b₀ - a₀) / (M_nat k : ℝ))
    let v_end : ℕ → ℕ → ℝ := fun k m ↦ a₀ + ((m + 1 : ℕ) : ℝ) * ((b₀ - a₀) / (M_nat k : ℝ))
    have huv_lt : ∀ k m, u_end k m < v_end k m := fun k m ↦ by
      have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast (hM_pos k)
      simp only [u_end, v_end, Nat.cast_add, Nat.cast_one]
      nlinarith [div_pos hL hM0]
    have huv_len : ∀ k m, v_end k m - u_end k m = (b₀ - a₀) / (M_nat k : ℝ) := fun k m ↦ by
      simp only [u_end, v_end, Nat.cast_add, Nat.cast_one]; ring
    have huv_small : ∀ k m, (v_end k m - u_end k m) * Real.log (z k) ≤ 1 := fun k m ↦ by
      rw [huv_len]
      have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast (hM_pos k)
      rw [div_mul_eq_mul_div, div_le_one hM0]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    let T_thr : ℕ → ℝ := fun k ↦
      meanSq (primesBetween X₀ (z k)) * (M_nat k : ℝ) *
        Real.exp (a + 2 * Real.log ((k : ℝ) + 1))
    let G_good : Set Ω := {ω | ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.range (M_nat k),
      sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω ≤ T_thr k}
    have hG_eq_iInter : G_good =
        ⋂ k ∈ Finset.Icc 1 K, ⋂ m ∈ Finset.range (M_nat k),
          {ω | sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω ≤ T_thr k} := by
      ext ω; simp [G_good]
    have hG_meas : MeasurableSet G_good := by
      rw [hG_eq_iInter]
      refine Finset.measurableSet_biInter _ fun k _ ↦
        Finset.measurableSet_biInter _ fun m _ ↦ ?_
      obtain ⟨φ, hφ_meas, hφ_eq⟩ := hsob_coord (primesBetween X₀ (z k)) (u_end k m) (v_end k m)
      have hm : Measurable (sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m)) := by
        have := hφ_meas.comp (Measurable.of_eval fun p : primesBetween X₀ (z k) ↦ hf_meas p.val)
        convert this using 1; ext ω; exact hφ_eq ω
      exact measurableSet_le hm measurable_const
    have hG_compl : μ.real G_goodᶜ ≤ 9000 * Real.exp (-a) := by
      have hcompl_eq : G_goodᶜ =
          ⋃ k ∈ Finset.Icc 1 K, ⋃ m ∈ Finset.range (M_nat k),
            {ω | T_thr k < sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω} := by
        ext ω; simp [G_good, not_forall, not_le, and_assoc]
      rw [hcompl_eq]
      calc μ.real (⋃ k ∈ Finset.Icc 1 K, ⋃ m ∈ Finset.range (M_nat k),
              {ω | T_thr k < sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω})
          ≤ ∑ k ∈ Finset.Icc 1 K,
              μ.real (⋃ m ∈ Finset.range (M_nat k),
                {ω | T_thr k < sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω}) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (M_nat k),
              μ.real {ω | T_thr k <
                sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω} :=
            Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K,
              (9000 * Real.exp (-a)) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hT_pos : 0 < T_thr k := by
              have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast hM_pos k
              have hm0 : 0 < meanSq (primesBetween X₀ (z k)) :=
                hmeanSq_pos _ fun p hp ↦ primesBetween_prime hp
              positivity
            have hterm : ∀ m ∈ Finset.range (M_nat k),
                μ.real {ω | T_thr k <
                  sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω} ≤
                  9000 * Real.exp (-a) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) / (M_nat k : ℝ) := by
              intro m _
              have hlen_km : (v_end k m - u_end k m) *
                  Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ) ≤ 1 := by
                rw [← hlogz k]; exact huv_small k m
              obtain ⟨hint_km, hE_km⟩ := hsob_int k hk (u_end k m) (v_end k m) (huv_lt k m) hlen_km
              have hsub : {ω | T_thr k <
                    sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω} ⊆
                  {ω | T_thr k ≤
                    sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω} := by
                intro ω hω; exact le_of_lt (Set.mem_ofPred_eq.mp hω)
              have hmarkov := mul_meas_ge_le_integral_of_nonneg
                (Eventually.of_forall (hsob_nn _ _ _ (huv_lt k m))) hint_km (T_thr k)
              have hprob_le : μ.real {ω | T_thr k ≤
                    sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω} ≤
                  9000 * meanSq (primesBetween X₀ (z k)) / T_thr k := by
                rw [le_div_iff₀' hT_pos]
                exact hmarkov.trans hE_km
              refine (measureReal_mono hsub).trans (hprob_le.trans ?_)
              have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast hM_pos k
              have hm0 : 0 < meanSq (primesBetween X₀ (z k)) :=
                hmeanSq_pos _ fun p hp ↦ primesBetween_prime hp
              have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hexp_eq : Real.exp (a + 2 * Real.log ((k : ℝ) + 1)) =
                  Real.exp a * ((k : ℝ) + 1) ^ 2 := by
                rw [Real.exp_add, show 2 * Real.log ((k : ℝ) + 1) =
                  Real.log (((k : ℝ) + 1) ^ 2) by rw [Real.log_pow]; ring,
                  Real.exp_log (sq_pos_of_pos hk1)]
              have heq_rhs : 9000 * meanSq (primesBetween X₀ (z k)) / T_thr k =
                  9000 * Real.exp (-a) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) / (M_nat k : ℝ) := by
                simp only [T_thr, hexp_eq, Real.exp_neg]
                field_simp [hm0.ne', hM0.ne', (Real.exp_pos a).ne', hk1.ne']
              exact le_of_eq heq_rhs
            calc ∑ m ∈ Finset.range (M_nat k),
                  μ.real {ω | T_thr k <
                    sobolevMaj (primesBetween X₀ (z k)) (u_end k m) (v_end k m) ω}
                ≤ ∑ _m ∈ Finset.range (M_nat k),
                    (9000 * Real.exp (-a) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) / (M_nat k : ℝ)) :=
                  Finset.sum_le_sum hterm
              _ = (M_nat k : ℝ) *
                    (9000 * Real.exp (-a) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) / (M_nat k : ℝ)) := by
                  simp
              _ = (9000 * Real.exp (-a)) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
                  have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast hM_pos k
                  field_simp [hM0.ne']
        _ = (9000 * Real.exp (-a)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (9000 * Real.exp (-a)) * 1 :=
            mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le_one K) (by positivity)
        _ = 9000 * Real.exp (-a) := mul_one _
    -- Integrability of H on G_good
    obtain ⟨M_all, hM_all, hbd_all⟩ := hprod_bd S_all hSall_prime
    have hvol : volume.real (Set.Icc a₀ b₀) = b₀ - a₀ := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hL.le]
    have hH_int : IntegrableOn H G_good μ := by
      refine (Integrable.of_bound hH_meas.aestronglyMeasurable
        ((1 / ((b₀ - a₀) * meanSq S_all)) * ((b₀ - a₀) * M_all))
        (Eventually.of_forall fun ω ↦ ?_)).integrableOn
      rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn ω)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∫ t in Set.Icc a₀ b₀, ‖prod S_all t ω‖ ^ 2
          ≤ ∫ _t in Set.Icc a₀ b₀, M_all := setIntegral_mono_on
            (Integrable.of_bound
              ((hF_all_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
              M_all (Eventually.of_forall fun t ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd_all ω t))
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t _ ↦ hbd_all ω t
        _ = (b₀ - a₀) * M_all := by rw [setIntegral_const, smul_eq_mul, hvol]
    -- Represent indicator of G_good as a measurable function of S_K coordinates
    have hG_ind_coord : ∃ φG : (S_K → ℂ) → ℝ, Measurable φG ∧
        ∀ ω, G_good.indicator (fun _ ↦ (1 : ℝ)) ω = φG (fun p ↦ f p.val ω) := by
      have hsubK : ∀ k ∈ Finset.Icc 1 K, primesBetween X₀ (z k) ⊆ S_K := fun k hk ↦ by
        intro p hp
        have hzk : z k ≤ z K := hz_mono (Finset.mem_Icc.mp hk).2
        have hmem := (mem_primesBetween (by linarith)).mp hp
        exact (mem_primesBetween (by linarith)).mpr ⟨hmem.1, hmem.2.1, hmem.2.2.trans hzk⟩
      choose φ_sob hφ_sob_m hφ_sob_e using fun k (hk : k ∈ Finset.Icc 1 K) m ↦
        hsob_coord (primesBetween X₀ (z k)) (u_end k m) (v_end k m)
      let G_coord : Set (S_K → ℂ) :=
        ⋂ k ∈ Finset.Icc 1 K, ⋂ m ∈ Finset.range (M_nat k),
          {g : S_K → ℂ |
            ∀ hk : k ∈ Finset.Icc 1 K,
              φ_sob k hk m (fun p ↦ g ⟨p.val, hsubK k hk p.property⟩) ≤ T_thr k}
      have hGc_meas : MeasurableSet G_coord := by
        refine Finset.measurableSet_biInter _ fun k hk ↦
          Finset.measurableSet_biInter _ fun m _ ↦ ?_
        have hset : {g : S_K → ℂ | ∀ hk' : k ∈ Finset.Icc 1 K,
              φ_sob k hk' m (fun p ↦ g ⟨p.val, hsubK k hk' p.property⟩) ≤ T_thr k} =
            {g : S_K → ℂ | φ_sob k hk m (fun p ↦ g ⟨p.val, hsubK k hk p.property⟩) ≤ T_thr k} := by
          ext g; simp [hk]
        rw [hset]
        exact measurableSet_le
          ((hφ_sob_m k hk m).comp (Measurable.of_eval fun p ↦ measurable_pi_apply _))
          measurable_const
      refine ⟨G_coord.indicator (fun _ ↦ (1 : ℝ)), measurable_const.indicator hGc_meas, fun ω ↦ ?_⟩
      have hiff : ω ∈ G_good ↔ (fun p : S_K ↦ f p.val ω) ∈ G_coord := by
        simp only [G_good, G_coord, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h k hk m hm hk'
          rw [← hφ_sob_e k hk' m ω]
          exact h k hk m hm
        · intro h k hk m hm
          rw [hφ_sob_e k hk m ω]
          exact h k hk m hm hk
      by_cases hω : ω ∈ G_good
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mpr hω)]
    -- Pointwise-in-t bound on ∫_{ω ∈ G_good} ‖prod S_all t ω‖^2 ∂μ
    have hpoint_t : ∀ t ∈ Set.Icc a₀ b₀,
        ∫ ω in G_good, ‖prod S_all t ω‖ ^ 2 ∂μ ≤
          meanSq S_all * (C₁ * (a + 1) / Real.sqrt (K : ℝ)) := by
      intro t ht
      have hdisj_K : Disjoint S_K S_tail := disjoint_primesBetween X₀ (z K) y
      have hunion_K : S_K ∪ S_tail = S_all :=
        primesBetween_union (hz0 ▸ hz_mono (Nat.zero_le K)) hzK_le
      have hprod_split : ∀ ω, ‖prod S_all t ω‖ ^ 2 =
          ‖prod S_K t ω‖ ^ 2 * ‖prod S_tail t ω‖ ^ 2 := fun ω ↦ by
        rw [← hunion_K, hprod_union S_K S_tail hdisj_K t ω, norm_mul, mul_pow]
      obtain ⟨φG, hφG_meas, hφG_eq⟩ := hG_ind_coord
      obtain ⟨φK, hφK_meas, hφK_eq⟩ := hprod_meas S_K
      obtain ⟨φT, hφT_meas, hφT_eq⟩ := hprod_meas S_tail
      have hfact : ∫ ω in G_good, ‖prod S_all t ω‖ ^ 2 ∂μ =
          (∫ ω in G_good, ‖prod S_K t ω‖ ^ 2 ∂μ) * meanSq S_tail := by
        rw [← integral_indicator hG_meas, ← integral_indicator hG_meas]
        have h1 : (fun ω ↦ G_good.indicator (fun ω' ↦ ‖prod S_all t ω'‖ ^ 2) ω) =
            fun ω ↦ (φG (fun p ↦ f p.val ω) * ‖φK (fun p ↦ f p.val ω) t‖ ^ 2) *
              ‖φT (fun p ↦ f p.val ω) t‖ ^ 2 := by
          ext ω
          by_cases hω : ω ∈ G_good
          · rw [Set.indicator_of_mem hω, ← hφG_eq ω, Set.indicator_of_mem hω, one_mul,
              hprod_split ω, ← hφK_eq t ω, ← hφT_eq t ω]
          · rw [Set.indicator_of_notMem hω, ← hφG_eq ω, Set.indicator_of_notMem hω,
              zero_mul, zero_mul]
        have h2 : (fun ω ↦ G_good.indicator (fun ω' ↦ ‖prod S_K t ω'‖ ^ 2) ω) =
            fun ω ↦ φG (fun p ↦ f p.val ω) * ‖φK (fun p ↦ f p.val ω) t‖ ^ 2 := by
          ext ω
          by_cases hω : ω ∈ G_good
          · rw [Set.indicator_of_mem hω, ← hφG_eq ω, Set.indicator_of_mem hω, one_mul, ← hφK_eq t ω]
          · rw [Set.indicator_of_notMem hω, ← hφG_eq ω, Set.indicator_of_notMem hω, zero_mul]
        have h3 : (fun ω ↦ ‖φT (fun p ↦ f p.val ω) t‖ ^ 2) = fun ω ↦ ‖prod S_tail t ω‖ ^ 2 :=
          funext fun ω ↦ by rw [← hφT_eq t ω]
        have hmul := integral_mul_eq_mul_integral_of_disjoint_primes hf_meas hf_ind hSK_prime
          hStail_prime hdisj_K
          (φ₁ := fun x : S_K → ℂ ↦ φG x * ‖φK x t‖ ^ 2)
          (φ₂ := fun x : S_tail → ℂ ↦ ‖φT x t‖ ^ 2)
          (hφG_meas.mul
            (((hφK_meas.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2))
          (((hφT_meas.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2)
        rw [h1, hmul, ← h2, h3, hmeanSq_int S_tail hStail_prime t]
      rw [hfact, ← hunion_K, hmeanSq_union S_K S_tail hdisj_K]
      rw [show meanSq S_K * meanSq S_tail * (C₁ * (a + 1) / Real.sqrt (K : ℝ)) =
        (meanSq S_K * (C₁ * (a + 1) / Real.sqrt (K : ℝ))) * meanSq S_tail by ring]
      refine mul_le_mul_of_nonneg_right ?_ (hmeanSq_pos S_tail hStail_prime).le
      -- Convert ∫_{G_good} ‖prod S_K t ω‖^2 ∂μ to meanSq S_K * ν.real G_good
      obtain ⟨hw_nn, hw_bd, hw_one, hdrift, hballot⟩ := hblock_ballot t ht
      set ν := primeTiltMeasure μ f S_K (tiltW t)
      have : IsProbabilityMeasure ν :=
        isProbabilityMeasure_primeTiltMeasure hf_meas hf_ind hSK_prime
          (fun p _ ↦ htilt_meas t p) hw_nn hw_bd hw_one
      have hradon : ∫ ω in G_good, ‖prod S_K t ω‖ ^ 2 ∂μ = meanSq S_K * ν.real G_good := by
        rw [primeTiltMeasure_real_apply_eq hf_meas (fun p _ ↦ htilt_meas t p) hw_nn hw_bd hG_meas,
          ← integral_const_mul]
        refine setIntegral_congr_fun hG_meas fun ω _ ↦ ?_
        exact htilt_eq S_K (hS_ge11 K) t ω
      rw [hradon]
      refine mul_le_mul_of_nonneg_left ?_ (hmeanSq_pos S_K hSK_prime).le
      -- Show G_good ⊆ ballot event with parameter a' = a + C_shift
      let B : ℕ → Finset ℕ := fun j ↦ primesBetween (z j) (z (j + 1))
      let m_p : ℕ → ℝ := fun p ↦ ∫ ω, tiltW t p (f p ω) * logC t p (f p ω) ∂μ
      let ξ : ℕ → Ω → ℝ := fun j ω ↦ ∑ p ∈ B j, (logC t p (f p ω) - m_p p)
      have hG_sub : G_good ⊆ {ω | ∀ k ≤ K,
          ∑ j ∈ Finset.range k, ξ j ω ≤ (a + C_shift) + 2 * Real.log ((k : ℝ) + 1)} := by
        intro ω hω k hk
        by_cases hk0 : k = 0
        · subst hk0; simp; linarith
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hkIcc : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hk⟩
          -- Find subinterval m < M_nat k containing t
          have hm_ex : ∃ m ∈ Finset.range (M_nat k), t ∈ Set.Icc (u_end k m) (v_end k m) := by
            have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast hM_pos k
            have hfrac_nn : 0 ≤ (t - a₀) * (M_nat k : ℝ) / (b₀ - a₀) := by
              have : 0 ≤ t - a₀ := sub_nonneg.mpr ht.1
              positivity
            have hfrac_le : (t - a₀) * (M_nat k : ℝ) / (b₀ - a₀) ≤ (M_nat k : ℝ) := by
              rw [div_le_iff₀ hL]
              have : t - a₀ ≤ b₀ - a₀ := sub_le_sub_right ht.2 a₀
              nlinarith
            by_cases htop : t = b₀
            · refine ⟨M_nat k - 1, Finset.mem_range.mpr (Nat.sub_lt (hM_pos k) Nat.zero_lt_one), ?_⟩
              have hcast : ((M_nat k - 1 + 1 : ℕ) : ℝ) = (M_nat k : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel (hM_pos k)
              have hcast' : ((M_nat k - 1 : ℕ) : ℝ) ≤ (M_nat k : ℝ) := by
                exact_mod_cast Nat.sub_le (M_nat k) 1
              simp only [u_end, v_end, hcast, Set.mem_Icc, htop]
              constructor
              · have : ((M_nat k - 1 : ℕ) : ℝ) * ((b₀ - a₀) / (M_nat k : ℝ)) ≤ b₀ - a₀ := by
                  rw [mul_div_assoc', div_le_iff₀ hM0]; nlinarith
                linarith
              · have : (M_nat k : ℝ) * ((b₀ - a₀) / (M_nat k : ℝ)) = b₀ - a₀ := by
                  field_simp [hM0.ne']
                linarith
            · have hlt : (t - a₀) * (M_nat k : ℝ) / (b₀ - a₀) < (M_nat k : ℝ) := by
                rw [div_lt_iff₀ hL]
                have : t - a₀ < b₀ - a₀ := sub_lt_sub_right (lt_of_le_of_ne ht.2 htop) a₀
                nlinarith
              let m := ⌊(t - a₀) * (M_nat k : ℝ) / (b₀ - a₀)⌋₊
              have hm_lt : m < M_nat k := (Nat.floor_lt hfrac_nn).mpr hlt
              refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
              have hm_le : (m : ℝ) ≤ (t - a₀) * (M_nat k : ℝ) / (b₀ - a₀) := Nat.floor_le hfrac_nn
              have hm_gt : (t - a₀) * (M_nat k : ℝ) / (b₀ - a₀) < (m : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              simp only [u_end, v_end, Set.mem_Icc, Nat.cast_add, Nat.cast_one]
              constructor
              · have : (m : ℝ) * (b₀ - a₀) ≤ (t - a₀) * (M_nat k : ℝ) := by
                  have h1 := (le_div_iff₀ hL).mp hm_le; linarith
                have : (m : ℝ) * ((b₀ - a₀) / (M_nat k : ℝ)) ≤ t - a₀ := by
                  rw [mul_div_assoc', div_le_iff₀ hM0]; linarith
                linarith
              · have : (t - a₀) * (M_nat k : ℝ) ≤ ((m : ℝ) + 1) * (b₀ - a₀) := by
                  have h1 := (div_lt_iff₀ hL).mp hm_gt; linarith
                have : t - a₀ ≤ ((m : ℝ) + 1) * ((b₀ - a₀) / (M_nat k : ℝ)) := by
                  rw [mul_div_assoc', le_div_iff₀ hM0]; linarith
                linarith
          obtain ⟨m, hm_mem, ht_mem⟩ := hm_ex
          have hnorm_le_T : ‖prod (primesBetween X₀ (z k)) t ω‖ ^ 2 ≤ T_thr k :=
            (hsob_dom _ (fun p hp ↦ primesBetween_prime hp) _ _ t (huv_lt k m) ht_mem ω).trans
              (hω k hkIcc m hm_mem)
          have hlog_le : Real.log (‖prod (primesBetween X₀ (z k)) t ω‖ ^ 2) ≤ Real.log (T_thr k) :=
            Real.log_le_log (hprod_pos _ (hS_ge11 k) t ω) hnorm_le_T
          -- Bound M_nat k ≤ 2 * exp (k * Δ)
          have hMk_le : (M_nat k : ℝ) ≤ 2 * Real.exp ((k : ℝ) * Δ) := by
            have h1 : (b₀ - a₀) * Real.log (z k) ≤ Real.exp ((k : ℝ) * Δ) := by
              rw [hlogz_eq k, ← mul_assoc]
              exact mul_le_of_le_one_left (Real.exp_pos _).le hlen
            have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((k : ℝ) * Δ) :=
              Real.one_le_exp (by positivity)
            have hceil_le : (⌈(b₀ - a₀) * Real.log (z k)⌉₊ : ℝ) ≤ 2 * Real.exp ((k : ℝ) * Δ) := by
              have hnn : 0 ≤ (b₀ - a₀) * Real.log (z k) :=
                mul_nonneg hL.le (by rw [hlogz]; positivity)
              have hlt := Nat.ceil_lt_add_one hnn
              linarith
            have hmax : (M_nat k : ℝ) = max (1 : ℝ) (⌈(b₀ - a₀) * Real.log (z k)⌉₊ : ℝ) := by
              simp [M_nat, Nat.cast_max]
            rw [hmax]
            exact max_le (by linarith) hceil_le
          have hT_le : T_thr k ≤ (2 * R_mert) * Real.exp (2 * (k : ℝ) * Δ) *
              Real.exp (a + 2 * Real.log ((k : ℝ) + 1)) := by
            have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast hM_pos k
            have hm_le := hmeanSq_mert k hkIcc
            have hm_nn : 0 ≤ meanSq (primesBetween X₀ (z k)) :=
              (hmeanSq_pos _ fun p hp ↦ primesBetween_prime hp).le
            have hprod : meanSq (primesBetween X₀ (z k)) * (M_nat k : ℝ) ≤
                (2 * R_mert) * Real.exp (2 * (k : ℝ) * Δ) := by
              calc meanSq (primesBetween X₀ (z k)) * (M_nat k : ℝ)
                  ≤ (R_mert * Real.exp ((k : ℝ) * Δ)) * (2 * Real.exp ((k : ℝ) * Δ)) :=
                    mul_le_mul hm_le hMk_le hM0.le (by positivity)
                _ = (2 * R_mert) * (Real.exp ((k : ℝ) * Δ) * Real.exp ((k : ℝ) * Δ)) := by ring
                _ = (2 * R_mert) * Real.exp (2 * (k : ℝ) * Δ) := by
                    rw [← Real.exp_add, show (k : ℝ) * Δ + (k : ℝ) * Δ = 2 * (k : ℝ) * Δ by ring]
            exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
          have hlogT_le : Real.log (T_thr k) ≤
              Real.log (2 * R_mert) + 2 * (k : ℝ) * Δ + a + 2 * Real.log ((k : ℝ) + 1) := by
            have hT_pos : 0 < T_thr k := by
              have hM0 : (0 : ℝ) < (M_nat k : ℝ) := by exact_mod_cast hM_pos k
              have hm0 : 0 < meanSq (primesBetween X₀ (z k)) :=
                hmeanSq_pos _ fun p hp ↦ primesBetween_prime hp
              positivity
            calc Real.log (T_thr k)
                ≤ Real.log ((2 * R_mert) * Real.exp (2 * (k : ℝ) * Δ) *
                    Real.exp (a + 2 * Real.log ((k : ℝ) + 1))) :=
                  Real.log_le_log hT_pos hT_le
              _ = Real.log (2 * R_mert) + 2 * (k : ℝ) * Δ + a + 2 * Real.log ((k : ℝ) + 1) := by
                  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
                    Real.log_mul (by positivity) (Real.exp_pos _).ne',
                    Real.log_exp, Real.log_exp]
                  ring
          -- Decompose ∑_{j < k} ξ j ω = log(‖prod S_k‖^2) - ∑_{p ∈ S_k} m_p
          have hsum_blocks : ∀ r : ℕ,
              ∑ j ∈ Finset.range r, ∑ p ∈ B j, (logC t p (f p ω) - m_p p) =
                ∑ p ∈ primesBetween X₀ (z r), (logC t p (f p ω) - m_p p) := by
            intro r
            induction r with
            | zero =>
              rw [primesBetween_def]; simp [hz0]
            | succ n ihn =>
              rw [Finset.sum_range_succ, ihn,
                ← Finset.sum_union (disjoint_primesBetween X₀ (z n) (z (n + 1))),
                primesBetween_union (hz0 ▸ hz_mono (Nat.zero_le n)) (hz_mono (Nat.le_succ n))]
          have hξ_sum : ∑ j ∈ Finset.range k, ξ j ω =
              Real.log (‖prod (primesBetween X₀ (z k)) t ω‖ ^ 2) -
                ∑ p ∈ primesBetween X₀ (z k), m_p p := by
            change ∑ j ∈ Finset.range k, ∑ p ∈ B j, (logC t p (f p ω) - m_p p) = _
            rw [hsum_blocks k, Finset.sum_sub_distrib, ← hlog_eq _ (hS_ge11 k) t ω]
          rw [hξ_sum]
          have hdr := hdrift k hkIcc
          linarith
      calc ν.real G_good
          ≤ ν.real {ω | ∀ k ≤ K,
              ∑ j ∈ Finset.range k, ξ j ω ≤ (a + C_shift) + 2 * Real.log ((k : ℝ) + 1)} :=
            measureReal_mono hG_sub
        _ ≤ C_bal * ((a + C_shift) + 1) / Real.sqrt (K : ℝ) :=
            hballot (a + C_shift) (by linarith)
        _ ≤ C₁ * (a + 1) / Real.sqrt (K : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have : a + C_shift + 1 ≤ (C_shift + 1) * (a + 1) := by nlinarith
            simpa only [C₁, mul_assoc] using mul_le_mul_of_nonneg_left this hCbal.le
    -- Integrate over t ∈ [a₀, b₀] via Fubini
    have hH_int_le : ∫ ω in G_good, H ω ∂μ ≤ C₁ * (a + 1) / Real.sqrt (K : ℝ) := by
      have hswap := setIntegral_integral_Icc_swap (μ := μ) hF_all_meas
        (fun ω t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd_all ω t) (G := G_good) a₀ b₀
      have : IsFiniteMeasure (volume.restrict (Set.Icc a₀ b₀)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      have hmeas_t : Measurable (fun t ↦ ∫ ω in G_good, ‖prod S_all t ω‖ ^ 2 ∂μ) :=
        (hF_all_meas.stronglyMeasurable.integral_prod_left' (μ := μ.restrict G_good)).measurable
      have hint_t : IntegrableOn (fun t ↦ ∫ ω in G_good, ‖prod S_all t ω‖ ^ 2 ∂μ)
          (Set.Icc a₀ b₀) volume :=
        Integrable.of_bound hmeas_t.aestronglyMeasurable M_all (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hG_meas fun _ _ ↦ sq_nonneg _)]
          calc ∫ ω in G_good, ‖prod S_all t ω‖ ^ 2 ∂μ
              ≤ ∫ _ω in G_good, M_all ∂μ := setIntegral_mono_on
                (Integrable.of_bound
                  ((hF_all_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
                  M_all (Eventually.of_forall fun ω ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                    exact hbd_all ω t)).integrableOn
                (integrableOn_const (measure_ne_top μ G_good)) hG_meas fun ω _ ↦ hbd_all ω t
            _ = μ.real G_good * M_all := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ 1 * M_all := mul_le_mul_of_nonneg_right
                ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp)) hM_all
            _ = M_all := one_mul _)
      calc ∫ ω in G_good, H ω ∂μ
          = (1 / ((b₀ - a₀) * meanSq S_all)) *
              ∫ ω in G_good, (∫ t in Set.Icc a₀ b₀, ‖prod S_all t ω‖ ^ 2) ∂μ := by
            simp only [H, integral_const_mul]
        _ = (1 / ((b₀ - a₀) * meanSq S_all)) *
              ∫ t in Set.Icc a₀ b₀, (∫ ω in G_good, ‖prod S_all t ω‖ ^ 2 ∂μ) := by rw [hswap]
        _ ≤ (1 / ((b₀ - a₀) * meanSq S_all)) *
              ∫ _t in Set.Icc a₀ b₀, (meanSq S_all * (C₁ * (a + 1) / Real.sqrt (K : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on hint_t
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Icc hpoint_t) (by positivity)
        _ = (1 / ((b₀ - a₀) * meanSq S_all)) *
              ((b₀ - a₀) * (meanSq S_all * (C₁ * (a + 1) / Real.sqrt (K : ℝ)))) := by
            rw [setIntegral_const, smul_eq_mul, hvol]
        _ = C₁ * (a + 1) / Real.sqrt (K : ℝ) := by
            field_simp [hL.ne', hM_all_pos.ne']
    exact ⟨G_good, hG_meas, hH_int, hH_int_le, hG_compl⟩
  -- Invoke the barrier-family fractional-moment inequality
  have hbar := (integral_rpow_le_of_barrier_family hH_meas hH_nn
    (K := (K : ℝ)) (by exact_mod_cast hK) hq_lo hq_hi hC₁_pos (by norm_num : (0 : ℝ) < 9000)
    hbarrier).2
  have hscale : ∀ ω, (∫ t in Set.Icc a₀ b₀, ‖prod S_all t ω‖ ^ 2) ^ q =
      ((b₀ - a₀) * meanSq S_all) ^ q * (H ω) ^ q := fun ω ↦ by
    have hnn : 0 ≤ ∫ t in Set.Icc a₀ b₀, ‖prod S_all t ω‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    rw [← Real.mul_rpow hden_pos.le (hH_nn ω)]
    congr 1
    simp only [H]
    field_simp [hden_pos.ne']
  have hscale_int : ∫ ω, (∫ t in Set.Icc a₀ b₀, ‖prod S_all t ω‖ ^ 2) ^ q ∂μ =
      ((b₀ - a₀) * meanSq S_all) ^ q * ∫ ω, (H ω) ^ q ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hscale)
  rw [hscale_int]
  calc ((b₀ - a₀) * meanSq S_all) ^ q * ∫ ω, (H ω) ^ q ∂μ
      ≤ ((b₀ - a₀) * meanSq S_all) ^ q *
          ((4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) *
            (1 / ((1 - q) * Real.sqrt (K : ℝ))) ^ q) :=
        mul_le_mul_of_nonneg_left hbar (Real.rpow_nonneg hden_pos.le q)
    _ = (4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) *
          ((b₀ - a₀) * meanSq S_all) ^ q * (1 / ((1 - q) * Real.sqrt (K : ℝ))) ^ q := by ring

private lemma tail_scale_compare {C₁ Δ G M q : ℝ} {K : ℕ}
    (hC₁_pos : 0 < C₁) (hΔ_ge1 : 1 ≤ Δ) (hG_ge : Δ ≤ G)
    (hK_eq : K = ⌊G / Δ⌋₊) (hK_ge1 : 1 ≤ K) (hq_lo : 2 / 3 ≤ q) (hq_hi : q < 1)
    (hM_nn : 0 ≤ M) :
    (4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) * M ^ q *
        (1 / ((1 - q) * Real.sqrt (K : ℝ))) ^ q ≤
      ((4 + 240 * (9000 : ℝ)) * max 1 C₁ * Real.sqrt (2 * Δ)) * M ^ q *
        (1 / ((1 - q) * Real.sqrt G)) ^ q := by
  have hG_le_2KΔ : G ≤ 2 * Δ * (K : ℝ) := by
    have hlt : G / Δ < (K : ℝ) + 1 := hK_eq ▸ Nat.lt_floor_add_one (G / Δ)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    have : G / Δ ≤ 2 * (K : ℝ) := by linarith
    have := (div_le_iff₀ (by linarith : 0 < Δ)).mp this
    linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq_hi
  have hG0 : 0 < G := by linarith
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hsqrt_le : 1 / ((1 - q) * Real.sqrt (K : ℝ)) ≤
      Real.sqrt (2 * Δ) * (1 / ((1 - q) * Real.sqrt G)) := by
    have hsq : Real.sqrt G ≤ Real.sqrt (2 * Δ) * Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hG_le_2KΔ
    rw [mul_one_div, div_le_div_iff₀ (mul_pos h1q (Real.sqrt_pos.mpr hK0))
      (mul_pos h1q (Real.sqrt_pos.mpr hG0))]
    nlinarith
  have hrpow_le : (1 / ((1 - q) * Real.sqrt (K : ℝ))) ^ q ≤
      Real.sqrt (2 * Δ) * (1 / ((1 - q) * Real.sqrt G)) ^ q := by
    have h1 : (1 / ((1 - q) * Real.sqrt (K : ℝ))) ^ q ≤
        (Real.sqrt (2 * Δ)) ^ q * (1 / ((1 - q) * Real.sqrt G)) ^ q := by
      rw [← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hsqrt_le (by linarith)
    have h2 : (Real.sqrt (2 * Δ)) ^ q ≤ Real.sqrt (2 * Δ) := by
      have hge1 : 1 ≤ Real.sqrt (2 * Δ) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hq_hi.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) q))
  have hC_le : (4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) * Real.sqrt (2 * Δ) ≤
      (4 + 240 * (9000 : ℝ)) * max 1 C₁ * Real.sqrt (2 * Δ) := by
    have hC1_le : C₁ ^ q ≤ max 1 C₁ := by
      have h1 : C₁ ^ q ≤ (max 1 C₁) ^ q :=
        Real.rpow_le_rpow hC₁_pos.le (le_max_right 1 C₁) (by linarith)
      have h2 : (max 1 C₁) ^ q ≤ max 1 C₁ := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C₁) hq_hi.le
      exact h1.trans h2
    have h9000 : (9000 : ℝ) ^ (1 - q) ≤ 9000 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9000) (by linarith : 1 - q ≤ 1)
    have hsum : 4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q) ≤
        (4 + 240 * (9000 : ℝ)) * max 1 C₁ := by
      have hnn : 0 ≤ C₁ ^ q := Real.rpow_nonneg hC₁_pos.le q
      nlinarith
    exact mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
  have hMq_nn : 0 ≤ M ^ q := Real.rpow_nonneg hM_nn q
  have hD_nn : 0 ≤ (1 / ((1 - q) * Real.sqrt G)) ^ q := Real.rpow_nonneg (by positivity) q
  calc (4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) * M ^ q *
          (1 / ((1 - q) * Real.sqrt (K : ℝ))) ^ q
      ≤ (4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) * M ^ q *
          (Real.sqrt (2 * Δ) * (1 / ((1 - q) * Real.sqrt G)) ^ q) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = ((4 * C₁ ^ q + 240 * C₁ ^ q * (9000 : ℝ) ^ (1 - q)) * Real.sqrt (2 * Δ)) * M ^ q *
          (1 / ((1 - q) * Real.sqrt G)) ^ q := by ring
    _ ≤ ((4 + 240 * (9000 : ℝ)) * max 1 C₁ * Real.sqrt (2 * Δ)) * M ^ q *
          (1 / ((1 - q) * Real.sqrt G)) ^ q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hMq_nn) hD_nn

/-! ### 2. Steinhaus and Rademacher Tail-Interval Moment Bounds -/

/-- **Steinhaus tail-interval fractional-moment bound**: there exist constants `C > 0` and
`1 ≤ Δ` such that for any `IsSteinhausRandomMult μ f` and any `X₀, y, a₀, b₀, q : ℝ` satisfying
`0 < X₀`, `Real.exp 2 ≤ Real.log X₀`, `1 ≤ y`, `a₀ < b₀`, `(b₀ - a₀) * Real.log X₀ ≤ 1`,
`Real.log (Real.log X₀) + Δ ≤ Real.log (Real.log y)`, and `2 / 3 ≤ q < 1`,
$$\int_\Omega \left(\int_{a_0}^{b_0} \lVert F_{(X_0, y]}(t)(\omega) \rVert^2 \,
  \mathrm{d}t\right)^q \, \mathrm{d}\mu(\omega)
  \le C \, \bigl((b_0 - a_0) \, C_f((X_0, y])\bigr)^q
  \bigl((1 - q) \sqrt{\log \log y - \log \log X_0}\bigr)^{-q},$$
where $F_{(X_0, y]}(t)$ is `steinhausProd f (primesBetween X₀ y) t` and $C_f((X_0, y])$ is
`steinhausMeanSqSet (primesBetween X₀ y)`. -/
theorem steinhaus_tail_interval_moment :
    ∃ (C Δ : ℝ), 0 < C ∧ 1 ≤ Δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        IsSteinhausRandomMult μ f →
        ∀ {X₀ y a₀ b₀ q : ℝ},
          0 < X₀ → Real.exp 2 ≤ Real.log X₀ → 1 ≤ y → a₀ < b₀ →
          (b₀ - a₀) * Real.log X₀ ≤ 1 →
          Real.log (Real.log X₀) + Δ ≤ Real.log (Real.log y) →
          2 / 3 ≤ q → q < 1 →
          ∫ ω, (∫ t in Set.Icc a₀ b₀, ‖steinhausProd f (primesBetween X₀ y) t ω‖ ^ 2) ^ q ∂μ ≤
            C * ((b₀ - a₀) * steinhausMeanSqSet (primesBetween X₀ y)) ^ q *
              (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X₀)))) ^ q := by
  obtain ⟨c₁, c₂, hc₁, hc12, hmert⟩ :=
    PaperLib.AnalyticNumberTheory.prod_primesLE_one_sub_inv_inv_bounds
  have hc₂ : 0 < c₂ := hc₁.trans_le hc12
  have hRm : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hc12
  let Δ : ℝ := max 1 (Real.log (c₂ / c₁) + 700)
  have hΔ : 1 ≤ Δ := le_max_left 1 _
  have hΔ_ge : Real.log (c₂ / c₁) + 700 ≤ Δ := le_max_right 1 _
  let v_max : ℝ := 4 * Δ
  have hvmax : 1 ≤ v_max := by linarith
  let E₀ : ℝ := Real.exp (2 * v_max)
  obtain ⟨C_bal, hCbal, hballot_thm⟩ :=
    logarithmic_barrier_ballot_bound (v_min := 1) (v_max := v_max) (E₀ := E₀)
      zero_lt_one hvmax (Real.exp_pos _)
  let D_drift : ℝ := 2 * Real.log (c₂ / c₁) + 424
  have hD_nn : 0 ≤ D_drift := by
    have : 0 ≤ Real.log (c₂ / c₁) := Real.log_nonneg hRm
    linarith
  let C₁ : ℝ := C_bal * (Real.log (2 * (c₂ / c₁)) + D_drift + 1)
  have hC₁_pos : 0 < C₁ := mul_pos hCbal (by
    have : 0 ≤ Real.log (2 * (c₂ / c₁)) := Real.log_nonneg (by linarith)
    linarith)
  let C_pre : ℝ := (4 + 240 * (9000 : ℝ)) * max 1 C₁ * Real.sqrt (2 * Δ)
  refine ⟨C_pre, Δ, by positivity, hΔ, ?_⟩
  intro Ω _ μ f hf X₀ y a₀ b₀ q hX₀_pos hlogX₀ hy1 hab hlen hgap hq_lo hq_hi
  have := hf.isProbabilityMeasure
  have hexp2_gt : (7 : ℝ) < Real.exp 2 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hlogX₀_gt7 : 7 < Real.log X₀ := hexp2_gt.trans_le hlogX₀
  have hX₀_ge11 : 11 ≤ X₀ := by
    have h1 : Real.exp 7 < X₀ := by
      rw [← Real.exp_log hX₀_pos]; exact Real.exp_lt_exp.mpr hlogX₀_gt7
    have h2 : (11 : ℝ) ≤ Real.exp 7 := by
      have := Real.add_one_le_exp (7 : ℝ)
      have h3 : Real.exp 7 = Real.exp 3 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
      have ha : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have hb : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      nlinarith
    linarith
  set G : ℝ := Real.log (Real.log y) - Real.log (Real.log X₀)
  have hG_ge : Δ ≤ G := by linarith
  have hlogy_pos : 0 < Real.log y := by
    have hnn : 0 ≤ Real.log y := Real.log_nonneg hy1
    rcases eq_or_lt_of_le hnn with heq | hpos
    · have : Real.log (Real.log X₀) ≥ 0 := Real.log_nonneg (by linarith)
      rw [← heq, Real.log_zero] at hgap; linarith
    · exact hpos
  let K : ℕ := ⌊G / Δ⌋₊
  have hK_ge1 : 1 ≤ K := (Nat.one_le_floor_iff _).mpr ((one_le_div (by linarith)).mpr hG_ge)
  have hKΔ_le : (K : ℝ) * Δ ≤ G := by
    have hfl : (K : ℝ) ≤ G / Δ := Nat.floor_le (div_nonneg (by linarith) (by linarith))
    exact (le_div_iff₀ (by linarith)).mp hfl
  have hzK_le : Real.exp (Real.exp (Real.log (Real.log X₀) + (K : ℝ) * Δ)) ≤ y := by
    have h1 : Real.log (Real.log X₀) + (K : ℝ) * Δ ≤ Real.log (Real.log y) := by linarith
    have h2 : Real.exp (Real.log (Real.log X₀) + (K : ℝ) * Δ) ≤ Real.log y := by
      rw [← Real.exp_log hlogy_pos]; exact Real.exp_le_exp.mpr h1
    rw [← Real.exp_log (by linarith : 0 < y)]
    exact Real.exp_le_exp.mpr h2
  set z : ℕ → ℝ := fun k ↦ Real.exp (Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ))
  have hz0 : z 0 = X₀ := by
    simp only [z, Nat.cast_zero, zero_mul, add_zero]
    rw [Real.exp_log (by linarith), Real.exp_log hX₀_pos]
  have hz_mono : ∀ {i j : ℕ}, i ≤ j → z i ≤ z j := fun {i j} hij ↦
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      nlinarith))
  have hlogz : ∀ k : ℕ, Real.log (z k) = Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ) :=
    fun k ↦ Real.log_exp _
  have hlogz_div : ∀ j k : ℕ, Real.log (z k) / Real.log (z j) =
      Real.exp (((k : ℝ) - (j : ℝ)) * Δ) := fun j k ↦ by
    rw [hlogz k, hlogz j, ← Real.exp_sub]
    congr 1; ring
  have habs := abstract_tail_interval_moment (μ := μ) (f := f) hf.measurable hf.iIndepFun_prime
    (X₀ := X₀) (y := y) (a₀ := a₀) (b₀ := b₀) (Δ := Δ) (R_mert := c₂ / c₁) (D_drift := D_drift)
    (v_max := v_max) (C_bal := C_bal) (K := K) (q := q)
    (by linarith) (by linarith) hab hlen hΔ hRm hD_nn hvmax hCbal hK_ge1 hzK_le hq_lo hq_hi
    (fun S t ω ↦ steinhausProd f S t ω) (fun S a b ω ↦ steinhausSobolevMaj f S a b ω)
    steinhausMeanSqSet steinhausTiltWeight steinhausLogCoord
    (fun S ↦ ⟨fun g t ↦
        ∏ p : S, (1 - g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹,
      measurable_steinhausProd_coord S, fun t ω ↦ steinhausProd_eq_coord f S t ω⟩)
    (fun S hS ↦ norm_steinhausProd_sq_bound hf hS)
    (fun S₁ S₂ hd t ω ↦ steinhausProd_union f hd t ω)
    (fun S hS ↦ steinhausMeanSqSet_pos hS)
    (fun S₁ S₂ hd ↦ steinhausMeanSqSet_union hd)
    (fun S hS t ↦ IsSteinhausRandomMult.integral_norm_steinhausProd_sq hf hS t)
    (fun k hk ↦ by
      have h1 := steinhaus_meanSq_ratio_le hc₁ hc₂ hmert (by linarith)
        (hz0 ▸ hz_mono (Nat.zero_le k))
      have hdiv : Real.log (z k) / Real.log X₀ = Real.exp ((k : ℝ) * Δ) := by
        rw [← hz0, hlogz_div 0 k]; simp
      simpa only [z, hdiv] using h1)
    (fun S a b ↦
      let ⟨φ, hm, he⟩ := exists_measurable_coord_steinhausSobolevMaj S a b
      ⟨φ, hm, fun ω ↦ he f ω⟩)
    (fun S a b hab' ω ↦ steinhausSobolevMaj_nonneg f S hab' ω)
    (fun S hS a b t hab' ht ω ↦ norm_steinhausProd_sq_le_sobolevMaj hf hS hab' ht ω)
    (fun k hk a b hab' hlen_k ↦ by
      have hzk_ge2 : 2 ≤ z k := by
        have := hz0 ▸ hz_mono (Nat.zero_le k); linarith
      have hS11 : ∀ p ∈ primesBetween X₀ (z k), p.Prime ∧ 11 ≤ p := fun p hp ↦ by
        have hm := (mem_primesBetween hX₀_pos.le).mp hp
        refine ⟨hm.1, ?_⟩
        exact_mod_cast (by linarith [hm.2.1] : (11 : ℝ) ≤ (p : ℝ))
      refine IsSteinhausRandomMult.integral_steinhausSobolevMaj_le hf hS11
        (primesBetween_subset_primesLE X₀ (z k)) hzk_ge2 hab' ?_
      rw [hlogz k]; exact hlen_k)
    (fun t p ↦ measurable_const.mul
      (((measurable_const.sub (measurable_id.mul measurable_const)).norm.pow_const 2).inv))
    (fun t p ↦ measurable_const.mul
      (Real.measurable_log.comp (measurable_const.sub (measurable_id.mul measurable_const)).norm))
    (fun S hS t ω ↦ by
      rw [steinhausProd_def, norm_prod, ← Finset.prod_pow, steinhausMeanSqSet_def,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp only [steinhausTiltWeight_def, norm_inv, inv_pow]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).1.two_le
      have h1p : 1 - 1 / (p : ℝ) ≠ 0 := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := by
          rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
        linarith
      rw [← mul_assoc, inv_mul_cancel₀ h1p, one_mul])
    (fun S hS t ω ↦ by
      have hfac_pos : ∀ p ∈ S,
          0 < ‖(1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2 :=
        fun p hp ↦ by
          have hp_p := (hS p hp).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
          have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
          have hnorm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
              (Real.sqrt (p : ℝ))⁻¹ := by
            rw [norm_mul, hf.norm_prime hp_p ω, one_mul, norm_prime_cpow_half p hp_p t]
          have hne : 1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) ≠ 0 := by
            intro h0
            have h1 := norm_sub_norm_le (1 : ℂ)
              (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
            rw [h0, norm_zero, norm_one, hnorm] at h1
            linarith [inv_lt_one_of_one_lt₀ hsp]
          exact sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hne))
      rw [steinhausProd_def, norm_prod, ← Finset.prod_pow,
        Real.log_prod (fun p hp ↦ (hfac_pos p hp).ne')]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [norm_inv, inv_pow, Real.log_inv, Real.log_pow]
      simp only [steinhausLogCoord_def, Nat.cast_ofNat]; ring)
    (fun S hS t ω ↦ by
      rw [steinhausProd_def, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp_p := (hS p hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
      have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
      have hnorm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
          (Real.sqrt (p : ℝ))⁻¹ := by
        rw [norm_mul, hf.norm_prime hp_p ω, one_mul, norm_prime_cpow_half p hp_p t]
      have hne : 1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) ≠ 0 := by
        intro h0
        have h1 := norm_sub_norm_le (1 : ℂ)
          (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
        rw [h0, norm_zero, norm_one, hnorm] at h1
        linarith [inv_lt_one_of_one_lt₀ hsp]
      exact sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hne)))
    hX₀_ge11
    (fun t _ ↦ by
      dsimp only
      set S_K := primesBetween X₀ (z K)
      set B : ℕ → Finset ℕ := fun j ↦ primesBetween (z j) (z (j + 1))
      set m_p : ℕ → ℝ := fun p ↦
        ∫ ω, steinhausTiltWeight t p (f p ω) * steinhausLogCoord t p (f p ω) ∂μ
      set v_p : ℕ → ℝ := fun p ↦
        ∫ ω, steinhausTiltWeight t p (f p ω) * (steinhausLogCoord t p (f p ω) - m_p p) ^ 2 ∂μ
      set ξ : ℕ → Ω → ℝ := fun j ω ↦ ∑ p ∈ B j, (steinhausLogCoord t p (f p ω) - m_p p)
      set ν := primeTiltMeasure μ f S_K (steinhausTiltWeight t)
      have hSK_ge11 : ∀ p ∈ S_K, p.Prime ∧ 11 ≤ p := fun p hp ↦ by
        have hm := (mem_primesBetween hX₀_pos.le).mp hp
        refine ⟨hm.1, ?_⟩
        exact_mod_cast (by linarith [hm.2.1] : (11 : ℝ) ≤ (p : ℝ))
      have hw_meas : ∀ p ∈ S_K, Measurable (steinhausTiltWeight t p) := fun p _ ↦
        measurable_const.mul
          (((measurable_const.sub (measurable_id.mul measurable_const)).norm.pow_const 2).inv)
      have hw_nn : ∀ p ∈ S_K, ∀ ω, 0 ≤ steinhausTiltWeight t p (f p ω) := fun p hp ω ↦
        ((IsSteinhausRandomMult.single_prime_tilted_bounds hf
          (hSK_ge11 p hp).1 (hSK_ge11 p hp).2 t).1 ω).1
      have hw_bd : ∀ p ∈ S_K, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, steinhausTiltWeight t p (f p ω) ≤ M :=
        fun p hp ↦ ⟨3, by norm_num, fun ω ↦
          ((IsSteinhausRandomMult.single_prime_tilted_bounds hf
            (hSK_ge11 p hp).1 (hSK_ge11 p hp).2 t).1 ω).2⟩
      have hw_one : ∀ p ∈ S_K, ∫ ω, steinhausTiltWeight t p (f p ω) ∂μ = 1 := fun p hp ↦
        (IsSteinhausRandomMult.single_prime_tilted_bounds hf
          (hSK_ge11 p hp).1 (hSK_ge11 p hp).2 t).2.1
      have hSK_prime : ∀ p ∈ S_K, p.Prime := fun p hp ↦ (hSK_ge11 p hp).1
      have : IsProbabilityMeasure ν :=
        isProbabilityMeasure_primeTiltMeasure hf.measurable hf.iIndepFun_prime hSK_prime
          hw_meas hw_nn hw_bd hw_one
      have hdrift : ∀ k ∈ Finset.Icc 1 K,
          2 * (k : ℝ) * Δ - D_drift ≤ ∑ p ∈ primesBetween X₀ (z k), m_p p := fun k hk ↦ by
        have hzk_ge : X₀ ≤ z k := hz0 ▸ hz_mono (Nat.zero_le k)
        have hinv := (sum_inv_prime_between_bounds hc₁ hc₂ hmert hX₀_ge11 hzk_ge).1
        have hdiv : Real.log (Real.log (z k) / Real.log X₀) = (k : ℝ) * Δ := by
          rw [← hz0, hlogz_div 0 k, Real.log_exp]; simp
        rw [hdiv] at hinv
        have hmp_lo : ∀ p ∈ primesBetween X₀ (z k),
            2 / (p : ℝ) - 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ m_p p := fun p hp ↦ by
          have hm := (mem_primesBetween hX₀_pos.le).mp hp
          have hp11 : 11 ≤ p := by exact_mod_cast (by linarith [hm.2.1] : (11 : ℝ) ≤ (p : ℝ))
          have hb := (IsSteinhausRandomMult.single_prime_tilted_bounds hf hm.1 hp11 t).2.2.2.1
          linarith [(abs_le.mp hb).1]
        have htail := sum_rpow_neg_three_halves_le (S := primesBetween X₀ (z k))
          (fun p hp ↦ (primesBetween_prime hp).two_le)
        calc 2 * (k : ℝ) * Δ - D_drift
            = 2 * ((k : ℝ) * Δ - Real.log (c₂ / c₁) - 2) - 210 * 2 := by simp only [D_drift]; ring
          _ ≤ 2 * (∑ p ∈ primesBetween X₀ (z k), 1 / (p : ℝ)) -
                210 * (∑ p ∈ primesBetween X₀ (z k), 1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
              linarith
          _ = ∑ p ∈ primesBetween X₀ (z k),
                (2 / (p : ℝ) - 210 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring
          _ ≤ ∑ p ∈ primesBetween X₀ (z k), m_p p := Finset.sum_le_sum hmp_lo
      refine ⟨hw_nn, hw_bd, hw_one, hdrift, ?_⟩
      -- Apply logarithmic_barrier_ballot_bound to the independent blocks ξ j under ν
      have hBS : ∀ j < K, B j ⊆ S_K := fun j hj p hp ↦ by
        have hzj_nn : 0 ≤ z j := (Real.exp_pos _).le
        have hm := (mem_primesBetween hzj_nn).mp hp
        have h1 : X₀ ≤ z j := hz0 ▸ hz_mono (Nat.zero_le j)
        have h2 : z (j + 1) ≤ z K := hz_mono hj
        exact (mem_primesBetween hX₀_pos.le).mpr ⟨hm.1, h1.trans_lt hm.2.1, hm.2.2.trans h2⟩
      have hBdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (B i) (B j) := fun i _ j _ hij ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [Finset.disjoint_left]
          intro p hpi hpj
          have hmi := (mem_primesBetween (Real.exp_pos _).le).mp hpi
          have hmj := (mem_primesBetween (Real.exp_pos _).le).mp hpj
          have hmono : z (i + 1) ≤ z j := hz_mono hlt
          linarith
        · rw [Finset.disjoint_left]
          intro p hpi hpj
          have hmi := (mem_primesBetween (Real.exp_pos _).le).mp hpi
          have hmj := (mem_primesBetween (Real.exp_pos _).le).mp hpj
          have hmono : z (j + 1) ≤ z i := hz_mono hgt
          linarith
      let Y : ℕ → ℂ → ℝ := fun p w ↦ steinhausLogCoord t p w - m_p p
      have hY_meas : ∀ p, Measurable (Y p) := fun p ↦
        (measurable_const.mul
          (Real.measurable_log.comp
            (measurable_const.sub (measurable_id.mul measurable_const)).norm)).sub measurable_const
      have hν_ind := iIndepFun_primeTiltMeasure hf.measurable hf.iIndepFun_prime hSK_prime
        hw_meas hw_nn hw_bd hw_one
      have hξ_ind : iIndepFun (fun j : Fin K ↦ ξ j.val) ν :=
        iIndepFun_disjoint_blocks hf.measurable hν_ind B hBS hBdisj Y fun _ _ p _ ↦ hY_meas p
      have hξ_meas : ∀ j < K, Measurable (ξ j) := fun j _ ↦
        Finset.measurable_sum _ fun p _ ↦ (hY_meas p).comp (hf.measurable p)
      have hblock : ∀ j < K,
          (∫ ω, ξ j ω ∂ν = 0) ∧
          (∫ ω, (ξ j ω) ^ 2 ∂ν = ∑ p ∈ B j, v_p p) ∧
          (Integrable (fun ω ↦ Real.exp (ξ j ω)) ν ∧ Integrable (fun ω ↦ Real.exp (-ξ j ω)) ν) ∧
          (∫ ω, Real.exp (ξ j ω) ∂ν ≤ Real.exp (2 * ∑ p ∈ B j, v_p p)) ∧
          (∫ ω, Real.exp (-ξ j ω) ∂ν ≤ Real.exp (2 * ∑ p ∈ B j, v_p p)) := fun j hj ↦ by
        refine block_tilted_moments hf.measurable hf.iIndepFun_prime (hBS j hj) hSK_prime
          hw_meas hw_nn hw_bd hw_one (fun p _ ↦ hY_meas p)
          (fun p hp ↦ by
            have hb := IsSteinhausRandomMult.single_prime_tilted_bounds hf
              (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t
            refine ⟨3 / Real.sqrt (p : ℝ) + |m_p p|, by positivity, fun ω ↦ ?_⟩
            exact (abs_sub _ _).trans (add_le_add (hb.2.2.1 ω) le_rfl))
          (fun p hp ↦ by
            have hb := IsSteinhausRandomMult.single_prime_tilted_bounds hf
              (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t
            have hwX_int : Integrable (fun ω ↦ steinhausTiltWeight t p (f p ω) *
                steinhausLogCoord t p (f p ω)) μ :=
              Integrable.of_bound
                (((hw_meas p (hBS j hj hp)).comp (hf.measurable p)).mul
                  ((measurable_const.mul (Real.measurable_log.comp
                    (measurable_const.sub (measurable_id.mul measurable_const)).norm)).comp
                    (hf.measurable p))).aestronglyMeasurable
                (3 * (3 / Real.sqrt (p : ℝ))) (Eventually.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb.1 ω).1]
                  exact mul_le_mul (hb.1 ω).2 (hb.2.2.1 ω) (abs_nonneg _) (by norm_num))
            have hwm_int : Integrable (fun ω ↦ steinhausTiltWeight t p (f p ω) * m_p p) μ :=
              (Integrable.of_bound
                ((hw_meas p (hBS j hj hp)).comp (hf.measurable p)).aestronglyMeasurable
                3 (Eventually.of_forall fun ω ↦ by
                  dsimp only [Function.comp_apply]
                  rw [Real.norm_eq_abs, abs_of_nonneg (hb.1 ω).1]; exact (hb.1 ω).2)).mul_const _
            have hsub_eq : (fun ω ↦ steinhausTiltWeight t p (f p ω) * Y p (f p ω)) =
                fun ω ↦ steinhausTiltWeight t p (f p ω) * steinhausLogCoord t p (f p ω) -
                  steinhausTiltWeight t p (f p ω) * m_p p := funext fun ω ↦ by simp only [Y]; ring
            rw [hsub_eq, integral_sub hwX_int hwm_int, integral_mul_const, hb.2.1, one_mul,
              sub_self])
          (fun _ _ ↦ rfl)
          (fun p hp ↦ (IsSteinhausRandomMult.single_prime_tilted_bounds hf
            (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t).2.2.2.2.2.1)
          (fun p hp ↦ (IsSteinhausRandomMult.single_prime_tilted_bounds hf
            (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t).2.2.2.2.2.2)
      have hvar_bounds : ∀ j < K, 1 ≤ ∑ p ∈ B j, v_p p ∧ ∑ p ∈ B j, v_p p ≤ v_max := fun j hj ↦ by
        have hzj_ge11 : 11 ≤ z j := hX₀_ge11.trans (hz0 ▸ hz_mono (Nat.zero_le j))
        have hzj_le : z j ≤ z (j + 1) := hz_mono (Nat.le_succ j)
        have hinv := sum_inv_prime_between_bounds hc₁ hc₂ hmert hzj_ge11 hzj_le
        have hdiv : Real.log (Real.log (z (j + 1)) / Real.log (z j)) = Δ := by
          rw [hlogz_div j (j + 1), Real.log_exp]; push_cast; ring
        rw [hdiv] at hinv
        have htail := sum_rpow_neg_three_halves_le (S := B j)
          (fun p hp ↦ (primesBetween_prime hp).two_le)
        have hvp_diff : ∀ p ∈ B j,
            |v_p p - 2 / (p : ℝ)| ≤ 650 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun p hp ↦
          (IsSteinhausRandomMult.single_prime_tilted_bounds hf (hSK_ge11 p (hBS j hj hp)).1
            (hSK_ge11 p (hBS j hj hp)).2 t).2.2.2.2.1
        have hsum_lo : 2 * (∑ p ∈ B j, 1 / (p : ℝ)) - 1300 ≤ ∑ p ∈ B j, v_p p := by
          calc 2 * (∑ p ∈ B j, 1 / (p : ℝ)) - 1300
              ≤ 2 * (∑ p ∈ B j, 1 / (p : ℝ)) -
                  650 * (∑ p ∈ B j, 1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by linarith
            _ = ∑ p ∈ B j, (2 / (p : ℝ) - 650 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring
            _ ≤ ∑ p ∈ B j, v_p p := Finset.sum_le_sum fun p hp ↦ by
                linarith [(abs_le.mp (hvp_diff p hp)).1]
        have hsum_hi : ∑ p ∈ B j, v_p p ≤ 2 * (∑ p ∈ B j, 1 / (p : ℝ)) + 1300 := by
          calc ∑ p ∈ B j, v_p p
              ≤ ∑ p ∈ B j, (2 / (p : ℝ) + 650 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
                Finset.sum_le_sum fun p hp ↦ by linarith [(abs_le.mp (hvp_diff p hp)).2]
            _ = 2 * (∑ p ∈ B j, 1 / (p : ℝ)) +
                  650 * (∑ p ∈ B j, 1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring
            _ ≤ 2 * (∑ p ∈ B j, 1 / (p : ℝ)) + 1300 := by linarith
        constructor <;> linarith [hinv.1, hinv.2]
      exact hballot_thm ν K hK_ge1 ξ hξ_ind hξ_meas
        (fun j hj ↦ (hblock j hj).2.2.1)
        (fun j hj ↦ (hblock j hj).1)
        (fun j hj ↦ by rw [(hblock j hj).2.1]; exact hvar_bounds j hj)
        (fun j hj ↦
          ⟨(hblock j hj).2.2.2.1.trans (Real.exp_le_exp.mpr (by linarith [(hvar_bounds j hj).2])),
          (hblock j hj).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith [(hvar_bounds j hj).2]))⟩))
  exact habs.trans (tail_scale_compare hC₁_pos hΔ hG_ge rfl hK_ge1 hq_lo hq_hi
    (mul_nonneg (sub_pos.mpr hab).le
      (steinhausMeanSqSet_pos fun p hp ↦ primesBetween_prime hp).le))

/-- **Rademacher tail-interval fractional-moment bound**: there exist constants `C > 0` and
`1 ≤ Δ` such that for any `IsRademacherRandomMult μ f` and any `X₀, y, a₀, b₀, q : ℝ` satisfying
`0 < X₀`, `Real.exp 2 ≤ Real.log X₀`, `1 ≤ y`, `a₀ < b₀`, `(b₀ - a₀) * Real.log X₀ ≤ 1`,
`∀ t ∈ Set.Icc a₀ b₀, t ≠ 0 ∧ |t|⁻¹ ≤ Real.log X₀ ∧ (1 + |t|) ^ (1 / 10 : ℝ) ≤ Real.log X₀`,
`Real.log (Real.log X₀) + Δ ≤ Real.log (Real.log y)`, and `2 / 3 ≤ q < 1`,
$$\int_\Omega \left(\int_{a_0}^{b_0} \lVert F_{(X_0, y]}(t)(\omega) \rVert^2 \,
  \mathrm{d}t\right)^q \, \mathrm{d}\mu(\omega)
  \le C \, \bigl((b_0 - a_0) \, C_f((X_0, y])\bigr)^q
  \bigl((1 - q) \sqrt{\log \log y - \log \log X_0}\bigr)^{-q},$$
where $F_{(X_0, y]}(t)$ is `rademacherProd f (primesBetween X₀ y) t` and $C_f((X_0, y])$ is
`rademacherMeanSqSet (primesBetween X₀ y)`. -/
theorem rademacher_tail_interval_moment :
    ∃ (C Δ : ℝ), 0 < C ∧ 1 ≤ Δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        IsRademacherRandomMult μ f →
        ∀ {X₀ y a₀ b₀ q : ℝ},
          0 < X₀ → Real.exp 2 ≤ Real.log X₀ → 1 ≤ y → a₀ < b₀ →
          (b₀ - a₀) * Real.log X₀ ≤ 1 →
          (∀ t ∈ Set.Icc a₀ b₀, t ≠ 0 ∧ |t|⁻¹ ≤ Real.log X₀ ∧
            (1 + |t|) ^ (1 / 10 : ℝ) ≤ Real.log X₀) →
          Real.log (Real.log X₀) + Δ ≤ Real.log (Real.log y) →
          2 / 3 ≤ q → q < 1 →
          ∫ ω, (∫ t in Set.Icc a₀ b₀, ‖rademacherProd f (primesBetween X₀ y) t ω‖ ^ 2) ^ q ∂μ ≤
            C * ((b₀ - a₀) * rademacherMeanSqSet (primesBetween X₀ y)) ^ q *
              (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X₀)))) ^ q := by
  obtain ⟨cS₁, cS₂, hcS₁, hcS12, hmertS⟩ :=
    PaperLib.AnalyticNumberTheory.prod_primesLE_one_sub_inv_inv_bounds
  have hcS₂ : 0 < cS₂ := hcS₁.trans_le hcS12
  obtain ⟨cR₁, cR₂, hcR₁, hcR12, hmertR⟩ :=
    PaperLib.AnalyticNumberTheory.prod_primesLE_one_add_inv_bounds
  have hcR₂ : 0 < cR₂ := hcR₁.trans_le hcR12
  obtain ⟨C_cos, hC_cos, hcos_exp⟩ :=
    PaperLib.AnalyticNumberTheory.exists_abs_sum_cos_log_div_prime_le (A := 10) (by norm_num)
  let B₀ : ℝ := 3 * C_cos
  have hB₀ : 0 < B₀ := by positivity
  have hRS : 1 ≤ cS₂ / cS₁ := (one_le_div hcS₁).mpr hcS12
  have hRR : 1 ≤ cR₂ / cR₁ := (one_le_div hcR₁).mpr hcR12
  let Δ : ℝ := max 1 (Real.log (cS₂ / cS₁) + 2 * B₀ + 700)
  have hΔ : 1 ≤ Δ := le_max_left 1 _
  have hΔ_ge : Real.log (cS₂ / cS₁) + 2 * B₀ + 700 ≤ Δ := le_max_right 1 _
  let v_max : ℝ := 4 * Δ
  have hvmax : 1 ≤ v_max := by linarith
  let E₀ : ℝ := Real.exp (2 * v_max)
  obtain ⟨C_bal, hCbal, hballot_thm⟩ :=
    logarithmic_barrier_ballot_bound (v_min := 1) (v_max := v_max) (E₀ := E₀)
      zero_lt_one hvmax (Real.exp_pos _)
  let D_drift : ℝ := 2 * Real.log (cS₂ / cS₁) + B₀ + 424
  have hD_nn : 0 ≤ D_drift := by
    have : 0 ≤ Real.log (cS₂ / cS₁) := Real.log_nonneg hRS
    linarith
  let C₁ : ℝ := C_bal * (Real.log (2 * (cR₂ / cR₁)) + D_drift + 1)
  have hC₁_pos : 0 < C₁ := mul_pos hCbal (by
    have : 0 ≤ Real.log (2 * (cR₂ / cR₁)) := Real.log_nonneg (by linarith)
    linarith)
  let C_pre : ℝ := (4 + 240 * (9000 : ℝ)) * max 1 C₁ * Real.sqrt (2 * Δ)
  refine ⟨C_pre, Δ, by positivity, hΔ, ?_⟩
  intro Ω _ μ f hf X₀ y a₀ b₀ q hX₀_pos hlogX₀ hy1 hab hlen ht_cond hgap hq_lo hq_hi
  have := hf.isProbabilityMeasure
  have hexp2_gt : (7 : ℝ) < Real.exp 2 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hlogX₀_gt7 : 7 < Real.log X₀ := hexp2_gt.trans_le hlogX₀
  have hX₀_ge11 : 11 ≤ X₀ := by
    have h1 : Real.exp 7 < X₀ := by
      rw [← Real.exp_log hX₀_pos]; exact Real.exp_lt_exp.mpr hlogX₀_gt7
    have h2 : (11 : ℝ) ≤ Real.exp 7 := by
      have h3 : Real.exp 7 = Real.exp 3 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
      have ha : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have hb : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      nlinarith
    linarith
  set G : ℝ := Real.log (Real.log y) - Real.log (Real.log X₀)
  have hG_ge : Δ ≤ G := by linarith
  have hlogy_pos : 0 < Real.log y := by
    have hnn : 0 ≤ Real.log y := Real.log_nonneg hy1
    rcases eq_or_lt_of_le hnn with heq | hpos
    · have : Real.log (Real.log X₀) ≥ 0 := Real.log_nonneg (by linarith)
      rw [← heq, Real.log_zero] at hgap; linarith
    · exact hpos
  let K : ℕ := ⌊G / Δ⌋₊
  have hK_ge1 : 1 ≤ K := (Nat.one_le_floor_iff _).mpr ((one_le_div (by linarith)).mpr hG_ge)
  have hKΔ_le : (K : ℝ) * Δ ≤ G := by
    have hfl : (K : ℝ) ≤ G / Δ := Nat.floor_le (div_nonneg (by linarith) (by linarith))
    exact (le_div_iff₀ (by linarith)).mp hfl
  have hzK_le : Real.exp (Real.exp (Real.log (Real.log X₀) + (K : ℝ) * Δ)) ≤ y := by
    have h1 : Real.log (Real.log X₀) + (K : ℝ) * Δ ≤ Real.log (Real.log y) := by linarith
    have h2 : Real.exp (Real.log (Real.log X₀) + (K : ℝ) * Δ) ≤ Real.log y := by
      rw [← Real.exp_log hlogy_pos]; exact Real.exp_le_exp.mpr h1
    rw [← Real.exp_log (by linarith : 0 < y)]
    exact Real.exp_le_exp.mpr h2
  set z : ℕ → ℝ := fun k ↦ Real.exp (Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ))
  have hz0 : z 0 = X₀ := by
    simp only [z, Nat.cast_zero, zero_mul, add_zero]
    rw [Real.exp_log (by linarith), Real.exp_log hX₀_pos]
  have hz_mono : ∀ {i j : ℕ}, i ≤ j → z i ≤ z j := fun {i j} hij ↦
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      nlinarith))
  have hlogz : ∀ k : ℕ, Real.log (z k) = Real.exp (Real.log (Real.log X₀) + (k : ℝ) * Δ) :=
    fun k ↦ Real.log_exp _
  have hlogz_div : ∀ j k : ℕ, Real.log (z k) / Real.log (z j) =
      Real.exp (((k : ℝ) - (j : ℝ)) * Δ) := fun j k ↦ by
    rw [hlogz k, hlogz j, ← Real.exp_sub]
    congr 1; ring
  have habs := abstract_tail_interval_moment (μ := μ) (f := f) hf.measurable hf.iIndepFun_prime
    (X₀ := X₀) (y := y) (a₀ := a₀) (b₀ := b₀) (Δ := Δ) (R_mert := cR₂ / cR₁) (D_drift := D_drift)
    (v_max := v_max) (C_bal := C_bal) (K := K) (q := q)
    (by linarith) (by linarith) hab hlen hΔ hRR hD_nn hvmax hCbal hK_ge1 hzK_le hq_lo hq_hi
    (fun S t ω ↦ rademacherProd f S t ω) (fun S a b ω ↦ rademacherSobolevMaj f S a b ω)
    rademacherMeanSqSet rademacherTiltWeight rademacherLogCoord
    (fun S ↦ ⟨fun g t ↦
        ∏ p : S, (1 + g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))),
      measurable_rademacherProd_coord S, fun t ω ↦ rademacherProd_eq_coord f S t ω⟩)
    (fun S hS ↦ norm_rademacherProd_sq_bound hf hS)
    (fun S₁ S₂ hd t ω ↦ rademacherProd_union f hd t ω)
    (fun S hS ↦ rademacherMeanSqSet_pos hS)
    (fun S₁ S₂ hd ↦ rademacherMeanSqSet_union hd)
    (fun S hS t ↦ IsRademacherRandomMult.integral_norm_rademacherProd_sq hf hS t)
    (fun k hk ↦ by
      have h1 := rademacher_meanSq_ratio_le hcR₁ hcR₂ hmertR (by linarith)
        (hz0 ▸ hz_mono (Nat.zero_le k))
      have hdiv : Real.log (z k) / Real.log X₀ = Real.exp ((k : ℝ) * Δ) := by
        rw [← hz0, hlogz_div 0 k]; simp
      simpa only [z, hdiv] using h1)
    (fun S a b ↦
      let ⟨φ, hm, he⟩ := exists_measurable_coord_rademacherSobolevMaj S a b
      ⟨φ, hm, fun ω ↦ he f ω⟩)
    (fun S a b hab' ω ↦ rademacherSobolevMaj_nonneg f S hab' ω)
    (fun S hS a b t hab' ht ω ↦ norm_rademacherProd_sq_le_sobolevMaj f hS hab' ht ω)
    (fun k hk a b hab' hlen_k ↦ by
      have hzk_ge2 : 2 ≤ z k := by
        have := hz0 ▸ hz_mono (Nat.zero_le k); linarith
      refine IsRademacherRandomMult.integral_rademacherSobolevMaj_le hf
        (fun p hp ↦ primesBetween_prime hp) (primesBetween_subset_primesLE X₀ (z k))
        hzk_ge2 hab' ?_
      rw [hlogz k]; exact hlen_k)
    (fun t p ↦ measurable_const.mul
      ((measurable_const.add (measurable_id.mul measurable_const)).norm.pow_const 2))
    (fun t p ↦ measurable_const.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_id.mul measurable_const)).norm))
    (fun S hS t ω ↦ by
      rw [rademacherProd_def, norm_prod, ← Finset.prod_pow, rademacherMeanSqSet_def,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp only [rademacherTiltWeight_def]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).1.pos
      have h1p : 1 + 1 / (p : ℝ) ≠ 0 := by positivity
      field_simp [h1p])
    (fun S hS t ω ↦ by
      have hfac_pos : ∀ p ∈ S,
          0 < ‖1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2 :=
        fun p hp ↦ by
          have hp_p := (hS p hp).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
          have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
          have hnorm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
              (Real.sqrt (p : ℝ))⁻¹ := by
            rw [norm_mul, hf.norm_prime hp_p ω, one_mul, norm_prime_cpow_half p hp_p t]
          have hne : 1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) ≠ 0 := by
            intro h0
            have h1 := norm_sub_norm_le (1 : ℂ)
              (-(f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))))
            rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg, hnorm] at h1
            linarith [inv_lt_one_of_one_lt₀ hsp]
          exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      rw [rademacherProd_def, norm_prod, ← Finset.prod_pow,
        Real.log_prod (fun p hp ↦ (hfac_pos p hp).ne')]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Real.log_pow]
      simp only [rademacherLogCoord_def, Nat.cast_ofNat])
    (fun S hS t ω ↦ by
      rw [rademacherProd_def, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp_p := (hS p hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
      have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
      have hnorm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
          (Real.sqrt (p : ℝ))⁻¹ := by
        rw [norm_mul, hf.norm_prime hp_p ω, one_mul, norm_prime_cpow_half p hp_p t]
      have hne : 1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) ≠ 0 := by
        intro h0
        have h1 := norm_sub_norm_le (1 : ℂ)
          (-(f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))))
        rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg, hnorm] at h1
        linarith [inv_lt_one_of_one_lt₀ hsp]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne))
    hX₀_ge11
    (fun t ht ↦ by
      dsimp only
      obtain ⟨ht_ne, ht_inv, ht_pow⟩ := ht_cond t ht
      set S_K := primesBetween X₀ (z K)
      set B : ℕ → Finset ℕ := fun j ↦ primesBetween (z j) (z (j + 1))
      set m_p : ℕ → ℝ := fun p ↦
        ∫ ω, rademacherTiltWeight t p (f p ω) * rademacherLogCoord t p (f p ω) ∂μ
      set v_p : ℕ → ℝ := fun p ↦
        ∫ ω, rademacherTiltWeight t p (f p ω) * (rademacherLogCoord t p (f p ω) - m_p p) ^ 2 ∂μ
      set ξ : ℕ → Ω → ℝ := fun j ω ↦ ∑ p ∈ B j, (rademacherLogCoord t p (f p ω) - m_p p)
      set ν := primeTiltMeasure μ f S_K (rademacherTiltWeight t)
      have hSK_ge11 : ∀ p ∈ S_K, p.Prime ∧ 11 ≤ p := fun p hp ↦ by
        have hm := (mem_primesBetween hX₀_pos.le).mp hp
        refine ⟨hm.1, ?_⟩
        exact_mod_cast (by linarith [hm.2.1] : (11 : ℝ) ≤ (p : ℝ))
      have hw_meas : ∀ p ∈ S_K, Measurable (rademacherTiltWeight t p) := fun p _ ↦
        measurable_const.mul
          ((measurable_const.add (measurable_id.mul measurable_const)).norm.pow_const 2)
      have hw_nn : ∀ p ∈ S_K, ∀ ω, 0 ≤ rademacherTiltWeight t p (f p ω) := fun p hp ω ↦
        ((IsRademacherRandomMult.single_prime_tilted_bounds hf
          (hSK_ge11 p hp).1 (hSK_ge11 p hp).2 t).1 ω).1
      have hw_bd : ∀ p ∈ S_K, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, rademacherTiltWeight t p (f p ω) ≤ M :=
        fun p hp ↦ ⟨3, by norm_num, fun ω ↦
          ((IsRademacherRandomMult.single_prime_tilted_bounds hf
            (hSK_ge11 p hp).1 (hSK_ge11 p hp).2 t).1 ω).2⟩
      have hw_one : ∀ p ∈ S_K, ∫ ω, rademacherTiltWeight t p (f p ω) ∂μ = 1 := fun p hp ↦
        (IsRademacherRandomMult.single_prime_tilted_bounds hf
          (hSK_ge11 p hp).1 (hSK_ge11 p hp).2 t).2.1
      have hSK_prime : ∀ p ∈ S_K, p.Prime := fun p hp ↦ (hSK_ge11 p hp).1
      have : IsProbabilityMeasure ν :=
        isProbabilityMeasure_primeTiltMeasure hf.measurable hf.iIndepFun_prime hSK_prime
          hw_meas hw_nn hw_bd hw_one
      have hcos_k : ∀ k : ℕ,
          |∑ p ∈ primesBetween X₀ (z k), Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)| ≤ B₀ :=
        fun k ↦ by
          have hlogX₀_pos : 0 < Real.log X₀ := by linarith
          have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
          have h2t_ne : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht_ne
          have hX₀_ge2 : 2 ≤ X₀ := by linarith
          have hzk_ge : X₀ ≤ z k := hz0 ▸ hz_mono (Nat.zero_le k)
          have hbound := hcos_exp (2 * t) X₀ (z k) h2t_ne hX₀_ge2 hzk_ge
          have h1 : 1 ≤ |t| * Real.log X₀ := by
            have h := mul_le_mul_of_nonneg_left ht_inv ht_pos.le
            rwa [mul_inv_cancel₀ ht_pos.ne'] at h
          have hterm1 : 1 / (|2 * t| * Real.log X₀) ≤ 1 := by
            have hden : 1 ≤ |2 * t| * Real.log X₀ := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            exact div_le_one_of_le₀ hden (by linarith)
          have hpow_le : 1 + |t| ≤ (Real.log X₀) ^ (10 : ℝ) := by
            have hr := Real.rpow_le_rpow (by positivity) ht_pow (by norm_num : (0 : ℝ) ≤ 10)
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num),
              Real.rpow_one] at hr
            exact hr
          have hterm2 : (1 + |2 * t|) / (Real.log X₀) ^ (10 : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogX₀_pos 10)]
            have habs2t : 1 + |2 * t| ≤ 2 * (1 + |t|) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            linarith
          rw [primesBetween_def]
          calc |∑ p ∈ Nat.primesLE ⌊z k⌋₊ \ Nat.primesLE ⌊X₀⌋₊,
                  Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)|
              ≤ C_cos * (1 / (|2 * t| * Real.log X₀) +
                  (1 + |2 * t|) / (Real.log X₀) ^ (10 : ℝ)) := hbound
            _ ≤ C_cos * (1 + 2) :=
                mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_cos.le
            _ = B₀ := by simp only [B₀]; ring
      have hcos_block : ∀ j : ℕ,
          |∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)| ≤ 2 * B₀ := fun j ↦ by
        have hunion := primesBetween_union (hz0 ▸ hz_mono (Nat.zero_le j)) (hz_mono (Nat.le_succ j))
        have hdisj := disjoint_primesBetween X₀ (z j) (z (j + 1))
        have hsum_eq : ∑ p ∈ primesBetween X₀ (z (j + 1)),
              Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ) =
            (∑ p ∈ primesBetween X₀ (z j), Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) +
              (∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) := by
          rw [← Finset.sum_union hdisj, hunion]
        have hsub : ∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ) =
            (∑ p ∈ primesBetween X₀ (z (j + 1)), Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) -
              (∑ p ∈ primesBetween X₀ (z j), Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) := by
          linarith
        rw [hsub]
        exact (abs_sub _ _).trans (by linarith [hcos_k (j + 1), hcos_k j])
      have hdrift : ∀ k ∈ Finset.Icc 1 K,
          2 * (k : ℝ) * Δ - D_drift ≤ ∑ p ∈ primesBetween X₀ (z k), m_p p := fun k hk ↦ by
        have hzk_ge : X₀ ≤ z k := hz0 ▸ hz_mono (Nat.zero_le k)
        have hinv := (sum_inv_prime_between_bounds hcS₁ hcS₂ hmertS hX₀_ge11 hzk_ge).1
        have hdiv : Real.log (Real.log (z k) / Real.log X₀) = (k : ℝ) * Δ := by
          rw [← hz0, hlogz_div 0 k, Real.log_exp]; simp
        rw [hdiv] at hinv
        have hmp_lo : ∀ p ∈ primesBetween X₀ (z k),
            2 / (p : ℝ) + Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ) -
              210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ m_p p := fun p hp ↦ by
          have hm := (mem_primesBetween hX₀_pos.le).mp hp
          have hp11 : 11 ≤ p := by exact_mod_cast (by linarith [hm.2.1] : (11 : ℝ) ≤ (p : ℝ))
          have hb := (IsRademacherRandomMult.single_prime_tilted_bounds hf hm.1 hp11 t).2.2.2.1
          have hadd : (2 + Real.cos (2 * t * Real.log (p : ℝ))) / (p : ℝ) =
              2 / (p : ℝ) + Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ) := add_div _ _ _
          linarith [(abs_le.mp hb).1]
        have htail := sum_rpow_neg_three_halves_le (S := primesBetween X₀ (z k))
          (fun p hp ↦ (primesBetween_prime hp).two_le)
        have hcos := (abs_le.mp (hcos_k k)).1
        calc 2 * (k : ℝ) * Δ - D_drift
            = 2 * ((k : ℝ) * Δ - Real.log (cS₂ / cS₁) - 2) - B₀ - 210 * 2 := by
              simp only [D_drift]; ring
          _ ≤ 2 * (∑ p ∈ primesBetween X₀ (z k), 1 / (p : ℝ)) +
                (∑ p ∈ primesBetween X₀ (z k), Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) -
                210 * (∑ p ∈ primesBetween X₀ (z k), 1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
              linarith
          _ = ∑ p ∈ primesBetween X₀ (z k),
                (2 / (p : ℝ) + Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ) -
                  210 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
              · refine Finset.sum_congr rfl fun p _ ↦ by ring
          _ ≤ ∑ p ∈ primesBetween X₀ (z k), m_p p := Finset.sum_le_sum hmp_lo
      refine ⟨hw_nn, hw_bd, hw_one, hdrift, ?_⟩
      have hBS : ∀ j < K, B j ⊆ S_K := fun j hj p hp ↦ by
        have hm := (mem_primesBetween (Real.exp_pos _).le).mp hp
        have h1 : X₀ ≤ z j := hz0 ▸ hz_mono (Nat.zero_le j)
        have h2 : z (j + 1) ≤ z K := hz_mono hj
        exact (mem_primesBetween hX₀_pos.le).mpr ⟨hm.1, h1.trans_lt hm.2.1, hm.2.2.trans h2⟩
      have hBdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (B i) (B j) := fun i _ j _ hij ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [Finset.disjoint_left]; intro p hpi hpj
          have hmi := (mem_primesBetween (Real.exp_pos _).le).mp hpi
          have hmj := (mem_primesBetween (Real.exp_pos _).le).mp hpj
          linarith [hz_mono hlt]
        · rw [Finset.disjoint_left]; intro p hpi hpj
          have hmi := (mem_primesBetween (Real.exp_pos _).le).mp hpi
          have hmj := (mem_primesBetween (Real.exp_pos _).le).mp hpj
          linarith [hz_mono hgt]
      let Y : ℕ → ℂ → ℝ := fun p w ↦ rademacherLogCoord t p w - m_p p
      have hY_meas : ∀ p, Measurable (Y p) := fun p ↦
        (measurable_const.mul
          (Real.measurable_log.comp
            (measurable_const.add (measurable_id.mul measurable_const)).norm)).sub measurable_const
      have hν_ind := iIndepFun_primeTiltMeasure hf.measurable hf.iIndepFun_prime hSK_prime
        hw_meas hw_nn hw_bd hw_one
      have hξ_ind : iIndepFun (fun j : Fin K ↦ ξ j.val) ν :=
        iIndepFun_disjoint_blocks hf.measurable hν_ind B hBS hBdisj Y fun _ _ p _ ↦ hY_meas p
      have hξ_meas : ∀ j < K, Measurable (ξ j) := fun j _ ↦
        Finset.measurable_sum _ fun p _ ↦ (hY_meas p).comp (hf.measurable p)
      have hblock : ∀ j < K,
          (∫ ω, ξ j ω ∂ν = 0) ∧
          (∫ ω, (ξ j ω) ^ 2 ∂ν = ∑ p ∈ B j, v_p p) ∧
          (Integrable (fun ω ↦ Real.exp (ξ j ω)) ν ∧ Integrable (fun ω ↦ Real.exp (-ξ j ω)) ν) ∧
          (∫ ω, Real.exp (ξ j ω) ∂ν ≤ Real.exp (2 * ∑ p ∈ B j, v_p p)) ∧
          (∫ ω, Real.exp (-ξ j ω) ∂ν ≤ Real.exp (2 * ∑ p ∈ B j, v_p p)) := fun j hj ↦ by
        refine block_tilted_moments hf.measurable hf.iIndepFun_prime (hBS j hj) hSK_prime
          hw_meas hw_nn hw_bd hw_one (fun p _ ↦ hY_meas p)
          (fun p hp ↦ by
            have hb := IsRademacherRandomMult.single_prime_tilted_bounds hf
              (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t
            refine ⟨3 / Real.sqrt (p : ℝ) + |m_p p|, by positivity, fun ω ↦ ?_⟩
            exact (abs_sub _ _).trans (add_le_add (hb.2.2.1 ω) le_rfl))
          (fun p hp ↦ by
            have hb := IsRademacherRandomMult.single_prime_tilted_bounds hf
              (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t
            have hwX_int : Integrable (fun ω ↦ rademacherTiltWeight t p (f p ω) *
                rademacherLogCoord t p (f p ω)) μ :=
              Integrable.of_bound
                (((hw_meas p (hBS j hj hp)).comp (hf.measurable p)).mul
                  ((measurable_const.mul (Real.measurable_log.comp
                    (measurable_const.add (measurable_id.mul measurable_const)).norm)).comp
                    (hf.measurable p))).aestronglyMeasurable
                (3 * (3 / Real.sqrt (p : ℝ))) (Eventually.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb.1 ω).1]
                  exact mul_le_mul (hb.1 ω).2 (hb.2.2.1 ω) (abs_nonneg _) (by norm_num))
            have hwm_int : Integrable (fun ω ↦ rademacherTiltWeight t p (f p ω) * m_p p) μ :=
              (Integrable.of_bound
                ((hw_meas p (hBS j hj hp)).comp (hf.measurable p)).aestronglyMeasurable
                3 (Eventually.of_forall fun ω ↦ by
                  dsimp only [Function.comp_apply]
                  rw [Real.norm_eq_abs, abs_of_nonneg (hb.1 ω).1]; exact (hb.1 ω).2)).mul_const _
            have hsub_eq : (fun ω ↦ rademacherTiltWeight t p (f p ω) * Y p (f p ω)) =
                fun ω ↦ rademacherTiltWeight t p (f p ω) * rademacherLogCoord t p (f p ω) -
                  rademacherTiltWeight t p (f p ω) * m_p p := funext fun ω ↦ by simp only [Y]; ring
            rw [hsub_eq, integral_sub hwX_int hwm_int, integral_mul_const, hb.2.1, one_mul,
              sub_self])
          (fun _ _ ↦ rfl)
          (fun p hp ↦ (IsRademacherRandomMult.single_prime_tilted_bounds hf
            (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t).2.2.2.2.2.1)
          (fun p hp ↦ (IsRademacherRandomMult.single_prime_tilted_bounds hf
            (hSK_ge11 p (hBS j hj hp)).1 (hSK_ge11 p (hBS j hj hp)).2 t).2.2.2.2.2.2)
      have hvar_bounds : ∀ j < K, 1 ≤ ∑ p ∈ B j, v_p p ∧ ∑ p ∈ B j, v_p p ≤ v_max := fun j hj ↦ by
        have hzj_ge11 : 11 ≤ z j := hX₀_ge11.trans (hz0 ▸ hz_mono (Nat.zero_le j))
        have hzj_le : z j ≤ z (j + 1) := hz_mono (Nat.le_succ j)
        have hinv := sum_inv_prime_between_bounds hcS₁ hcS₂ hmertS hzj_ge11 hzj_le
        have hdiv : Real.log (Real.log (z (j + 1)) / Real.log (z j)) = Δ := by
          rw [hlogz_div j (j + 1), Real.log_exp]; push_cast; ring
        rw [hdiv] at hinv
        have htail := sum_rpow_neg_three_halves_le (S := B j)
          (fun p hp ↦ (primesBetween_prime hp).two_le)
        have hcb := abs_le.mp (hcos_block j)
        have hvp_diff : ∀ p ∈ B j,
            |v_p p - (2 + 2 * Real.cos (2 * t * Real.log (p : ℝ))) / (p : ℝ)| ≤
              650 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun p hp ↦
          (IsRademacherRandomMult.single_prime_tilted_bounds hf (hSK_ge11 p (hBS j hj hp)).1
            (hSK_ge11 p (hBS j hj hp)).2 t).2.2.2.2.1
        have hsum_lo : 2 * (∑ p ∈ B j, 1 / (p : ℝ)) +
            2 * (∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) - 1300 ≤
              ∑ p ∈ B j, v_p p := by
          calc 2 * (∑ p ∈ B j, 1 / (p : ℝ)) +
                2 * (∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) - 1300
              ≤ 2 * (∑ p ∈ B j, 1 / (p : ℝ)) +
                  2 * (∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) -
                  650 * (∑ p ∈ B j, 1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by linarith
            _ = ∑ p ∈ B j, ((2 + 2 * Real.cos (2 * t * Real.log (p : ℝ))) / (p : ℝ) -
                  650 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                congr 1
                · refine Finset.sum_congr rfl fun p _ ↦ by ring
                · refine Finset.sum_congr rfl fun p _ ↦ by ring
            _ ≤ ∑ p ∈ B j, v_p p := Finset.sum_le_sum fun p hp ↦ by
                linarith [(abs_le.mp (hvp_diff p hp)).1]
        have hsum_hi : ∑ p ∈ B j, v_p p ≤
            2 * (∑ p ∈ B j, 1 / (p : ℝ)) +
              2 * (∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) + 1300 := by
          calc ∑ p ∈ B j, v_p p
              ≤ ∑ p ∈ B j, ((2 + 2 * Real.cos (2 * t * Real.log (p : ℝ))) / (p : ℝ) +
                  650 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
                Finset.sum_le_sum fun p hp ↦ by linarith [(abs_le.mp (hvp_diff p hp)).2]
            _ = 2 * (∑ p ∈ B j, 1 / (p : ℝ)) +
                  2 * (∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) +
                  650 * (∑ p ∈ B j, 1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                  ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ ↦ by ring
            _ ≤ 2 * (∑ p ∈ B j, 1 / (p : ℝ)) +
                  2 * (∑ p ∈ B j, Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ)) + 1300 := by
                linarith
        constructor <;> linarith [hinv.1, hinv.2, hcb.1, hcb.2]
      exact hballot_thm ν K hK_ge1 ξ hξ_ind hξ_meas
        (fun j hj ↦ (hblock j hj).2.2.1)
        (fun j hj ↦ (hblock j hj).1)
        (fun j hj ↦ by rw [(hblock j hj).2.1]; exact hvar_bounds j hj)
        (fun j hj ↦
          ⟨(hblock j hj).2.2.2.1.trans (Real.exp_le_exp.mpr (by linarith [(hvar_bounds j hj).2])),
          (hblock j hj).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith [(hvar_bounds j hj).2]))⟩))
  exact habs.trans (tail_scale_compare hC₁_pos hΔ hG_ge rfl hK_ge1 hq_lo hq_hi
    (mul_nonneg (sub_pos.mpr hab).le
      (rademacherMeanSqSet_pos fun p hp ↦ primesBetween_prime hp).le))

end PaperLib.RandomMultiplicative
