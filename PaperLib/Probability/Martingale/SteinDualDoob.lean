module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stein's Dual Doob Inequality

This module establishes Stein's dual Doob inequality for nonnegative discrete-time adapted or
general random variables on a finite measure space for all real exponents $p \ge 1$:
for any filtration $\mathcal{F}$ and a.e.-nonnegative random variables $X_0, \dots, X_{N-1}$
whose sum has integrable $p$-th power,
\[
  \int_\Omega \Bigl(\sum_{k < N} \mathbb{E}_\mu[X_k \mid \mathcal{F}_k]\Bigr)^p \, d\mu
  \le p^p \int_\Omega \Bigl(\sum_{k < N} X_k\Bigr)^p \, d\mu.
\]
The proof follows the elementary telescoping convex-power bound
$b^p - a^p \le p b^{p-1} (b - a)$ ($0 \le a \le b$, $p \ge 1$), the pull-out property of
conditional expectation for the $\mathcal{F}_k$-measurable partial sums, and H\"older's
inequality.

## Main declarations

* `MeasureTheory.integral_sum_condExp_rpow_le`: Stein's dual Doob inequality for finite sums of
  conditional expectations of nonnegative random variables at exponent $p \ge 1$.

## References

* Antoine Jacquier, *Strong rate for one-dimensional driftless continuous strict local
  martingales*, arXiv:2610.39896 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma rpow_sub_rpow_le_mul {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ p - a ^ p ≤ p * b ^ (p - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (by linarith), sub_zero, sub_zero, mul_assoc,
      ← Real.rpow_add_one hlt.ne', sub_add_cancel]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hlt.le p) hp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun x ↦ p * x ^ (p - 1)) hlt
      (fun x hx ↦ (Real.continuousAt_rpow_const x p
        (Or.inl (ha_pos.trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hx.1).ne'))
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hba.ne'] at hslope
    rw [show b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) by linarith]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha_pos.trans hc.1).le hc.2.le (sub_nonneg.mpr hp)) (by linarith)) hba.le

/-- **Stein's dual Doob inequality**: for any finite measure space, filtration $\mathcal{F}$,
exponent $p \ge 1$, and a.e.-nonnegative random variables $X_0, \dots, X_{N-1}$ whose sum has
integrable $p$-th power,
$\int (\sum_{k < N} \mathbb{E}_\mu[X_k \mid \mathcal{F}_k])^p \, d\mu \le
p^p \int (\sum_{k < N} X_k)^p \, d\mu$. -/
theorem integral_sum_condExp_rpow_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (N : ℕ)
    (hX_meas : ∀ k < N, AEStronglyMeasurable (X k) μ) (hX_nn : ∀ k < N, 0 ≤ᵐ[μ] X k)
    (hsum_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range N, X k ω) ^ p) μ) :
    ∫ ω, (∑ k ∈ Finset.range N, μ[X k | ℱ k] ω) ^ p ∂μ ≤
      p ^ p * ∫ ω, (∑ k ∈ Finset.range N, X k ω) ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hall_nn : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N, 0 ≤ X k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hX_nn k (Finset.mem_range.mp hk)
  have hS_nn : 0 ≤ᵐ[μ] fun ω ↦ ∑ k ∈ Finset.range N, X k ω :=
    hall_nn.mono fun _ hω ↦ Finset.sum_nonneg hω
  have hS_Lp : MemLp (fun ω ↦ ∑ k ∈ Finset.range N, X k ω) (ENNReal.ofReal p) μ :=
    (integrable_norm_rpow_iff (by
        rw [show (fun ω ↦ ∑ k ∈ Finset.range N, X k ω) = ∑ k ∈ Finset.range N, X k by ext; simp]
        exact Finset.aestronglyMeasurable_sum _ fun k hk ↦ hX_meas k (Finset.mem_range.mp hk))
      hq0 ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hsum_int.congr (hS_nn.mono fun ω hω ↦ by dsimp only; rw [Real.norm_of_nonneg hω]))
  have hX_Lp : ∀ k < N, MemLp (X k) (ENNReal.ofReal p) μ := fun k hk ↦
    hS_Lp.mono' (hX_meas k hk) (hall_nn.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (hω k (Finset.mem_range.mpr hk))]
      exact Finset.single_le_sum hω (Finset.mem_range.mpr hk))
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [Real.rpow_one, one_mul]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp,
      integral_finsetSum _ fun k hk ↦ (hX_Lp k (Finset.mem_range.mp hk)).integrable hp_enn]
    exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ integral_condExp (ℱ.le k))
  let Y : ℕ → Ω → ℝ := fun k ω ↦ max (μ[X k | ℱ k] ω) 0
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω
  have hY_ae : ∀ k < N, Y k =ᵐ[μ] μ[X k | ℱ k] := fun k hk ↦
    (condExp_nonneg (m := ℱ k) (hX_nn k hk)).mono fun _ hω ↦ max_eq_left hω
  have hY_Lp : ∀ k < N, MemLp (Y k) (ENNReal.ofReal p) μ := fun k hk ↦
    ((hX_Lp k hk).condExp hp_enn).ae_eq (hY_ae k hk).symm
  have hZ_nn : ∀ n ω, 0 ≤ Z n ω := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hZ_mono : ∀ {m n}, m ≤ n → ∀ ω, Z m ω ≤ Z n ω := fun hmn _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ le_max_right _ _
  have hZ_sm : ∀ k, StronglyMeasurable[ℱ k] (Z (k + 1)) := fun k ↦ by
    rw [show Z (k + 1) = ∑ j ∈ Finset.range (k + 1), Y j by ext ω; simp [Z]]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    have hYj : StronglyMeasurable[ℱ j] (Y j) := by
      let _ : MeasurableSpace Ω := ℱ j
      exact stronglyMeasurable_condExp.sup stronglyMeasurable_const
    exact hYj.mono (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hZ_Lp : ∀ n ≤ N, MemLp (Z n) (ENNReal.ofReal p) μ := fun n hn ↦
    memLp_finsetSum (Finset.range n) fun k hk ↦ hY_Lp k ((Finset.mem_range.mp hk).trans_le hn)
  rw [integral_congr_ae (((ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
      hY_ae k (Finset.mem_range.mp hk)).mono fun _ hω ↦
      congrArg (· ^ p) (Finset.sum_congr rfl fun k hk ↦ (hω k hk).symm))]
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have _ : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
      hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  have hZrpow_Lp : ∀ n ≤ N,
      MemLp (fun ω ↦ Z n ω ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ := fun n hn ↦ by
    have hdiv := (hZ_Lp n hn).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (Or.inl hq0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (sub_pos.mpr hp1).le,
      ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hp1)] at hdiv
    exact hdiv.ae_eq (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hZ_nn n ω)])
  have hZ_rpow_int : Integrable (fun ω ↦ Z N ω ^ p) μ := by
    have h1 := (integrable_norm_rpow_iff (hZ_Lp N le_rfl).aestronglyMeasurable hq0
      ENNReal.ofReal_ne_top).mpr (hZ_Lp N le_rfl)
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hZ_nn N ω)])
  have hZY_int : ∀ k < N, Integrable (fun ω ↦ Z (k + 1) ω ^ (p - 1) * Y k ω) μ := fun k hk ↦
    (hZrpow_Lp (k + 1) hk).integrable_mul (hY_Lp k hk)
  have hZNX_int : ∀ k < N, Integrable (fun ω ↦ Z N ω ^ (p - 1) * X k ω) μ := fun k hk ↦
    (hZrpow_Lp N le_rfl).integrable_mul (hX_Lp k hk)
  have hstep : ∀ k < N,
      ∫ ω, Z (k + 1) ω ^ (p - 1) * Y k ω ∂μ ≤ ∫ ω, Z N ω ^ (p - 1) * X k ω ∂μ := fun k hk ↦ by
    have hZX := (hZrpow_Lp (k + 1) hk).integrable_mul (hX_Lp k hk)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (((hZ_sm k).measurable.pow_const (p - 1)).stronglyMeasurable) hZX
      ((hX_Lp k hk).integrable hp_enn)
    rw [(integral_congr_ae (by
        filter_upwards [hpull, hY_ae k hk] with ω hpω hyω
        exact (congrArg (Z (k + 1) ω ^ (p - 1) * ·) hyω).trans hpω.symm)).trans
        (integral_condExp (ℱ.le k))]
    exact integral_mono_ae hZX (hZNX_int k hk) ((hX_nn k hk).mono fun ω hXω ↦
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hZ_nn (k + 1) ω) (hZ_mono hk ω) (sub_nonneg.mpr hp)) hXω)
  have hmain : ∫ ω, Z N ω ^ p ∂μ ≤
      p * ∫ ω, Z N ω ^ (p - 1) * (∑ k ∈ Finset.range N, X k ω) ∂μ := by
    have hmono := integral_mono hZ_rpow_int
      ((integrable_finsetSum _ fun k hk ↦ hZY_int k (Finset.mem_range.mp hk)).const_mul p)
      fun ω ↦ by
        rw [show Z N ω ^ p = ∑ k ∈ Finset.range N, (Z (k + 1) ω ^ p - Z k ω ^ p) by
              rw [Finset.sum_range_sub (fun n ↦ Z n ω ^ p) N]; simp [Z, Real.zero_rpow hp0.ne'],
            Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hbd := rpow_sub_rpow_le_mul hp (hZ_nn k ω) (hZ_mono (Nat.le_succ k) ω)
        rw [show Z (k + 1) ω - Z k ω = Y k ω by simp [Z, Finset.sum_range_succ]] at hbd; linarith
    rw [integral_const_mul, integral_finsetSum _ fun k hk ↦ hZY_int k (Finset.mem_range.mp hk)]
      at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)) hp0.le).trans (le_of_eq ?_))
    rw [← integral_finsetSum _ fun k hk ↦ hZNX_int k (Finset.mem_range.mp hk)]
    congr 2 with ω; rw [Finset.mul_sum]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (.of_forall fun ω ↦ Real.rpow_nonneg (hZ_nn N ω) _) hS_nn (hZrpow_Lp N le_rfl) hS_Lp
  rw [show ∫ ω, (Z N ω ^ (p - 1)) ^ (p / (p - 1)) ∂μ = ∫ ω, Z N ω ^ p ∂μ from
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [← Real.rpow_mul (hZ_nn N ω), mul_div_cancel₀ _ (sub_pos.mpr hp1).ne'])]
    at hholder
  set IZ := ∫ ω, Z N ω ^ p ∂μ; set IS := ∫ ω, (∑ k ∈ Finset.range N, X k ω) ^ p ∂μ
  have hIZ_nn : 0 ≤ IZ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn N ω) p
  have hIS_nn : 0 ≤ IS := integral_nonneg_of_ae (hS_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)
  rcases eq_or_lt_of_le hIZ_nn with hIZ0 | hIZ_pos
  · rw [← hIZ0]; exact mul_nonneg (Real.rpow_nonneg hp0.le p) hIS_nn
  have hcomb : IZ ≤ p * (IZ ^ (1 - 1 / p) * IS ^ (1 / p)) := by
    rw [show 1 - 1 / p = 1 / (p / (p - 1)) by field_simp [hp0.ne']]
    exact hmain.trans (mul_le_mul_of_nonneg_left hholder hp0.le)
  have hsplit : IZ = IZ ^ (1 - 1 / p) * IZ ^ (1 / p) := by
    rw [← Real.rpow_add hIZ_pos]; ring_nf; exact (Real.rpow_one IZ).symm
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hIZ_nn _)
    (by nlinarith [hsplit, Real.rpow_pos_of_pos hIZ_pos (1 - 1 / p)] :
      IZ ^ (1 / p) ≤ p * IS ^ (1 / p)) hp0.le
  rwa [← Real.rpow_mul hIZ_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow hp0.le (Real.rpow_nonneg hIS_nn _), ← Real.rpow_mul hIS_nn,
    one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow

end MeasureTheory
