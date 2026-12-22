/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.OneSidedHolder.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gradient Descent Convergence under One-Sided Hölder Gradient Bounds

Convergence and total-variation estimates for discrete gradient descent trajectories
`x (n + 1) = x n - γ n • gradient f (x n)` on a real inner product space `E` under a one-sided
`(α, c)`-Hölder gradient bound on a convex domain `C`:

- **One-step descent identities and inequalities**:
  `Optimization.IsGradientDescentSeq.step_identity` and
  `Optimization.HasOneSidedHolderGrad.descent_step_le`.
- **Convergence for bounded-below trajectories**: `Optimization.HasOneSidedHolderGrad.converges`
  and `Optimization.HasOneSidedHolderGrad.converges_of_limsup_eq_zero`.
- **Summability of the Hölder remainder and total-variation bound**:
  `Optimization.HasOneSidedHolderGrad.summable_holder_remainder` and
  `Optimization.HasOneSidedHolderGrad.tsum_abs_diff_le`.
- **Stronger convergence on bounded domains**:
  `Optimization.HasOneSidedHolderGrad.bounded_tendsto_zero` and
  `Optimization.HasOneSidedHolderGrad.bounded_converges`.
- **Non-degenerate witness**: `Optimization.exists_hasOneSidedHolderGrad_descent_witness`.

## References

* Arzu Ahmadova, *Convergence results for gradient flow and gradient descent systems in the
  artificial neural network training*, arXiv:2306.13086 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Optimization

section OneStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma step_identity_aux {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E} {n : ℕ}
    (hf : ContDiff ℝ 1 f) (hx_step : x (n + 1) = x n - γ n • gradient f (x n)) :
    f (x (n + 1)) - f (x n) = -γ n * ‖gradient f (x n)‖ ^ 2 +
      ∫ t in (0 : ℝ)..1,
        (fderiv ℝ f (x n + t • (x (n + 1) - x n)) - fderiv ℝ f (x n)) (x (n + 1) - x n) := by
  let h : E := x (n + 1) - x n
  have hf_diff : ∀ y : E, DifferentiableAt ℝ f y :=
    fun y ↦ (hf.differentiable one_ne_zero).differentiableAt
  have hf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (x n + s • h))
      (fderiv ℝ f (x n + t • h) h) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x n + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add (x n)
    exact (hf_diff (x n + t • h)).hasFDerivAt.comp_hasDerivAt t hline
  have hcont_seg : Continuous (fun t : ℝ ↦ fderiv ℝ f (x n + t • h) h) :=
    (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp (hf_cont.comp (by fun_prop))
  have hint_seg : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (x n + t • h) h) volume 0 1 :=
    hcont_seg.intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ f (x n + t • h) h = f (x (n + 1)) - f (x n) := by
    simpa [h] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_seg
  have hcont_diff : Continuous (fun t : ℝ ↦ (fderiv ℝ f (x n + t • h) - fderiv ℝ f (x n)) h) :=
    (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp
      ((hf_cont.comp (by fun_prop)).sub continuous_const)
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ fderiv ℝ f (x n) h) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ (fderiv ℝ f (x n + t • h) - fderiv ℝ f (x n)) h) volume 0 1 :=
    hcont_diff.intervalIntegrable 0 1
  have hsplit : (fun t : ℝ ↦ fderiv ℝ f (x n + t • h) h) =
      (fun t : ℝ ↦ fderiv ℝ f (x n) h + (fderiv ℝ f (x n + t • h) - fderiv ℝ f (x n)) h) := by
    ext t; simp
  have hlin : fderiv ℝ f (x n) h = -γ n * ‖gradient f (x n)‖ ^ 2 := by
    have hh_eq : h = (-γ n) • gradient f (x n) := by
      rw [show h = x (n + 1) - x n from rfl, hx_step]
      simp [sub_eq_add_neg, neg_smul]
    rw [hh_eq, map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq]
  rw [← hftc, hsplit, intervalIntegral.integral_add hint_const hint_diff,
    intervalIntegral.integral_const, sub_zero, one_smul, hlin]

/-- Fundamental-theorem-of-calculus one-step increment identity along a gradient descent step. -/
theorem IsGradientDescentSeq.step_identity {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E}
    (hx : IsGradientDescentSeq f γ x) (hf : ContDiff ℝ 1 f) (n : ℕ) :
    f (x (n + 1)) - f (x n) = -γ n * ‖gradient f (x n)‖ ^ 2 +
      ∫ t in (0 : ℝ)..1,
        (fderiv ℝ f (x n + t • (x (n + 1) - x n)) - fderiv ℝ f (x n)) (x (n + 1) - x n) :=
  step_identity_aux hf (hx.succ n)

/-- One-step descent inequality along a gradient descent step inside a convex domain `C` where `f`
has a one-sided `(α, c)`-Hölder gradient bound with respect to `N`. -/
theorem HasOneSidedHolderGrad.descent_step_le {α c : ℝ} {f : E → ℝ} {N : Seminorm ℝ E}
    {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E} {n : ℕ}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hf : ContDiff ℝ 1 f) (hC : Convex ℝ C) (hγ : 0 < γ n)
    (hxn : x n ∈ C) (hxn1 : x (n + 1) ∈ C)
    (hx_step : x (n + 1) = x n - γ n • gradient f (x n)) :
    f (x (n + 1)) - f (x n) ≤ -γ n * ‖gradient f (x n)‖ ^ 2 +
      (c / (1 + α)) * γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α) := by
  let d : E := x (n + 1) - x n
  have hf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (fderiv ℝ f (x n + t • d) - fderiv ℝ f (x n)) d) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ d).continuous.comp
      ((hf_cont.comp (by fun_prop)).sub continuous_const)).intervalIntegrable 0 1
  have hrpow_cont : Continuous (fun t : ℝ ↦ t ^ α) :=
    continuous_id.rpow_const fun _ ↦ Or.inr h.nu_nonneg
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (c * N d ^ (1 + α)) * t ^ α) volume 0 1 :=
    (continuous_const.mul hrpow_cont).intervalIntegrable 0 1
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fderiv ℝ f (x n + t • d) - fderiv ℝ f (x n)) d ≤ (c * N d ^ (1 + α)) * t ^ α := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [zero_smul, add_zero, sub_self, zero_apply]
      exact mul_nonneg (mul_nonneg h.nonneg (Real.rpow_nonneg (apply_nonneg N d) _))
        (Real.rpow_nonneg le_rfl _)
    · have ht_mem : x n + t • d ∈ C := by
        have hcomb : x n + t • d = (1 - t) • x n + t • x (n + 1) := by
          dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [hcomb]
        exact hC hxn hxn1 (sub_nonneg.mpr ht.2) ht_pos.le (by ring)
      have hhold := h.apply_le ht_mem hxn
      have hdiff_eq : x n + t • d - x n = t • d := by abel
      rw [hdiff_eq, map_smul, smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le,
        Real.mul_rpow ht_pos.le (apply_nonneg N d), Real.rpow_add ht_pos, Real.rpow_one] at hhold
      have hmul : t * ((fderiv ℝ f (x n + t • d) - fderiv ℝ f (x n)) d) ≤
          t * ((c * N d ^ (1 + α)) * t ^ α) := by linarith
      exact le_of_mul_le_mul_left hmul ht_pos
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hpoint
  have hcalc_rpow : ∫ t in (0 : ℝ)..1, t ^ α = 1 / (1 + α) := by
    have hlt : (-1 : ℝ) < α := by linarith [h.nu_nonneg]
    rw [_root_.integral_rpow (Or.inl hlt), Real.one_rpow,
      Real.zero_rpow (by linarith [h.nu_nonneg] : α + 1 ≠ 0), sub_zero, add_comm]
  have hNd : N d ^ (1 + α) = γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α) := by
    have hd_eq : d = (-γ n) • gradient f (x n) := by
      rw [show d = x (n + 1) - x n from rfl, hx_step]
      simp [sub_eq_add_neg, neg_smul]
    rw [hd_eq, map_smul_eq_mul, norm_neg, Real.norm_of_nonneg hγ.le,
      Real.mul_rpow hγ.le (apply_nonneg N _)]
  rw [intervalIntegral.integral_const_mul, hcalc_rpow, hNd] at hint_mono
  have hid := step_identity_aux hf hx_step
  have hlin : (c * (γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α))) * (1 / (1 + α)) =
      (c / (1 + α)) * γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α) := by ring
  linarith [hint_mono]

end OneStep

section ConvergenceHelpers

private lemma descent_step_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α c k₂ : ℝ} {f : E → ℝ} {N : Seminorm ℝ E} {C : Set E}
    {γ : ℕ → ℝ} {x : ℕ → E}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hf : ContDiff ℝ 1 f) (hC : Convex ℝ C) (hγ_pos : ∀ n, 0 < γ n)
    (hx_mem : ∀ n, x n ∈ C) (hx_gd : IsGradientDescentSeq f γ x)
    (hk₂ : 0 < k₂) (hN_le : ∀ v : E, N v ≤ k₂ * ‖v‖) (n : ℕ) :
    f (x (n + 1)) - f (x n) ≤ -γ n * ‖gradient f (x n)‖ ^ 2 +
      ((c * k₂ ^ (1 + α)) / (1 + α)) * γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α) := by
  have hstep := h.descent_step_le hf hC (hγ_pos n) (hx_mem n) (hx_mem (n + 1)) (hx_gd.succ n)
  have hN_pow : N (gradient f (x n)) ^ (1 + α) ≤
      k₂ ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α) :=
    (Real.rpow_le_rpow (apply_nonneg N _) (hN_le _) h.one_add_nu_pos.le).trans_eq
      (Real.mul_rpow hk₂.le (norm_nonneg _))
  have hcoeff_nn : 0 ≤ (c / (1 + α)) * γ n ^ (1 + α) :=
    mul_nonneg (div_nonneg h.nonneg h.one_add_nu_pos.le) (Real.rpow_nonneg (hγ_pos n).le _)
  have hmul : (c / (1 + α)) * γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α) ≤
      ((c * k₂ ^ (1 + α)) / (1 + α)) * γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α) :=
    (mul_le_mul_of_nonneg_left hN_pow hcoeff_nn).trans_eq (by ring)
  linarith

private lemma converges_alpha_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c' : ℝ} {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E}
    (hc' : 0 < c') (hγ_pos : ∀ n, 0 < γ n) (hγ_tendsto : Tendsto γ atTop (𝓝 0))
    (hf_bdd : BddBelow (Set.range (fun n ↦ f (x n))))
    (hstep : ∀ n : ℕ, f (x (n + 1)) - f (x n) ≤
      -γ n * ‖gradient f (x n)‖ ^ 2 + (c' / 2) * γ n ^ (2 : ℕ) * ‖gradient f (x n)‖ ^ (2 : ℕ)) :
    (∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * ‖gradient f (x n)‖ ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hγ_tendsto (Iio_mem_nhds (one_div_pos.mpr hc')))
  have hstep_tail : ∀ n ≥ N₀,
      f (x (n + 1)) - f (x n) ≤ -(1 / 2) * (γ n * ‖gradient f (x n)‖ ^ 2) := by
    intro n hn
    have hmul : c' * γ n < 1 := (lt_div_iff₀' hc').mp (hN₀ n hn)
    have hgn_nn : 0 ≤ γ n * ‖gradient f (x n)‖ ^ 2 := mul_nonneg (hγ_pos n).le (sq_nonneg _)
    have hfactor : -γ n * ‖gradient f (x n)‖ ^ 2 +
        (c' / 2) * γ n ^ (2 : ℕ) * ‖gradient f (x n)‖ ^ (2 : ℕ) =
        -(1 - (c' / 2) * γ n) * (γ n * ‖gradient f (x n)‖ ^ 2) := by ring
    exact (hstep n).trans (hfactor ▸ by nlinarith)
  have hanti : Antitone (fun k : ℕ ↦ f (x (N₀ + k))) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := hstep_tail (N₀ + k) (Nat.le_add_right N₀ k)
    have hgn_nn : 0 ≤ γ (N₀ + k) * ‖gradient f (x (N₀ + k))‖ ^ 2 :=
      mul_nonneg (hγ_pos (N₀ + k)).le (sq_nonneg _)
    rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega]
    linarith
  have hbdd_shift : BddBelow (Set.range (fun k : ℕ ↦ f (x (N₀ + k)))) :=
    hf_bdd.mono (by rintro _ ⟨k, rfl⟩; exact ⟨N₀ + k, rfl⟩)
  have htend : ∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L) :=
    ⟨⨅ k, f (x (N₀ + k)), (tendsto_add_atTop_iff_nat N₀).mp
      (by simpa [Nat.add_comm] using tendsto_atTop_ciInf hanti hbdd_shift)⟩
  obtain ⟨m, hm⟩ := hf_bdd
  have hpartial : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (1 / 2 : ℝ) * (γ (N₀ + k) * ‖gradient f (x (N₀ + k))‖ ^ 2) ≤
        f (x N₀) - m := by
    intro M
    have hsum1 : ∑ k ∈ Finset.range M,
        (1 / 2 : ℝ) * (γ (N₀ + k) * ‖gradient f (x (N₀ + k))‖ ^ 2) ≤
        ∑ k ∈ Finset.range M, (f (x (N₀ + k)) - f (x (N₀ + k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hstep_tail (N₀ + k) (Nat.le_add_right N₀ k)]
    have htele : ∑ k ∈ Finset.range M, (f (x (N₀ + k)) - f (x (N₀ + k + 1))) =
        f (x N₀) - f (x (N₀ + M)) := by
      have h := Finset.sum_range_sub (fun k ↦ f (x (N₀ + k))) M
      have hneg : ∑ k ∈ Finset.range M, (f (x (N₀ + k)) - f (x (N₀ + k + 1))) =
          -∑ k ∈ Finset.range M, (f (x (N₀ + (k + 1))) - f (x (N₀ + k))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]; ring
      rw [hneg, h, add_zero]; ring
    have hm_le : m ≤ f (x (N₀ + M)) := hm (Set.mem_range_self (N₀ + M))
    linarith
  have hsum_half : Summable (fun k ↦ (1 / 2 : ℝ) * (γ (N₀ + k) * ‖gradient f (x (N₀ + k))‖ ^ 2)) :=
    summable_of_sum_range_le
      (fun k ↦ mul_nonneg (by norm_num) (mul_nonneg (hγ_pos _).le (sq_nonneg _))) hpartial
  have hsum_shift : Summable (fun k ↦ γ (N₀ + k) * ‖gradient f (x (N₀ + k))‖ ^ 2) := by
    simpa [← mul_assoc] using hsum_half.mul_left 2
  exact ⟨htend, (summable_nat_add_iff N₀).mp (by simpa [Nat.add_comm] using hsum_shift)⟩

private lemma converges_alpha_lt_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c' α : ℝ} {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E}
    (hc' : 0 < c') (hα0 : 0 < α) (hα1 : α < 1) (hγ_pos : ∀ n, 0 < γ n)
    (hγ_pow_sum : Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))))
    (hf_bdd : BddBelow (Set.range (fun n ↦ f (x n))))
    (hstep : ∀ n : ℕ, f (x (n + 1)) - f (x n) ≤ -γ n * ‖gradient f (x n)‖ ^ 2 +
      (c' / (1 + α)) * γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α)) :
    (∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * ‖gradient f (x n)‖ ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ γ n * ‖gradient f (x n)‖ ^ 2
  let u : ℕ → ℝ := fun n ↦ γ n ^ ((1 + α) / 2)
  let v : ℕ → ℝ := fun n ↦ a n ^ ((1 + α) / 2)
  let p : ℝ := 2 / (1 + α)
  let q : ℝ := 2 / (1 - α)
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ mul_nonneg (hγ_pos n).le (sq_nonneg _)
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ Real.rpow_nonneg (hγ_pos n).le _
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ Real.rpow_nonneg (ha_nn n) _
  have h1α : 0 < 1 + α := by linarith
  have h1mα : 0 < 1 - α := by linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div h1α).mpr (by linarith), ?_⟩
    dsimp [p, q]; field_simp; ring
  have hrem_eq : ∀ n, γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α) = v n * u n := fun n ↦ by
    have hgn : ‖gradient f (x n)‖ ^ (1 + α) = (‖gradient f (x n)‖ ^ 2) ^ ((1 + α) / 2) := by
      rw [← Real.rpow_two ‖gradient f (x n)‖, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
    have hv_eq : v n = u n * (‖gradient f (x n)‖ ^ 2) ^ ((1 + α) / 2) := by
      dsimp [v, u, a]; exact Real.mul_rpow (hγ_pos n).le (sq_nonneg _)
    have hu_sq : u n * u n = γ n ^ (1 + α) := by
      dsimp [u]; rw [← Real.rpow_add (hγ_pos n)]; ring_nf
    rw [hv_eq, hgn]
    calc γ n ^ (1 + α) * (‖gradient f (x n)‖ ^ 2) ^ ((1 + α) / 2)
        = (u n * u n) * (‖gradient f (x n)‖ ^ 2) ^ ((1 + α) / 2) := by rw [hu_sq]
      _ = (u n * (‖gradient f (x n)‖ ^ 2) ^ ((1 + α) / 2)) * u n := by ring
  have hvp_eq : ∀ n, v n ^ p = a n := fun n ↦ by
    dsimp [v, p]
    rw [← Real.rpow_mul (ha_nn n), show ((1 + α) / 2) * (2 / (1 + α)) = 1 by field_simp,
      Real.rpow_one]
  have huq_eq : ∀ n, u n ^ q = γ n ^ ((1 + α) / (1 - α)) := fun n ↦ by
    dsimp [u, q]; rw [← Real.rpow_mul (hγ_pos n).le]; congr 1; field_simp
  have hholder_range : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α) ≤
        (∑ n ∈ Finset.range N, a n) ^ ((1 + α) / 2) *
          (∑' n, γ n ^ ((1 + α) / (1 - α))) ^ ((1 - α) / 2) := by
    intro N
    have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range N) hpq
      (fun n _ ↦ hv_nn n) (fun n _ ↦ hu_nn n)
    have hsum_rem : ∑ n ∈ Finset.range N, γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α) =
        ∑ n ∈ Finset.range N, v n * u n := Finset.sum_congr rfl fun n _ ↦ hrem_eq n
    have hsum_vp : ∑ n ∈ Finset.range N, v n ^ p = ∑ n ∈ Finset.range N, a n :=
      Finset.sum_congr rfl fun n _ ↦ hvp_eq n
    have hsum_uq : ∑ n ∈ Finset.range N, u n ^ q =
        ∑ n ∈ Finset.range N, γ n ^ ((1 + α) / (1 - α)) :=
      Finset.sum_congr rfl fun n _ ↦ huq_eq n
    have h1p : 1 / p = (1 + α) / 2 := by dsimp [p]; field_simp
    have h1q : 1 / q = (1 - α) / 2 := by dsimp [q]; field_simp
    rw [hsum_rem]; rw [hsum_vp, hsum_uq, h1p, h1q] at h1
    have hgam_le : ∑ n ∈ Finset.range N, γ n ^ ((1 + α) / (1 - α)) ≤
        ∑' n, γ n ^ ((1 + α) / (1 - α)) :=
      hγ_pow_sum.sum_le_tsum (Finset.range N) fun n _ ↦ Real.rpow_nonneg (hγ_pos n).le _
    have hgam_pow : (∑ n ∈ Finset.range N, γ n ^ ((1 + α) / (1 - α))) ^ ((1 - α) / 2) ≤
        (∑' n, γ n ^ ((1 + α) / (1 - α))) ^ ((1 - α) / 2) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hγ_pos n).le _)
        hgam_le (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left hgam_pow
      (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ ha_nn n) _))
  let C₀ : ℝ := (c' / (1 + α)) * (∑' n, γ n ^ ((1 + α) / (1 - α))) ^ ((1 - α) / 2)
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg (div_nonneg hc'.le h1α.le)
      (Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (hγ_pos n).le _) _)
  obtain ⟨m, hm⟩ := hf_bdd
  have hpartial_sub : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, a n) - C₀ * (∑ n ∈ Finset.range N, a n) ^ ((1 + α) / 2) ≤
        f (x 0) - m := by
    intro N
    have htele : ∑ n ∈ Finset.range N, (f (x (n + 1)) - f (x n)) = f (x N) - f (x 0) :=
      Finset.sum_range_sub (fun n ↦ f (x n)) N
    have hsum_step : f (x N) - f (x 0) ≤ -(∑ n ∈ Finset.range N, a n) +
        (c' / (1 + α)) * ∑ n ∈ Finset.range N, γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α) := by
      rw [← htele, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ (hstep n).trans_eq (by dsimp [a]; ring)
    have hmul_hold := mul_le_mul_of_nonneg_left (hholder_range N) (div_nonneg hc'.le h1α.le)
    have hm_le : m ≤ f (x N) := hm (Set.mem_range_self N)
    dsimp [C₀] at *; linarith
  have hsum_a : Summable a :=
    summable_of_partial_sum_sub_pow_le ha_nn (by linarith) hpartial_sub
  let ε : ℕ → ℝ := fun n ↦ (c' / (1 + α)) * (γ n ^ (1 + α) * ‖gradient f (x n)‖ ^ (1 + α))
  have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦
    mul_nonneg (div_nonneg hc'.le h1α.le)
      (mul_nonneg (Real.rpow_nonneg (hγ_pos n).le _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hε_sum : Summable ε := by
    refine summable_of_sum_range_le hε_nn (c := C₀ * (∑' n, a n) ^ ((1 + α) / 2)) fun N ↦ ?_
    have hsum_le : ∑ n ∈ Finset.range N, ε n ≤
        C₀ * (∑ n ∈ Finset.range N, a n) ^ ((1 + α) / 2) := by
      dsimp [ε, C₀]; rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hholder_range N) (div_nonneg hc'.le h1α.le)).trans_eq
        (by ring)
    have ha_le : (∑ n ∈ Finset.range N, a n) ^ ((1 + α) / 2) ≤
        (∑' n, a n) ^ ((1 + α) / 2) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ ha_nn n)
        (hsum_a.sum_le_tsum (Finset.range N) fun n _ ↦ ha_nn n) (by linarith)
    exact hsum_le.trans (mul_le_mul_of_nonneg_left ha_le hC₀_nn)
  have hstep_ε : ∀ n, f (x (n + 1)) - f (x n) ≤ ε n := fun n ↦ by
    have ha_n : 0 ≤ a n := ha_nn n
    dsimp [ε, a] at *; linarith [hstep n]
  exact ⟨(exists_tendsto_and_summable_abs_sub_of_sub_le ⟨m, hm⟩ hε_sum hstep_ε).1, hsum_a⟩

end ConvergenceHelpers

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convergence of discrete gradient descent on a finite-dimensional real inner product space under
a one-sided `(α, c)`-Hölder gradient bound on a convex set `C` when `f ∘ x` is bounded below,
`γ n > 0` tends to `0`, and `∑ γ n ^ ((1 + α) / (1 - α)) < ∞` for `α < 1`. -/
theorem HasOneSidedHolderGrad.converges [FiniteDimensional ℝ E] {α c : ℝ} {f : E → ℝ}
    {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : ContDiff ℝ 1 f) (hN : N.IsDefinite)
    (hγ_pos : ∀ n, 0 < γ n) (hγ_tendsto : Tendsto γ atTop (𝓝 0))
    (hC : Convex ℝ C)
    (hγ_sum : α < 1 → Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))))
    (hx_mem : ∀ n, x n ∈ C) (hf_bdd : BddBelow (Set.range (fun n ↦ f (x n))))
    (hx_gd : IsGradientDescentSeq f γ x) :
    (∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient f (x n)) ^ 2) := by
  obtain ⟨_, k₂, _, hk₂, hN_equiv⟩ := hN.exists_pos_norm_equiv
  have hstep_norm := descent_step_norm_le h hf hC hγ_pos hx_mem hx_gd hk₂ (fun v ↦ (hN_equiv v).2)
  let c' : ℝ := c * k₂ ^ (1 + α)
  have hc' : 0 < c' := mul_pos hc (Real.rpow_pos_of_pos hk₂ _)
  have hmain : (∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * ‖gradient f (x n)‖ ^ 2) := by
    rcases hα1.eq_or_lt with rfl | hα_lt
    · have hstep1 : ∀ n : ℕ, f (x (n + 1)) - f (x n) ≤ -γ n * ‖gradient f (x n)‖ ^ 2 +
          (c' / 2) * γ n ^ (2 : ℕ) * ‖gradient f (x n)‖ ^ (2 : ℕ) := by
        intro n
        have hn := hstep_norm n
        rw [show (1 + (1 : ℝ) : ℝ) = 2 by norm_num, Real.rpow_two, Real.rpow_two,
          Real.rpow_two] at hn
        exact hn.trans_eq (by
          dsimp [c']; rw [show (1 + (1 : ℝ) : ℝ) = 2 by norm_num, Real.rpow_two])
      exact converges_alpha_one hc' hγ_pos hγ_tendsto hf_bdd hstep1
    · exact converges_alpha_lt_one hc' hα0 hα_lt hγ_pos (hγ_sum hα_lt) hf_bdd hstep_norm
  refine ⟨hmain.1, Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hγ_pos n).le (sq_nonneg _))
    (fun n ↦ ?_) (hmain.2.mul_left (k₂ ^ 2))⟩
  have hN_sq : N (gradient f (x n)) ^ 2 ≤ k₂ ^ 2 * ‖gradient f (x n)‖ ^ 2 := by
    have hle := (hN_equiv (gradient f (x n))).2
    nlinarith [apply_nonneg N (gradient f (x n))]
  calc γ n * N (gradient f (x n)) ^ 2
      ≤ γ n * (k₂ ^ 2 * ‖gradient f (x n)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hN_sq (hγ_pos n).le
    _ = k₂ ^ 2 * (γ n * ‖gradient f (x n)‖ ^ 2) := by ring

/-- Variant of `Optimization.HasOneSidedHolderGrad.converges` assuming `γ` is bounded above and
satisfies `Filter.limsup γ atTop = 0`. -/
theorem HasOneSidedHolderGrad.converges_of_limsup_eq_zero [FiniteDimensional ℝ E]
    {α c : ℝ} {f : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : ContDiff ℝ 1 f) (hN : N.IsDefinite)
    (hγ_pos : ∀ n, 0 < γ n)
    (hγ_bdd : IsBoundedUnder (· ≤ ·) atTop γ) (hγ_limsup : Filter.limsup γ atTop = 0)
    (hC : Convex ℝ C)
    (hγ_sum : α < 1 → Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))))
    (hx_mem : ∀ n, x n ∈ C) (hf_bdd : BddBelow (Set.range (fun n ↦ f (x n))))
    (hx_gd : IsGradientDescentSeq f γ x) :
    (∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient f (x n)) ^ 2) :=
  h.converges hc hα0 hα1 hf hN hγ_pos
    ((tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero
      (Eventually.of_forall fun n ↦ (hγ_pos n).le)).mpr ⟨hγ_bdd, hγ_limsup⟩)
    hC hγ_sum hx_mem hf_bdd hx_gd

/-- Summability of the one-step `(1 + α)`-Hölder remainder term along a convergent gradient
descent trajectory. -/
theorem HasOneSidedHolderGrad.summable_holder_remainder [FiniteDimensional ℝ E]
    {α c : ℝ} {f : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : ContDiff ℝ 1 f) (hN : N.IsDefinite)
    (hγ_pos : ∀ n, 0 < γ n) (hγ_tendsto : Tendsto γ atTop (𝓝 0))
    (hC : Convex ℝ C)
    (hγ_sum : α < 1 → Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))))
    (hx_mem : ∀ n, x n ∈ C) (hf_bdd : BddBelow (Set.range (fun n ↦ f (x n))))
    (hx_gd : IsGradientDescentSeq f γ x) :
    Summable (fun n ↦ (c / (1 + α)) * γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α)) := by
  have hsum_N :=
    (h.converges hc hα0 hα1 hf hN hγ_pos hγ_tendsto hC hγ_sum hx_mem hf_bdd hx_gd).2
  rcases hα1.eq_or_lt with rfl | hα_lt
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hγ_tendsto (Iio_mem_nhds one_pos))
    have hshift : Summable (fun k ↦ (c / (1 + (1 : ℝ))) * γ (k + N₀) ^ (1 + (1 : ℝ)) *
        N (gradient f (x (k + N₀))) ^ (1 + (1 : ℝ))) := by
      have hdom : Summable (fun k ↦ (c / 2) * (γ (k + N₀) * N (gradient f (x (k + N₀))) ^ 2)) :=
        ((summable_nat_add_iff N₀).mpr hsum_N).mul_left (c / 2)
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hdom
      · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hγ_pos _).le _))
          (Real.rpow_nonneg (apply_nonneg N _) _)
      · have hγ_lt : γ (k + N₀) < 1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
        have h11 : (1 + (1 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h11, Real.rpow_natCast, Real.rpow_natCast]
        have hmul_eq : (c / (2 : ℕ)) * γ (k + N₀) ^ 2 * N (gradient f (x (k + N₀))) ^ 2 =
            ((c / 2) * (γ (k + N₀) * N (gradient f (x (k + N₀))) ^ 2)) * γ (k + N₀) := by
          norm_num; ring
        rw [hmul_eq]
        exact mul_le_of_le_one_right
          (mul_nonneg (by positivity) (mul_nonneg (hγ_pos _).le (sq_nonneg _))) hγ_lt.le
    exact (summable_nat_add_iff N₀).mp hshift
  · have hrem := summable_rpow_mul_of_summable_sq hα0.le hα_lt
      (fun n ↦ (hγ_pos n).le) (fun n ↦ apply_nonneg N _) hsum_N (hγ_sum hα_lt)
    simpa [mul_assoc] using hrem.mul_left (c / (1 + α))

/-- Total-variation summability and explicit `tsum` bound for `|f (x (n + 1)) - f (x n)|` along a
discrete gradient descent sequence under one-sided Hölder gradient smoothness. -/
theorem HasOneSidedHolderGrad.tsum_abs_diff_le [FiniteDimensional ℝ E]
    {α c : ℝ} {f : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : ContDiff ℝ 1 f) (hN : N.IsDefinite)
    (hγ_pos : ∀ n, 0 < γ n) (hγ_tendsto : Tendsto γ atTop (𝓝 0))
    (hC : Convex ℝ C)
    (hγ_sum : α < 1 → Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))))
    (hx_mem : ∀ n, x n ∈ C) (hf_bdd : BddBelow (Set.range (fun n ↦ f (x n))))
    (hx_gd : IsGradientDescentSeq f γ x) :
    Summable (fun n ↦ |f (x (n + 1)) - f (x n)|) ∧
      (∑' n, |f (x (n + 1)) - f (x n)|) ≤
        2 * (∑' n, (c / (1 + α)) * γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α)) +
          f (x 0) - sInf (Set.range (fun n ↦ f (x n))) := by
  let ε : ℕ → ℝ := fun n ↦ (c / (1 + α)) * γ n ^ (1 + α) * N (gradient f (x n)) ^ (1 + α)
  have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦
    mul_nonneg (mul_nonneg (div_nonneg hc.le (by linarith))
      (Real.rpow_nonneg (hγ_pos n).le _)) (Real.rpow_nonneg (apply_nonneg N _) _)
  have hε_sum : Summable ε :=
    h.summable_holder_remainder hc hα0 hα1 hf hN hγ_pos hγ_tendsto hC hγ_sum hx_mem hf_bdd hx_gd
  have hstep : ∀ n, f (x (n + 1)) - f (x n) ≤ ε n := fun n ↦ by
    have h1 := h.descent_step_le hf hC (hγ_pos n) (hx_mem n) (hx_mem (n + 1)) (hx_gd.succ n)
    have hgn_nn : 0 ≤ γ n * ‖gradient f (x n)‖ ^ 2 := mul_nonneg (hγ_pos n).le (sq_nonneg _)
    dsimp [ε]; linarith
  refine ⟨(exists_tendsto_and_summable_abs_sub_of_sub_le hf_bdd hε_sum hstep).2, ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) fun M ↦ ?_
  have hpoint : ∀ n, |f (x (n + 1)) - f (x n)| ≤ 2 * ε n - (f (x (n + 1)) - f (x n)) := fun n ↦
    abs_le.mpr ⟨by linarith [hε_nn n], by linarith [hstep n]⟩
  have hsum_le : ∑ n ∈ Finset.range M, |f (x (n + 1)) - f (x n)| ≤
      ∑ n ∈ Finset.range M, (2 * ε n - (f (x (n + 1)) - f (x n))) :=
    Finset.sum_le_sum fun n _ ↦ hpoint n
  have htele : ∑ n ∈ Finset.range M, (f (x (n + 1)) - f (x n)) = f (x M) - f (x 0) :=
    Finset.sum_range_sub (fun n ↦ f (x n)) M
  have hε_part : ∑ n ∈ Finset.range M, ε n ≤ ∑' n, ε n :=
    hε_sum.sum_le_tsum (Finset.range M) fun n _ ↦ hε_nn n
  have hinf_le : sInf (Set.range (fun n ↦ f (x n))) ≤ f (x M) :=
    csInf_le hf_bdd (Set.mem_range_self M)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele] at hsum_le
  dsimp [ε] at *; linarith

private lemma gradient_norm_tendsto_zero_of_bounded [FiniteDimensional ℝ E] {C : Set E}
    {f : E → ℝ} {N : Seminorm ℝ E} {γ : ℕ → ℝ} {x : ℕ → E}
    (hf : ContDiff ℝ 1 f) (hN : N.IsDefinite) (hC_bdd : Bornology.IsBounded C)
    (hγ_pos : ∀ n, 0 < γ n) (hx_mem : ∀ n, x n ∈ C) (hx_gd : IsGradientDescentSeq f γ x)
    (hsum_N : Summable (fun n ↦ γ n * N (gradient f (x n)) ^ 2))
    (hγ_div : ¬ Summable γ) :
    Tendsto (fun n ↦ N (gradient f (x n))) atTop (𝓝 0) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hN_equiv⟩ := hN.exists_pos_norm_equiv
  have hsum_norm : Summable (fun n ↦ γ n * ‖gradient f (x n)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hγ_pos n).le (sq_nonneg _))
      (fun n ↦ ?_) (hsum_N.mul_left (1 / k₁ ^ 2))
    have hle := (hN_equiv (gradient f (x n))).1
    have hsq : ‖gradient f (x n)‖ ^ 2 ≤ (1 / k₁ ^ 2) * N (gradient f (x n)) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hk₁)]
      calc ‖gradient f (x n)‖ ^ 2 * k₁ ^ 2 = (k₁ * ‖gradient f (x n)‖) ^ 2 := by ring
        _ ≤ N (gradient f (x n)) ^ 2 := pow_le_pow_left₀ (mul_nonneg hk₁.le (norm_nonneg _)) hle 2
    calc γ n * ‖gradient f (x n)‖ ^ 2
        ≤ γ n * ((1 / k₁ ^ 2) * N (gradient f (x n)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hγ_pos n).le
      _ = (1 / k₁ ^ 2) * (γ n * N (gradient f (x n)) ^ 2) := by ring
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  suffices htend_norm : Tendsto (fun n ↦ ‖gradient f (x n)‖) atTop (𝓝 0) from
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_norm.const_mul k₂) (fun n ↦ apply_nonneg N _)
      (fun n ↦ (hN_equiv _).2)
  by_contra hnot
  obtain ⟨ε, hε_pos, hfreq⟩ : ∃ ε > 0, ∀ N₀ : ℕ, ∃ n ≥ N₀, ε ≤ ‖gradient f (x n)‖ := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hN₀⟩ := hnot
    refine ⟨ε, hε, fun N₀ ↦ ?_⟩
    obtain ⟨n, hn, hdist⟩ := hN₀ N₀
    exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hdist⟩
  have hK_comp : IsCompact (closure C) := hC_bdd.isCompact_closure
  obtain ⟨M, hM⟩ := (hK_comp.image hgrad_cont.norm).bddAbove
  let κ : ℝ := max M 1
  have hκ_pos : 0 < κ := zero_lt_one.trans_le (le_max_right M 1)
  have hκ_ge : ∀ n, ‖gradient f (x n)‖ ≤ κ := fun n ↦
    (hM ⟨x n, subset_closure (hx_mem n), rfl⟩).trans (le_max_left M 1)
  have hunif := hK_comp.uniformContinuousOn_of_continuous hgrad_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε_pos)
  let r : ℝ := δ / (2 * κ)
  have hr_pos : 0 < r := div_pos hδ_pos (mul_pos two_pos hκ_pos)
  let η : ℝ := (ε / 2) ^ 2 * r
  have hη_pos : 0 < η := mul_pos (sq_pos_of_pos (half_pos hε_pos)) hr_pos
  have hcauchy : CauchySeq (fun N₀ ↦ ∑ n ∈ Finset.range N₀, γ n * ‖gradient f (x n)‖ ^ 2) :=
    hsum_norm.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hcauchy η hη_pos
  obtain ⟨n₀, hn₀, hgrad_n₀⟩ := hfreq N₁
  have hdiv_sum : Tendsto (fun M ↦ ∑ n ∈ Finset.range M, γ n) atTop atTop :=
    (not_summable_iff_tendsto_sum_range_atTop (fun n ↦ (hγ_pos n).le)).mp hγ_div
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hdiv_sum.eventually_ge_atTop ((∑ n ∈ Finset.range n₀, γ n) + r))
  have hex_m : ∃ m : ℕ, n₀ ≤ m ∧ r ≤ ∑ n ∈ Finset.Ico n₀ m, γ n := by
    have hn₀M₀ : n₀ ≤ M₀ := by
      by_contra! hlt
      have hsub : ∑ n ∈ Finset.range M₀, γ n ≤ ∑ n ∈ Finset.range n₀, γ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt.le)
          fun _ _ _ ↦ (hγ_pos _).le
      linarith [hM₀ M₀ le_rfl]
    refine ⟨M₀, hn₀M₀, ?_⟩
    rw [Finset.sum_Ico_eq_sub _ hn₀M₀]; linarith [hM₀ M₀ le_rfl]
  classical
  let m : ℕ := Nat.find hex_m
  have hm_spec : n₀ ≤ m ∧ r ≤ ∑ n ∈ Finset.Ico n₀ m, γ n := Nat.find_spec hex_m
  have hm_gt : n₀ < m := by
    rcases hm_spec.1.eq_or_lt with heq | hlt
    · rw [← heq, Finset.Ico_self, Finset.sum_empty] at hm_spec; linarith [hm_spec.2]
    · exact hlt
  obtain ⟨m', hm'_eq⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hm'_ge : n₀ ≤ m' := by omega
  have hm'_lt : ∑ n ∈ Finset.Ico n₀ m', γ n < r := by
    by_contra! hle
    exact Nat.find_min hex_m (by omega : m' < m) ⟨hm'_ge, hle⟩
  have hnorm_lower : ∀ l ∈ Finset.Ico n₀ m, ε / 2 ≤ ‖gradient f (x l)‖ := by
    intro l hl
    have hl_ge : n₀ ≤ l := (Finset.mem_Ico.mp hl).1
    have hl_lt : l < m := (Finset.mem_Ico.mp hl).2
    have htele : x l - x n₀ = ∑ i ∈ Finset.Ico n₀ l, (x (i + 1) - x i) := by
      have hsub := Finset.sum_Ico_eq_sub (fun i ↦ x (i + 1) - x i) hl_ge
      rw [Finset.sum_range_sub x l, Finset.sum_range_sub x n₀] at hsub
      simpa using hsub.symm
    have hdist_x : dist (x l) (x n₀) < δ := by
      rw [dist_eq_norm, htele]
      have h1 : ‖∑ i ∈ Finset.Ico n₀ l, (x (i + 1) - x i)‖ ≤
          ∑ i ∈ Finset.Ico n₀ l, ‖x (i + 1) - x i‖ := norm_sum_le _ _
      have h2 : ∑ i ∈ Finset.Ico n₀ l, ‖x (i + 1) - x i‖ ≤
          ∑ i ∈ Finset.Ico n₀ l, γ i * κ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hx_gd.succ i]
        have hsub_eq : x i - γ i • gradient f (x i) - x i = (-γ i) • gradient f (x i) := by
          simp [sub_eq_add_neg, neg_smul]
        rw [hsub_eq, norm_smul, norm_neg, Real.norm_of_nonneg (hγ_pos i).le]
        exact mul_le_mul_of_nonneg_left (hκ_ge i) (hγ_pos i).le
      have h3 : ∑ i ∈ Finset.Ico n₀ l, γ i * κ = κ * ∑ i ∈ Finset.Ico n₀ l, γ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h4 : ∑ i ∈ Finset.Ico n₀ l, γ i ≤ ∑ i ∈ Finset.Ico n₀ m', γ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          fun _ _ _ ↦ (hγ_pos _).le
      have h5 : κ * ∑ i ∈ Finset.Ico n₀ m', γ i < κ * r := mul_lt_mul_of_pos_left hm'_lt hκ_pos
      have hkr : κ * r = δ / 2 := by dsimp [r]; field_simp [hκ_pos.ne']
      linarith [h1, h2, h3, mul_le_mul_of_nonneg_left h4 hκ_pos.le, h5, hkr]
    have hgrad_close := hδ (x l) (subset_closure (hx_mem l)) (x n₀) (subset_closure (hx_mem n₀))
      hdist_x
    rw [dist_eq_norm] at hgrad_close
    have htri : ‖gradient f (x n₀)‖ ≤
        ‖gradient f (x l)‖ + ‖gradient f (x l) - gradient f (x n₀)‖ :=
      (norm_le_norm_add_norm_sub' (gradient f (x n₀)) (gradient f (x l))).trans_eq
        (by rw [norm_sub_rev])
    linarith
  have hblock_ge : η ≤ ∑ l ∈ Finset.Ico n₀ m, γ l * ‖gradient f (x l)‖ ^ 2 := by
    calc η = (ε / 2) ^ 2 * r := rfl
      _ ≤ (ε / 2) ^ 2 * ∑ l ∈ Finset.Ico n₀ m, γ l :=
        mul_le_mul_of_nonneg_left hm_spec.2 (sq_nonneg _)
      _ = ∑ l ∈ Finset.Ico n₀ m, γ l * (ε / 2) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      _ ≤ ∑ l ∈ Finset.Ico n₀ m, γ l * ‖gradient f (x l)‖ ^ 2 := by
        refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (hγ_pos l).le
        exact sq_le_sq' (by linarith [hnorm_lower l hl, hε_pos]) (hnorm_lower l hl)
  have hblock_lt : ∑ l ∈ Finset.Ico n₀ m, γ l * ‖gradient f (x l)‖ ^ 2 < η := by
    have hdist_S := hN₁ m (hn₀.trans hm_spec.1) n₀ hn₀
    rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hm_spec.1] at hdist_S
    exact (le_abs_self _).trans_lt hdist_S
  linarith

/-- Convergence of discrete gradient descent on a bounded convex set `C`: `f (x n)` converges,
`∑ γ n * N (gradient f (x n)) ^ 2` is summable, and `¬ Summable γ` implies
`N (gradient f (x n)) → 0`. -/
theorem HasOneSidedHolderGrad.bounded_tendsto_zero [FiniteDimensional ℝ E]
    {α c : ℝ} {f : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : ContDiff ℝ 1 f) (hN : N.IsDefinite)
    (hγ_pos : ∀ n, 0 < γ n) (hγ_tendsto : Tendsto γ atTop (𝓝 0))
    (hC : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    (hγ_sum : α < 1 → Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))))
    (hx_mem : ∀ n, x n ∈ C)
    (hx_gd : IsGradientDescentSeq f γ x) :
    (∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient f (x n)) ^ 2) ∧
      (¬ Summable γ → Tendsto (fun n ↦ N (gradient f (x n))) atTop (𝓝 0)) := by
  have hf_bdd : BddBelow (Set.range (fun n ↦ f (x n))) := by
    refine ((hC_bdd.isCompact_closure.image hf.continuous).bddBelow).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨x n, subset_closure (hx_mem n), rfl⟩
  obtain ⟨htend_f, hsum_N⟩ :=
    h.converges hc hα0 hα1 hf hN hγ_pos hγ_tendsto hC hγ_sum hx_mem hf_bdd hx_gd
  exact ⟨htend_f, hsum_N,
    gradient_norm_tendsto_zero_of_bounded hf hN hC_bdd hγ_pos hx_mem hx_gd hsum_N⟩

/-- Reformulation of `Optimization.HasOneSidedHolderGrad.bounded_tendsto_zero` expressing the
vanishing of `N (gradient f (x n))` via `IsBoundedUnder (· ≤ ·)` and `Filter.limsup = 0`. -/
theorem HasOneSidedHolderGrad.bounded_converges [FiniteDimensional ℝ E]
    {α c : ℝ} {f : E → ℝ} {N : Seminorm ℝ E} {C : Set E} {γ : ℕ → ℝ} {x : ℕ → E}
    (h : HasOneSidedHolderGrad α c f (gradient f) N C)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : ContDiff ℝ 1 f) (hN : N.IsDefinite)
    (hγ_pos : ∀ n, 0 < γ n) (hγ_tendsto : Tendsto γ atTop (𝓝 0))
    (hC : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    (hγ_sum : α < 1 → Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))))
    (hx_mem : ∀ n, x n ∈ C)
    (hx_gd : IsGradientDescentSeq f γ x) :
    (∃ L : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient f (x n)) ^ 2) ∧
      (¬ Summable γ →
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ N (gradient f (x n))) ∧
          Filter.limsup (fun n ↦ N (gradient f (x n))) atTop = 0) := by
  obtain ⟨htend, hsum, hzero⟩ := h.bounded_tendsto_zero hc hα0 hα1 hf hN hγ_pos hγ_tendsto
    hC hC_bdd hγ_sum hx_mem hx_gd
  refine ⟨htend, hsum, fun hdiv ↦ ?_⟩
  exact (tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero
    (Eventually.of_forall fun n ↦ apply_nonneg N (gradient f (x n)))).mp (hzero hdiv)

end MainTheorems

section Witness

/-- Non-degenerate witness on `ℝ` (`f u = (1 / 2) u ^ 2`, `γ n = 1 / (n + 2)`) satisfying all
hypotheses of the one-sided Hölder gradient descent convergence theorems. -/
theorem exists_hasOneSidedHolderGrad_descent_witness :
    ∃ (f : ℝ → ℝ) (N : Seminorm ℝ ℝ) (C : Set ℝ) (γ : ℕ → ℝ) (x : ℕ → ℝ),
      (∀ u, f u = (1 / 2 : ℝ) * u ^ 2) ∧
      (∀ n, γ n = 1 / ((n : ℝ) + 2)) ∧
      HasOneSidedHolderGrad 1 1 f (gradient f) N C ∧
      ContDiff ℝ 1 f ∧
      N.IsDefinite ∧
      Convex ℝ C ∧
      Bornology.IsBounded C ∧
      (∀ n, 0 < γ n) ∧
      Tendsto γ atTop (𝓝 0) ∧
      ¬ Summable γ ∧
      (∀ n, x n ∈ C) ∧
      BddBelow (Set.range (fun n ↦ f (x n))) ∧
      IsGradientDescentSeq f γ x ∧
      x 0 ≠ 0 := by
  let f : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
  let N : Seminorm ℝ ℝ := normSeminorm ℝ ℝ
  let C : Set ℝ := Set.Icc (-1) 1
  let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let x : ℕ → ℝ := Nat.rec 1 (fun n xn ↦ xn - γ n * xn)
  have hf_fderiv : ∀ u : ℝ, HasFDerivAt f (innerSL ℝ u) u := by
    intro u
    have hd : HasDerivAt f u u := by
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
      convert h2 using 1; ring
    convert hd.hasFDerivAt using 1
    ext; simp [innerSL_apply_apply]
  have hgrad : ∀ u : ℝ, gradient f u = u := fun u ↦ by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    convert hf_fderiv u using 1
    ext; simp
  have hx_mem : ∀ n : ℕ, x n ∈ C := by
    intro n
    induction n with
    | zero => dsimp [x]; exact ⟨by norm_num, le_rfl⟩
    | succ n ih =>
      have hγ_nn : 0 ≤ γ n := by dsimp [γ]; positivity
      have hγ_le : γ n ≤ 1 := by
        dsimp [γ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hstep : x (n + 1) = (1 - γ n) * x n := by dsimp [x]; ring
      rw [hstep]
      refine ⟨?_, ?_⟩
      · nlinarith [ih.1, ih.2]
      · nlinarith [ih.1, ih.2]
  have hγ_tendsto : Tendsto γ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have hγ_not_sum : ¬ Summable γ := by
    intro hsum
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) := by
      simpa [γ, Nat.cast_add] using hsum
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hshift)
  refine ⟨f, N, C, γ, x, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, hγ_tendsto,
    hγ_not_sum, hx_mem, ?_, ?_, one_ne_zero⟩
  · refine ⟨zero_le_one, le_rfl, zero_le_one, fun u _ ↦ ?_, fun u _ v _ ↦ ?_⟩
    · rw [hgrad u]; exact hf_fderiv u
    · rw [(hf_fderiv u).fderiv, (hf_fderiv v).fderiv]
      simp only [sub_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, N,
        coe_normSeminorm, Real.norm_eq_abs, one_mul]
      have h11 : (1 + (1 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h11, Real.rpow_natCast, sq_abs]
      nlinarith
  · dsimp [f]; fun_prop
  · exact Seminorm.isDefinite_normSeminorm ℝ ℝ
  · exact convex_Icc (-1) 1
  · exact Metric.isBounded_Icc (-1) 1
  · intro n; dsimp [γ]; positivity
  · exact ⟨0, by rintro _ ⟨n, rfl⟩; dsimp [f]; positivity⟩
  · intro n; rw [hgrad (x n), smul_eq_mul]

end Witness

end Optimization
