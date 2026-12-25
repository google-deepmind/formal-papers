/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Analytic.ExtractZeros
public import TauCeti.Analysis.Analytic.IsolatedZeros
public import TauCeti.Analysis.Complex.BranchLogRoot

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Borel–Carathéodory, Blaschke-product Landau estimates, and Ingham concentric-circle bounds

This module establishes the complex-analytic tools behind classical zero-free region and
logarithmic-derivative estimates for analytic `L`-functions:

* Shifted Borel–Carathéodory bounds, sharp Cauchy derivative estimates, zero-free-ball
  logarithmic-derivative bounds, and iterative ratio chaining on open disks
  (`borelCaratheodory_sub_ball`, `borelCaratheodory_ball`, `borelCaratheodory_deriv_ball_sharp`,
  `borelCaratheodory_deriv_ball`, `borelCaratheodory_logDeriv_ball_sharp`,
  `borelCaratheodory_ratio_chain_ball`).
* Finiteness of zeros in a closed subdisk (`finite_zeros_closedBall_of_differentiableOn`) and
  Landau's logarithmic-derivative lemma via finite Blaschke products (`landau_logDeriv_ball`,
  `landau_neg_re_logDeriv_center_closedBall`), together with explicit right-half-plane
  specializations (`landau_neg_re_logDeriv_le_of_no_zeros_right`,
  `landau_neg_re_logDeriv_le_sub_inv_of_zero`).
* Simple connectivity of zero-free regions `Ω(η, T₀)` (`zeroFreeDomain`,
  `isOpen_zeroFreeDomain`, `isSimplyConnected_zeroFreeDomain`), global holomorphic logarithms
  matching a given logarithm on `{s | 1 < s.re}` (`exists_holomorphicLog_zeroFreeDomain`), and
  concentric-circle Borel–Carathéodory bounds (`inghamCenter`, `inghamCircle₁`, `inghamCircle₂`,
  `mem_closedBall_inghamCenter_of_re_mem`, `ingham_borelCaratheodory_estimates`).

## Main declarations

* `HeckeAnalytic.borelCaratheodory_sub_ball`
* `HeckeAnalytic.borelCaratheodory_ball`
* `HeckeAnalytic.borelCaratheodory_deriv_ball_sharp`
* `HeckeAnalytic.borelCaratheodory_deriv_ball`
* `HeckeAnalytic.borelCaratheodory_logDeriv_ball_sharp`
* `HeckeAnalytic.borelCaratheodory_ratio_chain_ball`
* `HeckeAnalytic.finite_zeros_closedBall_of_differentiableOn`
* `HeckeAnalytic.landau_logDeriv_ball`
* `HeckeAnalytic.landau_neg_re_logDeriv_center_closedBall`
* `HeckeAnalytic.landau_neg_re_logDeriv_le_of_no_zeros_right`
* `HeckeAnalytic.landau_neg_re_logDeriv_le_sub_inv_of_zero`
* `HeckeAnalytic.zeroFreeDomain`
* `HeckeAnalytic.isOpen_zeroFreeDomain`
* `HeckeAnalytic.isSimplyConnected_zeroFreeDomain`
* `HeckeAnalytic.exists_holomorphicLog_zeroFreeDomain`
* `HeckeAnalytic.inghamCenter`
* `HeckeAnalytic.inghamCircle₁`
* `HeckeAnalytic.inghamCircle₂`
* `HeckeAnalytic.mem_closedBall_inghamCenter_of_re_mem`
* `HeckeAnalytic.ingham_borelCaratheodory_estimates`
-/

namespace HeckeAnalytic

open Complex Metric Set Filter Topology

public noncomputable section

/-! ### Shifted Borel–Carathéodory estimates on general disks -/

/-- Shifted Borel–Carathéodory increment bound on a general disk: if `f` is holomorphic on
`ball s₀ R` with `Re (f z) ≤ M` there, then on `closedBall s₀ r` (`0 ≤ r < R`) we have
`‖f z - f s₀‖ ≤ 2 * r / (R - r) * (M - (f s₀).re)`. -/
theorem borelCaratheodory_sub_ball {f : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball s₀ R))
    (hre : ∀ z ∈ Metric.ball s₀ R, (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖f z - f s₀‖ ≤ 2 * r / (R - r) * (M - (f s₀).re) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hRsub : 0 < R - r := sub_pos.mpr hrR
  have hs₀ : s₀ ∈ Metric.ball s₀ R := Metric.mem_ball_self hR
  have hM0 : 0 ≤ M - (f s₀).re := sub_nonneg.mpr (hre s₀ hs₀)
  set g : ℂ → ℂ := fun w ↦ f (s₀ + w) - f s₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    refine (hf.comp (differentiableOn_const s₀ |>.add differentiableOn_id) ?_).sub_const _
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  have hw_le : ‖z - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hw_mem : z - s₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw_le hrR
  have hRw : 0 < R - ‖z - s₀‖ := sub_pos.mpr (lt_of_le_of_lt hw_le hrR)
  have hval : g (z - s₀) = f z - f s₀ := by simp [g]
  rw [← hval]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε * (R - r) / (2 * R)
  have hδ : 0 < δ := by positivity
  set M' : ℝ := M - (f s₀).re + δ
  have hM' : 0 < M' := by linarith
  have hmaps : Set.MapsTo g (Metric.ball 0 R) {w | w.re ≤ M'} := by
    intro w hw
    have hsw : s₀ + w ∈ Metric.ball s₀ R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hrew := hre (s₀ + w) hsw
    simp only [Set.mem_ofPred_eq, g, Complex.sub_re, M']
    linarith
  have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hw_mem hg0
  have hratio : ‖z - s₀‖ / (R - ‖z - s₀‖) ≤ r / (R - r) := by
    rw [div_le_div_iff₀ hRw hRsub]
    nlinarith
  have hbc' : ‖g (z - s₀)‖ ≤ 2 * r / (R - r) * M' := by
    calc ‖g (z - s₀)‖
        ≤ 2 * M' * ‖z - s₀‖ / (R - ‖z - s₀‖) := hbc
      _ = 2 * M' * (‖z - s₀‖ / (R - ‖z - s₀‖)) := by ring
      _ ≤ 2 * M' * (r / (R - r)) := by gcongr
      _ = 2 * r / (R - r) * M' := by ring
  have hδterm : 2 * r / (R - r) * δ ≤ ε := by
    have h1 : 2 * r / (R - r) * δ = (r / R) * ε := by
      dsimp [δ]
      field_simp [hR.ne', hRsub.ne']
    rw [h1]
    have hrR_le : r / R ≤ 1 := (div_le_one hR).mpr hrR.le
    nlinarith
  calc ‖g (z - s₀)‖
      ≤ 2 * r / (R - r) * (M - (f s₀).re + δ) := hbc'
    _ = 2 * r / (R - r) * (M - (f s₀).re) + 2 * r / (R - r) * δ := by ring
    _ ≤ 2 * r / (R - r) * (M - (f s₀).re) + ε := by linarith

/-- Shifted Borel–Carathéodory modulus bound on a general disk: if `f` is holomorphic on
`ball s₀ R` with `Re (f z) ≤ M` there, then on `closedBall s₀ r` (`0 ≤ r < R`) we have
`‖f z‖ ≤ 2 * r / (R - r) * M + (R + r) / (R - r) * ‖f s₀‖`. -/
theorem borelCaratheodory_ball {f : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball s₀ R))
    (hre : ∀ z ∈ Metric.ball s₀ R, (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖f z‖ ≤ 2 * r / (R - r) * M + (R + r) / (R - r) * ‖f s₀‖ := by
  have hRsub : 0 < R - r := sub_pos.mpr hrR
  have hsub := borelCaratheodory_sub_ball hr hrR hf hre hz
  have hre_le : -(f s₀).re ≤ ‖f s₀‖ := by
    have := Complex.abs_re_le_norm (f s₀)
    linarith [neg_le_abs (f s₀).re]
  have hcoeff : 0 ≤ 2 * r / (R - r) := by positivity
  calc ‖f z‖
      ≤ ‖f z - f s₀‖ + ‖f s₀‖ := norm_le_norm_sub_add (f z) (f s₀)
    _ ≤ 2 * r / (R - r) * (M - (f s₀).re) + ‖f s₀‖ := by linarith
    _ ≤ 2 * r / (R - r) * (M + ‖f s₀‖) + ‖f s₀‖ := by
        have : M - (f s₀).re ≤ M + ‖f s₀‖ := by linarith
        nlinarith
    _ = 2 * r / (R - r) * M + (R + r) / (R - r) * ‖f s₀‖ := by
        field_simp [hRsub.ne']
        ring

/-- Sharp Borel–Carathéodory derivative bound on a general disk: if `f` is holomorphic on
`ball s₀ R` with `Re (f z) ≤ M` there, then on `closedBall s₀ r` (`0 ≤ r < R`) we have
`‖deriv f z‖ ≤ 4 * (R + r) / (R - r) ^ 2 * (M - (f s₀).re)`. -/
theorem borelCaratheodory_deriv_ball_sharp {f : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball s₀ R))
    (hre : ∀ z ∈ Metric.ball s₀ R, (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖deriv f z‖ ≤ 4 * (R + r) / (R - r) ^ 2 * (M - (f s₀).re) := by
  have hRsub : 0 < R - r := sub_pos.mpr hrR
  set ρ : ℝ := (R - r) / 2
  set r' : ℝ := (R + r) / 2
  have hρ : 0 < ρ := half_pos hRsub
  have hr'0 : 0 ≤ r' := by dsimp [r']; linarith
  have hr'R : r' < R := by dsimp [r']; linarith
  have hsub_cb : Metric.closedBall z ρ ⊆ Metric.closedBall s₀ r' := by
    intro w hw
    rw [Metric.mem_closedBall] at hw hz ⊢
    calc dist w s₀ ≤ dist w z + dist z s₀ := dist_triangle w z s₀
      _ ≤ ρ + r := add_le_add hw hz
      _ = r' := by dsimp [ρ, r']; ring
  have hsub_ball : Metric.closedBall z ρ ⊆ Metric.ball s₀ R :=
    hsub_cb.trans (Metric.closedBall_subset_ball hr'R)
  have hg_diff : DifferentiableOn ℂ (fun w ↦ f w - f s₀) (Metric.ball s₀ R) := hf.sub_const _
  have hg_cl : DiffContOnCl ℂ (fun w ↦ f w - f s₀) (Metric.ball z ρ) :=
    hg_diff.diffContOnCl_ball hsub_ball
  have hbound : ∀ w ∈ Metric.sphere z ρ,
      ‖f w - f s₀‖ ≤ 2 * r' / (R - r') * (M - (f s₀).re) := fun w hw ↦
    borelCaratheodory_sub_ball hr'0 hr'R hf hre (hsub_cb (Metric.sphere_subset_closedBall hw))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hg_cl hbound
  have hderiv_eq : deriv (fun w ↦ f w - f s₀) z = deriv f z := deriv_sub_const (f s₀)
  rw [hderiv_eq] at hcauchy
  have hRr' : R - r' = ρ := by dsimp [ρ, r']; ring
  have hstep : 2 * r' / (R - r') * (M - (f s₀).re) / ρ =
      4 * (R + r) / (R - r) ^ 2 * (M - (f s₀).re) := by
    rw [hRr']
    dsimp [ρ, r']
    field_simp [hRsub.ne']
    ring
  rwa [hstep] at hcauchy

/-- Borel–Carathéodory derivative bound on a general disk: if `f` is holomorphic on `ball s₀ R`
with `Re (f z) ≤ M` there, then on `closedBall s₀ r` (`0 ≤ r < R`) we have
`‖deriv f z‖ ≤ 8 * R / (R - r) ^ 2 * (M - (f s₀).re)`. -/
theorem borelCaratheodory_deriv_ball {f : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball s₀ R))
    (hre : ∀ z ∈ Metric.ball s₀ R, (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖deriv f z‖ ≤ 8 * R / (R - r) ^ 2 * (M - (f s₀).re) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hM0 : 0 ≤ M - (f s₀).re := sub_nonneg.mpr (hre s₀ (Metric.mem_ball_self hR))
  have hle : 4 * (R + r) / (R - r) ^ 2 ≤ 8 * R / (R - r) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  exact (borelCaratheodory_deriv_ball_sharp hr hrR hf hre hz).trans
    (mul_le_mul_of_nonneg_right hle hM0)

/-- Sharp Borel–Carathéodory logarithmic-derivative bound on concentric disks: if `g` is
holomorphic and nowhere vanishing on `ball s₀ R` with `Real.log ‖g z‖ ≤ U` there and
`V ≤ Real.log ‖g s₀‖`, then on `closedBall s₀ r` (`0 ≤ r < R`) we have
`‖logDeriv g z‖ ≤ 4 * (R + r) / (R - r) ^ 2 * (U - V)`. -/
theorem borelCaratheodory_logDeriv_ball_sharp {g : ℂ → ℂ} {s₀ : ℂ} {R r U V : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hg : DifferentiableOn ℂ g (Metric.ball s₀ R))
    (hne : ∀ z ∈ Metric.ball s₀ R, g z ≠ 0)
    (hU : ∀ z ∈ Metric.ball s₀ R, Real.log ‖g z‖ ≤ U)
    (hV : V ≤ Real.log ‖g s₀‖)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖logDeriv g z‖ ≤ 4 * (R + r) / (R - r) ^ 2 * (U - V) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hsc : IsSimplyConnected (Metric.ball s₀ R) := by
    have : ContractibleSpace (Metric.ball s₀ R) := Metric.contractibleSpace_ball hR
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball hg
    (by rintro ⟨w, hw, hw0⟩; exact hne w hw hw0)
  have hL_re (w : ℂ) (hw : w ∈ Metric.ball s₀ R) : (L w).re = Real.log ‖g w‖ := by
    have h1 : Real.exp (L w).re = ‖g w‖ := by
      rw [← Complex.norm_exp, show Complex.exp (L w) = g w from hLeq hw]
    rw [← h1, Real.log_exp]
  have hz_ball : z ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball hrR hz
  have hderiv : deriv L z = logDeriv g z :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp Metric.isOpen_ball hLd hLeq hz_ball
  have hbc := borelCaratheodory_deriv_ball_sharp hr hrR hLd
    (fun w hw ↦ by rw [hL_re w hw]; exact hU w hw) hz
  rw [hderiv, hL_re s₀ (Metric.mem_ball_self hR)] at hbc
  exact hbc.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hV U) (by positivity))

/-- Iterative Borel–Carathéodory ratio chaining along a sequence of overlapping disks of radius `r`
with step size `≤ r / 2`: if `F` is holomorphic, nonvanishing, and bounded by `U` on each
`ball (c j) r`, and `U / ‖F (c 0)‖ ≤ M₀` with `2 ≤ M₀`, then `U / ‖F (c k)‖ ≤ M₀ ^ (3 ^ k)`. -/
theorem borelCaratheodory_ratio_chain_ball {F : ℂ → ℂ} {r U : ℝ} (hr : 0 < r) (hU : 0 < U)
    {k : ℕ} {c : ℕ → ℂ} {M₀ : ℝ} (hM₀ : 2 ≤ M₀)
    (hdiff : ∀ j ≤ k, DifferentiableOn ℂ F (Metric.ball (c j) r))
    (hF : ∀ j ≤ k, ∀ z ∈ Metric.ball (c j) r, F z ≠ 0 ∧ ‖F z‖ ≤ U)
    (hstep : ∀ j < k, c (j + 1) ∈ Metric.closedBall (c j) (r / 2))
    (hbase : U / ‖F (c 0)‖ ≤ M₀) :
    U / ‖F (c k)‖ ≤ M₀ ^ (3 ^ k) := by
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have hMk : U / ‖F (c k)‖ ≤ M₀ ^ (3 ^ k) :=
      ih (fun j hj ↦ hdiff j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hF j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    set Mk : ℝ := M₀ ^ (3 ^ k)
    have hMk_ge2 : 2 ≤ Mk :=
      hM₀.trans (le_self_pow₀ (by linarith) (pow_ne_zero k (by norm_num)))
    have hsc : IsSimplyConnected (Metric.ball (c k) r) := by
      have : ContractibleSpace (Metric.ball (c k) r) := Metric.contractibleSpace_ball hr
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball
      (hdiff k (Nat.le_succ k)) (by rintro ⟨w, hw, hw0⟩; exact (hF k (Nat.le_succ k) w hw).1 hw0)
    have hL_re (w : ℂ) (hw : w ∈ Metric.ball (c k) r) : (L w).re = Real.log ‖F w‖ := by
      have h1 : Real.exp (L w).re = ‖F w‖ := by
        rw [← Complex.norm_exp, show Complex.exp (L w) = F w from hLeq hw]
      rw [← h1, Real.log_exp]
    have hFck_ne : F (c k) ≠ 0 := (hF k (Nat.le_succ k) (c k) (Metric.mem_ball_self hr)).1
    have hFck_pos : 0 < ‖F (c k)‖ := norm_pos_iff.mpr hFck_ne
    have hL_le : ∀ w ∈ Metric.ball (c k) r, (L w).re ≤ Real.log U := fun w hw ↦ by
      rw [hL_re w hw]
      exact Real.log_le_log (norm_pos_iff.mpr (hF k (Nat.le_succ k) w hw).1)
        (hF k (Nat.le_succ k) w hw).2
    have hbc := borelCaratheodory_sub_ball (r := r / 2) (R := r) (M := Real.log U)
      (by positivity) (by linarith) hLd hL_le (hstep k (Nat.lt_succ_self k))
    have hcoeff : 2 * (r / 2) / (r - r / 2) = 2 := by field_simp [hr.ne']; ring
    rw [hcoeff, hL_re (c k) (Metric.mem_ball_self hr), ← Real.log_div hU.ne' hFck_pos.ne'] at hbc
    have hlog_le : Real.log (U / ‖F (c k)‖) ≤ Real.log Mk :=
      Real.log_le_log (div_pos hU hFck_pos) hMk
    have hmem_next : c (k + 1) ∈ Metric.ball (c k) r :=
      Metric.closedBall_subset_ball (by linarith) (hstep k (Nat.lt_succ_self k))
    have hnext_pos : 0 < ‖F (c (k + 1))‖ :=
      norm_pos_iff.mpr (hF k (Nat.le_succ k) _ hmem_next).1
    have hratio_step : ‖F (c k)‖ / ‖F (c (k + 1))‖ ≤ Mk ^ 2 := by
      have hre_diff : Real.log (‖F (c k)‖ / ‖F (c (k + 1))‖) ≤ 2 * Real.log Mk := by
        rw [Real.log_div hFck_pos.ne' hnext_pos.ne',
          ← hL_re (c k) (Metric.mem_ball_self hr), ← hL_re (c (k + 1)) hmem_next, ← Complex.sub_re]
        calc (L (c k) - L (c (k + 1))).re
            ≤ ‖L (c k) - L (c (k + 1))‖ := Complex.re_le_norm _
          _ = ‖L (c (k + 1)) - L (c k)‖ := norm_sub_rev _ _
          _ ≤ 2 * Real.log (U / ‖F (c k)‖) := hbc
          _ ≤ 2 * Real.log Mk := by linarith
      rw [← Real.exp_log (div_pos hFck_pos hnext_pos),
        show Mk ^ 2 = Real.exp (2 * Real.log Mk) by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_two]]
      exact Real.exp_le_exp.mpr hre_diff
    have hpow_eq : M₀ ^ (3 ^ (k + 1)) = Mk * Mk ^ 2 := by
      dsimp only [Mk]; rw [← pow_succ', pow_succ, pow_mul, pow_succ]
    rw [hpow_eq]
    calc U / ‖F (c (k + 1))‖ = (U / ‖F (c k)‖) * (‖F (c k)‖ / ‖F (c (k + 1))‖) := by
          field_simp [hFck_pos.ne']
      _ ≤ Mk * Mk ^ 2 := mul_le_mul hMk hratio_step (by positivity) (by positivity)

/-! ### Landau's logarithmic-derivative lemma via finite Blaschke products -/

/-- A function holomorphic on `ball s₁ R` and nonzero at `s₁` has only finitely many zeros in
every closed subdisk `closedBall s₁ r₂` (`r₂ < R`). -/
theorem finite_zeros_closedBall_of_differentiableOn {f : ℂ → ℂ} {s₁ : ℂ} {r₂ R : ℝ}
    (hr₂R : r₂ < R) (hf : DifferentiableOn ℂ f (Metric.ball s₁ R)) (hf1 : f s₁ ≠ 0) :
    {ρ ∈ Metric.closedBall s₁ r₂ | f ρ = 0}.Finite := by
  by_cases hR : 0 < R
  · exact (hf.analyticOnNhd Metric.isOpen_ball).finite_setOf_mem_and_eq_zero_of_isCompact
      (convex_ball s₁ R).isPreconnected (Metric.mem_ball_self hR) hf1
      (isCompact_closedBall s₁ r₂) (Metric.closedBall_subset_ball hr₂R)
  · have hr₂ : r₂ < 0 := lt_of_lt_of_le hr₂R (not_lt.mp hR)
    have hemp : Metric.closedBall s₁ r₂ = ∅ := Metric.closedBall_eq_empty.mpr hr₂
    simp [hemp]

/-- Single Blaschke factor on the disk `ball s₁ R'` with zero at `ρ`. -/
private def blaschkeFactor (s₁ ρ : ℂ) (R' : ℝ) (z : ℂ) : ℂ :=
  (R' : ℂ) * (z - ρ) / ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁))

private lemma blaschke_denom_ne_zero {s₁ ρ z : ℂ} {R' : ℝ}
    (hprod : ‖ρ - s₁‖ * ‖z - s₁‖ < R' ^ 2) :
    (R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁) ≠ 0 := by
  intro h
  have heq : (R' : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₁) * (z - s₁) := sub_eq_zero.mp h
  have hnorm : ‖(R' : ℂ) ^ 2‖ = ‖starRingEnd ℂ (ρ - s₁) * (z - s₁)‖ := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul,
    RCLike.norm_conj] at hnorm
  linarith

private lemma norm_blaschkeFactor_eq_one_of_mem_sphere {s₁ ρ z : ℂ} {R' : ℝ}
    (hR' : 0 < R') (hρ : ‖ρ - s₁‖ < R') (hz : z ∈ Metric.sphere s₁ R') :
    ‖blaschkeFactor s₁ ρ R' z‖ = 1 := by
  set w : ℂ := z - s₁
  set a : ℂ := ρ - s₁
  have hw : ‖w‖ = R' := by simpa [w, Metric.mem_sphere, dist_eq_norm] using hz
  have hww : (R' : ℂ) ^ 2 = w * starRingEnd ℂ w := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_cast
  have hden_eq : (R' : ℂ) ^ 2 - starRingEnd ℂ a * w = w * starRingEnd ℂ (w - a) := by
    rw [hww, map_sub (starRingEnd ℂ) w a, mul_sub]
    ring
  have hnum_eq : z - ρ = w - a := by dsimp [w, a]; ring
  rw [blaschkeFactor, hnum_eq, hden_eq, norm_div, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR', hw, RCLike.norm_conj]
  have hwa : w - a ≠ 0 := by
    intro h0
    have hwa_eq : w = a := sub_eq_zero.mp h0
    rw [hwa_eq] at hw
    linarith
  exact div_self (mul_ne_zero hR'.ne' (norm_ne_zero_iff.mpr hwa))

private lemma norm_blaschkeFactor_at_center {s₁ ρ : ℂ} {R' : ℝ} (hR' : 0 < R') :
    ‖blaschkeFactor s₁ ρ R' s₁‖ = ‖ρ - s₁‖ / R' := by
  simp only [blaschkeFactor, sub_self, mul_zero, sub_zero, norm_div, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR', norm_sub_rev]
  field_simp [hR'.ne']

private lemma differentiableAt_blaschkeFactor {s₁ ρ z : ℂ} {R' : ℝ}
    (hprod : ‖ρ - s₁‖ * ‖z - s₁‖ < R' ^ 2) :
    DifferentiableAt ℂ (blaschkeFactor s₁ ρ R') z := by
  unfold blaschkeFactor
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (R' : ℂ) * (w - ρ)) z :=
    (differentiableAt_id.sub (differentiableAt_const ρ)).const_mul _
  have hden : DifferentiableAt ℂ
      (fun w : ℂ ↦ (R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (w - s₁)) z :=
    (differentiableAt_const _).sub
      ((differentiableAt_id.sub (differentiableAt_const s₁)).const_mul _)
  exact hnum.div hden (blaschke_denom_ne_zero hprod)

private lemma logDeriv_blaschkeFactor {s₁ ρ z : ℂ} {R' : ℝ}
    (hR' : 0 < R') (hzρ : z ≠ ρ) (hprod : ‖ρ - s₁‖ * ‖z - s₁‖ < R' ^ 2) :
    logDeriv (blaschkeFactor s₁ ρ R') z =
      (z - ρ)⁻¹ +
        starRingEnd ℂ (ρ - s₁) / ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)) := by
  set c : ℂ := starRingEnd ℂ (ρ - s₁)
  set D : ℂ → ℂ := fun w ↦ (R' : ℂ) ^ 2 - c * (w - s₁)
  have hDne : D z ≠ 0 := blaschke_denom_ne_zero hprod
  have hnum_hd : HasDerivAt (fun w : ℂ ↦ (R' : ℂ) * (w - ρ)) (R' : ℂ) z := by
    simpa using ((hasDerivAt_id z).sub_const ρ).const_mul (R' : ℂ)
  have hden_hd : HasDerivAt D (-c) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ c * (w - s₁)) c z := by
      simpa using ((hasDerivAt_id z).sub_const s₁).const_mul c
    simpa [D] using h1.const_sub ((R' : ℂ) ^ 2)
  have hdiv_hd : HasDerivAt (blaschkeFactor s₁ ρ R')
      (((R' : ℂ) * D z - (R' : ℂ) * (z - ρ) * (-c)) / (D z) ^ 2) z :=
    hnum_hd.div hden_hd hDne
  rw [logDeriv_apply, hdiv_hd.deriv]
  simp only [blaschkeFactor, D, c] at hDne ⊢
  have hR'c : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR'.ne'
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  field_simp [hDne, hR'c, hzρ']
  ring

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, F i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hfun : (fun w ↦ ∏ i ∈ insert a s, F i w) =
        fun w ↦ F a w * ∏ i ∈ s, F i w := funext fun w ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hprod_nn (hfa.trans hga)

private lemma logDeriv_finset_prod_pow {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    {m : ι → ℕ} {z : ℂ} (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) z)
    (hFne : ∀ i ∈ s, F i z ≠ 0) :
    logDeriv (fun w ↦ ∏ i ∈ s, F i w ^ m i) z = ∑ i ∈ s, (m i : ℂ) * logDeriv (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [logDeriv_apply]
  | insert a s ha ih =>
    have hfun : (fun w ↦ ∏ i ∈ insert a s, F i w ^ m i) =
        (fun w ↦ F a w ^ m a) * (fun w ↦ ∏ i ∈ s, F i w ^ m i) := by
      ext w
      simp [Finset.prod_insert ha]
    have hFa : DifferentiableAt ℂ (F a) z := hF a (Finset.mem_insert_self a s)
    have hFane : F a z ≠ 0 := hFne a (Finset.mem_insert_self a s)
    have hprod_d : DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, F i w ^ m i) z :=
      differentiableAt_finset_prod s (fun i w ↦ F i w ^ m i) z fun i hi ↦
        (hF i (Finset.mem_insert_of_mem hi)).pow (m i)
    have hprod_ne : (∏ i ∈ s, F i z ^ m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        pow_ne_zero (m i) (hFne i (Finset.mem_insert_of_mem hi))
    have hpow_hd : HasDerivAt (fun w ↦ F a w ^ m a)
        ((m a : ℂ) * F a z ^ (m a - 1) * deriv (F a) z) z :=
      hFa.hasDerivAt.pow (m a)
    have hpow_ld : logDeriv (fun w ↦ F a w ^ m a) z = (m a : ℂ) * logDeriv (F a) z := by
      rw [logDeriv_apply, hpow_hd.deriv, logDeriv_apply]
      cases hm : m a with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one, pow_succ]
        have hpk : F a z ^ k ≠ 0 := pow_ne_zero k hFane
        field_simp [hFane, hpk]
    have hpow_ne : F a z ^ m a ≠ 0 := pow_ne_zero (m a) hFane
    have hmul_ld := logDeriv_mul (f := fun w ↦ F a w ^ m a)
      (g := fun w ↦ ∏ i ∈ s, F i w ^ m i) z hpow_ne hprod_ne (hFa.pow (m a)) hprod_d
    rw [hfun, hmul_ld, hpow_ld, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hFne i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

/-- Helper: if `f` is holomorphic on `ball s₁ R` and nonzero at `s₁`, then `analyticOrderAt f w`
is finite at every `w ∈ ball s₁ R`. -/
private lemma analyticOrderAt_ne_top_on_ball {f : ℂ → ℂ} {s₁ w : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball s₁ R)) (hf1 : f s₁ ≠ 0) (hw : w ∈ Metric.ball s₁ R) :
    analyticOrderAt f w ≠ ⊤ := by
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hw)
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball s₁ R) := hf.analyticOnNhd Metric.isOpen_ball
  intro htop
  have hcod : ∀ᶠ u in Filter.codiscreteWithin (Metric.ball s₁ R), f u ≠ 0 :=
    (hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball s₁ R).isPreconnected).resolve_left fun h0 ↦ hf1 (h0 (Metric.mem_ball_self hR))
  have hne_nhds : ∀ᶠ u in 𝓝[≠] w, u ∈ Metric.ball s₁ R → f u ≠ 0 :=
    (eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hcod) w hw
  have hmem_nhds : ∀ᶠ u in 𝓝[≠] w, u ∈ Metric.ball s₁ R :=
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw)
  have h0' : ∀ᶠ u in 𝓝[≠] w, f u = 0 := nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp htop)
  exact ((hne_nhds.and hmem_nhds).and h0').exists.elim fun _ hu ↦ hu.1.1 hu.1.2 hu.2

/-- Factor out all zeros (counted with multiplicity) of `f` in `closedBall s₁ r₂`, producing a
holomorphic quotient `g` on `ball s₁ R` that is nonvanishing on `closedBall s₁ r₂`. -/
private lemma landau_zeroFree_quotient {f : ℂ → ℂ} {s₁ : ℂ} {r₂ R : ℝ}
    (hr₂R : r₂ < R) (hf : DifferentiableOn ℂ f (Metric.ball s₁ R)) (hf1 : f s₁ ≠ 0) :
    let Z : Finset ℂ := (finite_zeros_closedBall_of_differentiableOn hr₂R hf hf1).toFinset
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball s₁ R) ∧
      (∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z) ∧
      (∀ w ∈ Metric.closedBall s₁ r₂, g w ≠ 0) := by
  classical
  set Z : Finset ℂ := (finite_zeros_closedBall_of_differentiableOn hr₂R hf hf1).toFinset
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt f ρ
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball s₁ R) := hf.analyticOnNhd Metric.isOpen_ball
  have hord_ne_top : ∀ w ∈ Metric.ball s₁ R, analyticOrderAt f w ≠ ⊤ := fun w hw ↦
    analyticOrderAt_ne_top_on_ball hf hf1 hw
  have hmk : ∀ ρ ∈ Z, (m ρ : ℕ∞) ≤ analyticOrderAt f ρ := fun ρ hρ ↦ by
    have hρball : ρ ∈ Metric.ball s₁ R :=
      Metric.closedBall_subset_ball hr₂R ((Set.Finite.mem_toFinset _).mp hρ).1
    rw [Nat.cast_analyticOrderNatAt (hord_ne_top ρ hρball)]
  obtain ⟨g, hg_an, hfg⟩ := hf_an.exists_eq_prod_pow_smul Z m hmk
  refine ⟨g, hg_an, fun z ↦ by simpa [smul_eq_mul] using hfg z, fun w hw hgw ↦ ?_⟩
  have hw_ball : w ∈ Metric.ball s₁ R := Metric.closedBall_subset_ball hr₂R hw
  have hfw : f w = 0 := by simp [hfg w, hgw]
  have hwZ : w ∈ Z := (Set.Finite.mem_toFinset _).mpr ⟨hw, hfw⟩
  have hprod_eq : (fun u ↦ ∏ ρ ∈ Z, (u - ρ) ^ m ρ) = ∏ ρ ∈ Z, fun u ↦ (u - ρ) ^ m ρ := by
    ext u; simp [Finset.prod_apply]
  have hprod_an : AnalyticAt ℂ (fun u ↦ ∏ ρ ∈ Z, (u - ρ) ^ m ρ) w := by
    rw [hprod_eq]
    exact Finset.analyticAt_prod Z fun ρ _ ↦ (analyticAt_id.sub analyticAt_const).pow (m ρ)
  have hprod_ord : analyticOrderAt (fun u ↦ ∏ ρ ∈ Z, (u - ρ) ^ m ρ) w = (m w : ℕ∞) := by
    rw [hprod_eq, TauCeti.analyticOrderAt_prod fun ρ _ ↦
      (analyticAt_id.sub analyticAt_const).pow (m ρ)]
    rw [Finset.sum_eq_single w]
    · exact analyticOrderAt_centeredMonomial
    · intro ρ _ hρw
      exact analyticOrderAt_eq_zero.mpr
        (.inr (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hρw))))
    · intro hnot; exact absurd hwZ hnot
  have hg_ord_ne_zero : analyticOrderAt g w ≠ 0 :=
    (hg_an w hw_ball).analyticOrderAt_ne_zero.mpr hgw
  have hf_eq_mul : f = (fun u ↦ ∏ ρ ∈ Z, (u - ρ) ^ m ρ) * g := funext fun u ↦ by
    simpa [smul_eq_mul] using hfg u
  have hf_ord : (m w : ℕ∞) = (m w : ℕ∞) + analyticOrderAt g w := by
    have h1 : analyticOrderAt f w = (m w : ℕ∞) + analyticOrderAt g w := by
      rw [hf_eq_mul, analyticOrderAt_mul hprod_an (hg_an w hw_ball), hprod_ord]
    rwa [← Nat.cast_analyticOrderNatAt (hord_ne_top w hw_ball)] at h1
  cases hgo : analyticOrderAt g w with
  | top =>
    rw [hgo, add_top] at hf_ord
    exact ENat.natCast_ne_top (m w) hf_ord
  | coe k =>
    rw [hgo] at hf_ord hg_ord_ne_zero
    have hk : k ≠ 0 := by exact_mod_cast hg_ord_ne_zero
    have heq_nat : m w = m w + k := by exact_mod_cast hf_ord
    omega

/-- Blaschke factorization on `ball s₁ (min R (R' ^ 2 / r₂))`: divides `f` by the finite Blaschke
product over its zeros `Z` in `closedBall s₁ r₂`, proving the maximum-modulus bound on
`closedBall s₁ R'` and the Jensen-type zero-count bound. -/
private lemma landau_blaschke_bound {f : ℂ → ℂ} {s₁ : ℂ} {r₂ R' R M : ℝ}
    (hr₂ : 0 < r₂) (hr₂R' : r₂ < R') (hR'R : R' < R)
    (hf : DifferentiableOn ℂ f (Metric.ball s₁ R)) (hf1 : f s₁ ≠ 0)
    (hM : ∀ z ∈ Metric.sphere s₁ R', ‖f z‖ ≤ M * ‖f s₁‖) :
    let Z : Finset ℂ :=
      (finite_zeros_closedBall_of_differentiableOn (hr₂R'.trans hR'R) hf hf1).toFinset
    let R₀ : ℝ := min R (R' ^ 2 / r₂)
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball s₁ R₀) ∧
      (∀ z ∈ Metric.closedBall s₁ r₂, H z ≠ 0) ∧
      (∀ z ∈ Metric.ball s₁ R₀,
        f z = H z * ∏ ρ ∈ Z, blaschkeFactor s₁ ρ R' z ^ analyticOrderNatAt f ρ) ∧
      (∀ z ∈ Metric.closedBall s₁ R', ‖H z‖ ≤ M * ‖f s₁‖) ∧
      ‖f s₁‖ ≤ ‖H s₁‖ ∧
      (((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℝ) ≤ Real.log M / Real.log (R' / r₂)) := by
  classical
  have hR' : 0 < R' := lt_trans hr₂ hr₂R'
  have hlog_ratio_pos : 0 < Real.log (R' / r₂) := Real.log_pos ((one_lt_div hr₂).mpr hr₂R')
  set Z : Finset ℂ :=
    (finite_zeros_closedBall_of_differentiableOn (hr₂R'.trans hR'R) hf hf1).toFinset
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt f ρ
  have hZ_mem : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall s₁ r₂ ∧ f ρ = 0 := fun ρ hρ ↦
    (Set.Finite.mem_toFinset _).mp hρ
  have hZ_norm : ∀ ρ ∈ Z, ‖ρ - s₁‖ ≤ r₂ := fun ρ hρ ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (hZ_mem ρ hρ).1
  have hZ_ne_s1 : ∀ ρ ∈ Z, ρ ≠ s₁ := fun ρ hρ h ↦ hf1 (h ▸ (hZ_mem ρ hρ).2)
  obtain ⟨g, hg_an, hfg, hg_ne_zero⟩ := landau_zeroFree_quotient (hr₂R'.trans hR'R) hf hf1
  set R₀ : ℝ := min R (R' ^ 2 / r₂)
  have hR'R₀ : R' < R₀ := lt_min hR'R ((lt_div_iff₀ hr₂).mpr (by nlinarith))
  have hR₀R : R₀ ≤ R := min_le_left _ _
  have hR₀_prod : ∀ ρ ∈ Z, ∀ z ∈ Metric.ball s₁ R₀, ‖ρ - s₁‖ * ‖z - s₁‖ < R' ^ 2 := by
    intro ρ hρ z hz
    have hzR₀ : ‖z - s₁‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzlt : ‖z - s₁‖ < R' ^ 2 / r₂ := lt_of_lt_of_le hzR₀ (min_le_right _ _)
    calc ‖ρ - s₁‖ * ‖z - s₁‖
        ≤ r₂ * ‖z - s₁‖ := mul_le_mul_of_nonneg_right (hZ_norm ρ hρ) (norm_nonneg _)
      _ < r₂ * (R' ^ 2 / r₂) := mul_lt_mul_of_pos_left hzlt hr₂
      _ = R' ^ 2 := mul_div_cancel₀ _ hr₂.ne'
  set B : ℂ → ℂ := fun z ↦ ∏ ρ ∈ Z, blaschkeFactor s₁ ρ R' z ^ m ρ
  set Q : ℂ → ℂ := fun z ↦
    ∏ ρ ∈ Z, (((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)) / (R' : ℂ)) ^ m ρ
  set H : ℂ → ℂ := fun z ↦ g z * Q z
  have hR'c : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR'.ne'
  have hB_factor : ∀ z ∈ Metric.ball s₁ R₀, f z = H z * B z := by
    intro z hz
    have hprod_eq : (∏ ρ ∈ Z, (z - ρ) ^ m ρ) = Q z * B z := by
      dsimp [Q, B, blaschkeFactor]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
      rw [← mul_pow]
      have hden : (R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁) ≠ 0 :=
        blaschke_denom_ne_zero (hR₀_prod ρ hρ z hz)
      congr 1; field_simp [hR'c, hden]
    calc f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * g z := hfg z
      _ = (Q z * B z) * g z := by rw [hprod_eq]
      _ = H z * B z := by dsimp [H]; ring
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball s₁ R₀) := fun z _ ↦
    (differentiableAt_finset_prod Z
      (fun ρ w ↦ (((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (w - s₁)) / (R' : ℂ)) ^ m ρ) z
      fun ρ _ ↦ ((((differentiableAt_const _).sub
        ((differentiableAt_id.sub (differentiableAt_const s₁)).const_mul _)).div_const _).pow
        _)).differentiableWithinAt
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₁ R₀) :=
    (hg_an.differentiableOn.mono (Metric.ball_subset_ball hR₀R)).mul hQ_diff
  have hH_ne : ∀ z ∈ Metric.closedBall s₁ r₂, H z ≠ 0 := fun z hz ↦
    mul_ne_zero (hg_ne_zero z hz) (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _
      (div_ne_zero (blaschke_denom_ne_zero
        (hR₀_prod ρ hρ z (Metric.closedBall_subset_ball (hr₂R'.trans hR'R₀) hz))) hR'c))
  have hB_sphere : ∀ z ∈ Metric.sphere s₁ R', ‖B z‖ = 1 := fun z hz ↦ by
    dsimp [B]; rw [norm_prod]
    exact Finset.prod_eq_one fun ρ hρ ↦ by
      rw [norm_pow, norm_blaschkeFactor_eq_one_of_mem_sphere hR'
        (lt_of_le_of_lt (hZ_norm ρ hρ) hr₂R') hz, one_pow]
  have hH_sphere : ∀ z ∈ Metric.sphere s₁ R', ‖H z‖ ≤ M * ‖f s₁‖ := fun z hz ↦ by
    have hzR₀ : z ∈ Metric.ball s₁ R₀ :=
      Metric.closedBall_subset_ball hR'R₀ (Metric.sphere_subset_closedBall hz)
    have hfac := congrArg norm (hB_factor z hzR₀)
    rw [norm_mul, hB_sphere z hz, mul_one] at hfac
    exact hfac ▸ hM z hz
  have hH_closedBall : ∀ z ∈ Metric.closedBall s₁ R', ‖H z‖ ≤ M * ‖f s₁‖ := fun z hz ↦ by
    have hcl : DiffContOnCl ℂ H (Metric.ball s₁ R') :=
      hH_diff.diffContOnCl_ball (Metric.closedBall_subset_ball hR'R₀)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hcl
      (fun w hw ↦ hH_sphere w (Metric.frontier_ball_subset_sphere hw))
      (by rwa [closure_ball s₁ hR'.ne'])
  have hBs1_pos : 0 < ‖B s₁‖ := norm_pos_iff.mpr <| Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦
    pow_ne_zero _ <| by
      rw [← norm_ne_zero_iff, norm_blaschkeFactor_at_center hR']
      exact div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hZ_ne_s1 ρ hρ))) hR'.ne'
  have hBs1_le : ‖B s₁‖ ≤ (r₂ / R') ^ (∑ ρ ∈ Z, m ρ) := by
    dsimp [B]; rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine finset_prod_le_prod_nonneg Z (fun _ _ ↦ by positivity) fun ρ hρ ↦ ?_
    rw [norm_pow, norm_blaschkeFactor_at_center hR']
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (hZ_norm ρ hρ) hR'.le) (m ρ)
  have hHs1_le : ‖H s₁‖ ≤ M * ‖f s₁‖ := hH_closedBall s₁ (Metric.mem_closedBall_self hR'.le)
  have hfs1_eq : ‖f s₁‖ = ‖H s₁‖ * ‖B s₁‖ := by
    have := congrArg norm (hB_factor s₁ (Metric.mem_ball_self (lt_trans hR' hR'R₀)))
    rwa [norm_mul] at this
  have hHs1_ge : ‖f s₁‖ ≤ ‖H s₁‖ := by
    have hBs1_le1 : ‖B s₁‖ ≤ 1 := hBs1_le.trans (pow_le_one₀ (by positivity)
      ((div_le_one hR').mpr hr₂R'.le))
    calc ‖f s₁‖ = ‖H s₁‖ * ‖B s₁‖ := hfs1_eq
      _ ≤ ‖H s₁‖ * 1 := mul_le_mul_of_nonneg_left hBs1_le1 (norm_nonneg _)
      _ = ‖H s₁‖ := mul_one _
  have hinvB_le_M : ‖B s₁‖⁻¹ ≤ M := by
    have h1 : ‖f s₁‖ ≤ M * ‖f s₁‖ * ‖B s₁‖ := by
      calc ‖f s₁‖ = ‖H s₁‖ * ‖B s₁‖ := hfs1_eq
        _ ≤ (M * ‖f s₁‖) * ‖B s₁‖ := mul_le_mul_of_nonneg_right hHs1_le (norm_nonneg _)
    have hpos : 0 < ‖f s₁‖ := norm_pos_iff.mpr hf1
    exact (inv_le_iff_one_le_mul₀' hBs1_pos).mpr (by nlinarith)
  have hcount : ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log (R' / r₂) := by
    have hpow_le : (R' / r₂) ^ (∑ ρ ∈ Z, m ρ) ≤ M := by
      rw [show (R' / r₂) ^ (∑ ρ ∈ Z, m ρ) = ((r₂ / R') ^ (∑ ρ ∈ Z, m ρ))⁻¹ by
        rw [← inv_pow, inv_div]]
      exact (inv_anti₀ hBs1_pos hBs1_le).trans hinvB_le_M
    have hlog_le : Real.log ((R' / r₂) ^ (∑ ρ ∈ Z, m ρ)) ≤ Real.log M :=
      Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ hlog_ratio_pos).mpr hlog_le
  exact ⟨H, hH_diff, hH_ne, hB_factor, hH_closedBall, hHs1_ge, hcount⟩

/-- Borel–Carathéodory logarithmic-derivative bound for a nonvanishing holomorphic function `H`
satisfying `‖H z‖ ≤ M * ‖H s₁‖` on `ball s₁ r₂`. -/
private lemma landau_logDeriv_H_bound {H : ℂ → ℂ} {s₁ : ℂ} {r₁ r₂ M : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hM1 : 1 ≤ M)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball s₁ r₂))
    (hH_ne : ∀ z ∈ Metric.ball s₁ r₂, H z ≠ 0)
    (hH_le : ∀ z ∈ Metric.ball s₁ r₂, ‖H z‖ ≤ M * ‖H s₁‖) :
    ∀ z ∈ Metric.closedBall s₁ r₁,
      ‖logDeriv H z‖ ≤ 4 * (r₂ + r₁) / (r₂ - r₁) ^ 2 * Real.log M := fun z hz ↦ by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr₁₂
  have hHs1_pos : 0 < ‖H s₁‖ := norm_pos_iff.mpr (hH_ne s₁ (Metric.mem_ball_self hr₂))
  have hU : ∀ w ∈ Metric.ball s₁ r₂, Real.log ‖H w‖ ≤ Real.log M + Real.log ‖H s₁‖ := fun w hw ↦ by
    rw [← Real.log_mul (by linarith) hHs1_pos.ne']
    exact Real.log_le_log (norm_pos_iff.mpr (hH_ne w hw)) (hH_le w hw)
  have hbd := borelCaratheodory_logDeriv_ball_sharp hr₁ hr₁₂ hH_diff hH_ne hU le_rfl hz
  rwa [add_sub_cancel_right] at hbd

/-- **Landau's logarithmic-derivative lemma on a disk** via a finite Blaschke product: for `f`
holomorphic on `ball s₁ R` with `f s₁ ≠ 0` and `‖f z‖ ≤ M * ‖f s₁‖` on `ball s₁ R` (`M ≥ 1`),
letting `Z` be the finite set of zeros of `f` in `closedBall s₁ r₂`, both the total zero
multiplicity in `closedBall s₁ r₂` and the error between `f' / f` and the principal-part sum
`∑ ρ ∈ Z, m(ρ) / (z - ρ)` on `closedBall s₁ r₁` are controlled explicitly by `Real.log M`. -/
theorem landau_logDeriv_ball {f : ℂ → ℂ} {s₁ : ℂ} {r₁ r₂ R' R M : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R' : r₂ < R') (hR'R : R' < R) (hM1 : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball s₁ R)) (hf1 : f s₁ ≠ 0)
    (hM : ∀ z ∈ Metric.ball s₁ R, ‖f z‖ ≤ M * ‖f s₁‖) :
    let Z : Finset ℂ :=
      (finite_zeros_closedBall_of_differentiableOn (hr₂R'.trans hR'R) hf hf1).toFinset
    (((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℝ) ≤ Real.log M / Real.log (R' / r₂)) ∧
    ∀ z ∈ Metric.closedBall s₁ r₁, f z ≠ 0 →
      ‖deriv f z / f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
        (8 * r₂ / (r₂ - r₁) ^ 2 +
          r₂ / ((R' ^ 2 - r₂ * r₁) * Real.log (R' / r₂))) * Real.log M := by
  classical
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hR' : 0 < R' := lt_trans hr₂ hr₂R'
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlog_ratio_pos : 0 < Real.log (R' / r₂) := Real.log_pos ((one_lt_div hr₂).mpr hr₂R')
  have hR'sq_sub_pos : 0 < R' ^ 2 - r₂ * r₁ := by nlinarith
  set Z : Finset ℂ :=
    (finite_zeros_closedBall_of_differentiableOn (hr₂R'.trans hR'R) hf hf1).toFinset
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt f ρ
  have hZ_mem : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall s₁ r₂ ∧ f ρ = 0 := fun ρ hρ ↦
    (Set.Finite.mem_toFinset _).mp hρ
  have hZ_norm : ∀ ρ ∈ Z, ‖ρ - s₁‖ ≤ r₂ := fun ρ hρ ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (hZ_mem ρ hρ).1
  set R₀ : ℝ := min R (R' ^ 2 / r₂)
  have hR'R₀ : R' < R₀ := lt_min hR'R ((lt_div_iff₀ hr₂).mpr (by nlinarith))
  have hR₀_prod : ∀ ρ ∈ Z, ∀ z ∈ Metric.ball s₁ R₀, ‖ρ - s₁‖ * ‖z - s₁‖ < R' ^ 2 := by
    intro ρ hρ z hz
    have hzR₀ : ‖z - s₁‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzlt : ‖z - s₁‖ < R' ^ 2 / r₂ := lt_of_lt_of_le hzR₀ (min_le_right _ _)
    calc ‖ρ - s₁‖ * ‖z - s₁‖
        ≤ r₂ * ‖z - s₁‖ := mul_le_mul_of_nonneg_right (hZ_norm ρ hρ) (norm_nonneg _)
      _ < r₂ * (R' ^ 2 / r₂) := mul_lt_mul_of_pos_left hzlt hr₂
      _ = R' ^ 2 := mul_div_cancel₀ _ hr₂.ne'
  obtain ⟨H, hH_diff, hH_ne, hB_factor, hH_closedBall, hHs1_ge, hcount⟩ :=
    landau_blaschke_bound hr₂ hr₂R' hR'R hf hf1
      (fun z hz ↦ hM z (Metric.closedBall_subset_ball hR'R (Metric.sphere_subset_closedBall hz)))
  have hderiv_H_bound : ∀ z ∈ Metric.closedBall s₁ r₁,
      ‖logDeriv H z‖ ≤ 8 * r₂ / (r₂ - r₁) ^ 2 * Real.log M := fun z hz ↦ by
    have hsharp := landau_logDeriv_H_bound hr₁.le hr₁₂ hM1
      (hH_diff.mono (Metric.ball_subset_ball (hr₂R'.trans hR'R₀).le))
      (fun w hw ↦ hH_ne w (Metric.ball_subset_closedBall hw))
      (fun w hw ↦ (hH_closedBall w ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr₂R'.le)) hw)).trans
        (mul_le_mul_of_nonneg_left hHs1_ge hMpos.le)) z hz
    have hle : 4 * (r₂ + r₁) / (r₂ - r₁) ^ 2 ≤ 8 * r₂ / (r₂ - r₁) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    exact hsharp.trans (mul_le_mul_of_nonneg_right hle (Real.log_nonneg hM1))
  set B : ℂ → ℂ := fun z ↦ ∏ ρ ∈ Z, blaschkeFactor s₁ ρ R' z ^ m ρ
  have hR'c : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR'.ne'
  refine ⟨hcount, fun z hz hfz ↦ ?_⟩
  have hz_ball_r₂ : z ∈ Metric.ball s₁ r₂ := Metric.closedBall_subset_ball hr₁₂ hz
  have hz_ball_R₀ : z ∈ Metric.ball s₁ R₀ :=
    Metric.ball_subset_ball (hr₂R'.trans hR'R₀).le hz_ball_r₂
  have hz_norm : ‖z - s₁‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz_ne_Z : ∀ ρ ∈ Z, z ≠ ρ := fun ρ hρ h ↦ hfz (h ▸ (hZ_mem ρ hρ).2)
  have hB_diff_z : DifferentiableAt ℂ B z :=
    differentiableAt_finset_prod Z (fun ρ w ↦ blaschkeFactor s₁ ρ R' w ^ m ρ) z fun ρ hρ ↦
      (differentiableAt_blaschkeFactor (hR₀_prod ρ hρ z hz_ball_R₀)).pow (m ρ)
  have hB_ne_z : B z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ <| by
    unfold blaschkeFactor
    exact div_ne_zero (mul_ne_zero hR'c (sub_ne_zero.mpr (hz_ne_Z ρ hρ)))
      (blaschke_denom_ne_zero (hR₀_prod ρ hρ z hz_ball_R₀))
  have hH_diff_z : DifferentiableAt ℂ H z :=
    hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball_R₀)
  have hH_ne_z : H z ≠ 0 := hH_ne z (Metric.ball_subset_closedBall hz_ball_r₂)
  have hf_ev : f =ᶠ[𝓝 z] H * B :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz_ball_R₀) fun w hw ↦ hB_factor w hw
  have hld_f : deriv f z / f z = logDeriv H z + logDeriv B z := by
    rw [← logDeriv_apply, (logDeriv_congr_nhds hf_ev).eq_of_nhds,
      logDeriv_mul z hH_ne_z hB_ne_z hH_diff_z hB_diff_z]
  have hld_B : logDeriv B z =
      ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) +
      ∑ ρ ∈ Z, (m ρ : ℂ) * (starRingEnd ℂ (ρ - s₁) /
        ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁))) := by
    rw [logDeriv_finset_prod_pow
      (fun ρ hρ ↦ differentiableAt_blaschkeFactor (hR₀_prod ρ hρ z hz_ball_R₀))
      (fun ρ hρ ↦ div_ne_zero (mul_ne_zero hR'c (sub_ne_zero.mpr (hz_ne_Z ρ hρ)))
        (blaschke_denom_ne_zero (hR₀_prod ρ hρ z hz_ball_R₀))),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ hρ ↦ by
      rw [logDeriv_blaschkeFactor hR' (hz_ne_Z ρ hρ) (hR₀_prod ρ hρ z hz_ball_R₀),
        mul_add, ← div_eq_mul_inv]
  have hdiff_eq : deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) =
      logDeriv H z + ∑ ρ ∈ Z, (m ρ : ℂ) * (starRingEnd ℂ (ρ - s₁) /
        ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁))) := by rw [hld_f, hld_B]; ring
  rw [hdiff_eq]
  have htail_bound :
      ‖∑ ρ ∈ Z, (m ρ : ℂ) * (starRingEnd ℂ (ρ - s₁) /
        ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)))‖ ≤
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * (r₂ / (R' ^ 2 - r₂ * r₁)) := by
    calc ‖∑ ρ ∈ Z, (m ρ : ℂ) * (starRingEnd ℂ (ρ - s₁) /
            ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)))‖
        ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) * (starRingEnd ℂ (ρ - s₁) /
            ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)))‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (r₂ / (R' ^ 2 - r₂ * r₁)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [norm_mul, Complex.norm_natCast, norm_div, RCLike.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hden_lb : R' ^ 2 - r₂ * r₁ ≤
              ‖(R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)‖ := by
            have htri := norm_sub_norm_le ((R' : ℂ) ^ 2) (starRingEnd ℂ (ρ - s₁) * (z - s₁))
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul,
              RCLike.norm_conj] at htri
            have hprod_le : ‖ρ - s₁‖ * ‖z - s₁‖ ≤ r₂ * r₁ :=
              mul_le_mul (hZ_norm ρ hρ) hz_norm (norm_nonneg _) hr₂.le
            linarith
          exact div_le_div₀ hr₂.le (hZ_norm ρ hρ) hR'sq_sub_pos hden_lb
      _ = ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * (r₂ / (R' ^ 2 - r₂ * r₁)) := by
          rw [← Finset.sum_mul, Nat.cast_sum]
  have htail_log :
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * (r₂ / (R' ^ 2 - r₂ * r₁)) ≤
      r₂ / ((R' ^ 2 - r₂ * r₁) * Real.log (R' / r₂)) * Real.log M := by
    calc ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * (r₂ / (R' ^ 2 - r₂ * r₁))
        ≤ (Real.log M / Real.log (R' / r₂)) * (r₂ / (R' ^ 2 - r₂ * r₁)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = r₂ / ((R' ^ 2 - r₂ * r₁) * Real.log (R' / r₂)) * Real.log M := by
          field_simp [hlog_ratio_pos.ne', hR'sq_sub_pos.ne']
  calc ‖logDeriv H z + ∑ ρ ∈ Z, (m ρ : ℂ) * (starRingEnd ℂ (ρ - s₁) /
          ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)))‖
      ≤ ‖logDeriv H z‖ + ‖∑ ρ ∈ Z, (m ρ : ℂ) * (starRingEnd ℂ (ρ - s₁) /
          ((R' : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₁) * (z - s₁)))‖ := norm_add_le _ _
    _ ≤ 8 * r₂ / (r₂ - r₁) ^ 2 * Real.log M +
          r₂ / ((R' ^ 2 - r₂ * r₁) * Real.log (R' / r₂)) * Real.log M :=
        add_le_add (hderiv_H_bound z hz) (htail_bound.trans htail_log)
    _ = (8 * r₂ / (r₂ - r₁) ^ 2 +
          r₂ / ((R' ^ 2 - r₂ * r₁) * Real.log (R' / r₂))) * Real.log M := by ring

/-- **Center-point Blaschke–Borel–Carathéodory–Landau lemma on a closed disk**: if `F` is analytic
on a neighborhood of `closedBall s₀ R`, `F s₀ ≠ 0`, `‖F z‖ ≤ M * ‖F s₀‖` on `closedBall s₀ R`
(`M ≥ 1`), and every zero `ρ` of `F` in `closedBall s₀ (R / 2)` satisfies `ρ.re < s₀.re`, then
`-(logDeriv F s₀).re ≤ 8 * log M / R`, and separating any zero `ρ₀ ∈ closedBall s₀ (R / 2)` yields
`-(logDeriv F s₀).re + ((s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2) ≤
  8 * log M / R`. -/
theorem landau_neg_re_logDeriv_center_closedBall {F : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM1 : 1 ≤ M) (hF_an : AnalyticOnNhd ℂ F (Metric.closedBall s₀ R))
    (hFs₀_ne : F s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖F z‖ ≤ M * ‖F s₀‖)
    (hzero_re : ∀ ρ ∈ Metric.closedBall s₀ (R / 2), F ρ = 0 → ρ.re < s₀.re) :
    (-(logDeriv F s₀).re ≤ 8 * Real.log M / R) ∧
    (∀ ρ₀ ∈ Metric.closedBall s₀ (R / 2), F ρ₀ = 0 →
      -(logDeriv F s₀).re +
        ((s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2) ≤
      8 * Real.log M / R) := by
  classical
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall s₀ R).exists_thickening_subset_open (isOpen_analyticAt ℂ F) hF_an
  rw [thickening_closedBall hδ hR.le] at hthick
  set R_big : ℝ := δ + R
  have hR_lt : R < R_big := by dsimp [R_big]; linarith
  have hF_diff : DifferentiableOn ℂ F (Metric.ball s₀ R_big) :=
    fun z hz ↦ (hthick hz).differentiableAt.differentiableWithinAt
  have hr₂ : 0 < R / 2 := half_pos hR
  have hr₂R : R / 2 < R := half_lt_self hR
  set Z : Finset ℂ :=
    (finite_zeros_closedBall_of_differentiableOn (hr₂R.trans hR_lt) hF_diff hFs₀_ne).toFinset
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt F ρ
  have hZ_mem : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall s₀ (R / 2) ∧ F ρ = 0 := fun ρ hρ ↦
    (Set.Finite.mem_toFinset _).mp hρ
  have hZ_ne : ∀ ρ ∈ Z, s₀ ≠ ρ := fun ρ hρ h ↦ hFs₀_ne (h.symm ▸ (hZ_mem ρ hρ).2)
  set R₀ : ℝ := min R_big (R ^ 2 / (R / 2))
  have hRR₀ : R < R₀ := lt_min hR_lt ((lt_div_iff₀ hr₂).mpr (by nlinarith))
  obtain ⟨H, hH_diff, hH_ne, hB_factor, hH_cb, hHs₀_ge, -⟩ :=
    landau_blaschke_bound hr₂ hr₂R hR_lt hF_diff hFs₀_ne
      (fun z hz ↦ hbound z (Metric.sphere_subset_closedBall hz))
  have hH_ld : ‖logDeriv H s₀‖ ≤ 8 * Real.log M / R := by
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hbd := landau_logDeriv_H_bound le_rfl hr₂ hM1
      (hH_diff.mono (Metric.ball_subset_ball (hr₂R.trans hRR₀).le))
      (fun w hw ↦ hH_ne w (Metric.ball_subset_closedBall hw))
      (fun w hw ↦ (hH_cb w ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr₂R.le)) hw)).trans
        (mul_le_mul_of_nonneg_left hHs₀_ge hMpos.le))
      s₀ (Metric.mem_closedBall_self le_rfl)
    refine hbd.trans_eq ?_
    field_simp [hR.ne']
    ring
  set B : ℂ → ℂ := fun z ↦ ∏ ρ ∈ Z, blaschkeFactor s₀ ρ R z ^ m ρ
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hprod0 : ∀ ρ ∈ Z, ‖ρ - s₀‖ * ‖s₀ - s₀‖ < R ^ 2 := fun ρ _ ↦ by
    simp only [sub_self, norm_zero, mul_zero]; exact sq_pos_of_pos hR
  have hB_diff : DifferentiableAt ℂ B s₀ :=
    differentiableAt_finset_prod Z (fun ρ w ↦ blaschkeFactor s₀ ρ R w ^ m ρ) s₀ fun ρ hρ ↦
      (differentiableAt_blaschkeFactor (hprod0 ρ hρ)).pow (m ρ)
  have hB_ne : B s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ <| by
    unfold blaschkeFactor
    exact div_ne_zero (mul_ne_zero hRc (sub_ne_zero.mpr (hZ_ne ρ hρ)))
      (blaschke_denom_ne_zero (hprod0 ρ hρ))
  have hH_diff_s₀ : DifferentiableAt ℂ H s₀ :=
    hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hR.trans hRR₀)))
  have hH_ne_s₀ : H s₀ ≠ 0 := hH_ne s₀ (Metric.mem_closedBall_self hr₂.le)
  have hF_ev : F =ᶠ[𝓝 s₀] H * B :=
    Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hR.trans hRR₀)))
      fun w hw ↦ hB_factor w hw
  have hld_F : logDeriv F s₀ = logDeriv H s₀ +
      ∑ ρ ∈ Z, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2) := by
    rw [(logDeriv_congr_nhds hF_ev).eq_of_nhds,
      logDeriv_mul s₀ hH_ne_s₀ hB_ne hH_diff_s₀ hB_diff,
      logDeriv_finset_prod_pow
        (fun ρ hρ ↦ differentiableAt_blaschkeFactor (hprod0 ρ hρ))
        (fun ρ hρ ↦ div_ne_zero (mul_ne_zero hRc (sub_ne_zero.mpr (hZ_ne ρ hρ)))
          (blaschke_denom_ne_zero (hprod0 ρ hρ)))]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [logDeriv_blaschkeFactor hR (hZ_ne ρ hρ) (hprod0 ρ hρ), sub_self, mul_zero, sub_zero]
  have hterm_re : ∀ ρ ∈ Z,
      ((m ρ : ℂ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2)).re =
        (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) := fun ρ _ ↦ by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re,
      show (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
      Complex.conj_re, Complex.sub_re]
    ring
  have hsum_eq : -(logDeriv F s₀).re +
      ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) =
      -(logDeriv H s₀).re := by
    have hre := congrArg Complex.re hld_F
    rw [Complex.add_re, Complex.re_sum, Finset.sum_congr rfl hterm_re] at hre
    linarith
  have hmain : -(logDeriv F s₀).re +
      ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) ≤
      8 * Real.log M / R := by
    rw [hsum_eq]
    calc -(logDeriv H s₀).re = (-logDeriv H s₀).re := (Complex.neg_re _).symm
      _ ≤ ‖-logDeriv H s₀‖ := Complex.re_le_norm _
      _ = ‖logDeriv H s₀‖ := norm_neg _
      _ ≤ 8 * Real.log M / R := hH_ld
  have hterm_nn : ∀ ρ ∈ Z,
      0 ≤ (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) := fun ρ hρ ↦ by
    have hre_pos : 0 < s₀.re - ρ.re := sub_pos.mpr (hzero_re ρ (hZ_mem ρ hρ).1 (hZ_mem ρ hρ).2)
    have hnorm_pos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hZ_ne ρ hρ))
    have hnorm_le : ‖s₀ - ρ‖ ≤ R / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using (hZ_mem ρ hρ).1
    have hsq_le : ‖s₀ - ρ‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ hnorm_pos.le (by linarith) 2
    have hdiff_nn : 0 ≤ (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2 :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left hre_pos.le (sq_pos_of_pos hnorm_pos) hsq_le)
    exact mul_nonneg (Nat.cast_nonneg _) hdiff_nn
  refine ⟨by linarith [Finset.sum_nonneg hterm_nn], fun ρ₀ hρ₀_cb hρ₀_zero ↦ ?_⟩
  have hρ₀_Z : ρ₀ ∈ Z := (Set.Finite.mem_toFinset _).mpr ⟨hρ₀_cb, hρ₀_zero⟩
  have hρ₀_ball : ρ₀ ∈ Metric.ball s₀ R_big :=
    Metric.closedBall_subset_ball (hr₂R.trans hR_lt) hρ₀_cb
  have hm_ge1 : 1 ≤ m ρ₀ := by
    have hne_top : analyticOrderAt F ρ₀ ≠ ⊤ :=
      analyticOrderAt_ne_top_on_ball hF_diff hFs₀_ne hρ₀_ball
    have hne_zero : analyticOrderAt F ρ₀ ≠ 0 :=
      (hthick hρ₀_ball).analyticOrderAt_ne_zero.mpr hρ₀_zero
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hcast := Nat.cast_analyticOrderNatAt hne_top
      rw [show analyticOrderNatAt F ρ₀ = 0 from h0, Nat.cast_zero] at hcast
      exact hne_zero hcast.symm
  have hterm_ρ₀_nn : 0 ≤ (s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2 := by
    have hre_pos : 0 < s₀.re - ρ₀.re := sub_pos.mpr (hzero_re ρ₀ hρ₀_cb hρ₀_zero)
    have hnorm_pos : 0 < ‖s₀ - ρ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hZ_ne ρ₀ hρ₀_Z))
    have hnorm_le : ‖s₀ - ρ₀‖ ≤ R / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hρ₀_cb
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left hre_pos.le (sq_pos_of_pos hnorm_pos)
      (pow_le_pow_left₀ hnorm_pos.le (by linarith) 2))
  have hm_real : (1 : ℝ) ≤ (m ρ₀ : ℝ) := by exact_mod_cast hm_ge1
  have hsingle : (s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2 ≤
      ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) :=
    (le_mul_of_one_le_left hterm_ρ₀_nn hm_real).trans (Finset.single_le_sum hterm_nn hρ₀_Z)
  linarith

/-- Numerical constant upper bound for the specialized disk radii
`r₁ = 1`, `r₂ = 3 / 2`, `R' = 19 / 10`. -/
private lemma landau_const_le_250 :
    8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
      ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
        Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2))) ≤ 250 := by
  have hlog : (4 : ℝ) / 19 ≤ Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (19 / 10) / (3 / 2))
    linarith
  have hden_pos : (0 : ℝ) < ((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1 := by norm_num
  have hlog_pos : (0 : ℝ) < Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2)) := by linarith
  have hdiv : ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
      Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2))) ≤
      ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) * ((4 : ℝ) / 19)) := by
    gcongr
  have hnum : 8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
      ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) * ((4 : ℝ) / 19)) ≤ 250 := by
    norm_num
  linarith

/-- Specialized Landau bound with no zeros to the right of `Re s = 1`: on the horizontal segment
`1 < σ ≤ 2` at height `t`, if `f` is holomorphic on `ball (2 + t I) 2` with
`‖f z‖ ≤ M * ‖f (2 + t I)‖` and all zeros in `closedBall (2 + t I) (3 / 2)` satisfy `ρ.re ≤ 1`,
then `Re (-f'(σ + t I) / f(σ + t I)) ≤ 250 * log M`. -/
theorem landau_neg_re_logDeriv_le_of_no_zeros_right {f : ℂ → ℂ} {t σ M : ℝ}
    (hM1 : 1 ≤ M) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2)
    (hf : DifferentiableOn ℂ f (Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) 2))
    (hf2 : f ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hfσ : f ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hM : ∀ z ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) 2,
      ‖f z‖ ≤ M * ‖f ((2 : ℂ) + (t : ℂ) * Complex.I)‖)
    (hno : ∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (3 / 2),
      f ρ = 0 → ρ.re ≤ 1) :
    (-deriv f ((σ : ℂ) + (t : ℂ) * Complex.I) / f ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
      250 * Real.log M := by
  set s₁ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hlandau := landau_logDeriv_ball (s₁ := s₁) (r₁ := 1) (r₂ := 3 / 2) (R' := 19 / 10) (R := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1 hf hf2 hM
  set Z : Finset ℂ :=
    (finite_zeros_closedBall_of_differentiableOn (r₂ := 3 / 2) (R := 2)
      (by norm_num) hf hf2).toFinset
  have hs_mem : s ∈ Metric.closedBall s₁ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : s - s₁ = ((σ - 2 : ℝ) : ℂ) := by
      dsimp [s, s₁]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have herr := hlandau.2 s hs_mem hfσ
  have hre_err :
      (-deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re ≤
      250 * Real.log M := by
    have hneg : -deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) =
        -(deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) := by ring
    calc (-deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re
        ≤ ‖-deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ :=
          Complex.re_le_norm _
      _ = ‖deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ := by
          rw [hneg, norm_neg]
      _ ≤ (8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
            ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
              Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2)))) * Real.log M := herr
      _ ≤ 250 * Real.log M :=
          mul_le_mul_of_nonneg_right landau_const_le_250 (Real.log_nonneg hM1)
  have hsum_nn : 0 ≤ (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ρ hρ ↦ ?_
    have hρ_mem : ρ ∈ Metric.closedBall s₁ (3 / 2) ∧ f ρ = 0 := (Set.Finite.mem_toFinset _).mp hρ
    have hρ_re : ρ.re ≤ 1 := hno ρ hρ_mem.1 hρ_mem.2
    have hsub_re : 0 < (s - ρ).re := by
      simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      linarith
    rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.inv_re]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hsub_re.le (Complex.normSq_nonneg _))
  rw [Complex.add_re] at hre_err
  linarith

/-- Specialized Landau bound separating one zero `β + t I` on the horizontal line: under the same
hypotheses as `landau_neg_re_logDeriv_le_of_no_zeros_right`, if in addition `f (β + t I) = 0` with
`1 / 2 ≤ β ≤ 1`, then `Re (-f'(σ + t I) / f(σ + t I)) ≤ 250 * log M - (σ - β)⁻¹`. -/
theorem landau_neg_re_logDeriv_le_sub_inv_of_zero {f : ℂ → ℂ} {t σ β M : ℝ}
    (hM1 : 1 ≤ M) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1)
    (hf : DifferentiableOn ℂ f (Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) 2))
    (hf2 : f ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hfσ : f ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hfβ : f ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hM : ∀ z ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) 2,
      ‖f z‖ ≤ M * ‖f ((2 : ℂ) + (t : ℂ) * Complex.I)‖)
    (hno : ∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (3 / 2),
      f ρ = 0 → ρ.re ≤ 1) :
    (-deriv f ((σ : ℂ) + (t : ℂ) * Complex.I) / f ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
      250 * Real.log M - (σ - β)⁻¹ := by
  set s₁ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set ρ₀ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  have hlandau := landau_logDeriv_ball (s₁ := s₁) (r₁ := 1) (r₂ := 3 / 2) (R' := 19 / 10) (R := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1 hf hf2 hM
  set Z : Finset ℂ :=
    (finite_zeros_closedBall_of_differentiableOn (r₂ := 3 / 2) (R := 2)
      (by norm_num) hf hf2).toFinset
  have hs_mem : s ∈ Metric.closedBall s₁ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : s - s₁ = ((σ - 2 : ℝ) : ℂ) := by dsimp [s, s₁]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hρ₀_cb : ρ₀ ∈ Metric.closedBall s₁ (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ρ₀ - s₁ = ((β - 2 : ℝ) : ℂ) := by dsimp [ρ₀, s₁]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hρ₀_Z : ρ₀ ∈ Z := (Set.Finite.mem_toFinset _).mpr ⟨hρ₀_cb, hfβ⟩
  have hρ₀_ball : ρ₀ ∈ Metric.ball s₁ 2 :=
    Metric.closedBall_subset_ball (by norm_num) hρ₀_cb
  have hm_ge_one : 1 ≤ analyticOrderNatAt f ρ₀ := by
    have hf_an : AnalyticOnNhd ℂ f (Metric.ball s₁ 2) := hf.analyticOnNhd Metric.isOpen_ball
    have hne_top : analyticOrderAt f ρ₀ ≠ ⊤ := analyticOrderAt_ne_top_on_ball hf hf2 hρ₀_ball
    have hne_zero : analyticOrderAt f ρ₀ ≠ 0 :=
      (hf_an ρ₀ hρ₀_ball).analyticOrderAt_ne_zero.mpr hfβ
    have hnat_ne : analyticOrderNatAt f ρ₀ ≠ 0 := by
      intro h0
      have := Nat.cast_analyticOrderNatAt hne_top
      rw [h0, Nat.cast_zero] at this
      exact hne_zero this.symm
    exact Nat.one_le_iff_ne_zero.mpr hnat_ne
  have herr := hlandau.2 s hs_mem hfσ
  have hre_err :
      (-deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re ≤
      250 * Real.log M := by
    have hneg : -deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) =
        -(deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) := by ring
    calc (-deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re
        ≤ ‖-deriv f s / f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ :=
          Complex.re_le_norm _
      _ = ‖deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ := by
          rw [hneg, norm_neg]
      _ ≤ (8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
            ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
              Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2)))) * Real.log M := herr
      _ ≤ 250 * Real.log M :=
          mul_le_mul_of_nonneg_right landau_const_le_250 (Real.log_nonneg hM1)
  have hterm_nn : ∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re := by
    intro ρ hρ
    have hρ_mem : ρ ∈ Metric.closedBall s₁ (3 / 2) ∧ f ρ = 0 := (Set.Finite.mem_toFinset _).mp hρ
    have hρ_re : ρ.re ≤ 1 := hno ρ hρ_mem.1 hρ_mem.2
    have hsub_re : 0 < (s - ρ).re := by
      simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      linarith
    rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.inv_re]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hsub_re.le (Complex.normSq_nonneg _))
  have hterm_ρ₀ : (σ - β)⁻¹ ≤ ((analyticOrderNatAt f ρ₀ : ℂ) / (s - ρ₀)).re := by
    have hsub : s - ρ₀ = ((σ - β : ℝ) : ℂ) := by dsimp [s, ρ₀]; push_cast; ring
    rw [hsub, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero]
    have hinv_nn : 0 ≤ (σ - β)⁻¹ := inv_nonneg.mpr (by linarith)
    have hm_real : (1 : ℝ) ≤ (analyticOrderNatAt f ρ₀ : ℝ) := by exact_mod_cast hm_ge_one
    nlinarith
  have hsum_lb : (σ - β)⁻¹ ≤ (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re := by
    rw [Complex.re_sum]
    exact hterm_ρ₀.trans (Finset.single_le_sum hterm_nn hρ₀_Z)
  rw [Complex.add_re] at hre_err
  linarith

/-! ### Simply connected zero-free domain `Ω(η, T₀)` and Ingham concentric-circle bounds -/

/-- Open zero-free region `{s : ℂ | 1 - η s.im < s.re ∧ T₀ < s.im}` bounded on the left by the
continuous curve `s.re = 1 - η s.im` above height `T₀`. -/
def zeroFreeDomain (η : ℝ → ℝ) (T₀ : ℝ) : Set ℂ :=
  {s : ℂ | 1 - η s.im < s.re ∧ T₀ < s.im}

/-- Defining equation of `zeroFreeDomain`. -/
theorem zeroFreeDomain_def (η : ℝ → ℝ) (T₀ : ℝ) :
    zeroFreeDomain η T₀ = {s : ℂ | 1 - η s.im < s.re ∧ T₀ < s.im} :=
  (rfl)

@[simp]
theorem mem_zeroFreeDomain {η : ℝ → ℝ} {T₀ : ℝ} {s : ℂ} :
    s ∈ zeroFreeDomain η T₀ ↔ 1 - η s.im < s.re ∧ T₀ < s.im :=
  Iff.rfl

/-- The zero-free region `zeroFreeDomain η T₀` is open whenever `η` is continuous. -/
theorem isOpen_zeroFreeDomain {η : ℝ → ℝ} (hη : Continuous η) (T₀ : ℝ) :
    IsOpen (zeroFreeDomain η T₀) :=
  (isOpen_lt (continuous_const.sub (hη.comp Complex.continuous_im)) Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- The zero-free region `zeroFreeDomain η T₀` is simply connected whenever `η` is continuous,
being homeomorphic to the convex (hence contractible) quadrant `(0, ∞) × (T₀, ∞)`. -/
theorem isSimplyConnected_zeroFreeDomain {η : ℝ → ℝ} (hη : Continuous η) (T₀ : ℝ) :
    IsSimplyConnected (zeroFreeDomain η T₀) := by
  let e : zeroFreeDomain η T₀ ≃ₜ Set.Ioi (0 : ℝ) × Set.Ioi T₀ :=
    { toFun := fun s ↦
        (⟨s.val.re - (1 - η s.val.im), sub_pos.mpr s.property.1⟩, ⟨s.val.im, s.property.2⟩)
      invFun := fun p ↦
        ⟨⟨p.1.val + (1 - η p.2.val), p.2.val⟩, by
          refine ⟨?_, p.2.property⟩
          have hp : 0 < p.1.val := p.1.property
          change 1 - η p.2.val < p.1.val + (1 - η p.2.val)
          linarith⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        apply Complex.ext <;> simp
      right_inv := fun p ↦ by
        ext <;> simp
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · refine Continuous.subtype_mk ?_ _
          exact (Complex.continuous_re.comp continuous_subtypeVal).sub
            (continuous_const.sub (hη.comp (Complex.continuous_im.comp continuous_subtypeVal)))
        · exact (Complex.continuous_im.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hre : Continuous fun p : Set.Ioi (0 : ℝ) × Set.Ioi T₀ ↦
            p.1.val + (1 - η p.2.val) :=
          (continuous_subtypeVal.comp continuous_fst).add
            (continuous_const.sub (hη.comp (continuous_subtypeVal.comp continuous_snd)))
        have him : Continuous fun p : Set.Ioi (0 : ℝ) × Set.Ioi T₀ ↦ p.2.val :=
          continuous_subtypeVal.comp continuous_snd
        have hcont : Continuous fun p : Set.Ioi (0 : ℝ) × Set.Ioi T₀ ↦
            ((p.1.val + (1 - η p.2.val) : ℝ) : ℂ) + (p.2.val : ℂ) * Complex.I :=
          (Complex.continuous_ofReal.comp hre).add
            ((Complex.continuous_ofReal.comp him).mul continuous_const)
        refine hcont.congr fun p ↦ ?_
        apply Complex.ext <;> simp }
  have h1 : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  have h2 : ContractibleSpace (Set.Ioi T₀) :=
    (convex_Ioi T₀).contractibleSpace ⟨T₀ + 1, lt_add_one T₀⟩
  have hdom : ContractibleSpace (zeroFreeDomain η T₀) := e.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

/-- Global holomorphic logarithm on `zeroFreeDomain η T₀` agreeing with a prescribed holomorphic
logarithm `Z` on the half-plane `{s | 1 < s.re}` whenever `η ≥ 0`. -/
theorem exists_holomorphicLog_zeroFreeDomain {η : ℝ → ℝ} (hη : Continuous η)
    (hη_nn : ∀ t, 0 ≤ η t) (T₀ : ℝ) {f Z : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (zeroFreeDomain η T₀))
    (hf_ne : ∀ s ∈ zeroFreeDomain η T₀, f s ≠ 0)
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 < s.re})
    (hZ_exp : ∀ s : ℂ, 1 < s.re → Complex.exp (Z s) = f s) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (zeroFreeDomain η T₀) ∧
      (∀ s ∈ zeroFreeDomain η T₀, Complex.exp (F s) = f s) ∧
      (∀ s ∈ zeroFreeDomain η T₀, 1 < s.re → F s = Z s) ∧
      (∀ s ∈ zeroFreeDomain η T₀, deriv F s = deriv f s / f s) := by
  have hΩ_open : IsOpen (zeroFreeDomain η T₀) := isOpen_zeroFreeDomain hη T₀
  have hΩ_sc : IsSimplyConnected (zeroFreeDomain η T₀) := isSimplyConnected_zeroFreeDomain hη T₀
  have hf_img : (0 : ℂ) ∉ f '' zeroFreeDomain η T₀ := by
    rintro ⟨s, hs, hs0⟩
    exact hf_ne s hs hs0
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hΩ_sc hΩ_open hf_diff hf_img
  set p : ℂ := (2 : ℂ) + ((T₀ + 1 : ℝ) : ℂ) * Complex.I
  have hp_re : 1 < p.re := by simp [p]
  have hp_im : T₀ < p.im := by simp [p]
  have hp_Ω : p ∈ zeroFreeDomain η T₀ := by
    refine ⟨?_, hp_im⟩
    have := hη_nn p.im
    linarith
  set F : ℂ → ℂ := fun s ↦ L s + (Z p - L p)
  have hF_diff : DifferentiableOn ℂ F (zeroFreeDomain η T₀) := hL_diff.add_const _
  have hF_exp : ∀ s ∈ zeroFreeDomain η T₀, Complex.exp (F s) = f s := by
    intro s hs
    have hLp : Complex.exp (L p) = f p := hL_exp hp_Ω
    have hZp : Complex.exp (Z p) = f p := hZ_exp p hp_re
    have hLs : Complex.exp (L s) = f s := hL_exp hs
    dsimp [F]
    rw [Complex.exp_add, Complex.exp_sub, hZp, hLp, div_self (hf_ne p hp_Ω), mul_one, hLs]
  -- On the convex open quadrant `Q = {s | 1 < s.re ∧ T₀ < s.im} ⊆ zeroFreeDomain η T₀`,
  -- `F` and `Z` are holomorphic logarithms of `f` agreeing at `p`.
  set Q : Set ℂ := {s : ℂ | 1 < s.re} ∩ {s : ℂ | T₀ < s.im}
  have hQ_sub : Q ⊆ zeroFreeDomain η T₀ := by
    intro s hs
    have h1 : 1 < s.re := hs.1
    have h2 : T₀ < s.im := hs.2
    have h3 : 0 ≤ η s.im := hη_nn s.im
    exact ⟨by linarith, h2⟩
  have hQ_pre : IsPreconnected Q :=
    ((convex_halfSpace_re_gt 1).inter (convex_halfSpace_im_gt T₀)).isPreconnected
  have hFZ : EqOn F Z Q :=
    (hF_diff.mono hQ_sub).continuousOn.eqOn_of_eqOn_exp_comp
      (hZ_diff.mono inter_subset_left).continuousOn hQ_pre
      (fun s hs ↦ by simp [hF_exp s (hQ_sub hs), hZ_exp s hs.1]) ⟨hp_re, hp_im⟩ (by simp [F])
  refine ⟨F, hF_diff, hF_exp, fun s hs hs1 ↦ hFZ ⟨hs1, hs.2⟩, fun s hs ↦ ?_⟩
  have hd := TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hΩ_open hF_diff hF_exp hs
  simpa [logDeriv_apply] using hd

/-- Center `s₀ = (1 + α η(T)) + i T` of Ingham's concentric circles. -/
def inghamCenter (η : ℝ → ℝ) (α T : ℝ) : ℂ :=
  ((1 + α * η T : ℝ) : ℂ) + (T : ℂ) * Complex.I

/-- Defining equation of `inghamCenter`. -/
theorem inghamCenter_def (η : ℝ → ℝ) (α T : ℝ) :
    inghamCenter η α T = ((1 + α * η T : ℝ) : ℂ) + (T : ℂ) * Complex.I :=
  (rfl)

@[simp]
theorem inghamCenter_re (η : ℝ → ℝ) (α T : ℝ) :
    (inghamCenter η α T).re = 1 + α * η T := by
  simp [inghamCenter]

@[simp]
theorem inghamCenter_im (η : ℝ → ℝ) (α T : ℝ) :
    (inghamCenter η α T).im = T := by
  simp [inghamCenter]

/-- Inner concentric circle of radius `2 α η(T)` about `inghamCenter η α T`. -/
def inghamCircle₁ (η : ℝ → ℝ) (α T : ℝ) : Set ℂ :=
  Metric.sphere (inghamCenter η α T) (2 * α * η T)

/-- Defining equation of `inghamCircle₁`. -/
theorem inghamCircle₁_def (η : ℝ → ℝ) (α T : ℝ) :
    inghamCircle₁ η α T = Metric.sphere (inghamCenter η α T) (2 * α * η T) :=
  (rfl)

@[simp]
theorem mem_inghamCircle₁ {η : ℝ → ℝ} {α T : ℝ} {z : ℂ} :
    z ∈ inghamCircle₁ η α T ↔ dist z (inghamCenter η α T) = 2 * α * η T :=
  Metric.mem_sphere

/-- Outer concentric circle of radius `((1 + 3 α) / 2) η(T)` about `inghamCenter η α T`. -/
def inghamCircle₂ (η : ℝ → ℝ) (α T : ℝ) : Set ℂ :=
  Metric.sphere (inghamCenter η α T) ((1 + 3 * α) / 2 * η T)

/-- Defining equation of `inghamCircle₂`. -/
theorem inghamCircle₂_def (η : ℝ → ℝ) (α T : ℝ) :
    inghamCircle₂ η α T = Metric.sphere (inghamCenter η α T) ((1 + 3 * α) / 2 * η T) :=
  (rfl)

@[simp]
theorem mem_inghamCircle₂ {η : ℝ → ℝ} {α T : ℝ} {z : ℂ} :
    z ∈ inghamCircle₂ η α T ↔ dist z (inghamCenter η α T) = (1 + 3 * α) / 2 * η T :=
  Metric.mem_sphere

/-- Every point `σ + i T` on the horizontal segment `1 - α η(T) ≤ σ ≤ 1 + α η(T)` lies in the
closed inner Ingham disk `closedBall (inghamCenter η α T) (2 α η(T))`. -/
theorem mem_closedBall_inghamCenter_of_re_mem {η : ℝ → ℝ} {α T σ : ℝ}
    (hα : 0 < α) (hη : 0 < η T)
    (hlo : 1 - α * η T ≤ σ) (hhi : σ ≤ 1 + α * η T) :
    (σ : ℂ) + (T : ℂ) * Complex.I ∈
      Metric.closedBall (inghamCenter η α T) (2 * α * η T) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : ((σ : ℂ) + (T : ℂ) * Complex.I) - inghamCenter η α T =
      ((σ - (1 + α * η T) : ℝ) : ℂ) := by
    dsimp [inghamCenter]
    push_cast
    ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have : 0 < α * η T := mul_pos hα hη
  linarith

/-- Ingham concentric-circle Borel–Carathéodory estimates: for `0 < α < 1`, `0 < η T`, and `F`
holomorphic on the outer open disk `ball (inghamCenter η α T) ((1 + 3 α) / 2 * η T)` with
`Re (F z) ≤ M`, every `z` in the closed inner disk `closedBall (inghamCenter η α T) (2 α η(T))`
satisfies both the value-increment and derivative bounds. -/
theorem ingham_borelCaratheodory_estimates {η : ℝ → ℝ} {α T M : ℝ} {F : ℂ → ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η T)
    (hF : DifferentiableOn ℂ F (Metric.ball (inghamCenter η α T) ((1 + 3 * α) / 2 * η T)))
    (hre : ∀ z ∈ Metric.ball (inghamCenter η α T) ((1 + 3 * α) / 2 * η T), (F z).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (inghamCenter η α T) (2 * α * η T)) :
    ‖F z - F (inghamCenter η α T)‖ ≤
        8 * α / (1 - α) * (M - (F (inghamCenter η α T)).re) ∧
      ‖deriv F z‖ ≤
        16 * (1 + 3 * α) / ((1 - α) ^ 2 * η T) * (M - (F (inghamCenter η α T)).re) := by
  have hr : 0 ≤ 2 * α * η T := by positivity
  have hrR : 2 * α * η T < (1 + 3 * α) / 2 * η T := by nlinarith
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have hsub := borelCaratheodory_sub_ball hr hrR hF hre hz
  have hder := borelCaratheodory_deriv_ball hr hrR hF hre hz
  have hdiff : (1 + 3 * α) / 2 * η T - 2 * α * η T = (1 - α) / 2 * η T := by ring
  have hc1 : 2 * (2 * α * η T) / ((1 + 3 * α) / 2 * η T - 2 * α * η T) =
      8 * α / (1 - α) := by
    rw [hdiff]
    field_simp [hη.ne', h1α]
    ring
  have hc2 : 8 * ((1 + 3 * α) / 2 * η T) / ((1 + 3 * α) / 2 * η T - 2 * α * η T) ^ 2 =
      16 * (1 + 3 * α) / ((1 - α) ^ 2 * η T) := by
    rw [hdiff]
    field_simp [hη.ne', h1α]
    ring
  rw [hc1] at hsub
  rw [hc2] at hder
  exact ⟨hsub, hder⟩

end

end HeckeAnalytic
