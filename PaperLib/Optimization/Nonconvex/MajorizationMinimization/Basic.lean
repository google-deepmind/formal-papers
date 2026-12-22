/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Majorization–Minimization Descent and Scalar WMMSE Duality

Abstract surrogate majorization–minimization (MM) descent theory on sets (including strict
descent, `Nat.iterate` orbits, bounded-below convergence, telescoping summability, fixed-point
minimality, and normed-space Fréchet stationarity), together with the exact scalar affine MMSE
quadratic identity over `RCLike` fields and the natural- and arbitrary-base rate–WMMSE
variational duality identities and MM majorization.

## Main declarations

* **Majorization–minimization surrogate framework**:
  `PaperLib.Optimization.IsMajorizerOn`, `PaperLib.Optimization.isMajorizerOn_def`,
  `PaperLib.Optimization.isMajorizerOn_iff`, `PaperLib.Optimization.IsMajorizerOn.diag_eq`,
  `PaperLib.Optimization.IsMajorizerOn.le_surrogate`,
  `PaperLib.Optimization.IsMajorizerOn.le_of_le`, `PaperLib.Optimization.IsMajorizerOn.lt_of_lt`,
  `PaperLib.Optimization.IsMajorizerOn.lt_of_lt_surrogate`,
  `PaperLib.Optimization.IsMajorizerOn.lt_of_csInf_lt`,
  `PaperLib.Optimization.IsMajorizerOn.lt_of_exists_lt_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerOn.le_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerOn.antitone_of_step`,
  `PaperLib.Optimization.IsMajorizerOn.antitone_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerOn.iterate_mem`,
  `PaperLib.Optimization.IsMajorizerOn.antitone_iterate_of_step`,
  `PaperLib.Optimization.IsMajorizerOn.antitone_iterate_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerOn.tendsto_atTop_ciInf_of_step`,
  `PaperLib.Optimization.IsMajorizerOn.sum_range_surrogate_sub_le_sub`,
  `PaperLib.Optimization.IsMajorizerOn.sum_range_surrogate_sub_le`,
  `PaperLib.Optimization.IsMajorizerOn.summable_surrogate_sub_of_step`,
  `PaperLib.Optimization.IsMajorizerOn.tendsto_surrogate_sub_zero_of_step`,
  `PaperLib.Optimization.IsMajorizerOn.isMinOn_surrogate_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerOn.isMinOn_surrogate_of_fixed`,
  `PaperLib.Optimization.IsMajorizerOn.eq_self_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerOn.fixed_of_isMinOn_of_unique`.
* **Normed-space Fréchet stationarity**:
  `PaperLib.Optimization.hasFDerivAt_eq_of_eventually_le`,
  `PaperLib.Optimization.IsMajorizerOn.hasFDerivAt_eq_of_mem_interior`,
  `PaperLib.Optimization.IsMajorizerOn.hasFDerivAt_eq_of_univ`,
  `PaperLib.Optimization.fderiv_sub_nonneg_of_isMinOn_surrogate`,
  `PaperLib.Optimization.IsMajorizerOn.fderiv_sub_nonneg_of_isMinOn_of_univ`,
  `PaperLib.Optimization.fderiv_eq_zero_of_mem_interior_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerOn.fderiv_eq_zero_of_mem_interior_of_isMinOn`.
* **Scalar affine MMSE over `RCLike`**:
  `PaperLib.Optimization.mmseAffine`, `PaperLib.Optimization.mmseOptEqualizer`,
  `PaperLib.Optimization.mmseMin`, `PaperLib.Optimization.mmseAffine_def`,
  `PaperLib.Optimization.mmseOptEqualizer_def`, `PaperLib.Optimization.mmseMin_def`,
  `PaperLib.Optimization.mmseAffine_add_normSq_eq`,
  `PaperLib.Optimization.mmseMin_add_normSq_eq`,
  `PaperLib.Optimization.mmseAffine_eq_mmseMin_add`,
  `PaperLib.Optimization.mmseMin_le_mmseAffine`,
  `PaperLib.Optimization.mmseAffine_eq_mmseMin_iff`,
  `PaperLib.Optimization.isLeast_range_mmseAffine`,
  `PaperLib.Optimization.mmseMin_pos_of_normSq_lt`, `PaperLib.Optimization.mmseMin_le_one`,
  `PaperLib.Optimization.mmseMin_eq_inv_one_add_sinr`,
  `PaperLib.Optimization.sinr_eq_inv_mmseMin_sub_one`,
  `PaperLib.Optimization.logb_one_add_sinr_eq_neg_logb_mmseMin`,
  `PaperLib.Optimization.log_one_add_sinr_eq_neg_log_mmseMin`.
* **Scalar rate–WMMSE variational duality**:
  `PaperLib.Optimization.wmseNat`, `PaperLib.Optimization.wmseLogb`,
  `PaperLib.Optimization.wmseNat_def`, `PaperLib.Optimization.wmseLogb_def`,
  `PaperLib.Optimization.one_add_log_le_wmseNat`,
  `PaperLib.Optimization.wmseNat_eq_one_add_log_iff`,
  `PaperLib.Optimization.isLeast_image_Ioi_wmseNat`,
  `PaperLib.Optimization.isGreatest_image_Ioi_neg_log`,
  `PaperLib.Optimization.inv_log_add_logb_mul_eq`,
  `PaperLib.Optimization.inv_log_add_logb_le_wmseLogb`,
  `PaperLib.Optimization.wmseLogb_eq_min_iff`,
  `PaperLib.Optimization.isLeast_image_Ioi_wmseLogb`,
  `PaperLib.Optimization.isGreatest_image_Ioi_neg_logb`,
  `PaperLib.Optimization.isGreatest_image_Ioi_neg_logb'`,
  `PaperLib.Optimization.wmseLogb_inv_sub_min`,
  `PaperLib.Optimization.wmseLogb_inv_sub_min_nonneg`,
  `PaperLib.Optimization.wmseLogb_lt_wmseLogb_inv_of_ne_exp`,
  `PaperLib.Optimization.wmseLogb_mmseAffine_ge`,
  `PaperLib.Optimization.wmseLogb_mmseAffine_eq_min_iff`,
  `PaperLib.Optimization.isLeast_image_wmseLogb_mmseAffine`,
  `PaperLib.Optimization.isMajorizerOn_neg_logb_sinr`.
* **Concrete non-vacuity and sharpness witnesses**:
  `PaperLib.Optimization.exists_quadratic_majorizerOn_neg_sq`,
  `PaperLib.Optimization.not_isMajorizerOn_boundary_remark_surrogate`,
  `PaperLib.Optimization.boundary_stationarity_anchor_zero`,
  `PaperLib.Optimization.boundary_stationarity_counterexample`,
  `PaperLib.Optimization.wmseLogb_two_inv_not_min`,
  `PaperLib.Optimization.wmseLogb_two_three_halves_lt_one`.

## References

* Chengcheng Xu, Bruno Clerckx, Jianyun Zhang, *Multi-Antenna Joint Radar and Communications:
  Precoder Optimization and Weighted Sum-Rate vs Probing Power Tradeoff*, arXiv:2101.11957
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### Majorization–minimization surrogate framework -/

section MajorizationMinimization

/-- A bivariate surrogate `g : α → α → ℝ` majorizes `f : α → ℝ` on `s : Set α` when at every
anchor `x ∈ s`, `g x x = f x` and `f y ≤ g y x` for all `y ∈ s` (so `g · x` majorizes `f`
anchored at `x`). -/
def IsMajorizerOn {α : Type*} (f : α → ℝ) (g : α → α → ℝ) (s : Set α) : Prop :=
  ∀ x ∈ s, g x x = f x ∧ ∀ y ∈ s, f y ≤ g y x

/-- Defining formula for `PaperLib.Optimization.IsMajorizerOn`. -/
theorem isMajorizerOn_def {α : Type*} (f : α → ℝ) (g : α → α → ℝ) (s : Set α) :
    IsMajorizerOn f g s = (∀ x ∈ s, g x x = f x ∧ ∀ y ∈ s, f y ≤ g y x) := by
  rw [IsMajorizerOn]

/-- Unfolding equivalence for `PaperLib.Optimization.IsMajorizerOn`. -/
@[grind =]
theorem isMajorizerOn_iff {α : Type*} {f : α → ℝ} {g : α → α → ℝ} {s : Set α} :
    IsMajorizerOn f g s ↔ ∀ x ∈ s, g x x = f x ∧ ∀ y ∈ s, f y ≤ g y x :=
  Iff.rfl

namespace IsMajorizerOn

variable {α : Type*} {f : α → ℝ} {g : α → α → ℝ} {s : Set α}

/-- Tangency of a majorizer along the diagonal: `g x x = f x` for every `x ∈ s`. -/
theorem diag_eq (hg : IsMajorizerOn f g s) {x : α} (hx : x ∈ s) : g x x = f x :=
  (hg x hx).1

/-- Upper-bounding property of a majorizer: `f y ≤ g y x` for all `x, y ∈ s`. -/
theorem le_surrogate (hg : IsMajorizerOn f g s) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ g y x :=
  (hg x hx).2 y hy

/-- Fundamental single-step MM descent inequality: if `g y x ≤ g x x` with `x, y ∈ s`, then
`f y ≤ f x`. -/
theorem le_of_le (hg : IsMajorizerOn f g s) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hstep : g y x ≤ g x x) : f y ≤ f x :=
  (hg.le_surrogate hx hy).trans (hstep.trans_eq (hg.diag_eq hx))

/-- Strict single-step MM descent inequality: if `g y x < g x x` with `x, y ∈ s`, then
`f y < f x`. -/
theorem lt_of_lt (hg : IsMajorizerOn f g s) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hstep : g y x < g x x) : f y < f x :=
  (hg.le_surrogate hx hy).trans_lt (hstep.trans_eq (hg.diag_eq hx))

/-- Strict single-step MM descent from strict majorization gap `f y < g y x` and `g y x ≤ g x x`.
-/
theorem lt_of_lt_surrogate (hg : IsMajorizerOn f g s) {x : α} {y : α} (hx : x ∈ s)
    (hfg : f y < g y x) (hstep : g y x ≤ g x x) : f y < f x :=
  hfg.trans_le (hstep.trans_eq (hg.diag_eq hx))

/-- Strict single-step MM descent when a surrogate minimizer `y ∈ s` attains an infimum strictly
below `g x x`. -/
theorem lt_of_csInf_lt (hg : IsMajorizerOn f g s) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hs : s.Nonempty) (hbdd : BddBelow ((fun z ↦ g z x) '' s))
    (hymin : IsMinOn (fun z ↦ g z x) s y)
    (hlt : sInf ((fun z ↦ g z x) '' s) < g x x) : f y < f x := by
  have hle : g y x ≤ sInf ((fun z ↦ g z x) '' s) :=
    le_csInf (hs.image _) fun _ ⟨_, hz, hzx⟩ ↦ hzx ▸ hymin hz
  have hge : sInf ((fun z ↦ g z x) '' s) ≤ g y x :=
    csInf_le hbdd (Set.mem_image_of_mem _ hy)
  exact hg.lt_of_lt hx hy (le_antisymm hle hge ▸ hlt)

/-- Strict single-step MM descent when `y ∈ s` minimizes `z ↦ g z x` on `s` and some `z ∈ s`
strictly improves on `g x x`. -/
theorem lt_of_exists_lt_of_isMinOn (hg : IsMajorizerOn f g s) {x y : α} (hx : x ∈ s)
    (hy : y ∈ s) (hymin : IsMinOn (fun z ↦ g z x) s y)
    (hex : ∃ z ∈ s, g z x < g x x) : f y < f x := by
  rcases hex with ⟨z, hz, hzx⟩
  exact hg.lt_of_lt hx hy ((hymin hz).trans_lt hzx)

/-- Single-step MM descent from surrogate minimization on `s`: if `y ∈ s` minimizes `z ↦ g z x`
over `s` for an anchor `x ∈ s`, then `f y ≤ f x`. -/
theorem le_of_isMinOn (hg : IsMajorizerOn f g s) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hymin : IsMinOn (fun z ↦ g z x) s y) : f y ≤ f x :=
  hg.le_of_le hx hy (hymin hx)

/-- Monotonicity along an MM iterate sequence satisfying surrogate descent `g (x (n + 1)) (x n) ≤
g (x n) (x n)` at every step. -/
theorem antitone_of_step (hg : IsMajorizerOn f g s) {x : ℕ → α} (hx : ∀ n, x n ∈ s)
    (hstep : ∀ n, g (x (n + 1)) (x n) ≤ g (x n) (x n)) :
    Antitone (fun n ↦ f (x n)) :=
  antitone_nat_of_succ_le fun n ↦ hg.le_of_le (hx n) (hx (n + 1)) (hstep n)

/-- Monotonicity along an MM iterate sequence generated by minimizing `z ↦ g z (x n)` over `s`. -/
theorem antitone_of_isMinOn (hg : IsMajorizerOn f g s) {x : ℕ → α} (hx : ∀ n, x n ∈ s)
    (hmin : ∀ n, IsMinOn (fun z ↦ g z (x n)) s (x (n + 1))) :
    Antitone (fun n ↦ f (x n)) :=
  hg.antitone_of_step hx fun n ↦ hmin n (hx n)

/-- Forward invariance of `s` along the `Nat.iterate` orbit `k ↦ T^[k] x₀` for a self-map
`T` preserving `s`. -/
theorem iterate_mem {T : α → α} (hT : ∀ y ∈ s, T y ∈ s) {x₀ : α} (hx₀ : x₀ ∈ s)
    (k : ℕ) : T^[k] x₀ ∈ s := by
  induction k with
  | zero => exact hx₀
  | succ k ih => simpa only [Function.iterate_succ_apply'] using hT _ ih

/-- Monotonicity along a `Nat.iterate` MM orbit `k ↦ T^[k] x₀` for a surrogate-improving map
`T`. -/
theorem antitone_iterate_of_step (hg : IsMajorizerOn f g s) {T : α → α}
    (hT : ∀ y ∈ s, T y ∈ s) (hstep : ∀ y ∈ s, g (T y) y ≤ g y y) {x₀ : α}
    (hx₀ : x₀ ∈ s) : Antitone (fun k ↦ f (T^[k] x₀)) :=
  hg.antitone_of_step (iterate_mem hT hx₀) fun k ↦ by
    simpa only [Function.iterate_succ_apply'] using hstep _ (iterate_mem hT hx₀ k)

/-- Monotonicity along a `Nat.iterate` MM orbit `k ↦ T^[k] x₀` for an exact surrogate-minimizing
map `T`. -/
theorem antitone_iterate_of_isMinOn (hg : IsMajorizerOn f g s) {T : α → α}
    (hT : ∀ y ∈ s, T y ∈ s) (hmin : ∀ y ∈ s, IsMinOn (fun z ↦ g z y) s (T y))
    {x₀ : α} (hx₀ : x₀ ∈ s) : Antitone (fun k ↦ f (T^[k] x₀)) :=
  hg.antitone_iterate_of_step hT (fun y hy ↦ hmin y hy hy) hx₀

/-- Bounded-below monotone convergence of objective values along a surrogate-improving MM sequence
to `⨅ n, f (x n) ≥ fstar`. -/
theorem tendsto_atTop_ciInf_of_step (hg : IsMajorizerOn f g s) {x : ℕ → α}
    (hx : ∀ n, x n ∈ s) (hstep : ∀ n, g (x (n + 1)) (x n) ≤ g (x n) (x n))
    {fstar : ℝ} (hbd : ∀ y ∈ s, fstar ≤ f y) :
    fstar ≤ ⨅ n, f (x n) ∧
      Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (⨅ n, f (x n))) := by
  have hbdd : BddBelow (Set.range fun n ↦ f (x n)) :=
    ⟨fstar, by rintro _ ⟨n, rfl⟩; exact hbd _ (hx n)⟩
  exact ⟨le_ciInf fun n ↦ hbd _ (hx n), tendsto_atTop_ciInf (hg.antitone_of_step hx hstep) hbdd⟩

/-- Finite-horizon telescoping upper bound on cumulative surrogate decreases. -/
theorem sum_range_surrogate_sub_le_sub (hg : IsMajorizerOn f g s) {x : ℕ → α}
    (hx : ∀ n, x n ∈ s) (K : ℕ) :
    ∑ k ∈ Finset.range K, (g (x k) (x k) - g (x (k + 1)) (x k)) ≤ f (x 0) - f (x K) := by
  have hterm : ∀ k ∈ Finset.range K,
      g (x k) (x k) - g (x (k + 1)) (x k) ≤ f (x k) - f (x (k + 1)) := fun k _ ↦ by
    rw [hg.diag_eq (hx k)]
    exact sub_le_sub_left (hg.le_surrogate (hx k) (hx (k + 1))) _
  exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_range_sub' (fun k ↦ f (x k)) K)

/-- Finite-horizon upper bound `f (x 0) - fstar` on cumulative surrogate decreases when `f` is
bounded below by `fstar` on `s`. -/
theorem sum_range_surrogate_sub_le (hg : IsMajorizerOn f g s) {x : ℕ → α}
    (hx : ∀ n, x n ∈ s) {fstar : ℝ} (hbd : ∀ y ∈ s, fstar ≤ f y) (K : ℕ) :
    ∑ k ∈ Finset.range K, (g (x k) (x k) - g (x (k + 1)) (x k)) ≤ f (x 0) - fstar :=
  (hg.sum_range_surrogate_sub_le_sub hx K).trans (sub_le_sub_left (hbd _ (hx K)) _)

/-- Summability and `tsum` bound `≤ f (x 0) - fstar` for surrogate decreases along a bounded-below
MM sequence. -/
theorem summable_surrogate_sub_of_step (hg : IsMajorizerOn f g s) {x : ℕ → α}
    (hx : ∀ n, x n ∈ s) (hstep : ∀ n, g (x (n + 1)) (x n) ≤ g (x n) (x n))
    {fstar : ℝ} (hbd : ∀ y ∈ s, fstar ≤ f y) :
    Summable (fun k ↦ g (x k) (x k) - g (x (k + 1)) (x k)) ∧
      ∑' k, (g (x k) (x k) - g (x (k + 1)) (x k)) ≤ f (x 0) - fstar := by
  have hnonneg : ∀ k, 0 ≤ g (x k) (x k) - g (x (k + 1)) (x k) :=
    fun k ↦ sub_nonneg.2 (hstep k)
  have hle : ∀ K, ∑ k ∈ Finset.range K, (g (x k) (x k) - g (x (k + 1)) (x k)) ≤ f (x 0) - fstar :=
    fun K ↦ hg.sum_range_surrogate_sub_le hx hbd K
  exact ⟨summable_of_sum_range_le hnonneg hle, Real.tsum_le_of_sum_range_le hnonneg hle⟩

/-- Vanishing of per-step surrogate decrease `g (x k) (x k) - g (x (k + 1)) (x k) → 0` along a
bounded-below MM sequence. -/
theorem tendsto_surrogate_sub_zero_of_step (hg : IsMajorizerOn f g s) {x : ℕ → α}
    (hx : ∀ n, x n ∈ s) (hstep : ∀ n, g (x (n + 1)) (x n) ≤ g (x n) (x n))
    {fstar : ℝ} (hbd : ∀ y ∈ s, fstar ≤ f y) :
    Filter.Tendsto (fun k ↦ g (x k) (x k) - g (x (k + 1)) (x k)) Filter.atTop (nhds 0) :=
  (hg.summable_surrogate_sub_of_step hx hstep hbd).1.tendsto_atTop_zero

/-- Any minimizer `x ∈ s` of `f` on `s` is also a minimizer on `s` of the anchored surrogate
`z ↦ g z x`. -/
theorem isMinOn_surrogate_of_isMinOn (hg : IsMajorizerOn f g s) {x : α} (hx : x ∈ s)
    (hmin : IsMinOn f s x) : IsMinOn (fun z ↦ g z x) s x := fun y hy ↦ by
  change g x x ≤ g y x
  calc
    g x x = f x := hg.diag_eq hx
    _ ≤ f y := hmin hy
    _ ≤ g y x := hg.le_surrogate hx hy

/-- Any fixed point `T y = y` of an exact MM update minimizes the anchored surrogate `z ↦ g z y`
on `s` and satisfies `f y ≤ g z y` for all `z ∈ s`. -/
theorem isMinOn_surrogate_of_fixed (hg : IsMajorizerOn f g s) {T : α → α} {y : α}
    (hy : y ∈ s) (hfix : T y = y) (hmin : IsMinOn (fun z ↦ g z y) s (T y)) :
    IsMinOn (fun z ↦ g z y) s y ∧ ∀ z ∈ s, f y ≤ g z y := by
  rw [hfix] at hmin
  exact ⟨hmin, fun z hz ↦ (hg.diag_eq hy).symm.trans_le (hmin hz)⟩

/-- An exact MM update applied at a global minimizer `y ∈ s` preserves both objective and
surrogate values: `f (T y) = f y` and `g (T y) y = g y y`. -/
theorem eq_self_of_isMinOn (hg : IsMajorizerOn f g s) {T : α → α} {y : α}
    (hy : y ∈ s) (hminf : IsMinOn f s y) (hTy : T y ∈ s)
    (hming : IsMinOn (fun z ↦ g z y) s (T y)) :
    f (T y) = f y ∧ g (T y) y = g y y := by
  have hf_eq : f (T y) = f y := le_antisymm (hg.le_of_isMinOn hy hTy hming) (hminf hTy)
  have hg_le : g (T y) y ≤ g y y := hming hy
  have hg_ge : g y y ≤ g (T y) y := by
    calc
      g y y = f y := hg.diag_eq hy
      _ ≤ f (T y) := hminf hTy
      _ ≤ g (T y) y := hg.le_surrogate hy hTy
  exact ⟨hf_eq, le_antisymm hg_le hg_ge⟩

/-- When `g (·, y)` has at most one minimizer on `s`, any exact MM update fixes every global
minimizer `y ∈ s` of `f`. -/
theorem fixed_of_isMinOn_of_unique (hg : IsMajorizerOn f g s) {T : α → α} {y : α}
    (hy : y ∈ s) (hminf : IsMinOn f s y) (hTy : T y ∈ s)
    (hming : IsMinOn (fun z ↦ g z y) s (T y))
    (huniq : ∀ z₁ ∈ s, ∀ z₂ ∈ s,
      IsMinOn (fun w ↦ g w y) s z₁ → IsMinOn (fun w ↦ g w y) s z₂ → z₁ = z₂) :
    T y = y :=
  huniq (T y) hTy y hy hming (hg.isMinOn_surrogate_of_isMinOn hy hminf)

end IsMajorizerOn

end MajorizationMinimization

/-! ### Normed-space Fréchet first-order stationarity -/

section NormedStationarity

/-- If `g y y = f y` and `f ≤ g · y` holds on a neighborhood of `y` in a real normed space, then
equal differentiability at `y` forces `f' = g'`. -/
theorem hasFDerivAt_eq_of_eventually_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {g : X → X → ℝ} {y : X} {f' g' : X →L[ℝ] ℝ}
    (hdiag : g y y = f y) (hle : ∀ᶠ x in nhds y, f x ≤ g x y)
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt (fun x ↦ g x y) g' y) :
    f' = g' := by
  have hmin : IsLocalMin (fun x ↦ g x y - f x) y :=
    hle.mono fun x hx ↦ by dsimp only; linarith
  have hzero : g' - f' = 0 := hmin.hasFDerivAt_eq_zero (hg.sub hf)
  exact (sub_eq_zero.1 hzero).symm

/-- Fréchet tangency `f' = g'` at an interior point `y ∈ interior C` for a majorizer `g` of `f`
on `C`. -/
theorem IsMajorizerOn.hasFDerivAt_eq_of_mem_interior {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} {g : X → X → ℝ} {C : Set X} {y : X}
    {f' g' : X →L[ℝ] ℝ} (hg : IsMajorizerOn f g C) (hy : y ∈ interior C)
    (hf : HasFDerivAt f f' y) (hg' : HasFDerivAt (fun x ↦ g x y) g' y) :
    f' = g' := by
  have hyC : y ∈ C := interior_subset hy
  have hle : ∀ᶠ x in nhds y, f x ≤ g x y :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hy) fun x hx ↦ hg.le_surrogate hyC hx
  exact hasFDerivAt_eq_of_eventually_le (hg.diag_eq hyC) hle hf hg'

/-- Fréchet tangency `f' = g'` for a global majorizer `g` of `f` on `Set.univ`. -/
theorem IsMajorizerOn.hasFDerivAt_eq_of_univ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} {g : X → X → ℝ} {y : X} {f' g' : X →L[ℝ] ℝ}
    (hg : IsMajorizerOn f g Set.univ) (hf : HasFDerivAt f f' y)
    (hg' : HasFDerivAt (fun x ↦ g x y) g' y) :
    f' = g' :=
  hg.hasFDerivAt_eq_of_mem_interior (by simp) hf hg'

/-- First-order variational inequality `0 ≤ f' (x - y)` on a convex set `C` at any minimizer
`y ∈ C` of `g · y` when `f ≤ g · y` holds on a neighborhood of `y` and `g y y = f y`. -/
theorem fderiv_sub_nonneg_of_isMinOn_surrogate {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} {g : X → X → ℝ} {C : Set X} {y : X}
    {f' g' : X →L[ℝ] ℝ} (hC : Convex ℝ C) (hy : y ∈ C) (hdiag : g y y = f y)
    (hle : ∀ᶠ x in nhds y, f x ≤ g x y) (hf : HasFDerivAt f f' y)
    (hg : HasFDerivAt (fun x ↦ g x y) g' y) (hmin : IsMinOn (fun x ↦ g x y) C y) :
    ∀ x ∈ C, 0 ≤ f' (x - y) := by
  have hfg : f' = g' := hasFDerivAt_eq_of_eventually_le hdiag hle hf hg
  intro x hx
  rw [hfg]
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (y + t • (x - y)) y) (g' (x - y)) 0 :=
    hg.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have hslope := hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 : ℝ) ≤ t⁻¹ • (g (y + (0 + t) • (x - y)) y - g (y + (0 : ℝ) • (x - y)) y) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have hmem : y + t • (x - y) ∈ C :=
      hC.add_smul_sub_mem hy hx (Set.mem_Icc.2 ⟨ht.1.le, ht.2⟩)
    have hdiff : 0 ≤ g (y + t • (x - y)) y - g y y := sub_nonneg.2 (hmin hmem)
    simpa [smul_eq_mul] using mul_nonneg (inv_nonneg.2 ht.1.le) hdiff
  exact ge_of_tendsto hslope hev

/-- First-order variational inequality `0 ≤ f' (x - y)` on a convex set `C` for a global
majorizer `g` of `f` on `Set.univ`. -/
theorem IsMajorizerOn.fderiv_sub_nonneg_of_isMinOn_of_univ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} {g : X → X → ℝ} {C : Set X} {y : X}
    {f' g' : X →L[ℝ] ℝ} (hg : IsMajorizerOn f g Set.univ) (hC : Convex ℝ C) (hy : y ∈ C)
    (hf : HasFDerivAt f f' y) (hg' : HasFDerivAt (fun x ↦ g x y) g' y)
    (hmin : IsMinOn (fun x ↦ g x y) C y) :
    ∀ x ∈ C, 0 ≤ f' (x - y) :=
  fderiv_sub_nonneg_of_isMinOn_surrogate hC hy (hg.diag_eq (Set.mem_univ y))
    (Filter.Eventually.of_forall fun x ↦ hg.le_surrogate (Set.mem_univ y) (Set.mem_univ x))
    hf hg' hmin

/-- Unconstrained Fréchet stationarity `f' = 0` at an interior minimizer `y ∈ interior C` of
`g · y` when `g y y = f y` and `f ≤ g · y` holds on a neighborhood of `y`. -/
theorem fderiv_eq_zero_of_mem_interior_of_isMinOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} {g : X → X → ℝ} {C : Set X} {y : X}
    {f' g' : X →L[ℝ] ℝ} (hy : y ∈ interior C) (hdiag : g y y = f y)
    (hle : ∀ᶠ x in nhds y, f x ≤ g x y) (hf : HasFDerivAt f f' y)
    (hg : HasFDerivAt (fun x ↦ g x y) g' y) (hmin : IsMinOn (fun x ↦ g x y) C y) :
    f' = 0 := by
  have hfg : f' = g' := hasFDerivAt_eq_of_eventually_le hdiag hle hf hg
  have hloc : IsLocalMin (fun x ↦ g x y) y := hmin.isLocalMin (mem_interior_iff_mem_nhds.1 hy)
  exact hfg.trans (hloc.hasFDerivAt_eq_zero hg)

/-- Unconstrained Fréchet stationarity `f' = 0` at an interior minimizer `y ∈ interior C` of
`g · y` for a majorizer `g` of `f` on `C`. -/
theorem IsMajorizerOn.fderiv_eq_zero_of_mem_interior_of_isMinOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} {g : X → X → ℝ} {C : Set X} {y : X}
    {f' g' : X →L[ℝ] ℝ} (hg : IsMajorizerOn f g C) (hy : y ∈ interior C)
    (hf : HasFDerivAt f f' y) (hg' : HasFDerivAt (fun x ↦ g x y) g' y)
    (hmin : IsMinOn (fun x ↦ g x y) C y) :
    f' = 0 := by
  have hyC : y ∈ C := interior_subset hy
  have hle : ∀ᶠ x in nhds y, f x ≤ g x y :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hy) fun x hx ↦ hg.le_surrogate hyC hx
  exact PaperLib.Optimization.fderiv_eq_zero_of_mem_interior_of_isMinOn hy (hg.diag_eq hyC) hle
    hf hg' hmin

end NormedStationarity

/-! ### Scalar affine MMSE over `RCLike` -/

section ScalarMMSE

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Scalar affine MMSE objective `‖g‖^2 * T - 2 * \mathrm{Re}(g * c) + 1` for received power
`T : ℝ`, cross-correlation / channel `c : 𝕜`, and scalar equalizer `g : 𝕜`. -/
noncomputable def mmseAffine (T : ℝ) (c g : 𝕜) : ℝ :=
  ‖g‖ ^ 2 * T - 2 * RCLike.re (g * c) + 1

/-- Defining formula for `PaperLib.Optimization.mmseAffine`. -/
theorem mmseAffine_def (T : ℝ) (c g : 𝕜) :
    mmseAffine T c g = ‖g‖ ^ 2 * T - 2 * RCLike.re (g * c) + 1 := by
  rw [mmseAffine]

/-- Scalar MMSE-optimal linear equalizer `star c / T` for received power `T : ℝ` and channel
`c : 𝕜`. -/
noncomputable def mmseOptEqualizer (T : ℝ) (c : 𝕜) : 𝕜 :=
  star c / (T : 𝕜)

/-- Defining formula for `PaperLib.Optimization.mmseOptEqualizer`. -/
theorem mmseOptEqualizer_def (T : ℝ) (c : 𝕜) :
    mmseOptEqualizer T c = star c / (T : 𝕜) := by
  rw [mmseOptEqualizer]

/-- Minimum scalar MMSE value `(T - ‖c‖^2) / T` for received power `T : ℝ` and channel
`c : 𝕜`. -/
noncomputable def mmseMin (T : ℝ) (c : 𝕜) : ℝ :=
  (T - ‖c‖ ^ 2) / T

/-- Defining formula for `PaperLib.Optimization.mmseMin`. -/
theorem mmseMin_def (T : ℝ) (c : 𝕜) :
    mmseMin T c = (T - ‖c‖ ^ 2) / T := by
  rw [mmseMin]

/-- Channel-plus-noise MSE expansion `‖u * a - 1‖^2 + N * ‖u‖^2 = mmseAffine (‖a‖^2 + N) a u`.
-/
theorem mmseAffine_add_normSq_eq (N : ℝ) (a u : 𝕜) :
    ‖u * a - 1‖ ^ 2 + N * ‖u‖ ^ 2 = mmseAffine (‖a‖ ^ 2 + N) a u := by
  rw [mmseAffine_def, ← RCLike.normSq_eq_def', RCLike.normSq_sub, RCLike.normSq_eq_def',
    RCLike.normSq_eq_def', norm_mul, mul_pow, norm_one, one_pow, map_one, mul_one]
  ring

/-- Minimum MSE formula `mmseMin (‖a‖^2 + N) a = N / (‖a‖^2 + N)`. -/
theorem mmseMin_add_normSq_eq (N : ℝ) (a : 𝕜) :
    mmseMin (‖a‖ ^ 2 + N) a = N / (‖a‖ ^ 2 + N) := by
  rw [mmseMin_def, add_sub_cancel_left]

/-- Evaluating `PaperLib.Optimization.mmseAffine` at equalizer `0` yields `1`. -/
@[simp, grind =]
theorem mmseAffine_zero_right (T : ℝ) (c : 𝕜) : mmseAffine T c 0 = 1 := by
  simp [mmseAffine_def]

/-- Evaluating `PaperLib.Optimization.mmseAffine` at zero channel `c = 0` yields
`‖g‖^2 * T + 1`. -/
@[simp, grind =]
theorem mmseAffine_zero_channel (T : ℝ) (g : 𝕜) :
    mmseAffine T (0 : 𝕜) g = ‖g‖ ^ 2 * T + 1 := by
  simp [mmseAffine_def]

/-- Evaluating `PaperLib.Optimization.mmseAffine` at received power `T = 0`. -/
@[simp, grind =]
theorem mmseAffine_zero_power (c g : 𝕜) :
    mmseAffine 0 c g = -(2 * RCLike.re (g * c)) + 1 := by
  simp [mmseAffine_def]

/-- The MMSE-optimal equalizer vanishes when `c = 0`. -/
@[simp, grind =]
theorem mmseOptEqualizer_zero_right (T : ℝ) : mmseOptEqualizer T (0 : 𝕜) = 0 := by
  simp [mmseOptEqualizer_def]

/-- The MMSE-optimal equalizer reduces to `0` at `T = 0` under totalized division. -/
@[simp, grind =]
theorem mmseOptEqualizer_zero_left (c : 𝕜) : mmseOptEqualizer 0 c = 0 := by
  simp [mmseOptEqualizer_def]

/-- Totalized value of `PaperLib.Optimization.mmseMin` at `T = 0`. -/
@[simp, grind =]
theorem mmseMin_zero_left (c : 𝕜) : mmseMin 0 c = 0 := by
  simp [mmseMin_def]

/-- At zero channel `c = 0` and nonzero `T`, `PaperLib.Optimization.mmseMin` equals `1`. -/
@[simp]
theorem mmseMin_zero_right {T : ℝ} (hT : T ≠ 0) : mmseMin T (0 : 𝕜) = 1 := by
  simp [mmseMin_def, hT]

/-- Exact completion-of-squares identity for the scalar affine MMSE objective when `T ≠ 0`. -/
theorem mmseAffine_eq_mmseMin_add {T : ℝ} (hT : T ≠ 0) (c g : 𝕜) :
    mmseAffine T c g = mmseMin T c + T * ‖g - mmseOptEqualizer T c‖ ^ 2 := by
  rw [mmseAffine_def, mmseMin_def, mmseOptEqualizer_def]
  have hnorm : ‖g - star c / (T : 𝕜)‖ ^ 2 =
      ‖g‖ ^ 2 + ‖c‖ ^ 2 / (T * T) - 2 * (RCLike.re (g * c) / T) := by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_sub]
    have hconj : star (star c / (T : 𝕜)) = c / (T : 𝕜) := by
      rw [star_div₀, star_star, RCLike.star_def, RCLike.conj_ofReal]
    have hnsq : RCLike.normSq (star c / (T : 𝕜)) = ‖c‖ ^ 2 / (T * T) := by
      rw [RCLike.normSq_div, RCLike.star_def, RCLike.normSq_conj, RCLike.normSq_eq_def',
        RCLike.normSq_apply, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, add_zero]
    have hre : RCLike.re (g * star (star c / (T : 𝕜))) = RCLike.re (g * c) / T := by
      rw [hconj, ← mul_div_assoc, RCLike.div_re_ofReal]
    rw [RCLike.normSq_eq_def', hnsq, ← RCLike.star_def, hre]
  rw [hnorm]
  field_simp
  ring

/-- Evaluating `PaperLib.Optimization.mmseAffine` at `mmseOptEqualizer T c` attains
`mmseMin T c` for `T ≠ 0`. -/
@[simp]
theorem mmseAffine_mmseOptEqualizer {T : ℝ} (hT : T ≠ 0) (c : 𝕜) :
    mmseAffine T c (mmseOptEqualizer T c) = mmseMin T c := by
  simp [mmseAffine_eq_mmseMin_add hT]

/-- For `0 < T`, `mmseMin T c` globally lower-bounds `mmseAffine T c g`. -/
theorem mmseMin_le_mmseAffine {T : ℝ} (hT : 0 < T) (c g : 𝕜) :
    mmseMin T c ≤ mmseAffine T c g := by
  rw [mmseAffine_eq_mmseMin_add hT.ne' c g]
  have hnonneg : 0 ≤ T * ‖g - mmseOptEqualizer T c‖ ^ 2 := by positivity
  linarith

/-- For `0 < T`, `mmseAffine T c g` attains `mmseMin T c` if and only if
`g = mmseOptEqualizer T c`. -/
theorem mmseAffine_eq_mmseMin_iff {T : ℝ} (hT : 0 < T) (c g : 𝕜) :
    mmseAffine T c g = mmseMin T c ↔ g = mmseOptEqualizer T c := by
  rw [mmseAffine_eq_mmseMin_add hT.ne' c g, add_eq_left, mul_eq_zero, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, or_iff_right hT.ne']

/-- For `0 < T`, `mmseMin T c` is the least element of the range of `g ↦ mmseAffine T c g`. -/
theorem isLeast_range_mmseAffine {T : ℝ} (hT : 0 < T) (c : 𝕜) :
    IsLeast (Set.range (mmseAffine T c)) (mmseMin T c) := by
  refine ⟨⟨mmseOptEqualizer T c, mmseAffine_mmseOptEqualizer hT.ne' c⟩, ?_⟩
  rintro y ⟨g, rfl⟩
  exact mmseMin_le_mmseAffine hT c g

/-- When `‖c‖^2 < T`, the minimum scalar MMSE is strictly positive. -/
theorem mmseMin_pos_of_normSq_lt {T : ℝ} {c : 𝕜} (h : ‖c‖ ^ 2 < T) :
    0 < mmseMin T c := by
  rw [mmseMin_def]
  exact div_pos (sub_pos.2 h) ((sq_nonneg ‖c‖).trans_lt h)

/-- For `0 < T`, the minimum scalar MMSE satisfies `mmseMin T c ≤ 1`. -/
theorem mmseMin_le_one {T : ℝ} (hT : 0 < T) (c : 𝕜) : mmseMin T c ≤ 1 := by
  rw [mmseMin_def]
  exact div_le_one_of_le₀ (sub_le_self T (sq_nonneg ‖c‖)) hT.le

/-- Exact relation between scalar SINR `‖c‖^2 / I` and `mmseMin (‖c‖^2 + I) c` for `0 < I`. -/
theorem sinr_eq_inv_mmseMin_sub_one (c : 𝕜) {I : ℝ} (hI : 0 < I) :
    ‖c‖ ^ 2 / I = (mmseMin (‖c‖ ^ 2 + I) c)⁻¹ - 1 := by
  rw [mmseMin_def, add_sub_cancel_left, inv_div]
  have hI0 : I ≠ 0 := hI.ne'
  field_simp
  ring

/-- Reciprocal relation `mmseMin (‖c‖^2 + I) c = (1 + ‖c‖^2 / I)⁻¹` for `0 < I`. -/
theorem mmseMin_eq_inv_one_add_sinr (c : 𝕜) {I : ℝ} (hI : 0 < I) :
    mmseMin (‖c‖ ^ 2 + I) c = (1 + ‖c‖ ^ 2 / I)⁻¹ := by
  rw [sinr_eq_inv_mmseMin_sub_one c hI]
  ring_nf
  rw [inv_inv]

/-- Base-`b` Shannon rate identity `log_b (1 + ‖c‖^2 / I) = -log_b (mmseMin (‖c‖^2 + I) c)` for
`1 < b` and `0 < I`. -/
theorem logb_one_add_sinr_eq_neg_logb_mmseMin {b : ℝ} (hb : 1 < b) (c : 𝕜) {I : ℝ}
    (hI : 0 < I) :
    Real.logb b (1 + ‖c‖ ^ 2 / I) = -Real.logb b (mmseMin (‖c‖ ^ 2 + I) c) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hm : 0 < mmseMin (‖c‖ ^ 2 + I) c := by
    rw [mmseMin_def, add_sub_cancel_left]
    positivity
  rw [Real.logb_eq_iff_rpow_eq hb0 hb.ne' (by positivity),
    Real.rpow_neg hb0.le, Real.rpow_logb hb0 hb.ne' hm, sinr_eq_inv_mmseMin_sub_one c hI]
  ring

/-- Natural-logarithm Shannon rate identity `\mathrm{log}(1 + ‖c‖^2 / I) =
-\mathrm{log}(mmseMin (‖c‖^2 + I) c)` for `0 < I`. -/
theorem log_one_add_sinr_eq_neg_log_mmseMin (c : 𝕜) {I : ℝ} (hI : 0 < I) :
    Real.log (1 + ‖c‖ ^ 2 / I) = -Real.log (mmseMin (‖c‖ ^ 2 + I) c) := by
  have hinv : 1 + ‖c‖ ^ 2 / I = (mmseMin (‖c‖ ^ 2 + I) c)⁻¹ := by
    rw [sinr_eq_inv_mmseMin_sub_one c hI]
    ring
  rw [hinv, Real.log_inv]

end ScalarMMSE

/-! ### Scalar rate–WMMSE variational duality -/

section WMMSEDuality

/-- Natural-logarithm weighted MSE variational objective `w * ε - \mathrm{log} w`. -/
noncomputable def wmseNat (w ε : ℝ) : ℝ :=
  w * ε - Real.log w

/-- Defining formula for `PaperLib.Optimization.wmseNat`. -/
theorem wmseNat_def (w ε : ℝ) : wmseNat w ε = w * ε - Real.log w := by
  rw [wmseNat]

/-- Base-`b` weighted MSE variational objective `w * ε - \mathrm{log}_b w`. -/
noncomputable def wmseLogb (b w ε : ℝ) : ℝ :=
  w * ε - Real.logb b w

/-- Defining formula for `PaperLib.Optimization.wmseLogb`. -/
theorem wmseLogb_def (b w ε : ℝ) : wmseLogb b w ε = w * ε - Real.logb b w := by
  rw [wmseLogb]

/-- Totalized value of `PaperLib.Optimization.wmseNat` at `w = 0`. -/
@[simp, grind =]
theorem wmseNat_zero_left (ε : ℝ) : wmseNat 0 ε = 0 := by
  simp [wmseNat_def]

/-- Evaluating `PaperLib.Optimization.wmseNat` at unit weight `w = 1` gives `ε`. -/
@[simp, grind =]
theorem wmseNat_one_left (ε : ℝ) : wmseNat 1 ε = ε := by
  simp [wmseNat_def]

/-- Totalized value of `PaperLib.Optimization.wmseLogb` at `w = 0`. -/
@[simp, grind =]
theorem wmseLogb_zero_weight (b ε : ℝ) : wmseLogb b 0 ε = 0 := by
  simp [wmseLogb_def]

/-- Evaluating `PaperLib.Optimization.wmseLogb` at unit weight `w = 1` gives `ε`. -/
@[simp, grind =]
theorem wmseLogb_one_weight (b ε : ℝ) : wmseLogb b 1 ε = ε := by
  simp [wmseLogb_def]

/-- Totalized value of `PaperLib.Optimization.wmseLogb` at base `b = 0`. -/
@[simp, grind =]
theorem wmseLogb_zero_base (w ε : ℝ) : wmseLogb 0 w ε = w * ε := by
  simp [wmseLogb_def, Real.logb_zero_left]

/-- Totalized value of `PaperLib.Optimization.wmseLogb` at base `b = 1`. -/
@[simp, grind =]
theorem wmseLogb_one_base (w ε : ℝ) : wmseLogb 1 w ε = w * ε := by
  simp [wmseLogb_def, Real.logb_one_left]

/-- Natural-base WMMSE variational inequality: `1 + \mathrm{log} ε ≤ w * ε - \mathrm{log} w`
for `0 < w` and `0 < ε`. -/
theorem one_add_log_le_wmseNat {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    1 + Real.log ε ≤ wmseNat w ε := by
  rw [wmseNat_def]
  have hle : Real.log (w * ε) ≤ w * ε - 1 := Real.log_le_sub_one_of_pos (mul_pos hw hε)
  rw [Real.log_mul hw.ne' hε.ne'] at hle
  linarith

/-- Characterization of equality in the natural-base WMMSE variational inequality:
`wmseNat w ε = 1 + \mathrm{log} ε` if and only if `w = ε⁻¹`. -/
theorem wmseNat_eq_one_add_log_iff {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    wmseNat w ε = 1 + Real.log ε ↔ w = ε⁻¹ := by
  constructor
  · intro heq
    rw [wmseNat_def] at heq
    have hlog : Real.log (w * ε) = w * ε - 1 := by
      rw [Real.log_mul hw.ne' hε.ne']
      linarith
    have hmul : w * ε = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos (mul_pos hw hε) hne]
    exact eq_inv_of_mul_eq_one_left hmul
  · rintro rfl
    rw [wmseNat_def, inv_mul_cancel₀ hε.ne', Real.log_inv]
    ring

/-- For `0 < ε`, `1 + \mathrm{log} ε` is the least element of `(fun w ↦ wmseNat w ε) '' (0, ∞)`. -/
theorem isLeast_image_Ioi_wmseNat {ε : ℝ} (hε : 0 < ε) :
    IsLeast ((fun w ↦ wmseNat w ε) '' Set.Ioi 0) (1 + Real.log ε) := by
  refine ⟨⟨ε⁻¹, inv_pos.2 hε, (wmseNat_eq_one_add_log_iff (inv_pos.2 hε) hε).2 rfl⟩, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  exact one_add_log_le_wmseNat hw hε

/-- Dual maximization form of natural-logarithm WMMSE duality: for `0 < ε`, `-\mathrm{log} ε`
is the greatest element of `(fun w ↦ 1 + Real.log w - w * ε) '' (0, ∞)`. -/
theorem isGreatest_image_Ioi_neg_log {ε : ℝ} (hε : 0 < ε) :
    IsGreatest ((fun w ↦ 1 + Real.log w - w * ε) '' Set.Ioi 0) (-Real.log ε) := by
  refine ⟨⟨ε⁻¹, inv_pos.2 hε, ?_⟩, ?_⟩
  · dsimp only
    rw [Real.log_inv, inv_mul_cancel₀ hε.ne']
    ring
  · rintro y ⟨w, hw, rfl⟩
    dsimp only
    have h := one_add_log_le_wmseNat hw hε
    rw [wmseNat_def] at h
    linarith

/-- Equivalence of the two forms of the base-`b` WMMSE minimum value:
`(Real.log b)⁻¹ + Real.logb b (ε * Real.log b) = (1 + Real.log (Real.log b)) / Real.log b +
Real.logb b ε`. -/
theorem inv_log_add_logb_mul_eq {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    (Real.log b)⁻¹ + Real.logb b (ε * Real.log b) =
      (1 + Real.log (Real.log b)) / Real.log b + Real.logb b ε := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  rw [Real.logb_mul hε.ne' hLb.ne', Real.logb, Real.logb]
  field_simp
  ring

/-- Arbitrary-base WMMSE variational inequality for `1 < b`, `0 < w`, `0 < ε`. -/
theorem inv_log_add_logb_le_wmseLogb {b w ε : ℝ} (hb : 1 < b) (hw : 0 < w) (hε : 0 < ε) :
    (Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε ≤ wmseLogb b w ε := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  have hnat : 1 + Real.log (ε * Real.log b) ≤ wmseNat w (ε * Real.log b) :=
    one_add_log_le_wmseNat hw (mul_pos hε hLb)
  have hdiv : (1 + Real.log (ε * Real.log b)) / Real.log b ≤
      wmseNat w (ε * Real.log b) / Real.log b :=
    div_le_div_of_nonneg_right hnat hLb.le
  have hlhs : (1 + Real.log (ε * Real.log b)) / Real.log b =
      (Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε := by
    rw [Real.log_mul hε.ne' hLb.ne', Real.logb, Real.logb]
    field_simp
    ring
  have hrhs : wmseNat w (ε * Real.log b) / Real.log b = wmseLogb b w ε := by
    rw [wmseNat_def, wmseLogb_def, Real.logb]
    field_simp
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- Characterization of equality in the base-`b` WMMSE variational inequality:
`wmseLogb b w ε` attains its minimum at `w = (ε * \mathrm{log} b)⁻¹`. -/
theorem wmseLogb_eq_min_iff {b w ε : ℝ} (hb : 1 < b) (hw : 0 < w) (hε : 0 < ε) :
    wmseLogb b w ε = (Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε ↔
      w = (ε * Real.log b)⁻¹ := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  have hscale : wmseLogb b w ε = wmseNat w (ε * Real.log b) / Real.log b := by
    rw [wmseLogb_def, wmseNat_def, Real.logb]
    field_simp
  have hmin : (Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε =
      (1 + Real.log (ε * Real.log b)) / Real.log b := by
    rw [Real.logb, Real.logb, Real.log_mul hε.ne' hLb.ne']
    field_simp
    ring
  rw [hscale, hmin, div_eq_div_iff hLb.ne' hLb.ne', mul_eq_mul_right_iff, or_iff_left hLb.ne']
  exact wmseNat_eq_one_add_log_iff hw (mul_pos hε hLb)

/-- For `1 < b` and `0 < ε`, `(Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε` is the
least element of `(fun w ↦ wmseLogb b w ε) '' (0, ∞)`. -/
theorem isLeast_image_Ioi_wmseLogb {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    IsLeast ((fun w ↦ wmseLogb b w ε) '' Set.Ioi 0)
      ((Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε) := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  have hw0 : 0 < (ε * Real.log b)⁻¹ := inv_pos.2 (mul_pos hε hLb)
  refine ⟨⟨(ε * Real.log b)⁻¹, hw0, (wmseLogb_eq_min_iff hb hw0 hε).2 rfl⟩, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  exact inv_log_add_logb_le_wmseLogb hb hw hε

/-- Dual maximization form of base-`b` WMMSE duality: for `1 < b` and `0 < ε`, `-\mathrm{log}_b ε`
is the greatest element of `(fun w ↦ (Real.log b)⁻¹ + Real.logb b (w * Real.log b) - w * ε) ''
(0, ∞)`. -/
theorem isGreatest_image_Ioi_neg_logb {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    IsGreatest ((fun w ↦ (Real.log b)⁻¹ + Real.logb b (w * Real.log b) - w * ε) '' Set.Ioi 0)
      (-Real.logb b ε) := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  have hw0 : 0 < (ε * Real.log b)⁻¹ := inv_pos.2 (mul_pos hε hLb)
  refine ⟨⟨(ε * Real.log b)⁻¹, hw0, ?_⟩, ?_⟩
  · dsimp only
    have hmul : (ε * Real.log b)⁻¹ * Real.log b = ε⁻¹ := by
      field_simp
    rw [hmul, Real.logb_inv]
    field_simp
    ring
  · rintro y ⟨w, hw, rfl⟩
    dsimp only
    have h := inv_log_add_logb_le_wmseLogb hb hw hε
    rw [wmseLogb_def] at h
    rw [Real.logb_mul hw.ne' hLb.ne']
    linarith

/-- Equivalent dual maximization form with separated shift `(1 + Real.log (Real.log b)) /
Real.log b + Real.logb b w - w * ε`. -/
theorem isGreatest_image_Ioi_neg_logb' {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    IsGreatest
      ((fun w ↦ (1 + Real.log (Real.log b)) / Real.log b + Real.logb b w - w * ε) '' Set.Ioi 0)
      (-Real.logb b ε) := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  have heq : (fun w ↦ (1 + Real.log (Real.log b)) / Real.log b + Real.logb b w - w * ε) ''
      Set.Ioi 0 =
      (fun w ↦ (Real.log b)⁻¹ + Real.logb b (w * Real.log b) - w * ε) '' Set.Ioi 0 := by
    ext y
    constructor <;> rintro ⟨w, hw, rfl⟩ <;> refine ⟨w, hw, ?_⟩ <;> dsimp only
    · rw [Real.logb_mul hw.ne' hLb.ne']
      simp_rw [Real.logb]
      field_simp
      ring
    · rw [Real.logb_mul hw.ne' hLb.ne']
      simp_rw [Real.logb]
      field_simp
      ring
  rw [heq]
  exact isGreatest_image_Ioi_neg_logb hb hε

/-- Exact gap between evaluating `wmseLogb b` at the naive natural-base weight `ε⁻¹` and its
global minimum for `1 < b` and `0 < ε`. -/
theorem wmseLogb_inv_sub_min {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    wmseLogb b ε⁻¹ ε - ((Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε) =
      (Real.log b - 1 - Real.log (Real.log b)) / Real.log b := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  rw [wmseLogb_def, inv_mul_cancel₀ hε.ne', Real.logb_inv]
  simp_rw [Real.logb]
  field_simp
  ring

/-- Nonnegativity of the suboptimality gap of the naive weight `w = ε⁻¹` in base-`b` WMMSE
duality for `1 < b` and `0 < ε`. -/
theorem wmseLogb_inv_sub_min_nonneg {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    0 ≤ wmseLogb b ε⁻¹ ε - ((Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b ε) := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  rw [wmseLogb_inv_sub_min hb hε]
  exact div_nonneg (sub_nonneg.2 (by linarith [Real.log_le_sub_one_of_pos hLb])) hLb.le

/-- Strict suboptimality of `w = ε⁻¹` relative to `w = (ε * Real.log b)⁻¹` for base-`b` WMMSE
whenever `1 < b`, `0 < ε`, and `b ≠ Real.exp 1`. -/
theorem wmseLogb_lt_wmseLogb_inv_of_ne_exp {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε)
    (hne : b ≠ Real.exp 1) :
    wmseLogb b (ε * Real.log b)⁻¹ ε < wmseLogb b ε⁻¹ ε := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb
  have hLb_ne : Real.log b ≠ 1 := by
    intro h1
    apply hne
    calc
      b = Real.exp (Real.log b) := (Real.exp_log hb0).symm
      _ = Real.exp 1 := by rw [h1]
  have hlt : Real.log (Real.log b) < Real.log b - 1 := Real.log_lt_sub_one_of_pos hLb hLb_ne
  have hgap : 0 < (Real.log b - 1 - Real.log (Real.log b)) / Real.log b :=
    div_pos (by linarith) hLb
  have hw0 : 0 < (ε * Real.log b)⁻¹ := inv_pos.2 (mul_pos hε hLb)
  rw [(wmseLogb_eq_min_iff hb hw0 hε).2 rfl]
  linarith [wmseLogb_inv_sub_min hb hε]

/-- Joint `(u, w)` lower bound in the augmented WMMSE representation of `-Real.logb b (1 +
‖a‖^2 / N)` for `1 < b`, `0 < N`, and `0 < w`. -/
theorem wmseLogb_mmseAffine_ge {𝕜 : Type*} [RCLike 𝕜] {b N w : ℝ} (hb : 1 < b) (hN : 0 < N)
    (hw : 0 < w) (a u : 𝕜) :
    (Real.log b)⁻¹ + Real.logb b (Real.log b) - Real.logb b (1 + ‖a‖ ^ 2 / N) ≤
      wmseLogb b w (mmseAffine (‖a‖ ^ 2 + N) a u) := by
  have hD : 0 < ‖a‖ ^ 2 + N := by positivity
  have hm_pos : 0 < mmseMin (‖a‖ ^ 2 + N) a :=
    mmseMin_pos_of_normSq_lt (by linarith : ‖a‖ ^ 2 < ‖a‖ ^ 2 + N)
  have hm_le : mmseMin (‖a‖ ^ 2 + N) a ≤ mmseAffine (‖a‖ ^ 2 + N) a u :=
    mmseMin_le_mmseAffine hD a u
  have hmono : wmseLogb b w (mmseMin (‖a‖ ^ 2 + N) a) ≤
      wmseLogb b w (mmseAffine (‖a‖ ^ 2 + N) a u) := by
    rw [wmseLogb_def, wmseLogb_def]
    linarith [mul_le_mul_of_nonneg_left hm_le hw.le]
  have hdual := inv_log_add_logb_le_wmseLogb hb hw hm_pos
  have hrate : -Real.logb b (1 + ‖a‖ ^ 2 / N) = Real.logb b (mmseMin (‖a‖ ^ 2 + N) a) := by
    rw [logb_one_add_sinr_eq_neg_logb_mmseMin hb a hN, neg_neg]
  linarith

/-- Characterization of equality in the joint `(u, w)` augmented WMMSE representation. -/
theorem wmseLogb_mmseAffine_eq_min_iff {𝕜 : Type*} [RCLike 𝕜] {b N w : ℝ} (hb : 1 < b)
    (hN : 0 < N) (hw : 0 < w) (a u : 𝕜) :
    wmseLogb b w (mmseAffine (‖a‖ ^ 2 + N) a u) =
        (Real.log b)⁻¹ + Real.logb b (Real.log b) - Real.logb b (1 + ‖a‖ ^ 2 / N) ↔
      u = mmseOptEqualizer (‖a‖ ^ 2 + N) a ∧ w = (mmseMin (‖a‖ ^ 2 + N) a * Real.log b)⁻¹ := by
  have hD : 0 < ‖a‖ ^ 2 + N := by positivity
  have hm_pos : 0 < mmseMin (‖a‖ ^ 2 + N) a :=
    mmseMin_pos_of_normSq_lt (by linarith : ‖a‖ ^ 2 < ‖a‖ ^ 2 + N)
  have hrate : -Real.logb b (1 + ‖a‖ ^ 2 / N) = Real.logb b (mmseMin (‖a‖ ^ 2 + N) a) := by
    rw [logb_one_add_sinr_eq_neg_logb_mmseMin hb a hN, neg_neg]
  constructor
  · intro heq
    have hm_le : mmseMin (‖a‖ ^ 2 + N) a ≤ mmseAffine (‖a‖ ^ 2 + N) a u :=
      mmseMin_le_mmseAffine hD a u
    have hmono : wmseLogb b w (mmseMin (‖a‖ ^ 2 + N) a) ≤
        wmseLogb b w (mmseAffine (‖a‖ ^ 2 + N) a u) := by
      rw [wmseLogb_def, wmseLogb_def]
      linarith [mul_le_mul_of_nonneg_left hm_le hw.le]
    have hdual := inv_log_add_logb_le_wmseLogb hb hw hm_pos
    have h1 : wmseLogb b w (mmseMin (‖a‖ ^ 2 + N) a) =
        (Real.log b)⁻¹ + Real.logb b (Real.log b) + Real.logb b (mmseMin (‖a‖ ^ 2 + N) a) := by
      linarith
    have h2 : wmseLogb b w (mmseMin (‖a‖ ^ 2 + N) a) =
        wmseLogb b w (mmseAffine (‖a‖ ^ 2 + N) a u) := by
      linarith
    have hw_eq := (wmseLogb_eq_min_iff hb hw hm_pos).1 h1
    have haff : mmseAffine (‖a‖ ^ 2 + N) a u = mmseMin (‖a‖ ^ 2 + N) a := by
      rw [wmseLogb_def, wmseLogb_def] at h2
      have hmul : w * mmseMin (‖a‖ ^ 2 + N) a = w * mmseAffine (‖a‖ ^ 2 + N) a u := by linarith
      exact (mul_left_cancel₀ hw.ne' hmul).symm
    exact ⟨(mmseAffine_eq_mmseMin_iff hD a u).1 haff, hw_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hLb : 0 < Real.log b := Real.log_pos hb
    have hw0 : 0 < (mmseMin (‖a‖ ^ 2 + N) a * Real.log b)⁻¹ := inv_pos.2 (mul_pos hm_pos hLb)
    rw [mmseAffine_mmseOptEqualizer hD.ne' a, (wmseLogb_eq_min_iff hb hw0 hm_pos).2 rfl]
    linarith

/-- Joint minimization characterization over `Set.univ ×ˢ Set.Ioi (0 : ℝ)` for the augmented
WMMSE objective. -/
theorem isLeast_image_wmseLogb_mmseAffine {𝕜 : Type*} [RCLike 𝕜] {b N : ℝ} (hb : 1 < b)
    (hN : 0 < N) (a : 𝕜) :
    IsLeast
      ((fun p : 𝕜 × ℝ ↦ wmseLogb b p.2 (mmseAffine (‖a‖ ^ 2 + N) a p.1)) ''
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
      ((Real.log b)⁻¹ + Real.logb b (Real.log b) - Real.logb b (1 + ‖a‖ ^ 2 / N)) := by
  have hm_pos : 0 < mmseMin (‖a‖ ^ 2 + N) a :=
    mmseMin_pos_of_normSq_lt (by linarith : ‖a‖ ^ 2 < ‖a‖ ^ 2 + N)
  have hLb : 0 < Real.log b := Real.log_pos hb
  have hw0 : 0 < (mmseMin (‖a‖ ^ 2 + N) a * Real.log b)⁻¹ := inv_pos.2 (mul_pos hm_pos hLb)
  refine ⟨⟨(mmseOptEqualizer (‖a‖ ^ 2 + N) a, (mmseMin (‖a‖ ^ 2 + N) a * Real.log b)⁻¹),
    ⟨trivial, hw0⟩, (wmseLogb_mmseAffine_eq_min_iff hb hN hw0 a _).2 ⟨rfl, rfl⟩⟩, ?_⟩
  rintro y ⟨⟨u, w⟩, ⟨_, hw⟩, rfl⟩
  exact wmseLogb_mmseAffine_ge hb hN hw a u

/-- The WMMSE majorizing surrogate generated by fixing optimal equalizer and weight at an anchor
`(a₀, N₀)` is a genuine majorizer of `(a, N) ↦ -Real.logb b (1 + ‖a‖^2 / N)` on
`Set.univ ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem isMajorizerOn_neg_logb_sinr {𝕜 : Type*} [RCLike 𝕜] {b : ℝ} (hb : 1 < b) :
    IsMajorizerOn (fun p : 𝕜 × ℝ ↦ -Real.logb b (1 + ‖p.1‖ ^ 2 / p.2))
      (fun p p₀ : 𝕜 × ℝ ↦
        wmseLogb b ((mmseMin (‖p₀.1‖ ^ 2 + p₀.2) p₀.1 * Real.log b)⁻¹)
          (mmseAffine (‖p.1‖ ^ 2 + p.2) p.1 (mmseOptEqualizer (‖p₀.1‖ ^ 2 + p₀.2) p₀.1)) -
          ((Real.log b)⁻¹ + Real.logb b (Real.log b)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hLb : 0 < Real.log b := Real.log_pos hb
  intro p₀ hp₀
  have hN₀ : 0 < p₀.2 := hp₀.2
  have hm₀ : 0 < mmseMin (‖p₀.1‖ ^ 2 + p₀.2) p₀.1 :=
    mmseMin_pos_of_normSq_lt (by linarith : ‖p₀.1‖ ^ 2 < ‖p₀.1‖ ^ 2 + p₀.2)
  have hw₀ : 0 < (mmseMin (‖p₀.1‖ ^ 2 + p₀.2) p₀.1 * Real.log b)⁻¹ :=
    inv_pos.2 (mul_pos hm₀ hLb)
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have hmin := (wmseLogb_mmseAffine_eq_min_iff hb hN₀ hw₀ p₀.1
      (mmseOptEqualizer (‖p₀.1‖ ^ 2 + p₀.2) p₀.1)).2 ⟨rfl, rfl⟩
    dsimp only
    linarith
  · have hge := wmseLogb_mmseAffine_ge hb hp.2 hw₀ p.1
      (mmseOptEqualizer (‖p₀.1‖ ^ 2 + p₀.2) p₀.1)
    dsimp only
    linarith

end WMMSEDuality

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete strictly convex quadratic majorizer `(y, x) ↦ (y - 2x)^2 - 2x^2` of `x ↦ -x^2` on
`Set.univ`, together with a strictly descending MM minimization step from `x = 1` to `y = 2`. -/
theorem exists_quadratic_majorizerOn_neg_sq :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ x, ∃ a b d : ℝ, 0 < a ∧ ∀ y, g y x = a * (y - b) ^ 2 + d) ∧
        IsMajorizerOn (fun t ↦ -(t ^ 2)) g Set.univ ∧
        ∃ x y : ℝ, IsMinOn (fun z ↦ g z x) Set.univ y ∧ g y x < g x x ∧ -(y ^ 2) < -(x ^ 2) := by
  refine ⟨fun y x ↦ (y - 2 * x) ^ 2 - 2 * x ^ 2, ?_, ?_, 1, 2, ?_, ?_, ?_⟩
  · intro x
    exact ⟨1, 2 * x, -(2 * x ^ 2), zero_lt_one, fun y ↦ by ring⟩
  · intro x _
    refine ⟨by ring, fun y _ ↦ ?_⟩
    nlinarith [sq_nonneg (y - x)]
  · intro z _
    change (2 - 2 * 1 : ℝ) ^ 2 - 2 * 1 ^ 2 ≤ (z - 2 * 1) ^ 2 - 2 * 1 ^ 2
    nlinarith [sq_nonneg (z - 2)]
  · norm_num
  · norm_num

/-- Counterexample showing that `g(x, y) = -y + (x - y)^2` fails `IsMajorizerOn` for `f(x) = -x`
on `C = [0, 1]` at `x = 0, y = 1/2`. -/
theorem not_isMajorizerOn_boundary_remark_surrogate :
    ¬ IsMajorizerOn (fun x : ℝ ↦ -x) (fun x y : ℝ ↦ -y + (x - y) ^ 2) (Set.Icc (0 : ℝ) 1) := by
  intro h
  have hy : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hx : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hle := h.le_surrogate hy hx
  norm_num at hle

/-- Anchor-`0` properties of `f(x) = -x` and `g(x, y) = -y + (x - y)^2` on `C = [0, 1]`:
`g(·, 0)` majorizes `f` on `[0, 1]` and is minimized at `0`, while `Df(0)(1 - 0) = -1 < 0`. -/
theorem boundary_stationarity_anchor_zero :
    let f : ℝ → ℝ := fun x ↦ -x
    let g : ℝ → ℝ → ℝ := fun x y ↦ -y + (x - y) ^ 2
    let C : Set ℝ := Set.Icc (0 : ℝ) 1
    g 0 0 = f 0 ∧ (∀ x ∈ C, f x ≤ g x 0) ∧ IsMinOn (fun z ↦ g z 0) C 0 ∧
      HasFDerivAt f (-ContinuousLinearMap.id ℝ ℝ) 0 ∧
      (-ContinuousLinearMap.id ℝ ℝ) (1 - 0) < 0 := by
  refine ⟨by norm_num, fun x hx ↦ ?_, fun z _ ↦ ?_, (hasFDerivAt_id (0 : ℝ)).neg, by norm_num⟩
  · have hx0 : 0 ≤ x := hx.1
    nlinarith [sq_nonneg x]
  · change -0 + (0 - 0 : ℝ) ^ 2 ≤ -0 + (z - 0) ^ 2
    nlinarith [sq_nonneg z]

/-- Repaired boundary stationarity counterexample on `C = [0, 1]`: for `f(x) = -x` and the
piecewise surrogate `g(x, y) = if y = 0 then x^2 else -x`, `g` majorizes `f` on all of `C`,
`0` minimizes `g(·, 0)` on `C`, `g(·, 0)` is differentiable at `0`, yet
`Df(0)(1 - 0) = -1 < 0` because majorization at `y = 0` fails on `(-1, 0)`. -/
theorem boundary_stationarity_counterexample :
    let f : ℝ → ℝ := fun x ↦ -x
    let g : ℝ → ℝ → ℝ := fun x y ↦ if y = 0 then x ^ 2 else -x
    let C : Set ℝ := Set.Icc (0 : ℝ) 1
    IsMajorizerOn f g C ∧ IsMinOn (fun z ↦ g z 0) C 0 ∧
      HasFDerivAt (fun z ↦ g z 0) (0 : ℝ →L[ℝ] ℝ) 0 ∧
      HasFDerivAt f (-ContinuousLinearMap.id ℝ ℝ) 0 ∧
      (-ContinuousLinearMap.id ℝ ℝ) (1 - 0) < 0 := by
  refine ⟨?_, ?_, ?_, (hasFDerivAt_id (0 : ℝ)).neg, by norm_num⟩
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨by simp, fun x hx ↦ ?_⟩
      simp only [ite_true]
      have hx0 : 0 ≤ x := hx.1
      nlinarith [sq_nonneg x]
    · simp [hy0]
  · intro z _
    change (if (0 : ℝ) = 0 then (0 : ℝ) ^ 2 else -0) ≤ if (0 : ℝ) = 0 then z ^ 2 else -z
    simp only [ite_true]
    simpa using sq_nonneg z
  · have hder : HasDerivAt (fun z : ℝ ↦ z ^ 2) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv (by simp)
    have hfun : (fun z : ℝ ↦ if (0 : ℝ) = 0 then z ^ 2 else -z) = fun z : ℝ ↦ z ^ 2 := by
      ext z
      simp
    rw [hfun]
    simpa using hder.hasFDerivAt

/-- Concrete convex quadratic MM orbit witness on `ℝ`: exact update `T y = y / 2 + 1`, closed-form
orbit `T^[k] 0 = 2 (1 - 2⁻ᵏ)`, geometric surrogate decrease series summing to `4 / 3 < f 0 - f 2`,
and first-order tangency `f'(2) = 0 = ∂₁ g(2, 2)`. -/
private theorem quadratic_convex_mm_orbit_witness :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 - 2 * x + 3
    let g : ℝ → ℝ → ℝ := fun x y ↦
      ((1 / 2 : ℝ) * y ^ 2 - 2 * y + 3) + (y - 2) * (x - y) + (x - y) ^ 2
    let T : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y + 1
    IsMajorizerOn f g Set.univ ∧
      (∀ y, IsMinOn (fun z ↦ g z y) Set.univ (T y)) ∧
      (∀ k : ℕ, T^[k] 0 = 2 * (1 - (2⁻¹ : ℝ) ^ k)) ∧
      ∑' k, (g (T^[k] 0) (T^[k] 0) - g (T^[k + 1] 0) (T^[k] 0)) = 4 / 3 ∧
      (4 / 3 : ℝ) < f 0 - f 2 ∧
      T 2 = 2 ∧
      HasDerivAt f 0 2 ∧
      HasDerivAt (fun x ↦ g x 2) 0 2 := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 - 2 * x + 3
  let g : ℝ → ℝ → ℝ := fun x y ↦
    ((1 / 2 : ℝ) * y ^ 2 - 2 * y + 3) + (y - 2) * (x - y) + (x - y) ^ 2
  let T : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y + 1
  have hmaj : IsMajorizerOn f g Set.univ := by
    intro y _
    refine ⟨by ring, fun x _ ↦ ?_⟩
    dsimp only [f, g]
    nlinarith [sq_nonneg (x - y)]
  have hmin : ∀ y, IsMinOn (fun z ↦ g z y) Set.univ (T y) := by
    intro y z _
    change g (T y) y ≤ g z y
    dsimp only [g, T]
    nlinarith [sq_nonneg (z - ((1 / 2 : ℝ) * y + 1))]
  have hiter : ∀ k : ℕ, T^[k] 0 = 2 * (1 - (2⁻¹ : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [T]
      rw [ih, pow_succ]
      ring
  have hterm : ∀ k : ℕ, g (T^[k] 0) (T^[k] 0) - g (T^[k + 1] 0) (T^[k] 0) = (4⁻¹ : ℝ) ^ k := by
    intro k
    dsimp only [g]
    rw [hiter k, hiter (k + 1), pow_succ]
    have hpow : ((2⁻¹ : ℝ) ^ k) ^ 2 = (4⁻¹ : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    linear_combination hpow
  have hsum : ∑' k, (g (T^[k] 0) (T^[k] 0) - g (T^[k + 1] 0) (T^[k] 0)) = 4 / 3 := by
    simp_rw [hterm]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hf_der : HasDerivAt f 0 2 := by
    have h := ((((hasDerivAt_id (2 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_id (2 : ℝ)).const_mul (2 : ℝ))).add_const (3 : ℝ)
    convert h using 1
    · ext x
      simp [f]
    · norm_num
  have hg_der : HasDerivAt (fun x ↦ g x 2) 0 2 := by
    have h := ((hasDerivAt_const (2 : ℝ) ((1 / 2 : ℝ) * 2 ^ 2 - 2 * 2 + 3)).add
      (((hasDerivAt_id (2 : ℝ)).sub_const 2).const_mul ((2 : ℝ) - 2))).add
      (((hasDerivAt_id (2 : ℝ)).sub_const 2).pow 2)
    convert h using 1
    · ext x
      simp [g]
    · norm_num
  exact ⟨hmaj, hmin, hiter, hsum, by norm_num [f], by norm_num [T], hf_der, hg_der⟩

/-- Sharpness witness for base-2 WMMSE duality: at `ε = 1`, the naive weight `w = ε⁻¹ = 1` is
strictly suboptimal compared to the true optimal weight `w = (Real.log 2)⁻¹`. -/
theorem wmseLogb_two_inv_not_min :
    wmseLogb 2 (Real.log 2)⁻¹ 1 < wmseLogb 2 1 1 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hLpos : 0 < Real.log 2 := Real.log_pos h2
  have hLlt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)]
  have hlogL : Real.log (Real.log 2) < Real.log 2 - 1 :=
    Real.log_lt_sub_one_of_pos hLpos hLlt.ne
  rw [wmseLogb_one_weight, wmseLogb_def, Real.logb_inv, Real.logb, mul_one, sub_neg_eq_add]
  have heq : (Real.log 2)⁻¹ + Real.log (Real.log 2) / Real.log 2 =
      (1 + Real.log (Real.log 2)) / Real.log 2 := by
    field_simp
  rw [heq, div_lt_one hLpos]
  linarith

/-- Elementary algebraic witness of strict suboptimality of `w = 1` for base-2 WMMSE at `ε = 1`
via `9 / 4 > 2`: `wmseLogb 2 (3 / 2) 1 < wmseLogb 2 1 1`. -/
theorem wmseLogb_two_three_halves_lt_one :
    wmseLogb 2 (3 / 2) 1 < wmseLogb 2 1 1 := by
  have h94 : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
  have hlog : Real.logb 2 2 < Real.logb 2 ((3 / 2 : ℝ) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) h94
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog
  rw [wmseLogb_one_weight, wmseLogb_def]
  linarith

end Witnesses

end PaperLib.Optimization
