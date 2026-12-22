/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicCalculus
import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicFlow
import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicSobolev
import PaperLib.Analysis.PDE.PeriodicDispersive.Resolvent
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Global Periodic Solutions of Regularized Dispersive Wave Equations

This module proves global-in-time existence of `C^∞` spatially periodic solutions to the
nonlinear regularized dispersive Cauchy problems
`(1 - μ ∂ₓ²) u_t + ∂ₓ(F(u)) = 0` (`μ > 0`) and `(1 + ∂ₓ⁴) u_t + ∂ₓ(F(u)) = 0`
for arbitrary `C^∞` `T`-periodic initial data `u₀` (`T > 0`) and `C^∞` flux `F`, together with
constant-data uniqueness and a non-constant Benjamin--Bona--Mahony periodic solution witness.

## Main declarations

* `PeriodicDispersive.exists_global_helmholtz_evolution`: global `C^∞` `T`-periodic classical
  solution of `(1 - μ ∂ₓ²) u_t + ∂ₓ(F(u)) = 0` (`0 < μ`, `0 < T`) with `u 0 = u₀`.
* `PeriodicDispersive.exists_global_biharmonic_evolution`: global `C^∞` `T`-periodic classical
  solution of `(1 + ∂ₓ⁴) u_t + ∂ₓ(F(u)) = 0` (`0 < T`) with `u 0 = u₀`.
* `PeriodicDispersive.eq_const_of_helmholtz_evolution_const`: uniqueness for constant initial
  data `u 0 = c`.
* `PeriodicDispersive.exists_global_helmholtz_evolution_nontrivial`: explicit non-constant
  Benjamin--Bona--Mahony solution witness with `u₀ = Real.cos`.

## Source correspondence

Global well-posedness for regularized periodic dispersive Cauchy problems (Benjamin--Bona--Mahony,
regularized long wave, and Rosenau equations) combining
`PeriodicDispersive.smooth_of_dispersive_ode`, `H¹`/`H²` energy conservation, and
`PeriodicDispersive.periodic_abs_sq_le_of_helmholtz_energy` /
`PeriodicDispersive.periodic_abs_le_of_biharmonic_energy`.

## References

* Qifeng Zhang, Tong Yan, Guang-hua Gao, *The energy method for high-order invariants in shallow
  water wave equations*, arXiv:2301.00990 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace PeriodicDispersive

/-! ### Section 1: Energy conservation helpers for regularized dispersive evolutions -/

private lemma contDiff_deriv_fst {m : ℕ} {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (τ : ℝ) :
    ContDiff ℝ m (fun x ↦ deriv (fun s ↦ u s x) τ) := by
  have hm : ((m : ℕ∞ω) + 1) ≤ ∞ := by
    rw [← Nat.cast_add_one]
    exact WithTop.coe_le_coe.mpr le_top
  have hcd : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0))
      Set.univ :=
    ((hu.of_le hm).contDiffOn.fderiv_of_isOpen isOpen_univ le_rfl).clm_apply
      (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))
  have hslice : ContDiff ℝ m (fun x : ℝ ↦ fderiv ℝ (Function.uncurry u) (τ, x) (1, 0)) :=
    (contDiffOn_univ.mp hcd).comp (contDiff_const.prodMk contDiff_id)
  have hslice_eq : (fun x ↦ deriv (fun s ↦ u s x) τ) =
      fun x ↦ fderiv ℝ (Function.uncurry u) (τ, x) (1, 0) := funext fun x ↦ by
    have hdiff : DifferentiableAt ℝ (Function.uncurry u) (τ, x) :=
      ((hu.of_le (by simp) : ContDiff ℝ 1 (Function.uncurry u)).differentiable one_ne_zero) (τ, x)
    have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt τ hline).deriv
  rw [hslice_eq]
  exact hslice

private lemma helmholtz_energy_const {μ T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) T)
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      deriv (fun y ↦ G (u t y)) x = 0)
    (t : ℝ) :
    ∫ x in (0 : ℝ)..T, (u t x ^ 2 + μ * deriv (u t) x ^ 2) =
      ∫ x in (0 : ℝ)..T, (u 0 x ^ 2 + μ * deriv (u 0) x ^ 2) := by
  let Φ_G : ℝ → ℝ := fun y ↦ ∫ z in (0 : ℝ)..y, G z
  have hΦ_G : ∀ y, HasDerivAt Φ_G (G y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hG.continuous.intervalIntegrable 0 y)
      (hG.continuous.stronglyMeasurableAtFilter _ _) hG.continuous.continuousAt
  let H : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2 ^ 2 + μ * deriv (u p.1) p.2 ^ 2
  have hu3 : ContDiffOn ℝ 3 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
    (hu.of_le (by simp)).contDiffOn
  have hd_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.univ ×ˢ Set.univ) :=
    contDiffOn_deriv_snd_of_contDiffOn isOpen_univ hu3
  have hH_cd : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.univ) := by
    have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
      (hu.of_le (by simp)).contDiffOn
    have hd1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.univ ×ˢ Set.univ) :=
      hd_cd.of_le (by norm_num)
    exact (hu1.pow 2).add (contDiffOn_const.mul (hd1.pow 2))
  have hderiv_E : ∀ τ : ℝ, HasDerivAt
      (fun s ↦ ∫ x in (0 : ℝ)..T, (u s x ^ 2 + μ * deriv (u s) x ^ 2)) 0 τ := fun τ ↦ by
    let u_t : ℝ → ℝ := fun x ↦ deriv (fun s ↦ u s x) τ
    have hu_t_per : Function.Periodic u_t T := fun x ↦ by simp [u_t, (hper _) x]
    let Q : ℝ → ℝ := fun x ↦
      2 * μ * u τ x * deriv u_t x - 2 * u τ x * G (u τ x) + 2 * Φ_G (u τ x)
    let var : ℝ → ℝ := fun x ↦
      2 * u τ x * u_t x + 2 * μ * deriv (u τ) x * deriv u_t x
    have hu_τ : ContDiff ℝ ∞ (u τ) := hu.comp (contDiff_const.prodMk contDiff_id)
    have hu_t_cd : ContDiff ℝ 2 u_t := contDiff_deriv_fst hu τ
    have hflux : ∀ x, HasDerivAt Q (var x) x := fun x ↦ by
      have hu_d : HasDerivAt (u τ) (deriv (u τ) x) x :=
        ((hu_τ.of_le (by simp) : ContDiff ℝ 1 (u τ)).differentiable one_ne_zero x).hasDerivAt
      have hdut_d : HasDerivAt (deriv u_t) (iteratedDeriv 2 u_t x) x := by
        rw [iteratedDeriv_succ]
        simpa only [iteratedDeriv_one] using
          (hu_t_cd.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
      have hGu_d : HasDerivAt (fun y ↦ G (u τ y)) (deriv (fun y ↦ G (u τ y)) x) x :=
        (((hG.comp hu_τ).of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero x).hasDerivAt
      have hΦGu_d : HasDerivAt (fun y ↦ Φ_G (u τ y)) (G (u τ x) * deriv (u τ) x) x :=
        (hΦ_G (u τ x)).comp x hu_d
      have h1 : HasDerivAt (fun y ↦ 2 * μ * u τ y * deriv u_t y)
          (2 * μ * deriv (u τ) x * deriv u_t x + 2 * μ * u τ x * iteratedDeriv 2 u_t x) x :=
        ((hu_d.const_mul (2 * μ)).fun_mul hdut_d).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y ↦ 2 * u τ y * G (u τ y))
          (2 * deriv (u τ) x * G (u τ x) + 2 * u τ x * deriv (fun y ↦ G (u τ y)) x) x :=
        ((hu_d.const_mul 2).fun_mul hGu_d).congr_deriv (by ring)
      have h3 : HasDerivAt (fun y ↦ 2 * Φ_G (u τ y)) (2 * (G (u τ x) * deriv (u τ) x)) x :=
        hΦGu_d.const_mul 2
      have hcomm : deriv (fun s ↦ iteratedDeriv 2 (u s) x) τ = iteratedDeriv 2 u_t x :=
        (hasDerivAt_iteratedDeriv_snd_of_contDiffOn isOpen_univ hu3 (Set.mem_univ τ) x).deriv
      have hpde_x := hpde τ x
      rw [hcomm] at hpde_x
      refine ((h1.sub h2).add h3).congr_deriv ?_
      dsimp only [var, u_t] at ⊢ hpde_x
      have hpde_mul : 2 * u τ x * (deriv (fun s ↦ u s x) τ - μ * iteratedDeriv 2 u_t x +
          deriv (fun y ↦ G (u τ y)) x) = 0 := by
        rw [hpde_x, mul_zero]
      linarith
    have hpart : ∀ x, HasDerivAt (fun s ↦ H (s, x)) (var x) τ := fun x ↦ by
      have hs_u : HasDerivAt (fun s ↦ u s x) (u_t x) τ := by
        have hdiff : DifferentiableAt ℝ (Function.uncurry u) (τ, x) :=
          ((hu.of_le (by simp) : ContDiff ℝ 1 (Function.uncurry u)).differentiable
            one_ne_zero) (τ, x)
        have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
        exact (hdiff.hasFDerivAt.comp_hasDerivAt τ hline).differentiableAt.hasDerivAt
      have hs_ux : HasDerivAt (fun s ↦ deriv (u s) x) (deriv u_t x) τ :=
        hasDerivAt_deriv_snd_of_contDiffOn isOpen_univ (hu.of_le (by simp)).contDiffOn
          (Set.mem_univ τ) x
      exact ((hs_u.fun_pow 2).add ((hs_ux.fun_pow 2).const_mul μ)).congr_deriv (by
        dsimp only [var]; ring)
    have hQ_per : Function.Periodic Q T := fun x ↦ by
      simp only [Q, (hper τ) x, hu_t_per.deriv x]
    exact hasDerivAt_intervalIntegral_zero_of_periodic_flux isOpen_univ hH_cd (Set.mem_univ τ)
      hflux hpart hQ_per
  exact eq_on_of_isPreconnected_hasDerivAt_zero isPreconnected_univ
    (fun s _ ↦ hderiv_E s) t (Set.mem_univ t) 0 (Set.mem_univ 0)

private lemma biharmonic_energy_const {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) T)
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t + deriv (fun s ↦ iteratedDeriv 4 (u s) x) t +
      deriv (fun y ↦ G (u t y)) x = 0)
    (t : ℝ) :
    ∫ x in (0 : ℝ)..T, (u t x ^ 2 + iteratedDeriv 2 (u t) x ^ 2) =
      ∫ x in (0 : ℝ)..T, (u 0 x ^ 2 + iteratedDeriv 2 (u 0) x ^ 2) := by
  let Φ_G : ℝ → ℝ := fun y ↦ ∫ z in (0 : ℝ)..y, G z
  have hΦ_G : ∀ y, HasDerivAt Φ_G (G y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hG.continuous.intervalIntegrable 0 y)
      (hG.continuous.stronglyMeasurableAtFilter _ _) hG.continuous.continuousAt
  let H : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2 ^ 2 + iteratedDeriv 2 (u p.1) p.2 ^ 2
  have hu5 : ContDiffOn ℝ 5 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
    (hu.of_le (by simp)).contDiffOn
  have hd2_cd : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2)
      (Set.univ ×ˢ Set.univ) :=
    contDiffOn_iteratedDeriv_snd_of_contDiffOn isOpen_univ hu5
  have hH_cd : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.univ) := by
    have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
      (hu.of_le (by simp)).contDiffOn
    have hd2_1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2)
        (Set.univ ×ˢ Set.univ) :=
      hd2_cd.of_le (by norm_num)
    exact (hu1.pow 2).add (hd2_1.pow 2)
  have hderiv_E : ∀ τ : ℝ, HasDerivAt
      (fun s ↦ ∫ x in (0 : ℝ)..T, (u s x ^ 2 + iteratedDeriv 2 (u s) x ^ 2)) 0 τ := fun τ ↦ by
    let u_t : ℝ → ℝ := fun x ↦ deriv (fun s ↦ u s x) τ
    have hu_t_per : Function.Periodic u_t T := fun x ↦ by simp [u_t, (hper _) x]
    let Q : ℝ → ℝ := fun x ↦
      -2 * u τ x * iteratedDeriv 3 u_t x + 2 * deriv (u τ) x * iteratedDeriv 2 u_t x -
        2 * u τ x * G (u τ x) + 2 * Φ_G (u τ x)
    let var : ℝ → ℝ := fun x ↦
      2 * u τ x * u_t x + 2 * iteratedDeriv 2 (u τ) x * iteratedDeriv 2 u_t x
    have hu_τ : ContDiff ℝ ∞ (u τ) := hu.comp (contDiff_const.prodMk contDiff_id)
    have hu_t_cd : ContDiff ℝ 4 u_t := contDiff_deriv_fst hu τ
    have hflux : ∀ x, HasDerivAt Q (var x) x := fun x ↦ by
      have hu_d : HasDerivAt (u τ) (deriv (u τ) x) x :=
        ((hu_τ.of_le (by simp) : ContDiff ℝ 1 (u τ)).differentiable one_ne_zero x).hasDerivAt
      have hux_d : HasDerivAt (deriv (u τ)) (iteratedDeriv 2 (u τ) x) x := by
        rw [iteratedDeriv_succ]
        simpa only [iteratedDeriv_one] using
          ((hu_τ.of_le (by simp) : ContDiff ℝ 2 (u τ)).differentiable_iteratedDeriv 1
            (by norm_num) x).hasDerivAt
      have hut2_d : HasDerivAt (iteratedDeriv 2 u_t) (iteratedDeriv 3 u_t x) x := by
        have hd := ((hu_t_cd.of_le (by norm_num) : ContDiff ℝ 3 u_t).differentiable_iteratedDeriv
          2 (by norm_num) x).hasDerivAt
        simpa only [← iteratedDeriv_succ] using hd
      have hut3_d : HasDerivAt (iteratedDeriv 3 u_t) (iteratedDeriv 4 u_t x) x := by
        have hd := (hu_t_cd.differentiable_iteratedDeriv 3 (by norm_num) x).hasDerivAt
        simpa only [← iteratedDeriv_succ] using hd
      have hGu_d : HasDerivAt (fun y ↦ G (u τ y)) (deriv (fun y ↦ G (u τ y)) x) x :=
        (((hG.comp hu_τ).of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero x).hasDerivAt
      have hΦGu_d : HasDerivAt (fun y ↦ Φ_G (u τ y)) (G (u τ x) * deriv (u τ) x) x :=
        (hΦ_G (u τ x)).comp x hu_d
      have h1 : HasDerivAt (fun y ↦ -2 * u τ y * iteratedDeriv 3 u_t y)
          (-2 * deriv (u τ) x * iteratedDeriv 3 u_t x - 2 * u τ x * iteratedDeriv 4 u_t x) x :=
        ((hu_d.const_mul (-2)).fun_mul hut3_d).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y ↦ 2 * deriv (u τ) y * iteratedDeriv 2 u_t y)
          (2 * iteratedDeriv 2 (u τ) x * iteratedDeriv 2 u_t x +
            2 * deriv (u τ) x * iteratedDeriv 3 u_t x) x :=
        ((hux_d.const_mul 2).fun_mul hut2_d).congr_deriv (by ring)
      have h3 : HasDerivAt (fun y ↦ 2 * u τ y * G (u τ y))
          (2 * deriv (u τ) x * G (u τ x) + 2 * u τ x * deriv (fun y ↦ G (u τ y)) x) x :=
        ((hu_d.const_mul 2).fun_mul hGu_d).congr_deriv (by ring)
      have h4 : HasDerivAt (fun y ↦ 2 * Φ_G (u τ y)) (2 * (G (u τ x) * deriv (u τ) x)) x :=
        hΦGu_d.const_mul 2
      have hcomm : deriv (fun s ↦ iteratedDeriv 4 (u s) x) τ = iteratedDeriv 4 u_t x :=
        (hasDerivAt_iteratedDeriv_snd_of_contDiffOn isOpen_univ hu5 (Set.mem_univ τ) x).deriv
      have hpde_x := hpde τ x
      rw [hcomm] at hpde_x
      refine (((h1.add h2).sub h3).add h4).congr_deriv ?_
      dsimp only [var, u_t] at ⊢ hpde_x
      have hpde_mul : 2 * u τ x * (deriv (fun s ↦ u s x) τ + iteratedDeriv 4 u_t x +
          deriv (fun y ↦ G (u τ y)) x) = 0 := by
        rw [hpde_x, mul_zero]
      linarith
    have hpart : ∀ x, HasDerivAt (fun s ↦ H (s, x)) (var x) τ := fun x ↦ by
      have hs_u : HasDerivAt (fun s ↦ u s x) (u_t x) τ := by
        have hdiff : DifferentiableAt ℝ (Function.uncurry u) (τ, x) :=
          ((hu.of_le (by simp) : ContDiff ℝ 1 (Function.uncurry u)).differentiable
            one_ne_zero) (τ, x)
        have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
        exact (hdiff.hasFDerivAt.comp_hasDerivAt τ hline).differentiableAt.hasDerivAt
      have hs_ux : HasDerivAt (fun s ↦ iteratedDeriv 2 (u s) x) (iteratedDeriv 2 u_t x) τ :=
        hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 2) isOpen_univ
          (hu.of_le (by simp)).contDiffOn (Set.mem_univ τ) x
      exact ((hs_u.fun_pow 2).add (hs_ux.fun_pow 2)).congr_deriv (by dsimp only [var]; ring)
    have hQ_per : Function.Periodic Q T := fun x ↦ by
      simp only [Q, (hper τ) x, (hper τ).deriv x, (hu_t_per.iteratedDeriv 2) x,
        (hu_t_per.iteratedDeriv 3) x]
    exact hasDerivAt_intervalIntegral_zero_of_periodic_flux isOpen_univ hH_cd (Set.mem_univ τ)
      hflux hpart hQ_per
  exact eq_on_of_isPreconnected_hasDerivAt_zero isPreconnected_univ
    (fun s _ ↦ hderiv_E s) t (Set.mem_univ t) 0 (Set.mem_univ 0)

/-! ### Section 2: Global smooth periodic evolutions for Helmholtz and biharmonic operators -/

/-- Global existence of smooth spatially periodic solutions to the regularized dispersive evolution
`(1 - μ ∂ₓ²) u_t + ∂ₓ(F(u)) = 0` (`0 < μ`, `0 < T`). -/
theorem exists_global_helmholtz_evolution {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {u₀ F : ℝ → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₀_per : Function.Periodic u₀ T)
    (hF : ContDiff ℝ ∞ F) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (u t) T) ∧
      (∀ x, u 0 x = u₀ x) ∧
      ∀ t x,
        deriv (fun s ↦ u s x) t - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
          deriv (fun y ↦ F (u t y)) x = 0 := by
  let E₀ : ℝ := ∫ x in (0 : ℝ)..T, (u₀ x ^ 2 + μ * deriv u₀ x ^ 2)
  have hE₀_nn : 0 ≤ E₀ := intervalIntegral.integral_nonneg hT.le fun x _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hμ.le (sq_nonneg _))
  set R₀ : ℝ := Real.sqrt ((1 / T + (Real.sqrt μ)⁻¹) * E₀) + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨R₀, R₀ + 1, hR₀_pos, by linarith⟩
  let F_R : ℝ → ℝ := fun y ↦ χ y * F y
  have hF_R_smooth : ContDiff ℝ ∞ F_R := χ.contDiff.mul hF
  have hF_R_supp : ∀ y, R₀ + 1 ≤ |y| → F_R y = 0 := fun y hy ↦ by
    have hχ : χ y = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hy)
    simp [F_R, hχ]
  have hF_R_eq : ∀ y, |y| ≤ R₀ → F_R y = F y := fun y hy ↦ by
    have hχ : χ y = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy)
    simp [F_R, hχ]
  let r : ℝ := (Real.sqrt μ)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'
  let Φ_op : (ℝ → ℝ) → ℝ → ℝ := fun f x ↦
    -(r * periodicHelmholtzInv μ T f x + μ⁻¹ * realFirstOrderResolvent (-r) T f x)
  let Ψ_op : (ℝ → ℝ) → ℝ → ℝ := fun f x ↦ μ⁻¹ * (f x - periodicHelmholtzInv μ T f x)
  have hΦ_P : ∀ f : ℝ →ᵇ ℝ, Function.Periodic f T → ∀ x,
      (-(helmholtzFluxCLM μ hT.ne') f) x = Φ_op f x := by
    intro f hper x
    change -(helmholtzFluxCLM μ hT.ne' f x) = Φ_op f x
    rw [helmholtzFluxCLM_apply hμ hT.ne' hper x,
      deriv_periodicHelmholtzInv hμ hT.ne' f.continuous hper x]
  have hΨ_deriv : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f T →
      ∀ x, HasDerivAt (Φ_op f) (Ψ_op f x) x := by
    intro f hf hper x
    set g : ℝ → ℝ := realFirstOrderResolvent (-r) T f
    have hg_cd : ContDiff ℝ 1 g :=
      contDiff_realFirstOrderResolvent (neg_ne_zero.mpr hr) hT.ne' (contDiff_zero.mpr hf) hper
    have hg_per : Function.Periodic g T := periodic_realFirstOrderResolvent hper
    have hg_d : HasDerivAt g (-r * g x - f x) x :=
      hasDerivAt_realFirstOrderResolvent (neg_ne_zero.mpr hr) hT.ne' hf hper x
    set w : ℝ → ℝ := realFirstOrderResolvent r T g
    have hw_d : HasDerivAt w (r * w x - g x) x :=
      hasDerivAt_realFirstOrderResolvent hr hT.ne' hg_cd.continuous hg_per x
    have hw_eq : periodicHelmholtzInv μ T f = fun y ↦ -μ⁻¹ * w y := by
      ext y; exact periodicHelmholtzInv_def μ T f y
    have hΦ_fun : Φ_op f = fun y ↦ -(r * (-μ⁻¹ * w y) + μ⁻¹ * g y) := by
      ext y; simp only [Φ_op, hw_eq]; rfl
    rw [hΦ_fun]
    have hd := (((hw_d.const_mul (-μ⁻¹)).const_mul r).add (hg_d.const_mul μ⁻¹)).neg
    refine hd.congr_deriv ?_
    have hr2 : r ^ 2 = μ⁻¹ := by simp [r, inv_pow, Real.sq_sqrt hμ.le]
    simp only [Ψ_op, hw_eq]
    calc -(r * (-μ⁻¹ * (r * w x - g x)) + μ⁻¹ * (-r * g x - f x))
        = r ^ 2 * μ⁻¹ * w x + μ⁻¹ * f x := by ring
      _ = μ⁻¹ * (f x - (-μ⁻¹ * w x)) := by rw [hr2]; ring
  have hΦ_smooth : ∀ (v : ℝ → ℝ → ℝ) (k : ℕ),
      ContDiff ℝ k (Function.uncurry v) →
      ContDiff ℝ k (fun p : ℝ × ℝ ↦ Φ_op (v p.1) p.2) := fun v k hv ↦ by
    have hH := contDiffOn_periodicHelmholtzInv_prod isOpen_univ hT.ne' hv.contDiffOn (μ := μ)
    have hR := contDiffOn_realFirstOrderResolvent_prod isOpen_univ hT.ne' hv.contDiffOn (r := -r)
    rw [Set.univ_prod_univ] at hH hR
    exact contDiffOn_univ.mp
      (((contDiffOn_const (c := r)).mul hH).add ((contDiffOn_const (c := μ⁻¹)).mul hR)).neg
  have hΨ_smooth : ∀ (v : ℝ → ℝ → ℝ) (k : ℕ),
      ContDiff ℝ k (Function.uncurry v) →
      ContDiff ℝ k (fun p : ℝ × ℝ ↦ Ψ_op (v p.1) p.2) := fun v k hv ↦ by
    have hH := contDiffOn_periodicHelmholtzInv_prod isOpen_univ hT.ne' hv.contDiffOn (μ := μ)
    rw [Set.univ_prod_univ] at hH
    exact contDiffOn_univ.mp ((contDiffOn_const (c := μ⁻¹)).mul (hv.contDiffOn.sub hH))
  obtain ⟨u, hu_smooth, hu_per, hu_ic, hu_t_deriv⟩ := smooth_of_dispersive_ode hT hu₀ hu₀_per
    hF_R_smooth hF_R_supp (helmholtzFluxCLM μ hT.ne')
    (fun _ hf ↦ mem_periodicC0_iff.mpr (periodic_helmholtzFluxCLM hμ hT.ne'
      (mem_periodicC0_iff.mp hf)))
    Φ_op Ψ_op hΦ_P hΨ_deriv hΦ_smooth hΨ_smooth
  have h_nonlocal : ∀ t x, deriv (fun s ↦ u s x) t +
      deriv (periodicHelmholtzInv μ T (fun y ↦ F_R (u t y))) x = 0 := by
    intro t x
    have hf_cont : Continuous (fun y ↦ F_R (u t y)) :=
      hF_R_smooth.continuous.comp
        ((hu_smooth.continuous).comp (continuous_const.prodMk continuous_id))
    have hf_per : Function.Periodic (fun y ↦ F_R (u t y)) T := fun y ↦ by simp [hu_per t y]
    rw [(hu_t_deriv t x).deriv, deriv_periodicHelmholtzInv hμ hT.ne' hf_cont hf_per x]
    simp only [Φ_op, r]
    ring
  have h_local_FR : ∀ t x,
      deriv (fun s ↦ u s x) t - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
        deriv (fun y ↦ F_R (u t y)) x = 0 := by
    intro t
    have hu3 : ContDiffOn ℝ 3 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
      (hu_smooth.of_le (by simp)).contDiffOn
    have hFR_u : ∀ s ∈ (Set.univ : Set ℝ), ContDiff ℝ 1 (fun y ↦ F_R (u s y)) := fun s _ ↦
      ((hF_R_smooth.of_le (by simp)).comp ((hu_smooth.of_le (by simp)).comp
        (contDiff_const.prodMk contDiff_id)))
    have hFR_per : ∀ s, Function.Periodic (fun y ↦ F_R (u s y)) T := fun s y ↦ by
      simp [hu_per s y]
    exact (helmholtz_evolution_iff isOpen_univ hμ hT.ne' hu3 hu_per hFR_u hFR_per
      (Set.mem_univ t)).mpr (h_nonlocal t)
  have hu_bound : ∀ t x, |u t x| ≤ R₀ := by
    intro t x
    have hE_t := helmholtz_energy_const hu_smooth hu_per hF_R_smooth h_local_FR t
    have h0_eq : (∫ y in (0 : ℝ)..T, (u 0 y ^ 2 + μ * deriv (u 0) y ^ 2)) = E₀ := by
      have hu0_fun : u 0 = u₀ := funext hu_ic
      simp only [E₀, hu0_fun]
    rw [h0_eq] at hE_t
    have hu_c1 : ContDiff ℝ 1 (u t) :=
      (hu_smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hsq := periodic_abs_sq_le_of_helmholtz_energy hμ hT hu_c1 (hu_per t) x
    rw [hE_t] at hsq
    have hsqrt : |u t x| ≤ Real.sqrt ((1 / T + (Real.sqrt μ)⁻¹) * E₀) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    linarith [show R₀ = Real.sqrt ((1 / T + (Real.sqrt μ)⁻¹) * E₀) + 1 from rfl]
  refine ⟨u, hu_smooth, hu_per, hu_ic, fun t x ↦ ?_⟩
  have hfun : (fun y ↦ F_R (u t y)) = fun y ↦ F (u t y) :=
    funext fun y ↦ hF_R_eq (u t y) (hu_bound t y)
  have h := h_local_FR t x
  rwa [hfun] at h

private lemma contDiffOn_biharmonicLayers_prod {k : ℕ} {T : ℝ} (hT : T ≠ 0) {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ k (Function.uncurry v)) :
    let ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
    let ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
    let v_l : ℝ → ℝ → ℂ := fun s ↦
      firstOrderPeriodicResolvent ζ₀ T (firstOrderPeriodicResolvent (-ζ₀) T fun y ↦ (v s y : ℂ))
    let g_l : ℝ → ℝ → ℂ := fun s ↦ firstOrderPeriodicResolvent (-ζ₁) T (v_l s)
    let w_l : ℝ → ℝ → ℂ := fun s ↦ firstOrderPeriodicResolvent ζ₁ T (g_l s)
    ContDiffOn ℝ k (Function.uncurry v_l) (Set.univ ×ˢ Set.univ) ∧
      ContDiffOn ℝ k (Function.uncurry g_l) (Set.univ ×ˢ Set.univ) ∧
      ContDiffOn ℝ k (Function.uncurry w_l) (Set.univ ×ˢ Set.univ) := by
  have hvC : ContDiffOn ℝ k (Function.uncurry fun s y ↦ (v s y : ℂ)) (Set.univ ×ˢ Set.univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hv.contDiffOn
  have hr0 : ContDiffOn ℝ k (Function.uncurry fun s y ↦
      firstOrderPeriodicResolvent (-⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩) T
        (fun z ↦ (v s z : ℂ)) y) (Set.univ ×ˢ Set.univ) :=
    contDiffOn_firstOrderPeriodicResolvent_prod isOpen_univ hT hvC
  have hv0 : ContDiffOn ℝ k (Function.uncurry fun s ↦
      firstOrderPeriodicResolvent ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩ T
        (firstOrderPeriodicResolvent (-⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩) T
          fun z ↦ (v s z : ℂ))) (Set.univ ×ˢ Set.univ) :=
    contDiffOn_firstOrderPeriodicResolvent_prod isOpen_univ hT hr0
  have hg0 : ContDiffOn ℝ k (Function.uncurry fun s ↦
      firstOrderPeriodicResolvent (-⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩) T
        (firstOrderPeriodicResolvent ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩ T
          (firstOrderPeriodicResolvent (-⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩) T
            fun z ↦ (v s z : ℂ)))) (Set.univ ×ˢ Set.univ) :=
    contDiffOn_firstOrderPeriodicResolvent_prod isOpen_univ hT hv0
  have hw0 : ContDiffOn ℝ k (Function.uncurry fun s ↦
      firstOrderPeriodicResolvent ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩ T
        (firstOrderPeriodicResolvent (-⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩) T
          (firstOrderPeriodicResolvent ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩ T
            (firstOrderPeriodicResolvent (-⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩) T
              fun z ↦ (v s z : ℂ))))) (Set.univ ×ˢ Set.univ) :=
    contDiffOn_firstOrderPeriodicResolvent_prod isOpen_univ hT hg0
  exact ⟨hv0, hg0, hw0⟩

/-- Global existence of smooth spatially periodic solutions to the regularized fourth-order
Rosenau/biharmonic evolution `(1 + ∂ₓ⁴) u_t + ∂ₓ(F(u)) = 0` (`0 < T`). -/
theorem exists_global_biharmonic_evolution {T : ℝ} (hT : 0 < T)
    {u₀ F : ℝ → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₀_per : Function.Periodic u₀ T)
    (hF : ContDiff ℝ ∞ F) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (u t) T) ∧
      (∀ x, u 0 x = u₀ x) ∧
      ∀ t x,
        deriv (fun s ↦ u s x) t + deriv (fun s ↦ iteratedDeriv 4 (u s) x) t +
          deriv (fun y ↦ F (u t y)) x = 0 := by
  let E₀ : ℝ := ∫ x in (0 : ℝ)..T, (u₀ x ^ 2 + iteratedDeriv 2 u₀ x ^ 2)
  set R₀ : ℝ := (1 / 2 + T ^ 2 / 2) + (1 / (2 * T) + T / 2) * E₀ + 1
  have hE₀_nn : 0 ≤ E₀ := intervalIntegral.integral_nonneg hT.le fun x _ ↦
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hR₀_pos : 0 < R₀ := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨R₀, R₀ + 1, hR₀_pos, by linarith⟩
  let F_R : ℝ → ℝ := fun y ↦ χ y * F y
  have hF_R_smooth : ContDiff ℝ ∞ F_R := χ.contDiff.mul hF
  have hF_R_supp : ∀ y, R₀ + 1 ≤ |y| → F_R y = 0 := fun y hy ↦ by
    have hχ : χ y = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hy)
    simp [F_R, hχ]
  have hF_R_eq : ∀ y, |y| ≤ R₀ → F_R y = F y := fun y hy ↦ by
    have hχ : χ y = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy)
    simp [F_R, hχ]
  let ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  let ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  have hζ₀ : ζ₀.re ≠ 0 := by positivity
  have hnegζ₀ : (-ζ₀).re ≠ 0 := by simp [ζ₀]
  have hζ₁ : ζ₁.re ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hnegζ₁ : (-ζ₁).re ≠ 0 := by simp [ζ₁]
  let v_l : (ℝ → ℝ) → ℝ → ℂ := fun f ↦
    firstOrderPeriodicResolvent ζ₀ T (firstOrderPeriodicResolvent (-ζ₀) T fun y ↦ (f y : ℂ))
  let g_l : (ℝ → ℝ) → ℝ → ℂ := fun f ↦ firstOrderPeriodicResolvent (-ζ₁) T (v_l f)
  let w_l : (ℝ → ℝ) → ℝ → ℂ := fun f ↦ firstOrderPeriodicResolvent ζ₁ T (g_l f)
  let Φ_op : (ℝ → ℝ) → ℝ → ℝ := fun f x ↦ -((ζ₁ * w_l f x - g_l f x).re)
  let Ψ_op : (ℝ → ℝ) → ℝ → ℝ := fun f x ↦ -((-Complex.I * w_l f x + v_l f x).re)
  have hΦ_P : ∀ f : ℝ →ᵇ ℝ, Function.Periodic f T → ∀ x,
      (-(biharmonicFluxCLM T hT.ne') f) x = Φ_op f x := by
    intro f hper x
    change -(biharmonicFluxCLM T hT.ne' f x) = Φ_op f x
    rw [biharmonicFluxCLM_apply hT.ne' hper x,
      deriv_periodicBiharmonicInv hT.ne' f.continuous hper x]
  have hΨ_deriv : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f T →
      ∀ x, HasDerivAt (Φ_op f) (Ψ_op f x) x := by
    intro f hf hper x
    set fC : ℝ → ℂ := fun y ↦ (f y : ℂ)
    have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf
    have hfC_per : Function.Periodic fC T := fun y ↦ by simp [fC, hper y]
    set r0 : ℝ → ℂ := firstOrderPeriodicResolvent (-ζ₀) T fC
    have hr0_cont : Continuous r0 :=
      (contDiff_firstOrderPeriodicResolvent (n := 0) hnegζ₀ hT.ne' (contDiff_zero.mpr hfC_cont)
        hfC_per).continuous
    have hr0_per : Function.Periodic r0 T := periodic_firstOrderPeriodicResolvent hfC_per
    set v0 : ℝ → ℂ := v_l f
    have hv0_cont : Continuous v0 :=
      (contDiff_firstOrderPeriodicResolvent (n := 0) hζ₀ hT.ne' (contDiff_zero.mpr hr0_cont)
        hr0_per).continuous
    have hv0_per : Function.Periodic v0 T := periodic_firstOrderPeriodicResolvent hr0_per
    set g0 : ℝ → ℂ := g_l f
    have hg0_cont : Continuous g0 :=
      (contDiff_firstOrderPeriodicResolvent (n := 0) hnegζ₁ hT.ne' (contDiff_zero.mpr hv0_cont)
        hv0_per).continuous
    have hg0_per : Function.Periodic g0 T := periodic_firstOrderPeriodicResolvent hv0_per
    have hg0_d : HasDerivAt g0 (-ζ₁ * g0 x - v0 x) x :=
      hasDerivAt_firstOrderPeriodicResolvent hnegζ₁ hT.ne' hv0_cont hv0_per x
    set w0 : ℝ → ℂ := w_l f
    have hw0_d : HasDerivAt w0 (ζ₁ * w0 x - g0 x) x :=
      hasDerivAt_firstOrderPeriodicResolvent hζ₁ hT.ne' hg0_cont hg0_per x
    have hΦ_fun : Φ_op f = fun y ↦ -((ζ₁ * w0 y - g0 y).re) := rfl
    rw [hΦ_fun]
    have hC_d := (hw0_d.const_mul ζ₁).sub hg0_d
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hC_d).neg.congr_deriv ?_
    have hζ1sq : ζ₁ ^ 2 = -Complex.I := by
      rw [sq]
      apply Complex.ext
      · simp only [Complex.mul_re, ζ₁, Complex.neg_re, Complex.I_re]; ring
      · simp only [Complex.mul_im, one_div, ζ₁, Complex.neg_im, Complex.I_im]
        ring_nf
        rw [inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    have hlin : ζ₁ * (ζ₁ * w0 x - g0 x) - (-ζ₁ * g0 x - v0 x) = ζ₁ ^ 2 * w0 x + v0 x := by ring
    rw [hlin, hζ1sq]
    rfl
  have hΦ_smooth : ∀ (v : ℝ → ℝ → ℝ) (k : ℕ),
      ContDiff ℝ k (Function.uncurry v) →
      ContDiff ℝ k (fun p : ℝ × ℝ ↦ Φ_op (v p.1) p.2) := fun v k hv ↦ by
    obtain ⟨_, hg0, hw0⟩ := contDiffOn_biharmonicLayers_prod hT.ne' hv
    rw [Set.univ_prod_univ] at hg0 hw0
    exact contDiffOn_univ.mp
      (Complex.reCLM.contDiff.comp_contDiffOn
        (((contDiffOn_const (c := ζ₁)).mul hw0).sub hg0)).neg
  have hΨ_smooth : ∀ (v : ℝ → ℝ → ℝ) (k : ℕ),
      ContDiff ℝ k (Function.uncurry v) →
      ContDiff ℝ k (fun p : ℝ × ℝ ↦ Ψ_op (v p.1) p.2) := fun v k hv ↦ by
    obtain ⟨hv0, _, hw0⟩ := contDiffOn_biharmonicLayers_prod hT.ne' hv
    rw [Set.univ_prod_univ] at hv0 hw0
    exact contDiffOn_univ.mp
      (Complex.reCLM.contDiff.comp_contDiffOn
        (((contDiffOn_const (c := -Complex.I)).mul hw0).add hv0)).neg
  obtain ⟨u, hu_smooth, hu_per, hu_ic, hu_t_deriv⟩ := smooth_of_dispersive_ode hT hu₀ hu₀_per
    hF_R_smooth hF_R_supp (biharmonicFluxCLM T hT.ne')
    (fun _ hf ↦ mem_periodicC0_iff.mpr (periodic_biharmonicFluxCLM hT.ne'
      (mem_periodicC0_iff.mp hf)))
    Φ_op Ψ_op hΦ_P hΨ_deriv hΦ_smooth hΨ_smooth
  have h_nonlocal : ∀ t x, deriv (fun s ↦ u s x) t +
      deriv (periodicBiharmonicInv T (fun y ↦ F_R (u t y))) x = 0 := by
    intro t x
    have hf_cont : Continuous (fun y ↦ F_R (u t y)) :=
      hF_R_smooth.continuous.comp
        (hu_smooth.continuous.comp (continuous_const.prodMk continuous_id))
    have hf_per : Function.Periodic (fun y ↦ F_R (u t y)) T := fun y ↦ by simp [hu_per t y]
    rw [(hu_t_deriv t x).deriv, deriv_periodicBiharmonicInv hT.ne' hf_cont hf_per x]
    simp only [Φ_op]
    ring
  have h_local_FR : ∀ t x,
      deriv (fun s ↦ u s x) t + deriv (fun s ↦ iteratedDeriv 4 (u s) x) t +
        deriv (fun y ↦ F_R (u t y)) x = 0 := by
    intro t
    have hu5 : ContDiffOn ℝ 5 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
      (hu_smooth.of_le (by simp)).contDiffOn
    have hFR_u : ∀ s ∈ (Set.univ : Set ℝ), ContDiff ℝ 1 (fun y ↦ F_R (u s y)) := fun s _ ↦
      ((hF_R_smooth.of_le (by simp)).comp ((hu_smooth.of_le (by simp)).comp
        (contDiff_const.prodMk contDiff_id)))
    have hFR_per : ∀ s, Function.Periodic (fun y ↦ F_R (u s y)) T := fun s y ↦ by
      simp [hu_per s y]
    exact (biharmonic_evolution_iff isOpen_univ hT.ne' hu5 hu_per hFR_u hFR_per
      (Set.mem_univ t)).mpr (h_nonlocal t)
  have hu_bound : ∀ t x, |u t x| ≤ R₀ := by
    intro t x
    have hE_t := biharmonic_energy_const hu_smooth hu_per hF_R_smooth h_local_FR t
    have h0_eq : (∫ y in (0 : ℝ)..T, (u 0 y ^ 2 + iteratedDeriv 2 (u 0) y ^ 2)) = E₀ := by
      have hu0_fun : u 0 = u₀ := funext hu_ic
      simp only [E₀, hu0_fun]
    rw [h0_eq] at hE_t
    have hu_c2 : ContDiff ℝ 2 (u t) :=
      (hu_smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have h_abs := periodic_abs_le_of_biharmonic_energy hT hu_c2 (hu_per t) x
    rw [hE_t] at h_abs
    linarith [show R₀ = (1 / 2 + T ^ 2 / 2) + (1 / (2 * T) + T / 2) * E₀ + 1 from rfl]
  refine ⟨u, hu_smooth, hu_per, hu_ic, fun t x ↦ ?_⟩
  have hfun : (fun y ↦ F_R (u t y)) = fun y ↦ F (u t y) :=
    funext fun y ↦ hF_R_eq (u t y) (hu_bound t y)
  have h := h_local_FR t x
  rwa [hfun] at h

/-! ### Section 3: Constant uniqueness and non-constant periodic solution witnesses -/

/-- Base-case uniqueness: any smooth `T`-periodic solution of `(1 - μ ∂ₓ²) u_t + ∂ₓ(F(u)) = 0`
starting from spatially constant initial data `u 0 x = c` remains identically `c`. -/
theorem eq_const_of_helmholtz_evolution_const {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) T) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {c : ℝ} (hic : ∀ x, u 0 x = c)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      deriv (fun y ↦ F (u t y)) x = 0)
    (t x : ℝ) : u t x = c := by
  let w : ℝ → ℝ → ℝ := fun s y ↦ u s y - c
  have hw_cd : ContDiff ℝ ∞ (Function.uncurry w) := hu.sub contDiff_const
  have hw_per : ∀ s, Function.Periodic (w s) T := fun s y ↦ by simp [w, hper s y]
  let G : ℝ → ℝ := fun z ↦ F (z + c)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.add contDiff_const)
  have hpde_w : ∀ s y, deriv (fun r ↦ w r y) s - μ * deriv (fun r ↦ iteratedDeriv 2 (w r) y) s +
      deriv (fun z ↦ G (w s z)) y = 0 := fun s y ↦ by
    have h1 : (fun r ↦ w r y) = fun r ↦ u r y - c := rfl
    have h2 : (fun r ↦ iteratedDeriv 2 (w r) y) = fun r ↦ iteratedDeriv 2 (u r) y := by
      ext r
      have hur : ContDiffAt ℝ 2 (u r) y :=
        ((hu.of_le (by simp) : ContDiff ℝ 2 (Function.uncurry u)).comp
          (contDiff_const.prodMk contDiff_id)).contDiffAt
      rw [iteratedDeriv_fun_sub hur contDiffAt_const, iteratedDeriv_const]
      simp
    have h3 : (fun z ↦ G (w s z)) = fun z ↦ F (u s z) := by
      ext z; simp [G, w]
    have hd1 : deriv (fun r ↦ w r y) s = deriv (fun r ↦ u r y) s := by
      rw [h1]; exact deriv_sub_const c
    rw [hd1, h2, h3]
    exact hpde s y
  have hE := helmholtz_energy_const hw_cd hw_per hG hpde_w t
  have hE0 : (∫ y in (0 : ℝ)..T, (w 0 y ^ 2 + μ * deriv (w 0) y ^ 2)) = 0 := by
    have hw0 : w 0 = fun _ ↦ 0 := funext fun y ↦ by simp [w, hic y]
    simp [hw0]
  rw [hE0] at hE
  have hw_t : ContDiff ℝ 1 (w t) :=
    (hw_cd.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hsq := periodic_abs_sq_le_of_helmholtz_energy hμ hT hw_t (hw_per t) x
  rw [hE, mul_zero] at hsq
  have hw_eq : w t x = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp hw_eq

/-- Nontrivial non-constant global witness for `exists_global_helmholtz_evolution` on the
Benjamin--Bona--Mahony equation `u_t - u_{xxt} + (u + u^2 / 2)_x = 0` with `u₀ x = Real.cos x`. -/
theorem exists_global_helmholtz_evolution_nontrivial :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (u t) (2 * Real.pi)) ∧
      (∀ x, u 0 x = Real.cos x) ∧
      (∀ t x,
        deriv (fun s ↦ u s x) t - deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
          deriv (fun y ↦ u t y + u t y ^ 2 / 2) x = 0) ∧
      u 0 0 ≠ u 0 Real.pi := by
  have hu₀ : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos.of_le le_top
  have hF : ContDiff ℝ ∞ (fun y : ℝ ↦ y + y ^ 2 / 2) :=
    contDiff_id.add ((contDiff_id.pow 2).div_const 2)
  obtain ⟨u, hu_cd, hu_per, hu_ic, hu_pde⟩ :=
    exists_global_helmholtz_evolution one_pos Real.two_pi_pos hu₀ Real.cos_periodic hF
  refine ⟨u, hu_cd, hu_per, hu_ic, fun t x ↦ ?_, ?_⟩
  · simpa using hu_pde t x
  · rw [hu_ic 0, hu_ic Real.pi]
    norm_num [Real.cos_zero, Real.cos_pi]

end PeriodicDispersive

end
