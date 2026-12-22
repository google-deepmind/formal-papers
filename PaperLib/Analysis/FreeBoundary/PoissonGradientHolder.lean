/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.PDE.Regularity.GradientHolder
public import TauCeti.MeasureTheory.Function.Campanato

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior Gradient Hölder Regularity for Poisson Equations on Euclidean Balls

Establishes interior $C^{1,\alpha}$ gradient Hölder estimates and weak-to-classical gradient
identifications for weak solutions $u \in W^{1,2}(B_\rho(x_0))$ of Poisson's equation
$-\Delta u = f$ on Euclidean balls $B_\rho(x_0) \subseteq \mathbb{R}^d$ ($d \ge 1$) when the forcing
term $f$ is bounded and $\alpha$-Hölder continuous ($0 < \alpha < 1$).

## Main declarations

All declarations live in the `PDE` namespace:

* `exists_holderOnWith_primitive_of_bounded_holderOnWith`: represents a bounded $\alpha$-Hölder
  function $f$ on $B_\rho(x_0)$ as $-\mathrm{div}\, G$ for the single-coordinate primitive field
  $G(y) = \bigl(\int_{(x_0)_0}^{y_0} f(\mathrm{update}\, y \, 0 \, t) \, dt\bigr) e_0$, with
  explicit sup bound $\rho M_0$, $\alpha$-Hölder bound
  $2(\rho^{1 - \alpha} M_0 + \rho K_\alpha)$, and weak divergence identity proved via Fubini
  coordinate splitting and one-dimensional integration by parts.
* `exists_holderOnWith_gradient_ball_of_poisson`: deduces the interior $C^{1,\alpha}$ gradient
  Hölder bound for the precise representative of $\nabla u$ on the concentric half-ball
  $B_{\rho/2}(x_0)$ by applying `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient`
  to $-G$.
* `exists_contDiffOn_one_of_holderOnWith_gradient`: proves that any $u \in W^{1,2}(\Omega)$
  whose value and weak gradient agree almost everywhere on an open set $\Omega$ with continuous
  representatives $u^*$ and $g^*$ is Fréchet differentiable everywhere on $\Omega$ with
  $\nabla u^*(x) = g^*(x)$ for all $x \in \Omega$.
* `contDiffOn_one_of_continuousOn_gradient`: upgrades $u^*$ to $C^1(\Omega)$ under the same
  hypotheses.
* `exists_poisson_ball_quadratic_witness`: verifies joint satisfiability on the explicit
  non-constant radial torsion profile $w(y) = \frac{1}{2d}(\rho^2 - \|y - x_0\|^2)$ solving
  $-\Delta w = 1$ on $B_\rho(x_0)$.

## References

* Kunyi (Mark) Ma, *A Short Proof of Optimal Regularity for minimizers of the Alt-Phillips
  Problem*, arXiv:2607.08685 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
  TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace Topology

namespace PDE

/-! ### Coordinate primitive representation on a Euclidean ball -/

section CoordinatePrimitive

private def coordLinePoint {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp y) 0 t)

@[simp]
private lemma coordLinePoint_apply_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    coordLinePoint y t 0 = t := by simp [coordLinePoint]

@[simp]
private lemma coordLinePoint_apply_succ {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ)
    (j : Fin n) : coordLinePoint y t j.succ = y j.succ := by simp [coordLinePoint]

private lemma coordLinePoint_consEquivL {n : ℕ} (s t : ℝ) (y' : EuclideanSpace ℝ (Fin n)) :
    coordLinePoint (EuclideanSpace.consEquivL ℝ n (s, y')) t =
      EuclideanSpace.consEquivL ℝ n (t, y') := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma continuous_coordLinePoint {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Continuous (coordLinePoint y) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases continuous_id (fun j => ?_) i
  simpa [Function.update_of_ne (Fin.succ_ne_zero j)] using continuous_const

private lemma abs_coord_zero_sub_le_dist {n : ℕ} (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    |y 0 - z 0| ≤ dist y z := by
  have hsq : (y 0 - z 0) ^ 2 ≤ dist y z ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
    simp only [Real.dist_eq, sq_abs]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simpa [abs_of_nonneg dist_nonneg] using sq_le_sq.mp hsq

private lemma dist_coordLinePoint_le {n : ℕ} (y z : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    dist (coordLinePoint y t) (coordLinePoint z t) ≤ dist y z := by
  have hsq : dist (coordLinePoint y t) (coordLinePoint z t) ^ 2 ≤ dist y z ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Real.dist_eq, coordLinePoint_apply_zero, coordLinePoint_apply_succ,
      sub_self, sq_abs, zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  simpa [abs_of_nonneg dist_nonneg] using sq_le_sq.mp hsq

private lemma coordLinePoint_mem_ball_of_abs_le {n : ℕ}
    {x₀ y : EuclideanSpace ℝ (Fin (n + 1))} {ρ t : ℝ}
    (hy : y ∈ Metric.ball x₀ ρ) (ht : |t - x₀ 0| ≤ |y 0 - x₀ 0|) :
    coordLinePoint y t ∈ Metric.ball x₀ ρ := by
  rw [Metric.mem_ball] at hy ⊢
  have hρ : 0 < ρ := dist_nonneg.trans_lt hy
  have hsq : dist (coordLinePoint y t) x₀ ^ 2 ≤ dist y x₀ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Real.dist_eq, coordLinePoint_apply_zero, coordLinePoint_apply_succ, sq_abs]
    exact add_le_add (sq_le_sq.mpr ht) le_rfl
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le
    (hsq.trans_lt (sq_lt_sq' (by linarith [dist_nonneg (x := y) (y := x₀)]) hy))

private lemma abs_sub_le_of_mem_uIcc {c a b M : ℝ}
    (ha : |a - c| ≤ M) (hb : |b - c| ≤ M) {t : ℝ} (ht : t ∈ Set.uIcc a b) : |t - c| ≤ M := by
  rcases ht with ⟨hmin, hmax⟩
  rw [abs_le] at ha hb ⊢
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at hmin; rw [max_eq_right hab] at hmax; constructor <;> linarith
  · rw [min_eq_right hab] at hmin; rw [max_eq_left hab] at hmax; constructor <;> linarith

private lemma intervalIntegrable_comp_coordLinePoint {n : ℕ}
    {x₀ y : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ} (a b : ℝ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (Metric.ball x₀ ρ)) (hy : y ∈ Metric.ball x₀ ρ)
    (ha : |a - x₀ 0| ≤ |y 0 - x₀ 0|) (hb : |b - x₀ 0| ≤ |y 0 - x₀ 0|) :
    IntervalIntegrable (fun t => f (coordLinePoint y t)) volume a b :=
  ContinuousOn.intervalIntegrable (hf_cont.comp (continuous_coordLinePoint y).continuousOn
    fun _ ht => coordLinePoint_mem_ball_of_abs_le hy (abs_sub_le_of_mem_uIcc ha hb ht))

private lemma norm_single_zero_one (n : ℕ) :
    ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]

private lemma scalarPrimitive_sub_abs_le_of_abs_le {n : ℕ}
    {x₀ y z : EuclideanSpace ℝ (Fin (n + 1))} {ρ M₀ : ℝ} {Kα α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hM₀ : 0 ≤ M₀)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (Metric.ball x₀ ρ))
    (hf_bound : ∀ w ∈ Metric.ball x₀ ρ, |f w| ≤ M₀)
    (hf_holder : HolderOnWith Kα α f (Metric.ball x₀ ρ))
    (hy : y ∈ Metric.ball x₀ ρ) (hz : z ∈ Metric.ball x₀ ρ)
    (hzy : |z 0 - x₀ 0| ≤ |y 0 - x₀ 0|) :
    |(∫ t in x₀ 0..y 0, f (coordLinePoint y t)) -
        (∫ t in x₀ 0..z 0, f (coordLinePoint z t))| ≤
      2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)) * dist y z ^ (α : ℝ) := by
  have hint_xz_y := intervalIntegrable_comp_coordLinePoint (x₀ 0) (z 0) hf_cont hy (by simp) hzy
  have hint_zy_y := intervalIntegrable_comp_coordLinePoint (z 0) (y 0) hf_cont hy hzy le_rfl
  have hint_xz_z := intervalIntegrable_comp_coordLinePoint (x₀ 0) (z 0) hf_cont hz (by simp) le_rfl
  have hsplit : (∫ t in x₀ 0..y 0, f (coordLinePoint y t)) -
      (∫ t in x₀ 0..z 0, f (coordLinePoint z t)) =
      (∫ t in z 0..y 0, f (coordLinePoint y t)) +
        ∫ t in x₀ 0..z 0, (f (coordLinePoint y t) - f (coordLinePoint z t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_xz_y hint_zy_y,
      intervalIntegral.integral_sub hint_xz_y hint_xz_z]; ring
  have hI1 : |∫ t in z 0..y 0, f (coordLinePoint y t)| ≤ M₀ * dist y z := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := z 0) (b := y 0)
      (C := M₀) (f := fun t => f (coordLinePoint y t)) fun t ht => by
        simpa [Real.norm_eq_abs] using hf_bound _ (coordLinePoint_mem_ball_of_abs_le hy
          (abs_sub_le_of_mem_uIcc hzy le_rfl (Set.uIoc_subset_uIcc ht)))
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (abs_coord_zero_sub_le_dist y z) hM₀)
  have hdist_le : dist y z ≤ 2 * ρ := by
    rw [Metric.mem_ball] at hy hz
    calc dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle y x₀ z
      _ = dist y x₀ + dist z x₀ := by rw [dist_comm x₀ z]
      _ ≤ ρ + ρ := add_le_add hy.le hz.le
      _ = 2 * ρ := by ring
  have hI1' : |∫ t in z 0..y 0, f (coordLinePoint y t)| ≤
      2 * ρ ^ (1 - (α : ℝ)) * M₀ * dist y z ^ (α : ℝ) := by
    have h1a : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
    rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := z)) with hd0 | hdpos
    · rw [← hd0, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne')]; simpa [← hd0] using hI1
    · have hρ : 0 < ρ := dist_nonneg.trans_lt (Metric.mem_ball.mp hy)
      have hpow1 : dist y z = dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
        rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]
      have hpow2 : dist y z ^ (1 - (α : ℝ)) ≤ 2 * ρ ^ (1 - (α : ℝ)) := by
        calc dist y z ^ (1 - (α : ℝ)) ≤ (2 * ρ) ^ (1 - (α : ℝ)) :=
              Real.rpow_le_rpow dist_nonneg hdist_le h1a.le
          _ = 2 ^ (1 - (α : ℝ)) * ρ ^ (1 - (α : ℝ)) := Real.mul_rpow zero_le_two hρ.le
          _ ≤ (2 : ℝ) ^ (1 : ℝ) * ρ ^ (1 - (α : ℝ)) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [NNReal.coe_nonneg α]))
              (Real.rpow_nonneg hρ.le _)
          _ = 2 * ρ ^ (1 - (α : ℝ)) := by rw [Real.rpow_one]
      have hI1_mul : M₀ * dist y z = M₀ * (dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ)) := by
        rw [← hpow1]
      calc |∫ t in z 0..y 0, f (coordLinePoint y t)| ≤ M₀ * dist y z := hI1
        _ = M₀ * (dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ)) := hI1_mul
        _ ≤ M₀ * (2 * ρ ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ)) := by gcongr
        _ = 2 * ρ ^ (1 - (α : ℝ)) * M₀ * dist y z ^ (α : ℝ) := by ring
  have hI2 : |∫ t in x₀ 0..z 0, (f (coordLinePoint y t) - f (coordLinePoint z t))| ≤
      2 * ρ * (Kα : ℝ) * dist y z ^ (α : ℝ) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀ 0) (b := z 0)
      (C := (Kα : ℝ) * dist y z ^ (α : ℝ))
      (f := fun t => f (coordLinePoint y t) - f (coordLinePoint z t)) fun t ht => by
        have ht_icc := Set.uIoc_subset_uIcc ht
        have hy_mem := coordLinePoint_mem_ball_of_abs_le hy
          (abs_sub_le_of_mem_uIcc (by simp) hzy ht_icc)
        have hz_mem := coordLinePoint_mem_ball_of_abs_le hz
          (abs_sub_le_of_mem_uIcc (by simp) le_rfl ht_icc)
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        calc dist (f (coordLinePoint y t)) (f (coordLinePoint z t))
            ≤ (Kα : ℝ) * dist (coordLinePoint y t) (coordLinePoint z t) ^ (α : ℝ) :=
              hf_holder.dist_le hy_mem hz_mem
          _ ≤ (Kα : ℝ) * dist y z ^ (α : ℝ) := by gcongr; exact dist_coordLinePoint_le y z t
    rw [Real.norm_eq_abs] at hbd
    have hz_dist : |z 0 - x₀ 0| ≤ ρ :=
      (abs_coord_zero_sub_le_dist z x₀).trans (Metric.mem_ball.mp hz).le
    have hprod_nonneg : 0 ≤ ρ * (Kα : ℝ) * dist y z ^ (α : ℝ) :=
      mul_nonneg (mul_nonneg (dist_nonneg.trans_lt (Metric.mem_ball.mp hz)).le Kα.val_nonneg)
        (Real.rpow_nonneg dist_nonneg _)
    calc |∫ t in x₀ 0..z 0, (f (coordLinePoint y t) - f (coordLinePoint z t))|
        ≤ (Kα : ℝ) * dist y z ^ (α : ℝ) * |z 0 - x₀ 0| := hbd
      _ ≤ (Kα : ℝ) * dist y z ^ (α : ℝ) * ρ := by gcongr
      _ = 1 * (ρ * (Kα : ℝ) * dist y z ^ (α : ℝ)) := by ring
      _ ≤ 2 * (ρ * (Kα : ℝ) * dist y z ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hprod_nonneg
      _ = 2 * ρ * (Kα : ℝ) * dist y z ^ (α : ℝ) := by ring
  rw [hsplit]
  calc |(∫ t in z 0..y 0, f (coordLinePoint y t)) +
        ∫ t in x₀ 0..z 0, (f (coordLinePoint y t) - f (coordLinePoint z t))|
      ≤ |∫ t in z 0..y 0, f (coordLinePoint y t)| +
        |∫ t in x₀ 0..z 0, (f (coordLinePoint y t) - f (coordLinePoint z t))| := abs_add_le _ _
    _ ≤ 2 * ρ ^ (1 - (α : ℝ)) * M₀ * dist y z ^ (α : ℝ) +
        2 * ρ * (Kα : ℝ) * dist y z ^ (α : ℝ) := add_le_add hI1' hI2
    _ = 2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)) * dist y z ^ (α : ℝ) := by ring

private lemma hasDerivAt_comp_consEquivL {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hφ : Differentiable ℝ φ)
    (y' : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => φ (EuclideanSpace.consEquivL ℝ n (t, y')))
      (fderiv ℝ φ (EuclideanSpace.consEquivL ℝ n (s, y'))
        (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))) s := by
  have hline : (fun t : ℝ => EuclideanSpace.consEquivL ℝ n (t, y')) =
      fun t : ℝ => EuclideanSpace.consEquivL ℝ n (0, y') +
        t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
    ext t i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hder : HasDerivAt (fun t : ℝ => EuclideanSpace.consEquivL ℝ n (t, y'))
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) s := by
    rw [hline]
    simpa using ((hasDerivAt_id s).smul_const
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).const_add
      (EuclideanSpace.consEquivL ℝ n (0, y'))
  exact (hφ (EuclideanSpace.consEquivL ℝ n (s, y'))).hasFDerivAt.comp_hasDerivAt s hder

private lemma slice_weak_div_identity {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (Metric.ball x₀ ρ))
    (φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ))
    (y' : EuclideanSpace ℝ (Fin n)) :
    ∫ s : ℝ,
        (∫ t in x₀ 0..s, f (EuclideanSpace.consEquivL ℝ n (t, y'))) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            (EuclideanSpace.consEquivL ℝ n (s, y'))
            (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      -∫ s : ℝ, f (EuclideanSpace.consEquivL ℝ n (s, y')) *
        φ (EuclideanSpace.consEquivL ℝ n (s, y')) := by
  set E₀ := EuclideanSpace.consEquivL ℝ n
  set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  set F : ℝ → ℝ := fun s => ∫ t in x₀ 0..s, f (E₀ (t, y'))
  set ψ : ℝ → ℝ := fun s => φ (E₀ (s, y'))
  have hφ_diff : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    φ.contDiff.differentiable (by simp)
  have hψ_deriv : ∀ s : ℝ,
      HasDerivAt ψ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀) s :=
    fun s => hasDerivAt_comp_consEquivL φ hφ_diff y' s
  have hnot_ts_eq : ∀ s : ℝ,
      E₀ (s, y') ∉ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) →
      (∫ t in x₀ 0..s, f (E₀ (t, y'))) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀ = 0 ∧
        f (E₀ (s, y')) * ψ s = 0 := by
    intro s hnt
    have hφ0 : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) = 0 :=
      image_eq_zero_of_notMem_tsupport hnt
    have hd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) = 0 :=
      fderiv_of_notMem_tsupport ℝ hnt
    exact ⟨by rw [hd0, zero_apply, mul_zero], by dsimp [ψ]; rw [hφ0, mul_zero]⟩
  set rperp2 : ℝ := ∑ j : Fin n, (y' j - x₀ j.succ) ^ 2
  have hdist_eq : ∀ s : ℝ, dist (E₀ (s, y')) x₀ ^ 2 = (s - x₀ 0) ^ 2 + rperp2 := by
    intro s; rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
    simp [E₀, Real.dist_eq, sq_abs, rperp2]
  by_cases hrp : ρ ^ 2 ≤ rperp2
  · have hnot_ts_of_ge : ∀ s : ℝ,
        E₀ (s, y') ∉ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
      intro s h
      have hs : E₀ (s, y') ∈ Metric.ball x₀ ρ := φ.tsupport_subset h
      rw [Metric.mem_ball] at hs
      have hsq : dist (E₀ (s, y')) x₀ ^ 2 < ρ ^ 2 :=
        sq_lt_sq' (by linarith [dist_nonneg (x := E₀ (s, y')) (y := x₀)]) hs
      linarith [hdist_eq s, sq_nonneg (s - x₀ 0)]
    rw [integral_congr_ae (ae_of_all _ fun s => (hnot_ts_eq s (hnot_ts_of_ge s)).1),
      integral_congr_ae (ae_of_all _ fun s => (hnot_ts_eq s (hnot_ts_of_ge s)).2),
      integral_zero, neg_zero]
  · have hrp' : rperp2 < ρ ^ 2 := lt_of_not_ge hrp
    set δ : ℝ := √(ρ ^ 2 - rperp2)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hrp')
    have hδsq : δ ^ 2 = ρ ^ 2 - rperp2 := Real.sq_sqrt (sub_pos.mpr hrp').le
    set A : ℝ := x₀ 0 - δ
    set B : ℝ := x₀ 0 + δ
    have hmem_iff : ∀ s : ℝ, E₀ (s, y') ∈ Metric.ball x₀ ρ ↔ s ∈ Set.Ioo A B := by
      intro s
      rw [Metric.mem_ball, Set.mem_Ioo]
      constructor
      · intro hs
        have hsq : (s - x₀ 0) ^ 2 < δ ^ 2 := by
          have h1 : dist (E₀ (s, y')) x₀ ^ 2 < ρ ^ 2 :=
            sq_lt_sq' (by linarith [dist_nonneg (x := E₀ (s, y')) (y := x₀)]) hs
          linarith [hdist_eq s, hδsq]
        have habs : |s - x₀ 0| < δ := by
          simpa [Real.norm_eq_abs, abs_of_pos hδ] using sq_lt_sq.mp hsq
        rw [abs_lt] at habs; constructor <;> linarith
      · rintro ⟨hsA, hsB⟩
        have habs : |s - x₀ 0| < |δ| := by
          rw [abs_of_pos hδ]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hsq : (s - x₀ 0) ^ 2 < δ ^ 2 := by simpa [Real.norm_eq_abs] using sq_lt_sq.mpr habs
        have hdist_sq : dist (E₀ (s, y')) x₀ ^ 2 < ρ ^ 2 := by linarith [hdist_eq s, hδsq]
        exact lt_of_pow_lt_pow_left₀ 2 hρ.le hdist_sq
    set Kslice : Set ℝ :=
      {s : ℝ | E₀ (s, y') ∈ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)}
    have hK_sub_Ioo : Kslice ⊆ Set.Ioo A B := fun s hs => (hmem_iff s).mp (φ.tsupport_subset hs)
    rcases Set.eq_empty_or_nonempty Kslice with hK_empty | hK_ne
    · have hnot_ts : ∀ s : ℝ,
          E₀ (s, y') ∉ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
        intro s hs; have hmem : s ∈ Kslice := hs; rw [hK_empty] at hmem; exact hmem
      rw [integral_congr_ae (ae_of_all _ fun s => (hnot_ts_eq s (hnot_ts s)).1),
        integral_congr_ae (ae_of_all _ fun s => (hnot_ts_eq s (hnot_ts s)).2),
        integral_zero, neg_zero]
    · have hK_closed : IsClosed Kslice := (isClosed_tsupport _).preimage
        (E₀.continuous.comp (continuous_id.prodMk continuous_const))
      have hK_compact : IsCompact Kslice :=
        isCompact_Icc.of_isClosed_subset hK_closed (hK_sub_Ioo.trans Set.Ioo_subset_Icc_self)
      obtain ⟨smin, hsmin_mem, hsmin_min⟩ := hK_compact.exists_isMinOn hK_ne continuousOn_id
      obtain ⟨smax, hsmax_mem, hsmax_max⟩ := hK_compact.exists_isMaxOn hK_ne continuousOn_id
      have hsmin_Ioo : smin ∈ Set.Ioo A B := hK_sub_Ioo hsmin_mem
      have hsmax_Ioo : smax ∈ Set.Ioo A B := hK_sub_Ioo hsmax_mem
      have hsmin_le_smax : smin ≤ smax := hsmin_min hsmax_mem
      set a' : ℝ := (A + smin) / 2
      set b' : ℝ := (smax + B) / 2
      have hA_lt : A < a' := by dsimp [a']; linarith [hsmin_Ioo.1]
      have ha'_lt : a' < smin := by dsimp [a']; linarith [hsmin_Ioo.1]
      have hb'_gt : smax < b' := by dsimp [b']; linarith [hsmax_Ioo.2]
      have hb'_lt : b' < B := by dsimp [b']; linarith [hsmax_Ioo.2]
      have ha'b' : a' < b' := lt_trans ha'_lt (lt_of_le_of_lt hsmin_le_smax hb'_gt)
      have ha'_not_mem : a' ∉ Kslice := fun h => absurd (hsmin_min h) (not_le_of_gt ha'_lt)
      have hb'_not_mem : b' ∉ Kslice := fun h => absurd (hsmax_max h) (not_le_of_gt hb'_gt)
      have hψa' : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (a', y')) = 0 :=
        image_eq_zero_of_notMem_tsupport ha'_not_mem
      have hψb' : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (b', y')) = 0 :=
        image_eq_zero_of_notMem_tsupport hb'_not_mem
      have hout : ∀ s ∉ Set.Ioo a' b',
          F s * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀ = 0 ∧
            f (E₀ (s, y')) * ψ s = 0 := by
        intro s hs
        refine hnot_ts_eq s fun hsK => ?_
        rcases not_and_or.mp (by simpa only [Set.mem_Ioo] using hs) with h | h
        · exact absurd (hsmin_min hsK) (not_le_of_gt (lt_of_le_of_lt (not_lt.mp h) ha'_lt))
        · exact absurd (hsmax_max hsK) (not_le_of_gt (lt_of_lt_of_le hb'_gt (not_lt.mp h)))
      have hcont_Ioo : ContinuousOn (fun t : ℝ => f (E₀ (t, y'))) (Set.Ioo A B) :=
        hf_cont.comp (E₀.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun t ht => (hmem_iff t).mpr ht
      have hx₀_Ioo : x₀ 0 ∈ Set.Ioo A B := ⟨by linarith, by linarith⟩
      have hIcc_sub : Set.Icc a' b' ⊆ Set.Ioo A B := fun s hs =>
        ⟨lt_of_lt_of_le hA_lt hs.1, lt_of_le_of_lt hs.2 hb'_lt⟩
      have huIcc_sub : ∀ {u v : ℝ}, u ∈ Set.Ioo A B → v ∈ Set.Ioo A B →
          Set.uIcc u v ⊆ Set.Ioo A B := fun hu hv _ ht =>
        ⟨lt_of_lt_of_le (lt_min hu.1 hv.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hu.2 hv.2)⟩
      have hF_deriv : ∀ s ∈ Set.uIcc a' b', HasDerivAt F (f (E₀ (s, y'))) s := by
        intro s hs
        rw [Set.uIcc_of_le ha'b'.le] at hs
        have hs_Ioo := hIcc_sub hs
        exact intervalIntegral.integral_hasDerivAt_right
          ((hcont_Ioo.mono (huIcc_sub hx₀_Ioo hs_Ioo)).intervalIntegrable)
          (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo s hs_Ioo)
          (hcont_Ioo.continuousAt (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2))
      have hint_f : IntervalIntegrable (fun t : ℝ => f (E₀ (t, y'))) volume a' b' :=
        (hcont_Ioo.mono (fun _ hs => hIcc_sub (Set.uIcc_of_le ha'b'.le ▸ hs))).intervalIntegrable
      have hint_dψ : IntervalIntegrable
          (fun s : ℝ => fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀)
          volume a' b' :=
        (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
          (E₀.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable a' b'
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        hF_deriv (fun s _ => hψ_deriv s) hint_f hint_dψ
      dsimp [ψ] at hibp
      rw [hψb', hψa', mul_zero, mul_zero, sub_zero] at hibp
      have hset1 : ∫ s : ℝ,
          F s * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀ =
          ∫ s in a'..b',
            F s * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => (hout s hs).1,
          intervalIntegral.integral_of_le ha'b'.le, integral_Ioc_eq_integral_Ioo]
      have hset2 : ∫ s : ℝ, f (E₀ (s, y')) * ψ s = ∫ s in a'..b', f (E₀ (s, y')) * ψ s := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => (hout s hs).2,
          intervalIntegral.integral_of_le ha'b'.le, integral_Ioc_eq_integral_Ioo]
      rw [hset1, hset2, hibp, zero_sub]

private lemma continuous_integrable_of_continuousOn_ball_of_eq_zero {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    {φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ)}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : ContinuousOn H (Metric.ball x₀ ρ))
    (hH_zero : ∀ y ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ), H y = 0) :
    Continuous H ∧ Integrable H volume := by
  have hcov : Metric.ball x₀ ρ ∪
      (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact (em (y ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ))).imp
      (fun h => φ.tsupport_subset h) id
  have hc : Continuous H := by
    rw [← continuousOn_univ, ← hcov]
    exact (continuousOn_union_iff_of_isOpen Metric.isOpen_ball
      (isClosed_tsupport _).isOpen_compl).2
      ⟨hH_cont, (continuousOn_const (c := (0 : ℝ))).congr hH_zero⟩
  have hs : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy =>
      by_contra fun hnt => hy (hH_zero y hnt)
  exact ⟨hc, hc.integrable_of_hasCompactSupport hs⟩

private theorem exists_holderOnWith_primitive_succ {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ M₀ : ℝ} {Kα α : ℝ≥0}
    (hρ : 0 < ρ) (hα : 0 < α) (hα1 : α < 1) (hM₀ : 0 ≤ M₀)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (Metric.ball x₀ ρ))
    (hf_bound : ∀ y ∈ Metric.ball x₀ ρ, |f y| ≤ M₀)
    (hf_holder : HolderOnWith Kα α f (Metric.ball x₀ ρ)) :
    ∃ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ y ∈ Metric.ball x₀ ρ, ‖G y‖ ≤ ρ * M₀) ∧
      HolderOnWith (Real.toNNReal (2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)))) α G
        (Metric.ball x₀ ρ) ∧
      ∀ φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ),
        ∫ y in Metric.ball x₀ ρ,
            ⟪G y, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
          -∫ y in Metric.ball x₀ ρ, f y * φ y := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => (∫ t in x₀ 0..y 0, f (coordLinePoint y t)) • e₀
  have hG_hol : HolderOnWith
      (Real.toNNReal (2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)))) α G
      (Metric.ball x₀ ρ) := by
    refine HolderOnWith.of_dist_le fun y hy z hz => ?_
    have hK_G_nonneg : 0 ≤ 2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)) := by positivity
    have hdist_G : dist (G y) (G z) =
        |(∫ t in x₀ 0..y 0, f (coordLinePoint y t)) -
          (∫ t in x₀ 0..z 0, f (coordLinePoint z t))| := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_single_zero_one, mul_one]
    rw [hdist_G, Real.coe_toNNReal _ hK_G_nonneg]
    rcases le_total |z 0 - x₀ 0| |y 0 - x₀ 0| with hzy | hyz
    · exact scalarPrimitive_sub_abs_le_of_abs_le hα hα1 hM₀ hf_cont hf_bound hf_holder hy hz hzy
    · rw [abs_sub_comm, dist_comm y z]
      exact scalarPrimitive_sub_abs_le_of_abs_le hα hα1 hM₀ hf_cont hf_bound hf_holder hz hy hyz
  refine ⟨G, ?_, hG_hol, ?_⟩
  · intro y hy
    rw [norm_smul, Real.norm_eq_abs, norm_single_zero_one, mul_one]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀ 0) (b := y 0)
      (C := M₀) (f := fun t => f (coordLinePoint y t)) fun t ht => by
        have ht_ball : coordLinePoint y t ∈ Metric.ball x₀ ρ :=
          coordLinePoint_mem_ball_of_abs_le hy
            (abs_sub_le_of_mem_uIcc (by simp) le_rfl (Set.uIoc_subset_uIcc ht))
        simpa [Real.norm_eq_abs] using hf_bound _ ht_ball
    rw [Real.norm_eq_abs] at hbd
    have hy_dist : |y 0 - x₀ 0| ≤ ρ :=
      (abs_coord_zero_sub_le_dist y x₀).trans (Metric.mem_ball.mp hy).le
    calc |∫ t in x₀ 0..y 0, f (coordLinePoint y t)|
        ≤ M₀ * |y 0 - x₀ 0| := hbd
      _ ≤ M₀ * ρ := mul_le_mul_of_nonneg_left hy_dist hM₀
      _ = ρ * M₀ := mul_comm M₀ ρ
  · intro φ
    have hG_cont : ContinuousOn G (Metric.ball x₀ ρ) := hG_hol.continuousOn hα
    have hgrad_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (φ.contDiff.continuous_fderiv (by simp))
    set H₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y => ⟪G y, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ
    set H₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => f y * φ y
    have hH₁_zero : ∀ y ∉ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), H₁ y = 0 := by
      intro y hy
      dsimp [H₁]
      rw [gradient_of_notMem_tsupport hy, inner_zero_right]
    have hH₂_zero : ∀ y ∉ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), H₂ y = 0 := by
      intro y hy
      simp [H₂, image_eq_zero_of_notMem_tsupport hy]
    have hH₁_int : Integrable H₁ volume :=
      (continuous_integrable_of_continuousOn_ball_of_eq_zero
        (hG_cont.inner hgrad_cont.continuousOn) hH₁_zero).2
    have hH₂_int : Integrable H₂ volume :=
      (continuous_integrable_of_continuousOn_ball_of_eq_zero
        (hf_cont.mul φ.continuous.continuousOn) hH₂_zero).2
    have hset1 : ∫ y in Metric.ball x₀ ρ, H₁ y = ∫ y, H₁ y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        hH₁_zero y fun h => hy (φ.tsupport_subset h)
    have hset2 : ∫ y in Metric.ball x₀ ρ, H₂ y = ∫ y, H₂ y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        hH₂_zero y fun h => hy (φ.tsupport_subset h)
    set E₀ := EuclideanSpace.consEquivL ℝ n
    have hmp := EuclideanSpace.measurePreserving_consEquivL n
    have hint_prod1 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin n) => H₁ (E₀ z))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb E₀.toHomeomorph.measurableEmbedding).2 hH₁_int
    have hint_prod2 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin n) => H₂ (E₀ z))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb E₀.toHomeomorph.measurableEmbedding).2 hH₂_int
    have hH₁_eval : ∀ (s : ℝ) (y' : EuclideanSpace ℝ (Fin n)),
        H₁ (E₀ (s, y')) =
          (∫ t in x₀ 0..s, f (E₀ (t, y'))) *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀ := by
      intro s y'
      dsimp [H₁, G]
      rw [real_inner_smul_left, inner_gradient_right, conj_trivial,
        EuclideanSpace.consEquivL_apply_zero]
      congr 2
      ext t
      exact congrArg f (coordLinePoint_consEquivL s t y')
    rw [hset1, hset2, ← hmp.integral_comp E₀.toHomeomorph.measurableEmbedding H₁,
      ← hmp.integral_comp E₀.toHomeomorph.measurableEmbedding H₂,
      Measure.volume_eq_prod, integral_prod_symm _ hint_prod1,
      integral_prod_symm _ hint_prod2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y' => ?_)
    have hslice_eq : (fun s : ℝ => H₁ (E₀ (s, y'))) = fun s : ℝ =>
        (∫ t in x₀ 0..s, f (E₀ (t, y'))) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (E₀ (s, y')) e₀ :=
      funext fun s => hH₁_eval s y'
    dsimp only
    rw [hslice_eq]
    exact slice_weak_div_identity hρ hf_cont φ y'

/-- **Coordinate primitive representation on a Euclidean ball.** Let `d ≥ 1`, `x₀ ∈ ℝ^d`,
`ρ > 0`, `0 < α < 1`, and let `f` be continuous on `Metric.ball x₀ ρ` with `|f| ≤ M₀` (`0 ≤ M₀`)
and `HolderOnWith Kα α f (Metric.ball x₀ ρ)`. Then the single-coordinate primitive field
`G(y) = (∫ t in x₀ 0..y 0, f (update y 0 t)) • e₀` satisfies:
1. `‖G y‖ ≤ ρ * M₀` for all `y ∈ Metric.ball x₀ ρ`;
2. `HolderOnWith (Real.toNNReal (2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)))) α G
   (Metric.ball x₀ ρ)`;
3. `∫ y in Metric.ball x₀ ρ, ⟪G y, ∇ φ y⟫_ℝ = -∫ y in Metric.ball x₀ ρ, f y * φ y` for every
   smooth compactly supported test function `φ` on `Metric.ball x₀ ρ`. -/
theorem exists_holderOnWith_primitive_of_bounded_holderOnWith {d : ℕ} (hd : 0 < d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ M₀ : ℝ} {Kα α : ℝ≥0}
    (hρ : 0 < ρ) (hα : 0 < α) (hα1 : α < 1) (hM₀ : 0 ≤ M₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (Metric.ball x₀ ρ))
    (hf_bound : ∀ y ∈ Metric.ball x₀ ρ, |f y| ≤ M₀)
    (hf_holder : HolderOnWith Kα α f (Metric.ball x₀ ρ)) :
    ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ y ∈ Metric.ball x₀ ρ, ‖G y‖ ≤ ρ * M₀) ∧
      HolderOnWith (Real.toNNReal (2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)))) α G
        (Metric.ball x₀ ρ) ∧
      ∀ φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ),
        ∫ y in Metric.ball x₀ ρ, ⟪G y, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y⟫_ℝ =
          -∫ y in Metric.ball x₀ ρ, f y * φ y := by
  revert x₀ ρ M₀ Kα α hρ hα hα1 hM₀ f hf_cont hf_bound hf_holder
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  intro x₀ ρ M₀ Kα α hρ hα hα1 hM₀ f hf_cont hf_bound hf_holder
  exact exists_holderOnWith_primitive_succ hρ hα hα1 hM₀ hf_cont hf_bound hf_holder

end CoordinatePrimitive

/-! ### Interior `C^{1,α}` gradient Hölder estimate on a ball for Poisson's equation -/

section PoissonGradientHolder

/-- **Interior `C^{1,α}` gradient Hölder estimate on a ball for Poisson's equation.** For `d ≥ 1`
and `0 < α < 1`, there exists `C > 0` depending only on `d` and `α` such that for every ball
`Metric.ball x₀ ρ` (`ρ > 0`), any continuous forcing `f` on `Metric.ball x₀ ρ` with `|f| ≤ M₀`
(`0 ≤ M₀`) and `HolderOnWith Kα α f (Metric.ball x₀ ρ)`, and any weak solution
`u ∈ W^{1,2}(Metric.ball x₀ ρ)` of `-Δu = f` against test functions, the precise representative
of `∇u` is `α`-Hölder continuous on the concentric half-ball `Metric.ball x₀ (ρ / 2)` with constant
`(Real.toNNReal (C * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ) +
  ρ ^ (-(d : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖)))`. -/
theorem exists_holderOnWith_gradient_ball_of_poisson {d : ℕ} (hd : 0 < d) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {ρ M₀ : ℝ} {Kα : ℝ≥0}
      {f : EuclideanSpace ℝ (Fin d) → ℝ}
      {u : W1p volume ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩ 2},
      0 < ρ → 0 ≤ M₀ → ContinuousOn f (Metric.ball x₀ ρ) →
      (∀ y ∈ Metric.ball x₀ ρ, |f y| ≤ M₀) →
      HolderOnWith Kα α f (Metric.ball x₀ ρ) →
      (∀ φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ),
        energyFormH1 (fun _ => 1) 0 0 u
          (W1p.ofTestFunctionₗ volume ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩ 2 φ) =
          ∫ y in Metric.ball x₀ ρ, f y * φ y) →
      HolderOnWith
        (Real.toNNReal (C * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ) +
          ρ ^ (-(d : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖)))
        α (preciseRepresentative volume (W1p.gradient u)) (Metric.ball x₀ (ρ / 2)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨C₀, hC₀, hgrad⟩ := exists_holderOnWith_preciseRepresentative_gradient (n := n) hα hα1
  set M₂ : ℝ := max 2 ((2 : ℝ) ^ (((n : ℝ) + 1) / 2 + (α : ℝ)))
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  refine ⟨(C₀ + 1) * M₂, by positivity, ?_⟩
  intro x₀ ρ M₀ Kα f u hρ hM₀ hf_cont hf_bound hf_holder hu
  obtain ⟨G, -, hG_hol, hG_div⟩ := exists_holderOnWith_primitive_of_bounded_holderOnWith
    hd hρ hα hα1 hM₀ hf_cont hf_bound hf_holder
  set K_G : ℝ≥0 := Real.toNNReal (2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)))
  have hK_G_nonneg : 0 ≤ 2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)) := by positivity
  have hthick : thickening (ρ / 2) (Metric.ball x₀ (ρ / 2)) ⊆ Metric.ball x₀ ρ :=
    (Metric.thickening_ball x₀ (ρ / 2) (ρ / 2)).trans (Metric.ball_subset_ball (by linarith))
  have hnegG_hol : HolderOnWith K_G α (fun y => -G y)
      (thickening (ρ / 2) (Metric.ball x₀ (ρ / 2))) :=
    HolderOnWith.of_dist_le fun y hy z hz => by
      simpa [dist_neg_neg] using (hG_hol.mono hthick).dist_le hy hz
  have hnegG_eq : ∀ φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ),
      energyFormH1 (fun _ => 1) 0 0 u
        (W1p.ofTestFunctionₗ volume ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩ 2 φ) =
        ∫ y in Metric.ball x₀ ρ, ⟪-G y, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ := by
    intro φ; simp_rw [inner_neg_left, integral_neg, hG_div φ, neg_neg]; exact hu φ
  have hres := hgrad hnegG_hol hnegG_eq (half_pos hρ) hthick
  have hKG_val : (K_G : ℝ) = 2 * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)) :=
    Real.coe_toNNReal _ hK_G_nonneg
  have hrpow_half : (ρ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) =
      (2 : ℝ) ^ (((n : ℝ) + 1) / 2 + (α : ℝ)) * ρ ^ (-((n + 1 : ℕ) : ℝ) / 2 - (α : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hρ.le (inv_nonneg.mpr zero_le_two),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    congr 2; push_cast; ring
  have hterm1 : (K_G : ℝ) ≤ M₂ * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ)) :=
    hKG_val ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hterm2 : (ρ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * ‖W1p.gradient u‖ ≤
      M₂ * (ρ ^ (-((n + 1 : ℕ) : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖) := by
    rw [hrpow_half, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsum : (K_G : ℝ) + (ρ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * ‖W1p.gradient u‖ ≤
      M₂ * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ) +
        ρ ^ (-((n + 1 : ℕ) : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖) := by linarith
  have hconst_le : (C₀ * ((K_G : ℝ) +
      (ρ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * ‖W1p.gradient u‖)).toNNReal ≤
      Real.toNNReal ((C₀ + 1) * M₂ * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ) +
        ρ ^ (-((n + 1 : ℕ) : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖)) := by
    refine Real.toNNReal_le_toNNReal ?_
    calc C₀ * ((K_G : ℝ) + (ρ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * ‖W1p.gradient u‖)
        ≤ (C₀ + 1) *
            ((K_G : ℝ) + (ρ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * ‖W1p.gradient u‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (add_nonneg K_G.val_nonneg (by positivity))
      _ ≤ (C₀ + 1) * (M₂ * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ) +
            ρ ^ (-((n + 1 : ℕ) : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖)) :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = (C₀ + 1) * M₂ * (ρ ^ (1 - (α : ℝ)) * M₀ + ρ * (Kα : ℝ) +
            ρ ^ (-((n + 1 : ℕ) : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖) := by ring
  exact HolderOnWith.of_dist_le fun y hy z hz => (hres.dist_le hy hz).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hconst_le) (by positivity))

end PoissonGradientHolder

/-! ### Weak-to-classical gradient agreement on an open set -/

section WeakToClassical

private lemma hasWeakFDerivOn_innerSL_of_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Omega : Opens E}
    {u : W1p volume Omega 2} {uStar : E → ℝ} {gStar : E → E}
    (hu_ae : (W1p.value u : E → ℝ) =ᵐ[volume.restrict Omega] uStar)
    (hg_ae : (W1p.gradient u : E → E) =ᵐ[volume.restrict Omega] gStar) :
    HasWeakFDerivOn volume Omega uStar (fun x => innerSL ℝ (gStar x)) :=
  ((W1p.hasWeakFDerivOn u).congr_ae hu_ae).congr_ae_deriv
    (hg_ae.mono fun _ hx => by dsimp only; rw [hx])

/-- **Weak-to-classical gradient agreement on an open set.** Let `Ω ⊆ E` be an open subset of a
finite-dimensional real inner product space, and let `u ∈ W^{1,2}(Ω)` have continuous
representatives `uStar` for its value and `gStar` for its weak gradient almost everywhere on `Ω`.
Then `uStar` is Fréchet differentiable everywhere on `Ω` (`DifferentiableOn ℝ uStar Ω`), and its
classical gradient agrees with `gStar` at every point of `Ω`. -/
theorem exists_contDiffOn_one_of_holderOnWith_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Omega : Opens E}
    {u : W1p volume Omega 2} {uStar : E → ℝ} {gStar : E → E}
    (hu_cont : ContinuousOn uStar Omega)
    (hu_ae : (W1p.value u : E → ℝ) =ᵐ[volume.restrict Omega] uStar)
    (hg_cont : ContinuousOn gStar Omega)
    (hg_ae : (W1p.gradient u : E → E) =ᵐ[volume.restrict Omega] gStar) :
    DifferentiableOn ℝ uStar Omega ∧ ∀ x ∈ Omega, gradient uStar x = gStar x := by
  have hweak := hasWeakFDerivOn_innerSL_of_ae hu_ae hg_ae
  have hU_cont : ContinuousOn (fun x => innerSL ℝ (gStar x)) Omega :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_continuousOn hg_cont
  have hfderiv : ∀ x ∈ Omega, HasFDerivAt uStar (innerSL ℝ (gStar x)) x :=
    fun x hx => hweak.hasFDerivAt_of_continuousOn hu_cont hU_cont hx
  refine ⟨fun x hx => (hfderiv x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, (hfderiv x hx).fderiv]
  ext v; simp

/-- **Interior `C¹` regularity from continuous value and gradient representatives.** Under the
hypotheses of `PDE.exists_contDiffOn_one_of_holderOnWith_gradient`, `uStar` is of class
`C¹` on `Ω` with classical gradient `gStar`. -/
theorem contDiffOn_one_of_continuousOn_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Omega : Opens E}
    {u : W1p volume Omega 2} {uStar : E → ℝ} {gStar : E → E}
    (hu_cont : ContinuousOn uStar Omega)
    (hu_ae : (W1p.value u : E → ℝ) =ᵐ[volume.restrict Omega] uStar)
    (hg_cont : ContinuousOn gStar Omega)
    (hg_ae : (W1p.gradient u : E → E) =ᵐ[volume.restrict Omega] gStar) :
    ContDiffOn ℝ 1 uStar Omega ∧ ∀ x ∈ Omega, gradient uStar x = gStar x := by
  have hU_cont : ContDiffOn ℝ 0 (fun x => innerSL ℝ (gStar x)) Omega :=
    contDiffOn_zero.2 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_continuousOn hg_cont)
  have hcd : ContDiffOn ℝ 1 uStar Omega := by
    simpa using (hasWeakFDerivOn_innerSL_of_ae hu_ae hg_ae).contDiffOn_succ hu_cont hU_cont
  exact ⟨hcd, (exists_contDiffOn_one_of_holderOnWith_gradient hu_cont hu_ae hg_cont hg_ae).2⟩

end WeakToClassical

/-! ### Intended-domain quadratic Poisson benchmark witness -/

section Benchmark

private lemma fderiv_quadratic_ball_profile {d : ℕ} (x₀ y : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) => (ρ ^ 2 - ‖z - x₀‖ ^ 2) / (2 * (d : ℝ)))
      ((-(1 / (d : ℝ))) • innerSL ℝ (y - x₀)) y := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => z - x₀)
      (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x₀
  have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ‖z - x₀‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (y - x₀))) y := by
    refine (HasFDerivAt.norm_sq hsub).congr_fderiv ?_; ext v; simp
  have hw_eq : (fun z : EuclideanSpace ℝ (Fin d) => (ρ ^ 2 - ‖z - x₀‖ ^ 2) / (2 * (d : ℝ))) =
      fun z : EuclideanSpace ℝ (Fin d) => (ρ ^ 2 - ‖z - x₀‖ ^ 2) * (2 * (d : ℝ))⁻¹ := by
    ext z; simp [div_eq_mul_inv]
  rw [hw_eq]
  refine ((hasFDerivAt_const (ρ ^ 2) y).sub hnsq |>.mul_const (2 * (d : ℝ))⁻¹).congr_fderiv ?_
  ext v; simp only [smul_apply, zero_sub, neg_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]; ring

private lemma divMatrixGradient_one_quadratic_ball {d : ℕ} (hd : 0 < d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) {B : Opens (EuclideanSpace ℝ (Fin d))}
    (hw_cd : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin d) =>
      (ρ ^ 2 - ‖y - x₀‖ ^ 2) / (2 * (d : ℝ)))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ B) :
    divMatrixGradient (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun z => (ρ ^ 2 - ‖z - x₀‖ ^ 2) / (2 * (d : ℝ))) y = -1 := by
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun z => (ρ ^ 2 - ‖z - x₀‖ ^ 2) / (2 * (d : ℝ))
  rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hw_cd.contDiffOn hy]
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hterm : ∀ i : Fin d, fderiv ℝ (fun z => fderiv ℝ w z (b i)) y (b i) = -(1 / (d : ℝ)) := by
    intro i
    have hfun : (fun z => fderiv ℝ w z (b i)) = fun z => -(1 / (d : ℝ)) * ⟪b i, z - x₀⟫_ℝ := by
      ext z; rw [(fderiv_quadratic_ball_profile x₀ z ρ).fderiv, smul_apply, innerSL_apply_apply,
        smul_eq_mul, real_inner_comm]
    rw [hfun]
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ⟪b i, z - x₀⟫_ℝ)
        (innerSL ℝ (b i)) y :=
      (innerSL ℝ (b i)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
    have hder : HasFDerivAt (fun z => -(1 / (d : ℝ)) * ⟪b i, z - x₀⟫_ℝ)
        ((-(1 / (d : ℝ))) • innerSL ℝ (b i)) y :=
      (h1.const_mul (-(1 / (d : ℝ)))).congr_fderiv (by ext v; simp [smul_eq_mul])
    rw [hder.fderiv]
    simp [smul_apply, innerSL_apply_apply, b, smul_eq_mul]
  have hdiag : ∀ j : Fin d, (∑ i : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j i *
      fderiv ℝ (fun z => fderiv ℝ w z (b i)) y (b j)) = -(1 / (d : ℝ)) := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp [hterm j]
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]

/-- **Intended-domain quadratic Poisson witness.** In every dimension `d ≥ 1`, for every center
`x₀ ∈ ℝ^d`, radius `ρ > 0`, and Hölder exponent `0 < α < 1`, the explicit radial torsion profile
`w(y) = (ρ² - ‖y - x₀‖²) / (2 d)` defines a `W^{1,2}(Metric.ball x₀ ρ)` weak solution of
`-Δu = 1` satisfying every hypothesis of `exists_holderOnWith_primitive_of_bounded_holderOnWith`,
`exists_holderOnWith_gradient_ball_of_poisson`, and
`exists_contDiffOn_one_of_holderOnWith_gradient`, with classical gradient
`∇w(y) = -(1 / (d : ℝ)) • (y - x₀)` on `Metric.ball x₀ ρ`. -/
theorem exists_poisson_ball_quadratic_witness {d : ℕ} (hd : 0 < d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ (u : W1p volume ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩ 2)
      (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (gStar G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      ContinuousOn w (Metric.ball x₀ ρ) ∧
      (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ ρ)] w ∧
      ContinuousOn gStar (Metric.ball x₀ ρ) ∧
      (W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Metric.ball x₀ ρ)] gStar ∧
      (∀ φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ),
        energyFormH1 (fun _ => 1) 0 0 u
          (W1p.ofTestFunctionₗ volume ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩ 2 φ) =
          ∫ y in Metric.ball x₀ ρ, (1 : ℝ) * φ y) ∧
      (∀ y ∈ Metric.ball x₀ ρ, ‖G y‖ ≤ ρ * 1) ∧
      HolderOnWith
        (Real.toNNReal (2 * (ρ ^ (1 - (α : ℝ)) * 1 + ρ * ((0 : ℝ≥0) : ℝ)))) α
        G (Metric.ball x₀ ρ) ∧
      (∀ φ : 𝓓(⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩, ℝ),
        ∫ y in Metric.ball x₀ ρ, ⟪G y, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y⟫_ℝ =
          -∫ y in Metric.ball x₀ ρ, (1 : ℝ) * φ y) ∧
      (∃ C > 0, HolderOnWith
        (Real.toNNReal (C * (ρ ^ (1 - (α : ℝ)) * 1 + ρ * ((0 : ℝ≥0) : ℝ) +
          ρ ^ (-(d : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient u‖)))
        α (preciseRepresentative volume (W1p.gradient u)) (Metric.ball x₀ (ρ / 2))) ∧
      (∀ y ∈ Metric.ball x₀ ρ, gradient w y = -(1 / (d : ℝ)) • (y - x₀)) := by
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (ρ ^ 2 - ‖y - x₀‖ ^ 2) / (2 * (d : ℝ))
  have hw_cd : ContDiff ℝ 2 w :=
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := B) (p := 2) isOpen_univ (hw_cd.of_le one_le_two).contDiffOn
    (isCompact_closedBall x₀ ρ) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hgrad_cont : Continuous (∇ w) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hw_cd.continuous_fderiv (by norm_num))
  have hu_eq : ∀ φ : 𝓓(B, ℝ), energyFormH1 (fun _ => 1) 0 0 u
      (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ y in B, (1 : ℝ) * φ y := by
    intro φ
    have hcd2 : ContDiffOn ℝ 2 w B := hw_cd.contDiffOn
    have hcd1 : ContDiffOn ℝ 1 w B := hcd2.of_le one_le_two
    rw [hcd1.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
      (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ hcd2.matrixBilinearForm_gradient _) hu_val φ, ← integral_neg]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
    rw [divMatrixGradient_one_quadratic_ball hd x₀ ρ hw_cd hy]; ring
  obtain ⟨G, hG_bd, hG_hol, hG_div⟩ := exists_holderOnWith_primitive_of_bounded_holderOnWith
    (d := d) hd (x₀ := x₀) (ρ := ρ) (M₀ := 1) (Kα := 0) (α := α) hρ hα hα1 zero_le_one
    (f := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  obtain ⟨C, hC, hball_hol⟩ := exists_holderOnWith_gradient_ball_of_poisson hd hα hα1
  have hu_grad_hol := hball_hol (Kα := 0) hρ zero_le_one continuousOn_const (fun _ _ => by simp)
    (fun _ _ _ _ => by simp) hu_eq
  have hcl := exists_contDiffOn_one_of_holderOnWith_gradient
    hw_cd.continuous.continuousOn hu_val hgrad_cont.continuousOn hu_grad
  refine ⟨u, w, ∇ w, G, hw_cd.continuous.continuousOn, hu_val, hgrad_cont.continuousOn, hu_grad,
    hu_eq, hG_bd, hG_hol, hG_div, ⟨C, hC, hu_grad_hol⟩, fun y hy => ?_⟩
  rw [hcl.2 y hy]
  apply (InnerProductSpace.toDual ℝ _).injective
  rw [toDual_gradient, (fderiv_quadratic_ball_profile x₀ y ρ).fderiv]
  ext v; simp [smul_apply, innerSL_apply_apply, smul_eq_mul]

end Benchmark

end PDE
