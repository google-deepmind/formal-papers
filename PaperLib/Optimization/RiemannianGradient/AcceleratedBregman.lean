/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HessianUpperComparison
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Accelerated Optimization on Riemannian Manifolds via Bregman Euler–Lagrange Flows

Continuous-time variational acceleration on smooth Riemannian manifolds generalizes the Euclidean
Bregman Lagrangian framework of Wibisono, Wilson & Jordan (2016) to geodesically convex objectives
on manifolds with bounded sectional curvature, following Alimisis, Orvieto, Bécigneul & Lucchi
(2020) and Duruisseaux & Leok (2022). Given an order parameter `p > 0`, scaling `C > 0`, and
curvature-damping factor `lam ≥ 1` dominating the Hessian of the half-squared distance potential
`h(x) = dist(pStar, x) ^ 2 / 2` on a normal ball `Metric.ball pStar r`, trajectories of the
second-order Riemannian Bregman Euler–Lagrange ODE

`∇_{γ'(t)} γ'(t) + ((lam * p + 1) / t) • γ'(t) + (C * p ^ 2 * t ^ (p - 2)) • grad f (γ(t)) = 0`

dissipate a time-rescaled Lyapunov energy functional and achieve the accelerated polynomial
convergence rate `f(γ(t)) - f(pStar) ≤ O(t ^ (-p))` as `t → ∞`.

## Main declarations

* `Optimization.RiemannianGradient.IsRiemannianBregmanCurve`,
  `Optimization.RiemannianGradient.isRiemannianBregmanCurve_def`,
  `Optimization.RiemannianGradient.isRiemannianBregmanCurve_iff`:
  the second-order Riemannian Bregman Euler–Lagrange ODE predicate on a parameter set `S : Set ℝ`.
* `Optimization.RiemannianGradient.bregmanLyapunovEnergy`,
  `Optimization.RiemannianGradient.bregmanLyapunovEnergy_def`,
  `Optimization.RiemannianGradient.bregmanLyapunovEnergy_apply`:
  the Lyapunov energy functional combining `halfDistSqOnNormalBall`, radial-velocity pairing,
  kinetic energy, and `C * p ^ 2 * t ^ p * (f(γ(t)) - f(pStar))`.
* `Optimization.RiemannianGradient.bregmanLyapunovEnergy_eq_add_sq`,
  `Optimization.RiemannianGradient.mul_sub_le_bregmanLyapunovEnergy`:
  exact completion-of-squares decomposition on a normal ball and coercivity lower bound for
  `1 ≤ lam`.
* `Optimization.RiemannianGradient.hasDerivAt_bregmanLyapunovEnergy`,
  `Optimization.RiemannianGradient.deriv_bregmanLyapunovEnergy_nonpos`,
  `Optimization.RiemannianGradient.bregmanLyapunovEnergy_antitoneOn`,
  `Optimization.RiemannianGradient.bregmanLyapunovEnergy_antitoneOn_Icc`,
  `Optimization.RiemannianGradient.bregmanLyapunovEnergy_antitoneOn_of_sectionalCurvature_ge`,
  `Optimization.RiemannianGradient.bregmanLyapunovEnergy_antitoneOn_of_sectionalCurvature_nonneg`:
  exact time-derivative identity and monotonicity of the Lyapunov energy under Hessian upper bounds
  (including direct curvature-comparison specializations) and radial geodesic convexity.
* `Optimization.RiemannianGradient.sub_le_bregmanLyapunovEnergy_mul_rpow_neg`,
  `Optimization.RiemannianGradient.isBigO_sub_rpow_neg_of_isRiemannianBregmanCurve`:
  pointwise and asymptotic `O(t ^ (-p))` objective convergence rate bounds.
* `Optimization.RiemannianGradient.euclideanSpace_powerLaw_bregmanCurve_witness`,
  `Optimization.RiemannianGradient.exists_lt_bregmanLyapunovEnergy_of_lt_one`:
  nontrivial exact power-law trajectory witness on `EuclideanSpace ℝ (Fin 2)` and sharpness witness
  refuting the coercivity lower bound whenever `lam < 1`.

## References

* A. Wibisono, A. C. Wilson, and M. I. Jordan (2016), "A variational perspective on accelerated
  methods in optimization", *Proc. Natl. Acad. Sci. USA* 113(47), E7351–E7358.
* F. Alimisis, A. Orvieto, G. Bécigneul, and A. Lucchi (2020), "A continuous-time perspective for
  modeling acceleration in Riemannian optimization", *Proc. 23rd Int. Conf. Artif. Intell. Stat.
  (AISTATS)*, PMLR 108, 1297–1307.
* V. Duruisseaux and M. Leok (2022), "A variational formulation of accelerated optimization on
  Riemannian manifolds", *SIAM J. Control Optim.* 60(4), 2369–2403, Theorem 3.2.
* Taeyoung Lee, Molei Tao, Melvin Leok, *Variational Symplectic Accelerated Optimization on Lie
  Groups*, arXiv:2103.14166 (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Optimization.RiemannianGradient

/-! ### 1. Riemannian Bregman Euler–Lagrange ODE -/

section CurveODE

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A curve `γ : ℝ → M` satisfies the **Riemannian Bregman Euler–Lagrange equation** of polynomial
order `p` with scaling `C` and curvature-damping parameter `lam` for objective `f : M → ℝ` on
`S : Set ℝ` if at every `t ∈ S`,
`∇_{γ'(t)} γ'(t) + ((lam * p + 1) / t) • γ'(t) + (C * p ^ 2 * t ^ (p - 2)) • grad f (γ(t)) = 0`. -/
def IsRiemannianBregmanCurve
    (p C lam : ℝ) (f : M → ℝ) (γ : ℝ → M) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    (leviCivitaConnection I M).acceleration γ t +
      ((lam * p + 1) / t) • curveVelocity I γ t +
      (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (γ t) = 0

variable (I) in
/-- Unfolding lemma for `IsRiemannianBregmanCurve`. -/
theorem isRiemannianBregmanCurve_def
    (p C lam : ℝ) (f : M → ℝ) (γ : ℝ → M) (S : Set ℝ) :
    IsRiemannianBregmanCurve I p C lam f γ S =
      ∀ t ∈ S,
        (leviCivitaConnection I M).acceleration γ t +
          ((lam * p + 1) / t) • curveVelocity I γ t +
          (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (γ t) = 0 := by
  rfl

@[simp]
theorem isRiemannianBregmanCurve_iff
    {p C lam : ℝ} {f : M → ℝ} {γ : ℝ → M} {S : Set ℝ} :
    IsRiemannianBregmanCurve I p C lam f γ S ↔
      ∀ t ∈ S,
        (leviCivitaConnection I M).acceleration γ t +
          ((lam * p + 1) / t) • curveVelocity I γ t +
          (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (γ t) = 0 := by
  rfl

/-- Monotonicity of `IsRiemannianBregmanCurve` under shrinking the parameter set. -/
theorem IsRiemannianBregmanCurve.mono
    {p C lam : ℝ} {f : M → ℝ} {γ : ℝ → M} {S S' : Set ℝ}
    (h : IsRiemannianBregmanCurve I p C lam f γ S) (hsub : S' ⊆ S) :
    IsRiemannianBregmanCurve I p C lam f γ S' :=
  fun t ht ↦ h t (hsub ht)

end CurveODE

/-! ### 2. Lyapunov energy functional and completion-of-squares coercivity -/

section LyapunovEnergy

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Riemannian Bregman Lyapunov energy** along `γ : ℝ → M` relative to reference point `pStar`
and normal-ball radius `r`, using the smooth half-squared distance potential
`Manifold.halfDistSqOnNormalBall I M pStar r`. -/
def bregmanLyapunovEnergy
    (p C lam : ℝ) (f : M → ℝ) (pStar : M) (r : ℝ) (γ : ℝ → M) (t : ℝ) : ℝ :=
  lam * p ^ 2 * Manifold.halfDistSqOnNormalBall I M pStar r (γ t) +
    p * t * inner ℝ (mgradient I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t))
      (curveVelocity I γ t) +
    t ^ 2 / 2 * ‖curveVelocity I γ t‖ ^ 2 +
    C * p ^ 2 * t ^ p * (f (γ t) - f pStar)

variable (I) in
/-- Function-level unfolding identity for `bregmanLyapunovEnergy`. -/
theorem bregmanLyapunovEnergy_def
    (p C lam : ℝ) (f : M → ℝ) (pStar : M) (r : ℝ) (γ : ℝ → M) :
    bregmanLyapunovEnergy I p C lam f pStar r γ = fun t ↦
      lam * p ^ 2 * Manifold.halfDistSqOnNormalBall I M pStar r (γ t) +
        p * t * inner ℝ (mgradient I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t))
          (curveVelocity I γ t) +
        t ^ 2 / 2 * ‖curveVelocity I γ t‖ ^ 2 +
        C * p ^ 2 * t ^ p * (f (γ t) - f pStar) := by
  rfl

@[simp]
theorem bregmanLyapunovEnergy_apply
    (p C lam : ℝ) (f : M → ℝ) (pStar : M) (r : ℝ) (γ : ℝ → M) (t : ℝ) :
    bregmanLyapunovEnergy I p C lam f pStar r γ t =
      lam * p ^ 2 * Manifold.halfDistSqOnNormalBall I M pStar r (γ t) +
        p * t * inner ℝ (mgradient I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t))
          (curveVelocity I γ t) +
        t ^ 2 / 2 * ‖curveVelocity I γ t‖ ^ 2 +
        C * p ^ 2 * t ^ p * (f (γ t) - f pStar) := by
  rfl

variable [I.Boundaryless] [IsRiemannianManifold I M]

/-- **Completion-of-squares identity for `bregmanLyapunovEnergy` on a normal ball.** Whenever
`Metric.ball 0 r` is a normal domain at `pStar` and `γ t ∈ Metric.ball pStar r`, the kinetic and
distance terms combine into a squared tangent norm plus `(lam - 1) * p ^ 2 / 2 * dist ^ 2`. -/
theorem bregmanLyapunovEnergy_eq_add_sq {p C lam r t : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r)) (hq : γ t ∈ Metric.ball pStar r) :
    bregmanLyapunovEnergy I p C lam f pStar r γ t =
      ‖p • mgradient I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t) +
          t • curveVelocity I γ t‖ ^ 2 / 2 +
        (lam - 1) * p ^ 2 / 2 * dist pStar (γ t) ^ 2 +
        C * p ^ 2 * t ^ p * (f (γ t) - f pStar) := by
  set X := mgradient I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t)
  set v := curveVelocity I γ t
  have hpot := Manifold.halfDistSqOnNormalBall_eq_dist_sq_div_two hU hq
  have hnormX : ‖X‖ = dist pStar (γ t) := Manifold.norm_mgradient_halfDistSqOnNormalBall hU hq
  have hsq : ‖p • X + t • v‖ ^ 2 =
      p ^ 2 * dist pStar (γ t) ^ 2 + 2 * p * t * inner ℝ X v + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnormX,
      real_inner_smul_left, real_inner_smul_right]
    ring_nf
    rw [sq_abs, sq_abs]
    ring
  rw [bregmanLyapunovEnergy_apply, hpot]
  change lam * p ^ 2 * (dist pStar (γ t) ^ 2 / 2) + p * t * inner ℝ X v + t ^ 2 / 2 * ‖v‖ ^ 2 +
      C * p ^ 2 * t ^ p * (f (γ t) - f pStar) =
    ‖p • X + t • v‖ ^ 2 / 2 + (lam - 1) * p ^ 2 / 2 * dist pStar (γ t) ^ 2 +
      C * p ^ 2 * t ^ p * (f (γ t) - f pStar)
  rw [hsq]
  ring

/-- **Coercivity lower bound for `bregmanLyapunovEnergy`.** When `1 ≤ lam` and `γ t` lies in the
normal ball `Metric.ball pStar r`, the scaled optimality gap is bounded above by the Lyapunov
energy: `C * p ^ 2 * t ^ p * (f (γ t) - f pStar) ≤ bregmanLyapunovEnergy I p C lam f pStar r γ t`.
-/
theorem mul_sub_le_bregmanLyapunovEnergy {p C lam r t : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r)) (hq : γ t ∈ Metric.ball pStar r)
    (hlam : 1 ≤ lam) :
    C * p ^ 2 * t ^ p * (f (γ t) - f pStar) ≤
      bregmanLyapunovEnergy I p C lam f pStar r γ t := by
  rw [bregmanLyapunovEnergy_eq_add_sq hU hq]
  have h1 : 0 ≤ ‖p • mgradient I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t) +
      t • curveVelocity I γ t‖ ^ 2 / 2 := by positivity
  have h2 : 0 ≤ (lam - 1) * p ^ 2 / 2 * dist pStar (γ t) ^ 2 := by
    have hlam0 : 0 ≤ lam - 1 := sub_nonneg.mpr hlam
    positivity
  linarith

/-! ### 3. Time derivative, Lyapunov monotonicity, and polynomial convergence rate -/

/-- **Exact time derivative of `bregmanLyapunovEnergy` along a Bregman Euler–Lagrange curve.** At
any `t > 0` where `γ t ∈ Metric.ball pStar r`, `γ` is `C²` at `t`, `f` is differentiable at `γ t`,
and the Riemannian Bregman ODE holds at `t`, the derivative of `bregmanLyapunovEnergy` splits into
a Hessian comparison residual and a radial geodesic convexity residual. -/
theorem hasDerivAt_bregmanLyapunovEnergy {p C lam r t : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (ht : 0 < t) (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hq : γ t ∈ Metric.ball pStar r) (hf : MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hode : (leviCivitaConnection I M).acceleration γ t +
      ((lam * p + 1) / t) • curveVelocity I γ t +
      (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (γ t) = 0) :
    let h := Manifold.halfDistSqOnNormalBall I M pStar r
    HasDerivAt (bregmanLyapunovEnergy I p C lam f pStar r γ)
      (p * t * (hessian I h (γ t) (curveVelocity I γ t) (curveVelocity I γ t) -
          lam * ‖curveVelocity I γ t‖ ^ 2) +
        C * p ^ 3 * t ^ (p - 1) *
          (f (γ t) - f pStar - inner ℝ (mgradient I f (γ t)) (mgradient I h (γ t)))) t := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro h
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ.mdifferentiableAt two_ne_zero
  obtain ⟨u, hu_open, htu, hγ_u⟩ :=
    (contMDiffWithinAt_univ.mpr hγ).contMDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem, mem_univ, univ_inter] at hγ_u
  have hvel_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
    differentiableAt_sectionCoord_curveVelocity γ hγ_u hu_open htu
  have hh_inf : ContMDiffAt I 𝓘(ℝ) ∞ h (γ t) :=
    (Manifold.contMDiffOn_halfDistSqOnNormalBall hU).contMDiffAt (Metric.isOpen_ball.mem_nhds hq)
  have hh_mdiff : MDifferentiableAt I 𝓘(ℝ) h (γ t) := hh_inf.mdifferentiableAt (by simp)
  have hh_c2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) h (γ t) := hh_inf.of_le (by simp)
  have hgrad_h_mdiff : MDiffAt (T% (mgradient I h)) (γ t) :=
    (contMDiffAt_mgradient (n := 1) hh_c2).mdifferentiableAt one_ne_zero
  have hgrad_coord :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ mgradient I h (γ s)) (γ t)) t :=
    differentiableWithinAt_univ.mp (differentiableWithinAt_sectionCoord γ
      (fun s ↦ mgradient I h (γ s))
      (hgrad_h_mdiff.comp_mdifferentiableWithinAt t hγ_mdiff.mdifferentiableWithinAt)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  set X := mgradient I h (γ t)
  set v := curveVelocity I γ t
  set gf := mgradient I f (γ t)
  set acc := (leviCivitaConnection I M).acceleration γ t
  have hd_h : HasDerivAt (fun s ↦ h (γ s)) (inner ℝ X v) t := by
    simpa only [Function.comp_def, ← inner_mgradient] using
      hasDerivAt_comp_curve hh_mdiff (hasMFDerivAt_curveVelocity hγ_mdiff)
  have hd_f : HasDerivAt (fun s ↦ f (γ s) - f pStar) (inner ℝ gf v) t := by
    simpa only [Function.comp_def, ← inner_mgradient] using
      (hasDerivAt_comp_curve hf (hasMFDerivAt_curveVelocity hγ_mdiff)).sub_const (f pStar)
  have hd_inner : HasDerivAt (fun s ↦ inner ℝ (mgradient I h (γ s)) (curveVelocity I γ s))
      (hessian I h (γ t) v v + inner ℝ X acc) t := by
    have h1 := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      hγ_mdiff hgrad_coord hvel_coord
    rw [alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I h)
      (hasMFDerivAt_curveVelocity hγ_mdiff) hgrad_h_mdiff,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient, ← acceleration_def] at h1
    exact h1
  have hd_vel_sq : HasDerivAt (fun s ↦ ‖curveVelocity I γ s‖ ^ 2) (2 * inner ℝ acc v) t := by
    have hsq : (fun s ↦ ‖curveVelocity I γ s‖ ^ 2) =
        fun s ↦ inner ℝ (curveVelocity I γ s) (curveVelocity I γ s) :=
      funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
    rw [hsq]
    refine ((isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      hγ_mdiff hvel_coord hvel_coord).congr_deriv ?_
    rw [← acceleration_def, real_inner_comm v acc]
    ring
  have hd_t1 : HasDerivAt (fun s ↦ lam * p ^ 2 * h (γ s)) (lam * p ^ 2 * inner ℝ X v) t :=
    hd_h.const_mul (lam * p ^ 2)
  have hd_t2 : HasDerivAt
      (fun s ↦ p * s * inner ℝ (mgradient I h (γ s)) (curveVelocity I γ s))
      (p * inner ℝ X v + p * t * (hessian I h (γ t) v v + inner ℝ X acc)) t := by
    have hlin : HasDerivAt (fun s ↦ p * s) p t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul p
    exact hlin.mul hd_inner
  have hd_t3 : HasDerivAt (fun s ↦ s ^ 2 / 2 * ‖curveVelocity I γ s‖ ^ 2)
      (t * ‖v‖ ^ 2 + t ^ 2 / 2 * (2 * inner ℝ acc v)) t := by
    have hq2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    exact hq2.mul hd_vel_sq
  have hd_t4 : HasDerivAt (fun s ↦ C * p ^ 2 * s ^ p * (f (γ s) - f pStar))
      (C * p ^ 2 * (p * t ^ (p - 1)) * (f (γ t) - f pStar) +
        C * p ^ 2 * t ^ p * inner ℝ gf v) t := by
    have hrp : HasDerivAt (fun s : ℝ ↦ C * p ^ 2 * s ^ p) (C * p ^ 2 * (p * t ^ (p - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (C * p ^ 2)
    exact hrp.mul hd_f
  have hacc_eq : acc = -(((lam * p + 1) / t) • v + (C * p ^ 2 * t ^ (p - 2)) • gf) := by
    rw [add_assoc] at hode
    exact eq_neg_of_add_eq_zero_left hode
  have hX_acc : inner ℝ X acc =
      -((lam * p + 1) / t) * inner ℝ X v - C * p ^ 2 * t ^ (p - 2) * inner ℝ gf X := by
    rw [hacc_eq, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm X gf]
    ring
  have hv_acc : inner ℝ acc v =
      -((lam * p + 1) / t) * ‖v‖ ^ 2 - C * p ^ 2 * t ^ (p - 2) * inner ℝ gf v := by
    rw [hacc_eq, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have ht_p1 : t * t ^ (p - 2) = t ^ (p - 1) := by
    calc t * t ^ (p - 2)
        = t ^ (1 : ℝ) * t ^ (p - 2) := by rw [Real.rpow_one]
      _ = t ^ (1 + (p - 2)) := (Real.rpow_add ht 1 (p - 2)).symm
      _ = t ^ (p - 1) := congrArg (t ^ ·) (by ring)
  have ht_p2 : t ^ 2 * t ^ (p - 2) = t ^ p := by
    calc t ^ 2 * t ^ (p - 2)
        = t ^ (2 : ℝ) * t ^ (p - 2) := by rw [Real.rpow_two]
      _ = t ^ (2 + (p - 2)) := (Real.rpow_add ht 2 (p - 2)).symm
      _ = t ^ p := congrArg (t ^ ·) (by ring)
  have ht_div : (lam * p + 1) / t * t = lam * p + 1 := div_mul_cancel₀ _ ht.ne'
  rw [bregmanLyapunovEnergy_def]
  refine (((hd_t1.add hd_t2).add hd_t3).add hd_t4).congr_deriv ?_
  rw [hX_acc, hv_acc]
  linear_combination
    -p * inner ℝ X v * ht_div - t * ‖v‖ ^ 2 * ht_div -
      C * p ^ 3 * inner ℝ gf X * ht_p1 - C * p ^ 2 * inner ℝ gf v * ht_p2

/-- **Nonpositivity of the derivative of `bregmanLyapunovEnergy`.** Under the Hessian upper bound
`hessian I h (γ t) v v ≤ lam * ‖v‖ ^ 2` and radial geodesic convexity at `pStar`, the time
derivative of `bregmanLyapunovEnergy` is nonpositive at `t > 0`. -/
theorem deriv_bregmanLyapunovEnergy_nonpos {p C lam r t : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (ht : 0 < t)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r)) (hq : γ t ∈ Metric.ball pStar r)
    (hHess : ∀ v : TangentSpace I (γ t),
      hessian I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t) v v ≤ lam * ‖v‖ ^ 2)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) (γ t))))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hode : (leviCivitaConnection I M).acceleration γ t +
      ((lam * p + 1) / t) • curveVelocity I γ t +
      (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (γ t) = 0) :
    deriv (bregmanLyapunovEnergy I p C lam f pStar r γ) t ≤ 0 := by
  have hd := hasDerivAt_bregmanLyapunovEnergy ht hU hq hf hγ hode
  rw [hd.deriv]
  have h1 : hessian I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t) - lam * ‖curveVelocity I γ t‖ ^ 2 ≤ 0 :=
    sub_nonpos.mpr (hHess (curveVelocity I γ t))
  have h2 : f (γ t) - f pStar - inner ℝ (mgradient I f (γ t))
      (mgradient I (Manifold.halfDistSqOnNormalBall I M pStar r) (γ t)) ≤ 0 :=
    sub_nonpos.mpr (Manifold.sub_le_inner_mgradient_halfDistSqOnNormalBall_of_convexOn
      hU hq hf hconv)
  have hpt : 0 ≤ p * t := mul_nonneg hp ht.le
  have hcp : 0 ≤ C * p ^ 3 * t ^ (p - 1) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hp 3)) (Real.rpow_nonneg ht.le (p - 1))
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hpt h1)
    (mul_nonpos_of_nonneg_of_nonpos hcp h2)

/-- Helper: monotonicity of `bregmanLyapunovEnergy` on any convex subset `S ⊆ Ioi 0`. -/
private theorem bregmanLyapunovEnergy_antitoneOn_of_convex {p C lam r : ℝ} {f : M → ℝ}
    {pStar : M} {γ : ℝ → M} {S : Set ℝ}
    (hS_conv : Convex ℝ S) (hS_pos : ∀ t ∈ S, 0 < t) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hball : ∀ t ∈ S, γ t ∈ Metric.ball pStar r)
    (hHess : ∀ q ∈ Metric.ball pStar r, ∀ v : TangentSpace I q,
      hessian I (Manifold.halfDistSqOnNormalBall I M pStar r) q v v ≤ lam * ‖v‖ ^ 2)
    (hf : ∀ q ∈ Metric.ball pStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball pStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) q)))
    (hγ : ∀ t ∈ S, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hode : IsRiemannianBregmanCurve I p C lam f γ S) :
    AntitoneOn (bregmanLyapunovEnergy I p C lam f pStar r γ) S := by
  have hd_all : ∀ t ∈ S, ∃ d : ℝ,
      HasDerivAt (bregmanLyapunovEnergy I p C lam f pStar r γ) d t ∧ d ≤ 0 := by
    intro t ht
    have hqt := hball t ht
    have hd := hasDerivAt_bregmanLyapunovEnergy (hS_pos t ht) hU hqt (hf (γ t) hqt) (hγ t ht)
      (hode t ht)
    refine ⟨_, hd, ?_⟩
    rw [← hd.deriv]
    exact deriv_bregmanLyapunovEnergy_nonpos hp hC (hS_pos t ht) hU hqt (hHess (γ t) hqt)
      (hf (γ t) hqt) (hconv (γ t) hqt) (hγ t ht) (hode t ht)
  refine antitoneOn_of_deriv_nonpos hS_conv ?_ ?_ ?_
  · intro t ht
    obtain ⟨_, hd, _⟩ := hd_all t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, hd, _⟩ := hd_all t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d, hd, hd0⟩ := hd_all t (interior_subset ht)
    exact hd.deriv.trans_le hd0

/-- **Lyapunov Monotonicity Theorem on `[t₀, ∞)`.** Along any `C²` solution `γ` of the Riemannian
Bregman Euler–Lagrange ODE remaining in the normal ball `Metric.ball pStar r` for `t ≥ t₀ > 0`,
under Hessian upper bound `lam` for `halfDistSqOnNormalBall` and radial geodesic convexity of `f`
at `pStar`, `bregmanLyapunovEnergy` is antitone on `Ici t₀`. -/
theorem bregmanLyapunovEnergy_antitoneOn {p C lam r t₀ : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hball : ∀ t ∈ Ici t₀, γ t ∈ Metric.ball pStar r)
    (hHess : ∀ q ∈ Metric.ball pStar r, ∀ v : TangentSpace I q,
      hessian I (Manifold.halfDistSqOnNormalBall I M pStar r) q v v ≤ lam * ‖v‖ ^ 2)
    (hf : ∀ q ∈ Metric.ball pStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball pStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) q)))
    (hγ : ∀ t ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hode : IsRiemannianBregmanCurve I p C lam f γ (Ici t₀)) :
    AntitoneOn (bregmanLyapunovEnergy I p C lam f pStar r γ) (Ici t₀) :=
  bregmanLyapunovEnergy_antitoneOn_of_convex (convex_Ici t₀) (fun _ ht ↦ ht₀.trans_le ht)
    hp hC hU hball hHess hf hconv hγ hode

/-- **Lyapunov Monotonicity Theorem on `[t₀, T]`.** Finite-horizon counterpart of
`bregmanLyapunovEnergy_antitoneOn` on a compact interval `Icc t₀ T` (`0 < t₀`). -/
theorem bregmanLyapunovEnergy_antitoneOn_Icc {p C lam r t₀ T : ℝ} {f : M → ℝ} {pStar : M}
    {γ : ℝ → M} (hp : 0 ≤ p) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hball : ∀ t ∈ Icc t₀ T, γ t ∈ Metric.ball pStar r)
    (hHess : ∀ q ∈ Metric.ball pStar r, ∀ v : TangentSpace I q,
      hessian I (Manifold.halfDistSqOnNormalBall I M pStar r) q v v ≤ lam * ‖v‖ ^ 2)
    (hf : ∀ q ∈ Metric.ball pStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball pStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) q)))
    (hγ : ∀ t ∈ Icc t₀ T, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hode : IsRiemannianBregmanCurve I p C lam f γ (Icc t₀ T)) :
    AntitoneOn (bregmanLyapunovEnergy I p C lam f pStar r γ) (Icc t₀ T) :=
  bregmanLyapunovEnergy_antitoneOn_of_convex (convex_Icc t₀ T) (fun _ ht ↦ ht₀.trans_le ht.1)
    hp hC hU hball hHess hf hconv hγ hode

/-- **Curvature-comparison specialization of Lyapunov monotonicity (`K ≥ κ`).** Combines
`bregmanLyapunovEnergy_antitoneOn` directly with
`Manifold.hessian_halfDistSqOnNormalBall_le_of_le` under a lower radial sectional curvature bound
`κ ≤ K` and `dist pStar x * curvatureCotangent κ (dist pStar x) ≤ lam` (`1 ≤ lam`). -/
theorem bregmanLyapunovEnergy_antitoneOn_of_sectionalCurvature_ge
    {p C lam κ r t₀ : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hlam : 1 ≤ lam) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hdom : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hK : ∀ u : TangentSpace I pStar, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M pStar (t • u)),
        LinearIndependent ℝ
          ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M pStar (τ • u)) t] →
        κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M pStar (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M pStar (τ • u)) t))
    (hcot : ∀ x ∈ Metric.ball pStar r, x ≠ pStar →
      dist pStar x * curvatureCotangent κ (dist pStar x) ≤ lam)
    (hball : ∀ t ∈ Ici t₀, γ t ∈ Metric.ball pStar r)
    (hf : ∀ q ∈ Metric.ball pStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball pStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) q)))
    (hγ : ∀ t ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hode : IsRiemannianBregmanCurve I p C lam f γ (Ici t₀)) :
    AntitoneOn (bregmanLyapunovEnergy I p C lam f pStar r γ) (Ici t₀) :=
  bregmanLyapunovEnergy_antitoneOn hp hC ht₀ hU hball
    (fun _ hq v ↦ Manifold.hessian_halfDistSqOnNormalBall_le_of_le hU hdom hK hlam hcot hq v)
    hf hconv hγ hode

/-- **Nonnegative-curvature specialization of Lyapunov monotonicity (`K ≥ κ ≥ 0`, `lam = 1`).**
Combines `bregmanLyapunovEnergy_antitoneOn` with
`Manifold.hessian_halfDistSqOnNormalBall_le_of_nonneg`. -/
theorem bregmanLyapunovEnergy_antitoneOn_of_sectionalCurvature_nonneg
    {p C κ r t₀ : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hdom : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hK : ∀ u : TangentSpace I pStar, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M pStar (t • u)),
        LinearIndependent ℝ
          ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M pStar (τ • u)) t] →
        κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M pStar (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M pStar (τ • u)) t))
    (hball : ∀ t ∈ Ici t₀, γ t ∈ Metric.ball pStar r)
    (hf : ∀ q ∈ Metric.ball pStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball pStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) q)))
    (hγ : ∀ t ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hode : IsRiemannianBregmanCurve I p C 1 f γ (Ici t₀)) :
    AntitoneOn (bregmanLyapunovEnergy I p C 1 f pStar r γ) (Ici t₀) :=
  bregmanLyapunovEnergy_antitoneOn hp hC ht₀ hU hball
    (fun _ hq v ↦ by
      simpa only [one_mul] using
        Manifold.hessian_halfDistSqOnNormalBall_le_of_nonneg hU hκ hdom hK hq v)
    hf hconv hγ hode

/-- **Pointwise `O(t ^ (-p))` Convergence Rate Bound.** Along a Riemannian Bregman Euler–Lagrange
trajectory satisfying the hypotheses of `bregmanLyapunovEnergy_antitoneOn` with `0 < p`, `0 < C`,
and `1 ≤ lam`, for every `t ≥ t₀` one has
`f (γ t) - f pStar ≤ (bregmanLyapunovEnergy I p C lam f pStar r γ t₀ / (C * p ^ 2)) * t ^ (-p)`. -/
theorem sub_le_bregmanLyapunovEnergy_mul_rpow_neg
    {p C lam r t₀ t : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hp : 0 < p) (hC : 0 < C) (hlam : 1 ≤ lam) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hball : ∀ s ∈ Ici t₀, γ s ∈ Metric.ball pStar r)
    (hHess : ∀ q ∈ Metric.ball pStar r, ∀ v : TangentSpace I q,
      hessian I (Manifold.halfDistSqOnNormalBall I M pStar r) q v v ≤ lam * ‖v‖ ^ 2)
    (hf : ∀ q ∈ Metric.ball pStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball pStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) q)))
    (hγ : ∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hode : IsRiemannianBregmanCurve I p C lam f γ (Ici t₀))
    (ht : t₀ ≤ t) :
    f (γ t) - f pStar ≤
      (bregmanLyapunovEnergy I p C lam f pStar r γ t₀ / (C * p ^ 2)) * t ^ (-p) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hanti := bregmanLyapunovEnergy_antitoneOn hp.le hC.le ht₀ hU hball hHess hf hconv hγ hode
  have hle : C * p ^ 2 * t ^ p * (f (γ t) - f pStar) ≤
      bregmanLyapunovEnergy I p C lam f pStar r γ t₀ :=
    (mul_sub_le_bregmanLyapunovEnergy hU (hball t ht) hlam).trans
      (hanti le_rfl ht ht)
  have hcp_pos : 0 < C * p ^ 2 := mul_pos hC (sq_pos_of_pos hp)
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
  have hdenom_pos : 0 < C * p ^ 2 * t ^ p := mul_pos hcp_pos htp_pos
  have hdiv : f (γ t) - f pStar ≤
      bregmanLyapunovEnergy I p C lam f pStar r γ t₀ / (C * p ^ 2 * t ^ p) :=
    (le_div_iff₀' hdenom_pos).mpr hle
  refine hdiv.trans_eq ?_
  rw [Real.rpow_neg ht_pos.le, div_mul_eq_div_div, div_eq_mul_inv]

/-- **Asymptotic `O(t ^ (-p))` Convergence Rate Theorem.** If in addition `pStar` minimizes `f` on
`Metric.ball pStar r`, then `(fun t ↦ f (γ t) - f pStar) =O[atTop] (fun t ↦ t ^ (-p))`. -/
theorem isBigO_sub_rpow_neg_of_isRiemannianBregmanCurve
    {p C lam r t₀ : ℝ} {f : M → ℝ} {pStar : M} {γ : ℝ → M}
    (hp : 0 < p) (hC : 0 < C) (hlam : 1 ≤ lam) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I M pStar (Metric.ball 0 r))
    (hball : ∀ s ∈ Ici t₀, γ s ∈ Metric.ball pStar r)
    (hHess : ∀ q ∈ Metric.ball pStar r, ∀ v : TangentSpace I q,
      hessian I (Manifold.halfDistSqOnNormalBall I M pStar r) q v v ≤ lam * ‖v‖ ^ 2)
    (hf : ∀ q ∈ Metric.ball pStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball pStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I M pStar (τ • riemannianLog I M pStar (Metric.ball 0 r) q)))
    (hmin : ∀ q ∈ Metric.ball pStar r, f pStar ≤ f q)
    (hγ : ∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hode : IsRiemannianBregmanCurve I p C lam f γ (Ici t₀)) :
    (fun t : ℝ ↦ f (γ t) - f pStar) =O[atTop] (fun t : ℝ ↦ t ^ (-p)) := by
  refine IsBigO.of_bound
    (bregmanLyapunovEnergy I p C lam f pStar r γ t₀ / (C * p ^ 2)) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hsub_nn : 0 ≤ f (γ t) - f pStar := sub_nonneg.mpr (hmin (γ t) (hball t ht))
  have hrp_nn : 0 ≤ t ^ (-p) := Real.rpow_nonneg ht_pos.le (-p)
  rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg hrp_nn]
  exact sub_le_bregmanLyapunovEnergy_mul_rpow_neg hp hC hlam ht₀ hU hball hHess hf hconv hγ hode ht

end LyapunovEnergy

/-! ### 4. Concrete `[Nontrivial]` witnesses and sharpness of `1 ≤ lam` -/

section Witnesses

/-- **Nontrivial curved-in-time power-law trajectory witness on `EuclideanSpace ℝ (Fin 2)`.**
For any `p > 0`, the non-constant trajectory `γ(t) = t ^ (-p) • e₀` on `EuclideanSpace ℝ (Fin 2)`
(`γ 1 ≠ γ 2`) stays in the normal ball `Metric.ball 0 2` for `t ≥ 1`, satisfies all smoothness,
normal-ball, Hessian upper comparison (`lam = 1`), geodesic convexity, and Bregman Euler–Lagrange
ODE hypotheses jointly for `f = 0`, and has identically zero Lyapunov energy on `Ici 1`. -/
theorem euclideanSpace_powerLaw_bregmanCurve_witness {p : ℝ} (hp : 0 < p) :
    let F := EuclideanSpace ℝ (Fin 2)
    let e₀ : F := EuclideanSpace.single 0 1
    let γ : ℝ → F := fun t ↦ t ^ (-p) • e₀
    let f : F → ℝ := fun _ ↦ 0
    γ 1 ≠ γ 2 ∧
      IsNormalDomain 𝓘(ℝ, F) F 0 (Metric.ball 0 2) ∧
      (∀ t ∈ Ici (1 : ℝ), γ t ∈ Metric.ball (0 : F) 2) ∧
      (∀ t ∈ Ici (1 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 γ t) ∧
      IsRiemannianBregmanCurve 𝓘(ℝ, F) p 1 1 f γ (Ici 1) ∧
      AntitoneOn (bregmanLyapunovEnergy 𝓘(ℝ, F) p 1 1 f 0 2 γ) (Ici 1) := by
  intro F e₀ γ f
  have he0_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hne12 : γ 1 ≠ γ 2 := by
    intro h
    have h2lt : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
    have hnorm := congrArg norm h
    simp only [γ, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, Real.one_rpow, abs_one] at hnorm
    rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two (-p))] at hnorm
    linarith
  have hU : IsNormalDomain 𝓘(ℝ, F) F 0 (Metric.ball 0 2) :=
    isNormalDomain_ball_model_space 0 zero_lt_two
  have hball : ∀ t ∈ Ici (1 : ℝ), γ t ∈ Metric.ball (0 : F) 2 := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hrp_le : t ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr hp.le)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht_pos (-p)), he0_norm, mul_one]
    linarith
  have hγ_cd : ContDiffOn ℝ 2 γ (Ioi 0) :=
    (ContDiffOn.rpow_const_of_ne contDiffOn_id (fun _ ht ↦ ne_of_gt ht)).smul contDiffOn_const
  have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 γ (Ioi 0) :=
    contMDiffOn_iff_contDiffOn.mpr hγ_cd
  have hγ_at : ∀ t ∈ Ici (1 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 γ t :=
    fun t ht ↦ hγ_cmd.contMDiffAt (isOpen_Ioi.mem_nhds (zero_lt_one.trans_le ht))
  have hd1 : ∀ t > (0 : ℝ), HasDerivAt γ ((-p * t ^ (-p - 1)) • e₀) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).smul_const e₀
  have hderiv1_eq : EqOn (deriv γ) (fun t : ℝ ↦ (-p * t ^ (-p - 1)) • e₀) (Ioi 0) :=
    fun t ht ↦ (hd1 t ht).deriv
  have hd2 : ∀ t > (0 : ℝ),
      HasDerivAt (deriv γ) ((p * (p + 1) * t ^ (-p - 2)) • e₀) t := by
    intro t ht
    have hd_aux : HasDerivAt (fun s : ℝ ↦ (-p * s ^ (-p - 1)) • e₀)
        ((p * (p + 1) * t ^ (-p - 2)) • e₀) t := by
      refine (((Real.hasDerivAt_rpow_const (p := -p - 1) (Or.inl ht.ne')).const_mul (-p)).smul_const
        e₀).congr_deriv ?_
      congr 1
      have hexp : -p - 1 - 1 = -p - 2 := by ring
      rw [hexp]
      ring
    exact hd_aux.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hderiv1_eq)
  have hode : IsRiemannianBregmanCurve 𝓘(ℝ, F) p 1 1 f γ (Ici 1) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hnhds : Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht_pos
    apply (NormedSpace.fromTangentSpace (γ t)).injective
    rw [map_zero, map_add, map_add, map_smul, map_smul]
    have hacc : NormedSpace.fromTangentSpace (γ t)
        ((leviCivitaConnection 𝓘(ℝ, F) F).acceleration γ t) =
        (p * (p + 1) * t ^ (-p - 2)) • e₀ := by
      rw [← accelerationWithin_of_mem_nhds _ γ hnhds,
        accelerationWithin_eq_symmL _ γ isOpen_Ioi.uniqueDiffOn hγ_cmd ht_pos
          (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t))]
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp,
        christoffelMap_leviCivita_model_space, zero_apply, add_zero]
      have hd_w1 : EqOn (derivWithin γ (Ioi 0)) (deriv γ) (Ioi 0) :=
        fun s hs ↦ derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hs)
      have hd_w2 : derivWithin (derivWithin γ (Ioi 0)) (Ioi 0) t = deriv (deriv γ) t := by
        rw [Filter.EventuallyEq.derivWithin_eq
          (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds hnhds) hd_w1) (hd_w1 ht_pos),
          derivWithin_of_mem_nhds hnhds]
      rw [hd_w2, (hd2 t ht_pos).deriv, TangentBundle.symmL_model_space]
      rfl
    have hvel : NormedSpace.fromTangentSpace (γ t) (curveVelocity 𝓘(ℝ, F) γ t) =
        (-p * t ^ (-p - 1)) • e₀ := by
      rw [curveVelocity_eq_deriv]
      exact (hd1 t ht_pos).deriv
    have hgf : mgradient 𝓘(ℝ, F) f (γ t) = 0 := by
      change (mgradient 𝓘(ℝ, F) (fun _ : F ↦ (0 : ℝ))) (γ t) = 0
      rw [mgradient_const, Pi.zero_apply]
    rw [hacc, hvel, hgf, map_zero, smul_zero, add_zero, smul_smul, ← add_smul]
    have hpow : t⁻¹ * t ^ (-p - 1) = t ^ (-p - 2) := by
      calc t⁻¹ * t ^ (-p - 1)
          = t ^ (-1 : ℝ) * t ^ (-p - 1) := by rw [Real.rpow_neg_one]
        _ = t ^ (-1 + (-p - 1)) := (Real.rpow_add ht_pos (-1) (-p - 1)).symm
        _ = t ^ (-p - 2) := congrArg (t ^ ·) (by ring)
    have hcoeff : p * (p + 1) * t ^ (-p - 2) + (1 * p + 1) / t * (-p * t ^ (-p - 1)) = 0 := by
      rw [div_eq_mul_inv]
      linear_combination -(p * (p + 1)) * hpow
    rw [hcoeff, zero_smul]
  have hHess : ∀ q ∈ Metric.ball (0 : F) 2, ∀ v : TangentSpace 𝓘(ℝ, F) q,
      hessian 𝓘(ℝ, F) (Manifold.halfDistSqOnNormalBall 𝓘(ℝ, F) F 0 2) q v v ≤ 1 * ‖v‖ ^ 2 := by
    intro q hq v
    rw [one_mul, Manifold.hessian_halfDistSqOnNormalBall_euclideanSpace_eq hq v]
  have hf_mdiff : ∀ q ∈ Metric.ball (0 : F) 2, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ) f q :=
    fun _ _ ↦ mdifferentiableAt_const
  have hconv : ∀ q ∈ Metric.ball (0 : F) 2, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp 𝓘(ℝ, F) F 0 (τ • riemannianLog 𝓘(ℝ, F) F 0 (Metric.ball 0 2) q)) :=
    fun _ _ ↦ convexOn_const 0 (convex_Icc 0 1)
  exact ⟨hne12, hU, hball, hγ_at, hode,
    bregmanLyapunovEnergy_antitoneOn hp.le zero_le_one zero_lt_one hU hball hHess hf_mdiff
      hconv hγ_at hode⟩

/-- **Sharpness of `1 ≤ lam` for Lyapunov coercivity.** Whenever `lam < 1`, `0 < p`, `0 < t`, and
`0 < r`, on `EuclideanSpace ℝ (Fin 2)` with the strictly convex quadratic objective
`f(x) = ‖x‖ ^ 2 / 2` (minimized at `pStar = 0`) there exists a smooth curve `γ` with
`γ t ∈ Metric.ball 0 r` such that the lower bound
`C * p ^ 2 * t ^ p * (f (γ t) - f 0) ≤ bregmanLyapunovEnergy ... γ t` fails strictly. -/
theorem exists_lt_bregmanLyapunovEnergy_of_lt_one {p C lam r t : ℝ}
    (hp : 0 < p) (hlam : lam < 1) (hr : 0 < r) (ht : 0 < t) :
    let F := EuclideanSpace ℝ (Fin 2)
    let f : F → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    ∃ γ : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ ∧
      γ t ∈ Metric.ball (0 : F) r ∧
      bregmanLyapunovEnergy 𝓘(ℝ, F) p C lam f 0 r γ t <
        C * p ^ 2 * t ^ p * (f (γ t) - f 0) := by
  intro F f
  let e₀ : F := EuclideanSpace.single 0 1
  have he0_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  let x₀ : F := (r / 2) • e₀
  have hx0_norm : ‖x₀‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), he0_norm, mul_one]
  have hx0_ball : x₀ ∈ Metric.ball (0 : F) r := by
    rw [Metric.mem_ball, dist_zero_right, hx0_norm]; linarith
  have hU : IsNormalDomain 𝓘(ℝ, F) F 0 (Metric.ball 0 r) :=
    isNormalDomain_ball_model_space 0 hr
  set X : TangentSpace 𝓘(ℝ, F) x₀ :=
    mgradient 𝓘(ℝ, F) (Manifold.halfDistSqOnNormalBall 𝓘(ℝ, F) F 0 r) x₀
  let v₀ : F := -(p / t) • NormedSpace.fromTangentSpace x₀ X
  let γ : ℝ → F := fun s ↦ x₀ + (s - t) • v₀
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add ((contDiff_id.sub contDiff_const).smul
      contDiff_const))
  have hγt : γ t = x₀ := by simp [γ]
  have hvel_t : NormedSpace.fromTangentSpace (γ t) (curveVelocity 𝓘(ℝ, F) γ t) = v₀ := by
    have hd : HasDerivAt γ v₀ t := by
      simpa only [one_smul] using
        (((hasDerivAt_id' t).sub_const t).smul_const v₀).const_add x₀
    rw [curveVelocity_eq_deriv]
    exact hd.deriv
  refine ⟨γ, hγ_smooth, hγt.symm ▸ hx0_ball, ?_⟩
  rw [bregmanLyapunovEnergy_eq_add_sq hU (hγt.symm ▸ hx0_ball)]
  have hkill : ‖p • mgradient 𝓘(ℝ, F) (Manifold.halfDistSqOnNormalBall 𝓘(ℝ, F) F 0 r) (γ t) +
      t • curveVelocity 𝓘(ℝ, F) γ t‖ = 0 := by
    have h1 : NormedSpace.fromTangentSpace (γ t)
        (p • mgradient 𝓘(ℝ, F) (Manifold.halfDistSqOnNormalBall 𝓘(ℝ, F) F 0 r) (γ t) +
          t • curveVelocity 𝓘(ℝ, F) γ t) = 0 := by
      rw [map_add, map_smul, map_smul, hvel_t, hγt]
      dsimp only [v₀, X]
      have hsc : p + t * -(p / t) = 0 := by field_simp [ht.ne']; ring
      rw [smul_smul, ← add_smul, hsc, zero_smul]
    rw [norm_tangentSpace_vectorSpace, h1, norm_zero]
  rw [hkill, zero_pow two_ne_zero, zero_div, zero_add, hγt, dist_zero_left, hx0_norm]
  have hneg : (lam - 1) * p ^ 2 / 2 * (r / 2) ^ 2 < 0 := by
    have hlam_neg : lam - 1 < 0 := sub_lt_zero.mpr hlam
    have hpos : 0 < p ^ 2 / 2 * (r / 2) ^ 2 := by positivity
    linarith [mul_neg_of_neg_of_pos hlam_neg hpos]
  linarith

end Witnesses

end Optimization.RiemannianGradient
