/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.Viscosity.Semijet

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.SublinearInfinityComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient

/-!
# Cone Comparison for Infinity-Superharmonic Functions and the Viscosity Convexity Criterion

This module develops two canonical reusable geometric theorems in second-order viscosity PDE theory
on finite-dimensional real inner product spaces:

1. **Downward-cone comparison and interior gradient bound**: viscosity $\infty$-superharmonicity
   `TauCeti.PDE.IsInftySuperharmonicOn`, comparison with downward radial cones on balls
   `TauCeti.PDE.le_of_isInftySuperharmonicOn_ball_cone`, and the Crandall–Evans–Gariepy interior
   pointwise gradient estimate `TauCeti.PDE.norm_gradient_le_div_of_isInftySuperharmonicOn_ball`
   (together with its unit-ball form in $\eta = 1 - \|x_0\|^2$).
2. **Viscosity convexity criterion**: viscosity convexity `TauCeti.PDE.IsViscosityConvexOn`,
   the equivalence `ConvexOn ℝ Ω v ↔ IsViscosityConvexOn Ω v` for continuous functions on open
   convex sets in finite dimensions (`TauCeti.PDE.convexOn_of_isViscosityConvexOn`,
   `TauCeti.PDE.convexOn_iff_isViscosityConvexOn`), automatic local Lipschitz regularity
   `TauCeti.PDE.locallyLipschitzOn_of_isViscosityConvexOn`, and the Euclidean smallest-eigenvalue
   bridge `TauCeti.PDE.minEigenvalue_hessianMatrix_nonneg_iff` and
   `TauCeti.PDE.convexOn_of_viscosity_minEigenvalue_nonneg`.

## Main declarations

* `IsInftySuperharmonicOn`, `isInftySuperharmonicOn_def`, `isInftySuperharmonicOn_iff`,
  `IsInftySuperharmonicOn.mono`, `IsInftySuperharmonicOn.add_const`,
  `IsInftySuperharmonicOn.const_smul_of_pos`, `isInftySuperharmonicOn_const`,
  `IsInftySuperharmonicOn.const_smul`, `isInftySuperharmonicOn_of_contDiffOn`,
  `isInftySuperharmonicOn_neg_norm_sq`, `not_isInftySuperharmonicOn_norm_sq`.
* `le_of_isInftySuperharmonicOn_ball_cone`, `norm_gradient_le_div_of_isInftySuperharmonicOn_ball`,
  `norm_gradient_le_two_mul_div_eta_of_isInftySuperharmonicOn_unitBall`.
* `IsViscosityConvexOn`, `isViscosityConvexOn_def`, `isViscosityConvexOn_iff`,
  `IsViscosityConvexOn.mono`, `IsViscosityConvexOn.sub_affine`, `isViscosityConvexOn_of_convexOn`,
  `isViscosityConvexOn_norm_sq`, `not_isViscosityConvexOn_neg_norm_sq`.
* `convexOn_of_isViscosityConvexOn`, `convexOn_iff_isViscosityConvexOn`,
  `locallyLipschitzOn_of_isViscosityConvexOn`, `minEigenvalue_hessianMatrix_nonneg_iff`,
  `convexOn_of_viscosity_minEigenvalue_nonneg`.

## References

* Arunima Bhattacharya, Connor Mooney, Ravi Shankar, *Gradient estimates for the Lagrangian mean
  curvature equation with critical and supercritical phase*, arXiv:2205.13096 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Metric PaperLib.Analysis.PDE Set Topology
open scoped Gradient Matrix

namespace TauCeti.PDE

/-! ### Part 1: Viscosity $\infty$-Superharmonicity and Basic API -/

section InftySuperharmonicBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A scalar function `u : E → ℝ` is **viscosity $\infty$-superharmonic** on `Ω ⊆ E` if every
function `φ` that is $C^2$ at `x₀ ∈ Ω` and touches `u` from below at `x₀` on `Ω` satisfies
`infinityLaplacian φ x₀ ≤ 0`. -/
def IsInftySuperharmonicOn (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
    infinityLaplacian φ x₀ ≤ 0

/-- Definitional unfolding of `IsInftySuperharmonicOn`. -/
theorem isInftySuperharmonicOn_def (Ω : Set E) (u : E → ℝ) :
    IsInftySuperharmonicOn Ω u =
      (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
        infinityLaplacian φ x₀ ≤ 0) := by
  rw [IsInftySuperharmonicOn]

@[simp, grind =]
theorem isInftySuperharmonicOn_iff {Ω : Set E} {u : E → ℝ} :
    IsInftySuperharmonicOn Ω u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
        infinityLaplacian φ x₀ ≤ 0 := by
  rw [isInftySuperharmonicOn_def]

/-- Viscosity $\infty$-superharmonicity restricts from `Ω` to any open subset `U ⊆ Ω`. -/
theorem IsInftySuperharmonicOn.mono {Ω U : Set E} {u : E → ℝ}
    (hu : IsInftySuperharmonicOn Ω u) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsInftySuperharmonicOn U u := fun x₀ hx₀ φ hφ ht ↦ by
  rw [touchesFromBelowOn_iff, hU.nhdsWithin_eq hx₀] at ht
  exact hu x₀ (hsub hx₀) φ hφ
    (touchesFromBelowOn_iff.mpr ⟨hsub hx₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Adding a constant preserves viscosity $\infty$-superharmonicity on any set `Ω`. -/
theorem IsInftySuperharmonicOn.add_const {Ω : Set E} {u : E → ℝ}
    (hu : IsInftySuperharmonicOn Ω u) (c : ℝ) :
    IsInftySuperharmonicOn Ω (fun x ↦ u x + c) := fun x₀ hx₀ φ hφ ht ↦ by
  rw [touchesFromBelowOn_iff] at ht
  have ht' : TouchesFromBelowOn Ω u (fun y ↦ φ y + (-c)) x₀ :=
    touchesFromBelowOn_iff.mpr ⟨hx₀, by linarith [ht.2.1], ht.2.2.mono fun y hy ↦ by linarith⟩
  simpa only [infinityLaplacian_add_const] using hu x₀ hx₀ _ (hφ.add contDiffAt_const) ht'

/-- Scaling by `0 < c` preserves viscosity $\infty$-superharmonicity on any set `Ω`. -/
theorem IsInftySuperharmonicOn.const_smul_of_pos {Ω : Set E} {u : E → ℝ}
    (hu : IsInftySuperharmonicOn Ω u) {c : ℝ} (hc : 0 < c) :
    IsInftySuperharmonicOn Ω (fun x ↦ c * u x) := fun x₀ hx₀ φ hφ ht ↦ by
  rw [touchesFromBelowOn_iff] at ht
  have ht' : TouchesFromBelowOn Ω u (c⁻¹ • φ) x₀ := touchesFromBelowOn_iff.mpr
    ⟨hx₀, by simp only [Pi.smul_apply, smul_eq_mul, ← ht.2.1]
             exact (inv_mul_cancel_left₀ hc.ne' (u x₀)).symm,
     ht.2.2.mono fun y hy ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; exact (inv_mul_le_iff₀ hc).mpr hy⟩
  have hres := hu x₀ hx₀ (c⁻¹ • φ) (hφ.const_smul c⁻¹) ht'
  rw [infinityLaplacian_const_smul] at hres
  exact nonpos_of_mul_nonpos_right hres (pow_pos (inv_pos.mpr hc) 3)

/-- Every constant function is viscosity $\infty$-superharmonic on an open set `Ω`. -/
theorem isInftySuperharmonicOn_const {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) :
    IsInftySuperharmonicOn Ω (fun _ ↦ c) := fun x₀ hx₀ φ hφ ht ↦ by
  rw [touchesFromBelowOn_iff, hΩ.nhdsWithin_eq hx₀] at ht
  have hmax : IsLocalMax φ x₀ := ht.2.2.mono fun y hy ↦ by linarith [ht.2.1]
  have hg0 : ∇ φ x₀ = 0 := by simp [gradient, hmax.fderiv_eq_zero]
  rw [infinityLaplacian_def, hg0, inner_zero_right]

/-- Scaling by `0 ≤ c` preserves viscosity $\infty$-superharmonicity on an open set `Ω`. -/
theorem IsInftySuperharmonicOn.const_smul {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsInftySuperharmonicOn Ω u) {c : ℝ} (hc : 0 ≤ c) :
    IsInftySuperharmonicOn Ω (fun x ↦ c * u x) := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa only [zero_mul] using isInftySuperharmonicOn_const hΩ 0
  · exact hu.const_smul_of_pos hpos

/-- Classical $C^2$ bridge: if `Ω` is open, `u` is $C^2$ on `Ω`, and `infinityLaplacian u x ≤ 0` for
every `x ∈ Ω`, then `u` is viscosity $\infty$-superharmonic on `Ω`. -/
theorem isInftySuperharmonicOn_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hvisc : ∀ x ∈ Ω, infinityLaplacian u x ≤ 0) :
    IsInftySuperharmonicOn Ω u := fun x₀ hx₀ φ hφ ht ↦ by
  have hu_at : ContDiffAt ℝ 2 u x₀ := hu.contDiffAt (hΩ.mem_nhds hx₀)
  obtain ⟨hgrad, hhess⟩ := eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hΩ hu_at
    (mem_lowerSemijet_of_touchesFromBelowOn hφ ht)
  rw [infinityLaplacian_def, hgrad]
  exact (hhess (∇ u x₀)).trans (infinityLaplacian_def u x₀ ▸ hvisc x₀ hx₀)

private lemma gradient_norm_sq (x : E) : ∇ (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  simpa only [sub_zero] using (TauCeti.hasGradientAt_norm_sq_sub (x₀ := (0 : E)) x).gradient

private lemma hessianOperator_norm_sq (x : E) :
    hessianOperator (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ (2 : ℝ) • y from funext gradient_norm_sq]
  exact ((hasFDerivAt_id x).const_smul (2 : ℝ)).fderiv

private lemma infinityLaplacian_norm_sq (x : E) :
    infinityLaplacian (fun y : E ↦ ‖y‖ ^ 2) x = 8 * ‖x‖ ^ 2 := by
  rw [infinityLaplacian_def, hessianOperator_norm_sq, gradient_norm_sq]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Positive witness: `x ↦ -‖x‖ ^ 2` is viscosity $\infty$-superharmonic on `Set.univ`. -/
theorem isInftySuperharmonicOn_neg_norm_sq :
    IsInftySuperharmonicOn (Set.univ : Set E) (fun x : E ↦ -‖x‖ ^ 2) := by
  refine isInftySuperharmonicOn_of_contDiffOn isOpen_univ
    (contDiff_norm_sq ℝ).neg.contDiffOn fun x _ ↦ ?_
  rw [show (fun y : E ↦ -‖y‖ ^ 2) = -(fun y : E ↦ ‖y‖ ^ 2) from rfl, infinityLaplacian_neg,
    infinityLaplacian_norm_sq]
  nlinarith [sq_nonneg ‖x‖]

/-- Negative witness: on any nontrivial real Hilbert space `E`, `x ↦ ‖x‖ ^ 2` is not viscosity
$\infty$-superharmonic on `Set.univ`. -/
theorem not_isInftySuperharmonicOn_norm_sq [Nontrivial E] :
    ¬ IsInftySuperharmonicOn (Set.univ : Set E) (fun x : E ↦ ‖x‖ ^ 2) := by
  intro h; obtain ⟨e, he⟩ := exists_ne (0 : E)
  have ht : TouchesFromBelowOn Set.univ (fun x : E ↦ ‖x‖ ^ 2) (fun x : E ↦ ‖x‖ ^ 2) e :=
    touchesFromBelowOn_iff.mpr ⟨mem_univ e, rfl, .of_forall fun _ ↦ le_rfl⟩
  have hle := h e (mem_univ e) (fun x : E ↦ ‖x‖ ^ 2) (contDiff_norm_sq ℝ).contDiffAt ht
  rw [infinityLaplacian_norm_sq] at hle; linarith [sq_pos_of_pos (norm_pos_iff.mpr he)]

end InftySuperharmonicBasic

/-! ### Part 2: Downward-Cone Comparison and Crandall–Evans–Gariepy Gradient Bound -/

section ConeComparisonAndGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Perturbed radial cone lower bound on `closedBall x₀ ρ ⊆ ball c r` for `a > u x₀ / ρ` and
`0 < ε < min (a / (2 * ρ)) ((a * ρ - u x₀) / ρ ^ 2)`. -/
private lemma cone_quadratic_perturbation_le {c x₀ : E} {r ρ a ε : ℝ} {u : E → ℝ}
    (hu_cont : ContinuousOn u (ball c r)) (hu_nonneg : ∀ y ∈ ball c r, 0 ≤ u y)
    (hu_sup : IsInftySuperharmonicOn (ball c r) u)
    (hx₀ : x₀ ∈ ball c r) (hρ_pos : 0 < ρ) (hρ_lt : ρ < r - ‖x₀ - c‖)
    (ha : u x₀ / ρ < a) (hε_pos : 0 < ε)
    (hε_slope : ε < a / (2 * ρ)) (hε_bdry : ε < (a * ρ - u x₀) / ρ ^ 2) :
    ∀ z ∈ closedBall x₀ ρ, u x₀ - a * ‖z - x₀‖ + ε * ‖z - x₀‖ ^ 2 ≤ u z := by
  have hK_sub : closedBall x₀ ρ ⊆ ball c r := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖z - x₀‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    linarith [norm_sub_le_norm_sub_add_norm_sub z x₀ c]
  have ha_pos : 0 < a := lt_of_le_of_lt (div_nonneg (hu_nonneg x₀ hx₀) hρ_pos.le) ha
  set ψ : E → ℝ := fun z ↦ u x₀ - a * ‖z - x₀‖ + ε * ‖z - x₀‖ ^ 2
  have hψ_cont : Continuous ψ := by fun_prop
  obtain ⟨y₀, hy₀_K, hy₀_min⟩ := (isCompact_closedBall x₀ ρ).exists_isMinOn
    ⟨x₀, mem_closedBall_self hρ_pos.le⟩ ((hu_cont.mono hK_sub).sub hψ_cont.continuousOn)
  intro z hz; by_contra hlt; push Not at hlt
  set m : ℝ := u y₀ - ψ y₀
  have hm_neg : m < 0 := lt_of_le_of_lt (hy₀_min hz) (sub_neg.mpr hlt)
  have hy₀_ne : y₀ ≠ x₀ := by
    rintro rfl
    simp only [m, ψ, sub_self, norm_zero, mul_zero, sq, sub_zero, add_zero, lt_self_iff_false]
      at hm_neg
  have hy₀_norm_le : ‖y₀ - x₀‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hy₀_K
  have hy₀_norm_lt : ‖y₀ - x₀‖ < ρ := lt_of_le_of_ne hy₀_norm_le fun heq ↦ by
    have hbdry : ε * ρ ^ 2 < a * ρ - u x₀ := (lt_div_iff₀ (sq_pos_of_pos hρ_pos)).mp hε_bdry
    have hψ_neg : ψ y₀ < 0 := by dsimp only [ψ]; rw [heq]; linarith
    dsimp only [m] at hm_neg; linarith [hu_nonneg y₀ (hK_sub hy₀_K)]
  have hy₀_ball_ρ : y₀ ∈ ball x₀ ρ := by rwa [mem_ball, dist_eq_norm]
  have hy₀_ball : y₀ ∈ ball c r := hK_sub hy₀_K
  set f : ℝ → ℝ := fun t ↦ u x₀ - a * t + ε * t ^ 2 + m
  have hf_d1 : ∀ t : ℝ, deriv f t = -a + 2 * ε * t := fun t ↦ by
    have hd : HasDerivAt f (0 - a * 1 + ε * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) + 0) t :=
      ((((hasDerivAt_const t (u x₀)).sub ((hasDerivAt_id t).const_mul a)).add
        ((hasDerivAt_pow 2 t).const_mul ε)).add (hasDerivAt_const t m))
    convert hd.deriv using 1; push_cast; ring
  have hf_d2 : iteratedDeriv 2 f ‖y₀ - x₀‖ = 2 * ε := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = fun t ↦ -a + 2 * ε * t from
      funext hf_d1]
    have hd : HasDerivAt (fun t : ℝ ↦ -a + 2 * ε * t) (0 + (2 * ε) * 1) ‖y₀ - x₀‖ :=
      (hasDerivAt_const ‖y₀ - x₀‖ (-a)).add ((hasDerivAt_id ‖y₀ - x₀‖).const_mul (2 * ε))
    convert hd.deriv using 1; ring
  set φ : E → ℝ := fun z ↦ f ‖z - x₀‖
  obtain ⟨hφ_cd, -, hφ_inf⟩ := radial_gradient_and_infinityLaplacian hy₀_ne
    ((by fun_prop : ContDiff ℝ ⊤ f).contDiffAt.of_le (by simp))
  have htouch : TouchesFromBelowOn (ball c r) u φ y₀ := touchesFromBelowOn_iff.mpr
    ⟨hy₀_ball, by dsimp only [φ, f, m, ψ]; ring, by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy₀_ball_ρ)] with w hw
      have hle : m ≤ u w - ψ w := hy₀_min (ball_subset_closedBall hw)
      dsimp only [φ, f, ψ] at hle ⊢; linarith⟩
  have hle_zero := isInftySuperharmonicOn_iff.mp hu_sup y₀ hy₀_ball φ hφ_cd htouch
  rw [hφ_inf, hf_d1, hf_d2] at hle_zero
  have h2 : 2 * ε * ρ < a := by linarith [(lt_div_iff₀ (mul_pos two_pos hρ_pos)).mp hε_slope]
  nlinarith [norm_nonneg (y₀ - x₀), sq_pos_of_ne_zero (by nlinarith [norm_nonneg (y₀ - x₀)] :
    -a + 2 * ε * ‖y₀ - x₀‖ ≠ 0)]

/-- **Comparison with downward cones on a ball**: if `u : E → ℝ` is continuous, nonnegative, and
viscosity $\infty$-superharmonic on `Metric.ball c r`, and `x₀ ∈ Metric.ball c r`, then on the
concentric sub-ball `Metric.ball x₀ (r - ‖x₀ - c‖)` `u` lies above the downward cone of height
`u x₀` and radius `r - ‖x₀ - c‖`. -/
theorem le_of_isInftySuperharmonicOn_ball_cone {c x₀ y : E} {r : ℝ} {u : E → ℝ}
    (hu_cont : ContinuousOn u (ball c r)) (hu_nonneg : ∀ z ∈ ball c r, 0 ≤ u z)
    (hu_sup : IsInftySuperharmonicOn (ball c r) u)
    (hx₀ : x₀ ∈ ball c r) (hy : y ∈ ball x₀ (r - ‖x₀ - c‖)) :
    u x₀ - u x₀ / (r - ‖x₀ - c‖) * ‖y - x₀‖ ≤ u y := by
  by_cases hyx : y = x₀
  · subst hyx; simp
  have hd_gt : ‖y - x₀‖ < r - ‖x₀ - c‖ := by simpa only [mem_ball, dist_eq_norm] using hy
  have hn_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hd_pos : 0 < r - ‖x₀ - c‖ := hn_pos.trans hd_gt
  have hstep_ρ : ∀ ρ : ℝ, ‖y - x₀‖ < ρ → ρ < r - ‖x₀ - c‖ →
      u x₀ - u x₀ / ρ * ‖y - x₀‖ ≤ u y := fun ρ hρ_gt hρ_lt ↦ by
    have hρ_pos : 0 < ρ := hn_pos.trans hρ_gt
    have hy_K : y ∈ closedBall x₀ ρ := by rw [mem_closedBall, dist_eq_norm]; exact hρ_gt.le
    have hstep_a : ∀ a : ℝ, u x₀ / ρ < a → u x₀ - a * ‖y - x₀‖ ≤ u y := fun a ha ↦ by
      have ha_pos : 0 < a := lt_of_le_of_lt (div_nonneg (hu_nonneg x₀ hx₀) hρ_pos.le) ha
      have hgap_pos : 0 < a * ρ - u x₀ := sub_pos.mpr ((div_lt_iff₀ hρ_pos).mp ha)
      set B : ℝ := min (a / (2 * ρ)) ((a * ρ - u x₀) / ρ ^ 2)
      have hB_pos : 0 < B := lt_min (by positivity) (by positivity)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set ε : ℝ := min (B / 2) (δ / ‖y - x₀‖ ^ 2)
      have hε_pos : 0 < ε := lt_min (half_pos hB_pos) (div_pos hδ (sq_pos_of_pos hn_pos))
      have hε_lt_B : ε < B := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hB_pos)
      have hle := cone_quadratic_perturbation_le hu_cont hu_nonneg hu_sup hx₀ hρ_pos hρ_lt ha
        hε_pos (hε_lt_B.trans_le (min_le_left _ _)) (hε_lt_B.trans_le (min_le_right _ _)) y hy_K
      linarith [mul_nonneg hε_pos.le (sq_nonneg ‖y - x₀‖)]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set a : ℝ := u x₀ / ρ + δ / ‖y - x₀‖
    have hle := hstep_a a (by dsimp only [a]; linarith [div_pos hδ hn_pos])
    have heq : a * ‖y - x₀‖ = u x₀ / ρ * ‖y - x₀‖ + δ := by
      dsimp only [a]; rw [add_mul, div_mul_cancel₀ δ hn_pos.ne']
    linarith
  by_contra hlt; push Not at hlt
  by_cases hu0 : u x₀ = 0
  · rw [hu0] at hlt; simp only [zero_div, zero_mul, sub_zero] at hlt
    linarith [hu_nonneg y (by
      rw [mem_ball, dist_eq_norm]; linarith [norm_sub_le_norm_sub_add_norm_sub y x₀ c])]
  have hu_pos : 0 < u x₀ := lt_of_le_of_ne (hu_nonneg x₀ hx₀) (Ne.symm hu0)
  set d : ℝ := r - ‖x₀ - c‖
  set gap : ℝ := u x₀ - u x₀ / d * ‖y - x₀‖ - u y
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  set η : ℝ := min ((d - ‖y - x₀‖) / 2) (min (d / 4) (gap * d ^ 2 / (4 * u x₀ * ‖y - x₀‖)))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  set ρ : ℝ := d - η
  have hρ_gt : ‖y - x₀‖ < ρ := by
    have h1 : η ≤ (d - ‖y - x₀‖) / 2 := min_le_left _ _; dsimp only [ρ]; linarith
  have hρ_lt : ρ < d := by dsimp only [ρ]; linarith
  have hρ_ge_half : d / 2 ≤ ρ := by
    have h1 : η ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _); dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := hn_pos.trans hρ_gt
  have hle_ρ := hstep_ρ ρ hρ_gt hρ_lt
  have hdiff : (u x₀ / ρ - u x₀ / d) * ‖y - x₀‖ < gap := by
    have hsub_eq : u x₀ / ρ - u x₀ / d = u x₀ * η / (ρ * d) := by
      have hdρ : d - ρ = η := by dsimp only [ρ]; ring
      rw [div_sub_div _ _ hρ_pos.ne' hd_pos.ne']; congr 1; linear_combination u x₀ * hdρ
    rw [hsub_eq, div_mul_eq_mul_div]
    have hden_ge : d ^ 2 / 2 ≤ ρ * d := by nlinarith
    have hnum_le : u x₀ * η * ‖y - x₀‖ ≤ gap * d ^ 2 / 4 := by
      have hη3 : η ≤ gap * d ^ 2 / (4 * u x₀ * ‖y - x₀‖) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη3 hu_pos.le) hn_pos.le
      have hrhs : u x₀ * (gap * d ^ 2 / (4 * u x₀ * ‖y - x₀‖)) * ‖y - x₀‖ = gap * d ^ 2 / 4 := by
        field_simp [hu_pos.ne', hn_pos.ne']
      linarith
    rw [div_lt_iff₀ (mul_pos hρ_pos hd_pos)]
    nlinarith [mul_pos hgap_pos (sq_pos_of_pos hd_pos)]
  dsimp only [gap] at hdiff; linarith

/-- **Crandall–Evans–Gariepy interior gradient bound**: if `u : E → ℝ` is continuous, nonnegative,
and viscosity $\infty$-superharmonic on `Metric.ball c r`, and `HasGradientAt u g x₀` at
`x₀ ∈ Metric.ball c r`, then `‖g‖ ≤ u x₀ / (r - ‖x₀ - c‖)`. -/
theorem norm_gradient_le_div_of_isInftySuperharmonicOn_ball {c x₀ g : E} {r : ℝ} {u : E → ℝ}
    (hu_cont : ContinuousOn u (ball c r)) (hu_nonneg : ∀ y ∈ ball c r, 0 ≤ u y)
    (hu_sup : IsInftySuperharmonicOn (ball c r) u)
    (hx₀ : x₀ ∈ ball c r) (hg : HasGradientAt u g x₀) :
    ‖g‖ ≤ u x₀ / (r - ‖x₀ - c‖) := by
  have hd_pos : 0 < r - ‖x₀ - c‖ := sub_pos.mpr (by simpa only [mem_ball, dist_eq_norm] using hx₀)
  by_cases hg0 : g = 0
  · rw [hg0, norm_zero]; exact div_nonneg (hu_nonneg x₀ hx₀) hd_pos.le
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  set e : E := -(‖g‖⁻¹ • g)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn_pos.le),
      inv_mul_cancel₀ hgn_pos.ne']
  have hge : ⟪g, e⟫_ℝ = -‖g‖ := by
    simp only [e, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ hgn_pos.ne']
  have hline : HasDerivAt (u ∘ fun t : ℝ ↦ x₀ + t • e) ⟪g, e⟫_ℝ 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x₀ + t • e) e 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x₀
    have hfd : HasFDerivAt u (toDual ℝ E g) (x₀ + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    have hc := hfd.comp_hasDerivAt 0 hγ
    rwa [toDual_apply_apply] at hc
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (u (x₀ + t • e) - u x₀)) (𝓝[>] 0) (𝓝 (-‖g‖)) := by
    simpa only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, hge] using
      hline.tendsto_slope_zero_right
  have hlower : ∀ᶠ t : ℝ in 𝓝[>] 0,
      -(u x₀ / (r - ‖x₀ - c‖)) ≤ t⁻¹ * (u (x₀ + t • e) - u x₀) := by
    filter_upwards [Ioo_mem_nhdsGT hd_pos] with t ⟨ht0, htd⟩
    have hy_mem : x₀ + t • e ∈ ball x₀ (r - ‖x₀ - c‖) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
        he_norm, mul_one]; exact htd
    have hcone := le_of_isInftySuperharmonicOn_ball_cone hu_cont hu_nonneg hu_sup hx₀ hy_mem
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, he_norm, mul_one] at hcone
    have hmul := mul_le_mul_of_nonneg_left (show -(u x₀ / (r - ‖x₀ - c‖) * t) ≤
      u (x₀ + t • e) - u x₀ by linarith) (inv_nonneg.mpr ht0.le)
    exact (le_of_eq (by field_simp [ht0.ne'])).trans hmul
  linarith [ge_of_tendsto hslope hlower]

/-- Unit-ball specialization of the Crandall–Evans–Gariepy gradient bound in terms of
$\eta = 1 - \|x_0\|^2$: on `Metric.ball (0 : E) 1`, `‖g‖ ≤ 2 * u x₀ / (1 - ‖x₀‖ ^ 2)`. -/
theorem norm_gradient_le_two_mul_div_eta_of_isInftySuperharmonicOn_unitBall {x₀ g : E} {u : E → ℝ}
    (hu_cont : ContinuousOn u (ball (0 : E) 1)) (hu_nonneg : ∀ y ∈ ball (0 : E) 1, 0 ≤ u y)
    (hu_sup : IsInftySuperharmonicOn (ball (0 : E) 1) u)
    (hx₀ : x₀ ∈ ball (0 : E) 1) (hg : HasGradientAt u g x₀) :
    ‖g‖ ≤ 2 * u x₀ / (1 - ‖x₀‖ ^ 2) := by
  have h1 := norm_gradient_le_div_of_isInftySuperharmonicOn_ball hu_cont hu_nonneg hu_sup hx₀ hg
  rw [sub_zero] at h1
  have hnorm_lt : ‖x₀‖ < 1 := mem_ball_zero_iff.mp hx₀
  have hd_pos : 0 < 1 - ‖x₀‖ := sub_pos.mpr hnorm_lt
  have heta_pos : 0 < 1 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
  have hfac : 1 - ‖x₀‖ ^ 2 ≤ 2 * (1 - ‖x₀‖) := by nlinarith [norm_nonneg x₀]
  exact h1.trans ((div_le_div_iff₀ hd_pos heta_pos).mpr (by nlinarith [hu_nonneg x₀ hx₀]))

end ConeComparisonAndGradient

/-! ### Part 3: Viscosity Convexity Criterion and Basic API -/

section ViscosityConvexBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A scalar function `v : E → ℝ` is **viscosity convex** on `Ω ⊆ E` if every function `φ` that is
$C^2$ at `x₀ ∈ Ω` and touches `v` from above at `x₀` on `Ω` has positive-semidefinite Hessian
operator `∀ w : E, 0 ≤ ⟪hessianOperator φ x₀ w, w⟫_ℝ`. -/
def IsViscosityConvexOn (Ω : Set E) (v : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
    ∀ w : E, 0 ≤ ⟪hessianOperator φ x₀ w, w⟫_ℝ

/-- Definitional unfolding of `IsViscosityConvexOn`. -/
theorem isViscosityConvexOn_def (Ω : Set E) (v : E → ℝ) :
    IsViscosityConvexOn Ω v =
      (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        ∀ w : E, 0 ≤ ⟪hessianOperator φ x₀ w, w⟫_ℝ) := by
  rw [IsViscosityConvexOn]

@[simp, grind =]
theorem isViscosityConvexOn_iff {Ω : Set E} {v : E → ℝ} :
    IsViscosityConvexOn Ω v ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        ∀ w : E, 0 ≤ ⟪hessianOperator φ x₀ w, w⟫_ℝ := by
  rw [isViscosityConvexOn_def]

/-- Viscosity convexity restricts from `Ω` to any open subset `U ⊆ Ω`. -/
theorem IsViscosityConvexOn.mono {Ω U : Set E} {v : E → ℝ}
    (hv : IsViscosityConvexOn Ω v) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsViscosityConvexOn U v := fun x₀ hx₀ φ hφ ht w ↦ by
  rw [touchesFromAboveOn_iff, hU.nhdsWithin_eq hx₀] at ht
  exact hv x₀ (hsub hx₀) φ hφ
    (touchesFromAboveOn_iff.mpr ⟨hsub hx₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩) w

private lemma hessianOperator_add_affine (φ : E → ℝ) (a : ℝ) (p x₀ : E)
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    hessianOperator (fun x ↦ φ x + (a + ⟪p, x⟫_ℝ)) x₀ = hessianOperator φ x₀ := by
  have hgrad : ∇ (fun x ↦ φ x + (a + ⟪p, x⟫_ℝ)) =ᶠ[𝓝 x₀] fun x ↦ ∇ φ x + p := by
    filter_upwards [(hφ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)]
      with x hx
    have htot : HasFDerivAt (fun y : E ↦ φ y + (a + ⟪p, y⟫_ℝ)) (toDual ℝ E (∇ φ x + p)) x := by
      refine (hx.hasGradientAt.hasFDerivAt.add
        ((hasFDerivAt_const a x).add (innerSL ℝ p).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ ?_)
      simp [toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr htot).gradient
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad.fderiv_eq, fderiv_add_const]

/-- Subtracting `x ↦ a + ⟪p, x⟫_ℝ` preserves viscosity convexity on any set `Ω`. -/
theorem IsViscosityConvexOn.sub_affine {Ω : Set E} {v : E → ℝ}
    (hv : IsViscosityConvexOn Ω v) (a : ℝ) (p : E) :
    IsViscosityConvexOn Ω (fun x ↦ v x - (a + ⟪p, x⟫_ℝ)) := fun x₀ hx₀ φ hφ ht w ↦ by
  rw [touchesFromAboveOn_iff] at ht
  set ψ : E → ℝ := fun x ↦ φ x + (a + ⟪p, x⟫_ℝ)
  have hψ_cd : ContDiffAt ℝ 2 ψ x₀ :=
    hφ.add (contDiffAt_const.add (innerSL ℝ p).contDiff.contDiffAt)
  have ht' : TouchesFromAboveOn Ω v ψ x₀ := touchesFromAboveOn_iff.mpr
    ⟨hx₀, by dsimp only [ψ]; linarith [ht.2.1],
     ht.2.2.mono fun y hy ↦ by dsimp only [ψ]; linarith⟩
  have hres := hv x₀ hx₀ ψ hψ_cd ht' w
  rwa [hessianOperator_add_affine φ a p x₀ hφ] at hres

/-- **Necessity of viscosity convexity**: every convex function on an open set `Ω ⊆ E` is viscosity
convex on `Ω`. -/
theorem isViscosityConvexOn_of_convexOn {Ω : Set E} {v : E → ℝ}
    (hv : ConvexOn ℝ Ω v) (hΩ : IsOpen Ω) :
    IsViscosityConvexOn Ω v := fun x₀ hx₀ φ hφ ht w ↦ by
  rw [touchesFromAboveOn_iff, hΩ.nhdsWithin_eq hx₀] at ht
  set f₁ : ℝ → ℝ := fun t ↦ φ (x₀ + t • w)
  set f₂ : ℝ → ℝ := fun t ↦ φ (x₀ - t • w)
  set g : ℝ → ℝ := fun t ↦ (f₁ t + f₂ t) - 2 * φ x₀
  have hγ_pos : ContDiffAt ℝ 2 (fun t : ℝ ↦ x₀ + t • w) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hγ_neg : ContDiffAt ℝ 2 (fun t : ℝ ↦ x₀ - t • w) 0 :=
    contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)
  have hf_pos : ContDiffAt ℝ 2 f₁ 0 :=
    (show ContDiffAt ℝ 2 φ (x₀ + (0 : ℝ) • w) by simpa using hφ).comp 0 hγ_pos
  have hf_neg : ContDiffAt ℝ 2 f₂ 0 :=
    (show ContDiffAt ℝ 2 φ (x₀ - (0 : ℝ) • w) by simpa using hφ).comp 0 hγ_neg
  have hg_cd : ContDiffAt ℝ 2 g 0 := (hf_pos.add hf_neg).sub contDiffAt_const
  have hg_min : IsLocalMin g 0 := by
    have ht_pos : Tendsto (fun t : ℝ ↦ x₀ + t • w) (𝓝 0) (𝓝 x₀) := by
      simpa using hγ_pos.continuousAt.tendsto
    have ht_neg : Tendsto (fun t : ℝ ↦ x₀ - t • w) (𝓝 0) (𝓝 x₀) := by
      simpa using hγ_neg.continuousAt.tendsto
    have hev_Ω : ∀ᶠ y in 𝓝 x₀, y ∈ Ω ∧ v y ≤ φ y :=
      (Filter.eventually_of_mem (hΩ.mem_nhds hx₀) fun _ hy ↦ hy).and ht.2.2
    filter_upwards [ht_pos.eventually hev_Ω, ht_neg.eventually hev_Ω] with
      t ⟨h1Ω, h1le⟩ ⟨h2Ω, h2le⟩
    have hg0 : g 0 = 0 := by simp [g, f₁, f₂]; ring
    rw [hg0]
    have hmid : (1 / 2 : ℝ) • (x₀ + t • w) + (1 / 2 : ℝ) • (x₀ - t • w) = x₀ := by module
    have hconv := hv.2 h1Ω h2Ω (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
    dsimp only [g, f₁, f₂]; linarith [ht.2.1]
  have hd2_nonneg : 0 ≤ deriv (deriv g) 0 :=
    TauCeti.deriv_deriv_nonneg_of_isLocalMin hg_cd.continuousAt hg_min
  have hd_pos : deriv (deriv f₁) 0 = ⟪hessianOperator φ x₀ w, w⟫_ℝ := by
    simpa only [f₁, iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_two_line_eq_inner_hessianOperator hφ w
  have hd_neg : deriv (deriv f₂) 0 = ⟪hessianOperator φ x₀ w, w⟫_ℝ := by
    have heq_neg : f₂ = fun t : ℝ ↦ φ (x₀ + t • (-w)) := by
      ext t; simp only [f₂, smul_neg, sub_eq_add_neg]
    rw [heq_neg]
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, map_neg, inner_neg_left, inner_neg_right,
      neg_neg] using iteratedDeriv_two_line_eq_inner_hessianOperator hφ (-w)
  have hd_sum : deriv (deriv g) 0 = deriv (deriv f₁) 0 + deriv (deriv f₂) 0 := by
    have h1 : deriv g =ᶠ[𝓝 (0 : ℝ)] deriv f₁ + deriv f₂ := by
      filter_upwards [
        (hf_pos.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num),
        (hf_neg.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)] with
        t h1d h2d
      have hd : HasDerivAt g (deriv f₁ t + deriv f₂ t - 0) t :=
        (h1d.hasDerivAt.add h2d.hasDerivAt).sub (hasDerivAt_const t (2 * φ x₀))
      simpa only [sub_zero, Pi.add_apply] using hd.deriv
    have hd1_pos := (hf_pos.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1_neg := (hf_neg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [Filter.EventuallyEq.deriv_eq h1, deriv_add hd1_pos hd1_neg]
  rw [hd_sum, hd_pos, hd_neg] at hd2_nonneg; linarith

/-- Positive witness: `x ↦ ‖x‖ ^ 2` is viscosity convex on `Set.univ`. -/
theorem isViscosityConvexOn_norm_sq :
    IsViscosityConvexOn (Set.univ : Set E) (fun x : E ↦ ‖x‖ ^ 2) := by
  refine isViscosityConvexOn_of_convexOn ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩ isOpen_univ
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb' : b = 1 - a := by linarith
  subst hb'; simp only [smul_eq_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]

/-- Negative witness: on any nontrivial real Hilbert space `E`, `x ↦ -‖x‖ ^ 2` is not viscosity
convex on `Set.univ`. -/
theorem not_isViscosityConvexOn_neg_norm_sq [Nontrivial E] :
    ¬ IsViscosityConvexOn (Set.univ : Set E) (fun x : E ↦ -‖x‖ ^ 2) := by
  intro h; obtain ⟨e, he⟩ := exists_ne (0 : E)
  have ht : TouchesFromAboveOn Set.univ (fun x : E ↦ -‖x‖ ^ 2) (fun x : E ↦ -‖x‖ ^ 2) 0 :=
    touchesFromAboveOn_iff.mpr ⟨mem_univ 0, rfl, .of_forall fun _ ↦ le_rfl⟩
  have hge := h 0 (mem_univ 0) (fun x : E ↦ -‖x‖ ^ 2) (contDiff_norm_sq ℝ).neg.contDiffAt ht e
  have hhess : hessianOperator (fun x : E ↦ -‖x‖ ^ 2) 0 =
      -(2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [show (fun x : E ↦ -‖x‖ ^ 2) = -(fun x : E ↦ ‖x‖ ^ 2) from rfl, ← TauCeti.fderiv_gradient,
      show ∇ (-(fun x : E ↦ ‖x‖ ^ 2)) = -∇ (fun x : E ↦ ‖x‖ ^ 2) from
        funext fun _ ↦ TauCeti.gradient_neg,
      fderiv_neg, TauCeti.fderiv_gradient, hessianOperator_norm_sq, neg_smul]
  rw [hhess] at hge
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hge
  linarith [sq_pos_of_pos (norm_pos_iff.mpr he)]

end ViscosityConvexBasic

/-! ### Part 4: Viscosity Convexity Sufficiency and Euclidean Smallest-Eigenvalue Bridge -/

section ViscosityConvexSufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Thin-cylinder contradiction step: on an open convex set `Ω ⊆ E`, if `v₁` is continuous and
viscosity convex on `Ω` with `v₁ p = v₁ q = 0` for `p, q ∈ Ω`, then `v₁` is nonpositive along
the segment `t ↦ p + t • (q - p)` for `t ∈ [0, 1]`. -/
private lemma nonpos_line_of_isViscosityConvexOn_zero_endpoints {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {v₁ : E → ℝ}
    (hv₁_cont : ContinuousOn v₁ Ω) (hv₁_visc : IsViscosityConvexOn Ω v₁)
    {p q : E} (hp : p ∈ Ω) (hq : q ∈ Ω) (hp0 : v₁ p = 0) (hq0 : v₁ q = 0)
    {θ₀ : ℝ} (hθ₀_0 : 0 ≤ θ₀) (hθ₀_1 : θ₀ ≤ 1) :
    v₁ (p + θ₀ • (q - p)) ≤ 0 := by
  by_cases hpq : q = p
  · subst hpq; simp [hp0]
  by_contra hpos; push Not at hpos
  set L : ℝ := ‖q - p‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  set e : E := L⁻¹ • (q - p)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hqp_eq : q - p = L • e := by simp [e, smul_smul, mul_inv_cancel₀ hL_pos.ne']
  set S : Set E := (fun s : ℝ ↦ p + s • e) '' Icc 0 L
  have hS_compact : IsCompact S :=
    isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hS_sub : S ⊆ Ω := by
    rintro _ ⟨s, ⟨hs0, hsL⟩, rfl⟩; change p + s • e ∈ Ω
    have hsub : (s / L) • (q - p) = s • e := by rw [hqp_eq, smul_smul, div_mul_cancel₀ _ hL_pos.ne']
    have hlin : (1 - s / L) • p + (s / L) • q = p + s • e := by
      calc (1 - s / L) • p + (s / L) • q = p + (s / L) • (q - p) := by module
        _ = p + s • e := by rw [hsub]
    rw [← hlin]
    exact hΩ_conv hp hq (sub_nonneg.mpr ((div_le_one hL_pos).mpr hsL))
      (div_nonneg hs0 hL_pos.le) (by ring)
  set z₀ : E := p + θ₀ • (q - p)
  have hz₀_S : z₀ ∈ S := ⟨θ₀ * L,
    ⟨mul_nonneg hθ₀_0 hL_pos.le, mul_le_of_le_one_left hL_pos.le hθ₀_1⟩,
    by dsimp only [z₀]; rw [hqp_eq, mul_smul]⟩
  obtain ⟨x_m, hx_m_S, hx_m_max⟩ := hS_compact.exists_isMaxOn ⟨z₀, hz₀_S⟩ (hv₁_cont.mono hS_sub)
  set m : ℝ := v₁ x_m
  have hm_pos : 0 < m := lt_of_lt_of_le hpos (hx_m_max hz₀_S)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hS_compact.exists_thickening_subset_open hΩ_open hS_sub
  obtain ⟨r_p, hr_p_pos, hr_p⟩ := Metric.continuousAt_iff.mp
    ((hv₁_cont p hp).continuousAt (hΩ_open.mem_nhds hp)) (m / 4) (by positivity)
  obtain ⟨r_q, hr_q_pos, hr_q⟩ := Metric.continuousAt_iff.mp
    ((hv₁_cont q hq).continuousAt (hΩ_open.mem_nhds hq)) (m / 4) (by positivity)
  set δ : ℝ := min (r₁ / 3) (min (r_p / 3) (r_q / 3))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2δ_r₁ : 2 * δ < r₁ := by have : δ ≤ r₁ / 3 := min_le_left _ _; linarith
  have h2δ_rp : 2 * δ < r_p := by
    have : δ ≤ r_p / 3 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h2δ_rq : 2 * δ < r_q := by
    have : δ ≤ r_q / 3 := (min_le_right _ _).trans (min_le_right _ _); linarith
  set sCoord : E → ℝ := fun x ↦ ⟪x - p, e⟫_ℝ
  set wPerp : E → E := fun x ↦ (x - p) - sCoord x • e
  have hs_cont : Continuous sCoord := (continuous_id.sub continuous_const).inner continuous_const
  have hw_cont : Continuous wPerp :=
    (continuous_id.sub continuous_const).sub (hs_cont.smul continuous_const)
  set K : Set E := {x | sCoord x ∈ Icc (-δ) (L + δ) ∧ ‖wPerp x‖ ≤ δ}
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage hs_cont).inter (isClosed_Iic.preimage hw_cont.norm)
  have hK_bdd : IsBounded K := by
    refine (isBounded_closedBall (x := p) (r := L + 2 * δ)).subset fun x hx ↦ ?_
    rw [mem_closedBall, dist_eq_norm]
    have hdecomp : x - p = sCoord x • e + wPerp x := by simp [wPerp]
    have habs : |sCoord x| ≤ L + δ := abs_le.mpr ⟨by linarith [hx.1.1, hL_pos], hx.1.2⟩
    calc ‖x - p‖ ≤ ‖sCoord x • e‖ + ‖wPerp x‖ := hdecomp ▸ norm_add_le _ _
      _ = |sCoord x| + ‖wPerp x‖ := by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      _ ≤ L + 2 * δ := by linarith [hx.2]
  have hK_compact : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
  have hK_sub_Ω : K ⊆ Ω := fun x hx ↦ by
    apply hr₁_sub; rw [Metric.mem_thickening_iff]
    set sBar : ℝ := min (max (sCoord x) 0) L
    refine ⟨p + sBar • e, ⟨sBar, ⟨le_min (le_max_right _ _) hL_pos.le, min_le_right _ _⟩, rfl⟩, ?_⟩
    have hdiff_s : |sCoord x - sBar| ≤ δ := by
      dsimp only [sBar]
      rcases le_total (sCoord x) 0 with hle0 | hge0
      · rw [max_eq_right hle0, min_eq_left hL_pos.le, sub_zero, abs_of_nonpos hle0]
        linarith [hx.1.1]
      · rw [max_eq_left hge0]
        rcases le_total (sCoord x) L with hleL | hgeL
        · rw [min_eq_left hleL, sub_self, abs_zero]; exact hδ_pos.le
        · rw [min_eq_right hgeL, abs_of_nonneg (sub_nonneg.mpr hgeL)]; linarith [hx.1.2]
    have hvec : x - (p + sBar • e) = (sCoord x - sBar) • e + wPerp x := by
      dsimp only [wPerp]; module
    rw [dist_eq_norm, hvec]
    calc ‖(sCoord x - sBar) • e + wPerp x‖
        ≤ ‖(sCoord x - sBar) • e‖ + ‖wPerp x‖ := norm_add_le _ _
      _ = |sCoord x - sBar| + ‖wPerp x‖ := by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      _ ≤ 2 * δ := by linarith [hx.2]
      _ < r₁ := h2δ_r₁
  have hs_line : ∀ s : ℝ, sCoord (p + s • e) = s := fun s ↦ by
    dsimp only [sCoord]; rw [add_sub_cancel_left, real_inner_smul_left, he_inner, mul_one]
  have hw_line : ∀ s : ℝ, wPerp (p + s • e) = 0 := fun s ↦ by
    dsimp only [wPerp]; rw [hs_line, add_sub_cancel_left, sub_self]
  have hS_sub_K : S ⊆ K := by
    rintro _ ⟨s, ⟨hs0, hsL⟩, rfl⟩
    exact ⟨by rw [hs_line]; exact ⟨by linarith, by linarith⟩,
      by rw [hw_line, norm_zero]; linarith⟩
  obtain ⟨M, hM_bound⟩ := hK_compact.exists_bound_of_continuousOn (hv₁_cont.mono hK_sub_Ω)
  have hM_ge : ∀ x ∈ K, v₁ x ≤ M := fun x hx ↦
    (le_abs_self (v₁ x)).trans (Real.norm_eq_abs (v₁ x) ▸ hM_bound x hx)
  set ε : ℝ := m / (8 * (L + δ) ^ 2)
  have hLd_pos : 0 < L + δ := by positivity
  have hε_pos : 0 < ε := by positivity
  set A : ℝ := (max M 0 + ε * (L + δ) ^ 2 + 1) / δ ^ 2
  have hA_pos : 0 < A := by positivity
  set g : E → ℝ := fun x ↦ v₁ x + ε * (sCoord x) ^ 2 - A * ‖wPerp x‖ ^ 2
  have hg_cont : ContinuousOn g K :=
    ((hv₁_cont.mono hK_sub_Ω).add (continuousOn_const.mul (hs_cont.pow 2).continuousOn)).sub
      (continuousOn_const.mul (hw_cont.norm.pow 2).continuousOn)
  obtain ⟨x₀, hx₀_K, hx₀_max⟩ := hK_compact.exists_isMaxOn ⟨x_m, hS_sub_K hx_m_S⟩ hg_cont
  have hg_x₀_ge : m ≤ g x₀ := by
    have hge : g x_m ≤ g x₀ := hx₀_max (hS_sub_K hx_m_S)
    obtain ⟨s_m, -, hsm_eq⟩ := hx_m_S
    have hw_m : wPerp x_m = 0 := hsm_eq ▸ hw_line s_m
    dsimp only [g, m] at hge ⊢; rw [hw_m, norm_zero] at hge; nlinarith [sq_nonneg (sCoord x_m)]
  have hs_sq_le : (sCoord x₀) ^ 2 ≤ (L + δ) ^ 2 := by
    have habs : |sCoord x₀| ≤ L + δ := abs_le.mpr ⟨by linarith [hx₀_K.1.1], hx₀_K.1.2⟩
    nlinarith [abs_nonneg (sCoord x₀), sq_abs (sCoord x₀)]
  have hεs_le : ε * (sCoord x₀) ^ 2 ≤ m / 8 := by
    calc ε * (sCoord x₀) ^ 2
        ≤ m / (8 * (L + δ) ^ 2) * (L + δ) ^ 2 := mul_le_mul_of_nonneg_left hs_sq_le hε_pos.le
      _ = m / 8 := by field_simp [hLd_pos.ne']
  have hw_lt : ‖wPerp x₀‖ < δ := lt_of_le_of_ne hx₀_K.2 fun heq ↦ by
    have hAd2 : A * δ ^ 2 = max M 0 + ε * (L + δ) ^ 2 + 1 :=
      div_mul_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'
    have hv_le : v₁ x₀ ≤ max M 0 := (hM_ge x₀ hx₀_K).trans (le_max_left M 0)
    have hε_le : ε * (sCoord x₀) ^ 2 ≤ ε * (L + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hs_sq_le hε_pos.le
    dsimp only [g] at hg_x₀_ge; rw [heq] at hg_x₀_ge; linarith
  have hs_gt_zero : 0 < sCoord x₀ := by
    by_contra hle0; push Not at hle0
    have hdist_p : dist x₀ p < r_p := by
      have hdecomp : x₀ - p = sCoord x₀ • e + wPerp x₀ := by simp [wPerp]
      rw [dist_eq_norm, hdecomp]
      calc ‖sCoord x₀ • e + wPerp x₀‖ ≤ ‖sCoord x₀ • e‖ + ‖wPerp x₀‖ := norm_add_le _ _
        _ = -sCoord x₀ + ‖wPerp x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hle0, he_norm, mul_one]
        _ ≤ 2 * δ := by linarith [hx₀_K.1.1, hx₀_K.2]
        _ < r_p := h2δ_rp
    have h1 := hr_p hdist_p; rw [Real.dist_eq, hp0, sub_zero] at h1
    dsimp only [g] at hg_x₀_ge
    nlinarith [(abs_lt.mp h1).2, mul_nonneg hA_pos.le (sq_nonneg ‖wPerp x₀‖)]
  have hs_lt_L : sCoord x₀ < L := by
    by_contra hgeL; push Not at hgeL
    have hdist_q : dist x₀ q < r_q := by
      have hx₀p : x₀ - p = sCoord x₀ • e + wPerp x₀ := by simp [wPerp]
      have hdecomp : x₀ - q = (sCoord x₀ - L) • e + wPerp x₀ := by
        calc x₀ - q = (x₀ - p) - (q - p) := by abel
          _ = (sCoord x₀ - L) • e + wPerp x₀ := by rw [hx₀p, hqp_eq]; module
      rw [dist_eq_norm, hdecomp]
      calc ‖(sCoord x₀ - L) • e + wPerp x₀‖ ≤ ‖(sCoord x₀ - L) • e‖ + ‖wPerp x₀‖ := norm_add_le _ _
        _ = (sCoord x₀ - L) + ‖wPerp x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hgeL), he_norm, mul_one]
        _ ≤ 2 * δ := by linarith [hx₀_K.1.2, hx₀_K.2]
        _ < r_q := h2δ_rq
    have h1 := hr_q hdist_q; rw [Real.dist_eq, hq0, sub_zero] at h1
    dsimp only [g] at hg_x₀_ge
    nlinarith [(abs_lt.mp h1).2, mul_nonneg hA_pos.le (sq_nonneg ‖wPerp x₀‖)]
  set U : Set E := {x | sCoord x ∈ Ioo (-δ) (L + δ) ∧ ‖wPerp x‖ < δ}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage hs_cont).inter (isOpen_Iio.preimage hw_cont.norm)
  have hx₀_U : x₀ ∈ U := ⟨⟨by linarith, by linarith⟩, hw_lt⟩
  have hU_sub_K : U ⊆ K := fun x hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.le⟩
  set φ : E → ℝ := fun x ↦ g x₀ - ε * (sCoord x) ^ 2 + A * ‖wPerp x‖ ^ 2
  have hs_cd : ContDiff ℝ ⊤ sCoord := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hw_cd : ContDiff ℝ ⊤ wPerp :=
    (contDiff_id.sub contDiff_const).sub (hs_cd.smul contDiff_const)
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    (contDiff_const.sub (contDiff_const.mul (hs_cd.pow 2))).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp hw_cd))
  have hφ_cd2 : ContDiffAt ℝ 2 φ x₀ := hφ_cd.contDiffAt.of_le (by simp)
  have htouch : TouchesFromAboveOn Ω v₁ φ x₀ := touchesFromAboveOn_iff.mpr
    ⟨hK_sub_Ω hx₀_K, by dsimp only [φ, g]; ring, by
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hx₀_U)] with x hxU
      have hle : g x ≤ g x₀ := hx₀_max (hU_sub_K hxU)
      dsimp only [φ, g] at hle ⊢; linarith⟩
  have hline_eq : ∀ t : ℝ,
      φ (x₀ + t • e) = g x₀ - ε * (sCoord x₀ + t) ^ 2 + A * ‖wPerp x₀‖ ^ 2 := fun t ↦ by
    have hs_t : sCoord (x₀ + t • e) = sCoord x₀ + t := by
      dsimp only [sCoord]
      rw [show x₀ + t • e - p = (x₀ - p) + t • e by abel, inner_add_left, real_inner_smul_left,
        he_inner, mul_one]
    have hw_t : wPerp (x₀ + t • e) = wPerp x₀ := by
      dsimp only [wPerp]; rw [hs_t, show x₀ + t • e - p = (x₀ - p) + t • e by abel]; module
    dsimp only [φ]; rw [hs_t, hw_t]
  have hd2_eq : ⟪hessianOperator φ x₀ e, e⟫_ℝ = -2 * ε := by
    rw [← iteratedDeriv_two_line_eq_inner_hessianOperator hφ_cd2 e,
      show (fun t : ℝ ↦ φ (x₀ + t • e)) =
        fun t : ℝ ↦ g x₀ - ε * (sCoord x₀ + t) ^ 2 + A * ‖wPerp x₀‖ ^ 2 from funext hline_eq]
    have hd1_fn : ∀ t : ℝ,
        deriv (fun r : ℝ ↦ g x₀ - ε * (sCoord x₀ + r) ^ 2 + A * ‖wPerp x₀‖ ^ 2) t =
          -2 * ε * (sCoord x₀ + t) := fun t ↦ by
      have hsh : HasDerivAt (fun r : ℝ ↦ sCoord x₀ + r) (0 + 1) t :=
        (hasDerivAt_const t (sCoord x₀)).add (hasDerivAt_id t)
      have hsq : HasDerivAt (fun r : ℝ ↦ (sCoord x₀ + r) ^ 2)
          (((2 : ℕ) : ℝ) * (sCoord x₀ + t) ^ (2 - 1) * (0 + 1)) t :=
        (hasDerivAt_pow 2 (sCoord x₀ + t)).comp t hsh
      have htot := ((hasDerivAt_const t (g x₀)).sub (hsq.const_mul ε)).add
        (hasDerivAt_const t (A * ‖wPerp x₀‖ ^ 2))
      convert htot.deriv using 1; push_cast; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1_fn]
    have hd2 : HasDerivAt (fun r : ℝ ↦ -2 * ε * (sCoord x₀ + r)) (-2 * ε * (0 + 1)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (sCoord x₀)).add (hasDerivAt_id 0)).const_mul (-2 * ε)
    convert hd2.deriv using 1; ring
  linarith [isViscosityConvexOn_iff.mp hv₁_visc x₀ (hK_sub_Ω hx₀_K) φ hφ_cd2 htouch e]

/-- **Viscosity convexity theorem (sufficiency)**: if `Ω ⊆ E` is open and convex in a
finite-dimensional real inner product space `E`, and `v : E → ℝ` is continuous and viscosity
convex on `Ω`, then `v` is convex on `Ω`. -/
theorem convexOn_of_isViscosityConvexOn {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {v : E → ℝ} (hv_cont : ContinuousOn v Ω) (hv_visc : IsViscosityConvexOn Ω v) :
    ConvexOn ℝ Ω v := by
  refine ⟨hΩ_conv, fun p hp q hq a b ha hb hab ↦ ?_⟩
  by_cases hpq : q = p
  · subst hpq; simp only [← add_smul, hab, one_smul, le_rfl]
  set L : ℝ := ‖q - p‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  set e : E := L⁻¹ • (q - p)
  have he_inner : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le),
      inv_mul_cancel₀ hL_pos.ne', one_pow]
  set slope : E := ((v q - v p) / L) • e
  set c₀ : ℝ := v p - ⟪slope, p⟫_ℝ
  set v₁ : E → ℝ := fun x ↦ v x - (c₀ + ⟪slope, x⟫_ℝ)
  have hv₁_eq : ∀ x : E, v₁ x = v x - (v p + (v q - v p) / L * ⟪x - p, e⟫_ℝ) := fun x ↦ by
    have hlin : c₀ + ⟪slope, x⟫_ℝ = v p + ⟪slope, x - p⟫_ℝ := by
      dsimp only [c₀]; rw [inner_sub_right]; ring
    have hslp : ⟪slope, x - p⟫_ℝ = (v q - v p) / L * ⟪x - p, e⟫_ℝ := by
      dsimp only [slope]; rw [real_inner_smul_left, real_inner_comm]
    dsimp only [v₁]; rw [hlin, hslp]
  have hv₁_cont : ContinuousOn v₁ Ω :=
    hv_cont.sub (continuousOn_const.add (innerSL ℝ slope).continuous.continuousOn)
  have hv₁_visc : IsViscosityConvexOn Ω v₁ := hv_visc.sub_affine c₀ slope
  have hqp_inner : ⟪q - p, e⟫_ℝ = L := by
    have : q - p = L • e := by simp [e, smul_smul, mul_inv_cancel₀ hL_pos.ne']
    rw [this, real_inner_smul_left, he_inner, mul_one]
  have hp0 : v₁ p = 0 := by rw [hv₁_eq]; simp
  have hq0 : v₁ q = 0 := by rw [hv₁_eq, hqp_inner, div_mul_cancel₀ _ hL_pos.ne']; ring
  have hle0 := nonpos_line_of_isViscosityConvexOn_zero_endpoints hΩ_open hΩ_conv hv₁_cont hv₁_visc
    hp hq hp0 hq0 hb (by linarith)
  have hcomb : a • p + b • q = p + b • (q - p) := by rw [show a = 1 - b by linarith]; module
  rw [← hcomb, hv₁_eq] at hle0
  have hinner_b : ⟪(a • p + b • q) - p, e⟫_ℝ = b * L := by
    rw [hcomb, add_sub_cancel_left, real_inner_smul_left, hqp_inner]
  rw [hinner_b] at hle0
  have haff_val : v p + (v q - v p) / L * (b * L) = a * v p + b * v q := by
    rw [show a = 1 - b by linarith]; field_simp [hL_pos.ne']; ring
  rw [haff_val] at hle0
  simpa only [smul_eq_mul] using sub_nonpos.mp hle0

/-- **Equivalence of convexity and viscosity convexity** for continuous functions on open convex
subsets of a finite-dimensional real inner product space. -/
theorem convexOn_iff_isViscosityConvexOn {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {v : E → ℝ} (hv_cont : ContinuousOn v Ω) :
    ConvexOn ℝ Ω v ↔ IsViscosityConvexOn Ω v :=
  ⟨fun h ↦ isViscosityConvexOn_of_convexOn h hΩ_open,
   convexOn_of_isViscosityConvexOn hΩ_open hΩ_conv hv_cont⟩

/-- Every continuous viscosity convex function on an open convex subset `Ω ⊆ E` is locally
Lipschitz on `Ω`. -/
theorem locallyLipschitzOn_of_isViscosityConvexOn {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {v : E → ℝ} (hv_cont : ContinuousOn v Ω)
    (hv_visc : IsViscosityConvexOn Ω v) :
    LocallyLipschitzOn Ω v :=
  (convexOn_of_isViscosityConvexOn hΩ_open hΩ_conv hv_cont hv_visc).locallyLipschitzOn hΩ_open

end ViscosityConvexSufficiency

section EuclideanMinEigenvalueBridge

/-- On `EuclideanSpace ℝ (Fin n)` with `0 < n`, for any function `φ` that is $C^2$ at `x₀`, the
coordinate Hessian matrix `coordHessianMatrix φ x₀` has
`0 ≤ Matrix.minEigenvalue (coordHessianMatrix φ x₀)`
if and only if `∀ w, 0 ≤ ⟪hessianOperator φ x₀ w, w⟫_ℝ`. -/
theorem minEigenvalue_hessianMatrix_nonneg_iff {n : ℕ} (hn : 0 < n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    0 ≤ Matrix.minEigenvalue (coordHessianMatrix φ x₀) ↔
      ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪hessianOperator φ x₀ w, w⟫_ℝ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsymm : (coordHessianMatrix φ x₀).IsSymm := isSymm_hessianMatrix hφ
  have hH : (coordHessianMatrix φ x₀).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  rw [Matrix.minEigenvalue_nonneg_iff_posSemidef hsymm, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [hH, true_and, star_trivial]
  have hentry : ∀ i j : Fin n,
      coordHessianMatrix φ x₀ i j =
        ⟪hessianOperator φ x₀ (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by
    intro i j
    have hfd : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [coordHessianMatrix_apply, partialDeriv_apply, partialDeriv_def,
      fderiv_clm_apply hfd (differentiableAt_const _)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, TauCeti.inner_hessianOperator_left]
    exact hφ.isSymmSndFDerivAt (by norm_num) _ _
  have hquad : ∀ w : EuclideanSpace ℝ (Fin n),
      (w : Fin n → ℝ) ⬝ᵥ (coordHessianMatrix φ x₀ *ᵥ (w : Fin n → ℝ)) =
        ⟪hessianOperator φ x₀ w, w⟫_ℝ := fun w ↦ by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hw_exp : w = ∑ i : Fin n, (w i) • EuclideanSpace.single i 1 := by
      simpa only [b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (b.sum_repr w).symm
    conv_rhs => rw [hw_exp]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, dotProduct, Matrix.mulVec, hentry]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm : ⟪hessianOperator φ x₀ (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ =
        ⟪hessianOperator φ x₀ (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
      linarith [hentry i j, hentry j i, hsymm.apply i j]
    rw [hcomm]; ring
  exact ⟨fun h w ↦ hquad w ▸ h (w : Fin n → ℝ),
    fun h v ↦ by
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      simpa [w] using (hquad w).symm ▸ h w⟩

/-- **Euclidean smallest-eigenvalue viscosity convexity criterion**: on an open convex subset
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`0 < n`), if `v` is continuous on `Ω` and every $C^2$ test
function `φ` touching `v` from above at `x₀ ∈ Ω` satisfies
`0 ≤ Matrix.minEigenvalue (coordHessianMatrix φ x₀)`, then `v` is convex on `Ω`. -/
theorem convexOn_of_viscosity_minEigenvalue_nonneg {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : ContinuousOn v Ω)
    (hvisc : ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        0 ≤ Matrix.minEigenvalue (coordHessianMatrix φ x₀)) :
    ConvexOn ℝ Ω v :=
  convexOn_of_isViscosityConvexOn hΩ_open hΩ_conv hv_cont
    (isViscosityConvexOn_iff.mpr fun x₀ hx₀ φ hφ ht ↦
      (minEigenvalue_hessianMatrix_nonneg_iff hn hφ).mp (hvisc x₀ hx₀ φ hφ ht))

end EuclideanMinEigenvalueBridge

end TauCeti.PDE
