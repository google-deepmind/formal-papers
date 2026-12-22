/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrderNecessity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Critical-Cone Second-Order Sufficiency and Inequality-Constrained Necessity

General critical-cone second-order optimality theory for smooth constrained nonlinear programs
$\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$ (`Optimization.NonlinearProgram`), extending
`SecondOrder` (which assumes strict complementarity) and `SecondOrderNecessity` (which handles
equality-only programs) to programs with both equality and inequality constraints without strict
complementarity:

1. **Critical cone (`kktCriticalCone`) and SOSC (`HasSOSC`)**: linearized feasible directions
   orthogonal to strictly positive-multiplier active inequality gradients, together with
   `activeKernel` and `linearizedFeasibleCone` inclusions, strict-complementarity collapse, Riesz
   gradient characterization, and the Euclidean Hessian matrix bridge (`hasSOSC_iff_matrix`).
2. **Standard SOSC sufficiency (no strict complementarity or LICQ)**: local quadratic growth,
   strict local optimality, and local optimality on `P.feasibleSet` from `HasSOSC` alone in finite
   dimensions.
3. **Inequality-constrained second-order necessity under LICQ**: $C^2$ feasible arcs tangent to
   `linearizedFeasibleCone` keeping zero-derivative active inequalities exact along the arc, and
   nonnegativity of `lagrangianSecondDeriv` on the full critical cone `P.kktCriticalCone x lam` at
   any $C^2$ local minimizer satisfying `P.HasLICQ x`.
4. **Concrete `EuclideanSpace ℝ (Fin 2)` separation witnesses**: non-strict-complementarity strict
   local minimum via `HasSOSC`, failure of `HasSSOSC` without strict complementarity (where
   `HasSSOSC` holds on `activeKernel` yet `HasSOSC` fails on `kktCriticalCone`), and inequality +
   equality second-order necessity under LICQ.

## Main definitions

* `Optimization.NonlinearProgram.kktCriticalCone`: the KKT critical cone at `(x, lam)`.
* `Optimization.NonlinearProgram.HasSOSC`: standard second-order sufficient condition on
  `P.kktCriticalCone x lam`.

## Main results

* `Optimization.NonlinearProgram.kktCriticalCone_def`,
  `Optimization.NonlinearProgram.mem_kktCriticalCone_iff`,
  `Optimization.NonlinearProgram.zero_mem_kktCriticalCone`,
  `Optimization.NonlinearProgram.smul_mem_kktCriticalCone`,
  `Optimization.NonlinearProgram.activeKernel_subset_kktCriticalCone`,
  `Optimization.NonlinearProgram.kktCriticalCone_subset_linearizedFeasibleCone`,
  `Optimization.NonlinearProgram.kktCriticalCone_eq_activeKernel_of_hasStrictComplementarity`,
  `Optimization.NonlinearProgram.mem_kktCriticalCone_iff_gradient`: structural, scaling,
  strict-complementarity, and gradient properties of `kktCriticalCone`.
* `Optimization.NonlinearProgram.hasSOSC_def`, `Optimization.NonlinearProgram.hasSOSC_iff`,
  `Optimization.NonlinearProgram.HasSOSC.pos`, `Optimization.NonlinearProgram.HasSOSC.hasSSOSC`,
  `Optimization.NonlinearProgram.hasSOSC_iff_hasSSOSC_of_hasStrictComplementarity`,
  `Optimization.NonlinearProgram.hasSOSC_iff_matrix`: SOSC characterizations and SSOSC links.
* `Optimization.NonlinearProgram.exists_quadratic_growth_of_sosc`,
  `Optimization.NonlinearProgram.isStrictLocalMinOn_of_sosc`,
  `Optimization.NonlinearProgram.isLocalMinOn_of_sosc`,
  `Optimization.NonlinearProgram.isStrictLocalMinOn_of_sosc_matrix`: quadratic growth and local
  optimality under standard SOSC without LICQ or strict complementarity.
* `Optimization.NonlinearProgram.exists_feasible_curve_kktCriticalCone_of_hasLICQ`,
  `NonlinearProgram.lagrangianSecondDeriv_nonneg_on_kktCriticalCone_of_isLocalMinOn_hasLICQ`
  (with `exists_isKKTPoint_secondOrder_on_kktCriticalCone_of_isLocalMinOn_hasLICQ`,
  `existsUnique_isKKTPoint_secondOrder_on_kktCriticalCone_of_isLocalMinOn_hasLICQ`,
  and `exists_isKKTPoint_secondOrder_on_kktCriticalCone_matrix_of_isLocalMinOn_hasLICQ`):
  inequality-constrained second-order KKT necessity on `kktCriticalCone` under LICQ.
* `Optimization.exists_sosc_not_strict_compl_isStrictLocalMinOn_fin2`,
  `Optimization.exists_ssosc_not_sosc_not_isLocalMinOn_fin2`,
  `Optimization.exists_ineq_localMin_licq_secondOrder_necessity_fin2`: `Fin 2` separation and
  necessity witnesses.

## References

* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems* (2000),
  Springer Series in Operations Research, Springer-Verlag, New York, Ch. 3,
  `doi:10.1007/978-1-4612-1394-9`.
* J. Nocedal and S. J. Wright, *Numerical Optimization* (2nd ed., 2006), Springer Series in
  Operations Research and Financial Engineering, Springer, Ch. 12 (Theorems 12.5 and 12.6).
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming: Theory and Algorithms*
  (3rd ed., 2006), Wiley-Interscience, Ch. 4.
* Christian Kanzow, Alexandra Schwarz, Felix Weiß, *The Sparse(st) Optimization Problem:
  Reformulations, Optimality, Stationarity, and Numerical Results*, arXiv:2210.09589 (2022)
  (source licensed under CC BY 4.0).

## Tags

nonlinear programming, critical cone, second-order sufficient condition, second-order necessity,
LICQ, quadratic growth
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization
namespace NonlinearProgram

/-! ### 1. Critical Cone and Standard Second-Order Sufficient Condition (SOSC) -/

section CriticalConeDefs
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **critical cone** at `(x, lam)`: directions in `P.linearizedFeasibleCone x` that are
also orthogonal to active inequality derivatives carrying strictly positive multipliers. -/
@[expose] def kktCriticalCone (P : NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    Set E :=
  {d | d ∈ P.linearizedFeasibleCone x ∧
    ∀ j ∈ P.activeSet x, 0 < lam j → fderiv ℝ (P.ineqCon j) x d = 0}

/-- Definitional unfolding of `NonlinearProgram.kktCriticalCone`. -/
theorem kktCriticalCone_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    P.kktCriticalCone x lam = {d | d ∈ P.linearizedFeasibleCone x ∧
      ∀ j ∈ P.activeSet x, 0 < lam j → fderiv ℝ (P.ineqCon j) x d = 0} := rfl

/-- Membership characterization for `NonlinearProgram.kktCriticalCone`. -/
@[simp, grind =] theorem mem_kktCriticalCone_iff (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {lam : ιIneq → ℝ} {d : E} :
    d ∈ P.kktCriticalCone x lam ↔ d ∈ P.linearizedFeasibleCone x ∧
      ∀ j ∈ P.activeSet x, 0 < lam j → fderiv ℝ (P.ineqCon j) x d = 0 := Iff.rfl

/-- The zero vector belongs to `P.kktCriticalCone x lam`. -/
theorem zero_mem_kktCriticalCone (P : NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    (0 : E) ∈ P.kktCriticalCone x lam :=
  ⟨P.zero_mem_linearizedFeasibleCone x, fun _ _ _ ↦ map_zero _⟩

/-- `P.kktCriticalCone x lam` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_kktCriticalCone (P : NonlinearProgram E ιEq ιIneq) {x d : E} {lam : ιIneq → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hd : d ∈ P.kktCriticalCone x lam) : t • d ∈ P.kktCriticalCone x lam :=
  ⟨P.smul_mem_linearizedFeasibleCone ht hd.1,
    fun j hj hlam ↦ by rw [map_smul, hd.2 j hj hlam, smul_zero]⟩

/-- The active constraint kernel `P.activeKernel x` is contained in `P.kktCriticalCone x lam`. -/
theorem activeKernel_subset_kktCriticalCone (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (lam : ιIneq → ℝ) : (P.activeKernel x : Set E) ⊆ P.kktCriticalCone x lam := fun _ hd ↦
  ⟨P.activeKernel_subset_linearizedFeasibleCone x hd, fun j hj _ ↦ hd.2 j hj⟩

/-- `P.kktCriticalCone x lam` is a subset of `P.linearizedFeasibleCone x`. -/
theorem kktCriticalCone_subset_linearizedFeasibleCone (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (lam : ιIneq → ℝ) : P.kktCriticalCone x lam ⊆ P.linearizedFeasibleCone x :=
  fun _ hd ↦ hd.1

/-- Under strict complementarity, `P.kktCriticalCone x lam` collapses to `P.activeKernel x`. -/
theorem kktCriticalCone_eq_activeKernel_of_hasStrictComplementarity
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {lam : ιIneq → ℝ}
    (hstrict : P.HasStrictComplementarity x lam) :
    P.kktCriticalCone x lam = (P.activeKernel x : Set E) := by
  ext d
  simp only [mem_kktCriticalCone_iff, mem_linearizedFeasibleCone_iff, SetLike.mem_coe,
    mem_activeKernel_iff]
  exact ⟨fun ⟨⟨heq, _⟩, h0⟩ ↦ ⟨heq, fun j hj ↦ h0 j hj (hstrict.pos hj)⟩,
    fun ⟨heq, h0⟩ ↦ ⟨⟨heq, fun j hj ↦ le_of_eq (h0 j hj).symm⟩, fun j hj _ ↦ h0 j hj⟩⟩

end CriticalConeDefs

/-- Gradient orthogonality characterization of `kktCriticalCone` on a complete inner product
space. -/
theorem mem_kktCriticalCone_iff_gradient {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : NonlinearProgram E ιEq ιIneq) {x d : E}
    {lam : ιIneq → ℝ} :
    d ∈ P.kktCriticalCone x lam ↔
      (∀ i, ⟪∇ (P.eqCon i) x, d⟫_ℝ = 0) ∧
      (∀ j ∈ P.activeSet x, 0 ≤ ⟪∇ (P.ineqCon j) x, d⟫_ℝ) ∧
      (∀ j ∈ P.activeSet x, 0 < lam j → ⟪∇ (P.ineqCon j) x, d⟫_ℝ = 0) := by
  have hi : ∀ (g : E → ℝ), ⟪∇ g x, d⟫_ℝ = fderiv ℝ g x d := fun g ↦ by
    change InnerProductSpace.toDual ℝ E (∇ g x) d = fderiv ℝ g x d; simp [gradient]
  simp only [mem_kktCriticalCone_iff, mem_linearizedFeasibleCone_iff, hi, and_assoc]

section SOSCDefs
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Standard Second-Order Sufficient Condition (SOSC)**: `lagrangianSecondDeriv` is strictly
positive definite on nonzero directions of `P.kktCriticalCone x lam`. -/
@[expose] def HasSOSC (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) : Prop :=
  ∀ p ∈ P.kktCriticalCone x lam, p ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam p p

/-- Definitional unfolding of `NonlinearProgram.HasSOSC`. -/
theorem hasSOSC_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.HasSOSC x μ lam =
      (∀ p ∈ P.kktCriticalCone x lam, p ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam p p) := rfl

/-- Logical characterization of `NonlinearProgram.HasSOSC`. -/
@[simp, grind =] theorem hasSOSC_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ)
    (lam : ιIneq → ℝ) : P.HasSOSC x μ lam ↔
      ∀ p ∈ P.kktCriticalCone x lam, p ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam p p := Iff.rfl

/-- Strict positivity of `lagrangianSecondDeriv` along nonzero critical-cone directions under
`HasSOSC`. -/
theorem HasSOSC.pos {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (h : P.HasSOSC x μ lam) {p : E} (hp : p ∈ P.kktCriticalCone x lam) (hne : p ≠ 0) :
    0 < P.lagrangianSecondDeriv x μ lam p p :=
  h p hp hne

/-- `HasSOSC` implies `HasSSOSC` on `P.activeKernel x`. -/
theorem HasSOSC.hasSSOSC {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (h : P.HasSOSC x μ lam) : P.HasSSOSC x μ lam :=
  fun p hp hne ↦ h p (P.activeKernel_subset_kktCriticalCone x lam hp) hne

/-- Under strict complementarity, `HasSOSC` is equivalent to `HasSSOSC`. -/
theorem hasSOSC_iff_hasSSOSC_of_hasStrictComplementarity (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (μ : ιEq → ℝ) {lam : ιIneq → ℝ} (hstrict : P.HasStrictComplementarity x lam) :
    P.HasSOSC x μ lam ↔ P.HasSSOSC x μ lam := by
  rw [hasSOSC_iff, hasSSOSC_iff,
    P.kktCriticalCone_eq_activeKernel_of_hasStrictComplementarity hstrict]
  rfl

/-- Matrix quadratic-form characterization of `HasSOSC` on `EuclideanSpace ℝ ι`. -/
theorem hasSOSC_iff_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (x : EuclideanSpace ℝ ι)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.HasSOSC x μ lam ↔ ∀ p : ι → ℝ, WithLp.toLp 2 p ∈ P.kktCriticalCone x lam → p ≠ 0 →
      0 < p ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ p) := by
  refine ⟨fun h p hp hne ↦ ?_, fun h p hp hne ↦ ?_⟩
  · simpa [P.lagrangianSecondDeriv_eq_dotProduct_mulVec] using
      h (WithLp.toLp 2 p) hp fun h0 ↦ hne (by simpa using congr_arg WithLp.ofLp h0)
  · rw [P.lagrangianSecondDeriv_eq_dotProduct_mulVec]
    exact h p.ofLp (by simpa using hp) fun h0 ↦ hne (by ext k; exact congr_fun h0 k)

end SOSCDefs

/-! ### 2. Private Calculus Helpers -/

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma second_order_taylor_bound_crit {h : E → ℝ} {x : E}
    (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z) (hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, |h y - h x - fderiv ℝ h x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ h) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ h (x + t • v) - h x - t * fderiv ℝ h x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ h (x + t • v) - fderiv ℝ h x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ h x v) (fderiv ℝ h x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ h x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1
      · ext s; ring
      · ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (h x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = h y - h x - fderiv ℝ h x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖
      ≤ ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

private lemma tendsto_slope_along_seq_crit {g : E → ℝ} {x u : E} {y : ℕ → E}
    (hg : DifferentiableAt ℝ g x) (hy : Tendsto y atTop (𝓝 x)) (hne : ∀ k, y k ≠ x)
    (hu : Tendsto (fun k ↦ ‖y k - x‖⁻¹ • (y k - x)) atTop (𝓝 u)) :
    Tendsto (fun k ↦ (g (y k) - g x) / ‖y k - x‖) atTop (𝓝 (fderiv ℝ g x u)) := by
  have h1 : Tendsto (fun k ↦ (g (y k) - g x - fderiv ℝ g x (y k - x)) / ‖y k - x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hy.eventually (Asymptotics.isLittleO_iff.1 hg.hasFDerivAt.isLittleO (half_pos hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have ht : 0 < ‖y k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne k))
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
    have hNk := hN k hk; rw [Real.norm_eq_abs] at hNk
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) ht]
  simpa only [zero_add] using (h1.add (((fderiv ℝ g x).continuous.tendsto u).comp hu)).congr
    fun k ↦ by
      have ht : ‖y k - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne k))
      dsimp only [Function.comp_apply]; rw [map_smul, smul_eq_mul]; field_simp [ht]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma isLocalMinOn_Ici_second_deriv_nonneg {φ : ℝ → ℝ} {t₀ φ'' : ℝ}
    (hmin : ∀ᶠ t in 𝓝[≥] t₀, φ t₀ ≤ φ t)
    (hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ φ t)
    (hd0 : deriv φ t₀ = 0) (hd2 : HasDerivAt (deriv φ) φ'' t₀) : 0 ≤ φ'' := by
  by_contra hneg
  push Not at hneg
  have hslope : Tendsto (slope (deriv φ) t₀) (𝓝[>] t₀) (𝓝 φ'') :=
    (hasDerivAt_iff_tendsto_slope.1 hd2).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)
  have hderiv_neg : ∀ᶠ t in 𝓝[>] t₀, deriv φ t < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht_gt
    have hpos : 0 < t - t₀ := sub_pos.2 ht_gt
    rw [slope_def_field, hd0, sub_zero, div_lt_iff₀ hpos] at ht
    linarith [ht, mul_neg_of_neg_of_pos hneg hpos]
  rw [eventually_nhdsWithin_iff] at hmin
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hmin
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₃, hr₃, hb₃⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hderiv_neg
  have hr₃_pos : 0 < r₃ - t₀ := sub_pos.2 hr₃
  let δ : ℝ := min (min r₁ r₂) (r₃ - t₀)
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) hr₃_pos
  let b : ℝ := t₀ + δ / 2
  have htb : t₀ < b := by dsimp only [b]; linarith
  have hb_in : ∀ t ∈ Icc t₀ b, t ∈ Metric.ball t₀ (min r₁ r₂) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    have hle : t - t₀ ≤ δ / 2 := by dsimp only [b] at ht; linarith [ht.2]
    have hδ_le : δ ≤ min r₁ r₂ := min_le_left _ _
    linarith
  have hcont : ContinuousOn φ (Icc t₀ b) := fun t ht ↦
    (hb₂ (lt_of_lt_of_le (hb_in t ht) (min_le_right _ _))).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Ioo t₀ b, HasDerivAt φ (deriv φ t) t := fun t ht ↦
    (hb₂ (lt_of_lt_of_le (hb_in t (Ioo_subset_Icc_self ht)) (min_le_right _ _))).hasDerivAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) htb hcont hderiv_Ioo
  have hcr₃ : c < r₃ := by
    have hδ_le : δ ≤ r₃ - t₀ := min_le_right _ _
    have hcb : c < b := hc.2
    dsimp only [b] at hcb
    linarith
  have hc_neg : deriv φ c < 0 := hb₃ ⟨hc.1, hcr₃⟩
  have hmin_b : φ t₀ ≤ φ b :=
    hb₁ (lt_of_lt_of_le (hb_in b ⟨htb.le, le_rfl⟩) (min_le_left _ _)) htb.le
  have hslope_nn : 0 ≤ (φ b - φ t₀) / (b - t₀) :=
    div_nonneg (sub_nonneg.2 hmin_b) (sub_pos.2 htb).le
  linarith

private lemma lagrangian_eq_obj_of_isKKTPoint {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hkkt : P.IsKKTPoint x μ lam) :
    P.lagrangian x μ lam = P.obj x := by
  have hx := ((P.isKKTPoint_iff x μ lam).1 hkkt).1
  have hxfeas := (P.isFeasible_iff x).1 hx
  rw [P.lagrangian_apply]
  have h1 : ∑ i, μ i * P.eqCon i x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hxfeas.1 i, mul_zero]
  have h2 : ∑ j, lam j * P.ineqCon j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hkkt.compl_slackness j
  linarith

end Helpers

/-! ### 3. Quadratic Growth and Strict Local Optimality under Standard SOSC -/

section QuadraticGrowthSOSC
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Quadratic growth under standard SOSC** (requiring neither LICQ nor strict complementarity):
at a $C^2$ KKT point satisfying `HasSOSC` on `P.kktCriticalCone x lam`,
`P.obj x + c * ‖y - x‖ ^ 2 ≤ P.obj y` on `P.feasibleSet` near `x` for some `c > 0`. -/
theorem exists_quadratic_growth_of_sosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hkkt : P.IsKKTPoint x μ lam)
    (hsosc : P.HasSOSC x μ lam) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, y ∈ P.feasibleSet → P.obj x + c * ‖y - x‖ ^ 2 ≤ P.obj y := by
  -- Step 1: Assume the contrary and extract counterexamples with `uSeq (φ k) → u`.
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y : E, dist y x < 1 / (n + 1 : ℝ) ∧ y ∈ P.feasibleSet ∧
      P.obj y < P.obj x + (1 / (n + 1 : ℝ)) * ‖y - x‖ ^ 2 := fun n ↦ by
    have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.2 (Nat.cast_add_one_pos n)
    obtain ⟨y, ⟨hf', hl⟩, hb⟩ := ((hnot _ hp).and_eventually (Metric.ball_mem_nhds x hp)).exists
    exact ⟨y, Metric.mem_ball.1 hb, hf', hl⟩
  choose y hdist hfeas hlt using hseq
  have hy_ne : ∀ n, y n ≠ x := fun n h0 ↦ by
    have hlt_n := hlt n; rw [h0, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at hlt_n
    exact lt_irrefl _ hlt_n
  have hy_tend : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let uSeq : ℕ → E := fun n ↦ ‖y n - x‖⁻¹ • (y n - x)
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := uSeq) fun n ↦ by
      simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hy_ne n)))]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
  have hy'_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 x) := hy_tend.comp hφ_mono.tendsto_atTop
  -- Step 2: Show the cluster direction `u` lies in `P.kktCriticalCone x lam`.
  have hpair := (P.isKKTPoint_iff x μ lam).1 hkkt; have hxfeas := (P.isFeasible_iff x).1 hpair.1
  have heq_zero : ∀ i, fderiv ℝ (P.eqCon i) x u = 0 := fun i ↦ by
    have hlim := tendsto_slope_along_seq_crit ((hEq i).differentiableAt (by norm_num)) hy'_tend
      (fun k ↦ hy_ne (φ k)) hu_tend
    have hc : (fun k ↦ (P.eqCon i (y (φ k)) - P.eqCon i x) / ‖y (φ k) - x‖) = fun _ ↦ 0 := by
      ext k; rw [((P.isFeasible_iff (y (φ k))).1 ((P.mem_feasibleSet_iff).1 (hfeas (φ k)))).1 i,
        hxfeas.1 i, sub_self, zero_div]
    exact tendsto_nhds_unique (hc ▸ hlim) tendsto_const_nhds
  have hineq_nn : ∀ j ∈ P.activeSet x, 0 ≤ fderiv ℝ (P.ineqCon j) x u := fun j hj ↦
    ge_of_tendsto (tendsto_slope_along_seq_crit ((hIneq j).differentiableAt (by norm_num))
      hy'_tend (fun k ↦ hy_ne (φ k)) hu_tend) (Eventually.of_forall fun k ↦ by
        rw [(P.mem_activeSet_iff).1 hj, sub_zero]
        exact div_nonneg (((P.isFeasible_iff _).1 ((P.mem_feasibleSet_iff).1 (hfeas (φ k)))).2 j)
          (norm_nonneg _))
  have hobj_np : fderiv ℝ P.obj x u ≤ 0 := by
    have hrhs : Tendsto (fun k ↦ (1 / ((φ k : ℝ) + 1)) * ‖y (φ k) - x‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have h2 : Tendsto (fun k ↦ ‖y (φ k) - x‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hy'_tend
      simpa only [mul_zero] using h1.mul h2
    refine le_of_tendsto_of_tendsto
      (tendsto_slope_along_seq_crit (hf.differentiableAt (by norm_num))
        hy'_tend (fun k ↦ hy_ne (φ k)) hu_tend) hrhs (Eventually.of_forall fun k ↦ ?_)
    have ht : 0 < ‖y (φ k) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy_ne (φ k)))
    dsimp only; rw [div_le_iff₀ ht]; have hlt_k := hlt (φ k); nlinarith
  have hstat_u : fderiv ℝ P.obj x u = ∑ j, lam j * fderiv ℝ (P.ineqCon j) x u := by
    have hs := congr_arg (fun L : StrongDual ℝ E ↦ L u) hkkt.stationarity
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hs
    have hse : ∑ i, μ i * fderiv ℝ (P.eqCon i) x u = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [heq_zero i, mul_zero]
    linarith
  have hterms : ∀ j ∈ (Finset.univ : Finset ιIneq), 0 ≤ lam j * fderiv ℝ (P.ineqCon j) x u :=
    fun j _ ↦ by
      by_cases hj : j ∈ P.activeSet x
      · exact mul_nonneg (hpair.2.1 j) (hineq_nn j hj)
      · rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj, zero_mul]
  have hu_cone : u ∈ P.kktCriticalCone x lam :=
    ⟨⟨heq_zero, hineq_nn⟩, fun j _ hjlam ↦
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hterms).1
        (le_antisymm (hstat_u ▸ hobj_np) (Finset.sum_nonneg hterms)) j
        (Finset.mem_univ j))).resolve_left hjlam.ne'⟩
  -- Step 3: Expand the Lagrangian `L` to second order at `x` using `α := D²L(x)(u, u) > 0`.
  set α : ℝ := P.lagrangianSecondDeriv x μ lam u u; have hα : 0 < α := hsosc.pos hu_cone hu_ne
  let L : E → ℝ := fun z ↦ P.lagrangian z μ lam
  have hL_cd : ContDiffAt ℝ 2 L x := P.contDiffAt_lagrangian μ lam hf hEq hIneq
  have hLx : L x = P.obj x := lagrangian_eq_obj_of_isKKTPoint P hkkt
  have hL_d0 : fderiv ℝ L x = 0 := ((P.isKKTPoint_iff_fderiv_lagrangian μ lam
    (hf.differentiableAt (by norm_num)) (fun i ↦ (hEq i).differentiableAt (by norm_num))
    (fun j ↦ (hIneq j).differentiableAt (by norm_num))).1 hkkt).2.2.2
  have hT_ev := hy'_tend.eventually <| second_order_taylor_bound_crit
    ((hL_cd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
    ((hL_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (by positivity : 0 < α / 8)
  have hH_ev : ∀ᶠ k in atTop, α / 2 < P.lagrangianSecondDeriv x μ lam (uSeq (φ k)) (uSeq (φ k)) :=
    (((P.lagrangianSecondDeriv x μ lam).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)).tendsto u |>.comp hu_tend).eventually
        (Ioi_mem_nhds (half_lt_self hα))
  have hc_ev : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < α / 8 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < α / 8))
  -- Step 4: Derive a contradiction from `L (y (φ k)) ≤ P.obj (y (φ k))` at a large index `k`.
  obtain ⟨k, hTk, hHk, hck⟩ := (hT_ev.and (hH_ev.and hc_ev)).exists
  rw [hL_d0, zero_apply, sub_zero] at hTk
  have hk_f := (P.isFeasible_iff (y (φ k))).1 ((P.mem_feasibleSet_iff).1 (hfeas (φ k)))
  have hL_le : L (y (φ k)) ≤ P.obj (y (φ k)) := by
    change P.lagrangian (y (φ k)) μ lam ≤ P.obj (y (φ k)); rw [P.lagrangian_apply]
    have h1 : ∑ i, μ i * P.eqCon i (y (φ k)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hk_f.1 i, mul_zero]
    have h2 : 0 ≤ ∑ j, lam j * P.ineqCon j (y (φ k)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpair.2.1 j) (hk_f.2 j)
    linarith
  have ht : 0 < ‖y (φ k) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy_ne (φ k)))
  have hy_eq : y (φ k) - x = ‖y (φ k) - x‖ • uSeq (φ k) := by
    simp only [uSeq, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hsc : P.lagrangianSecondDeriv x μ lam (y (φ k) - x) (y (φ k) - x) =
      ‖y (φ k) - x‖ ^ 2 * P.lagrangianSecondDeriv x μ lam (uSeq (φ k)) (uSeq (φ k)) := by
    calc P.lagrangianSecondDeriv x μ lam (y (φ k) - x) (y (φ k) - x)
        = P.lagrangianSecondDeriv x μ lam (‖y (φ k) - x‖ • uSeq (φ k))
            (‖y (φ k) - x‖ • uSeq (φ k)) := by conv_lhs => rw [hy_eq]
      _ = ‖y (φ k) - x‖ ^ 2 * P.lagrangianSecondDeriv x μ lam (uSeq (φ k)) (uSeq (φ k)) := by
          simp only [map_smul, smul_apply, smul_eq_mul]; ring
  change |L (y (φ k)) - L x -
    (1 / 2 : ℝ) * P.lagrangianSecondDeriv x μ lam (y (φ k) - x) (y (φ k) - x)| ≤
      α / 8 * ‖y (φ k) - x‖ ^ 2 at hTk
  rw [hsc, abs_le] at hTk
  have hobj_lt := hlt (φ k)
  nlinarith [hTk.1, hL_le, hLx, hHk, hck]

/-- **Strict local optimality under standard SOSC** (no LICQ or strict complementarity required). -/
theorem isStrictLocalMinOn_of_sosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hkkt : P.IsKKTPoint x μ lam)
    (hsosc : P.HasSOSC x μ lam) : IsStrictLocalMinOn P.obj P.feasibleSet x := by
  obtain ⟨c, hc, hgrow⟩ := P.exists_quadratic_growth_of_sosc hf hEq hIneq hkkt hsosc
  exact isStrictLocalMinOn_of_quadratic_growth
    ((P.mem_feasibleSet_iff).2 ((P.isKKTPoint_iff x μ lam).1 hkkt).1) hc hgrow

/-- **Local optimality under standard SOSC** (no LICQ or strict complementarity required). -/
theorem isLocalMinOn_of_sosc (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ}
    {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hkkt : P.IsKKTPoint x μ lam)
    (hsosc : P.HasSOSC x μ lam) : IsLocalMinOn P.obj P.feasibleSet x :=
  (P.isStrictLocalMinOn_of_sosc hf hEq hIneq hkkt hsosc).isLocalMinOn

/-- Matrix-form strict local optimality under standard SOSC on `EuclideanSpace ℝ ι`. -/
theorem isStrictLocalMinOn_of_sosc_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hkkt : P.IsKKTPoint x μ lam)
    (hpd : ∀ p : ι → ℝ, WithLp.toLp 2 p ∈ P.kktCriticalCone x lam → p ≠ 0 →
      0 < p ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ p)) :
    IsStrictLocalMinOn P.obj P.feasibleSet x :=
  P.isStrictLocalMinOn_of_sosc hf hEq hIneq hkkt ((P.hasSOSC_iff_matrix x μ lam).2 hpd)

end QuadraticGrowthSOSC

/-! ### 4. Inequality-Constrained Second-Order KKT Necessity on the Critical Cone -/

section InequalitySecondOrderNecessity

/-- **Feasible $C^2$ curve tangent to `linearizedFeasibleCone` under LICQ**:
for any $C^2$ program `P` in a real Banach space `E` satisfying LICQ at a feasible point `x` and
any `d ∈ P.linearizedFeasibleCone x`, there is a $C^2$ curve `γ` at `0` with `γ 0 = x`,
`HasDerivAt γ d 0`, `P.IsFeasible (γ t)` for small `t ≥ 0`, and `P.ineqCon j (γ t) = 0` near `0`
for every active inequality `j` satisfying `fderiv ℝ (P.ineqCon j) x d = 0`. -/
theorem exists_feasible_curve_kktCriticalCone_of_hasLICQ
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Finite ιEq] [Finite ιIneq] (P : NonlinearProgram E ιEq ιIneq) {x d : E}
    (hx : P.IsFeasible x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hd : d ∈ P.linearizedFeasibleCone x) :
    ∃ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 ∧ γ 0 = x ∧ HasDerivAt γ d 0 ∧
      (∀ᶠ t in 𝓝[≥] (0 : ℝ), P.IsFeasible (γ t)) ∧
      (∀ j ∈ P.activeSet x, fderiv ℝ (P.ineqCon j) x d = 0 →
        ∀ᶠ t in 𝓝 (0 : ℝ), P.ineqCon j (γ t) = 0) := by
  -- Step 1: Restrict to the equality subprogram `PEq` keeping equalities and zero-slope active
  -- inequalities, verify LICQ and `activeKernel` membership, and extract a $C^2$ tangent arc `γ`.
  classical
  let A0 := {j : ιIneq // j ∈ P.activeSet x ∧ fderiv ℝ (P.ineqCon j) x d = 0}
  let PEq : NonlinearProgram E (ιEq ⊕ A0) Empty :=
    ⟨P.obj, Sum.elim P.eqCon (fun j ↦ P.ineqCon j.val), isEmptyElim⟩
  have hPEq_feas : PEq.IsFeasible x :=
    ⟨Sum.rec hx.1 (fun j ↦ (P.mem_activeSet_iff).1 j.property.1), isEmptyElim⟩
  have hPEq_cd : ∀ k, ContDiffAt ℝ 2 (PEq.eqCon k) x :=
    Sum.rec hEq (fun j ↦ hIneq j.val)
  let mapIdx : (ιEq ⊕ A0) ⊕ {j : Empty // PEq.ineqCon j x = 0} →
      ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} :=
    Sum.elim (Sum.elim Sum.inl (fun j ↦ Sum.inr ⟨j.val, (P.mem_activeSet_iff).1 j.property.1⟩))
      (fun j ↦ isEmptyElim j.val)
  have hmapInj : Function.Injective mapIdx := by
    rintro ((i₁ | j₁) | j₁) ((i₂ | j₂) | j₂) h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj h)
    · cases h
    · exact isEmptyElim j₂.val
    · cases h
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Subtype.mk.inj (Sum.inr.inj h)))
    · exact isEmptyElim j₂.val
    · exact isEmptyElim j₁.val
    · exact isEmptyElim j₁.val
    · exact isEmptyElim j₁.val
  have hcomp : Sum.elim (fun k : ιEq ⊕ A0 ↦ fderiv ℝ (PEq.eqCon k) x)
      (fun j : {j : Empty // PEq.ineqCon j x = 0} ↦ fderiv ℝ (PEq.ineqCon j.val) x) =
      Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
        (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.val) x) ∘ mapIdx := by
    funext k
    rcases k with (i | j) | j
    · rfl
    · rfl
    · exact isEmptyElim j.val
  have hPEq_licq : PEq.HasLICQ x := by
    rw [PEq.hasLICQ_iff, hcomp]
    exact hlicq.comp mapIdx hmapInj
  have hd_ker : d ∈ PEq.activeKernel x := by
    rw [PEq.mem_activeKernel_iff]
    exact ⟨Sum.rec hd.1 (fun j ↦ j.property.2), isEmptyElim⟩
  obtain ⟨γ, hγ_cd, hγ0, hγ_deriv, hγ_PEq⟩ :=
    PEq.exists_eqFeasible_contDiffAt_curve_of_hasLICQ (by norm_num) hPEq_feas hPEq_cd
      hPEq_licq hd_ker
  -- Step 2: Check feasibility of `γ t` for small `t ≥ 0` across equalities, active zero-slope
  -- inequalities, active positive-slope inequalities, and strictly slack inactive inequalities.
  have hcont_γ : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [hγ0] using hγ_cd.continuousAt.tendsto
  have hEq_ev : ∀ i : ιEq, ∀ᶠ t in 𝓝 (0 : ℝ), P.eqCon i (γ t) = 0 := fun i ↦
    hγ_PEq.mono fun t ht ↦ ht.1 (Sum.inl i)
  have hIneq_ev : ∀ j : ιIneq, ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ P.ineqCon j (γ t) := fun j ↦ by
    by_cases hj : j ∈ P.activeSet x
    · by_cases hdj : fderiv ℝ (P.ineqCon j) x d = 0
      · have hzero : ∀ᶠ t in 𝓝 (0 : ℝ), P.ineqCon j (γ t) = 0 :=
          hγ_PEq.mono fun t ht ↦ ht.1 (Sum.inr ⟨j, hj, hdj⟩)
        exact nhdsWithin_le_nhds (hzero.mono fun _ h ↦ h.ge)
      · have hd_pos : 0 < fderiv ℝ (P.ineqCon j) x d :=
          lt_of_le_of_ne (hd.2 j hj) (Ne.symm hdj)
        have hcomp_deriv : HasDerivAt (P.ineqCon j ∘ γ) (fderiv ℝ (P.ineqCon j) x d) 0 := by
          have hg' : HasFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) (γ 0) := by
            rw [hγ0]; exact ((hIneq j).differentiableAt (by norm_num)).hasFDerivAt
          exact hg'.comp_hasDerivAt 0 hγ_deriv
        have hslope : Tendsto (slope (P.ineqCon j ∘ γ) 0) (𝓝[>] (0 : ℝ))
            (𝓝 (fderiv ℝ (P.ineqCon j) x d)) :=
          (hasDerivAt_iff_tendsto_slope.1 hcomp_deriv).mono_left
            (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
        have hpos_Ioi : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < P.ineqCon j (γ t) := by
          filter_upwards [hslope.eventually (Ioi_mem_nhds hd_pos), self_mem_nhdsWithin]
            with t hst ht0
          have hgx0 : (P.ineqCon j ∘ γ) 0 = 0 := by
            simp [hγ0, (P.mem_activeSet_iff).1 hj]
          rw [slope_def_field, sub_zero, hgx0, sub_zero, div_pos_iff] at hst
          rcases hst with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · exact absurd (ht0 : 0 < t) h2.not_gt
        rw [eventually_nhdsWithin_iff] at hpos_Ioi ⊢
        filter_upwards [hpos_Ioi] with t ht ht0
        rcases (ht0 : 0 ≤ t).eq_or_lt with rfl | hlt
        · rw [hγ0, (P.mem_activeSet_iff).1 hj]
        · exact (ht hlt).le
    · have hpos : 0 < P.ineqCon j x := hx.ineqCon_pos_of_not_mem_activeSet hj
      have htend : Tendsto (fun t ↦ P.ineqCon j (γ t)) (𝓝 (0 : ℝ)) (𝓝 (P.ineqCon j x)) :=
        (hIneq j).continuousAt.tendsto.comp hcont_γ
      exact nhdsWithin_le_nhds ((htend.eventually (Ioi_mem_nhds hpos)).mono fun _ h ↦ h.le)
  have hFeas_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), P.IsFeasible (γ t) := by
    have h1 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i : ιEq, P.eqCon i (γ t) = 0 :=
      nhdsWithin_le_nhds (Filter.eventually_all.2 hEq_ev)
    have h2 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ j : ιIneq, 0 ≤ P.ineqCon j (γ t) :=
      Filter.eventually_all.2 hIneq_ev
    filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩
  refine ⟨γ, hγ_cd, hγ0, hγ_deriv, hFeas_ev, fun j hj hdj ↦ ?_⟩
  exact hγ_PEq.mono fun t ht ↦ ht.1 (Sum.inr ⟨j, hj, hdj⟩)

/-- **Second-order KKT necessity with inequality constraints under LICQ**:
for a $C^2$ program `P` in a real Banach space `E`, if `x` is a local minimizer on
`P.feasibleSet`, `P.HasLICQ x`, and `(x, μ, lam)` is a KKT point, then
`0 ≤ P.lagrangianSecondDeriv x μ lam d d` for every `d ∈ P.kktCriticalCone x lam`. -/
theorem lagrangianSecondDeriv_nonneg_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) {d : E} (hd : d ∈ P.kktCriticalCone x lam) :
    0 ≤ P.lagrangianSecondDeriv x μ lam d d := by
  -- Step 1: Extract a $C^2$ feasible curve `γ` tangent to `d` keeping active `lam j > 0` exact.
  have hx : P.IsFeasible x := ((P.isKKTPoint_iff x μ lam).1 hkkt).1
  obtain ⟨γ, hγ_cd, hγ0, hγ_deriv, hγ_feas, hγ_act⟩ :=
    P.exists_feasible_curve_kktCriticalCone_of_hasLICQ hx hEq hIneq hlicq hd.1
  let L : E → ℝ := fun y ↦ P.lagrangian y μ lam
  have hL_cd : ContDiffAt ℝ 2 L x := P.contDiffAt_lagrangian μ lam hf hEq hIneq
  have hL_cd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 L y := hL_cd.eventually (by norm_num)
  let φ : ℝ → ℝ := L ∘ γ
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := (hγ0 ▸ hL_cd).comp 0 hγ_cd
  -- Step 2: Show `φ t = P.obj (γ t)` for small `t ≥ 0`, giving a right-hand local minimum at `0`.
  have hcomp_zero : ∀ j : ιIneq, ∀ᶠ t in 𝓝 (0 : ℝ), lam j * P.ineqCon j (γ t) = 0 := fun j ↦ by
    by_cases hj : lam j = 0
    · exact Eventually.of_forall fun t ↦ by rw [hj, zero_mul]
    · have hj_pos : 0 < lam j :=
        lt_of_le_of_ne (((P.isKKTPoint_iff x μ lam).1 hkkt).2.1 j) (Ne.symm hj)
      have hj_act : j ∈ P.activeSet x := by
        rw [P.mem_activeSet_iff]
        exact (mul_eq_zero.1 (hkkt.compl_slackness j)).resolve_left hj
      exact (hγ_act j hj_act (hd.2 j hj_act hj_pos)).mono fun t ht ↦ by rw [ht, mul_zero]
  have hφ_eq_obj : ∀ᶠ t in 𝓝[≥] (0 : ℝ), φ t = P.obj (γ t) := by
    filter_upwards [hγ_feas, nhdsWithin_le_nhds (Filter.eventually_all.2 hcomp_zero)]
      with t ht_feas ht_comp
    change P.lagrangian (γ t) μ lam = P.obj (γ t)
    rw [P.lagrangian_apply]
    have h1 : ∑ i, μ i * P.eqCon i (γ t) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [((P.isFeasible_iff _).1 ht_feas).1 i, mul_zero]
    have h2 : ∑ j, lam j * P.ineqCon j (γ t) = 0 := Finset.sum_eq_zero fun j _ ↦ ht_comp j
    linarith
  have hφ0 : φ 0 = P.obj x := by
    change P.lagrangian (γ 0) μ lam = P.obj x
    rw [hγ0]
    exact lagrangian_eq_obj_of_isKKTPoint P hkkt
  have hcont_γ : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [hγ0] using hγ_cd.continuousAt.tendsto
  have hφ_min : ∀ᶠ t in 𝓝[≥] (0 : ℝ), φ 0 ≤ φ t := by
    have htend : Tendsto γ (𝓝[≥] (0 : ℝ)) (𝓝[P.feasibleSet] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hcont_γ.mono_left nhdsWithin_le_nhds, hγ_feas⟩
    filter_upwards [htend.eventually hmin, hφ_eq_obj] with t ht heq
    rw [hφ0, heq]
    exact ht
  -- Step 3: Compute `deriv φ 0 = 0` and `deriv (deriv φ) 0 = D²L(x)(d, d)` and conclude `≥ 0`.
  have hL_d0 : fderiv ℝ L x = 0 := ((P.isKKTPoint_iff_fderiv_lagrangian μ lam
    (hf.differentiableAt (by norm_num)) (fun i ↦ (hEq i).differentiableAt (by norm_num))
    (fun j ↦ (hIneq j).differentiableAt (by norm_num))).1 hkkt).2.2.2
  have hφ_d0 : deriv φ 0 = 0 := by
    have hL' : HasFDerivAt L (fderiv ℝ L x) (γ 0) := by
      rw [hγ0]; exact (hL_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hd_φ : HasDerivAt φ (fderiv ℝ L x d) 0 := hL'.comp_hasDerivAt 0 hγ_deriv
    rw [hd_φ.deriv, hL_d0, zero_apply]
  have hγ_cd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t := hγ_cd.eventually (by norm_num)
  have hderiv_φ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv φ t = fderiv ℝ L (γ t) (deriv γ t) := by
    filter_upwards [hγ_cd_ev, hcont_γ.eventually hL_cd_ev] with t hγt hLt
    have hLt_d : HasFDerivAt L (fderiv ℝ L (γ t)) (γ t) :=
      (hLt.differentiableAt (by norm_num)).hasFDerivAt
    have hγt_d : HasDerivAt γ (deriv γ t) t :=
      (hγt.differentiableAt (by norm_num)).hasDerivAt
    exact (hLt_d.comp_hasDerivAt t hγt_d).deriv
  have hd_fderiv_L : HasDerivAt (fun t ↦ fderiv ℝ L (γ t))
      (P.lagrangianSecondDeriv x μ lam d) 0 := by
    have hL2 : HasFDerivAt (fderiv ℝ L) (P.lagrangianSecondDeriv x μ lam) (γ 0) := by
      rw [hγ0]
      exact ((hL_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact hL2.comp_hasDerivAt 0 hγ_deriv
  have hd_deriv_γ : DifferentiableAt ℝ (deriv γ) 0 := by
    have hγ_fd : DifferentiableAt ℝ (fderiv ℝ γ) 0 :=
      (hγ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact hγ_fd.clm_apply (differentiableAt_const (1 : ℝ))
  have hd_pair : HasDerivAt (fun t ↦ fderiv ℝ L (γ t) (deriv γ t))
      (P.lagrangianSecondDeriv x μ lam d (deriv γ 0) +
        fderiv ℝ L (γ 0) (deriv (deriv γ) 0)) 0 :=
    hd_fderiv_L.clm_apply hd_deriv_γ.hasDerivAt
  have hφ_d2 : HasDerivAt (deriv φ) (P.lagrangianSecondDeriv x μ lam d d) 0 := by
    refine hd_pair.congr_of_eventuallyEq hderiv_φ_ev |>.congr_deriv ?_
    rw [hγ_deriv.deriv, hγ0, hL_d0, zero_apply, add_zero]
  have hφ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t :=
    (hφ_cd.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
  exact isLocalMinOn_Ici_second_deriv_nonneg hφ_min hφ_diff_ev hφ_d0 hφ_d2

/-- **Second-order KKT necessity under LICQ for $C^2$ programs with inequalities**:
existence of KKT multipliers `(μ, lam)` satisfying `0 ≤ P.lagrangianSecondDeriv x μ lam d d` on
`P.kktCriticalCone x lam`. -/
theorem exists_isKKTPoint_secondOrder_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam ∧
      ∀ d ∈ P.kktCriticalCone x lam, 0 ≤ P.lagrangianSecondDeriv x μ lam d d := by
  obtain ⟨μ, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hx hmin
    (hf.differentiableAt (by norm_num)) (fun i ↦ (hEq i).of_le one_le_two)
    (fun j ↦ (hIneq j).of_le one_le_two) hlicq
  exact ⟨μ, lam, hkkt, fun _ hd ↦
    P.lagrangianSecondDeriv_nonneg_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
      hmin hf hEq hIneq hlicq hkkt hd⟩

/-- **Unique second-order KKT multipliers under LICQ for $C^2$ programs with inequalities**. -/
theorem existsUnique_isKKTPoint_secondOrder_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x) :
    ∃! p : (ιEq → ℝ) × (ιIneq → ℝ), P.IsKKTPoint x p.1 p.2 ∧
      ∀ d ∈ P.kktCriticalCone x p.2, 0 ≤ P.lagrangianSecondDeriv x p.1 p.2 d d := by
  obtain ⟨μ, lam, hkkt, hsec⟩ :=
    P.exists_isKKTPoint_secondOrder_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
      hx hmin hf hEq hIneq hlicq
  exact ⟨(μ, lam), ⟨hkkt, hsec⟩, fun _ ⟨hkkt', _⟩ ↦
    let hu := hkkt'.unique_multipliers_of_hasLICQ hlicq hkkt; Prod.ext hu.1 hu.2⟩

/-- **Matrix-form second-order KKT necessity on `kktCriticalCone` under LICQ** on
`EuclideanSpace ℝ ι`. -/
theorem exists_isKKTPoint_secondOrder_on_kktCriticalCone_matrix_of_isLocalMinOn_hasLICQ
    {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam ∧
      ∀ d : ι → ℝ, WithLp.toLp 2 d ∈ P.kktCriticalCone x lam →
        0 ≤ d ⬝ᵥ (P.lagrangianHessianMatrix x μ lam *ᵥ d) := by
  obtain ⟨μ, lam, hkkt, hsec⟩ :=
    P.exists_isKKTPoint_secondOrder_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
      hx hmin hf hEq hIneq hlicq
  refine ⟨μ, lam, hkkt, fun d hd ↦ ?_⟩
  simpa [P.lagrangianSecondDeriv_eq_dotProduct_mulVec] using hsec (WithLp.toLp 2 d) hd

end InequalitySecondOrderNecessity

end NonlinearProgram

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Separation Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_proj2 (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

private lemma coord0_hasLICQ (f : R2 → ℝ) (x : R2) :
    (NonlinearProgram.mk f (isEmptyElim : Empty → R2 → ℝ)
      (fun _ : Fin 1 ↦ fun y : R2 ↦ y 0)).HasLICQ x := by
  let P : NonlinearProgram R2 Empty (Fin 1) := ⟨f, isEmptyElim, fun _ y ↦ y 0⟩
  rw [P.hasLICQ_iff_forall_sum_eq_zero x]; intro _ lam _ hsum
  have hsum' : lam 0 • proj2 0 = 0 := by simpa [P, fderiv_proj2] using hsum
  have h0 : lam 0 = 0 := by
    simpa [proj2_apply] using
      congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single 0 (1 : ℝ))) hsum'
  exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact h0⟩

private lemma coord0_kkt_and_hessian (f : R2 → ℝ) (c : ℝ) (hf_cd : ContDiff ℝ 2 f)
    (hf_d : ∀ y : R2, fderiv ℝ f y = (2 * c * y 0) • proj2 0 + (2 * y 1) • proj2 1) :
    let P : NonlinearProgram R2 Empty (Fin 1) := ⟨f, isEmptyElim, fun _ y ↦ y 0⟩
    P.IsKKTPoint (0 : R2) isEmptyElim (0 : Fin 1 → ℝ) ∧
      P.lagrangianSecondDeriv (0 : R2) isEmptyElim (0 : Fin 1 → ℝ) =
        ((2 * c) • proj2 0).smulRight (proj2 0) + ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
  let P : NonlinearProgram R2 Empty (Fin 1) := ⟨f, isEmptyElim, fun _ y ↦ y 0⟩
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ (proj2 0).contDiff
  have hkkt : P.IsKKTPoint (0 : R2) isEmptyElim (0 : Fin 1 → ℝ) :=
    (P.isKKTPoint_iff 0 isEmptyElim 0).2
      ⟨(P.isFeasible_iff 0).2 ⟨isEmptyElim, fun _ ↦ by simp [P]⟩, fun _ ↦ le_rfl,
        fun _ ↦ by simp, by simp [P, hf_d]⟩
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P.lagrangian z isEmptyElim 0) y) =
      fun y : R2 ↦ (2 * c * y 0) • proj2 0 + (2 * y 1) • proj2 1 := by
    ext y v
    rw [P.fderiv_lagrangian isEmptyElim 0 (hf_cd.differentiable (by norm_num) y)
      isEmptyElim (fun j ↦ (hineq_cd j).differentiable (by norm_num) y)]
    simp [P, hf_d]
  have hL2 : P.lagrangianSecondDeriv (0 : R2) isEmptyElim (0 : Fin 1 → ℝ) =
      ((2 * c) • proj2 0).smulRight (proj2 0) + ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
    rw [P.lagrangianSecondDeriv_def, hL_d]
    exact (((proj2 0).hasFDerivAt.const_mul (2 * c)).smul_const (proj2 0) |>.fun_add
      (((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 1))).fderiv
  exact ⟨hkkt, hL2⟩

/-- **Positive standard-SOSC witness without strict complementarity**:
$\min \{ x_0^2 + x_1^2 \mid x_0 \ge 0 \}$ at $(0, 0)$ with $\lambda_0 = 0$ fails strict
complementarity, yet satisfies `HasSOSC` on `kktCriticalCone` and is a strict local minimizer. -/
theorem exists_sosc_not_strict_compl_isStrictLocalMinOn_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      ContDiff ℝ 2 P.obj ∧ (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧
      (0 : Fin 1) ∈ P.activeSet x ∧ P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧
      ¬ P.HasStrictComplementarity x lam ∧ P.HasSOSC x isEmptyElim lam ∧
      IsStrictLocalMinOn P.obj P.feasibleSet x := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ (y 0) ^ 2 + (y 1) ^ 2, isEmptyElim, fun _ y ↦ y 0⟩
  let x : R2 := 0; let lam : Fin 1 → ℝ := 0
  have hobj_cd : ContDiff ℝ 2 P.obj := ((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ (proj2 0).contDiff
  have hact : (0 : Fin 1) ∈ P.activeSet x := by rw [P.mem_activeSet_iff]; rfl
  have hf_d : ∀ y : R2, fderiv ℝ P.obj y = (2 * 1 * y 0) • proj2 0 + (2 * y 1) • proj2 1 :=
    fun y ↦ by
      simpa [mul_one] using ((hasFDerivAt_coord_sq 0 y).fun_add (hasFDerivAt_coord_sq 1 y)).fderiv
  obtain ⟨hkkt, hL2⟩ := coord0_kkt_and_hessian P.obj 1 hobj_cd hf_d
  have hsosc : P.HasSOSC x isEmptyElim lam := fun p _ hne ↦ by
    rw [show x = 0 from rfl, show lam = 0 from rfl, hL2]
    have hv : (((2 * (1 : ℝ)) • proj2 0).smulRight (proj2 0) +
        ((2 : ℝ) • proj2 1).smulRight (proj2 1)) p p = 2 * (p 0) ^ 2 + 2 * (p 1) ^ 2 := by
      simp; ring
    rw [hv]
    have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := by
      by_contra hle; push Not at hle
      have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      exact hne (by ext i; fin_cases i <;> [exact hp0; exact hp1])
    linarith
  exact ⟨P, x, lam, hobj_cd, hineq_cd, hact, coord0_hasLICQ P.obj x, hkkt,
    fun hsc ↦ lt_irrefl (0 : ℝ) (hsc 0 hact), hsosc,
    P.isStrictLocalMinOn_of_sosc hobj_cd.contDiffAt isEmptyElim
      (fun j ↦ (hineq_cd j).contDiffAt) hkkt hsosc⟩

/-- **Sharpness witness separating `HasSSOSC` from `HasSOSC`**:
$\min \{ -x_0^2 + x_1^2 \mid x_0 \ge 0 \}$ at $(0, 0)$ with $\lambda_0 = 0$ satisfies LICQ,
KKT, and `HasSSOSC` on `activeKernel`, yet $d = (1, 0) \in \mathrm{kktCriticalCone}$ gives curvature
$-2 < 0$, so `HasSOSC` fails and $(0, 0)$ is not a local minimizer. -/
theorem exists_ssosc_not_sosc_not_isLocalMinOn_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ) (d : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 P.obj ∧ (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧
      P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧ P.HasSSOSC x isEmptyElim lam ∧
      d ∈ P.kktCriticalCone x lam ∧ P.lagrangianSecondDeriv x isEmptyElim lam d d < 0 ∧
      ¬ P.HasSOSC x isEmptyElim lam ∧ ¬ IsLocalMinOn P.obj P.feasibleSet x := by
  let P : NonlinearProgram R2 Empty (Fin 1) :=
    ⟨fun y ↦ -(y 0) ^ 2 + (y 1) ^ 2, isEmptyElim, fun _ y ↦ y 0⟩
  let x : R2 := 0; let lam : Fin 1 → ℝ := 0; let d : R2 := WithLp.toLp 2 ![1, 0]
  have hact : (0 : Fin 1) ∈ P.activeSet x := by rw [P.mem_activeSet_iff]; rfl
  have hobj_cd : ContDiff ℝ 2 P.obj := ((proj2 0).contDiff.pow 2).neg.add ((proj2 1).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ (proj2 0).contDiff
  have hf_d : ∀ y : R2, fderiv ℝ P.obj y = (2 * (-1) * y 0) • proj2 0 + (2 * y 1) • proj2 1 :=
    fun y ↦ by
      have hfd : fderiv ℝ P.obj y = -((2 * y 0) • proj2 0) + (2 * y 1) • proj2 1 :=
        ((hasFDerivAt_coord_sq 0 y).neg.fun_add (hasFDerivAt_coord_sq 1 y)).fderiv
      rw [hfd]; ext v; simp
  obtain ⟨hkkt, hL2⟩ := coord0_kkt_and_hessian P.obj (-1) hobj_cd hf_d
  have hssosc : P.HasSSOSC x isEmptyElim lam := fun p hp hne ↦ by
    have hp0 : p 0 = 0 := by
      simpa [P, fderiv_proj2, proj2_apply] using ((P.mem_activeKernel_iff).1 hp).2 0 hact
    have hp1 : p 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> [exact hp0; exact h1])
    rw [show x = 0 from rfl, show lam = 0 from rfl, hL2]
    have hv : (((2 * (-1 : ℝ)) • proj2 0).smulRight (proj2 0) +
        ((2 : ℝ) • proj2 1).smulRight (proj2 1)) p p = -2 * (p 0) ^ 2 + 2 * (p 1) ^ 2 := by
      simp; ring
    rw [hv, hp0]; linarith [sq_pos_of_ne_zero hp1]
  have hd_cone : d ∈ P.kktCriticalCone x lam := by
    rw [P.mem_kktCriticalCone_iff, P.mem_linearizedFeasibleCone_iff]
    refine ⟨⟨isEmptyElim, fun j _ ↦ ?_⟩, fun _ _ hpos ↦ absurd hpos (by simp [lam])⟩
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    change 0 ≤ fderiv ℝ (fun y : R2 ↦ y 0) x d; rw [fderiv_proj2, proj2_apply]; norm_num [d]
  have hneg : P.lagrangianSecondDeriv x isEmptyElim lam d d < 0 := by
    rw [show x = 0 from rfl, show lam = 0 from rfl, hL2]; norm_num [proj2_apply, d]
  have hne : d ≠ 0 := fun h0 ↦ by
    have : (1 : ℝ) = 0 := congr_arg (fun v : R2 ↦ v 0) h0; norm_num [d] at this
  have hnot_sosc : ¬ P.HasSOSC x isEmptyElim lam := fun h ↦ by linarith [h.pos hd_cone hne]
  have hnot_min : ¬ IsLocalMinOn P.obj P.feasibleSet x := fun hmin ↦ by
    have hnn := P.lagrangianSecondDeriv_nonneg_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
      hmin hobj_cd.contDiffAt isEmptyElim (fun j ↦ (hineq_cd j).contDiffAt)
      (coord0_hasLICQ P.obj x) hkkt hd_cone
    linarith
  exact ⟨P, x, lam, d, hobj_cd, hineq_cd, coord0_hasLICQ P.obj x, hkkt, hssosc, hd_cone, hneg,
    hnot_sosc, hnot_min⟩

/-- **Positive inequality-constrained second-order necessity witness**:
$\min \{ (x_0 - 1)^2 + (x_1 - 1)^2 \mid x_0 + x_1 - 1 = 0,\ x_0 \ge 0,\ x_1 \ge 0 \}$
at $x = (1/2, 1/2)$ satisfies LICQ, KKT, local optimality, and nonnegative Lagrangian second
derivative on `kktCriticalCone`. -/
theorem exists_ineq_localMin_licq_secondOrder_necessity_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)) (μ : Fin 1 → ℝ) (lam : Fin 2 → ℝ),
      ContDiff ℝ 2 P.obj ∧ (∀ i, ContDiff ℝ 2 (P.eqCon i)) ∧
      (∀ j, ContDiff ℝ 2 (P.ineqCon j)) ∧ P.IsFeasible x ∧ P.HasLICQ x ∧
      IsLocalMinOn P.obj P.feasibleSet x ∧ P.IsKKTPoint x μ lam ∧
      ∀ d ∈ P.kktCriticalCone x lam, 0 ≤ P.lagrangianSecondDeriv x μ lam d d := by
  let P : NonlinearProgram R2 (Fin 1) (Fin 2) :=
    ⟨fun y ↦ (y 0 - 1) ^ 2 + (y 1 - 1) ^ 2, fun _ y ↦ y 0 + y 1 - 1, fun j y ↦ y j⟩
  let x : R2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let μ : Fin 1 → ℝ := fun _ ↦ -1; let lam : Fin 2 → ℝ := 0
  have hx0 : x 0 = 1 / 2 := rfl; have hx1 : x 1 = 1 / 2 := rfl
  have hobj_cd : ContDiff ℝ 2 P.obj :=
    (((proj2 0).contDiff.sub contDiff_const).pow 2).add
      (((proj2 1).contDiff.sub contDiff_const).pow 2)
  have heq_cd : ∀ i : Fin 1, ContDiff ℝ 2 (P.eqCon i) :=
    fun _ ↦ ((proj2 0).contDiff.add (proj2 1).contDiff).sub contDiff_const
  have hineq_cd : ∀ j : Fin 2, ContDiff ℝ 2 (P.ineqCon j) := fun j ↦ (proj2 j).contDiff
  have hfeas : P.IsFeasible x := ⟨fun _ ↦ by change x 0 + x 1 - 1 = 0; rw [hx0, hx1]; norm_num,
    fun j ↦ by
      fin_cases j
      · change 0 ≤ x 0; rw [hx0]; norm_num
      · change 0 ≤ x 1; rw [hx1]; norm_num⟩
  have heq_d : fderiv ℝ (P.eqCon 0) x = proj2 0 + proj2 1 :=
    (((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).sub_const (1 : ℝ)).fderiv
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]; intro dmu dlam hzero hsum
    have hact_empty : ∀ j : Fin 2, j ∉ P.activeSet x := fun j hm ↦ by
      rw [P.mem_activeSet_iff] at hm; fin_cases j <;> norm_num [P, x] at hm
    have hdlam0 : dlam = 0 := funext fun j ↦ hzero j (hact_empty j)
    simp only [hdlam0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, heq_d] at hsum
    have hμ0 : dmu 0 = 0 := by
      simpa [proj2_apply] using
        congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single 0 (1 : ℝ))) hsum
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, hdlam0⟩
  have hmin : IsLocalMinOn P.obj P.feasibleSet x := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun y hy ↦ ?_
    have hy01 : y 0 + y 1 = 1 := by
      linarith [((P.isFeasible_iff y).1 hy).1 0]
    change (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 ≤ (y 0 - 1) ^ 2 + (y 1 - 1) ^ 2
    rw [hx0, hx1]; nlinarith [sq_nonneg (y 0 - 1 / 2)]
  have hkkt : P.IsKKTPoint x μ lam := by
    refine ⟨hfeas, fun _ ↦ le_rfl, fun _ ↦ by simp [lam], ?_⟩
    have hf_d : fderiv ℝ P.obj x = (-1 : ℝ) • proj2 0 + (-1 : ℝ) • proj2 1 := by
      have h0 : HasFDerivAt (fun y : R2 ↦ (y 0 - 1) ^ 2) ((2 * (x 0 - 1)) • proj2 0) x := by
        simpa [pow_one, mul_comm] using ((proj2 0).hasFDerivAt.sub_const 1).pow 2
      have h1 : HasFDerivAt (fun y : R2 ↦ (y 1 - 1) ^ 2) ((2 * (x 1 - 1)) • proj2 1) x := by
        simpa [pow_one, mul_comm] using ((proj2 1).hasFDerivAt.sub_const 1).pow 2
      rw [(h0.fun_add h1).fderiv, hx0, hx1]; ext v; simp; ring
    rw [hf_d, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, heq_d]
    ext v; simp [μ, lam]
  exact ⟨P, x, μ, lam, hobj_cd, heq_cd, hineq_cd, hfeas, hlicq, hmin, hkkt, fun _ hd ↦
    P.lagrangianSecondDeriv_nonneg_on_kktCriticalCone_of_isLocalMinOn_hasLICQ hmin
      hobj_cd.contDiffAt (fun i ↦ (heq_cd i).contDiffAt) (fun j ↦ (hineq_cd j).contDiffAt)
      hlicq hkkt hd⟩

end Witnesses

end Optimization
