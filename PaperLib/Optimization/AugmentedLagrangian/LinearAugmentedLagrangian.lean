/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linearly Constrained Convex Optimization, Augmented Lagrangians, and Tikhonov Regularization

General Hilbert-space and finite-dimensional theory of linearly constrained convex optimization
$\min_{x \in E} f(x)$ subject to $A x = b$ for a continuous linear operator `A : E →L[ℝ] F`,
target `b : F`, objective `f : E → ℝ`, and penalty parameter `ρ : ℝ`:

1. **Core definitions & API**: `linearFeasibleSet`, `linearConstrainedMinSet`,
   `linearLagrangian`, `linearAugLagrangian`, and `IsLinearAugLagSaddle`, with `_def`, `_iff`,
   and feasibility reduction lemmas.
2. **Saddle-point structure & KKT equivalences**: feasibility, constrained optimality, invariance
   over `linearConstrainedMinSet` and across dual multipliers with identical `A.adjoint`,
   subdifferential and differentiable KKT equivalences via `TauCeti.subdifferential (innerₗ E)`,
   Lagrangian nonnegativity and exact penalty characterization for `0 < ρ`, augmented Lagrangian
   gradient formula, smooth gradient error bound via `TauCeti.HasLipschitzGrad`, composite
   subdifferential optimality, and Tikhonov strong convexity.
3. **Minimum-norm solution & Tikhonov regularization**: existence and uniqueness of the
   minimum-norm solution on `linearConstrainedMinSet`, Hilbert-space existence and uniqueness of
   the Tikhonov-regularized augmented Lagrangian minimizer `tikhonovAugLagMin` with quadratic
   growth, and finite-dimensional convergence `tikhonovAugLagMin ... ε → x*` as `ε → 0⁺`.
4. **Finite-dimensional range/kernel splitting & coercivity**: positive coercivity of
   `A ∘ A.adjoint` on `LinearMap.range A.toLinearMap`, and orthogonal range/kernel multiplier
   projection `orthogonalProjection_range_add_ker_adjoint`.
5. **Non-vacuity & sharpness witnesses**: positive and negative saddle-point witnesses on
   `EuclideanSpace ℝ (Fin 2)` plus a `ρ = 0` sharpness witness.

## Main declarations

* `Optimization.linearFeasibleSet`, `Optimization.linearConstrainedMinSet`,
  `Optimization.linearLagrangian`, `Optimization.linearAugLagrangian`,
  `Optimization.IsLinearAugLagSaddle`.
* `Optimization.IsLinearAugLagSaddle.feasible`,
  `Optimization.IsLinearAugLagSaddle.mem_linearConstrainedMinSet`,
  `Optimization.IsLinearAugLagSaddle.of_mem_linearConstrainedMinSet`,
  `Optimization.IsLinearAugLagSaddle.of_adjoint_eq`,
  `Optimization.isLinearAugLagSaddle_iff_mem_subdifferential`,
  `Optimization.isLinearAugLagSaddle_iff_grad_eq`,
  `Optimization.IsLinearAugLagSaddle.linearLagrangian_sub_nonneg`,
  `Optimization.IsLinearAugLagSaddle.half_rho_norm_sq_le_linearAugLagrangian_sub`,
  `Optimization.linearAugLagrangian_isMinOn_iff_mem_linearConstrainedMinSet`,
  `Optimization.hasGradientAt_linearAugLagrangian`,
  `Optimization.norm_grad_sub_sq_le_two_mul_linearAugLagrangian_sub`,
  `Optimization.isMinOn_add_iff_neg_grad_mem_subdifferential`,
  `Optimization.strongConvexOn_linearAugLagrangian_add_tikhonov`.
* `Optimization.existsUnique_minNorm_linearConstrainedMinSet`,
  `Optimization.existsUnique_isMinOn_tikhonovAugLagrangian`,
  `Optimization.tikhonovAugLagMin`, `Optimization.tikhonovAugLagMin_spec`,
  `Optimization.tikhonovAugLagMin_unique`,
  `Optimization.half_eps_norm_sub_sq_le_tikhonovAugLagrangian_sub`,
  `Optimization.tendsto_tikhonovAugLagMin_zero`.
* `Optimization.exists_pos_coercive_comp_adjoint_on_range`,
  `Optimization.orthogonalProjection_range_add_ker_adjoint`.
* `Optimization.exists_isLinearAugLagSaddle_and_not_fin2`,
  `Optimization.exists_linearAugLagrangian_isMinOn_not_mem_zero_rho_fin2`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Core definitions and basic API -/

section CoreDefs

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Linear equality feasible set `{x : E | A x = b}`. -/
def linearFeasibleSet (A : E →L[ℝ] F) (b : F) : Set E :=
  {x : E | A x = b}

/-- Definitional formula for `Optimization.linearFeasibleSet`. -/
theorem linearFeasibleSet_def (A : E →L[ℝ] F) (b : F) :
    linearFeasibleSet A b = {x : E | A x = b} :=
  rfl

/-- Membership characterization for `Optimization.linearFeasibleSet`. -/
@[simp, grind =]
theorem mem_linearFeasibleSet_iff {A : E →L[ℝ] F} {b : F} {x : E} :
    x ∈ linearFeasibleSet A b ↔ A x = b :=
  Iff.rfl

/-- Set of global minimizers of `f : E → ℝ` over `linearFeasibleSet A b`. -/
def linearConstrainedMinSet (f : E → ℝ) (A : E →L[ℝ] F) (b : F) : Set E :=
  {x ∈ linearFeasibleSet A b | ∀ y ∈ linearFeasibleSet A b, f x ≤ f y}

/-- Definitional formula for `Optimization.linearConstrainedMinSet`. -/
theorem linearConstrainedMinSet_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) :
    linearConstrainedMinSet f A b =
      {x ∈ linearFeasibleSet A b | ∀ y ∈ linearFeasibleSet A b, f x ≤ f y} :=
  rfl

/-- Membership characterization for `Optimization.linearConstrainedMinSet`. -/
@[simp, grind =]
theorem mem_linearConstrainedMinSet_iff {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {x : E} :
    x ∈ linearConstrainedMinSet f A b ↔ A x = b ∧ ∀ y : E, A y = b → f x ≤ f y :=
  Iff.rfl

/-- Ordinary Lagrangian `f x + ⟪lam, A x - b⟫_ℝ` for the linearly constrained program
`min {f x | A x = b}`. -/
def linearLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) (lam : F) : ℝ :=
  f x + ⟪lam, A x - b⟫_ℝ

/-- Definitional formula for `Optimization.linearLagrangian`. -/
theorem linearLagrangian_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) (lam : F) :
    linearLagrangian f A b x lam = f x + ⟪lam, A x - b⟫_ℝ :=
  rfl

/-- At a feasible point `A x = b`, `linearLagrangian` equals `f x`. -/
theorem linearLagrangian_of_feasible {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {x : E}
    (hx : A x = b) (lam : F) :
    linearLagrangian f A b x lam = f x := by
  simp [linearLagrangian_def, hx]

/-- `ρ`-augmented Lagrangian `f x + ⟪lam, A x - b⟫_ℝ + (ρ / 2) * ‖A x - b‖ ^ 2`. -/
def linearAugLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (x : E) (lam : F) : ℝ :=
  f x + ⟪lam, A x - b⟫_ℝ + (ρ / 2) * ‖A x - b‖ ^ 2

/-- Definitional formula for `Optimization.linearAugLagrangian`. -/
theorem linearAugLagrangian_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (x : E) (lam : F) :
    linearAugLagrangian f A b ρ x lam = f x + ⟪lam, A x - b⟫_ℝ + (ρ / 2) * ‖A x - b‖ ^ 2 :=
  rfl

/-- At a feasible point `A x = b`, `linearAugLagrangian` equals `f x`. -/
theorem linearAugLagrangian_of_feasible {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {x : E}
    (hx : A x = b) (ρ : ℝ) (lam : F) :
    linearAugLagrangian f A b ρ x lam = f x := by
  simp [linearAugLagrangian_def, hx]

/-- Decomposition of `linearAugLagrangian` as `linearLagrangian` plus the quadratic penalty. -/
theorem linearAugLagrangian_eq_linearLagrangian_add (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (ρ : ℝ)
    (x : E) (lam : F) :
    linearAugLagrangian f A b ρ x lam =
      linearLagrangian f A b x lam + (ρ / 2) * ‖A x - b‖ ^ 2 :=
  rfl

/-- Augmented Lagrangian saddle-point condition: `(x, lam)` maximizes `lam' ↦ L_ρ(x, lam')` and
minimizes `x' ↦ L_ρ(x', lam)`. -/
def IsLinearAugLagSaddle (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (x : E) (lam : F) : Prop :=
  (∀ lam' : F, linearAugLagrangian f A b ρ x lam' ≤ linearAugLagrangian f A b ρ x lam) ∧
    (∀ x' : E, linearAugLagrangian f A b ρ x lam ≤ linearAugLagrangian f A b ρ x' lam)

/-- Definitional formula for `Optimization.IsLinearAugLagSaddle`. -/
theorem isLinearAugLagSaddle_def (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (x : E) (lam : F) :
    IsLinearAugLagSaddle f A b ρ x lam =
      ((∀ lam' : F, linearAugLagrangian f A b ρ x lam' ≤ linearAugLagrangian f A b ρ x lam) ∧
        (∀ x' : E, linearAugLagrangian f A b ρ x lam ≤ linearAugLagrangian f A b ρ x' lam)) :=
  rfl

/-- Equivalence characterization for `Optimization.IsLinearAugLagSaddle`. -/
@[simp, grind =]
theorem isLinearAugLagSaddle_iff {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {ρ : ℝ} {x : E} {lam : F} :
    IsLinearAugLagSaddle f A b ρ x lam ↔
      (∀ lam' : F, linearAugLagrangian f A b ρ x lam' ≤ linearAugLagrangian f A b ρ x lam) ∧
        (∀ x' : E, linearAugLagrangian f A b ρ x lam ≤ linearAugLagrangian f A b ρ x' lam) :=
  Iff.rfl

/-- Every augmented Lagrangian saddle point `(xStar, lamStar)` is primal feasible: `A xStar = b`. -/
theorem IsLinearAugLagSaddle.feasible {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {ρ : ℝ}
    {xStar : E} {lamStar : F} (h : IsLinearAugLagSaddle f A b ρ xStar lamStar) :
    A xStar = b := by
  have hdual := h.1 (lamStar + (A xStar - b))
  simp only [linearAugLagrangian_def, inner_add_left, real_inner_self_eq_norm_sq] at hdual
  have hsq : ‖A xStar - b‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Every augmented Lagrangian saddle point `(xStar, lamStar)` gives a constrained minimizer
`xStar ∈ linearConstrainedMinSet f A b`. -/
theorem IsLinearAugLagSaddle.mem_linearConstrainedMinSet {f : E → ℝ} {A : E →L[ℝ] F} {b : F}
    {ρ : ℝ} {xStar : E} {lamStar : F} (h : IsLinearAugLagSaddle f A b ρ xStar lamStar) :
    xStar ∈ linearConstrainedMinSet f A b := by
  refine ⟨h.feasible, fun y hy ↦ ?_⟩
  have hprimal := h.2 y
  rwa [linearAugLagrangian_of_feasible h.feasible, linearAugLagrangian_of_feasible hy] at hprimal

/-- Saddle-point invariance over optimal primal solutions: if `(x₁, lamStar)` is a saddle point
and `x₂ ∈ linearConstrainedMinSet f A b`, then `(x₂, lamStar)` is also a saddle point. -/
theorem IsLinearAugLagSaddle.of_mem_linearConstrainedMinSet {f : E → ℝ} {A : E →L[ℝ] F} {b : F}
    {ρ : ℝ} {x₁ x₂ : E} {lamStar : F} (h : IsLinearAugLagSaddle f A b ρ x₁ lamStar)
    (hx₂ : x₂ ∈ linearConstrainedMinSet f A b) :
    IsLinearAugLagSaddle f A b ρ x₂ lamStar := by
  have hfeq : f x₂ = f x₁ :=
    le_antisymm (hx₂.2 x₁ h.feasible) (h.mem_linearConstrainedMinSet.2 x₂ hx₂.1)
  refine ⟨fun lam' ↦ ?_, fun x' ↦ ?_⟩
  · rw [linearAugLagrangian_of_feasible hx₂.1, linearAugLagrangian_of_feasible hx₂.1]
  · rw [linearAugLagrangian_of_feasible hx₂.1, hfeq,
      ← linearAugLagrangian_of_feasible (f := f) h.feasible ρ lamStar]
    exact h.2 x'

private lemma convexOn_linearAugLagrangian {f : E → ℝ} (A : E →L[ℝ] F) (b : F) {ρ : ℝ}
    (hf : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ) (lam : F) :
    ConvexOn ℝ univ (fun x : E ↦ linearAugLagrangian f A b ρ x lam) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  have haff : A (a • x + c • y) - b = a • (A x - b) + c • (A y - b) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc
      a • A x + c • A y - b = a • A x + c • A y - (a + c) • b := by rw [hac, one_smul]
      _ = a • A x - a • b + (c • A y - c • b) := by rw [add_smul]; abel
  have hf_le := hf.2 (mem_univ x) (mem_univ y) ha hc hac
  have hsq_conv : ConvexOn ℝ univ (fun u : F ↦ ‖u‖ ^ 2) := by
    have hsc : StrongConvexOn univ (2 : ℝ) (fun u : F ↦ ‖u‖ ^ 2) :=
      strongConvexOn_iff_convex.mpr (by simpa using convexOn_const (0 : ℝ) convex_univ)
    exact hsc.convexOn (fun r ↦ by positivity)
  have hnorm := hsq_conv.2 (mem_univ (A x - b)) (mem_univ (A y - b)) ha hc hac
  simp only [linearAugLagrangian_def, smul_eq_mul] at hf_le hnorm ⊢
  rw [haff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ ρ / 2 by linarith)]

private lemma continuous_linearAugLagrangian {f : E → ℝ} (A : E →L[ℝ] F) (b : F) (ρ : ℝ)
    (lam : F) (hcont : Continuous f) :
    Continuous fun x : E ↦ linearAugLagrangian f A b ρ x lam := by
  have heq : (fun x : E ↦ linearAugLagrangian f A b ρ x lam) =
      fun x : E ↦ f x + ⟪lam, A x - b⟫_ℝ + (ρ / 2) * ‖A x - b‖ ^ 2 :=
    funext fun x ↦ linearAugLagrangian_def f A b ρ x lam
  rw [heq]
  fun_prop

/-- **Tikhonov strong convexity of the augmented Lagrangian**: for convex `f`, `0 ≤ ρ`, and any
`ε : ℝ`, `x ↦ L_ρ(x, lam) + (ε / 2) * ‖x‖ ^ 2` is `ε`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_linearAugLagrangian_add_tikhonov {f : E → ℝ} (A : E →L[ℝ] F) (b : F)
    {ρ : ℝ} (hf : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ) (lam : F) (ε : ℝ) :
    StrongConvexOn univ ε (fun x : E ↦ linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : E ↦ linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2 -
      ε / 2 * ‖x‖ ^ 2) = fun x : E ↦ linearAugLagrangian f A b ρ x lam := by
    ext x; ring
  rw [heq]
  exact convexOn_linearAugLagrangian A b hf hρ lam

end CoreDefs

/-! ### 2. Saddle-point structure, KKT equivalences, and gradient calculus -/

section SaddleAndKKT

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
private lemma mem_subdifferential_innerₗ_coe_iff {f : E → ℝ} {x v : E} :
    v ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x ↔
      ∀ y : E, f x + ⟪v, y - x⟫_ℝ ≤ f y := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Saddle-point invariance across dual multipliers with identical `A.adjoint`: if `(xStar, lam₁)`
is a saddle point and `A.adjoint lam₂ = A.adjoint lam₁`, then `(xStar, lam₂)` is a saddle point. -/
theorem IsLinearAugLagSaddle.of_adjoint_eq {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {ρ : ℝ}
    {xStar : E} {lam₁ lam₂ : F} (h : IsLinearAugLagSaddle f A b ρ xStar lam₁)
    (hadj : A.adjoint lam₂ = A.adjoint lam₁) :
    IsLinearAugLagSaddle f A b ρ xStar lam₂ := by
  have hfeas := h.feasible
  refine ⟨fun lam' ↦ ?_, fun x' ↦ ?_⟩
  · rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_of_feasible hfeas]
  · have hinner : ⟪lam₂, A x' - b⟫_ℝ = ⟪lam₁, A x' - b⟫_ℝ := by
      rw [← hfeas, ← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hadj,
        ContinuousLinearMap.adjoint_inner_left]
    have hprimal := h.2 x'
    rwa [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_def, ← hinner,
      ← linearAugLagrangian_def,
      ← linearAugLagrangian_of_feasible (f := f) hfeas ρ lam₂] at hprimal

/-- **Subdifferential KKT equivalence** for convex `f` and `0 ≤ ρ`: `(xStar, lamStar)` is an
augmented Lagrangian saddle point iff `A xStar = b` and
`-(A.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) xStar`. -/
theorem isLinearAugLagSaddle_iff_mem_subdifferential {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {ρ : ℝ}
    (hf : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ) {xStar : E} {lamStar : F} :
    IsLinearAugLagSaddle f A b ρ xStar lamStar ↔
      A xStar = b ∧
        -(A.adjoint lamStar) ∈
          TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) xStar := by
  rw [mem_subdifferential_innerₗ_coe_iff]
  constructor
  · intro h
    have hfeas := h.feasible
    refine ⟨hfeas, fun y ↦ ?_⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        f xStar + ⟪-(A.adjoint lamStar), y - xStar⟫_ℝ ≤
          f y + (t * ρ / 2) * ‖A (y - xStar)‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set xt : E := (1 - t) • xStar + t • y
      have hprimal := h.2 xt
      rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_def] at hprimal
      have hconv := hf.2 (mem_univ xStar) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      have hres : A xt - b = t • A (y - xStar) := by
        dsimp only [xt]
        rw [map_add, map_smul, map_smul, map_sub, hfeas, sub_smul, one_smul, smul_sub]
        abel
      rw [hres, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow,
        ← ContinuousLinearMap.adjoint_inner_left] at hprimal
      rw [inner_neg_left]
      have hmul : t * (f xStar - ⟪A.adjoint lamStar, y - xStar⟫_ℝ) ≤
          t * (f y + (t * ρ / 2) * ‖A (y - xStar)‖ ^ 2) := by
        nlinarith [hprimal, hconv]
      exact le_of_mul_le_mul_left hmul ht.1
    have hlim : Tendsto (fun t : ℝ ↦ f y + (t * ρ / 2) * ‖A (y - xStar)‖ ^ 2) (𝓝[>] 0)
        (𝓝 (f y + (0 * ρ / 2) * ‖A (y - xStar)‖ ^ 2)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    simpa only [zero_mul, zero_div, add_zero] using ge_of_tendsto hlim hev
  · rintro ⟨hfeas, hsub⟩
    refine ⟨fun lam' ↦ ?_, fun x' ↦ ?_⟩
    · rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_of_feasible hfeas]
    · rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_def]
      have hsub' := hsub x'
      rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub, hfeas] at hsub'
      have hpen : 0 ≤ (ρ / 2) * ‖A x' - b‖ ^ 2 := by positivity
      linarith

/-- **Differentiable KKT equivalence** for convex `f` with gradient `g` and `0 ≤ ρ`:
`(xStar, lamStar)` is an augmented Lagrangian saddle point iff `A xStar = b` and
`g xStar + A.adjoint lamStar = 0`. -/
theorem isLinearAugLagSaddle_iff_grad_eq {f : E → ℝ} {g : E → E} {A : E →L[ℝ] F} {b : F} {ρ : ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x : E, HasGradientAt f (g x) x) (hρ : 0 ≤ ρ)
    {xStar : E} {lamStar : F} :
    IsLinearAugLagSaddle f A b ρ xStar lamStar ↔
      A xStar = b ∧ g xStar + A.adjoint lamStar = 0 := by
  rw [isLinearAugLagSaddle_iff_mem_subdifferential hf hρ, mem_subdifferential_innerₗ_coe_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hsub
    have hmin : IsMinOn (fun z : E ↦ f z + ⟪A.adjoint lamStar, z⟫_ℝ) univ xStar :=
      isMinOn_univ_iff.mpr fun z ↦ by
        have hz := hsub z
        rw [inner_neg_left, inner_sub_right] at hz
        linarith
    have hconv_add : ConvexOn ℝ univ (fun z : E ↦ f z + ⟪A.adjoint lamStar, z⟫_ℝ) := by
      refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
      have hf_le := hf.2 (mem_univ x) (mem_univ y) ha hc hac
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right] at hf_le ⊢
      linarith
    exact (isMinOn_iff_gradient_eq_zero_of_convexOn hconv_add
      (g := fun z ↦ g z + A.adjoint lamStar) (fun z ↦ by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      have hlin : HasFDerivAt (fun w : E ↦ ⟪A.adjoint lamStar, w⟫_ℝ)
          (innerSL ℝ (A.adjoint lamStar)) z :=
        (innerSL ℝ (A.adjoint lamStar)).hasFDerivAt
      simpa only [map_add] using
        (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z)).fun_add hlin) xStar).mp hmin
  · intro hstat y
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hg z)).mp hf xStar (mem_univ xStar) y (mem_univ y)
    have hneg : -(A.adjoint lamStar) = g xStar := by
      have := congrArg (fun v : E ↦ v - A.adjoint lamStar) hstat
      simpa [add_sub_cancel_right] using this.symm
    rwa [hneg]

/-- At an augmented Lagrangian saddle point `(xStar, lamStar)` with convex `f` and `0 ≤ ρ`,
the ordinary Lagrangian gap `L(x, lamStar) - L(xStar, lamStar)` is nonnegative. -/
theorem IsLinearAugLagSaddle.linearLagrangian_sub_nonneg {f : E → ℝ} {A : E →L[ℝ] F} {b : F}
    {ρ : ℝ} (hf : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ) {xStar : E} {lamStar : F}
    (h : IsLinearAugLagSaddle f A b ρ xStar lamStar) (x : E) :
    0 ≤ linearLagrangian f A b x lamStar - linearLagrangian f A b xStar lamStar := by
  obtain ⟨hfeas, hsub⟩ := (isLinearAugLagSaddle_iff_mem_subdifferential hf hρ).mp h
  have hle := mem_subdifferential_innerₗ_coe_iff.mp hsub x
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub, hfeas] at hle
  rw [linearLagrangian_of_feasible hfeas, linearLagrangian_def]
  linarith

/-- At an augmented Lagrangian saddle point `(xStar, lamStar)` with convex `f` and `0 ≤ ρ`,
the quadratic feasibility penalty bounds the augmented Lagrangian gap from below:
`(ρ / 2) * ‖A x - b‖ ^ 2 ≤ L_ρ(x, lamStar) - L_ρ(xStar, lamStar)`. -/
theorem IsLinearAugLagSaddle.half_rho_norm_sq_le_linearAugLagrangian_sub {f : E → ℝ}
    {A : E →L[ℝ] F} {b : F} {ρ : ℝ} (hf : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ)
    {xStar : E} {lamStar : F} (h : IsLinearAugLagSaddle f A b ρ xStar lamStar) (x : E) :
    (ρ / 2) * ‖A x - b‖ ^ 2 ≤
      linearAugLagrangian f A b ρ x lamStar - linearAugLagrangian f A b ρ xStar lamStar := by
  have hgap := h.linearLagrangian_sub_nonneg hf hρ x
  rw [linearLagrangian_of_feasible h.feasible] at hgap
  rw [linearAugLagrangian_eq_linearLagrangian_add, linearAugLagrangian_of_feasible h.feasible]
  linarith

/-- **Exact penalty equivalence (`0 < ρ`)**: at an augmented Lagrangian saddle point
`(xStar, lamStar)` of a convex program, `x` globally minimizes `L_ρ(·, lamStar)` on `Set.univ`
if and only if `x ∈ linearConstrainedMinSet f A b`. -/
theorem linearAugLagrangian_isMinOn_iff_mem_linearConstrainedMinSet {f : E → ℝ} {A : E →L[ℝ] F}
    {b : F} {ρ : ℝ} (hf : ConvexOn ℝ univ f) (hρ : 0 < ρ) {xStar : E} {lamStar : F}
    (h : IsLinearAugLagSaddle f A b ρ xStar lamStar) {x : E} :
    IsMinOn (fun z : E ↦ linearAugLagrangian f A b ρ z lamStar) univ x ↔
      x ∈ linearConstrainedMinSet f A b := by
  constructor
  · intro hmin
    have hpen := h.half_rho_norm_sq_le_linearAugLagrangian_sub hf hρ.le x
    have hle : linearAugLagrangian f A b ρ x lamStar ≤
        linearAugLagrangian f A b ρ xStar lamStar := hmin (mem_univ xStar)
    have hsq0 : ‖A x - b‖ ^ 2 ≤ 0 := by nlinarith
    have hfeas : A x = b :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
    refine ⟨hfeas, fun y hy ↦ ?_⟩
    have hmy : linearAugLagrangian f A b ρ x lamStar ≤
        linearAugLagrangian f A b ρ y lamStar := hmin (mem_univ y)
    rwa [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_of_feasible hy] at hmy
  · intro hx
    have hs := h.of_mem_linearConstrainedMinSet hx
    exact fun y _ ↦ hs.2 y

/-- Gradient formula for the augmented Lagrangian `z ↦ L_ρ(z, lam)` at `x`:
`g x + A.adjoint lam + ρ • A.adjoint (A x - b)`. -/
theorem hasGradientAt_linearAugLagrangian {f : E → ℝ} {g : E → E} {A : E →L[ℝ] F} {b : F}
    {ρ : ℝ} {x : E} (hg : HasGradientAt f (g x) x) (lam : F) :
    HasGradientAt (fun z : E ↦ linearAugLagrangian f A b ρ z lam)
      (g x + A.adjoint lam + ρ • A.adjoint (A x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt f (innerSL ℝ (g x)) x := hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have haff : HasFDerivAt (fun z : E ↦ A z - b) A x := A.hasFDerivAt.sub_const b
  have h2 : HasFDerivAt (fun z : E ↦ ⟪lam, A z - b⟫_ℝ) (innerSL ℝ (A.adjoint lam)) x := by
    have hc := (innerSL ℝ lam).hasFDerivAt.comp x haff
    refine hc.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  have h3 : HasFDerivAt (fun z : E ↦ (ρ / 2) * ‖A z - b‖ ^ 2)
      (innerSL ℝ (ρ • A.adjoint (A x - b))) x := by
    have hnorm := (hasStrictFDerivAt_norm_sq (A x - b)).hasFDerivAt.comp x haff
    have hsmul := hnorm.const_smul (ρ / 2)
    refine hsmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  simpa only [linearAugLagrangian_def, map_add] using (h1.fun_add h2).fun_add h3

/-- **Smooth gradient error bound** at an augmented Lagrangian saddle point `(xStar, lamStar)` for
convex `f` with `L`-Lipschitz gradient `g` and `0 ≤ ρ`:
`‖g x - g xStar‖ ^ 2 ≤ 2 * L * (L_ρ(x, lamStar) - L_ρ(xStar, lamStar) - (ρ / 2) * ‖A x - b‖ ^ 2)`.
-/
theorem norm_grad_sub_sq_le_two_mul_linearAugLagrangian_sub {L ρ : ℝ} {f : E → ℝ} {g : E → E}
    {A : E →L[ℝ] F} {b : F} (hf : ConvexOn ℝ univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hρ : 0 ≤ ρ) {xStar : E} {lamStar : F} (h : IsLinearAugLagSaddle f A b ρ xStar lamStar)
    (x : E) :
    ‖g x - g xStar‖ ^ 2 ≤
      2 * L * (linearAugLagrangian f A b ρ x lamStar - linearAugLagrangian f A b ρ xStar lamStar -
        (ρ / 2) * ‖A x - b‖ ^ 2) := by
  have hg : ∀ z : E, HasGradientAt f (g z) z := fun z ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hLip.hasFDerivAt z)
  obtain ⟨hfeas, hstat⟩ := (isLinearAugLagSaddle_iff_grad_eq hf hg hρ).mp h
  let φ : E → ℝ := fun z ↦ linearLagrangian f A b z lamStar
  let gφ : E → E := fun z ↦ g z + A.adjoint lamStar
  have hφ_lip : TauCeti.HasLipschitzGrad L φ gφ := by
    refine ⟨hLip.nonneg, fun z ↦ ?_, fun u v ↦ ?_⟩
    · have hlin : HasFDerivAt (fun w : E ↦ ⟪lamStar, A w - b⟫_ℝ)
          (innerSL ℝ (A.adjoint lamStar)) z := by
        have hc := (innerSL ℝ lamStar).hasFDerivAt.comp z (A.hasFDerivAt.sub_const b)
        refine hc.congr_fderiv ?_
        ext w
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          ContinuousLinearMap.adjoint_inner_left]
      simpa only [φ, gφ, linearLagrangian_def, map_add] using (hLip.hasFDerivAt z).fun_add hlin
    · simpa only [gφ, add_sub_add_right_eq_sub] using hLip.lipschitz u v
  have hφ_min : IsMinOn φ univ xStar := isMinOn_univ_iff.mpr fun z ↦ by
    have hnn := h.linearLagrangian_sub_nonneg hf hρ z
    dsimp only [φ]
    linarith
  have hsb := hφ_lip.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min x
  have hgdiff : g x - g xStar = gφ x := by
    have hneg : -g xStar = A.adjoint lamStar := by
      have := congrArg (fun v : E ↦ v - g xStar) hstat
      simpa [add_sub_cancel_left] using this.symm
    dsimp only [gφ]
    rw [← hneg, sub_eq_add_neg]
  have hval : φ x - φ xStar =
      linearAugLagrangian f A b ρ x lamStar - linearAugLagrangian f A b ρ xStar lamStar -
        (ρ / 2) * ‖A x - b‖ ^ 2 := by
    dsimp only [φ]
    rw [linearAugLagrangian_eq_linearLagrangian_add, linearAugLagrangian_of_feasible hfeas,
      linearLagrangian_of_feasible hfeas]
    ring
  rwa [hgdiff, ← hval]

/-- **Composite subdifferential optimality**: for globally convex `f` and `q` where `q` has
gradient `gq` everywhere, `z` globally minimizes `f + q` iff
`-gq z ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) z`. -/
theorem isMinOn_add_iff_neg_grad_mem_subdifferential {f q : E → ℝ} {gq : E → E}
    (hf : ConvexOn ℝ univ f) (hq : ConvexOn ℝ univ q) (hgq : ∀ x : E, HasGradientAt q (gq x) x)
    (z : E) :
    IsMinOn (fun x : E ↦ f x + q x) univ z ↔
      -gq z ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) z := by
  rw [mem_subdifferential_innerₗ_coe_iff]
  constructor
  · intro hmin y
    have hq_line : HasDerivAt (fun t : ℝ ↦ q (z + t • (y - z))) ⟪gq z, y - z⟫_ℝ 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
      have hqz : HasFDerivAt q (innerSL ℝ (gq z)) (z + (0 : ℝ) • (y - z)) := by
        simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgq z)
      simpa only [Function.comp_def, innerSL_apply_apply] using hqz.comp_hasDerivAt (0 : ℝ) hpath
    have hslope : Tendsto (fun t : ℝ ↦ (q (z + t • (y - z)) - q z) / t) (𝓝[>] 0)
        (𝓝 ⟪gq z, y - z⟫_ℝ) := by
      have hs := hq_line.tendsto_slope_zero_right
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using hs
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f z - f y ≤ (q (z + t • (y - z)) - q z) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : z + t • (y - z) = (1 - t) • z + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hm : f z + q z ≤ f ((1 - t) • z + t • y) + q (z + t • (y - z)) := by
        rw [← hcomb]
        exact hmin (mem_univ (z + t • (y - z)))
      have hconv := hf.2 (mem_univ z) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      rw [le_div_iff₀ ht.1]
      nlinarith
    have hlim := ge_of_tendsto hslope hev
    rw [inner_neg_left]
    linarith
  · intro hsub
    refine isMinOn_univ_iff.mpr fun y ↦ ?_
    have hf_le := hsub y
    have hq_le := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hgq x)).mp hq z (mem_univ z) y (mem_univ y)
    rw [inner_neg_left] at hf_le
    linarith

end SaddleAndKKT

/-! ### 3. Minimum-norm solution and Tikhonov regularization -/

section MinNormAndTikhonov

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Existence and uniqueness of the minimum-norm constrained minimizer**: for continuous convex
`f` on a real Hilbert space `E` with nonempty `linearConstrainedMinSet f A b`, there exists a
unique `xStar ∈ linearConstrainedMinSet f A b` minimizing `‖·‖` over
`linearConstrainedMinSet f A b`. -/
theorem existsUnique_minNorm_linearConstrainedMinSet {f : E → ℝ} {A : E →L[ℝ] F} {b : F}
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f)
    (hne : (linearConstrainedMinSet f A b).Nonempty) :
    ∃! xStar : E, xStar ∈ linearConstrainedMinSet f A b ∧
      IsMinOn norm (linearConstrainedMinSet f A b) xStar := by
  let S : Set E := linearConstrainedMinSet f A b
  have hS_closed : IsClosed S := by
    have hfeas_closed : IsClosed (linearFeasibleSet A b) :=
      isClosed_eq A.continuous continuous_const
    have hopt_closed : IsClosed {x : E | ∀ y ∈ linearFeasibleSet A b, f x ≤ f y} := by
      rw [show {x : E | ∀ y ∈ linearFeasibleSet A b, f x ≤ f y} =
          ⋂ y ∈ linearFeasibleSet A b, {x : E | f x ≤ f y} by ext x; simp]
      exact isClosed_biInter fun y _ ↦ isClosed_le hcont continuous_const
    exact hfeas_closed.inter hopt_closed
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a c ha hc hac
    refine ⟨?_, fun z hz ↦ ?_⟩
    · change A (a • x + c • y) = b
      rw [map_add, map_smul, map_smul, hx.1, hy.1, ← add_smul, hac, one_smul]
    · have hle := hf.2 (mem_univ x) (mem_univ y) ha hc hac
      simp only [smul_eq_mul] at hle
      have hxz : a * f x ≤ a * f z := mul_le_mul_of_nonneg_left (hx.2 z hz) ha
      have hyz : c * f y ≤ c * f z := mul_le_mul_of_nonneg_left (hy.2 z hz) hc
      have hsum : a * f z + c * f z = f z := by rw [← add_mul, hac, one_mul]
      linarith
  obtain ⟨xStar, hxStar, hnorm_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hS_closed.isComplete hS_conv (0 : E)
  have hxStar_min : IsMinOn norm S xStar := isMinOn_iff.mpr fun y hy ↦ by
    have hbdd : BddBelow (range fun w : S ↦ ‖(0 : E) - (w : E)‖) :=
      ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    have hle : ⨅ w : S, ‖(0 : E) - (w : E)‖ ≤ ‖(0 : E) - y‖ :=
      ciInf_le hbdd (⟨y, hy⟩ : S)
    rw [← hnorm_eq] at hle
    simpa only [zero_sub, norm_neg] using hle
  refine ⟨xStar, ⟨hxStar, hxStar_min⟩, fun y ⟨hyS, hymin⟩ ↦ ?_⟩
  by_contra hne_xy
  have hmid : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ S :=
    hS_conv hxStar hyS (by positivity) (by positivity) (by norm_num)
  have hneq_norm : ‖xStar‖ = ‖y‖ := le_antisymm (hxStar_min hyS) (hymin hxStar)
  have hpara := parallelogram_law_with_norm ℝ xStar y
  rw [← hneq_norm] at hpara
  have hmid_le : ‖xStar‖ ≤ ‖(1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y‖ := hxStar_min hmid
  have htwo : 2 * ‖xStar‖ ≤ ‖xStar + y‖ := by
    have hsm : ‖(1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y‖ = (1 / 2 : ℝ) * ‖xStar + y‖ := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hpos : 0 < ‖xStar - y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne_xy)))
  have hsq : (2 * ‖xStar‖) ^ 2 ≤ ‖xStar + y‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr htwo
  nlinarith

/-- **Existence and uniqueness of the Tikhonov-regularized augmented Lagrangian minimizer** on
any real Hilbert space `E`, for convex continuous `f`, `0 ≤ ρ`, and `0 < ε`. -/
theorem existsUnique_isMinOn_tikhonovAugLagrangian {f : E → ℝ} (A : E →L[ℝ] F) (b : F)
    {ρ ε : ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (lam : F) :
    ∃! xStar : E,
      IsMinOn (fun x : E ↦ linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2) univ xStar := by
  let G : E → ℝ := fun x ↦ linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2
  have hG_sc : StrongConvexOn univ ε G :=
    strongConvexOn_linearAugLagrangian_add_tikhonov A b hf hρ lam ε
  have hG_cont : Continuous G :=
    (continuous_linearAugLagrangian A b ρ lam hcont).add
      (continuous_const.mul (continuous_norm.pow 2))
  have hψ_prop : TauCeti.IsProper (fun _ : E ↦ (0 : EReal)) :=
    TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩
  have hψ_conv : Convex ℝ {p : E × ℝ | (0 : EReal) ≤ p.2} := by
    intro p hp q hq a c ha hc _
    simp only [Set.mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    positivity
  have hdom : {x : E | (0 : EReal) ≠ ⊤} = univ := by ext x; simp
  obtain ⟨xStar, ⟨_, hxStar_min⟩, hxStar_uniq⟩ :=
    TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ
      (by simp) hψ_prop lowerSemicontinuous_const hψ_conv hε hG_sc
      hG_cont.continuousOn.lowerSemicontinuousOn
  have hcomp_eq : TauCeti.compositeObj G (fun _ : E ↦ (0 : EReal)) = G := by
    ext x
    simp [TauCeti.compositeObj_def]
  rw [hdom, hcomp_eq] at hxStar_min
  refine ⟨xStar, hxStar_min, fun y hy ↦ hxStar_uniq y ⟨EReal.coe_ne_top 0, ?_⟩⟩
  rwa [hdom, hcomp_eq]

/-- Unique global minimizer of the Tikhonov-regularized augmented Lagrangian
`x ↦ L_ρ(x, lam) + (ε / 2) * ‖x‖ ^ 2` when one exists (and `0` otherwise). -/
def tikhonovAugLagMin (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (lam : F) (ε : ℝ) : E := by
  classical
  exact if h : ∃ xStar : E,
      IsMinOn (fun x : E ↦ linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2) univ xStar
    then h.choose
    else 0

/-- Defining specification of `Optimization.tikhonovAugLagMin` under convexity, continuity,
`0 ≤ ρ`, and `0 < ε`. -/
theorem tikhonovAugLagMin_spec {f : E → ℝ} (A : E →L[ℝ] F) (b : F) {ρ ε : ℝ}
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (hρ : 0 ≤ ρ) (hε : 0 < ε) (lam : F) :
    IsMinOn (fun x : E ↦ linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2) univ
      (tikhonovAugLagMin f A b ρ lam ε) := by
  classical
  have hex : ∃ xStar : E,
      IsMinOn (fun x : E ↦ linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2) univ xStar :=
    (existsUnique_isMinOn_tikhonovAugLagrangian A b hf hcont hρ hε lam).exists
  have hval : tikhonovAugLagMin f A b ρ lam ε = hex.choose := by
    rw [tikhonovAugLagMin]
    split_ifs with h
    · rfl
    · exact absurd hex h
  rw [hval]
  exact hex.choose_spec

/-- Uniqueness characterization of `Optimization.tikhonovAugLagMin`. -/
theorem tikhonovAugLagMin_unique {f : E → ℝ} (A : E →L[ℝ] F) (b : F) {ρ ε : ℝ}
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (hρ : 0 ≤ ρ) (hε : 0 < ε) (lam : F)
    {x : E}
    (hx : IsMinOn (fun z : E ↦ linearAugLagrangian f A b ρ z lam + (ε / 2) * ‖z‖ ^ 2) univ x) :
    x = tikhonovAugLagMin f A b ρ lam ε :=
  (existsUnique_isMinOn_tikhonovAugLagrangian A b hf hcont hρ hε lam).unique hx
    (tikhonovAugLagMin_spec A b hf hcont hρ hε lam)

/-- Quadratic strong-convexity growth bound around `tikhonovAugLagMin`:
`(ε / 2) * ‖x - x_ε‖ ^ 2 ≤ (L_ρ(x, lam) + (ε / 2) * ‖x‖ ^ 2) -
(L_ρ(x_ε, lam) + (ε / 2) * ‖x_ε‖ ^ 2)`. -/
theorem half_eps_norm_sub_sq_le_tikhonovAugLagrangian_sub {f : E → ℝ} (A : E →L[ℝ] F) (b : F)
    {ρ ε : ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (lam : F) (x : E) :
    (ε / 2) * ‖x - tikhonovAugLagMin f A b ρ lam ε‖ ^ 2 ≤
      (linearAugLagrangian f A b ρ x lam + (ε / 2) * ‖x‖ ^ 2) -
        (linearAugLagrangian f A b ρ (tikhonovAugLagMin f A b ρ lam ε) lam +
          (ε / 2) * ‖tikhonovAugLagMin f A b ρ lam ε‖ ^ 2) :=
  (strongConvexOn_linearAugLagrangian_add_tikhonov A b hf hρ lam ε).half_mul_norm_sub_sq_le_of_isMin
    (tikhonovAugLagMin_spec A b hf hcont hρ hε lam) x

/-- **Tikhonov selection of the minimum-norm constrained solution** in finite dimensions: if
`0 < ρ`, `(xStar, lamInf)` is a saddle point of `L_ρ`, and `xStar` minimizes `‖·‖` on
`linearConstrainedMinSet f A b`, then `tikhonovAugLagMin f A b ρ lamInf ε → xStar` as `ε → 0⁺`. -/
theorem tendsto_tikhonovAugLagMin_zero [FiniteDimensional ℝ E] [CompleteSpace F] {f : E → ℝ}
    {A : E →L[ℝ] F} {b : F} {ρ : ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (hρ : 0 < ρ)
    {xStar : E} {lamInf : F} (hsaddle : IsLinearAugLagSaddle f A b ρ xStar lamInf)
    (hminNorm : IsMinOn norm (linearConstrainedMinSet f A b) xStar) :
    Tendsto (fun ε : ℝ ↦ tikhonovAugLagMin f A b ρ lamInf ε) (𝓝[>] 0) (𝓝 xStar) := by
  let xEps : ℝ → E := fun ε ↦ tikhonovAugLagMin f A b ρ lamInf ε
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖xEps ε‖ ≤ ‖xStar‖ := fun ε hε ↦ by
    have hmin : linearAugLagrangian f A b ρ (xEps ε) lamInf + (ε / 2) * ‖xEps ε‖ ^ 2 ≤
        linearAugLagrangian f A b ρ xStar lamInf + (ε / 2) * ‖xStar‖ ^ 2 :=
      tikhonovAugLagMin_spec A b hf hcont hρ.le hε lamInf (mem_univ xStar)
    have hL : linearAugLagrangian f A b ρ xStar lamInf ≤
        linearAugLagrangian f A b ρ (xEps ε) lamInf := hsaddle.2 (xEps ε)
    have hsq : ‖xEps ε‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hval_le : ∀ ε : ℝ, 0 < ε →
      linearAugLagrangian f A b ρ (xEps ε) lamInf ≤
        linearAugLagrangian f A b ρ xStar lamInf + (ε / 2) * ‖xStar‖ ^ 2 := fun ε hε ↦ by
    have hmin : linearAugLagrangian f A b ρ (xEps ε) lamInf + (ε / 2) * ‖xEps ε‖ ^ 2 ≤
        linearAugLagrangian f A b ρ xStar lamInf + (ε / 2) * ‖xStar‖ ^ 2 :=
      tikhonovAugLagMin_spec A b hf hcont hρ.le hε lamInf (mem_univ xStar)
    have hnn : 0 ≤ (ε / 2) * ‖xEps ε‖ ^ 2 := by positivity
    linarith
  have hcontL : Continuous fun x : E ↦ linearAugLagrangian f A b ρ x lamInf :=
    continuous_linearAugLagrangian A b ρ lamInf hcont
  have hK : IsCompact (Metric.closedBall (0 : E) ‖xStar‖) := isCompact_closedBall 0 ‖xStar‖
  have hmemK : ∀ᶠ ε : ℝ in 𝓝[>] 0, xEps ε ∈ Metric.closedBall (0 : E) ‖xStar‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le ε hε
  refine hK.tendsto_nhds_of_unique_mapClusterPt hmemK fun z hzK hz ↦ ?_
  have hz_norm : ‖z‖ ≤ ‖xStar‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hzK
  have hz_L_le : linearAugLagrangian f A b ρ z lamInf ≤
      linearAugLagrangian f A b ρ xStar lamInf := by
    have hL_cluster : ClusterPt (linearAugLagrangian f A b ρ z lamInf)
        (map (fun ε ↦ linearAugLagrangian f A b ρ (xEps ε) lamInf) (𝓝[>] 0)) := by
      have hm := hz.map (f := fun x : E ↦ linearAugLagrangian f A b ρ x lamInf)
        hcontL.continuousAt tendsto_map
      simpa only [Filter.map_map, Function.comp_def] using hm
    have hlim_rhs : Tendsto (fun ε : ℝ ↦ linearAugLagrangian f A b ρ xStar lamInf +
        (ε / 2) * ‖xStar‖ ^ 2) (𝓝[>] 0) (𝓝 (linearAugLagrangian f A b ρ xStar lamInf)) := by
      have hc : Continuous fun ε : ℝ ↦ linearAugLagrangian f A b ρ xStar lamInf +
          (ε / 2) * ‖xStar‖ ^ 2 := by fun_prop
      have ht : Tendsto (fun ε : ℝ ↦ linearAugLagrangian f A b ρ xStar lamInf +
          (ε / 2) * ‖xStar‖ ^ 2) (𝓝[>] 0)
          (𝓝 (linearAugLagrangian f A b ρ xStar lamInf + (0 / 2) * ‖xStar‖ ^ 2)) :=
        hc.continuousWithinAt
      simpa only [zero_div, zero_mul, add_zero] using ht
    have hle_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        linearAugLagrangian f A b ρ (xEps ε) lamInf ≤
          linearAugLagrangian f A b ρ xStar lamInf + (ε / 2) * ‖xStar‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hval_le ε hε
    rw [clusterPt_iff_nonempty] at hL_cluster
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (linearAugLagrangian f A b ρ z lamInf -
        linearAugLagrangian f A b ρ xStar lamInf) / 2
    have hδ : 0 < δ := by positivity
    have hU : Ioi (linearAugLagrangian f A b ρ z lamInf - δ) ∈
        𝓝 (linearAugLagrangian f A b ρ z lamInf) := Ioi_mem_nhds (by linarith)
    have hV : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        linearAugLagrangian f A b ρ xStar lamInf + (ε / 2) * ‖xStar‖ ^ 2 <
          linearAugLagrangian f A b ρ z lamInf - δ :=
      hlim_rhs.eventually (Iio_mem_nhds (by dsimp only [δ]; linarith))
    have hcomb : Iio (linearAugLagrangian f A b ρ z lamInf - δ) ∈
        map (fun ε ↦ linearAugLagrangian f A b ρ (xEps ε) lamInf) (𝓝[>] 0) := by
      rw [mem_map]
      filter_upwards [hle_ev, hV] with ε h1 h2
      exact h1.trans_lt h2
    obtain ⟨w, hw1, hw2⟩ := hL_cluster hU hcomb
    have h1 : w < linearAugLagrangian f A b ρ z lamInf - δ := hw2
    have h2 : linearAugLagrangian f A b ρ z lamInf - δ < w := hw1
    linarith
  have hz_minL : IsMinOn (fun x : E ↦ linearAugLagrangian f A b ρ x lamInf) univ z := fun y _ ↦
    hz_L_le.trans (hsaddle.2 y)
  have hz_mem : z ∈ linearConstrainedMinSet f A b :=
    (linearAugLagrangian_isMinOn_iff_mem_linearConstrainedMinSet hf hρ hsaddle).mp hz_minL
  have hz_minNorm : IsMinOn norm (linearConstrainedMinSet f A b) z := fun y hy ↦
    hz_norm.trans (hminNorm hy)
  exact (existsUnique_minNorm_linearConstrainedMinSet hf hcont
    ⟨xStar, hsaddle.mem_linearConstrainedMinSet⟩).unique
    ⟨hz_mem, hz_minNorm⟩ ⟨hsaddle.mem_linearConstrainedMinSet, hminNorm⟩

end MinNormAndTikhonov

/-! ### 4. Finite-dimensional range/kernel splitting and coercivity -/

section FiniteDimRangeKernel

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Coercivity of `A ∘ A.adjoint` on `LinearMap.range A.toLinearMap`** in finite dimensions:
there exists `σ > 0` such that `σ * ‖u‖ ^ 2 ≤ ⟪A (A.adjoint u), u⟫_ℝ` and
`σ * ‖u‖ ≤ ‖A (A.adjoint u)‖` for every `u ∈ LinearMap.range A.toLinearMap`. -/
theorem exists_pos_coercive_comp_adjoint_on_range (A : E →L[ℝ] F) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ u ∈ LinearMap.range A.toLinearMap,
      σ * ‖u‖ ^ 2 ≤ ⟪A (A.adjoint u), u⟫_ℝ ∧ σ * ‖u‖ ≤ ‖A (A.adjoint u)‖ := by
  let R : Submodule ℝ F := LinearMap.range A.toLinearMap
  have hker : ∀ u ∈ R, A.adjoint u = 0 → u = 0 := fun u hu h0 ↦ by
    have horth : u ∈ Rᗮ := by
      have heq : Rᗮ = LinearMap.ker A.adjoint.toLinearMap := ContinuousLinearMap.orthogonal_range A
      rw [heq]
      exact h0
    exact (Submodule.inner_left_of_mem_orthogonal hu horth |> inner_self_eq_zero.mp)
  let S : Set F := (R : Set F) ∩ Metric.sphere (0 : F) 1
  by_cases hSne : S.Nonempty
  · have hS_comp : IsCompact S :=
      (isCompact_sphere (0 : F) 1).of_isClosed_subset
        ((Submodule.isClosed_of_finiteDimensional R).inter Metric.isClosed_sphere)
        inter_subset_right
    have hcont : Continuous fun u : F ↦ ‖A.adjoint u‖ ^ 2 :=
      (A.adjoint.continuous.norm).pow 2
    obtain ⟨u₀, ⟨hu₀R, hu₀S⟩, hu₀min⟩ := hS_comp.exists_isMinOn hSne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀S
      norm_num at hu₀S
    have hσ : 0 < ‖A.adjoint u₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu₀_ne (hker u₀ hu₀R h0))
    refine ⟨‖A.adjoint u₀‖ ^ 2, hσ, fun u hu ↦ ?_⟩
    have hquad : ‖A.adjoint u₀‖ ^ 2 * ‖u‖ ^ 2 ≤ ⟪A (A.adjoint u), u⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let v : F := ‖u‖⁻¹ • u
        have hvS : v ∈ S := by
          refine ⟨R.smul_mem _ hu, ?_⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
        have hminv : ‖A.adjoint u₀‖ ^ 2 ≤ ‖A.adjoint v‖ ^ 2 := hu₀min hvS
        have hscale : ‖A.adjoint v‖ ^ 2 = (‖u‖ ^ 2)⁻¹ * ‖A.adjoint u‖ ^ 2 := by
          dsimp only [v]
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow, inv_pow]
        rw [hscale] at hminv
        have hmul := mul_le_mul_of_nonneg_right hminv (sq_nonneg ‖u‖)
        rwa [mul_comm ((‖u‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hnpos).ne',
          mul_one] at hmul
    refine ⟨hquad, ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hcs : ‖A.adjoint u₀‖ ^ 2 * ‖u‖ ^ 2 ≤ ‖A (A.adjoint u)‖ * ‖u‖ :=
        hquad.trans (real_inner_le_norm (A (A.adjoint u)) u)
      exact le_of_mul_le_mul_right (by nlinarith : (‖A.adjoint u₀‖ ^ 2 * ‖u‖) * ‖u‖ ≤
        ‖A (A.adjoint u)‖ * ‖u‖) hnpos
  · refine ⟨1, one_pos, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := by
      by_contra hne
      have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
      refine hSne ⟨‖u‖⁻¹ • u, R.smul_mem _ hu, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
    simp [hu0]

/-- **Orthogonal range/kernel multiplier splitting** in finite dimensions: projecting `lam` onto
`range A` and `lam₀` onto `ker A†` produces
`lamInf := (range A).starProjection lam + (ker A†).starProjection lam₀` satisfying
`A.adjoint lamInf = A.adjoint lam` and `lam₀ - lamInf ∈ LinearMap.range A.toLinearMap`. -/
theorem orthogonalProjection_range_add_ker_adjoint (A : E →L[ℝ] F) (lam lam₀ : F) :
    let lamInf : F :=
      (LinearMap.range A.toLinearMap).starProjection lam +
        (LinearMap.ker A.adjoint.toLinearMap).starProjection lam₀
    A.adjoint lamInf = A.adjoint lam ∧ lam₀ - lamInf ∈ LinearMap.range A.toLinearMap := by
  dsimp only
  have hker_eq : LinearMap.ker A.adjoint.toLinearMap = (LinearMap.range A.toLinearMap)ᗮ :=
    (ContinuousLinearMap.orthogonal_range A).symm
  have h1 : A.adjoint ((LinearMap.ker A.adjoint.toLinearMap).starProjection lam₀) = 0 :=
    LinearMap.mem_ker.mp ((LinearMap.ker A.adjoint.toLinearMap).starProjection_apply_mem lam₀)
  have h2 : A.adjoint (lam - (LinearMap.range A.toLinearMap).starProjection lam) = 0 := by
    have hmem : lam - (LinearMap.range A.toLinearMap).starProjection lam ∈
        LinearMap.ker A.adjoint.toLinearMap := by
      rw [hker_eq]
      exact Submodule.sub_starProjection_mem_orthogonal lam
    exact LinearMap.mem_ker.mp hmem
  constructor
  · rw [map_add, h1, add_zero]
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  · have hsub_mem : lam₀ - (LinearMap.ker A.adjoint.toLinearMap).starProjection lam₀ ∈
        LinearMap.range A.toLinearMap := by
      have horth : lam₀ - (LinearMap.ker A.adjoint.toLinearMap).starProjection lam₀ ∈
          (LinearMap.range A.toLinearMap)ᗮᗮ := by
        rw [← hker_eq]
        exact Submodule.sub_starProjection_mem_orthogonal lam₀
      rwa [Submodule.orthogonal_orthogonal] at horth
    have hr_mem : (LinearMap.range A.toLinearMap).starProjection lam ∈
        LinearMap.range A.toLinearMap :=
      (LinearMap.range A.toLinearMap).starProjection_apply_mem lam
    have hrew :
        lam₀ - ((LinearMap.range A.toLinearMap).starProjection lam +
          (LinearMap.ker A.adjoint.toLinearMap).starProjection lam₀) =
          (lam₀ - (LinearMap.ker A.adjoint.toLinearMap).starProjection lam₀) -
            (LinearMap.range A.toLinearMap).starProjection lam := by
      abel
    rw [hrew]
    exact (LinearMap.range A.toLinearMap).sub_mem hsub_mem hr_mem

end FiniteDimRangeKernel

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive and negative augmented Lagrangian saddle-point witnesses** on the nontrivial space
`EuclideanSpace ℝ (Fin 2)`: for `f(x) = (x 1) ^ 2`, `A(x) = x 0`, `b = 1`, `ρ = 1`, `((1, 0), 0)`
is a saddle point whereas the infeasible point `(0, 0)` is not. -/
theorem exists_isLinearAugLagSaddle_and_not_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 1) ^ 2
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsLinearAugLagSaddle f A 1 1 xStar 0 ∧ ¬ IsLinearAugLagSaddle f A 1 1 0 0 := by
  dsimp only
  have hfeas : EuclideanSpace.proj (0 : Fin 2) (WithLp.toLp 2 ![1, 0]) = (1 : ℝ) := rfl
  refine ⟨⟨fun lam' ↦ ?_, fun x' ↦ ?_⟩, fun hbad ↦ ?_⟩
  · rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_of_feasible hfeas]
  · rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_def]
    have hx1 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : ℝ) := rfl
    rw [hx1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inner_zero_left, add_zero]
    positivity
  · have h0 : EuclideanSpace.proj (0 : Fin 2) (0 : EuclideanSpace ℝ (Fin 2)) = (1 : ℝ) :=
      hbad.feasible
    simp at h0

/-- **Sharpness witness for `0 < ρ` in
`linearAugLagrangian_isMinOn_iff_mem_linearConstrainedMinSet`** on `EuclideanSpace ℝ (Fin 2)`:
at `ρ = 0`, `((1, 0), 0)` is a saddle point and `(0, 0)` globally minimizes `x ↦ L_0(x, 0)`,
yet `(0, 0) ∉ linearConstrainedMinSet f A 1`. -/
theorem exists_linearAugLagrangian_isMinOn_not_mem_zero_rho_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 1) ^ 2
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsLinearAugLagSaddle f A 1 0 xStar 0 ∧
      IsMinOn (fun x ↦ linearAugLagrangian f A 1 0 x 0) univ 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ linearConstrainedMinSet f A 1 := by
  dsimp only
  have hfeas : EuclideanSpace.proj (0 : Fin 2) (WithLp.toLp 2 ![1, 0]) = (1 : ℝ) := rfl
  refine ⟨⟨fun lam' ↦ ?_, fun x' ↦ ?_⟩, fun x' _ ↦ ?_, fun hmem ↦ ?_⟩
  · rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_of_feasible hfeas]
  · rw [linearAugLagrangian_of_feasible hfeas, linearAugLagrangian_def]
    have hx1 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : ℝ) := rfl
    rw [hx1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inner_zero_left, add_zero,
      zero_div, zero_mul]
    exact sq_nonneg _
  · simp only [linearAugLagrangian_def, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, inner_zero_left, add_zero, zero_div, zero_mul]
    exact sq_nonneg _
  · have h0 : EuclideanSpace.proj (0 : Fin 2) (0 : EuclideanSpace ℝ (Fin 2)) = (1 : ℝ) := hmem.1
    simp at h0

end Witnesses

end Optimization

end
