module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hilbert-Space Tikhonov Regularization, Variational Optimality, and Stability

This module develops Tikhonov regularization for bounded linear operators `L : H →L[ℝ] K` between
real Hilbert spaces `H` and `K` via Lax--Milgram coercivity
(`TauCeti.Analysis.InnerProductSpace.LaxMilgram`).
For target data `y : K`, prior/reference point `F : H`, and regularization parameter `β : ℝ`, the
Tikhonov functional is
\[
  J_\beta(u) = \|L u - y\|^2 + \beta \|u - F\|^2.
\]
For `0 < β`, the associated symmetric bilinear form
`B_\beta(u, v) = ⟪L u, L v⟫_ℝ + β * ⟪u, v⟫_ℝ` is `β`-coercive on `H`, yielding a unique global
minimizer `u_β = L.tikhonovMinimizer hβ y F` characterized equivalently by the first-order
variational equation, the Hilbert-space adjoint normal equation
`L† (L u_β) + β • u_β = L† y + β • F`, and an exact quadratic excess identity
`J_\beta(u) - J_\beta(u_β) = ‖L (u - u_β)‖ ^ 2 + β * ‖u - u_β‖ ^ 2`.

We extend the minimization theory to closed affine subspaces `u₀ + W` (`[CompleteSpace W]`) by
lifting through the isometric restriction `L.comp W.subtypeL`, establish Lipschitz stability in
`(y, F)` and discrepancy bounds relative to any exact solution `L u* = y`, transfer Carleman-type
linear and Hölder conditional stability estimates along an observation map `ι : H →ₗ[ℝ] X` to
explicit error bounds and `Filter.Tendsto` convergence as `β → 0⁺` (and noisy data `δ → 0`),
prove quantitative convergence for bounded-below operators, and provide a concrete nontrivial
rank-one coordinate-projection witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ContinuousLinearMap.tikhonovFunctional`: the regularized quadratic functional
  `‖L u - y‖ ^ 2 + β * ‖u - F‖ ^ 2`.
* `ContinuousLinearMap.tikhonovBilin`: the continuous symmetric bilinear form
  `(u, v) ↦ ⟪L u, L v⟫_ℝ + β * ⟪u, v⟫_ℝ`, with coercivity
  `ContinuousLinearMap.isCoercive_tikhonovBilin`.
* `ContinuousLinearMap.tikhonovMinimizer`: unique global minimizer for `0 < β` via Lax--Milgram,
  with variational equation (`tikhonovMinimizer_variational`), adjoint normal equation
  (`tikhonovMinimizer_normal_eq`), exact quadratic excess identity
  (`tikhonovFunctional_sub_tikhonovMinimizer`), global optimality (`isLeast_tikhonovFunctional`,
  `tikhonovFunctional_lt_of_ne_tikhonovMinimizer`, `existsUnique_forall_le_tikhonovFunctional`),
  and homogeneous (`y = 0`) specialization.
* `ContinuousLinearMap.tikhonovMinimizerOn`: unique minimizer over a closed affine subspace
  `u₀ + W` (`[CompleteSpace W]`), with membership (`tikhonovMinimizerOn_sub_mem`), variational
  equation on `W` (`tikhonovMinimizerOn_variational`), exact quadratic excess
  (`tikhonovFunctional_sub_tikhonovMinimizerOn`), and strict uniqueness on `{u | u - u₀ ∈ W}`.
* `ContinuousLinearMap.tikhonovMinimizer_data_stability`,
  `ContinuousLinearMap.norm_tikhonovMinimizer_sub_le_of_eq_data`,
  `ContinuousLinearMap.norm_apply_tikhonovMinimizer_sub_le`,
  `ContinuousLinearMap.norm_tikhonovMinimizer_sub_prior_le`,
  `ContinuousLinearMap.norm_tikhonovMinimizer_sub_le`: data stability and exact-solution
  discrepancy bounds.
* `ContinuousLinearMap.norm_map_tikhonovMinimizer_sub_le_of_carleman`,
  `ContinuousLinearMap.norm_map_tikhonovMinimizer_sub_le_of_holder`,
  `ContinuousLinearMap.tendsto_norm_map_tikhonovMinimizer_sub_of_holder`,
  `ContinuousLinearMap.tendsto_norm_map_tikhonovMinimizer_sub_of_holder_noisy`,
  `ContinuousLinearMap.norm_tikhonovMinimizer_sub_le_of_bounded_below`,
  `ContinuousLinearMap.tendsto_tikhonovMinimizer_of_bounded_below`: Carleman/Hölder conditional
  stability transfer and bounded-below convergence as `β → 0⁺`.
* `ContinuousLinearMap.fstProjFinTwo`,
  `ContinuousLinearMap.tikhonovMinimizer_fstProjFinTwo_apply`,
  `ContinuousLinearMap.exists_nontrivial_tikhonovMinimizer_finTwo`: concrete rank-one witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Kirill V. Golubnichiy, Tianyang Wang, Andrey V. Nikitin, *An Evaluation of novel method of
  Ill-Posed Problem for the Black-Scholes Equation solution*, arXiv:2011.09136 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### Tikhonov functional and coercive bilinear form -/

section Functional

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The Hilbert-space Tikhonov functional
`J_β(u) = ‖L u - y‖ ^ 2 + β * ‖u - F‖ ^ 2` for a bounded linear operator `L : H →L[ℝ] K`,
target datum `y : K`, prior vector `F : H`, and regularization weight `β : ℝ`. -/
def tikhonovFunctional (L : H →L[ℝ] K) (y : K) (F : H) (β : ℝ) (u : H) : ℝ :=
  ‖L u - y‖ ^ 2 + β * ‖u - F‖ ^ 2

/-- Definitional formula for `ContinuousLinearMap.tikhonovFunctional`. -/
theorem tikhonovFunctional_def (L : H →L[ℝ] K) (y : K) (F : H) (β : ℝ) (u : H) :
    L.tikhonovFunctional y F β u = ‖L u - y‖ ^ 2 + β * ‖u - F‖ ^ 2 := rfl

@[simp, grind =]
theorem tikhonovFunctional_zero_param (L : H →L[ℝ] K) (y : K) (F u : H) :
    L.tikhonovFunctional y F 0 u = ‖L u - y‖ ^ 2 := by
  simp [tikhonovFunctional_def]

@[simp, grind =]
theorem tikhonovFunctional_self (L : H →L[ℝ] K) (y : K) (F : H) (β : ℝ) :
    L.tikhonovFunctional y F β F = ‖L F - y‖ ^ 2 := by
  simp [tikhonovFunctional_def]

@[simp, grind =]
theorem tikhonovFunctional_zero_op (y : K) (F : H) (β : ℝ) (u : H) :
    (0 : H →L[ℝ] K).tikhonovFunctional y F β u = ‖y‖ ^ 2 + β * ‖u - F‖ ^ 2 := by
  simp [tikhonovFunctional_def]

/-- For a nonnegative regularization parameter `0 ≤ β`, the Tikhonov functional is nonnegative. -/
theorem tikhonovFunctional_nonneg (L : H →L[ℝ] K) (y : K) (F : H) {β : ℝ} (hβ : 0 ≤ β) (u : H) :
    0 ≤ L.tikhonovFunctional y F β u := by
  rw [tikhonovFunctional_def]
  positivity

/-- The continuous bilinear form `B_β(u, v) = ⟪L u, L v⟫_ℝ + β * ⟪u, v⟫_ℝ` associated with the
Tikhonov functional for `L : H →L[ℝ] K` and regularization parameter `β : ℝ`. -/
def tikhonovBilin (L : H →L[ℝ] K) (β : ℝ) : H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : H ↦ ⟪L u, L v⟫_ℝ + β * ⟪u, v⟫_ℝ)
      (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left, inner_add_left]; ring)
      (fun c u v ↦ by
        rw [map_smul, real_inner_smul_left, real_inner_smul_left]
        simp only [smul_eq_mul]
        ring)
      (fun u v₁ v₂ ↦ by rw [map_add, inner_add_right, inner_add_right]; ring)
      (fun c u v ↦ by
        rw [map_smul, real_inner_smul_right, real_inner_smul_right]
        simp only [smul_eq_mul]
        ring))
    (‖L‖ ^ 2 + |β|) fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      have h1 : |⟪L u, L v⟫_ℝ| ≤ ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by
        calc |⟪L u, L v⟫_ℝ| ≤ ‖L u‖ * ‖L v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖L‖ * ‖u‖) * (‖L‖ * ‖v‖) :=
              mul_le_mul (L.le_opNorm u) (L.le_opNorm v) (norm_nonneg _) (by positivity)
          _ = ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      have h2 : |β * ⟪u, v⟫_ℝ| ≤ |β| * ‖u‖ * ‖v‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg β)
      calc |⟪L u, L v⟫_ℝ + β * ⟪u, v⟫_ℝ|
          ≤ |⟪L u, L v⟫_ℝ| + |β * ⟪u, v⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖L‖ ^ 2 * ‖u‖ * ‖v‖ + |β| * ‖u‖ * ‖v‖ := add_le_add h1 h2
        _ = (‖L‖ ^ 2 + |β|) * ‖u‖ * ‖v‖ := by ring

@[simp, grind =]
theorem tikhonovBilin_apply (L : H →L[ℝ] K) (β : ℝ) (u v : H) :
    L.tikhonovBilin β u v = ⟪L u, L v⟫_ℝ + β * ⟪u, v⟫_ℝ := rfl

/-- The Tikhonov bilinear form is symmetric. -/
theorem tikhonovBilin_symm (L : H →L[ℝ] K) (β : ℝ) (u v : H) :
    L.tikhonovBilin β u v = L.tikhonovBilin β v u := by
  simp only [tikhonovBilin_apply, real_inner_comm]

/-- For every `0 < β`, the Tikhonov bilinear form `L.tikhonovBilin β` is `β`-coercive. -/
theorem isCoercive_tikhonovBilin (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) :
    IsCoercive (L.tikhonovBilin β) := by
  refine ⟨β, hβ, fun u ↦ ?_⟩
  rw [tikhonovBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖L u‖]

/-- Exact quadratic excess identity for a vector `u₀` satisfying the Tikhonov variational equation
against a displacement `u - u₀`. -/
private lemma tikhonovFunctional_sub_of_orth (L : H →L[ℝ] K) (y : K) (F : H) (β : ℝ) {u₀ u : H}
    (horth : ⟪L u₀ - y, L (u - u₀)⟫_ℝ + β * ⟪u₀ - F, u - u₀⟫_ℝ = 0) :
    L.tikhonovFunctional y F β u - L.tikhonovFunctional y F β u₀ =
      ‖L (u - u₀)‖ ^ 2 + β * ‖u - u₀‖ ^ 2 := by
  have h1 : ‖L u - y‖ ^ 2 =
      ‖L u₀ - y‖ ^ 2 + 2 * ⟪L u₀ - y, L (u - u₀)⟫_ℝ + ‖L (u - u₀)‖ ^ 2 := by
    have hsplit : L u - y = (L u₀ - y) + L (u - u₀) := by rw [map_sub]; abel
    rw [hsplit, norm_add_sq_real]
  have h2 : ‖u - F‖ ^ 2 =
      ‖u₀ - F‖ ^ 2 + 2 * ⟪u₀ - F, u - u₀⟫_ℝ + ‖u - u₀‖ ^ 2 := by
    have hsplit : u - F = (u₀ - F) + (u - u₀) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [tikhonovFunctional_def, tikhonovFunctional_def, h1, h2]
  linarith

end Functional

/-! ### Global Tikhonov minimizer, variational equation, and exact quadratic excess -/

section Minimizer

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The unique global minimizer `u_β : H` of `L.tikhonovFunctional y F β` for `0 < β`,
constructed via Lax--Milgram (`IsCoercive.solutionOfFunctional`) for the forcing functional
`v ↦ ⟪y, L v⟫_ℝ + β * ⟪F, v⟫_ℝ`. -/
def tikhonovMinimizer (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (y : K) (F : H) : H :=
  (L.isCoercive_tikhonovBilin hβ).solutionOfFunctional (toSesqForm L y + β • innerSL ℝ F)

/-- Definitional formula for `ContinuousLinearMap.tikhonovMinimizer`. -/
theorem tikhonovMinimizer_def (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (y : K) (F : H) :
    L.tikhonovMinimizer hβ y F =
      (L.isCoercive_tikhonovBilin hβ).solutionOfFunctional
        (toSesqForm L y + β • innerSL ℝ F) := rfl

/-- The Tikhonov minimizer solves the bilinear variational equation
`L.tikhonovBilin β u_β v = ⟪y, L v⟫_ℝ + β * ⟪F, v⟫_ℝ`. -/
theorem tikhonovBilin_tikhonovMinimizer (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (y : K) (F v : H) :
    L.tikhonovBilin β (L.tikhonovMinimizer hβ y F) v = ⟪y, L v⟫_ℝ + β * ⟪F, v⟫_ℝ := by
  rw [tikhonovMinimizer_def, IsCoercive.apply_solutionOfFunctional_eq]
  simp [innerSL_apply_apply]

/-- First-order variational equation for `L.tikhonovMinimizer hβ y F`:
`⟪L u_β - y, L v⟫_ℝ + β * ⟪u_β - F, v⟫_ℝ = 0` for every test vector `v : H`. -/
theorem tikhonovMinimizer_variational (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (y : K) (F v : H) :
    ⟪L (L.tikhonovMinimizer hβ y F) - y, L v⟫_ℝ +
      β * ⟪L.tikhonovMinimizer hβ y F - F, v⟫_ℝ = 0 := by
  have h := L.tikhonovBilin_tikhonovMinimizer hβ y F v
  rw [tikhonovBilin_apply] at h
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- Uniqueness characterization via the first-order variational equation: any `u : H` satisfying
`∀ v, ⟪L u - y, L v⟫_ℝ + β * ⟪u - F, v⟫_ℝ = 0` equals `L.tikhonovMinimizer hβ y F`. -/
theorem eq_tikhonovMinimizer_of_variational (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    {y : K} {F u : H}
    (hu : ∀ v : H, ⟪L u - y, L v⟫_ℝ + β * ⟪u - F, v⟫_ℝ = 0) :
    u = L.tikhonovMinimizer hβ y F := by
  rw [tikhonovMinimizer_def]
  refine (L.isCoercive_tikhonovBilin hβ).eq_solutionOfFunctional fun v ↦ ?_
  rw [tikhonovBilin_apply]
  simp only [add_apply, smul_apply, toSesqForm_apply_coe, comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  have hv := hu v
  rw [inner_sub_left, inner_sub_left] at hv
  linarith

/-- **Exact quadratic excess identity.** For every `u : H` and `0 < β`, setting
`u_β = L.tikhonovMinimizer hβ y F`,
`J_β(u) - J_β(u_β) = ‖L (u - u_β)‖ ^ 2 + β * ‖u - u_β‖ ^ 2`. -/
theorem tikhonovFunctional_sub_tikhonovMinimizer (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y : K) (F u : H) :
    L.tikhonovFunctional y F β u - L.tikhonovFunctional y F β (L.tikhonovMinimizer hβ y F) =
      ‖L (u - L.tikhonovMinimizer hβ y F)‖ ^ 2 + β * ‖u - L.tikhonovMinimizer hβ y F‖ ^ 2 :=
  tikhonovFunctional_sub_of_orth L y F β
    (L.tikhonovMinimizer_variational hβ y F (u - L.tikhonovMinimizer hβ y F))

/-- The Tikhonov minimizer achieves the global minimum of `L.tikhonovFunctional y F β`. -/
theorem tikhonovFunctional_tikhonovMinimizer_le (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y : K) (F u : H) :
    L.tikhonovFunctional y F β (L.tikhonovMinimizer hβ y F) ≤ L.tikhonovFunctional y F β u := by
  have hid := L.tikhonovFunctional_sub_tikhonovMinimizer hβ y F u
  have hnn : 0 ≤ ‖L (u - L.tikhonovMinimizer hβ y F)‖ ^ 2 +
      β * ‖u - L.tikhonovMinimizer hβ y F‖ ^ 2 := by positivity
  linarith

/-- Global `IsLeast` optimality of `L.tikhonovMinimizer hβ y F`. -/
theorem isLeast_tikhonovFunctional (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (y : K) (F : H) :
    IsLeast (Set.range (L.tikhonovFunctional y F β))
      (L.tikhonovFunctional y F β (L.tikhonovMinimizer hβ y F)) := by
  refine ⟨⟨L.tikhonovMinimizer hβ y F, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact L.tikhonovFunctional_tikhonovMinimizer_le hβ y F u

/-- Strict optimality of `L.tikhonovMinimizer hβ y F`: any `u ≠ u_β` strictly increases the
Tikhonov functional. -/
theorem tikhonovFunctional_lt_of_ne_tikhonovMinimizer (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y : K) (F : H) {u : H} (hu : u ≠ L.tikhonovMinimizer hβ y F) :
    L.tikhonovFunctional y F β (L.tikhonovMinimizer hβ y F) < L.tikhonovFunctional y F β u := by
  have hid := L.tikhonovFunctional_sub_tikhonovMinimizer hβ y F u
  have hpos : 0 < ‖u - L.tikhonovMinimizer hβ y F‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
  have hnn : 0 ≤ ‖L (u - L.tikhonovMinimizer hβ y F)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Existence and uniqueness of the global minimizer of `L.tikhonovFunctional y F β` for `0 < β`. -/
theorem existsUnique_forall_le_tikhonovFunctional (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y : K) (F : H) :
    ∃! u : H, ∀ v : H, L.tikhonovFunctional y F β u ≤ L.tikhonovFunctional y F β v := by
  refine ⟨L.tikhonovMinimizer hβ y F, L.tikhonovFunctional_tikhonovMinimizer_le hβ y F,
    fun u hu ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (hu (L.tikhonovMinimizer hβ y F))
    (L.tikhonovFunctional_lt_of_ne_tikhonovMinimizer hβ y F hne)

/-- For the zero operator `L = 0`, the Tikhonov minimizer is the prior vector `F`. -/
@[simp, grind =]
theorem tikhonovMinimizer_zero_op {β : ℝ} (hβ : 0 < β) (y : K) (F : H) :
    (0 : H →L[ℝ] K).tikhonovMinimizer hβ y F = F := by
  symm
  refine eq_tikhonovMinimizer_of_variational (0 : H →L[ℝ] K) hβ fun v ↦ ?_
  simp

/-- Homogeneous (`y = 0`) variational equation:
`⟪L u_β, L v⟫_ℝ + β * ⟪u_β - F, v⟫_ℝ = 0` for all `v : H`. -/
theorem tikhonovMinimizer_zero_data_variational (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (F v : H) :
    ⟪L (L.tikhonovMinimizer hβ 0 F), L v⟫_ℝ +
      β * ⟪L.tikhonovMinimizer hβ 0 F - F, v⟫_ℝ = 0 := by
  simpa only [sub_zero] using L.tikhonovMinimizer_variational hβ 0 F v

/-- Hilbert-space adjoint normal equation for `L.tikhonovMinimizer hβ y F`:
`L† (L u_β) + β • u_β = L† y + β • F`. -/
theorem tikhonovMinimizer_normal_eq [CompleteSpace K] (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y : K) (F : H) :
    L.adjoint (L (L.tikhonovMinimizer hβ y F)) + β • L.tikhonovMinimizer hβ y F =
      L.adjoint y + β • F := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    L.adjoint_inner_left, L.adjoint_inner_left]
  simpa only [tikhonovBilin_apply] using L.tikhonovBilin_tikhonovMinimizer hβ y F v

/-- Converse of the adjoint normal equation: any `u : H` satisfying
`L† (L u) + β • u = L† y + β • F` equals `L.tikhonovMinimizer hβ y F`. -/
theorem eq_tikhonovMinimizer_of_normal_eq [CompleteSpace K] (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    {y : K} {F u : H} (hnorm : L.adjoint (L u) + β • u = L.adjoint y + β • F) :
    u = L.tikhonovMinimizer hβ y F := by
  refine L.eq_tikhonovMinimizer_of_variational hβ fun v ↦ ?_
  have hinner := congrArg (fun w : H ↦ ⟪w, v⟫_ℝ) hnorm
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    L.adjoint_inner_left, L.adjoint_inner_left] at hinner
  rw [inner_sub_left, inner_sub_left, mul_sub]
  linarith

/-- Equivalence between the Hilbert-space adjoint normal equation and
`u = L.tikhonovMinimizer hβ y F` when `K` is complete. -/
theorem tikhonovMinimizer_normal_eq_iff [CompleteSpace K] (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y : K) (F u : H) :
    L.adjoint (L u) + β • u = L.adjoint y + β • F ↔ u = L.tikhonovMinimizer hβ y F :=
  ⟨L.eq_tikhonovMinimizer_of_normal_eq hβ, fun h ↦ h ▸ L.tikhonovMinimizer_normal_eq hβ y F⟩

/-- Homogeneous (`y = 0`) adjoint normal equation:
`L† (L u_β) + β • u_β = β • F`. -/
theorem tikhonovMinimizer_zero_data_normal_eq [CompleteSpace K] (L : H →L[ℝ] K) {β : ℝ}
    (hβ : 0 < β) (F : H) :
    L.adjoint (L (L.tikhonovMinimizer hβ 0 F)) + β • L.tikhonovMinimizer hβ 0 F = β • F := by
  simpa only [map_zero, zero_add] using L.tikhonovMinimizer_normal_eq hβ 0 F

/-- Equivalence between the homogeneous (`y = 0`) adjoint normal equation and
`u = L.tikhonovMinimizer hβ 0 F` when `K` is complete. -/
theorem tikhonovMinimizer_zero_data_normal_eq_iff [CompleteSpace K] (L : H →L[ℝ] K) {β : ℝ}
    (hβ : 0 < β) (F u : H) :
    L.adjoint (L u) + β • u = β • F ↔ u = L.tikhonovMinimizer hβ 0 F := by
  simpa only [map_zero, zero_add] using L.tikhonovMinimizer_normal_eq_iff hβ 0 F u

end Minimizer

/-! ### Minimization over closed affine subspaces -/

section AffineSubspace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The unique minimizer of `L.tikhonovFunctional y F β` over the closed affine subspace
`u₀ + W = {u : H | u - u₀ ∈ W}` for a complete submodule `W : Submodule ℝ H` and `0 < β`. -/
def tikhonovMinimizerOn (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (W : Submodule ℝ H)
    [CompleteSpace W] (u₀ : H) (y : K) (F : H) : H :=
  u₀ + ((L.comp W.subtypeL).tikhonovMinimizer hβ (y - L u₀)
    (W.orthogonalProjectionOnto (F - u₀)) : H)

/-- Definitional formula for `ContinuousLinearMap.tikhonovMinimizerOn`. -/
theorem tikhonovMinimizerOn_def (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (W : Submodule ℝ H)
    [CompleteSpace W] (u₀ : H) (y : K) (F : H) :
    L.tikhonovMinimizerOn hβ W u₀ y F =
      u₀ + ((L.comp W.subtypeL).tikhonovMinimizer hβ (y - L u₀)
        (W.orthogonalProjectionOnto (F - u₀)) : H) := rfl

/-- The affine minimizer lies in the affine subspace `u₀ + W`, i.e. `u_W - u₀ ∈ W`. -/
theorem tikhonovMinimizerOn_sub_mem (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (W : Submodule ℝ H)
    [CompleteSpace W] (u₀ : H) (y : K) (F : H) :
    L.tikhonovMinimizerOn hβ W u₀ y F - u₀ ∈ W := by
  rw [tikhonovMinimizerOn_def, add_sub_cancel_left]
  exact Submodule.coe_mem _

/-- First-order variational equation on `W`: for every test direction `w ∈ W`,
`⟪L u_W - y, L w⟫_ℝ + β * ⟪u_W - F, w⟫_ℝ = 0`. -/
theorem tikhonovMinimizerOn_variational (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) (W : Submodule ℝ H)
    [CompleteSpace W] (u₀ : H) (y : K) (F : H) {w : H} (hw : w ∈ W) :
    ⟪L (L.tikhonovMinimizerOn hβ W u₀ y F) - y, L w⟫_ℝ +
      β * ⟪L.tikhonovMinimizerOn hβ W u₀ y F - F, w⟫_ℝ = 0 := by
  set z : W := (L.comp W.subtypeL).tikhonovMinimizer hβ (y - L u₀)
    (W.orthogonalProjectionOnto (F - u₀))
  have hv := (L.comp W.subtypeL).tikhonovMinimizer_variational hβ (y - L u₀)
    (W.orthogonalProjectionOnto (F - u₀)) ⟨w, hw⟩
  have h1 : (L.comp W.subtypeL) z - (y - L u₀) = L (u₀ + (z : H)) - y := by
    simp only [comp_apply, Submodule.subtypeL_apply, map_add]
    abel
  have h2 : ⟪z - W.orthogonalProjectionOnto (F - u₀), (⟨w, hw⟩ : W)⟫_ℝ =
      ⟪(u₀ + (z : H)) - F, w⟫_ℝ := by
    rw [inner_sub_left, W.coe_inner, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    change ⟪(z : H), w⟫_ℝ - ⟪F - u₀, w⟫_ℝ = ⟪(u₀ + (z : H)) - F, w⟫_ℝ
    rw [← inner_sub_left]
    congr 1
    abel
  rw [h1, h2] at hv
  simpa only [tikhonovMinimizerOn_def, comp_apply, Submodule.subtypeL_apply, z] using hv

/-- **Exact quadratic excess identity on a closed affine subspace.** For every `u : H` with
`u - u₀ ∈ W`, setting `u_W = L.tikhonovMinimizerOn hβ W u₀ y F`,
`J_β(u) - J_β(u_W) = ‖L (u - u_W)‖ ^ 2 + β * ‖u - u_W‖ ^ 2`. -/
theorem tikhonovFunctional_sub_tikhonovMinimizerOn (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (W : Submodule ℝ H) [CompleteSpace W] (u₀ : H) (y : K) (F : H)
    {u : H} (hu : u - u₀ ∈ W) :
    L.tikhonovFunctional y F β u -
        L.tikhonovFunctional y F β (L.tikhonovMinimizerOn hβ W u₀ y F) =
      ‖L (u - L.tikhonovMinimizerOn hβ W u₀ y F)‖ ^ 2 +
        β * ‖u - L.tikhonovMinimizerOn hβ W u₀ y F‖ ^ 2 := by
  have hdiff : u - L.tikhonovMinimizerOn hβ W u₀ y F ∈ W := by
    have hEq : u - L.tikhonovMinimizerOn hβ W u₀ y F =
        (u - u₀) - (L.tikhonovMinimizerOn hβ W u₀ y F - u₀) := by abel
    rw [hEq]
    exact W.sub_mem hu (L.tikhonovMinimizerOn_sub_mem hβ W u₀ y F)
  exact tikhonovFunctional_sub_of_orth L y F β
    (L.tikhonovMinimizerOn_variational hβ W u₀ y F hdiff)

/-- Optimality of `L.tikhonovMinimizerOn hβ W u₀ y F` among all `u` with `u - u₀ ∈ W`. -/
theorem tikhonovFunctional_tikhonovMinimizerOn_le (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (W : Submodule ℝ H) [CompleteSpace W] (u₀ : H) (y : K) (F : H)
    {u : H} (hu : u - u₀ ∈ W) :
    L.tikhonovFunctional y F β (L.tikhonovMinimizerOn hβ W u₀ y F) ≤
      L.tikhonovFunctional y F β u := by
  have hid := L.tikhonovFunctional_sub_tikhonovMinimizerOn hβ W u₀ y F hu
  have hnn : 0 ≤ ‖L (u - L.tikhonovMinimizerOn hβ W u₀ y F)‖ ^ 2 +
      β * ‖u - L.tikhonovMinimizerOn hβ W u₀ y F‖ ^ 2 := by positivity
  linarith

/-- `IsLeast` optimality of `L.tikhonovMinimizerOn hβ W u₀ y F` on the affine subspace
`{u : H | u - u₀ ∈ W}`. -/
theorem isLeast_tikhonovFunctional_affine (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (W : Submodule ℝ H) [CompleteSpace W] (u₀ : H) (y : K) (F : H) :
    IsLeast (L.tikhonovFunctional y F β '' {u : H | u - u₀ ∈ W})
      (L.tikhonovFunctional y F β (L.tikhonovMinimizerOn hβ W u₀ y F)) := by
  refine ⟨⟨L.tikhonovMinimizerOn hβ W u₀ y F, L.tikhonovMinimizerOn_sub_mem hβ W u₀ y F, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact L.tikhonovFunctional_tikhonovMinimizerOn_le hβ W u₀ y F hu

/-- Strict optimality on `{u : H | u - u₀ ∈ W}`: any other point in `u₀ + W` strictly increases
the Tikhonov functional. -/
theorem tikhonovFunctional_lt_of_ne_tikhonovMinimizerOn (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (W : Submodule ℝ H) [CompleteSpace W] (u₀ : H) (y : K) (F : H)
    {u : H} (hu : u - u₀ ∈ W) (hne : u ≠ L.tikhonovMinimizerOn hβ W u₀ y F) :
    L.tikhonovFunctional y F β (L.tikhonovMinimizerOn hβ W u₀ y F) <
      L.tikhonovFunctional y F β u := by
  have hid := L.tikhonovFunctional_sub_tikhonovMinimizerOn hβ W u₀ y F hu
  have hpos : 0 < ‖u - L.tikhonovMinimizerOn hβ W u₀ y F‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hnn : 0 ≤ ‖L (u - L.tikhonovMinimizerOn hβ W u₀ y F)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Existence and uniqueness of the minimizer of `L.tikhonovFunctional y F β` over the closed
affine subspace `{u : H | u - u₀ ∈ W}`. -/
theorem existsUnique_forall_le_tikhonovFunctional_affine (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (W : Submodule ℝ H) [CompleteSpace W] (u₀ : H) (y : K) (F : H) :
    ∃! u : H, u - u₀ ∈ W ∧
      ∀ v : H, v - u₀ ∈ W → L.tikhonovFunctional y F β u ≤ L.tikhonovFunctional y F β v := by
  refine ⟨L.tikhonovMinimizerOn hβ W u₀ y F,
    ⟨L.tikhonovMinimizerOn_sub_mem hβ W u₀ y F,
      fun v hv ↦ L.tikhonovFunctional_tikhonovMinimizerOn_le hβ W u₀ y F hv⟩,
    fun u ⟨hu, hmin⟩ ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge
    (hmin (L.tikhonovMinimizerOn hβ W u₀ y F) (L.tikhonovMinimizerOn_sub_mem hβ W u₀ y F))
    (L.tikhonovFunctional_lt_of_ne_tikhonovMinimizerOn hβ W u₀ y F hu hne)

end AffineSubspace

/-! ### Lipschitz data stability, discrepancy bounds, and Carleman / conditional convergence -/

section Stability

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- **Lipschitz energy stability in data `(y, F)`.** For any two pairs `(y₁, F₁)` and `(y₂, F₂)`
and `0 < β`, the corresponding Tikhonov minimizers `u₁`, `u₂` satisfy
`‖L (u₁ - u₂)‖ ^ 2 + β * ‖u₁ - u₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 + β * ‖F₁ - F₂‖ ^ 2`. -/
theorem tikhonovMinimizer_data_stability (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y₁ y₂ : K) (F₁ F₂ : H) :
    ‖L (L.tikhonovMinimizer hβ y₁ F₁ - L.tikhonovMinimizer hβ y₂ F₂)‖ ^ 2 +
        β * ‖L.tikhonovMinimizer hβ y₁ F₁ - L.tikhonovMinimizer hβ y₂ F₂‖ ^ 2 ≤
      ‖y₁ - y₂‖ ^ 2 + β * ‖F₁ - F₂‖ ^ 2 := by
  set u₁ := L.tikhonovMinimizer hβ y₁ F₁
  set u₂ := L.tikhonovMinimizer hβ y₂ F₂
  set d := u₁ - u₂
  have h1 := L.tikhonovBilin_tikhonovMinimizer hβ y₁ F₁ d
  have h2 := L.tikhonovBilin_tikhonovMinimizer hβ y₂ F₂ d
  rw [tikhonovBilin_apply] at h1 h2
  have hdiff : ‖L d‖ ^ 2 + β * ‖d‖ ^ 2 = ⟪y₁ - y₂, L d⟫_ℝ + β * ⟪F₁ - F₂, d⟫_ℝ := by
    have hL : ⟪L d, L d⟫_ℝ = ⟪L u₁, L d⟫_ℝ - ⟪L u₂, L d⟫_ℝ := by
      rw [map_sub, inner_sub_left]
    have hH : ⟪d, d⟫_ℝ = ⟪u₁, d⟫_ℝ - ⟪u₂, d⟫_ℝ := inner_sub_left u₁ u₂ d
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL, hH,
      inner_sub_left, inner_sub_left]
    linarith
  have hcs1 : ⟪y₁ - y₂, L d⟫_ℝ ≤ ‖y₁ - y₂‖ * ‖L d‖ := real_inner_le_norm _ _
  have hcs2 : ⟪F₁ - F₂, d⟫_ℝ ≤ ‖F₁ - F₂‖ * ‖d‖ := real_inner_le_norm _ _
  have hy1 : 2 * (‖y₁ - y₂‖ * ‖L d‖) ≤ ‖y₁ - y₂‖ ^ 2 + ‖L d‖ ^ 2 := by
    nlinarith [sq_nonneg (‖y₁ - y₂‖ - ‖L d‖)]
  have hy2 : 2 * (‖F₁ - F₂‖ * ‖d‖) ≤ ‖F₁ - F₂‖ ^ 2 + ‖d‖ ^ 2 := by
    nlinarith [sq_nonneg (‖F₁ - F₂‖ - ‖d‖)]
  nlinarith

/-- Non-expansiveness in the prior `F`: when `y₁ = y₂`, the map `F ↦ L.tikhonovMinimizer hβ y F`
is `1`-Lipschitz. -/
theorem norm_tikhonovMinimizer_sub_le_of_eq_data (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    (y : K) (F₁ F₂ : H) :
    ‖L.tikhonovMinimizer hβ y F₁ - L.tikhonovMinimizer hβ y F₂‖ ≤ ‖F₁ - F₂‖ := by
  have hstab := L.tikhonovMinimizer_data_stability hβ y y F₁ F₂
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hstab
  have hsq : ‖L.tikhonovMinimizer hβ y F₁ - L.tikhonovMinimizer hβ y F₂‖ ^ 2 ≤ ‖F₁ - F₂‖ ^ 2 := by
    nlinarith [sq_nonneg ‖L (L.tikhonovMinimizer hβ y F₁ - L.tikhonovMinimizer hβ y F₂)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Exact-solution discrepancy bound.** If `L uStar = y`, then
`‖L (u_β - uStar)‖ ≤ √β * ‖uStar - F‖`. -/
theorem norm_apply_tikhonovMinimizer_sub_le (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    ‖L (L.tikhonovMinimizer hβ y F - uStar)‖ ≤ Real.sqrt β * ‖uStar - F‖ := by
  have hmin := L.tikhonovFunctional_tikhonovMinimizer_le hβ y F uStar
  rw [tikhonovFunctional_def, tikhonovFunctional_def, hsol, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add] at hmin
  have hsq : ‖L (L.tikhonovMinimizer hβ y F - uStar)‖ ^ 2 ≤ (Real.sqrt β * ‖uStar - F‖) ^ 2 := by
    rw [map_sub, hsol, mul_pow, Real.sq_sqrt hβ.le]
    nlinarith [sq_nonneg ‖L.tikhonovMinimizer hβ y F - F‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Prior-distance contraction for an exact solution.** If `L uStar = y`, then
`‖u_β - F‖ ≤ ‖uStar - F‖`. -/
theorem norm_tikhonovMinimizer_sub_prior_le (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    ‖L.tikhonovMinimizer hβ y F - F‖ ≤ ‖uStar - F‖ := by
  have hmin := L.tikhonovFunctional_tikhonovMinimizer_le hβ y F uStar
  rw [tikhonovFunctional_def, tikhonovFunctional_def, hsol, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add] at hmin
  have hsq : ‖L.tikhonovMinimizer hβ y F - F‖ ^ 2 ≤ ‖uStar - F‖ ^ 2 := by
    nlinarith [sq_nonneg ‖L (L.tikhonovMinimizer hβ y F) - y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Uniform solution-error bound for an exact solution.** If `L uStar = y`, then
`‖u_β - uStar‖ ≤ 2 * ‖uStar - F‖`. -/
theorem norm_tikhonovMinimizer_sub_le (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β)
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    ‖L.tikhonovMinimizer hβ y F - uStar‖ ≤ 2 * ‖uStar - F‖ := by
  have hprior := L.norm_tikhonovMinimizer_sub_prior_le hβ hsol F
  have hsplit : L.tikhonovMinimizer hβ y F - uStar =
      (L.tikhonovMinimizer hβ y F - F) - (uStar - F) := by abel
  calc ‖L.tikhonovMinimizer hβ y F - uStar‖
      = ‖(L.tikhonovMinimizer hβ y F - F) - (uStar - F)‖ := by rw [hsplit]
    _ ≤ ‖L.tikhonovMinimizer hβ y F - F‖ + ‖uStar - F‖ := norm_sub_le _ _
    _ ≤ ‖uStar - F‖ + ‖uStar - F‖ := add_le_add_left hprior _
    _ = 2 * ‖uStar - F‖ := by ring

/-- **Noisy-data residual discrepancy bound.** If `L uStar = y` and `‖y_δ - y‖ ≤ δ`, then
`‖L (u_β - uStar)‖ ≤ 2 * δ + √β * ‖uStar - F‖`. -/
theorem norm_apply_tikhonovMinimizer_sub_le_noisy (L : H →L[ℝ] K) {β δ : ℝ} (hβ : 0 < β)
    {y y_δ : K} {uStar : H} (hsol : L uStar = y) (hnoise : ‖y_δ - y‖ ≤ δ) (F : H) :
    ‖L (L.tikhonovMinimizer hβ y_δ F - uStar)‖ ≤ 2 * δ + Real.sqrt β * ‖uStar - F‖ := by
  have hmin := L.tikhonovFunctional_tikhonovMinimizer_le hβ y_δ F uStar
  rw [tikhonovFunctional_def, tikhonovFunctional_def] at hmin
  have hres_sq : ‖L (L.tikhonovMinimizer hβ y_δ F) - y_δ‖ ^ 2 ≤
      δ ^ 2 + β * ‖uStar - F‖ ^ 2 := by
    have hδ : ‖L uStar - y_δ‖ ^ 2 ≤ δ ^ 2 := by
      rw [hsol, norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) hnoise 2
    nlinarith [sq_nonneg ‖L.tikhonovMinimizer hβ y_δ F - F‖]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hnoise
  have hres : ‖L (L.tikhonovMinimizer hβ y_δ F) - y_δ‖ ≤ δ + Real.sqrt β * ‖uStar - F‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hcross : 0 ≤ 2 * δ * (Real.sqrt β * ‖uStar - F‖) := by positivity
    have hsqβ : (Real.sqrt β * ‖uStar - F‖) ^ 2 = β * ‖uStar - F‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hβ.le]
    nlinarith
  have hsplit : L (L.tikhonovMinimizer hβ y_δ F - uStar) =
      (L (L.tikhonovMinimizer hβ y_δ F) - y_δ) + (y_δ - y) := by
    rw [map_sub, hsol]; abel
  calc ‖L (L.tikhonovMinimizer hβ y_δ F - uStar)‖
      = ‖(L (L.tikhonovMinimizer hβ y_δ F) - y_δ) + (y_δ - y)‖ := by rw [hsplit]
    _ ≤ ‖L (L.tikhonovMinimizer hβ y_δ F) - y_δ‖ + ‖y_δ - y‖ := norm_add_le _ _
    _ ≤ (δ + Real.sqrt β * ‖uStar - F‖) + δ := add_le_add hres hnoise
    _ = 2 * δ + Real.sqrt β * ‖uStar - F‖ := by ring

/-- **Noisy-data solution-error bound.** If `L uStar = y` and `‖y_δ - y‖ ≤ δ`, then
`‖u_β - uStar‖ ≤ δ / √β + 2 * ‖uStar - F‖`. -/
theorem norm_tikhonovMinimizer_sub_le_noisy (L : H →L[ℝ] K) {β δ : ℝ} (hβ : 0 < β)
    {y y_δ : K} {uStar : H} (hsol : L uStar = y) (hnoise : ‖y_δ - y‖ ≤ δ) (F : H) :
    ‖L.tikhonovMinimizer hβ y_δ F - uStar‖ ≤ δ / Real.sqrt β + 2 * ‖uStar - F‖ := by
  have hmin := L.tikhonovFunctional_tikhonovMinimizer_le hβ y_δ F uStar
  rw [tikhonovFunctional_def, tikhonovFunctional_def] at hmin
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hnoise
  have hδsq : ‖L uStar - y_δ‖ ^ 2 ≤ δ ^ 2 := by
    rw [hsol, norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have hprior_sq : β * ‖L.tikhonovMinimizer hβ y_δ F - F‖ ^ 2 ≤ δ ^ 2 + β * ‖uStar - F‖ ^ 2 := by
    nlinarith [sq_nonneg ‖L (L.tikhonovMinimizer hβ y_δ F) - y_δ‖]
  have hprior : ‖L.tikhonovMinimizer hβ y_δ F - F‖ ≤ δ / Real.sqrt β + ‖uStar - F‖ := by
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hrhs : β * (δ / Real.sqrt β + ‖uStar - F‖) ^ 2 =
        δ ^ 2 + 2 * Real.sqrt β * δ * ‖uStar - F‖ + β * ‖uStar - F‖ ^ 2 := by
      have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
      calc β * (δ / Real.sqrt β + ‖uStar - F‖) ^ 2
          = Real.sqrt β ^ 2 * (δ / Real.sqrt β + ‖uStar - F‖) ^ 2 := by rw [hsqβ]
        _ = (Real.sqrt β * (δ / Real.sqrt β + ‖uStar - F‖)) ^ 2 := by ring
        _ = (δ + Real.sqrt β * ‖uStar - F‖) ^ 2 := by
            rw [mul_add, mul_div_cancel₀ _ hsqrt_pos.ne']
        _ = δ ^ 2 + 2 * Real.sqrt β * δ * ‖uStar - F‖ + Real.sqrt β ^ 2 * ‖uStar - F‖ ^ 2 := by
            ring
        _ = δ ^ 2 + 2 * Real.sqrt β * δ * ‖uStar - F‖ + β * ‖uStar - F‖ ^ 2 := by rw [hsqβ]
    have hcross : 0 ≤ 2 * Real.sqrt β * δ * ‖uStar - F‖ := by positivity
    nlinarith
  have hsplit : L.tikhonovMinimizer hβ y_δ F - uStar =
      (L.tikhonovMinimizer hβ y_δ F - F) - (uStar - F) := by abel
  calc ‖L.tikhonovMinimizer hβ y_δ F - uStar‖
      = ‖(L.tikhonovMinimizer hβ y_δ F - F) - (uStar - F)‖ := by rw [hsplit]
    _ ≤ ‖L.tikhonovMinimizer hβ y_δ F - F‖ + ‖uStar - F‖ := norm_sub_le _ _
    _ ≤ (δ / Real.sqrt β + ‖uStar - F‖) + ‖uStar - F‖ := add_le_add_left hprior _
    _ = δ / Real.sqrt β + 2 * ‖uStar - F‖ := by ring

/-- **Carleman-type linear stability transfer.** Given a linear observation map `ι : H →ₗ[ℝ] X`
satisfying `∀ w, ‖ι w‖ ≤ C * ‖L w‖ + D * ‖w‖` with `0 ≤ C` and `0 ≤ D`, any exact solution
`L uStar = y` obeys `‖ι (u_β - uStar)‖ ≤ (C * √β + 2 * D) * ‖uStar - F‖`. -/
theorem norm_map_tikhonovMinimizer_sub_le_of_carleman {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (L : H →L[ℝ] K) (ι : H →ₗ[ℝ] X) {C D β : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hβ : 0 < β)
    (hcarl : ∀ w : H, ‖ι w‖ ≤ C * ‖L w‖ + D * ‖w‖)
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    ‖ι (L.tikhonovMinimizer hβ y F - uStar)‖ ≤ (C * Real.sqrt β + 2 * D) * ‖uStar - F‖ := by
  have h1 := L.norm_apply_tikhonovMinimizer_sub_le hβ hsol F
  have h2 := L.norm_tikhonovMinimizer_sub_le hβ hsol F
  calc ‖ι (L.tikhonovMinimizer hβ y F - uStar)‖
      ≤ C * ‖L (L.tikhonovMinimizer hβ y F - uStar)‖ +
          D * ‖L.tikhonovMinimizer hβ y F - uStar‖ := hcarl _
    _ ≤ C * (Real.sqrt β * ‖uStar - F‖) + D * (2 * ‖uStar - F‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hD)
    _ = (C * Real.sqrt β + 2 * D) * ‖uStar - F‖ := by ring

/-- **Hölder conditional stability transfer (exact data).** Given `ι : H →ₗ[ℝ] X` satisfying the
Hölder stability estimate `∀ w, ‖ι w‖ ≤ C * ‖L w‖ ^ θ * ‖w‖ ^ (1 - θ)` with `0 ≤ C` and
`θ ∈ (0, 1]`, any exact solution `L uStar = y` obeys
`‖ι (u_β - uStar)‖ ≤ C * (√β * ‖uStar - F‖) ^ θ * (2 * ‖uStar - F‖) ^ (1 - θ)`. -/
theorem norm_map_tikhonovMinimizer_sub_le_of_holder {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (L : H →L[ℝ] K) (ι : H →ₗ[ℝ] X) {C θ β : ℝ} (hC : 0 ≤ C)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hβ : 0 < β)
    (hhold : ∀ w : H, ‖ι w‖ ≤ C * ‖L w‖ ^ θ * ‖w‖ ^ (1 - θ))
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    ‖ι (L.tikhonovMinimizer hβ y F - uStar)‖ ≤
      C * (Real.sqrt β * ‖uStar - F‖) ^ θ * (2 * ‖uStar - F‖) ^ (1 - θ) := by
  have h1 := L.norm_apply_tikhonovMinimizer_sub_le hβ hsol F
  have h2 := L.norm_tikhonovMinimizer_sub_le hβ hsol F
  have hpow1 : ‖L (L.tikhonovMinimizer hβ y F - uStar)‖ ^ θ ≤
      (Real.sqrt β * ‖uStar - F‖) ^ θ :=
    Real.rpow_le_rpow (norm_nonneg _) h1 hθ₀.le
  have hpow2 : ‖L.tikhonovMinimizer hβ y F - uStar‖ ^ (1 - θ) ≤
      (2 * ‖uStar - F‖) ^ (1 - θ) :=
    Real.rpow_le_rpow (norm_nonneg _) h2 (sub_nonneg.mpr hθ₁)
  calc ‖ι (L.tikhonovMinimizer hβ y F - uStar)‖
      ≤ C * ‖L (L.tikhonovMinimizer hβ y F - uStar)‖ ^ θ *
          ‖L.tikhonovMinimizer hβ y F - uStar‖ ^ (1 - θ) := hhold _
    _ ≤ C * (Real.sqrt β * ‖uStar - F‖) ^ θ * (2 * ‖uStar - F‖) ^ (1 - θ) := by
        gcongr

/-- **Noisy-data Hölder conditional stability transfer.** Under the Hölder conditional stability
estimate `∀ w, ‖ι w‖ ≤ C * ‖L w‖ ^ θ * ‖w‖ ^ (1 - θ)` (`0 ≤ C`, `θ ∈ (0, 1]`), if `L uStar = y`
and `‖y_δ - y‖ ≤ δ`, then
`‖ι (u_β - uStar)‖ ≤ C * (2 * δ + √β * ‖uStar - F‖) ^ θ * (δ / √β + 2 * ‖uStar - F‖) ^ (1 - θ)`. -/
theorem norm_map_tikhonovMinimizer_sub_le_of_holder_noisy {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (L : H →L[ℝ] K) (ι : H →ₗ[ℝ] X) {C θ β δ : ℝ} (hC : 0 ≤ C)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hβ : 0 < β)
    (hhold : ∀ w : H, ‖ι w‖ ≤ C * ‖L w‖ ^ θ * ‖w‖ ^ (1 - θ))
    {y y_δ : K} {uStar : H} (hsol : L uStar = y) (hnoise : ‖y_δ - y‖ ≤ δ) (F : H) :
    ‖ι (L.tikhonovMinimizer hβ y_δ F - uStar)‖ ≤
      C * (2 * δ + Real.sqrt β * ‖uStar - F‖) ^ θ *
        (δ / Real.sqrt β + 2 * ‖uStar - F‖) ^ (1 - θ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hnoise
  have h1 := L.norm_apply_tikhonovMinimizer_sub_le_noisy hβ hsol hnoise F
  have h2 := L.norm_tikhonovMinimizer_sub_le_noisy hβ hsol hnoise F
  have hpow1 : ‖L (L.tikhonovMinimizer hβ y_δ F - uStar)‖ ^ θ ≤
      (2 * δ + Real.sqrt β * ‖uStar - F‖) ^ θ :=
    Real.rpow_le_rpow (norm_nonneg _) h1 hθ₀.le
  have hpow2 : ‖L.tikhonovMinimizer hβ y_δ F - uStar‖ ^ (1 - θ) ≤
      (δ / Real.sqrt β + 2 * ‖uStar - F‖) ^ (1 - θ) :=
    Real.rpow_le_rpow (norm_nonneg _) h2 (sub_nonneg.mpr hθ₁)
  have hC1 : 0 ≤ C * (2 * δ + Real.sqrt β * ‖uStar - F‖) ^ θ := by positivity
  calc ‖ι (L.tikhonovMinimizer hβ y_δ F - uStar)‖
      ≤ C * ‖L (L.tikhonovMinimizer hβ y_δ F - uStar)‖ ^ θ *
          ‖L.tikhonovMinimizer hβ y_δ F - uStar‖ ^ (1 - θ) := hhold _
    _ ≤ C * (2 * δ + Real.sqrt β * ‖uStar - F‖) ^ θ *
          (δ / Real.sqrt β + 2 * ‖uStar - F‖) ^ (1 - θ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hC) hpow2 (by positivity) hC1

/-- **Exact-data Hölder convergence as `β → 0⁺`.** Under a Hölder conditional stability bound
with `θ ∈ (0, 1]` and an exact solution `L uStar = y`,
`‖ι (u_β - uStar)‖ → 0` as `β → 0⁺`. -/
theorem tendsto_norm_map_tikhonovMinimizer_sub_of_holder {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (L : H →L[ℝ] K) (ι : H →ₗ[ℝ] X) {C θ : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hhold : ∀ w : H, ‖ι w‖ ≤ C * ‖L w‖ ^ θ * ‖w‖ ^ (1 - θ))
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    Tendsto
      (fun β : ℝ ↦ if hβ : 0 < β then ‖ι (L.tikhonovMinimizer hβ y F - uStar)‖ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero'
    (Eventually.of_forall fun β ↦ by split_ifs <;> positivity)
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun β (hβ : 0 < β) ↦ by
      rw [dite_eq_left hβ]
      exact L.norm_map_tikhonovMinimizer_sub_le_of_holder ι hC hθ₀ hθ₁ hβ hhold hsol F) ?_
  have hcont : Continuous fun β : ℝ ↦
      C * (Real.sqrt β * ‖uStar - F‖) ^ θ * (2 * ‖uStar - F‖) ^ (1 - θ) :=
    (continuous_const.mul
      ((Real.continuous_sqrt.mul continuous_const).rpow_const fun _ ↦ Or.inr hθ₀.le)).mul
      continuous_const
  simpa [Real.sqrt_zero, Real.zero_rpow hθ₀.ne'] using
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Noisy-data Hölder convergence under a parameter choice rule.** Given a filter `l` along
which the noise level `δ i → 0`, the regularization weight `β i → 0` with `0 < β i` eventually,
and the noise-to-regularization ratio `δ i / √(β i)` remains bounded above by `M`, any exact
solution `L uStar = y` with `‖y_δ i - y‖ ≤ δ i` eventually satisfies
`‖ι (u_{β i} - uStar)‖ → 0`. -/
theorem tendsto_norm_map_tikhonovMinimizer_sub_of_holder_noisy {α X : Type*} {l : Filter α}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (L : H →L[ℝ] K) (ι : H →ₗ[ℝ] X) {C θ M : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hhold : ∀ w : H, ‖ι w‖ ≤ C * ‖L w‖ ^ θ * ‖w‖ ^ (1 - θ))
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H)
    {β δ : α → ℝ} {y_δ : α → K}
    (hβ_pos : ∀ᶠ i in l, 0 < β i)
    (hβ_tend : Tendsto β l (𝓝 0))
    (hδ_tend : Tendsto δ l (𝓝 0))
    (hnoise : ∀ᶠ i in l, ‖y_δ i - y‖ ≤ δ i)
    (hratio : ∀ᶠ i in l, δ i / Real.sqrt (β i) ≤ M) :
    Tendsto
      (fun i ↦ if hβ : 0 < β i then ‖ι (L.tikhonovMinimizer hβ (y_δ i) F - uStar)‖ else 0)
      l (𝓝 0) := by
  let M' : ℝ := max M 0
  refine squeeze_zero'
    (g := fun i ↦ C * (2 * δ i + Real.sqrt (β i) * ‖uStar - F‖) ^ θ *
      (M' + 2 * ‖uStar - F‖) ^ (1 - θ))
    (Eventually.of_forall fun i ↦ by split_ifs <;> positivity)
    ((hβ_pos.and (hnoise.and hratio)).mono fun i ⟨hβi, hni, hri⟩ ↦ by
      rw [dite_eq_left hβi]
      have hstep := L.norm_map_tikhonovMinimizer_sub_le_of_holder_noisy ι hC hθ₀ hθ₁ hβi
        hhold hsol hni F
      have hδ0 : 0 ≤ δ i := (norm_nonneg _).trans hni
      have hbase_nn : 0 ≤ δ i / Real.sqrt (β i) + 2 * ‖uStar - F‖ := by positivity
      have hle_M' : δ i / Real.sqrt (β i) + 2 * ‖uStar - F‖ ≤ M' + 2 * ‖uStar - F‖ := by
        have hMM' : M ≤ M' := le_max_left M 0
        linarith
      have hpow : (δ i / Real.sqrt (β i) + 2 * ‖uStar - F‖) ^ (1 - θ) ≤
          (M' + 2 * ‖uStar - F‖) ^ (1 - θ) :=
        Real.rpow_le_rpow hbase_nn hle_M' (sub_nonneg.mpr hθ₁)
      have hC1 : 0 ≤ C * (2 * δ i + Real.sqrt (β i) * ‖uStar - F‖) ^ θ := by positivity
      exact hstep.trans (mul_le_mul_of_nonneg_left hpow hC1)) ?_
  have harg : Tendsto (fun i ↦ 2 * δ i + Real.sqrt (β i) * ‖uStar - F‖) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ 2 * δ i) l (𝓝 0) := by
      simpa using hδ_tend.const_mul 2
    have h2 : Tendsto (fun i ↦ Real.sqrt (β i) * ‖uStar - F‖) l (𝓝 0) := by
      simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hβ_tend).mul_const
        ‖uStar - F‖
    simpa using h1.add h2
  have hrpow : Tendsto (fun i ↦ (2 * δ i + Real.sqrt (β i) * ‖uStar - F‖) ^ θ) l (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ t ^ θ := Real.continuous_rpow_const hθ₀.le
    have hcomp := (hc.tendsto 0).comp harg
    simpa [Function.comp_def, Real.zero_rpow hθ₀.ne'] using hcomp
  simpa using (hrpow.const_mul C).mul_const ((M' + 2 * ‖uStar - F‖) ^ (1 - θ))

/-- **Quantitative error bound for bounded-below operators.** If `∀ w, c * ‖w‖ ≤ ‖L w‖` with
`0 < c` and `L uStar = y`, then `‖u_β - uStar‖ ≤ (√β / c) * ‖uStar - F‖`. -/
theorem norm_tikhonovMinimizer_sub_le_of_bounded_below (L : H →L[ℝ] K) {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hb : ∀ w : H, c * ‖w‖ ≤ ‖L w‖)
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    ‖L.tikhonovMinimizer hβ y F - uStar‖ ≤ (Real.sqrt β / c) * ‖uStar - F‖ := by
  have h1 := hb (L.tikhonovMinimizer hβ y F - uStar)
  have h2 := L.norm_apply_tikhonovMinimizer_sub_le hβ hsol F
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- **Strong convergence as `β → 0⁺` for bounded-below operators.** If `∀ w, c * ‖w‖ ≤ ‖L w‖`
with `0 < c` and `L uStar = y`, then `u_β → uStar` in `H` as `β → 0⁺`. -/
theorem tendsto_tikhonovMinimizer_of_bounded_below (L : H →L[ℝ] K) {c : ℝ}
    (hc : 0 < c) (hb : ∀ w : H, c * ‖w‖ ≤ ‖L w‖)
    {y : K} {uStar : H} (hsol : L uStar = y) (F : H) :
    Tendsto (fun β : ℝ ↦ if hβ : 0 < β then L.tikhonovMinimizer hβ y F else uStar)
      (𝓝[>] (0 : ℝ)) (𝓝 uStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun β (hβ : 0 < β) ↦ by
      rw [dite_eq_left hβ]
      exact L.norm_tikhonovMinimizer_sub_le_of_bounded_below hc hβ hb hsol F) ?_
  have hcont : Continuous fun β : ℝ ↦ (Real.sqrt β / c) * ‖uStar - F‖ :=
    (Real.continuous_sqrt.div_const c).mul continuous_const
  simpa [Real.sqrt_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

end Stability

/-! ### Concrete rank-one witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- The rank-one coordinate projection `x ↦ (x 0, 0)` on `EuclideanSpace ℝ (Fin 2)`, used as a
non-injective nontrivial witness for Hilbert-space Tikhonov regularization. -/
def fstProjFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)

/-- Definitional formula for `ContinuousLinearMap.fstProjFinTwo`. -/
theorem fstProjFinTwo_def :
    fstProjFinTwo =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := rfl

@[simp, grind =]
theorem fstProjFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fstProjFinTwo x i = if i = 0 then x 0 else 0 := by
  rw [fstProjFinTwo_def, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
  fin_cases i <;> simp

/-- Explicit closed form of the Tikhonov minimizer for the rank-one projection `fstProjFinTwo`:
on coordinate `0` it is the convex combination `(y 0 + β * F 0) / (1 + β)`, and on the kernel
coordinate `1` it recovers the prior `F 1`. -/
theorem tikhonovMinimizer_fstProjFinTwo_apply {β : ℝ} (hβ : 0 < β)
    (y F : EuclideanSpace ℝ (Fin 2)) :
    fstProjFinTwo.tikhonovMinimizer hβ y F =
      !₂[(y 0 + β * F 0) / (1 + β), F 1] := by
  symm
  refine fstProjFinTwo.eq_tikhonovMinimizer_of_variational hβ fun v ↦ ?_
  have hden : (1 : ℝ) + β ≠ 0 := by linarith
  simp only [PiLp.inner_apply, Fin.sum_univ_two, fstProjFinTwo_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden]
  ring

/-- Concrete nontriviality witness on `EuclideanSpace ℝ (Fin 2)`: `fstProjFinTwo` is nonzero and
non-injective, yet for `β = 1`, `y = !₂[2, 0]`, `F = !₂[0, 3]`, its unique Tikhonov minimizer is
`!₂[1, 3]` with strictly positive Tikhonov value `1 + 1 * 1 = 2` (whereas the unregularized
exact solution `!₂[2, 0]` has strictly larger regularized objective `13`). -/
theorem exists_nontrivial_tikhonovMinimizer_finTwo :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y F : EuclideanSpace ℝ (Fin 2)) (hβ : (0 : ℝ) < 1),
      L ≠ 0 ∧ ¬ Function.Injective L ∧
      L.tikhonovMinimizer hβ y F = !₂[1, 3] ∧
      L.tikhonovFunctional y F 1 (L.tikhonovMinimizer hβ y F) <
        L.tikhonovFunctional y F 1 !₂[2, 0] := by
  refine ⟨fstProjFinTwo, !₂[2, 0], !₂[0, 3], zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T !₂[1, 0] 0) h0
    simp at this
  · intro hinj
    have hEq : fstProjFinTwo !₂[0, 1] = fstProjFinTwo !₂[0, 0] := by
      ext i
      fin_cases i <;> simp
    have h01 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := hinj hEq
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h01
    norm_num at this
  · rw [tikhonovMinimizer_fstProjFinTwo_apply]
    ext i
    fin_cases i <;> norm_num
  · refine fstProjFinTwo.tikhonovFunctional_lt_of_ne_tikhonovMinimizer zero_lt_one !₂[2, 0]
      !₂[0, 3] ?_
    rw [tikhonovMinimizer_fstProjFinTwo_apply]
    intro heq
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    norm_num at this

end Witness

end ContinuousLinearMap
