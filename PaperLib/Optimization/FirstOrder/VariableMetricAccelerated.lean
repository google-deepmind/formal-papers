/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.ADMM.SgsDecomposition

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Variable-Metric Accelerated Proximal Gradient and Symmetric Gauss–Seidel Acceleration

This module develops the Hilbert-space convergence theory of the variable-metric accelerated
proximal-gradient (`VM-APG`) method with positive semidefinite quadratic majorization metrics,
together with its constructive finite-dimensional specialization to two-block composite
optimization via left symmetric Gauss–Seidel (`sGS`) decomposition:

1. **Variable-Metric APG (`VM-APG`)**: Given `f : E → ℝ`, gradient field `grad : E → E`, proper
   convex `g : E → EReal`, and a self-adjoint positive semidefinite metric `M : E →L[ℝ] E`
   satisfying `f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2) ⟪w - z, M (w - z)⟫`, any
   Nesterov-extrapolated trajectory solving `IsVmProxStep M f grad g (y k) (x (k + 1))` obeys
   a variable-metric three-point inequality, monotone Lyapunov decay, and an `O(1 / (k + 2)^2)`
   suboptimality bound (even when `M` is only positive semidefinite).
2. **Left `sGS` Decomposition and Constructive `sGS-APG`**: On finite-dimensional
   `WithLp 2 (X₁ × X₂)` with nonsmooth `g : X₁ → EReal` in the first block and SPD `Q₂₂`, the
   left `sGS` proximal operator `sgsLeftProxOp Q₁₂ Q₂₂ = blockOp (Q₁₂ Q₂₂⁻¹ Q₁₂†) 0 0 0` admits
   a block Cholesky factorization `Q + S = L† D L`, makes `Q + S` strictly SPD when `Q₁₁, Q₂₂`
   are SPD (even if `Q` is singular), and identifies the three-step sweep `ŷ → w⁺ → y⁺` with a
   `VM-APG` step in metric `Q + S` independent of `yTilde`. Specializing `Q₁₁ = id` yields
   constructive `sGS-APG` (`sgsApgW`, `sgsApgWTilde`, `sgsApgY`) with rate `O(1 / (k + 2)^2)`.
3. **Non-Vacuity and Sharpness Witnesses**: Singular-Hessian `WithLp 2 (ℝ × ℝ)` witness
   (`Q₁₁ = Q₁₂ = Q₂₂ = id`, `(w + y)^2 / 2 + δ_{[1, ∞)}(w)`), plus sharpness counterexamples for
   non-PSD `M`, failed `M`-majorization, non-SPD `Q₂₂`, and non-PSD `Q`.

## Main declarations

* **Part 1 (`VM-APG`)**: `Optimization.vmProxSubprobObj`, `Optimization.IsVmProxStep`,
  `Optimization.apply_ne_top_of_isVmProxStep`, `Optimization.IsVmApgSeq`,
  `Optimization.vmNesterovLyapunov`, `Optimization.vmProxSubprobObj_add_eq`,
  `Optimization.isVmProxStep_iff_neg_mem_subdifferential`,
  `Optimization.two_mul_compositeObj_sub_le_of_isVmProxStep`,
  `Optimization.vmNesterovLyapunov_one_le`, `Optimization.two_mul_compositeObj_add_vmAnchor_sq_le`,
  `Optimization.antitone_vmNesterovLyapunov_of_sq_sub_eq`,
  `Optimization.antitone_vmNesterovLyapunov_of_isMin`,
  `Optimization.compositeObj_sub_le_of_isVmApgSeq`,
  `Optimization.compositeObj_sub_le_of_isVmApgSeq_nesterovWeight`.
* **Part 2 (Left `sGS` & `sGS-APG`)**: `Optimization.sgsLeftProxOp`,
  `Optimization.isSelfAdjoint_sgsLeftProxOp`, `Optimization.inner_sgsLeftProxOp_nonneg`,
  `Optimization.sgsLeftUpperFactor`, `Optimization.sgsLeftLowerFactor`,
  `Optimization.blockQuadOp_add_sgsLeftProxOp_eq_cholesky`,
  `Optimization.isSPD_blockQuadOp_add_sgsLeftProxOp`, `Optimization.sgsCompositeStepY`,
  `Optimization.IsSgsCompositeSweep`, `Optimization.isVmProxStep_of_isSgsCompositeSweep`,
  `Optimization.sgsIdStepW`, `Optimization.sgsApgState`, `Optimization.sgsApgW`,
  `Optimization.sgsApgWTilde`, `Optimization.sgsApgY`, `Optimization.isVmApgSeq_sgsApg`,
  `Optimization.compositeObj_sub_le_sgsApg`.
* **Part 3 (Witnesses)**: `Optimization.exists_singular_sgsApg_witness`,
  `Optimization.exists_not_isVmProxStep_of_not_psd`,
  `Optimization.exists_isVmApgSeq_rate_failure_of_not_majorized`,
  `Optimization.exists_not_isSPD_and_sgsApg_rate_failure`.

## References

* Heng Yang, Ling Liang, Luca Carlone, Kim-Chuan Toh, *An inexact projected gradient method with
  rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of
  polynomial optimization*, arXiv:2105.14033 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Variable-metric proximal subproblems and accelerated trajectories -/

section VmApgDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variable-metric proximal subproblem objective anchored at `y : E` with metric `M`. -/
def vmProxSubprobObj (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal)
    (y z : E) : EReal :=
  ((f y + ⟪grad y, z - y⟫ + (1 / 2 : ℝ) * ⟪z - y, M (z - y)⟫ : ℝ) : EReal) + g z

/-- Defining formula for `Optimization.vmProxSubprobObj`. -/
theorem vmProxSubprobObj_def (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal)
    (y z : E) :
    vmProxSubprobObj M f grad g y z =
      ((f y + ⟪grad y, z - y⟫ + (1 / 2 : ℝ) * ⟪z - y, M (z - y)⟫ : ℝ) : EReal) + g z := rfl

/-- At `z = y`, `vmProxSubprobObj M f grad g y y = (f y : EReal) + g y`. -/
@[simp, grind =]
theorem vmProxSubprobObj_self (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal)
    (y : E) : vmProxSubprobObj M f grad g y y = (f y : EReal) + g y := by
  simp [vmProxSubprobObj_def]

/-- Variable-metric proximal step relation: `xPlus` globally minimizes
`vmProxSubprobObj M f grad g y`. -/
def IsVmProxStep (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal)
    (y xPlus : E) : Prop :=
  ∀ z : E, vmProxSubprobObj M f grad g y xPlus ≤ vmProxSubprobObj M f grad g y z

/-- Defining formula for `Optimization.IsVmProxStep`. -/
theorem isVmProxStep_def (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal)
    (y xPlus : E) :
    IsVmProxStep M f grad g y xPlus =
      (∀ z : E, vmProxSubprobObj M f grad g y xPlus ≤ vmProxSubprobObj M f grad g y z) := rfl

/-- Unfolding equivalence for `Optimization.IsVmProxStep`. -/
@[simp, grind =]
theorem isVmProxStep_iff {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    {y xPlus : E} :
    IsVmProxStep M f grad g y xPlus ↔
      ∀ z : E, vmProxSubprobObj M f grad g y xPlus ≤ vmProxSubprobObj M f grad g y z := Iff.rfl

/-- Whenever `∃ z₀, g z₀ ≠ ⊤`, any variable-metric proximal step satisfies `g xPlus ≠ ⊤`. -/
theorem apply_ne_top_of_isVmProxStep {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hz₀ : ∃ z₀ : E, g z₀ ≠ ⊤) {y xPlus : E} (hstep : IsVmProxStep M f grad g y xPlus) :
    g xPlus ≠ ⊤ := by
  obtain ⟨z₀, hz₀_top⟩ := hz₀
  intro htop
  have hle := hstep z₀
  rw [vmProxSubprobObj_def, vmProxSubprobObj_def, htop, EReal.coe_add_top, top_le_iff] at hle
  exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀_top hle

/-- Variable-metric accelerated proximal-gradient (`VM-APG`) trajectory `(x, y, t)`. -/
def IsVmApgSeq (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal)
    (x y : ℕ → E) (t : ℕ → ℝ) : Prop :=
  x 0 = y 0 ∧ TauCeti.IsNesterovWeightSeq t ∧
    ∀ k : ℕ, IsVmProxStep M f grad g (y k) (x (k + 1)) ∧
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)

/-- Defining formula for `Optimization.IsVmApgSeq`. -/
theorem isVmApgSeq_def (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal)
    (x y : ℕ → E) (t : ℕ → ℝ) :
    IsVmApgSeq M f grad g x y t =
      (x 0 = y 0 ∧ TauCeti.IsNesterovWeightSeq t ∧
        ∀ k : ℕ, IsVmProxStep M f grad g (y k) (x (k + 1)) ∧
          y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) := rfl

/-- Unfolding equivalence for `Optimization.IsVmApgSeq`. -/
@[simp, grind =]
theorem isVmApgSeq_iff {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    {x y : ℕ → E} {t : ℕ → ℝ} :
    IsVmApgSeq M f grad g x y t ↔
      x 0 = y 0 ∧ TauCeti.IsNesterovWeightSeq t ∧
        ∀ k : ℕ, IsVmProxStep M f grad g (y k) (x (k + 1)) ∧
          y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := Iff.rfl

namespace IsVmApgSeq

/-- Initial alignment `x 0 = y 0`. -/
theorem x_zero {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    {x y : ℕ → E} {t : ℕ → ℝ} (h : IsVmApgSeq M f grad g x y t) : x 0 = y 0 := h.1

/-- Weight sequence admissibility `TauCeti.IsNesterovWeightSeq t`. -/
theorem weights {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    {x y : ℕ → E} {t : ℕ → ℝ} (h : IsVmApgSeq M f grad g x y t) :
    TauCeti.IsNesterovWeightSeq t := h.2.1

/-- Variable-metric proximal step at index `k`. -/
theorem prox_step {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    {x y : ℕ → E} {t : ℕ → ℝ} (h : IsVmApgSeq M f grad g x y t) (k : ℕ) :
    IsVmProxStep M f grad g (y k) (x (k + 1)) := (h.2.2 k).1

/-- Extrapolation update at index `k`. -/
theorem y_succ {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    {x y : ℕ → E} {t : ℕ → ℝ} (h : IsVmApgSeq M f grad g x y t) (k : ℕ) :
    y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := (h.2.2 k).2

/-- Because `t 0 = 1`, `y 1 = x 1`. -/
theorem y_one {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E} {g : E → EReal}
    {x y : ℕ → E} {t : ℕ → ℝ} (h : IsVmApgSeq M f grad g x y t) : y 1 = x 1 := by
  rw [h.y_succ 0, h.weights.zero_eq, sub_self, zero_div, zero_smul, add_zero]

/-- Anchor identity `t (k+1) • y (k+1) = (t (k+1) - 1) • x (k+1) + nesterovAnchor x t (k+1)`. -/
theorem smul_y_succ_eq_add_nesterovAnchor {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E}
    {g : E → EReal} {x y : ℕ → E} {t : ℕ → ℝ} (h : IsVmApgSeq M f grad g x y t) (k : ℕ) :
    t (k + 1) • y (k + 1) =
      (t (k + 1) - 1) • x (k + 1) + TauCeti.nesterovAnchor x t (k + 1) := by
  rw [h.y_succ k, TauCeti.nesterovAnchor_succ, smul_add, smul_smul,
    mul_div_cancel₀ _ (h.weights.ne_zero (k + 1))]
  module

end IsVmApgSeq

/-- Every primal iterate `x (m + 1)` of a `VM-APG` trajectory satisfies `g (x (m + 1)) ≠ ⊤`. -/
theorem apply_x_succ_ne_top_of_isVmApgSeq {M : E →L[ℝ] E} {f : E → ℝ} {grad : E → E}
    {g : E → EReal} (hz₀ : ∃ z₀ : E, g z₀ ≠ ⊤) {x y : ℕ → E} {t : ℕ → ℝ}
    (htraj : IsVmApgSeq M f grad g x y t) (m : ℕ) : g (x (m + 1)) ≠ ⊤ :=
  apply_ne_top_of_isVmProxStep hz₀ (htraj.prox_step m)

/-- Variable-metric Nesterov Lyapunov potential: `0 ↦ ⟪x 0 - z, M (x 0 - z)⟫`,
`m + 1 ↦ 2 * t m ^ 2 * (F (x (m + 1)) - F z) + ⟪u_{m+1} - z, M (u_{m+1} - z)⟫`. -/
def vmNesterovLyapunov (M : E →L[ℝ] E) (f : E → ℝ) (g : E → EReal)
    (x : ℕ → E) (t : ℕ → ℝ) (z : E) : ℕ → ℝ
  | 0 => ⟪x 0 - z, M (x 0 - z)⟫
  | m + 1 =>
    2 * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g z) +
      ⟪TauCeti.nesterovAnchor x t (m + 1) - z, M (TauCeti.nesterovAnchor x t (m + 1) - z)⟫

/-- Initial variable-metric Lyapunov energy. -/
@[simp, grind =]
theorem vmNesterovLyapunov_zero (M : E →L[ℝ] E) (f : E → ℝ) (g : E → EReal)
    (x : ℕ → E) (t : ℕ → ℝ) (z : E) :
    vmNesterovLyapunov M f g x t z 0 = ⟪x 0 - z, M (x 0 - z)⟫ := rfl

/-- Successor formula for `vmNesterovLyapunov`. -/
@[simp, grind =]
theorem vmNesterovLyapunov_succ (M : E →L[ℝ] E) (f : E → ℝ) (g : E → EReal)
    (x : ℕ → E) (t : ℕ → ℝ) (z : E) (m : ℕ) :
    vmNesterovLyapunov M f g x t z (m + 1) =
      2 * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g z) +
        ⟪TauCeti.nesterovAnchor x t (m + 1) - z, M (TauCeti.nesterovAnchor x t (m + 1) - z)⟫ :=
  rfl

/-- Recursive characterization of `Optimization.vmNesterovLyapunov`. -/
theorem vmNesterovLyapunov_def (M : E →L[ℝ] E) (f : E → ℝ) (g : E → EReal)
    (x : ℕ → E) (t : ℕ → ℝ) (z : E) (k : ℕ) :
    vmNesterovLyapunov M f g x t z k =
      Nat.casesOn k ⟪x 0 - z, M (x 0 - z)⟫ fun m ↦
        2 * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g z) +
          ⟪TauCeti.nesterovAnchor x t (m + 1) - z, M (TauCeti.nesterovAnchor x t (m + 1) - z)⟫ := by
  cases k <;> rfl

end VmApgDefs

section VmApgTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma quad_taylor_op_diff {M : E →L[ℝ] E} (hM : IsSelfAdjoint M) (c y x w : E) :
    ((1 / 2 : ℝ) * ⟪w - y, M (w - y)⟫ + ⟪c, w - y⟫) -
        ((1 / 2 : ℝ) * ⟪x - y, M (x - y)⟫ + ⟪c, x - y⟫) =
      ⟪c + M (x - y), w - x⟫ + (1 / 2 : ℝ) * ⟪w - x, M (w - x)⟫ := by
  have hw : w - y = (x - y) + (w - x) := by abel
  have hsymm : ⟪x - y, M (w - x)⟫ = ⟪M (x - y), w - x⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq]
  have hq : ⟪w - y, M (w - y)⟫ =
      ⟪x - y, M (x - y)⟫ + 2 * ⟪M (x - y), w - x⟫ + ⟪w - x, M (w - x)⟫ := by
    conv_lhs => rw [hw]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm,
      real_inner_comm (w - x) (M (x - y))]
    ring
  have hc : ⟪c, w - y⟫ = ⟪c, x - y⟫ + ⟪c, w - x⟫ := by conv_lhs => rw [hw]; rw [inner_add_right]
  have hadd : ⟪c + M (x - y), w - x⟫ = ⟪c, w - x⟫ + ⟪M (x - y), w - x⟫ := inner_add_left _ _ _
  linarith

/-- Exact quadratic Taylor identity for `f u = (1 / 2) * ⟪u, Q u⟫ + ⟪c, u⟫` (`IsSelfAdjoint Q`). -/
theorem quadratic_taylor_exact {Q : E →L[ℝ] E} (hQ : IsSelfAdjoint Q) (c y z : E) :
    let f : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
    f z = f y + ⟪Q y + c, z - y⟫ + (1 / 2 : ℝ) * ⟪z - y, Q (z - y)⟫ := by
  dsimp only
  have h := quad_taylor_op_diff hQ c 0 y z
  simp only [sub_zero] at h
  rw [add_comm (Q y) c]; linarith

/-- Exact decomposition of `vmProxSubprobObj (Q + S)` for quadratic `f` and perturbation `S`. -/
theorem vmProxSubprobObj_add_eq {Q : E →L[ℝ] E} (hQ : IsSelfAdjoint Q) (S : E →L[ℝ] E)
    (c : E) (g : E → EReal) (y z : E) :
    let f : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
    let grad : E → E := fun u ↦ Q u + c
    vmProxSubprobObj (Q + S) f grad g y z =
      ((f z + (1 / 2 : ℝ) * ⟪z - y, S (z - y)⟫ : ℝ) : EReal) + g z := by
  dsimp only
  rw [vmProxSubprobObj_def]
  have ht := quadratic_taylor_exact hQ c y z
  dsimp only at ht
  congr 2
  simp only [add_apply, inner_add_right]
  linarith

/-- `(Q + S)`-quadratic majorization when `IsSelfAdjoint Q` and `0 ≤ ⟪u, S u⟫`. -/
theorem quadratic_majorized_add_of_nonneg {Q S : E →L[ℝ] E} (hQ : IsSelfAdjoint Q)
    (hS_psd : ∀ u : E, 0 ≤ ⟪u, S u⟫) (c : E) (w z : E) :
    let f : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
    let grad : E → E := fun u ↦ Q u + c
    f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, (Q + S) (w - z)⟫ := by
  dsimp only
  have ht := quadratic_taylor_exact hQ c z w
  dsimp only at ht
  simp only [add_apply, inner_add_right]
  linarith [hS_psd (w - z)]

/-- First-order convexity `f z + ⟪Q z + c, w - z⟫ ≤ f w` when `IsSelfAdjoint Q` and `Q` is PSD. -/
theorem quadratic_convex_of_nonneg {Q : E →L[ℝ] E} (hQ : IsSelfAdjoint Q)
    (hQ_psd : ∀ u : E, 0 ≤ ⟪u, Q u⟫) (c : E) (z w : E) :
    let f : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
    f z + ⟪Q z + c, w - z⟫ ≤ f w := by
  dsimp only
  have ht := quadratic_taylor_exact hQ c z w
  dsimp only at ht
  linarith [hQ_psd (w - z)]

/-- **First-order subdifferential characterization of `IsVmProxStep`.** -/
theorem isVmProxStep_iff_neg_mem_subdifferential {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) (f : E → ℝ) (grad : E → E) {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (y xPlus : E) :
    IsVmProxStep M f grad g y xPlus ↔
      -(grad y + M (xPlus - y)) ∈ TauCeti.subdifferential (innerₗ E) g xPlus := by
  constructor
  · intro hstep
    have hx_top : g xPlus ≠ ⊤ := apply_ne_top_of_isVmProxStep hg.exists_ne_top hstep
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      hg.ne_bot hx_top).2 fun z hz_top ↦ ?_
    rw [innerₗ_apply_apply, inner_neg_right]
    by_contra! hgt
    set A : ℝ := (g xPlus).toReal - (g z).toReal - ⟪z - xPlus, grad y + M (xPlus - y)⟫
    have hA : 0 < A := sub_pos.2 (by linarith)
    set B : ℝ := (1 / 2 : ℝ) * ⟪z - xPlus, M (z - xPlus)⟫
    have hB : 0 ≤ B := mul_nonneg (by positivity) (hM_psd _)
    set t : ℝ := min (1 / 2 : ℝ) (A / (2 * (B + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hA (by positivity))
    set w : E := (1 - t) • xPlus + t • z
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hconv hx_top hz_top
      (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) ht_pos.le (sub_add_cancel 1 t)
    have hs := hstep w
    rw [vmProxSubprobObj_def, vmProxSubprobObj_def,
      ← EReal.coe_toReal hx_top (hg.ne_bot xPlus)] at hs
    have hmin_ereal := hs.trans (add_le_add_right hw_epi _)
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_ereal
    have hwx : w - xPlus = t • (z - xPlus) := by simp only [w]; module
    have hdiff := quad_taylor_op_diff hM (grad y) y xPlus w
    have hcomm : ⟪grad y + M (xPlus - y), z - xPlus⟫ =
        ⟪z - xPlus, grad y + M (xPlus - y)⟫ := real_inner_comm _ _
    rw [hwx, real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right,
      hcomm] at hdiff
    have hA_le : A ≤ t * B := le_of_mul_le_mul_left (by dsimp only [A, B]; linarith) ht_pos
    have htB : t * (B + 1) ≤ A / 2 := by
      have hm := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (A / (2 * (B + 1))))
        (by positivity : (0 : ℝ) ≤ B + 1)
      have hB1 : B + 1 ≠ 0 := by positivity
      calc t * (B + 1) ≤ A / (2 * (B + 1)) * (B + 1) := hm
        _ = A / 2 := by field_simp
    linarith [ht_pos]
  · intro hsub z
    rcases eq_or_ne (g z) ⊤ with hz_top | hz_top
    · simp only [vmProxSubprobObj_def, hz_top, EReal.coe_add_top, le_top]
    have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub
    have hgsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub hz_top
    rw [innerₗ_apply_apply, inner_neg_right] at hgsub
    have hdiff := quad_taylor_op_diff hM (grad y) y xPlus z
    have hcomm : ⟪grad y + M (xPlus - y), z - xPlus⟫ =
        ⟪z - xPlus, grad y + M (xPlus - y)⟫ := real_inner_comm _ _
    have hMnn : 0 ≤ (1 / 2 : ℝ) * ⟪z - xPlus, M (z - xPlus)⟫ :=
      mul_nonneg (by positivity) (hM_psd _)
    rw [vmProxSubprobObj_def, vmProxSubprobObj_def, ← EReal.coe_toReal hx_top (hg.ne_bot xPlus),
      ← EReal.coe_toReal hz_top (hg.ne_bot z), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith

/-- **Variable-metric three-point inequality:**
`2 * (compositeObj f g xPlus - compositeObj f g z) ≤`
`  ⟪y - z, M (y - z)⟫ - ⟪xPlus - z, M (xPlus - z)⟫`. -/
theorem two_mul_compositeObj_sub_le_of_isVmProxStep {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsmooth : ∀ w z : E, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫)
    (hf_conv : ∀ z w : E, f z + ⟪grad z, w - z⟫ ≤ f w)
    {y xPlus : E} (hstep : IsVmProxStep M f grad g y xPlus) {z : E} (hz : g z ≠ ⊤) :
    2 * (TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g z) ≤
      ⟪y - z, M (y - z)⟫ - ⟪xPlus - z, M (xPlus - z)⟫ := by
  have hsub := (isVmProxStep_iff_neg_mem_subdifferential hM hM_psd f grad hg hconv y xPlus).1 hstep
  have hgsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub hz
  rw [innerₗ_apply_apply, inner_neg_right, inner_add_right] at hgsub
  have hsm := hsmooth xPlus y
  have hfc := hf_conv y z
  have hlin : ⟪grad y, xPlus - y⟫ - ⟪grad y, z - y⟫ + ⟪z - xPlus, grad y⟫ = 0 := by
    have hcomm : ⟪z - xPlus, grad y⟫ = ⟪grad y, z - xPlus⟫ := real_inner_comm _ _
    rw [hcomm, ← inner_sub_right, ← inner_add_right,
      show (xPlus - y) - (z - y) + (z - xPlus) = (0 : E) by abel, inner_zero_right]
  have hthree : ⟪y - z, M (y - z)⟫ - ⟪xPlus - z, M (xPlus - z)⟫ =
      ⟪xPlus - y, M (xPlus - y)⟫ + 2 * ⟪z - xPlus, M (xPlus - y)⟫ := by
    have hsymm : ⟪xPlus - z, M (xPlus - y)⟫ = ⟪M (xPlus - z), xPlus - y⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq]
    have hcomm1 : ⟪xPlus - y, M (xPlus - z)⟫ = ⟪xPlus - z, M (xPlus - y)⟫ := by
      rw [real_inner_comm, hsymm, real_inner_comm]
    have hcomm2 : ⟪z - xPlus, M (xPlus - y)⟫ = -⟪xPlus - z, M (xPlus - y)⟫ := by
      rw [← neg_sub xPlus z, inner_neg_left]
    conv_lhs => rw [show y - z = (xPlus - z) - (xPlus - y) by abel]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcomm1, hcomm2]
    ring
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  linarith

/-- **Initial variable-metric Lyapunov energy bound (`k = 1`).** -/
theorem vmNesterovLyapunov_one_le {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsmooth : ∀ w z : E, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫)
    (hf_conv : ∀ z w : E, f z + ⟪grad z, w - z⟫ ≤ f w)
    {x y : ℕ → E} {t : ℕ → ℝ} (htraj : IsVmApgSeq M f grad g x y t)
    {z : E} (hz : g z ≠ ⊤) :
    vmNesterovLyapunov M f g x t z 1 ≤ ⟪x 0 - z, M (x 0 - z)⟫ := by
  rw [vmNesterovLyapunov_succ, htraj.weights.zero_eq, one_pow, mul_one,
    TauCeti.nesterovAnchor_one htraj.weights.zero_eq]
  have hstep := two_mul_compositeObj_sub_le_of_isVmProxStep hM hM_psd hg hconv hsmooth hf_conv
    (htraj.prox_step 0) hz
  rw [← htraj.x_zero] at hstep
  linarith

/-- **One-step variable-metric Lyapunov inequality (`k ≥ 1`).** -/
theorem two_mul_compositeObj_add_vmAnchor_sq_le {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsmooth : ∀ w z : E, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫)
    (hf_conv : ∀ z w : E, f z + ⟪grad z, w - z⟫ ≤ f w)
    {x y : ℕ → E} {t : ℕ → ℝ} (htraj : IsVmApgSeq M f grad g x y t)
    {z : E} (hz : g z ≠ ⊤) (m : ℕ) :
    2 * t (m + 1) ^ 2 * (TauCeti.compositeObj f g (x (m + 2)) - TauCeti.compositeObj f g z) +
        ⟪TauCeti.nesterovAnchor x t (m + 2) - z,
          M (TauCeti.nesterovAnchor x t (m + 2) - z)⟫ ≤
      2 * (t (m + 1) ^ 2 - t (m + 1)) *
          (TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g z) +
        ⟪TauCeti.nesterovAnchor x t (m + 1) - z,
          M (TauCeti.nesterovAnchor x t (m + 1) - z)⟫ := by
  set tk : ℝ := t (m + 1)
  have htk_pos : 0 < tk := htraj.weights.pos (m + 1)
  have htk_ne : tk ≠ 0 := htk_pos.ne'
  have ha_nonneg : 0 ≤ 1 - tk⁻¹ := sub_nonneg.2 (htraj.weights.inv_le_one (m + 1))
  have hxk_dom : g (x (m + 1)) ≠ ⊤ :=
    apply_x_succ_ne_top_of_isVmApgSeq hg.exists_ne_top htraj m
  set wk : E := (1 - tk⁻¹) • x (m + 1) + tk⁻¹ • z
  have hwk_dom : g wk ≠ ⊤ :=
    (TauCeti.convex_setOf_ne_top hconv) hxk_dom hz ha_nonneg (inv_nonneg.2 htk_pos.le)
      (sub_add_cancel 1 tk⁻¹)
  have hF_wk : TauCeti.compositeObj f g wk ≤
      (1 - tk⁻¹) * TauCeti.compositeObj f g (x (m + 1)) + tk⁻¹ * TauCeti.compositeObj f g z := by
    have hF_conv := TauCeti.convexOn_compositeObj
      (TauCeti.convexOn_univ_of_forall_add_inner_le hf_conv) hconv hg.ne_bot
    simpa only [smul_eq_mul] using
      hF_conv.2 hxk_dom hz ha_nonneg (inv_nonneg.2 htk_pos.le) (sub_add_cancel 1 tk⁻¹)
  have hy_scale : y (m + 1) - wk = tk⁻¹ • (TauCeti.nesterovAnchor x t (m + 1) - z) := by
    have hsmul : tk • (y (m + 1) - wk) = TauCeti.nesterovAnchor x t (m + 1) - z := by
      rw [smul_sub, htraj.smul_y_succ_eq_add_nesterovAnchor m]
      simp only [wk, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk_ne, one_smul]; abel
    rw [← hsmul, inv_smul_smul₀ htk_ne]
  have hx_scale : x (m + 2) - wk = tk⁻¹ • (TauCeti.nesterovAnchor x t (m + 2) - z) := by
    have hsmul : tk • (x (m + 2) - wk) = TauCeti.nesterovAnchor x t (m + 2) - z := by
      rw [TauCeti.nesterovAnchor_succ x t (m + 1)]
      change tk • (x (m + 2) - ((1 - tk⁻¹) • x (m + 1) + tk⁻¹ • z)) =
        x (m + 1) + tk • (x (m + 2) - x (m + 1)) - z
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk_ne]
      module
    rw [← hsmul, inv_smul_smul₀ htk_ne]
  have hprox := two_mul_compositeObj_sub_le_of_isVmProxStep hM hM_psd hg hconv hsmooth hf_conv
    (htraj.prox_step (m + 1)) hwk_dom
  have hquad_scale (v : E) : ⟪tk⁻¹ • v, M (tk⁻¹ • v)⟫ = tk⁻¹ ^ 2 * ⟪v, M v⟫ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, sq]; ring
  rw [hy_scale, hx_scale, hquad_scale, hquad_scale] at hprox
  have hmul_prox := mul_le_mul_of_nonneg_left hprox (sq_nonneg tk)
  have hrhs_prox :
      tk ^ 2 * (tk⁻¹ ^ 2 * ⟪TauCeti.nesterovAnchor x t (m + 1) - z,
          M (TauCeti.nesterovAnchor x t (m + 1) - z)⟫ -
        tk⁻¹ ^ 2 * ⟪TauCeti.nesterovAnchor x t (m + 2) - z,
          M (TauCeti.nesterovAnchor x t (m + 2) - z)⟫) =
      ⟪TauCeti.nesterovAnchor x t (m + 1) - z, M (TauCeti.nesterovAnchor x t (m + 1) - z)⟫ -
        ⟪TauCeti.nesterovAnchor x t (m + 2) - z,
          M (TauCeti.nesterovAnchor x t (m + 2) - z)⟫ := by field_simp
  rw [hrhs_prox] at hmul_prox
  have hF_scaled : tk ^ 2 * TauCeti.compositeObj f g wk ≤
      (tk ^ 2 - tk) * TauCeti.compositeObj f g (x (m + 1)) +
        tk * TauCeti.compositeObj f g z := by
    have hm := mul_le_mul_of_nonneg_left hF_wk (sq_nonneg tk)
    rwa [show tk ^ 2 * ((1 - tk⁻¹) * TauCeti.compositeObj f g (x (m + 1)) +
        tk⁻¹ * TauCeti.compositeObj f g z) =
      (tk ^ 2 - tk) * TauCeti.compositeObj f g (x (m + 1)) +
        tk * TauCeti.compositeObj f g z by field_simp] at hm
  have hlin_F := mul_le_mul_of_nonneg_left hF_scaled (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-- **Global Lyapunov monotonicity under `t (k + 1) ^ 2 - t (k + 1) = t k ^ 2`.** -/
theorem antitone_vmNesterovLyapunov_of_sq_sub_eq {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsmooth : ∀ w z : E, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫)
    (hf_conv : ∀ z w : E, f z + ⟪grad z, w - z⟫ ≤ f w)
    {x y : ℕ → E} {t : ℕ → ℝ} (htraj : IsVmApgSeq M f grad g x y t)
    (heq : ∀ k : ℕ, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2) {z : E} (hz : g z ≠ ⊤) :
    Antitone (vmNesterovLyapunov M f g x t z) :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero =>
      rw [vmNesterovLyapunov_zero]
      exact vmNesterovLyapunov_one_le hM hM_psd hg hconv hsmooth hf_conv htraj hz
    | succ m =>
      simp only [vmNesterovLyapunov_succ]
      have hone := two_mul_compositeObj_add_vmAnchor_sq_le hM hM_psd hg hconv hsmooth hf_conv
        htraj hz m
      rwa [heq m] at hone

/-- **Variable-metric Lyapunov monotonicity at a minimizer `xStar ∈ dom(g)`.** -/
theorem antitone_vmNesterovLyapunov_of_isMin {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsmooth : ∀ w z : E, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫)
    (hf_conv : ∀ z w : E, f z + ⟪grad z, w - z⟫ ≤ f w)
    {x y : ℕ → E} {t : ℕ → ℝ} (htraj : IsVmApgSeq M f grad g x y t)
    {xStar : E} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ w : E, g w ≠ ⊤ →
      TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w) :
    Antitone (vmNesterovLyapunov M f g x t xStar) :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero =>
      rw [vmNesterovLyapunov_zero]
      exact vmNesterovLyapunov_one_le hM hM_psd hg hconv hsmooth hf_conv htraj hxStar_dom
    | succ m =>
      simp only [vmNesterovLyapunov_succ]
      have hone := two_mul_compositeObj_add_vmAnchor_sq_le hM hM_psd hg hconv hsmooth hf_conv
        htraj hxStar_dom m
      have hsub_nonneg :
          0 ≤ TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g xStar :=
        sub_nonneg.2 (hxStar_min (x (m + 1))
          (apply_x_succ_ne_top_of_isVmApgSeq hg.exists_ne_top htraj m))
      have hwt_le := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (htraj.weights.sq_sub_le m) (by norm_num : (0 : ℝ) ≤ 2))
        hsub_nonneg
      linarith

/-- **General `O(1 / t_k^2)` variable-metric APG rate** at a minimizer `xStar ∈ dom(g)`. -/
theorem compositeObj_sub_le_of_isVmApgSeq {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsmooth : ∀ w z : E, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫)
    (hf_conv : ∀ z w : E, f z + ⟪grad z, w - z⟫ ≤ f w)
    {x y : ℕ → E} {t : ℕ → ℝ} (htraj : IsVmApgSeq M f grad g x y t)
    {xStar : E} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ w : E, g w ≠ ⊤ →
      TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w) (k : ℕ) :
    TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g xStar ≤
      ⟪x 0 - xStar, M (x 0 - xStar)⟫ / (2 * t k ^ 2) := by
  have htk_pos : 0 < t k := htraj.weights.pos k
  have hlyap := antitone_vmNesterovLyapunov_of_isMin hM hM_psd hg hconv hsmooth hf_conv htraj
    hxStar_dom hxStar_min (Nat.zero_le (k + 1))
  rw [vmNesterovLyapunov_zero, vmNesterovLyapunov_succ] at hlyap
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith [hM_psd (TauCeti.nesterovAnchor x t (k + 1) - xStar)]

/-- **Universal `O(1 / (k + 2)^2)` variable-metric APG rate** for `TauCeti.nesterovWeight`:
`compositeObj f g (x (k + 1)) - compositeObj f g z ≤ (2 / (k + 2)^2) * ⟪x 0 - z, M (x 0 - z)⟫`. -/
theorem compositeObj_sub_le_of_isVmApgSeq_nesterovWeight {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hM_psd : ∀ u : E, 0 ≤ ⟪u, M u⟫) {f : E → ℝ} {grad : E → E} {g : E → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hsmooth : ∀ w z : E, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫)
    (hf_conv : ∀ z w : E, f z + ⟪grad z, w - z⟫ ≤ f w)
    {x y : ℕ → E} (htraj : IsVmApgSeq M f grad g x y TauCeti.nesterovWeight)
    {z : E} (hz : g z ≠ ⊤) (k : ℕ) :
    TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g z ≤
      (2 / ((k : ℝ) + 2) ^ 2) * ⟪x 0 - z, M (x 0 - z)⟫ := by
  have hlyap := antitone_vmNesterovLyapunov_of_sq_sub_eq hM hM_psd hg hconv hsmooth hf_conv htraj
    TauCeti.nesterovWeight_sq_sub hz (Nat.zero_le (k + 1))
  rw [vmNesterovLyapunov_zero, vmNesterovLyapunov_succ] at hlyap
  have hdrop :
      2 * TauCeti.nesterovWeight k ^ 2 *
          (TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g z) ≤
        ⟪x 0 - z, M (x 0 - z)⟫ := by
    linarith [hM_psd (TauCeti.nesterovAnchor x TauCeti.nesterovWeight (k + 1) - z)]
  by_cases hpos : TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g z ≤ 0
  · exact hpos.trans (mul_nonneg (by positivity) (hM_psd _))
  · push Not at hpos
    have hwt_sq : (((k : ℝ) + 2) / 2) ^ 2 ≤ TauCeti.nesterovWeight k ^ 2 :=
      pow_le_pow_left₀ (by positivity) (TauCeti.half_add_two_le_nesterovWeight k) 2
    have hlow : ((k : ℝ) + 2) ^ 2 / 2 *
          (TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g z) ≤
        ⟪x 0 - z, M (x 0 - z)⟫ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwt_sq (by norm_num : (0 : ℝ) ≤ 2)) hpos.le
      rw [show 2 * ((((k : ℝ) + 2) / 2) ^ 2) = ((k : ℝ) + 2) ^ 2 / 2 by ring] at hm
      exact hm.trans hdrop
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2))]
    linarith

end VmApgTheory

/-! ### 2. Left symmetric Gauss–Seidel block decomposition and constructive `sGS-APG` -/

section SgsLeftDecomposition

variable {X₁ X₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]

/-- Left `sGS` proximal operator `S = [[Q₁₂ Q₂₂⁻¹ Q₁₂†, 0], [0, 0]]` on `WithLp 2 (X₁ × X₂)`. -/
def sgsLeftProxOp (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp (Q₁₂.comp ((spdInv Q₂₂).comp Q₁₂.adjoint)) 0 0 0

/-- Defining formula for `Optimization.sgsLeftProxOp`. -/
theorem sgsLeftProxOp_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    sgsLeftProxOp Q₁₂ Q₂₂ = blockOp (Q₁₂.comp ((spdInv Q₂₂).comp Q₁₂.adjoint)) 0 0 0 := rfl

/-- First block evaluation of `sgsLeftProxOp`. -/
@[simp, grind =]
theorem sgsLeftProxOp_apply_fst (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (u : WithLp 2 (X₁ × X₂)) :
    (sgsLeftProxOp Q₁₂ Q₂₂ u).fst = Q₁₂ (spdInv Q₂₂ (Q₁₂.adjoint u.fst)) := by
  rw [sgsLeftProxOp_def, blockOp_apply_fst]; simp

/-- Second block evaluation of `sgsLeftProxOp`. -/
@[simp, grind =]
theorem sgsLeftProxOp_apply_snd (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (u : WithLp 2 (X₁ × X₂)) : (sgsLeftProxOp Q₁₂ Q₂₂ u).snd = 0 := by
  rw [sgsLeftProxOp_def, blockOp_apply_snd]; simp

/-- `sgsLeftProxOp Q₁₂ Q₂₂` is self-adjoint whenever `Q₂₂` is SPD. -/
theorem isSelfAdjoint_sgsLeftProxOp (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) :
    IsSelfAdjoint (sgsLeftProxOp Q₁₂ Q₂₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', sgsLeftProxOp_def, adjoint_blockOp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, (isSPD_spdInv hQ₂₂).isSelfAdjoint.adjoint_eq,
    ContinuousLinearMap.comp_assoc, map_zero, map_zero, map_zero]

/-- Quadratic form identity `⟪u, sgsLeftProxOp Q₁₂ Q₂₂ u⟫ = ⟪Q₁₂† u₁, Q₂₂⁻¹ (Q₁₂† u₁)⟫`. -/
theorem inner_sgsLeftProxOp_eq (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (u : WithLp 2 (X₁ × X₂)) :
    ⟪u, sgsLeftProxOp Q₁₂ Q₂₂ u⟫ =
      ⟪Q₁₂.adjoint (WithLp.ofLp u).1, spdInv Q₂₂ (Q₁₂.adjoint (WithLp.ofLp u).1)⟫ := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, sgsLeftProxOp_apply_fst,
    sgsLeftProxOp_apply_snd, inner_zero_right, add_zero]
  rw [real_inner_comm _ u.fst, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- `sgsLeftProxOp Q₁₂ Q₂₂` is positive semidefinite whenever `Q₂₂` is SPD. -/
theorem inner_sgsLeftProxOp_nonneg {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) (Q₁₂ : X₂ →L[ℝ] X₁)
    (u : WithLp 2 (X₁ × X₂)) : 0 ≤ ⟪u, sgsLeftProxOp Q₁₂ Q₂₂ u⟫ := by
  rw [inner_sgsLeftProxOp_eq]; exact (isSPD_spdInv hQ₂₂).inner_nonneg _

omit [FiniteDimensional ℝ X₁] in
/-- Upper unit block-triangular factor `[[I, Q₁₂ Q₂₂⁻¹], [0, I]]` for left sGS Cholesky. -/
def sgsLeftUpperFactor (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp (ContinuousLinearMap.id ℝ X₁) (Q₁₂.comp (spdInv Q₂₂)) 0 (ContinuousLinearMap.id ℝ X₂)

omit [FiniteDimensional ℝ X₁] in
/-- Defining formula for `Optimization.sgsLeftUpperFactor`. -/
theorem sgsLeftUpperFactor_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    sgsLeftUpperFactor Q₁₂ Q₂₂ =
      blockOp (ContinuousLinearMap.id ℝ X₁) (Q₁₂.comp (spdInv Q₂₂)) 0
        (ContinuousLinearMap.id ℝ X₂) := rfl

/-- Lower unit block-triangular factor `[[I, 0], [Q₂₂⁻¹ Q₁₂†, I]]` for left sGS Cholesky. -/
def sgsLeftLowerFactor (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp (ContinuousLinearMap.id ℝ X₁) 0 ((spdInv Q₂₂).comp Q₁₂.adjoint)
    (ContinuousLinearMap.id ℝ X₂)

/-- Defining formula for `Optimization.sgsLeftLowerFactor`. -/
theorem sgsLeftLowerFactor_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    sgsLeftLowerFactor Q₁₂ Q₂₂ =
      blockOp (ContinuousLinearMap.id ℝ X₁) 0 ((spdInv Q₂₂).comp Q₁₂.adjoint)
        (ContinuousLinearMap.id ℝ X₂) := rfl

/-- Adjoint identity `(sgsLeftLowerFactor Q₁₂ Q₂₂)† = sgsLeftUpperFactor Q₁₂ Q₂₂` (`Q₂₂` SPD). -/
theorem adjoint_sgsLeftLowerFactor (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) :
    (sgsLeftLowerFactor Q₁₂ Q₂₂).adjoint = sgsLeftUpperFactor Q₁₂ Q₂₂ := by
  rw [sgsLeftLowerFactor_def, sgsLeftUpperFactor_def, adjoint_blockOp,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_id, map_zero,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    (isSPD_spdInv hQ₂₂).isSelfAdjoint.adjoint_eq]

/-- **Left block Cholesky factorization:** `Q + S = U_L D L_L = L_L† D L_L`. -/
theorem blockQuadOp_add_sgsLeftProxOp_eq_cholesky (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁)
    {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) :
    blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsLeftProxOp Q₁₂ Q₂₂ =
      (sgsLeftUpperFactor Q₁₂ Q₂₂).comp
        ((sgsDiagFactor Q₁₁ Q₂₂).comp (sgsLeftLowerFactor Q₁₂ Q₂₂)) := by
  rw [blockQuadOp_def, sgsLeftProxOp_def, blockOp_add, sgsLeftUpperFactor_def, sgsDiagFactor_def,
    sgsLeftLowerFactor_def, blockOp_comp, blockOp_comp]
  have h1 : (Q₁₂.comp (spdInv Q₂₂)).comp Q₂₂ = Q₁₂ := by
    rw [ContinuousLinearMap.comp_assoc, spdInv_comp hQ₂₂, ContinuousLinearMap.comp_id]
  have h2 : Q₂₂.comp ((spdInv Q₂₂).comp Q₁₂.adjoint) = Q₁₂.adjoint := by
    rw [← ContinuousLinearMap.comp_assoc, comp_spdInv hQ₂₂, ContinuousLinearMap.id_comp]
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add, h1, h2]
  congr 1

/-- Quadratic form expansion of `blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsLeftProxOp Q₁₂ Q₂₂`. -/
theorem inner_blockQuadOp_add_sgsLeftProxOp (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁)
    {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) (u : WithLp 2 (X₁ × X₂)) :
    ⟪u, (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsLeftProxOp Q₁₂ Q₂₂) u⟫ =
      ⟪(WithLp.ofLp u).1, Q₁₁ (WithLp.ofLp u).1⟫ +
        ⟪(WithLp.ofLp u).2 + spdInv Q₂₂ (Q₁₂.adjoint (WithLp.ofLp u).1),
          Q₂₂ ((WithLp.ofLp u).2 + spdInv Q₂₂ (Q₁₂.adjoint (WithLp.ofLp u).1))⟫ := by
  rw [blockQuadOp_add_sgsLeftProxOp_eq_cholesky Q₁₁ Q₁₂ hQ₂₂,
    ← adjoint_sgsLeftLowerFactor Q₁₂ hQ₂₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply]
  simp only [sgsLeftLowerFactor_def, sgsDiagFactor_def, WithLp.ofLp_fst, WithLp.ofLp_snd,
    blockOp_apply_fst, blockOp_apply_snd, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, zero_apply, zero_add, add_zero]
  rw [add_comm (spdInv Q₂₂ (Q₁₂.adjoint u.fst)) u.snd]

/-- Positive semidefiniteness of `Q + sgsLeftProxOp Q₁₂ Q₂₂` when `Q₁₁` is PSD and `Q₂₂` is SPD. -/
theorem inner_blockQuadOp_add_sgsLeftProxOp_nonneg {Q₁₁ : X₁ →L[ℝ] X₁}
    (hQ₁₁_psd : ∀ v : X₁, 0 ≤ ⟪v, Q₁₁ v⟫) (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂}
    (hQ₂₂ : IsSPD Q₂₂) (u : WithLp 2 (X₁ × X₂)) :
    0 ≤ ⟪u, (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsLeftProxOp Q₁₂ Q₂₂) u⟫ := by
  rw [inner_blockQuadOp_add_sgsLeftProxOp Q₁₁ Q₁₂ hQ₂₂ u]
  exact add_nonneg (hQ₁₁_psd _) (hQ₂₂.inner_nonneg _)

/-- **Strict positive definiteness of `Q + sgsLeftProxOp Q₁₂ Q₂₂`** when `Q₁₁, Q₂₂` are SPD. -/
theorem isSPD_blockQuadOp_add_sgsLeftProxOp {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) :
    IsSPD (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsLeftProxOp Q₁₂ Q₂₂) := by
  refine ⟨(isSelfAdjoint_blockQuadOp hQ₁₁.isSelfAdjoint Q₁₂ hQ₂₂.isSelfAdjoint).add
    (isSelfAdjoint_sgsLeftProxOp Q₁₂ hQ₂₂), fun u hu ↦ ?_⟩
  rw [inner_blockQuadOp_add_sgsLeftProxOp Q₁₁ Q₁₂ hQ₂₂ u]
  by_cases hu₁ : (WithLp.ofLp u).1 = 0
  · have hu₂ : (WithLp.ofLp u).2 ≠ 0 := fun h2 ↦ hu (by
      apply WithLp.ofLp_injective 2; exact Prod.ext hu₁ h2)
    rw [hu₁, map_zero, inner_zero_left, zero_add, map_zero, map_zero, add_zero]
    exact hQ₂₂.inner_pos hu₂
  · linarith [hQ₁₁.inner_pos hu₁,
      hQ₂₂.inner_nonneg ((WithLp.ofLp u).2 + spdInv Q₂₂ (Q₁₂.adjoint (WithLp.ofLp u).1))]

/-- Schur-complement equivalence: `blockQuadOp id Q₁₂ Q₂₂` is PSD iff `‖Q₁₂ y‖ ^ 2 ≤ ⟪y, Q₂₂ y⟫`. -/
theorem inner_blockQuadOp_id_nonneg_iff (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    (∀ u : WithLp 2 (X₁ × X₂),
      0 ≤ ⟪u, blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂ u⟫) ↔
      ∀ y : X₂, ‖Q₁₂ y‖ ^ 2 ≤ ⟪y, Q₂₂ y⟫ := by
  have hexp (w : X₁) (y : X₂) :
      ⟪WithLp.toLp 2 (w, y), blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂
          (WithLp.toLp 2 (w, y))⟫ =
        ‖w + Q₁₂ y‖ ^ 2 + (⟪y, Q₂₂ y⟫ - ‖Q₁₂ y‖ ^ 2) := by
    have hfst : ((blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂)
        (WithLp.toLp 2 (w, y))).ofLp.1 = w + Q₁₂ y := by simp
    have hsnd : ((blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂)
        (WithLp.toLp 2 (w, y))).ofLp.2 = Q₁₂.adjoint w + Q₂₂ y := by simp
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, hfst, hsnd, inner_add_right, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, norm_add_sq_real,
      real_inner_comm (Q₁₂ y) w]
    ring
  constructor
  · intro h y
    have hy := h (WithLp.toLp 2 (-(Q₁₂ y), y))
    rw [hexp, neg_add_cancel, norm_zero, sq, mul_zero, zero_add, sub_nonneg] at hy
    exact hy
  · intro h u
    have h1 := hexp (WithLp.ofLp u).1 (WithLp.ofLp u).2
    have h2 := h (WithLp.ofLp u).2
    rw [show WithLp.toLp 2 ((WithLp.ofLp u).1, (WithLp.ofLp u).2) = u from
      WithLp.ofLp_injective 2 rfl] at h1
    linarith [sq_nonneg ‖(WithLp.ofLp u).1 + Q₁₂ (WithLp.ofLp u).2‖]

/-- When `Q₂₂ = Q₁₂† Q₁₂`, `blockQuadOp id Q₁₂ Q₂₂` is automatically positive semidefinite. -/
theorem inner_blockQuadOp_id_nonneg_of_comp (Q₁₂ : X₂ →L[ℝ] X₁) :
    ∀ u : WithLp 2 (X₁ × X₂),
      0 ≤ ⟪u, blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ (Q₁₂.adjoint.comp Q₁₂) u⟫ :=
  (inner_blockQuadOp_id_nonneg_iff Q₁₂ (Q₁₂.adjoint.comp Q₁₂)).2 fun y ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]

/-- Smooth second-block optimal response `y_opt(w) = -Q₂₂⁻¹ (Q₁₂† w + c₂)`. -/
def sgsCompositeStepY (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₂ : X₂) (w : X₁) : X₂ :=
  -(spdInv Q₂₂ (Q₁₂.adjoint w + c₂))

/-- Defining formula for `Optimization.sgsCompositeStepY`. -/
theorem sgsCompositeStepY_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₂ : X₂) (w : X₁) :
    sgsCompositeStepY Q₁₂ Q₂₂ c₂ w = -(spdInv Q₂₂ (Q₁₂.adjoint w + c₂)) := rfl

/-- Affine extrapolation compatibility of `sgsCompositeStepY`. -/
theorem sgsCompositeStepY_extrap (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₂ : X₂)
    (w₁ w₀ : X₁) (α : ℝ) :
    sgsCompositeStepY Q₁₂ Q₂₂ c₂ (w₁ + α • (w₁ - w₀)) =
      sgsCompositeStepY Q₁₂ Q₂₂ c₂ w₁ +
        α • (sgsCompositeStepY Q₁₂ Q₂₂ c₂ w₁ - sgsCompositeStepY Q₁₂ Q₂₂ c₂ w₀) := by
  simp only [sgsCompositeStepY_def, map_add, map_sub, map_smul]
  module

/-- Three-step backward–forward composite `sGS` sweep relation (`yHat → wPlus → yPlus`). -/
def IsSgsCompositeSweep (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (c₁ : X₁) (c₂ : X₂) (g : X₁ → EReal) (wTilde wPlus : X₁) (yPlus : X₂) : Prop :=
  let yHat := sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde
  (∀ w : X₁,
    (((1 / 2 : ℝ) * ⟪wPlus, Q₁₁ wPlus⟫ + ⟪Q₁₂ yHat + c₁, wPlus⟫ : ℝ) : EReal) + g wPlus ≤
      (((1 / 2 : ℝ) * ⟪w, Q₁₁ w⟫ + ⟪Q₁₂ yHat + c₁, w⟫ : ℝ) : EReal) + g w) ∧
    yPlus = sgsCompositeStepY Q₁₂ Q₂₂ c₂ wPlus

/-- Defining formula for `Optimization.IsSgsCompositeSweep`. -/
theorem isSgsCompositeSweep_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (c₁ : X₁) (c₂ : X₂) (g : X₁ → EReal) (wTilde wPlus : X₁) (yPlus : X₂) :
    IsSgsCompositeSweep Q₁₁ Q₁₂ Q₂₂ c₁ c₂ g wTilde wPlus yPlus =
      (let yHat := sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde
      (∀ w : X₁,
        (((1 / 2 : ℝ) * ⟪wPlus, Q₁₁ wPlus⟫ + ⟪Q₁₂ yHat + c₁, wPlus⟫ : ℝ) : EReal) + g wPlus ≤
          (((1 / 2 : ℝ) * ⟪w, Q₁₁ w⟫ + ⟪Q₁₂ yHat + c₁, w⟫ : ℝ) : EReal) + g w) ∧
        yPlus = sgsCompositeStepY Q₁₂ Q₂₂ c₂ wPlus) := rfl

/-- Unfolding equivalence for `Optimization.IsSgsCompositeSweep`. -/
@[simp, grind =]
theorem isSgsCompositeSweep_iff {Q₁₁ : X₁ →L[ℝ] X₁} {Q₁₂ : X₂ →L[ℝ] X₁} {Q₂₂ : X₂ →L[ℝ] X₂}
    {c₁ : X₁} {c₂ : X₂} {g : X₁ → EReal} {wTilde wPlus : X₁} {yPlus : X₂} :
    IsSgsCompositeSweep Q₁₁ Q₁₂ Q₂₂ c₁ c₂ g wTilde wPlus yPlus ↔
      (let yHat := sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde
      (∀ w : X₁,
        (((1 / 2 : ℝ) * ⟪wPlus, Q₁₁ wPlus⟫ + ⟪Q₁₂ yHat + c₁, wPlus⟫ : ℝ) : EReal) + g wPlus ≤
          (((1 / 2 : ℝ) * ⟪w, Q₁₁ w⟫ + ⟪Q₁₂ yHat + c₁, w⟫ : ℝ) : EReal) + g w) ∧
        yPlus = sgsCompositeStepY Q₁₂ Q₂₂ c₂ wPlus) := Iff.rfl

/-- **Three-step composite sGS decomposition theorem:** any `IsSgsCompositeSweep` solves the
`VM-APG` subproblem in metric `Q + sgsLeftProxOp Q₁₂ Q₂₂` at `(wTilde, yTilde)` for all `yTilde`. -/
theorem isVmProxStep_of_isSgsCompositeSweep {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSelfAdjoint Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) (c₁ : X₁) (c₂ : X₂)
    {g : X₁ → EReal} {wTilde wPlus : X₁} {yPlus : X₂}
    (hsweep : IsSgsCompositeSweep Q₁₁ Q₁₂ Q₂₂ c₁ c₂ g wTilde wPlus yPlus) (yTilde : X₂) :
    let Q := blockQuadOp Q₁₁ Q₁₂ Q₂₂
    let S := sgsLeftProxOp Q₁₂ Q₂₂
    let c := WithLp.toLp 2 (c₁, c₂)
    let f : WithLp 2 (X₁ × X₂) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
    let grad : WithLp 2 (X₁ × X₂) → WithLp 2 (X₁ × X₂) := fun u ↦ Q u + c
    let gComp : WithLp 2 (X₁ × X₂) → EReal := fun u ↦ g (WithLp.ofLp u).1
    IsVmProxStep (Q + S) f grad gComp (WithLp.toLp 2 (wTilde, yTilde))
      (WithLp.toLp 2 (wPlus, yPlus)) := by
  dsimp only
  set Q := blockQuadOp Q₁₁ Q₁₂ Q₂₂; set S := sgsLeftProxOp Q₁₂ Q₂₂
  set c := WithLp.toLp 2 (c₁, c₂)
  set f : WithLp 2 (X₁ × X₂) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
  set gComp : WithLp 2 (X₁ × X₂) → EReal := fun u ↦ g (WithLp.ofLp u).1
  have hQ : IsSelfAdjoint Q := isSelfAdjoint_blockQuadOp hQ₁₁ Q₁₂ hQ₂₂.isSelfAdjoint
  set yHat : X₂ := sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde
  set a₀ : X₂ := Q₁₂.adjoint wTilde + c₂
  set const : ℝ := (1 / 2 : ℝ) * ⟪a₀, spdInv Q₂₂ a₀⟫ + ⟪c₂, yHat⟫
  have hquad_id (w : X₁) (y : X₂) :
      f (WithLp.toLp 2 (w, y)) +
          (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (w, y) - WithLp.toLp 2 (wTilde, yTilde),
            S (WithLp.toLp 2 (w, y) - WithLp.toLp 2 (wTilde, yTilde))⟫ =
        ((1 / 2 : ℝ) * ⟪w, Q₁₁ w⟫ + ⟪Q₁₂ yHat + c₁, w⟫) +
          (1 / 2 : ℝ) * ⟪y - sgsCompositeStepY Q₁₂ Q₂₂ c₂ w,
            Q₂₂ (y - sgsCompositeStepY Q₁₂ Q₂₂ c₂ w)⟫ + const := by
    set u := WithLp.toLp 2 (w, y); set yOpt := sgsCompositeStepY Q₁₂ Q₂₂ c₂ w
    set aw := Q₁₂.adjoint w + c₂
    have hyOpt : Q₂₂ yOpt = -aw := by
      dsimp only [yOpt]; rw [sgsCompositeStepY_def, map_neg, apply_spdInv hQ₂₂]
    have hQ₂₂_diff :
        ⟪y - yOpt, Q₂₂ (y - yOpt)⟫ = ⟪y, Q₂₂ y⟫ + 2 * ⟪aw, y⟫ + ⟪yOpt, Q₂₂ yOpt⟫ := by
      have hsymm : ⟪yOpt, Q₂₂ y⟫ = ⟪y, Q₂₂ yOpt⟫ := by rw [hQ₂₂.inner_symm, real_inner_comm]
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm, hyOpt, inner_neg_right,
        real_inner_comm y aw]
      ring
    have hyOpt_quad : ⟪yOpt, Q₂₂ yOpt⟫ = ⟪aw, spdInv Q₂₂ aw⟫ := by
      dsimp only [yOpt]
      rw [sgsCompositeStepY_def, map_neg, inner_neg_left, inner_neg_right, neg_neg,
        apply_spdInv hQ₂₂, real_inner_comm]
    have hS_term :
        ⟪u - WithLp.toLp 2 (wTilde, yTilde), S (u - WithLp.toLp 2 (wTilde, yTilde))⟫ =
          ⟪aw - a₀, spdInv Q₂₂ (aw - a₀)⟫ := by
      rw [show u - WithLp.toLp 2 (wTilde, yTilde) = WithLp.toLp 2 (w - wTilde, y - yTilde) from
        WithLp.ofLp_injective 2 (by ext <;> simp [u]), inner_sgsLeftProxOp_eq,
        WithLp.ofLp_toLp, show Q₁₂.adjoint (w - wTilde) = aw - a₀ by
          simp only [aw, a₀, map_sub]; abel]
    have hL₂₂_exp :
        ⟪aw - a₀, spdInv Q₂₂ (aw - a₀)⟫ =
          ⟪aw, spdInv Q₂₂ aw⟫ - 2 * ⟪aw, spdInv Q₂₂ a₀⟫ + ⟪a₀, spdInv Q₂₂ a₀⟫ := by
      have hsymm : ⟪a₀, spdInv Q₂₂ aw⟫ = ⟪aw, spdInv Q₂₂ a₀⟫ := by
        rw [(isSPD_spdInv hQ₂₂).inner_symm, real_inner_comm]
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm]; ring
    have hyHat_eq : -⟪aw, spdInv Q₂₂ a₀⟫ = ⟪Q₁₂ yHat, w⟫ + ⟪c₂, yHat⟫ := by
      have hcomm : ⟪w, Q₁₂ yHat⟫ = ⟪Q₁₂ yHat, w⟫ := real_inner_comm _ _
      rw [show aw = Q₁₂.adjoint w + c₂ from rfl, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, show spdInv Q₂₂ a₀ = -yHat from (neg_neg _).symm,
        map_neg, inner_neg_right, inner_neg_right, hcomm]
      ring
    have hf_exp : f u = (1 / 2 : ℝ) * ⟪w, Q₁₁ w⟫ + ⟪c₁, w⟫ +
        (1 / 2 : ℝ) * ⟪y, Q₂₂ y⟫ + ⟪aw, y⟫ := by
      have hQf : (Q u).ofLp.1 = Q₁₁ w + Q₁₂ y := blockQuadOp_apply_fst Q₁₁ Q₁₂ Q₂₂ u
      have hQs : (Q u).ofLp.2 = Q₁₂.adjoint w + Q₂₂ y := blockQuadOp_apply_snd Q₁₁ Q₁₂ Q₂₂ u
      have hc1 : c.ofLp.1 = c₁ := rfl
      have hc2 : c.ofLp.2 = c₂ := rfl
      dsimp only [f]
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hQf, hQs, hc1, hc2, WithLp.ofLp_toLp]
      dsimp only
      have hwy : ⟪w, Q₁₂ y⟫ = ⟪Q₁₂ y, w⟫ := real_inner_comm _ _
      rw [inner_add_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
        show aw = Q₁₂.adjoint w + c₂ from rfl, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, hwy]
      ring
    have hinner_w : ⟪Q₁₂ yHat + c₁, w⟫ = ⟪Q₁₂ yHat, w⟫ + ⟪c₁, w⟫ := inner_add_left _ _ _
    dsimp only [const]; linarith
  intro z
  rcases eq_or_ne (g (WithLp.ofLp z).1) ⊤ with hz_top | hz_top
  · simp only [vmProxSubprobObj_def, show gComp z = ⊤ from hz_top, EReal.coe_add_top, le_top]
  obtain ⟨hw_min, hyPlus_eq⟩ := hsweep
  rw [vmProxSubprobObj_add_eq hQ S c gComp (WithLp.toLp 2 (wTilde, yTilde))
    (WithLp.toLp 2 (wPlus, yPlus)),
    vmProxSubprobObj_add_eq hQ S c gComp (WithLp.toLp 2 (wTilde, yTilde)) z,
    show z = WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) from
      WithLp.ofLp_injective 2 rfl]
  change ((f (WithLp.toLp 2 (wPlus, yPlus)) + _ : ℝ) : EReal) + g wPlus ≤
    ((f (WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2)) + _ : ℝ) : EReal) +
      g (WithLp.ofLp z).1
  rw [hquad_id wPlus yPlus, hquad_id (WithLp.ofLp z).1 (WithLp.ofLp z).2, hyPlus_eq, sub_self,
    map_zero, inner_zero_right, mul_zero, add_zero]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪(WithLp.ofLp z).2 - sgsCompositeStepY Q₁₂ Q₂₂ c₂ (WithLp.ofLp z).1,
      Q₂₂ ((WithLp.ofLp z).2 - sgsCompositeStepY Q₁₂ Q₂₂ c₂ (WithLp.ofLp z).1)⟫ :=
    mul_nonneg (by positivity) (hQ₂₂.inner_nonneg _)
  have hadd_le :
      (((1 / 2 : ℝ) * ⟪wPlus, Q₁₁ wPlus⟫ + ⟪Q₁₂ yHat + c₁, wPlus⟫ + const : ℝ) : EReal) +
          g wPlus ≤
        (((1 / 2 : ℝ) * ⟪(WithLp.ofLp z).1, Q₁₁ (WithLp.ofLp z).1⟫ +
            ⟪Q₁₂ yHat + c₁, (WithLp.ofLp z).1⟫ + const : ℝ) : EReal) + g (WithLp.ofLp z).1 := by
    have hm := add_le_add_right (hw_min (WithLp.ofLp z).1) (const : EReal)
    simpa only [EReal.coe_add, add_assoc, add_comm (const : EReal),
      add_left_comm (const : EReal)] using hm
  have hconst_le :
      (1 / 2 : ℝ) * ⟪(WithLp.ofLp z).1, Q₁₁ (WithLp.ofLp z).1⟫ +
          ⟪Q₁₂ yHat + c₁, (WithLp.ofLp z).1⟫ + const ≤
        (1 / 2 : ℝ) * ⟪(WithLp.ofLp z).1, Q₁₁ (WithLp.ofLp z).1⟫ +
          ⟪Q₁₂ yHat + c₁, (WithLp.ofLp z).1⟫ +
          (1 / 2 : ℝ) * ⟪(WithLp.ofLp z).2 - sgsCompositeStepY Q₁₂ Q₂₂ c₂ (WithLp.ofLp z).1,
            Q₂₂ ((WithLp.ofLp z).2 - sgsCompositeStepY Q₁₂ Q₂₂ c₂ (WithLp.ofLp z).1)⟫ +
          const := by linarith
  exact hadd_le.trans (add_le_add_left (EReal.coe_le_coe_iff.2 hconst_le) _)

/-- Closed-form first-block proximal step when `Q₁₁ = id`. -/
def sgsIdStepW (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (wTilde : X₁) : X₁ :=
  TauCeti.proximalMap g 1 (-(Q₁₂ (sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde) + c₁))

/-- Defining formula for `Optimization.sgsIdStepW`. -/
theorem sgsIdStepW_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (wTilde : X₁) :
    sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g wTilde =
      TauCeti.proximalMap g 1 (-(Q₁₂ (sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde) + c₁)) := rfl

/-- `sgsIdStepW` with `sgsCompositeStepY` yields a valid `IsSgsCompositeSweep` for `Q₁₁ = id`. -/
theorem isSgsCompositeSweep_sgsIdStepW (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (c₁ : X₁) (c₂ : X₂) {g : X₁ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : X₁ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (wTilde : X₁) :
    IsSgsCompositeSweep (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂ c₁ c₂ g wTilde
      (sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g wTilde)
      (sgsCompositeStepY Q₁₂ Q₂₂ c₂ (sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g wTilde)) := by
  refine ⟨fun w ↦ ?_, rfl⟩
  set yHat := sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde; set u := -(Q₁₂ yHat + c₁)
  set wPlus := TauCeti.proximalMap g 1 u
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent hg hconv hlsc one_pos u
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hmem
  have hmin := hmem w
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div one_pos, dist_eq_norm, NNReal.coe_one,
    mul_one] at hmin
  have hrew (v : X₁) :
      ((1 / 2 : ℝ) * ⟪v, ContinuousLinearMap.id ℝ X₁ v⟫ + ⟪Q₁₂ yHat + c₁, v⟫ : ℝ) =
        ‖u - v‖ ^ 2 / 2 - ‖u‖ ^ 2 / 2 := by
    rw [ContinuousLinearMap.id_apply, norm_sub_sq_real, real_inner_self_eq_norm_sq,
      show Q₁₂ yHat + c₁ = -u from (neg_neg _).symm, inner_neg_left]; ring
  rw [sgsIdStepW_def, show -(Q₁₂ (sgsCompositeStepY Q₁₂ Q₂₂ c₂ wTilde) + c₁) = u from rfl]
  change (((1 / 2 : ℝ) * ⟪wPlus, ContinuousLinearMap.id ℝ X₁ wPlus⟫ +
      ⟪Q₁₂ yHat + c₁, wPlus⟫ : ℝ) : EReal) + g wPlus ≤
    (((1 / 2 : ℝ) * ⟪w, ContinuousLinearMap.id ℝ X₁ w⟫ + ⟪Q₁₂ yHat + c₁, w⟫ : ℝ) : EReal) + g w
  rw [hrew wPlus, hrew w]
  have hid1 (v : X₁) :
      g v + ((‖u - v‖ ^ 2 / 2 : ℝ) : EReal) + ((-(‖u‖ ^ 2 / 2) : ℝ) : EReal) =
        ((‖u - v‖ ^ 2 / 2 - ‖u‖ ^ 2 / 2 : ℝ) : EReal) + g v := by
    rw [add_assoc, ← EReal.coe_add, add_comm (g v), ← sub_eq_add_neg]
  have hshift := add_le_add_left hmin ((-(‖u‖ ^ 2 / 2) : ℝ) : EReal)
  change g wPlus + ((‖u - wPlus‖ ^ 2 / 2 : ℝ) : EReal) + ((-(‖u‖ ^ 2 / 2) : ℝ) : EReal) ≤
      g w + ((‖u - w‖ ^ 2 / 2 : ℝ) : EReal) + ((-(‖u‖ ^ 2 / 2) : ℝ) : EReal) at hshift
  rwa [hid1 wPlus, hid1 w] at hshift

/-- Coupled state recursion `(w_k, wTilde_k)` for constructive `sGS-APG`. -/
def sgsApgState (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) : ℕ → X₁ × X₁
  | 0 => (w₀, w₀)
  | k + 1 =>
    let p := sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k
    let wNext := sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g p.2
    (wNext, wNext + ((t k - 1) / t (k + 1)) • (wNext - p.1))

/-- Initial state `sgsApgState ... 0 = (w₀, w₀)`. -/
@[simp, grind =]
theorem sgsApgState_zero (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) :
    sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ 0 = (w₀, w₀) := rfl

/-- Successor step for `sgsApgState`. -/
@[simp, grind =]
theorem sgsApgState_succ (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) :
    sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ (k + 1) =
      (sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).2,
        sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).2 +
          ((t k - 1) / t (k + 1)) •
            (sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).2 -
              (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).1)) := rfl

/-- Recursive characterization of `Optimization.sgsApgState`. -/
theorem sgsApgState_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) :
    sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k =
      Nat.casesOn k (w₀, w₀) fun m ↦
        let p := sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ m
        let wNext := sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g p.2
        (wNext, wNext + ((t m - 1) / t (m + 1)) • (wNext - p.1)) := by
  cases k <;> rfl

/-- Primal first-block iterate `w_k` of constructive `sGS-APG`. -/
def sgsApgW (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) : X₁ :=
  (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).1

/-- Defining formula for `Optimization.sgsApgW`. -/
theorem sgsApgW_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) :
    sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ k = (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).1 := rfl

/-- Extrapolated first-block iterate `wTilde_k` of constructive `sGS-APG`. -/
def sgsApgWTilde (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) : X₁ :=
  (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).2

/-- Defining formula for `Optimization.sgsApgWTilde`. -/
theorem sgsApgWTilde_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) :
    sgsApgWTilde Q₁₂ Q₂₂ c₁ c₂ g t w₀ k = (sgsApgState Q₁₂ Q₂₂ c₁ c₂ g t w₀ k).2 := rfl

/-- Second-block iterate `y_k = sgsCompositeStepY Q₁₂ Q₂₂ c₂ (w_k)` of constructive `sGS-APG`. -/
def sgsApgY (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) : X₂ :=
  sgsCompositeStepY Q₁₂ Q₂₂ c₂ (sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ k)

/-- Defining formula for `Optimization.sgsApgY`. -/
theorem sgsApgY_def (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) :
    sgsApgY Q₁₂ Q₂₂ c₁ c₂ g t w₀ k =
      sgsCompositeStepY Q₁₂ Q₂₂ c₂ (sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ k) := rfl

/-- Initial primal iterate `sgsApgW ... 0 = w₀`. -/
@[simp, grind =]
theorem sgsApgW_zero (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) :
    sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ 0 = w₀ := rfl

/-- Initial extrapolated iterate `sgsApgWTilde ... 0 = w₀`. -/
@[simp, grind =]
theorem sgsApgWTilde_zero (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) :
    sgsApgWTilde Q₁₂ Q₂₂ c₁ c₂ g t w₀ 0 = w₀ := rfl

/-- Successor primal iterate `sgsApgW ... (k + 1) = sgsIdStepW ... (sgsApgWTilde ... k)`. -/
@[simp, grind =]
theorem sgsApgW_succ (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) :
    sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ (k + 1) =
      sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ g (sgsApgWTilde Q₁₂ Q₂₂ c₁ c₂ g t w₀ k) := rfl

/-- Successor extrapolated iterate `sgsApgWTilde ... (k + 1)`. -/
@[simp, grind =]
theorem sgsApgWTilde_succ (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (c₁ : X₁) (c₂ : X₂)
    (g : X₁ → EReal) (t : ℕ → ℝ) (w₀ : X₁) (k : ℕ) :
    sgsApgWTilde Q₁₂ Q₂₂ c₁ c₂ g t w₀ (k + 1) =
      sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ (k + 1) +
        ((t k - 1) / t (k + 1)) •
          (sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ (k + 1) - sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ k) := rfl

/-- Constructive `sGS-APG` produces a valid `IsVmApgSeq` in metric `Q + sgsLeftProxOp Q₁₂ Q₂₂`. -/
theorem isVmApgSeq_sgsApg (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂)
    (c₁ : X₁) (c₂ : X₂) {g : X₁ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : X₁ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t) (w₀ : X₁) :
    let Q := blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂
    let S := sgsLeftProxOp Q₁₂ Q₂₂
    let c := WithLp.toLp 2 (c₁, c₂)
    let f : WithLp 2 (X₁ × X₂) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
    let grad : WithLp 2 (X₁ × X₂) → WithLp 2 (X₁ × X₂) := fun u ↦ Q u + c
    let gComp : WithLp 2 (X₁ × X₂) → EReal := fun u ↦ g (WithLp.ofLp u).1
    let x := fun k ↦ WithLp.toLp 2 (sgsApgW Q₁₂ Q₂₂ c₁ c₂ g t w₀ k,
      sgsApgY Q₁₂ Q₂₂ c₁ c₂ g t w₀ k)
    let y := fun k ↦ WithLp.toLp 2 (sgsApgWTilde Q₁₂ Q₂₂ c₁ c₂ g t w₀ k,
      sgsCompositeStepY Q₁₂ Q₂₂ c₂ (sgsApgWTilde Q₁₂ Q₂₂ c₁ c₂ g t w₀ k))
    IsVmApgSeq (Q + S) f grad gComp x y t := by
  dsimp only
  refine ⟨by simp [sgsApgY_def], ht, fun k ↦ ⟨?_, ?_⟩⟩
  · exact isVmProxStep_of_isSgsCompositeSweep isSPD_id.isSelfAdjoint Q₁₂ hQ₂₂ c₁ c₂
      (isSgsCompositeSweep_sgsIdStepW Q₁₂ Q₂₂ c₁ c₂ hg hconv hlsc _)
      (sgsCompositeStepY Q₁₂ Q₂₂ c₂ (sgsApgWTilde Q₁₂ Q₂₂ c₁ c₂ g t w₀ k))
  · apply WithLp.ofLp_injective 2; ext
    · simp [sgsApgWTilde_succ]
    · simp only [sgsApgWTilde_succ, sgsApgY_def, WithLp.ofLp_add, WithLp.ofLp_smul,
        WithLp.ofLp_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
      exact sgsCompositeStepY_extrap Q₁₂ Q₂₂ c₂ _ _ _

/-- **`O(1 / (k + 2)^2)` convergence rate of constructive `sGS-APG`.** -/
theorem compositeObj_sub_le_sgsApg (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂)
    (hQ_psd : ∀ u : WithLp 2 (X₁ × X₂),
      0 ≤ ⟪u, blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂ u⟫)
    (c₁ : X₁) (c₂ : X₂) {g : X₁ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : X₁ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (w₀ : X₁) {z : WithLp 2 (X₁ × X₂)} (hz : g (WithLp.ofLp z).1 ≠ ⊤) (k : ℕ) :
    let Q := blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂
    let S := sgsLeftProxOp Q₁₂ Q₂₂
    let c := WithLp.toLp 2 (c₁, c₂)
    let f : WithLp 2 (X₁ × X₂) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫ + ⟪c, u⟫
    let gComp : WithLp 2 (X₁ × X₂) → EReal := fun u ↦ g (WithLp.ofLp u).1
    let x₀ := WithLp.toLp 2 (w₀, sgsCompositeStepY Q₁₂ Q₂₂ c₂ w₀)
    let xNext := WithLp.toLp 2 (sgsApgW Q₁₂ Q₂₂ c₁ c₂ g TauCeti.nesterovWeight w₀ (k + 1),
      sgsApgY Q₁₂ Q₂₂ c₁ c₂ g TauCeti.nesterovWeight w₀ (k + 1))
    TauCeti.compositeObj f gComp xNext - TauCeti.compositeObj f gComp z ≤
      (2 / ((k : ℝ) + 2) ^ 2) * ⟪x₀ - z, (Q + S) (x₀ - z)⟫ := by
  dsimp only
  set Q := blockQuadOp (ContinuousLinearMap.id ℝ X₁) Q₁₂ Q₂₂
  set S := sgsLeftProxOp Q₁₂ Q₂₂; set c := WithLp.toLp 2 (c₁, c₂)
  set gComp : WithLp 2 (X₁ × X₂) → EReal := fun u ↦ g (WithLp.ofLp u).1
  have hQ : IsSelfAdjoint Q :=
    isSelfAdjoint_blockQuadOp isSPD_id.isSelfAdjoint Q₁₂ hQ₂₂.isSelfAdjoint
  have hgComp : TauCeti.IsProper gComp := by
    obtain ⟨wStar, hwStar⟩ := hg.exists_ne_top
    exact TauCeti.isProper_iff.mpr ⟨fun u ↦ hg.ne_bot _, ⟨WithLp.toLp 2 (wStar, 0), hwStar⟩⟩
  have hconvComp : Convex ℝ {p : WithLp 2 (X₁ × X₂) × ℝ | gComp p.1 ≤ p.2} := by
    let L : WithLp 2 (X₁ × X₂) × ℝ →ₗ[ℝ] X₁ × ℝ :=
      { toFun := fun p ↦ ((WithLp.ofLp p.1).1, p.2), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    exact hconv.linear_preimage L
  have hrate := compositeObj_sub_le_of_isVmApgSeq_nesterovWeight
    (hQ.add (isSelfAdjoint_sgsLeftProxOp Q₁₂ hQ₂₂))
    (inner_blockQuadOp_add_sgsLeftProxOp_nonneg isSPD_id.inner_nonneg Q₁₂ hQ₂₂)
    hgComp hconvComp (quadratic_majorized_add_of_nonneg hQ (inner_sgsLeftProxOp_nonneg hQ₂₂ Q₁₂) c)
    (quadratic_convex_of_nonneg hQ hQ_psd c)
    (isVmApgSeq_sgsApg Q₁₂ hQ₂₂ c₁ c₂ hg hconv hlsc
      TauCeti.isNesterovWeightSeq_nesterovWeight w₀) hz k
  simpa only [sgsApgW_zero, sgsApgY_def] using hrate

end SgsLeftDecomposition

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma indicator_ici_one_props :
    let g : ℝ → EReal := fun w ↦ if (1 : ℝ) ≤ w then (0 : EReal) else ⊤
    TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g := by
  let g : ℝ → EReal := fun w ↦ if (1 : ℝ) ≤ w then (0 : EReal) else ⊤
  refine ⟨TauCeti.isProper_iff.mpr ⟨fun w ↦ by split_ifs <;> simp, ⟨1, by simp⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    by_cases hp1 : (1 : ℝ) ≤ p.1 <;> by_cases hq1 : (1 : ℝ) ≤ q.1
    · simp only [hp1, hq1, ↓reduceIte, EReal.coe_nonneg] at hp hq
      have hcomb : (1 : ℝ) ≤ (a • p + b • q).1 := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
      simp only [hcomb, ↓reduceIte, Prod.snd_add, Prod.smul_snd, smul_eq_mul, EReal.coe_nonneg]
      nlinarith
    · simp [hq1] at hq
    · simp [hp1] at hp
    · simp [hp1] at hp
  · intro u a ha
    by_cases hu : (1 : ℝ) ≤ u
    · simp only [hu, ↓reduceIte] at ha
      exact Filter.Eventually.of_forall fun v ↦ by
        dsimp only [g]; split_ifs
        · exact ha
        · exact lt_of_lt_of_le ha le_top
    · filter_upwards [Iio_mem_nhds (not_le.mp hu)] with v hv
      simp only [not_le.mpr hv, ↓reduceIte]
      exact lt_top_iff_ne_top.mpr fun htop ↦ not_top_lt (htop ▸ ha)

/-- **Active singular-Hessian `sGS-APG` witness on `WithLp 2 (ℝ × ℝ)`** (`(w + y)^2 / 2` with
`g = δ_{[1, ∞)}`). -/
theorem exists_singular_sgsApg_witness :
    ∃ (Q₁₂ Q₂₂ : ℝ →L[ℝ] ℝ) (g : ℝ → EReal) (x y : ℕ → WithLp 2 (ℝ × ℝ)),
      let Q := blockQuadOp (ContinuousLinearMap.id ℝ ℝ) Q₁₂ Q₂₂
      let S := sgsLeftProxOp Q₁₂ Q₂₂
      let f : WithLp 2 (ℝ × ℝ) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫
      let grad : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun u ↦ Q u
      let gComp : WithLp 2 (ℝ × ℝ) → EReal := fun u ↦ g (WithLp.ofLp u).1
      let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, -1)
      IsSPD Q₂₂ ∧ ¬ Function.Injective Q ∧ IsSPD (Q + S) ∧
        TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
        x 1 ≠ x 0 ∧
        IsSgsCompositeSweep (ContinuousLinearMap.id ℝ ℝ) Q₁₂ Q₂₂ 0 0 g
          (WithLp.ofLp (y 0)).1 (WithLp.ofLp (x 1)).1 (WithLp.ofLp (x 1)).2 ∧
        IsVmApgSeq (Q + S) f grad gComp x y TauCeti.nesterovWeight ∧
        (∀ k : ℕ, 0 ≤ TauCeti.compositeObj f gComp (x (k + 1)) - TauCeti.compositeObj f gComp z ∧
          TauCeti.compositeObj f gComp (x (k + 1)) - TauCeti.compositeObj f gComp z ≤
            (2 / ((k : ℝ) + 2) ^ 2) * ⟪x 0 - z, (Q + S) (x 0 - z)⟫) := by
  let idR : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let g : ℝ → EReal := fun w ↦ if (1 : ℝ) ≤ w then (0 : EReal) else ⊤
  obtain ⟨hg_prop, hg_conv, hg_lsc⟩ := indicator_ici_one_props
  have hQ_not_inj : ¬ Function.Injective (blockQuadOp idR idR idR) := fun hinj ↦ by
    have hzero : blockQuadOp idR idR idR (WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ))) =
        blockQuadOp idR idR idR 0 := by
      rw [map_zero]; apply WithLp.ofLp_injective 2; apply Prod.ext
      · simp [idR]
      · simp [idR, ContinuousLinearMap.adjoint_id]
    have heq := congr_arg (fun u ↦ (WithLp.ofLp u).1) (hinj hzero)
    norm_num at heq
  have hQ_psd : ∀ u : WithLp 2 (ℝ × ℝ), 0 ≤ ⟪u, blockQuadOp idR idR idR u⟫ := by
    have hcomp : idR.adjoint.comp idR = idR := by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]
    simpa only [hcomp] using inner_blockQuadOp_id_nonneg_of_comp idR
  let x : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦
    WithLp.toLp 2 (sgsApgW idR idR 0 0 g TauCeti.nesterovWeight 0 k,
      sgsApgY idR idR 0 0 g TauCeti.nesterovWeight 0 k)
  let y : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦
    WithLp.toLp 2 (sgsApgWTilde idR idR 0 0 g TauCeti.nesterovWeight 0 k,
      sgsCompositeStepY idR idR 0 (sgsApgWTilde idR idR 0 0 g TauCeti.nesterovWeight 0 k))
  have hx1_w : sgsApgW idR idR 0 0 g TauCeti.nesterovWeight 0 1 = 1 := by
    rw [sgsApgW_succ, sgsApgWTilde_zero, sgsIdStepW_def, sgsCompositeStepY_def]
    simp only [idR, ContinuousLinearMap.adjoint_id, map_zero, add_zero, neg_zero]
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc one_pos,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro w
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div one_pos, dist_eq_norm, NNReal.coe_one,
      mul_one, Real.norm_eq_abs, sq_abs]
    by_cases hw : (1 : ℝ) ≤ w
    · simp only [hw, le_rfl, ↓reduceIte, zero_add, EReal.coe_le_coe_iff]
      norm_num; nlinarith
    · simp [hw]
  have hx_ne : x 1 ≠ x 0 := fun heq ↦ by
    have h1 : sgsApgW idR idR 0 0 g TauCeti.nesterovWeight 0 1 = 0 := by
      simpa [x] using congr_arg (fun u ↦ (WithLp.ofLp u).1) heq
    linarith
  have htraj : IsVmApgSeq (blockQuadOp idR idR idR + sgsLeftProxOp idR idR)
      (fun u ↦ (1 / 2 : ℝ) * ⟪u, blockQuadOp idR idR idR u⟫)
      (fun u ↦ blockQuadOp idR idR idR u) (fun u ↦ g (WithLp.ofLp u).1)
      x y TauCeti.nesterovWeight := by
    have hbase := isVmApgSeq_sgsApg idR isSPD_id 0 0 hg_prop hg_conv hg_lsc
      TauCeti.isNesterovWeightSeq_nesterovWeight 0
    have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    dsimp only [idR, g] at hbase ⊢
    simpa only [hz0, inner_zero_left, add_zero] using hbase
  have hsweep0 : IsSgsCompositeSweep idR idR idR 0 0 g (WithLp.ofLp (y 0)).1
      (WithLp.ofLp (x 1)).1 (WithLp.ofLp (x 1)).2 :=
    isSgsCompositeSweep_sgsIdStepW idR idR 0 0 hg_prop hg_conv hg_lsc 0
  refine ⟨idR, idR, g, x, y, isSPD_id, hQ_not_inj,
    isSPD_blockQuadOp_add_sgsLeftProxOp isSPD_id idR isSPD_id, hg_prop, hg_conv, hg_lsc, hx_ne,
    hsweep0, htraj, fun k ↦ ⟨?_, ?_⟩⟩
  · have hx_dom := apply_x_succ_ne_top_of_isVmApgSeq
      ⟨WithLp.toLp 2 (1, 0), by simp [g]⟩ htraj k
    have hx_ge1 : (1 : ℝ) ≤ (WithLp.ofLp (x (k + 1))).1 := by
      by_contra! hlt
      have hnot : ¬ (1 : ℝ) ≤ (WithLp.ofLp (x (k + 1))).1 := not_le.mpr hlt
      change g (WithLp.ofLp (x (k + 1))).1 ≠ ⊤ at hx_dom
      simp only [g, hnot, ↓reduceIte] at hx_dom
      exact hx_dom rfl
    have hgx : (g (WithLp.ofLp (x (k + 1))).1).toReal = 0 := by
      dsimp only [g]; simp only [hx_ge1, ↓reduceIte, EReal.toReal_zero]
    have hgz : (g (WithLp.ofLp (WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ)))).1).toReal = 0 := by
      simp [g]
    have hQz : blockQuadOp idR idR idR (WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ))) = 0 := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [idR, ContinuousLinearMap.adjoint_id]
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, hgx, hgz, hQz]
    simp only [inner_zero_right, mul_zero, add_zero, sub_zero]
    exact mul_nonneg (by positivity) (hQ_psd _)
  · have hrate := compositeObj_sub_le_sgsApg idR isSPD_id hQ_psd 0 0 hg_prop hg_conv hg_lsc 0
      (z := WithLp.toLp 2 (1, -1)) (by simp) k
    have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    dsimp only [idR, g] at hrate ⊢
    simpa only [x, sgsApgW_zero, sgsApgY_def, hz0, inner_zero_left, add_zero] using hrate

/-- **Sharpness against failure of PSD `M`:** on any nontrivial Hilbert space `E`, `M = -id`
admits no variable-metric proximal step. -/
theorem exists_not_isVmProxStep_of_not_psd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (M : E →L[ℝ] E) (f : E → ℝ) (grad : E → E) (g : E → EReal) (y : E),
      IsSelfAdjoint M ∧ ¬ (∀ u : E, 0 ≤ ⟪u, M u⟫) ∧
      ∀ xPlus : E, ¬ IsVmProxStep M f grad g y xPlus := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let M : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
  refine ⟨M, 0, 0, 0, 0, ?_, fun hpsd ↦ ?_, fun xPlus hstep ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_neg, ContinuousLinearMap.adjoint_id]
  · have h0 := hpsd u
    simp only [M, neg_apply, ContinuousLinearMap.id_apply, inner_neg_right,
      real_inner_self_eq_norm_sq, Left.nonneg_neg_iff] at h0
    exact hu (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u)))
  · by_cases hx : xPlus = 0
    · have hle := hstep u
      rw [hx, vmProxSubprobObj_self, vmProxSubprobObj_def] at hle
      simp only [Pi.zero_apply, sub_zero, inner_zero_left, zero_add, M, neg_apply,
        ContinuousLinearMap.id_apply, inner_neg_right, real_inner_self_eq_norm_sq, add_zero,
        EReal.coe_zero, EReal.coe_nonneg] at hle
      exact hu (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u)))
    · have hle := hstep ((2 : ℝ) • xPlus)
      simp only [vmProxSubprobObj_def, Pi.zero_apply, sub_zero, inner_zero_left, zero_add,
        M, neg_apply, ContinuousLinearMap.id_apply, inner_neg_right, real_inner_self_eq_norm_sq,
        add_zero, EReal.coe_le_coe_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        at hle
      have hpos : 0 < ‖xPlus‖ := norm_pos_iff.mpr hx
      nlinarith [sq_pos_of_pos hpos]

/-- **Sharpness against failure of `M`-majorization:** `M = (1 / 4 : ℝ) • id` is SPD yet violates
the `O(1 / (k + 2)^2)` bound for `f w = w ^ 2 / 2` at `k = 0`. -/
theorem exists_isVmApgSeq_rate_failure_of_not_majorized :
    ∃ (M : ℝ →L[ℝ] ℝ) (f : ℝ → ℝ) (grad : ℝ → ℝ) (g : ℝ → EReal) (x y : ℕ → ℝ),
      IsSPD M ∧ (∀ z w : ℝ, f z + ⟪grad z, w - z⟫ ≤ f w) ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧
      ¬ (∀ w z : ℝ, f w ≤ f z + ⟪grad z, w - z⟫ + (1 / 2 : ℝ) * ⟪w - z, M (w - z)⟫) ∧
      IsVmApgSeq M f grad g x y TauCeti.nesterovWeight ∧
      TauCeti.compositeObj f g (x 1) - TauCeti.compositeObj f g 0 >
        (2 / ((0 : ℝ) + 2) ^ 2) * ⟪x 0 - 0, M (x 0 - 0)⟫ := by
  let M : ℝ →L[ℝ] ℝ := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → ℝ := fun w ↦ w ^ 2 / 2; let grad : ℝ → ℝ := id
  let st : ℕ → ℝ × ℝ := Nat.rec (1, 1) fun k p ↦
    let xNext := (-3 : ℝ) * p.2
    (xNext, xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) *
      (xNext - p.1))
  let x : ℕ → ℝ := fun k ↦ (st k).1; let y : ℕ → ℝ := fun k ↦ (st k).2
  have hM : IsSPD M := ⟨by rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smul,
    ContinuousLinearMap.adjoint_id], fun u hu ↦ by
    simp only [M, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; nlinarith [sq_pos_of_ne_zero hu]⟩
  refine ⟨M, f, grad, 0, x, y, hM, fun z w ↦ by
    simp only [f, grad, id_eq, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (w - z)],
    TauCeti.isProper_coe 0, fun p hp q hq a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at hp hq ⊢; nlinarith,
    fun hmaj ↦ by
      have h1 := hmaj 1 0
      simp only [f, grad, id_eq, M, smul_apply, ContinuousLinearMap.id_apply, sub_zero,
        smul_eq_mul, RCLike.inner_apply, conj_trivial] at h1; norm_num at h1,
    ⟨rfl, TauCeti.isNesterovWeightSeq_nesterovWeight, fun k ↦ ⟨fun z ↦ by
      rw [vmProxSubprobObj_def, vmProxSubprobObj_def]
      simp only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff, f, grad, id_eq, M,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [show x (k + 1) = (-3 : ℝ) * y k from rfl]
      nlinarith [sq_nonneg (z - (-3 : ℝ) * y k)], rfl⟩⟩, ?_⟩
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = -3 := by simp [x, st]
  simp only [TauCeti.compositeObj_def, Pi.zero_apply, EReal.toReal_zero, add_zero, hx0, hx1,
    f, M, smul_apply, ContinuousLinearMap.id_apply, sub_zero, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  norm_num

/-- **Sharpness against `Q₂₂` failing SPD and `Q` failing PSD on `WithLp 2 (ℝ × ℝ)`.** -/
theorem exists_not_isSPD_and_sgsApg_rate_failure :
    (¬ IsSPD (blockQuadOp (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 +
      sgsLeftProxOp (ContinuousLinearMap.id ℝ ℝ) 0)) ∧
    ∃ (Q₁₂ Q₂₂ : ℝ →L[ℝ] ℝ) (g : ℝ → EReal) (x y : ℕ → WithLp 2 (ℝ × ℝ)),
      let Q := blockQuadOp (ContinuousLinearMap.id ℝ ℝ) Q₁₂ Q₂₂
      let S := sgsLeftProxOp Q₁₂ Q₂₂
      let f : WithLp 2 (ℝ × ℝ) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q u⟫
      let grad : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun u ↦ Q u
      let gComp : WithLp 2 (ℝ × ℝ) → EReal := fun u ↦ g (WithLp.ofLp u).1
      let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (10, -20)
      IsSPD Q₂₂ ∧ ¬ (∀ u : WithLp 2 (ℝ × ℝ), 0 ≤ ⟪u, Q u⟫) ∧
      IsVmApgSeq (Q + S) f grad gComp x y TauCeti.nesterovWeight ∧
      TauCeti.compositeObj f gComp (x 1) - TauCeti.compositeObj f gComp z >
        (2 / ((0 : ℝ) + 2) ^ 2) * ⟪x 0 - z, (Q + S) (x 0 - z)⟫ := by
  let idR : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  refine ⟨fun hspd ↦ ?_, ?_⟩
  · have hpos := hspd.inner_pos (x := WithLp.toLp 2 ((1 : ℝ), (-2 : ℝ))) (fun h0 ↦ by
      have := congr_arg (fun u ↦ (WithLp.ofLp u).1) h0; norm_num at this)
    have hnot : ¬ IsSPD (0 : ℝ →L[ℝ] ℝ) := fun h ↦ by
      linarith [h.inner_pos one_ne_zero, show ⟪(1 : ℝ), (0 : ℝ →L[ℝ] ℝ) 1⟫ = 0 by simp]
    have h0 : sgsLeftProxOp idR 0 = 0 := by
      ext u
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (sgsLeftProxOp idR 0 u).fst = 0
        simp [sgsLeftProxOp_apply_fst, spdInv_def, hnot]
      · change (sgsLeftProxOp idR 0 u).snd = 0
        simp
    rw [h0, add_zero] at hpos
    change ⟪(1 : ℝ), ((blockQuadOp idR idR 0) (WithLp.toLp 2 ((1 : ℝ), (-2 : ℝ)))).fst⟫ +
        ⟪(-2 : ℝ), ((blockQuadOp idR idR 0) (WithLp.toLp 2 ((1 : ℝ), (-2 : ℝ)))).snd⟫ > 0
      at hpos
    simp only [blockQuadOp_apply_fst, blockQuadOp_apply_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      idR, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, zero_apply, add_zero,
      RCLike.inner_apply, conj_trivial] at hpos
    norm_num at hpos
  · let Q₁₂ : ℝ →L[ℝ] ℝ := (2 : ℝ) • idR
    let g : ℝ → EReal := fun w ↦ if (1 : ℝ) ≤ w then (0 : EReal) else ⊤
    obtain ⟨hg_prop, hg_conv, hg_lsc⟩ := indicator_ici_one_props
    let x : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦
      WithLp.toLp 2 (sgsApgW Q₁₂ idR 0 0 g TauCeti.nesterovWeight 1 k,
        sgsApgY Q₁₂ idR 0 0 g TauCeti.nesterovWeight 1 k)
    let y : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦
      WithLp.toLp 2 (sgsApgWTilde Q₁₂ idR 0 0 g TauCeti.nesterovWeight 1 k,
        sgsCompositeStepY Q₁₂ idR 0 (sgsApgWTilde Q₁₂ idR 0 0 g TauCeti.nesterovWeight 1 k))
    have hQ_not_psd : ¬ ∀ u : WithLp 2 (ℝ × ℝ), 0 ≤ ⟪u, blockQuadOp idR Q₁₂ idR u⟫ := by
      rw [inner_blockQuadOp_id_nonneg_iff]; push Not
      exact ⟨1, by simp [Q₁₂, idR]⟩
    have htraj : IsVmApgSeq (blockQuadOp idR Q₁₂ idR + sgsLeftProxOp Q₁₂ idR)
        (fun u ↦ (1 / 2 : ℝ) * ⟪u, blockQuadOp idR Q₁₂ idR u⟫)
        (fun u ↦ blockQuadOp idR Q₁₂ idR u) (fun u ↦ g (WithLp.ofLp u).1)
        x y TauCeti.nesterovWeight := by
      have hbase := isVmApgSeq_sgsApg Q₁₂ isSPD_id 0 0 hg_prop hg_conv hg_lsc
        TauCeti.isNesterovWeightSeq_nesterovWeight 1
      have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
      dsimp only [idR, g] at hbase ⊢
      simpa only [hz0, inner_zero_left, add_zero] using hbase
    have hspd_idR : ∀ v : ℝ, spdInv idR v = v := fun v ↦ by
      simpa [idR] using spdInv_apply isSPD_id v
    have hy0 : sgsApgY Q₁₂ idR 0 0 g TauCeti.nesterovWeight 1 0 = -2 := by
      rw [sgsApgY_def, sgsApgW_zero, sgsCompositeStepY_def]
      simp only [Q₁₂, map_smul, ContinuousLinearMap.adjoint_id, idR, add_zero, hspd_idR]; norm_num
    have hw1 : sgsApgW Q₁₂ idR 0 0 g TauCeti.nesterovWeight 1 1 = 4 := by
      have hu4 : -(Q₁₂ (sgsCompositeStepY Q₁₂ idR 0 1) + 0) = (4 : ℝ) := by
        simp only [Q₁₂, sgsCompositeStepY_def, map_smul, ContinuousLinearMap.adjoint_id, idR,
          add_zero, hspd_idR, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_neg,
          neg_neg]
        norm_num
      rw [sgsApgW_succ, sgsApgWTilde_zero, sgsIdStepW_def, hu4]
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc one_pos,
        TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
      intro w
      simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div one_pos, dist_eq_norm, NNReal.coe_one,
        mul_one, Real.norm_eq_abs, sq_abs]
      by_cases hw : (1 : ℝ) ≤ w
      · simp only [hw, show (1 : ℝ) ≤ 4 by norm_num, ↓reduceIte, zero_add, EReal.coe_le_coe_iff]
        norm_num; nlinarith [sq_nonneg (w - 4)]
      · simp [hw]
    have hy1 : sgsApgY Q₁₂ idR 0 0 g TauCeti.nesterovWeight 1 1 = -8 := by
      rw [sgsApgY_def, hw1, sgsCompositeStepY_def]
      simp only [Q₁₂, map_smul, ContinuousLinearMap.adjoint_id, idR, add_zero, hspd_idR]; norm_num
    refine ⟨Q₁₂, idR, g, x, y, isSPD_id, hQ_not_psd, htraj, ?_⟩
    have hx0_eq : x 0 = WithLp.toLp 2 ((1 : ℝ), (-2 : ℝ)) :=
      congrArg (WithLp.toLp 2) (Prod.ext rfl hy0)
    have hx1_eq : x 1 = WithLp.toLp 2 ((4 : ℝ), (-8 : ℝ)) :=
      congrArg (WithLp.toLp 2) (Prod.ext hw1 hy1)
    rw [hx0_eq, hx1_eq]
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
    simp only [g, show (1 : ℝ) ≤ 4 by norm_num, show (1 : ℝ) ≤ 10 by norm_num,
      ↓reduceIte, EReal.toReal_zero, add_zero]
    have hfst (a b : ℝ) :
        ((blockQuadOp idR Q₁₂ idR + sgsLeftProxOp Q₁₂ idR) (WithLp.toLp 2 (a, b))).ofLp.1 =
          a + 2 * b + (2 * (2 * a)) := by
      change ((blockQuadOp idR Q₁₂ idR) _).fst + ((sgsLeftProxOp Q₁₂ idR) _).fst = _
      simp [Q₁₂, idR, ContinuousLinearMap.adjoint_id, hspd_idR]
    have hsnd (a b : ℝ) :
        ((blockQuadOp idR Q₁₂ idR + sgsLeftProxOp Q₁₂ idR) (WithLp.toLp 2 (a, b))).ofLp.2 =
          2 * a + b := by
      change ((blockQuadOp idR Q₁₂ idR) _).snd + ((sgsLeftProxOp Q₁₂ idR) _).snd = _
      simp [Q₁₂, idR, ContinuousLinearMap.adjoint_id]
    have hqfst (a b : ℝ) :
        ((blockQuadOp idR Q₁₂ idR) (WithLp.toLp 2 (a, b))).ofLp.1 = a + 2 * b := by
      change ((blockQuadOp idR Q₁₂ idR) _).fst = _; simp [Q₁₂, idR]
    have hqsnd (a b : ℝ) :
        ((blockQuadOp idR Q₁₂ idR) (WithLp.toLp 2 (a, b))).ofLp.2 = 2 * a + b := by
      change ((blockQuadOp idR Q₁₂ idR) _).snd = _; simp [Q₁₂, idR, ContinuousLinearMap.adjoint_id]
    rw [show WithLp.toLp 2 ((1 : ℝ), (-2 : ℝ)) - WithLp.toLp 2 ((10 : ℝ), (-20 : ℝ)) =
        WithLp.toLp 2 ((-9 : ℝ), (18 : ℝ)) from WithLp.ofLp_injective 2 (by ext <;> norm_num)]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hfst, hsnd, hqfst, hqsnd, hqfst, hqsnd]
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num

end Witnesses

end Optimization
