/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anytime Full-Matrix Sleeping-Grid MetaGrad

Reusable online convex optimization infrastructure for anytime full-matrix sleeping-grid MetaGrad
(van Erven--Koolen 2016; van Erven--Koolen--van der Hoeven 2021) on a nonempty closed bounded
convex subset `U ⊆ EuclideanSpace ℝ (Fin d)` inside a ball of radius `σ > 0`, with directional
range `D > 0` and gradient norm bound `G`.

## References

* Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$
  Balls*, arXiv:2610.36097 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped BigOperators InnerProductSpace

namespace Optimization

/-! ### Grid learning rates, sleeping schedule, and telescoping prior -/

section GridAndPrior

/-- Dyadic grid learning rate `η_i = (4 * D)⁻¹ * 2⁻¹ ^ i` for MetaGrad expert `i`. -/
def metaGradEta (D : ℝ) (i : ℕ) : ℝ := (4 * D)⁻¹ * (2 : ℝ)⁻¹ ^ i

/-- Definitional formula for `Optimization.metaGradEta`. -/
theorem metaGradEta_def (D : ℝ) (i : ℕ) :
    metaGradEta D i = (4 * D)⁻¹ * (2 : ℝ)⁻¹ ^ i := by rw [metaGradEta]

/-- Strict positivity of `metaGradEta D i` when `0 < D`. -/
theorem metaGradEta_pos {D : ℝ} (hD : 0 < D) (i : ℕ) : 0 < metaGradEta D i := by
  rw [metaGradEta_def]; positivity

/-- Nonnegativity of `metaGradEta D i` when `0 ≤ D`. -/
theorem metaGradEta_nonneg {D : ℝ} (hD : 0 ≤ D) (i : ℕ) : 0 ≤ metaGradEta D i := by
  rw [metaGradEta_def]; positivity

/-- Upper bound `metaGradEta D i ≤ (4 * D)⁻¹` when `0 < D`. -/
theorem metaGradEta_le_inv_four_mul {D : ℝ} (hD : 0 < D) (i : ℕ) :
    metaGradEta D i ≤ (4 * D)⁻¹ := by
  rw [metaGradEta_def]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))

/-- Dyadic step relation `metaGradEta D (i + 1) = metaGradEta D i / 2`. -/
theorem metaGradEta_succ (D : ℝ) (i : ℕ) : metaGradEta D (i + 1) = metaGradEta D i / 2 := by
  simp only [metaGradEta_def, pow_succ]; ring

/-- Active expert index grid at round `t`: `Finset.range (Nat.log 2 (4 * (t + 1)) + 1)`. -/
def metaGradActiveGrid (t : ℕ) : Finset ℕ := Finset.range (Nat.log 2 (4 * (t + 1)) + 1)

/-- Definitional formula for `Optimization.metaGradActiveGrid`. -/
theorem metaGradActiveGrid_def (t : ℕ) :
    metaGradActiveGrid t = Finset.range (Nat.log 2 (4 * (t + 1)) + 1) := by rw [metaGradActiveGrid]

/-- Birth round `s_i = (2 ^ i + 3) / 4 - 1` at which expert `i` enters the active grid. -/
def metaGradBirthTime (i : ℕ) : ℕ := (2 ^ i + 3) / 4 - 1

/-- Definitional formula for `Optimization.metaGradBirthTime`. -/
theorem metaGradBirthTime_def (i : ℕ) :
    metaGradBirthTime i = (2 ^ i + 3) / 4 - 1 := by rw [metaGradBirthTime]

/-- Expert `0` is active from round `0`. -/
@[simp] theorem metaGradBirthTime_zero :
    metaGradBirthTime 0 = 0 := by simp [metaGradBirthTime_def]

/-- Expert `i` belongs to `metaGradActiveGrid t` if and only if `metaGradBirthTime i ≤ t`. -/
@[simp] theorem mem_metaGradActiveGrid_iff {i t : ℕ} :
    i ∈ metaGradActiveGrid t ↔ metaGradBirthTime i ≤ t := by
  rw [metaGradActiveGrid_def, metaGradBirthTime_def, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_log_iff_pow_le one_lt_two (by positivity)]
  have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega

/-- Expert `0` is always active at every round `t`. -/
theorem zero_mem_metaGradActiveGrid (t : ℕ) : 0 ∈ metaGradActiveGrid t := by simp

/-- The active grid `metaGradActiveGrid t` is always nonempty. -/
theorem metaGradActiveGrid_nonempty (t : ℕ) : (metaGradActiveGrid t).Nonempty :=
  ⟨0, zero_mem_metaGradActiveGrid t⟩

/-- The active grid is monotone increasing in the round index `t`. -/
theorem metaGradActiveGrid_mono {s t : ℕ} (hst : s ≤ t) :
    metaGradActiveGrid s ⊆ metaGradActiveGrid t := fun _ hi ↦
  mem_metaGradActiveGrid_iff.mpr ((mem_metaGradActiveGrid_iff.mp hi).trans hst)

/-- Sleeping prefix budget: `(metaGradBirthTime i : ℝ) * metaGradEta D i * D ≤ 1 / 16`. -/
theorem metaGradBirthTime_mul_eta_mul_le {D : ℝ} (hD : 0 < D) (i : ℕ) :
    (metaGradBirthTime i : ℝ) * metaGradEta D i * D ≤ 1 / 16 := by
  have hnat : 4 * metaGradBirthTime i ≤ 2 ^ i := by
    rw [metaGradBirthTime_def]; have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega
  have hreal : (4 : ℝ) * (metaGradBirthTime i : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hnat
  have h2 : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by rw [← mul_pow]; norm_num
  rw [metaGradEta_def]
  calc
    (metaGradBirthTime i : ℝ) * ((4 * D)⁻¹ * (2 : ℝ)⁻¹ ^ i) * D
        ≤ ((2 : ℝ) ^ i / 4) * ((4 * D)⁻¹ * (2 : ℝ)⁻¹ ^ i) * D := by
          gcongr; linarith
    _ = (1 / 16) * (D⁻¹ * D) * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) := by ring
    _ = 1 / 16 := by rw [h2, inv_mul_cancel₀ hD.ne', mul_one, mul_one]

/-- Telescoping expert prior weight `π_i = 1 / ((i + 1) * (i + 2))`. -/
def metaGradPrior (i : ℕ) : ℝ := 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))

/-- Definitional formula for `Optimization.metaGradPrior`. -/
theorem metaGradPrior_def (i : ℕ) :
    metaGradPrior i = 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by rw [metaGradPrior]

/-- Strict positivity of `metaGradPrior i`. -/
theorem metaGradPrior_pos (i : ℕ) : 0 < metaGradPrior i := by rw [metaGradPrior_def]; positivity

/-- Nonnegativity of `metaGradPrior i`. -/
theorem metaGradPrior_nonneg (i : ℕ) : 0 ≤ metaGradPrior i := (metaGradPrior_pos i).le

/-- Exact telescoping partial sum of `metaGradPrior` over `Finset.range N`. -/
theorem sum_metaGradPrior_range (N : ℕ) :
    ∑ i ∈ Finset.range N, metaGradPrior i = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, metaGradPrior_def]; push_cast
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]; ring

/-- Any finite sum of `metaGradPrior` weights is at most `1`. -/
theorem sum_metaGradPrior_le_one (S : Finset ℕ) : ∑ i ∈ S, metaGradPrior i ≤ 1 := by
  let N := S.sup id + 1
  have hle : ∑ i ∈ S, metaGradPrior i ≤ ∑ i ∈ Finset.range N, metaGradPrior i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) fun i _ _ ↦ metaGradPrior_nonneg i
  rw [sum_metaGradPrior_range] at hle; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]

/-- Logarithmic prior penalty bound:
`Real.log (1 / metaGradPrior i) ≤ 2 * Real.log ((i : ℝ) + 2)`. -/
theorem log_inv_metaGradPrior_le (i : ℕ) :
    Real.log (1 / metaGradPrior i) ≤ 2 * Real.log ((i : ℝ) + 2) := by
  rw [metaGradPrior_def, one_div_one_div]
  calc Real.log (((i : ℝ) + 1) * ((i : ℝ) + 2))
      ≤ Real.log (((i : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log ((i : ℝ) + 2) := by rw [Real.log_pow]; norm_num

end GridAndPrior

/-! ### Quadratic surrogate losses, slave Hessian, and anytime MetaGrad rollout -/

section SurrogateAndAlgo

/-- MetaGrad quadratic surrogate loss at step `(x_s, g_s)` with learning rate `η`:
`f_s^η(x) = η * ⟪x - x_s, g_s⟫_ℝ + η ^ 2 * ⟪x - x_s, g_s⟫_ℝ ^ 2`. -/
def metaGradSurrogateLoss {d : ℕ} (η : ℝ) (x_s g_s x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  η * ⟪x - x_s, g_s⟫_ℝ + η ^ 2 * ⟪x - x_s, g_s⟫_ℝ ^ 2

/-- Definitional formula for `Optimization.metaGradSurrogateLoss`. -/
theorem metaGradSurrogateLoss_def {d : ℕ} (η : ℝ) (x_s g_s x : EuclideanSpace ℝ (Fin d)) :
    metaGradSurrogateLoss η x_s g_s x =
      η * ⟪x - x_s, g_s⟫_ℝ + η ^ 2 * ⟪x - x_s, g_s⟫_ℝ ^ 2 := by rw [metaGradSurrogateLoss]

/-- Evaluating the quadratic surrogate loss at the master action `x_s` yields `0`. -/
@[simp] theorem metaGradSurrogateLoss_self {d : ℕ} (η : ℝ)
    (x_s g_s : EuclideanSpace ℝ (Fin d)) :
    metaGradSurrogateLoss η x_s g_s x_s = 0 := by simp [metaGradSurrogateLoss_def]

/-- Cumulative regularized slave objective over active interval `[s₀, t)`:
`F(x) = (2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 + ∑ s ∈ Ico s₀ t, metaGradSurrogateLoss η (x_hist s) (g s) x`. -/
def metaGradSlaveObj {d : ℕ} (σ η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d))
    (s₀ t : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 + ∑ s ∈ Finset.Ico s₀ t, metaGradSurrogateLoss η (x_hist s) (g s) x

/-- Definitional formula for `Optimization.metaGradSlaveObj`. -/
theorem metaGradSlaveObj_def {d : ℕ} (σ η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d))
    (s₀ t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    metaGradSlaveObj σ η x_hist g s₀ t x = (2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 +
      ∑ s ∈ Finset.Ico s₀ t, metaGradSurrogateLoss η (x_hist s) (g s) x := by
  rw [metaGradSlaveObj]

/-- When `t ≤ s₀`, `metaGradSlaveObj` reduces to `(2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2`. -/
theorem metaGradSlaveObj_of_le {d : ℕ} (σ η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d))
    {s₀ t : ℕ} (hts : t ≤ s₀) (x : EuclideanSpace ℝ (Fin d)) :
    metaGradSlaveObj σ η x_hist g s₀ t x = (2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
  rw [metaGradSlaveObj_def, Finset.Ico_eq_empty_of_le hts, Finset.sum_empty, add_zero]

/-- One-step recursion for `metaGradSlaveObj` when `s₀ ≤ t`. -/
theorem metaGradSlaveObj_succ {d : ℕ} (σ η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d))
    {s₀ t : ℕ} (hst : s₀ ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    metaGradSlaveObj σ η x_hist g s₀ (t + 1) x =
      metaGradSlaveObj σ η x_hist g s₀ t x + metaGradSurrogateLoss η (x_hist t) (g t) x := by
  simp only [metaGradSlaveObj_def, Finset.sum_Ico_succ_top hst]; ring

/-- Continuity of `metaGradSlaveObj σ η x_hist g s₀ t`. -/
theorem continuous_metaGradSlaveObj {d : ℕ} (σ η : ℝ)
    (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    Continuous (metaGradSlaveObj σ η x_hist g s₀ t) := by
  have hfun : metaGradSlaveObj σ η x_hist g s₀ t = fun x ↦ (2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 +
      ∑ s ∈ Finset.Ico s₀ t, (η * ⟪x - x_hist s, g s⟫_ℝ + η ^ 2 * ⟪x - x_hist s, g s⟫_ℝ ^ 2) :=
    funext fun x ↦ by simp [metaGradSlaveObj_def, metaGradSurrogateLoss_def]
  rw [hfun]; fun_prop

/-- Local Hessian matrix of `metaGradSlaveObj σ η x_hist g s₀ t`:
`H = (σ ^ 2)⁻¹ • 1 + ∑ s ∈ Ico s₀ t, (2 * η ^ 2) • vecMulVec (g s) (g s)`. -/
def metaGradHessian {d : ℕ} (σ η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (s₀ t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) +
    ∑ s ∈ Finset.Ico s₀ t, (2 * η ^ 2) • Matrix.vecMulVec (g s).ofLp (g s).ofLp

/-- Definitional formula for `Optimization.metaGradHessian`. -/
theorem metaGradHessian_def {d : ℕ} (σ η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    metaGradHessian σ η g s₀ t = (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ s ∈ Finset.Ico s₀ t, (2 * η ^ 2) • Matrix.vecMulVec (g s).ofLp (g s).ofLp := by
  rw [metaGradHessian]

/-- At `t ≤ s₀`, `metaGradHessian` equals `(σ ^ 2)⁻¹ • 1`. -/
theorem metaGradHessian_of_le {d : ℕ} (σ η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {s₀ t : ℕ} (hts : t ≤ s₀) :
    metaGradHessian σ η g s₀ t = (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [metaGradHessian_def, Finset.Ico_eq_empty_of_le hts, Finset.sum_empty, add_zero]

/-- One-step rank-one update for `metaGradHessian` when `s₀ ≤ t`. -/
theorem metaGradHessian_succ {d : ℕ} (σ η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {s₀ t : ℕ} (hst : s₀ ≤ t) :
    metaGradHessian σ η g s₀ (t + 1) =
      metaGradHessian σ η g s₀ t + (2 * η ^ 2) • Matrix.vecMulVec (g t).ofLp (g t).ofLp := by
  rw [metaGradHessian_def, metaGradHessian_def, Finset.sum_Ico_succ_top hst, add_assoc]

/-- `metaGradHessian` is symmetric (hence Hermitian over `ℝ`). -/
theorem metaGradHessian_isSymm {d : ℕ} (σ η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    (metaGradHessian σ η g s₀ t).IsSymm := by
  rw [metaGradHessian_def]
  exact IsSymm.add (Matrix.isSymm_one.smul _) (Finset.sum_induction _ Matrix.IsSymm
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isSymm_zero fun _ _ ↦ Matrix.IsSymm.smul
      (by ext i j; simp [Matrix.vecMulVec, mul_comm]) _)

private lemma dotProduct_metaGradHessian_mulVec {d : ℕ} (σ η : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) (z : Fin d → ℝ) :
    z ⬝ᵥ (metaGradHessian σ η g s₀ t *ᵥ z) =
      (σ ^ 2)⁻¹ * (z ⬝ᵥ z) + ∑ s ∈ Finset.Ico s₀ t, 2 * η ^ 2 * (z ⬝ᵥ (g s).ofLp) ^ 2 := by
  rw [metaGradHessian_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma real_inner_eq_dotProduct {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Quadratic form identity for `metaGradHessian` evaluated on `EuclideanSpace ℝ (Fin d)`. -/
theorem metaGradHessian_quadForm {d : ℕ} (σ η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (s₀ t : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ (metaGradHessian σ η g s₀ t *ᵥ z.ofLp) =
      (σ ^ 2)⁻¹ * ‖z‖ ^ 2 + ∑ s ∈ Finset.Ico s₀ t, 2 * η ^ 2 * ⟪z, g s⟫_ℝ ^ 2 := by
  rw [dotProduct_metaGradHessian_mulVec, show z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 by
    rw [← real_inner_eq_dotProduct, real_inner_self_eq_norm_sq]]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_eq_dotProduct])

/-- `metaGradHessian` is positive definite whenever `0 < σ`. -/
theorem metaGradHessian_posDef {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (η : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    (metaGradHessian σ η g s₀ t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (metaGradHessian_isSymm σ η g s₀ t) fun z hz ↦ ?_
  rw [star_trivial, dotProduct_metaGradHessian_mulVec]
  rcases Function.ne_iff.mp hz with ⟨i, hi⟩
  have hzz : 0 < z ⬝ᵥ z := (mul_self_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i))
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hzz)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

private noncomputable def metaGradSlaveGrad {d : ℕ} (σ η : ℝ)
    (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (σ ^ 2)⁻¹ • x + ∑ s ∈ Finset.Ico s₀ t, (η + 2 * η ^ 2 * ⟪x - x_hist s, g s⟫_ℝ) • g s

private lemma metaGradSlaveObj_sub_eq {d : ℕ} (σ η : ℝ)
    (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    metaGradSlaveObj σ η x_hist g s₀ t y - metaGradSlaveObj σ η x_hist g s₀ t x =
      ⟪metaGradSlaveGrad σ η x_hist g s₀ t x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (metaGradHessian σ η g s₀ t *ᵥ (y - x).ofLp)) := by
  rw [metaGradSlaveObj_def, metaGradSlaveObj_def, metaGradHessian_quadForm, metaGradSlaveGrad,
    inner_add_left, real_inner_smul_left, sum_inner]
  have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    conv_lhs => rw [show y = x + (y - x) by abel, norm_add_sq_real]
  have hreg : (2 * σ ^ 2)⁻¹ * ‖y‖ ^ 2 - (2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 =
      (σ ^ 2)⁻¹ * ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * ((σ ^ 2)⁻¹ * ‖y - x‖ ^ 2) := by rw [hsq]; ring
  have hsum : ∑ s ∈ Finset.Ico s₀ t, metaGradSurrogateLoss η (x_hist s) (g s) y -
        ∑ s ∈ Finset.Ico s₀ t, metaGradSurrogateLoss η (x_hist s) (g s) x =
      ∑ s ∈ Finset.Ico s₀ t, ⟪(η + 2 * η ^ 2 * ⟪x - x_hist s, g s⟫_ℝ) • g s, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico s₀ t, 2 * η ^ 2 * ⟪y - x, g s⟫_ℝ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [metaGradSurrogateLoss_def, metaGradSurrogateLoss_def, real_inner_smul_left,
      show ⟪y - x_hist s, g s⟫_ℝ = ⟪x - x_hist s, g s⟫_ℝ + ⟪y - x, g s⟫_ℝ by
        rw [show y - x_hist s = (x - x_hist s) + (y - x) by abel, inner_add_left],
      real_inner_comm (g s) (y - x)]; ring
  linarith

private lemma isMinOn_metaGradSlaveObj_quadratic_lower {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : Convex ℝ U) {σ η : ℝ}
    (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) (hy : y ∈ U) (hmin : IsMinOn (metaGradSlaveObj σ η x_hist g s₀ t) U x) :
    (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (metaGradHessian σ η g s₀ t *ᵥ (y - x).ofLp)) ≤
      metaGradSlaveObj σ η x_hist g s₀ t y - metaGradSlaveObj σ η x_hist g s₀ t x := by
  let grad := metaGradSlaveGrad σ η x_hist g s₀ t x
  let q := (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (metaGradHessian σ η g s₀ t *ᵥ (y - x).ofLp))
  have hq : 0 ≤ q := by dsimp [q]; rw [metaGradHessian_quadForm]; positivity
  have hgrad : 0 ≤ ⟪grad, y - x⟫_ℝ := by
    by_contra hneg; push Not at hneg
    let θ := min (1 / 2 : ℝ) ((-⟪grad, y - x⟫_ℝ) / (2 * (q + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (neg_pos.mpr hneg) (by positivity))
    have hz_mem : (1 - θ) • x + θ • y ∈ U := hU hx hy
      (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))) hθ_pos.le (sub_add_cancel 1 θ)
    have hdiff : metaGradSlaveObj σ η x_hist g s₀ t ((1 - θ) • x + θ • y) -
        metaGradSlaveObj σ η x_hist g s₀ t x = θ * ⟪grad, y - x⟫_ℝ + θ ^ 2 * q := by
      rw [metaGradSlaveObj_sub_eq, show (1 - θ) • x + θ • y - x = θ • (y - x) by module,
        real_inner_smul_right, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]; dsimp [grad, q]; ring
    have hθq : θ * q ≤ (-⟪grad, y - x⟫_ℝ) / 2 := by
      calc
        θ * q ≤ θ * (q + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          hθ_pos.le
        _ ≤ ((-⟪grad, y - x⟫_ℝ) / (2 * (q + 1))) * (q + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = (-⟪grad, y - x⟫_ℝ) / 2 := by field_simp [show q + 1 ≠ 0 by linarith]
    nlinarith [isMinOn_iff.mp hmin _ hz_mem, mul_le_mul_of_nonneg_left hθq hθ_pos.le]
  have hsub := metaGradSlaveObj_sub_eq σ η x_hist g s₀ t x y
  dsimp only [grad, q] at hgrad ⊢; linarith

private lemma exists_isMinOn_metaGradSlaveObj {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) {σ : ℝ} (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    (η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    ∃ w ∈ U, IsMinOn (metaGradSlaveObj σ η x_hist g s₀ t) U w :=
  (Metric.isCompact_of_isClosed_isBounded hU_closed (Metric.isBounded_closedBall.subset
    fun u hu ↦ mem_closedBall_zero_iff.mpr (hU_bdd u hu))).exists_isMinOn hU_ne
    (continuous_metaGradSlaveObj σ η x_hist g s₀ t).continuousOn

/-- Existence and uniqueness of the constrained minimizer of `metaGradSlaveObj` on any nonempty
closed bounded convex set `U` when `0 < σ`. -/
theorem existsUnique_isMinOn_metaGradSlaveObj {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ : ℝ} (hσ : 0 < σ) (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    (η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    ∃! w, w ∈ U ∧ IsMinOn (metaGradSlaveObj σ η x_hist g s₀ t) U w := by
  obtain ⟨w, hw, hmin⟩ := exists_isMinOn_metaGradSlaveObj hU_closed hU_ne hU_bdd η x_hist g s₀ t
  refine ⟨w, ⟨hw, hmin⟩, fun x ⟨hx, hmin_x⟩ ↦ ?_⟩
  have hlow := isMinOn_metaGradSlaveObj_quadratic_lower hU_conv x_hist g s₀ t hw hx hmin
  rw [metaGradHessian_quadForm] at hlow
  have hnorm_le : (1 / 2 : ℝ) * ((σ ^ 2)⁻¹ * ‖x - w‖ ^ 2) ≤ 0 := by
    have : 0 ≤ ∑ s ∈ Finset.Ico s₀ t, 2 * η ^ 2 * ⟪x - w, g s⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [sub_nonpos.mpr (hmin_x hw)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [show 0 < (1 / 2 : ℝ) * (σ ^ 2)⁻¹ by positivity, sq_nonneg ‖x - w‖])))

/-- Variational minimizer oracle for `metaGradSlaveObj` on `U`, defaulting to `0` when no
minimizer exists. -/
def metaGradSlaveMin {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ η : ℝ)
    (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  @dite (EuclideanSpace ℝ (Fin d)) (∃ w ∈ U, IsMinOn (metaGradSlaveObj σ η x_hist g s₀ t) U w)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ 0)

/-- Definitional formula for `Optimization.metaGradSlaveMin`. -/
theorem metaGradSlaveMin_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ η : ℝ)
    (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    metaGradSlaveMin U σ η x_hist g s₀ t = @dite (EuclideanSpace ℝ (Fin d))
      (∃ w ∈ U, IsMinOn (metaGradSlaveObj σ η x_hist g s₀ t) U w)
      (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) := by rw [metaGradSlaveMin]

/-- When `U` is nonempty, closed, and bounded inside the ball of radius `σ`, `metaGradSlaveMin`
belongs to `U`. -/
theorem metaGradSlaveMin_mem {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) {σ : ℝ} (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    (η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    metaGradSlaveMin U σ η x_hist g s₀ t ∈ U := by
  have hex := exists_isMinOn_metaGradSlaveObj hU_closed hU_ne hU_bdd η x_hist g s₀ t
  rw [metaGradSlaveMin_def, dite_eq_left hex]; exact (Classical.choose_spec hex).1

/-- When `U` is nonempty, closed, and bounded inside the ball of radius `σ`, `metaGradSlaveMin`
minimizes `metaGradSlaveObj` on `U`. -/
theorem isMinOn_metaGradSlaveMin {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) {σ : ℝ} (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    (η : ℝ) (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) :
    IsMinOn (metaGradSlaveObj σ η x_hist g s₀ t) U (metaGradSlaveMin U σ η x_hist g s₀ t) := by
  have hex := exists_isMinOn_metaGradSlaveObj hU_closed hU_ne hU_bdd η x_hist g s₀ t
  rw [metaGradSlaveMin_def, dite_eq_left hex]; exact (Classical.choose_spec hex).2

/-- Uniqueness characterization of `metaGradSlaveMin` on convex `U` when `0 < σ`. -/
theorem metaGradSlaveMin_eq_of_isMinOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ : ℝ} (hσ : 0 < σ) (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ) (η : ℝ)
    (x_hist g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ t : ℕ) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ U) (hmin : IsMinOn (metaGradSlaveObj σ η x_hist g s₀ t) U w) :
    metaGradSlaveMin U σ η x_hist g s₀ t = w := by
  obtain ⟨_, _, hu⟩ :=
    existsUnique_isMinOn_metaGradSlaveObj hU_closed hU_ne hU_conv hσ hU_bdd η x_hist g s₀ t
  exact (hu _ ⟨metaGradSlaveMin_mem hU_closed hU_ne hU_bdd η x_hist g s₀ t,
    isMinOn_metaGradSlaveMin hU_closed hU_ne hU_bdd η x_hist g s₀ t⟩).trans (hu _ ⟨hw, hmin⟩).symm

/-- Causality of `metaGradSlaveMin`: agreeing on `x_hist` and `g` for all rounds `s < t` yields
the same minimizer. -/
theorem metaGradSlaveMin_congr {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ η : ℝ)
    {x_hist₁ x_hist₂ g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin d)} {s₀ t : ℕ}
    (hx : ∀ s < t, x_hist₁ s = x_hist₂ s) (hg : ∀ s < t, g₁ s = g₂ s) :
    metaGradSlaveMin U σ η x_hist₁ g₁ s₀ t = metaGradSlaveMin U σ η x_hist₂ g₂ s₀ t := by
  have hobj : metaGradSlaveObj σ η x_hist₁ g₁ s₀ t = metaGradSlaveObj σ η x_hist₂ g₂ s₀ t := by
    ext x; simp only [metaGradSlaveObj_def]; congr 1
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [hx s (Finset.mem_Ico.mp hs).2, hg s (Finset.mem_Ico.mp hs).2]
  rw [metaGradSlaveMin_def, metaGradSlaveMin_def, hobj]

private def metaGradStep {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (rec : ∀ s, s < t → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let x_prev : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦ if h : s < t then rec s h else 0
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
    metaGradSlaveMin U σ (metaGradEta D i) x_prev g (metaGradBirthTime i) t
  let w : ℕ → ℝ := fun i ↦ metaGradPrior i * Real.exp
    (- ∑ s ∈ Finset.Ico (metaGradBirthTime i) t, metaGradSurrogateLoss (metaGradEta D i)
      (x_prev s) (g s) (metaGradSlaveMin U σ (metaGradEta D i) x_prev g (metaGradBirthTime i) s))
  let Z : ℝ := ∑ i ∈ metaGradActiveGrid t, metaGradEta D i * w i
  if 0 < Z then Z⁻¹ • ∑ i ∈ metaGradActiveGrid t, (metaGradEta D i * w i) • y i else y 0

/-- Causal anytime MetaGrad rollout sequence `t ↦ x_t ∈ U`, defined by well-founded recursion on
the round index `t : ℕ` without dependence on any finite horizon `T`. -/
def metaGradSeq {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) :=
  WellFounded.fix Nat.lt_wfRel.wf (metaGradStep U σ D g)

/-- Anytime full-matrix MetaGrad action at round `t`, equal to `metaGradSeq U σ D g t`. -/
def metaGradFullAction {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  metaGradSeq U σ D g t

/-- Definitional identity equating `Optimization.metaGradFullAction` and
`Optimization.metaGradSeq`. -/
theorem metaGradFullAction_eq_metaGradSeq {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (σ D : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metaGradFullAction U σ D g t = metaGradSeq U σ D g t := by rw [metaGradFullAction]

/-- Slave action `x_t^{η_i}` of expert `i` at round `t`. -/
def metaGradSlaveAction {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  metaGradSlaveMin U σ (metaGradEta D i) (metaGradSeq U σ D g) g (metaGradBirthTime i) t

/-- Definitional formula for `Optimization.metaGradSlaveAction`. -/
theorem metaGradSlaveAction_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) :
    metaGradSlaveAction U σ D g i t = metaGradSlaveMin U σ (metaGradEta D i)
      (metaGradSeq U σ D g) g (metaGradBirthTime i) t := by rw [metaGradSlaveAction]

/-- Unnormalized exponential weight `w_t(i)` of expert `i` at round `t`. -/
def metaGradWeight {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) : ℝ :=
  metaGradPrior i * Real.exp (- ∑ s ∈ Finset.Ico (metaGradBirthTime i) t,
    metaGradSurrogateLoss (metaGradEta D i) (metaGradSeq U σ D g s) (g s)
      (metaGradSlaveAction U σ D g i s))

/-- Definitional formula for `Optimization.metaGradWeight`. -/
theorem metaGradWeight_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) :
    metaGradWeight U σ D g i t = metaGradPrior i * Real.exp
      (- ∑ s ∈ Finset.Ico (metaGradBirthTime i) t, metaGradSurrogateLoss (metaGradEta D i)
        (metaGradSeq U σ D g s) (g s) (metaGradSlaveAction U σ D g i s)) := by rw [metaGradWeight]

/-- Strict positivity of `metaGradWeight U σ D g i t`. -/
theorem metaGradWeight_pos {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) : 0 < metaGradWeight U σ D g i t := by
  rw [metaGradWeight_def]; exact mul_pos (metaGradPrior_pos i) (Real.exp_pos _)

/-- Nonnegativity of `metaGradWeight U σ D g i t`. -/
theorem metaGradWeight_nonneg {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) : 0 ≤ metaGradWeight U σ D g i t :=
  (metaGradWeight_pos U σ D g i t).le

/-- At `t ≤ metaGradBirthTime i`, `metaGradWeight` equals `metaGradPrior i`. -/
theorem metaGradWeight_of_le {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {i t : ℕ} (ht : t ≤ metaGradBirthTime i) :
    metaGradWeight U σ D g i t = metaGradPrior i := by
  rw [metaGradWeight_def, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty, neg_zero,
    Real.exp_zero, mul_one]

/-- One-step multiplicative update for `metaGradWeight` when `metaGradBirthTime i ≤ t`. -/
theorem metaGradWeight_succ {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {i t : ℕ} (ht : metaGradBirthTime i ≤ t) :
    metaGradWeight U σ D g i (t + 1) = metaGradWeight U σ D g i t * Real.exp
      (- metaGradSurrogateLoss (metaGradEta D i) (metaGradSeq U σ D g t) (g t)
        (metaGradSlaveAction U σ D g i t)) := by
  rw [metaGradWeight_def, metaGradWeight_def, Finset.sum_Ico_succ_top ht, neg_add, Real.exp_add,
    mul_assoc]

private lemma sum_eta_mul_weight_pos {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (hD : 0 < D) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 < ∑ i ∈ metaGradActiveGrid t, metaGradEta D i * metaGradWeight U σ D g i t :=
  Finset.sum_pos' (fun i _ ↦ mul_nonneg (metaGradEta_nonneg hD.le i)
    (metaGradWeight_nonneg U σ D g i t)) ⟨0, zero_mem_metaGradActiveGrid t,
    mul_pos (metaGradEta_pos hD 0) (metaGradWeight_pos U σ D g 0 t)⟩

/-- Unfolding identity for `metaGradSeq U σ D g t` in terms of `metaGradWeight` and
`metaGradSlaveAction`. -/
theorem metaGradSeq_eq {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metaGradSeq U σ D g t =
      let Z := ∑ i ∈ metaGradActiveGrid t, metaGradEta D i * metaGradWeight U σ D g i t
      if 0 < Z then Z⁻¹ • ∑ i ∈ metaGradActiveGrid t,
          (metaGradEta D i * metaGradWeight U σ D g i t) • metaGradSlaveAction U σ D g i t
      else metaGradSlaveAction U σ D g 0 t := by
  rw [metaGradSeq, WellFounded.fix_eq]; dsimp only [metaGradStep]
  have hx : ∀ s < t, (if h : s < t then
      WellFounded.fix Nat.lt_wfRel.wf (metaGradStep U σ D g) s else 0) =
      metaGradSeq U σ D g s := fun s hs ↦ by simp [hs, metaGradSeq]
  have hy : ∀ i, metaGradSlaveMin U σ (metaGradEta D i) (fun s ↦ if h : s < t then
      WellFounded.fix Nat.lt_wfRel.wf (metaGradStep U σ D g) s else 0)
      g (metaGradBirthTime i) t = metaGradSlaveAction U σ D g i t := fun i ↦ by
    rw [metaGradSlaveAction_def]; exact metaGradSlaveMin_congr U σ _ hx fun _ _ ↦ rfl
  have hw : ∀ i, metaGradPrior i * Real.exp (- ∑ s ∈ Finset.Ico (metaGradBirthTime i) t,
      metaGradSurrogateLoss (metaGradEta D i) (if h : s < t then
        WellFounded.fix Nat.lt_wfRel.wf (metaGradStep U σ D g) s else 0) (g s)
        (metaGradSlaveMin U σ (metaGradEta D i) (fun r ↦ if h : r < t then
          WellFounded.fix Nat.lt_wfRel.wf (metaGradStep U σ D g) r else 0)
          g (metaGradBirthTime i) s)) = metaGradWeight U σ D g i t := fun i ↦ by
    rw [metaGradWeight_def]; congr 3; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s < t := (Finset.mem_Ico.mp hs).2
    rw [hx s hst, metaGradSlaveAction_def]
    exact congrArg _ (metaGradSlaveMin_congr U σ _ (fun r hr ↦ hx r (hr.trans hst)) fun _ _ ↦ rfl)
  simp only [hy, hw]

/-- For `0 < D`, `metaGradSeq` simplifies to the `η_i * w_t(i)`-tilted average of active slave
actions. -/
theorem metaGradSeq_eq_of_pos {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    {D : ℝ} (hD : 0 < D) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metaGradSeq U σ D g t =
      (∑ i ∈ metaGradActiveGrid t, metaGradEta D i * metaGradWeight U σ D g i t)⁻¹ •
        ∑ i ∈ metaGradActiveGrid t,
          (metaGradEta D i * metaGradWeight U σ D g i t) • metaGradSlaveAction U σ D g i t := by
  rw [metaGradSeq_eq]; simp [sum_eta_mul_weight_pos U σ D hD g t]

/-- Feasibility of slave actions: `metaGradSlaveAction U σ D g i t ∈ U`. -/
theorem metaGradSlaveAction_mem {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) {σ : ℝ} (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    (D : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) :
    metaGradSlaveAction U σ D g i t ∈ U := by
  rw [metaGradSlaveAction_def]; exact metaGradSlaveMin_mem hU_closed hU_ne hU_bdd _ _ _ _ _

/-- Variational optimality of slave actions: `metaGradSlaveAction U σ D g i t` minimizes
`metaGradSlaveObj` on `U`. -/
theorem isMinOn_metaGradSlaveAction {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) {σ : ℝ} (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    (D : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i t : ℕ) :
    IsMinOn
      (metaGradSlaveObj σ (metaGradEta D i) (metaGradSeq U σ D g) g (metaGradBirthTime i) t) U
      (metaGradSlaveAction U σ D g i t) := by
  rw [metaGradSlaveAction_def]; exact isMinOn_metaGradSlaveMin hU_closed hU_ne hU_bdd _ _ _ _ _

/-- Feasibility of the master sequence: `metaGradSeq U σ D g t ∈ U` at every round `t`. -/
theorem metaGradSeq_mem {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ : ℝ} (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ) (D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metaGradSeq U σ D g t ∈ U := by
  rw [metaGradSeq_eq]; dsimp only; split_ifs with hZ
  · by_cases hD : 0 < D
    · rw [Finset.smul_sum, Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _]
      exact hU_conv.sum_mem (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hZ.le)
        (mul_nonneg (metaGradEta_nonneg hD.le i) (metaGradWeight_nonneg U σ D g i t)))
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ hZ.ne'])
        (fun i _ ↦ metaGradSlaveAction_mem hU_closed hU_ne hU_bdd D g i t)
    · have hZ_np : ∑ i ∈ metaGradActiveGrid t, metaGradEta D i * metaGradWeight U σ D g i t ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (by
          rw [metaGradEta_def]
          exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (by linarith)) (by positivity))
          (metaGradWeight_nonneg U σ D g i t)
      linarith
  · exact metaGradSlaveAction_mem hU_closed hU_ne hU_bdd D g 0 t

/-- Feasibility of `metaGradFullAction`. -/
theorem metaGradFullAction_mem {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ : ℝ} (hU_bdd : ∀ u ∈ U, ‖u‖ ≤ σ) (D : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metaGradFullAction U σ D g t ∈ U := by
  rw [metaGradFullAction_eq_metaGradSeq]
  exact metaGradSeq_mem hU_closed hU_ne hU_conv hU_bdd D g t

/-- Strict causality of `metaGradSeq`: agreeing on `g` for all rounds `s < t` implies equal
actions at round `t`. -/
theorem metaGradSeq_congr {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    {g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin d)} :
    ∀ t : ℕ, (∀ s < t, g₁ s = g₂ s) → metaGradSeq U σ D g₁ t = metaGradSeq U σ D g₂ t := by
  intro t; induction t using Nat.strong_induction_on with | ind k ih =>
  intro hg
  have hx : ∀ r < k, metaGradSeq U σ D g₁ r = metaGradSeq U σ D g₂ r :=
    fun r hr ↦ ih r hr fun s hs ↦ hg s (hs.trans hr)
  rw [metaGradSeq_eq, metaGradSeq_eq]
  have hy : ∀ i, metaGradSlaveAction U σ D g₁ i k = metaGradSlaveAction U σ D g₂ i k := fun i ↦ by
    rw [metaGradSlaveAction_def, metaGradSlaveAction_def]
    exact metaGradSlaveMin_congr U σ (metaGradEta D i) hx hg
  have hw : ∀ i, metaGradWeight U σ D g₁ i k = metaGradWeight U σ D g₂ i k := fun i ↦ by
    rw [metaGradWeight_def, metaGradWeight_def]; congr 3
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s < k := (Finset.mem_Ico.mp hs).2
    rw [hx s hsk, hg s hsk, metaGradSlaveAction_def, metaGradSlaveAction_def]
    exact congrArg _ (metaGradSlaveMin_congr U σ (metaGradEta D i)
      (fun r hr ↦ hx r (hr.trans hsk)) (fun r hr ↦ hg r (hr.trans hsk)))
  simp only [hy, hw]

/-- Strict causality of `metaGradFullAction`. -/
theorem metaGradFullAction_congr {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (σ D : ℝ)
    {g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} (hg : ∀ s < t, g₁ s = g₂ s) :
    metaGradFullAction U σ D g₁ t = metaGradFullAction U σ D g₂ t := by
  rw [metaGradFullAction_eq_metaGradSeq, metaGradFullAction_eq_metaGradSeq]
  exact metaGradSeq_congr U σ D t hg

end SurrogateAndAlgo

/-! ### Exponential inequality and master sleeping regret bound -/

section MasterSleepingBound

private lemma metaGradMaster_potential_step {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ D : ℝ} (hσ_bdd : ∀ u ∈ U, ‖u‖ ≤ σ) (hD : 0 < D)
    {g : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hgD : ∀ u ∈ U, ∀ v ∈ U, |⟪u - v, g t⟫_ℝ| ≤ D) :
    ∑ i ∈ metaGradActiveGrid (t + 1), metaGradWeight U σ D g i (t + 1) ≤
      ∑ i ∈ metaGradActiveGrid t, metaGradWeight U σ D g i t +
        ∑ i ∈ metaGradActiveGrid (t + 1) \ metaGradActiveGrid t, metaGradPrior i := by
  let x := metaGradSeq U σ D g; let y := metaGradSlaveAction U σ D g
  let w := metaGradWeight U σ D g
  rw [← Finset.sum_sdiff (metaGradActiveGrid_mono (Nat.le_succ t))]
  have hsdiff : ∑ i ∈ metaGradActiveGrid (t + 1) \ metaGradActiveGrid t, w i (t + 1) =
      ∑ i ∈ metaGradActiveGrid (t + 1) \ metaGradActiveGrid t, metaGradPrior i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_sdiff, mem_metaGradActiveGrid_iff, mem_metaGradActiveGrid_iff, not_le] at hi
      exact metaGradWeight_of_le U σ D g hi.2
  have hstep : ∑ i ∈ metaGradActiveGrid t, w i (t + 1) ≤ ∑ i ∈ metaGradActiveGrid t, w i t +
      ∑ i ∈ metaGradActiveGrid t, (metaGradEta D i * w i t) * ⟪x t - y i t, g t⟫_ℝ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [show w i (t + 1) = _ from metaGradWeight_succ U σ D g (mem_metaGradActiveGrid_iff.mp hi)]
    let z := metaGradEta D i * ⟪x t - y i t, g t⟫_ℝ
    have hz_eq : -metaGradSurrogateLoss (metaGradEta D i) (x t) (g t) (y i t) = z - z ^ 2 := by
      rw [metaGradSurrogateLoss_def, show ⟪y i t - x t, g t⟫_ℝ = -⟪x t - y i t, g t⟫_ℝ by
        rw [← inner_neg_left, neg_sub]]; dsimp [z]; ring
    have hz_abs : |z| ≤ 1 / 4 := by
      have hbd := hgD _ (metaGradSeq_mem hU_closed hU_ne hU_conv hσ_bdd D g t)
        _ (metaGradSlaveAction_mem hU_closed hU_ne hσ_bdd D g i t)
      rw [abs_mul, abs_of_pos (metaGradEta_pos hD i)]
      exact (mul_le_mul (metaGradEta_le_inv_four_mul hD i) hbd (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp [hD.ne'])
    rw [hz_eq]
    exact (mul_le_mul_of_nonneg_left (PaperLib.Optimization.exp_sub_sq_le_one_add (z := z)
      (by linarith [(abs_le.mp hz_abs).1])) (metaGradWeight_nonneg U σ D g i t)).trans_eq
      (by dsimp [z]; ring)
  have hcancel :
      ∑ i ∈ metaGradActiveGrid t, (metaGradEta D i * w i t) * ⟪x t - y i t, g t⟫_ℝ = 0 := by
    rw [show ∑ i ∈ metaGradActiveGrid t, (metaGradEta D i * w i t) * ⟪x t - y i t, g t⟫_ℝ =
      ⟪(∑ i ∈ metaGradActiveGrid t, metaGradEta D i * w i t) • x t -
        ∑ i ∈ metaGradActiveGrid t, (metaGradEta D i * w i t) • y i t, g t⟫_ℝ by
      rw [inner_sub_left, real_inner_smul_left, sum_inner, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, inner_sub_left, mul_sub],
      show x t = _ from metaGradSeq_eq_of_pos U σ hD g t, smul_smul,
      mul_inv_cancel₀ (sum_eta_mul_weight_pos U σ D hD g t).ne', one_smul, sub_self,
      inner_zero_left]
  dsimp only [w] at *; rw [hsdiff]; linarith

/-- **Master sleeping regret bound**: for every expert `i : ℕ`, the sleeping-interval master
surrogate regret `- ∑ t ∈ Ico s_i T, f_t^i(x_t^{η_i})` is at most `2 * Real.log (i + 2)`. -/
theorem metaGradMaster_sleeping_regret_le {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ D : ℝ} (hσ_bdd : ∀ u ∈ U, ‖u‖ ≤ σ) (hD : 0 < D)
    {g : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hgD : ∀ t < T, ∀ u ∈ U, ∀ v ∈ U, |⟪u - v, g t⟫_ℝ| ≤ D) (i : ℕ) :
    - ∑ t ∈ Finset.Ico (metaGradBirthTime i) T,
        metaGradSurrogateLoss (metaGradEta D i) (metaGradSeq U σ D g t) (g t)
          (metaGradSlaveAction U σ D g i t) ≤ 2 * Real.log ((i : ℝ) + 2) := by
  have hpot : ∀ n ≤ T, ∑ j ∈ metaGradActiveGrid n, metaGradWeight U σ D g j n ≤
      ∑ j ∈ metaGradActiveGrid n, metaGradPrior j := by
    intro n hn; induction n with
    | zero =>
      exact Finset.sum_le_sum fun j _ ↦ (metaGradWeight_of_le U σ D g (Nat.zero_le _)).le
    | succ m ih =>
      have hs := metaGradMaster_potential_step hU_closed hU_ne hU_conv hσ_bdd hD (hgD m hn)
      have hd := Finset.sum_sdiff (metaGradActiveGrid_mono (Nat.le_succ m)) (f := metaGradPrior)
      linarith [ih (Nat.le_of_lt hn)]
  by_cases hiT : metaGradBirthTime i < T
  · have hw_le : metaGradWeight U σ D g i T ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ metaGradWeight_nonneg U σ D g j T)
        (mem_metaGradActiveGrid_iff.mpr hiT.le)).trans
        ((hpot T le_rfl).trans (sum_metaGradPrior_le_one _))
    rw [metaGradWeight_def] at hw_le; have hpos := metaGradPrior_pos i
    have hexp_le : _ ≤ 1 / metaGradPrior i :=
      ((inv_mul_cancel_left₀ hpos.ne' _).symm.trans_le
        (mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr hpos.le))).trans_eq
        (by rw [mul_one, one_div])
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog; exact hlog.trans (log_inv_metaGradPrior_le i)
  · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hiT), Finset.sum_empty, neg_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))

end MasterSleepingBound

/-! ### Matrix log-determinant telescope bound -/

section MatrixLogDet

private lemma metaGradHessian_logDet_step_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (η : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {s₀ t : ℕ} (hst : s₀ ≤ t) :
    2 * η ^ 2 * ((g t).ofLp ⬝ᵥ ((metaGradHessian σ η g s₀ (t + 1))⁻¹ *ᵥ (g t).ofLp)) ≤
      Real.log (metaGradHessian σ η g s₀ (t + 1)).det -
        Real.log (metaGradHessian σ η g s₀ t).det := by
  let H₀ := metaGradHessian σ η g s₀ t; let H₁ := metaGradHessian σ η g s₀ (t + 1)
  have hH₀_det := (metaGradHessian_posDef hσ η g s₀ t).det_pos
  have hH₁_det := (metaGradHessian_posDef hσ η g s₀ (t + 1)).det_pos
  let v : Fin d → ℝ := (Real.sqrt 2 * η) • (g t).ofLp
  let U : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
  let V : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ v j
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hUV : U * V = (2 * η ^ 2) • Matrix.vecMulVec (g t).ofLp (g t).ofLp := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.vecMulVec, smul_eq_mul, v, Pi.smul_apply]
    linear_combination ((g t).ofLp i * (g t).ofLp j * η ^ 2) * hsq2
  have hH₀_eq : H₀ = H₁ + (-U) * V := by
    have hsucc := metaGradHessian_succ σ η g hst
    change H₁ = H₀ + (2 * η ^ 2) • Matrix.vecMulVec (g t).ofLp (g t).ofLp at hsucc
    rw [Matrix.neg_mul, hUV, hsucc, add_neg_cancel_right]
  have hdet_eq : H₀.det = H₁.det *
      (1 - 2 * η ^ 2 * ((g t).ofLp ⬝ᵥ (H₁⁻¹ *ᵥ (g t).ofLp))) := by
    rw [hH₀_eq, Matrix.det_add_mul (-U) V hH₁_det.ne'.isUnit, Matrix.det_fin_one]; congr 1
    rw [Matrix.add_apply, Matrix.one_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Matrix.mul_assoc, Matrix.mul_apply]
    have hrow : (∑ i : Fin d, V 0 i * (H₁⁻¹ * (-U)) i 0) = -(v ⬝ᵥ (H₁⁻¹ *ᵥ v)) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp only [V, U, Matrix.neg_apply, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib,
        neg_mul, mul_comm]
    have hquad : v ⬝ᵥ (H₁⁻¹ *ᵥ v) = 2 * η ^ 2 * ((g t).ofLp ⬝ᵥ (H₁⁻¹ *ᵥ (g t).ofLp)) := by
      dsimp [v]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, ← mul_assoc]
      linear_combination (η ^ 2 * ((g t).ofLp ⬝ᵥ (H₁⁻¹ *ᵥ (g t).ofLp))) * hsq2
    rw [hrow, hquad, sub_eq_add_neg]
  let α := 2 * η ^ 2 * ((g t).ofLp ⬝ᵥ (H₁⁻¹ *ᵥ (g t).ofLp))
  have h1α_pos : 0 < 1 - α := pos_of_mul_pos_right (hdet_eq ▸ hH₀_det) hH₁_det.le
  have hlog_le : Real.log (1 - α) ≤ -α := (Real.log_le_log h1α_pos (by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-α))).trans_eq (Real.log_exp _)
  have hlog_det : Real.log H₀.det = Real.log H₁.det + Real.log (1 - α) := by
    rw [hdet_eq, Real.log_mul hH₁_det.ne' h1α_pos.ne']
  change α ≤ Real.log H₁.det - Real.log H₀.det; linarith

/-- **Matrix log-determinant telescope bound**: for `1 ≤ d` and `0 < σ`,
`∑ s ∈ Ico s₀ T, 2 * η ^ 2 * (g_sᵀ H_{s+1}⁻¹ g_s)` is at most
`d * log (1 + (2 * η ^ 2 * σ ^ 2 / d) * ∑ s < T, ‖g_s‖ ^ 2)`. -/
theorem metaGradHessian_logDet_telescope_le {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    (η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s₀ T : ℕ) :
    ∑ s ∈ Finset.Ico s₀ T,
        2 * η ^ 2 * ((g s).ofLp ⬝ᵥ ((metaGradHessian σ η g s₀ (s + 1))⁻¹ *ᵥ (g s).ofLp)) ≤
      (d : ℝ) * Real.log (1 + (2 * η ^ 2 * σ ^ 2 / d) * ∑ s ∈ Finset.range T, ‖g s‖ ^ 2) := by
  have htele : ∑ s ∈ Finset.Ico s₀ T,
        2 * η ^ 2 * ((g s).ofLp ⬝ᵥ ((metaGradHessian σ η g s₀ (s + 1))⁻¹ *ᵥ (g s).ofLp)) ≤
      Real.log (metaGradHessian σ η g s₀ T).det -
        Real.log (metaGradHessian σ η g s₀ s₀).det := by
    induction T with
    | zero =>
      rw [Finset.Ico_eq_empty_of_le (Nat.zero_le s₀), Finset.sum_empty,
        metaGradHessian_of_le σ η g (Nat.zero_le s₀), metaGradHessian_of_le σ η g le_rfl, sub_self]
    | succ k ih =>
      by_cases hsk : s₀ ≤ k
      · rw [Finset.sum_Ico_succ_top hsk]; linarith [metaGradHessian_logDet_step_le hσ η g hsk]
      · have hk : k + 1 ≤ s₀ := not_le.mp hsk
        rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty, metaGradHessian_of_le σ η g hk,
          metaGradHessian_of_le σ η g le_rfl, sub_self]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hH_pd := metaGradHessian_posDef hσ η g s₀ T
  have hH0_det : (metaGradHessian σ η g s₀ s₀).det = ((σ ^ 2)⁻¹) ^ d := by
    rw [metaGradHessian_of_le σ η g le_rfl, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
  have hH0_pos := (metaGradHessian_posDef hσ η g s₀ s₀).det_pos
  have htr_eq : (metaGradHessian σ η g s₀ T).trace =
      (d : ℝ) * (σ ^ 2)⁻¹ + ∑ s ∈ Finset.Ico s₀ T, 2 * η ^ 2 * ‖g s‖ ^ 2 := by
    rw [metaGradHessian_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Matrix.trace_sum, mul_comm (σ ^ 2)⁻¹]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec,
        ← real_inner_eq_dotProduct, real_inner_self_eq_norm_sq])
  have htrace : (metaGradHessian σ η g s₀ T).trace ≤
      (d : ℝ) * (σ ^ 2)⁻¹ + 2 * η ^ 2 * ∑ s ∈ Finset.range T, ‖g s‖ ^ 2 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ Finset.mem_range.mpr
      (Finset.mem_Ico.mp hs).2) (fun _ _ _ ↦ by positivity : ∀ s ∈ Finset.range T,
        s ∉ Finset.Ico s₀ T → 0 ≤ 2 * η ^ 2 * ‖g s‖ ^ 2)
    rw [htr_eq, Finset.mul_sum]; linarith
  have hdet_amgm := hH_pd.posSemidef.det_le_trace_div_card_pow; rw [Fintype.card_fin] at hdet_amgm
  have htrace_div : (metaGradHessian σ η g s₀ T).trace / d ≤
      (σ ^ 2)⁻¹ * (1 + (2 * η ^ 2 * σ ^ 2 / d) * ∑ s ∈ Finset.range T, ‖g s‖ ^ 2) :=
    (div_le_div_of_nonneg_right htrace hd_pos.le).trans_eq (by field_simp [hd_pos.ne', hσ.ne'])
  have hpow_le : (metaGradHessian σ η g s₀ T).det ≤ (metaGradHessian σ η g s₀ s₀).det *
      (1 + (2 * η ^ 2 * σ ^ 2 / d) * ∑ s ∈ Finset.range T, ‖g s‖ ^ 2) ^ d :=
    (hdet_amgm.trans (pow_le_pow_left₀ (by rw [htr_eq]; positivity) htrace_div d)).trans_eq
      (by rw [mul_pow, hH0_det])
  have hlog := Real.log_le_log (div_pos hH_pd.det_pos hH0_pos) ((div_le_iff₀ hH0_pos).mpr
    (by linarith))
  rw [Real.log_div hH_pd.det_pos.ne' hH0_pos.ne', Real.log_pow] at hlog; exact htele.trans hlog

end MatrixLogDet

/-! ### Slave quadratic FTRL bound and main second-order MetaGrad regret bound -/

section SlaveAndMainRegret

private lemma metaGradSlave_stability_step {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hσ_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    {g : ℕ → EuclideanSpace ℝ (Fin d)} (i t : ℕ) (ht : metaGradBirthTime i ≤ t)
    (hgD : ∀ u ∈ U, ∀ v ∈ U, |⟪u - v, g t⟫_ℝ| ≤ D) :
    metaGradSurrogateLoss (metaGradEta D i) (metaGradSeq U σ D g t) (g t)
        (metaGradSlaveAction U σ D g i t) -
      metaGradSurrogateLoss (metaGradEta D i) (metaGradSeq U σ D g t) (g t)
        (metaGradSlaveAction U σ D g i (t + 1)) ≤
      (9 / 4 : ℝ) * (2 * metaGradEta D i ^ 2 * ((g t).ofLp ⬝ᵥ
        ((metaGradHessian σ (metaGradEta D i) g (metaGradBirthTime i) (t + 1))⁻¹ *ᵥ
          (g t).ofLp))) := by
  let η := metaGradEta D i; let y₀ := metaGradSlaveAction U σ D g i t
  let y₁ := metaGradSlaveAction U σ D g i (t + 1); let x_t := metaGradSeq U σ D g t
  let H₁ := metaGradHessian σ η g (metaGradBirthTime i) (t + 1)
  have hy₀_mem := metaGradSlaveAction_mem hU_closed hU_ne hσ_bdd D g i t
  have hy₁_mem := metaGradSlaveAction_mem hU_closed hU_ne hσ_bdd D g i (t + 1)
  have hx_mem := metaGradSeq_mem hU_closed hU_ne hU_conv hσ_bdd D g t
  have hlower : (1 / 2 : ℝ) * ((y₀ - y₁).ofLp ⬝ᵥ (H₁ *ᵥ (y₀ - y₁).ofLp)) ≤
      metaGradSurrogateLoss η x_t (g t) y₀ - metaGradSurrogateLoss η x_t (g t) y₁ := by
    have hmin₀ := isMinOn_iff.mp (isMinOn_metaGradSlaveAction hU_closed hU_ne hσ_bdd D g i t)
      y₁ hy₁_mem
    have hquad := isMinOn_metaGradSlaveObj_quadratic_lower hU_conv (metaGradSeq U σ D g) g
      (metaGradBirthTime i) (t + 1) hy₁_mem hy₀_mem
      (isMinOn_metaGradSlaveAction hU_closed hU_ne hσ_bdd D g i (t + 1))
    dsimp only [η, y₀, y₁, x_t, H₁] at *
    linarith [metaGradSlaveObj_succ σ η (metaGradSeq U σ D g) g ht y₀,
      metaGradSlaveObj_succ σ η (metaGradSeq U σ D g) g ht y₁]
  let c := η + 2 * η ^ 2 * ⟪y₀ - x_t, g t⟫_ℝ
  have hloss_diff : metaGradSurrogateLoss η x_t (g t) y₀ -
      metaGradSurrogateLoss η x_t (g t) y₁ ≤ c * ⟪y₀ - y₁, g t⟫_ℝ := by
    rw [metaGradSurrogateLoss_def, metaGradSurrogateLoss_def,
      show ⟪y₁ - x_t, g t⟫_ℝ = ⟪y₀ - x_t, g t⟫_ℝ - ⟪y₀ - y₁, g t⟫_ℝ by
        rw [show y₁ - x_t = (y₀ - x_t) - (y₀ - y₁) by abel, inner_sub_left]]
    have : 0 ≤ η ^ 2 * ⟪y₀ - y₁, g t⟫_ℝ ^ 2 := by positivity
    dsimp [c]; linarith
  have hc_abs : |c| ≤ (3 / 2 : ℝ) * η := by
    have hη_pos := metaGradEta_pos hD i
    have hprod : |η * ⟪y₀ - x_t, g t⟫_ℝ| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hη_pos]
      exact (mul_le_mul (metaGradEta_le_inv_four_mul hD i) (hgD y₀ hy₀_mem x_t hx_mem)
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hD.ne'])
    rw [show c = η * (1 + 2 * (η * ⟪y₀ - x_t, g t⟫_ℝ)) by dsimp [c]; ring,
      abs_mul, abs_of_pos hη_pos]
    have := abs_le.mp hprod
    have hmid : |1 + 2 * (η * ⟪y₀ - x_t, g t⟫_ℝ)| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hH₁_pd := metaGradHessian_posDef hσ η g (metaGradBirthTime i) (t + 1)
  let d_vec : Fin d → ℝ := (y₀ - y₁).ofLp; let w : Fin d → ℝ := c • (H₁⁻¹ *ᵥ (g t).ofLp)
  have hHw : H₁ *ᵥ w = c • (g t).ofLp := by
    dsimp [w]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H₁ hH₁_pd.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hdHw : d_vec ⬝ᵥ (H₁ *ᵥ w) = c * ⟪y₀ - y₁, g t⟫_ℝ := by
    rw [hHw, dotProduct_smul, smul_eq_mul, ← real_inner_eq_dotProduct, mul_comm]
  have hsym : w ⬝ᵥ (H₁ *ᵥ d_vec) = d_vec ⬝ᵥ (H₁ *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (metaGradHessian_isSymm σ η g (metaGradBirthTime i) (t + 1)).eq, dotProduct_comm]
  have hpsd_rem : 0 ≤ (d_vec - (2 : ℝ) • w) ⬝ᵥ (H₁ *ᵥ (d_vec - (2 : ℝ) • w)) := by
    simpa [star_trivial] using hH₁_pd.posSemidef.dotProduct_mulVec_nonneg (d_vec - (2 : ℝ) • w)
  have h1 : d_vec ⬝ᵥ (H₁ *ᵥ w) ≤ 2 * (w ⬝ᵥ (H₁ *ᵥ w)) := by
    have h2w_d : ((2 : ℝ) • w) ⬝ᵥ (H₁ *ᵥ d_vec) = 2 * (w ⬝ᵥ (H₁ *ᵥ d_vec)) := by
      rw [smul_dotProduct, smul_eq_mul]
    have hd_2w : d_vec ⬝ᵥ ((2 : ℝ) • (H₁ *ᵥ w)) = 2 * (d_vec ⬝ᵥ (H₁ *ᵥ w)) := by
      rw [dotProduct_smul, smul_eq_mul]
    have h2w_2w : ((2 : ℝ) • w) ⬝ᵥ ((2 : ℝ) • (H₁ *ᵥ w)) = 4 * (w ⬝ᵥ (H₁ *ᵥ w)) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      h2w_d, hd_2w, h2w_2w, hsym] at hpsd_rem
    have hlow : (1 / 2 : ℝ) * (d_vec ⬝ᵥ (H₁ *ᵥ d_vec)) ≤ d_vec ⬝ᵥ (H₁ *ᵥ w) := by
      rw [hdHw]; exact hlower.trans hloss_diff
    linarith
  have hw_quad : w ⬝ᵥ (H₁ *ᵥ w) = c ^ 2 * ((g t).ofLp ⬝ᵥ (H₁⁻¹ *ᵥ (g t).ofLp)) := by
    rw [hHw]; dsimp [w]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm]; ring
  rw [hdHw, hw_quad] at h1
  have hg_nn : 0 ≤ (g t).ofLp ⬝ᵥ (H₁⁻¹ *ᵥ (g t).ofLp) := by
    simpa [star_trivial] using hH₁_pd.inv.posSemidef.dotProduct_mulVec_nonneg (g t).ofLp
  have hc_sq : c ^ 2 ≤ (9 / 4 : ℝ) * η ^ 2 := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg c) hc_abs 2, sq_abs c]
  exact hloss_diff.trans (by nlinarith [mul_le_mul_of_nonneg_right hc_sq hg_nn])

/-- **Slave FTRL quadratic regret bound**: for any comparator `u ∈ U`,
`∑ t ∈ Ico s_i T, (f_t^i(x_t^{η_i}) - f_t^i(u))` is at most
`1 / 2 + (9 / 4) * d * log (1 + σ ^ 2 * G ^ 2 * T / (8 * D ^ 2 * d))`. -/
theorem metaGradSlave_regret_le {d : ℕ} (hd : 1 ≤ d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ D G : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hσ_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    {g : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ} (hgG : ∀ t < T, ‖g t‖ ≤ G)
    (hgD : ∀ t < T, ∀ u ∈ U, ∀ v ∈ U, |⟪u - v, g t⟫_ℝ| ≤ D)
    (i : ℕ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) :
    ∑ t ∈ Finset.Ico (metaGradBirthTime i) T,
      (metaGradSurrogateLoss (metaGradEta D i) (metaGradSeq U σ D g t) (g t)
          (metaGradSlaveAction U σ D g i t) -
        metaGradSurrogateLoss (metaGradEta D i) (metaGradSeq U σ D g t) (g t) u) ≤
      1 / 2 + (9 / 4 : ℝ) * d * Real.log (1 + (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d)) := by
  let s₀ := metaGradBirthTime i; let η := metaGradEta D i
  let x := metaGradSeq U σ D g; let y := metaGradSlaveAction U σ D g i
  have hbase : ∀ n ≤ s₀,
      0 ≤ metaGradSlaveObj σ η x g s₀ n (y n) - metaGradSlaveObj σ η x g s₀ s₀ (y s₀) := by
    intro n hn
    have hmins := isMinOn_iff.mp (isMinOn_metaGradSlaveAction hU_closed hU_ne hσ_bdd D g i s₀)
      (y n) (metaGradSlaveAction_mem hU_closed hU_ne hσ_bdd D g i n)
    rw [metaGradSlaveObj_of_le _ _ _ _ le_rfl, metaGradSlaveObj_of_le _ _ _ _ le_rfl] at hmins
    rw [metaGradSlaveObj_of_le _ _ _ _ hn, metaGradSlaveObj_of_le _ _ _ _ le_rfl]; linarith
  have hFTL : ∀ n, ∑ t ∈ Finset.Ico s₀ n, metaGradSurrogateLoss η (x t) (g t) (y (t + 1)) ≤
      metaGradSlaveObj σ η x g s₀ n (y n) - metaGradSlaveObj σ η x g s₀ s₀ (y s₀) := by
    intro n; induction n with
    | zero =>
      rw [Finset.Ico_eq_empty_of_le (Nat.zero_le s₀), Finset.sum_empty]
      exact hbase 0 (Nat.zero_le _)
    | succ m ih =>
      by_cases hsm : s₀ ≤ m
      · rw [Finset.sum_Ico_succ_top hsm]
        have hmin_m := isMinOn_iff.mp (isMinOn_metaGradSlaveAction hU_closed hU_ne hσ_bdd D g i m)
          (y (m + 1)) (metaGradSlaveAction_mem hU_closed hU_ne hσ_bdd D g i (m + 1))
        linarith [metaGradSlaveObj_succ σ η x g hsm (y (m + 1))]
      · rw [Finset.Ico_eq_empty_of_le (not_le.mp hsm), Finset.sum_empty]
        exact hbase _ (not_le.mp hsm)
  have hFTL_u : ∑ t ∈ Finset.Ico s₀ T, (metaGradSurrogateLoss η (x t) (g t) (y (t + 1)) -
      metaGradSurrogateLoss η (x t) (g t) u) ≤ 1 / 2 := by
    have hminT := isMinOn_iff.mp (isMinOn_metaGradSlaveAction hU_closed hU_ne hσ_bdd D g i T) u hu
    have hreg_u : (2 * σ ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (hσ_bdd u hu) 2)
        (by positivity)).trans_eq (by field_simp [hσ.ne'])
    have : 0 ≤ metaGradSlaveObj σ η x g s₀ s₀ (y s₀) := by
      rw [metaGradSlaveObj_of_le _ _ _ _ le_rfl]; positivity
    rw [Finset.sum_sub_distrib]; linarith [hFTL T, metaGradSlaveObj_def σ η x g s₀ T u]
  have hstab : ∑ t ∈ Finset.Ico s₀ T, (metaGradSurrogateLoss η (x t) (g t) (y t) -
      metaGradSurrogateLoss η (x t) (g t) (y (t + 1))) ≤
      (9 / 4 : ℝ) * d * Real.log (1 + (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d)) := by
    have hsum_stab : ∑ t ∈ Finset.Ico s₀ T, (metaGradSurrogateLoss η (x t) (g t) (y t) -
          metaGradSurrogateLoss η (x t) (g t) (y (t + 1))) ≤ (9 / 4 : ℝ) * ∑ t ∈ Finset.Ico s₀ T,
          2 * η ^ 2 * ((g t).ofLp ⬝ᵥ ((metaGradHessian σ η g s₀ (t + 1))⁻¹ *ᵥ (g t).ofLp)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht ↦ metaGradSlave_stability_step hU_closed hU_ne hU_conv
        hσ hD hσ_bdd i t (Finset.mem_Ico.mp ht).1 (hgD t (Finset.mem_Ico.mp ht).2)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hη_sq : 2 * η ^ 2 ≤ 1 / (8 * D ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (metaGradEta_nonneg hD.le i)
        (metaGradEta_le_inv_four_mul hD i) 2) (by norm_num)).trans_eq
        (by field_simp [hD.ne']; ring)
    have hg_sum : ∑ s ∈ Finset.range T, ‖g s‖ ^ 2 ≤ (T : ℝ) * G ^ 2 :=
      (Finset.sum_le_sum fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
        (hgG s (Finset.mem_range.mp hs)) 2).trans_eq (by simp [nsmul_eq_mul])
    have hlog_arg : 1 + (2 * η ^ 2 * σ ^ 2 / d) * ∑ s ∈ Finset.range T, ‖g s‖ ^ 2 ≤
        1 + (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d) := by
      have hcoeff : 2 * η ^ 2 * σ ^ 2 / d ≤ σ ^ 2 / (8 * D ^ 2 * d) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη_sq (by positivity))
          hd_pos.le).trans_eq (by ring)
      have := mul_le_mul hcoeff hg_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      linarith [show (σ ^ 2 / (8 * D ^ 2 * d)) * ((T : ℝ) * G ^ 2) =
        (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d) by ring]
    have h94 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) hlog_arg) hd_pos.le)
      (by norm_num : (0 : ℝ) ≤ 9 / 4)).trans_eq
      (by ring : (9 / 4 : ℝ) * ((d : ℝ) * Real.log _) = (9 / 4 : ℝ) * d * Real.log _)
    exact hsum_stab.trans ((mul_le_mul_of_nonneg_left
      (metaGradHessian_logDet_telescope_le hd hσ η g s₀ T) (by norm_num)).trans h94)
  have hcomb := add_le_add hstab hFTL_u; rw [← Finset.sum_add_distrib, add_comm] at hcomb
  simpa only [sub_add_sub_cancel] using hcomb

/-- Logarithmic complexity factor `Γ_{d, σ, D, G}(T)` in the MetaGrad second-order regret
bound. -/
def metaGradGamma (d : ℕ) (σ D G : ℝ) (T : ℕ) : ℝ :=
  1 + (9 / 4 : ℝ) * d * Real.log (1 + (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d)) +
    2 * Real.log ((Nat.log 2 (4 * (T + 1)) : ℝ) + 2)

/-- Definitional formula for `Optimization.metaGradGamma`. -/
theorem metaGradGamma_def (d : ℕ) (σ D G : ℝ) (T : ℕ) :
    metaGradGamma d σ D G T =
      1 + (9 / 4 : ℝ) * d * Real.log (1 + (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d)) +
        2 * Real.log ((Nat.log 2 (4 * (T + 1)) : ℝ) + 2) := by rw [metaGradGamma]

/-- `metaGradGamma` is always at least `1`. -/
theorem one_le_metaGradGamma (d : ℕ) (σ D G : ℝ) (T : ℕ) : 1 ≤ metaGradGamma d σ D G T := by
  rw [metaGradGamma_def]
  have h1 : 0 ≤ Real.log (1 + (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d)) :=
    Real.log_nonneg (by linarith [show 0 ≤ (σ ^ 2 * G ^ 2 * T) / (8 * D ^ 2 * d) by positivity])
  have h2 : 0 ≤ Real.log ((Nat.log 2 (4 * (T + 1)) : ℝ) + 2) := Real.log_nonneg (by linarith)
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (9 / 4 : ℝ) * d) h1]

/-- **Main anytime full-matrix MetaGrad second-order regret bound**: for every horizon `T` and
every comparator `u ∈ U`, `∑ t < T, ⟪metaGradSeq U σ D g t - u, g t⟫` is at most
`3 * √((∑ t < T, ⟪metaGradSeq U σ D g t - u, g t⟫ ^ 2) * Γ) + 8 * D * Γ`. -/
theorem metaGradSeq_regret_le {d : ℕ} (hd : 1 ≤ d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ D G : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hσ_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    {g : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ} (hgG : ∀ t < T, ‖g t‖ ≤ G)
    (hgD : ∀ t < T, ∀ u ∈ U, ∀ v ∈ U, |⟪u - v, g t⟫_ℝ| ≤ D)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) :
    ∑ t ∈ Finset.range T, ⟪metaGradSeq U σ D g t - u, g t⟫_ℝ ≤
      3 * Real.sqrt ((∑ t ∈ Finset.range T, ⟪metaGradSeq U σ D g t - u, g t⟫_ℝ ^ 2) *
        metaGradGamma d σ D G T) +
      8 * D * metaGradGamma d σ D G T := by
  let x := metaGradSeq U σ D g; let R := ∑ t ∈ Finset.range T, ⟪x t - u, g t⟫_ℝ
  let V := ∑ t ∈ Finset.range T, ⟪x t - u, g t⟫_ℝ ^ 2; let Γ := metaGradGamma d σ D G T
  have hΓ_ge : 1 ≤ Γ := one_le_metaGradGamma d σ D G T
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV_le : V ≤ (T : ℝ) * D ^ 2 := (Finset.sum_le_sum fun t ht ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hgD t (Finset.mem_range.mp ht) _
      (metaGradSeq_mem hU_closed hU_ne hU_conv hσ_bdd D g t) u hu) 2).trans_eq
    (by simp [nsmul_eq_mul])
  have hgrid_bound : ∀ i ∈ metaGradActiveGrid T,
      R ≤ metaGradEta D i * V + Γ / metaGradEta D i := by
    intro i hi
    have hi_le : i ≤ Nat.log 2 (4 * (T + 1)) := by
      rw [metaGradActiveGrid_def, Finset.mem_range, Nat.lt_succ_iff] at hi; exact hi
    have hsi_le : metaGradBirthTime i ≤ T := mem_metaGradActiveGrid_iff.mp hi
    have hη_pos := metaGradEta_pos hD i
    have hcomb : ∑ t ∈ Finset.Ico (metaGradBirthTime i) T,
        (-metaGradSurrogateLoss (metaGradEta D i) (x t) (g t) u) ≤ Γ - 1 / 2 := by
      have h0 := add_le_add
        (metaGradMaster_sleeping_regret_le hU_closed hU_ne hU_conv hσ_bdd hD hgD i)
        (metaGradSlave_regret_le hd hU_closed hU_ne hU_conv hσ hD hσ_bdd hgG hgD i hu)
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, show ∑ t ∈ Finset.Ico
        (metaGradBirthTime i) T, (-metaGradSurrogateLoss (metaGradEta D i) (x t) (g t)
          (metaGradSlaveAction U σ D g i t) + (metaGradSurrogateLoss (metaGradEta D i) (x t) (g t)
            (metaGradSlaveAction U σ D g i t) - metaGradSurrogateLoss (metaGradEta D i) (x t) (g t)
              u)) = ∑ t ∈ Finset.Ico (metaGradBirthTime i) T,
        (-metaGradSurrogateLoss (metaGradEta D i) (x t) (g t) u) from
        Finset.sum_congr rfl fun _ _ ↦ by ring] at h0
      have hlog_i : Real.log ((i : ℝ) + 2) ≤ Real.log ((Nat.log 2 (4 * (T + 1)) : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hi_le 2)
      dsimp [Γ]; rw [metaGradGamma_def]; linarith
    have hsurr : ∑ t ∈ Finset.Ico (metaGradBirthTime i) T,
        (-metaGradSurrogateLoss (metaGradEta D i) (x t) (g t) u) =
        metaGradEta D i * ∑ t ∈ Finset.Ico (metaGradBirthTime i) T, ⟪x t - u, g t⟫_ℝ -
          metaGradEta D i ^ 2 *
            ∑ t ∈ Finset.Ico (metaGradBirthTime i) T, ⟪x t - u, g t⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [metaGradSurrogateLoss_def, show ⟪u - x t, g t⟫_ℝ = -⟪x t - u, g t⟫_ℝ by
        rw [← inner_neg_left, neg_sub]]; ring
    have hV_ico : ∑ t ∈ Finset.Ico (metaGradBirthTime i) T, ⟪x t - u, g t⟫_ℝ ^ 2 ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2) fun _ _ _ ↦ sq_nonneg _
    have hico_le : ∑ t ∈ Finset.Ico (metaGradBirthTime i) T, ⟪x t - u, g t⟫_ℝ ≤
        metaGradEta D i * V + (Γ - 1 / 2) / metaGradEta D i := by
      have hmul_ico : (∑ t ∈ Finset.Ico (metaGradBirthTime i) T, ⟪x t - u, g t⟫_ℝ) *
          metaGradEta D i ≤ metaGradEta D i ^ 2 * V + (Γ - 1 / 2) := by
        have := mul_le_mul_of_nonneg_left hV_ico (sq_nonneg (metaGradEta D i))
        linarith
      calc
        ∑ t ∈ Finset.Ico (metaGradBirthTime i) T, ⟪x t - u, g t⟫_ℝ
            ≤ (metaGradEta D i ^ 2 * V + (Γ - 1 / 2)) / metaGradEta D i :=
              (le_div_iff₀ hη_pos).mpr hmul_ico
        _ = metaGradEta D i * V + (Γ - 1 / 2) / metaGradEta D i := by
          field_simp [hη_pos.ne']
    have hsplit_R : R = ∑ t ∈ Finset.range (metaGradBirthTime i), ⟪x t - u, g t⟫_ℝ +
        ∑ t ∈ Finset.Ico (metaGradBirthTime i) T, ⟪x t - u, g t⟫_ℝ := by
      dsimp [R]; rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) hsi_le]
    have hprefix : ∑ t ∈ Finset.range (metaGradBirthTime i), ⟪x t - u, g t⟫_ℝ ≤
        (1 / 2 : ℝ) / metaGradEta D i := by
      calc
        ∑ t ∈ Finset.range (metaGradBirthTime i), ⟪x t - u, g t⟫_ℝ
            ≤ ∑ _t ∈ Finset.range (metaGradBirthTime i), D := Finset.sum_le_sum fun t ht ↦
              (le_abs_self _).trans (hgD t ((Finset.mem_range.mp ht).trans_le hsi_le) _
                (metaGradSeq_mem hU_closed hU_ne hU_conv hσ_bdd D g t) u hu)
        _ = (metaGradBirthTime i : ℝ) * D := by simp [nsmul_eq_mul]
        _ ≤ (1 / 2 : ℝ) / metaGradEta D i :=
          (le_div_iff₀ hη_pos).mpr (by linarith [metaGradBirthTime_mul_eta_mul_le hD i])
    linarith [show (1 / 2 : ℝ) / metaGradEta D i + (Γ - 1 / 2) / metaGradEta D i =
      Γ / metaGradEta D i by ring]
  by_cases hV_small : V ≤ 16 * D ^ 2 * Γ
  · have h0 := hgrid_bound 0 (zero_mem_metaGradActiveGrid T)
    rw [show metaGradEta D 0 = (4 * D)⁻¹ by simp [metaGradEta_def]] at h0
    have h1 : (4 * D)⁻¹ * V ≤ 4 * D * Γ :=
      (mul_le_mul_of_nonneg_left hV_small (by positivity)).trans_eq (by field_simp [hD.ne']; ring)
    have h2 : Γ / (4 * D)⁻¹ = 4 * D * Γ := by field_simp [hD.ne']
    linarith [show 0 ≤ 3 * Real.sqrt (V * Γ) by positivity]
  · have hV_large : 16 * D ^ 2 * Γ < V := not_le.mp hV_small
    let L := Nat.log 2 (4 * (T + 1))
    have h2L : 2 * (T + 1) < 2 ^ L := by
      have hL_pow := Nat.lt_pow_succ_log_self one_lt_two (4 * (T + 1))
      change 4 * (T + 1) < 2 ^ (L + 1) at hL_pow; rw [pow_succ'] at hL_pow; omega
    have hPL : metaGradEta D L ^ 2 * V ≤ Γ := by
      rw [show metaGradEta D L = (4 * D * (2 : ℝ) ^ L)⁻¹ by
        rw [metaGradEta_def, inv_pow, ← mul_inv], inv_pow, inv_mul_le_iff₀ (by positivity)]
      rcases Nat.eq_zero_or_pos T with rfl | _
      · rw [show V = 0 by simp [V]]; positivity
      · have hcast : (2 * ((T : ℝ) + 1)) < (2 : ℝ) ^ L := by exact_mod_cast h2L
        have h1 : (T : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
        calc V ≤ (T : ℝ) * D ^ 2 := hV_le
          _ ≤ 1 * (16 * D ^ 2 * ((2 : ℝ) ^ L) ^ 2) := by nlinarith [sq_nonneg D]
          _ ≤ Γ * (16 * D ^ 2 * ((2 : ℝ) ^ L) ^ 2) :=
            mul_le_mul_of_nonneg_right hΓ_ge (by positivity)
          _ = (4 * D * (2 : ℝ) ^ L) ^ 2 * Γ := by ring
    classical
    have hex : ∃ k, metaGradEta D k ^ 2 * V ≤ Γ := ⟨L, hPL⟩
    let i := Nat.find hex
    have hi_prop : metaGradEta D i ^ 2 * V ≤ Γ := Nat.find_spec hex
    have hi_mem : i ∈ metaGradActiveGrid T := by
      rw [metaGradActiveGrid_def, Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.find_min' hex hPL
    have hi_pos : 0 < i := by
      by_contra hi0
      rw [Nat.eq_zero_of_not_pos hi0, metaGradEta_def, pow_zero, mul_one, inv_pow,
        inv_mul_le_iff₀ (by positivity)] at hi_prop; linarith
    have hi_prev : Γ < metaGradEta D (i - 1) ^ 2 * V :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt hi_pos Nat.one_pos))
    have hη_prev : metaGradEta D (i - 1) = 2 * metaGradEta D i := by
      have hs := metaGradEta_succ D (i - 1); rw [Nat.sub_add_cancel hi_pos] at hs; linarith
    rw [hη_prev] at hi_prev; have hηi_pos := metaGradEta_pos hD i
    have h1 : metaGradEta D i * V ≤ Real.sqrt (V * Γ) := Real.le_sqrt_of_sq_le <| by
      nlinarith [mul_le_mul_of_nonneg_right hi_prop hV_nn]
    have h2 : Γ / metaGradEta D i ≤ 2 * Real.sqrt (V * Γ) := by
      have hlt_sq : Γ / (4 * metaGradEta D i ^ 2) < V :=
        (div_lt_iff₀ (by positivity : 0 < 4 * metaGradEta D i ^ 2)).mpr (by linarith)
      have hsqrt : Γ / (2 * metaGradEta D i) ≤ Real.sqrt (V * Γ) := Real.le_sqrt_of_sq_le <|
        calc (Γ / (2 * metaGradEta D i)) ^ 2 = (Γ / (4 * metaGradEta D i ^ 2)) * Γ := by ring
          _ ≤ V * Γ := mul_le_mul_of_nonneg_right hlt_sq.le (by linarith)
      linarith [mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2),
        show 2 * (Γ / (2 * metaGradEta D i)) = Γ / metaGradEta D i by ring]
    linarith [hgrid_bound i hi_mem, show 0 ≤ 8 * D * Γ by positivity]

/-- Regret bound for `Optimization.metaGradFullAction`, matching
`Optimization.metaGradSeq_regret_le`. -/
theorem metaGradFullAction_regret_le {d : ℕ} (hd : 1 ≤ d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_closed : IsClosed U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    {σ D G : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hσ_bdd : ∀ u ∈ U, ‖u‖ ≤ σ)
    {g : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ} (hgG : ∀ t < T, ‖g t‖ ≤ G)
    (hgD : ∀ t < T, ∀ u ∈ U, ∀ v ∈ U, |⟪u - v, g t⟫_ℝ| ≤ D)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) :
    ∑ t ∈ Finset.range T, ⟪metaGradFullAction U σ D g t - u, g t⟫_ℝ ≤
      3 * Real.sqrt ((∑ t ∈ Finset.range T, ⟪metaGradFullAction U σ D g t - u, g t⟫_ℝ ^ 2) *
        metaGradGamma d σ D G T) +
      8 * D * metaGradGamma d σ D G T := by
  simpa only [metaGradFullAction_eq_metaGradSeq] using
    metaGradSeq_regret_le hd hU_closed hU_ne hU_conv hσ hD hσ_bdd hgG hgD hu

end SlaveAndMainRegret

/-! ### Non-degenerate `EuclideanSpace ℝ (Fin 2)` witness -/

section Witness

private lemma witness_slaveAction_eq_zero (i : ℕ) {t : ℕ} (ht : t ≤ metaGradBirthTime i) :
    metaGradSlaveAction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 2
      (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) i t = 0 := by
  rw [metaGradSlaveAction_def]
  refine metaGradSlaveMin_eq_of_isMinOn Metric.isClosed_closedBall
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (convex_closedBall 0 1) zero_lt_one
    (fun v hv ↦ by simpa using hv) _ _ _ _ _ (Metric.mem_closedBall_self zero_le_one)
    (isMinOn_iff.mpr fun x _ ↦ by
      rw [metaGradSlaveObj_of_le _ _ _ _ ht, metaGradSlaveObj_of_le _ _ _ _ ht]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity)

private lemma witness_slave_inner_neg (i : ℕ) (hsi0 : metaGradBirthTime i = 0) :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    ⟪metaGradSlaveAction U 1 2 g i 1, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ < 0 := by
  intro U g
  have hU_ne : U.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hσ_bdd : ∀ v ∈ U, ‖v‖ ≤ 1 := fun v hv ↦ by simpa [U] using hv
  have hx0_eq : metaGradSeq U 1 2 g 0 = 0 := by
    have hsum0 : (∑ j ∈ metaGradActiveGrid 0, (metaGradEta 2 j * metaGradWeight U 1 2 g j 0) •
        metaGradSlaveAction U 1 2 g j 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [witness_slaveAction_eq_zero j (Nat.zero_le _), smul_zero]
    rw [metaGradSeq_eq_of_pos U 1 (by norm_num) g 0, hsum0, smul_zero]
  let η := metaGradEta 2 i; let z : EuclideanSpace ℝ (Fin 2) := (-η) • g 0
  have hη_pos : 0 < η := metaGradEta_pos (by norm_num : (0 : ℝ) < 2) i
  have hη_le : η ≤ 1 / 8 := by
    simpa [η, show (4 * (2 : ℝ))⁻¹ = 1 / 8 by norm_num] using
      metaGradEta_le_inv_four_mul (by norm_num : (0 : ℝ) < 2) i
  have hg_norm : ‖g 0‖ = 1 := by simp [g, EuclideanSpace.single]
  have hz_mem : z ∈ U := by
    simp only [U, Metric.mem_closedBall, dist_zero_right, z, norm_smul, Real.norm_eq_abs,
      abs_neg, hg_norm, mul_one, abs_of_pos hη_pos]; linarith
  have hz_neg : metaGradSlaveObj 1 η (metaGradSeq U 1 2 g) g (metaGradBirthTime i) 1 z < 0 := by
    rw [hsi0, metaGradSlaveObj_succ _ _ _ _ le_rfl, metaGradSlaveObj_of_le _ _ _ _ le_rfl,
      metaGradSurrogateLoss_def, hx0_eq, sub_zero,
      show ‖z‖ ^ 2 = η ^ 2 by simp [z, norm_smul, hg_norm],
      show ⟪z, g 0⟫_ℝ = -η by simp [z, real_inner_smul_left, hg_norm]]
    have hη_sq : η ^ 2 ≤ 1 / 64 := by nlinarith
    nlinarith [sq_pos_of_pos hη_pos]
  have hy_lt := (isMinOn_iff.mp (isMinOn_metaGradSlaveAction Metric.isClosed_closedBall
    hU_ne hσ_bdd 2 g i 1) z hz_mem).trans_lt hz_neg
  rw [hsi0, metaGradSlaveObj_succ _ _ _ _ le_rfl, metaGradSlaveObj_of_le _ _ _ _ le_rfl,
    metaGradSurrogateLoss_def, hx0_eq, sub_zero] at hy_lt
  by_contra hnonneg
  have hge : 0 ≤ ⟪metaGradSlaveAction U 1 2 g i 1, g 0⟫_ℝ := not_lt.mp hnonneg
  linarith [show 0 ≤ (2 * (1 : ℝ) ^ 2)⁻¹ * ‖metaGradSlaveAction U 1 2 g i 1‖ ^ 2 +
    (η * ⟪metaGradSlaveAction U 1 2 g i 1, g 0⟫_ℝ +
      η ^ 2 * ⟪metaGradSlaveAction U 1 2 g i 1, g 0⟫_ℝ ^ 2) by positivity]

/-- Concrete non-degenerate `EuclideanSpace ℝ (Fin 2)` witness
(`d = 2, σ = 1, D = 2, G = 1, T = 2`): iterates stay feasible, move strictly away from `0` at
round `1`, and satisfy `metaGradSeq_regret_le`. -/
theorem metaGradSeq_finTwo_witness :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1 : ℝ)
    metaGradSeq U 1 2 g 0 ∈ U ∧ metaGradSeq U 1 2 g 1 ∈ U ∧ metaGradSeq U 1 2 g 1 ≠ 0 ∧
      ∑ t ∈ Finset.range 2, ⟪metaGradSeq U 1 2 g t - u, g t⟫_ℝ ≤
        3 * Real.sqrt ((∑ t ∈ Finset.range 2, ⟪metaGradSeq U 1 2 g t - u, g t⟫_ℝ ^ 2) *
          metaGradGamma 2 1 2 1 2) + 8 * 2 * metaGradGamma 2 1 2 1 2 := by
  intro U g u
  have hU_closed : IsClosed U := Metric.isClosed_closedBall
  have hU_ne : U.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hU_conv : Convex ℝ U := convex_closedBall 0 1
  have hσ_bdd : ∀ v ∈ U, ‖v‖ ≤ 1 := fun v hv ↦ by simpa [U] using hv
  have hg_norm : ‖g 0‖ = 1 := by simp [g, EuclideanSpace.single]
  have hgG : ∀ t < 2, ‖g t‖ ≤ 1 := fun _ _ ↦ by simp [g, hg_norm]
  have hgD : ∀ t < 2, ∀ v ∈ U, ∀ w ∈ U, |⟪v - w, g t⟫_ℝ| ≤ 2 := fun _ _ v hv w hw ↦
    (abs_real_inner_le_norm _ _).trans <| by
      simpa [g, hg_norm] using (norm_sub_le v w).trans (by linarith [hσ_bdd v hv, hσ_bdd w hw])
  have hx1_ne : metaGradSeq U 1 2 g 1 ≠ 0 := by
    have hslave_le : ∀ i ∈ metaGradActiveGrid 1,
        ⟪metaGradSlaveAction U 1 2 g i 1, g 0⟫_ℝ ≤ 0 := fun i hi ↦ by
      have hsi := mem_metaGradActiveGrid_iff.mp hi
      by_cases hsi1 : metaGradBirthTime i = 1
      · rw [witness_slaveAction_eq_zero i hsi1.ge, inner_zero_left]
      · exact (witness_slave_inner_neg i (by omega)).le
    have hsum_neg : ∑ i ∈ metaGradActiveGrid 1,
        ⟪(metaGradEta 2 i * metaGradWeight U 1 2 g i 1) • metaGradSlaveAction U 1 2 g i 1,
          g 0⟫_ℝ < 0 :=
      Finset.sum_neg' (fun i hi ↦ by
        rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (metaGradEta_nonneg (by norm_num) i) (metaGradWeight_nonneg U 1 2 g i 1))
          (hslave_le i hi)) ⟨0, zero_mem_metaGradActiveGrid 1, by
        rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg
          (mul_pos (metaGradEta_pos (by norm_num) 0) (metaGradWeight_pos U 1 2 g 0 1))
          (witness_slave_inner_neg 0 metaGradBirthTime_zero)⟩
    have hinner_neg : ⟪metaGradSeq U 1 2 g 1, g 0⟫_ℝ < 0 := by
      rw [metaGradSeq_eq_of_pos U 1 (by norm_num) g 1, real_inner_smul_left, sum_inner]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (sum_eta_mul_weight_pos U 1 2 (by norm_num) g 1))
        hsum_neg
    intro hzero; rw [hzero, inner_zero_left] at hinner_neg; exact lt_irrefl 0 hinner_neg
  exact ⟨metaGradSeq_mem hU_closed hU_ne hU_conv hσ_bdd 2 g 0,
    metaGradSeq_mem hU_closed hU_ne hU_conv hσ_bdd 2 g 1, hx1_ne,
    metaGradSeq_regret_le (by norm_num) hU_closed hU_ne hU_conv zero_lt_one (by norm_num)
      hσ_bdd hgG hgD (by simp [U, u, EuclideanSpace.single])⟩

end Witness

end Optimization
