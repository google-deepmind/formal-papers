/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.LinearProgramming.EntropicConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropic Linear Programming Duality, Smoothness, and Strict-Feasibility Attainment

This module develops Fang's (1992) unconstrained dual theory for entropically regularized
standard-form linear programs
$$\min_{z \ge 0,\; M z = b} \langle c, z \rangle + \eta^{-1} H(z),$$
building directly on `LinearProgramming.lpNegEntropy` and `LinearProgramming.lpEntropicObj`:

1. **Feasibility, Lagrangian, Gibbs recovery, and weak duality**: `entropicLpFeasible`,
   `entropicLpStrictFeasible`, `entropicLpLagrangian`, `entropicLpGibbs`, and `entropicLpDual`,
   together with the exact relative-entropy duality-gap identity
   `entropicLpLagrangian_sub_entropicLpDual_eq`, weak duality `entropicLpDual_le_lpEntropicObj`,
   and zero-gap optimality characterization `entropicLpDual_eq_lpEntropicObj_iff`.
2. **Concavity, exact gradient, and negative-(semi)definite Hessian**: global concavity
   (`concaveOn_entropicLpDual`), exact Fréchet derivatives (`hasFDerivAt_entropicLpDual`,
   `hasFDerivAt_entropicLpDualGrad`) with `entropicLpDualGrad` and `entropicLpDualHessian`,
   directional derivatives, first-order optimality (`isMaxOn_entropicLpDual_iff_grad_eq_zero`,
   `isMaxOn_entropicLpDual_sumElim_right_iff`), unconditional negative semidefiniteness of the
   Hessian (`posSemidef_neg_entropicLpDualHessian`), and strict negative definiteness
   (`posDef_neg_entropicLpDualHessian`) and invertibility (`isUnit_entropicLpDualHessian`) whenever
   `Mᵀ` is injective.
3. **Unconditional strong duality and strict-feasibility attainment**: Fenchel–Rockafellar strong
   duality `sInf_lpEntropicObj_eq_sSup_entropicLpDual` for every nonempty feasible polytope
   (without Slater conditions), dual attainment equivalence `exists_isMaxOn_entropicLpDual_iff`,
   and joint primal–dual Gibbs attainment (`exists_isMaxOn_entropicLpDual_and_gibbs_isMinOn`)
   under strict feasibility.
4. **Non-vacuity and sharpness witnesses**: exact closed-form Boltzmann primal–dual attainment on
   the $\mathbb{R}^2$ simplex (`entropicLp_simplexTwo_duality_witness`) and a degenerate
   equality-constrained simplex (`entropicLp_boundary_nonattainment_counterexample`) where strong
   duality holds while dual attainment fails because strict feasibility fails.

## Main declarations

- `LinearProgramming.entropicLpFeasible`, `LinearProgramming.entropicLpStrictFeasible`,
  `LinearProgramming.entropicLpLagrangian`, `LinearProgramming.entropicLpGibbs`,
  `LinearProgramming.entropicLpDual`, `LinearProgramming.entropicLpDualGrad`,
  `LinearProgramming.entropicLpDualHessian`, `LinearProgramming.entropicLpDualHessian_eq`.
- `LinearProgramming.convex_entropicLpFeasible`, `LinearProgramming.isClosed_entropicLpFeasible`,
  `LinearProgramming.entropicLpLagrangian_sub_entropicLpDual_eq`,
  `LinearProgramming.entropicLpDual_le_lpEntropicObj`,
  `LinearProgramming.isMinOn_entropicLpLagrangian_gibbs`,
  `LinearProgramming.entropicLpDual_eq_lpEntropicObj_iff`.
- `LinearProgramming.concaveOn_entropicLpDual`, `LinearProgramming.hasFDerivAt_entropicLpDual`,
  `LinearProgramming.hasFDerivAt_entropicLpDualGrad`,
  `LinearProgramming.hasDerivAt_entropicLpDual_line`,
  `LinearProgramming.hasDerivAt_entropicLpDualGrad_dotProduct_line`,
  `LinearProgramming.isMaxOn_entropicLpDual_iff_grad_eq_zero`,
  `LinearProgramming.isMaxOn_entropicLpDual_sumElim_right_iff`,
  `LinearProgramming.posSemidef_neg_entropicLpDualHessian`,
  `LinearProgramming.posDef_neg_entropicLpDualHessian`,
  `LinearProgramming.isUnit_entropicLpDualHessian`.
- `LinearProgramming.bddBelow_lpEntropicObj_image`,
  `LinearProgramming.bddAbove_range_entropicLpDual`,
  `LinearProgramming.sInf_lpEntropicObj_eq_sSup_entropicLpDual`,
  `LinearProgramming.exists_isMaxOn_entropicLpDual_iff`,
  `LinearProgramming.exists_isMaxOn_entropicLpDual_and_gibbs_isMinOn`.
- `LinearProgramming.entropicLp_simplexTwo_duality_witness`,
  `LinearProgramming.entropicLp_boundary_nonattainment_counterexample`.

## References

* Xun Tang, Michael Shavlovsky, Holakou Rahmanian, Tesi Xiao, Lexing Ying, *An efficient
  algorithm for entropic optimal transport under martingale-type constraints*, arXiv:2508.17641
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace LinearProgramming

/-! ### 1. Feasibility, Lagrangian, Gibbs Map, and Dual Functional -/

section FeasibilityDefs

variable {m n : Type*} [Fintype n]

/-- The standard-form nonnegative feasible polytope `{z : n → ℝ | (∀ j, 0 ≤ z j) ∧ M *ᵥ z = b}`. -/
def entropicLpFeasible (M : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {z | (∀ j, 0 ≤ z j) ∧ M *ᵥ z = b}

theorem entropicLpFeasible_def (M : Matrix m n ℝ) (b : m → ℝ) :
    entropicLpFeasible M b = {z : n → ℝ | (∀ j, 0 ≤ z j) ∧ M *ᵥ z = b} :=
  rfl

@[simp, grind =]
theorem mem_entropicLpFeasible_iff {M : Matrix m n ℝ} {b : m → ℝ} {z : n → ℝ} :
    z ∈ entropicLpFeasible M b ↔ (∀ j, 0 ≤ z j) ∧ M *ᵥ z = b :=
  Iff.rfl

/-- The strictly positive feasible locus `{z : n → ℝ | (∀ j, 0 < z j) ∧ M *ᵥ z = b}`. -/
def entropicLpStrictFeasible (M : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {z | (∀ j, 0 < z j) ∧ M *ᵥ z = b}

theorem entropicLpStrictFeasible_def (M : Matrix m n ℝ) (b : m → ℝ) :
    entropicLpStrictFeasible M b = {z : n → ℝ | (∀ j, 0 < z j) ∧ M *ᵥ z = b} :=
  rfl

@[simp, grind =]
theorem mem_entropicLpStrictFeasible_iff {M : Matrix m n ℝ} {b : m → ℝ} {z : n → ℝ} :
    z ∈ entropicLpStrictFeasible M b ↔ (∀ j, 0 < z j) ∧ M *ᵥ z = b :=
  Iff.rfl

/-- Strict feasibility implies feasibility. -/
theorem entropicLpStrictFeasible_subset_entropicLpFeasible (M : Matrix m n ℝ) (b : m → ℝ) :
    entropicLpStrictFeasible M b ⊆ entropicLpFeasible M b := by
  intro z hz
  obtain ⟨hzpos, hzM⟩ := mem_entropicLpStrictFeasible_iff.mp hz
  exact mem_entropicLpFeasible_iff.mpr ⟨fun j ↦ (hzpos j).le, hzM⟩

/-- `entropicLpFeasible M b` is convex. -/
theorem convex_entropicLpFeasible (M : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (entropicLpFeasible M b) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨hx0, hxM⟩ := mem_entropicLpFeasible_iff.mp hx
  obtain ⟨hy0, hyM⟩ := mem_entropicLpFeasible_iff.mp hy
  refine mem_entropicLpFeasible_iff.mpr
    ⟨fun j ↦ add_nonneg (mul_nonneg hu (hx0 j)) (mul_nonneg hv (hy0 j)), ?_⟩
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hxM, hyM, ← add_smul, huv, one_smul]

/-- `entropicLpFeasible M b` is closed in `n → ℝ`. -/
theorem isClosed_entropicLpFeasible (M : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (entropicLpFeasible M b) := by
  have heq : entropicLpFeasible M b =
      (⋂ j : n, {z : n → ℝ | 0 ≤ z j}) ∩ {z : n → ℝ | M *ᵥ z = b} := by
    ext z
    simp [mem_entropicLpFeasible_iff]
  rw [heq]
  refine (isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)).inter ?_
  have hcont : Continuous fun z : n → ℝ ↦ M *ᵥ z := by
    change Continuous fun (z : n → ℝ) (i : m) ↦ ∑ j : n, M i j * z j
    refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact continuous_const.mul (continuous_apply j)
  exact isClosed_eq hcont continuous_const

end FeasibilityDefs

section GibbsDefs

variable {m n : Type*} [Fintype m]

/-- The Gibbs primal recovery map associated to dual multiplier `lam`:
`g_j(lam) = exp (η * ((Mᵀ *ᵥ lam - c) j) - 1)`. -/
noncomputable def entropicLpGibbs (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ)
    (lam : m → ℝ) : n → ℝ :=
  fun j ↦ Real.exp (η * ((Mᵀ *ᵥ lam - c) j) - 1)

theorem entropicLpGibbs_def (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ) (lam : m → ℝ) :
    entropicLpGibbs M c η lam = fun j ↦ Real.exp (η * ((Mᵀ *ᵥ lam - c) j) - 1) :=
  rfl

@[simp, grind =]
theorem entropicLpGibbs_apply (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ) (lam : m → ℝ) (j : n) :
    entropicLpGibbs M c η lam j = Real.exp (η * ((Mᵀ *ᵥ lam - c) j) - 1) :=
  rfl

/-- Every coordinate of `entropicLpGibbs` is strictly positive. -/
theorem entropicLpGibbs_pos (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ) (lam : m → ℝ) (j : n) :
    0 < entropicLpGibbs M c η lam j :=
  Real.exp_pos _

end GibbsDefs

section DualDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Lagrangian of the entropic LP, `L(z, lam) = lpEntropicObj c η z - lam ⬝ᵥ (M *ᵥ z - b)`. -/
noncomputable def entropicLpLagrangian (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (η : ℝ)
    (z : n → ℝ) (lam : m → ℝ) : ℝ :=
  lpEntropicObj c η z - lam ⬝ᵥ (M *ᵥ z - b)

theorem entropicLpLagrangian_def (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (η : ℝ)
    (z : n → ℝ) (lam : m → ℝ) :
    entropicLpLagrangian M b c η z lam = lpEntropicObj c η z - lam ⬝ᵥ (M *ᵥ z - b) :=
  rfl

/-- On feasible points `M *ᵥ z = b`, `entropicLpLagrangian` reduces to `lpEntropicObj`. -/
@[simp]
theorem entropicLpLagrangian_eq_lpEntropicObj_of_mulVec_eq {M : Matrix m n ℝ} {b : m → ℝ}
    (c : n → ℝ) (η : ℝ) {z : n → ℝ} (hz : M *ᵥ z = b) (lam : m → ℝ) :
    entropicLpLagrangian M b c η z lam = lpEntropicObj c η z := by
  simp [entropicLpLagrangian_def, hz]

/-- The unconstrained Fang (1992) dual objective
`D(lam) = b ⬝ᵥ lam - η⁻¹ * ∑ j, exp (η * ((Mᵀ *ᵥ lam - c) j) - 1)`. -/
noncomputable def entropicLpDual (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (η : ℝ)
    (lam : m → ℝ) : ℝ :=
  b ⬝ᵥ lam - η⁻¹ * ∑ j, entropicLpGibbs M c η lam j

theorem entropicLpDual_def (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (η : ℝ) (lam : m → ℝ) :
    entropicLpDual M b c η lam = b ⬝ᵥ lam - η⁻¹ * ∑ j, entropicLpGibbs M c η lam j :=
  rfl

/-- The dual gradient `∇ D(lam) = b - M *ᵥ entropicLpGibbs M c η lam`. -/
noncomputable def entropicLpDualGrad (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (η : ℝ)
    (lam : m → ℝ) : m → ℝ :=
  b - M *ᵥ entropicLpGibbs M c η lam

theorem entropicLpDualGrad_def (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (η : ℝ)
    (lam : m → ℝ) :
    entropicLpDualGrad M b c η lam = b - M *ᵥ entropicLpGibbs M c η lam :=
  rfl

@[simp, grind =]
theorem entropicLpDualGrad_apply (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (η : ℝ)
    (lam : m → ℝ) (i : m) :
    entropicLpDualGrad M b c η lam i = b i - (M *ᵥ entropicLpGibbs M c η lam) i :=
  rfl

/-- The dual Hessian matrix `∇² D(lam) = -η (M diag(g(lam)) Mᵀ)`. -/
noncomputable def entropicLpDualHessian (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ)
    (lam : m → ℝ) : Matrix m m ℝ :=
  Matrix.of fun i k ↦ -(η * ∑ j : n, M i j * entropicLpGibbs M c η lam j * M k j)

theorem entropicLpDualHessian_def (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ) (lam : m → ℝ) :
    entropicLpDualHessian M c η lam =
      Matrix.of fun i k ↦ -(η * ∑ j : n, M i j * entropicLpGibbs M c η lam j * M k j) :=
  rfl

@[simp, grind =]
theorem entropicLpDualHessian_apply (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ) (lam : m → ℝ)
    (i k : m) :
    entropicLpDualHessian M c η lam i k =
      -(η * ∑ j : n, M i j * entropicLpGibbs M c η lam j * M k j) :=
  rfl

theorem entropicLpDualHessian_eq [DecidableEq n] (M : Matrix m n ℝ) (c : n → ℝ) (η : ℝ)
    (lam : m → ℝ) :
    entropicLpDualHessian M c η lam =
      -(η • (M * Matrix.diagonal (entropicLpGibbs M c η lam) * Mᵀ)) := by
  ext i k
  simp only [entropicLpDualHessian_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end DualDefs

/-! ### 2. Weak Duality, Gibbs Recovery, Gradient, and Hessian Definiteness -/

section WeakDualityAndCalculus

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma scalar_kl_gap {u g : ℝ} (hu : 0 ≤ u) (hg : 0 < g) :
    0 ≤ u * Real.log u - u * Real.log g - u + g := by
  have h := Real.self_sub_one_le_mul_log (div_nonneg hu hg.le)
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [hg.le]
  · have hmul := mul_le_mul_of_nonneg_left h hg.le
    have hl : g * (u / g - 1) = u - g := by field_simp [hg.ne']
    have hr : g * (u / g * Real.log (u / g)) = u * (Real.log u - Real.log g) := by
      rw [Real.log_div hu_pos.ne' hg.ne']
      field_simp [hg.ne']
    linarith

private lemma scalar_kl_gap_eq_zero_iff {u g : ℝ} (hu : 0 ≤ u) (hg : 0 < g) :
    u * Real.log u - u * Real.log g - u + g = 0 ↔ u = g := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; ring⟩
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [zero_mul] at heq
    linarith [hg]
  · have hlt : g / u = 1 := by
      by_contra hne
      have hstr := Real.log_lt_sub_one_of_pos (div_pos hg hu_pos) hne
      have hm := mul_lt_mul_of_pos_left hstr hu_pos
      have hdiv : u * Real.log (g / u) = u * Real.log g - u * Real.log u := by
        rw [Real.log_div hg.ne' hu_pos.ne']
        ring
      have hr : u * (g / u - 1) = g - u := by field_simp [hu_pos.ne']
      rw [hdiv, hr] at hm
      linarith
    exact ((div_eq_one_iff_eq hu_pos.ne').mp hlt).symm

/-- **Exact Lagrangian–Dual Gap Identity**: for `0 < η`,
`L(z, lam) - D(lam) = η⁻¹ * ∑ j, (z j * log (z j) - z j * log (g j) - z j + g j)`,
where `g = entropicLpGibbs M c η lam`. -/
theorem entropicLpLagrangian_sub_entropicLpDual_eq {M : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {η : ℝ} (hη : 0 < η) (z : n → ℝ) (lam : m → ℝ) :
    entropicLpLagrangian M b c η z lam - entropicLpDual M b c η lam =
      η⁻¹ * ∑ j, (z j * Real.log (z j) - z j * Real.log (entropicLpGibbs M c η lam j) -
        z j + entropicLpGibbs M c η lam j) := by
  let g := entropicLpGibbs M c η lam
  have hlog : ∀ j, Real.log (g j) = η * ((Mᵀ *ᵥ lam - c) j) - 1 := fun j ↦ by
    simp [g, Real.log_exp]
  have hsum_adj : ∑ j, z j * (Mᵀ *ᵥ lam) j = lam ⬝ᵥ (M *ᵥ z) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin : ∑ j, z j * Real.log (g j) =
      η * (lam ⬝ᵥ (M *ᵥ z) - ∑ j, c j * z j) - ∑ j, z j := by
    have hexp : ∑ j, z j * Real.log (g j) =
        ∑ j, (η * (z j * (Mᵀ *ᵥ lam) j) - η * (c j * z j) - z j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hlog j]
      simp only [Pi.sub_apply]
      ring
    rw [hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_adj]
    ring
  rw [entropicLpLagrangian_def, entropicLpDual_def, lpEntropicObj_def, lpNegEntropy_def,
    dotProduct_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcancel : η⁻¹ * η = 1 := inv_mul_cancel₀ hη.ne'
  calc
    (∑ j, c j * z j + η⁻¹ * ∑ j, z j * Real.log (z j) - (lam ⬝ᵥ (M *ᵥ z) - lam ⬝ᵥ b)) -
        (b ⬝ᵥ lam - η⁻¹ * ∑ j, g j)
        = (η⁻¹ * ∑ j, z j * Real.log (z j)) -
            (η⁻¹ * (η * (lam ⬝ᵥ (M *ᵥ z) - ∑ j, c j * z j) - ∑ j, z j)) -
            η⁻¹ * ∑ j, z j + η⁻¹ * ∑ j, g j := by
          rw [mul_sub, ← mul_assoc, hcancel, one_mul, dotProduct_comm b lam]
          ring
    _ = η⁻¹ * (∑ j, z j * Real.log (z j) - ∑ j, z j * Real.log (g j) - ∑ j, z j + ∑ j, g j) := by
          rw [hlin]
          ring

/-- **Pointwise Lagrangian Lower Bound**: for `η > 0` and nonnegative `z`,
`entropicLpDual M b c η lam ≤ entropicLpLagrangian M b c η z lam`. -/
theorem entropicLpDual_le_entropicLpLagrangian {M : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {η : ℝ} (hη : 0 < η) {z : n → ℝ} (hz : ∀ j, 0 ≤ z j) (lam : m → ℝ) :
    entropicLpDual M b c η lam ≤ entropicLpLagrangian M b c η z lam := by
  have hgap := entropicLpLagrangian_sub_entropicLpDual_eq hη z lam (M := M) (b := b) (c := c)
  have hnonneg : 0 ≤ ∑ j, (z j * Real.log (z j) - z j * Real.log (entropicLpGibbs M c η lam j) -
      z j + entropicLpGibbs M c η lam j) :=
    Finset.sum_nonneg fun j _ ↦ scalar_kl_gap (hz j) (entropicLpGibbs_pos M c η lam j)
  linarith [mul_nonneg (inv_nonneg.mpr hη.le) hnonneg]

/-- `entropicLpGibbs M c η lam` globally minimizes `z ↦ entropicLpLagrangian M b c η z lam` over
`{z | ∀ j, 0 ≤ z j}` with value `entropicLpDual M b c η lam`. -/
theorem isMinOn_entropicLpLagrangian_gibbs {M : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {η : ℝ} (hη : 0 < η) (lam : m → ℝ) :
    entropicLpLagrangian M b c η (entropicLpGibbs M c η lam) lam =
        entropicLpDual M b c η lam ∧
      IsMinOn (fun z ↦ entropicLpLagrangian M b c η z lam) {z | ∀ j, 0 ≤ z j}
        (entropicLpGibbs M c η lam) := by
  have heq : entropicLpLagrangian M b c η (entropicLpGibbs M c η lam) lam =
      entropicLpDual M b c η lam := by
    have hgap := entropicLpLagrangian_sub_entropicLpDual_eq hη (entropicLpGibbs M c η lam) lam
      (M := M) (b := b) (c := c)
    have hzero : ∀ j, entropicLpGibbs M c η lam j * Real.log (entropicLpGibbs M c η lam j) -
        entropicLpGibbs M c η lam j * Real.log (entropicLpGibbs M c η lam j) -
        entropicLpGibbs M c η lam j + entropicLpGibbs M c η lam j = 0 := fun _ ↦ by ring
    simp only [hzero, Finset.sum_const_zero, mul_zero] at hgap
    linarith
  refine ⟨heq, fun z hz ↦ ?_⟩
  change entropicLpLagrangian M b c η (entropicLpGibbs M c η lam) lam ≤
    entropicLpLagrangian M b c η z lam
  rw [heq]
  exact entropicLpDual_le_entropicLpLagrangian hη hz lam

/-- **Weak Duality**: for every `z ∈ entropicLpFeasible M b` and every `lam : m → ℝ`,
`entropicLpDual M b c η lam ≤ lpEntropicObj c η z`. -/
theorem entropicLpDual_le_lpEntropicObj {M : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {η : ℝ} (hη : 0 < η) {z : n → ℝ} (hz : z ∈ entropicLpFeasible M b)
    (lam : m → ℝ) :
    entropicLpDual M b c η lam ≤ lpEntropicObj c η z := by
  obtain ⟨hz0, hzM⟩ := mem_entropicLpFeasible_iff.mp hz
  rw [← entropicLpLagrangian_eq_lpEntropicObj_of_mulVec_eq (M := M) (b := b) c η hzM lam]
  exact entropicLpDual_le_entropicLpLagrangian hη hz0 lam

/-- **Zero-Gap Optimality Characterization**: for feasible `z` and arbitrary `lam`,
`entropicLpDual M b c η lam = lpEntropicObj c η z` holds iff `z = entropicLpGibbs M c η lam`. -/
theorem entropicLpDual_eq_lpEntropicObj_iff {M : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {η : ℝ} (hη : 0 < η) {z : n → ℝ} (hz : z ∈ entropicLpFeasible M b)
    (lam : m → ℝ) :
    entropicLpDual M b c η lam = lpEntropicObj c η z ↔ z = entropicLpGibbs M c η lam := by
  obtain ⟨hz0, hzM⟩ := mem_entropicLpFeasible_iff.mp hz
  have hgap := entropicLpLagrangian_sub_entropicLpDual_eq hη z lam (M := M) (b := b) (c := c)
  rw [entropicLpLagrangian_eq_lpEntropicObj_of_mulVec_eq c η hzM] at hgap
  have hinv_pos : 0 < η⁻¹ := inv_pos.mpr hη
  constructor
  · intro heq
    have hsum0 : ∑ j, (z j * Real.log (z j) - z j * Real.log (entropicLpGibbs M c η lam j) -
        z j + entropicLpGibbs M c η lam j) = 0 := by
      have : η⁻¹ * ∑ j, (z j * Real.log (z j) - z j * Real.log (entropicLpGibbs M c η lam j) -
          z j + entropicLpGibbs M c η lam j) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hinv_pos.ne'
    have hterm0 : ∀ j ∈ Finset.univ,
        z j * Real.log (z j) - z j * Real.log (entropicLpGibbs M c η lam j) -
          z j + entropicLpGibbs M c η lam j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        scalar_kl_gap (hz0 j) (entropicLpGibbs_pos M c η lam j)).mp hsum0
    ext j
    exact (scalar_kl_gap_eq_zero_iff (hz0 j) (entropicLpGibbs_pos M c η lam j)).mp
      (hterm0 j (Finset.mem_univ j))
  · rintro rfl
    have hterm0 : ∀ j, entropicLpGibbs M c η lam j * Real.log (entropicLpGibbs M c η lam j) -
        entropicLpGibbs M c η lam j * Real.log (entropicLpGibbs M c η lam j) -
        entropicLpGibbs M c η lam j + entropicLpGibbs M c η lam j = 0 := fun _ ↦ by ring
    simp only [hterm0, Finset.sum_const_zero, mul_zero] at hgap
    linarith

/-- For `0 < η`, the dual functional `entropicLpDual M b c η` is concave on all of `m → ℝ`. -/
theorem concaveOn_entropicLpDual (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ConcaveOn ℝ Set.univ (entropicLpDual M b c η) := by
  refine ⟨convex_univ, fun x _ y _ a b₀ ha hb₀ hab ↦ ?_⟩
  have hlin : b ⬝ᵥ (a • x + b₀ • y) = a * (b ⬝ᵥ x) + b₀ * (b ⬝ᵥ y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hexp_le : ∑ j, entropicLpGibbs M c η (a • x + b₀ • y) j ≤
      a * ∑ j, entropicLpGibbs M c η x j + b₀ * ∑ j, entropicLpGibbs M c η y j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have haff : η * ((Mᵀ *ᵥ (a • x + b₀ • y) - c) j) - 1 =
        a * (η * ((Mᵀ *ᵥ x - c) j) - 1) + b₀ * (η * ((Mᵀ *ᵥ y - c) j) - 1) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc
        η * (a * (Mᵀ *ᵥ x) j + b₀ * (Mᵀ *ᵥ y) j - c j) - 1
            = a * (η * ((Mᵀ *ᵥ x) j - c j) - 1) + b₀ * (η * ((Mᵀ *ᵥ y) j - c j) - 1) +
                (a + b₀ - 1) * (η * c j + 1) := by ring
        _ = a * (η * ((Mᵀ *ᵥ x) j - c j) - 1) + b₀ * (η * ((Mᵀ *ᵥ y) j - c j) - 1) := by
              rw [hab, sub_self, zero_mul, add_zero]
    rw [entropicLpGibbs_apply, haff]
    simpa [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb₀ hab
  have hinv_le := mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hη.le)
  simp only [entropicLpDual_def, smul_eq_mul, hlin]
  linarith

/-- **Exact Fréchet Derivative of the Dual**: for `η ≠ 0`, `D` is everywhere differentiable on
`m → ℝ` with gradient `entropicLpDualGrad M b c η lam = b - M *ᵥ entropicLpGibbs M c η lam`. -/
theorem hasFDerivAt_entropicLpDual (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {η : ℝ} (hη : η ≠ 0) (lam : m → ℝ) :
    HasFDerivAt (entropicLpDual M b c η)
      (∑ i : m,
        entropicLpDualGrad M b c η lam i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i)
      lam := by
  let linB : (m → ℝ) →L[ℝ] ℝ :=
    ∑ i : m, b i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i
  have hlinB_eq : ∀ u : m → ℝ, linB u = b ⬝ᵥ u := fun u ↦ by
    simp [linB, dotProduct]
  have hlinB : HasFDerivAt (fun u ↦ b ⬝ᵥ u) linB lam := by
    simpa only [funext hlinB_eq] using linB.hasFDerivAt
  let rowCLM (j : n) : (m → ℝ) →L[ℝ] ℝ :=
    ∑ i : m, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i
  have hrowCLM_eq : ∀ j (u : m → ℝ), rowCLM j u = (Mᵀ *ᵥ u) j := fun j u ↦ by
    simp only [rowCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
  have hgibbs (j : n) : HasFDerivAt (fun u ↦ entropicLpGibbs M c η u j)
      ((η * entropicLpGibbs M c η lam j) • rowCLM j) lam := by
    have harg : HasFDerivAt (fun u ↦ η * ((Mᵀ *ᵥ u - c) j) - 1) (η • rowCLM j) lam := by
      have hsub : (fun u ↦ η * ((Mᵀ *ᵥ u - c) j) - 1) =
          fun u ↦ (η • rowCLM j) u - (η * c j + 1) := by
        ext u
        simp only [FunLike.coe_smul, Pi.smul_apply, hrowCLM_eq, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hsub]
      exact (η • rowCLM j).hasFDerivAt.sub_const (η * c j + 1)
    rw [show (fun u ↦ entropicLpGibbs M c η u j) =
      fun u ↦ Real.exp (η * ((Mᵀ *ᵥ u - c) j) - 1) from rfl]
    convert harg.exp using 1
    rw [smul_smul, mul_comm, entropicLpGibbs_apply]
  have hsum : HasFDerivAt (fun u ↦ ∑ j : n, entropicLpGibbs M c η u j)
      (∑ j : n, (η * entropicLpGibbs M c η lam j) • rowCLM j) lam :=
    HasFDerivAt.fun_sum fun j _ ↦ hgibbs j
  have hgrad_clm :
      linB - η⁻¹ • (∑ j : n, (η * entropicLpGibbs M c η lam j) • rowCLM j) =
        ∑ i : m,
          entropicLpDualGrad M b c η lam i •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i := by
    ext u
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, hlinB_eq,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      hrowCLM_eq, entropicLpDualGrad_apply]
    rw [Finset.mul_sum]
    have hmul : ∑ j : n, η⁻¹ * ((η * entropicLpGibbs M c η lam j) * (Mᵀ *ᵥ u) j) =
        ∑ j : n, entropicLpGibbs M c η lam j * (Mᵀ *ᵥ u) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hη]
    have hswap : ∑ j : n, entropicLpGibbs M c η lam j * (Mᵀ *ᵥ u) j =
        ∑ i : m, (M *ᵥ entropicLpGibbs M c η lam) i * u i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, hswap, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
  have hdiff := hlinB.sub (hsum.const_smul η⁻¹)
  rw [hgrad_clm] at hdiff
  exact hdiff

/-- **Directional First Derivative of the Dual**: for `η ≠ 0`, along `lam + t • d`, the
derivative at `0` is `entropicLpDualGrad M b c η lam ⬝ᵥ d`. -/
theorem hasDerivAt_entropicLpDual_line (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {η : ℝ} (hη : η ≠ 0) (lam d : m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ entropicLpDual M b c η (lam + t • d))
      (entropicLpDualGrad M b c η lam ⬝ᵥ d) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ lam + t • d) d 0 := by
    simpa [zero_add, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add lam
  have hf := hasFDerivAt_entropicLpDual M b c hη lam
  rw [show lam = lam + (0 : ℝ) • d by simp] at hf
  have hcomp := hf.comp_hasDerivAt 0 hline
  simpa [Function.comp_def, smul_eq_mul, dotProduct] using hcomp

private lemma mul_diagonal_transpose_mulVec [DecidableEq n] (M : Matrix m n ℝ)
    (g : n → ℝ) (u : m → ℝ) (i : m) :
    ((M * Matrix.diagonal g * Mᵀ) *ᵥ u) i = ∑ j : n, M i j * (g j * (Mᵀ *ᵥ u) j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Exact Fréchet Derivative of the Dual Gradient**: the derivative of `entropicLpDualGrad` at
`lam` is the continuous linear map induced by `entropicLpDualHessian M c η lam`. -/
theorem hasFDerivAt_entropicLpDualGrad (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (η : ℝ) (lam : m → ℝ) :
    HasFDerivAt (entropicLpDualGrad M b c η)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (entropicLpDualHessian M c η lam)))
      lam := by
  let rowCLM (j : n) : (m → ℝ) →L[ℝ] ℝ :=
    ∑ i : m, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i
  have hrowCLM_eq : ∀ j (u : m → ℝ), rowCLM j u = (Mᵀ *ᵥ u) j := fun j u ↦ by
    simp only [rowCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
  have hgibbs (j : n) : HasFDerivAt (fun u ↦ entropicLpGibbs M c η u j)
      ((η * entropicLpGibbs M c η lam j) • rowCLM j) lam := by
    have harg : HasFDerivAt (fun u ↦ η * ((Mᵀ *ᵥ u - c) j) - 1) (η • rowCLM j) lam := by
      have hsub : (fun u ↦ η * ((Mᵀ *ᵥ u - c) j) - 1) =
          fun u ↦ (η • rowCLM j) u - (η * c j + 1) := by
        ext u
        simp only [FunLike.coe_smul, Pi.smul_apply, hrowCLM_eq, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hsub]
      exact (η • rowCLM j).hasFDerivAt.sub_const (η * c j + 1)
    rw [show (fun u ↦ entropicLpGibbs M c η u j) =
      fun u ↦ Real.exp (η * ((Mᵀ *ᵥ u - c) j) - 1) from rfl]
    convert harg.exp using 1
    rw [smul_smul, mul_comm, entropicLpGibbs_apply]
  have hcoord (i : m) : HasFDerivAt (fun u ↦ entropicLpDualGrad M b c η u i)
      (-(∑ j : n, M i j • ((η * entropicLpGibbs M c η lam j) • rowCLM j))) lam := by
    have hmul : HasFDerivAt (fun u ↦ ∑ j : n, M i j * entropicLpGibbs M c η u j)
        (∑ j : n, M i j • ((η * entropicLpGibbs M c η lam j) • rowCLM j)) lam :=
      HasFDerivAt.fun_sum fun j _ ↦ (hgibbs j).const_smul (M i j)
    simpa [entropicLpDualGrad_apply, Matrix.mulVec, dotProduct] using hmul.const_sub (b i)
  have hpi := hasFDerivAt_pi.2 hcoord
  have hclm :
      (ContinuousLinearMap.pi fun i ↦
          -(∑ j : n, M i j • ((η * entropicLpGibbs M c η lam j) • rowCLM j))) =
        LinearMap.toContinuousLinearMap (Matrix.mulVecLin (entropicLpDualHessian M c η lam)) := by
    classical
    ext u i
    simp only [ContinuousLinearMap.pi_apply, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, hrowCLM_eq, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    rw [entropicLpDualHessian_eq, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, mul_diagonal_transpose_mulVec, Finset.mul_sum]
    simp only [neg_inj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hclm] at hpi
  exact hpi

/-- **Directional Second Derivative of the Dual**: along `lam + t • d`, the derivative of the
directional slope at `0` equals the quadratic form `v ⬝ᵥ (entropicLpDualHessian M c η lam *ᵥ d)`. -/
theorem hasDerivAt_entropicLpDualGrad_dotProduct_line (M : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (η : ℝ) (lam d v : m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ v ⬝ᵥ entropicLpDualGrad M b c η (lam + t • d))
      (v ⬝ᵥ (entropicLpDualHessian M c η lam *ᵥ d)) 0 := by
  let linV : (m → ℝ) →L[ℝ] ℝ :=
    ∑ i : m, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i
  have hlinV_eq : ∀ u : m → ℝ, linV u = v ⬝ᵥ u := fun u ↦ by
    simp [linV, dotProduct]
  have hline : HasDerivAt (fun t : ℝ ↦ lam + t • d) d 0 := by
    simpa [zero_add, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add lam
  have hf := hasFDerivAt_entropicLpDualGrad M b c η lam
  rw [show lam = lam + (0 : ℝ) • d by simp] at hf
  have hgrad := hf.comp_hasDerivAt 0 hline
  have hcomp := linV.hasFDerivAt.comp_hasDerivAt 0 hgrad
  simpa [Function.comp_def, hlinV_eq] using hcomp

/-- **First-Order Characterization of Dual Maximizers**: for `0 < η`, `lam` maximizes
`entropicLpDual M b c η` over `m → ℝ` if and only if `entropicLpDualGrad M b c η lam = 0`. -/
theorem isMaxOn_entropicLpDual_iff_grad_eq_zero {M : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {η : ℝ} (hη : 0 < η) (lam : m → ℝ) :
    IsMaxOn (entropicLpDual M b c η) Set.univ lam ↔ entropicLpDualGrad M b c η lam = 0 := by
  classical
  constructor
  · intro hmax
    ext i
    have hloc : IsLocalMax (fun t : ℝ ↦ entropicLpDual M b c η (lam + t • Pi.single i 1)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        change entropicLpDual M b c η (lam + t • Pi.single i 1) ≤
          entropicLpDual M b c η (lam + (0 : ℝ) • Pi.single i 1)
        simpa only [zero_smul, add_zero] using isMaxOn_iff.mp hmax _ (Set.mem_univ _)
    have hderiv := hloc.hasDerivAt_eq_zero
      (hasDerivAt_entropicLpDual_line M b c hη.ne' lam (Pi.single i 1))
    simpa [dotProduct_single] using hderiv
  · intro hgrad mu _
    let φ : ℝ → ℝ := fun t ↦ entropicLpDual M b c η ((1 - t) • lam + t • mu)
    have hconv := concaveOn_entropicLpDual M b c hη
    have hline_eq : (fun t : ℝ ↦ (1 - t) • lam + t • mu) = fun t ↦ lam + t • (mu - lam) := by
      ext t i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hderiv0 : HasDerivAt φ 0 0 := by
      have hd := hasDerivAt_entropicLpDual_line M b c hη.ne' lam (mu - lam)
      rw [hgrad, zero_dotProduct] at hd
      have hfun_eq : φ = fun t : ℝ ↦ entropicLpDual M b c η (lam + t • (mu - lam)) := by
        ext t
        simp only [φ, congrFun hline_eq t]
      rwa [← hfun_eq] at hd
    have hconcave : ConcaveOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b₀ ha hb₀ hab ↦ ?_⟩
      have hcomb : (1 - (a • t₁ + b₀ • t₂)) • lam + (a • t₁ + b₀ • t₂) • mu =
          a • ((1 - t₁) • lam + t₁ • mu) + b₀ • ((1 - t₂) • lam + t₂ • mu) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          (1 - (a * t₁ + b₀ * t₂)) * lam i + (a * t₁ + b₀ * t₂) * mu i
              = ((a + b₀) - (a * t₁ + b₀ * t₂)) * lam i + (a * t₁ + b₀ * t₂) * mu i := by
                  rw [hab]
          _ = a * ((1 - t₁) * lam i + t₁ * mu i) + b₀ * ((1 - t₂) * lam i + t₂ * mu i) := by
                  ring
      simp only [φ, hcomb]
      exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb₀ hab
    have hslope := hconcave.slope_le_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      zero_lt_one hderiv0
    rw [slope_def_field, sub_zero, div_one, sub_nonpos] at hslope
    simpa [φ] using hslope

/-- **Coordinate-Block Dual Maximization Criterion**: on a product multiplier space `m₁ ⊕ m₂`,
for fixed `u₁ : m₁ → ℝ`, `v₂ : m₂ → ℝ` globally maximizes `v ↦ D(Sum.elim u₁ v)` iff the
right-block gradient vanishes (`∀ j, grad (Sum.inr j) = 0`). -/
theorem isMaxOn_entropicLpDual_sumElim_right_iff {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {M : Matrix (m₁ ⊕ m₂) n ℝ} {b : m₁ ⊕ m₂ → ℝ} {c : n → ℝ} {η : ℝ} (hη : 0 < η)
    (u₁ : m₁ → ℝ) (v₂ : m₂ → ℝ) :
    IsMaxOn (fun v : m₂ → ℝ ↦ entropicLpDual M b c η (Sum.elim u₁ v)) Set.univ v₂ ↔
      ∀ j : m₂, entropicLpDualGrad M b c η (Sum.elim u₁ v₂) (Sum.inr j) = 0 := by
  classical
  have helim_comb (a b₀ : ℝ) (hab : a + b₀ = 1) (x y : m₂ → ℝ) :
      Sum.elim u₁ (a • x + b₀ • y) = a • Sum.elim u₁ x + b₀ • Sum.elim u₁ y := by
    ext k
    rcases k with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    · calc
        u₁ i = (a + b₀) * u₁ i := by rw [hab, one_mul]
        _ = a * u₁ i + b₀ * u₁ i := by ring
  have helim_add (v d : m₂ → ℝ) :
      Sum.elim u₁ (v + d) = Sum.elim u₁ v + Sum.elim (0 : m₁ → ℝ) d := by
    ext k
    rcases k with i | j <;> simp
  have helim_smul (t : ℝ) (d : m₂ → ℝ) :
      Sum.elim (0 : m₁ → ℝ) (t • d) = t • Sum.elim (0 : m₁ → ℝ) d := by
    ext k
    rcases k with i | j <;> simp
  constructor
  · intro hmax j
    have hloc : IsLocalMax
        (fun t : ℝ ↦
          entropicLpDual M b c η (Sum.elim u₁ v₂ + t • Sum.elim (0 : m₁ → ℝ) (Pi.single j 1)))
        0 :=
      Filter.Eventually.of_forall fun t ↦ by
        have hpt : Sum.elim u₁ v₂ + t • Sum.elim (0 : m₁ → ℝ) (Pi.single j 1) =
            Sum.elim u₁ (v₂ + t • Pi.single j 1) := by
          rw [← helim_smul, ← helim_add]
        change entropicLpDual M b c η
            (Sum.elim u₁ v₂ + t • Sum.elim (0 : m₁ → ℝ) (Pi.single j 1)) ≤
          entropicLpDual M b c η
            (Sum.elim u₁ v₂ + (0 : ℝ) • Sum.elim (0 : m₁ → ℝ) (Pi.single j 1))
        simpa only [zero_smul, add_zero, hpt] using isMaxOn_iff.mp hmax _ (Set.mem_univ _)
    have hderiv := hloc.hasDerivAt_eq_zero
      (hasDerivAt_entropicLpDual_line M b c hη.ne' (Sum.elim u₁ v₂)
        (Sum.elim (0 : m₁ → ℝ) (Pi.single j 1)))
    simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using hderiv
  · intro hgrad w _
    let φ : ℝ → ℝ := fun t ↦ entropicLpDual M b c η (Sum.elim u₁ ((1 - t) • v₂ + t • w))
    have hconv := concaveOn_entropicLpDual M b c hη
    have hline_eq : (fun t : ℝ ↦ Sum.elim u₁ ((1 - t) • v₂ + t • w)) =
        fun t ↦ Sum.elim u₁ v₂ + t • Sum.elim (0 : m₁ → ℝ) (w - v₂) := by
      ext t k
      rcases k with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
      ring
    have hdot0 : entropicLpDualGrad M b c η (Sum.elim u₁ v₂) ⬝ᵥ
        Sum.elim (0 : m₁ → ℝ) (w - v₂) = 0 := by
      rw [dotProduct, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hgrad j, zero_mul]
    have hderiv0 : HasDerivAt φ 0 0 := by
      have hd := hasDerivAt_entropicLpDual_line M b c hη.ne' (Sum.elim u₁ v₂)
        (Sum.elim (0 : m₁ → ℝ) (w - v₂))
      rw [hdot0] at hd
      have hfun_eq : φ = fun t : ℝ ↦
          entropicLpDual M b c η (Sum.elim u₁ v₂ + t • Sum.elim (0 : m₁ → ℝ) (w - v₂)) := by
        ext t
        simp only [φ, congrFun hline_eq t]
      rwa [← hfun_eq] at hd
    have hconcave : ConcaveOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b₀ ha hb₀ hab ↦ ?_⟩
      have hcomb : (1 - (a • t₁ + b₀ • t₂)) • v₂ + (a • t₁ + b₀ • t₂) • w =
          a • ((1 - t₁) • v₂ + t₁ • w) + b₀ • ((1 - t₂) • v₂ + t₂ • w) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          (1 - (a * t₁ + b₀ * t₂)) * v₂ j + (a * t₁ + b₀ * t₂) * w j
              = ((a + b₀) - (a * t₁ + b₀ * t₂)) * v₂ j + (a * t₁ + b₀ * t₂) * w j := by
                  rw [hab]
          _ = a * ((1 - t₁) * v₂ j + t₁ * w j) + b₀ * ((1 - t₂) * v₂ j + t₂ * w j) := by
                  ring
      simp only [φ, hcomb, helim_comb a b₀ hab]
      exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb₀ hab
    have hslope := hconcave.slope_le_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      zero_lt_one hderiv0
    rw [slope_def_field, sub_zero, div_one, sub_nonpos] at hslope
    simpa [φ] using hslope

/-- Unconditional negative semidefiniteness of the dual Hessian: for `0 ≤ η`,
`-entropicLpDualHessian M c η lam` is positive semidefinite. -/
theorem posSemidef_neg_entropicLpDualHessian (M : Matrix m n ℝ) (c : n → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (lam : m → ℝ) :
    (-entropicLpDualHessian M c η lam).PosSemidef := by
  classical
  have hdiag : (Matrix.diagonal (entropicLpGibbs M c η lam)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ (entropicLpGibbs_pos M c η lam j).le
  have hmul : (M * Matrix.diagonal (entropicLpGibbs M c η lam) * Mᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same M
  rw [entropicLpDualHessian_eq, neg_neg]
  exact hmul.smul hη

/-- **Strict Negative Definiteness of Dual Hessian**: when `0 < η` and `Mᵀ` is injective
(equivalently `Function.Injective M.vecMul`), `-entropicLpDualHessian M c η lam` is positive
definite at every `lam`. -/
theorem posDef_neg_entropicLpDualHessian {M : Matrix m n ℝ} (hMinj : Function.Injective M.vecMul)
    (c : n → ℝ) {η : ℝ} (hη : 0 < η) (lam : m → ℝ) :
    (-entropicLpDualHessian M c η lam).PosDef := by
  classical
  have hdiag : (Matrix.diagonal fun j ↦ η * entropicLpGibbs M c η lam j).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ mul_pos hη (entropicLpGibbs_pos M c η lam j)
  have heq : -entropicLpDualHessian M c η lam =
      M * Matrix.diagonal (fun j ↦ η * entropicLpGibbs M c η lam j) * Mᴴ := by
    rw [entropicLpDualHessian_eq, neg_neg]
    ext i i'
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, mul_assoc, mul_left_comm,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [heq]
  exact hdiag.mul_mul_conjTranspose_same hMinj

/-- Invertibility of the dual Hessian under injectivity of `Mᵀ` and `0 < η`. -/
theorem isUnit_entropicLpDualHessian [DecidableEq m] {M : Matrix m n ℝ}
    (hMinj : Function.Injective M.vecMul) (c : n → ℝ) {η : ℝ} (hη : 0 < η) (lam : m → ℝ) :
    IsUnit (entropicLpDualHessian M c η lam) := by
  rw [← neg_neg (entropicLpDualHessian M c η lam)]
  exact (posDef_neg_entropicLpDualHessian hMinj c hη lam).isUnit.neg

end WeakDualityAndCalculus

/-! ### 3. Unconditional Strong Duality & Strict-Feasibility Attainment -/

section BoundedBelow

variable {m n : Type*} [Fintype n]

/-- The primal objective image is always bounded below. -/
theorem bddBelow_lpEntropicObj_image (M : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {η : ℝ} (hη : 0 < η) :
    BddBelow (lpEntropicObj c η '' entropicLpFeasible M b) := by
  refine ⟨-(η⁻¹ * ∑ j : n, Real.exp (-η * c j - 1)), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz0, _⟩ := mem_entropicLpFeasible_iff.mp hz
  have hterm : ∀ j : n, -(η⁻¹ * Real.exp (-η * c j - 1)) ≤
      c j * z j + η⁻¹ * (z j * Real.log (z j)) := fun j ↦ by
    have hgap := scalar_kl_gap (hz0 j) (Real.exp_pos (-η * c j - 1))
    rw [Real.log_exp] at hgap
    have h1 := mul_nonneg (inv_nonneg.2 hη.le) hgap
    rw [mul_add, mul_sub, mul_sub] at h1
    have hcancel : η⁻¹ * (z j * (-η * c j - 1)) = -(c j * z j) - η⁻¹ * z j := by
      field_simp [hη.ne']
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simpa [lpEntropicObj_def, lpNegEntropy_def] using hsum

end BoundedBelow

section StrongDualityAndAttainment

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Whenever `entropicLpFeasible M b` is nonempty, the dual range is bounded above. -/
theorem bddAbove_range_entropicLpDual {M : Matrix m n ℝ} {b : m → ℝ}
    (hne : (entropicLpFeasible M b).Nonempty) (c : n → ℝ) {η : ℝ} (hη : 0 < η) :
    BddAbove (Set.range (entropicLpDual M b c η)) := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨lpEntropicObj c η z₀, ?_⟩
  rintro _ ⟨lam, rfl⟩
  exact entropicLpDual_le_lpEntropicObj hη hz₀ lam

private lemma dual_conj_nonneg_and_bound {η : ℝ} (hη : 0 < η) (c z : n → ℝ) {K₀ : ℝ}
    (hK : ∀ w : n → ℝ, (∑ j, z j * w j) - η⁻¹ * ∑ j, Real.exp (η * (w j - c j) - 1) ≤ K₀) :
    (∀ j, 0 ≤ z j) ∧ lpEntropicObj c η z ≤ K₀ := by
  classical
  let g0 : ℝ := η⁻¹ * ∑ j : n, Real.exp (η * (0 - c j) - 1)
  have hz_nn : ∀ j : n, 0 ≤ z j := fun j ↦ by
    by_contra hlt
    push Not at hlt
    let t : ℝ := (|K₀| + |g0| + 1) / (-z j)
    let w : n → ℝ := (-t) • Pi.single j 1
    have htp : 0 < t := div_pos (by positivity) (neg_pos.2 hlt)
    have hgw : η⁻¹ * ∑ k : n, Real.exp (η * (w k - c k) - 1) ≤ g0 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 hη.le)
      refine Real.exp_le_exp.mpr ?_
      have hwk : w k ≤ 0 := by
        by_cases hk : k = j <;> simp [w, hk, htp.le]
      linarith [mul_le_mul_of_nonneg_left hwk hη.le]
    have hsum : ∑ k : n, z k * w k = |K₀| + |g0| + 1 := by
      have hsing : ∑ k : n, z k * w k = z j * (-t) := by
        simp [w, Pi.single_apply]
      rw [hsing, show z j * (-t) = t * (-z j) by ring, div_mul_cancel₀ _ (neg_pos.2 hlt).ne']
    linarith [hK w, le_abs_self K₀, le_abs_self g0]
  refine ⟨hz_nn, ?_⟩
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      (∑ j, c j * z j) + η⁻¹ * (∑ j, z j * Real.log (z j + δ)) -
        η⁻¹ * ((Fintype.card n : ℝ) * δ) ≤ K₀ := by
    let w : n → ℝ := fun j ↦ c j + η⁻¹ * (Real.log (z j + δ) + 1)
    have hgw : η⁻¹ * ∑ j : n, Real.exp (η * (w j - c j) - 1) =
        η⁻¹ * ((∑ j, z j) + (Fintype.card n : ℝ) * δ) := by
      congr 1
      have hexp : ∀ j : n, Real.exp (η * (w j - c j) - 1) = z j + δ := fun j ↦ by
        rw [show η * (w j - c j) - 1 = Real.log (z j + δ) by
          dsimp [w]; field_simp [hη.ne']; ring]
        exact Real.exp_log (by linarith [hz_nn j])
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum : ∑ j, z j * w j = (∑ j, c j * z j) +
        η⁻¹ * (∑ j, z j * Real.log (z j + δ) + ∑ j, z j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [w]
      ring
    have hb := hK w
    rw [hsum, hgw] at hb
    linarith
  have htend_log :
      Tendsto (fun δ : ℝ ↦ ∑ j : n, z j * Real.log (z j + δ)) (𝓝[>] 0)
        (𝓝 (∑ j : n, z j * Real.log (z j))) := by
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hzj : z j = 0
    · simp only [hzj, zero_mul]
      exact tendsto_const_nhds
    · have hca : ContinuousAt (fun δ : ℝ ↦ z j * Real.log (z j + δ)) 0 :=
        continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log (by simpa))
      exact (by simpa using hca.tendsto.mono_left nhdsWithin_le_nhds)
  have htend_lin : Tendsto (fun δ : ℝ ↦ η⁻¹ * ((Fintype.card n : ℝ) * δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop :
      ContinuousAt (fun δ : ℝ ↦ η⁻¹ * ((Fintype.card n : ℝ) * δ)) 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have htend :
      Tendsto (fun δ : ℝ ↦ (∑ j : n, c j * z j) +
          η⁻¹ * (∑ j, z j * Real.log (z j + δ)) - η⁻¹ * ((Fintype.card n : ℝ) * δ))
        (𝓝[>] 0) (𝓝 (lpEntropicObj c η z)) := by
    simpa [lpEntropicObj_def, lpNegEntropy_def] using
      (tendsto_const_nhds.add (htend_log.const_mul η⁻¹)).sub htend_lin
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)

/-- **Unconditional Strong Duality** via Fenchel–Rockafellar duality: whenever
`entropicLpFeasible M b` is nonempty and `0 < η`,
`sInf (lpEntropicObj c η '' entropicLpFeasible M b) = sSup (Set.range (entropicLpDual M b c η))`. -/
theorem sInf_lpEntropicObj_eq_sSup_entropicLpDual {M : Matrix m n ℝ} {b : m → ℝ}
    (hne : (entropicLpFeasible M b).Nonempty) (c : n → ℝ) {η : ℝ} (hη : 0 < η) :
    sInf (lpEntropicObj c η '' entropicLpFeasible M b) =
      sSup (Set.range (entropicLpDual M b c η)) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  have hprimal_bdd := bddBelow_lpEntropicObj_image M b c hη
  have hdual_bdd := bddAbove_range_entropicLpDual ⟨z₀, hz₀⟩ c hη
  set dSup := sSup (Set.range (entropicLpDual M b c η))
  have hweak : dSup ≤ sInf (lpEntropicObj c η '' entropicLpFeasible M b) :=
    le_csInf ⟨_, ⟨z₀, hz₀, rfl⟩⟩ fun _ ⟨z, hz, hz_eq⟩ ↦ by
      rw [← hz_eq]
      exact csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨lam, hlam⟩ ↦ by
        rw [← hlam]
        exact entropicLpDual_le_lpEntropicObj hη hz lam
  let A : (m → ℝ) →L[ℝ] (n → ℝ) :=
    LinearMap.toContinuousLinearMap Mᵀ.mulVecLin
  have hA : ∀ lam j, A lam j = (Mᵀ *ᵥ lam) j := fun _ _ ↦ rfl
  let fR : (m → ℝ) → ℝ := fun lam ↦ -(b ⬝ᵥ lam)
  let f : (m → ℝ) → EReal := fun lam ↦ (fR lam : EReal)
  let gR : (n → ℝ) → ℝ := fun w ↦ η⁻¹ * ∑ j : n, Real.exp (η * (w j - c j) - 1)
  let g : (n → ℝ) → EReal := fun w ↦ (gR w : EReal)
  have hf_conv : Convex ℝ {p : (m → ℝ) × ℝ | f p.1 ≤ p.2} := by
    intro p hp q hq u v _ _ huv
    simp only [Set.mem_ofPred_eq, f, fR, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have hdot : b ⬝ᵥ (u • p.1 + v • q.1) = u * (b ⬝ᵥ p.1) + v * (b ⬝ᵥ q.1) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hdot]
    linarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ u),
      mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ v)]
  have hg_conv : Convex ℝ {q : (n → ℝ) × ℝ | g q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ u v hu hv huv
    simp only [Set.mem_ofPred_eq, g, gR, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq₁ hq₂ ⊢
    have hexp_le : ∑ j : n, Real.exp (η * ((u * q₁.1 j + v * q₂.1 j) - c j) - 1) ≤
        u * ∑ j : n, Real.exp (η * (q₁.1 j - c j) - 1) +
          v * ∑ j : n, Real.exp (η * (q₂.1 j - c j) - 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have haff : η * ((u * q₁.1 j + v * q₂.1 j) - c j) - 1 =
          u * (η * (q₁.1 j - c j) - 1) + v * (η * (q₂.1 j - c j) - 1) := by
        calc
          η * ((u * q₁.1 j + v * q₂.1 j) - c j) - 1
              = u * (η * (q₁.1 j - c j) - 1) + v * (η * (q₂.1 j - c j) - 1) +
                  (u + v - 1) * (η * c j + 1) := by ring
          _ = u * (η * (q₁.1 j - c j) - 1) + v * (η * (q₂.1 j - c j) - 1) := by
                rw [huv, sub_self, zero_mul, add_zero]
      rw [haff]
      simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
    have hmul := mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.2 hη.le)
    linarith [mul_le_mul_of_nonneg_left hq₁ hu, mul_le_mul_of_nonneg_left hq₂ hv]
  have hgR_cont : Continuous gR :=
    continuous_const.mul <| continuous_finsetSum Finset.univ fun j _ ↦
      Real.continuous_exp.comp
        ((continuous_const.mul ((continuous_apply j).sub continuous_const)).sub continuous_const)
  have hqual : ∃ x₀ : m → ℝ, f x₀ ≠ ⊤ ∧ g (A x₀) ≠ ⊤ ∧
      ∃ K : ℝ, ∀ᶠ w in 𝓝 (A x₀), g w ≤ K :=
    ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, gR (A 0) + 1,
      (hgR_cont.continuousAt.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  have hfg_eq (lam : m → ℝ) : f lam + g (A lam) = (-entropicLpDual M b c η lam : EReal) := by
    simp only [f, fR, g, gR, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff,
      entropicLpDual_def, entropicLpGibbs_apply]
    simp_rw [hA, Pi.sub_apply]
    ring
  have hiInf_eq : (⨅ lam : m → ℝ, (f lam + g (A lam))) = (-dSup : EReal) := by
    simp_rw [hfg_eq]
    have hge : (-dSup : EReal) ≤ ⨅ lam : m → ℝ, (-entropicLpDual M b c η lam : EReal) :=
      le_iInf fun lam ↦ EReal.coe_le_coe_iff.2 (neg_le_neg (le_csSup hdual_bdd ⟨lam, rfl⟩))
    apply le_antisymm _ hge
    set α := ⨅ lam : m → ℝ, (-entropicLpDual M b c η lam : EReal)
    have ht : α ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ 0)
    have hb : α ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
    rw [← EReal.coe_toReal ht hb, ← EReal.coe_neg, EReal.coe_le_coe_iff, le_neg]
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨lam, h⟩ ↦ ?_
    rw [← h, le_neg]
    exact EReal.coe_le_coe_iff.1 ((EReal.coe_toReal ht hb).symm ▸ iInf_le _ lam)
  obtain ⟨_, ⟨ψ, hψf, hψg, hgap⟩, _⟩ := TauCeti.fenchel_rockafellar_duality A hf_conv hg_conv
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual
    (by rw [hiInf_eq]; exact EReal.coe_ne_bot _)
  let fc := TauCeti.fenchelConjugate (topDualPairing ℝ (m → ℝ)).flip f (ψ.comp A)
  have hfc_coe : (fc.toReal : EReal) = fc :=
    EReal.coe_toReal hψf
      (TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ (m → ℝ)).flip (f := f) (x := 0)
        (EReal.coe_ne_top _) (ψ.comp A))
  let z : n → ℝ := fun j ↦ -ψ (Pi.single j 1)
  have hψ_eval (w : n → ℝ) : -(ψ w) = ∑ j, z j * w j := by
    have hsum : w = ∑ j : n, w j • Pi.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hsum, map_sum]
    simp only [map_smul, smul_eq_mul, z]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hfconj_zero : fc = 0 := by
    have hzero : ∀ lam : m → ℝ, (ψ.comp A) lam - fR lam = 0 := fun lam ↦ by
      by_contra hne0
      let L : ℝ := (ψ.comp A) lam - fR lam
      let t : ℝ := (fc.toReal + 1) / L
      have hle := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ (m → ℝ)).flip f (t • lam)
        (ψ.comp A)
      have hfR_smul : f (t • lam) = ((t * fR lam : ℝ) : EReal) := by
        simp only [f, fR, dotProduct_smul, smul_eq_mul]
        congr 1
        ring
      change _ ≤ fc at hle
      rw [hfR_smul, ← hfc_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        LinearMap.flip_apply, topDualPairing_apply, map_smul, smul_eq_mul] at hle
      rw [show t * (ψ.comp A) lam - t * fR lam = t * L by ring, div_mul_cancel₀ _ hne0] at hle
      linarith
    rw [show fc = TauCeti.fenchelConjugate (topDualPairing ℝ (m → ℝ)).flip f (ψ.comp A) from rfl,
      TauCeti.fenchelConjugate_apply, iSup_congr fun lam ↦ by
        simp only [LinearMap.flip_apply, topDualPairing_apply, f, ← EReal.coe_sub, hzero lam]; rfl]
    exact ciSup_const
  have hMz : M *ᵥ z = b := by
    ext i
    have h0 : (ψ.comp A) (Pi.single i 1) - fR (Pi.single i 1) = 0 := by
      by_contra hne0
      let L : ℝ := (ψ.comp A) (Pi.single i 1) - fR (Pi.single i 1)
      let t : ℝ := (fc.toReal + 1) / L
      have hle := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ (m → ℝ)).flip f
        (t • Pi.single i 1) (ψ.comp A)
      have hfR_smul : f (t • Pi.single i 1) = ((t * fR (Pi.single i 1) : ℝ) : EReal) := by
        simp only [f, fR, dotProduct_smul, smul_eq_mul]
        congr 1
        ring
      change _ ≤ fc at hle
      rw [hfR_smul, ← hfc_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        LinearMap.flip_apply, topDualPairing_apply, map_smul, smul_eq_mul] at hle
      rw [show t * (ψ.comp A) (Pi.single i 1) - t * fR (Pi.single i 1) = t * L by ring,
        div_mul_cancel₀ _ hne0] at hle
      linarith
    have hcomp : -(ψ (A (Pi.single i 1))) = ∑ j : n, M i j * z j := by
      rw [hψ_eval (A (Pi.single i 1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA, Matrix.mulVec_single]
      simp [mul_comm]
    have hf_val : fR (Pi.single i 1) = -(b i) := by
      simp [fR, dotProduct_single]
    rw [ContinuousLinearMap.comp_apply, hf_val, sub_neg_eq_add] at h0
    have hneg : -(ψ (A (Pi.single i 1))) = b i := by linarith
    rw [hcomp] at hneg
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hneg
  let K := TauCeti.fenchelConjugate (topDualPairing ℝ (n → ℝ)).flip g (-ψ)
  have hK_coe : (K.toReal : EReal) = K := EReal.coe_toReal hψg
    (TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ (n → ℝ)).flip (f := g) (x := 0)
      (EReal.coe_ne_top _) (-ψ))
  have hK_eq : K.toReal = dSup := by
    rw [hiInf_eq] at hgap
    change (-dSup : EReal) = -fc - K at hgap
    rw [hfconj_zero, neg_zero, zero_sub] at hgap
    have hgap2 : ((-dSup : ℝ) : EReal) = ((-K.toReal : ℝ) : EReal) := by
      simpa only [hK_coe, EReal.coe_neg] using hgap
    linarith [EReal.coe_eq_coe_iff.mp hgap2]
  have hK_bound (w : n → ℝ) : (∑ j, z j * w j) - gR w ≤ K.toReal := by
    have hle : (((-ψ) w : ℝ) : EReal) - g w ≤ K := by
      simpa [LinearMap.flip_apply, topDualPairing_apply] using
        TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ (n → ℝ)).flip g w (-ψ)
    rw [show (-ψ) w = -(ψ w) from rfl, hψ_eval w, ← hK_coe] at hle
    rwa [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  obtain ⟨hz_nn, hz_obj⟩ := dual_conj_nonneg_and_bound hη c z hK_bound
  have hz_mem : z ∈ entropicLpFeasible M b := mem_entropicLpFeasible_iff.mpr ⟨hz_nn, hMz⟩
  exact le_antisymm ((csInf_le hprimal_bdd ⟨z, hz_mem, rfl⟩).trans (hK_eq ▸ hz_obj)) hweak

private lemma exists_dual_max_of_strictFeasible {M : Matrix m n ℝ} {b : m → ℝ}
    {z₀ : n → ℝ} (hz₀ : z₀ ∈ entropicLpStrictFeasible M b) (c : n → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ lamStar : m → ℝ, IsMaxOn (entropicLpDual M b c η) Set.univ lamStar := by
  classical
  obtain ⟨hz₀pos, hz₀M⟩ := mem_entropicLpStrictFeasible_iff.mp hz₀
  let dualW : (n → ℝ) → ℝ := fun w ↦
    z₀ ⬝ᵥ w - η⁻¹ * ∑ j, Real.exp (η * (w j - c j) - 1)
  have hdualW_eq (lam : m → ℝ) : entropicLpDual M b c η lam = dualW (Mᵀ *ᵥ lam) := by
    have hdot : b ⬝ᵥ lam = z₀ ⬝ᵥ (Mᵀ *ᵥ lam) := by
      rw [← hz₀M]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp [entropicLpDual_def, entropicLpGibbs_apply, dualW, hdot]
  let W : Submodule ℝ (n → ℝ) := LinearMap.range Mᵀ.mulVecLin
  have hW_closed : IsClosed (W : Set (n → ℝ)) := W.isClosed_of_finiteDimensional
  have hphi_ub (j : n) (t : ℝ) :
      z₀ j * t - η⁻¹ * Real.exp (η * (t - c j) - 1) ≤
        c j * z₀ j + η⁻¹ * (z₀ j * Real.log (z₀ j)) := by
    have hgap := scalar_kl_gap (hz₀pos j).le (Real.exp_pos (η * (t - c j) - 1))
    rw [Real.log_exp] at hgap
    have h1 : 0 ≤ η⁻¹ * (z₀ j * Real.log (z₀ j) - z₀ j * (η * (t - c j) - 1) - z₀ j +
        Real.exp (η * (t - c j) - 1)) :=
      mul_nonneg (inv_nonneg.2 hη.le) hgap
    rw [mul_add, mul_sub, mul_sub] at h1
    have hcancel1 : η⁻¹ * (z₀ j * (η * (t - c j) - 1)) = z₀ j * (t - c j) - η⁻¹ * z₀ j := by
      field_simp [hη.ne']
    linarith
  let K : Set (n → ℝ) := (W : Set (n → ℝ)) ∩ {w : n → ℝ | dualW 0 ≤ dualW w}
  have hdualW_cont : Continuous dualW := by
    refine Continuous.sub ?_ ?_
    · exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    · refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
      exact Real.continuous_exp.comp
        ((continuous_const.mul ((continuous_apply j).sub continuous_const)).sub continuous_const)
  have hK_closed : IsClosed K := hW_closed.inter (isClosed_le continuous_const hdualW_cont)
  have hcoord_bdd (j : n) : ∃ R : ℝ, ∀ w ∈ K, ‖w j‖ ≤ R := by
    let Uj : ℝ := ∑ k ∈ Finset.univ.erase j, (c k * z₀ k + η⁻¹ * (z₀ k * Real.log (z₀ k)))
    let C₀ : ℝ := Uj - dualW 0
    have hlow (w : n → ℝ) (hw : w ∈ K) :
        -C₀ ≤ z₀ j * w j - η⁻¹ * Real.exp (η * (w j - c j) - 1) := by
      have hwK : dualW 0 ≤ dualW w := hw.2
      have heq : dualW w = (z₀ j * w j - η⁻¹ * Real.exp (η * (w j - c j) - 1)) +
          ∑ k ∈ Finset.univ.erase j, (z₀ k * w k - η⁻¹ * Real.exp (η * (w k - c k) - 1)) := by
        simp only [dualW, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hrest : ∑ k ∈ Finset.univ.erase j, (z₀ k * w k - η⁻¹ * Real.exp (η * (w k - c k) - 1)) ≤
          Uj :=
        Finset.sum_le_sum fun k _ ↦ hphi_ub k (w k)
      dsimp only [C₀]
      linarith
    have hleft_lim : ∃ L : ℝ, ∀ t : ℝ,
        -C₀ ≤ z₀ j * t - η⁻¹ * Real.exp (η * (t - c j) - 1) → -L ≤ t := by
      refine ⟨|C₀| / z₀ j, fun t ht ↦ ?_⟩
      have hexp : 0 < η⁻¹ * Real.exp (η * (t - c j) - 1) := by positivity
      have hzt : -|C₀| ≤ z₀ j * t := by linarith [neg_le_neg (le_abs_self C₀)]
      have hdiv := div_le_div_of_nonneg_right hzt (hz₀pos j).le
      rw [mul_div_cancel_left₀ _ (hz₀pos j).ne'] at hdiv
      linarith [show -|C₀| / z₀ j = -(|C₀| / z₀ j) by ring]
    have hright_lim : ∃ R₁ : ℝ, ∀ t : ℝ,
        -C₀ ≤ z₀ j * t - η⁻¹ * Real.exp (η * (t - c j) - 1) → t ≤ R₁ := by
      let A : ℝ := z₀ j * |c j| + z₀ j / η
      let B : ℝ := z₀ j / η
      let D : ℝ := A + |C₀| + 1
      let S : ℝ := max 1 (2 * η * (B + D))
      refine ⟨|c j| + (S + 1) / η, fun t ht ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      let s : ℝ := η * (t - c j) - 1
      have ht_eq : t = c j + (s + 1) / η := by
        dsimp [s]
        field_simp [hη.ne']
        ring
      have hs_gt : S < s := by
        have h1 : |c j| + (S + 1) / η < t := hgt
        have h2 : (S + 1) / η < t - c j := by linarith [le_abs_self (c j), neg_abs_le (c j)]
        have h3 := mul_lt_mul_of_pos_left h2 hη
        rw [mul_div_cancel₀ _ hη.ne'] at h3
        dsimp [s]
        linarith
      have hs_nonneg : 0 ≤ s := by linarith [le_max_left (1 : ℝ) (2 * η * (B + D))]
      have hquad : s ^ 2 / 2 ≤ Real.exp s := by
        have hsum := Real.sum_le_exp_of_nonneg hs_nonneg 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith
      have hzt_ub : z₀ j * t ≤ B * s + A := by
        rw [ht_eq, mul_add]
        have hc_le : z₀ j * c j ≤ z₀ j * |c j| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hz₀pos j).le
        have hdiv : z₀ j * ((s + 1) / η) = B * s + z₀ j / η := by
          dsimp [B]
          ring
        linarith
      have hs1 : 1 ≤ s := (le_max_left (1 : ℝ) (2 * η * (B + D))).trans hs_gt.le
      have hs2 : 2 * η * (B + D) < s := (le_max_right (1 : ℝ) (2 * η * (B + D))).trans_lt hs_gt
      have hexp_lb : B * s + D < η⁻¹ * Real.exp s := by
        have hhalf : B + D < η⁻¹ / 2 * s := by
          have := mul_lt_mul_of_pos_left hs2 (by positivity : 0 < η⁻¹ / 2)
          have hlhs : η⁻¹ / 2 * (2 * η * (B + D)) = B + D := by field_simp [hη.ne']
          linarith
        have hsq : s * (B + D) < s * (η⁻¹ / 2 * s) :=
          mul_lt_mul_of_pos_left hhalf (by linarith)
        have hz₀j : 0 < z₀ j := hz₀pos j
        have hA0 : 0 ≤ A := by dsimp [A]; positivity
        have hDpos : 0 ≤ D := by
          dsimp [D]
          linarith [abs_nonneg C₀]
        have hsD : D ≤ s * D := by nlinarith
        have hpow : s * (η⁻¹ / 2 * s) ≤ η⁻¹ * Real.exp s := by
          have : s * (η⁻¹ / 2 * s) = η⁻¹ * (s ^ 2 / 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hquad (inv_nonneg.2 hη.le)
        linarith
      have hC₀ : -|C₀| ≤ -C₀ := neg_le_neg (le_abs_self _)
      dsimp [D, s] at hexp_lb
      linarith
    obtain ⟨L, hL⟩ := hleft_lim
    obtain ⟨R₁, hR₁⟩ := hright_lim
    refine ⟨max L R₁, fun w hw ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    have hw_bd := hlow w hw
    exact ⟨by linarith [hL (w j) hw_bd, le_max_left L R₁],
      by linarith [hR₁ (w j) hw_bd, le_max_right L R₁]⟩
  choose R hR using hcoord_bdd
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : n → ℝ)]
    have hRmax : ∃ M : ℝ, 0 ≤ M ∧ ∀ j : n, R j ≤ M :=
      ⟨∑ j : n, |R j|, Finset.sum_nonneg fun j _ ↦ abs_nonneg _, fun j ↦
        (le_abs_self _).trans
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (R k)) (Finset.mem_univ j))⟩
    obtain ⟨M, hM0, hRM⟩ := hRmax
    refine ⟨M, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM0]
    exact fun j ↦ (hR j w hw).trans (hRM j)
  have hK_comp : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
  have hK_ne : K.Nonempty := ⟨0, ⟨Submodule.zero_mem W, show dualW 0 ≤ dualW 0 from le_rfl⟩⟩
  obtain ⟨wStar, hwStar_mem, hwStar_max⟩ := hK_comp.exists_isMaxOn hK_ne hdualW_cont.continuousOn
  obtain ⟨lamStar, hlamStar_eq⟩ := hwStar_mem.1
  refine ⟨lamStar, fun lam _ ↦ ?_⟩
  change entropicLpDual M b c η lam ≤ entropicLpDual M b c η lamStar
  rw [hdualW_eq lam, hdualW_eq lamStar, show Mᵀ *ᵥ lamStar = Mᵀ.mulVecLin lamStar from rfl,
    hlamStar_eq]
  by_cases hge : dualW 0 ≤ dualW (Mᵀ *ᵥ lam)
  · exact hwStar_max ⟨LinearMap.mem_range.mpr ⟨lam, rfl⟩, hge⟩
  · push Not at hge
    have h0max : dualW 0 ≤ dualW wStar :=
      hwStar_max ⟨Submodule.zero_mem W, show dualW 0 ≤ dualW 0 from le_rfl⟩
    linarith

/-- **Strict-Feasibility Dual Attainment Equivalence**: for `0 < η`, `entropicLpDual M b c η`
attains a global maximum if and only if `entropicLpStrictFeasible M b` is nonempty. -/
theorem exists_isMaxOn_entropicLpDual_iff {M : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {η : ℝ} (hη : 0 < η) :
    (∃ lamStar : m → ℝ, IsMaxOn (entropicLpDual M b c η) Set.univ lamStar) ↔
      (entropicLpStrictFeasible M b).Nonempty := by
  refine ⟨?_, fun ⟨z₀, hz₀⟩ ↦ exists_dual_max_of_strictFeasible hz₀ c hη⟩
  rintro ⟨lamStar, hmax⟩
  have hgrad := (isMaxOn_entropicLpDual_iff_grad_eq_zero hη lamStar).mp hmax
  refine ⟨entropicLpGibbs M c η lamStar, mem_entropicLpStrictFeasible_iff.mpr ?_⟩
  refine ⟨fun j ↦ entropicLpGibbs_pos M c η lamStar j, ?_⟩
  have h0 : b - M *ᵥ entropicLpGibbs M c η lamStar = 0 := by
    simpa [entropicLpDualGrad_def] using hgrad
  exact (sub_eq_zero.mp h0).symm

/-- **Joint Primal–Dual Gibbs Attainment**: whenever `entropicLpStrictFeasible M b` is nonempty
and `0 < η`, there exists a dual maximizer `lamStar`, and `zStar = entropicLpGibbs M c η lamStar`
is the unique primal minimizer on `entropicLpFeasible M b` with zero duality gap. -/
theorem exists_isMaxOn_entropicLpDual_and_gibbs_isMinOn {M : Matrix m n ℝ} {b : m → ℝ}
    (hsf : (entropicLpStrictFeasible M b).Nonempty) (c : n → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ lamStar : m → ℝ, IsMaxOn (entropicLpDual M b c η) Set.univ lamStar ∧
      let zStar := entropicLpGibbs M c η lamStar
      zStar ∈ entropicLpStrictFeasible M b ∧
      IsMinOn (lpEntropicObj c η) (entropicLpFeasible M b) zStar ∧
      (∀ z ∈ entropicLpFeasible M b,
        IsMinOn (lpEntropicObj c η) (entropicLpFeasible M b) z → z = zStar) ∧
      entropicLpDual M b c η lamStar = lpEntropicObj c η zStar := by
  obtain ⟨lamStar, hmax⟩ :=
    (exists_isMaxOn_entropicLpDual_iff (M := M) (b := b) (c := c) hη).mpr hsf
  have hgrad := (isMaxOn_entropicLpDual_iff_grad_eq_zero hη lamStar).mp hmax
  have hMz : M *ᵥ entropicLpGibbs M c η lamStar = b := by
    have h0 : b - M *ᵥ entropicLpGibbs M c η lamStar = 0 := by
      simpa [entropicLpDualGrad_def] using hgrad
    exact (sub_eq_zero.mp h0).symm
  have hz_strict : entropicLpGibbs M c η lamStar ∈ entropicLpStrictFeasible M b :=
    mem_entropicLpStrictFeasible_iff.mpr ⟨fun j ↦ entropicLpGibbs_pos M c η lamStar j, hMz⟩
  have hz_feas : entropicLpGibbs M c η lamStar ∈ entropicLpFeasible M b :=
    entropicLpStrictFeasible_subset_entropicLpFeasible M b hz_strict
  have hgap : entropicLpDual M b c η lamStar =
      lpEntropicObj c η (entropicLpGibbs M c η lamStar) :=
    (entropicLpDual_eq_lpEntropicObj_iff hη hz_feas lamStar).mpr rfl
  have hz_min : IsMinOn (lpEntropicObj c η) (entropicLpFeasible M b)
      (entropicLpGibbs M c η lamStar) := fun z hz ↦ by
    rw [← hgap]
    exact entropicLpDual_le_lpEntropicObj hη hz lamStar
  have hstrict_conv : StrictConvexOn ℝ (entropicLpFeasible M b) (lpEntropicObj c η) :=
    (strictConvexOn_lpEntropicObj c hη).subset (fun _ hz ↦ (mem_entropicLpFeasible_iff.mp hz).1)
      (convex_entropicLpFeasible M b)
  refine ⟨lamStar, hmax, hz_strict, hz_min, ?_, hgap⟩
  exact fun z hz hzmin ↦ hstrict_conv.eq_of_isMinOn hzmin hz_min hz hz_feas

end StrongDualityAndAttainment

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Simplex Boltzmann Primal–Dual Attainment Witness**: on the standard $1$-simplex
`z 0 + z 1 = 1` with `c = ![0, 1]` and `η > 0`, the explicit multiplier
`lamStar = ![η⁻¹ - η⁻¹ * log (1 + exp (-η))]` globally maximizes the dual objective, recovers the
closed-form Boltzmann distribution, achieves zero duality gap, and has strictly positive definite
`-Hessian`. -/
theorem entropicLp_simplexTwo_duality_witness {η : ℝ} (hη : 0 < η) :
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := ![1]
    let c : Fin 2 → ℝ := ![0, 1]
    let lamStar : Fin 1 → ℝ := ![η⁻¹ - η⁻¹ * Real.log (1 + Real.exp (-η))]
    IsMaxOn (entropicLpDual M b c η) Set.univ lamStar ∧
      entropicLpGibbs M c η lamStar =
        ![(1 + Real.exp (-η))⁻¹, Real.exp (-η) / (1 + Real.exp (-η))] ∧
      entropicLpDual M b c η lamStar =
        lpEntropicObj c η (entropicLpGibbs M c η lamStar) ∧
      (-entropicLpDualHessian M c η lamStar).PosDef := by
  intro M b c lamStar
  have hden : 0 < 1 + Real.exp (-η) := by positivity
  have hgibbs_eq : entropicLpGibbs M c η lamStar =
      ![(1 + Real.exp (-η))⁻¹, Real.exp (-η) / (1 + Real.exp (-η))] := by
    ext j
    fin_cases j
    · have hlog0 : (Mᵀ *ᵥ lamStar - c) 0 = η⁻¹ - η⁻¹ * Real.log (1 + Real.exp (-η)) := by
        simp [M, lamStar, c]
      change entropicLpGibbs M c η lamStar 0 = (1 + Real.exp (-η))⁻¹
      simp only [entropicLpGibbs_apply, hlog0]
      have hpow : η * (η⁻¹ - η⁻¹ * Real.log (1 + Real.exp (-η))) - 1 =
          -Real.log (1 + Real.exp (-η)) := by
        field_simp [hη.ne']
        ring
      rw [hpow, Real.exp_neg, Real.exp_log hden]
    · have hlog1 : (Mᵀ *ᵥ lamStar - c) 1 = η⁻¹ - η⁻¹ * Real.log (1 + Real.exp (-η)) - 1 := by
        simp [M, lamStar, c]
      change entropicLpGibbs M c η lamStar 1 = Real.exp (-η) / (1 + Real.exp (-η))
      simp only [entropicLpGibbs_apply, hlog1]
      have hpow : η * (η⁻¹ - η⁻¹ * Real.log (1 + Real.exp (-η)) - 1) - 1 =
          -η - Real.log (1 + Real.exp (-η)) := by
        field_simp [hη.ne']
        ring
      rw [hpow, Real.exp_sub, Real.exp_log hden]
  have hgrad0 : entropicLpDualGrad M b c η lamStar = 0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [entropicLpDualGrad_apply, hgibbs_eq]
    simp only [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Pi.zero_apply]
    have hsum : (1 + Real.exp (-η))⁻¹ + Real.exp (-η) / (1 + Real.exp (-η)) = 1 := by
      field_simp [hden.ne']
    linarith
  have hmax : IsMaxOn (entropicLpDual M b c η) Set.univ lamStar :=
    (isMaxOn_entropicLpDual_iff_grad_eq_zero hη lamStar).mpr hgrad0
  have hfeas : entropicLpGibbs M c η lamStar ∈ entropicLpFeasible M b := by
    refine mem_entropicLpFeasible_iff.mpr ⟨fun j ↦ (entropicLpGibbs_pos M c η lamStar j).le, ?_⟩
    have h0 := congrFun hgrad0 0
    rw [entropicLpDualGrad_apply, Pi.zero_apply] at h0
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    linarith
  have hgap := (entropicLpDual_eq_lpEntropicObj_iff hη hfeas lamStar).mpr rfl
  have hMinj : Function.Injective M.vecMul := by
    intro x y hxy
    have h0 := congrFun hxy 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, M, Matrix.of_apply, mul_one] at h0
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h0
  exact ⟨hmax, hgibbs_eq, hgap, posDef_neg_entropicLpDualHessian hMinj c hη lamStar⟩

/-- **Boundary Non-Attainment Counterexample**: on `z 0 + z 1 = 1, z 1 = 0, z ≥ 0` with `c = 0`
and `η = 1`, the feasible set is `{(1, 0)}` so strict feasibility fails, unconditional strong
duality still holds (`sInf = sSup = 0`), yet no dual multiplier attains the supremum. -/
theorem entropicLp_boundary_nonattainment_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
    let b : Fin 2 → ℝ := ![1, 0]
    let c : Fin 2 → ℝ := ![0, 0]
    (entropicLpFeasible M b).Nonempty ∧
      ¬ (entropicLpStrictFeasible M b).Nonempty ∧
      sInf (lpEntropicObj c 1 '' entropicLpFeasible M b) =
        sSup (Set.range (entropicLpDual M b c 1)) ∧
      sSup (Set.range (entropicLpDual M b c 1)) = 0 ∧
      ¬ ∃ lamStar : Fin 2 → ℝ, IsMaxOn (entropicLpDual M b c 1) Set.univ lamStar := by
  intro M b c
  have hfeas : (![1, 0] : Fin 2 → ℝ) ∈ entropicLpFeasible M b := by
    refine mem_entropicLpFeasible_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [M, b, Matrix.mulVec, dotProduct]
  have hstrict_empty : ¬ (entropicLpStrictFeasible M b).Nonempty := by
    rintro ⟨z, hz⟩
    obtain ⟨hzpos, hzM⟩ := mem_entropicLpStrictFeasible_iff.mp hz
    have h1 : z 1 = 0 := by
      simpa [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hzM 1
    linarith [hzpos 1]
  have hstrong := sInf_lpEntropicObj_eq_sSup_entropicLpDual ⟨![1, 0], hfeas⟩ c zero_lt_one
  have hsup0 : sSup (Set.range (entropicLpDual M b c 1)) = 0 := by
    rw [← hstrong]
    have himg : lpEntropicObj c 1 '' entropicLpFeasible M b = {0} := by
      ext y
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨z, hz, rfl⟩
        have hzM := (mem_entropicLpFeasible_iff.mp hz).2
        have hz1 : z 1 = 0 := by
          simpa [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hzM 1
        have hz0 : z 0 + z 1 = 1 := by
          simpa [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hzM 0
        have hz0_eq : z 0 = 1 := by linarith
        simp [lpEntropicObj_def, lpNegEntropy_def, Fin.sum_univ_two, c, hz0_eq, hz1]
      · rw [Set.mem_singleton_iff.mp hy]
        refine ⟨![1, 0], hfeas, ?_⟩
        simp [lpEntropicObj_def, lpNegEntropy_def, Fin.sum_univ_two, c]
    rw [himg, csInf_singleton]
  have hno_max : ¬ ∃ lamStar : Fin 2 → ℝ, IsMaxOn (entropicLpDual M b c 1) Set.univ lamStar := by
    rw [exists_isMaxOn_entropicLpDual_iff zero_lt_one]
    exact hstrict_empty
  exact ⟨⟨![1, 0], hfeas⟩, hstrict_empty, hstrong, hsup0, hno_max⟩

end Witnesses

end LinearProgramming

