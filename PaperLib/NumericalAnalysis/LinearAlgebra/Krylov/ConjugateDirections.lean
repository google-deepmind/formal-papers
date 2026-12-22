/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Power-Weighted Quadratic Conjugate Direction Methods

Unifies classical Conjugate Gradients ($s = 0$), Conjugate Residuals ($s = 1$), Conjugate
$A$-Residuals ($s = 3$), and arbitrary power-weighted quadratic conjugate direction methods
($s \in \mathbb{N}$) for real symmetric positive-definite linear systems $A x = b$ on
`EuclideanSpace ℝ I`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.powQuadObj`, `PaperLib.Matrix.quadGrad`: power-weighted quadratic objective
  $\phi_s(x) = \frac{1}{2}\langle x, A^{s+1} x \rangle - \langle A^s b, x \rangle$ and its
  gradient $\nabla \phi_s(x) = -A^s(b - A x)$.
* `PaperLib.Matrix.ConjDirState`, `PaperLib.Matrix.conjDirInit`: coupled state `(x, r, p)` and
  zero-initial-guess initialization `(0, b, b)`.
* `PaperLib.Matrix.conjDirRho`, `PaperLib.Matrix.conjDirAlpha`, `PaperLib.Matrix.conjDirBeta`:
  residual energy $\rho_s(r) = \langle r, A^s r \rangle$, step size $\alpha$, and conjugation
  scalar $\beta$.
* `PaperLib.Matrix.conjDirStep`, `PaperLib.Matrix.conjDirIter`, `PaperLib.Matrix.conjDirX`,
  `PaperLib.Matrix.conjDirR`, `PaperLib.Matrix.conjDirP`, `PaperLib.Matrix.conjDirStepAlpha`,
  `PaperLib.Matrix.conjDirStepBeta`, `PaperLib.Matrix.conjDirStepRho`: step operator, iterate
  sequence, and sequence projections.

## Main results

* `PaperLib.Matrix.PosDef.pow`, `PaperLib.Matrix.PosDef.inner_pow_pos`,
  `PaperLib.Matrix.PosDef.inner_pow_nonneg`: positive definiteness and quadratic-form bounds for
  natural powers $A^m$ of positive-definite matrices.
* `PaperLib.Matrix.powQuadObj_add_smul`, `PaperLib.Matrix.toEuclideanLin_quadGrad`,
  `PaperLib.Matrix.powQuadObj_zero`, `PaperLib.Matrix.powQuadObj_odd`,
  `PaperLib.Matrix.powQuadObj_one`, `PaperLib.Matrix.powQuadObj_three`,
  `PaperLib.Matrix.powQuadObj_linesearch_le`, `PaperLib.Matrix.eq_of_isMin_powQuadObj_line`,
  `PaperLib.Matrix.isMinOn_powQuadObj_submodule_iff`,
  `PaperLib.Matrix.eq_of_isMinOn_powQuadObj_submodule`: quadratic Taylor expansion, odd-power
  residual norm identities, exact line search, and subspace optimality characterization.
* `PaperLib.Matrix.conjDirIter_r_eq`, `PaperLib.Matrix.conjDirIter_eq_of_r_eq_zero`,
  `PaperLib.Matrix.conjDirIter_rho_nonneg`, `PaperLib.Matrix.conjDirIter_alpha_nonneg`,
  `PaperLib.Matrix.conjDirIter_beta_nonneg`, `PaperLib.Matrix.conjDirIter_inner_p_pow_eq_zero`,
  `PaperLib.Matrix.conjDirIter_inner_r_pow_p_eq_zero`,
  `PaperLib.Matrix.conjDirIter_inner_r_pow_r_eq_zero`,
  `PaperLib.Matrix.conjDirIter_p_ne_zero_of_r_ne_zero`,
  `PaperLib.Matrix.conjDirIter_x_mem_krylovSubspace`,
  `PaperLib.Matrix.conjDirIter_span_p_eq_krylovSubspace`,
  `PaperLib.Matrix.conjDirIter_span_r_eq_krylovSubspace`,
  `PaperLib.Matrix.conjDirIter_x_eq_sum_p`, `PaperLib.Matrix.conjDirIter_r_sub_eq_sum`:
  invariants, $A^{s+1}$-conjugacy, $A^s$-orthogonality, non-breakdown, and Krylov basis theorems.
* `PaperLib.Matrix.conjDirIter_alpha_eq_linesearch`,
  `PaperLib.Matrix.conjDirIter_beta_eq_conjugation`,
  `PaperLib.Matrix.conjDirIter_inner_p_pow_r_succ_eq_zero`: exact line-search and conjugation
  step formulas.
* `PaperLib.Matrix.conjDirIter_isMinOn_krylovSubspace`,
  `PaperLib.Matrix.conjDirIter_eq_of_isMinOn_krylovSubspace`,
  `PaperLib.Matrix.exists_conjDirIter_r_eq_zero`,
  `PaperLib.Matrix.conjDirIter_span_p_eq_krylovSubmodule`,
  `PaperLib.Matrix.conjDirIter_map_span_p_eq_self`: global Krylov optimality, uniqueness, exact
  finite termination, and $A$-invariance.

## References

* M. R. Hestenes and E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Research Nat. Bur. Standards **49** (1952), 409--436, `doi:10.6028/jres.049.044`.
* E. Stiefel, *Relaxationsmethoden bester Strategie zur Lösung linearer Gleichungssysteme*,
  Comment. Math. Helv. **29** (1955), 157--179, `doi:10.1007/bf02564277`.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics
  **17**, SIAM, Philadelphia, PA, 1997, ISBN 978-0-89871-393-0, `doi:10.1137/1.9781611970937`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  ISBN 978-0-89871-534-7, `doi:10.1137/1.9780898718003`.
* J. Liesen and Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2012, `doi:10.1093/acprof:oso/9780199655410.001.0001`.
* Alexis Montoison, Dominique Orban, Michael A. Saunders, *MinAres: An Iterative Solver for
  Symmetric Linear Systems*, arXiv:2310.01757 (2023) (source licensed under CC BY 4.0).

## Tags

Krylov subspace, conjugate gradients, conjugate residuals, MINARES, conjugate directions,
positive-definite matrix
-/

public section

noncomputable section

open _root_.Matrix
open scoped Matrix InnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Powers of Symmetric Positive-Definite Matrices -/

section PosDefPow
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_mul_apply (A B : _root_.Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_pow_succ_apply (A : _root_.Matrix I I ℝ) (m : ℕ)
    (v : EuclideanSpace ℝ I) :
    (A ^ (m + 1)).toEuclideanLin v = A.toEuclideanLin ((A ^ m).toEuclideanLin v) := by
  rw [pow_succ', toEuclideanLin_mul_apply]

private lemma toEuclideanLin_pow_succ_right_apply (A : _root_.Matrix I I ℝ) (m : ℕ)
    (v : EuclideanSpace ℝ I) :
    (A ^ (m + 1)).toEuclideanLin v = (A ^ m).toEuclideanLin (A.toEuclideanLin v) := by
  rw [pow_succ, toEuclideanLin_mul_apply]

private lemma toEuclideanLin_pow_add_apply (A : _root_.Matrix I I ℝ) (m n : ℕ)
    (v : EuclideanSpace ℝ I) :
    (A ^ (m + n)).toEuclideanLin v = (A ^ m).toEuclideanLin ((A ^ n).toEuclideanLin v) := by
  rw [pow_add, toEuclideanLin_mul_apply]

private lemma inner_toEuclideanLin_symm {A : _root_.Matrix I I ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private lemma inner_toEuclideanLin_pow_comm {A : _root_.Matrix I I ℝ} (hA : A.IsSymm) (m : ℕ)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, (A ^ m).toEuclideanLin v⟫_ℝ = ⟪v, (A ^ m).toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_symm (hA.pow m), real_inner_comm]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (A : _root_.Matrix I I ℝ)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply, dotProduct_comm]

private lemma inv_toEuclideanLin_apply_self {A : _root_.Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hd := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by rw [← toEuclideanLin_mul_apply, nonsing_inv_mul A hd]; simp,
    by rw [← toEuclideanLin_mul_apply, mul_nonsing_inv A hd]; simp⟩

/-- Every natural power of a real symmetric positive-definite matrix is positive definite. -/
theorem PosDef.pow {A : _root_.Matrix I I ℝ} (hA : A.PosDef) (m : ℕ) : (A ^ m).PosDef :=
  (hA.posSemidef.pow m).posDef_iff_isUnit.mpr (hA.isUnit.pow m)

/-- For positive-definite `A`, natural exponent `m`, and nonzero `v`,
`0 < ⟪v, (A ^ m).toEuclideanLin v⟫_ℝ`. -/
theorem PosDef.inner_pow_pos {A : _root_.Matrix I I ℝ} (hA : A.PosDef) (m : ℕ)
    {v : EuclideanSpace ℝ I} (hv : v ≠ 0) :
    0 < ⟪v, (A ^ m).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  simpa only [star_trivial] using (PosDef.pow hA m).dotProduct_mulVec_pos hv'

/-- For positive-definite `A`, natural exponent `m`, and any `v`,
`0 ≤ ⟪v, (A ^ m).toEuclideanLin v⟫_ℝ`. -/
theorem PosDef.inner_pow_nonneg {A : _root_.Matrix I I ℝ} (hA : A.PosDef) (m : ℕ)
    (v : EuclideanSpace ℝ I) :
    0 ≤ ⟪v, (A ^ m).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using (PosDef.pow hA m).posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma PosDef.inner_pow_eq_zero_iff {A : _root_.Matrix I I ℝ} (hA : A.PosDef) (m : ℕ)
    {v : EuclideanSpace ℝ I} :
    ⟪v, (A ^ m).toEuclideanLin v⟫_ℝ = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ by_contra fun hv ↦ (PosDef.inner_pow_pos hA m hv).ne' h, fun h ↦ by simp [h]⟩

end PosDefPow

/-! ### 2. Power-Weighted Quadratic Objective and Gradient -/

section QuadObj
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Power-weighted quadratic objective
$\phi_s(x) = \frac{1}{2}\langle x, A^{s+1} x \rangle - \langle A^s b, x \rangle$. -/
@[expose] def powQuadObj (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    (x : EuclideanSpace ℝ I) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (A ^ (s + 1)).toEuclideanLin x⟫_ℝ - ⟪(A ^ s).toEuclideanLin b, x⟫_ℝ

/-- Definitional expansion of `PaperLib.Matrix.powQuadObj`. -/
theorem powQuadObj_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    (x : EuclideanSpace ℝ I) :
    powQuadObj A b s x =
      (1 / 2 : ℝ) * ⟪x, (A ^ (s + 1)).toEuclideanLin x⟫_ℝ - ⟪(A ^ s).toEuclideanLin b, x⟫_ℝ :=
  rfl

/-- Gradient of `PaperLib.Matrix.powQuadObj`:
$\nabla \phi_s(x) = -A^s(b - A x) = A^s(A x - b)$. -/
@[expose] def quadGrad (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  -((A ^ s).toEuclideanLin (b - A.toEuclideanLin x))

/-- Definitional expansion of `PaperLib.Matrix.quadGrad`. -/
theorem quadGrad_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    (x : EuclideanSpace ℝ I) :
    quadGrad A b s x = -((A ^ s).toEuclideanLin (b - A.toEuclideanLin x)) := rfl

/-- Evaluating `PaperLib.Matrix.powQuadObj` at `x = 0`. -/
@[simp, grind =] theorem powQuadObj_at_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) :
    powQuadObj A b s 0 = 0 := by simp [powQuadObj_def]

/-- Evaluating `PaperLib.Matrix.quadGrad` at `x = 0`. -/
@[simp, grind =] theorem quadGrad_at_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) :
    quadGrad A b s 0 = -((A ^ s).toEuclideanLin b) := by simp [quadGrad_def]

/-- Action of `A` on `quadGrad`: $A \nabla \phi_s(x) = -A^{s+1}(b - A x)$. -/
theorem toEuclideanLin_quadGrad (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    (x : EuclideanSpace ℝ I) :
    A.toEuclideanLin (quadGrad A b s x) =
      -((A ^ (s + 1)).toEuclideanLin (b - A.toEuclideanLin x)) := by
  rw [quadGrad_def, map_neg, toEuclideanLin_pow_succ_apply]

/-- Exact quadratic Taylor expansion along a ray $x + \alpha p$ for symmetric `A`. -/
theorem powQuadObj_add_smul {A : _root_.Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I)
    (s : ℕ) (x p : EuclideanSpace ℝ I) (α : ℝ) :
    powQuadObj A b s (x + α • p) =
      powQuadObj A b s x + α * ⟪quadGrad A b s x, p⟫_ℝ +
        (1 / 2 : ℝ) * α ^ 2 * ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ := by
  rw [powQuadObj_def, powQuadObj_def, quadGrad_def]
  have hsym : ⟪p, (A ^ (s + 1)).toEuclideanLin x⟫_ℝ = ⟪x, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ :=
    inner_toEuclideanLin_pow_comm hA (s + 1) p x
  have hgrad : ⟪-((A ^ s).toEuclideanLin (b - A.toEuclideanLin x)), p⟫_ℝ =
      ⟪x, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ - ⟪(A ^ s).toEuclideanLin b, p⟫_ℝ := by
    rw [inner_neg_left, map_sub, inner_sub_left, ← toEuclideanLin_pow_succ_right_apply,
      ← inner_toEuclideanLin_symm (hA.pow (s + 1)) x p]
    ring
  rw [hgrad, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, hsym]
  ring

/-- Special case $s = 0$: the Conjugate Gradient quadratic objective
$\phi_0(x) = \frac{1}{2}\langle x, A x \rangle - \langle b, x \rangle$. -/
theorem powQuadObj_zero (A : _root_.Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    powQuadObj A b 0 x = (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ := by
  simp [powQuadObj_def]

/-- General odd power $s = 2 m + 1$: for symmetric `A`, $\phi_{2m+1}(x)$ shifts the squared
norm $\frac{1}{2} \|A^{m+1} x - A^m b\|^2$ by the constant $\frac{1}{2} \|A^m b\|^2$. -/
theorem powQuadObj_odd {A : _root_.Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I) (m : ℕ)
    (x : EuclideanSpace ℝ I) :
    powQuadObj A b (2 * m + 1) x + (1 / 2 : ℝ) * ‖(A ^ m).toEuclideanLin b‖ ^ 2 =
      (1 / 2 : ℝ) * ‖(A ^ (m + 1)).toEuclideanLin x - (A ^ m).toEuclideanLin b‖ ^ 2 := by
  rw [powQuadObj_def, norm_sub_sq_real]
  have h1 : ‖(A ^ (m + 1)).toEuclideanLin x‖ ^ 2 =
      ⟪x, (A ^ (2 * m + 1 + 1)).toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_symm (hA.pow (m + 1)),
      ← toEuclideanLin_pow_add_apply, show m + 1 + (m + 1) = 2 * m + 1 + 1 by omega]
  have h2 : ⟪(A ^ (m + 1)).toEuclideanLin x, (A ^ m).toEuclideanLin b⟫_ℝ =
      ⟪(A ^ (2 * m + 1)).toEuclideanLin b, x⟫_ℝ := by
    rw [← inner_toEuclideanLin_symm (hA.pow (m + 1)), ← toEuclideanLin_pow_add_apply,
      show m + 1 + m = 2 * m + 1 by omega, real_inner_comm]
  rw [h1, h2]
  ring

/-- Special case $s = 1$ (Conjugate Residuals): for symmetric `A`,
$\phi_1(x) + \frac{1}{2} \|b\|^2 = \frac{1}{2} \|A x - b\|^2$. -/
theorem powQuadObj_one {A : _root_.Matrix I I ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ I) :
    powQuadObj A b 1 x + (1 / 2 : ℝ) * ‖b‖ ^ 2 = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  have h := powQuadObj_odd hA b 0 x
  simpa only [mul_zero, zero_add, pow_zero, pow_one, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply] using h

/-- Special case $s = 3$ (Conjugate $A$-Residuals / MINARES): for symmetric `A`,
$\phi_3(x) + \frac{1}{2} \|A b\|^2 = \frac{1}{2} \|A^2 x - A b\|^2$. -/
theorem powQuadObj_three {A : _root_.Matrix I I ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ I) :
    powQuadObj A b 3 x + (1 / 2 : ℝ) * ‖A.toEuclideanLin b‖ ^ 2 =
      (1 / 2 : ℝ) * ‖(A ^ 2).toEuclideanLin x - A.toEuclideanLin b‖ ^ 2 := by
  simpa only [pow_one] using powQuadObj_odd hA b 1 x

private lemma powQuadObj_line_diff {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) (x : EuclideanSpace ℝ I) {p : EuclideanSpace ℝ I}
    (hp : p ≠ 0) (α : ℝ) :
    let αStar := -⟪quadGrad A b s x, p⟫_ℝ / ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ
    powQuadObj A b s (x + α • p) - powQuadObj A b s (x + αStar • p) =
      (1 / 2 : ℝ) * ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ * (α - αStar) ^ 2 := by
  intro αStar
  have hc : ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ ≠ 0 :=
    (PosDef.inner_pow_pos hA (s + 1) hp).ne'
  rw [powQuadObj_add_smul hA.isHermitian.isSymm, powQuadObj_add_smul hA.isHermitian.isSymm]
  dsimp only [αStar]
  field_simp [hc]
  ring

/-- Exact line-search optimality: for positive-definite `A` and nonzero direction `p`,
$\alpha^* = -\langle \nabla\phi_s(x), p \rangle / \langle p, A^{s+1} p \rangle$ minimizes
$\alpha \mapsto \phi_s(x + \alpha p)$ over $\mathbb{R}$. -/
theorem powQuadObj_linesearch_le {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) (x : EuclideanSpace ℝ I) {p : EuclideanSpace ℝ I}
    (hp : p ≠ 0) (α : ℝ) :
    powQuadObj A b s (x + (-⟪quadGrad A b s x, p⟫_ℝ / ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ) • p) ≤
      powQuadObj A b s (x + α • p) := by
  have hdiff := powQuadObj_line_diff hA b s x hp α
  have hpos : 0 ≤ (1 / 2 : ℝ) * ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ *
      (α - -⟪quadGrad A b s x, p⟫_ℝ / ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (PosDef.inner_pow_pos hA (s + 1) hp).le) (sq_nonneg _)
  linarith

/-- Uniqueness of the exact line-search minimizer along a nonzero direction `p`. -/
theorem eq_of_isMin_powQuadObj_line {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) (x : EuclideanSpace ℝ I) {p : EuclideanSpace ℝ I}
    (hp : p ≠ 0) {α : ℝ}
    (hmin : ∀ t : ℝ, powQuadObj A b s (x + α • p) ≤ powQuadObj A b s (x + t • p)) :
    α = -⟪quadGrad A b s x, p⟫_ℝ / ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ := by
  set αStar := -⟪quadGrad A b s x, p⟫_ℝ / ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ
  have hdiff := powQuadObj_line_diff hA b s x hp α
  have hle := hmin αStar
  have hpos : 0 < (1 / 2 : ℝ) * ⟪p, (A ^ (s + 1)).toEuclideanLin p⟫_ℝ :=
    mul_pos (by norm_num) (PosDef.inner_pow_pos hA (s + 1) hp)
  have hsq : (α - αStar) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (α - αStar)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- First-order variational characterization on a linear subspace `K`: for positive-definite `A`
and `x ∈ K`, `x` minimizes `powQuadObj A b s` on `K` if and only if `quadGrad A b s x` is
orthogonal to `K`. -/
theorem isMinOn_powQuadObj_submodule_iff {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) (K : Submodule ℝ (EuclideanSpace ℝ I))
    {x : EuclideanSpace ℝ I} (hx : x ∈ K) :
    (∀ y ∈ K, powQuadObj A b s x ≤ powQuadObj A b s y) ↔
      (∀ v ∈ K, ⟪quadGrad A b s x, v⟫_ℝ = 0) := by
  constructor
  · intro hmin v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have h0 : ∀ t : ℝ,
          powQuadObj A b s (x + (0 : ℝ) • v) ≤ powQuadObj A b s (x + t • v) := fun t ↦ by
        rw [zero_smul, add_zero]
        exact hmin (x + t • v) (K.add_mem hx (K.smul_mem t hv))
      have heq := eq_of_isMin_powQuadObj_line hA b s x hv0 h0
      have hden : ⟪v, (A ^ (s + 1)).toEuclideanLin v⟫_ℝ ≠ 0 :=
        (PosDef.inner_pow_pos hA (s + 1) hv0).ne'
      have hnum : -⟪quadGrad A b s x, v⟫_ℝ = 0 := by
        have := congr_arg (· * ⟪v, (A ^ (s + 1)).toEuclideanLin v⟫_ℝ) heq.symm
        rwa [div_mul_cancel₀ _ hden, zero_mul] at this
      linarith
  · intro horth y hy
    have hdiff : y - x ∈ K := K.sub_mem hy hx
    have hexp := powQuadObj_add_smul hA.isHermitian.isSymm b s x (y - x) 1
    rw [one_smul, add_sub_cancel, horth (y - x) hdiff, mul_zero, add_zero, one_pow, mul_one] at hexp
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ⟪y - x, (A ^ (s + 1)).toEuclideanLin (y - x)⟫_ℝ :=
      mul_nonneg (by norm_num) (PosDef.inner_pow_nonneg hA (s + 1) (y - x))
    linarith

/-- Uniqueness of the subspace minimizer of `powQuadObj A b s` for positive-definite `A`. -/
theorem eq_of_isMinOn_powQuadObj_submodule {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) (K : Submodule ℝ (EuclideanSpace ℝ I))
    {x y : EuclideanSpace ℝ I} (hx : x ∈ K) (hy : y ∈ K)
    (hminX : ∀ z ∈ K, powQuadObj A b s x ≤ powQuadObj A b s z)
    (hminY : ∀ z ∈ K, powQuadObj A b s y ≤ powQuadObj A b s z) : x = y := by
  have horthX := (isMinOn_powQuadObj_submodule_iff hA b s K hx).mp hminX (y - x) (K.sub_mem hy hx)
  have hexp := powQuadObj_add_smul hA.isHermitian.isSymm b s x (y - x) 1
  rw [one_smul, add_sub_cancel, horthX, mul_zero, add_zero, one_pow, mul_one] at hexp
  have hle1 := hminX y hy
  have hle2 := hminY x hx
  have hzero : ⟪y - x, (A ^ (s + 1)).toEuclideanLin (y - x)⟫_ℝ = 0 := by
    linarith [PosDef.inner_pow_nonneg hA (s + 1) (y - x)]
  exact (sub_eq_zero.mp ((PosDef.inner_pow_eq_zero_iff hA (s + 1)).mp hzero)).symm

end QuadObj

/-! ### 3. Generalized Conjugate Direction Iteration -/

section ConjDirStateSection
variable {I : Type*}

/-- Iteration state `(x, r, p)` of a power-weighted conjugate direction method on
`EuclideanSpace ℝ I`: current iterate `x`, residual `r = b - A x`, and search direction `p`. -/
@[ext]
structure ConjDirState (I : Type*) where
  /-- Current iterate in `EuclideanSpace ℝ I`. -/
  x : EuclideanSpace ℝ I
  /-- Current residual `b - A x`. -/
  r : EuclideanSpace ℝ I
  /-- Current conjugate search direction. -/
  p : EuclideanSpace ℝ I

/-- Initial conjugate direction state `(0, b, b)` from zero initial guess. -/
@[expose] def conjDirInit (b : EuclideanSpace ℝ I) : ConjDirState I := ⟨0, b, b⟩

/-- Definitional expansion of `PaperLib.Matrix.conjDirInit`. -/
theorem conjDirInit_def (b : EuclideanSpace ℝ I) : conjDirInit b = ⟨0, b, b⟩ := rfl

/-- Initial iterate `(conjDirInit b).x` is `0`. -/
@[simp, grind =] theorem conjDirInit_x (b : EuclideanSpace ℝ I) : (conjDirInit b).x = 0 := rfl

/-- Initial residual `(conjDirInit b).r` is `b`. -/
@[simp, grind =] theorem conjDirInit_r (b : EuclideanSpace ℝ I) : (conjDirInit b).r = b := rfl

/-- Initial search direction `(conjDirInit b).p` is `b`. -/
@[simp, grind =] theorem conjDirInit_p (b : EuclideanSpace ℝ I) : (conjDirInit b).p = b := rfl

end ConjDirStateSection

section ConjDirDefs
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Power-weighted residual energy $\rho_s(r) = \langle r, A^s r \rangle$. -/
@[expose] def conjDirRho (A : _root_.Matrix I I ℝ) (s : ℕ) (r : EuclideanSpace ℝ I) : ℝ :=
  ⟪r, (A ^ s).toEuclideanLin r⟫_ℝ

/-- Definitional expansion of `PaperLib.Matrix.conjDirRho`. -/
theorem conjDirRho_def (A : _root_.Matrix I I ℝ) (s : ℕ) (r : EuclideanSpace ℝ I) :
    conjDirRho A s r = ⟪r, (A ^ s).toEuclideanLin r⟫_ℝ := rfl

/-- Residual energy of the zero vector vanishes. -/
@[simp, grind =] theorem conjDirRho_zero (A : _root_.Matrix I I ℝ) (s : ℕ) :
    conjDirRho A s 0 = 0 := by simp [conjDirRho_def]

/-- Conjugate direction step size
$\alpha = \langle r, A^s r \rangle / \langle p, A^{s+1} p \rangle$ (totalized to `0` if the
denominator vanishes). -/
@[expose] def conjDirAlpha (A : _root_.Matrix I I ℝ) (s : ℕ) (st : ConjDirState I) : ℝ :=
  conjDirRho A s st.r / ⟪st.p, (A ^ (s + 1)).toEuclideanLin st.p⟫_ℝ

/-- Definitional expansion of `PaperLib.Matrix.conjDirAlpha`. -/
theorem conjDirAlpha_def (A : _root_.Matrix I I ℝ) (s : ℕ) (st : ConjDirState I) :
    conjDirAlpha A s st = conjDirRho A s st.r / ⟪st.p, (A ^ (s + 1)).toEuclideanLin st.p⟫_ℝ :=
  rfl

/-- Step size vanishes when the state residual is zero. -/
@[simp, grind =] theorem conjDirAlpha_of_r_eq_zero (A : _root_.Matrix I I ℝ) (s : ℕ)
    {st : ConjDirState I} (hr : st.r = 0) : conjDirAlpha A s st = 0 := by
  simp [conjDirAlpha_def, hr]

/-- Direction conjugation scalar $\beta = \rho_s(r') / \rho_s(r)$ (totalized to `0` if
$\rho_s(r) = 0$). -/
@[expose] def conjDirBeta (A : _root_.Matrix I I ℝ) (s : ℕ)
    (r rNext : EuclideanSpace ℝ I) : ℝ :=
  conjDirRho A s rNext / conjDirRho A s r

/-- Definitional expansion of `PaperLib.Matrix.conjDirBeta`. -/
theorem conjDirBeta_def (A : _root_.Matrix I I ℝ) (s : ℕ) (r rNext : EuclideanSpace ℝ I) :
    conjDirBeta A s r rNext = conjDirRho A s rNext / conjDirRho A s r := rfl

/-- Conjugation scalar with zero previous residual is `0`. -/
@[simp, grind =] theorem conjDirBeta_zero_left (A : _root_.Matrix I I ℝ) (s : ℕ)
    (rNext : EuclideanSpace ℝ I) : conjDirBeta A s 0 rNext = 0 := by
  simp [conjDirBeta_def]

/-- Conjugation scalar with zero next residual is `0`. -/
@[simp, grind =] theorem conjDirBeta_zero_right (A : _root_.Matrix I I ℝ) (s : ℕ)
    (r : EuclideanSpace ℝ I) : conjDirBeta A s r 0 = 0 := by
  simp [conjDirBeta_def]

/-- One step of the power-weighted conjugate direction iteration with parameter `s`. -/
@[expose] def conjDirStep (A : _root_.Matrix I I ℝ) (s : ℕ) (st : ConjDirState I) :
    ConjDirState I :=
  let α := conjDirAlpha A s st
  let x' := st.x + α • st.p
  let r' := st.r - α • A.toEuclideanLin st.p
  let β := conjDirBeta A s st.r r'
  let p' := r' + β • st.p
  ⟨x', r', p'⟩

/-- Definitional expansion of `PaperLib.Matrix.conjDirStep`. -/
theorem conjDirStep_def (A : _root_.Matrix I I ℝ) (s : ℕ) (st : ConjDirState I) :
    conjDirStep A s st =
      let α := conjDirAlpha A s st
      let r' := st.r - α • A.toEuclideanLin st.p
      ⟨st.x + α • st.p, r', r' + conjDirBeta A s st.r r' • st.p⟩ := rfl

/-- Iterate field `.x` after one `PaperLib.Matrix.conjDirStep`. -/
@[simp, grind =] theorem conjDirStep_x (A : _root_.Matrix I I ℝ) (s : ℕ) (st : ConjDirState I) :
    (conjDirStep A s st).x = st.x + conjDirAlpha A s st • st.p := rfl

/-- Residual field `.r` after one `PaperLib.Matrix.conjDirStep`. -/
@[simp, grind =] theorem conjDirStep_r (A : _root_.Matrix I I ℝ) (s : ℕ) (st : ConjDirState I) :
    (conjDirStep A s st).r = st.r - conjDirAlpha A s st • A.toEuclideanLin st.p := rfl

/-- Search-direction field `.p` after one `PaperLib.Matrix.conjDirStep`. -/
@[simp, grind =] theorem conjDirStep_p (A : _root_.Matrix I I ℝ) (s : ℕ) (st : ConjDirState I) :
    (conjDirStep A s st).p =
      (conjDirStep A s st).r + conjDirBeta A s st.r (conjDirStep A s st).r • st.p := rfl

/-- The `k`-th state of the power-weighted conjugate direction iteration from `(0, b, b)`. -/
@[expose] def conjDirIter (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ) (k : ℕ) :
    ConjDirState I :=
  (conjDirStep A s)^[k] (conjDirInit b)

/-- Definitional expansion of `PaperLib.Matrix.conjDirIter`. -/
theorem conjDirIter_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ) (k : ℕ) :
    conjDirIter A b s k = (conjDirStep A s)^[k] (conjDirInit b) := rfl

/-- Initial iteration state at `k = 0`. -/
@[simp, grind =] theorem conjDirIter_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) :
    conjDirIter A b s 0 = conjDirInit b := rfl

/-- Step recurrence relating `conjDirIter A b s (k + 1)` to `conjDirIter A b s k`. -/
theorem conjDirIter_succ (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    (k : ℕ) : conjDirIter A b s (k + 1) = conjDirStep A s (conjDirIter A b s k) := by
  rw [conjDirIter_def, conjDirIter_def, Function.iterate_succ_apply']

/-- Step recurrence for the iterate `(conjDirIter A b s (k + 1)).x`. -/
theorem conjDirIter_succ_x (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    (conjDirIter A b s (k + 1)).x =
      (conjDirIter A b s k).x + conjDirAlpha A s (conjDirIter A b s k) • (conjDirIter A b s k).p :=
  by rw [conjDirIter_succ, conjDirStep_x]

/-- Step recurrence for the residual `(conjDirIter A b s (k + 1)).r`. -/
theorem conjDirIter_succ_r (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    (conjDirIter A b s (k + 1)).r =
      (conjDirIter A b s k).r -
        conjDirAlpha A s (conjDirIter A b s k) • A.toEuclideanLin (conjDirIter A b s k).p := by
  rw [conjDirIter_succ, conjDirStep_r]

/-- Step recurrence for the search direction `(conjDirIter A b s (k + 1)).p`. -/
theorem conjDirIter_succ_p (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    (conjDirIter A b s (k + 1)).p =
      (conjDirIter A b s (k + 1)).r +
        conjDirBeta A s (conjDirIter A b s k).r (conjDirIter A b s (k + 1)).r •
          (conjDirIter A b s k).p := by
  rw [conjDirIter_succ, conjDirStep_p]

/-- The `k`-th iterate vector $x_k$ of the power-weighted conjugate direction method. -/
@[expose] def conjDirX (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    EuclideanSpace ℝ I :=
  (conjDirIter A b s k).x

/-- The `k`-th residual vector $r_k$ of the power-weighted conjugate direction method. -/
@[expose] def conjDirR (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    EuclideanSpace ℝ I :=
  (conjDirIter A b s k).r

/-- The `k`-th search direction $p_k$ of the power-weighted conjugate direction method. -/
@[expose] def conjDirP (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    EuclideanSpace ℝ I :=
  (conjDirIter A b s k).p

/-- The `k`-th step size $\alpha_k$ of the power-weighted conjugate direction method. -/
@[expose] def conjDirStepAlpha (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    ℝ :=
  conjDirAlpha A s (conjDirIter A b s k)

/-- The `k`-th conjugation scalar $\beta_k$ of the power-weighted conjugate direction method. -/
@[expose] def conjDirStepBeta (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    ℝ :=
  conjDirBeta A s (conjDirIter A b s k).r (conjDirIter A b s (k + 1)).r

/-- The `k`-th residual energy $\rho_k = \langle r_k, A^s r_k \rangle$. -/
@[expose] def conjDirStepRho (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    ℝ :=
  conjDirRho A s (conjDirIter A b s k).r

/-- Definitional expansion of `PaperLib.Matrix.conjDirX`. -/
theorem conjDirX_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    conjDirX A b s k = (conjDirIter A b s k).x := rfl

/-- Definitional expansion of `PaperLib.Matrix.conjDirR`. -/
theorem conjDirR_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    conjDirR A b s k = (conjDirIter A b s k).r := rfl

/-- Definitional expansion of `PaperLib.Matrix.conjDirP`. -/
theorem conjDirP_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    conjDirP A b s k = (conjDirIter A b s k).p := rfl

/-- Definitional expansion of `PaperLib.Matrix.conjDirStepAlpha`. -/
theorem conjDirStepAlpha_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    conjDirStepAlpha A b s k = conjDirAlpha A s (conjDirIter A b s k) := rfl

/-- Definitional expansion of `PaperLib.Matrix.conjDirStepBeta`. -/
theorem conjDirStepBeta_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    conjDirStepBeta A b s k =
      conjDirBeta A s (conjDirIter A b s k).r (conjDirIter A b s (k + 1)).r := rfl

/-- Definitional expansion of `PaperLib.Matrix.conjDirStepRho`. -/
theorem conjDirStepRho_def (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    conjDirStepRho A b s k = conjDirRho A s (conjDirIter A b s k).r := rfl

/-- Initial iterate vector $x_0 = 0$. -/
@[simp, grind =] theorem conjDirX_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) :
    conjDirX A b s 0 = 0 := rfl

/-- Initial residual vector $r_0 = b$. -/
@[simp, grind =] theorem conjDirR_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) :
    conjDirR A b s 0 = b := rfl

/-- Initial search direction $p_0 = b$. -/
@[simp, grind =] theorem conjDirP_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) :
    conjDirP A b s 0 = b := rfl

/-- Step recurrence $x_{k+1} = x_k + \alpha_k p_k$. -/
@[simp, grind =] theorem conjDirX_succ (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    conjDirX A b s (k + 1) =
      conjDirX A b s k + conjDirStepAlpha A b s k • conjDirP A b s k :=
  conjDirIter_succ_x A b s k

/-- Step recurrence $r_{k+1} = r_k - \alpha_k A p_k$. -/
@[simp, grind =] theorem conjDirR_succ (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    conjDirR A b s (k + 1) =
      conjDirR A b s k - conjDirStepAlpha A b s k • A.toEuclideanLin (conjDirP A b s k) :=
  conjDirIter_succ_r A b s k

/-- Step recurrence $p_{k+1} = r_{k+1} + \beta_k p_k$. -/
@[simp, grind =] theorem conjDirP_succ (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    conjDirP A b s (k + 1) =
      conjDirR A b s (k + 1) + conjDirStepBeta A b s k • conjDirP A b s k :=
  conjDirIter_succ_p A b s k

end ConjDirDefs

/-! ### 4. Algebraic Invariants, Orthogonality, Conjugacy, and Krylov Subspaces -/

section ConjDirTheory
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Residual invariant $r_k = b - A x_k$ along every iteration `k`. -/
theorem conjDirIter_r_eq (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    (conjDirIter A b s k).r = b - A.toEuclideanLin (conjDirIter A b s k).x := by
  induction k with
  | zero => simp
  | succ k ih => rw [conjDirIter_succ_r, conjDirIter_succ_x, ih, map_add, map_smul]; abel

/-- Telescoping iterate formula $x_k = \sum_{j < k} \alpha_j p_j$. -/
theorem conjDirIter_x_eq_sum_p (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s k : ℕ) :
    (conjDirIter A b s k).x =
      ∑ j ∈ Finset.range k, conjDirAlpha A s (conjDirIter A b s j) • (conjDirIter A b s j).p := by
  induction k with
  | zero => simp
  | succ k ih => rw [conjDirIter_succ_x, Finset.sum_range_succ, ih]

/-- Telescoping residual-difference formula
$r_i - r_k = \sum_{j = i}^{k - 1} \alpha_j A p_j$ for $i \le k$. -/
theorem conjDirIter_r_sub_eq_sum (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    {i k : ℕ} (hik : i ≤ k) :
    (conjDirIter A b s i).r - (conjDirIter A b s k).r =
      ∑ j ∈ Finset.Ico i k,
        conjDirAlpha A s (conjDirIter A b s j) • A.toEuclideanLin (conjDirIter A b s j).p := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih => rw [Finset.sum_Ico_succ_top hik, ← ih, conjDirIter_succ_r]; abel

/-- Whenever $r_k = 0$, the search direction $p_k$ also vanishes. -/
theorem conjDirIter_p_eq_zero_of_r_eq_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) :
    ∀ k : ℕ, (conjDirIter A b s k).r = 0 → (conjDirIter A b s k).p = 0
  | 0, hr => by simpa using hr
  | k + 1, hr => by rw [conjDirIter_succ_p, hr, conjDirBeta_zero_right, zero_smul, add_zero]

/-- Convergence absorption: once $r_k = 0$, for every $m \ge k$ we have
$r_m = 0$, $p_m = 0$, $x_m = x_k$, $\alpha_m = 0$, and $\beta_m = 0$. -/
theorem conjDirIter_eq_of_r_eq_zero (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I) (s : ℕ)
    {k m : ℕ} (hrk : (conjDirIter A b s k).r = 0) (hkm : k ≤ m) :
    (conjDirIter A b s m).r = 0 ∧
    (conjDirIter A b s m).p = 0 ∧
    (conjDirIter A b s m).x = (conjDirIter A b s k).x ∧
    conjDirAlpha A s (conjDirIter A b s m) = 0 ∧
    conjDirBeta A s (conjDirIter A b s m).r (conjDirIter A b s (m + 1)).r = 0 := by
  have hst : ∀ n, k ≤ n → (conjDirIter A b s n).r = 0 ∧ (conjDirIter A b s n).p = 0 ∧
      (conjDirIter A b s n).x = (conjDirIter A b s k).x := by
    intro n hkn
    induction n, hkn using Nat.le_induction with
    | base => exact ⟨hrk, conjDirIter_p_eq_zero_of_r_eq_zero A b s k hrk, rfl⟩
    | succ n _ ih =>
      rcases ih with ⟨hrn, -, hxn⟩
      have hα : conjDirAlpha A s (conjDirIter A b s n) = 0 :=
        conjDirAlpha_of_r_eq_zero A s hrn
      have hr' : (conjDirIter A b s (n + 1)).r = 0 := by
        rw [conjDirIter_succ_r, hrn, hα, zero_smul, sub_zero]
      have hp' : (conjDirIter A b s (n + 1)).p = 0 :=
        conjDirIter_p_eq_zero_of_r_eq_zero A b s (n + 1) hr'
      have hx' : (conjDirIter A b s (n + 1)).x = (conjDirIter A b s k).x := by
        rw [conjDirIter_succ_x, hα, zero_smul, add_zero, hxn]
      exact ⟨hr', hp', hx'⟩
  rcases hst m hkm with ⟨hrm, hpm, hxm⟩
  exact ⟨hrm, hpm, hxm, conjDirAlpha_of_r_eq_zero A s hrm, by rw [hrm, conjDirBeta_zero_left]⟩

private lemma conjDirIter_r_ne_zero_of_le (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s : ℕ) {j k : ℕ} (hrk : (conjDirIter A b s k).r ≠ 0) (hjk : j ≤ k) :
    (conjDirIter A b s j).r ≠ 0 :=
  fun hrj ↦ hrk (conjDirIter_eq_of_r_eq_zero A b s hrj hjk).1

/-- Nonnegativity of $\rho_k = \langle r_k, A^s r_k \rangle$ for positive-definite `A`. -/
theorem conjDirIter_rho_nonneg {A : _root_.Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (s k : ℕ) : 0 ≤ conjDirRho A s (conjDirIter A b s k).r :=
  PosDef.inner_pow_nonneg hA s _

/-- Nonnegativity of the step size $\alpha_k$ for positive-definite `A`. -/
theorem conjDirIter_alpha_nonneg {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ) : 0 ≤ conjDirAlpha A s (conjDirIter A b s k) :=
  div_nonneg (PosDef.inner_pow_nonneg hA s _) (PosDef.inner_pow_nonneg hA (s + 1) _)

/-- Nonnegativity of the conjugation scalar $\beta_k$ for positive-definite `A`. -/
theorem conjDirIter_beta_nonneg {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ) :
    0 ≤ conjDirBeta A s (conjDirIter A b s k).r (conjDirIter A b s (k + 1)).r :=
  div_nonneg (PosDef.inner_pow_nonneg hA s _) (PosDef.inner_pow_nonneg hA s _)

private lemma conjDirIter_orthog_core {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) (k : ℕ) :
    (∀ j < k, ⟪(conjDirIter A b s j).r, (A ^ s).toEuclideanLin (conjDirIter A b s k).r⟫_ℝ = 0) ∧
    (∀ j < k, ⟪(conjDirIter A b s j).p,
      (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ = 0) ∧
    (∀ j < k, ⟪(conjDirIter A b s k).r, (A ^ s).toEuclideanLin (conjDirIter A b s j).p⟫_ℝ = 0) ∧
    ⟪(conjDirIter A b s k).r, (A ^ s).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ =
      conjDirRho A s (conjDirIter A b s k).r ∧
    ((conjDirIter A b s k).r ≠ 0 → (conjDirIter A b s k).p ≠ 0) := by
  have hsym := hA.isHermitian.isSymm
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
        fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, rfl, fun hr ↦ hr⟩
    | succ k =>
      have ih_k := ih k k.lt_succ_self
      by_cases hrk : (conjDirIter A b s k).r = 0
      · have habs := conjDirIter_eq_of_r_eq_zero A b s hrk k.le_succ
        have hr1 : (conjDirIter A b s (k + 1)).r = 0 := habs.1
        have hp1 : (conjDirIter A b s (k + 1)).p = 0 := habs.2.1
        refine ⟨fun _ _ ↦ by rw [hr1, map_zero, inner_zero_right],
          fun _ _ ↦ by rw [hp1, map_zero, inner_zero_right],
          fun _ _ ↦ by rw [hr1, inner_zero_left],
          by rw [hr1, inner_zero_left, conjDirRho_zero],
          fun h ↦ (h hr1).elim⟩
      · have hpk : (conjDirIter A b s k).p ≠ 0 := ih_k.2.2.2.2 hrk
        have hden_pos : 0 < ⟪(conjDirIter A b s k).p,
            (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ :=
          PosDef.inner_pow_pos hA (s + 1) hpk
        have hrho_pos : 0 < conjDirRho A s (conjDirIter A b s k).r :=
          PosDef.inner_pow_pos hA s hrk
        -- Step 1: A^s-orthogonality of r_{k+1} against prior directions p_j (j <= k).
        have hinner_succ_r : ∀ u : EuclideanSpace ℝ I,
            ⟪(conjDirIter A b s (k + 1)).r, (A ^ s).toEuclideanLin u⟫_ℝ =
              ⟪(conjDirIter A b s k).r, (A ^ s).toEuclideanLin u⟫_ℝ -
                conjDirAlpha A s (conjDirIter A b s k) *
                  ⟪(conjDirIter A b s k).p, (A ^ (s + 1)).toEuclideanLin u⟫_ℝ := fun u ↦ by
          rw [conjDirIter_succ_r, inner_sub_left, real_inner_smul_left]
          congr 2
          rw [← inner_toEuclideanLin_symm hsym, ← toEuclideanLin_pow_succ_apply]
        have hc1 : ∀ j < k + 1,
            ⟪(conjDirIter A b s (k + 1)).r, (A ^ s).toEuclideanLin (conjDirIter A b s j).p⟫_ℝ =
              0 := fun j hj ↦ by
          rw [hinner_succ_r]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
          · rw [ih_k.2.2.1 j hjk, inner_toEuclideanLin_pow_comm hsym (s + 1), ih_k.2.1 j hjk,
              mul_zero, sub_zero]
          · rw [ih_k.2.2.2.1, conjDirAlpha_def, div_mul_cancel₀ _ hden_pos.ne', sub_self]
        -- Step 2: A^s-orthogonality of residuals, alignment at k + 1, and non-breakdown.
        have ha : ∀ j < k + 1,
            ⟪(conjDirIter A b s j).r, (A ^ s).toEuclideanLin (conjDirIter A b s (k + 1)).r⟫_ℝ =
              0 := fun j hj ↦ by
          rw [inner_toEuclideanLin_pow_comm hsym s]
          cases j with
          | zero => simpa using hc1 0 hj
          | succ m =>
            have hrm : (conjDirIter A b s (m + 1)).r =
                (conjDirIter A b s (m + 1)).p -
                  conjDirBeta A s (conjDirIter A b s m).r (conjDirIter A b s (m + 1)).r •
                    (conjDirIter A b s m).p := by
              rw [conjDirIter_succ_p, add_sub_cancel_right]
            rw [hrm, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
              hc1 (m + 1) hj, hc1 m (Nat.lt_trans m.lt_succ_self hj), mul_zero, sub_zero]
        have hc2 : ⟪(conjDirIter A b s (k + 1)).r,
            (A ^ s).toEuclideanLin (conjDirIter A b s (k + 1)).p⟫_ℝ =
            conjDirRho A s (conjDirIter A b s (k + 1)).r := by
          rw [conjDirIter_succ_p, map_add, map_smul, inner_add_right,
            real_inner_smul_right, hc1 k k.lt_succ_self, mul_zero, add_zero, conjDirRho_def]
        have hp_ne : (conjDirIter A b s (k + 1)).r ≠ 0 → (conjDirIter A b s (k + 1)).p ≠ 0 := by
          intro hr1 hp1
          have h0 : conjDirRho A s (conjDirIter A b s (k + 1)).r = 0 := by
            rw [← hc2, hp1, map_zero, inner_zero_right]
          exact (PosDef.inner_pow_pos hA s hr1).ne' h0
        -- Step 3: A^(s+1)-conjugacy of p_{k+1} against p_j (j <= k).
        have hb : ∀ j < k + 1,
            ⟪(conjDirIter A b s j).p,
              (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s (k + 1)).p⟫_ℝ = 0 := fun j hj ↦ by
          have hj_le := Nat.lt_succ_iff.mp hj
          have hrj : (conjDirIter A b s j).r ≠ 0 := conjDirIter_r_ne_zero_of_le A b s hrk hj_le
          have hpj : (conjDirIter A b s j).p ≠ 0 := (ih j hj).2.2.2.2 hrj
          have hαj_pos : 0 < conjDirAlpha A s (conjDirIter A b s j) :=
            div_pos (PosDef.inner_pow_pos hA s hrj) (PosDef.inner_pow_pos hA (s + 1) hpj)
          refine mul_left_cancel₀ hαj_pos.ne' ?_
          have hinner_r : conjDirAlpha A s (conjDirIter A b s j) *
              ⟪(conjDirIter A b s j).p,
                (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s (k + 1)).r⟫_ℝ =
              ⟪(conjDirIter A b s j).r, (A ^ s).toEuclideanLin (conjDirIter A b s (k + 1)).r⟫_ℝ -
                ⟪(conjDirIter A b s (j + 1)).r,
                  (A ^ s).toEuclideanLin (conjDirIter A b s (k + 1)).r⟫_ℝ := by
            rw [toEuclideanLin_pow_succ_apply, inner_toEuclideanLin_symm hsym,
              ← real_inner_smul_left,
              show conjDirAlpha A s (conjDirIter A b s j) •
                  A.toEuclideanLin (conjDirIter A b s j).p =
                (conjDirIter A b s j).r - (conjDirIter A b s (j + 1)).r by
                rw [conjDirIter_succ_r, sub_sub_cancel],
              inner_sub_left]
          rw [mul_zero, conjDirIter_succ_p, map_add, map_smul, inner_add_right,
            real_inner_smul_right, mul_add, hinner_r]
          rcases Nat.lt_or_eq_of_le hj_le with hjk | rfl
          · rw [ha j hj, ha (j + 1) (Nat.succ_lt_succ hjk), sub_self, zero_add,
              ih_k.2.1 j hjk, mul_zero, mul_zero]
          · rw [ha j j.lt_succ_self, zero_sub, ← conjDirRho_def, mul_left_comm,
              conjDirAlpha_def, div_mul_cancel₀ _ hden_pos.ne', conjDirBeta_def,
              div_mul_cancel₀ _ hrho_pos.ne', neg_add_cancel]
        exact ⟨ha, hb, hc1, hc2, hp_ne⟩

/-- Mutual $A^{s+1}$-conjugacy of search directions: for all $i \ne j$,
$\langle p_i, A^{s+1} p_j \rangle = 0$. -/
theorem conjDirIter_inner_p_pow_eq_zero {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) {i j : ℕ} (hij : i ≠ j) :
    ⟪(conjDirIter A b s i).p, (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s j).p⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (conjDirIter_orthog_core hA b s j).2.1 i hlt
  · rw [inner_toEuclideanLin_pow_comm hA.isHermitian.isSymm (s + 1)]
    exact (conjDirIter_orthog_core hA b s i).2.1 j hlt

/-- Orthogonality of the residual (and gradient) against all earlier directions: for $j < i$,
$\langle r_i, A^s p_j \rangle = 0$ (equivalently $\langle \nabla \phi_s(x_i), p_j \rangle = 0$). -/
theorem conjDirIter_inner_r_pow_p_eq_zero {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) {j i : ℕ} (hji : j < i) :
    ⟪(conjDirIter A b s i).r, (A ^ s).toEuclideanLin (conjDirIter A b s j).p⟫_ℝ = 0 :=
  (conjDirIter_orthog_core hA b s i).2.2.1 j hji

/-- Gradient orthogonality against earlier search directions: for $j < i$,
$\langle \nabla \phi_s(x_i), p_j \rangle = 0$. -/
theorem conjDirIter_inner_quadGrad_p_eq_zero {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) {j i : ℕ} (hji : j < i) :
    ⟪quadGrad A b s (conjDirIter A b s i).x, (conjDirIter A b s j).p⟫_ℝ = 0 := by
  rw [quadGrad_def, ← conjDirIter_r_eq, inner_neg_left,
    ← inner_toEuclideanLin_symm (hA.isHermitian.isSymm.pow s),
    conjDirIter_inner_r_pow_p_eq_zero hA b s hji, neg_zero]

/-- Mutual $A^s$-orthogonality of residuals: for all $i \ne j$,
$\langle r_i, A^s r_j \rangle = 0$. -/
theorem conjDirIter_inner_r_pow_r_eq_zero {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) {i j : ℕ} (hij : i ≠ j) :
    ⟪(conjDirIter A b s i).r, (A ^ s).toEuclideanLin (conjDirIter A b s j).r⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (conjDirIter_orthog_core hA b s j).1 i hlt
  · rw [inner_toEuclideanLin_pow_comm hA.isHermitian.isSymm s]
    exact (conjDirIter_orthog_core hA b s i).1 j hlt

/-- Alignment identity $\langle r_k, A^s p_k \rangle = \rho_s(r_k)$ for every $k$. -/
theorem conjDirIter_inner_r_pow_p_self {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ) :
    ⟪(conjDirIter A b s k).r, (A ^ s).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ =
      conjDirRho A s (conjDirIter A b s k).r :=
  (conjDirIter_orthog_core hA b s k).2.2.2.1

/-- Non-breakdown before convergence: whenever $r_k \ne 0$, we have $p_k \ne 0$,
$0 < \langle p_k, A^{s+1} p_k \rangle$, and $0 < \alpha_k$. -/
theorem conjDirIter_p_ne_zero_of_r_ne_zero {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) {k : ℕ} (hrk : (conjDirIter A b s k).r ≠ 0) :
    (conjDirIter A b s k).p ≠ 0 ∧
      0 < ⟪(conjDirIter A b s k).p, (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ ∧
      0 < conjDirAlpha A s (conjDirIter A b s k) := by
  have hpk : (conjDirIter A b s k).p ≠ 0 := (conjDirIter_orthog_core hA b s k).2.2.2.2 hrk
  have hden : 0 < ⟪(conjDirIter A b s k).p,
      (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ :=
    PosDef.inner_pow_pos hA (s + 1) hpk
  exact ⟨hpk, hden, div_pos (PosDef.inner_pow_pos hA s hrk) hden⟩

private lemma conjDirIter_mem_krylovSubspace_aux (A : _root_.Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) (s : ℕ) : ∀ k : ℕ,
    (conjDirIter A b s k).x ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
    (conjDirIter A b s k).r ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) ∧
    (conjDirIter A b s k).p ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1)
  | 0 => by
    refine ⟨by simp, ?_, ?_⟩ <;>
      exact Module.End.mem_krylovSubspace_self (f := A.toEuclideanLin) (Nat.le_refl 1)
  | k + 1 => by
    rcases conjDirIter_mem_krylovSubspace_aux A b s k with ⟨hxk, hrk, hpk⟩
    have hx' : (conjDirIter A b s (k + 1)).x ∈
        Module.End.krylovSubspace A.toEuclideanLin b (k + 1) := by
      rw [conjDirIter_succ_x]
      exact Submodule.add_mem _
        (Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.le_succ k) hxk)
        (Submodule.smul_mem _ _ hpk)
    have hApk : A.toEuclideanLin (conjDirIter A b s k).p ∈
        Module.End.krylovSubspace A.toEuclideanLin b (k + 2) := by
      have hmap : (Module.End.krylovSubspace A.toEuclideanLin b (k + 1)).map A.toEuclideanLin ≤
          Module.End.krylovSubspace A.toEuclideanLin b (k + 2) := by
        rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        change A.toEuclideanLin (((A.toEuclideanLin : Module.End ℝ _) ^ j) b) ∈
          Module.End.krylovSubspace A.toEuclideanLin b (k + 2)
        have hstep : A.toEuclideanLin (((A.toEuclideanLin : Module.End ℝ _) ^ j) b) =
            ((A.toEuclideanLin : Module.End ℝ _) ^ (j + 1)) b := by
          rw [pow_succ']; rfl
        rw [hstep]
        exact Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin b (Nat.succ_lt_succ hj)
      exact hmap (Submodule.mem_map_of_mem hpk)
    have hr' : (conjDirIter A b s (k + 1)).r ∈
        Module.End.krylovSubspace A.toEuclideanLin b (k + 2) := by
      rw [conjDirIter_succ_r]
      exact Submodule.sub_mem _
        (Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.le_succ (k + 1)) hrk)
        (Submodule.smul_mem _ _ hApk)
    have hp' : (conjDirIter A b s (k + 1)).p ∈
        Module.End.krylovSubspace A.toEuclideanLin b (k + 2) := by
      rw [conjDirIter_succ_p]
      exact Submodule.add_mem _ hr'
        (Submodule.smul_mem _ _
          (Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.le_succ (k + 1)) hpk))
    exact ⟨hx', hr', hp'⟩

/-- Every iterate $x_k$ belongs to the order-$k$ Krylov subspace $\mathcal{K}_k(A, b)$. -/
theorem conjDirIter_x_mem_krylovSubspace (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    (conjDirIter A b s k).x ∈ Module.End.krylovSubspace A.toEuclideanLin b k :=
  (conjDirIter_mem_krylovSubspace_aux A b s k).1

/-- Every residual $r_k$ belongs to $\mathcal{K}_{k+1}(A, b)$. -/
theorem conjDirIter_r_mem_krylovSubspace (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    (conjDirIter A b s k).r ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) :=
  (conjDirIter_mem_krylovSubspace_aux A b s k).2.1

/-- Every search direction $p_k$ belongs to $\mathcal{K}_{k+1}(A, b)$. -/
theorem conjDirIter_p_mem_krylovSubspace (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (s k : ℕ) :
    (conjDirIter A b s k).p ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) :=
  (conjDirIter_mem_krylovSubspace_aux A b s k).2.2

/-- Before convergence (`∀ j < k, r_j ≠ 0`), the residuals $r_0, \dots, r_{k-1}$ are linearly
independent in $\ell^2(I, \mathbb{R})$. -/
theorem conjDirIter_linearIndependent_r {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ)
    (hnonzero : ∀ j < k, (conjDirIter A b s j).r ≠ 0) :
    LinearIndependent ℝ (fun j : Fin k ↦ (conjDirIter A b s j).r) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hinner : ⟪(conjDirIter A b s i).r,
      (A ^ s).toEuclideanLin (∑ j : Fin k, c j • (conjDirIter A b s j).r)⟫_ℝ = 0 := by
    rw [hc, map_zero, inner_zero_right]
  rw [map_sum, inner_sum, Finset.sum_eq_single i] at hinner
  · rw [map_smul, real_inner_smul_right, mul_eq_zero] at hinner
    exact hinner.resolve_right (PosDef.inner_pow_pos hA s (hnonzero i i.isLt)).ne'
  · intro j _ hji
    rw [map_smul, real_inner_smul_right,
      conjDirIter_inner_r_pow_r_eq_zero hA b s (Fin.val_ne_of_ne hji.symm), mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Before convergence (`∀ j < k, r_j ≠ 0`), the search directions $p_0, \dots, p_{k-1}$ are
linearly independent in $\ell^2(I, \mathbb{R})$. -/
theorem conjDirIter_linearIndependent_p {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ)
    (hnonzero : ∀ j < k, (conjDirIter A b s j).r ≠ 0) :
    LinearIndependent ℝ (fun j : Fin k ↦ (conjDirIter A b s j).p) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hinner : ⟪(conjDirIter A b s i).p,
      (A ^ (s + 1)).toEuclideanLin (∑ j : Fin k, c j • (conjDirIter A b s j).p)⟫_ℝ = 0 := by
    rw [hc, map_zero, inner_zero_right]
  rw [map_sum, inner_sum, Finset.sum_eq_single i] at hinner
  · rw [map_smul, real_inner_smul_right, mul_eq_zero] at hinner
    have hpi := (conjDirIter_p_ne_zero_of_r_ne_zero hA b s (hnonzero i i.isLt)).2.1
    exact hinner.resolve_right hpi.ne'
  · intro j _ hji
    rw [map_smul, real_inner_smul_right,
      conjDirIter_inner_p_pow_eq_zero hA b s (Fin.val_ne_of_ne hji.symm), mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma finrank_krylovSubspace_le (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) :
    Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b k) ≤ k := by
  have heq : Module.End.krylovSubspace A.toEuclideanLin b k =
      Submodule.span ℝ
        (Set.range (fun j : Fin k ↦ ((A.toEuclideanLin : Module.End ℝ _) ^ (j : ℕ)) b)) := by
    rw [Module.End.krylovSubspace_def]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨j, hj, hv⟩ ↦ ⟨⟨j, hj⟩, hv⟩, fun ⟨j, hv⟩ ↦ ⟨j, j.isLt, hv⟩⟩
  rw [heq]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans (Finset.card_fin k).le

private lemma span_eq_krylovSubspace_of_le_of_li (A : _root_.Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) (v : Fin k → EuclideanSpace ℝ I)
    (hle : Submodule.span ℝ (Set.range v) ≤ Module.End.krylovSubspace A.toEuclideanLin b k)
    (hli : LinearIndependent ℝ v) :
    Submodule.span ℝ (v '' Set.univ) = Module.End.krylovSubspace A.toEuclideanLin b k := by
  rw [Set.image_univ]
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdim := le_antisymm (Submodule.finrank_mono hle)
    ((finrank_krylovSubspace_le A b k).trans hcard.symm.le)
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- Before convergence (`∀ j < k, r_j ≠ 0`), the search directions $p_0, \dots, p_{k-1}$ span
the exact order-$k$ Krylov subspace $\mathcal{K}_k(A, b)$. -/
theorem conjDirIter_span_p_eq_krylovSubspace {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ)
    (hnonzero : ∀ j < k, (conjDirIter A b s j).r ≠ 0) :
    Submodule.span ℝ ((fun j : Fin k ↦ (conjDirIter A b s j).p) '' Set.univ) =
      Module.End.krylovSubspace A.toEuclideanLin b k :=
  span_eq_krylovSubspace_of_le_of_li A b k _
    (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸
      Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.succ_le_of_lt j.isLt)
        (conjDirIter_p_mem_krylovSubspace A b s j))
    (conjDirIter_linearIndependent_p hA b s k hnonzero)

/-- Before convergence (`∀ j < k, r_j ≠ 0`), the residuals $r_0, \dots, r_{k-1}$ span
the exact order-$k$ Krylov subspace $\mathcal{K}_k(A, b)$. -/
theorem conjDirIter_span_r_eq_krylovSubspace {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ)
    (hnonzero : ∀ j < k, (conjDirIter A b s j).r ≠ 0) :
    Submodule.span ℝ ((fun j : Fin k ↦ (conjDirIter A b s j).r) '' Set.univ) =
      Module.End.krylovSubspace A.toEuclideanLin b k :=
  span_eq_krylovSubspace_of_le_of_li A b k _
    (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸
      Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.succ_le_of_lt j.isLt)
        (conjDirIter_r_mem_krylovSubspace A b s j))
    (conjDirIter_linearIndependent_r hA b s k hnonzero)

/-! ### 5. Exact Step-Formula Equivalences -/

/-- Exact line-search equivalence: for every `k`, $\alpha_k$ equals the exact line-search step
size $-\langle \nabla \phi_s(x_k), p_k \rangle / \langle p_k, A^{s+1} p_k \rangle$. -/
theorem conjDirIter_alpha_eq_linesearch {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ) :
    conjDirAlpha A s (conjDirIter A b s k) =
      -⟪quadGrad A b s (conjDirIter A b s k).x, (conjDirIter A b s k).p⟫_ℝ /
        ⟪(conjDirIter A b s k).p, (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ := by
  rw [conjDirAlpha_def, quadGrad_def, ← conjDirIter_r_eq, inner_neg_left, neg_neg,
    ← inner_toEuclideanLin_symm (hA.isHermitian.isSymm.pow s),
    conjDirIter_inner_r_pow_p_self hA b s k]

/-- Exact $A^{s+1}$-conjugation equivalence for $\beta_k$: whenever $r_k \ne 0$,
$\beta_k = -\langle p_k, A^{s+1} r_{k+1} \rangle / \langle p_k, A^{s+1} p_k \rangle$. -/
theorem conjDirIter_beta_eq_conjugation {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) {k : ℕ} (hrk : (conjDirIter A b s k).r ≠ 0) :
    conjDirBeta A s (conjDirIter A b s k).r (conjDirIter A b s (k + 1)).r =
      -⟪(conjDirIter A b s k).p,
          (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s (k + 1)).r⟫_ℝ /
        ⟪(conjDirIter A b s k).p,
          (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ := by
  have hden_pos : 0 < ⟪(conjDirIter A b s k).p,
      (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ :=
    (conjDirIter_p_ne_zero_of_r_ne_zero hA b s hrk).2.1
  have hconj := conjDirIter_inner_p_pow_eq_zero hA b s k.lt_succ_self.ne
  rw [conjDirIter_succ_p, map_add, map_smul, inner_add_right, real_inner_smul_right] at hconj
  have hsol : conjDirBeta A s (conjDirIter A b s k).r (conjDirIter A b s (k + 1)).r *
      ⟪(conjDirIter A b s k).p, (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s k).p⟫_ℝ =
      -⟪(conjDirIter A b s k).p,
        (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s (k + 1)).r⟫_ℝ := by linarith
  exact eq_div_of_mul_eq hden_pos.ne' hsol

/-- Automatic $A^{s+1}$-conjugacy against strictly earlier directions: for all $i < k$,
$\langle p_i, A^{s+1} r_{k+1} \rangle = 0$. -/
theorem conjDirIter_inner_p_pow_r_succ_eq_zero {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) {i k : ℕ} (hik : i < k) :
    ⟪(conjDirIter A b s i).p,
      (A ^ (s + 1)).toEuclideanLin (conjDirIter A b s (k + 1)).r⟫_ℝ = 0 := by
  have h1 := conjDirIter_inner_p_pow_eq_zero hA b s (Nat.lt_trans hik k.lt_succ_self).ne
  have h2 := conjDirIter_inner_p_pow_eq_zero hA b s hik.ne
  rw [conjDirIter_succ_p, map_add, map_smul, inner_add_right,
    real_inner_smul_right, h2, mul_zero, add_zero] at h1
  exact h1

/-! ### 6. Subspace Optimality, Uniqueness, and Finite Termination -/

/-- Global Krylov-subspace optimality: for every `k : ℕ`, $x_k$ minimizes `powQuadObj A b s`
over $\mathcal{K}_k(A, b)$. -/
theorem conjDirIter_isMinOn_krylovSubspace {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ) :
    ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
      powQuadObj A b s (conjDirIter A b s k).x ≤ powQuadObj A b s y := by
  rw [isMinOn_powQuadObj_submodule_iff hA b s _ (conjDirIter_x_mem_krylovSubspace A b s k)]
  by_cases hnz : ∀ j < k, (conjDirIter A b s j).r ≠ 0
  · rw [← conjDirIter_span_p_eq_krylovSubspace hA b s k hnz]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, -, rfl⟩
      exact conjDirIter_inner_quadGrad_p_eq_zero hA b s j.isLt
    · simp
    · intro u w _ _ hu hw; rw [inner_add_right, hu, hw, add_zero]
    · intro c u _ hu; rw [real_inner_smul_right, hu, mul_zero]
  · push Not at hnz
    rcases hnz with ⟨j, hjk, hrj⟩
    have hrk : (conjDirIter A b s k).r = 0 :=
      (conjDirIter_eq_of_r_eq_zero A b s hrj hjk.le).1
    intro v _
    rw [quadGrad_def, ← conjDirIter_r_eq, hrk, map_zero, neg_zero, inner_zero_left]

/-- Uniqueness of the Krylov-subspace minimizer: any $x \in \mathcal{K}_k(A, b)$ minimizing
`powQuadObj A b s` over $\mathcal{K}_k(A, b)$ equals `(conjDirIter A b s k).x`. -/
theorem conjDirIter_eq_of_isMinOn_krylovSubspace {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s k : ℕ) {x : EuclideanSpace ℝ I}
    (hx : x ∈ Module.End.krylovSubspace A.toEuclideanLin b k)
    (hmin : ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
      powQuadObj A b s x ≤ powQuadObj A b s y) :
    x = (conjDirIter A b s k).x :=
  eq_of_isMinOn_powQuadObj_submodule hA b s _ hx (conjDirIter_x_mem_krylovSubspace A b s k)
    hmin (conjDirIter_isMinOn_krylovSubspace hA b s k)

/-- Exact finite termination: for positive-definite `A`, there exists a first convergence step
$\ell \le |I|$ such that $r_j \ne 0$ for all $j < \ell$, $r_\ell = 0$, $A x_\ell = b$, and
$x_\ell = A^{-1} b$. -/
theorem exists_conjDirIter_r_eq_zero {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s : ℕ) :
    ∃ ℓ ≤ Fintype.card I,
      (∀ j < ℓ, (conjDirIter A b s j).r ≠ 0) ∧
      (conjDirIter A b s ℓ).r = 0 ∧
      A.toEuclideanLin (conjDirIter A b s ℓ).x = b ∧
      (conjDirIter A b s ℓ).x = A⁻¹.toEuclideanLin b := by
  classical
  have hex : ∃ m ≤ Fintype.card I, (conjDirIter A b s m).r = 0 := by
    by_contra hnone
    push Not at hnone
    have hli := conjDirIter_linearIndependent_r hA b s (Fintype.card I + 1)
      (fun j hj ↦ hnone j (Nat.lt_succ_iff.mp hj))
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace] at hcard
    omega
  let ℓ := Nat.find hex
  have hℓ_spec : ℓ ≤ Fintype.card I ∧ (conjDirIter A b s ℓ).r = 0 := Nat.find_spec hex
  have hnz : ∀ j < ℓ, (conjDirIter A b s j).r ≠ 0 := fun j hj hrj ↦
    Nat.find_min hex hj ⟨hj.le.trans hℓ_spec.1, hrj⟩
  have hAx : A.toEuclideanLin (conjDirIter A b s ℓ).x = b := by
    have h := conjDirIter_r_eq A b s ℓ
    rw [hℓ_spec.2] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hxinv : (conjDirIter A b s ℓ).x = A⁻¹.toEuclideanLin b := by
    have h := congr_arg A⁻¹.toEuclideanLin hAx
    rwa [(inv_toEuclideanLin_apply_self hA.isUnit _).1] at h
  exact ⟨ℓ, hℓ_spec.1, hnz, hℓ_spec.2, hAx, hxinv⟩

/-- At the exact first convergence step $\ell$ (with $r_j \ne 0$ for $j < \ell$ and $r_\ell = 0$),
the search directions $p_0, \dots, p_{\ell-1}$ span the full Krylov submodule
$K_A(b) = \mathrm{span}\{A^j b \mid j \in \mathbb{N}\}$. -/
theorem conjDirIter_span_p_eq_krylovSubmodule {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s ℓ : ℕ)
    (hnz : ∀ j < ℓ, (conjDirIter A b s j).r ≠ 0)
    (hrℓ : (conjDirIter A b s ℓ).r = 0) :
    Submodule.span ℝ ((fun j : Fin ℓ ↦ (conjDirIter A b s j).p) '' Set.univ) =
      Module.End.krylovSubmodule A.toEuclideanLin b := by
  rw [conjDirIter_span_p_eq_krylovSubspace hA b s ℓ hnz]
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · have hb0 : b = 0 := by simpa using hrℓ
    simp [hb0, Module.End.krylovSubmodule_def]
  · have hstep : Module.End.krylovSubspace A.toEuclideanLin b (ℓ + 1) =
        Module.End.krylovSubspace A.toEuclideanLin b ℓ := by
      have hinv : (Module.End.krylovSubspace A.toEuclideanLin b ℓ).map A.toEuclideanLin ≤
          Module.End.krylovSubspace A.toEuclideanLin b ℓ := by
        have hAp_mem : ∀ j : Fin ℓ, A.toEuclideanLin (conjDirIter A b s j).p ∈
            Module.End.krylovSubspace A.toEuclideanLin b ℓ := fun j ↦ by
          have hα_pos : 0 < conjDirAlpha A s (conjDirIter A b s j) :=
            (conjDirIter_p_ne_zero_of_r_ne_zero hA b s (hnz j j.isLt)).2.2
          have hdiff : A.toEuclideanLin (conjDirIter A b s j).p =
              (conjDirAlpha A s (conjDirIter A b s j))⁻¹ •
                ((conjDirIter A b s j).r - (conjDirIter A b s (j + 1)).r) := by
            have hstep_r : conjDirAlpha A s (conjDirIter A b s j) •
                A.toEuclideanLin (conjDirIter A b s j).p =
                (conjDirIter A b s j).r - (conjDirIter A b s (j + 1)).r := by
              rw [conjDirIter_succ_r, sub_sub_cancel]
            rw [← hstep_r, inv_smul_smul₀ hα_pos.ne']
          rw [hdiff]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
          · exact Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.succ_le_of_lt j.isLt)
              (conjDirIter_r_mem_krylovSubspace A b s j)
          · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hj1 | hj1
            · exact Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.succ_le_of_lt hj1)
                (conjDirIter_r_mem_krylovSubspace A b s (j + 1))
            · have hjeq : (j : ℕ) + 1 = ℓ := hj1
              rw [hjeq, hrℓ]; exact Submodule.zero_mem _
        rw [← conjDirIter_span_p_eq_krylovSubspace hA b s ℓ hnz, Set.image_univ,
          Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        rw [← Set.image_univ, conjDirIter_span_p_eq_krylovSubspace hA b s ℓ hnz]
        exact hAp_mem j
      exact (Module.End.krylovSubspace_succ_eq_self_iff (f := A.toEuclideanLin)
        (Nat.pos_of_ne_zero hℓ0)).mpr hinv
    rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]
    refine le_antisymm (le_iSup _ ℓ) (iSup_le fun m ↦ ?_)
    rcases le_total m ℓ with hle | hle
    · exact Module.End.krylovSubspace_mono A.toEuclideanLin b hle
    · rw [Module.End.krylovSubspace_eq_of_succ_eq hstep hle]

/-- At the first convergence step $\ell$, the subspace spanned by $p_0, \dots, p_{\ell-1}$ is
exact $A$-invariant: $A(\mathrm{span}\{p_0, \dots, p_{\ell-1}\}) =
\mathrm{span}\{p_0, \dots, p_{\ell-1}\}$. -/
theorem conjDirIter_map_span_p_eq_self {A : _root_.Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (s ℓ : ℕ)
    (hnz : ∀ j < ℓ, (conjDirIter A b s j).r ≠ 0)
    (hrℓ : (conjDirIter A b s ℓ).r = 0) :
    (Submodule.span ℝ ((fun j : Fin ℓ ↦ (conjDirIter A b s j).p) '' Set.univ)).map
        A.toEuclideanLin =
      Submodule.span ℝ ((fun j : Fin ℓ ↦ (conjDirIter A b s j).p) '' Set.univ) := by
  rw [conjDirIter_span_p_eq_krylovSubmodule hA b s ℓ hnz hrℓ]
  have hle : (Module.End.krylovSubmodule A.toEuclideanLin b).map A.toEuclideanLin ≤
      Module.End.krylovSubmodule A.toEuclideanLin b := by
    rintro _ ⟨v, hv, rfl⟩
    exact Module.End.apply_mem_krylovSubmodule hv
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] EuclideanSpace ℝ I :=
    LinearEquiv.ofLinearMap A.toEuclideanLin A⁻¹.toEuclideanLin
      (LinearMap.ext fun v ↦ (inv_toEuclideanLin_apply_self hA.isUnit v).2)
      (LinearMap.ext fun v ↦ (inv_toEuclideanLin_apply_self hA.isUnit v).1)
  have hdim : Module.finrank ℝ
      ((Module.End.krylovSubmodule A.toEuclideanLin b).map A.toEuclideanLin) =
      Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin b) :=
    LinearEquiv.finrank_map_eq e (Module.End.krylovSubmodule A.toEuclideanLin b)
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

end ConjDirTheory

/-! ### 7. Concrete `Fin 2` Convergence and Separation Sanity Check -/

section FinTwoWitness

-- Concrete `2 × 2` sanity check with `A = diag(2, 5)` and `b = (1, 1)`: `A` is positive definite,
-- convergence `r_2 = 0` and `x_2 = A⁻¹ b` holds for `s ∈ {0, 1, 3}`, and `x_1^{(0)} ≠ x_1^{(3)}`.
example :
    ∃ (A : _root_.Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧
      (conjDirIter A b 0 2).r = 0 ∧ (conjDirIter A b 0 2).x = A⁻¹.toEuclideanLin b ∧
      (conjDirIter A b 1 2).r = 0 ∧ (conjDirIter A b 1 2).x = A⁻¹.toEuclideanLin b ∧
      (conjDirIter A b 3 2).r = 0 ∧ (conjDirIter A b 3 2).x = A⁻¹.toEuclideanLin b ∧
      (conjDirIter A b 0 1).x ≠ (conjDirIter A b 3 1).x := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
  let A : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.diagonal d
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hA : A.PosDef := _root_.Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [d]
  have hpow_b : ∀ m : ℕ, (A ^ m).toEuclideanLin b = WithLp.toLp 2 (fun i : Fin 2 ↦ d i ^ m) := by
    intro m; apply WithLp.ofLp_injective 2; ext i
    simp [A, diagonal_pow, toEuclideanLin, toLpLin_apply, mulVec_diagonal, b]
  have hinner_b : ∀ m : ℕ, ⟪b, (A ^ m).toEuclideanLin b⟫_ℝ = 2 ^ m + 5 ^ m := by
    intro m; rw [hpow_b m, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, b, d]
  have hconv : ∀ s : ℕ, (conjDirIter A b s 2).r = 0 ∧
      (conjDirIter A b s 2).x = A⁻¹.toEuclideanLin b := fun s ↦ by
    obtain ⟨ℓ, hℓ_le, -, hrℓ, -, hxℓ⟩ := exists_conjDirIter_r_eq_zero hA b s
    have hℓ2 : ℓ ≤ 2 := by simpa using hℓ_le
    have habs := conjDirIter_eq_of_r_eq_zero A b s hrℓ hℓ2
    exact ⟨habs.1, habs.2.2.1.trans hxℓ⟩
  have hsep : (conjDirIter A b 0 1).x ≠ (conjDirIter A b 3 1).x := by
    intro heq
    have hα0 : conjDirAlpha A 0 (conjDirIter A b 0 0) = 2 / 7 := by
      rw [conjDirAlpha_def, conjDirRho_def]
      simp only [conjDirIter_zero, conjDirInit_r, conjDirInit_p]
      rw [hinner_b 0, hinner_b 1]; norm_num
    have hα3 : conjDirAlpha A 3 (conjDirIter A b 3 0) = 133 / 641 := by
      rw [conjDirAlpha_def, conjDirRho_def]
      simp only [conjDirIter_zero, conjDirInit_r, conjDirInit_p]
      rw [hinner_b 3, hinner_b 4]; norm_num
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    rw [conjDirIter_succ_x, conjDirIter_succ_x, hα0, hα3] at h0
    simp only [conjDirIter_zero, conjDirInit_x, conjDirInit_p, zero_add,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, b, mul_one] at h0
    norm_num at h0
  exact ⟨A, b, hA, (hconv 0).1, (hconv 0).2, (hconv 1).1, (hconv 1).2, (hconv 3).1, (hconv 3).2,
    hsep⟩

end FinTwoWitness

end PaperLib.Matrix
