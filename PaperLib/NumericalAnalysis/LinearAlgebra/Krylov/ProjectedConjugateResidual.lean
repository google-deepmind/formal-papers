/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateResidual
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Projected Conjugate Residual Method and Range-Restricted Chebyshev Convergence

This module develops projected Conjugate Residual (CR) theory on an orthogonal subspace
$P = Z Z^\top$ ($Z^\top Z = I_k$), connecting the matrix-free primitive-vector implementation
with reduced-space CR (`Matrix.crState`), proving projected-CR descent and step-length
bounds under positive curvature (SOL) and Limited Positive Curvature (LPC), and proving
range-restricted Chebyshev geometric convergence for $J^\top J$ on $\mathrm{range}(J^\top)$.
All results are proved unconditionally under standard Lean axioms:

1. **Matrix-free primitive-vector projected CR (`Matrix.ProjCRFlag`, `Matrix.ProjCRPrimState`,
   `Matrix.projCRPrimStep`, `Matrix.projCRPrimState`)**: ambient primitive vectors
   $(\tilde{d}, \tilde{r}, \tilde{y}, \tilde{H}_r, \tilde{H}_y)$ updated using only $H \cdot$ and
   $P \cdot$, and exact algebraic equivalence
   $Z^\top \tilde{x}^{(t)} = x_{\mathrm{red}}^{(t)}$ with reduced CR `crState (Zᵀ H Z) (Zᵀ g) t`.
2. **Reduced-operator norm and step-length bounds (`Matrix.l2_opNorm_projected_le`,
   `Matrix.projectedCR_sol_properties`, `Matrix.projectedCR_lpc_properties`)**:
   $\|Z^\top H Z\|_2 \le \|H\|_2$, together with both the $\mathrm{SOL}$ branch
   $\langle g, d^{(s)} \rangle \le -\langle d^{(s)}, H d^{(s)} \rangle \le -\sigma \|d^{(s)}\|_2^2$,
   $\|d^{(s)}\|_2 \ge (\sigma / \kappa^2) \|Z^\top g\|_2$ and the $\mathrm{LPC}$ branch
   $\langle g, r^{(t)} \rangle = -\|r^{(t)}\|_2^2$,
   $\|r^{(t)}\|_2 \ge (\tau / \sqrt{\tau^2 + \kappa^2}) \|Z^\top g\|_2$.
3. **Range-restricted Chebyshev convergence (`Matrix.eigenvalues_conjTranspose_mul_self_mem_Icc`,
   `Matrix.norm_sub_starProjection_krylovSubspace_le_chebyshev`,
   `Matrix.norm_mul_sub_starProjection_krylovSubspace_le_chebyshev`)**: for
   $J \in \mathbb{R}^{c \times d}$ whose smallest positive and largest singular values lie in
   $[\sigma_c, \sigma_1]$ ($0 < \sigma_c \le \sigma_1$), orthogonal projection of $g$ onto
   $\mathcal{K}_t(J^\top J, J^\top J g)$ achieves
   $$\|J (I - \Pi_t) g\|_2 \le 2 \sigma_1 \left(\frac{\sigma_1 / \sigma_c - 1}
     {\sigma_1 / \sigma_c + 1}\right)^t \|P_{\mathrm{range}(J^\top)} g\|_2.$$
4. **Concrete `Fin 3 → Fin 2` witness (`Matrix.exists_projectedCR_fin3_witness`)**: explicit
   rank-2 subspace projection $Z \in \mathbb{R}^{3 \times 2}$ confirming primitive-vs-reduced CR
   equivalence and projected descent bounds.

## Main definitions

* `Matrix.ProjCRFlag`: termination flag (`SOL` or `LPC`) for projected CR.
* `Matrix.ProjCRPrimState`: ambient primitive-vector state $(\tilde{d}, \tilde{r}, \tilde{y},
  \tilde{H}_r, \tilde{H}_y)$.
* `Matrix.projCRPrimInit`, `Matrix.projCRPrimStep`, `Matrix.projCRPrimState`: matrix-free
  primitive projected CR initialization, step, and `t`-th state.

## Main results

* `Matrix.projCRPrimInit_def`, `Matrix.projCRPrimStep_def`, `Matrix.projCRPrimState_zero`,
  `Matrix.projCRPrimState_succ`: definitional and recursive equations for `projCRPrimState`.
* `Matrix.isHermitian_projected`, `Matrix.norm_toEuclideanLin_of_orth`,
  `Matrix.l2_opNorm_le_one_of_orth`, `Matrix.l2_opNorm_transpose_le_one_of_orth`,
  `Matrix.l2_opNorm_projected_le`: symmetry, isometric lifting, and spectral norm compression.
* `Matrix.projCRPrimState_eq_crState`: exact algebraic equivalence with reduced CR.
* `Matrix.projectedCR_sol_properties`, `Matrix.projectedCR_lpc_properties`: descent and
  step-length lower bounds in the SOL and LPC regimes.
* `Matrix.eigenvalues_conjTranspose_mul_self_mem_Icc`,
  `Matrix.norm_sub_starProjection_krylovSubspace_le_chebyshev`,
  `Matrix.norm_mul_sub_starProjection_krylovSubspace_le_chebyshev`: range-restricted Chebyshev
  convergence bounds for $J^\top J$.
* `Matrix.exists_projectedCR_fin3_witness`: concrete `Fin 3 → Fin 2` projected CR witness.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  Chapter 6, ISBN 978-0-89871-534-7.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics
  17, SIAM, Philadelphia, PA, 1997, Chapters 2–3, ISBN 978-0-89871-393-0.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, Chapter 10, ISBN 978-1-4214-0794-4.
* Oscar Smee, Fred Roosta, *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with
  Equality Constraints*, arXiv:2609.09683 (2026) (source licensed under CC BY 4.0).

## Tags

projected conjugate residual, Krylov subspace, limited positive curvature, Chebyshev convergence
-/

public section

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

section ProjectedCR

section PrimRecurrence

/-- Termination flag returned by the projected Conjugate Residual (CR) inner solver. -/
inductive ProjCRFlag
  /-- Accepted inexact solution satisfying the normal-equation tolerance. -/
  | SOL
  /-- Early termination triggered by Limited Positive Curvature (LPC) detection. -/
  | LPC
  deriving DecidableEq, Repr

/-- Primitive-vector state of the factorization-free projected CR recurrence in the ambient
space $\mathbb{R}^I$. -/
@[ext]
structure ProjCRPrimState (I : Type*) [Fintype I] where
  /-- Primitive iterate $\tilde{d}^{(t)}$. -/
  d : EuclideanSpace ℝ I
  /-- Primitive residual $\tilde{r}^{(t)}$. -/
  r : EuclideanSpace ℝ I
  /-- Primitive search direction $\tilde{y}^{(t)}$. -/
  y : EuclideanSpace ℝ I
  /-- Primitive Hessian-residual representative
  $\widetilde{\bar{H}\bar{r}}^{(t)} = H P \tilde{r}^{(t)}$. -/
  Hr : EuclideanSpace ℝ I
  /-- Primitive Hessian-direction representative $\widetilde{\bar{H}\bar{y}}^{(t)}$. -/
  Hy : EuclideanSpace ℝ I

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Initial state of the primitive projected CR recurrence. -/
@[expose] noncomputable def projCRPrimInit (H P : Matrix I I ℝ) (g : EuclideanSpace ℝ I) :
    ProjCRPrimState I :=
  let HPg := H.toEuclideanLin (P.toEuclideanLin g)
  ⟨0, -g, -g, -HPg, -HPg⟩

/-- Definitional expansion of `Matrix.projCRPrimInit`. -/
theorem projCRPrimInit_def (H P : Matrix I I ℝ) (g : EuclideanSpace ℝ I) :
    projCRPrimInit H P g =
      ⟨0, -g, -g, -(H.toEuclideanLin (P.toEuclideanLin g)),
        -(H.toEuclideanLin (P.toEuclideanLin g))⟩ := rfl

/-- Single matrix-free step of the primitive projected CR recurrence using only $H \cdot$ and
$P \cdot$. -/
@[expose] noncomputable def projCRPrimStep (H P : Matrix I I ℝ) (s : ProjCRPrimState I) :
    ProjCRPrimState I :=
  let numZ := ⟪s.r, P.toEuclideanLin s.Hr⟫_ℝ
  let denZ := ⟪s.Hy, P.toEuclideanLin s.Hy⟫_ℝ
  let ζ := numZ / denZ
  let d' := s.d + ζ • s.y
  let r' := s.r - ζ • s.Hy
  let Hr' := H.toEuclideanLin (P.toEuclideanLin r')
  let β := ⟪r', P.toEuclideanLin Hr'⟫_ℝ / numZ
  let y' := r' + β • s.y
  let Hy' := Hr' + β • s.Hy
  ⟨d', r', y', Hr', Hy'⟩

/-- Definitional expansion of `Matrix.projCRPrimStep`. -/
theorem projCRPrimStep_def (H P : Matrix I I ℝ) (s : ProjCRPrimState I) :
    projCRPrimStep H P s =
      let numZ := ⟪s.r, P.toEuclideanLin s.Hr⟫_ℝ
      let denZ := ⟪s.Hy, P.toEuclideanLin s.Hy⟫_ℝ
      let ζ := numZ / denZ
      let d' := s.d + ζ • s.y
      let r' := s.r - ζ • s.Hy
      let Hr' := H.toEuclideanLin (P.toEuclideanLin r')
      let β := ⟪r', P.toEuclideanLin Hr'⟫_ℝ / numZ
      ⟨d', r', r' + β • s.y, Hr', Hr' + β • s.Hy⟩ := rfl

/-- `t`-th state of the primitive projected CR recurrence. -/
@[expose] noncomputable def projCRPrimState (H P : Matrix I I ℝ) (g : EuclideanSpace ℝ I) :
    ℕ → ProjCRPrimState I
  | 0 => projCRPrimInit H P g
  | t + 1 => projCRPrimStep H P (projCRPrimState H P g t)

/-- Base case `projCRPrimState H P g 0`. -/
@[simp, grind =]
theorem projCRPrimState_zero (H P : Matrix I I ℝ) (g : EuclideanSpace ℝ I) :
    projCRPrimState H P g 0 = projCRPrimInit H P g := rfl

/-- Recursive step `projCRPrimState H P g (t + 1)`. -/
@[simp, grind =]
theorem projCRPrimState_succ (H P : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    projCRPrimState H P g (t + 1) = projCRPrimStep H P (projCRPrimState H P g t) := rfl

end PrimRecurrence

/-- Symmetry of the reduced matrix $Z^\top H Z$ when $H$ is symmetric. -/
theorem isHermitian_projected {I K : Type*} [Fintype I] {H : Matrix I I ℝ}
    (hH : H.IsHermitian) (Z : Matrix I K ℝ) :
    (Zᵀ * H * Z).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]
  have hHt : Hᵀ = H := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hH.eq
  rw [hHt]

section OrthNorm

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

/-- Isometric embedding of $Z$ with $Z^\top Z = I_K$: $\|Z u\|_2 = \|u\|_2$. -/
theorem norm_toEuclideanLin_of_orth {Z : Matrix I K ℝ} (hZ : Zᵀ * Z = 1)
    (u : EuclideanSpace ℝ K) :
    ‖Z.toEuclideanLin u‖ = ‖u‖ := by
  classical
  have hsq : ‖Z.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, toEuclideanLin, ← LinearMap.comp_apply,
      ← toLpLin_mul_same, hZ, toLpLin_one, LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Spectral norm bound $\|Z\|_2 \le 1$ when $Z^\top Z = I_K$. -/
theorem l2_opNorm_le_one_of_orth {Z : Matrix I K ℝ} (hZ : Zᵀ * Z = 1) :
    ‖Z‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  change ‖Z.toEuclideanLin u‖ ≤ 1 * ‖u‖
  rw [norm_toEuclideanLin_of_orth hZ u, one_mul]

end OrthNorm

section ProjectedProps

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private lemma inner_left_transpose (Z : Matrix I K ℝ) (g : EuclideanSpace ℝ I)
    (u : EuclideanSpace ℝ K) :
    ⟪g, Z.toEuclideanLin u⟫_ℝ = ⟪Zᵀ.toEuclideanLin g, u⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]

omit [DecidableEq I] in
private lemma norm_sq_toEuclideanLin_le {A : Matrix I K ℝ} {κ : ℝ} (hA : ‖A‖ ≤ κ)
    (v : EuclideanSpace ℝ K) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤ κ ^ 2 * ‖v‖ ^ 2 := by
  have hle := (A.l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Spectral norm bound $\|Z^\top\|_2 \le 1$ when $Z^\top Z = I_K$. -/
theorem l2_opNorm_transpose_le_one_of_orth {Z : Matrix I K ℝ} (hZ : Zᵀ * Z = 1) :
    ‖Zᵀ‖ ≤ 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose Z).symm ▸ l2_opNorm_le_one_of_orth hZ

/-- Operator norm bound for compressed matrices: $\|Z^\top H Z\|_2 \le \|H\|_2$ when
$Z^\top Z = I_K$. -/
theorem l2_opNorm_projected_le (H : Matrix I I ℝ) {Z : Matrix I K ℝ} (hZ : Zᵀ * Z = 1) :
    ‖Zᵀ * H * Z‖ ≤ ‖H‖ := by
  have h1 : ‖Zᵀ‖ ≤ 1 := l2_opNorm_transpose_le_one_of_orth hZ
  have h2 : ‖Z‖ ≤ 1 := l2_opNorm_le_one_of_orth hZ
  calc ‖Zᵀ * H * Z‖ ≤ ‖Zᵀ * H‖ * ‖Z‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Zᵀ‖ * ‖H‖) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖H‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
        (norm_nonneg _) (by positivity)
    _ = ‖H‖ := by ring

/-- Exact factorization-free correspondence between primitive ambient vectors and reduced CR
iterates: whenever $P = Z Z^\top$, $Z^\top \tilde{d}^{(t)}$,
$Z^\top \tilde{r}^{(t)}$, $Z^\top \tilde{y}^{(t)}$ coincide with the reduced CR state
$\mathrm{crState}(Z^\top H Z, Z^\top g, t)$, and
$Z^\top \tilde{H}_r^{(t)}, Z^\top \tilde{H}_y^{(t)}$ equal $\bar{H} \bar{r}^{(t)},
\bar{H} \bar{y}^{(t)}$. -/
theorem projCRPrimState_eq_crState (H : Matrix I I ℝ) (Z : Matrix I K ℝ)
    (g : EuclideanSpace ℝ I) (t : ℕ) :
    let P := Z * Zᵀ
    let Hbar := Zᵀ * H * Z
    let gbar := Zᵀ.toEuclideanLin g
    let s := projCRPrimState H P g t
    let red := crState Hbar gbar t
    Zᵀ.toEuclideanLin s.d = red.d ∧
    Zᵀ.toEuclideanLin s.r = red.r ∧
    Zᵀ.toEuclideanLin s.y = red.y ∧
    Zᵀ.toEuclideanLin s.Hr = Hbar.toEuclideanLin red.r ∧
    Zᵀ.toEuclideanLin s.Hy = Hbar.toEuclideanLin red.y := by
  intro P Hbar gbar
  -- Step 1: Show `P`-inner products and `Zᵀ H P` actions factor through `Zᵀ`.
  have hP_inner : ∀ u v : EuclideanSpace ℝ I,
      ⟪u, P.toEuclideanLin v⟫_ℝ = ⟪Zᵀ.toEuclideanLin u, Zᵀ.toEuclideanLin v⟫_ℝ := fun u v ↦ by
    have hP : P.toEuclideanLin v = Z.toEuclideanLin (Zᵀ.toEuclideanLin v) := by
      simp [P, toEuclideanLin, toLpLin_mul_same]
    rw [hP, inner_left_transpose]
  have hHP_eq : ∀ v : EuclideanSpace ℝ I,
      Zᵀ.toEuclideanLin (H.toEuclideanLin (P.toEuclideanLin v)) =
        Hbar.toEuclideanLin (Zᵀ.toEuclideanLin v) := fun v ↦ by
    simp [P, Hbar, toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
  -- Step 2: Prove the 5-component correspondence by induction on `t`.
  induction t with
  | zero =>
    dsimp only [projCRPrimState_zero, projCRPrimInit_def, crState_zero]
    refine ⟨by simp, by simp [gbar], by simp [gbar], ?_, ?_⟩
    · rw [map_neg, hHP_eq, map_neg]
    · rw [map_neg, hHP_eq, map_neg]
  | succ t ih =>
    rcases ih with ⟨ihd, ihr, ihy, ihHr, ihHy⟩
    dsimp only [projCRPrimState_succ, projCRPrimStep_def, crState_succ, crStep_def]
    set s := projCRPrimState H P g t
    set red := crState Hbar gbar t
    have hnum : ⟪s.r, P.toEuclideanLin s.Hr⟫_ℝ = ⟪red.r, Hbar.toEuclideanLin red.r⟫_ℝ := by
      rw [hP_inner, ihr, ihHr]
    have hden : ⟪s.Hy, P.toEuclideanLin s.Hy⟫_ℝ = ‖Hbar.toEuclideanLin red.y‖ ^ 2 := by
      rw [hP_inner, ihHy, real_inner_self_eq_norm_sq]
    let ζP := ⟪s.r, P.toEuclideanLin s.Hr⟫_ℝ / ⟪s.Hy, P.toEuclideanLin s.Hy⟫_ℝ
    let ζ := ⟪red.r, Hbar.toEuclideanLin red.r⟫_ℝ / ‖Hbar.toEuclideanLin red.y‖ ^ 2
    have hzeta : ζP = ζ := by dsimp only [ζP, ζ]; rw [hnum, hden]
    let r' := s.r - ζP • s.Hy
    have hr' : Zᵀ.toEuclideanLin r' = red.r - ζ • Hbar.toEuclideanLin red.y := by
      dsimp only [r']; rw [map_sub, map_smul, ihr, hzeta, ihHy]
    have hHr' : Zᵀ.toEuclideanLin (H.toEuclideanLin (P.toEuclideanLin r')) =
        Hbar.toEuclideanLin (red.r - ζ • Hbar.toEuclideanLin red.y) := by
      rw [hHP_eq, hr']
    have hbeta :
        ⟪r', P.toEuclideanLin (H.toEuclideanLin (P.toEuclideanLin r'))⟫_ℝ /
          ⟪s.r, P.toEuclideanLin s.Hr⟫_ℝ =
        ⟪red.r - ζ • Hbar.toEuclideanLin red.y,
          Hbar.toEuclideanLin (red.r - ζ • Hbar.toEuclideanLin red.y)⟫_ℝ /
          ⟪red.r, Hbar.toEuclideanLin red.r⟫_ℝ := by
      rw [hP_inner, hr', hHr', hnum]
    refine ⟨?_, hr', ?_, hHr', ?_⟩
    · rw [map_add, map_smul, ihd, ihy, hnum, hden]
    · rw [map_add, map_smul, ihy]
      exact congrArg₂ (· + ·) hr' (congrArg (· • red.y) hbeta)
    · rw [map_add, map_smul, ihHy, map_add, map_smul]
      exact congrArg₂ (· + ·) hHr' (congrArg (· • Hbar.toEuclideanLin red.y) hbeta)

/-- **Projected CR positive-curvature (SOL) bounds**: under positive curvature and the LPC bound
$\langle \bar{r}^{(i)}, \bar{H} \bar{r}^{(i)} \rangle > M \sigma \|\bar{r}^{(i)}\|_2^2$ for
$0 \le i \le t$ with $t + 1 \le M$ and $\|\bar{H}\|_2 \le \kappa$, every lifted iterate
$d^{(s)} = Z \bar{d}^{(s)}$ ($1 \le s \le t + 1$) satisfies second-order descent and the
lower step-length bound $\|d^{(s)}\|_2 \ge \frac{\sigma}{\kappa^2} \|Z^\top g\|_2$. -/
theorem projectedCR_sol_properties {H : Matrix I I ℝ} (hH : H.IsHermitian) {Z : Matrix I K ℝ}
    (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ I) {t M : ℕ} {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (htM : t + 1 ≤ M) (hHbar : ‖Zᵀ * H * Z‖ ≤ κ)
    (hlpc : ∀ i ≤ t, (M : ℝ) * σ * ‖(crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r‖ ^ 2 <
      ⟪(crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
        (Zᵀ * H * Z).toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t + 1) :
    let Hbar := Zᵀ * H * Z
    let gbar := Zᵀ.toEuclideanLin g
    let ds := Z.toEuclideanLin (crState Hbar gbar s).d
    ⟪g, ds⟫_ℝ ≤ -⟪ds, H.toEuclideanLin ds⟫_ℝ ∧
    -⟪ds, H.toEuclideanLin ds⟫_ℝ ≤ -σ * ‖ds‖ ^ 2 ∧
    (σ / κ ^ 2) * ‖gbar‖ ≤ ‖ds‖ := by
  intro Hbar gbar ds
  -- Step 1: Transfer reduced-space descent and LPC strong positive definiteness via `Zᵀ * Z = 1`.
  have hHbar_herm : Hbar.IsHermitian := isHermitian_projected hH Z
  have hpos : ∀ i < t + 1,
      0 < ⟪(crState Hbar gbar i).r, Hbar.toEuclideanLin (crState Hbar gbar i).r⟫_ℝ := by
    intro i hi
    have hlt := hlpc i (Nat.lt_succ_iff.mp hi)
    have hnn : 0 ≤ (M : ℝ) * σ * ‖(crState Hbar gbar i).r‖ ^ 2 := by positivity
    exact lt_of_le_of_lt hnn hlt
  have hdesc_red := crState_inner_g_d_add_quad_nonpos hHbar_herm gbar hpos hst
  have hstrong := crState_strongPosDef_on_krylovSubspace hHbar_herm gbar hσ htM hlpc
    (crState Hbar gbar s).d
    (Module.End.krylovSubspace_mono _ _ hst (crState_d_mem_krylovSubspace Hbar gbar s))
  have hg_inner : ⟪g, ds⟫_ℝ = ⟪gbar, (crState Hbar gbar s).d⟫_ℝ :=
    inner_left_transpose Z g _
  have hquad_inner : ⟪ds, H.toEuclideanLin ds⟫_ℝ =
      ⟪(crState Hbar gbar s).d, Hbar.toEuclideanLin (crState Hbar gbar s).d⟫_ℝ := by
    dsimp only [ds, Hbar]
    have hmul : Hbar.toEuclideanLin (crState Hbar gbar s).d =
        Zᵀ.toEuclideanLin (H.toEuclideanLin (Z.toEuclideanLin (crState Hbar gbar s).d)) := by
      simp [Hbar, toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
    rw [hmul, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
  have hnorm_ds : ‖ds‖ = ‖(crState Hbar gbar s).d‖ := norm_toEuclideanLin_of_orth hZ _
  have h1 : ⟪g, ds⟫_ℝ ≤ -⟪ds, H.toEuclideanLin ds⟫_ℝ := by
    rw [hg_inner, hquad_inner]; linarith
  have h2 : -⟪ds, H.toEuclideanLin ds⟫_ℝ ≤ -σ * ‖ds‖ ^ 2 := by
    rw [hquad_inner, hnorm_ds]; linarith
  -- Step 2: Lower-bound `‖d^{(1)}‖` and apply positive-curvature norm monotonicity.
  have hstep1 : (σ / κ ^ 2) * ‖gbar‖ ≤ ‖(crState Hbar gbar 1).d‖ := by
    have hd1 : (crState Hbar gbar 1).d = crZeta Hbar gbar 0 • (-gbar) := by
      rw [crState_succ_d, crState_zero]; simp
    have hnorm1 : ‖(crState Hbar gbar 1).d‖ =
        (⟪gbar, Hbar.toEuclideanLin gbar⟫_ℝ / ‖Hbar.toEuclideanLin gbar‖ ^ 2) * ‖gbar‖ := by
      have hz : 0 ≤ crZeta Hbar gbar 0 := (crZeta_pos hHbar_herm gbar hpos (Nat.zero_lt_succ t)).le
      rw [hd1, norm_smul, Real.norm_of_nonneg hz, norm_neg, crZeta_def, crState_zero]
      simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg, norm_neg]
    have hlpc0 := hlpc 0 (Nat.zero_le t)
    have hcurv0 : σ * ‖gbar‖ ^ 2 ≤ ⟪gbar, Hbar.toEuclideanLin gbar⟫_ℝ := by
      have h0 : ⟪(crState Hbar gbar 0).r, Hbar.toEuclideanLin (crState Hbar gbar 0).r⟫_ℝ =
          ⟪gbar, Hbar.toEuclideanLin gbar⟫_ℝ := by
        simp [crState_zero]
      have hn0 : ‖(crState Hbar gbar 0).r‖ = ‖gbar‖ := by simp [crState_zero]
      rw [h0, hn0] at hlpc0
      have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hsg_nonneg : 0 ≤ σ * ‖gbar‖ ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
      calc σ * ‖gbar‖ ^ 2 = 1 * (σ * ‖gbar‖ ^ 2) := (one_mul _).symm
        _ ≤ (M : ℝ) * (σ * ‖gbar‖ ^ 2) := mul_le_mul_of_nonneg_right hM_ge hsg_nonneg
        _ = (M : ℝ) * σ * ‖gbar‖ ^ 2 := (mul_assoc _ _ _).symm
        _ ≤ ⟪gbar, Hbar.toEuclideanLin gbar⟫_ℝ := hlpc0.le
    have hHgbar : ‖Hbar.toEuclideanLin gbar‖ ^ 2 ≤ κ ^ 2 * ‖gbar‖ ^ 2 :=
      norm_sq_toEuclideanLin_le hHbar gbar
    by_cases hgb : gbar = 0
    · simp [hgb]
    · have hgbar_pos : 0 < ‖gbar‖ := norm_pos_iff.mpr hgb
      have hHg_pos : 0 < ‖Hbar.toEuclideanLin gbar‖ ^ 2 := by
        have hpos0 := hpos 0 (Nat.zero_lt_succ t)
        have : Hbar.toEuclideanLin gbar ≠ 0 := fun h0 ↦ by
          have : ⟪(crState Hbar gbar 0).r, Hbar.toEuclideanLin (crState Hbar gbar 0).r⟫_ℝ = 0 := by
            simp [crState_zero, h0]
          exact hpos0.ne' this
        exact sq_pos_of_pos (norm_pos_iff.mpr this)
      rw [hnorm1]
      refine mul_le_mul_of_nonneg_right ?_ hgbar_pos.le
      have hden_pos : 0 < κ ^ 2 * ‖gbar‖ ^ 2 := mul_pos (sq_pos_of_pos hκ) (sq_pos_of_pos hgbar_pos)
      have hcurv_nn : 0 ≤ ⟪gbar, Hbar.toEuclideanLin gbar⟫_ℝ :=
        (mul_nonneg hσ.le (sq_nonneg _)).trans hcurv0
      calc σ / κ ^ 2 = (σ * ‖gbar‖ ^ 2) / (κ ^ 2 * ‖gbar‖ ^ 2) := by
            field_simp [hκ.ne', hgbar_pos.ne']
        _ ≤ ⟪gbar, Hbar.toEuclideanLin gbar⟫_ℝ / (κ ^ 2 * ‖gbar‖ ^ 2) :=
            div_le_div_of_nonneg_right hcurv0 hden_pos.le
        _ ≤ ⟪gbar, Hbar.toEuclideanLin gbar⟫_ℝ / ‖Hbar.toEuclideanLin gbar‖ ^ 2 :=
            div_le_div_of_nonneg_left hcurv_nn hHg_pos hHgbar
  have h3 : (σ / κ ^ 2) * ‖gbar‖ ≤ ‖ds‖ := by
    rw [hnorm_ds]
    exact hstep1.trans
      (crState_norm_d_mono hHbar_herm gbar (fun i hi ↦ hpos i (lt_of_lt_of_le hi hst)) hs1)
  exact ⟨h1, h2, h3⟩

/-- **Projected CR limited-positive-curvature (LPC) bounds**: if LPC triggers at $t$ ($t = 0$ or
after nonzero curvature for $i < t$ while failing the normal-equation tolerance
$\|\bar{H} \bar{r}^{(t)}\|_2 \ge \tau \|\bar{H} \bar{d}^{(t)}\|_2$ with $\tau > 0$ and
$\|\bar{H}\|_2 \le \kappa$), then the lifted residual $r^{(t)} = Z \bar{r}^{(t)}$ satisfies
$\langle g, r^{(t)} \rangle = -\|r^{(t)}\|_2^2$ and
$\|r^{(t)}\|_2 \ge \frac{\tau}{\sqrt{\tau^2 + \kappa^2}} \|Z^\top g\|_2$. -/
theorem projectedCR_lpc_properties {H : Matrix I I ℝ} (hH : H.IsHermitian) {Z : Matrix I K ℝ}
    (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ I) {t : ℕ} {τ κ : ℝ} (hτ : 0 < τ)
    (hHbar : ‖Zᵀ * H * Z‖ ≤ κ)
    (hcurv : ∀ i < t,
      ⟪(crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
        (Zᵀ * H * Z).toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ ≠ 0)
    (hfail : t = 0 ∨
      τ * ‖(Zᵀ * H * Z).toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).d‖ ≤
        ‖(Zᵀ * H * Z).toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).r‖) :
    let Hbar := Zᵀ * H * Z
    let gbar := Zᵀ.toEuclideanLin g
    let rt := Z.toEuclideanLin (crState Hbar gbar t).r
    ⟪g, rt⟫_ℝ = -‖rt‖ ^ 2 ∧
    (τ / Real.sqrt (τ ^ 2 + κ ^ 2)) * ‖gbar‖ ≤ ‖rt‖ := by
  intro Hbar gbar rt
  -- Step 1: Derive the negative-squared-norm inner product identity via `Z`-isometry.
  have hHbar_herm : Hbar.IsHermitian := isHermitian_projected hH Z
  have hnorm_rt : ‖rt‖ = ‖(crState Hbar gbar t).r‖ := norm_toEuclideanLin_of_orth hZ _
  have hg_inner : ⟪g, rt⟫_ℝ = ⟪gbar, (crState Hbar gbar t).r⟫_ℝ :=
    inner_left_transpose Z g _
  have hdesc_red : ⟪gbar, (crState Hbar gbar t).r⟫_ℝ = -‖(crState Hbar gbar t).r‖ ^ 2 := by
    rw [real_inner_comm]
    exact inner_crState_r_g_eq_neg_norm_sq hHbar_herm gbar hcurv
  have h1 : ⟪g, rt⟫_ℝ = -‖rt‖ ^ 2 := by
    rw [hg_inner, hnorm_rt, hdesc_red]
  -- Step 2: Derive the residual lower bound in both the `t = 0` and tolerance-failure cases.
  have hden_pos : 0 < Real.sqrt (τ ^ 2 + κ ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hτ) (sq_nonneg κ))
  have h2 : (τ / Real.sqrt (τ ^ 2 + κ ^ 2)) * ‖gbar‖ ≤ ‖rt‖ := by
    rw [hnorm_rt]
    rcases hfail with rfl | htol
    · have hr0 : ‖(crState Hbar gbar 0).r‖ = ‖gbar‖ := by simp [crState_zero]
      rw [hr0]
      have hκ_nonneg : 0 ≤ κ ^ 2 := sq_nonneg κ
      have hτ_le : τ ≤ Real.sqrt (τ ^ 2 + κ ^ 2) := calc
        τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ.le).symm
        _ ≤ Real.sqrt (τ ^ 2 + κ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hdiv_le : τ / Real.sqrt (τ ^ 2 + κ ^ 2) ≤ 1 := (div_le_one hden_pos).mpr hτ_le
      nlinarith [norm_nonneg gbar]
    · have hHr_le : ‖Hbar.toEuclideanLin (crState Hbar gbar t).r‖ ^ 2 ≤
          κ ^ 2 * ‖(crState Hbar gbar t).r‖ ^ 2 :=
        norm_sq_toEuclideanLin_le hHbar _
      have hHd_sq : τ ^ 2 * ‖Hbar.toEuclideanLin (crState Hbar gbar t).d‖ ^ 2 ≤
          ‖Hbar.toEuclideanLin (crState Hbar gbar t).r‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hτ.le (norm_nonneg _)) htol 2
      have hHd_eq : ‖Hbar.toEuclideanLin (crState Hbar gbar t).d‖ ^ 2 =
          ‖gbar‖ ^ 2 - ‖(crState Hbar gbar t).r‖ ^ 2 := by
        have hsum : Hbar.toEuclideanLin (crState Hbar gbar t).d =
            -((crState Hbar gbar t).r + gbar) := by
          have := crState_r_eq Hbar gbar t
          rw [this]; abel
        have hdesc_red' : ⟪(crState Hbar gbar t).r, gbar⟫_ℝ = -‖(crState Hbar gbar t).r‖ ^ 2 :=
          inner_crState_r_g_eq_neg_norm_sq hHbar_herm gbar hcurv
        rw [hsum, norm_neg, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hdesc_red, hdesc_red']
        ring
      have hsq_bound : τ ^ 2 * ‖gbar‖ ^ 2 ≤ (τ ^ 2 + κ ^ 2) * ‖(crState Hbar gbar t).r‖ ^ 2 := by
        nlinarith
      have hsq_div : ((τ / Real.sqrt (τ ^ 2 + κ ^ 2)) * ‖gbar‖) ^ 2 ≤
          ‖(crState Hbar gbar t).r‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
        have hden2 : 0 < τ ^ 2 + κ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hτ) (sq_nonneg κ)
        exact (div_le_iff₀ hden2).mpr (by linarith)
      exact (sq_le_sq₀ (mul_nonneg (div_nonneg hτ.le hden_pos.le) (norm_nonneg _))
        (norm_nonneg _)).mp hsq_div
  exact ⟨h1, h2⟩

end ProjectedProps

end ProjectedCR

section RangeChebyshev

open Polynomial

variable {c d : Type*} [Fintype c] [Fintype d] [DecidableEq d]

private lemma ker_toEuclideanLin_conjTranspose_mul_self (J : Matrix c d ℝ) :
    LinearMap.ker (Jᴴ * J).toEuclideanLin = LinearMap.ker J.toEuclideanLin := by
  classical
  rw [toEuclideanLin, toLpLin_mul_same]
  change LinearMap.ker (Jᴴ.toEuclideanLin ∘ₗ J.toEuclideanLin) = _
  rw [toEuclideanLin_conjTranspose_eq_adjoint]
  exact LinearMap.ker_adjoint_comp_self _

private lemma orthogonal_range_conjTranspose_toEuclideanLin [DecidableEq c] (J : Matrix c d ℝ) :
    (LinearMap.range Jᴴ.toEuclideanLin)ᗮ = LinearMap.ker J.toEuclideanLin := by
  rw [LinearMap.orthogonal_range, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_conjTranspose]

private lemma toEuclideanLin_eigenvectorBasis {H : Matrix d d ℝ} (hH : H.IsHermitian) (i : d) :
    H.toEuclideanLin (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  simpa [toLpLin_apply] using hH.mulVec_eigenvectorBasis i

omit [DecidableEq d] in
private lemma norm_sq_sum_smul_orthonormal {b : OrthonormalBasis d ℝ (EuclideanSpace ℝ d)}
    (f : d → ℝ) :
    ‖∑ i : d, f i • b i‖ ^ 2 = ∑ i : d, f i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [b.orthonormal.inner_eq_zero hji.symm, mul_zero, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have h1 : ⟪b i, b i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
  rw [h1, mul_one, sq]

private lemma aeval_toEuclideanLin_eigenvector {H : Matrix d d ℝ} (hH : H.IsHermitian)
    (i : d) (p : ℝ[X]) :
    (aeval H.toEuclideanLin p) (hH.eigenvectorBasis i) =
      p.eval (hH.eigenvalues i) • hH.eigenvectorBasis i := by
  have heig := toEuclideanLin_eigenvectorBasis hH i
  have hpow : ∀ k : ℕ, (H.toEuclideanLin ^ k) (hH.eigenvectorBasis i) =
      (hH.eigenvalues i ^ k) • hH.eigenvectorBasis i := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul, pow_succ', mul_comm]
  induction p using Polynomial.induction_on' with
  | add q₁ q₂ hq₁ hq₂ =>
    simp only [map_add, LinearMap.add_apply, eval_add, add_smul, hq₁, hq₂]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, hpow k, eval_monomial, smul_smul, mul_comm a]

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

private lemma aeval_self_mul_conjTranspose_range_bound_aux [DecidableEq c] (J : Matrix c d ℝ)
    {σ_min σ_max : ℝ}
    (hspec : ∀ i : d,
      (Matrix.isHermitian_conjTranspose_mul_self J).eigenvalues i ≠ 0 →
        (Matrix.isHermitian_conjTranspose_mul_self J).eigenvalues i ∈
          Set.Icc (σ_min ^ 2) (σ_max ^ 2))
    (p : ℝ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ μ ∈ Set.Icc (σ_min ^ 2) (σ_max ^ 2), |p.eval μ| ≤ M)
    {w : EuclideanSpace ℝ d} (hw : w ∈ LinearMap.range Jᴴ.toEuclideanLin) :
    ‖(aeval (Jᴴ * J).toEuclideanLin p) w‖ ≤ M * ‖w‖ := by
  classical
  let H := Jᴴ * J
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self J
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hker_eq : LinearMap.ker H.toEuclideanLin = LinearMap.ker J.toEuclideanLin :=
    ker_toEuclideanLin_conjTranspose_mul_self J
  have hw_orth : w ∈ (LinearMap.ker H.toEuclideanLin)ᗮ := by
    rw [hker_eq, LinearMap.orthogonal_ker, ← toEuclideanLin_conjTranspose_eq_adjoint]
    exact hw
  have hcoeff0 : ∀ i : d, lam i = 0 → b.repr w i = 0 := by
    intro i hli
    have hbi_ker : b i ∈ LinearMap.ker H.toEuclideanLin := by
      rw [LinearMap.mem_ker, toEuclideanLin_eigenvectorBasis hH i]
      exact (congrArg (· • b i) hli).trans (zero_smul _ _)
    rw [b.repr_apply_apply]
    exact (Submodule.mem_orthogonal _ _).mp hw_orth _ hbi_ker
  have hrep : w = ∑ i : d, b.repr w i • b i := (b.sum_repr w).symm
  have hpw : (aeval H.toEuclideanLin p) w =
      ∑ i : d, (b.repr w i * p.eval (lam i)) • b i := by
    conv_lhs => rw [hrep]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aeval_toEuclideanLin_eigenvector hH i p, smul_smul]
  have hnorm_pw : ‖(aeval H.toEuclideanLin p) w‖ ^ 2 =
      ∑ i : d, (b.repr w i * p.eval (lam i)) ^ 2 := by
    rw [hpw]; exact norm_sq_sum_smul_orthonormal _
  have hnorm_w : ‖w‖ ^ 2 = ∑ i : d, (b.repr w i) ^ 2 := by
    conv_lhs => rw [hrep]
    exact norm_sq_sum_smul_orthonormal _
  have hterm : ∀ i : d, (b.repr w i * p.eval (lam i)) ^ 2 ≤ M ^ 2 * (b.repr w i) ^ 2 := fun i ↦ by
    by_cases hli : lam i = 0
    · rw [hcoeff0 i hli, zero_mul, zero_pow two_ne_zero, mul_zero]
    · have hmem := hspec i hli
      have habs : |p.eval (lam i)| ≤ M := hM (lam i) hmem
      have hsq : p.eval (lam i) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (p.eval (lam i))]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [mul_pow, mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hsq_le : ‖(aeval H.toEuclideanLin p) w‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    rw [hnorm_pw, mul_pow, hnorm_w, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp hsq_le

/-- Eigenvalue bounds for $J^\top J$: nonzero eigenvalues of $J^\top J$ are squares of positive
singular values of $J$, so they lie in $[\sigma_{\min}^2, \sigma_{\max}^2]$ whenever
$0 < \sigma_{\min} \le \sigma_{\min}^+(J)$ and $\|J\|_2 \le \sigma_{\max}$. -/
theorem eigenvalues_conjTranspose_mul_self_mem_Icc (J : Matrix c d ℝ)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hlow : σ_min ≤ J.minPosSingularValue)
    (hhigh : ‖J‖ ≤ σ_max) {i : d}
    (hi : (Matrix.isHermitian_conjTranspose_mul_self J).eigenvalues i ≠ 0) :
    (Matrix.isHermitian_conjTranspose_mul_self J).eigenvalues i ∈
      Set.Icc (σ_min ^ 2) (σ_max ^ 2) := by
  classical
  let H := Jᴴ * J
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self J
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self J
  have hpos : 0 < hH.eigenvalues i :=
    lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) hi.symm
  let v := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one i
  have hHv : H.toEuclideanLin v = hH.eigenvalues i • v := toEuclideanLin_eigenvectorBasis hH i
  have hJv_sq : ‖J.toEuclideanLin v‖ ^ 2 = hH.eigenvalues i := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : Jᴴ.toEuclideanLin (J.toEuclideanLin v) = H.toEuclideanLin v := by
      simp [H, toEuclideanLin, toLpLin_mul_same]
    rw [hcomp, hHv, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hv_orth : v ∈ (LinearMap.ker J.toEuclideanLin)ᗮ := by
    have hker : LinearMap.ker J.toEuclideanLin = LinearMap.ker H.toEuclideanLin :=
      (ker_toEuclideanLin_conjTranspose_mul_self J).symm
    rw [hker]
    intro x hx
    have hHx : H.toEuclideanLin x = 0 := LinearMap.mem_ker.mp hx
    have h1 : hH.eigenvalues i * ⟪x, v⟫_ℝ = 0 := by
      calc hH.eigenvalues i * ⟪x, v⟫_ℝ
          = ⟪x, hH.eigenvalues i • v⟫_ℝ := (inner_smul_right _ _ _).symm
        _ = ⟪x, H.toEuclideanLin v⟫_ℝ := by rw [hHv]
        _ = ⟪H.toEuclideanLin x, v⟫_ℝ := by
            rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
        _ = 0 := by rw [hHx, inner_zero_left]
    exact (mul_eq_zero.mp h1).resolve_left hpos.ne'
  have hlo : σ_min ^ 2 ≤ hH.eigenvalues i := by
    have hcoer := J.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker hv_orth
    rw [hv_norm, one_pow, mul_one, hJv_sq] at hcoer
    exact (pow_le_pow_left₀ hmin.le hlow 2).trans hcoer
  have hhi : hH.eigenvalues i ≤ σ_max ^ 2 := by
    have hup : ‖J.toEuclideanLin v‖ ≤ σ_max :=
      (J.l2_opNorm_mulVec v).trans
        ((mul_le_mul_of_nonneg_right hhigh (norm_nonneg v)).trans_eq (by rw [hv_norm, mul_one]))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hup 2
    rwa [hJv_sq] at hsq
  exact ⟨hlo, hhi⟩

private lemma chebyshevResidualPoly_range_bound {σ_min σ_max : ℝ} (hmin : 0 < σ_min)
    (hlt : σ_min < σ_max) {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ μ ∈ Set.Icc (σ_min ^ 2) (σ_max ^ 2),
      |(Polynomial.chebyshevResidualPoly t (σ_min ^ 2) (σ_max ^ 2)).eval μ| ≤
        2 * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t := by
  have hmin2 : 0 < σ_min ^ 2 := sq_pos_of_pos hmin
  have hlt2 : σ_min ^ 2 < σ_max ^ 2 := pow_lt_pow_left₀ hlt hmin.le two_ne_zero
  set θ : ℝ := (σ_max ^ 2 + σ_min ^ 2) / (σ_max ^ 2 - σ_min ^ 2)
  set r : ℝ := (σ_max - σ_min) / (σ_max + σ_min)
  have hratio : (σ_max / σ_min - 1) / (σ_max / σ_min + 1) = r := by
    dsimp only [r]
    field_simp [hmin.ne']
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hlt) (add_pos (hmin.trans hlt) hmin)
  have hθ_eq : θ = (r⁻¹ + (r⁻¹)⁻¹) / 2 := by
    dsimp only [θ, r]
    rw [inv_div]
    have h1 : σ_max - σ_min ≠ 0 := (sub_pos.mpr hlt).ne'
    have h2 : σ_max + σ_min ≠ 0 := (add_pos (hmin.trans hlt) hmin).ne'
    have h3 : σ_max ^ 2 - σ_min ^ 2 ≠ 0 := (sub_pos.mpr hlt2).ne'
    field_simp [h1, h2, h3]
    ring
  have hT_id : (Chebyshev.T ℝ t).eval θ = ((r⁻¹) ^ t + r ^ t) / 2 := by
    rw [hθ_eq, chebyshev_T_eval_half_add_inv (inv_ne_zero hr_pos.ne') t, inv_inv]
  have hge : (r⁻¹) ^ t / 2 ≤ (Chebyshev.T ℝ t).eval θ := by
    rw [hT_id]
    linarith [pow_nonneg hr_pos.le t]
  have hcheb_le : ((Chebyshev.T ℝ t).eval θ)⁻¹ ≤
      2 * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t := by
    rw [hratio]
    calc ((Chebyshev.T ℝ t).eval θ)⁻¹
        ≤ ((r⁻¹) ^ t / 2)⁻¹ := inv_anti₀ (div_pos (pow_pos (inv_pos.mpr hr_pos) t) two_pos) hge
      _ = 2 * r ^ t := by rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]
  intro μ hμ
  exact (Polynomial.abs_eval_chebyshevResidualPoly_le ht1 hmin2 hlt2 hμ).trans hcheb_le

variable [DecidableEq c]

/-- **Range-restricted Chebyshev bound for Krylov approximation of $J^\top J$**:
for $J \in \mathbb{R}^{c \times d}$ with nonzero singular values in
$[\sigma_c, \sigma_1]$ ($0 < \sigma_c \le \sigma_1$), the projection $z^{(t)}$ of $g$ onto
$\mathcal{K}_t(J^\top J, J^\top J g)$ satisfies
$$\|P_{\mathrm{range}(J^\top)} g - z^{(t)}\|_2 \le
2 \left(\frac{\sigma_1/\sigma_c - 1}{\sigma_1/\sigma_c + 1}\right)^t
\|P_{\mathrm{range}(J^\top)} g\|_2.$$ -/
theorem norm_sub_starProjection_krylovSubspace_le_chebyshev (J : Matrix c d ℝ)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hlow : σ_min ≤ J.minPosSingularValue)
    (hhigh : ‖J‖ ≤ σ_max) (g : EuclideanSpace ℝ d) (t : ℕ) :
    let H := Jᴴ * J
    let K := Module.End.krylovSubspace H.toEuclideanLin (H.toEuclideanLin g) t
    let projRange := (LinearMap.range Jᴴ.toEuclideanLin).starProjection g
    ‖projRange - K.starProjection g‖ ≤
      2 * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t * ‖projRange‖ := by
  intro H K projRange
  -- Step 1: Restrict `K` and `K.starProjection g` to `range(Jᴴ)` and handle `t = 0`.
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self J
  have hmin_le_max : σ_min ≤ σ_max := hlow.trans (J.minPosSingularValue_le_opNorm.trans hhigh)
  have hK_le_range : K ≤ LinearMap.range Jᴴ.toEuclideanLin := by
    dsimp only [K]
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    change (H.toEuclideanLin ^ j) (H.toEuclideanLin g) ∈ _
    have happ : (H.toEuclideanLin ^ j) (H.toEuclideanLin g) =
        H.toEuclideanLin ((H.toEuclideanLin ^ j) g) := by
      have : H.toEuclideanLin ^ j * H.toEuclideanLin = H.toEuclideanLin * H.toEuclideanLin ^ j :=
        (Commute.refl H.toEuclideanLin).pow_left j
      exact LinearMap.congr_fun this g
    rw [happ]
    have hcomp : H.toEuclideanLin ((H.toEuclideanLin ^ j) g) =
        Jᴴ.toEuclideanLin (J.toEuclideanLin ((H.toEuclideanLin ^ j) g)) := by
      simp [H, toEuclideanLin, toLpLin_mul_same]
    rw [hcomp]
    exact LinearMap.mem_range.mpr ⟨_, rfl⟩
  have hK_proj : K.starProjection g = K.starProjection projRange := by
    have hsplit : g = projRange + (g - projRange) := (add_sub_cancel _ _).symm
    have horth : g - projRange ∈ Kᗮ :=
      Submodule.orthogonal_le hK_le_range
        ((LinearMap.range Jᴴ.toEuclideanLin).sub_starProjection_mem_orthogonal g)
    rw [hsplit, map_add, (Submodule.starProjection_apply_eq_zero_iff K).mpr horth, add_zero]
  rw [hK_proj]
  rcases eq_or_ne t 0 with rfl | ht0
  · have hK0 : K = ⊥ := by simp [K]
    simp only [hK0, Submodule.starProjection_bot, zero_apply, sub_zero, pow_zero, mul_one]
    linarith [norm_nonneg projRange]
  -- Step 2: Set up residual-polynomial minimization on `K`.
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hspec : ∀ i : d, hH.eigenvalues i ≠ 0 →
      hH.eigenvalues i ∈ Set.Icc (σ_min ^ 2) (σ_max ^ 2) :=
    fun i hi ↦ eigenvalues_conjTranspose_mul_self_mem_Icc J hmin hlow hhigh hi
  have hproj_mem : projRange ∈ LinearMap.range Jᴴ.toEuclideanLin :=
    Submodule.starProjection_apply_mem _ _
  have hadj_range := orthogonal_range_conjTranspose_toEuclideanLin J
  have hK_eq_range :
      K = Module.End.krylovSubspace H.toEuclideanLin (H.toEuclideanLin projRange) t := by
    have hHg : H.toEuclideanLin g = H.toEuclideanLin projRange := by
      have hker : g - projRange ∈ LinearMap.ker J.toEuclideanLin :=
        hadj_range ▸ (LinearMap.range Jᴴ.toEuclideanLin).sub_starProjection_mem_orthogonal g
      have hHker : H.toEuclideanLin (g - projRange) = 0 := by
        change g - projRange ∈ LinearMap.ker H.toEuclideanLin
        rw [ker_toEuclideanLin_conjTranspose_mul_self J]
        exact hker
      exact sub_eq_zero.mp (by simpa [map_sub] using hHker)
    simp [K, hHg]
  have hmin_proj : ∀ p ∈ Polynomial.residualPolySet ℝ t,
      ‖projRange - K.starProjection projRange‖ ≤ ‖(aeval H.toEuclideanLin p) projRange‖ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp
    have hqz : (aeval H.toEuclideanLin q) (H.toEuclideanLin projRange) ∈ K := by
      rw [hK_eq_range]
      exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩
    have hp_eq : (aeval H.toEuclideanLin (1 - X * q)) projRange =
        projRange - (aeval H.toEuclideanLin q) (H.toEuclideanLin projRange) := by
      have hcomm : (H.toEuclideanLin * aeval H.toEuclideanLin q) projRange =
          (aeval H.toEuclideanLin q) (H.toEuclideanLin projRange) := by
        simpa only [map_mul, aeval_X, mul_apply_eq_comp] using
          LinearMap.congr_fun (congr_arg (aeval H.toEuclideanLin) (mul_comm X q)) projRange
      have haev : aeval H.toEuclideanLin (1 - X * q) =
          1 - H.toEuclideanLin * aeval H.toEuclideanLin q := by
        rw [map_sub, map_one, map_mul, aeval_X]
      rw [haev, LinearMap.sub_apply, one_apply_eq_self, hcomm]
    rw [hp_eq, K.starProjection_minimal projRange]
    have hmem_range : ‖projRange - (aeval H.toEuclideanLin q) (H.toEuclideanLin projRange)‖ ∈
        Set.range fun x : K ↦ ‖projRange - (x : EuclideanSpace ℝ d)‖ :=
      ⟨⟨_, hqz⟩, rfl⟩
    exact csInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ hmem_range
  -- Step 3: Evaluate at the exact annihilator (`σ_min = σ_max`) or shifted Chebyshev residual.
  rcases eq_or_lt_of_le hmin_le_max with rfl | hlt
  · rw [div_self hmin.ne', sub_self, zero_div, zero_pow ht0, mul_zero, zero_mul]
    set p : ℝ[X] := 1 - C ((σ_min ^ 2)⁻¹) * X
    have hp_mem : p ∈ Polynomial.residualPolySet ℝ t :=
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨C ((σ_min ^ 2)⁻¹),
        Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt
          (WithBot.coe_lt_coe.mpr ht1)), by simp [p, mul_comm X]⟩
    have hM : ∀ μ ∈ Set.Icc (σ_min ^ 2) (σ_min ^ 2), |p.eval μ| ≤ 0 := by
      intro μ hμ
      obtain rfl : μ = σ_min ^ 2 := le_antisymm hμ.2 hμ.1
      have hne : σ_min ^ 2 ≠ 0 := pow_ne_zero 2 hmin.ne'
      simp [p, inv_mul_cancel₀ hne]
    have hbound := aeval_self_mul_conjTranspose_range_bound_aux J hspec p le_rfl hM hproj_mem
    rw [zero_mul] at hbound
    exact (hmin_proj p hp_mem).trans hbound
  · have hmin2 : 0 < σ_min ^ 2 := sq_pos_of_pos hmin
    have hlt2 : σ_min ^ 2 < σ_max ^ 2 := pow_lt_pow_left₀ hlt hmin.le two_ne_zero
    set p := Polynomial.chebyshevResidualPoly t (σ_min ^ 2) (σ_max ^ 2)
    have hp_mem : p ∈ Polynomial.residualPolySet ℝ t :=
      Polynomial.chebyshevResidualPoly_mem_residualPolySet ht1 hmin2 hlt2
    have hratio_nonneg : 0 ≤ (σ_max / σ_min - 1) / (σ_max / σ_min + 1) := by
      have hq : 1 ≤ σ_max / σ_min := (one_le_div hmin).mpr hlt.le
      exact div_nonneg (sub_nonneg.mpr hq) (by linarith)
    have hM0 : 0 ≤ 2 * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t := by positivity
    have hM : ∀ μ ∈ Set.Icc (σ_min ^ 2) (σ_max ^ 2),
        |p.eval μ| ≤ 2 * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t :=
      chebyshevResidualPoly_range_bound hmin hlt ht1
    exact (hmin_proj p hp_mem).trans
      (aeval_self_mul_conjTranspose_range_bound_aux J hspec p hM0 hM hproj_mem)

omit [DecidableEq c] in
private lemma norm_toEuclideanLin_le_l2_opNorm (J : Matrix c d ℝ) (v : EuclideanSpace ℝ d) :
    ‖J.toEuclideanLin v‖ ≤ ‖J‖ * ‖v‖ :=
  J.l2_opNorm_mulVec v

/-- **Range-restricted Krylov Range-Finder residual bound**:
$$\|J (I - \Pi_t) g\|_2 \le 2 \sigma_1
\left(\frac{\sigma_1 / \sigma_c - 1}{\sigma_1 / \sigma_c + 1}\right)^t
\|P_{\mathrm{range}(J^\top)} g\|_2.$$ -/
theorem norm_mul_sub_starProjection_krylovSubspace_le_chebyshev (J : Matrix c d ℝ)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hlow : σ_min ≤ J.minPosSingularValue)
    (hhigh : ‖J‖ ≤ σ_max) (g : EuclideanSpace ℝ d) (t : ℕ) :
    let H := Jᴴ * J
    let K := Module.End.krylovSubspace H.toEuclideanLin (H.toEuclideanLin g) t
    let projRange := (LinearMap.range Jᴴ.toEuclideanLin).starProjection g
    ‖J.toEuclideanLin (g - K.starProjection g)‖ ≤
      2 * σ_max * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t * ‖projRange‖ := by
  intro H K projRange
  have hJ_split : J.toEuclideanLin (g - K.starProjection g) =
      J.toEuclideanLin (projRange - K.starProjection g) := by
    have hsub : (g - K.starProjection g) - (projRange - K.starProjection g) = g - projRange :=
      sub_sub_sub_cancel_right g projRange (K.starProjection g)
    have hker : g - projRange ∈ LinearMap.ker J.toEuclideanLin :=
      orthogonal_range_conjTranspose_toEuclideanLin J ▸
        (LinearMap.range Jᴴ.toEuclideanLin).sub_starProjection_mem_orthogonal g
    exact sub_eq_zero.mp (by rw [← map_sub, hsub]; exact LinearMap.mem_ker.mp hker)
  rw [hJ_split]
  have h1 : ‖J.toEuclideanLin (projRange - K.starProjection g)‖ ≤
      σ_max * ‖projRange - K.starProjection g‖ :=
    (norm_toEuclideanLin_le_l2_opNorm J _).trans
      (mul_le_mul_of_nonneg_right hhigh (norm_nonneg _))
  have h2 : ‖projRange - K.starProjection g‖ ≤
      2 * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t * ‖projRange‖ :=
    norm_sub_starProjection_krylovSubspace_le_chebyshev J hmin hlow hhigh g t
  have hσ_max : 0 ≤ σ_max :=
    hmin.le.trans (hlow.trans (J.minPosSingularValue_le_opNorm.trans hhigh))
  have hmul : σ_max * ‖projRange - K.starProjection g‖ ≤
      σ_max * (2 * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t * ‖projRange‖) :=
    mul_le_mul_of_nonneg_left h2 hσ_max
  exact (h1.trans hmul).trans_eq (by ring)

end RangeChebyshev

section Witnesses

/-- **Concrete `Fin 3 → Fin 2` projected CR witness**: for the rank-2 orthonormal column matrix
$Z = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{pmatrix} \in \mathbb{R}^{3 \times 2}$,
$H = \mathrm{diag}(2, 1, -5)$, and $g = (-2, -1, 7)$, the ambient primitive projected CR state
matches reduced CR on $\mathbb{R}^2$, $\|Z^\top H Z\|_2 \le \|H\|_2$, and the lifted step
satisfies the projected-CR descent and step-length bounds despite ambient indefiniteness
($-5 < 0$). -/
theorem exists_projectedCR_fin3_witness :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℝ) (Z : Matrix (Fin 3) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 3)),
      H.IsHermitian ∧ Zᵀ * Z = 1 ∧ ‖Zᵀ * H * Z‖ ≤ ‖H‖ ∧ ¬ H.PosSemidef ∧
      Zᵀ.toEuclideanLin (projCRPrimState H (Z * Zᵀ) g 2).r = 0 ∧
      0 < ‖Z.toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 2).d‖ := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, -5]
  let Z : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2, -1, 7]
  have hH : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hZ : Zᵀ * Z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_three]
  have hnot_psd : ¬ H.PosSemidef := fun h ↦ by
    have hv := h.dotProduct_mulVec_nonneg ![0, 0, 1]
    simp [H, dotProduct, mulVec_diagonal, Fin.sum_univ_three] at hv
    linarith
  have hred_eq : Zᵀ * H * Z = Matrix.diagonal ![2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Z, Matrix.mul_apply, Fin.sum_univ_three]
  have hgbar_eq : Zᵀ.toEuclideanLin g = WithLp.toLp 2 ![-2, -1] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Z, g, toLpLin_apply]
  have hprim := projCRPrimState_eq_crState H Z g 2
  obtain ⟨m, hm_le, hm_eq, -⟩ := exists_crState_inner_eq_zero_le_card
    (isHermitian_projected hH Z) (Zᵀ.toEuclideanLin g)
  have hr0_curv : ⟪(crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 0).r,
      (Zᵀ * H * Z).toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 0).r⟫_ℝ = 9 := by
    rw [hred_eq, hgbar_eq]
    simp [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec_diagonal,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have hHy0 : ‖(Zᵀ * H * Z).toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 0).y‖ ^ 2 =
      17 := by
    rw [hred_eq, hgbar_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toLpLin_apply, mulVec_diagonal]
    norm_num
  have hzeta0 : crZeta (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 0 = 9 / 17 := by
    rw [crZeta_def, hr0_curv, hHy0]
  have hr1_eq : (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 1).r =
      WithLp.toLp 2 ![-2 / 17, 8 / 17] := by
    rw [hred_eq, hgbar_eq]
    apply WithLp.ofLp_injective 2
    ext i
    rw [crState_succ_r]
    have hz : crZeta (Matrix.diagonal ![2, 1]) (WithLp.toLp 2 ![-2, -1]) 0 = 9 / 17 := by
      rw [← hred_eq, ← hgbar_eq]; exact hzeta0
    rw [hz]
    fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal] <;> norm_num
  have hr1_curv : ⟪(crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 1).r,
      (Zᵀ * H * Z).toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 1).r⟫_ℝ =
      72 / 289 := by
    rw [hr1_eq, hred_eq]
    simp [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec_diagonal,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have hm2 : m = 2 := by
    have hge : 2 ≤ m := by
      by_contra hlt
      have hpos : ∀ i < 2, 0 < ⟪(crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
          (Zᵀ * H * Z).toEuclideanLin
            (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ := fun i hi ↦ by
        interval_cases i <;> linarith [hr0_curv, hr1_curv]
      exact (hpos m (by omega)).ne' hm_eq
    have hle : m ≤ 2 := hm_le.trans_eq (Fintype.card_fin 2)
    omega
  have hHred_pos : (Zᵀ * H * Z).PosDef := by
    rw [hred_eq]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨hr2, -⟩ := hHred_pos.posSemidef.crState_eq_pinv_of_inner_eq_zero
    (g := Zᵀ.toEuclideanLin g) (by
      rw [hred_eq, hgbar_eq]
      refine ⟨WithLp.toLp 2 ![-1, -1], ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])
    (hm2 ▸ hm_eq)
  have hd2_ne : (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 2).d ≠ 0 := by
    intro h0
    have hreq := crState_r_eq (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 2
    rw [hr2, h0, map_zero, zero_add] at hreq
    have hgb0 : Zᵀ.toEuclideanLin g = 0 := neg_eq_zero.mp hreq.symm
    have h0' := congr_fun (congr_arg WithLp.ofLp (hgbar_eq.symm.trans hgb0)) 0
    simp at h0'
  have hd2_pos : 0 < ‖Z.toEuclideanLin (crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) 2).d‖ := by
    rw [norm_toEuclideanLin_of_orth hZ]
    exact norm_pos_iff.mpr hd2_ne
  exact ⟨H, Z, g, hH, hZ, l2_opNorm_projected_le H hZ, hnot_psd,
    hprim.2.1.trans hr2, hd2_pos⟩

end Witnesses

end Matrix
