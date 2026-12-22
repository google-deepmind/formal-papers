module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Subspace Gradient Descent, Galerkin Projection, and Conjugate Directions

This module develops the real Hilbert-space theory of symmetric positive definite (SPD)
quadratic energy minimization, Galerkin subspace projection, subspace steepest descent (Ss-SD),
subspace conjugate gradient (Ss-CG), inexact/mixed-precision perturbation stability, and
preconditioned or inner-outer subspace descent methods (Palitta–Simoncini;
Iannacito–Piccinini–Simoncini).

## Main declarations

- `Optimization.IsSPD`, `Optimization.isSPD_def`, `Optimization.IsSPD.isSelfAdjoint`,
  `Optimization.IsSPD.inner_pos`, `Optimization.IsSPD.inner_nonneg`,
  `Optimization.IsSPD.inner_symm`, `Optimization.IsSPD.injective`,
  `Optimization.IsSPD.inner_eq_zero_iff`, `Optimization.isSPD_id`: symmetric positive definite
  bounded linear operators on real Hilbert spaces.
- `Optimization.quadraticEnergy`, `Optimization.quadraticEnergy_def`,
  `Optimization.linearResidual`, `Optimization.linearResidual_def`,
  `Optimization.quadraticEnergy_add`, `Optimization.hasGradientAt_quadraticEnergy`,
  `Optimization.isMinOn_quadraticEnergy_iff_eq`, `Optimization.eq_of_isMinOn_quadraticEnergy`:
  quadratic energy functional, linear residual, exact second-order Taylor expansion, Fréchet
  gradient, and global minimizer characterization.
- `Optimization.reducedOp`, `Optimization.reducedOp_def`, `Optimization.reducedOp_apply`,
  `Optimization.subspaceQuadratic`, `Optimization.subspaceQuadratic_def`,
  `Optimization.isSelfAdjoint_reducedOp`, `Optimization.inner_reducedOp_nonneg`,
  `Optimization.isSPD_reducedOp`, `Optimization.subspaceQuadratic_eq`,
  `Optimization.hasGradientAt_subspaceQuadratic`: reduced Galerkin operator `P† A P`, subspace
  quadratic objective, SPD preservation under injective `P`, and exact gradient.
- `Optimization.tfae_isMinOn_subspaceQuadratic`, `Optimization.isMinOn_subspaceQuadratic_iff_eq`,
  `Optimization.isMinOn_subspaceQuadratic_iff_adjoint_residual_eq_zero`,
  `Optimization.isMinOn_subspaceQuadratic_iff_inner_residual_eq_zero`,
  `Optimization.map_eq_of_reducedOp_eq`, `Optimization.map_eq_of_isMinOn_subspaceQuadratic`,
  `Optimization.eq_of_reducedOp_eq`, `Optimization.eq_of_isMinOn_subspaceQuadratic`,
  `Optimization.existsUnique_reducedOp_eq`, `Optimization.existsUnique_isMinOn_subspaceQuadratic`:
  four-way Galerkin optimality equivalence (without assuming injectivity of `P`), unconditional
  uniqueness of the update `P α`, uniqueness of `α` under injectivity, and finite-dimensional
  existence and uniqueness.
- `Optimization.quadraticEnergy_add_eq_of_reducedOp_eq`,
  `Optimization.quadraticEnergy_add_le_of_reducedOp_eq`,
  `Optimization.quadraticEnergy_add_lt_iff_of_reducedOp_eq`,
  `Optimization.quadraticEnergy_add_lt_of_adjoint_residual_ne_zero`,
  `Optimization.quadraticEnergy_add_perturbed_eq`,
  `Optimization.adjoint_linearResidual_perturbed_eq`: monotone energy decrease and exact
  inexact/mixed-precision perturbation identities.
- `Optimization.forall_inner_map_apply_add_eq_zero_iff`,
  `Optimization.existsUnique_conjugate_coeff`,
  `Optimization.inner_grad_residual_add_eq_neg_norm_sq`,
  `Optimization.inner_grad_residual_add_lt_zero_iff`,
  `Optimization.inner_grad_precond_residual_add_eq`,
  `Optimization.inner_grad_precond_residual_add_lt_zero_iff`,
  `Optimization.inner_grad_le_of_quadraticEnergy_residual_nonpos`,
  `Optimization.inner_grad_lt_zero_of_quadraticEnergy_residual_nonpos`:
  `A`-conjugacy characterization, unconditional strict descent for any `β` (exact, steepest
  descent, or inexact), preconditioned strict descent, and inner-outer preconditioning descent.
- `Optimization.isSPD_toEuclideanCLM_of_posDef`, `Optimization.adjoint_toEuclideanCLM`,
  `Optimization.reducedOp_toEuclideanCLM`: finite-dimensional bridge between real matrices
  (`Matrix.PosDef`, `Matrix.toEuclideanLin`) and Hilbert-space operators on `EuclideanSpace ℝ ι`.
- `Optimization.exists_isSPD_subspaceQuadratic_witness`,
  `Optimization.exists_noninjective_reducedOp_not_isSPD_and_nonunique`,
  `Optimization.exists_zero_residual_not_strict_descent`: nontrivial `Fin 2` positive witness and
  sharpness counterexamples.

## References

* Giulia Ferrandi, Michiel E. Hochstenbach, Natasa Krejic, *A harmonic framework for stepsize
  selection in gradient methods*, arXiv:2202.10213 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Optimization

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Quadratic energy and linear residual -/

/-- The quadratic energy functional `Φ(x) = (1 / 2) * ⟪x, A x⟫_ℝ - ⟪x, c⟫_ℝ` associated with an
operator `A : H →L[ℝ] H` and right-hand side `c : H`. -/
noncomputable def quadraticEnergy (A : H →L[ℝ] H) (c x : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ - ⟪x, c⟫_ℝ

/-- Definitional unfolding of `quadraticEnergy`. -/
theorem quadraticEnergy_def (A : H →L[ℝ] H) (c x : H) :
    quadraticEnergy A c x = (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ - ⟪x, c⟫_ℝ :=
  rfl

@[simp, grind =]
theorem quadraticEnergy_zero (A : H →L[ℝ] H) (c : H) :
    quadraticEnergy A c 0 = 0 := by
  simp [quadraticEnergy_def]

/-- The linear residual `r(x) = c - A x` for the linear equation `A x = c`. -/
def linearResidual (A : H →L[ℝ] H) (c x : H) : H :=
  c - A x

/-- Definitional unfolding of `linearResidual`. -/
theorem linearResidual_def (A : H →L[ℝ] H) (c x : H) :
    linearResidual A c x = c - A x :=
  rfl

@[simp, grind =]
theorem linearResidual_zero (A : H →L[ℝ] H) (c : H) :
    linearResidual A c 0 = c := by
  simp [linearResidual_def]

@[simp, grind =]
theorem linearResidual_add (A : H →L[ℝ] H) (c x d : H) :
    linearResidual A c (x + d) = linearResidual A c x - A d := by
  simp only [linearResidual_def, map_add]
  abel

@[simp, grind =]
theorem neg_linearResidual (A : H →L[ℝ] H) (c x : H) :
    -linearResidual A c x = A x - c := by
  simp [linearResidual_def]

@[simp, grind =]
theorem linearResidual_eq_zero_iff (A : H →L[ℝ] H) (c x : H) :
    linearResidual A c x = 0 ↔ A x = c := by
  rw [linearResidual_def, sub_eq_zero, eq_comm]

end InnerProductSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Symmetric positive definite operators -/

/-- A bounded linear operator `A : H →L[ℝ] H` on a real Hilbert space is symmetric positive
definite (SPD) if it is self-adjoint and satisfies `0 < ⟪x, A x⟫_ℝ` for every nonzero `x : H`. -/
def IsSPD (A : H →L[ℝ] H) : Prop :=
  IsSelfAdjoint A ∧ ∀ x : H, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ

/-- Definitional unfolding of `IsSPD`. -/
theorem isSPD_def (A : H →L[ℝ] H) :
    IsSPD A ↔ IsSelfAdjoint A ∧ ∀ x : H, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ :=
  Iff.rfl

/-- An SPD operator is self-adjoint. -/
theorem IsSPD.isSelfAdjoint {A : H →L[ℝ] H} (hA : IsSPD A) : IsSelfAdjoint A :=
  hA.1

/-- An SPD operator has strictly positive quadratic form on every nonzero vector. -/
theorem IsSPD.inner_pos {A : H →L[ℝ] H} (hA : IsSPD A) {x : H} (hx : x ≠ 0) :
    0 < ⟪x, A x⟫_ℝ :=
  hA.2 x hx

/-- An SPD operator has nonnegative quadratic form on every vector. -/
theorem IsSPD.inner_nonneg {A : H →L[ℝ] H} (hA : IsSPD A) (x : H) :
    0 ≤ ⟪x, A x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hA.inner_pos hx).le

/-- Symmetry of the bilinear form `⟪x, A y⟫_ℝ` for an SPD operator `A`. -/
theorem IsSPD.inner_symm {A : H →L[ℝ] H} (hA : IsSPD A) (x y : H) :
    ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hA.isSelfAdjoint.adjoint_eq]

/-- An SPD operator is injective. -/
theorem IsSPD.injective {A : H →L[ℝ] H} (hA : IsSPD A) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hpos := hA.inner_pos hne
  rw [hx, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- For an SPD operator `A`, `⟪x, A x⟫_ℝ = 0` holds if and only if `x = 0`. -/
theorem IsSPD.inner_eq_zero_iff {A : H →L[ℝ] H} (hA : IsSPD A) {x : H} :
    ⟪x, A x⟫_ℝ = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx
  exact (ne_of_gt (hA.inner_pos hx)) h

/-- The identity operator on any real Hilbert space is SPD. -/
@[simp]
theorem isSPD_id : IsSPD (ContinuousLinearMap.id ℝ H) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact ContinuousLinearMap.adjoint_id
  · exact real_inner_self_pos.mpr hx

/-- Exact second-order Taylor expansion of `quadraticEnergy A c` for any self-adjoint bounded
linear operator `A : H →L[ℝ] H`. -/
theorem quadraticEnergy_add {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (c x d : H) :
    quadraticEnergy A c (x + d) =
      quadraticEnergy A c x - ⟪linearResidual A c x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, A d⟫_ℝ := by
  have hsymm1 : ⟪d, A x⟫_ℝ = ⟪x, A d⟫_ℝ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq, real_inner_comm]
  have hsymm2 : ⟪A x, d⟫_ℝ = ⟪x, A d⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]
  simp only [quadraticEnergy_def, linearResidual_def, map_add, inner_add_left, inner_add_right,
    inner_sub_left]
  rw [hsymm1, hsymm2, real_inner_comm c d]
  ring

/-- Exact Fréchet gradient of `quadraticEnergy A c` at `x` for any self-adjoint bounded linear
operator `A : H →L[ℝ] H`: the gradient is `A x - c = - linearResidual A c x`. -/
theorem hasGradientAt_quadraticEnergy {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (c x : H) :
    HasGradientAt (quadraticEnergy A c) (A x - c) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : H ↦ ⟪y, A y⟫_ℝ)
      ((fderivInnerCLM ℝ (x, A x)).comp ((ContinuousLinearMap.id ℝ H).prod A)) x :=
    (hasFDerivAt_id x).inner ℝ A.hasFDerivAt
  have h2 : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ⟪y, A y⟫_ℝ)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, A x)).comp ((ContinuousLinearMap.id ℝ H).prod A))) x :=
    h1.const_mul (1 / 2 : ℝ)
  have h3 : HasFDerivAt (fun y : H ↦ ⟪y, c⟫_ℝ) (InnerProductSpace.toDual ℝ H c) x := by
    have hlin : (fun y : H ↦ ⟪y, c⟫_ℝ) = ⇑(InnerProductSpace.toDual ℝ H c) := by
      ext y
      exact real_inner_comm c y
    rw [hlin]
    exact (InnerProductSpace.toDual ℝ H c).hasFDerivAt
  have hsub := h2.sub h3
  have hderiv : InnerProductSpace.toDual ℝ H (A x - c) =
      (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, A x)).comp ((ContinuousLinearMap.id ℝ H).prod A)) -
        InnerProductSpace.toDual ℝ H c := by
    ext d
    have hsymm : ⟪x, A d⟫_ℝ = ⟪A x, d⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      smul_eq_mul, inner_sub_left]
    rw [hsymm, real_inner_comm d (A x)]
    ring
  rw [hderiv]
  exact hsub

/-- A point `x : H` globally minimizes `quadraticEnergy A c` if and only if `A x = c`, for any
SPD operator `A : H →L[ℝ] H`. -/
theorem isMinOn_quadraticEnergy_iff_eq {A : H →L[ℝ] H} (hA : IsSPD A) (c x : H) :
    IsMinOn (quadraticEnergy A c) Set.univ x ↔ A x = c := by
  refine ⟨fun hmin ↦ ?_, fun hx y _ ↦ ?_⟩
  · set r := linearResidual A c x
    by_contra hne
    have hr : r ≠ 0 := by
      intro hr0
      exact hne ((linearResidual_eq_zero_iff A c x).mp hr0)
    have hrA : 0 < ⟪r, A r⟫_ℝ := hA.inner_pos hr
    have hr2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
    let t : ℝ := ‖r‖ ^ 2 / ⟪r, A r⟫_ℝ
    have hle : quadraticEnergy A c x ≤ quadraticEnergy A c (x + t • r) :=
      hmin (Set.mem_univ _)
    rw [quadraticEnergy_add hA.isSelfAdjoint c x (t • r)] at hle
    have hstep : ⟪r, t • r⟫_ℝ - (1 / 2 : ℝ) * ⟪t • r, A (t • r)⟫_ℝ =
        (‖r‖ ^ 2) ^ 2 / (2 * ⟪r, A r⟫_ℝ) := by
      rw [map_smul, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial, t]
      field_simp [hrA.ne']
      ring
    have hpos : 0 < (‖r‖ ^ 2) ^ 2 / (2 * ⟪r, A r⟫_ℝ) := by positivity
    linarith
  · change quadraticEnergy A c x ≤ quadraticEnergy A c y
    have hstep : y = x + (y - x) := by abel
    rw [hstep, quadraticEnergy_add hA.isSelfAdjoint c x (y - x),
      (linearResidual_eq_zero_iff A c x).mpr hx, inner_zero_left, sub_zero]
    have hnonneg : 0 ≤ ⟪y - x, A (y - x)⟫_ℝ := hA.inner_nonneg (y - x)
    linarith

/-- Global minimizers of `quadraticEnergy A c` are unique when `A` is SPD. -/
theorem eq_of_isMinOn_quadraticEnergy {A : H →L[ℝ] H} (hA : IsSPD A) {c x₁ x₂ : H}
    (hx₁ : IsMinOn (quadraticEnergy A c) Set.univ x₁)
    (hx₂ : IsMinOn (quadraticEnergy A c) Set.univ x₂) :
    x₁ = x₂ := by
  have h1 := (isMinOn_quadraticEnergy_iff_eq hA c x₁).mp hx₁
  have h2 := (isMinOn_quadraticEnergy_iff_eq hA c x₂).mp hx₂
  exact hA.injective (h1.trans h2.symm)

end HilbertSpace

section SubspaceQuadraticDef

variable {H S : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The subspace quadratic objective `α ↦ quadraticEnergy A c (x + P α)` along the affine
subspace `x + range P`. -/
noncomputable def subspaceQuadratic (A : H →L[ℝ] H) (c x : H) (P : S →L[ℝ] H) (α : S) : ℝ :=
  quadraticEnergy A c (x + P α)

/-- Definitional unfolding of `subspaceQuadratic`. -/
theorem subspaceQuadratic_def (A : H →L[ℝ] H) (c x : H) (P : S →L[ℝ] H) (α : S) :
    subspaceQuadratic A c x P α = quadraticEnergy A c (x + P α) :=
  rfl

@[simp, grind =]
theorem subspaceQuadratic_zero (A : H →L[ℝ] H) (c x : H) (P : S →L[ℝ] H) :
    subspaceQuadratic A c x P 0 = quadraticEnergy A c x := by
  simp [subspaceQuadratic_def]

end SubspaceQuadraticDef

section SubspaceMinimization

variable {H S : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-! ### Subspace minimization and reduced Galerkin normal equations -/

/-- The reduced Galerkin operator `P† A P : S →L[ℝ] S` obtained by restricting `A : H →L[ℝ] H`
through a continuous linear map `P : S →L[ℝ] H`. -/
noncomputable def reducedOp (A : H →L[ℝ] H) (P : S →L[ℝ] H) : S →L[ℝ] S :=
  P.adjoint.comp (A.comp P)

/-- Definitional unfolding of `reducedOp`. -/
theorem reducedOp_def (A : H →L[ℝ] H) (P : S →L[ℝ] H) :
    reducedOp A P = P.adjoint.comp (A.comp P) :=
  rfl

@[simp, grind =]
theorem reducedOp_apply (A : H →L[ℝ] H) (P : S →L[ℝ] H) (α : S) :
    reducedOp A P α = P.adjoint (A (P α)) :=
  rfl

/-- Inner product with the reduced operator: `⟪u, (P† A P) v⟫_ℝ = ⟪P u, A (P v)⟫_ℝ`. -/
theorem inner_reducedOp_right (A : H →L[ℝ] H) (P : S →L[ℝ] H) (u v : S) :
    ⟪u, reducedOp A P v⟫_ℝ = ⟪P u, A (P v)⟫_ℝ := by
  rw [reducedOp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The reduced operator `P† A P` is self-adjoint whenever `A` is self-adjoint. -/
theorem isSelfAdjoint_reducedOp {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (P : S →L[ℝ] H) :
    IsSelfAdjoint (reducedOp A P) := by
  rw [reducedOp_def]
  exact hA.adjoint_conj P

/-- The reduced operator `P† A P` is positive semidefinite whenever `A` is SPD. -/
theorem inner_reducedOp_nonneg {A : H →L[ℝ] H} (hA : IsSPD A) (P : S →L[ℝ] H) (y : S) :
    0 ≤ ⟪y, reducedOp A P y⟫_ℝ := by
  rw [inner_reducedOp_right]
  exact hA.inner_nonneg (P y)

/-- Injectivity of `P` preserves positive definiteness: if `P` is injective and `A` is SPD, then
`reducedOp A P` is SPD. -/
theorem isSPD_reducedOp {A : H →L[ℝ] H} {P : S →L[ℝ] H}
    (hP : Function.Injective P) (hA : IsSPD A) :
    IsSPD (reducedOp A P) := by
  refine ⟨isSelfAdjoint_reducedOp hA.isSelfAdjoint P, fun y hy ↦ ?_⟩
  rw [inner_reducedOp_right]
  exact hA.inner_pos (fun hPy ↦ hy (hP (hPy.trans (map_zero P).symm)))

/-- Exact quadratic expansion of `subspaceQuadratic A c x P α` in terms of the reduced operator
`reducedOp A P` and projected residual `P† (linearResidual A c x)`. -/
theorem subspaceQuadratic_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (c x : H) (P : S →L[ℝ] H) (α : S) :
    subspaceQuadratic A c x P α =
      quadraticEnergy A c x - ⟪P.adjoint (linearResidual A c x), α⟫_ℝ +
        (1 / 2 : ℝ) * ⟪α, reducedOp A P α⟫_ℝ := by
  rw [subspaceQuadratic_def, quadraticEnergy_add hA c x (P α),
    ContinuousLinearMap.adjoint_inner_left, inner_reducedOp_right]

/-- Exact Fréchet gradient of `subspaceQuadratic A c x P` at `α`:
`∇_α Φ(x + P α) = P† A P α - P† (c - A x)`. -/
theorem hasGradientAt_subspaceQuadratic {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (c x : H) (P : S →L[ℝ] H) (α : S) :
    HasGradientAt (subspaceQuadratic A c x P)
      (reducedOp A P α - P.adjoint (linearResidual A c x)) α := by
  have hfun : subspaceQuadratic A c x P =
      fun β : S ↦ quadraticEnergy A c x +
        quadraticEnergy (reducedOp A P) (P.adjoint (linearResidual A c x)) β := by
    ext β
    rw [subspaceQuadratic_eq hA c x P β,
      quadraticEnergy_def (reducedOp A P) (P.adjoint (linearResidual A c x)) β,
      real_inner_comm β (P.adjoint (linearResidual A c x))]
    ring
  rw [hfun]
  have hgrad := hasGradientAt_quadraticEnergy (isSelfAdjoint_reducedOp hA P)
    (P.adjoint (linearResidual A c x)) α
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad ⊢
  exact hgrad.const_add (quadraticEnergy A c x)

/-- Four-way Galerkin optimality equivalence for `subspaceQuadratic A c x P`, valid without
assuming injectivity of `P`:
1. `α` globally minimizes `subspaceQuadratic A c x P`,
2. `α` solves the reduced normal equation `P† A P α = P† r(x)`,
3. the updated residual satisfies `P† r(x + P α) = 0`,
4. Galerkin orthogonality: `⟪P u, r(x + P α)⟫_ℝ = 0` for all `u : S`. -/
theorem tfae_isMinOn_subspaceQuadratic {A : H →L[ℝ] H} (hA : IsSPD A)
    (c x : H) (P : S →L[ℝ] H) (α : S) :
    List.TFAE
      [ IsMinOn (subspaceQuadratic A c x P) Set.univ α,
        reducedOp A P α = P.adjoint (linearResidual A c x),
        P.adjoint (linearResidual A c (x + P α)) = 0,
        ∀ u : S, ⟪P u, linearResidual A c (x + P α)⟫_ℝ = 0 ] := by
  tfae_have 1 → 4 := by
    intro hmin u
    set r₁ := linearResidual A c (x + P α)
    by_contra hne
    have hle : ∀ t : ℝ, quadraticEnergy A c (x + P α) ≤
        quadraticEnergy A c (x + P (α + t • u)) := fun t ↦ hmin (Set.mem_univ _)
    by_cases hPu : P u = 0
    · rw [hPu, inner_zero_left] at hne
      exact hne rfl
    · have hposA : 0 < ⟪P u, A (P u)⟫_ℝ := hA.inner_pos hPu
      let t : ℝ := ⟪P u, r₁⟫_ℝ / ⟪P u, A (P u)⟫_ℝ
      have ht := hle t
      have harg : x + P (α + t • u) = (x + P α) + t • P u := by
        rw [map_add, map_smul, add_assoc]
      rw [harg, quadraticEnergy_add hA.isSelfAdjoint c (x + P α) (t • P u)] at ht
      have hcomm : ⟪r₁, P u⟫_ℝ = ⟪P u, r₁⟫_ℝ := real_inner_comm (P u) r₁
      have hquad : ⟪r₁, t • P u⟫_ℝ - (1 / 2 : ℝ) * ⟪t • P u, A (t • P u)⟫_ℝ =
          (⟪P u, r₁⟫_ℝ) ^ 2 / (2 * ⟪P u, A (P u)⟫_ℝ) := by
        rw [map_smul, inner_smul_right, inner_smul_left, inner_smul_right, hcomm]
        simp only [conj_trivial, t]
        field_simp [hposA.ne']
        ring
      have hsq : 0 < (⟪P u, r₁⟫_ℝ) ^ 2 / (2 * ⟪P u, A (P u)⟫_ℝ) := by
        exact div_pos (sq_pos_of_ne_zero hne) (by linarith)
      linarith
  tfae_have 4 → 3 := by
    intro horth
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact horth u
  tfae_have 3 → 2 := by
    intro hzero
    rw [linearResidual_add, map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  tfae_have 2 → 1 := by
    intro hnorm β _
    have hdiff : x + P β = (x + P α) + P (β - α) := by
      rw [map_sub]
      abel
    change quadraticEnergy A c (x + P α) ≤ quadraticEnergy A c (x + P β)
    rw [hdiff, quadraticEnergy_add hA.isSelfAdjoint c (x + P α) (P (β - α))]
    have horth : ⟪linearResidual A c (x + P α), P (β - α)⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, linearResidual_add, map_sub]
      change ⟪P.adjoint (linearResidual A c x) - reducedOp A P α, β - α⟫_ℝ = 0
      rw [hnorm, sub_self, inner_zero_left]
    rw [horth, sub_zero]
    have hnonneg : 0 ≤ ⟪P (β - α), A (P (β - α))⟫_ℝ := hA.inner_nonneg (P (β - α))
    linarith
  tfae_finish

/-- `α` globally minimizes `subspaceQuadratic A c x P` if and only if it solves the reduced
normal equation `reducedOp A P α = P† (linearResidual A c x)`. -/
theorem isMinOn_subspaceQuadratic_iff_eq {A : H →L[ℝ] H} (hA : IsSPD A)
    (c x : H) (P : S →L[ℝ] H) (α : S) :
    IsMinOn (subspaceQuadratic A c x P) Set.univ α ↔
      reducedOp A P α = P.adjoint (linearResidual A c x) :=
  (tfae_isMinOn_subspaceQuadratic hA c x P α).out 1 2

/-- `α` globally minimizes `subspaceQuadratic A c x P` if and only if
`P† (linearResidual A c (x + P α)) = 0`. -/
theorem isMinOn_subspaceQuadratic_iff_adjoint_residual_eq_zero {A : H →L[ℝ] H} (hA : IsSPD A)
    (c x : H) (P : S →L[ℝ] H) (α : S) :
    IsMinOn (subspaceQuadratic A c x P) Set.univ α ↔
      P.adjoint (linearResidual A c (x + P α)) = 0 :=
  (tfae_isMinOn_subspaceQuadratic hA c x P α).out 1 3

/-- `α` globally minimizes `subspaceQuadratic A c x P` if and only if the updated residual
`linearResidual A c (x + P α)` is orthogonal to the range of `P`. -/
theorem isMinOn_subspaceQuadratic_iff_inner_residual_eq_zero {A : H →L[ℝ] H} (hA : IsSPD A)
    (c x : H) (P : S →L[ℝ] H) (α : S) :
    IsMinOn (subspaceQuadratic A c x P) Set.univ α ↔
      ∀ u : S, ⟪P u, linearResidual A c (x + P α)⟫_ℝ = 0 :=
  (tfae_isMinOn_subspaceQuadratic hA c x P α).out 1 4

/-- Unconditional uniqueness of the subspace update `P α`: any two solutions `α₁, α₂` of the
reduced normal equation produce the exact same step `P α₁ = P α₂`, even when `P` is not
injective. -/
theorem map_eq_of_reducedOp_eq {A : H →L[ℝ] H} (hA : IsSPD A)
    {c x : H} {P : S →L[ℝ] H} {α₁ α₂ : S}
    (h₁ : reducedOp A P α₁ = P.adjoint (linearResidual A c x))
    (h₂ : reducedOp A P α₂ = P.adjoint (linearResidual A c x)) :
    P α₁ = P α₂ := by
  have hsub : reducedOp A P (α₁ - α₂) = 0 := by
    rw [map_sub, h₁, h₂, sub_self]
  have hinner : ⟪P (α₁ - α₂), A (P (α₁ - α₂))⟫_ℝ = 0 := by
    rw [← inner_reducedOp_right, hsub, inner_zero_right]
  have hzero : P (α₁ - α₂) = 0 := hA.inner_eq_zero_iff.mp hinner
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-- Unconditional uniqueness of the subspace update `P α` for global minimizers of
`subspaceQuadratic A c x P`. -/
theorem map_eq_of_isMinOn_subspaceQuadratic {A : H →L[ℝ] H} (hA : IsSPD A)
    {c x : H} {P : S →L[ℝ] H} {α₁ α₂ : S}
    (h₁ : IsMinOn (subspaceQuadratic A c x P) Set.univ α₁)
    (h₂ : IsMinOn (subspaceQuadratic A c x P) Set.univ α₂) :
    P α₁ = P α₂ :=
  map_eq_of_reducedOp_eq hA
    ((isMinOn_subspaceQuadratic_iff_eq hA c x P α₁).mp h₁)
    ((isMinOn_subspaceQuadratic_iff_eq hA c x P α₂).mp h₂)

/-- When `P` is injective and `A` is SPD, the reduced normal equation has at most one solution. -/
theorem eq_of_reducedOp_eq {A : H →L[ℝ] H} (hA : IsSPD A)
    {P : S →L[ℝ] H} (hP : Function.Injective P) {c x : H} {α₁ α₂ : S}
    (h₁ : reducedOp A P α₁ = P.adjoint (linearResidual A c x))
    (h₂ : reducedOp A P α₂ = P.adjoint (linearResidual A c x)) :
    α₁ = α₂ :=
  hP (map_eq_of_reducedOp_eq hA h₁ h₂)

/-- When `P` is injective and `A` is SPD, `subspaceQuadratic A c x P` has at most one global
minimizer. -/
theorem eq_of_isMinOn_subspaceQuadratic {A : H →L[ℝ] H} (hA : IsSPD A)
    {P : S →L[ℝ] H} (hP : Function.Injective P) {c x : H} {α₁ α₂ : S}
    (h₁ : IsMinOn (subspaceQuadratic A c x P) Set.univ α₁)
    (h₂ : IsMinOn (subspaceQuadratic A c x P) Set.univ α₂) :
    α₁ = α₂ :=
  hP (map_eq_of_isMinOn_subspaceQuadratic hA h₁ h₂)

/-- In finite dimension, every injective `P : S →L[ℝ] H` and SPD operator `A : H →L[ℝ] H` admit
a unique solution `α : S` to `reducedOp A P α = b` for any right-hand side `b : S`. -/
theorem existsUnique_reducedOp_eq [FiniteDimensional ℝ S] {A : H →L[ℝ] H} (hA : IsSPD A)
    {P : S →L[ℝ] H} (hP : Function.Injective P) (b : S) :
    ∃! α : S, reducedOp A P α = b := by
  have hredSPD : IsSPD (reducedOp A P) := isSPD_reducedOp hP hA
  have hinj : Function.Injective (reducedOp A P).toLinearMap := hredSPD.injective
  have hsurj : Function.Surjective (reducedOp A P).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨α, hα⟩ := hsurj b
  exact ⟨α, hα, fun β hβ ↦ hredSPD.injective (hβ.trans hα.symm)⟩

/-- In finite dimension, when `P : S →L[ℝ] H` is injective and `A : H →L[ℝ] H` is SPD,
`subspaceQuadratic A c x P` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_subspaceQuadratic [FiniteDimensional ℝ S] {A : H →L[ℝ] H}
    (hA : IsSPD A) {P : S →L[ℝ] H} (hP : Function.Injective P) (c x : H) :
    ∃! α : S, IsMinOn (subspaceQuadratic A c x P) Set.univ α := by
  obtain ⟨α, hα, huniq⟩ := existsUnique_reducedOp_eq hA hP (P.adjoint (linearResidual A c x))
  refine ⟨α, (isMinOn_subspaceQuadratic_iff_eq hA c x P α).mpr hα, fun β hβ ↦ ?_⟩
  exact huniq β ((isMinOn_subspaceQuadratic_iff_eq hA c x P β).mp hβ)

/-! ### Monotone energy decrease and inexact/mixed-precision perturbation stability -/

/-- Exact energy drop formula for any exact solution `α` of the reduced normal equation:
`Φ(x + P α) = Φ(x) - (1 / 2) * ⟪α, P† A P α⟫_ℝ`. -/
theorem quadraticEnergy_add_eq_of_reducedOp_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {c x : H} {P : S →L[ℝ] H} {α : S}
    (hα : reducedOp A P α = P.adjoint (linearResidual A c x)) :
    quadraticEnergy A c (x + P α) =
      quadraticEnergy A c x - (1 / 2 : ℝ) * ⟪α, reducedOp A P α⟫_ℝ := by
  have hsub := subspaceQuadratic_eq hA c x P α
  rw [subspaceQuadratic_def, ← hα, real_inner_comm] at hsub
  linarith

/-- Monotone energy decrease for any exact solution of the reduced normal equation when `A` is
SPD. -/
theorem quadraticEnergy_add_le_of_reducedOp_eq {A : H →L[ℝ] H} (hA : IsSPD A)
    {c x : H} {P : S →L[ℝ] H} {α : S}
    (hα : reducedOp A P α = P.adjoint (linearResidual A c x)) :
    quadraticEnergy A c (x + P α) ≤ quadraticEnergy A c x := by
  rw [quadraticEnergy_add_eq_of_reducedOp_eq hA.isSelfAdjoint hα]
  have hnonneg := inner_reducedOp_nonneg hA P α
  linarith

/-- Strict energy decrease characterization for an exact solution of the reduced normal
equation: `Φ(x + P α) < Φ(x)` if and only if `P α ≠ 0`. -/
theorem quadraticEnergy_add_lt_iff_of_reducedOp_eq {A : H →L[ℝ] H} (hA : IsSPD A)
    {c x : H} {P : S →L[ℝ] H} {α : S}
    (hα : reducedOp A P α = P.adjoint (linearResidual A c x)) :
    quadraticEnergy A c (x + P α) < quadraticEnergy A c x ↔ P α ≠ 0 := by
  rw [quadraticEnergy_add_eq_of_reducedOp_eq hA.isSelfAdjoint hα, inner_reducedOp_right]
  refine ⟨fun hlt hPy ↦ ?_, fun hne ↦ ?_⟩
  · rw [hPy, inner_zero_left] at hlt
    linarith
  · have hpos := hA.inner_pos hne
    linarith

/-- If the projected residual `P† r(x)` is nonzero, any exact solution of the reduced normal
equation achieves strict energy decrease `Φ(x + P α) < Φ(x)`. -/
theorem quadraticEnergy_add_lt_of_adjoint_residual_ne_zero {A : H →L[ℝ] H} (hA : IsSPD A)
    {c x : H} {P : S →L[ℝ] H} {α : S}
    (hα : reducedOp A P α = P.adjoint (linearResidual A c x))
    (hr : P.adjoint (linearResidual A c x) ≠ 0) :
    quadraticEnergy A c (x + P α) < quadraticEnergy A c x := by
  rw [quadraticEnergy_add_lt_iff_of_reducedOp_eq hA hα]
  intro hPa
  apply hr
  rw [← hα, reducedOp_apply, hPa, map_zero, map_zero]

/-- Exact perturbation energy identity for any inexact/mixed-precision iterate `α_tilde : S`
compared to an exact reduced solution `α`:
`Φ(x + P α_tilde) = Φ(x + P α) + (1 / 2) * ⟪α_tilde - α, P† A P (α_tilde - α)⟫_ℝ`. -/
theorem quadraticEnergy_add_perturbed_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {c x : H} {P : S →L[ℝ] H} {α : S}
    (hα : reducedOp A P α = P.adjoint (linearResidual A c x)) (α_tilde : S) :
    quadraticEnergy A c (x + P α_tilde) =
      quadraticEnergy A c (x + P α) +
        (1 / 2 : ℝ) * ⟪α_tilde - α, reducedOp A P (α_tilde - α)⟫_ℝ := by
  have harg : x + P α_tilde = (x + P α) + P (α_tilde - α) := by
    rw [map_sub]
    abel
  rw [harg, quadraticEnergy_add hA c (x + P α) (P (α_tilde - α)), inner_reducedOp_right]
  have horth : ⟪linearResidual A c (x + P α), P (α_tilde - α)⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, linearResidual_add, map_sub]
    change ⟪P.adjoint (linearResidual A c x) - reducedOp A P α, α_tilde - α⟫_ℝ = 0
    rw [hα, sub_self, inner_zero_left]
  rw [horth, sub_zero]

/-- Exact projected residual loss under an inexact/mixed-precision perturbation `α_tilde - α`:
`P† r(x + P α_tilde) = - P† A P (α_tilde - α)`. -/
theorem adjoint_linearResidual_perturbed_eq {A : H →L[ℝ] H}
    {c x : H} {P : S →L[ℝ] H} {α : S}
    (hα : reducedOp A P α = P.adjoint (linearResidual A c x)) (α_tilde : S) :
    P.adjoint (linearResidual A c (x + P α_tilde)) = -reducedOp A P (α_tilde - α) := by
  rw [linearResidual_add, map_sub, map_sub, ← reducedOp_apply, hα]
  abel

/-! ### Subspace conjugate directions, strict descent, and preconditioning -/

/-- `A`-conjugacy characterization: the direction `r_next + P β` is `A`-orthogonal to the range
of `P` if and only if `β` solves `P† A P β = - P† A r_next`. -/
theorem forall_inner_map_apply_add_eq_zero_iff (A : H →L[ℝ] H) (P : S →L[ℝ] H)
    (r_next : H) (β : S) :
    (∀ u : S, ⟪P u, A (r_next + P β)⟫_ℝ = 0) ↔
      reducedOp A P β = -P.adjoint (A r_next) := by
  refine ⟨fun h ↦ ?_, fun h u ↦ ?_⟩
  · apply ext_inner_left ℝ
    intro u
    rw [inner_reducedOp_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    have hu := h u
    rw [map_add, inner_add_right] at hu
    linarith
  · rw [map_add, inner_add_right, ← inner_reducedOp_right, h, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right]
    ring

/-- In finite dimension, when `P : S →L[ℝ] H` is injective and `A : H →L[ℝ] H` is SPD, there
exists a unique coefficient `β : S` making `r_next + P β` `A`-orthogonal to `range P`. -/
theorem existsUnique_conjugate_coeff [FiniteDimensional ℝ S] {A : H →L[ℝ] H} (hA : IsSPD A)
    {P : S →L[ℝ] H} (hP : Function.Injective P) (r_next : H) :
    ∃! β : S, ∀ u : S, ⟪P u, A (r_next + P β)⟫_ℝ = 0 := by
  simp_rw [forall_inner_map_apply_add_eq_zero_iff]
  exact existsUnique_reducedOp_eq hA hP (-P.adjoint (A r_next))

/-- Exact directional derivative identity for subspace gradient/conjugate directions: whenever
Galerkin orthogonality `P† r(x_next) = 0` holds, for EVERY `β : S` (exact conjugate gradient,
steepest descent `β = 0`, or an inexact/single-precision perturbation `β̃`),
`⟪A x_next - c, r(x_next) + P β⟫_ℝ = - ‖r(x_next)‖ ^ 2`. -/
theorem inner_grad_residual_add_eq_neg_norm_sq {A : H →L[ℝ] H} {c x_next : H}
    {P : S →L[ℝ] H} (horth : P.adjoint (linearResidual A c x_next) = 0) (β : S) :
    ⟪A x_next - c, linearResidual A c x_next + P β⟫_ℝ = -‖linearResidual A c x_next‖ ^ 2 := by
  have hgrad : A x_next - c = -linearResidual A c x_next := by
    simp [linearResidual_def]
  rw [hgrad, inner_add_right, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_left, horth, inner_zero_left]
  ring

/-- Strict descent characterization for any subspace conjugate or perturbed direction `r + P β`:
under Galerkin orthogonality `P† r(x_next) = 0`, `r(x_next) + P β` is a strict descent direction
for `quadraticEnergy A c` at `x_next` if and only if `r(x_next) ≠ 0`. -/
theorem inner_grad_residual_add_lt_zero_iff {A : H →L[ℝ] H} {c x_next : H}
    {P : S →L[ℝ] H} (horth : P.adjoint (linearResidual A c x_next) = 0) (β : S) :
    ⟪A x_next - c, linearResidual A c x_next + P β⟫_ℝ < 0 ↔
      linearResidual A c x_next ≠ 0 := by
  rw [inner_grad_residual_add_eq_neg_norm_sq horth β]
  refine ⟨fun hlt hzero ↦ ?_, fun hne ↦ ?_⟩
  · rw [hzero, norm_zero] at hlt
    norm_num at hlt
  · have hpos : 0 < ‖linearResidual A c x_next‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith

/-- Preconditioned directional derivative identity: under Galerkin orthogonality
`P† r(x_next) = 0`, for any bounded linear preconditioner `M : H →L[ℝ] H` and any `β : S`,
`⟪A x_next - c, M r(x_next) + P β⟫_ℝ = - ⟪r(x_next), M r(x_next)⟫_ℝ`. -/
theorem inner_grad_precond_residual_add_eq {A M : H →L[ℝ] H} {c x_next : H}
    {P : S →L[ℝ] H} (horth : P.adjoint (linearResidual A c x_next) = 0) (β : S) :
    ⟪A x_next - c, M (linearResidual A c x_next) + P β⟫_ℝ =
      -⟪linearResidual A c x_next, M (linearResidual A c x_next)⟫_ℝ := by
  have hgrad : A x_next - c = -linearResidual A c x_next := by
    simp [linearResidual_def]
  have hPzero : ⟪linearResidual A c x_next, P β⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left P β (linearResidual A c x_next), horth,
      inner_zero_left]
  rw [hgrad, inner_add_right, inner_neg_left, inner_neg_left, hPzero]
  ring

/-- Preconditioned strict descent characterization: for any SPD preconditioner `M` and any `β`,
under Galerkin orthogonality `P† r(x_next) = 0`, `M r(x_next) + P β` is a strict descent
direction if and only if `r(x_next) ≠ 0`. -/
theorem inner_grad_precond_residual_add_lt_zero_iff {A M : H →L[ℝ] H} (hM : IsSPD M)
    {c x_next : H} {P : S →L[ℝ] H}
    (horth : P.adjoint (linearResidual A c x_next) = 0) (β : S) :
    ⟪A x_next - c, M (linearResidual A c x_next) + P β⟫_ℝ < 0 ↔
      linearResidual A c x_next ≠ 0 := by
  rw [inner_grad_precond_residual_add_eq horth β]
  refine ⟨fun hlt hzero ↦ ?_, fun hne ↦ ?_⟩
  · rw [hzero, inner_zero_left] at hlt
    linarith
  · have hpos := hM.inner_pos hne
    linarith

end SubspaceMinimization

section InnerOuterDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-outer preconditioning descent inequality: if an approximate inner solve `z` for the
residual system `A z = r(x)` achieves nonpositive inner quadratic energy
`quadraticEnergy A (r(x)) z ≤ 0` (as guaranteed by any monotone step from `z₀ = 0`), then
`⟪A x - c, z⟫_ℝ ≤ - (1 / 2) * ⟪z, A z⟫_ℝ`. -/
theorem inner_grad_le_of_quadraticEnergy_residual_nonpos {A : H →L[ℝ] H} {c x z : H}
    (hz : quadraticEnergy A (linearResidual A c x) z ≤ 0) :
    ⟪A x - c, z⟫_ℝ ≤ -(1 / 2 : ℝ) * ⟪z, A z⟫_ℝ := by
  rw [quadraticEnergy_def] at hz
  have hgrad : ⟪A x - c, z⟫_ℝ = -⟪z, linearResidual A c x⟫_ℝ := by
    rw [← neg_linearResidual, inner_neg_left, real_inner_comm]
  linarith

/-- Inner-outer preconditioning strict descent: if `A` is SPD and `z ≠ 0` has nonpositive inner
quadratic energy `quadraticEnergy A (r(x)) z ≤ 0`, then `z` is a strict descent direction for
`quadraticEnergy A c` at `x`. -/
theorem inner_grad_lt_zero_of_quadraticEnergy_residual_nonpos [CompleteSpace H]
    {A : H →L[ℝ] H} (hA : IsSPD A)
    {c x z : H} (hz : quadraticEnergy A (linearResidual A c x) z ≤ 0) (hne : z ≠ 0) :
    ⟪A x - c, z⟫_ℝ < 0 := by
  have hle := inner_grad_le_of_quadraticEnergy_residual_nonpos hz
  have hpos := hA.inner_pos hne
  linarith

end InnerOuterDescent

section EuclideanMatrixBridge

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A real positive definite matrix `A : Matrix ι ι ℝ` induces an SPD bounded linear operator
`A.toEuclideanLin.toContinuousLinearMap` on `EuclideanSpace ℝ ι`. -/
theorem isSPD_toEuclideanCLM_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    IsSPD A.toEuclideanLin.toContinuousLinearMap := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    change A.toEuclideanLin.IsSymmetric
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  · have hx' : (x : ι → ℝ) ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact congr_fun h0 i
    have hpos : 0 < star (x : ι → ℝ) ⬝ᵥ A *ᵥ (x : ι → ℝ) := hA.dotProduct_mulVec_pos hx'
    have hinner : ⟪x, A.toEuclideanLin.toContinuousLinearMap x⟫_ℝ =
        star (x : ι → ℝ) ⬝ᵥ A *ᵥ (x : ι → ℝ) := by
      simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        mul_comm]
    rwa [hinner]

/-- The Hilbert-space adjoint of `P.toEuclideanLin.toContinuousLinearMap` for a real matrix
`P : Matrix ι κ ℝ` is `(Pᵀ).toEuclideanLin.toContinuousLinearMap`. -/
theorem adjoint_toEuclideanCLM (P : Matrix ι κ ℝ) :
    P.toEuclideanLin.toContinuousLinearMap.adjoint =
      (Pᵀ).toEuclideanLin.toContinuousLinearMap := by
  apply ContinuousLinearMap.coe_injective
  change (P.toEuclideanLin.toContinuousLinearMap.adjoint :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) = (Pᵀ).toEuclideanLin
  rw [← LinearMap.adjoint_eq_toCLM_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For real matrices `A : Matrix ι ι ℝ` and `P : Matrix ι κ ℝ`, the reduced operator
`reducedOp A.toEuclideanLin.toContinuousLinearMap P.toEuclideanLin.toContinuousLinearMap` equals
`(Pᵀ * A * P).toEuclideanLin.toContinuousLinearMap`. -/
theorem reducedOp_toEuclideanCLM (A : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) :
    reducedOp A.toEuclideanLin.toContinuousLinearMap P.toEuclideanLin.toContinuousLinearMap =
      (Pᵀ * A * P).toEuclideanLin.toContinuousLinearMap := by
  rw [reducedOp_def, adjoint_toEuclideanCLM]
  ext x i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

end EuclideanMatrixBridge

section Witnesses

/-- Non-diagonal `2 × 2` SPD matrix `[[2, 1], [1, 2]]` used in nontrivial finite-dimensional
witnesses. -/
private def witnessMatrixSPD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private theorem witnessMatrixSPD_posDef : witnessMatrixSPD.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessMatrixSPD]
  · have hval : star x ⬝ᵥ witnessMatrixSPD *ᵥ x =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        witnessMatrixSPD, Matrix.of_apply]
      norm_num
      ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- Nonzero rank-1 `2 × 2` matrix `[[1, 1], [0, 0]]` witnessing failure of injectivity. -/
private def witnessMatrixRankOne : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)`: there exist a non-diagonal SPD
operator `A`, an injective subspace map `P` from `EuclideanSpace ℝ (Fin 1)` to
`EuclideanSpace ℝ (Fin 2)`, a right-hand side `c`, an initial iterate `x`, and a nonzero unique
subspace minimizer `α` achieving strict energy decrease. -/
theorem exists_isSPD_subspaceQuadratic_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (P : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c x : EuclideanSpace ℝ (Fin 2)) (α : EuclideanSpace ℝ (Fin 1)),
      IsSPD A ∧ Function.Injective P ∧ IsSPD (reducedOp A P) ∧
      α ≠ 0 ∧ IsMinOn (subspaceQuadratic A c x P) Set.univ α ∧
      quadraticEnergy A c (x + P α) < quadraticEnergy A c x := by
  let A := witnessMatrixSPD.toEuclideanLin.toContinuousLinearMap
  let Pmat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let P := Pmat.toEuclideanLin.toContinuousLinearMap
  let c : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 2 else 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  have hA : IsSPD A := isSPD_toEuclideanCLM_of_posDef witnessMatrixSPD_posDef
  have hP : Function.Injective P := by
    intro u v huv
    ext i
    fin_cases i
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) huv
    simpa [P, Pmat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using h0
  have hred : IsSPD (reducedOp A P) := isSPD_reducedOp hP hA
  obtain ⟨α, hαmin, _⟩ := existsUnique_isMinOn_subspaceQuadratic hA hP c x
  have hnorm : reducedOp A P α = P.adjoint (linearResidual A c x) :=
    (isMinOn_subspaceQuadratic_iff_eq hA c x P α).mp hαmin
  have hrne : P.adjoint (linearResidual A c x) ≠ 0 := by
    intro h0
    have hval := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
    rw [adjoint_toEuclideanCLM] at hval
    simp [Pmat, linearResidual_def, x, c, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct] at hval
  have hαne : α ≠ 0 := by
    intro hα0
    apply hrne
    rw [← hnorm, hα0, map_zero]
  have hlt := quadraticEnergy_add_lt_of_adjoint_residual_ne_zero hA hnorm hrne
  exact ⟨A, P, c, x, α, hA, hP, hred, hαne, hαmin, hlt⟩

/-- Sharpness counterexample #1 (dropping injectivity of `P`): on `EuclideanSpace ℝ (Fin 2)`,
there exist an SPD operator `A`, a nonzero non-injective `P`, and `c, x` such that
`reducedOp A P` is NOT SPD and `subspaceQuadratic A c x P` admits two distinct global
minimizers `α₁ ≠ α₂`. -/
theorem exists_noninjective_reducedOp_not_isSPD_and_nonunique :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c x α₁ α₂ : EuclideanSpace ℝ (Fin 2)),
      IsSPD A ∧ P ≠ 0 ∧ ¬IsSPD (reducedOp A P) ∧
      α₁ ≠ α₂ ∧
      IsMinOn (subspaceQuadratic A c x P) Set.univ α₁ ∧
      IsMinOn (subspaceQuadratic A c x P) Set.univ α₂ := by
  let A := witnessMatrixSPD.toEuclideanLin.toContinuousLinearMap
  let P := witnessMatrixRankOne.toEuclideanLin.toContinuousLinearMap
  let c : EuclideanSpace ℝ (Fin 2) := 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let α₁ : EuclideanSpace ℝ (Fin 2) := 0
  let α₂ : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 1 else -1
  have hA : IsSPD A := isSPD_toEuclideanCLM_of_posDef witnessMatrixSPD_posDef
  have hPne : P ≠ 0 := by
    intro hP0
    let e0 : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 1 else 0
    have h0 := congr_arg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (T e0) 0) hP0
    simp only [P, witnessMatrixRankOne, e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      LinearMap.coe_toContinuousLinearMap', WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply] at h0
    norm_num at h0
  have hPα₂ : P α₂ = 0 := by
    ext i
    fin_cases i <;>
      simp only [P, witnessMatrixRankOne, α₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        LinearMap.coe_toContinuousLinearMap', PiLp.zero_apply, WithLp.equiv_symm_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] <;>
      norm_num
  have hne : α₁ ≠ α₂ := by
    intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [α₁, α₂] at h0
  have hnotSPD : ¬IsSPD (reducedOp A P) := by
    intro hred
    have hpos := hred.inner_pos (Ne.symm hne)
    rw [inner_reducedOp_right, hPα₂, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hmin1 : IsMinOn (subspaceQuadratic A c x P) Set.univ α₁ := by
    rw [isMinOn_subspaceQuadratic_iff_eq hA c x P α₁]
    simp [α₁, linearResidual_def, c, x]
  have hmin2 : IsMinOn (subspaceQuadratic A c x P) Set.univ α₂ := by
    rw [isMinOn_subspaceQuadratic_iff_eq hA c x P α₂]
    simp [reducedOp_apply, hPα₂, linearResidual_def, c, x]
  exact ⟨A, P, c, x, α₁, α₂, hA, hPne, hnotSPD, hne, hmin1, hmin2⟩

/-- Sharpness counterexample #2 (dropping nonzero residual): at an exact solution `r(x) = 0` on
`EuclideanSpace ℝ (Fin 2)`, Galerkin orthogonality holds trivially, yet for every `β` the
directional derivative `⟪A x - c, r(x) + P β⟫_ℝ` equals `0` and is NOT strictly negative. -/
theorem exists_zero_residual_not_strict_descent :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c x : EuclideanSpace ℝ (Fin 2)),
      IsSPD A ∧ P.adjoint (linearResidual A c x) = 0 ∧
      ∀ β : EuclideanSpace ℝ (Fin 2),
        ⟪A x - c, linearResidual A c x + P β⟫_ℝ = 0 ∧
        ¬(⟪A x - c, linearResidual A c x + P β⟫_ℝ < 0) := by
  let A := witnessMatrixSPD.toEuclideanLin.toContinuousLinearMap
  let P := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let x : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 1 else 0
  let c : EuclideanSpace ℝ (Fin 2) := A x
  have hA : IsSPD A := isSPD_toEuclideanCLM_of_posDef witnessMatrixSPD_posDef
  have hr : linearResidual A c x = 0 := by
    simp [linearResidual_def, c]
  have horth : P.adjoint (linearResidual A c x) = 0 := by
    rw [hr, map_zero]
  refine ⟨A, P, c, x, hA, horth, fun β ↦ ?_⟩
  have hval : ⟪A x - c, linearResidual A c x + P β⟫_ℝ = 0 := by
    calc
      ⟪A x - c, linearResidual A c x + P β⟫_ℝ = -‖linearResidual A c x‖ ^ 2 :=
        inner_grad_residual_add_eq_neg_norm_sq horth β
      _ = 0 := by
        rw [hr, norm_zero]
        norm_num
  exact ⟨hval, by linarith⟩

end Witnesses

end Optimization
