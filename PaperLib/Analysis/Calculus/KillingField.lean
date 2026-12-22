/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Hessian

/-!
# Skew-Symmetric Operators, Poincaré Convex Potentials, Killing Rigidity, and Strong Monotonicity

This module develops coordinate-free differential calculus and operator characterizations on real
inner product spaces and Hilbert spaces:

1. **Skew-symmetric continuous linear operators**:
   `IsSkewSymmetricOp` for `S : H →L[ℝ] H` (`∀ u v, ⟪S u, v⟫_ℝ + ⟪u, S v⟫_ℝ = 0`), closure under
   negation, addition, subtraction, and scalar multiplication, diagonal vanishing
   `IsSkewSymmetricOp.inner_self_eq_zero`, and the Euclidean matrix equivalence
   `Matrix.isSkewSymmetricOp_toEuclideanCLM_iff`.
2. **Poincaré convex potential for $C^1$ fields with symmetric PSD Jacobian**:
   `exists_contDiff_two_hasGradientAt_of_isSymmetric` and
   `exists_convexOn_contDiff_two_hasGradientAt_of_isSymmetric` on an arbitrary real Hilbert space
   (no finite-dimensionality assumption), integrating a $C^1$ field `F` with symmetric
   (respectively symmetric positive-semidefinite) Jacobian to a $C^2$ (respectively globally convex
   $C^2$) scalar potential `Ψ` with `HasGradientAt Ψ (F x) x`.
3. **Killing / skew-symmetric Jacobian affine rigidity**:
   `sndFDeriv_eq_zero_of_isSkewSymmetricOp`, `exists_isSkewSymmetricOp_affine_of_contDiff_two`, and
   `exists_skewMatrix_affine_of_contDiff_two` on arbitrary real inner product spaces (via the cyclic
   three-term Clairaut plus differentiated-Killing argument) and on `EuclideanSpace ℝ (Fin n)`.
4. **Differential $\mu$-strong monotonicity characterization**:
   `forall_mul_norm_sq_le_inner_iff_forall_inner_fderiv` for $C^1$ vector fields on real inner
   product spaces, and `forall_mul_norm_sq_le_inner_toEuclideanLin_iff_posSemidef` reducing
   $\mu$-coercivity of a real matrix `M` on `EuclideanSpace ℝ ι` to positive semidefiniteness of its
   shifted symmetric part `(1 / 2 : ℝ) • (M + Mᵀ) - μ • 1`.
5. **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   positive Poincaré and affine-rotation Killing witnesses, together with the nonlinear
   non-Killing field `(sin x₁, -sin x₀)` (failing skew-symmetry at `(0, π / 2)` and admitting no
   affine Killing representation) and the rotational Killing field `(-x₁, x₀)` (failing Jacobian
   symmetry and admitting no scalar gradient potential).

## Main declarations

* `ContinuousLinearMap.IsSkewSymmetricOp`, `ContinuousLinearMap.isSkewSymmetricOp_def`,
  `ContinuousLinearMap.isSkewSymmetricOp_iff`, `ContinuousLinearMap.IsSkewSymmetricOp.inner_eq_neg`,
  `ContinuousLinearMap.IsSkewSymmetricOp.inner_self_eq_zero`,
  `ContinuousLinearMap.isSkewSymmetricOp_iff_inner_self_eq_zero`,
  `ContinuousLinearMap.isSkewSymmetricOp_zero`, `ContinuousLinearMap.IsSkewSymmetricOp.neg`,
  `ContinuousLinearMap.IsSkewSymmetricOp.add`, `ContinuousLinearMap.IsSkewSymmetricOp.sub`,
  `ContinuousLinearMap.IsSkewSymmetricOp.smul`, `Matrix.isSkewSymmetricOp_toEuclideanCLM_iff`.
* `InnerProductSpace.exists_contDiff_two_hasGradientAt_of_isSymmetric`,
  `InnerProductSpace.exists_convexOn_contDiff_two_hasGradientAt_of_isSymmetric`.
* `InnerProductSpace.sndFDeriv_eq_zero_of_isSkewSymmetricOp`,
  `InnerProductSpace.exists_isSkewSymmetricOp_affine_of_contDiff_two`,
  `InnerProductSpace.exists_skewMatrix_affine_of_contDiff_two`.
* `InnerProductSpace.forall_mul_norm_sq_le_inner_iff_forall_inner_fderiv`,
  `Matrix.forall_mul_norm_sq_le_inner_toEuclideanLin_iff_posSemidef`.
* `InnerProductSpace.poincare_identity_witness_fin2`,
  `InnerProductSpace.killing_affine_rotation_witness_fin2`,
  `InnerProductSpace.sin_rot_not_isSkewSymmetricOp_and_not_affine_fin2`,
  `InnerProductSpace.quarter_turn_not_symmetric_and_not_hasGradientAt_fin2`.

## References

* Alberto Bemporad, Tatiana Tatarenko, *Learning Parametric Monotone Games*, arXiv:2609.02494
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology RealInnerProductSpace Gradient Matrix

/-! ### 1. Skew-Symmetric Continuous Linear Operators -/

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A continuous linear endomorphism `S : H →L[ℝ] H` on a real inner product space is
skew-symmetric if `⟪S u, v⟫_ℝ + ⟪u, S v⟫_ℝ = 0` for all `u, v : H`. -/
def IsSkewSymmetricOp (S : H →L[ℝ] H) : Prop :=
  ∀ u v : H, ⟪S u, v⟫_ℝ + ⟪u, S v⟫_ℝ = 0

/-- Definitional unfolding of `ContinuousLinearMap.IsSkewSymmetricOp`. -/
theorem isSkewSymmetricOp_def (S : H →L[ℝ] H) :
    IsSkewSymmetricOp S = ∀ u v : H, ⟪S u, v⟫_ℝ + ⟪u, S v⟫_ℝ = 0 := by rfl

/-- Pointwise characterization of `ContinuousLinearMap.IsSkewSymmetricOp`. -/
@[simp, grind =]
theorem isSkewSymmetricOp_iff (S : H →L[ℝ] H) :
    IsSkewSymmetricOp S ↔ ∀ u v : H, ⟪S u, v⟫_ℝ + ⟪u, S v⟫_ℝ = 0 := Iff.rfl

/-- Antisymmetry of the pairing `⟪S u, v⟫_ℝ = -⟪u, S v⟫_ℝ` for skew-symmetric operators. -/
theorem IsSkewSymmetricOp.inner_eq_neg {S : H →L[ℝ] H} (hS : IsSkewSymmetricOp S) (u v : H) :
    ⟪S u, v⟫_ℝ = -⟪u, S v⟫_ℝ :=
  eq_neg_of_add_eq_zero_left (hS u v)

/-- Every skew-symmetric continuous linear operator satisfies `⟪S u, u⟫_ℝ = 0` for all `u`. -/
theorem IsSkewSymmetricOp.inner_self_eq_zero {S : H →L[ℝ] H} (hS : IsSkewSymmetricOp S)
    (u : H) : ⟪S u, u⟫_ℝ = 0 := by
  have h := hS u u
  rw [real_inner_comm (S u) u] at h
  linarith

/-- Quadratic characterization of skew-symmetry: `IsSkewSymmetricOp S ↔ ∀ u, ⟪S u, u⟫_ℝ = 0`. -/
theorem isSkewSymmetricOp_iff_inner_self_eq_zero (S : H →L[ℝ] H) :
    IsSkewSymmetricOp S ↔ ∀ u : H, ⟪S u, u⟫_ℝ = 0 := by
  refine ⟨IsSkewSymmetricOp.inner_self_eq_zero, fun h u v ↦ ?_⟩
  have huv := h (u + v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h u, h v] at huv
  linarith [real_inner_comm u (S v)]

/-- The zero operator on a real inner product space is skew-symmetric. -/
theorem isSkewSymmetricOp_zero : IsSkewSymmetricOp (0 : H →L[ℝ] H) := fun _ _ ↦ by simp

/-- Negation preserves `ContinuousLinearMap.IsSkewSymmetricOp`. -/
theorem IsSkewSymmetricOp.neg {S : H →L[ℝ] H} (hS : IsSkewSymmetricOp S) :
    IsSkewSymmetricOp (-S) := fun u v ↦ by
  simp only [FunLike.coe_neg, Pi.neg_apply, inner_neg_left, inner_neg_right]
  linarith [hS u v]

/-- Addition preserves `ContinuousLinearMap.IsSkewSymmetricOp`. -/
theorem IsSkewSymmetricOp.add {S T : H →L[ℝ] H} (hS : IsSkewSymmetricOp S)
    (hT : IsSkewSymmetricOp T) : IsSkewSymmetricOp (S + T) := fun u v ↦ by
  simp only [FunLike.coe_add, Pi.add_apply, inner_add_left, inner_add_right]
  linarith [hS u v, hT u v]

/-- Subtraction preserves `ContinuousLinearMap.IsSkewSymmetricOp`. -/
theorem IsSkewSymmetricOp.sub {S T : H →L[ℝ] H} (hS : IsSkewSymmetricOp S)
    (hT : IsSkewSymmetricOp T) : IsSkewSymmetricOp (S - T) := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

/-- Real scalar multiplication preserves `ContinuousLinearMap.IsSkewSymmetricOp`. -/
theorem IsSkewSymmetricOp.smul (c : ℝ) {S : H →L[ℝ] H} (hS : IsSkewSymmetricOp S) :
    IsSkewSymmetricOp (c • S) := fun u v ↦ by
  simp only [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  linear_combination c * hS u v

end ContinuousLinearMap

namespace Matrix

/-- A real square matrix induces a skew-symmetric continuous linear operator on `EuclideanSpace`
if and only if it is skew-symmetric (`Sᵀ = -S`). -/
theorem isSkewSymmetricOp_toEuclideanCLM_iff {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) S).IsSkewSymmetricOp ↔ Sᵀ = -S := by
  rw [ContinuousLinearMap.isSkewSymmetricOp_iff]
  have hinner : ∀ u v : EuclideanSpace ℝ n,
      ⟪toEuclideanCLM (𝕜 := ℝ) S u, v⟫_ℝ + ⟪u, toEuclideanCLM (𝕜 := ℝ) S v⟫_ℝ =
        ⟪toEuclideanLin (S + Sᵀ) u, v⟫_ℝ := fun u v ↦ by
    have hcoe : ∀ A : Matrix n n ℝ, ∀ w : EuclideanSpace ℝ n,
        toEuclideanCLM (𝕜 := ℝ) A w = toEuclideanLin A w := fun _ _ ↦ rfl
    rw [hcoe S u, hcoe S v, inner_toEuclideanLin_eq_inner_transpose, map_add,
      LinearMap.add_apply, inner_add_left]
  constructor
  · intro h
    have hzero : toEuclideanLin (S + Sᵀ) = 0 := by
      ext1 u
      have hu : ⟪toEuclideanLin (S + Sᵀ) u, toEuclideanLin (S + Sᵀ) u⟫_ℝ = 0 := by
        rw [← hinner u (toEuclideanLin (S + Sᵀ) u)]
        exact h u (toEuclideanLin (S + Sᵀ) u)
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hu
      exact hu
    have hsum : S + Sᵀ = 0 := toEuclideanLin.injective (by simpa using hzero)
    exact eq_neg_of_add_eq_zero_right hsum
  · intro hS u v
    rw [hinner u v, hS, add_neg_cancel, map_zero, LinearMap.zero_apply, inner_zero_left]

end Matrix

/-! ### 2. Poincaré Convex Potential for $C^1$ Fields with Symmetric PSD Jacobian -/

namespace InnerProductSpace

open ContinuousLinearMap

section PoincareConvexPotential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Poincaré potential theorem for $C^1$ vector fields on Hilbert space**: if `F : H → H` is
`C^1` and has symmetric Fréchet derivative `fderiv ℝ F x` at every `x : H`, then `F` is the
gradient of a `C^2` scalar potential `Ψ : H → ℝ`. -/
theorem exists_contDiff_two_hasGradientAt_of_isSymmetric {F : H → H} (hF : ContDiff ℝ 1 F)
    (hsymm : ∀ x u v : H, ⟪fderiv ℝ F x u, v⟫_ℝ = ⟪u, fderiv ℝ F x v⟫_ℝ) :
    ∃ Ψ : H → ℝ, ContDiff ℝ 2 Ψ ∧ ∀ x : H, HasGradientAt Ψ (F x) x := by
  let L : H →L[ℝ] StrongDual ℝ H :=
    (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let ω : H → StrongDual ℝ H := fun x ↦ L (F x)
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hω_diff : DifferentiableOn ℝ ω univ := (L.differentiable.comp hF_diff).differentiableOn
  have hω_symm : ∀ a ∈ (univ : Set H), ∀ u v : H, fderiv ℝ ω a u v = fderiv ℝ ω a v u := by
    intro a _ u v
    have hdω : HasFDerivAt ω (L.comp (fderiv ℝ F a)) a :=
      L.hasFDerivAt.comp a (hF_diff a).hasFDerivAt
    rw [hdω.fderiv]
    change ⟪fderiv ℝ F a u, v⟫_ℝ = ⟪fderiv ℝ F a v, u⟫_ℝ
    rw [hsymm a u v, real_inner_comm]
  obtain ⟨Ψ, hΨ_fderiv⟩ :=
    convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ hω_diff hω_symm
  have hΨ_grad : ∀ x : H, HasGradientAt Ψ (F x) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.mpr (hΨ_fderiv x (mem_univ x))
  have hΨ_c2 : ContDiff ℝ 2 Ψ := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_hasFDerivAt]
    refine ⟨ω, ?_, fun x ↦ hΨ_fderiv x (mem_univ x)⟩
    exact L.contDiff.comp hF
  exact ⟨Ψ, hΨ_c2, hΨ_grad⟩

/-- **Convex Poincaré potential theorem on Hilbert space**: if `F : H → H` is `C^1` with symmetric
positive-semidefinite Fréchet derivative at every `x : H`, then `F` admits a globally convex `C^2`
scalar potential `Ψ : H → ℝ` with `HasGradientAt Ψ (F x) x`. -/
theorem exists_convexOn_contDiff_two_hasGradientAt_of_isSymmetric {F : H → H} (hF : ContDiff ℝ 1 F)
    (hsymm : ∀ x u v : H, ⟪fderiv ℝ F x u, v⟫_ℝ = ⟪u, fderiv ℝ F x v⟫_ℝ)
    (hpsd : ∀ x v : H, 0 ≤ ⟪fderiv ℝ F x v, v⟫_ℝ) :
    ∃ Ψ : H → ℝ, ContDiff ℝ 2 Ψ ∧ ConvexOn ℝ univ Ψ ∧ ∀ x : H, HasGradientAt Ψ (F x) x := by
  obtain ⟨Ψ, hΨ_c2, hΨ_grad⟩ := exists_contDiff_two_hasGradientAt_of_isSymmetric hF hsymm
  have hgrad_eq : ∇ Ψ = F := gradient_eq hΨ_grad
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hΨ_conv : ConvexOn ℝ univ Ψ := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun x _ ↦ (hΨ_grad x).differentiableAt) ?_ (fun x _ v ↦ hpsd x v)
    intro x _
    rw [hgrad_eq]
    exact (hF_diff x).hasFDerivAt
  exact ⟨Ψ, hΨ_c2, hΨ_conv, hΨ_grad⟩

end PoincareConvexPotential

/-! ### 3. Killing / Skew-Symmetric Jacobian Affine Rigidity -/

section KillingRigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Second-derivative vanishing for $C^2$ Killing fields**: on any real inner product space, if
`F : H → H` is `C^2` and `fderiv ℝ F x` is skew-symmetric at every `x : H`, then the second
Fréchet derivative `fderiv ℝ (fderiv ℝ F) x` vanishes identically. -/
theorem sndFDeriv_eq_zero_of_isSkewSymmetricOp {F : H → H} (hF : ContDiff ℝ 2 F)
    (hskew : ∀ x : H, IsSkewSymmetricOp (fderiv ℝ F x)) :
    ∀ x : H, fderiv ℝ (fderiv ℝ F) x = 0 := by
  intro x
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    hF.contDiffAt.hasFDerivAt_fderiv le_rfl
  have hsymm : ∀ u v : H, fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fderiv ℝ F) x v u :=
    (hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
  have hskew2 : ∀ u v w : H,
      ⟪fderiv ℝ (fderiv ℝ F) x u v, w⟫_ℝ = -⟪fderiv ℝ (fderiv ℝ F) x u w, v⟫_ℝ := by
    intro u v w
    have h1 : HasFDerivAt (fun y : H ↦ ⟪w, fderiv ℝ F y v⟫_ℝ)
        ((innerSL ℝ w).comp ((ContinuousLinearMap.apply ℝ H v).comp
          (fderiv ℝ (fderiv ℝ F) x))) x :=
      (innerSL ℝ w).hasFDerivAt.comp x ((ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp x hd)
    have h2 : HasFDerivAt (fun y : H ↦ ⟪v, fderiv ℝ F y w⟫_ℝ)
        ((innerSL ℝ v).comp ((ContinuousLinearMap.apply ℝ H w).comp
          (fderiv ℝ (fderiv ℝ F) x))) x :=
      (innerSL ℝ v).hasFDerivAt.comp x ((ContinuousLinearMap.apply ℝ H w).hasFDerivAt.comp x hd)
    have hsum : (fun y : H ↦ ⟪w, fderiv ℝ F y v⟫_ℝ + ⟪v, fderiv ℝ F y w⟫_ℝ) = fun _ ↦ 0 := by
      funext y
      linarith [hskew y v w, real_inner_comm w (fderiv ℝ F y v)]
    have huniq := (h1.add h2).unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrFun hsum y))
    have hu := congrArg (fun L : H →L[ℝ] ℝ ↦ L u) huniq
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.apply_apply, zero_apply] at hu
    linarith [real_inner_comm w (fderiv ℝ (fderiv ℝ F) x u v),
      real_inner_comm v (fderiv ℝ (fderiv ℝ F) x u w)]
  have hzero : ∀ u v w : H, ⟪fderiv ℝ (fderiv ℝ F) x u v, w⟫_ℝ = 0 := by
    intro u v w
    let T : H → H → H → ℝ := fun a b c ↦ ⟪fderiv ℝ (fderiv ℝ F) x a b, c⟫_ℝ
    have hcyc : T u v w = -T u v w := calc
      T u v w = T v u w := by simp only [T, hsymm u v]
      _ = -T v w u := hskew2 v u w
      _ = -T w v u := by simp only [T, hsymm v w]
      _ = T w u v := by dsimp only [T]; rw [hskew2 w v u, neg_neg]
      _ = T u w v := by simp only [T, hsymm w u]
      _ = -T u v w := hskew2 u w v
    change T u v w = 0
    linarith
  ext u v
  have hself := hzero u v (fderiv ℝ (fderiv ℝ F) x u v)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  simpa using hself

/-- **Affine rigidity of $C^2$ Killing fields on real inner product spaces**: if `F : H → H` is
`C^2` and `fderiv ℝ F x` is skew-symmetric at every `x : H`, then `F x = S x + r` for a
skew-symmetric continuous linear operator `S` (namely `fderiv ℝ F 0`) and `r = F 0`. -/
theorem exists_isSkewSymmetricOp_affine_of_contDiff_two {F : H → H} (hF : ContDiff ℝ 2 F)
    (hskew : ∀ x : H, IsSkewSymmetricOp (fderiv ℝ F x)) :
    ∃ (S : H →L[ℝ] H) (r : H), IsSkewSymmetricOp S ∧ ∀ x : H, F x = S x + r := by
  let S : H →L[ℝ] H := fderiv ℝ F 0
  let r : H := F 0
  have hF'_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hF'_const : ∀ x : H, fderiv ℝ F x = S := fun x ↦
    is_const_of_fderiv_eq_zero hF'_diff (sndFDeriv_eq_zero_of_isSkewSymmetricOp hF hskew) x 0
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdiff_sub : Differentiable ℝ (fun x : H ↦ F x - S x) := hF_diff.sub S.differentiable
  have hfderiv_sub : ∀ x : H, fderiv ℝ (fun y : H ↦ F y - S y) x = 0 := fun x ↦ by
    rw [fderiv_fun_sub (hF_diff x) S.differentiableAt, S.fderiv, hF'_const x, sub_self]
  refine ⟨S, r, hskew 0, fun x ↦ ?_⟩
  have hconst := is_const_of_fderiv_eq_zero hdiff_sub hfderiv_sub x 0
  simp only [map_zero, sub_zero] at hconst
  exact eq_add_of_sub_eq' hconst

/-- **Matrix affine rigidity of $C^2$ Killing fields on `EuclideanSpace ℝ (Fin n)`**: if
`F` is `C^2` and `fderiv ℝ F x` is skew-symmetric at every `x`, then
`F x = WithLp.toLp 2 (S *ᵥ x.ofLp) + r` for a skew-symmetric matrix `S` (`Sᵀ = -S`) and vector
`r`. -/
theorem exists_skewMatrix_affine_of_contDiff_two {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 2 F)
    (hskew : ∀ x : EuclideanSpace ℝ (Fin n), IsSkewSymmetricOp (fderiv ℝ F x)) :
    ∃ (S : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)),
      Sᵀ = -S ∧ ∀ x : EuclideanSpace ℝ (Fin n), F x = WithLp.toLp 2 (S *ᵥ x.ofLp) + r := by
  obtain ⟨T, r, hT_skew, hT_eq⟩ := exists_isSkewSymmetricOp_affine_of_contDiff_two hF hskew
  let S : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm T
  have hS_eq : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S = T :=
    StarAlgEquiv.apply_symm_apply _ T
  have hS_skew : Sᵀ = -S := by
    rw [← Matrix.isSkewSymmetricOp_toEuclideanCLM_iff, hS_eq]
    exact hT_skew
  refine ⟨S, r, hS_skew, fun x ↦ ?_⟩
  rw [hT_eq x, ← hS_eq]
  rfl

end KillingRigidity

/-! ### 4. Differential $\mu$-Strong Monotonicity Characterization -/

section StrongMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Differential characterization of $\mu$-strong monotonicity**: for a map `F : H → H` on a
real inner product space with continuous Fréchet derivative `F'`, global $\mu$-strong monotonicity
is equivalent to pointwise $\mu$-coercivity of `F' x`. -/
theorem forall_mul_norm_sq_le_inner_iff_forall_inner_fderiv {F : H → H} {F' : H → H →L[ℝ] H}
    (hF : ∀ x : H, HasFDerivAt F (F' x) x) (hF'_cont : Continuous F') (μ : ℝ) :
    (∀ x y : H, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ) ↔
      (∀ x v : H, μ * ‖v‖ ^ 2 ≤ ⟪F' x v, v⟫_ℝ) := by
  constructor
  · intro hmono x v
    let φ : ℝ → ℝ := fun t ↦ ⟪F (x + t • v), v⟫_ℝ
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (F' x v) 0 := by
      have hx0 : HasFDerivAt F (F' x) (x + (0 : ℝ) • v) := by simpa using hF x
      exact hx0.comp_hasDerivAt 0 hline
    have hφ : HasDerivAt φ ⟪F' x v, v⟫_ℝ 0 := by
      simpa using hcomp.inner ℝ (hasDerivAt_const (0 : ℝ) v)
    have hlim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪F' x v, v⟫_ℝ) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hφ.hasDerivWithinAt
    have hbound : ∀ t ∈ Ioi (0 : ℝ), μ * ‖v‖ ^ 2 ≤ slope φ 0 t := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hm := hmono (x + t • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        inner_smul_right] at hm
      have hslope : slope φ 0 t = t⁻¹ * ⟪F (x + t • v) - F x, v⟫_ℝ := by
        rw [slope_def_field, div_eq_inv_mul]
        simp only [φ, sub_zero, zero_smul, add_zero, inner_sub_left]
      rw [hslope]
      have hdiv : μ * ‖v‖ ^ 2 * t ^ 2 ≤ t * ⟪F (x + t • v) - F x, v⟫_ℝ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg t⁻¹)
      have h1 : t⁻¹ ^ 2 * (μ * ‖v‖ ^ 2 * t ^ 2) = μ * ‖v‖ ^ 2 := by
        field_simp [ht_pos.ne']
      have h2 : t⁻¹ ^ 2 * (t * ⟪F (x + t • v) - F x, v⟫_ℝ) =
          t⁻¹ * ⟪F (x + t • v) - F x, v⟫_ℝ := by
        field_simp [ht_pos.ne']
      linarith
    exact ge_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin hbound)
  · intro hderiv x y
    let φ : ℝ → ℝ := fun t ↦ ⟪F (y + t • (x - y)), x - y⟫_ℝ
    let φ' : ℝ → ℝ := fun t ↦ ⟪F' (y + t • (x - y)) (x - y), x - y⟫_ℝ
    have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
      have hcomp := (hF (y + t • (x - y))).comp_hasDerivAt t hline
      simpa [φ, φ'] using hcomp.inner ℝ (hasDerivAt_const t (x - y))
    have hφ'_cont : Continuous φ' := by
      have hγ : Continuous (fun t : ℝ ↦ y + t • (x - y)) :=
        continuous_const.add (continuous_id'.smul continuous_const)
      have hF'γ : Continuous (fun t : ℝ ↦ F' (y + t • (x - y))) := hF'_cont.comp hγ
      exact (hF'γ.clm_apply continuous_const).inner continuous_const
    have hint : IntervalIntegrable φ' volume 0 1 := hφ'_cont.intervalIntegrable 0 1
    have hftc : (∫ t in (0 : ℝ)..1, φ' t) = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ t) hint
    have hdiff_eq : φ 1 - φ 0 = ⟪F x - F y, x - y⟫_ℝ := by
      simp [φ, inner_sub_left]
    have hmono_int : (∫ _ in (0 : ℝ)..1, μ * ‖x - y‖ ^ 2) ≤ ∫ t in (0 : ℝ)..1, φ' t := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint ?_
      intro t _
      exact hderiv (y + t • (x - y)) (x - y)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono_int
    linarith

end StrongMonotonicity

end InnerProductSpace

namespace Matrix

/-- **Matrix criterion for Euclidean $\mu$-coercivity**: a real square matrix `M` satisfies
`μ * ‖v‖ ^ 2 ≤ ⟪M.toEuclideanLin v, v⟫_ℝ` for all `v : EuclideanSpace ℝ ι` if and only if
the shifted symmetric part `(1 / 2 : ℝ) • (M + Mᵀ) - μ • 1` is positive semidefinite. -/
theorem forall_mul_norm_sq_le_inner_toEuclideanLin_iff_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (μ : ℝ) :
    (∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ^ 2 ≤ ⟪M.toEuclideanLin v, v⟫_ℝ) ↔
      ((1 / 2 : ℝ) • (M + Mᵀ) - μ • 1).PosSemidef := by
  let A : Matrix ι ι ℝ := (1 / 2 : ℝ) • (M + Mᵀ) - μ • 1
  have hA_herm : A.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change Aᵀ = A
    simp only [A, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, Matrix.transpose_one, add_comm]
  have hA_quad : ∀ v : EuclideanSpace ℝ ι,
      ⟪A.toEuclideanLin v, v⟫_ℝ = ⟪M.toEuclideanLin v, v⟫_ℝ - μ * ‖v‖ ^ 2 := by
    intro v
    have htrans : ⟪Mᵀ.toEuclideanLin v, v⟫_ℝ = ⟪M.toEuclideanLin v, v⟫_ℝ := by
      rw [← Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
    have hone : ⟪(1 : Matrix ι ι ℝ).toEuclideanLin v, v⟫_ℝ = ‖v‖ ^ 2 := by
      simp
    simp only [A, map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, inner_sub_left, real_inner_smul_left, inner_add_left, htrans, hone]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hA_herm, fun x ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv : x ⬝ᵥ A *ᵥ x = ⟪A.toEuclideanLin v, v⟫_ℝ := by
      rw [real_inner_comm]
      simpa [v, Matrix.toEuclideanCLM_apply] using (Matrix.inner_toEuclideanCLM A v v).symm
    rw [star_trivial, hv, hA_quad v]
    linarith [h v]
  · have hv := h v.ofLp
    have hdot : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = ⟪A.toEuclideanLin v, v⟫_ℝ := by
      rw [real_inner_comm]
      simpa [Matrix.toEuclideanCLM_apply] using (Matrix.inner_toEuclideanCLM A v v).symm
    rw [star_trivial, hdot, hA_quad v] at hv
    linarith

end Matrix

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace InnerProductSpace

open ContinuousLinearMap

/-- **Positive Poincaré witness on `EuclideanSpace ℝ (Fin 2)`**: the identity field `F x = x`
is `C^1` with symmetric positive-semidefinite Jacobian, `1`-strongly monotone, and admits the
globally convex `C^2` gradient potential `Ψ x = (1 / 2) * ‖x‖ ^ 2`. -/
theorem poincare_identity_witness_fin2 :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ContDiff ℝ 1 F ∧
      (∀ x u v, ⟪fderiv ℝ F x u, v⟫_ℝ = ⟪u, fderiv ℝ F x v⟫_ℝ) ∧
      (∀ x v, 0 ≤ ⟪fderiv ℝ F x v, v⟫_ℝ) ∧
      ContDiff ℝ 2 Ψ ∧ ConvexOn ℝ univ Ψ ∧ ∀ x, HasGradientAt Ψ (F x) x := by
  intro F Ψ
  have hF_c1 : ContDiff ℝ 1 F := contDiff_id
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun x ↦ fderiv_id
  have hsymm : ∀ x u v : EuclideanSpace ℝ (Fin 2),
      ⟪fderiv ℝ F x u, v⟫_ℝ = ⟪u, fderiv ℝ F x v⟫_ℝ := fun x u v ↦ by simp [hfderiv x]
  have hpsd : ∀ x v : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪fderiv ℝ F x v, v⟫_ℝ := fun x v ↦ by
    simp [hfderiv x]
  have hΨ_grad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt Ψ (F x) x := fun x ↦ by
    simpa [Ψ, F] using TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) 1 0 x
  have hΨ_c2 : ContDiff ℝ 2 Ψ :=
    contDiff_const.mul (contDiff_norm_sq ℝ (n := 2) (E := EuclideanSpace ℝ (Fin 2)))
  have hΨ_conv : ConvexOn ℝ univ Ψ := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun x _ ↦ (hΨ_grad x).differentiableAt) ?_ (fun x _ v ↦ hpsd x v)
    intro x _
    rw [gradient_eq hΨ_grad]
    simpa [F] using hasFDerivAt_id x
  exact ⟨hF_c1, hsymm, hpsd, hΨ_c2, hΨ_conv, hΨ_grad⟩

/-- **Positive Killing rigidity witness on `EuclideanSpace ℝ (Fin 2)`**: the affine quarter-turn
field `F (x₀, x₁) = (-x₁ + 1, x₀ + 2)` is `C^2` with skew-symmetric Jacobian everywhere, and equals
`WithLp.toLp 2 (S *ᵥ x.ofLp) + r` for the skew-symmetric matrix `S = [[0, -1], [1, 0]]` and
`r = (1, 2)`. -/
theorem killing_affine_rotation_witness_fin2 :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[-x 1 + 1, x 0 + 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let r : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    ContDiff ℝ 2 F ∧
      (∀ x, IsSkewSymmetricOp (fderiv ℝ F x)) ∧
      Sᵀ = -S ∧
      (∀ x, F x = WithLp.toLp 2 (S *ᵥ x.ofLp) + r) := by
  intro F S r
  have hS_skew : Sᵀ = -S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hF_eq : ∀ x : EuclideanSpace ℝ (Fin 2), F x = WithLp.toLp 2 (S *ᵥ x.ofLp) + r := by
    intro x
    ext i
    fin_cases i <;> simp [F, S, r, Matrix.mulVec, dotProduct]
  have hF_clm : F = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) S x + r := by
    funext x
    rw [hF_eq x]
    rfl
  have hF_c2 : ContDiff ℝ 2 F := by
    rw [hF_clm]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S).contDiff.add contDiff_const
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F x = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S := fun x ↦ by
    rw [hF_clm]
    exact ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S).hasFDerivAt.add_const r).fderiv
  have hskew : ∀ x, IsSkewSymmetricOp (fderiv ℝ F x) := fun x ↦ by
    rw [hfderiv x, Matrix.isSkewSymmetricOp_toEuclideanCLM_iff]
    exact hS_skew
  exact ⟨hF_c2, hskew, hS_skew, hF_eq⟩

/-- **Sharpness counterexample for Killing rigidity**: the smooth nonlinear vector field
`F (x₀, x₁) = (sin x₁, -sin x₀)` has skew-symmetric Jacobian at the origin, yet fails
`IsSkewSymmetricOp` at `(0, π / 2)` and admits no affine Killing representation `S x + r`. -/
theorem sin_rot_not_isSkewSymmetricOp_and_not_affine_fin2 :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[Real.sin (x 1), -Real.sin (x 0)]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 2]
    ContDiff ℝ 2 F ∧
      IsSkewSymmetricOp (fderiv ℝ F 0) ∧
      ¬ IsSkewSymmetricOp (fderiv ℝ F p) ∧
      ¬ ∃ (S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
          (r : EuclideanSpace ℝ (Fin 2)), IsSkewSymmetricOp S ∧ ∀ x, F x = S x + r := by
  intro F p
  have hF_c2 : ContDiff ℝ 2 F := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact Real.contDiff_sin.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (1 : Fin 2)))
    · exact (Real.contDiff_sin.comp
        (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2)))).neg
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hF_rep : F = fun x ↦ Real.sin (x 1) • e₀ + (-Real.sin (x 0)) • e₁ := by
    funext x
    ext i
    fin_cases i <;> simp [F, e₀, e₁]
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F x =
        (Real.cos (x 1) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight e₀ +
        ((-Real.cos (x 0)) • (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight e₁ := fun x ↦ by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 1))
        (Real.cos (x 1) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2))
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (y 0))
        ((-Real.cos (x 0)) • (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 0)).neg.comp_hasFDerivAt x
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2))
    rw [hF_rep]
    exact ((h0.smul_const e₀).add (h1.smul_const e₁)).fderiv
  have h0_skew : IsSkewSymmetricOp (fderiv ℝ F 0) := by
    rw [isSkewSymmetricOp_iff]
    intro u v
    rw [hfderiv 0]
    simp [PiLp.inner_apply, Fin.sum_univ_two, e₀, e₁]
  have hp_not_skew : ¬ IsSkewSymmetricOp (fderiv ℝ F p) := by
    intro hskew
    have hval := hskew e₀ e₁
    rw [hfderiv p] at hval
    have hp0 : p 0 = 0 := rfl
    have hp1 : p 1 = Real.pi / 2 := rfl
    simp [e₀, e₁, hp0, hp1] at hval
  have hnot_aff : ¬ ∃ (S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (r : EuclideanSpace ℝ (Fin 2)), IsSkewSymmetricOp S ∧ ∀ x, F x = S x + r := by
    rintro ⟨S, r, hS, hEq⟩
    have hfderiv_const : fderiv ℝ F p = S := by
      have hFun : F = fun x ↦ S x + r := funext hEq
      rw [hFun]
      exact (S.hasFDerivAt.add_const r).fderiv
    exact hp_not_skew (hfderiv_const ▸ hS)
  exact ⟨hF_c2, h0_skew, hp_not_skew, hnot_aff⟩

/-- **Sharpness counterexample for Poincaré potentials**: the quarter-turn Killing field
`F (x₀, x₁) = (-x₁, x₀)` is `C^2` and skew-symmetric everywhere, yet fails Jacobian symmetry
and admits no scalar potential `Ψ` satisfying `∀ x, HasGradientAt Ψ (F x) x`. -/
theorem quarter_turn_not_symmetric_and_not_hasGradientAt_fin2 :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[-x 1, x 0]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    ContDiff ℝ 2 F ∧
      (∀ x, IsSkewSymmetricOp (fderiv ℝ F x)) ∧
      ⟪fderiv ℝ F 0 e₀, e₁⟫_ℝ ≠ ⟪e₀, fderiv ℝ F 0 e₁⟫_ℝ ∧
      ¬ ∃ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ x, HasGradientAt Ψ (F x) x := by
  intro F e₀ e₁
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hS_skew : Sᵀ = -S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hF_clm : F = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S := by
    funext x
    ext i
    fin_cases i <;> simp [F, S, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  have hF_c2 : ContDiff ℝ 2 F := by
    rw [hF_clm]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S).contDiff
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F x = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S := fun x ↦ by
    rw [hF_clm]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S).fderiv
  have hskew : ∀ x, IsSkewSymmetricOp (fderiv ℝ F x) := fun x ↦ by
    rw [hfderiv x, Matrix.isSkewSymmetricOp_toEuclideanCLM_iff]
    exact hS_skew
  have hnot_symm : ⟪fderiv ℝ F 0 e₀, e₁⟫_ℝ ≠ ⟪e₀, fderiv ℝ F 0 e₁⟫_ℝ := by
    rw [hfderiv 0]
    simp [PiLp.inner_apply, e₀, e₁, S, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
    norm_num
  have hnot_pot : ¬ ∃ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ x, HasGradientAt Ψ (F x) x := by
    rintro ⟨Ψ, hΨ⟩
    have hgrad : ∇ Ψ = F := gradient_eq hΨ
    have hF_diff0 : HasFDerivAt (∇ Ψ) (fderiv ℝ F 0) 0 := by
      rw [hgrad]
      exact (hF_c2.differentiable (by norm_num) 0).hasFDerivAt
    have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Eventually.of_forall fun y ↦ (hΨ y).differentiableAt) hF_diff0
    exact hnot_symm (hsymm e₀ e₁)
  exact ⟨hF_c2, hskew, hnot_symm, hnot_pot⟩

end InnerProductSpace
