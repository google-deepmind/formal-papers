module

public import PaperLib.Optimization.SumOfSquares.HessianForm
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Ring.Semireal

/-!
# Linear Substitution Covariance, Reznick's Zero-Translation, and Coordinate Reduction

This module develops rectangular linear changes of variables on multivariate polynomials,
covariance of formal Hessians and convexity/SOS cones under linear pullbacks, Reznick's
zero-translation invariance theorem for homogeneous convex polynomials, and coordinate reduction
eliminating variables along nonzero zeroes:

1. **Rectangular and invertible linear pullbacks (`MvPolynomial`)**: `linearSubstRect` pulling
   back `MvPolynomial σ R` along `A : Matrix σ τ R`, specializing to `MvPolynomial.linearSubst`
   on square matrices (`linearSubstRect_self`), chain rule `pderiv_linearSubstRect`, functoriality
   `linearSubstRect_one` / `linearSubstRect_mul`, homogeneity preservation, and bundled algebra
   equivalences `linearSubstRectOfLinearEquiv` and `linearSubstOfLinearEquiv` induced by linear
   equivalences on coordinate spaces.
2. **Hessian covariance and cone preservation (`Optimization.SumOfSquares`)**: matrix covariance
   `hessianMatrix_linearSubstRect`, formal Hessian-form covariance
   `eval_hessianForm_linearSubstRect`, preservation of `IsSumSq`, `ConvexOn ℝ Set.univ`, and
   `IsSOSConvex` under `linearSubstRect`, and bidirectional equivalences under
   `linearSubstRectOfLinearEquiv` and `linearSubstOfLinearEquiv`.
3. **Reznick's zero-translation invariance**: if a homogeneous polynomial `p : MvPolynomial σ ℝ` is
   globally convex and vanishes at `z`, then `eval (x + t • z) p = eval x p` for all `x` and `t`
   (`eval_add_smul_eq_of_convexOn_of_isHomogeneous`).
4. **Coordinate reduction via zeroes**: `Fin.castSucc` renaming equivalences
   (`convexOn_rename_castSucc_iff`, `isSOSConvex_rename_castSucc_iff`), the general invertible
   reduction `exists_rename_castSucc_of_eval_eq_zero_of_linearEquiv`, the existential reduction
   `exists_linearEquiv_rename_castSucc_of_eval_eq_zero`, and `[Nontrivial]` `Fin 3`/`Fin 2`
   witnesses.

## Main declarations

* `MvPolynomial.linearSubstRect`, `MvPolynomial.linearSubstRect_def`,
  `MvPolynomial.linearSubstRect_X`, `MvPolynomial.linearSubstRect_self`,
  `MvPolynomial.aeval_linearSubstRect`, `MvPolynomial.eval_linearSubstRect`,
  `MvPolynomial.pderiv_linearSubstRect`, `MvPolynomial.linearSubstRect_one`,
  `MvPolynomial.linearSubstRect_mul`, `MvPolynomial.IsHomogeneous.linearSubstRect`.
* `MvPolynomial.linearSubstRectOfLinearEquiv`, `MvPolynomial.linearSubstOfLinearEquiv`,
  `MvPolynomial.eval_linearSubstOfLinearEquiv`, `MvPolynomial.linearSubstOfLinearEquiv_symm`,
  `MvPolynomial.linearSubstOfLinearEquiv_refl`, `MvPolynomial.linearSubstOfLinearEquiv_trans`,
  `MvPolynomial.isHomogeneous_linearSubstOfLinearEquiv_iff`.
* `Optimization.SumOfSquares.hessianMatrix_linearSubstRect`,
  `Optimization.SumOfSquares.hessianMatrix_linearSubst`,
  `Optimization.SumOfSquares.eval_hessianForm_linearSubstRect`,
  `Optimization.SumOfSquares.eval_hessianForm_linearSubstOfLinearEquiv`,
  `Optimization.SumOfSquares.IsSumSq.linearSubstRect`,
  `Optimization.SumOfSquares.ConvexOn.linearSubstRect`,
  `Optimization.SumOfSquares.IsSOSConvex.linearSubstRect`,
  `Optimization.SumOfSquares.isSumSq_linearSubstOfLinearEquiv_iff`,
  `Optimization.SumOfSquares.convexOn_linearSubstOfLinearEquiv_iff`,
  `Optimization.SumOfSquares.isSOSConvex_linearSubstOfLinearEquiv_iff`.
* `Optimization.SumOfSquares.eval_add_smul_eq_of_convexOn_of_isHomogeneous`.
* `Optimization.SumOfSquares.convexOn_rename_castSucc_iff`,
  `Optimization.SumOfSquares.isSOSConvex_rename_castSucc_iff`,
  `Optimization.SumOfSquares.exists_rename_castSucc_of_eval_eq_zero_of_linearEquiv`,
  `Optimization.SumOfSquares.exists_linearEquiv_rename_castSucc_of_eval_eq_zero`.
* `Optimization.SumOfSquares.zero_reduction_quartic_fin_three_witness`,
  `Optimization.SumOfSquares.not_convexOn_not_isSOSConvex_linearSubstOfLinearEquiv_neg_X_zero_sq`,
  `Optimization.SumOfSquares.not_zeroTranslation_nonconvex_quad_witness`.

## References

* Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo, *Convex Ternary Quartics Are
  SOS-Convex*, arXiv:2404.14440 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### Part 1: Rectangular and invertible linear pullbacks -/

namespace MvPolynomial

section RectangularLinearSubst

variable {σ τ ρ R : Type*}

/-- The rectangular linear change of variables `Xᵢ ↦ ∑ⱼ Aᵢⱼ Xⱼ` pulling back polynomials in
variables `σ` along a matrix `A : Matrix σ τ R` to polynomials in variables `τ`. -/
noncomputable def linearSubstRect [Fintype τ] [CommSemiring R] (A : Matrix σ τ R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i ↦ ∑ j : τ, C (A i j) * X j

/-- Definitional formula for `MvPolynomial.linearSubstRect`. -/
theorem linearSubstRect_def [Fintype τ] [CommSemiring R] (A : Matrix σ τ R) :
    linearSubstRect A = aeval fun i ↦ ∑ j : τ, C (A i j) * X j :=
  rfl

/-- Action of `MvPolynomial.linearSubstRect` on a coordinate variable `X i`. -/
@[simp, grind =]
theorem linearSubstRect_X [Fintype τ] [CommSemiring R] (A : Matrix σ τ R) (i : σ) :
    linearSubstRect A (X i) = ∑ j : τ, C (A i j) * X j :=
  aeval_X _ _

/-- On a square matrix `M : Matrix σ σ R`, `linearSubstRect M` coincides with
`MvPolynomial.linearSubst M`. -/
@[simp]
theorem linearSubstRect_self [Fintype σ] [CommSemiring R] (M : Matrix σ σ R) :
    linearSubstRect M = linearSubst M := by
  rw [linearSubstRect_def, linearSubst_eq_aeval]

/-- Evaluating `linearSubstRect A p` in an `R`-algebra `S` at `y` equals evaluating `p` at
`A.map (algebraMap R S) *ᵥ y`. -/
theorem aeval_linearSubstRect [Fintype τ] [CommSemiring R] {S : Type*} [CommSemiring S]
    [Algebra R S] (A : Matrix σ τ R) (y : τ → S) (p : MvPolynomial σ R) :
    aeval y (linearSubstRect A p) = aeval (A.map (algebraMap R S) *ᵥ y) p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp [linearSubstRect_X, Matrix.mulVec, dotProduct]

/-- Evaluating `linearSubstRect A p` at `y : τ → R` equals evaluating `p` at `A *ᵥ y`. -/
@[simp, grind =]
theorem eval_linearSubstRect [Fintype τ] [CommSemiring R] (A : Matrix σ τ R) (y : τ → R)
    (p : MvPolynomial σ R) :
    eval y (linearSubstRect A p) = eval (A *ᵥ y) p := by
  simpa using aeval_linearSubstRect A y p

/-- Chain rule for `MvPolynomial.linearSubstRect`:
`∂/∂Yⱼ (linearSubstRect A p) = ∑ᵢ Aᵢⱼ · linearSubstRect A (∂p/∂Xᵢ)`. -/
theorem pderiv_linearSubstRect [Fintype σ] [Fintype τ] [CommSemiring R]
    (A : Matrix σ τ R) (j : τ) (p : MvPolynomial σ R) :
    pderiv j (linearSubstRect A p) = ∑ i : σ, C (A i j) * linearSubstRect A (pderiv i p) := by
  classical
  rw [linearSubstRect_def, pderiv_aeval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [pderiv_X, Pi.single_apply, mul_comm]

/-- `linearSubstRect` of the identity matrix is the identity algebra endomorphism. -/
theorem linearSubstRect_one [Fintype σ] [DecidableEq σ] [CommSemiring R] :
    linearSubstRect (1 : Matrix σ σ R) = AlgHom.id R (MvPolynomial σ R) := by
  rw [linearSubstRect_self, linearSubst_one]

/-- Contravariant functoriality of `MvPolynomial.linearSubstRect` under matrix multiplication:
`linearSubstRect (A * B) = (linearSubstRect B).comp (linearSubstRect A)`. -/
theorem linearSubstRect_mul [Fintype τ] [Fintype ρ] [CommSemiring R]
    (A : Matrix σ τ R) (B : Matrix τ ρ R) :
    linearSubstRect (A * B) = (linearSubstRect B).comp (linearSubstRect A) := by
  refine algHom_ext fun i ↦ ?_
  simp only [linearSubstRect_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, algebraMap_eq,
    Matrix.mul_apply, map_sum C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Pointwise form of `MvPolynomial.linearSubstRect_mul`. -/
theorem linearSubstRect_mul_apply [Fintype τ] [Fintype ρ] [CommSemiring R]
    (A : Matrix σ τ R) (B : Matrix τ ρ R) (p : MvPolynomial σ R) :
    linearSubstRect (A * B) p = linearSubstRect B (linearSubstRect A p) := by
  rw [linearSubstRect_mul, AlgHom.comp_apply]

/-- A rectangular linear change of variables preserves homogeneity of degree `n`. -/
theorem IsHomogeneous.linearSubstRect [Fintype τ] [CommSemiring R] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (A : Matrix σ τ R) :
    (MvPolynomial.linearSubstRect A p).IsHomogeneous n := by
  rw [linearSubstRect_def, ← one_mul n]
  exact hp.aeval _ fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (A i j) j

end RectangularLinearSubst

section LinearEquivSubst

variable {σ τ ρ R : Type*} [CommSemiring R]

/-- The polynomial algebra isomorphism `MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R` induced by a
linear equivalence `T : (τ → R) ≃ₗ[R] (σ → R)` via rectangular linear pullback along the
matrices of `T` and `T.symm`. -/
noncomputable def linearSubstRectOfLinearEquiv [Fintype σ] [Fintype τ]
    (T : (τ → R) ≃ₗ[R] (σ → R)) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R := by
  classical
  refine AlgEquiv.ofAlgHom
    (linearSubstRect (LinearMap.toMatrix' T.toLinearMap))
    (linearSubstRect (LinearMap.toMatrix' T.symm.toLinearMap)) ?_ ?_
  · rw [← linearSubstRect_mul, ← LinearMap.toMatrix'_comp]
    have hcomp : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
      ext x i; simp
    rw [hcomp, LinearMap.toMatrix'_id, linearSubstRect_one]
  · rw [← linearSubstRect_mul, ← LinearMap.toMatrix'_comp]
    have hcomp : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
      ext x i; simp
    rw [hcomp, LinearMap.toMatrix'_id, linearSubstRect_one]

/-- The underlying algebra homomorphism of `linearSubstRectOfLinearEquiv T` is
`linearSubstRect (LinearMap.toMatrix' T.toLinearMap)`. -/
theorem linearSubstRectOfLinearEquiv_toAlgHom [Fintype σ] [Fintype τ] [DecidableEq τ]
    (T : (τ → R) ≃ₗ[R] (σ → R)) :
    (linearSubstRectOfLinearEquiv T : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) =
      linearSubstRect (LinearMap.toMatrix' T.toLinearMap) := by
  dsimp [linearSubstRectOfLinearEquiv]
  rw [AlgEquiv.toAlgHom_ofAlgHom]
  congr!

/-- Application formula for `MvPolynomial.linearSubstRectOfLinearEquiv`. -/
theorem linearSubstRectOfLinearEquiv_apply [Fintype σ] [Fintype τ] [DecidableEq τ]
    (T : (τ → R) ≃ₗ[R] (σ → R)) (p : MvPolynomial σ R) :
    linearSubstRectOfLinearEquiv T p = linearSubstRect (LinearMap.toMatrix' T.toLinearMap) p :=
  AlgHom.congr_fun (linearSubstRectOfLinearEquiv_toAlgHom T) p

/-- Evaluating `linearSubstRectOfLinearEquiv T p` at `y` equals evaluating `p` at `T y`. -/
@[simp, grind =]
theorem eval_linearSubstRectOfLinearEquiv [Fintype σ] [Fintype τ]
    (T : (τ → R) ≃ₗ[R] (σ → R)) (y : τ → R) (p : MvPolynomial σ R) :
    eval y (linearSubstRectOfLinearEquiv T p) = eval (T y) p := by
  classical
  rw [linearSubstRectOfLinearEquiv_apply, eval_linearSubstRect, LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_toLinearMap]

/-- The inverse of `linearSubstRectOfLinearEquiv T` is `linearSubstRectOfLinearEquiv T.symm`. -/
@[simp]
theorem linearSubstRectOfLinearEquiv_symm [Fintype σ] [Fintype τ]
    (T : (τ → R) ≃ₗ[R] (σ → R)) :
    (linearSubstRectOfLinearEquiv T).symm = linearSubstRectOfLinearEquiv T.symm :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `linearSubstRectOfLinearEquiv` sends the identity linear equivalence to `AlgEquiv.refl`. -/
theorem linearSubstRectOfLinearEquiv_refl [Fintype σ] :
    linearSubstRectOfLinearEquiv (LinearEquiv.refl R (σ → R)) =
      (AlgEquiv.refl : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) := by
  classical
  refine AlgEquiv.ext fun p ↦ ?_
  rw [linearSubstRectOfLinearEquiv_apply]
  simp

/-- Contravariant composition of `linearSubstRectOfLinearEquiv` along `LinearEquiv.trans`. -/
theorem linearSubstRectOfLinearEquiv_trans [Fintype σ] [Fintype τ] [Fintype ρ]
    (T₁ : (ρ → R) ≃ₗ[R] (τ → R)) (T₂ : (τ → R) ≃ₗ[R] (σ → R)) :
    linearSubstRectOfLinearEquiv (T₁.trans T₂) =
      (linearSubstRectOfLinearEquiv T₂).trans (linearSubstRectOfLinearEquiv T₁) := by
  classical
  refine AlgEquiv.ext fun p ↦ ?_
  have hcomp : (T₁.trans T₂).toLinearMap = T₂.toLinearMap.comp T₁.toLinearMap := rfl
  rw [AlgEquiv.trans_apply, linearSubstRectOfLinearEquiv_apply,
    linearSubstRectOfLinearEquiv_apply, linearSubstRectOfLinearEquiv_apply,
    hcomp, LinearMap.toMatrix'_comp, linearSubstRect_mul_apply]

/-- Bidirectional preservation of homogeneity under `linearSubstRectOfLinearEquiv`. -/
theorem isHomogeneous_linearSubstRectOfLinearEquiv_iff [Fintype σ] [Fintype τ]
    (T : (τ → R) ≃ₗ[R] (σ → R)) {d : ℕ} {p : MvPolynomial σ R} :
    (linearSubstRectOfLinearEquiv T p).IsHomogeneous d ↔ p.IsHomogeneous d := by
  classical
  constructor
  · intro h
    have h' : (linearSubstRectOfLinearEquiv T.symm
        (linearSubstRectOfLinearEquiv T p)).IsHomogeneous d := by
      rw [linearSubstRectOfLinearEquiv_apply]
      exact h.linearSubstRect _
    simpa [← linearSubstRectOfLinearEquiv_symm] using h'
  · intro h
    rw [linearSubstRectOfLinearEquiv_apply]
    exact h.linearSubstRect _

/-- The polynomial algebra automorphism `MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R` induced by a
linear automorphism `T : (σ → R) ≃ₗ[R] (σ → R)` explicitly via `MvPolynomial.linearSubst` along
`LinearMap.toMatrix' T.toLinearMap` and `LinearMap.toMatrix' T.symm.toLinearMap`. -/
noncomputable def linearSubstOfLinearEquiv [Fintype σ] (T : (σ → R) ≃ₗ[R] (σ → R)) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R := by
  classical
  refine AlgEquiv.ofAlgHom
    (linearSubst (LinearMap.toMatrix' T.toLinearMap))
    (linearSubst (LinearMap.toMatrix' T.symm.toLinearMap)) ?_ ?_
  · rw [← linearSubst_mul, ← LinearMap.toMatrix'_comp]
    have hcomp : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
      ext x i; simp
    rw [hcomp, LinearMap.toMatrix'_id, linearSubst_one]
  · rw [← linearSubst_mul, ← LinearMap.toMatrix'_comp]
    have hcomp : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
      ext x i; simp
    rw [hcomp, LinearMap.toMatrix'_id, linearSubst_one]

/-- On square spaces `σ → R`, `linearSubstRectOfLinearEquiv T` equals
`linearSubstOfLinearEquiv T`. -/
@[simp]
theorem linearSubstRectOfLinearEquiv_self [Fintype σ] (T : (σ → R) ≃ₗ[R] (σ → R)) :
    linearSubstRectOfLinearEquiv T = linearSubstOfLinearEquiv T := by
  classical
  refine AlgEquiv.ext fun p ↦ ?_
  rw [linearSubstRectOfLinearEquiv_apply, linearSubstRect_self]
  rfl

/-- The underlying algebra homomorphism of `linearSubstOfLinearEquiv T` is
`linearSubst (LinearMap.toMatrix' T.toLinearMap)`. -/
theorem linearSubstOfLinearEquiv_toAlgHom [Fintype σ] [DecidableEq σ]
    (T : (σ → R) ≃ₗ[R] (σ → R)) :
    (linearSubstOfLinearEquiv T : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) =
      linearSubst (LinearMap.toMatrix' T.toLinearMap) := by
  rw [← linearSubstRectOfLinearEquiv_self, linearSubstRectOfLinearEquiv_toAlgHom,
    linearSubstRect_self]

/-- Application formula for `MvPolynomial.linearSubstOfLinearEquiv`. -/
theorem linearSubstOfLinearEquiv_apply [Fintype σ] [DecidableEq σ]
    (T : (σ → R) ≃ₗ[R] (σ → R)) (p : MvPolynomial σ R) :
    linearSubstOfLinearEquiv T p = linearSubst (LinearMap.toMatrix' T.toLinearMap) p :=
  AlgHom.congr_fun (linearSubstOfLinearEquiv_toAlgHom T) p

/-- Evaluating `linearSubstOfLinearEquiv T p` at `x` equals evaluating `p` at `T x`. -/
@[simp, grind =]
theorem eval_linearSubstOfLinearEquiv [Fintype σ] (T : (σ → R) ≃ₗ[R] (σ → R))
    (x : σ → R) (p : MvPolynomial σ R) :
    eval x (linearSubstOfLinearEquiv T p) = eval (T x) p := by
  rw [← linearSubstRectOfLinearEquiv_self, eval_linearSubstRectOfLinearEquiv]

/-- The inverse of `linearSubstOfLinearEquiv T` is `linearSubstOfLinearEquiv T.symm`. -/
@[simp]
theorem linearSubstOfLinearEquiv_symm [Fintype σ] (T : (σ → R) ≃ₗ[R] (σ → R)) :
    (linearSubstOfLinearEquiv T).symm = linearSubstOfLinearEquiv T.symm := by
  rw [← linearSubstRectOfLinearEquiv_self, linearSubstRectOfLinearEquiv_symm,
    linearSubstRectOfLinearEquiv_self]

/-- `linearSubstOfLinearEquiv` sends the identity linear automorphism to `AlgEquiv.refl`. -/
@[simp]
theorem linearSubstOfLinearEquiv_refl [Fintype σ] :
    linearSubstOfLinearEquiv (LinearEquiv.refl R (σ → R)) =
      (AlgEquiv.refl : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) := by
  rw [← linearSubstRectOfLinearEquiv_self, linearSubstRectOfLinearEquiv_refl]

/-- Contravariant composition of `linearSubstOfLinearEquiv` along `LinearEquiv.trans`. -/
theorem linearSubstOfLinearEquiv_trans [Fintype σ]
    (T₁ T₂ : (σ → R) ≃ₗ[R] (σ → R)) :
    linearSubstOfLinearEquiv (T₁.trans T₂) =
      (linearSubstOfLinearEquiv T₂).trans (linearSubstOfLinearEquiv T₁) := by
  simpa only [linearSubstRectOfLinearEquiv_self] using
    linearSubstRectOfLinearEquiv_trans T₁ T₂

/-- Pointwise composition formula for `linearSubstOfLinearEquiv`. -/
theorem linearSubstOfLinearEquiv_trans_apply [Fintype σ]
    (T₁ T₂ : (σ → R) ≃ₗ[R] (σ → R)) (p : MvPolynomial σ R) :
    linearSubstOfLinearEquiv (T₁.trans T₂) p =
      linearSubstOfLinearEquiv T₁ (linearSubstOfLinearEquiv T₂ p) := by
  rw [linearSubstOfLinearEquiv_trans, AlgEquiv.trans_apply]

/-- Bidirectional preservation of homogeneity under `linearSubstOfLinearEquiv`. -/
theorem isHomogeneous_linearSubstOfLinearEquiv_iff [Fintype σ]
    (T : (σ → R) ≃ₗ[R] (σ → R)) {d : ℕ} {p : MvPolynomial σ R} :
    (linearSubstOfLinearEquiv T p).IsHomogeneous d ↔ p.IsHomogeneous d := by
  rw [← linearSubstRectOfLinearEquiv_self]
  exact isHomogeneous_linearSubstRectOfLinearEquiv_iff T

end LinearEquivSubst

end MvPolynomial

/-! ### Part 2: Hessian covariance and cone preservation -/

namespace Optimization.SumOfSquares

open MvPolynomial

section HessianCovarianceAndPreservation

variable {σ τ R : Type*}

/-- **Hessian Matrix Chain Rule**: for any `A : Matrix σ τ ℝ` and `p : MvPolynomial σ ℝ`,
`hessianMatrix (linearSubstRect A p) = (A.map C)ᵀ * (hessianMatrix p).map (linearSubstRect A) *
A.map C`. -/
theorem hessianMatrix_linearSubstRect [Fintype σ] [Fintype τ] (A : Matrix σ τ ℝ)
    (p : MvPolynomial σ ℝ) :
    hessianMatrix (linearSubstRect A p) =
      (A.map (C : ℝ →+* MvPolynomial τ ℝ))ᵀ *
        (hessianMatrix p).map (linearSubstRect A) *
        A.map (C : ℝ →+* MvPolynomial τ ℝ) := by
  refine Matrix.ext fun j k ↦ ?_
  rw [hessianMatrix_apply, pderiv_linearSubstRect, map_sum]
  simp only [pderiv_C_mul, pderiv_linearSubstRect, Finset.mul_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hessianMatrix_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Square specialization of `hessianMatrix_linearSubstRect` for `MvPolynomial.linearSubst`. -/
theorem hessianMatrix_linearSubst [Fintype σ] (M : Matrix σ σ ℝ) (p : MvPolynomial σ ℝ) :
    hessianMatrix (linearSubst M p) =
      (M.map (C : ℝ →+* MvPolynomial σ ℝ))ᵀ *
        (hessianMatrix p).map (linearSubst M) *
        M.map (C : ℝ →+* MvPolynomial σ ℝ) := by
  simpa only [linearSubstRect_self] using hessianMatrix_linearSubstRect M p

/-- **Hessian Form Covariance** under `linearSubstRect`:
`eval (Sum.elim y w) (hessianForm (linearSubstRect A p)) = eval (Sum.elim (A *ᵥ y) (A *ᵥ w))
(hessianForm p)`. -/
theorem eval_hessianForm_linearSubstRect [Fintype σ] [Fintype τ] (A : Matrix σ τ ℝ)
    (p : MvPolynomial σ ℝ) (y w : τ → ℝ) :
    eval (Sum.elim y w) (hessianForm (linearSubstRect A p)) =
      eval (Sum.elim (A *ᵥ y) (A *ᵥ w)) (hessianForm p) := by
  rw [eval_hessianForm_eq_dotProduct_mulVec, eval_hessianForm_eq_dotProduct_mulVec,
    hessianMatrix_linearSubstRect]
  have hmap :
      ((A.map (C : ℝ →+* MvPolynomial τ ℝ))ᵀ * (hessianMatrix p).map (linearSubstRect A) *
          A.map (C : ℝ →+* MvPolynomial τ ℝ)).map (eval y) =
        Aᵀ * (hessianMatrix p).map (eval (A *ᵥ y)) * A := by
    refine Matrix.ext fun j k ↦ ?_
    simp [Matrix.mul_apply]
  rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- **Hessian Form Covariance** under `linearSubstRectOfLinearEquiv`. -/
theorem eval_hessianForm_linearSubstRectOfLinearEquiv [Fintype σ] [Fintype τ]
    (T : (τ → ℝ) ≃ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) (y w : τ → ℝ) :
    eval (Sum.elim y w) (hessianForm (linearSubstRectOfLinearEquiv T p)) =
      eval (Sum.elim (T y) (T w)) (hessianForm p) := by
  classical
  rw [linearSubstRectOfLinearEquiv_apply, eval_hessianForm_linearSubstRect,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]

/-- **Hessian Form Covariance** under `linearSubstOfLinearEquiv`. -/
theorem eval_hessianForm_linearSubstOfLinearEquiv [Fintype σ]
    (T : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) (y w : σ → ℝ) :
    eval (Sum.elim y w) (hessianForm (linearSubstOfLinearEquiv T p)) =
      eval (Sum.elim (T y) (T w)) (hessianForm p) := by
  rw [← linearSubstRectOfLinearEquiv_self, eval_hessianForm_linearSubstRectOfLinearEquiv]

/-- Rectangular linear pullback preserves sums of squares. -/
theorem IsSumSq.linearSubstRect [Fintype τ] [CommSemiring R] {A : Matrix σ τ R}
    {p : MvPolynomial σ R} (hp : IsSumSq p) :
    IsSumSq (MvPolynomial.linearSubstRect A p) :=
  hp.map (MvPolynomial.linearSubstRect A)

/-- Rectangular linear pullback preserves global convexity. -/
theorem ConvexOn.linearSubstRect [Fintype τ] (A : Matrix σ τ ℝ) {p : MvPolynomial σ ℝ}
    (hp : ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p)) :
    ConvexOn ℝ Set.univ (fun y : τ → ℝ ↦ eval y (MvPolynomial.linearSubstRect A p)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [eval_linearSubstRect, smul_eq_mul]
  have hvec : A *ᵥ (a • x + b • y) = a • (A *ᵥ x) + b • (A *ᵥ y) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [hvec]
  simpa only [smul_eq_mul] using
    hp.2 (Set.mem_univ (A *ᵥ x)) (Set.mem_univ (A *ᵥ y)) ha hb hab

/-- Rectangular linear pullback preserves SOS-convexity. -/
theorem IsSOSConvex.linearSubstRect [Finite σ] [Fintype τ] (A : Matrix σ τ ℝ)
    {p : MvPolynomial σ ℝ} (hp : IsSOSConvex p) :
    IsSOSConvex (MvPolynomial.linearSubstRect A p) := by
  cases nonempty_fintype σ
  rw [isSOSConvex_iff, isSOSMatrix_iff] at hp ⊢
  obtain ⟨s, V, hV⟩ := hp
  refine ⟨s, V.map (MvPolynomial.linearSubstRect A) * A.map (C : ℝ →+* MvPolynomial τ ℝ), ?_⟩
  rw [hessianMatrix_linearSubstRect, hV]
  have h1 : (V.map (MvPolynomial.linearSubstRect A))ᵀ * V.map (MvPolynomial.linearSubstRect A) =
      (Vᵀ * V).map (MvPolynomial.linearSubstRect A) := by
    refine Matrix.ext fun i l ↦ ?_
    simp [Matrix.mul_apply]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V.map (MvPolynomial.linearSubstRect A))ᵀ, h1]

/-- Bidirectional preservation of `IsSumSq` under `linearSubstRectOfLinearEquiv`. -/
theorem isSumSq_linearSubstRectOfLinearEquiv_iff [Fintype σ] [Fintype τ] [CommSemiring R]
    (T : (τ → R) ≃ₗ[R] (σ → R)) (p : MvPolynomial σ R) :
    IsSumSq (linearSubstRectOfLinearEquiv T p) ↔ IsSumSq p :=
  ⟨fun h ↦ by
    have h' := h.map (linearSubstRectOfLinearEquiv T).symm
    rwa [AlgEquiv.symm_apply_apply] at h',
   fun h ↦ h.map (linearSubstRectOfLinearEquiv T)⟩

/-- Bidirectional preservation of global convexity under `linearSubstRectOfLinearEquiv`. -/
theorem convexOn_linearSubstRectOfLinearEquiv_iff [Fintype σ] [Fintype τ]
    (T : (τ → ℝ) ≃ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    ConvexOn ℝ Set.univ (fun y : τ → ℝ ↦ eval y (linearSubstRectOfLinearEquiv T p)) ↔
      ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p) := by
  classical
  constructor
  · intro h
    have h' := ConvexOn.linearSubstRect (LinearMap.toMatrix' T.symm.toLinearMap) h
    have heq : ∀ x : σ → ℝ,
        eval x (linearSubstRect (LinearMap.toMatrix' T.symm.toLinearMap)
          (linearSubstRectOfLinearEquiv T p)) = eval x p := fun x ↦ by
      rw [← linearSubstRectOfLinearEquiv_apply, ← linearSubstRectOfLinearEquiv_symm,
        AlgEquiv.symm_apply_apply]
    simpa only [heq] using h'
  · intro h
    rw [linearSubstRectOfLinearEquiv_apply]
    exact ConvexOn.linearSubstRect _ h

/-- Bidirectional preservation of SOS-convexity under `linearSubstRectOfLinearEquiv`. -/
theorem isSOSConvex_linearSubstRectOfLinearEquiv_iff [Fintype σ] [Fintype τ]
    (T : (τ → ℝ) ≃ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    IsSOSConvex (linearSubstRectOfLinearEquiv T p) ↔ IsSOSConvex p := by
  classical
  constructor
  · intro h
    have h' := h.linearSubstRect (LinearMap.toMatrix' T.symm.toLinearMap)
    rwa [← linearSubstRectOfLinearEquiv_apply, ← linearSubstRectOfLinearEquiv_symm,
      AlgEquiv.symm_apply_apply] at h'
  · intro h
    rw [linearSubstRectOfLinearEquiv_apply]
    exact h.linearSubstRect _

/-- Bidirectional preservation of `IsSumSq` under `linearSubstOfLinearEquiv`. -/
theorem isSumSq_linearSubstOfLinearEquiv_iff [Fintype σ] [CommSemiring R]
    (T : (σ → R) ≃ₗ[R] (σ → R)) (p : MvPolynomial σ R) :
    IsSumSq (linearSubstOfLinearEquiv T p) ↔ IsSumSq p := by
  rw [← linearSubstRectOfLinearEquiv_self]
  exact isSumSq_linearSubstRectOfLinearEquiv_iff T p

/-- Bidirectional preservation of global convexity under `linearSubstOfLinearEquiv`. -/
theorem convexOn_linearSubstOfLinearEquiv_iff [Fintype σ]
    (T : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x (linearSubstOfLinearEquiv T p)) ↔
      ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p) := by
  rw [← linearSubstRectOfLinearEquiv_self]
  exact convexOn_linearSubstRectOfLinearEquiv_iff T p

/-- Bidirectional preservation of SOS-convexity under `linearSubstOfLinearEquiv`. -/
theorem isSOSConvex_linearSubstOfLinearEquiv_iff [Fintype σ]
    (T : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    IsSOSConvex (linearSubstOfLinearEquiv T p) ↔ IsSOSConvex p := by
  rw [← linearSubstRectOfLinearEquiv_self]
  exact isSOSConvex_linearSubstRectOfLinearEquiv_iff T p

end HessianCovarianceAndPreservation

/-! ### Part 3: Reznick's Zero-Translation Invariance -/

section ReznickZeroTranslation

variable {σ : Type*}

/-- **Reznick's Zero-Translation Invariance**: if a homogeneous polynomial `p : MvPolynomial σ ℝ`
of degree `d` is globally convex on `σ → ℝ` and vanishes at `z : σ → ℝ`, then `p` is invariant
under translation in direction `z`, i.e. `eval (x + t • z) p = eval x p` for all `x` and `t`. -/
theorem eval_add_smul_eq_of_convexOn_of_isHomogeneous {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous d) (hconv : ConvexOn ℝ Set.univ (fun x : σ → ℝ ↦ eval x p))
    {z : σ → ℝ} (hz : eval z p = 0) :
    ∀ (x : σ → ℝ) (t : ℝ), eval (x + t • z) p = eval x p := by
  have hle : ∀ (x : σ → ℝ) (t : ℝ), eval (x + t • z) p ≤ eval x p := by
    intro x t
    have hbound : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        eval (x + t • z) p ≤ ((1 - θ) / (1 - θ) ^ d) * eval x p := by
      intro θ hθ
      have hθ0 : 0 < θ := hθ.1
      have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
      have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ (((1 - θ) * t / θ) • z))
        hθ1.le hθ0.le (sub_add_cancel 1 θ)
      have hvec : (1 - θ) • x + θ • (((1 - θ) * t / θ) • z) = (1 - θ) • (x + t • z) := by
        rw [smul_smul, mul_div_cancel₀ _ hθ0.ne', smul_add, smul_smul]
      dsimp only at hineq
      rw [hvec, hp.eval_smul (1 - θ) (x + t • z), hp.eval_smul ((1 - θ) * t / θ) z] at hineq
      simp only [smul_eq_mul, hz, mul_zero, add_zero] at hineq
      have hpow_pos : 0 < (1 - θ) ^ d := pow_pos hθ1 d
      rw [← mul_div_right_comm]
      exact (le_div_iff₀ hpow_pos).mpr (by rw [mul_comm]; exact hineq)
    have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have htend_rhs : Filter.Tendsto (fun θ : ℝ ↦ ((1 - θ) / (1 - θ) ^ d) * eval x p)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (eval x p)) := by
      have hcont : ContinuousAt (fun θ : ℝ ↦ ((1 - θ) / (1 - θ) ^ d) * eval x p) 0 :=
        ((continuousAt_const.sub continuousAt_id).div₀
          ((continuousAt_const.sub continuousAt_id).pow d) (by norm_num)).mul continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
      (Filter.eventually_of_mem hIoo_mem hbound)
  intro x t
  refine le_antisymm (hle x t) ?_
  have hrev := hle (x + t • z) (-t)
  rwa [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at hrev

end ReznickZeroTranslation

/-! ### Part 4: Coordinate reduction via zeroes and witnesses -/

section CoordinateReduction

/-- `rename (Fin.castSucc : Fin n → Fin (n + 1))` preserves global convexity bidirectionally. -/
theorem convexOn_rename_castSucc_iff {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin (n + 1) → ℝ ↦ eval x (q.rename Fin.castSucc)) ↔
      ConvexOn ℝ Set.univ (fun y : Fin n → ℝ ↦ eval y q) := by
  constructor
  · intro h
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have hineq := h.2 (Set.mem_univ (Fin.snoc y₁ 0)) (Set.mem_univ (Fin.snoc y₂ 0)) ha hb hab
    have hsnoc_lin :
        a • Fin.snoc y₁ (0 : ℝ) + b • Fin.snoc y₂ 0 = Fin.snoc (a • y₁ + b • y₂) 0 := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [smul_eq_mul]
    have hev : ∀ y : Fin n → ℝ, eval (Fin.snoc y 0) (q.rename Fin.castSucc) = eval y q := by
      intro y
      have harg : Fin.snoc y 0 ∘ Fin.castSucc = y := by ext i; simp
      rw [eval_rename, harg]
    dsimp only at hineq
    rwa [hsnoc_lin, hev, hev, hev] at hineq
  · intro h
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [eval_rename]
    have hcomp : (a • x₁ + b • x₂) ∘ Fin.castSucc =
        a • (x₁ ∘ Fin.castSucc) + b • (x₂ ∘ Fin.castSucc) := by
      ext i; simp
    rw [hcomp]
    exact h.2 (Set.mem_univ (x₁ ∘ Fin.castSucc)) (Set.mem_univ (x₂ ∘ Fin.castSucc)) ha hb hab

/-- `rename (Fin.castSucc : Fin n → Fin (n + 1))` preserves SOS-convexity bidirectionally. -/
theorem isSOSConvex_rename_castSucc_iff {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    IsSOSConvex (q.rename Fin.castSucc) ↔ IsSOSConvex q := by
  have hhess_cast : ∀ i j : Fin n,
      hessianMatrix (q.rename Fin.castSucc) (Fin.castSucc i) (Fin.castSucc j) =
        (hessianMatrix q i j).rename Fin.castSucc := fun i j ↦ by
    simp only [hessianMatrix_apply, pderiv_rename (Fin.castSucc_injective n)]
  have hhess_last : ∀ k : Fin (n + 1),
      hessianMatrix (q.rename Fin.castSucc) k (Fin.last n) = 0 := fun k ↦ by
    have hnot : Fin.last n ∉ (q.rename Fin.castSucc).vars := by
      intro hmem
      have hsub := vars_rename (f := (Fin.castSucc : Fin n → Fin (n + 1))) q hmem
      rw [Finset.mem_image] at hsub
      obtain ⟨i, _, hi⟩ := hsub
      exact Fin.castSucc_ne_last i hi
    rw [hessianMatrix_apply, pderiv_eq_zero_of_notMem_vars hnot, map_zero]
  constructor
  · intro h
    rw [isSOSConvex_iff, isSOSMatrix_iff] at h ⊢
    obtain ⟨s, W, hW⟩ := h
    let π : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
      aeval (Fin.snoc X 0)
    have hcomp : ∀ r : MvPolynomial (Fin n) ℝ, π (r.rename Fin.castSucc) = r := fun r ↦ by
      rw [aeval_rename]
      have harg : (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℝ) 0) ∘ Fin.castSucc = X := by
        ext i; simp
      rw [harg, aeval_X_left, AlgHom.id_apply]
    refine ⟨s, Matrix.of fun r j ↦ π (W r (Fin.castSucc j)), Matrix.ext fun i j ↦ ?_⟩
    have hij := congrFun (congrFun hW (Fin.castSucc i)) (Fin.castSucc j)
    rw [hhess_cast i j] at hij
    have hp := congrArg π hij
    rw [hcomp] at hp
    simpa [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul] using hp
  · intro h
    rw [isSOSConvex_iff, isSOSMatrix_iff] at h ⊢
    obtain ⟨s, V, hV⟩ := h
    refine ⟨s, Matrix.of fun r k ↦ Fin.lastCases 0 (fun j ↦ (V r j).rename Fin.castSucc) k, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [hhess_last]
      simp [Matrix.mul_apply, Function.swap]
    · have hsym : hessianMatrix (q.rename Fin.castSucc) (Fin.last n) (Fin.castSucc j') =
          hessianMatrix (q.rename Fin.castSucc) (Fin.castSucc j') (Fin.last n) := by
        simp only [hessianMatrix_apply, pderiv_comm]
      rw [hsym, hhess_last]
      simp [Matrix.mul_apply, Function.swap]
    · rw [hhess_last]
      simp [Matrix.mul_apply, Function.swap]
    · have hij := congrFun (congrFun hV i') j'
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij
      rw [hhess_cast i' j', hij, map_sum]
      simp [Matrix.mul_apply, Function.swap]

/-- **Coordinate Reduction via Zeroes (General `T` Form)**: if `p : MvPolynomial (Fin (n + 1)) ℝ`
is homogeneous of degree `d` and globally convex, `eval z p = 0`, and
`T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)` sends `Pi.single (Fin.last n) 1` to `z`, then
there exists `q : MvPolynomial (Fin n) ℝ` such that `linearSubstOfLinearEquiv T p = q.rename
Fin.castSucc`, `n = 0 → q = 0`, `q` is homogeneous of degree `d` and globally convex, and
`IsSumSq`/`IsSOSConvex` match between `p` and `q`. -/
theorem exists_rename_castSucc_of_eval_eq_zero_of_linearEquiv {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin (n + 1) → ℝ ↦ eval x p))
    {z : Fin (n + 1) → ℝ} (hz : eval z p = 0)
    (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : T (Pi.single (Fin.last n) 1) = z) :
    ∃ q : MvPolynomial (Fin n) ℝ,
      linearSubstOfLinearEquiv T p = q.rename Fin.castSucc ∧
      (n = 0 → q = 0) ∧
      q.IsHomogeneous d ∧
      ConvexOn ℝ Set.univ (fun y : Fin n → ℝ ↦ eval y q) ∧
      (IsSumSq p ↔ IsSumSq q) ∧
      (IsSOSConvex p ↔ IsSOSConvex q) := by
  let π : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    aeval (Fin.snoc X 0)
  let q : MvPolynomial (Fin n) ℝ := π (linearSubstOfLinearEquiv T p)
  have heval_pi : ∀ (y : Fin n → ℝ) (f : MvPolynomial (Fin (n + 1)) ℝ),
      eval y (π f) = eval (Fin.snoc y 0) f := fun y f ↦ by
    have hring : (eval y : MvPolynomial (Fin n) ℝ →+* ℝ).comp π.toRingHom =
        eval (Fin.snoc y 0) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun k ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [π]
    exact RingHom.congr_fun hring f
  have hred : linearSubstOfLinearEquiv T p = q.rename Fin.castSucc := by
    refine MvPolynomial.funext fun x ↦ ?_
    let y : Fin n → ℝ := x ∘ Fin.castSucc
    let t : ℝ := x (Fin.last n)
    have hx : x = Fin.snoc y 0 + t • Pi.single (Fin.last n) 1 := by
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [t]
      · simp [y, Fin.castSucc_ne_last i]
    have hTx : T x = T (Fin.snoc y 0) + t • z := by
      rw [hx, map_add, map_smul, hT]
    have hev_lhs : eval x (linearSubstOfLinearEquiv T p) = eval (Fin.snoc y 0)
        (linearSubstOfLinearEquiv T p) := by
      rw [eval_linearSubstOfLinearEquiv, eval_linearSubstOfLinearEquiv, hTx,
        eval_add_smul_eq_of_convexOn_of_isHomogeneous hp hconv hz]
    have hev_rhs : eval x (q.rename Fin.castSucc) = eval y q := eval_rename _ _ _
    rw [hev_lhs, hev_rhs, heval_pi]
  have hn0 : n = 0 → q = 0 := by
    intro hn
    subst hn
    refine MvPolynomial.funext fun y ↦ ?_
    have hsnoc0 : (Fin.snoc y 0 : Fin 1 → ℝ) = 0 := by
      ext k
      have hk : k = Fin.last 0 := Fin.eq_zero k
      rw [hk, Fin.snoc_last, Pi.zero_apply]
    rw [heval_pi, hsnoc0, eval_linearSubstOfLinearEquiv, map_zero]
    have hz0 := eval_add_smul_eq_of_convexOn_of_isHomogeneous hp hconv hz 0 1
    simpa [hz] using hz0.symm
  have hTp_hom : (linearSubstOfLinearEquiv T p).IsHomogeneous d :=
    (isHomogeneous_linearSubstOfLinearEquiv_iff T).mpr hp
  have hTp_conv : ConvexOn ℝ Set.univ
      (fun x : Fin (n + 1) → ℝ ↦ eval x (linearSubstOfLinearEquiv T p)) :=
    (convexOn_linearSubstOfLinearEquiv_iff T p).mpr hconv
  have hq_hom : q.IsHomogeneous d :=
    (IsHomogeneous.rename_isHomogeneous_iff (Fin.castSucc_injective n)).mp (hred ▸ hTp_hom)
  have hq_conv : ConvexOn ℝ Set.univ (fun y : Fin n → ℝ ↦ eval y q) :=
    (convexOn_rename_castSucc_iff q).mp (hred ▸ hTp_conv)
  have hq_sumsq : IsSumSq p ↔ IsSumSq q := by
    rw [← isSumSq_linearSubstOfLinearEquiv_iff T p, hred,
      MvPolynomial.isSumSq_rename_iff (Fin.castSucc_injective n)]
  have hq_sos : IsSOSConvex p ↔ IsSOSConvex q := by
    rw [← isSOSConvex_linearSubstOfLinearEquiv_iff T p, hred, isSOSConvex_rename_castSucc_iff]
  exact ⟨q, hred, hn0, hq_hom, hq_conv, hq_sumsq, hq_sos⟩

/-- Explicit linear automorphism of `Fin (n + 1) → ℝ` sending `Pi.single (Fin.last n) 1` to `z`,
constructed by swapping coordinate `i₀` (where `z i₀ ≠ 0`) with `Fin.last n` and applying an
elementary shear sending `Pi.single i₀ 1` to `z`. -/
private noncomputable def swapShearEquiv {n : ℕ} (z : Fin (n + 1) → ℝ)
    {i₀ : Fin (n + 1)} (hi₀ : z i₀ ≠ 0) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  let perm : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ (Fin.last n)
  let P : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ perm.symm
  let e₀ : Fin (n + 1) → ℝ := Pi.single i₀ 1
  let c : ℝ := z i₀
  let S : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun v ↦ v + (v i₀) • (z - e₀)
      map_add' := fun u v ↦ by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        ring
      map_smul' := fun a v ↦ by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, RingHom.id_apply]
        ring
      invFun := fun w ↦ w - (c⁻¹ * w i₀) • (z - e₀)
      left_inv := fun v ↦ by
        ext k
        have hi : (v + (v i₀) • (z - e₀)) i₀ = c * v i₀ := by
          simp [e₀, c]
          ring
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hi]
        dsimp [c]
        rw [← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
        ring
      right_inv := fun w ↦ by
        ext k
        have hi : (w - (c⁻¹ * w i₀) • (z - e₀)) i₀ = c⁻¹ * w i₀ := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e₀, Pi.single_eq_same]
          calc w i₀ - c⁻¹ * w i₀ * (z i₀ - 1)
              = w i₀ - (c⁻¹ * c) * w i₀ + c⁻¹ * w i₀ := by dsimp [c]; ring
            _ = c⁻¹ * w i₀ := by rw [inv_mul_cancel₀ hi₀, one_mul, sub_self, zero_add]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, Pi.sub_apply]
        ring }
  P.trans S

private lemma swapShearEquiv_apply_last {n : ℕ} (z : Fin (n + 1) → ℝ)
    {i₀ : Fin (n + 1)} (hi₀ : z i₀ ≠ 0) :
    swapShearEquiv z hi₀ (Pi.single (Fin.last n) 1) = z := by
  have hP : LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap i₀ (Fin.last n)).symm
      (Pi.single (Fin.last n) (1 : ℝ)) = Pi.single i₀ 1 := by
    ext k
    simp only [LinearEquiv.funCongrLeft_apply, Equiv.symm_swap, Pi.single_apply]
    by_cases hk : k = i₀
    · subst hk; simp
    · have hk' : Equiv.swap i₀ (Fin.last n) k ≠ Fin.last n := by
        intro heq
        exact hk ((Equiv.swap i₀ (Fin.last n)).injective
          (heq.trans (Equiv.swap_apply_left _ _).symm))
      simp [hk, hk']
  dsimp only [swapShearEquiv]
  rw [LinearEquiv.trans_apply, hP]
  ext k
  simp [Pi.single_apply]

/-- **Coordinate Reduction via Zeroes (Existential Form)**: if `p : MvPolynomial (Fin (n + 1)) ℝ`
is homogeneous of degree `d` and globally convex and vanishes at a nonzero vector `z ≠ 0`, then
there exist an explicit linear automorphism `T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)`
sending `Pi.single (Fin.last n) 1` to `z` and a degree-`d` homogeneous convex polynomial
`q : MvPolynomial (Fin n) ℝ` (with `q = 0` when `n = 0`) such that
`linearSubstOfLinearEquiv T p = q.rename Fin.castSucc`, `IsSumSq p ↔ IsSumSq q`, and
`IsSOSConvex p ↔ IsSOSConvex q`. -/
theorem exists_linearEquiv_rename_castSucc_of_eval_eq_zero {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin (n + 1) → ℝ ↦ eval x p))
    {z : Fin (n + 1) → ℝ} (hz : eval z p = 0) (hz0 : z ≠ 0) :
    ∃ (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (q : MvPolynomial (Fin n) ℝ),
      T (Pi.single (Fin.last n) 1) = z ∧
      linearSubstOfLinearEquiv T p = q.rename Fin.castSucc ∧
      (n = 0 → q = 0) ∧
      q.IsHomogeneous d ∧
      ConvexOn ℝ Set.univ (fun y : Fin n → ℝ ↦ eval y q) ∧
      (IsSumSq p ↔ IsSumSq q) ∧
      (IsSOSConvex p ↔ IsSOSConvex q) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz0
  let T := swapShearEquiv z hi₀
  have hT : T (Pi.single (Fin.last n) 1) = z := swapShearEquiv_apply_last z hi₀
  obtain ⟨q, hred, hn0, hq_hom, hq_conv, hq_ss, hq_sos⟩ :=
    exists_rename_castSucc_of_eval_eq_zero_of_linearEquiv hp hconv hz T hT
  exact ⟨T, q, hT, hred, hn0, hq_hom, hq_conv, hq_ss, hq_sos⟩

/-! ### Nontrivial positive and negative witnesses -/

/-- Positive `[Nontrivial]` `Fin 3 → Fin 2` zero-reduction witness: `p = (X 0 + X 1) ^ 4` is
quartic, SOS-convex, globally convex, and vanishes at `z = ![1, -1, 0] ≠ 0`, reducing under an
explicit linear equivalence `T` with `T (Pi.single 2 1) = z` to
`q = X 0 ^ 4 : MvPolynomial (Fin 2) ℝ` and also witnessing the existential reduction theorem. -/
theorem zero_reduction_quartic_fin_three_witness :
    let p : MvPolynomial (Fin 3) ℝ := (X 0 + X 1) ^ 4
    let z : Fin 3 → ℝ := ![1, -1, 0]
    p.IsHomogeneous 4 ∧
      IsSOSConvex p ∧
      ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) ∧
      eval z p = 0 ∧
      z ≠ 0 ∧
      (∃ (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)),
        T (Pi.single (Fin.last 2) 1) = z ∧
        linearSubstOfLinearEquiv T p =
          ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4).rename Fin.castSucc) := by
  let p : MvPolynomial (Fin 3) ℝ := (X 0 + X 1) ^ 4
  let z : Fin 3 → ℝ := ![1, -1, 0]
  have hp4 : p.IsHomogeneous 4 := by
    have h1 : (X (0 : Fin 3) + X 1 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      (isHomogeneous_X ℝ 0).add (isHomogeneous_X ℝ 1)
    simpa only [p, one_mul, mul_one] using h1.pow 4
  have hsos : IsSOSConvex p := by
    let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j.val < 2 then 1 else 0
    have hpull : linearSubstRect A ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 4) = p := by
      have hX : linearSubstRect A (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) = X 0 + X 1 := by
        simp [A, linearSubstRect_X, Fin.sum_univ_three]
      rw [map_pow, hX]
    have hbase : IsSOSConvex ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 4) := by
      simpa only [show 2 * 2 = 4 by norm_num] using isSOSConvex_X_pow_even (0 : Fin 1) 2
    rw [← hpull]
    exact hbase.linearSubstRect A
  have hconv : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) := hsos.convexOn
  have hz : eval z p = 0 := by
    simp [p, z]
  have hz0 : z ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [z] at h0
  let T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun y ↦ ![y 0 + y 2, -y 2, y 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a y ↦ by
        ext i; fin_cases i <;> simp; ring
      invFun := fun x ↦ ![x 0 + x 1, x 2, -x 1]
      left_inv := fun y ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by
        ext i; fin_cases i <;> simp }
  have hT : T (Pi.single (Fin.last 2) 1) = z := by
    ext i
    fin_cases i <;> simp [T, z]
  have hred : linearSubstOfLinearEquiv T p =
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4).rename Fin.castSucc := by
    refine MvPolynomial.funext fun y ↦ ?_
    simp only [p, T, eval_linearSubstOfLinearEquiv, eval_rename, map_pow, map_add, eval_X,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Function.comp_apply, Fin.castSucc_zero]
    ring
  exact ⟨hp4, hsos, hconv, hz, hz0, T, hT, hred⟩

/-- Negative `[Nontrivial]` `Fin 2` witness: `-(X 0 ^ 2)` is homogeneous of degree `2`, yet for
every linear automorphism `T : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)` the pullback
`linearSubstOfLinearEquiv T (-(X 0 ^ 2))` fails both global convexity and SOS-convexity. -/
theorem not_convexOn_not_isSOSConvex_linearSubstOfLinearEquiv_neg_X_zero_sq
    (T : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    let p : MvPolynomial (Fin 2) ℝ := -(X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2
    p.IsHomogeneous 2 ∧
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x (linearSubstOfLinearEquiv T p)) ∧
      ¬ IsSOSConvex (linearSubstOfLinearEquiv T p) := by
  let p : MvPolynomial (Fin 2) ℝ := -(X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2
  have hp2 : p.IsHomogeneous 2 := ((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).neg
  have hnot_sos : ¬ IsSOSConvex (linearSubstOfLinearEquiv T p) := by
    rw [isSOSConvex_linearSubstOfLinearEquiv_iff]
    exact not_isSOSConvex_neg_X_zero_sq
  have hnot_conv :
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x (linearSubstOfLinearEquiv T p)) := by
    rw [convexOn_linearSubstOfLinearEquiv_iff]
    intro hc
    have hmid := hc.2 (Set.mem_univ (![1, 0] : Fin 2 → ℝ)) (Set.mem_univ (![-1, 0] : Fin 2 → ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h0 : (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![-1, 0] : Fin 2 → ℝ) = 0 := by
      ext i; fin_cases i <;> simp
    rw [h0] at hmid
    simp [p, smul_eq_mul] at hmid
    linarith
  exact ⟨hp2, hnot_conv, hnot_sos⟩

/-- Sharpness `[Nontrivial]` `Fin 2` witness for Reznick's zero-translation theorem:
`p = X 0 * X 1` is homogeneous of degree `2` and vanishes at `z = ![1, 0] ≠ 0`, yet fails global
convexity and fails zero-translation invariance along `z`. -/
theorem not_zeroTranslation_nonconvex_quad_witness :
    let p : MvPolynomial (Fin 2) ℝ := X 0 * X 1
    let z : Fin 2 → ℝ := ![1, 0]
    p.IsHomogeneous 2 ∧
      eval z p = 0 ∧
      z ≠ 0 ∧
      ¬ (∀ (x : Fin 2 → ℝ) (t : ℝ), eval (x + t • z) p = eval x p) ∧
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p) := by
  let p : MvPolynomial (Fin 2) ℝ := X 0 * X 1
  let z : Fin 2 → ℝ := ![1, 0]
  have hp2 : p.IsHomogeneous 2 := by
    simpa only [one_add_one_eq_two] using
      (isHomogeneous_X ℝ (0 : Fin 2)).mul (isHomogeneous_X ℝ (1 : Fin 2))
  have hz : eval z p = 0 := by simp [p, z]
  have hz0 : z ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [z] at h0
  have hnot_inv : ¬ (∀ (x : Fin 2 → ℝ) (t : ℝ), eval (x + t • z) p = eval x p) := by
    intro h
    have h1 := h ![0, 1] 1
    simp [p, z] at h1
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p) :=
    fun hconv ↦ hnot_inv (eval_add_smul_eq_of_convexOn_of_isHomogeneous hp2 hconv hz)
  exact ⟨hp2, hz, hz0, hnot_inv, hnot_conv⟩

end CoordinateReduction

end Optimization.SumOfSquares
