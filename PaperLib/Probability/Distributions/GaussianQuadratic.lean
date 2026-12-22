module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

/-!
# Exponential Integrals of Shifted Gaussian Quadratic Forms

For a centered nondegenerate multivariate Gaussian `N(0, W)` on `EuclideanSpace ℝ ι`, a real
symmetric matrix `P`, a shift `z`, and a scalar `θ` such that the precision pencil
`S := W⁻¹ - (2 * θ) • P` is positive definite, completing the square in the Gaussian density
evaluates the shifted exponential quadratic integral
$$\int \exp(\theta \langle z + w, P (z + w)\rangle)\, \mathrm{d}\mathcal{N}(0, W)(w)
  = \frac{\exp(\theta \langle z, \widetilde{P} z\rangle)}{\sqrt{\det(S W)}},$$
where $\widetilde{P} := P + 2\theta\, P S^{-1} P$. When `P` is positive semidefinite (respectively
positive definite), the updated quadratic matrix $\widetilde{P}$ preserves positive
semidefiniteness (respectively positive definiteness) across both signs of `θ`, proved algebraically
via the Woodbury matrix identity without eigenvalue-multiplicity reductions. At `z = 0`, the exact
integrability threshold reduces to positive definiteness of `W⁻¹ - (2 * θ) • P`.

## Main declarations

* `Matrix.posSemidef_add_two_mul_smul_inv_mul`: positive semidefiniteness of
  `P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)` when `P.PosSemidef`, `W.PosDef`, and
  `(W⁻¹ - (2 * θ) • P).PosDef`.
* `Matrix.posDef_add_two_mul_smul_inv_mul`: positive definiteness of
  `P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)` when `P.PosDef`, `W.PosDef`, and
  `(W⁻¹ - (2 * θ) • P).PosDef`.
* `Matrix.dotProduct_mulVec_add_completeSquare`, `Matrix.inner_toEuclideanLin_add_completeSquare`:
  completion-of-squares identities in `ι → ℝ` and `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.integrable_exp_mul_quad_add_multivariateGaussian_of_isSymm`,
  `ProbabilityTheory.integrable_exp_mul_quad_add_multivariateGaussian`: integrability of
  `w ↦ exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)` under `multivariateGaussian 0 W`.
* `ProbabilityTheory.integral_exp_mul_quad_add_multivariateGaussian_of_isSymm`,
  `ProbabilityTheory.integral_exp_mul_quad_add_multivariateGaussian`: closed-form Bochner
  integral evaluation.
* `ProbabilityTheory.lintegral_ofReal_exp_mul_quad_add_multivariateGaussian_of_isSymm`,
  `ProbabilityTheory.lintegral_ofReal_exp_mul_quad_add_multivariateGaussian`: extended-nonnegative
  Lebesgue integral forms.
* `ProbabilityTheory.HasLaw.integrable_exp_mul_quad_add_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.integral_exp_mul_quad_add_multivariateGaussian_of_isSymm`,
  `ProbabilityTheory.HasLaw.integral_exp_mul_quad_add_multivariateGaussian`: `HasLaw` forms for
  random vectors with law `multivariateGaussian 0 W`.
* `ProbabilityTheory.integrable_exp_mul_quad_multivariateGaussian_iff`: exact `↔` integrability
  criterion at `z = 0`.
* `ProbabilityTheory.exists_exp_mul_quad_add_multivariateGaussian_fin_two_witness`: non-diagonal
  `Fin 2` evaluation witness and divergence sharpness witness.

## References

* Yeongjun Jang, *On the invariance of risk-sensitive LQR gain under input randomization*,
  arXiv:2609.02363 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Matrix

section WoodburyPositivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posSemidef_conj_inv_mul {P S : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (hS : S.PosDef) : (P * S⁻¹ * P).PosSemidef := by
  have h := hS.inv.posSemidef.conjTranspose_mul_mul_same P
  rwa [hP.eq] at h

/-- For a positive-semidefinite matrix `P` and a positive-definite matrix `W` such that
`W⁻¹ - (2 * θ) • P` is positive definite, the updated quadratic matrix
`P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)` is positive semidefinite. -/
theorem posSemidef_add_two_mul_smul_inv_mul {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef) :
    (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).PosSemidef := by
  rcases le_or_gt 0 θ with hθ | hθ
  · exact hP.add ((posSemidef_conj_inv_mul hP.isHermitian hS).smul (by linarith))
  · set α : ℝ := -2 * θ
    have hα : 0 < α := by dsimp [α]; linarith
    have h2θ : 2 * θ = -α := by dsimp [α]; ring
    set S : Matrix ι ι ℝ := W⁻¹ - (2 * θ) • P
    have hS_eq : S = W⁻¹ + α • P := by simp [S, h2θ, neg_smul, sub_neg_eq_add]
    set X : Matrix ι ι ℝ := CFC.sqrt P
    have hX : X.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)
    have hXX : X * X = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
    have hXWX : (X * W * X).PosSemidef := by
      have h := hW.posSemidef.conjTranspose_mul_mul_same X
      rwa [hX.isHermitian.eq] at h
    set M : Matrix ι ι ℝ := 1 + α • (X * W * X)
    have hM : M.PosDef := Matrix.PosDef.one.add_posSemidef (hXWX.smul hα.le)
    have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    have hW_mul : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW_det
    have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
    set N : Matrix ι ι ℝ := 1 - α • (X * S⁻¹ * X)
    have hMN : M * N = 1 := by
      have hterm : (α • (X * W * X)) * (α • (X * S⁻¹ * X)) =
          α • (X * W * (α • P) * S⁻¹ * X) := by
        calc (α • (X * W * X)) * (α • (X * S⁻¹ * X))
            = α • ((X * W * X) * (α • (X * S⁻¹ * X))) := Matrix.smul_mul _ _ _
          _ = α • (X * W * (X * (α • X)) * S⁻¹ * X) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = α • (X * W * (α • (X * X)) * S⁻¹ * X) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]
          _ = α • (X * W * (α • P) * S⁻¹ * X) := by rw [hXX]
      have hdiff : α • (X * W * X) - α • (X * W * (α • P) * S⁻¹ * X) =
          α • (X * S⁻¹ * X) := by
        have hinner : X * W * X - X * W * (α • P) * S⁻¹ * X =
            X * W * ((S - α • P) * S⁻¹) * X := by
          calc X * W * X - X * W * (α • P) * S⁻¹ * X
              = X * W * (S * S⁻¹) * X - X * W * (α • P) * S⁻¹ * X := by
                rw [hS_mul, Matrix.mul_one]
            _ = X * W * (S * S⁻¹ - (α • P) * S⁻¹) * X := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
            _ = X * W * ((S - α • P) * S⁻¹) * X := by rw [← Matrix.sub_mul]
        rw [← smul_sub, hinner, hS_eq, add_sub_cancel_right]
        simp only [← Matrix.mul_assoc, Matrix.mul_assoc X W W⁻¹, hW_mul, Matrix.mul_one]
      calc M * N
          = (1 - α • (X * S⁻¹ * X)) +
              (α • (X * W * X) - (α • (X * W * X)) * (α • (X * S⁻¹ * X))) := by
            simp only [M, N, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
            abel
        _ = (1 - α • (X * S⁻¹ * X)) + α • (X * S⁻¹ * X) := by rw [hterm, hdiff]
        _ = 1 := sub_add_cancel _ _
    have hMinv : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
    have hfac : P + (2 * θ) • (P * S⁻¹ * P) = X * M⁻¹ * X := by
      rw [hMinv, h2θ, neg_smul, ← sub_eq_add_neg]
      calc P - α • (P * S⁻¹ * P)
          = X * X - α • (X * (X * S⁻¹ * X) * X) := by
            rw [← hXX]
            simp only [Matrix.mul_assoc]
        _ = X * (1 - α • (X * S⁻¹ * X)) * X := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
    rw [hfac]
    have hres := hM.inv.posSemidef.conjTranspose_mul_mul_same X
    rwa [hX.isHermitian.eq] at hres

/-- For positive-definite matrices `P` and `W` such that `W⁻¹ - (2 * θ) • P` is positive
definite, the updated quadratic matrix `P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)` is
positive definite. -/
theorem posDef_add_two_mul_smul_inv_mul {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.PosDef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef) :
    (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).PosDef := by
  rcases le_or_gt 0 θ with hθ | hθ
  · exact hP.add_posSemidef ((posSemidef_conj_inv_mul hP.isHermitian hS).smul (by linarith))
  · set α : ℝ := -2 * θ
    have hα : 0 < α := by dsimp [α]; linarith
    have h2θ : 2 * θ = -α := by dsimp [α]; ring
    set S : Matrix ι ι ℝ := W⁻¹ - (2 * θ) • P
    have hS_eq : S = W⁻¹ + α • P := by simp [S, h2θ, neg_smul, sub_neg_eq_add]
    set Q : Matrix ι ι ℝ := P⁻¹ + α • W
    have hQ : Q.PosDef := hP.inv.add (hW.smul hα)
    have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    have hQP : Q * P = W * S := by
      calc (P⁻¹ + α • W) * P
          = P⁻¹ * P + α • (W * P) := by rw [Matrix.add_mul, Matrix.smul_mul]
        _ = 1 + α • (W * P) := by rw [Matrix.nonsing_inv_mul P hP_det]
        _ = W * W⁻¹ + W * (α • P) := by rw [Matrix.mul_nonsing_inv W hW_det, Matrix.mul_smul]
        _ = W * S := by rw [hS_eq, Matrix.mul_add]
    have hQ_mul : Q * (P + (2 * θ) • (P * S⁻¹ * P)) = 1 := by
      rw [h2θ, neg_smul, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.mul_smul]
      have hQP' : Q * P = 1 + α • (W * P) := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul P hP_det]
      have hmid : Q * (P * S⁻¹ * P) = W * P := by
        calc Q * (P * S⁻¹ * P)
            = (Q * P) * S⁻¹ * P := by simp only [Matrix.mul_assoc]
          _ = W * (S * S⁻¹) * P := by rw [hQP]; simp only [Matrix.mul_assoc]
          _ = W * P := by rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
      rw [hQP', hmid, add_sub_cancel_right]
    have hQinv : Q⁻¹ = P + (2 * θ) • (P * S⁻¹ * P) := Matrix.inv_eq_right_inv hQ_mul
    rw [← hQinv]
    exact hQ.inv

end WoodburyPositivity

section CompleteSquare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Completing the square for a shifted quadratic form against an inverse quadratic form in
coordinate dot-product notation (`⬝ᵥ`). -/
theorem dotProduct_mulVec_add_completeSquare {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.IsSymm) (hW : W.IsSymm) (hS : IsUnit (W⁻¹ - (2 * θ) • P))
    (z w : ι → ℝ) :
    -(1 / 2 : ℝ) * (w ⬝ᵥ W⁻¹ *ᵥ w) + θ * ((z + w) ⬝ᵥ P *ᵥ (z + w)) =
      -(1 / 2 : ℝ) *
          ((w - (2 * θ) • ((W⁻¹ - (2 * θ) • P)⁻¹ *ᵥ (P *ᵥ z))) ⬝ᵥ
            (W⁻¹ - (2 * θ) • P) *ᵥ
              (w - (2 * θ) • ((W⁻¹ - (2 * θ) • P)⁻¹ *ᵥ (P *ᵥ z)))) +
        θ * (z ⬝ᵥ (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)) *ᵥ z) := by
  set S : Matrix ι ι ℝ := W⁻¹ - (2 * θ) • P
  set μ : ι → ℝ := (2 * θ) • (S⁻¹ *ᵥ (P *ᵥ z))
  have hWinv : (W⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hW.eq]
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hWinv.eq, hP.eq]
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSμ : S *ᵥ μ = (2 * θ) • (P *ᵥ z) := by
    dsimp only [μ]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_det,
      Matrix.one_mulVec]
  have hwSμ : w ⬝ᵥ S *ᵥ μ = (2 * θ) * (w ⬝ᵥ P *ᵥ z) := by
    rw [hSμ, dotProduct_smul, smul_eq_mul]
  have hPz_vec : P *ᵥ z = z ᵥ* P := by rw [← Matrix.mulVec_transpose, hP.eq]
  have hμSμ : μ ⬝ᵥ S *ᵥ μ = (2 * θ) * (2 * θ) * (z ⬝ᵥ (P * S⁻¹ * P) *ᵥ z) := by
    rw [hSμ]
    dsimp only [μ]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm (S⁻¹ *ᵥ _)]
    nth_rw 1 [hPz_vec]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    ring
  have hwSw : w ⬝ᵥ S *ᵥ w = w ⬝ᵥ W⁻¹ *ᵥ w - (2 * θ) * (w ⬝ᵥ P *ᵥ w) := by
    dsimp only [S]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hzPtilde : z ⬝ᵥ (P + (2 * θ) • (P * S⁻¹ * P)) *ᵥ z =
      z ⬝ᵥ P *ᵥ z + (2 * θ) * (z ⬝ᵥ (P * S⁻¹ * P) *ᵥ z) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hP.add_dotProduct_mulVec_add, hS_symm.sub_dotProduct_mulVec_sub, hwSw, hwSμ, hμSμ, hzPtilde]
  have hzw : z ⬝ᵥ P *ᵥ w = w ⬝ᵥ P *ᵥ z := hP.dotProduct_mulVec_comm (x := z) (y := w)
  rw [hzw]
  ring

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

/-- Completing the square for a shifted quadratic form against an inverse quadratic form on
`EuclideanSpace ℝ ι`. -/
theorem inner_toEuclideanLin_add_completeSquare {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.IsSymm) (hW : W.IsSymm) (hS : IsUnit (W⁻¹ - (2 * θ) • P))
    (z w : EuclideanSpace ℝ ι) :
    -(1 / 2 : ℝ) * ⟪w, W⁻¹.toEuclideanLin w⟫ + θ * ⟪z + w, P.toEuclideanLin (z + w)⟫ =
      -(1 / 2 : ℝ) *
          ⟪w - (2 * θ) • ((W⁻¹ - (2 * θ) • P)⁻¹.toEuclideanLin (P.toEuclideanLin z)),
            (W⁻¹ - (2 * θ) • P).toEuclideanLin
              (w - (2 * θ) • ((W⁻¹ - (2 * θ) • P)⁻¹.toEuclideanLin (P.toEuclideanLin z)))⟫ +
        θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫ := by
  simp only [inner_toEuclideanLin_eq_dotProduct]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, ← Matrix.toEuclideanCLM_apply,
    Matrix.ofLp_toEuclideanCLM]
  exact dotProduct_mulVec_add_completeSquare hP hW hS z.ofLp w.ofLp

end CompleteSquare

end Matrix

namespace ProbabilityTheory

section ShiftedGaussianQuadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_mul_quad_pdf_factor {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.IsSymm) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z w : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 W w *
        Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫) =
      (Real.exp (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
          Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det)) *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((2 * θ) • ((W⁻¹ - (2 * θ) • P)⁻¹.toEuclideanLin (P.toEuclideanLin z)))
          (W⁻¹ - (2 * θ) • P)⁻¹ w := by
  set S : Matrix ι ι ℝ := W⁻¹ - (2 * θ) • P
  set Ptilde : Matrix ι ι ℝ := P + (2 * θ) • (P * S⁻¹ * P)
  set μ : EuclideanSpace ℝ ι := (2 * θ) • (S⁻¹.toEuclideanLin (P.toEuclideanLin z))
  have hS_inv : S⁻¹.PosDef := hS.inv
  have hS_unit : IsUnit S := hS.isUnit
  have hS_det : 0 < S.det := hS.det_pos
  have hW_det : 0 < W.det := hW.det_pos
  have hSW_det : 0 < (S * W).det := by rw [Matrix.det_mul]; exact mul_pos hS_det hW_det
  have hSinv_det : 0 < S⁻¹.det := hS_inv.det_pos
  have hinv_inv : (S⁻¹)⁻¹ = S := by
    let : Invertible S := hS_unit.invertible
    exact Matrix.inv_inv_of_invertible S
  have hdet_factor :
      W.det ^ (-(1 : ℝ) / 2) = (Real.sqrt (S * W).det)⁻¹ * S⁻¹.det ^ (-(1 : ℝ) / 2) := by
    have hmul_det : W.det = (S * W).det * S⁻¹.det := by
      rw [Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit),
        Matrix.det_one, one_mul]
    rw [hmul_det, Real.mul_rpow hSW_det.le hSinv_det.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hSW_det.le]
    congr 1
    ring
  have hsq := Matrix.inner_toEuclideanLin_add_completeSquare hP hW.isHermitian.isSymm hS_unit z w
  have hexp_eq :
      Real.exp (-⟪w - 0, W⁻¹.toEuclideanLin (w - 0)⟫ / 2) *
          Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫) =
        Real.exp (θ * ⟪z, Ptilde.toEuclideanLin z⟫) *
          Real.exp (-⟪w - μ, (S⁻¹)⁻¹.toEuclideanLin (w - μ)⟫ / 2) := by
    rw [sub_zero, ← Real.exp_add, ← Real.exp_add, hinv_inv]
    congr 1
    linarith [hsq]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  calc
    (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪w - 0, W⁻¹.toEuclideanLin (w - 0)⟫ / 2) *
        Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)
      = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-⟪w - 0, W⁻¹.toEuclideanLin (w - 0)⟫ / 2) *
            Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)) := by ring
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          ((Real.sqrt (S * W).det)⁻¹ * S⁻¹.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (θ * ⟪z, Ptilde.toEuclideanLin z⟫) *
            Real.exp (-⟪w - μ, (S⁻¹)⁻¹.toEuclideanLin (w - μ)⟫ / 2)) := by
          rw [hdet_factor, hexp_eq]
    _ = (Real.exp (θ * ⟪z, Ptilde.toEuclideanLin z⟫) / Real.sqrt (S * W).det) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S⁻¹.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪w - μ, (S⁻¹)⁻¹.toEuclideanLin (w - μ)⟫ / 2)) := by
          rw [div_eq_mul_inv]
          ring

/-- If `P` is symmetric, `W` is positive definite, and `W⁻¹ - (2 * θ) • P` is positive definite,
then `w ↦ Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)` is integrable under
`multivariateGaussian 0 W` for every shift `z`. -/
theorem integrable_exp_mul_quad_add_multivariateGaussian_of_isSymm
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.IsSymm) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    Integrable (fun w ↦ Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
      (multivariateGaussian 0 W) := by
  set S : Matrix ι ι ℝ := W⁻¹ - (2 * θ) • P
  set μ : EuclideanSpace ℝ ι := (2 * θ) • (S⁻¹.toEuclideanLin (P.toEuclideanLin z))
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hW 0,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 W).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 W))]
  have hlaw_eq :
      multivariateGaussian μ S⁻¹ =
        volume.withDensity fun x ↦
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹ x) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS.inv μ,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹) volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity hlaw_eq
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S⁻¹).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S⁻¹))
  have hcongr :
      (fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 W w •
          Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)) =
        fun w ↦ (Real.exp (θ * ⟪z, (P + (2 * θ) • (P * S⁻¹ * P)).toEuclideanLin z⟫) /
            Real.sqrt ((S * W).det)) *
          TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹ w := by
    funext w
    simpa only [smul_eq_mul] using exp_mul_quad_pdf_factor hP hW hS z w
  rw [hcongr]
  exact hpdf_int.const_mul _

/-- If `P` is positive semidefinite, `W` is positive definite, and `W⁻¹ - (2 * θ) • P` is
positive definite, then `w ↦ Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)` is integrable
under `multivariateGaussian 0 W` for every shift `z`. -/
theorem integrable_exp_mul_quad_add_multivariateGaussian
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    Integrable (fun w ↦ Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
      (multivariateGaussian 0 W) :=
  integrable_exp_mul_quad_add_multivariateGaussian_of_isSymm hP.isHermitian.isSymm hW hS z

/-- Closed-form evaluation of `∫ w, Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)` under
`multivariateGaussian 0 W` when `P` is symmetric, `W` is positive definite, and
`W⁻¹ - (2 * θ) • P` is positive definite. -/
theorem integral_exp_mul_quad_add_multivariateGaussian_of_isSymm
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.IsSymm) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    ∫ w, Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫) ∂(multivariateGaussian 0 W) =
      Real.exp (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
        Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det) := by
  set S : Matrix ι ι ℝ := W⁻¹ - (2 * θ) • P
  set μ : EuclideanSpace ℝ ι := (2 * θ) • (S⁻¹.toEuclideanLin (P.toEuclideanLin z))
  set C : ℝ := Real.exp (θ * ⟪z, (P + (2 * θ) • (P * S⁻¹ * P)).toEuclideanLin z⟫) /
    Real.sqrt ((S * W).det)
  have hpdf_int : ∫ w, TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹ w ∂volume = 1 := by
    calc ∫ w, TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹ w ∂volume
        = ∫ w, TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹ w • (1 : ℝ) ∂volume := by
          simp [smul_eq_mul]
      _ = ∫ _, (1 : ℝ) ∂(volume.withDensity fun x ↦
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹ x)) :=
          (TauCeti.MeasureTheory.integral_withDensity_ofReal
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S⁻¹).aemeasurable
            (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S⁻¹))
            (fun _ ↦ (1 : ℝ))).symm
      _ = ∫ _, (1 : ℝ) ∂(multivariateGaussian μ S⁻¹) := by
          rw [← TauCeti.Probability.multivariateGaussianPDF_def,
            ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS.inv μ]
      _ = 1 := by simp
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hW 0,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 W).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 W))]
  have hcongr :
      (fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 W w •
          Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)) =
        fun w ↦ C * TauCeti.Probability.multivariateGaussianPDFReal μ S⁻¹ w := by
    funext w
    simpa only [smul_eq_mul, C, S, μ] using exp_mul_quad_pdf_factor hP hW hS z w
  rw [hcongr, integral_const_mul, hpdf_int, mul_one]

/-- Closed-form evaluation of `∫ w, Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫)` under
`multivariateGaussian 0 W` when `P` is positive semidefinite, `W` is positive definite, and
`W⁻¹ - (2 * θ) • P` is positive definite. -/
theorem integral_exp_mul_quad_add_multivariateGaussian
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    ∫ w, Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫) ∂(multivariateGaussian 0 W) =
      Real.exp (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
        Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det) :=
  integral_exp_mul_quad_add_multivariateGaussian_of_isSymm hP.isHermitian.isSymm hW hS z

/-- Extended-nonnegative Lebesgue integral form of
`ProbabilityTheory.integral_exp_mul_quad_add_multivariateGaussian_of_isSymm`. -/
theorem lintegral_ofReal_exp_mul_quad_add_multivariateGaussian_of_isSymm
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.IsSymm) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
        ∂(multivariateGaussian 0 W) =
      ENNReal.ofReal
        (Real.exp
            (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
          Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_quad_add_multivariateGaussian_of_isSymm hP hW hS z)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_exp_mul_quad_add_multivariateGaussian_of_isSymm hP hW hS z]

/-- Extended-nonnegative Lebesgue integral form of
`ProbabilityTheory.integral_exp_mul_quad_add_multivariateGaussian`. -/
theorem lintegral_ofReal_exp_mul_quad_add_multivariateGaussian
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
        ∂(multivariateGaussian 0 W) =
      ENNReal.ofReal
        (Real.exp
            (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
          Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det)) :=
  lintegral_ofReal_exp_mul_quad_add_multivariateGaussian_of_isSymm hP.isHermitian.isSymm hW hS z

/-- Integrability of `ω ↦ Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫)` for any random
vector `w` having law `multivariateGaussian 0 W`. -/
theorem HasLaw.integrable_exp_mul_quad_add_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hw : HasLaw w (multivariateGaussian 0 W) P_meas)
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫)) P_meas :=
  hw.integrable_comp
    (ProbabilityTheory.integrable_exp_mul_quad_add_multivariateGaussian hP hW hS z)

/-- Expectation of `Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫)` for any random vector
`w` having law `multivariateGaussian 0 W` when `P` is symmetric, `W` is positive definite, and
`W⁻¹ - (2 * θ) • P` is positive definite. -/
theorem HasLaw.integral_exp_mul_quad_add_multivariateGaussian_of_isSymm
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hw : HasLaw w (multivariateGaussian 0 W) P_meas)
    (hP : P.IsSymm) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    ∫ ω, Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫) ∂P_meas =
      Real.exp (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
        Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det) := by
  rw [← ProbabilityTheory.integral_exp_mul_quad_add_multivariateGaussian_of_isSymm hP hW hS z]
  exact hw.integral_comp (f := fun x ↦ Real.exp (θ * ⟪z + x, P.toEuclideanLin (z + x)⟫))
    (by fun_prop)

/-- Expectation of `Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫)` for any random vector
`w` having law `multivariateGaussian 0 W`. -/
theorem HasLaw.integral_exp_mul_quad_add_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    {P W : Matrix ι ι ℝ} {θ : ℝ}
    (hw : HasLaw w (multivariateGaussian 0 W) P_meas)
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef)
    (z : EuclideanSpace ℝ ι) :
    ∫ ω, Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫) ∂P_meas =
      Real.exp (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
        Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det) :=
  hw.integral_exp_mul_quad_add_multivariateGaussian_of_isSymm hP.isHermitian.isSymm hW hS z

/-- Exact exponential-integrability domain at `z = 0` for a real symmetric quadratic form under a
nondegenerate centered multivariate Gaussian law `multivariateGaussian 0 W`: integrability holds
if and only if `W⁻¹ - (2 * θ) • P` is positive definite. -/
theorem integrable_exp_mul_quad_multivariateGaussian_iff
    {P W : Matrix ι ι ℝ} (hP : P.IsSymm) (hW : W.PosDef) (θ : ℝ) :
    Integrable (fun w ↦ Real.exp (θ * ⟪w, P.toEuclideanLin w⟫)) (multivariateGaussian 0 W) ↔
      (W⁻¹ - (2 * θ) • P).PosDef := by
  have hPh : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hP
  have hiff :=
    TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff W hPh θ
  simpa only [integrableExpSet, Set.mem_ofPred_eq] using
    hiff.trans (hW.posDef_inv_sub_smul_iff P (2 * θ)).symm

end ShiftedGaussianQuadratic

section FinTwoWitness

/-- Non-diagonal, non-commuting `Fin 2` evaluation witness and divergence sharpness witness for
shifted Gaussian quadratic exponential integrals. -/
theorem exists_exp_mul_quad_add_multivariateGaussian_fin_two_witness :
    ∃ (P W : Matrix (Fin 2) (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) (θ θ_neg θ_div : ℝ),
      P.PosDef ∧ W.PosDef ∧ P 0 1 ≠ 0 ∧ W 0 1 ≠ 0 ∧ W * P ≠ P * W ∧
        z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ 0 < θ ∧ θ_neg < 0 ∧
        (W⁻¹ - (2 * θ) • P).PosDef ∧
        (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).PosDef ∧
        Integrable (fun w ↦ Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
          (multivariateGaussian 0 W) ∧
        ∫ w, Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫) ∂(multivariateGaussian 0 W) =
          (20 / 7 : ℝ) * Real.exp (15 / 2) ∧
        (W⁻¹ - (2 * θ_neg) • P).PosDef ∧
        (P + (2 * θ_neg) • (P * (W⁻¹ - (2 * θ_neg) • P)⁻¹ * P)).PosDef ∧
        ¬ (W⁻¹ - (2 * θ_div) • P).PosDef ∧
        ¬ Integrable (fun w ↦ Real.exp (θ_div * ⟪w, P.toEuclideanLin w⟫))
          (multivariateGaussian 0 W) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let θ : ℝ := 3 / 40
  let θ_neg : ℝ := -3 / 4
  let θ_div : ℝ := 1 / 2
  have hP_symm : P.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hW_symm : W.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hP : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hP_symm) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (P *ᵥ x) = (x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
      simp [P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have h1 : (x 0 + x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have h2 : (x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp h2
    have hx0 : x 0 = 0 := by linarith [sq_eq_zero_iff.mp h1]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hW : W.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hW_symm) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (W *ᵥ x) = (x 0) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have h1 : (x 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
    have h2 : (x 0 + x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp h1
    have hx1 : x 1 = 0 := by linarith [sq_eq_zero_iff.mp h2]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hP01 : P 0 1 ≠ 0 := by simp [P]
  have hW01 : W 0 1 ≠ 0 := by simp [W]
  have hWP_ne : W * P ≠ P * W := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [W, P, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hz0 : z 0 ≠ 0 := by simp [z]
  have hz1 : z 1 ≠ 0 := by simp [z]
  let Winv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1
  have hWinv : W⁻¹ = Winv := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Winv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_symm : (W⁻¹ - (2 * θ) • P).IsSymm := by
    rw [hWinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Winv, P]
  have hS : (W⁻¹ - (2 * θ) • P).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hS_symm) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ ((W⁻¹ - (2 * θ) • P) *ᵥ x) =
        ((17 * x 0 - 23 * x 1) ^ 2 + 49 * (x 1) ^ 2) / 340 := by
      rw [hWinv]
      simp [Winv, P, θ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have hnum : (17 * x 0 - 23 * x 1) ^ 2 + 49 * (x 1) ^ 2 ≤ 0 := by linarith
    have h1 : (17 * x 0 - 23 * x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (17 * x 0 - 23 * x 1), sq_nonneg (x 1)]
    have h2 : (x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (17 * x 0 - 23 * x 1), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp h2
    have hx0 : x 0 = 0 := by linarith [sq_eq_zero_iff.mp h1]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hPtilde : (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).PosDef :=
    Matrix.posDef_add_two_mul_smul_inv_mul hP hW hS
  have hint : Integrable (fun w ↦ Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
      (multivariateGaussian 0 W) :=
    integrable_exp_mul_quad_add_multivariateGaussian hP.posSemidef hW hS z
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 680 / 49 else if i = 1 ∧ j = 1 then 340 / 49 else 460 / 49
  have hSinv : (W⁻¹ - (2 * θ) • P)⁻¹ = Sinv := by
    rw [hWinv]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Winv, P, θ, Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet : ((W⁻¹ - (2 * θ) • P) * W).det = 49 / 400 := by
    rw [hWinv, Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Winv, P, W, θ]
    norm_num
  have hsqrt_det : Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det) = 7 / 20 := by
    rw [hdet, show (49 / 400 : ℝ) = (7 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_val :
      θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫ = 15 / 2 := by
    rw [hSinv, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp [z, P, Sinv, θ, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have heval :
      ∫ w, Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫) ∂(multivariateGaussian 0 W) =
        (20 / 7 : ℝ) * Real.exp (15 / 2) := by
    rw [integral_exp_mul_quad_add_multivariateGaussian hP.posSemidef hW hS z, hexp_val, hsqrt_det,
      div_eq_mul_inv, show (7 / 20 : ℝ)⁻¹ = 20 / 7 by norm_num, mul_comm]
  have hS_neg_symm : (W⁻¹ - (2 * θ_neg) • P).IsSymm := by
    rw [hWinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Winv, P]
  have hS_neg : (W⁻¹ - (2 * θ_neg) • P).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hS_neg_symm) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ ((W⁻¹ - (2 * θ_neg) • P) *ᵥ x) =
        2 * (x 0) ^ 2 + (x 0 + x 1) ^ 2 / 2 + 9 / 2 * (x 1) ^ 2 := by
      rw [hWinv]
      simp [Winv, P, θ_neg, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have h1 : (x 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have h2 : (x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp h1
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp h2
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hPtilde_neg : (P + (2 * θ_neg) • (P * (W⁻¹ - (2 * θ_neg) • P)⁻¹ * P)).PosDef :=
    Matrix.posDef_add_two_mul_smul_inv_mul hP hW hS_neg
  have hS_div : ¬ (W⁻¹ - (2 * θ_div) • P).PosDef := by
    intro h
    have hxne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro hx
      have h0 := congrFun hx 0
      simp at h0
    have hpos := h.dotProduct_mulVec_pos hxne
    rw [hWinv] at hpos
    simp [Winv, P, θ_div, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpos
  have hnot_int :
      ¬ Integrable (fun w ↦ Real.exp (θ_div * ⟪w, P.toEuclideanLin w⟫))
          (multivariateGaussian 0 W) := by
    rw [integrable_exp_mul_quad_multivariateGaussian_iff hP_symm hW θ_div]
    exact hS_div
  exact ⟨P, W, z, θ, θ_neg, θ_div, hP, hW, hP01, hW01, hWP_ne, hz0, hz1, by norm_num [θ],
    by norm_num [θ_neg], hS, hPtilde, hint, heval, hS_neg, hPtilde_neg, hS_div, hnot_int⟩

end FinTwoWitness

end ProbabilityTheory
