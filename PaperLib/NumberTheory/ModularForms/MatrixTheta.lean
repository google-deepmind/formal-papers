module

public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Multivariate Matrix Theta Inversion and Odd Jacobi Theta Modular Transformations

This module develops two complementary modular transformation laws:

1. **Odd Jacobi theta modular laws**: extending `UpperHalfPlane.jacobiOddTheta` with its exact
   $T$-shift law $\vartheta(\tau + 1, u) = e^{\pi i / 4}\,\vartheta(\tau, u)$ and $S$-inversion
   law $\vartheta(-1/\tau, u/\tau) = -i\,(-i\tau)^{1/2}\,e^{\pi i u^2 / \tau}\,\vartheta(\tau, u)$.
2. **Multivariate matrix theta series**: for an arbitrary real matrix
   $S \in M_d(\mathbb{R})$, the series
   $\Theta_S(u; \tau) = \sum_{n \in \mathbb{Z}^d} \exp(\pi i (n^t S n)\tau + 2\pi i\,u^t n)$
   and dual series
   $\Theta_S^*(u; \tau) = \sum_{n \in \mathbb{Z}^d} \exp(\pi i (n^t S^{-1} n)\tau +
   2\pi i\,u^t S^{-1} n)$. When $S$ is positive definite, both series converge absolutely and
   define entire holomorphic functions of $u \in \mathbb{C}^d$, related by the $S$-inversion
   identity
   \[
     \Theta_S(u / \tau; -1/\tau)
     = (-i\tau)^{d/2}\,(\det S)^{-1/2}\,\exp(\pi i\,u^t S^{-1} u / \tau)\,\Theta_S^*(u; \tau).
   \]

## Main declarations

- `UpperHalfPlane.jacobiOddTheta_add_one_tau`, `UpperHalfPlane.jacobiOddTheta_vadd_one`,
  `UpperHalfPlane.jacobiOddTheta_neg_inv_tau`: modular $T$- and $S$-transformations of
  `UpperHalfPlane.jacobiOddTheta`.
- `ModularForm.matrixThetaTerm`, `ModularForm.matrixTheta`,
  `ModularForm.dualMatrixThetaTerm`, `ModularForm.dualMatrixTheta`: multivariate matrix theta
  series and its dual-matrix counterpart.
- `ModularForm.summable_matrixThetaTerm`, `ModularForm.summable_dualMatrixThetaTerm`,
  `ModularForm.differentiable_matrixTheta`, `ModularForm.differentiable_dualMatrixTheta`,
  `ModularForm.dualMatrixTheta_eq_matrixTheta_inv`: absolute convergence, entire holomorphy, and
  dual-series identification for positive-definite $S$.
- `ModularForm.matrixTheta_add_int`, `ModularForm.matrixTheta_add_mulVec_tau`: lattice
  periodicity and quasi-periodicity of `ModularForm.matrixTheta`.
- `ModularForm.matrixTheta_S_smul`: multivariate modular $S$-inversion formula for any real
  positive-definite matrix $S$.
- `ModularForm.posDef_diag_two_offDiag_one`, `ModularForm.det_diag_two_offDiag_one`: positivity
  and determinant $d + 1$ of the $A_d$ root-lattice Gram matrix $(1 + \mathbf{1}\mathbf{1}^t)$,
  together with concrete dimension-$0$, -$1$, and -$2$ verification checks.

## References

* G. Shibukawa, S. Tsuchimi, *A generalization of Zwegers' multivariable $μ$-function*,
  arXiv:2503.11955 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function Matrix
open UpperHalfPlane hiding I
open scoped FourierTransform MatrixGroups Real RealInnerProductSpace SchwartzMap Topology
  UpperHalfPlane

namespace UpperHalfPlane

/-! ### 1. Modular Transformation Laws for the Odd Jacobi Theta Function -/

/-- Under the modular translation `T : τ ↦ τ + 1`, the odd Jacobi theta function picks up the
eighth root of unity `exp (π i / 4)`:
`(ModularGroup.T • τ).jacobiOddTheta u = cexp (π * Complex.I / 4) * τ.jacobiOddTheta u`. -/
theorem jacobiOddTheta_add_one_tau (τ : ℍ) (u : ℂ) :
    (ModularGroup.T • τ).jacobiOddTheta u = cexp (π * Complex.I / 4) * τ.jacobiOddTheta u := by
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  have hL := hasSum_jacobiOddTheta (ModularGroup.T • τ) u
  have hR := (hasSum_jacobiOddTheta τ u).mul_left (cexp (π * Complex.I / 4))
  refine hL.unique (hR.congr_fun fun n ↦ ?_)
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have hsq : ((n : ℂ) + 1 / 2) ^ 2 = (2 * (k : ℂ) : ℂ) + 1 / 4 := by
    have hkC : ((n * (n + 1) : ℤ) : ℂ) = 2 * (k : ℂ) := by
      rw [hk]
      push_cast
      ring
    push_cast at hkC
    linear_combination hkC
  rw [← Complex.exp_add, hT]
  have hterm :
      π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * ((τ : ℂ) + 1) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (u + 1 / 2) =
        (π * Complex.I / 4 +
          (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
            2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (u + 1 / 2))) +
          (k : ℂ) * (2 * π * Complex.I) := by
    linear_combination π * Complex.I * hsq
  rw [hterm, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Coordinate-shift version of `UpperHalfPlane.jacobiOddTheta_add_one_tau` for `(1 : ℝ) +ᵥ τ`. -/
theorem jacobiOddTheta_vadd_one (τ : ℍ) (u : ℂ) :
    ((1 : ℝ) +ᵥ τ).jacobiOddTheta u = cexp (π * Complex.I / 4) * τ.jacobiOddTheta u := by
  rw [← UpperHalfPlane.modular_T_smul]
  exact jacobiOddTheta_add_one_tau τ u

/-- Modular `S`-inversion (`τ ↦ -1/τ`, `u ↦ u/τ`) of the odd Jacobi theta function:
`(ModularGroup.S • τ).jacobiOddTheta (u / τ) =
  -Complex.I * (-Complex.I * τ) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * u ^ 2 / τ) *
    τ.jacobiOddTheta u`. -/
theorem jacobiOddTheta_neg_inv_tau (τ : ℍ) (u : ℂ) :
    (ModularGroup.S • τ).jacobiOddTheta (u / (τ : ℂ)) =
      -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I * u ^ 2 / (τ : ℂ)) * τ.jacobiOddTheta u := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [neg_div]
  have hpow_ne : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ))
  set w : ℂ := u + (1 + (τ : ℂ)) / 2
  have hshift : u / (τ : ℂ) + (1 + (-1 / (τ : ℂ))) / 2 = w / (τ : ℂ) + (-1 / (τ : ℂ)) := by
    dsimp only [w]
    field_simp [hτ]
    ring
  have hfe := jacobiTheta₂_functional_equation w (τ : ℂ)
  have hj :
      jacobiTheta₂ (w / (τ : ℂ)) (-1 / (τ : ℂ)) =
        (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
          jacobiTheta₂ w (τ : ℂ) := by
    have hmul :
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ))) *
          jacobiTheta₂ w (τ : ℂ) = jacobiTheta₂ (w / (τ : ℂ)) (-1 / (τ : ℂ)) := by
      rw [hfe]
      have hexp :
          cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
            cexp (-π * Complex.I * w ^ 2 / (τ : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        convert Complex.exp_zero using 2
        ring
      calc
        (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
            (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
              cexp (-π * Complex.I * w ^ 2 / (τ : ℂ)) *
              jacobiTheta₂ (w / (τ : ℂ)) (-1 / (τ : ℂ)))
          = (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
              (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
              (cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
                cexp (-π * Complex.I * w ^ 2 / (τ : ℂ))) *
              jacobiTheta₂ (w / (τ : ℂ)) (-1 / (τ : ℂ)) := by ring
        _ = jacobiTheta₂ (w / (τ : ℂ)) (-1 / (τ : ℂ)) := by
            rw [mul_one_div_cancel hpow_ne, hexp, one_mul, one_mul]
    exact hmul.symm
  rw [jacobiOddTheta_def, jacobiOddTheta_def, hS, hshift, jacobiTheta₂_add_left', hj]
  have hexp_eq :
      cexp (π * Complex.I * (-1 / (τ : ℂ)) / 4 + π * Complex.I * (u / (τ : ℂ) + 1 / 2)) *
        cexp (-π * Complex.I * (-1 / (τ : ℂ) + 2 * (w / (τ : ℂ)))) *
        cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) =
        (-Complex.I) * cexp (π * Complex.I * u ^ 2 / (τ : ℂ)) *
          cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (u + 1 / 2)) := by
    rw [← Complex.exp_neg_pi_div_two_mul_I,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [w]
    field_simp [hτ]
    ring
  calc
    cexp (π * Complex.I * (-1 / (τ : ℂ)) / 4 + π * Complex.I * (u / (τ : ℂ) + 1 / 2)) *
        (cexp (-π * Complex.I * (-1 / (τ : ℂ) + 2 * (w / (τ : ℂ)))) *
          ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
            jacobiTheta₂ w (τ : ℂ)))
      = (cexp (π * Complex.I * (-1 / (τ : ℂ)) / 4 + π * Complex.I * (u / (τ : ℂ) + 1 / 2)) *
          cexp (-π * Complex.I * (-1 / (τ : ℂ) + 2 * (w / (τ : ℂ)))) *
          cexp (π * Complex.I * w ^ 2 / (τ : ℂ))) *
          (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta₂ w (τ : ℂ) := by ring
    _ = ((-Complex.I) * cexp (π * Complex.I * u ^ 2 / (τ : ℂ)) *
          cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (u + 1 / 2))) *
          (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta₂ w (τ : ℂ) := by rw [hexp_eq]
    _ = -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          cexp (π * Complex.I * u ^ 2 / (τ : ℂ)) *
          (cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (u + 1 / 2)) *
            jacobiTheta₂ w (τ : ℂ)) := by ring

end UpperHalfPlane

namespace ModularForm

/-! ### 2. Multivariate Matrix Theta Series and Dual Series -/

/-- Summand of the multivariate matrix theta series associated to a real matrix `S`:
`exp(π i (n^t S n) τ + 2 π i (u^t n))`. -/
def matrixThetaTerm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ)
    (n : Fin d → ℤ) : ℂ :=
  cexp (π * I * (∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ)) * (τ : ℂ) +
    2 * π * I * (∑ i, u i * (n i : ℂ)))

/-- Definitional unfolding of `ModularForm.matrixThetaTerm`. -/
theorem matrixThetaTerm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ)
    (n : Fin d → ℤ) :
    matrixThetaTerm S u τ n =
      cexp (π * I * (∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ)) * (τ : ℂ) +
        2 * π * I * (∑ i, u i * (n i : ℂ))) := (rfl)

@[simp]
theorem matrixThetaTerm_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ) :
    matrixThetaTerm S u τ 0 = 1 := by
  simp [matrixThetaTerm]

/-- Negating both `u` and the summation index `n` preserves `ModularForm.matrixThetaTerm`. -/
theorem matrixThetaTerm_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ)
    (n : Fin d → ℤ) :
    matrixThetaTerm S (-u) τ (-n) = matrixThetaTerm S u τ n := by
  simp only [matrixThetaTerm, Pi.neg_apply, Int.cast_neg]
  congr 1
  have h1 : (∑ i : Fin d, ∑ j : Fin d, -(n i : ℂ) * (S i j : ℂ) * -(n j : ℂ)) =
      ∑ i : Fin d, ∑ j : Fin d, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin d, -u i * -(n i : ℂ)) = ∑ i : Fin d, u i * (n i : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]

/-- Multivariate matrix theta series
`Θ_S(u; τ) = ∑_{n ∈ ℤ^d} exp(π i (n^t S n) τ + 2 π i (u^t n))`. -/
def matrixTheta {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ) : ℂ :=
  ∑' n : Fin d → ℤ, matrixThetaTerm S u τ n

/-- Definitional unfolding of `ModularForm.matrixTheta`. -/
theorem matrixTheta_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ) :
    matrixTheta S u τ = ∑' n : Fin d → ℤ, matrixThetaTerm S u τ n := (rfl)

@[simp]
theorem matrixTheta_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ) :
    matrixTheta S (-u) τ = matrixTheta S u τ := by
  rw [matrixTheta_def, matrixTheta_def, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  exact tsum_congr fun n ↦ matrixThetaTerm_neg S u τ n

/-- Summand of the dual multivariate matrix theta series associated to `S`:
`exp(π i (n^t S⁻¹ n) τ + 2 π i (u^t S⁻¹ n))`. -/
def dualMatrixThetaTerm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ)
    (n : Fin d → ℤ) : ℂ :=
  cexp (π * I * (∑ i, ∑ j, (n i : ℂ) * ((S⁻¹) i j : ℂ) * (n j : ℂ)) * (τ : ℂ) +
    2 * π * I * (∑ i, ∑ j, u i * ((S⁻¹) i j : ℂ) * (n j : ℂ)))

/-- Definitional unfolding of `ModularForm.dualMatrixThetaTerm`. -/
theorem dualMatrixThetaTerm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ)
    (n : Fin d → ℤ) :
    dualMatrixThetaTerm S u τ n =
      cexp (π * I * (∑ i, ∑ j, (n i : ℂ) * ((S⁻¹) i j : ℂ) * (n j : ℂ)) * (τ : ℂ) +
        2 * π * I * (∑ i, ∑ j, u i * ((S⁻¹) i j : ℂ) * (n j : ℂ))) := (rfl)

@[simp]
theorem dualMatrixThetaTerm_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ) :
    dualMatrixThetaTerm S u τ 0 = 1 := by
  simp [dualMatrixThetaTerm]

/-- Dual multivariate matrix theta series
`Θ_S^*(u; τ) = ∑_{n ∈ ℤ^d} exp(π i (n^t S⁻¹ n) τ + 2 π i (u^t S⁻¹ n))`. -/
def dualMatrixTheta {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ) : ℂ :=
  ∑' n : Fin d → ℤ, dualMatrixThetaTerm S u τ n

/-- Definitional unfolding of `ModularForm.dualMatrixTheta`. -/
theorem dualMatrixTheta_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ) :
    dualMatrixTheta S u τ =
      ∑' n : Fin d → ℤ,
        cexp (π * I * (∑ i, ∑ j, (n i : ℂ) * ((S⁻¹) i j : ℂ) * (n j : ℂ)) * (τ : ℂ) +
          2 * π * I * (∑ i, ∑ j, u i * ((S⁻¹) i j : ℂ) * (n j : ℂ))) := (rfl)

/-- For positive-definite `S`, `S⁻¹` is symmetric, so each dual theta summand matches
`matrixThetaTerm S⁻¹ ((S⁻¹.map Complex.ofReal).mulVec u) τ n`. -/
theorem dualMatrixThetaTerm_eq_matrixThetaTerm_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u : Fin d → ℂ) (τ : ℍ) (n : Fin d → ℤ) :
    dualMatrixThetaTerm S u τ n =
      matrixThetaTerm S⁻¹ ((S⁻¹.map Complex.ofReal).mulVec u) τ n := by
  have hsymm : S⁻¹.IsSymm := hS.inv.isHermitian.isSymm
  rw [dualMatrixThetaTerm_def, matrixThetaTerm_def]
  congr 2
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsymm.apply j i]
  ring

/-- For positive-definite `S`, `dualMatrixTheta S u τ` equals the matrix theta series of `S⁻¹`
evaluated at `S⁻¹ u`. -/
theorem dualMatrixTheta_eq_matrixTheta_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u : Fin d → ℂ) (τ : ℍ) :
    dualMatrixTheta S u τ =
      matrixTheta S⁻¹ ((S⁻¹.map Complex.ofReal).mulVec u) τ := by
  rw [dualMatrixTheta, matrixTheta]
  exact tsum_congr fun n ↦ dualMatrixThetaTerm_eq_matrixThetaTerm_inv hS u τ n

/-! ### 3. Convergence, Holomorphy, and Lattice Quasi-Periodicity -/

/-- Every real positive-definite matrix `S` satisfies a uniform quadratic lower bound
`c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ S *ᵥ x` with `c > 0`. -/
private lemma exists_pos_quadratic_lower_bound_real {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    ∃ c > 0, ∀ x : Fin d → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ S *ᵥ x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun x ↦ by simp⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    set hH := hS.isHermitian
    set ev := hH.eigenvalues
    set U := hH.eigenvectorUnitary
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
    refine ⟨ev i₀, hS.eigenvalues_pos i₀, fun x ↦ ?_⟩
    set y : Fin d → ℝ := (star (U : Matrix (Fin d) (Fin d) ℝ)).mulVec x
    have hy_norm : ∑ i, y i ^ 2 = ∑ i, x i ^ 2 := by
      have hUU : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
      have h1 : y ⬝ᵥ y = x ⬝ᵥ x := by
        change ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ x) ⬝ᵥ
          ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ x) = x ⬝ᵥ x
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
          Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1
    have hS_eq : S = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply, ev, U] using hH.spectral_theorem
    have hquad : x ⬝ᵥ S *ᵥ x = ∑ i, ev i * y i ^ 2 := by
      rw [show S *ᵥ x = (U : Matrix (Fin d) (Fin d) ℝ) *ᵥ (Matrix.diagonal ev *ᵥ y) by
        rw [congrArg (· *ᵥ x) hS_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec],
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [y, Matrix.star_eq_conjTranspose, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [hquad, ← hy_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)

/-- Summability over `Fin d → ℤ` of a product of 1D summable nonnegative functions. -/
private lemma summable_prod_pi_int_of_nonneg :
    ∀ {d : ℕ} {f : Fin d → ℤ → ℝ}, (∀ i n, 0 ≤ f i n) → (∀ i, Summable (f i)) →
      Summable (fun l : Fin d → ℤ ↦ ∏ i, f i (l i))
  | 0, _, _, _ => Summable.of_finite
  | d + 1, f, hnn, hsum => by
    have ih := summable_prod_pi_int_of_nonneg (d := d) (f := fun i : Fin d ↦ f i.succ)
      (fun i n ↦ hnn i.succ n) (fun i ↦ hsum i.succ)
    have hprod : Summable (fun p : ℤ × (Fin d → ℤ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) :=
      summable_prod_of_nonneg
        (fun ⟨n, l⟩ ↦ mul_nonneg (hnn 0 n) (Finset.prod_nonneg fun i _ ↦ hnn i.succ (l i))) |>.mpr
        ⟨fun n ↦ ih.mul_left (f 0 n), by simp_rw [tsum_mul_left]; exact (hsum 0).mul_right _⟩
    exact (((Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)).symm.summable_iff.mpr hprod).congr
      fun l ↦ by simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.tail])

/-- A 1D Gaussian with linear growth in the exponent and polynomial prefactor is summable
over `ℤ`. -/
private lemma summable_int_pow_mul_exp_neg_quad {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    Summable (fun n : ℤ ↦ |(n : ℝ)| ^ k * Real.exp (-a * (n : ℝ) ^ 2 + b * |(n : ℝ)|)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound (b / (2 * π)) (div_pos ha Real.pi_pos) k).congr
    fun n ↦ ?_
  rw [Int.cast_abs]
  apply congrArg (|(n : ℝ)| ^ k * Real.exp ·)
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Modulus of `ModularForm.matrixThetaTerm`. -/
private lemma norm_matrixThetaTerm_eq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ)
    (τ : ℍ) (n : Fin d → ℤ) :
    ‖matrixThetaTerm S u τ n‖ =
      Real.exp (-π * τ.im * ((fun i ↦ (n i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (n i : ℝ))) -
        2 * π * ∑ i, (u i).im * (n i : ℝ)) := by
  have hq : (∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ)) =
      (((fun i ↦ (n i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (n i : ℝ)) : ℝ) : ℂ) := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [matrixThetaTerm, Complex.norm_exp, hq]
  congr 1
  have hre1 : (π * I * (((fun i ↦ (n i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (n i : ℝ)) : ℝ) : ℂ) *
      (τ : ℂ)).re =
      -π * τ.im * ((fun i ↦ (n i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (n i : ℝ))) := by
    rw [show π * I * (((fun i ↦ (n i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (n i : ℝ)) : ℝ) : ℂ) * (τ : ℂ) =
        ((π * ((fun i ↦ (n i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (n i : ℝ))) : ℝ) : ℂ) * (τ : ℂ) * I by
          push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]
    ring
  have hre2 : (2 * π * I * ∑ i, u i * (n i : ℂ)).re =
      -2 * π * ∑ i, (u i).im * (n i : ℝ) := by
    rw [show 2 * π * I * ∑ i, u i * (n i : ℂ) =
        ∑ i, ((2 * π * (n i : ℝ) : ℝ) : ℂ) * u i * I by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring]
    simp only [Complex.re_sum, Complex.mul_I_re, Complex.im_ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Complex.add_re, hre1, hre2]
  ring

/-- Uniform majorant for `matrixThetaTerm` and polynomial prefactors on sets of bounded `|Im u_i|`
and `Im τ ≥ T > 0`. -/
private lemma exists_summable_majorant_matrixTheta {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {T : ℝ} (hT : 0 < T) (R : ℝ) (k : ℕ) :
    ∃ v : (Fin d → ℤ) → ℝ, Summable v ∧
      ∀ (n : Fin d → ℤ) (τ : ℍ) (u : Fin d → ℂ),
        T ≤ τ.im → (∀ i, |(u i).im| ≤ R) →
          (∑ i, |(n i : ℝ)|) ^ k * ‖matrixThetaTerm S u τ n‖ ≤ v n := by
  obtain ⟨c, hc, hquad⟩ := exists_pos_quadratic_lower_bound_real hS
  set B : ℝ := 2 * π * R
  set a : ℝ := π * T * c
  have ha : 0 < a := by positivity
  have h1_le : ∀ (n : Fin d → ℤ) (s : Finset (Fin d)),
      (1 : ℝ) ≤ ∏ i ∈ s, (1 + |(n i : ℝ)|) := fun n s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj iht => rw [Finset.prod_insert hj]; nlinarith [abs_nonneg (n j : ℝ)]
  have hpoly : ∀ n : Fin d → ℤ, (∑ i, |(n i : ℝ)|) ^ k ≤ ∏ i, (1 + |(n i : ℝ)|) ^ k := fun n ↦ by
    have hbase : ∀ s : Finset (Fin d), ∑ i ∈ s, |(n i : ℝ)| ≤ ∏ i ∈ s, (1 + |(n i : ℝ)|) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i₀ s hi₀ ih =>
        rw [Finset.sum_insert hi₀, Finset.prod_insert hi₀]
        nlinarith [h1_le n s, abs_nonneg (n i₀ : ℝ)]
    rw [Finset.prod_pow Finset.univ k (fun i ↦ 1 + |(n i : ℝ)|)]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hbase Finset.univ) k
  let d₀ : ℤ → ℝ := fun m ↦ (1 + |(m : ℝ)|) ^ k * Real.exp (-a * (m : ℝ) ^ 2 + B * |(m : ℝ)|)
  have hd₀_sum : Summable d₀ := by
    rw [show d₀ = fun m : ℤ ↦ ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * (|(m : ℝ)| ^ r * Real.exp (-a * (m : ℝ) ^ 2 + B * |(m : ℝ)|)) by
      ext m
      simp only [d₀]
      rw [add_comm 1 |(m : ℝ)|, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one]; ring]
    exact summable_sum fun r _ ↦ (summable_int_pow_mul_exp_neg_quad ha B r).mul_left _
  refine ⟨fun n ↦ ∏ i, d₀ (n i),
    summable_prod_pi_int_of_nonneg (fun _ _ ↦ by positivity) (fun _ ↦ hd₀_sum), ?_⟩
  intro n τ u hτ hu
  have hlin : -2 * π * ∑ i, (u i).im * (n i : ℝ) ≤ B * ∑ i, |(n i : ℝ)| := by
    have hsum_le : -(∑ i : Fin d, (u i).im * (n i : ℝ)) ≤ ∑ i : Fin d, R * |(n i : ℝ)| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : -((u i).im * (n i : ℝ)) ≤ |(u i).im * (n i : ℝ)| := neg_le_abs _
      rw [abs_mul] at habs
      exact habs.trans (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _))
    calc
      -2 * π * ∑ i, (u i).im * (n i : ℝ) = 2 * π * -(∑ i, (u i).im * (n i : ℝ)) := by ring
      _ ≤ 2 * π * ∑ i, R * |(n i : ℝ)| :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B * ∑ i, |(n i : ℝ)| := by simp only [B, ← Finset.mul_sum]; ring
  have hq_le : -π * τ.im * ((fun i ↦ (n i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (n i : ℝ))) ≤
      -a * ∑ i, (n i : ℝ) ^ 2 := by
    have hτ_le := mul_le_mul (mul_le_mul_of_nonneg_left hτ Real.pi_pos.le)
      (hquad (fun i ↦ (n i : ℝ))) (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg Real.pi_pos.le τ.im_pos.le)
    linarith [show a * ∑ i, (n i : ℝ) ^ 2 = π * T * (c * ∑ i, (n i : ℝ) ^ 2) by simp [a]; ring]
  have hnorm : ‖matrixThetaTerm S u τ n‖ ≤
      Real.exp (∑ i, (-a * (n i : ℝ) ^ 2 + B * |(n i : ℝ)|)) := by
    rw [norm_matrixThetaTerm_eq, Real.exp_le_exp, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  dsimp only [d₀]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  exact mul_le_mul (hpoly n) hnorm (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)

/-- Absolute convergence of `ModularForm.matrixThetaTerm` for any real positive-definite `S`. -/
theorem summable_matrixThetaTerm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (u : Fin d → ℂ) (τ : ℍ) :
    Summable (matrixThetaTerm S u τ) := by
  set R : ℝ := ∑ i : Fin d, |(u i).im|
  obtain ⟨v, hv, hle⟩ := exists_summable_majorant_matrixTheta hS τ.im_pos R 0
  exact hv.of_norm_bounded fun n ↦ by
    simpa using hle n τ u le_rfl fun i ↦ Finset.single_le_sum (f := fun k : Fin d ↦ |(u k).im|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- Absolute convergence of `ModularForm.dualMatrixThetaTerm` for any real positive-definite
`S`. -/
theorem summable_dualMatrixThetaTerm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (u : Fin d → ℂ) (τ : ℍ) :
    Summable (dualMatrixThetaTerm S u τ) :=
  (summable_matrixThetaTerm hS.inv ((S⁻¹.map Complex.ofReal).mulVec u) τ).congr fun n ↦
    (dualMatrixThetaTerm_eq_matrixThetaTerm_inv hS u τ n).symm

/-- Norm bound for the Fréchet derivative linear functional `∑ j, (2 π i n_j) • proj j`. -/
private lemma norm_thetaLinearPart_le {d : ℕ} (n : Fin d → ℤ) :
    ‖∑ j : Fin d, (2 * π * I * (n j : ℂ)) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)‖ ≤
      (2 * π) * ∑ i, |(n i : ℝ)| := by
  have hstep : ∑ j : Fin d, ‖(2 * π * I * (n j : ℂ)) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)‖ ≤
      ∑ j : Fin d, 2 * π * |(n j : ℝ)| := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, norm_mul, show ‖(2 * π * I : ℂ)‖ = 2 * π by simp,
      ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hp : ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa [one_mul] using norm_le_pi_norm x j
    calc
      2 * π * |(n j : ℝ)| * ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)‖
        ≤ 2 * π * |(n j : ℝ)| * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 2 * π * |(n j : ℝ)| := mul_one _
  exact (norm_sum_le _ _).trans (hstep.trans_eq (by rw [Finset.mul_sum]))

/-- Joint Fréchet differentiability (entire holomorphy) of `u ↦ matrixTheta S u τ` on
`Fin d → ℂ` for positive-definite `S`. -/
theorem differentiable_matrixTheta {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (τ : ℍ) :
    Differentiable ℂ (fun u ↦ matrixTheta S u τ) := by
  intro u
  let U : Set (Fin d → ℂ) := {w : Fin d → ℂ | ∀ i, |(w i).im| < |(u i).im| + 1}
  have hUo : IsOpen U := by
    rw [show U = ⋂ i : Fin d, {w : Fin d → ℂ | |(w i).im| < |(u i).im| + 1} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((_root_.continuous_abs.comp Complex.continuous_im).comp (continuous_apply i))
        continuous_const
  have hUp : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab i ↦ ?_
    simp only [U, Set.mem_ofPred_eq] at hx hy ⊢
    rw [show ((a • x + b • y) i).im = a * (x i).im + b * (y i).im by
      simp [Complex.add_im, Complex.real_smul, Complex.mul_im]]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy i
    · linarith [mul_lt_mul_of_pos_left (hx i) ha', mul_le_mul_of_nonneg_left (hy i).le hb,
        show a * (|(u i).im| + 1) + b * (|(u i).im| + 1) = |(u i).im| + 1 by
          linear_combination (|(u i).im| + 1) * hab]
  have huU : u ∈ U := fun i ↦ by linarith
  let L_map : (Fin d → ℤ) → (Fin d → ℂ) →L[ℂ] ℂ := fun n ↦
    ∑ j : Fin d, (2 * π * I * (n j : ℂ)) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)
  let f' : (Fin d → ℤ) → (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] ℂ :=
    fun n w ↦ matrixThetaTerm S w τ n • L_map n
  have hf : ∀ n : Fin d → ℤ, ∀ w ∈ U,
      HasFDerivAt (fun y ↦ matrixThetaTerm S y τ n) (f' n w) w := by
    intro n w _
    set c₀ : ℂ := π * I * (∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ)) * (τ : ℂ)
    have hexp_eq : (fun y ↦ matrixThetaTerm S y τ n) = fun y : Fin d → ℂ ↦
        cexp (c₀ + ∑ j : Fin d, (2 * π * I * (n j : ℂ)) * y j) := by
      ext y
      simp only [matrixThetaTerm, c₀, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum : HasFDerivAt
        (fun y : Fin d → ℂ ↦ ∑ j : Fin d, (2 * π * I * (n j : ℂ)) * y j) (L_map n) w :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        simpa [smul_apply, smul_eq_mul] using
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt).const_mul
            (2 * π * I * (n j : ℂ))
    have hc := (hsum.const_add c₀).cexp
    rw [← congrFun hexp_eq w, ← hexp_eq] at hc
    exact hc
  set R_big : ℝ := ∑ i : Fin d, (|(u i).im| + 1)
  obtain ⟨v, hv, hle⟩ := exists_summable_majorant_matrixTheta hS τ.im_pos R_big 1
  have hbound : ∀ n : Fin d → ℤ, ∀ w ∈ U, ‖f' n w‖ ≤ (2 * π) * v n := by
    intro n w hw
    have hwR : ∀ i : Fin d, |(w i).im| ≤ R_big := fun i ↦
      (hw i).le.trans (Finset.single_le_sum (f := fun k : Fin d ↦ |(u k).im| + 1)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
    rw [norm_smul, mul_comm]
    calc
      ‖L_map n‖ * ‖matrixThetaTerm S w τ n‖
        ≤ (2 * π * ∑ i, |(n i : ℝ)|) * ‖matrixThetaTerm S w τ n‖ :=
          mul_le_mul_of_nonneg_right (norm_thetaLinearPart_le n) (norm_nonneg _)
      _ = (2 * π) * ((∑ i, |(n i : ℝ)|) ^ 1 * ‖matrixThetaTerm S w τ n‖) := by ring
      _ ≤ (2 * π) * v n := mul_le_mul_of_nonneg_left (hle n τ w le_rfl hwR) (by positivity)
  rw [show (fun w ↦ matrixTheta S w τ) = fun w ↦ ∑' n : Fin d → ℤ, matrixThetaTerm S w τ n
    from rfl]
  exact (hasFDerivAt_tsum_of_isPreconnected (hv.mul_left (2 * π)) hUo hUp hf hbound huU
    (summable_matrixThetaTerm hS u τ) huU).differentiableAt

/-- Joint Fréchet differentiability (entire holomorphy) of `u ↦ dualMatrixTheta S u τ` on
`Fin d → ℂ` for positive-definite `S`. -/
theorem differentiable_dualMatrixTheta {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (τ : ℍ) :
    Differentiable ℂ (fun u ↦ dualMatrixTheta S u τ) := by
  have heq : (fun u ↦ dualMatrixTheta S u τ) =
      fun u ↦ matrixTheta S⁻¹ ((S⁻¹.map Complex.ofReal).mulVec u) τ :=
    funext fun u ↦ dualMatrixTheta_eq_matrixTheta_inv hS u τ
  have hlin : Differentiable ℂ (fun u : Fin d → ℂ ↦ (S⁻¹.map Complex.ofReal).mulVec u) := by
    rw [show (fun u : Fin d → ℂ ↦ (S⁻¹.map Complex.ofReal).mulVec u) =
        fun u i ↦ ∑ j : Fin d, ((S⁻¹) i j : ℂ) * u j by
      ext u i; simp [Matrix.mulVec, dotProduct]]
    exact differentiable_pi.mpr fun i ↦ Differentiable.fun_sum fun j _ ↦
      (differentiable_apply j).const_mul _
  rw [heq]
  exact (differentiable_matrixTheta hS.inv τ).comp hlin

/-- Integer translation invariance `Θ_S(u + m; τ) = Θ_S(u; τ)` for `m : Fin d → ℤ`. -/
theorem matrixTheta_add_int {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℂ) (τ : ℍ)
    (m : Fin d → ℤ) :
    matrixTheta S (fun i ↦ u i + m i) τ = matrixTheta S u τ := by
  rw [matrixTheta_def, matrixTheta_def]
  refine tsum_congr fun n ↦ ?_
  rw [matrixThetaTerm_def, matrixThetaTerm_def]
  have hint : cexp (2 * π * I * ∑ i : Fin d, (m i : ℂ) * (n i : ℂ)) = 1 := by
    have hsum : (∑ i : Fin d, (m i : ℂ) * (n i : ℂ)) = ((∑ i : Fin d, m i * n i : ℤ) : ℂ) := by
      simp
    rw [hsum, show 2 * π * I * ((∑ i : Fin d, m i * n i : ℤ) : ℂ) =
      ((∑ i : Fin d, m i * n i : ℤ) : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hadd : (∑ i : Fin d, (u i + (m i : ℂ)) * (n i : ℂ)) =
      (∑ i : Fin d, u i * (n i : ℂ)) + ∑ i : Fin d, (m i : ℂ) * (n i : ℂ) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hadd, mul_add, ← add_assoc, Complex.exp_add, hint, mul_one]

/-- Quasi-periodicity of `matrixTheta` under shifts by `τ S m` (`m : Fin d → ℤ`) when `S` is
symmetric. -/
theorem matrixTheta_add_mulVec_tau {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (u : Fin d → ℂ) (τ : ℍ) (m : Fin d → ℤ) :
    matrixTheta S
        (fun i ↦ u i + (τ : ℂ) * ((S.map Complex.ofReal).mulVec (fun j ↦ (m j : ℂ)) i)) τ =
      cexp (-π * I * (∑ i, ∑ j, (m i : ℂ) * (S i j : ℂ) * (m j : ℂ)) * (τ : ℂ) -
          2 * π * I * (∑ i, u i * (m i : ℂ))) *
        matrixTheta S u τ := by
  set factor : ℂ :=
    cexp (-π * I * (∑ i, ∑ j, (m i : ℂ) * (S i j : ℂ) * (m j : ℂ)) * (τ : ℂ) -
      2 * π * I * (∑ i, u i * (m i : ℂ)))
  have hterm : ∀ n : Fin d → ℤ,
      matrixThetaTerm S
          (fun i ↦ u i + (τ : ℂ) * ((S.map Complex.ofReal).mulVec (fun j ↦ (m j : ℂ)) i)) τ n =
        factor * matrixThetaTerm S u τ (n + m) := by
    intro n
    rw [matrixThetaTerm_def, matrixThetaTerm_def]
    dsimp only [factor]
    rw [← Complex.exp_add]
    congr 1
    have hq_expand :
        (∑ i, ∑ j, ((n + m) i : ℂ) * (S i j : ℂ) * ((n + m) j : ℂ)) =
          (∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ)) +
            2 * (∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (m j : ℂ)) +
            (∑ i, ∑ j, (m i : ℂ) * (S i j : ℂ) * (m j : ℂ)) := by
      have hcross : (∑ i, ∑ j, (m i : ℂ) * (S i j : ℂ) * (n j : ℂ)) =
          ∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (m j : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hS.apply j i]
        ring
      simp only [Pi.add_apply, Int.cast_add, add_mul, mul_add, Finset.sum_add_distrib]
      linear_combination hcross
    have hlin : (∑ i : Fin d,
          (u i + (τ : ℂ) * ((S.map Complex.ofReal).mulVec (fun j ↦ (m j : ℂ)) i)) * (n i : ℂ)) =
        (∑ i, u i * (n i : ℂ)) +
          (τ : ℂ) * (∑ i, ∑ j, (n i : ℂ) * (S i j : ℂ) * (m j : ℂ)) := by
      simp only [add_mul, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq_expand, hlin]
    have hlin2 : (∑ i : Fin d, u i * ((n + m) i : ℂ)) =
        (∑ i, u i * (n i : ℂ)) + (∑ i, u i * (m i : ℂ)) := by
      simp [mul_add, Finset.sum_add_distrib]
    rw [hlin2]
    ring
  rw [matrixTheta_def, tsum_congr hterm, tsum_mul_left, matrixTheta_def]
  congr 1
  exact (Equiv.addRight m).tsum_eq (matrixThetaTerm S u τ)

/-! ### 4. Multivariate Modular S-Inversion Theorem -/

/-- Coordinatewise identity principle for entire functions on `Fin d → ℂ`: two entire functions
agreeing on `Fin d → ℝ` agree everywhere on `Fin d → ℂ`. -/
private lemma eq_of_real_eq_pi_fin {d : ℕ} {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (h₁ : Differentiable ℂ F₁) (h₂ : Differentiable ℂ F₂)
    (hR : ∀ w : Fin d → ℝ, F₁ (fun i ↦ (w i : ℂ)) = F₂ (fun i ↦ (w i : ℂ))) :
    F₁ = F₂ := by
  let P : ℕ → Prop := fun m ↦ ∀ u : Fin d → ℂ,
    (∀ i : Fin d, m ≤ i.val → (u i).im = 0) → F₁ u = F₂ u
  have hP0 : P 0 := fun u hu ↦ by
    rw [show u = fun i ↦ ((u i).re : ℂ) from funext fun i ↦ Complex.ext rfl (hu i (Nat.zero_le _))]
    exact hR (fun i ↦ (u i).re)
  have hPstep : ∀ m, m < d → P m → P (m + 1) := by
    intro m hm ih u hu
    let j : Fin d := ⟨m, hm⟩
    have hupd_diff : ∀ w : ℂ, DifferentiableAt ℂ (Function.update u j) w := fun w ↦
      differentiableAt_pi.mpr fun i ↦ by
        by_cases hij : i = j <;> [subst hij; skip] <;>
          simp [Function.update_self, Function.update_of_ne, *]
    have hreal : ∀ t : ℝ, F₁ (Function.update u j (t : ℂ)) = F₂ (Function.update u j (t : ℂ)) :=
      fun t ↦ ih _ fun i hi ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simpa [Function.update_of_ne hij] using hu i
            (Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun h ↦ hij (Fin.ext h.symm))))
    have hfun := Differentiable.eq_of_ofReal_eq
      (fun w ↦ h₁.differentiableAt.comp w (hupd_diff w))
      (fun w ↦ h₂.differentiableAt.comp w (hupd_diff w)) hreal
    simpa using congrFun hfun (u j)
  have hPg : ∀ m ≤ d, P m := fun m hm ↦ by
    induction m with
    | zero => exact hP0
    | succ m ihm => exact hPstep m (Nat.lt_of_succ_le hm) (ihm (Nat.le_of_succ_le hm))
  ext u
  exact hPg d le_rfl u fun i hi ↦ absurd i.isLt (not_lt_of_ge hi)

/-- Real-argument `S`-inversion of `ModularForm.matrixTheta`, proved via Poisson summation on
`EuclideanSpace ℝ (Fin d)` after linear change of variables by `S^{-1/2}`. -/
private lemma matrixTheta_S_smul_of_real {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (w : Fin d → ℝ) (τ : ℍ) :
    matrixTheta S (fun i ↦ (w i : ℂ)) (ModularGroup.S • τ) =
      ((-I * (τ : ℂ)) ^ ((d : ℂ) / 2) *
        cexp (π * I * (τ : ℂ) * ∑ i, ∑ j, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (w j : ℂ)) /
        (Real.sqrt S.det : ℂ)) *
        dualMatrixTheta S (fun i ↦ (w i : ℂ) * (τ : ℂ)) τ := by
  let E := EuclideanSpace ℝ (Fin d)
  let o : OrthonormalBasis (Fin d) ℝ E := EuclideanSpace.basisFun (Fin d) ℝ
  let eZ : (Fin d → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o.toBasis) :=
    (o.toBasis.restrictScalars ℤ).equivFun.symm
  have heZ_apply : ∀ (n : Fin d → ℤ) (i : Fin d), (eZ n : E) i = (n i : ℝ) := fun n i ↦ by
    have hrepr : o.repr (eZ n : E) i = (n i : ℝ) := by
      rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ]
      dsimp only [eZ]
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      simp
    exact (EuclideanSpace.basisFun_repr (𝕜 := ℝ) (ι := Fin d) (eZ n : E) i).symm.trans hrepr
  obtain ⟨C, hCC⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  set CM : Matrix (Fin d) (Fin d) ℝ := (C : Matrix (Fin d) (Fin d) ℝ)
  set BM : Matrix (Fin d) (Fin d) ℝ := CM⁻¹
  have hCM_det : IsUnit CM.det := C.det_ne_zero.isUnit
  have hBM_det : BM.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero C.det_ne_zero
  have hBM_inv : BM⁻¹ = CM := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul CM hCM_det)
  let B_cle : E ≃L[ℝ] E := BM.toEuclideanCLE hBM_det
  have hB_quad : BMᵀ * BM = S⁻¹ := by
    have hCMT_det : IsUnit CMᵀ.det := by
      rw [Matrix.det_transpose]
      exact hCM_det
    have hinv : S * (BMᵀ * BM) = 1 := by
      calc
        S * (BMᵀ * BM) = (CM * CMᵀ) * (CMᵀ⁻¹ * CM⁻¹) := by
            rw [hCC]; simp [BM, Matrix.transpose_nonsing_inv]
        _ = CM * ((CMᵀ * CMᵀ⁻¹) * CM⁻¹) := by simp only [Matrix.mul_assoc]
        _ = CM * (1 * CM⁻¹) := by rw [Matrix.mul_nonsing_inv CMᵀ hCMT_det]
        _ = CM * CM⁻¹ := by rw [Matrix.one_mul]
        _ = 1 := Matrix.mul_nonsing_inv CM hCM_det
    rw [Matrix.inv_eq_right_inv hinv]
  have hB_norm_sq : ∀ x : E, ‖B_cle x‖ ^ 2 = ∑ i, ∑ j, x i * S⁻¹ i j * x j := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [B_cle]
    rw [Matrix.toEuclideanCLE_apply]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin BM 1 x
    have h_one : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.toEuclideanLin BM x) = Matrix.toEuclideanLin BM x := by
      simp [Matrix.toLpLin_apply]
    rw [h_one, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hB_quad] at h1
    rw [h1, PiLp.inner_apply]
    simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hb : 0 < (-(π * I * (τ : ℂ))).re := by simpa using mul_pos Real.pi_pos τ.im_pos
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
  have hg_eq : ∀ x : E, (g : E → ℂ) x = cexp (π * I * (‖x‖ ^ 2 : ℝ) * (τ : ℂ)) := fun x ↦ by
    simp only [g, SchwartzMap.gaussian_apply]
    push_cast
    ring_nf
  let f : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B_cle g
  let v : E := WithLp.toLp 2 w
  have hps := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis f o v
  rw [← o.coe_toBasis] at hps
  have hS_coe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [neg_div]
  have hsqrt_det : |BM.det|⁻¹ = Real.sqrt S.det := by
    have hdet_sq : CM.det ^ 2 = S.det := by
      calc
        CM.det ^ 2 = CM.det * CMᵀ.det := by rw [Matrix.det_transpose, sq]
        _ = (CM * CMᵀ).det := (Matrix.det_mul CM CMᵀ).symm
        _ = S.det := congrArg Matrix.det hCC
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, inv_inv, ← Real.sqrt_sq_eq_abs,
      hdet_sq]
  have hF_eval : ∀ y : E,
      𝓕 (f : E → ℂ) y =
        (Real.sqrt S.det : ℂ) * ((τ : ℂ) / I) ^ (-(d : ℂ) / 2) *
          cexp (π * I * (∑ i, ∑ j, y i * S i j * y j : ℝ) * ((ModularGroup.S • τ : ℍ) : ℂ)) := by
    intro y
    have hcomp := ContinuousLinearEquiv.fourier_comp B_cle (g : E → ℂ) y
    have hf_coe : (f : E → ℂ) = (g : E → ℂ) ∘ B_cle := by
      ext x
      simp [f, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    have hdet : |B_cle.toLinearEquiv.toLinearMap.det|⁻¹ = Real.sqrt S.det := by
      have hB_lin : B_cle.toLinearEquiv.toLinearMap = BM.toEuclideanLin :=
        LinearMap.ext fun x ↦ Matrix.toEuclideanCLE_apply BM hBM_det x
      rw [hB_lin, LinearMap.det_toLpLin, hsqrt_det]
    have hadj : ContinuousLinearMap.adjoint (B_cle.symm : E →L[ℝ] E) y =
        Matrix.toEuclideanCLM (𝕜 := ℝ) CMᵀ y := by
      have hBsymm : (B_cle.symm : E →L[ℝ] E) = Matrix.toEuclideanCLM (𝕜 := ℝ) CM := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        rw [ContinuousLinearEquiv.coe_coe]
        dsimp only [B_cle]
        rw [Matrix.toEuclideanCLE_symm_apply, hBM_inv, Matrix.toEuclideanCLM_apply]
      rw [hBsymm, Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hy_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) CMᵀ y‖ ^ 2 =
        ∑ i, ∑ j, y i * S i j * y j := by
      rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply]
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin CMᵀ 1 y
      have h_one : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)
          (Matrix.toEuclideanLin CMᵀ y) = Matrix.toEuclideanLin CMᵀ y := by
        simp [Matrix.toLpLin_apply]
      rw [h_one, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        Matrix.mul_one, hCC] at h1
      rw [h1, PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hf_coe, hcomp, hdet, hadj, Complex.real_smul, funext hg_eq,
      TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul τ.im_pos, finrank_euclideanSpace_fin,
      hy_norm, hS_coe]
    ring
  have hSinv_symm : S⁻¹.IsSymm := hS.inv.isHermitian.isSymm
  have hlhs : (∑' ℓ : Submodule.span ℤ (Set.range o.toBasis), f (v + ℓ)) =
      cexp (π * I * (τ : ℂ) * ∑ i, ∑ j, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (w j : ℂ)) *
        dualMatrixTheta S (fun i ↦ (w i : ℂ) * (τ : ℂ)) τ := by
    rw [← eZ.toEquiv.tsum_eq, dualMatrixTheta, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [LinearEquiv.coe_toEquiv]
    have hv_coe : ∀ i, (v + (eZ n : E)) i = w i + (n i : ℝ) := fun i ↦ by
      rw [PiLp.add_apply, heZ_apply n i]
    rw [show f (v + (eZ n : E)) = (g : E → ℂ) (B_cle (v + (eZ n : E))) from rfl, hg_eq,
      hB_norm_sq, dualMatrixThetaTerm_def, ← Complex.exp_add]
    congr 1
    have hq_exp :
        ((∑ i, ∑ j, (v + (eZ n : E)) i * S⁻¹ i j * (v + (eZ n : E)) j : ℝ) : ℂ) =
          (∑ i, ∑ j, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (w j : ℂ)) +
            2 * (∑ i, ∑ j, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (n j : ℂ)) +
            (∑ i, ∑ j, (n i : ℂ) * ((S⁻¹) i j : ℂ) * (n j : ℂ)) := by
      simp_rw [hv_coe]
      have hcross : (∑ i : Fin d, ∑ j : Fin d, (n i : ℂ) * ((S⁻¹) i j : ℂ) * (w j : ℂ)) =
          ∑ i : Fin d, ∑ j : Fin d, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (n j : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hSinv_symm.apply j i]
        ring
      push_cast
      simp only [add_mul, mul_add, Finset.sum_add_distrib]
      linear_combination hcross
    rw [hq_exp]
    have hlin_c : (∑ i : Fin d, ∑ j : Fin d, ((w i : ℂ) * (τ : ℂ)) * ((S⁻¹) i j : ℂ) * (n j : ℂ)) =
        (τ : ℂ) * ∑ i, ∑ j, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (n j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin_c]
    ring
  have hrhs : (∑' m : Submodule.span ℤ (Set.range o.toBasis),
        𝓕 (f : E → ℂ) m * cexp (2 * π * I * ⟪v, (m : E)⟫)) =
      (Real.sqrt S.det : ℂ) * ((τ : ℂ) / I) ^ (-(d : ℂ) / 2) *
        matrixTheta S (fun i ↦ (w i : ℂ)) (ModularGroup.S • τ) := by
    rw [← eZ.toEquiv.tsum_eq, matrixTheta_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [LinearEquiv.coe_toEquiv]
    have hinner : ⟪v, (eZ n : E)⟫ = ∑ i, w i * (n i : ℝ) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [heZ_apply n i, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hF_eval, hinner]
    simp_rw [heZ_apply n]
    rw [matrixThetaTerm_def, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hlhs, hrhs] at hps
  have hdet_pos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  have hdet_ne : (Real.sqrt S.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet_pos.ne'
  have htau_div : (τ : ℂ) / I = -I * (τ : ℂ) := by rw [div_I]; ring
  have hpow_mul : ((τ : ℂ) / I) ^ ((d : ℂ) / 2) * ((τ : ℂ) / I) ^ (-(d : ℂ) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ (div_ne_zero τ.ne_zero I_ne_zero)]
    ring_nf
    exact Complex.cpow_zero _
  have h1 := congrArg (((τ : ℂ) / I) ^ ((d : ℂ) / 2) * ·) hps.symm
  have hsol :
      (Real.sqrt S.det : ℂ) * matrixTheta S (fun i ↦ (w i : ℂ)) (ModularGroup.S • τ) =
        ((τ : ℂ) / I) ^ ((d : ℂ) / 2) *
          cexp (π * I * (τ : ℂ) * ∑ i, ∑ j, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (w j : ℂ)) *
          dualMatrixTheta S (fun i ↦ (w i : ℂ) * (τ : ℂ)) τ := by
    calc
      (Real.sqrt S.det : ℂ) * matrixTheta S (fun i ↦ (w i : ℂ)) (ModularGroup.S • τ)
        = (Real.sqrt S.det : ℂ) *
            ((((τ : ℂ) / I) ^ ((d : ℂ) / 2) * ((τ : ℂ) / I) ^ (-(d : ℂ) / 2)) *
              matrixTheta S (fun i ↦ (w i : ℂ)) (ModularGroup.S • τ)) := by
            rw [hpow_mul, one_mul]
      _ = ((τ : ℂ) / I) ^ ((d : ℂ) / 2) *
            ((Real.sqrt S.det : ℂ) * ((τ : ℂ) / I) ^ (-(d : ℂ) / 2) *
              matrixTheta S (fun i ↦ (w i : ℂ)) (ModularGroup.S • τ)) := by ring
      _ = ((τ : ℂ) / I) ^ ((d : ℂ) / 2) *
            (cexp (π * I * (τ : ℂ) * ∑ i, ∑ j, (w i : ℂ) * ((S⁻¹) i j : ℂ) * (w j : ℂ)) *
              dualMatrixTheta S (fun i ↦ (w i : ℂ) * (τ : ℂ)) τ) := h1
      _ = _ := by ring
  rw [← htau_div, div_mul_eq_mul_div, eq_div_iff hdet_ne, mul_comm _ (Real.sqrt S.det : ℂ)]
  exact hsol

/-- **Multivariate matrix theta `S`-inversion formula**: for any dimension `d : ℕ`, real
positive-definite matrix `S : Matrix (Fin d) (Fin d) ℝ`, complex vector `u : Fin d → ℂ`, and
`τ : ℍ`,
`Θ_S(u/τ; -1/τ) = ((-iτ)^(d/2) exp(π i u^t S⁻¹ u / τ) / √(det S)) Θ_S^*(u; τ)`. -/
theorem matrixTheta_S_smul {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (u : Fin d → ℂ) (τ : ℍ) :
    matrixTheta S (fun i ↦ u i / (τ : ℂ)) (ModularGroup.S • τ) =
      ((-I * (τ : ℂ)) ^ ((d : ℂ) / 2) *
        cexp (π * I / (τ : ℂ) * ∑ i, ∑ j, u i * ((S⁻¹) i j : ℂ) * u j) /
        (Real.sqrt S.det : ℂ)) *
        dualMatrixTheta S u τ := by
  let F₁ : (Fin d → ℂ) → ℂ := fun w ↦ matrixTheta S w (ModularGroup.S • τ)
  let F₂ : (Fin d → ℂ) → ℂ := fun w ↦
    ((-I * (τ : ℂ)) ^ ((d : ℂ) / 2) *
      cexp (π * I * (τ : ℂ) * ∑ i, ∑ j, w i * ((S⁻¹) i j : ℂ) * w j) /
      (Real.sqrt S.det : ℂ)) *
      dualMatrixTheta S (fun i ↦ w i * (τ : ℂ)) τ
  have hquad_diff : Differentiable ℂ
      (fun w : Fin d → ℂ ↦ ∑ i, ∑ j, w i * ((S⁻¹) i j : ℂ) * w j) :=
    Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
      ((differentiable_apply i).mul_const _).mul (differentiable_apply j)
  have hpre : Differentiable ℂ (fun w : Fin d → ℂ ↦
      (-I * (τ : ℂ)) ^ ((d : ℂ) / 2) *
        cexp (π * I * (τ : ℂ) * ∑ i, ∑ j, w i * ((S⁻¹) i j : ℂ) * w j) /
        (Real.sqrt S.det : ℂ)) := by
    have h1 := (((hquad_diff.const_mul (π * I * (τ : ℂ))).cexp).const_mul
      ((-I * (τ : ℂ)) ^ ((d : ℂ) / 2))).mul_const ((Real.sqrt S.det : ℂ)⁻¹)
    simpa [div_eq_mul_inv] using h1
  have hF₂ : Differentiable ℂ F₂ :=
    hpre.mul ((differentiable_dualMatrixTheta hS τ).comp
      (differentiable_pi.mpr fun i ↦ (differentiable_apply i).mul_const (τ : ℂ)))
  have hw := congrFun (eq_of_real_eq_pi_fin
    (differentiable_matrixTheta hS (ModularGroup.S • τ)) hF₂
    (fun w ↦ matrixTheta_S_smul_of_real hS w τ)) (fun i ↦ u i / (τ : ℂ))
  dsimp only [F₁, F₂] at hw
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hquad_div :
      π * I * (τ : ℂ) *
          ∑ i : Fin d, ∑ j : Fin d, (u i / (τ : ℂ)) * ((S⁻¹) i j : ℂ) * (u j / (τ : ℂ)) =
        π * I / (τ : ℂ) * ∑ i : Fin d, ∑ j : Fin d, u i * ((S⁻¹) i j : ℂ) * u j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hτ]
  rw [show (fun i : Fin d ↦ u i / (τ : ℂ) * (τ : ℂ)) = u from
    funext fun i ↦ div_mul_cancel₀ (u i) hτ, hquad_div] at hw
  exact hw

/-! ### 5. Root-Lattice Gram Matrices and Non-Vacuity Witnesses -/

/-- In dimension `d = 0`, `matrixTheta` is identically `1`. -/
@[simp]
theorem matrixTheta_fin_zero (S : Matrix (Fin 0) (Fin 0) ℝ) (u : Fin 0 → ℂ) (τ : ℍ) :
    matrixTheta S u τ = 1 := by
  rw [matrixTheta_def]
  simp [matrixThetaTerm]

/-- In dimension `d = 0`, `dualMatrixTheta` is identically `1`. -/
@[simp]
theorem dualMatrixTheta_fin_zero (S : Matrix (Fin 0) (Fin 0) ℝ) (u : Fin 0 → ℂ) (τ : ℍ) :
    dualMatrixTheta S u τ = 1 := by
  rw [dualMatrixTheta_def]
  simp

/-- In dimension `d = 1` with `S = 1`, `matrixTheta` specializes to Mathlib's two-variable Jacobi
theta function `jacobiTheta₂ (u 0) τ`. -/
theorem matrixTheta_fin_one_one (u : Fin 1 → ℂ) (τ : ℍ) :
    matrixTheta (1 : Matrix (Fin 1) (Fin 1) ℝ) u τ = jacobiTheta₂ (u 0) τ := by
  rw [matrixTheta_def, jacobiTheta₂]
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp [matrixThetaTerm_def, jacobiTheta₂_term]
  ring_nf

/-- For every `d : ℕ`, the `d × d` matrix `S` with `2` on the diagonal and `1` off the diagonal
(the Gram matrix of the `A_d` root lattice in the basis `{e_i - e_0}`) is positive definite. -/
theorem posDef_diag_two_offDiag_one (d : ℕ) :
    (Matrix.of (fun i j : Fin d ↦ if i = j then (2 : ℝ) else 1)).PosDef := by
  set S : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (fun i j : Fin d ↦ if i = j then (2 : ℝ) else 1)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    by_cases hij : i = j <;> simp [S, hij, eq_comm]
  · have hquad : x ⬝ᵥ S *ᵥ x = (∑ i : Fin d, x i ^ 2) + (∑ i : Fin d, x i) ^ 2 := by
      have hS_split : ∀ i j : Fin d,
          (if i = j then (2 : ℝ) else 1) = (if i = j then 1 else 0) + 1 :=
        fun i j ↦ by by_cases hij : i = j <;> simp [hij]; norm_num
      simp only [dotProduct, mulVec, S, Matrix.of_apply, Finset.mul_sum, hS_split, mul_add,
        add_mul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji; simp [hji.symm]
        · simp
      · rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hpos : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    have hle : x i₀ ^ 2 ≤ ∑ i : Fin d, x i ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin d ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i₀)
    have hsq_nn : 0 ≤ (∑ i : Fin d, x i) ^ 2 := sq_nonneg _
    rw [star_trivial, hquad]
    linarith

/-- Determinant of the `A_d` Gram matrix `S_{ij} = 1 + δ_{ij}` equals `d + 1`. -/
theorem det_diag_two_offDiag_one (d : ℕ) :
    (Matrix.of (fun i j : Fin d ↦ if i = j then (2 : ℝ) else 1)).det = (d : ℝ) + 1 := by
  have hS_eq : Matrix.of (fun i j : Fin d ↦ if i = j then (2 : ℝ) else 1) =
      1 + Matrix.replicateCol Unit (fun _ : Fin d ↦ (1 : ℝ)) *
        Matrix.replicateRow Unit (fun _ : Fin d ↦ (1 : ℝ)) := by
    ext i j
    by_cases hij : i = j <;>
      simp [hij, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow]
    norm_num
  rw [hS_eq, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

/-- Positive witness in dimension `d = 1`: `![![2]]` is positive definite with determinant `2`. -/
theorem posDef_fin_one_two :
    (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ))).PosDef := by
  rw [Matrix.posDef_fin_one_iff]
  simp

/-- Positive witness in dimension `d = 2`: `[[2, 1], [1, 2]]` is positive definite with determinant
`3`, and `matrixTheta_S_smul` evaluates cleanly on it. -/
theorem exists_posDef_matrixTheta_S_smul_fin_two (u : Fin 2 → ℂ) (τ : ℍ) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef ∧ S.det = 3 ∧
      matrixTheta S (fun i ↦ u i / (τ : ℂ)) (ModularGroup.S • τ) =
        ((-I * (τ : ℂ)) ^ (1 : ℂ) *
          cexp (π * I / (τ : ℂ) * ∑ i, ∑ j, u i * ((S⁻¹) i j : ℂ) * u j) /
          (Real.sqrt 3 : ℂ)) *
          dualMatrixTheta S u τ := by
  refine ⟨Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1),
    posDef_diag_two_offDiag_one 2, ?_, ?_⟩
  · simpa using (det_diag_two_offDiag_one 2).trans (by norm_num)
  · have hS := posDef_diag_two_offDiag_one 2
    have hdet : (Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)).det = 3 := by
      simpa using (det_diag_two_offDiag_one 2).trans (by norm_num)
    simpa [hdet, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num] using matrixTheta_S_smul hS u τ

/-- Negative witness in dimension `d = 2`: the indefinite symmetric matrix `[[1, 2], [2, 1]]` is
not positive definite. -/
theorem not_posDef_fin_two_indef :
    ¬ (Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 2)).PosDef := by
  intro h
  have hv : (![(1 : ℝ), -1]) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have hpos := h.dotProduct_mulVec_pos hv
  simp [dotProduct, mulVec, Fin.sum_univ_two] at hpos

end ModularForm

end
