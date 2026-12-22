/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Four-Dimensional Minkowski Dirac Matrices, Adjoint Bilinears, and Closed-Chain Spectral Algebra

This module develops the four-dimensional $(+,-,-,-)$ Minkowski Dirac-Clifford algebra in
`Matrix (Fin 4) (Fin 4) ℂ` under standard Lean axioms: Minkowski contractions and index lowering,
Dirac matrices `Dirac.gamma`, chirality matrix `Dirac.gamma5`, spin tensor `Dirac.sigmaTensor`,
Feynman slash operators, the Dirac adjoint and spinor inner product `Dirac.spinorInner` with
$(2, 2)$ spectral inertia bounds, the closed-chain Clifford decomposition and characteristic
polynomial of affine vector-scalar Dirac kernels, and the free massive Dirac Hamiltonian symbol.

## Main declarations

* `Dirac.minkowskiSign`, `Dirac.minkowskiEta`, `Dirac.minkowskiInnerReal`,
  `Dirac.minkowskiSqReal`, `Dirac.minkowskiCovInner`, `Dirac.minkowskiCovSq`, `Dirac.lowerIndex`.
* `Dirac.gamma`, `Dirac.gamma_mul_add_mul`, `Dirac.gamma5`, `Dirac.sigmaTensor`,
  `Dirac.gamma_mul_gamma`, `Dirac.feynmanSlashCov`, `Dirac.feynmanSlash`, `Dirac.feynmanSlash_sq`.
* `Dirac.diracAdjoint`, `Dirac.spinorInner`, `Dirac.diracAdjoint_gamma`,
  `Dirac.diracAdjoint_sigmaTensor`, `Dirac.trace_one`, `Dirac.trace_gamma`,
  `Dirac.charpoly_gamma_zero`, `Dirac.card_eigenvalues_gamma_zero_eq_one`,
  `Dirac.card_eigenvalues_gamma_zero_eq_neg_one`,
  `Dirac.finrank_le_two_of_spinorInner_pos`, `Dirac.finrank_le_two_of_spinorInner_neg`.
* `Dirac.vectorScalarKernel`, `Dirac.closedChainMatrix`, `Dirac.closedChainScalar`,
  `Dirac.closedChainVector`, `Dirac.closedChainBivector`, `Dirac.closedChainDiscriminant`,
  `Dirac.closedChainMatrix_eq_decomposition`, `Dirac.closedChainMatrix_sub_scalar_sq`,
  `Dirac.closedChainScalar_sq_sub_discriminant`, `Dirac.charpoly_closedChainMatrix`.
* `Dirac.diracHamiltonian`, `Dirac.isHermitian_diracHamiltonian`, `Dirac.diracHamiltonian_sq`.

## References

* P. Lounesto, *Clifford Algebras and Spinors*, 2nd ed., London Math. Soc. Lecture Note Ser. 286,
  Cambridge University Press, 2001, `doi:10.1017/cbo9780511526022`.
* J. E. Gilbert and M. A. M. Murray, *Clifford Algebras and Dirac Operators in Harmonic Analysis*,
  Cambridge Stud. Adv. Math. 26, Cambridge University Press, 1991, `doi:10.1017/cbo9780511611582`.
* N. Berline, E. Getzler, and M. Vergne, *Heat Kernels and Dirac Operators*, Grundlehren Math.
  Wiss. 298, Springer, 1992, `doi:10.1007/978-3-642-58088-8`.
* Patrick Fischer, Claudio F. Paganini, *Causal Fermion Systems: Spacetime as the web of
  correlations of a many-body quantum system*, arXiv:2504.19272 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Polynomial
open scoped Matrix

namespace Dirac

/-! ### Minkowski metric, contractions, and index lowering -/

/-- Minkowski metric diagonal sign `(+1, -1, -1, -1)` on `Fin 4`. -/
def minkowskiSign (μ : Fin 4) : ℝ := if μ = 0 then 1 else -1

theorem minkowskiSign_def (μ : Fin 4) : minkowskiSign μ = if μ = 0 then 1 else -1 := by rfl

@[simp, grind =] theorem minkowskiSign_zero : minkowskiSign 0 = 1 := by rfl

@[simp, grind =] theorem minkowskiSign_one : minkowskiSign 1 = -1 := by rfl

@[simp, grind =] theorem minkowskiSign_two : minkowskiSign 2 = -1 := by rfl

@[simp, grind =] theorem minkowskiSign_three : minkowskiSign 3 = -1 := by rfl

private lemma minkowskiSign_of_ne_zero {μ : Fin 4} (hμ : μ ≠ 0) : minkowskiSign μ = -1 := by
  simp [minkowskiSign, hμ]

/-- Every Minkowski sign squares to `1`. -/
@[simp] theorem minkowskiSign_sq (μ : Fin 4) : minkowskiSign μ ^ 2 = 1 := by
  fin_cases μ <;> norm_num

/-- Diagonal Minkowski metric tensor `η_{μν}` with signature `(+1, -1, -1, -1)`. -/
def minkowskiEta (μ ν : Fin 4) : ℝ := if μ = ν then minkowskiSign μ else 0

theorem minkowskiEta_def (μ ν : Fin 4) :
    minkowskiEta μ ν = if μ = ν then minkowskiSign μ else 0 := by rfl

@[simp, grind =] theorem minkowskiEta_self (μ : Fin 4) : minkowskiEta μ μ = minkowskiSign μ := by
  simp [minkowskiEta]

private lemma minkowskiEta_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : minkowskiEta μ ν = 0 := by
  simp [minkowskiEta, h]

/-- Symmetry `η_{μν} = η_{νμ}` of the Minkowski metric tensor. -/
theorem minkowskiEta_comm (μ ν : Fin 4) : minkowskiEta μ ν = minkowskiEta ν μ := by
  by_cases h : μ = ν; · subst h; rfl
  simp [minkowskiEta, h, Ne.symm h]

/-- Real Minkowski bilinear pairing with signature `(+1, -1, -1, -1)`. -/
def minkowskiInnerReal (x y : Fin 4 → ℝ) : ℝ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

theorem minkowskiInnerReal_def (x y : Fin 4 → ℝ) :
    minkowskiInnerReal x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := by rfl

/-- Summation formula `minkowskiInnerReal x y = ∑ μ, minkowskiSign μ * x μ * y μ`. -/
theorem minkowskiInnerReal_eq_sum (x y : Fin 4 → ℝ) :
    minkowskiInnerReal x y = ∑ μ : Fin 4, minkowskiSign μ * x μ * y μ := by
  rw [Fin.sum_univ_four, minkowskiInnerReal]; simp; ring

/-- Real Minkowski quadratic form `x₀² - x₁² - x₂² - x₃²`. -/
def minkowskiSqReal (x : Fin 4 → ℝ) : ℝ := minkowskiInnerReal x x

theorem minkowskiSqReal_def (x : Fin 4 → ℝ) : minkowskiSqReal x = minkowskiInnerReal x x := by rfl

/-- Complexified Minkowski bilinear contraction `η^{μν} u_μ v_ν` (without conjugation). -/
def minkowskiCovInner (u v : Fin 4 → ℂ) : ℂ := u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

theorem minkowskiCovInner_def (u v : Fin 4 → ℂ) :
    minkowskiCovInner u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by rfl

/-- Summation formula `minkowskiCovInner u v = ∑ μ, minkowskiSign μ * u μ * v μ`. -/
theorem minkowskiCovInner_eq_sum (u v : Fin 4 → ℂ) :
    minkowskiCovInner u v = ∑ μ : Fin 4, (minkowskiSign μ : ℂ) * u μ * v μ := by
  rw [Fin.sum_univ_four, minkowskiCovInner]; simp; ring

/-- Complexified Minkowski quadratic contraction `η^{μν} u_μ u_ν`. -/
def minkowskiCovSq (u : Fin 4 → ℂ) : ℂ := minkowskiCovInner u u

theorem minkowskiCovSq_def (u : Fin 4 → ℂ) : minkowskiCovSq u = minkowskiCovInner u u := by rfl

private lemma minkowskiCovSq_ofReal (x : Fin 4 → ℝ) :
    minkowskiCovSq (fun μ ↦ (x μ : ℂ)) = (minkowskiSqReal x : ℂ) := by
  simp [minkowskiCovSq, minkowskiSqReal, minkowskiCovInner, minkowskiInnerReal]

/-- Minkowski index-lowering map `x_μ = η_{μν} x^ν = minkowskiSign μ * x μ` on `Fin 4 → ℂ`. -/
def lowerIndex (x : Fin 4 → ℂ) (μ : Fin 4) : ℂ := (minkowskiSign μ : ℂ) * x μ

theorem lowerIndex_def (x : Fin 4 → ℂ) :
    lowerIndex x = fun μ ↦ (minkowskiSign μ : ℂ) * x μ := by rfl

@[simp, grind =] theorem lowerIndex_apply (x : Fin 4 → ℂ) (μ : Fin 4) :
    lowerIndex x μ = (minkowskiSign μ : ℂ) * x μ := by rfl

/-- Lowering an index twice is the identity on `Fin 4 → ℂ`. -/
@[simp] theorem lowerIndex_lowerIndex (x : Fin 4 → ℂ) : lowerIndex (lowerIndex x) = x := by
  ext μ; fin_cases μ <;> simp

/-- Index lowering preserves `Dirac.minkowskiCovInner`. -/
@[simp] theorem minkowskiCovInner_lowerIndex (x y : Fin 4 → ℂ) :
    minkowskiCovInner (lowerIndex x) (lowerIndex y) = minkowskiCovInner x y := by
  simp only [minkowskiCovInner, lowerIndex_apply, minkowskiSign_zero, minkowskiSign_one,
    minkowskiSign_two, minkowskiSign_three]; norm_num

/-- Index lowering preserves `Dirac.minkowskiCovSq`. -/
@[simp] theorem minkowskiCovSq_lowerIndex (x : Fin 4 → ℂ) :
    minkowskiCovSq (lowerIndex x) = minkowskiCovSq x :=
  minkowskiCovInner_lowerIndex x x

/-! ### Standard Dirac gamma matrices, Clifford relations, chirality, and Feynman slash -/

/-- The four `4 × 4` Dirac gamma matrices `γ⁰, γ¹, γ², γ³` in the standard Dirac representation
with `γ⁰ = diag(1, 1, -1, -1)` and `γʲ = [[0, σʲ], [-σʲ, 0]]`. -/
@[expose] def gamma (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if μ = 0 then if i = j then (if i = 0 ∨ i = 1 then 1 else -1) else 0
    else if μ = 1 then
      if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1
      else if (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then -1 else 0
    else if μ = 2 then
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then Complex.I
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -Complex.I else 0
    else if (i = 0 ∧ j = 2) ∨ (i = 3 ∧ j = 1) then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) then -1 else 0

/-- Diagonal representation `γ⁰ = diag(1, 1, -1, -1)`. -/
theorem gamma_zero_eq_diagonal : gamma 0 = Matrix.diagonal ![1, 1, -1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.diagonal]

private lemma gamma_mul_self (μ : Fin 4) :
    gamma μ * gamma μ = (minkowskiSign μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply]

private lemma gamma_anticomm_lt {μ ν : Fin 4} (h : μ < ν) :
    gamma μ * gamma ν + gamma ν * gamma μ = 0 := by
  fin_cases μ <;> fin_cases ν
  all_goals try (exfalso; revert h; decide)
  all_goals ext i j; fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply]

/-- Clifford anticommutation relation `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} I₄`. -/
theorem gamma_mul_add_mul (μ ν : Fin 4) :
    gamma μ * gamma ν + gamma ν * gamma μ =
      (2 * minkowskiEta μ ν : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · rw [gamma_anticomm_lt h, minkowskiEta_of_ne h.ne]; simp
  · rw [gamma_mul_self, minkowskiEta_self, ← add_smul]; congr 1; ring
  · rw [add_comm, gamma_anticomm_lt h, minkowskiEta_of_ne h.ne']; simp

private lemma gamma_zero_mul_self : gamma 0 * gamma 0 = 1 := by simpa using gamma_mul_self 0

/-- The temporal Dirac matrix satisfies `(γ⁰)² = I₄`. -/
@[simp] theorem gamma_zero_sq : gamma 0 ^ 2 = 1 := by rw [sq, gamma_zero_mul_self]

/-- Spatial Dirac matrices (`μ ≠ 0`) satisfy `(γ^μ)² = -I₄`. -/
theorem gamma_spatial_sq {μ : Fin 4} (hμ : μ ≠ 0) : gamma μ ^ 2 = -1 := by
  rw [sq, gamma_mul_self, minkowskiSign_of_ne_zero hμ, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_smul]

private lemma gamma_mul_neg_of_ne {μ ν : Fin 4} (h : μ ≠ ν) :
    gamma μ * gamma ν = -(gamma ν * gamma μ) := by
  have hsum := gamma_mul_add_mul μ ν
  rw [minkowskiEta_of_ne h, Complex.ofReal_zero, mul_zero, zero_smul] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- The Dirac chirality matrix `γ⁵ = i γ⁰ γ¹ γ² γ³`. -/
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ := Complex.I • (gamma 0 * gamma 1 * gamma 2 * gamma 3)

theorem gamma5_def : gamma5 = Complex.I • (gamma 0 * gamma 1 * gamma 2 * gamma 3) := by rfl

private lemma gamma5_eq_offDiag :
    gamma5 = Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma5, gamma, Matrix.mul_apply]

/-- Chirality involutivity `(γ⁵)² = I₄`. -/
@[simp] theorem gamma5_sq : gamma5 ^ 2 = 1 := by
  rw [sq, gamma5_eq_offDiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The chirality matrix `γ⁵` is Hermitian. -/
theorem isHermitian_gamma5 : gamma5.IsHermitian := by
  rw [Matrix.IsHermitian, gamma5_eq_offDiag]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `γ⁵` anticommutes with all four Dirac gamma matrices `γ^μ`. -/
theorem gamma5_mul_add_mul (μ : Fin 4) : gamma5 * gamma μ + gamma μ * gamma5 = 0 := by
  rw [gamma5_eq_offDiag]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply]

/-- The Dirac spin tensor `Σ^{μν} = (i / 2) [γ^μ, γ^ν]`. -/
noncomputable def sigmaTensor (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I / 2) • (gamma μ * gamma ν - gamma ν * gamma μ)

theorem sigmaTensor_def (μ ν : Fin 4) :
    sigmaTensor μ ν = (Complex.I / 2) • (gamma μ * gamma ν - gamma ν * gamma μ) := by rfl

/-- Diagonal vanishing `Σ^{μμ} = 0` of the Dirac spin tensor. -/
@[simp] theorem sigmaTensor_self (μ : Fin 4) : sigmaTensor μ μ = 0 := by simp [sigmaTensor]

/-- Antisymmetry `Σ^{νμ} = -Σ^{μν}` of the Dirac spin tensor. -/
theorem sigmaTensor_swap (μ ν : Fin 4) : sigmaTensor ν μ = -sigmaTensor μ ν := by
  simp only [sigmaTensor, ← smul_neg, neg_sub]

/-- Product decomposition `γ^μ γ^ν = η_{μν} I₄ - i Σ^{μν}`. -/
theorem gamma_mul_gamma (μ ν : Fin 4) :
    gamma μ * gamma ν = (minkowskiEta μ ν : ℂ) • 1 - Complex.I • sigmaTensor μ ν := by
  have hcliff := congrArg ((2 : ℂ)⁻¹ • ·) (gamma_mul_add_mul μ ν)
  rw [smul_smul, show (2 : ℂ)⁻¹ * (2 * (minkowskiEta μ ν : ℂ)) = (minkowskiEta μ ν : ℂ) by ring]
    at hcliff
  have hI : Complex.I * (Complex.I / 2) = -(2 : ℂ)⁻¹ := by
    rw [← mul_div_assoc, ← sq, Complex.I_sq]; ring
  rw [sigmaTensor, smul_smul, hI, neg_smul, sub_neg_eq_add, ← hcliff, smul_add, smul_sub]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Covariant Feynman slash `v_μ γ^μ = ∑ μ, v μ • gamma μ` for `v : Fin 4 → ℂ`. -/
def feynmanSlashCov (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ : Fin 4, v μ • gamma μ

theorem feynmanSlashCov_def (v : Fin 4 → ℂ) :
    feynmanSlashCov v = ∑ μ : Fin 4, v μ • gamma μ := by rfl

private lemma feynmanSlashCov_add (u v : Fin 4 → ℂ) :
    feynmanSlashCov (u + v) = feynmanSlashCov u + feynmanSlashCov v := by
  simp only [feynmanSlashCov, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma feynmanSlashCov_smul (c : ℂ) (v : Fin 4 → ℂ) :
    feynmanSlashCov (c • v) = c • feynmanSlashCov v := by
  simp only [feynmanSlashCov, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

private lemma feynmanSlashCov_mul (u v : Fin 4 → ℂ) :
    feynmanSlashCov u * feynmanSlashCov v =
      ∑ μ : Fin 4, ∑ ν : Fin 4, (u μ * v ν) • (gamma μ * gamma ν) := by
  rw [feynmanSlashCov, feynmanSlashCov, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ smul_mul_smul_comm _ _ _ _

/-- Anticommutator of two covariant Feynman slash matrices. -/
theorem feynmanSlashCov_mul_add_mul (u v : Fin 4 → ℂ) :
    feynmanSlashCov u * feynmanSlashCov v + feynmanSlashCov v * feynmanSlashCov u =
      (2 * minkowskiCovInner u v) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [feynmanSlashCov_mul u v, feynmanSlashCov_mul v u,
    Finset.sum_comm (f := fun ν μ ↦ (v ν * u μ) • (gamma ν * gamma μ)), ← Finset.sum_add_distrib]
  have hinner : ∀ μ : Fin 4,
      ∑ ν : Fin 4, ((u μ * v ν) • (gamma μ * gamma ν) + (v ν * u μ) • (gamma ν * gamma μ)) =
        (2 * (minkowskiSign μ : ℂ) * u μ * v μ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun μ ↦ by
    have hstep : ∀ ν : Fin 4,
        (u μ * v ν) • (gamma μ * gamma ν) + (v ν * u μ) • (gamma ν * gamma μ) =
          (u μ * v ν * (2 * minkowskiEta μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun ν ↦ by
      rw [mul_comm (v ν), ← smul_add, gamma_mul_add_mul, smul_smul]
    simp_rw [hstep, ← Finset.sum_smul]; congr 1; rw [Finset.sum_eq_single μ]
    · simp only [minkowskiEta_self]; ring
    · intro ν _ hν; simp [minkowskiEta_of_ne hν.symm]
    · intro hμ; exact absurd (Finset.mem_univ μ) hμ
  simp_rw [← Finset.sum_add_distrib, hinner, ← Finset.sum_smul, minkowskiCovInner_eq_sum,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Square of the covariant Feynman slash: `(v_μ γ^μ)² = minkowskiCovSq v • I₄`. -/
@[simp] theorem feynmanSlashCov_sq (v : Fin 4 → ℂ) :
    feynmanSlashCov v ^ 2 = minkowskiCovSq v • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := congrArg ((2 : ℂ)⁻¹ • ·) (feynmanSlashCov_mul_add_mul v v)
  rw [← two_smul ℂ (feynmanSlashCov v * feynmanSlashCov v), smul_smul, smul_smul] at h
  norm_num at h; rw [sq, h, minkowskiCovSq]; congr 1; ring

/-- Contravariant Feynman slash `x^μ γ_μ = η_{μν} x^ν γ^μ` via `Dirac.lowerIndex`. -/
def feynmanSlash (x : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := feynmanSlashCov (lowerIndex x)

theorem feynmanSlash_def (x : Fin 4 → ℂ) :
    feynmanSlash x = feynmanSlashCov (lowerIndex x) := by rfl

/-- Square of the contravariant Feynman slash: `(x^μ γ_μ)² = minkowskiCovSq x • I₄`. -/
@[simp] theorem feynmanSlash_sq (x : Fin 4 → ℂ) :
    feynmanSlash x ^ 2 = minkowskiCovSq x • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [feynmanSlash, feynmanSlashCov_sq, minkowskiCovSq_lowerIndex]

/-! ### Dirac adjoint, traces, spinor inner product, and inertia of `γ⁰` -/

/-- The Dirac adjoint `Ā = γ⁰ Aᴴ γ⁰` of a `4 × 4` complex matrix `A`. -/
def diracAdjoint (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  gamma 0 * A.conjTranspose * gamma 0

theorem diracAdjoint_def (A : Matrix (Fin 4) (Fin 4) ℂ) :
    diracAdjoint A = gamma 0 * A.conjTranspose * gamma 0 := by rfl

/-- The temporal Dirac matrix `γ⁰` is Hermitian. -/
theorem isHermitian_gamma_zero : (gamma 0).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma]

/-- Spatial Dirac matrices (`μ ≠ 0`) are skew-Hermitian: `(γ^μ)ᴴ = -γ^μ`. -/
theorem conjTranspose_gamma_spatial {μ : Fin 4} (hμ : μ ≠ 0) :
    (gamma μ).conjTranspose = -gamma μ := by
  fin_cases μ; · exact absurd rfl hμ
  all_goals ext i j; fin_cases i <;> fin_cases j <;> simp [gamma]

/-- The `4 × 4` identity matrix is self-adjoint under `Dirac.diracAdjoint`. -/
@[simp] theorem diracAdjoint_one : diracAdjoint 1 = 1 := by
  simp [diracAdjoint, gamma_zero_mul_self]

/-- Additivity of `Dirac.diracAdjoint`. -/
theorem diracAdjoint_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    diracAdjoint (A + B) = diracAdjoint A + diracAdjoint B := by
  simp only [diracAdjoint, Matrix.conjTranspose_add, mul_add, add_mul]

private lemma diracAdjoint_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    diracAdjoint (A - B) = diracAdjoint A - diracAdjoint B := by
  simp only [diracAdjoint, Matrix.conjTranspose_sub, mul_sub, sub_mul]

/-- Conjugate-linearity of `Dirac.diracAdjoint` under scalar multiplication. -/
theorem diracAdjoint_smul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    diracAdjoint (c • A) = star c • diracAdjoint A := by
  simp [diracAdjoint, Matrix.conjTranspose_smul]

/-- The Dirac adjoint reverses matrix multiplication: `diracAdjoint (A * B) = Ā_B * Ā_A`. -/
theorem diracAdjoint_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    diracAdjoint (A * B) = diracAdjoint B * diracAdjoint A := by
  simp only [diracAdjoint, Matrix.conjTranspose_mul]
  calc gamma 0 * (B.conjTranspose * A.conjTranspose) * gamma 0
      = gamma 0 * B.conjTranspose * (gamma 0 * gamma 0) * A.conjTranspose * gamma 0 := by
          rw [gamma_zero_mul_self, mul_one]; simp only [mul_assoc]
    _ = (gamma 0 * B.conjTranspose * gamma 0) * (gamma 0 * A.conjTranspose * gamma 0) := by
          simp only [mul_assoc]

/-- The Dirac adjoint is an involution on `Matrix (Fin 4) (Fin 4) ℂ`. -/
@[simp] theorem diracAdjoint_diracAdjoint (A : Matrix (Fin 4) (Fin 4) ℂ) :
    diracAdjoint (diracAdjoint A) = A := by
  simp only [diracAdjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    isHermitian_gamma_zero.eq]
  calc gamma 0 * (gamma 0 * (A * gamma 0)) * gamma 0
      = (gamma 0 * gamma 0) * A * (gamma 0 * gamma 0) := by simp only [mul_assoc]
    _ = A := by simp [gamma_zero_mul_self]

/-- Every Dirac gamma matrix is self-adjoint with respect to `Dirac.diracAdjoint`. -/
@[simp] theorem diracAdjoint_gamma (μ : Fin 4) : diracAdjoint (gamma μ) = gamma μ := by
  by_cases hμ : μ = 0
  · subst hμ; rw [diracAdjoint, isHermitian_gamma_zero.eq, gamma_zero_mul_self, one_mul]
  · rw [diracAdjoint, conjTranspose_gamma_spatial hμ, mul_neg,
      gamma_mul_neg_of_ne (Ne.symm hμ), neg_neg, mul_assoc, gamma_zero_mul_self, mul_one]

/-- Every Dirac spin tensor matrix `Σ^{μν}` is self-adjoint under `Dirac.diracAdjoint`. -/
@[simp] theorem diracAdjoint_sigmaTensor (μ ν : Fin 4) :
    diracAdjoint (sigmaTensor μ ν) = sigmaTensor μ ν := by
  rw [sigmaTensor, diracAdjoint_smul, diracAdjoint_sub, diracAdjoint_mul, diracAdjoint_mul,
    diracAdjoint_gamma, diracAdjoint_gamma,
    show star (Complex.I / 2) = -(Complex.I / 2) by simp [div_eq_mul_inv], neg_smul, ← smul_neg,
    neg_sub]

/-- The chirality matrix `γ⁵` is skew-adjoint under `Dirac.diracAdjoint`. -/
@[simp] theorem diracAdjoint_gamma5 : diracAdjoint gamma5 = -gamma5 := by
  rw [diracAdjoint, isHermitian_gamma5.eq, eq_neg_of_add_eq_zero_right (gamma5_mul_add_mul 0),
    neg_mul, mul_assoc, gamma_zero_mul_self, mul_one]

/-- Dirac adjoint of the covariant Feynman slash conjugates the vector components. -/
theorem diracAdjoint_feynmanSlashCov (v : Fin 4 → ℂ) :
    diracAdjoint (feynmanSlashCov v) = feynmanSlashCov (fun μ ↦ star (v μ)) := by
  rw [feynmanSlashCov, feynmanSlashCov, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [diracAdjoint_add, diracAdjoint_smul, diracAdjoint_gamma]

/-- Trace of the `4 × 4` identity matrix equals `4`. -/
theorem trace_one : (1 : Matrix (Fin 4) (Fin 4) ℂ).trace = 4 := by simp [Matrix.trace]

/-- Each Dirac gamma matrix `γ^μ` has trace `0`. -/
@[simp] theorem trace_gamma (μ : Fin 4) : (gamma μ).trace = 0 := by
  fin_cases μ <;> simp [Matrix.trace, Fin.sum_univ_four, gamma]

/-- The chirality matrix `γ⁵` has trace `0`. -/
@[simp] theorem trace_gamma5 : gamma5.trace = 0 := by
  rw [gamma5_eq_offDiag, Matrix.trace, Fin.sum_univ_four]; simp

/-- Each spin tensor matrix `Σ^{μν}` has trace `0`. -/
@[simp] theorem trace_sigmaTensor (μ ν : Fin 4) : (sigmaTensor μ ν).trace = 0 := by
  rw [sigmaTensor, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm (gamma μ), sub_self,
    smul_zero]

/-- Every covariant Feynman slash matrix has trace `0`. -/
@[simp] theorem trace_feynmanSlashCov (v : Fin 4 → ℂ) : (feynmanSlashCov v).trace = 0 := by
  simp [feynmanSlashCov, Matrix.trace_sum]

/-- Indefinite Hermitian Dirac spinor pairing `ū v = uᴴ γ⁰ v` on `Fin 4 → ℂ`. -/
def spinorInner (u v : Fin 4 → ℂ) : ℂ := star u ⬝ᵥ (gamma 0 *ᵥ v)

theorem spinorInner_def (u v : Fin 4 → ℂ) : spinorInner u v = star u ⬝ᵥ (gamma 0 *ᵥ v) := by rfl

/-- Real quadratic form `(spinorInner v v).re = ‖v 0‖² + ‖v 1‖² - ‖v 2‖² - ‖v 3‖²`. -/
theorem spinorInner_self_re (v : Fin 4 → ℂ) :
    (spinorInner v v).re = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 - ‖v 2‖ ^ 2 - ‖v 3‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have heq : spinorInner v v =
      star (v 0) * v 0 + star (v 1) * v 1 - star (v 2) * v 2 - star (v 3) * v 3 := by
    simp [spinorInner, dotProduct, Matrix.mulVec, Fin.sum_univ_four, gamma]; ring
  rw [heq]; simp only [Complex.sub_re, Complex.add_re, hnorm]

/-- `Dirac.diracAdjoint` is the metric adjoint with respect to `Dirac.spinorInner`. -/
theorem spinorInner_mulVec_right (A : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ) :
    spinorInner u (A *ᵥ v) = spinorInner (diracAdjoint A *ᵥ u) v := by
  have hconj : (diracAdjoint A).conjTranspose = gamma 0 * A * gamma 0 := by
    simp [diracAdjoint, Matrix.conjTranspose_mul, isHermitian_gamma_zero.eq, mul_assoc]
  rw [spinorInner, spinorInner, Matrix.star_mulVec, hconj, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [mul_assoc, gamma_zero_mul_self, mul_one]

/-- Characteristic polynomial `(X - 1)² (X + 1)²` of `γ⁰`. -/
theorem charpoly_gamma_zero : (gamma 0).charpoly = (X - 1) ^ 2 * (X + 1) ^ 2 := by
  have hdiag : gamma 0 =
      Matrix.diagonal fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (1 : ℂ) else -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.diagonal]
  rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_four]; simp; ring

private lemma card_eigenvalues_gamma_zero_aux (r : ℝ) (hr : r = 1 ∨ r = -1) :
    (Finset.univ.filter fun i : Fin 4 ↦ isHermitian_gamma_zero.eigenvalues i = r).card = 2 := by
  have hcp := isHermitian_gamma_zero.charpoly_eq; rw [charpoly_gamma_zero] at hcp
  have hroots := congrArg (fun p : ℂ[X] ↦ p.roots.count (r : ℂ)) hcp
  have hne1 : ((X - 1 : ℂ[X]) ^ 2) ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero 1)
  have hne2 : ((X + 1 : ℂ[X]) ^ 2) ≠ 0 := by
    simpa [sub_neg_eq_add] using pow_ne_zero 2 (X_sub_C_ne_zero (-1 : ℂ))
  have hlhs : (((X - 1 : ℂ[X]) ^ 2 * (X + 1) ^ 2).roots).count (r : ℂ) = 2 := by
    rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_pow, Polynomial.roots_pow,
      show (X - 1 : ℂ[X]) = X - C 1 by simp,
      show (X + 1 : ℂ[X]) = X - C (-1) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rcases hr with rfl | rfl <;> norm_num
  have hrhs : ((∏ i : Fin 4, (X - C (isHermitian_gamma_zero.eigenvalues i : ℂ))).roots).count
      (r : ℂ) =
      (Finset.univ.filter fun i : Fin 4 ↦ isHermitian_gamma_zero.eigenvalues i = r).card := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.count_map,
      Finset.card_def, Finset.filter_val]
    congr 2; ext i; simp [eq_comm]
  exact (hrhs.symm.trans hroots.symm).trans hlhs

/-- `γ⁰` has exactly two eigenvalues equal to `+1`. -/
theorem card_eigenvalues_gamma_zero_eq_one :
    (Finset.univ.filter fun i : Fin 4 ↦ isHermitian_gamma_zero.eigenvalues i = 1).card = 2 :=
  card_eigenvalues_gamma_zero_aux 1 (Or.inl rfl)

/-- `γ⁰` has exactly two eigenvalues equal to `-1`. -/
theorem card_eigenvalues_gamma_zero_eq_neg_one :
    (Finset.univ.filter fun i : Fin 4 ↦ isHermitian_gamma_zero.eigenvalues i = -1).card = 2 :=
  card_eigenvalues_gamma_zero_aux (-1) (Or.inr rfl)

private def spinorPairProj (a b : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi fun i ↦ LinearMap.proj (if i = 0 then a else b)

/-- Any complex subspace of `Fin 4 → ℂ` on which `Dirac.spinorInner` is strictly positive definite
has dimension at most `2`. -/
theorem finrank_le_two_of_spinorInner_pos (V : Submodule ℂ (Fin 4 → ℂ))
    (hV : ∀ v ∈ V, v ≠ 0 → 0 < (spinorInner v v).re) : Module.finrank ℂ V ≤ 2 := by
  have hinj : Function.Injective ((spinorPairProj 0 1).comp V.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    have h0 : (v : Fin 4 → ℂ) 0 = 0 := by
      simpa [spinorPairProj] using congrFun (LinearMap.mem_ker.mp hv) 0
    have h1 : (v : Fin 4 → ℂ) 1 = 0 := by
      simpa [spinorPairProj] using congrFun (LinearMap.mem_ker.mp hv) 1
    have hpos := hV v v.property (Subtype.coe_ne_coe.mpr hv0)
    rw [spinorInner_self_re, h0, h1] at hpos; norm_num at hpos
    linarith [sq_nonneg ‖(v : Fin 4 → ℂ) 2‖, sq_nonneg ‖(v : Fin 4 → ℂ) 3‖]
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Any complex subspace of `Fin 4 → ℂ` on which `Dirac.spinorInner` is strictly negative definite
has dimension at most `2`. -/
theorem finrank_le_two_of_spinorInner_neg (V : Submodule ℂ (Fin 4 → ℂ))
    (hV : ∀ v ∈ V, v ≠ 0 → (spinorInner v v).re < 0) : Module.finrank ℂ V ≤ 2 := by
  have hinj : Function.Injective ((spinorPairProj 2 3).comp V.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    have h2 : (v : Fin 4 → ℂ) 2 = 0 := by
      simpa [spinorPairProj] using congrFun (LinearMap.mem_ker.mp hv) 0
    have h3 : (v : Fin 4 → ℂ) 3 = 0 := by
      simpa [spinorPairProj] using congrFun (LinearMap.mem_ker.mp hv) 1
    have hneg := hV v v.property (Subtype.coe_ne_coe.mpr hv0)
    rw [spinorInner_self_re, h2, h3] at hneg; norm_num at hneg
    linarith [sq_nonneg ‖(v : Fin 4 → ℂ) 0‖, sq_nonneg ‖(v : Fin 4 → ℂ) 1‖]
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-! ### Vector-scalar kernel and closed-chain spectral algebra -/

/-- Affine vector-scalar Dirac kernel `K(α, β, ξ) = (i α) feynmanSlashCov ξ + β I₄`. -/
def vectorScalarKernel (α β : ℂ) (ξ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I * α) • feynmanSlashCov ξ + β • 1

theorem vectorScalarKernel_def (α β : ℂ) (ξ : Fin 4 → ℂ) :
    vectorScalarKernel α β ξ = (Complex.I * α) • feynmanSlashCov ξ + β • 1 := by rfl

/-- Dirac adjoint of `Dirac.vectorScalarKernel`. -/
theorem diracAdjoint_vectorScalarKernel (α β : ℂ) (ξ : Fin 4 → ℂ) :
    diracAdjoint (vectorScalarKernel α β ξ) =
      (-(Complex.I * star α)) • feynmanSlashCov (fun μ ↦ star (ξ μ)) + star β • 1 := by
  rw [vectorScalarKernel, diracAdjoint_add, diracAdjoint_smul, diracAdjoint_smul,
    diracAdjoint_one, diracAdjoint_feynmanSlashCov]
  congr 2; simp [mul_comm]

/-- Closed-chain matrix `H(α, β, ξ) = K(α, β, ξ) * diracAdjoint (K(α, β, ξ))`. -/
def closedChainMatrix (α β : ℂ) (ξ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  vectorScalarKernel α β ξ * diracAdjoint (vectorScalarKernel α β ξ)

theorem closedChainMatrix_def (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainMatrix α β ξ =
      vectorScalarKernel α β ξ * diracAdjoint (vectorScalarKernel α β ξ) := by rfl

/-- `Dirac.closedChainMatrix` is self-adjoint with respect to `Dirac.diracAdjoint`. -/
@[simp] theorem diracAdjoint_closedChainMatrix (α β : ℂ) (ξ : Fin 4 → ℂ) :
    diracAdjoint (closedChainMatrix α β ξ) = closedChainMatrix α β ξ := by
  rw [closedChainMatrix, diracAdjoint_mul, diracAdjoint_diracAdjoint]

/-- Real scalar component `b(α, β, ξ) = ‖α‖² Re ⟨ξ, ξ̄⟩_η + ‖β‖²` of `Dirac.closedChainMatrix`. -/
noncomputable def closedChainScalar (α β : ℂ) (ξ : Fin 4 → ℂ) : ℝ :=
  ‖α‖ ^ 2 * (minkowskiCovInner ξ (fun μ ↦ star (ξ μ))).re + ‖β‖ ^ 2

theorem closedChainScalar_def (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainScalar α β ξ =
      ‖α‖ ^ 2 * (minkowskiCovInner ξ (fun μ ↦ star (ξ μ))).re + ‖β‖ ^ 2 := by rfl

/-- Real four-vector coefficient `w_μ(α, β, ξ) = 2 Im(ᾱ β ξ̄_μ)` of `Dirac.closedChainMatrix`. -/
def closedChainVector (α β : ℂ) (ξ : Fin 4 → ℂ) (μ : Fin 4) : ℝ :=
  2 * (star α * β * star (ξ μ)).im

theorem closedChainVector_def (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainVector α β ξ = fun μ ↦ 2 * (star α * β * star (ξ μ)).im := by rfl

@[simp, grind =] theorem closedChainVector_apply (α β : ℂ) (ξ : Fin 4 → ℂ) (μ : Fin 4) :
    closedChainVector α β ξ μ = 2 * (star α * β * star (ξ μ)).im := by rfl

/-- Real antisymmetric bivector coefficient `B_{μν}(α, ξ) = ‖α‖² Im(ξ_μ ξ̄_ν)`. -/
noncomputable def closedChainBivector (α : ℂ) (ξ : Fin 4 → ℂ) (μ ν : Fin 4) : ℝ :=
  ‖α‖ ^ 2 * (ξ μ * star (ξ ν)).im

theorem closedChainBivector_def (α : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainBivector α ξ = fun μ ν ↦ ‖α‖ ^ 2 * (ξ μ * star (ξ ν)).im := by rfl

@[grind =] theorem closedChainBivector_apply (α : ℂ) (ξ : Fin 4 → ℂ) (μ ν : Fin 4) :
    closedChainBivector α ξ μ ν = ‖α‖ ^ 2 * (ξ μ * star (ξ ν)).im := by rfl

/-- Diagonal vanishing `B_{μμ}(α, ξ) = 0` of `Dirac.closedChainBivector`. -/
@[simp] theorem closedChainBivector_self (α : ℂ) (ξ : Fin 4 → ℂ) (μ : Fin 4) :
    closedChainBivector α ξ μ μ = 0 := by
  rw [closedChainBivector_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_im, mul_zero]

/-- Antisymmetry `B_{νμ}(α, ξ) = -B_{μν}(α, ξ)` of `Dirac.closedChainBivector`. -/
theorem closedChainBivector_swap (α : ℂ) (ξ : Fin 4 → ℂ) (μ ν : Fin 4) :
    closedChainBivector α ξ ν μ = -closedChainBivector α ξ μ ν := by
  rw [closedChainBivector_apply, closedChainBivector_apply,
    show ξ ν * star (ξ μ) = star (ξ μ * star (ξ ν)) by simp [mul_comm],
    Complex.star_def, Complex.conj_im, mul_neg]

/-- Real spectral discriminant `Δ(α, β, ξ)` of `Dirac.closedChainMatrix`. -/
noncomputable def closedChainDiscriminant (α β : ℂ) (ξ : Fin 4 → ℂ) : ℝ :=
  minkowskiSqReal (closedChainVector α β ξ) +
    2 * ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiSign μ * minkowskiSign ν *
      closedChainBivector α ξ μ ν ^ 2

theorem closedChainDiscriminant_def (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainDiscriminant α β ξ =
      minkowskiSqReal (closedChainVector α β ξ) +
        2 * ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiSign μ * minkowskiSign ν *
          closedChainBivector α ξ μ ν ^ 2 := by rfl

private lemma minkowskiCovInner_conj_eq_ofReal_re (ξ : Fin 4 → ℂ) :
    minkowskiCovInner ξ (fun μ ↦ star (ξ μ)) =
      ((minkowskiCovInner ξ (fun μ ↦ star (ξ μ))).re : ℂ) :=
  Complex.ext (by simp) (by simp [minkowskiCovInner, Complex.mul_conj])

private lemma closedChainVector_slash (α β : ℂ) (ξ : Fin 4 → ℂ) :
    (Complex.I * α * star β) • feynmanSlashCov ξ +
      (-(Complex.I * star α) * β) • feynmanSlashCov (fun μ ↦ star (ξ μ)) =
      feynmanSlashCov (fun μ ↦ (closedChainVector α β ξ μ : ℂ)) := by
  rw [← feynmanSlashCov_smul, ← feynmanSlashCov_smul, ← feynmanSlashCov_add]
  congr 1; ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, closedChainVector_apply]
  apply Complex.ext <;> simp <;> ring

private lemma closedChain_expand_raw (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainMatrix α β ξ =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • (feynmanSlashCov ξ * feynmanSlashCov (fun μ ↦ star (ξ μ))) +
        feynmanSlashCov (fun μ ↦ (closedChainVector α β ξ μ : ℂ)) + ((‖β‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have hnorm : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ha : (Complex.I * α) * -(Complex.I * star α) = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    calc (Complex.I * α) * -(Complex.I * star α) = -(Complex.I ^ 2) * (α * star α) := by ring
      _ = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hnorm]; ring
  rw [closedChainMatrix, diracAdjoint_vectorScalarKernel, vectorScalarKernel, add_mul, mul_add,
    mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_one, one_mul, one_mul, ha, mul_comm β, hnorm β, ← add_assoc,
    add_assoc (((‖α‖ ^ 2 : ℝ) : ℂ) • _), closedChainVector_slash]

/-- Exact Clifford-basis decomposition of `Dirac.closedChainMatrix` into scalar, vector, and
bivector channels with real coefficients. -/
theorem closedChainMatrix_eq_decomposition (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainMatrix α β ξ =
      (closedChainScalar α β ξ : ℂ) • 1 +
        ∑ μ : Fin 4, (closedChainVector α β ξ μ : ℂ) • gamma μ +
        ∑ μ : Fin 4, ∑ ν : Fin 4, (closedChainBivector α ξ μ ν : ℂ) • sigmaTensor μ ν := by
  -- Step 1: Expand `feynmanSlashCov ξ * feynmanSlashCov ξ̄` into scalar and spin-tensor parts
  have hslash : feynmanSlashCov ξ * feynmanSlashCov (fun μ ↦ star (ξ μ)) =
      ((minkowskiCovInner ξ (fun μ ↦ star (ξ μ))).re : ℂ) • 1 +
        ∑ μ : Fin 4, ∑ ν : Fin 4, (((ξ μ * star (ξ ν)).im : ℝ) : ℂ) • sigmaTensor μ ν := by
    rw [feynmanSlashCov_mul]
    simp_rw [gamma_mul_gamma, smul_sub, smul_smul, Finset.sum_sub_distrib]
    have hdiag : (∑ μ : Fin 4, ∑ ν : Fin 4,
        (ξ μ * star (ξ ν) * (minkowskiEta μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
        ((minkowskiCovInner ξ (fun μ ↦ star (ξ μ))).re : ℂ) • 1 := by
      simp_rw [← Finset.sum_smul]
      rw [← minkowskiCovInner_conj_eq_ofReal_re, minkowskiCovInner_eq_sum]; congr 1
      refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.sum_eq_single μ]
      · simp only [minkowskiEta_self]; ring
      · intro ν _ hν; simp [minkowskiEta_of_ne hν.symm]
      · intro hμ; exact absurd (Finset.mem_univ μ) hμ
    have hbiv : -(∑ μ : Fin 4, ∑ ν : Fin 4,
        (ξ μ * star (ξ ν) * Complex.I) • sigmaTensor μ ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, (((ξ μ * star (ξ ν)).im : ℝ) : ℂ) • sigmaTensor μ ν := by
      ext i j
      simp only [Fin.sum_univ_four, sigmaTensor_self, sigmaTensor_swap 1 0, sigmaTensor_swap 2 0,
        sigmaTensor_swap 3 0, sigmaTensor_swap 2 1, sigmaTensor_swap 3 1, sigmaTensor_swap 3 2,
        Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      apply Complex.ext <;> simp <;> ring
    rw [hdiag, sub_eq_add_neg, hbiv]
  -- Step 2: Combine with the linear vector term and normalize scalar coefficients
  rw [closedChain_expand_raw, hslash, smul_add, smul_smul, Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_smul]
  simp only [feynmanSlashCov, closedChainScalar, closedChainBivector_apply, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, add_smul]
  abel

/-- Trace identity `tr H(α, β, ξ) = 4 b(α, β, ξ)`. -/
theorem trace_closedChainMatrix (α β : ℂ) (ξ : Fin 4 → ℂ) :
    (closedChainMatrix α β ξ).trace = 4 * (closedChainScalar α β ξ : ℂ) := by
  rw [closedChainMatrix_eq_decomposition]; simp [Matrix.trace_sum, mul_comm]

private lemma sum_bivector_sq_eq (α : ℂ) (ξ : Fin 4 → ℂ) :
    2 * ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiSign μ * minkowskiSign ν *
      closedChainBivector α ξ μ ν ^ 2 =
      (‖α‖ ^ 2) ^ 2 *
        ((minkowskiCovInner ξ (fun μ ↦ star (ξ μ))).re ^ 2 - ‖minkowskiCovSq ξ‖ ^ 2) := by
  simp only [Fin.sum_univ_four, closedChainBivector_apply, minkowskiCovInner, minkowskiCovSq,
    minkowskiSign_zero, minkowskiSign_one, minkowskiSign_two, minkowskiSign_three,
    Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_im]; ring

private lemma comm_anticomm_of_sq_smul {X Y : Matrix (Fin 4) (Fin 4) ℂ} {c : ℂ}
    (hX : X * X = c • 1) : (X * Y - Y * X) * X + X * (X * Y - Y * X) = 0 := by
  calc (X * Y - Y * X) * X + X * (X * Y - Y * X)
      = X * Y * X - Y * (X * X) + ((X * X) * Y - X * Y * X) := by
          simp only [sub_mul, mul_sub, mul_assoc]
    _ = 0 := by rw [hX, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel

/-- Centered-square identity `(H - b I₄)² = Δ I₄` for `Dirac.closedChainMatrix`. -/
theorem closedChainMatrix_sub_scalar_sq (α β : ℂ) (ξ : Fin 4 → ℂ) :
    (closedChainMatrix α β ξ - (closedChainScalar α β ξ : ℂ) • 1) ^ 2 =
      (closedChainDiscriminant α β ξ : ℂ) • 1 := by
  let A := feynmanSlashCov ξ; let B := feynmanSlashCov (fun μ ↦ star (ξ μ))
  let s : ℝ := (minkowskiCovInner ξ (fun μ ↦ star (ξ μ))).re
  let T := A * B - (s : ℂ) • 1; let V := feynmanSlashCov (fun μ ↦ (closedChainVector α β ξ μ : ℂ))
  -- Step 1: Anticommutation of the traceless bivector part `T = A * B - s • 1` with `A`, `B`, `V`
  have hBA : B * A = (2 * (s : ℂ)) • 1 - A * B := by
    have h := feynmanSlashCov_mul_add_mul ξ (fun μ ↦ star (ξ μ))
    rw [minkowskiCovInner_conj_eq_ofReal_re] at h; exact eq_sub_of_add_eq' h
  have h2T : (2 : ℂ) • T = A * B - B * A := by
    dsimp [T]; rw [hBA]; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]; ring
  have hA2 : A * A = minkowskiCovSq ξ • 1 := by simpa [sq, A] using feynmanSlashCov_sq ξ
  have hB2 : B * B = star (minkowskiCovSq ξ) • 1 := by
    have h := feynmanSlashCov_sq (fun μ ↦ star (ξ μ)); rw [sq] at h
    exact h.trans (by simp [minkowskiCovSq, minkowskiCovInner])
  have hTA : T * A + A * T = 0 := by
    have h := congrArg ((2 : ℂ)⁻¹ • ·) (comm_anticomm_of_sq_smul (Y := B) hA2)
    rw [← h2T, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul] at h; norm_num at h; exact h
  have hTB : T * B + B * T = 0 := by
    have h := congrArg (-(2 : ℂ)⁻¹ • ·) (comm_anticomm_of_sq_smul (Y := A) hB2)
    rw [show B * A - A * B = -((2 : ℂ) • T) by rw [h2T, neg_sub], neg_mul, mul_neg, ← neg_add,
      smul_neg, neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul] at h
    norm_num at h; exact h
  have hTV : T * V + V * T = 0 := by
    rw [show V = (Complex.I * α * star β) • A + (-(Complex.I * star α) * β) • B from
      (closedChainVector_slash α β ξ).symm, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc]
    have rearr : (Complex.I * α * star β) • (T * A) + (-(Complex.I * star α) * β) • (T * B) +
        ((Complex.I * α * star β) • (A * T) + (-(Complex.I * star α) * β) • (B * T)) =
        (Complex.I * α * star β) • (T * A + A * T) +
          (-(Complex.I * star α) * β) • (T * B + B * T) := by simp only [smul_add]; abel
    rw [rearr, hTA, hTB, smul_zero, smul_zero, add_zero]
  -- Step 2: Compute `T * T` and `V * V` as scalar multiples of `1`
  have hT2 : T * T = (((s ^ 2 - ‖minkowskiCovSq ξ‖ ^ 2 : ℝ) : ℂ)) • 1 := by
    have hnorm : minkowskiCovSq ξ * star (minkowskiCovSq ξ) =
        ((‖minkowskiCovSq ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hABAB : A * B * (A * B) =
        (2 * (s : ℂ)) • (A * B) - ((‖minkowskiCovSq ξ‖ ^ 2 : ℝ) : ℂ) • 1 := by
      calc A * B * (A * B) = A * (B * A) * B := by simp only [mul_assoc]
        _ = A * ((2 * (s : ℂ)) • 1 - A * B) * B := by rw [hBA]
        _ = (2 * (s : ℂ)) • (A * B) - (A * A) * (B * B) := by simp [mul_sub, sub_mul, mul_assoc]
        _ = (2 * (s : ℂ)) • (A * B) - ((‖minkowskiCovSq ξ‖ ^ 2 : ℝ) : ℂ) • 1 := by
              rw [hA2, hB2, smul_mul_smul_comm, one_mul, hnorm]
    dsimp [T]; rw [sub_mul, mul_sub, mul_sub, hABAB]; ext i j
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, Matrix.sub_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
  have hV2 : V * V = (minkowskiSqReal (closedChainVector α β ξ) : ℂ) • 1 := by
    have h := feynmanSlashCov_sq (fun μ ↦ (closedChainVector α β ξ μ : ℂ))
    rwa [sq, minkowskiCovSq_ofReal] at h
  -- Step 3: Write `H - b • 1 = ‖α‖² • T + V` and square
  have hM : closedChainMatrix α β ξ - (closedChainScalar α β ξ : ℂ) • 1 =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • T + V := by
    rw [closedChain_expand_raw]; ext i j
    simp only [T, V, A, B, s, closedChainScalar, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [hM, sq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_smul, hT2, hV2]
  have hcross : ((‖α‖ ^ 2 : ℝ) : ℂ) • (T * V) + ((‖α‖ ^ 2 : ℝ) : ℂ) • (V * T) = 0 := by
    rw [← smul_add, hTV, smul_zero]
  ext i j; have hcij := congrArg (fun M ↦ M i j) hcross
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    Complex.ofReal_pow] at hcij ⊢
  rw [closedChainDiscriminant, sum_bivector_sq_eq]
  push_cast; dsimp [s] at hcij ⊢; linear_combination hcij

/-- Trace of the centered square `tr ((H - b I₄)²) = 4 Δ(α, β, ξ)`. -/
theorem trace_closedChainMatrix_sub_scalar_sq (α β : ℂ) (ξ : Fin 4 → ℂ) :
    ((closedChainMatrix α β ξ - (closedChainScalar α β ξ : ℂ) • 1) ^ 2).trace =
      4 * (closedChainDiscriminant α β ξ : ℂ) := by
  rw [closedChainMatrix_sub_scalar_sq, Matrix.trace_smul, trace_one, smul_eq_mul, mul_comm]

/-- Universal Lagrange / determinant-root identity:
`b(α, β, ξ)² - Δ(α, β, ξ) = ‖α² minkowskiCovSq ξ + β²‖²`. -/
theorem closedChainScalar_sq_sub_discriminant (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainScalar α β ξ ^ 2 - closedChainDiscriminant α β ξ =
      ‖α ^ 2 * minkowskiCovSq ξ + β ^ 2‖ ^ 2 := by
  rw [closedChainScalar, closedChainDiscriminant, sum_bivector_sq_eq]
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [minkowskiSqReal, minkowskiInnerReal, closedChainVector_apply, minkowskiCovInner,
    minkowskiCovSq, Complex.star_def, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.sub_im]; ring

/-- Universal discriminant inequality `Δ(α, β, ξ) ≤ b(α, β, ξ)²`. -/
theorem closedChainDiscriminant_le_scalar_sq (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainDiscriminant α β ξ ≤ closedChainScalar α β ξ ^ 2 := by
  linarith [closedChainScalar_sq_sub_discriminant α β ξ,
    sq_nonneg ‖α ^ 2 * minkowskiCovSq ξ + β ^ 2‖]

private lemma charpoly_of_trace_zero_sq_smul_one {M : Matrix (Fin 4) (Fin 4) ℂ} {c : ℂ}
    (htr : M.trace = 0) (hsq : M ^ 2 = c • 1) : M.charpoly = (X ^ 2 - C c) ^ 2 := by
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then c
      else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then 1 else 0
  have hBtr : B.trace = 0 := by simp [B, Matrix.trace, Fin.sum_univ_four]
  have hBsq : B ^ 2 = c • 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have heq : M.charpoly = B.charpoly := by
    refine Matrix.charpoly_eq_of_trace_pow_eq rfl fun j hj0 hj4 ↦ ?_
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp only [Fintype.card_fin] at hj4; omega
    rcases hj with rfl | rfl | rfl | rfl
    · simp [htr, hBtr]
    · rw [hsq, hBsq]
    · rw [pow_succ M 2, pow_succ B 2, hsq, hBsq, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
        Matrix.trace_smul, Matrix.trace_smul, htr, hBtr, smul_zero]
    · rw [pow_mul M 2 2, pow_mul B 2 2, hsq, hBsq]
  rw [heq, Matrix.charpoly, Matrix.det_fin_four]; simp [B, Matrix.charmatrix]; ring

/-- Exact characteristic polynomial of `Dirac.closedChainMatrix`:
`charpoly H(α, β, ξ) = ((X - b)² - Δ)²`. -/
theorem charpoly_closedChainMatrix (α β : ℂ) (ξ : Fin 4 → ℂ) :
    (closedChainMatrix α β ξ).charpoly =
      ((X - C (closedChainScalar α β ξ : ℂ)) ^ 2 -
        C (closedChainDiscriminant α β ξ : ℂ)) ^ 2 := by
  let b : ℂ := (closedChainScalar α β ξ : ℂ); let c : ℂ := (closedChainDiscriminant α β ξ : ℂ)
  let M : Matrix (Fin 4) (Fin 4) ℂ := closedChainMatrix α β ξ - b • 1
  have htr : M.trace = 0 := by
    change (closedChainMatrix α β ξ - b • (1 : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [Matrix.trace_sub, trace_closedChainMatrix, Matrix.trace_smul, trace_one, smul_eq_mul]
    dsimp [b]; ring
  have hMchar : M.charpoly = (X ^ 2 - C c) ^ 2 :=
    charpoly_of_trace_zero_sq_smul_one htr (closedChainMatrix_sub_scalar_sq α β ξ)
  have hshift : closedChainMatrix α β ξ = M - Matrix.scalar (Fin 4) (-b) := by
    ext i j; simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
  rw [hshift, Matrix.charpoly_sub_scalar, hMchar]; simp [b, c, sub_eq_add_neg]

/-! ### Free massive Dirac Hamiltonian symbol -/

/-- Free massive Dirac Hamiltonian symbol `H_D(m, k) = γ⁰ (∑ j : Fin 3, k_j γ^{j+1} + m I₄)`. -/
def diracHamiltonian (m : ℝ) (k : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  gamma 0 * (∑ j : Fin 3, (k j : ℂ) • gamma j.succ + (m : ℂ) • 1)

theorem diracHamiltonian_def (m : ℝ) (k : Fin 3 → ℝ) :
    diracHamiltonian m k =
      gamma 0 * (∑ j : Fin 3, (k j : ℂ) • gamma j.succ + (m : ℂ) • 1) := by rfl

private lemma spatial_slash_anticomm_gamma_zero (k : Fin 3 → ℝ) :
    (∑ j : Fin 3, (k j : ℂ) • gamma j.succ) * gamma 0 =
      -(gamma 0 * ∑ j : Fin 3, (k j : ℂ) • gamma j.succ) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, gamma_mul_neg_of_ne (Fin.succ_ne_zero j), smul_neg]

/-- The free massive Dirac Hamiltonian symbol `H_D(m, k)` is Hermitian. -/
theorem isHermitian_diracHamiltonian (m : ℝ) (k : Fin 3 → ℝ) :
    (diracHamiltonian m k).IsHermitian := by
  rw [Matrix.IsHermitian, diracHamiltonian, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    isHermitian_gamma_zero.eq, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one]
  have hS : (∑ j : Fin 3, (k j : ℂ) • gamma j.succ).conjTranspose =
      -(∑ j : Fin 3, (k j : ℂ) • gamma j.succ) := by
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_gamma_spatial (Fin.succ_ne_zero j), smul_neg]
  rw [hS, add_mul, neg_mul, spatial_slash_anticomm_gamma_zero, neg_neg, mul_add,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Relativistic dispersion square `H_D(m, k)² = (∑ j, k_j² + m²) I₄`. -/
theorem diracHamiltonian_sq (m : ℝ) (k : Fin 3 → ℝ) :
    diracHamiltonian m k ^ 2 = ((∑ j : Fin 3, k j ^ 2 + m ^ 2 : ℝ) : ℂ) • 1 := by
  let S := ∑ j : Fin 3, (k j : ℂ) • gamma j.succ
  have hS0 : S * gamma 0 = -(gamma 0 * S) := spatial_slash_anticomm_gamma_zero k
  have hS_slash : S = feynmanSlashCov (Fin.cons 0 fun j ↦ (k j : ℂ)) := by
    rw [feynmanSlashCov, Fin.sum_univ_succ]; simp [S]
  have hS2 : S * S = -(((∑ j : Fin 3, k j ^ 2 : ℝ) : ℂ) • 1) := by
    have hsq := feynmanSlashCov_sq (Fin.cons 0 fun j ↦ (k j : ℂ))
    rw [← hS_slash, sq] at hsq; rw [hsq, ← neg_smul]; congr 1
    rw [minkowskiCovSq, minkowskiCovInner, Fin.sum_univ_three]
    change (0 : ℂ) * 0 - (k 0 : ℂ) * k 0 - (k 1 : ℂ) * k 1 - (k 2 : ℂ) * k 2 = _
    push_cast; ring
  have hexp : diracHamiltonian m k ^ 2 = -(S * S) + ((m ^ 2 : ℝ) : ℂ) • 1 := by
    rw [sq, diracHamiltonian]
    change (gamma 0 * (S + (m : ℂ) • 1)) * (gamma 0 * (S + (m : ℂ) • 1)) = _
    have hcomm : (S + (m : ℂ) • 1) * gamma 0 = gamma 0 * (-S + (m : ℂ) • 1) := by
      rw [add_mul, mul_add, hS0, mul_neg, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    calc (gamma 0 * (S + (m : ℂ) • 1)) * (gamma 0 * (S + (m : ℂ) • 1))
        = (gamma 0 * gamma 0) * (-S + (m : ℂ) • 1) * (S + (m : ℂ) • 1) := by
            rw [mul_assoc (gamma 0) (S + _), ← mul_assoc (S + _), hcomm]; simp only [mul_assoc]
      _ = -(S * S) + ((m ^ 2 : ℝ) : ℂ) • 1 := by
            rw [gamma_zero_mul_self, one_mul]
            simp only [add_mul, neg_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              smul_add, smul_smul, smul_neg]
            push_cast; rw [sq]; abel
  rw [hexp, hS2, neg_neg, ← add_smul, Complex.ofReal_add]

/-! ### Non-tautology and sharpness witnesses -/

/-- Upper two-component spinor subspace `{(v₀, v₁, 0, 0)}` (`+1` eigenspace of `γ⁰`). -/
@[expose] def upperSpinorSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | v 2 = 0 ∧ v 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- Lower two-component spinor subspace `{(0, 0, v₂, v₃)}` (`-1` eigenspace of `γ⁰`). -/
@[expose] def lowerSpinorSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- `Dirac.upperSpinorSubspace` has dimension `2`, attaining the positive-inertia bound. -/
theorem finrank_upperSpinorSubspace : Module.finrank ℂ upperSpinorSubspace = 2 := by
  let e : upperSpinorSubspace ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { (spinorPairProj 0 1).comp upperSpinorSubspace.subtype with
      invFun := fun w ↦ ⟨![w 0, w 1, 0, 0], ⟨rfl, rfl⟩⟩
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp [spinorPairProj, v.property.1,
        v.property.2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp [spinorPairProj] }
  simpa using e.finrank_eq

/-- `Dirac.spinorInner` is strictly positive definite on `Dirac.upperSpinorSubspace`. -/
theorem spinorInner_pos_of_mem_upperSpinorSubspace {v : Fin 4 → ℂ}
    (hv : v ∈ upperSpinorSubspace) (hne : v ≠ 0) : 0 < (spinorInner v v).re := by
  rw [spinorInner_self_re, hv.1, hv.2]; norm_num; by_contra hle
  have h0 : v 0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v 0), sq_nonneg ‖v 1‖])
  have h1 : v 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v 1), sq_nonneg ‖v 0‖])
  exact hne (by ext i; fin_cases i <;> simp [h0, h1, hv.1, hv.2])

/-- `Dirac.lowerSpinorSubspace` has dimension `2`, attaining the negative-inertia bound. -/
theorem finrank_lowerSpinorSubspace : Module.finrank ℂ lowerSpinorSubspace = 2 := by
  let e : lowerSpinorSubspace ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { (spinorPairProj 2 3).comp lowerSpinorSubspace.subtype with
      invFun := fun w ↦ ⟨![0, 0, w 0, w 1], ⟨rfl, rfl⟩⟩
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp [spinorPairProj, v.property.1,
        v.property.2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp [spinorPairProj] }
  simpa using e.finrank_eq

/-- `Dirac.spinorInner` is strictly negative definite on `Dirac.lowerSpinorSubspace`. -/
theorem spinorInner_neg_of_mem_lowerSpinorSubspace {v : Fin 4 → ℂ}
    (hv : v ∈ lowerSpinorSubspace) (hne : v ≠ 0) : (spinorInner v v).re < 0 := by
  rw [spinorInner_self_re, hv.1, hv.2]; norm_num; by_contra hge
  have h2 : v 2 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v 2), sq_nonneg ‖v 3‖])
  have h3 : v 3 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v 3), sq_nonneg ‖v 2‖])
  exact hne (by ext i; fin_cases i <;> simp [hv.1, hv.2, h2, h3])

/-- Non-tautology witness: `Dirac.closedChainDiscriminant` attains a strictly positive value. -/
theorem closedChainDiscriminant_pos_witness :
    0 < closedChainDiscriminant 1 1 ![Complex.I, 0, 0, 0] := by
  rw [closedChainDiscriminant, Fin.sum_univ_four]
  simp [Fin.sum_univ_four, minkowskiSqReal, minkowskiInnerReal, closedChainVector,
    closedChainBivector]

/-- Sign-indefiniteness witness: `Dirac.closedChainDiscriminant` attains a strictly negative
value (`Δ = -4 < 0`) while `b² - Δ ≥ 0` holds universally. -/
theorem closedChainDiscriminant_neg_witness :
    closedChainDiscriminant 1 1 ![0, Complex.I, 0, 0] < 0 := by
  rw [closedChainDiscriminant, Fin.sum_univ_four]
  simp [Fin.sum_univ_four, minkowskiSqReal, minkowskiInnerReal, closedChainVector,
    closedChainBivector]

end Dirac

section

open Dirac

namespace PaperLib.Dirac

/-- Membership characterization for `Dirac.upperSpinorSubspace`. -/
theorem mem_upperSpinorSubspace_iff {v : Fin 4 → ℂ} :
    v ∈ upperSpinorSubspace ↔ v 2 = 0 ∧ v 3 = 0 := Iff.rfl

/-- Membership characterization for `Dirac.lowerSpinorSubspace`. -/
theorem mem_lowerSpinorSubspace_iff {v : Fin 4 → ℂ} :
    v ∈ lowerSpinorSubspace ↔ v 0 = 0 ∧ v 1 = 0 := Iff.rfl

end PaperLib.Dirac

end
