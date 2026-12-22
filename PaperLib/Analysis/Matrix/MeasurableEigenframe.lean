/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Borel-Measurable Spectral Diagonalization of Self-Adjoint and Positive Semi-Definite Matrices

Constructive Borel-measurable spectral decomposition and square-root representation for real
symmetric and positive semi-definite matrices `Matrix (Fin n) (Fin n) ℝ`, providing measurable
eigenframes on `EuclideanSpace ℝ (Fin n)`:

- **Borel-measurable kernel projection (`Matrix.kerProj`)**: for arbitrary
  `B : Matrix (Fin n) (Fin n) ℝ`, the resolvent approximations
  `kerProjApprox m B = (1 / (m + 1)) • (B ^ 2 + (1 / (m + 1)) • 1)⁻¹` are entrywise Borel
  measurable (`measurable_kerProjApprox`), and their entrywise `liminf` (`kerProj B`) is Borel
  measurable (`measurable_kerProj`). For Hermitian `B`, `kerProjApprox m B` converges entrywise
  to `kerProj B`, which is the orthogonal projection onto `ker B`
  (`IsHermitian.isHermitian_kerProj`, `IsHermitian.kerProj_mul_self`,
  `IsHermitian.mul_kerProj`, `IsHermitian.kerProj_mul`,
  `IsHermitian.toEuclideanLin_kerProj_of_eigenvector`, `IsHermitian.trace_kerProj`).
- **Borel-measurable eigenvalues and orthonormal eigenvector frame**: symmetrizing
  entries gives continuous, hence Borel-measurable, decreasing eigenvalues
  `measurableEigenvalues A j` (`continuous_measurableEigenvalues`,
  `measurable_measurableEigenvalues`), together with a recursive Gram–Schmidt measurable eigenvector
  frame `measurableEigenvector A j` (`measurable_measurableEigenvector`) and orthogonal matrix
  `measurableEigenvectorMatrix A` (`measurable_measurableEigenvectorMatrix`,
  `eq_measurableEigenvectorMatrix_mul_diagonal_mul_transpose`).
- **Positive semi-definite square root and quadratic form decomposition**: spectral representation
  `PosSemidef.cfc_sqrt_eq` reusing `Matrix.measurable_cfc_sqrt` from
  `PaperLib.Analysis.Matrix.SpectralPseudoinverse`, quadratic form expansion
  `norm_toEuclideanLin_cfc_sqrt_sq`, operator-norm eigenvalue bounds
  `PosSemidef.measurableEigenvalues_le_l2OpNorm`, and a non-constant rank-degenerate `Fin 2`
  witness `rankOneVecMatrixField`.

## Main declarations

- `Matrix.kerProjApprox`, `Matrix.kerProj`, `Matrix.measurable_kerProjApprox`,
  `Matrix.measurable_kerProj`, `Matrix.kerProj_eq_of_isHermitian`,
  `Matrix.IsHermitian.isHermitian_kerProj`, `Matrix.IsHermitian.kerProj_mul_self`,
  `Matrix.IsHermitian.mul_kerProj`, `Matrix.IsHermitian.kerProj_mul`,
  `Matrix.IsHermitian.toEuclideanLin_kerProj_of_eigenvector`, `Matrix.IsHermitian.trace_kerProj`.
- `Matrix.measurableEigenvalues`, `Matrix.continuous_measurableEigenvalues`,
  `Matrix.measurable_measurableEigenvalues`, `Matrix.measurableEigenvector`,
  `Matrix.measurable_measurableEigenvector`, `Matrix.orthonormal_measurableEigenvector`,
  `Matrix.mulVec_measurableEigenvector`, `Matrix.measurableEigenvectorMatrix`,
  `Matrix.measurable_measurableEigenvectorMatrix`,
  `Matrix.eq_measurableEigenvectorMatrix_mul_diagonal_mul_transpose`,
  `Matrix.transpose_mul_measurableEigenvectorMatrix_mul`,
  `Matrix.measurableEigenvectorBasis`, `Matrix.sum_inner_measurableEigenvector_sq`,
  `Matrix.sum_inner_smul_measurableEigenvector`.
- `Matrix.PosSemidef.measurableEigenvalues_nonneg`, `Matrix.PosSemidef.cfc_sqrt_eq`,
  `Matrix.norm_toEuclideanLin_cfc_sqrt_sq`,
  `Matrix.PosSemidef.measurableEigenvalues_le_l2OpNorm`,
  `Matrix.PosSemidef.norm_toEuclideanLin_cfc_sqrt_sq_le`,
  `Matrix.rankOneVecMatrixField`, `Matrix.rankOneVecMatrixField_witness`.

## References

* David Cruz-Uribe, Michael Penrod, Scott Rodney, *Poincaré Inequalities and Neumann Problems
  for the Variable Exponent Setting*, arXiv:2108.09514 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Matrix

open Filter MeasureTheory
open scoped InnerProductSpace MatrixOrder Topology

private lemma isHermitian_iff_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma toEuclideanLin_smul_one {n : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x = μ • x := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma card_filter_fin_eq {n : ℕ} (p : Fin (Fintype.card (Fin n)) → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n ↦ p (Fin.cast (Fintype.card_fin n).symm i)).card =
      (Finset.univ.filter p).card :=
  Finset.card_bij (fun i _ ↦ Fin.cast (Fintype.card_fin n).symm i)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun r hr ↦ ⟨Fin.cast (Fintype.card_fin n) r,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hr).2⟩,
      Fin.ext (by simp)⟩)

/-! ### Borel-Measurable Kernel Projection -/

section KernelProjection

/-- Rational resolvent approximation `(1 / (m + 1)) • (B ^ 2 + (1 / (m + 1)) • 1)⁻¹` to the
orthogonal projection onto the kernel of `B`. -/
def kerProjApprox {n : ℕ} (m : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / (m + 1)) • (B ^ 2 + ((1 : ℝ) / (m + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

/-- Definitional unfolding of `Matrix.kerProjApprox`. -/
lemma kerProjApprox_def {n : ℕ} (m : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    kerProjApprox m B =
      ((1 : ℝ) / (m + 1)) • (B ^ 2 + ((1 : ℝ) / (m + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ :=
  rfl

/-- Entrywise evaluation of `Matrix.kerProjApprox`. -/
@[simp, grind =]
lemma kerProjApprox_apply {n : ℕ} (m : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    kerProjApprox m B i j =
      ((1 : ℝ) / (m + 1)) *
        (B ^ 2 + ((1 : ℝ) / (m + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ i j :=
  rfl

/-- Borel-measurable kernel projection of a real matrix, defined entrywise as the `liminf` of the
rational resolvent approximations `Matrix.kerProjApprox`. For Hermitian `B`, this coincides with the
orthogonal projection onto `ker B`. -/
def kerProj {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Filter.liminf (fun m : ℕ ↦ kerProjApprox m B i j) Filter.atTop

/-- Definitional unfolding of `Matrix.kerProj`. -/
lemma kerProj_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    kerProj B =
      Matrix.of fun i j ↦ Filter.liminf (fun m : ℕ ↦ kerProjApprox m B i j) Filter.atTop :=
  rfl

/-- Entrywise evaluation of `Matrix.kerProj`. -/
@[simp, grind =]
lemma kerProj_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    kerProj B i j = Filter.liminf (fun m : ℕ ↦ kerProjApprox m B i j) Filter.atTop :=
  rfl

/-- Each resolvent approximation `Matrix.kerProjApprox m` is Borel measurable on
`Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_kerProjApprox {n : ℕ} (m : ℕ) :
    Measurable (kerProjApprox m : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have hsq : Measurable (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B ^ 2) :=
    (continuous_id.pow 2 : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B ^ 2)).measurable
  have hadd : Measurable (fun B : Matrix (Fin n) (Fin n) ℝ ↦
      B ^ 2 + ((1 : ℝ) / (m + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.measurable_iff]
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact hsq.eval_matrix.add measurable_const
  exact hadd.inv.const_smul ((1 : ℝ) / (m + 1))

/-- The kernel projection `Matrix.kerProj` is Borel measurable on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_kerProj {n : ℕ} :
    Measurable (kerProj : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact Measurable.liminf fun m ↦ (measurable_kerProjApprox m).eval_matrix

private lemma star_eigenvectorUnitary_eq_transpose {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial _

/-- Spectral diagonalization of a real Hermitian matrix in terms of `Matrix.eigenvectorUnitary` and
matrix transpose. -/
private lemma eq_eigenvectorUnitary_mul_diagonal_mul_transpose {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hB.eigenvalues *
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eigenvectorUnitary_eq_transpose hB] at h
  have hdiag : (RCLike.ofReal ∘ hB.eigenvalues) = hB.eigenvalues := by
    ext k
    simp
  rwa [hdiag] at h

private lemma eigenvectorUnitary_mul_transpose_self {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  rw [← star_eigenvectorUnitary_eq_transpose hB, ← Unitary.coe_star]
  exact Unitary.coe_mul_star_self hB.eigenvectorUnitary

private lemma transpose_eigenvectorUnitary_mul_self {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [← star_eigenvectorUnitary_eq_transpose hB, ← Unitary.coe_star]
  exact Unitary.coe_star_mul_self hB.eigenvectorUnitary

private lemma unitary_conj_diagonal_mul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUU : Uᵀ * U = 1) (d₁ d₂ : Fin n → ℝ) :
    (U * Matrix.diagonal d₁ * Uᵀ) * (U * Matrix.diagonal d₂ * Uᵀ) =
      U * Matrix.diagonal (fun k ↦ d₁ k * d₂ k) * Uᵀ := by
  calc (U * Matrix.diagonal d₁ * Uᵀ) * (U * Matrix.diagonal d₂ * Uᵀ)
      = U * (Matrix.diagonal d₁ * (Uᵀ * U) * Matrix.diagonal d₂) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᵀ := by rw [hUU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun k ↦ d₁ k * d₂ k) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]

/-- Explicit spectral representation of `Matrix.kerProjApprox m B` for a Hermitian matrix `B`. -/
theorem kerProjApprox_eq_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (m : ℕ) :
    kerProjApprox m B =
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun k ↦ ((1 : ℝ) / (m + 1)) / (hB.eigenvalues k ^ 2 + (1 : ℝ) / (m + 1))) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUUT : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hB
  have hUTU : Uᵀ * U = 1 := transpose_eigenvectorUnitary_mul_self hB
  have hB_diag : B = U * Matrix.diagonal hB.eigenvalues * Uᵀ :=
    eq_eigenvectorUnitary_mul_diagonal_mul_transpose hB
  set ε : ℝ := (1 : ℝ) / (m + 1)
  have hε : 0 < ε := Nat.one_div_pos_of_nat
  have hBsq : B ^ 2 + ε • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun k ↦ hB.eigenvalues k ^ 2 + ε) * Uᵀ := by
    have h1 : ε • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ ↦ ε) * Uᵀ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUT]
    have hB2 : B ^ 2 = U * Matrix.diagonal (fun k ↦ hB.eigenvalues k ^ 2) * Uᵀ := by
      calc B ^ 2
          = B * B := sq B
        _ = (U * Matrix.diagonal hB.eigenvalues * Uᵀ) *
              (U * Matrix.diagonal hB.eigenvalues * Uᵀ) := by
              nth_rw 1 [hB_diag]
              nth_rw 2 [hB_diag]
        _ = U * Matrix.diagonal (fun k ↦ hB.eigenvalues k * hB.eigenvalues k) * Uᵀ :=
              unitary_conj_diagonal_mul U hUTU _ _
        _ = U * Matrix.diagonal (fun k ↦ hB.eigenvalues k ^ 2) * Uᵀ := by
              simp_rw [sq]
    rw [hB2, h1, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  have hinv : (B ^ 2 + ε • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      U * Matrix.diagonal (fun k ↦ (hB.eigenvalues k ^ 2 + ε)⁻¹) * Uᵀ := by
    rw [hBsq]
    refine Matrix.inv_eq_right_inv ?_
    rw [unitary_conj_diagonal_mul U hUTU]
    have hdiag : (fun k ↦ (hB.eigenvalues k ^ 2 + ε) * (hB.eigenvalues k ^ 2 + ε)⁻¹) =
        fun _ ↦ (1 : ℝ) := by
      ext k
      exact mul_inv_cancel₀ (by positivity)
    rw [hdiag, Matrix.diagonal_one, Matrix.mul_one, hUUT]
  rw [kerProjApprox_def]
  change ε • (B ^ 2 + ε • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = _
  have hsmul : ε • Matrix.diagonal (fun k ↦ (hB.eigenvalues k ^ 2 + ε)⁻¹) =
      Matrix.diagonal (fun k ↦ ε / (hB.eigenvalues k ^ 2 + ε)) := by
    ext r c
    simp [Matrix.diagonal_apply, div_eq_mul_inv]
  rw [hinv, ← smul_mul_assoc, ← mul_smul_comm, hsmul]

private lemma tendsto_kerProjApprox_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) :
    Filter.Tendsto (fun m : ℕ ↦ kerProjApprox m B) Filter.atTop
      (𝓝 ((hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun k ↦ if hB.eigenvalues k = 0 then (1 : ℝ) else 0) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set p : Fin n → ℝ := fun k ↦ if hB.eigenvalues k = 0 then (1 : ℝ) else 0
  have hlim_diag : ∀ k : Fin n, Filter.Tendsto
      (fun m : ℕ ↦ ((1 : ℝ) / (m + 1)) / (hB.eigenvalues k ^ 2 + (1 : ℝ) / (m + 1)))
      Filter.atTop (𝓝 (p k)) := by
    intro k
    by_cases hk : hB.eigenvalues k = 0
    · simp only [p, ite_eq_left hk, hk, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      have hpos : (0 : ℝ) < (1 : ℝ) / (m + 1) := Nat.one_div_pos_of_nat
      exact (div_self hpos.ne').symm
    · simp only [p, ite_eq_right hk]
      have hε : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hden : Filter.Tendsto (fun m : ℕ ↦ hB.eigenvalues k ^ 2 + (1 : ℝ) / (m + 1))
          Filter.atTop (𝓝 (hB.eigenvalues k ^ 2 + 0)) :=
        tendsto_const_nhds.add hε
      have hne : hB.eigenvalues k ^ 2 + 0 ≠ 0 := by simpa using pow_ne_zero 2 hk
      have hdiv : Filter.Tendsto
          (fun m : ℕ ↦ ((1 : ℝ) / (m + 1)) / (hB.eigenvalues k ^ 2 + (1 : ℝ) / (m + 1)))
          Filter.atTop (𝓝 (0 / (hB.eigenvalues k ^ 2 + 0))) :=
        hε.div hden hne
      rwa [zero_div] at hdiv
  have hpi : Filter.Tendsto (fun (m : ℕ) (i j : Fin n) ↦ kerProjApprox m B i j) Filter.atTop
      (𝓝 (fun i j ↦ (U * Matrix.diagonal p * Uᵀ) i j)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have hentry : ∀ d : Fin n → ℝ,
        (U * Matrix.diagonal d * Uᵀ) i j = ∑ k : Fin n, U i k * d k * U j k :=
      fun d ↦ by simp [Matrix.mul_apply, Matrix.diagonal_apply]
    have hmul : Continuous (fun d : Fin n → ℝ ↦ (U * Matrix.diagonal d * Uᵀ) i j) := by
      simp_rw [hentry]
      fun_prop
    have hcomp := (hmul.tendsto p).comp (tendsto_pi_nhds.2 hlim_diag)
    exact hcomp.congr fun m ↦ by rw [kerProjApprox_eq_of_isHermitian hB m]; rfl
  have hcont : Continuous (Matrix.of : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply i j
  exact hcont.continuousAt.tendsto.comp hpi

/-- Spectral representation of `Matrix.kerProj B` for a Hermitian matrix `B`. -/
theorem kerProj_eq_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) :
    kerProj B =
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun k ↦ if hB.eigenvalues k = 0 then (1 : ℝ) else 0) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  ext i j
  have hij := (continuous_apply_apply i j).continuousAt.tendsto.comp
    (tendsto_kerProjApprox_of_isHermitian hB)
  exact hij.liminf_eq

/-- For Hermitian `B`, `Matrix.kerProjApprox m B` converges entrywise as `m → ∞` to
`Matrix.kerProj B`. -/
theorem tendsto_kerProjApprox {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    Filter.Tendsto (fun m : ℕ ↦ kerProjApprox m B) Filter.atTop (𝓝 (kerProj B)) := by
  rw [kerProj_eq_of_isHermitian hB]
  exact tendsto_kerProjApprox_of_isHermitian hB

/-- For Hermitian `B`, `Matrix.kerProj B` is symmetric. -/
theorem IsHermitian.kerProj_transpose {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) : (kerProj B)ᵀ = kerProj B := by
  rw [kerProj_eq_of_isHermitian hB, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- For Hermitian `B`, `Matrix.kerProj B` is Hermitian. -/
theorem IsHermitian.isHermitian_kerProj {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) : (kerProj B).IsHermitian :=
  isHermitian_iff_transpose_eq.mpr hB.kerProj_transpose

/-- For Hermitian `B`, `Matrix.kerProj B` is idempotent. -/
theorem IsHermitian.kerProj_mul_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) : kerProj B * kerProj B = kerProj B := by
  rw [kerProj_eq_of_isHermitian hB,
    unitary_conj_diagonal_mul _ (transpose_eigenvectorUnitary_mul_self hB)]
  have hdiag : (fun k ↦ (if hB.eigenvalues k = 0 then (1 : ℝ) else 0) *
      (if hB.eigenvalues k = 0 then (1 : ℝ) else 0)) =
      fun k ↦ if hB.eigenvalues k = 0 then (1 : ℝ) else 0 := by
    ext k
    split_ifs <;> simp
  rw [hdiag]

/-- For Hermitian `B`, `B * Matrix.kerProj B = 0`. -/
theorem IsHermitian.mul_kerProj {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) : B * kerProj B = 0 := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hmul : B * kerProj B =
      U * Matrix.diagonal (fun k ↦ hB.eigenvalues k *
        (if hB.eigenvalues k = 0 then (1 : ℝ) else 0)) * Uᵀ := by
    calc B * kerProj B
        = (U * Matrix.diagonal hB.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ if hB.eigenvalues k = 0 then (1 : ℝ) else 0) * Uᵀ) := by
              rw [← eq_eigenvectorUnitary_mul_diagonal_mul_transpose hB,
                ← kerProj_eq_of_isHermitian hB]
      _ = U * Matrix.diagonal (fun k ↦ hB.eigenvalues k *
            (if hB.eigenvalues k = 0 then (1 : ℝ) else 0)) * Uᵀ :=
            unitary_conj_diagonal_mul U (transpose_eigenvectorUnitary_mul_self hB) _ _
  have hzero : (fun k ↦ hB.eigenvalues k * (if hB.eigenvalues k = 0 then (1 : ℝ) else 0)) =
      fun _ ↦ 0 := by
    ext k
    split_ifs with hk <;> simp [hk]
  rw [hmul, hzero, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- For Hermitian `B`, `Matrix.kerProj B * B = 0`. -/
theorem IsHermitian.kerProj_mul {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) : kerProj B * B = 0 := by
  have hBT : Bᵀ = B := isHermitian_iff_transpose_eq.mp hB
  rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, hB.kerProj_transpose, hBT, hB.mul_kerProj]

private lemma IsHermitian.toEuclideanLin_kerProj_eigenvectorBasis {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (k : Fin n) :
    (kerProj B).toEuclideanLin (hB.eigenvectorBasis k) =
      if hB.eigenvalues k = 0 then hB.eigenvectorBasis k else 0 := by
  set p : Fin n → ℝ := fun r ↦ if hB.eigenvalues r = 0 then (1 : ℝ) else 0
  have hstarU : ((hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ) *ᵥ
      ⇑(hB.eigenvectorBasis k) = Pi.single k 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.star_eigenvectorUnitary_mulVec k
  have hsingle : Pi.single k (p k) = p k • Pi.single k (1 : ℝ) := by
    ext r
    simp [Pi.single_apply, mul_comm]
  apply WithLp.ofLp_injective 2
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, kerProj_eq_of_isHermitian hB,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstarU, Matrix.diagonal_mulVec_single, mul_one,
    hsingle, Matrix.mulVec_smul, hB.eigenvectorUnitary_mulVec k]
  by_cases hk : hB.eigenvalues k = 0
  · simp [p, hk]
  · simp [p, hk]

/-- For Hermitian `B`, `(kerProj B).toEuclideanLin` acts as the identity on `ker B` and vanishes on
eigenvectors with nonzero eigenvalue. -/
theorem IsHermitian.toEuclideanLin_kerProj_of_eigenvector {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    {v : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hv : B.toEuclideanLin v = σ • v) :
    (kerProj B).toEuclideanLin v = if σ = 0 then v else 0 := by
  let b := hB.eigenvectorBasis
  have hsym : B.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hcoef : ∀ k : Fin n, hB.eigenvalues k * ⟪b k, v⟫_ℝ = σ * ⟪b k, v⟫_ℝ := by
    intro k
    have hbk : B.toEuclideanLin (b k) = hB.eigenvalues k • b k := by
      apply WithLp.ofLp_injective 2
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] using
        hB.mulVec_eigenvectorBasis k
    calc hB.eigenvalues k * ⟪b k, v⟫_ℝ
        = ⟪hB.eigenvalues k • b k, v⟫_ℝ := by simp [inner_smul_left]
      _ = ⟪B.toEuclideanLin (b k), v⟫_ℝ := by rw [hbk]
      _ = ⟪b k, B.toEuclideanLin v⟫_ℝ := hsym (b k) v
      _ = ⟪b k, σ • v⟫_ℝ := by rw [hv]
      _ = σ * ⟪b k, v⟫_ℝ := by rw [inner_smul_right]
  have hsum_v : ∑ k : Fin n, ⟪b k, v⟫_ℝ • b k = v := b.sum_repr' v
  conv_lhs => rw [← hsum_v, map_sum]
  have hterm : ∀ k : Fin n,
      (kerProj B).toEuclideanLin (⟪b k, v⟫_ℝ • b k) =
        ⟪b k, v⟫_ℝ • (if σ = 0 then b k else 0) := by
    intro k
    rw [map_smul, hB.toEuclideanLin_kerProj_eigenvectorBasis k]
    by_cases hk : hB.eigenvalues k = σ
    · rw [hk]
    · have hzero : ⟪b k, v⟫_ℝ = 0 := by
        have hmul : (hB.eigenvalues k - σ) * ⟪b k, v⟫_ℝ = 0 := by linarith [hcoef k]
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hk)
      simp [hzero]
  simp_rw [hterm]
  split_ifs with hσ
  · exact hsum_v
  · simp

/-- For Hermitian `B`, the trace of `Matrix.kerProj B` equals the multiplicity of `0` as an
eigenvalue of `B`. -/
theorem IsHermitian.trace_kerProj {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) :
    (kerProj B).trace =
      Finset.card (Finset.univ.filter fun i : Fin n ↦
        hB.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = 0) := by
  rw [kerProj_eq_of_isHermitian hB, Matrix.trace_mul_cycle,
    transpose_eigenvectorUnitary_mul_self hB, Matrix.one_mul, Matrix.trace_diagonal]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hsum₁ : (∑ k : Fin n, if hB.eigenvalues k = 0 then (1 : ℝ) else 0) =
      ∑ r : Fin (Fintype.card (Fin n)), if hB.eigenvalues₀ r = 0 then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    rfl
  have hsum₂ : (∑ r : Fin (Fintype.card (Fin n)), if hB.eigenvalues₀ r = 0 then (1 : ℝ) else 0) =
      ∑ i : Fin n, if hB.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = 0 then
        (1 : ℝ) else 0 := by
    refine (Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun i ↦ ?_).symm
    rfl
  rw [hsum₁, hsum₂, Finset.card_filter, Nat.cast_sum]
  simp

end KernelProjection

/-! ### Borel-Measurable Eigenvalues and Orthonormal Eigenvector Frame -/

section MeasurableEigenframe

private def symmPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

private lemma symmPart_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmPart A i j = (1 / 2 : ℝ) * (A i j + A j i) :=
  rfl

private lemma isHermitian_symmPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmPart A).IsHermitian := by
  rw [isHermitian_iff_transpose_eq]
  ext i j
  simp [symmPart_apply, add_comm]

private lemma symmPart_eq_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    symmPart A = A := by
  have hAT : ∀ i j : Fin n, A j i = A i j := fun i j ↦
    congrFun (congrFun (isHermitian_iff_transpose_eq.mp hA) i) j
  ext i j
  simp only [symmPart_apply, hAT]
  ring

private lemma continuous_symmPart {n : ℕ} :
    Continuous (symmPart : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  apply continuous_matrix
  intro i j
  simp only [symmPart_apply]
  fun_prop

private lemma measurable_symmPart {n : ℕ} :
    Measurable (symmPart : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  continuous_symmPart.measurable

/-- Borel-measurable decreasing eigenvalue selector on `Matrix (Fin n) (Fin n) ℝ`, defined as the
decreasing eigenvalues of the symmetric part `((1 / 2 : ℝ) • (A + Aᵀ))`. -/
@[no_expose]
def measurableEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  (isHermitian_symmPart A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)

private lemma measurableEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    measurableEigenvalues A j =
      (isHermitian_symmPart A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) :=
  rfl

/-- `Matrix.measurableEigenvalues A` is antitone (decreasing) in `j : Fin n`. -/
theorem measurableEigenvalues_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Antitone (measurableEigenvalues A) := by
  intro i j hij
  exact (isHermitian_symmPart A).eigenvalues₀_antitone hij

private lemma eigenvalues₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst hAB
  rfl

/-- For Hermitian `A`, `Matrix.measurableEigenvalues A` agrees with `hA.eigenvalues₀`. -/
theorem measurableEigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (j : Fin n) :
    measurableEigenvalues A j = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) :=
  eigenvalues₀_congr (symmPart_eq_self hA) (isHermitian_symmPart A) hA
    (Fin.cast (Fintype.card_fin n).symm j)

/-- Each ordered eigenvalue `A ↦ measurableEigenvalues A j` is continuous on
`Matrix (Fin n) (Fin n) ℝ`. -/
@[continuity, fun_prop]
theorem continuous_measurableEigenvalues {n : ℕ} (j : Fin n) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ measurableEigenvalues A j) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [Metric.continuousAt_iff']
  intro ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set δ : ℝ := (ε / 2) / n
    have hδ : 0 < δ := div_pos (half_pos hε) hn_pos
    have h_ev : ∀ᶠ B in 𝓝 A, ∀ r c : Fin n, |B r c - A r c| < δ := by
      rw [eventually_all]
      intro r
      rw [eventually_all]
      intro c
      exact Metric.tendsto_nhds.1 ((continuous_apply_apply r c).continuousAt (x := A)) δ hδ
    filter_upwards [h_ev] with B hB
    rw [Real.dist_eq]
    have hentry : ∀ r c : Fin n, ‖symmPart B r c - symmPart A r c‖ ≤ δ := by
      intro r c
      have hrc : |B r c - A r c| < δ := hB r c
      have hcr : |B c r - A c r| < δ := hB c r
      rw [Real.norm_eq_abs, symmPart_apply, symmPart_apply]
      have habs : |(1 / 2 : ℝ) * (B r c + B c r) - (1 / 2 : ℝ) * (A r c + A c r)| ≤
          (1 / 2 : ℝ) * (|B r c - A r c| + |B c r - A c r|) := by
        have hid : (1 / 2 : ℝ) * (B r c + B c r) - (1 / 2 : ℝ) * (A r c + A c r) =
            (1 / 2 : ℝ) * ((B r c - A r c) + (B c r - A c r)) := by ring
        rw [hid, abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      linarith
    have hweyl := (isHermitian_symmPart B).abs_eigenvalues₀_sub_le_of_entry_le
      (isHermitian_symmPart A) hentry (Fin.cast (Fintype.card_fin n).symm j)
    have hmul : (n : ℝ) * δ = ε / 2 := mul_div_cancel₀ _ hn_pos.ne'
    simp only [Fintype.card_fin, hmul] at hweyl
    change |measurableEigenvalues B j - measurableEigenvalues A j| ≤ ε / 2 at hweyl
    linarith

/-- Each ordered eigenvalue `A ↦ measurableEigenvalues A j` is Borel measurable on
`Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_measurableEigenvalues {n : ℕ} (j : Fin n) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ measurableEigenvalues A j) :=
  (continuous_measurableEigenvalues j).measurable

private def selectFromList {n : ℕ} :
    List (Fin n) → (Fin n → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)
  | [], _ => 0
  | k :: ks, cand =>
    if cand k ≠ 0 then ‖cand k‖⁻¹ • cand k else selectFromList ks cand

private lemma selectFromList_eq_find? {n : ℕ} (l : List (Fin n))
    (cand : Fin n → EuclideanSpace ℝ (Fin n)) :
    selectFromList l cand =
      match l.find? (fun k ↦ decide (cand k ≠ 0)) with
      | some k => ‖cand k‖⁻¹ • cand k
      | none => 0 := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    simp only [selectFromList, List.find?_cons]
    split_ifs with h <;> simp [h, ih]

private def selectFromSubspace {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let cand : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    let w := P.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ k)
    w - ∑ i : Fin m, ⟪w, v i⟫_ℝ • v i
  match (List.finRange n).find? (fun k ↦ decide (cand k ≠ 0)) with
  | some k => ‖cand k‖⁻¹ • cand k
  | none => 0

private def measurableEigenvectorSeq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | m =>
    if hm : m < n then
      let j : Fin n := ⟨m, hm⟩
      let P : Matrix (Fin n) (Fin n) ℝ :=
        kerProj (symmPart A - measurableEigenvalues A j • 1)
      selectFromSubspace P (fun i : Fin m ↦ measurableEigenvectorSeq A i.val)
    else 0
termination_by m => m
decreasing_by exact i.isLt

/-- Borel-measurable orthonormal eigenvector selector `A ↦ measurableEigenvector A j` on
`Matrix (Fin n) (Fin n) ℝ`. Defined inductively over `j : Fin n` by projecting the standard basis
onto `ker (symmPart A - measurableEigenvalues A j • 1)` orthogonal to previously selected
eigenvectors and normalizing the first nonzero vector. -/
@[no_expose]
def measurableEigenvector {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  measurableEigenvectorSeq A j.val

private lemma measurable_selectFromList {n : ℕ} {α : Type*} [MeasurableSpace α]
    (l : List (Fin n)) {cand : Fin n → α → EuclideanSpace ℝ (Fin n)}
    (hcand : ∀ k, Measurable (cand k)) :
    Measurable (fun a ↦ selectFromList l (fun k ↦ cand k a)) := by
  induction l with
  | nil => exact measurable_const
  | cons k ks ih =>
    simp only [selectFromList]
    have hset : MeasurableSet {a : α | cand k a ≠ 0} :=
      (isClosed_singleton.measurableSet.preimage (hcand k)).compl
    have hnorm : Measurable (fun a : α ↦ ‖cand k a‖⁻¹ • cand k a) :=
      ((continuous_norm.measurable.comp (hcand k)).inv).smul (hcand k)
    exact Measurable.ite hset hnorm ih

private lemma measurable_selectFromSubspace {n m : ℕ} {α : Type*} [MeasurableSpace α]
    {P : α → Matrix (Fin n) (Fin n) ℝ} (hP : Measurable P)
    {v : Fin m → α → EuclideanSpace ℝ (Fin n)} (hv : ∀ i, Measurable (v i)) :
    Measurable (fun a ↦ selectFromSubspace (P a) (fun i ↦ v i a)) := by
  let w : Fin n → α → EuclideanSpace ℝ (Fin n) := fun k a ↦
    (P a).toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ k)
  have hw : ∀ k, Measurable (w k) := by
    intro k
    have heq : w k = fun a ↦ WithLp.toLp 2 (fun r ↦ P a r k) := by
      ext a r
      simp [w, Matrix.toEuclideanLin]
    rw [heq]
    refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp ?_
    rw [measurable_pi_iff]
    intro r
    exact hP.eval_matrix
  let cand : Fin n → α → EuclideanSpace ℝ (Fin n) := fun k a ↦
    w k a - ∑ i : Fin m, ⟪w k a, v i a⟫_ℝ • v i a
  have hcand : ∀ k, Measurable (cand k) := by
    intro k
    refine (hw k).sub (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hinner : Measurable (fun a ↦ ⟪w k a, v i a⟫_ℝ) := by
      have heq : (fun a ↦ ⟪w k a, v i a⟫_ℝ) = fun a ↦ ∑ r : Fin n, w k a r * v i a r := by
        ext a
        simp [PiLp.inner_apply, mul_comm]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).measurable.comp (hw k)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).measurable.comp (hv i))
    exact hinner.smul (hv i)
  have heq : (fun a ↦ selectFromSubspace (P a) (fun i ↦ v i a)) =
      fun a ↦ selectFromList (List.finRange n) (fun k ↦ cand k a) := by
    funext a
    exact (selectFromList_eq_find? (List.finRange n) (fun k ↦ cand k a)).symm
  rw [heq]
  exact measurable_selectFromList (List.finRange n) hcand

/-- Each eigenvector selector `A ↦ measurableEigenvector A j` is Borel measurable on
`Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_measurableEigenvector {n : ℕ} (j : Fin n) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ measurableEigenvector A j) := by
  have hseq : ∀ m : ℕ, Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      measurableEigenvectorSeq A m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < n
      · have heq : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ measurableEigenvectorSeq A m) =
            fun A ↦ selectFromSubspace
              (kerProj (symmPart A - measurableEigenvalues A ⟨m, hm⟩ • 1))
              (fun i : Fin m ↦ measurableEigenvectorSeq A i.val) := by
          ext A
          conv_lhs => rw [measurableEigenvectorSeq]
          rw [dite_eq_left hm]
        rw [heq]
        have hsub : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦
            symmPart A - measurableEigenvalues A ⟨m, hm⟩ • 1) := by
          rw [Matrix.measurable_iff]
          intro r c
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          exact measurable_symmPart.eval_matrix.sub
            ((measurable_measurableEigenvalues ⟨m, hm⟩).mul measurable_const)
        exact measurable_selectFromSubspace (measurable_kerProj.comp hsub) fun i ↦ ih i.val i.isLt
      · have heq : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ measurableEigenvectorSeq A m) = 0 := by
          ext A
          conv_lhs => rw [measurableEigenvectorSeq]
          rw [dite_eq_right hm]
          rfl
        rw [heq]
        exact measurable_const
  exact hseq j.val

private lemma selectFromSubspace_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n)
    (v : Fin j.val → EuclideanSpace ℝ (Fin n)) (hv_orth : Orthonormal ℝ v)
    (hv_eig : ∀ i : Fin j.val,
      A.toEuclideanLin (v i) =
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm
          ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) • v i) :
    let μ := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
    let u := selectFromSubspace (kerProj (A - μ • 1)) v
    ‖u‖ = 1 ∧ (∀ i : Fin j.val, ⟪v i, u⟫_ℝ = 0) ∧ A.toEuclideanLin u = μ • u := by
  intro μ u
  set B : Matrix (Fin n) (Fin n) ℝ := A - μ • 1
  have hB : B.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    have hAT : Aᵀ = A := isHermitian_iff_transpose_eq.mp hA
    ext r c
    simp only [B, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hAT]
  set P : Matrix (Fin n) (Fin n) ℝ := kerProj B
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ P.toEuclideanLin (e k)
  let cand : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    w k - ∑ i : Fin j.val, ⟪w k, v i⟫_ℝ • v i
  have hP_sym : P.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian_kerProj
  have hex : ∃ k : Fin n, cand k ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsum_zero : ∑ k : Fin n, ‖cand k‖ ^ 2 = 0 := by
      simp [hnone]
    have hnorm_cand : ∀ k : Fin n,
        ‖cand k‖ ^ 2 = ‖w k‖ ^ 2 - ∑ i : Fin j.val, ⟪w k, v i⟫_ℝ ^ 2 := by
      intro k
      set s : EuclideanSpace ℝ (Fin n) := ∑ i : Fin j.val, ⟪w k, v i⟫_ℝ • v i
      have hws : ⟪w k, s⟫_ℝ = ∑ i : Fin j.val, ⟪w k, v i⟫_ℝ ^ 2 := by
        simp only [s, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hss : ‖s‖ ^ 2 = ∑ i : Fin j.val, ⟪w k, v i⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq s]
        simp only [s, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, hv_orth.norm_eq_one i]
          simp [sq]
        · intro r _ hri
          rw [hv_orth.2 hri]
          simp
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [show cand k = w k - s from rfl, norm_sub_sq_real, hws, hss]
      ring
    have hsum_w : ∑ k : Fin n, ‖w k‖ ^ 2 =
        ((Finset.univ.filter fun r : Fin n ↦
          hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm r) = μ).card : ℝ) := by
      have hwk : ∀ k : Fin n, ‖w k‖ ^ 2 = P k k := by
        intro k
        have hPT : Pᴴ = P := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.kerProj_transpose
        calc ‖w k‖ ^ 2
            = ⟪P.toEuclideanLin (e k), (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
                (P.toEuclideanLin (e k))⟫_ℝ := by
                  simp [w, Matrix.toEuclideanLin]
          _ = ⟪e k, (Pᴴ * 1 * P).toEuclideanLin (e k)⟫_ℝ :=
                Matrix.inner_toEuclideanLin_toEuclideanLin P 1 (e k)
          _ = ⟪e k, P.toEuclideanLin (e k)⟫_ℝ := by
                rw [hPT, Matrix.mul_one, hB.kerProj_mul_self]
          _ = P k k := by
                simp [e, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp_rw [hwk]
      change (kerProj B).trace = _
      rw [hB.trace_kerProj]
      congr 1
      have hsymB := isSymmetric_toEuclideanLin_iff.mpr hB
      have hsymA := isSymmetric_toEuclideanLin_iff.mpr hA
      have heig_eq : Module.End.eigenspace B.toEuclideanLin 0 =
          Module.End.eigenspace A.toEuclideanLin μ := by
        ext x
        simp only [Module.End.mem_eigenspace_iff, B, map_sub, toEuclideanLin_smul_one,
          LinearMap.sub_apply, zero_smul, sub_eq_zero]
      have hcardB : (Finset.univ.filter fun r : Fin (Fintype.card (Fin n)) ↦
            hB.eigenvalues₀ r = 0).card =
          Module.finrank ℝ (Module.End.eigenspace B.toEuclideanLin 0) :=
        hsymB.card_filter_eigenvalues_eq finrank_euclideanSpace 0
      have hcardA : (Finset.univ.filter fun r : Fin (Fintype.card (Fin n)) ↦
            hA.eigenvalues₀ r = μ).card =
          Module.finrank ℝ (Module.End.eigenspace A.toEuclideanLin μ) :=
        hsymA.card_filter_eigenvalues_eq finrank_euclideanSpace μ
      rw [card_filter_fin_eq (fun r ↦ hB.eigenvalues₀ r = 0),
        card_filter_fin_eq (fun r ↦ hA.eigenvalues₀ r = μ), hcardB, hcardA, heig_eq]
    let idx : Fin j.val → Fin (Fintype.card (Fin n)) := fun i ↦
      Fin.cast (Fintype.card_fin n).symm ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
    have hsum_proj : ∑ k : Fin n, ∑ i : Fin j.val, ⟪w k, v i⟫_ℝ ^ 2 =
        ((Finset.univ.filter fun i : Fin j.val ↦ hA.eigenvalues₀ (idx i) = μ).card : ℝ) := by
      rw [Finset.sum_comm]
      have hinner_sum : ∀ i : Fin j.val, ∑ k : Fin n, ⟪w k, v i⟫_ℝ ^ 2 =
          if hA.eigenvalues₀ (idx i) = μ then (1 : ℝ) else 0 := by
        intro i
        have hwk_eq : ∀ k : Fin n, ⟪w k, v i⟫_ℝ = ⟪e k, P.toEuclideanLin (v i)⟫_ℝ := fun k ↦
          hP_sym (e k) (v i)
        simp_rw [hwk_eq]
        have hparseval : ∑ k : Fin n, ⟪e k, P.toEuclideanLin (v i)⟫_ℝ ^ 2 =
            ‖P.toEuclideanLin (v i)‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, sq_abs] using
            (e.sum_sq_norm_inner_right (P.toEuclideanLin (v i)))
        rw [hparseval]
        have hBvi : B.toEuclideanLin (v i) = (hA.eigenvalues₀ (idx i) - μ) • v i := by
          simp only [B, map_sub, toEuclideanLin_smul_one, LinearMap.sub_apply, hv_eig i, idx,
            sub_smul]
        rw [hB.toEuclideanLin_kerProj_of_eigenvector hBvi]
        by_cases heq : hA.eigenvalues₀ (idx i) = μ
        · rw [ite_eq_left (sub_eq_zero.mpr heq), ite_eq_left heq, hv_orth.norm_eq_one i, one_pow]
        · rw [ite_eq_right (sub_ne_zero.mpr heq), ite_eq_right heq]
          simp
      simp_rw [hinner_sum, Finset.card_filter, Nat.cast_sum]
      simp
    simp_rw [hnorm_cand] at hsum_zero
    rw [Finset.sum_sub_distrib, hsum_w, hsum_proj] at hsum_zero
    set S := Finset.univ.filter fun r : Fin n ↦
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm r) = μ
    set T := Finset.univ.filter fun i : Fin j.val ↦ hA.eigenvalues₀ (idx i) = μ
    let f : Fin j.val → Fin n := fun i ↦ ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hi
      have hval : (f i₁).val = (f i₂).val := congrArg Fin.val hi
      exact Fin.ext hval
    have hsub : T.image f ⊆ S.erase j := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      intro hfj
      have hval := congrArg Fin.val hfj
      exact absurd hval (Nat.ne_of_lt i.isLt)
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
    have hcard_le : T.card + 1 ≤ S.card := by
      calc T.card + 1
          = (T.image f).card + 1 := by rw [Finset.card_image_of_injective T hf_inj]
        _ ≤ (S.erase j).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub) 1
        _ = S.card := Finset.card_erase_add_one hjS
    have hreal_le : (T.card : ℝ) + 1 ≤ S.card := by exact_mod_cast hcard_le
    linarith
  have hu_def : u = match (List.finRange n).find? (fun k ↦ decide (cand k ≠ 0)) with
      | some k => ‖cand k‖⁻¹ • cand k
      | none => 0 := rfl
  rcases hfind : (List.finRange n).find? (fun k ↦ decide (cand k ≠ 0)) with _ | k₀
  · exfalso
    obtain ⟨k, hk⟩ := hex
    have hfalse := List.find?_eq_none.mp hfind k (List.mem_finRange k)
    exact hk (by simpa using hfalse)
  · have hk₀ : cand k₀ ≠ 0 := by
      have htrue := List.find?_some hfind
      simpa using htrue
    have hu_eq : u = ‖cand k₀‖⁻¹ • cand k₀ := by rw [hu_def, hfind]
    refine ⟨?_, ?_, ?_⟩
    · rw [hu_eq]
      exact norm_smul_inv_norm hk₀
    · intro i
      have hinner_cand : ⟪v i, cand k₀⟫_ℝ = 0 := by
        simp only [cand, inner_sub_right, inner_sum, inner_smul_right]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, hv_orth.norm_eq_one i, one_pow, mul_one,
            real_inner_comm (v i), sub_self]
        · intro r _ hri
          rw [hv_orth.2 hri.symm, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hu_eq, inner_smul_right, hinner_cand, mul_zero]
    · have hAw : A.toEuclideanLin (w k₀) = μ • w k₀ := by
        have hBwk : B.toEuclideanLin (w k₀) = 0 := by
          have hmul : (B * P).toEuclideanLin (e k₀) = 0 := by
            rw [show P = kerProj B from rfl, hB.mul_kerProj, map_zero, LinearMap.zero_apply]
          rwa [toEuclideanLin_mul_apply] at hmul
        simp only [B, map_sub, toEuclideanLin_smul_one, LinearMap.sub_apply, sub_eq_zero] at hBwk
        exact hBwk
      have hAvi : ∀ i : Fin j.val,
          ⟪w k₀, v i⟫_ℝ • A.toEuclideanLin (v i) = ⟪w k₀, v i⟫_ℝ • (μ • v i) := by
        intro i
        rw [hv_eig i]
        by_cases hi : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm
            ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) = μ
        · rw [hi]
        · have hBvi : B.toEuclideanLin (v i) =
              (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm
                ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) - μ) • v i := by
            simp only [B, map_sub, toEuclideanLin_smul_one, LinearMap.sub_apply, hv_eig i, sub_smul]
          have hPvi : P.toEuclideanLin (v i) = 0 := by
            rw [hB.toEuclideanLin_kerProj_of_eigenvector hBvi, ite_eq_right (sub_ne_zero.mpr hi)]
          have hinner0 : ⟪w k₀, v i⟫_ℝ = 0 := by
            rw [show ⟪w k₀, v i⟫_ℝ = ⟪e k₀, P.toEuclideanLin (v i)⟫_ℝ from hP_sym (e k₀) (v i),
              hPvi, inner_zero_right]
          simp [hinner0]
      have hAcand : A.toEuclideanLin (cand k₀) = μ • cand k₀ := by
        simp only [cand, map_sub, map_sum, map_smul, hAw]
        simp_rw [hAvi, smul_comm _ μ, ← Finset.smul_sum, smul_sub]
      rw [hu_eq, map_smul, hAcand, smul_comm]

private lemma measurableEigenvectorSeq_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (m : ℕ) (hm : m ≤ n) :
    (∀ i : Fin m, ‖measurableEigenvectorSeq A i.val‖ = 1) ∧
    (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      ⟪measurableEigenvectorSeq A i₁.val, measurableEigenvectorSeq A i₂.val⟫_ℝ = 0) ∧
    (∀ i : Fin m, A.toEuclideanLin (measurableEigenvectorSeq A i.val) =
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm
        ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) • measurableEigenvectorSeq A i.val) := by
  induction m with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    obtain ⟨ih_norm, ih_orth, ih_eig⟩ := ih hm'
    let j : Fin n := ⟨m, hm⟩
    let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ measurableEigenvectorSeq A i.val
    have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i₁ i₂ ↦ by
      split_ifs with h
      · subst h
        rw [real_inner_self_eq_norm_sq, ih_norm i₁, one_pow]
      · exact ih_orth i₁ i₂ h
    have hv_eig : ∀ i : Fin j.val,
        A.toEuclideanLin (v i) =
          hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm
            ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) • v i :=
      fun i ↦ ih_eig i
    have hstep := selectFromSubspace_step hA j v hv_orth hv_eig
    have hsymm : symmPart A - measurableEigenvalues A j • 1 =
        A - hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) • 1 := by
      rw [symmPart_eq_self hA, measurableEigenvalues_eq hA j]
    have hm_lt : m < n := hm
    have hseq_m : measurableEigenvectorSeq A m =
        selectFromSubspace
          (kerProj (A - hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) • 1)) v := by
      conv_lhs => rw [measurableEigenvectorSeq]
      rw [dite_eq_left hm_lt]
      dsimp only
      rw [hsymm]
    obtain ⟨hm_norm, hm_orth, hm_eig⟩ := hstep
    rw [← hseq_m] at hm_norm hm_orth hm_eig
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_, fun i ↦ ?_⟩
    · induction i using Fin.lastCases with
      | last => exact hm_norm
      | cast r => exact ih_norm r
    · induction i₁ using Fin.lastCases with
      | last =>
        induction i₂ using Fin.lastCases with
        | last => exact absurd rfl hne
        | cast r₂ =>
          rw [real_inner_comm]
          exact hm_orth r₂
      | cast r₁ =>
        induction i₂ using Fin.lastCases with
        | last => exact hm_orth r₁
        | cast r₂ => exact ih_orth r₁ r₂ (fun h ↦ hne (congrArg Fin.castSucc h))
    · induction i using Fin.lastCases with
      | last => exact hm_eig
      | cast r => exact ih_eig r

/-- For Hermitian `A`, `Matrix.measurableEigenvector A` forms an orthonormal family in
`EuclideanSpace ℝ (Fin n)`. -/
theorem orthonormal_measurableEigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Orthonormal ℝ (measurableEigenvector A) := by
  obtain ⟨hnorm, horth, _⟩ := measurableEigenvectorSeq_spec hA n le_rfl
  rw [orthonormal_iff_ite]
  intro i j
  split_ifs with h
  · subst h
    rw [real_inner_self_eq_norm_sq, measurableEigenvector, hnorm i, one_pow]
  · exact horth i j h

/-- For Hermitian `A`, `(measurableEigenvector A j)` is an eigenvector of `A.toEuclideanLin` with
eigenvalue `measurableEigenvalues A j`. -/
theorem toEuclideanLin_measurableEigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n) :
    A.toEuclideanLin (measurableEigenvector A j) =
      measurableEigenvalues A j • measurableEigenvector A j := by
  obtain ⟨_, _, heig⟩ := measurableEigenvectorSeq_spec hA n le_rfl
  rw [measurableEigenvalues_eq hA j, measurableEigenvector]
  exact heig j

/-- For Hermitian `A`, `(measurableEigenvector A j)` satisfies
`A *ᵥ (measurableEigenvector A j) = measurableEigenvalues A j • (measurableEigenvector A j)`. -/
theorem mulVec_measurableEigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n) :
    A *ᵥ ⇑(measurableEigenvector A j) =
      measurableEigenvalues A j • ⇑(measurableEigenvector A j) := by
  have h := congrArg WithLp.ofLp (toEuclideanLin_measurableEigenvector hA j)
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] using h

/-- Borel-measurable orthogonal eigenvector matrix `U = measurableEigenvectorMatrix A` whose `j`-th
column is `measurableEigenvector A j`. -/
def measurableEigenvectorMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ measurableEigenvector A j i

/-- Definitional unfolding of `Matrix.measurableEigenvectorMatrix`. -/
lemma measurableEigenvectorMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    measurableEigenvectorMatrix A = Matrix.of fun i j ↦ measurableEigenvector A j i :=
  rfl

/-- Entrywise evaluation of `Matrix.measurableEigenvectorMatrix`. -/
@[simp, grind =]
lemma measurableEigenvectorMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    measurableEigenvectorMatrix A i j = measurableEigenvector A j i :=
  rfl

/-- `Matrix.measurableEigenvectorMatrix` is Borel measurable on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_measurableEigenvectorMatrix {n : ℕ} :
    Measurable (measurableEigenvectorMatrix :
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
    (measurable_measurableEigenvector j)

/-- For Hermitian `A`, `(measurableEigenvectorMatrix A)ᵀ * measurableEigenvectorMatrix A = 1`. -/
theorem measurableEigenvectorMatrix_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (measurableEigenvectorMatrix A)ᵀ * measurableEigenvectorMatrix A = 1 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_measurableEigenvector hA)
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, measurableEigenvectorMatrix_apply,
    Matrix.one_apply]
  have hinner : ∑ k : Fin n, measurableEigenvector A i k * measurableEigenvector A j k =
      ⟪measurableEigenvector A i, measurableEigenvector A j⟫_ℝ := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner, horth i j]

/-- For Hermitian `A`, `measurableEigenvectorMatrix A * (measurableEigenvectorMatrix A)ᵀ = 1`. -/
theorem measurableEigenvectorMatrix_mul_transpose_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    measurableEigenvectorMatrix A * (measurableEigenvectorMatrix A)ᵀ = 1 :=
  mul_eq_one_comm.mpr (measurableEigenvectorMatrix_transpose_mul_self hA)

private lemma mul_measurableEigenvectorMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    A * measurableEigenvectorMatrix A =
      measurableEigenvectorMatrix A * Matrix.diagonal (measurableEigenvalues A) := by
  ext i j
  have hcol : (A *ᵥ ⇑(measurableEigenvector A j)) i =
      (measurableEigenvalues A j • ⇑(measurableEigenvector A j)) i :=
    congrFun (mulVec_measurableEigenvector hA j) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hcol

/-- **Measurable spectral diagonalization**: every Hermitian real matrix `A` decomposes as
`A = U * Matrix.diagonal (measurableEigenvalues A) * Uᵀ` with
`U = measurableEigenvectorMatrix A`. -/
theorem eq_measurableEigenvectorMatrix_mul_diagonal_mul_transpose {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = measurableEigenvectorMatrix A * Matrix.diagonal (measurableEigenvalues A) *
      (measurableEigenvectorMatrix A)ᵀ := by
  rw [← mul_measurableEigenvectorMatrix hA, Matrix.mul_assoc,
    measurableEigenvectorMatrix_mul_transpose_self hA, Matrix.mul_one]

/-- Conjugating a Hermitian matrix `A` by `U = measurableEigenvectorMatrix A` yields the diagonal
matrix `Matrix.diagonal (measurableEigenvalues A)`. -/
theorem transpose_mul_measurableEigenvectorMatrix_mul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (measurableEigenvectorMatrix A)ᵀ * A * measurableEigenvectorMatrix A =
      Matrix.diagonal (measurableEigenvalues A) := by
  rw [Matrix.mul_assoc, mul_measurableEigenvectorMatrix hA, ← Matrix.mul_assoc,
    measurableEigenvectorMatrix_transpose_mul_self hA, Matrix.one_mul]

/-- The `OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))` formed by
`Matrix.measurableEigenvector A` for a Hermitian matrix `A`. -/
@[no_expose]
def measurableEigenvectorBasis {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_measurableEigenvector hA)
    (le_of_eq
      ((orthonormal_measurableEigenvector hA).linearIndependent.span_eq_top_of_card_eq_finrank
        (by simp)).symm)

/-- Evaluation of `Matrix.measurableEigenvectorBasis hA` at index `j`. -/
@[simp]
lemma measurableEigenvectorBasis_apply {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n) :
    measurableEigenvectorBasis hA j = measurableEigenvector A j :=
  congrFun (OrthonormalBasis.coe_mk _ _) j

/-- Parseval identity in the measurable eigenframe `Matrix.measurableEigenvector A` for
Hermitian `A`. -/
theorem sum_inner_measurableEigenvector_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ⟪ξ, measurableEigenvector A j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hξ : ξ = 0 := by ext i; exact Fin.elim0 i
    simp [hξ]
  · have : NeZero n := ⟨hn.ne'⟩
    have h := (measurableEigenvectorBasis hA).sum_sq_norm_inner_right ξ
    simpa only [measurableEigenvectorBasis_apply, Real.norm_eq_abs, sq_abs,
      real_inner_comm ξ] using h

/-- Orthonormal eigenframe expansion of any `ξ : EuclideanSpace ℝ (Fin n)` for Hermitian `A`. -/
theorem sum_inner_smul_measurableEigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ⟪measurableEigenvector A j, ξ⟫_ℝ • measurableEigenvector A j = ξ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    simpa only [measurableEigenvectorBasis_apply] using (measurableEigenvectorBasis hA).sum_repr' ξ

end MeasurableEigenframe

/-! ### Positive Semi-Definite Measurable Square Root and Quadratic Form Decomposition -/

section PosSemidefSqrt

/-- Every ordered eigenvalue `measurableEigenvalues Q j` of a positive semi-definite matrix `Q` is
nonnegative. -/
theorem PosSemidef.measurableEigenvalues_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (j : Fin n) : 0 ≤ measurableEigenvalues Q j := by
  rw [measurableEigenvalues_eq hQ.isHermitian j]
  exact hQ.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm j)

private lemma posSemidef_sqrt_candidate {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) :
    let S : Matrix (Fin n) (Fin n) ℝ := measurableEigenvectorMatrix Q *
      Matrix.diagonal (Real.sqrt ∘ measurableEigenvalues Q) *
      (measurableEigenvectorMatrix Q)ᵀ
    S * S = Q ∧ S.PosSemidef := by
  set U : Matrix (Fin n) (Fin n) ℝ := measurableEigenvectorMatrix Q
  set d : Fin n → ℝ := Real.sqrt ∘ measurableEigenvalues Q
  set S : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
  refine ⟨?_, ?_⟩
  · rw [unitary_conj_diagonal_mul U (measurableEigenvectorMatrix_transpose_mul_self hQ.isHermitian)]
    have hdiag : (fun j ↦ d j * d j) = measurableEigenvalues Q := by
      ext j
      exact Real.mul_self_sqrt (hQ.measurableEigenvalues_nonneg j)
    rw [hdiag, ← eq_measurableEigenvectorMatrix_mul_diagonal_mul_transpose hQ.isHermitian]
  · have hd_psd : (Matrix.diagonal d).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun j ↦ Real.sqrt_nonneg (measurableEigenvalues Q j)
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hd_psd.mul_mul_conjTranspose_same U

/-- Explicit spectral representation of `CFC.sqrt Q` for positive semi-definite `Q` in terms of
`measurableEigenvectorMatrix Q` and `measurableEigenvalues Q`. -/
theorem PosSemidef.cfc_sqrt_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    CFC.sqrt Q = measurableEigenvectorMatrix Q *
      Matrix.diagonal (Real.sqrt ∘ measurableEigenvalues Q) *
      (measurableEigenvectorMatrix Q)ᵀ :=
  CFC.sqrt_unique (posSemidef_sqrt_candidate hQ).1 (posSemidef_sqrt_candidate hQ).2.nonneg

/-- **Quadratic form spectral decomposition**: for positive semi-definite `Q` and
`ξ : EuclideanSpace ℝ (Fin n)`,
`‖(CFC.sqrt Q).toEuclideanLin ξ‖ ^ 2 =`
`∑ j : Fin n, ⟪ξ, measurableEigenvector Q j⟫_ℝ ^ 2 * measurableEigenvalues Q j`. -/
theorem norm_toEuclideanLin_cfc_sqrt_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖(CFC.sqrt Q).toEuclideanLin ξ‖ ^ 2 =
      ∑ j : Fin n, ⟪ξ, measurableEigenvector Q j⟫_ℝ ^ 2 * measurableEigenvalues Q j := by
  have hsqrt_herm : (CFC.sqrt Q).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hsqrt_conj : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := hsqrt_herm.eq
  have hnorm_sq : ‖(CFC.sqrt Q).toEuclideanLin ξ‖ ^ 2 = ⟪ξ, Q.toEuclideanLin ξ⟫_ℝ := by
    calc ‖(CFC.sqrt Q).toEuclideanLin ξ‖ ^ 2
        = ⟪(CFC.sqrt Q).toEuclideanLin ξ, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
            ((CFC.sqrt Q).toEuclideanLin ξ)⟫_ℝ := by
              simp [Matrix.toEuclideanLin]
      _ = ⟪ξ, ((CFC.sqrt Q)ᴴ * 1 * CFC.sqrt Q).toEuclideanLin ξ⟫_ℝ :=
            Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt Q) 1 ξ
      _ = ⟪ξ, Q.toEuclideanLin ξ⟫_ℝ := by
            rw [hsqrt_conj, Matrix.mul_one, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  rw [hnorm_sq]
  conv_lhs => rw [eq_measurableEigenvectorMatrix_mul_diagonal_mul_transpose hQ.isHermitian]
  set U := measurableEigenvectorMatrix Q
  have hUT_conj : (Uᵀ)ᴴ = U := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hquad : ⟪ξ, (U * Matrix.diagonal (measurableEigenvalues Q) * Uᵀ).toEuclideanLin ξ⟫_ℝ =
      ⟪Uᵀ.toEuclideanLin ξ,
        (Matrix.diagonal (measurableEigenvalues Q)).toEuclideanLin (Uᵀ.toEuclideanLin ξ)⟫_ℝ := by
    simpa only [hUT_conj] using (Matrix.inner_toEuclideanLin_toEuclideanLin
      Uᵀ (Matrix.diagonal (measurableEigenvalues Q)) ξ).symm
  rw [hquad, real_inner_comm]
  have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self
    (𝕜 := ℝ) (measurableEigenvalues Q) (Uᵀ.toEuclideanLin ξ)
  simp only [RCLike.re_to_real, RCLike.ofReal_real_eq_id] at hdiag
  have hdiag' : ⟪(Matrix.diagonal (measurableEigenvalues Q)).toEuclideanLin (Uᵀ.toEuclideanLin ξ),
      Uᵀ.toEuclideanLin ξ⟫_ℝ =
      ∑ j : Fin n, ‖(Uᵀ.toEuclideanLin ξ) j‖ ^ 2 * measurableEigenvalues Q j :=
    hdiag
  rw [hdiag']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : ‖(Uᵀ.toEuclideanLin ξ) j‖ ^ 2 = ⟪ξ, measurableEigenvector Q j⟫_ℝ ^ 2 := by
    have hval : (Uᵀ.toEuclideanLin ξ) j = ⟪ξ, measurableEigenvector Q j⟫_ℝ := by
      simp [U, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    rw [hval, Real.norm_eq_abs, sq_abs]
  rw [hcoord]

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator

/-- Every ordered eigenvalue of `A : Matrix (Fin n) (Fin n) ℝ` is bounded in absolute value by the
Euclidean operator norm `‖A‖`. -/
theorem abs_measurableEigenvalues_le_l2OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    |measurableEigenvalues A j| ≤ ‖A‖ := by
  have hsym_norm : ‖symmPart A‖ ≤ ‖A‖ := by
    have hT : ‖Aᵀ‖ = ‖A‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose A
    calc ‖symmPart A‖
        = ‖(1 / 2 : ℝ) • (A + Aᵀ)‖ := rfl
      _ ≤ ‖(1 / 2 : ℝ)‖ * ‖A + Aᵀ‖ := norm_smul_le _ _
      _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖Aᵀ‖) := by
          rw [Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left (norm_add_le A Aᵀ) (by norm_num)
      _ = ‖A‖ := by rw [hT]; ring
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let k : Fin n := e.symm (Fin.cast (Fintype.card_fin n).symm j)
  have heig : |measurableEigenvalues A j| ≤ ‖(isHermitian_symmPart A).eigenvalues‖ := by
    have heq : (isHermitian_symmPart A).eigenvalues k = measurableEigenvalues A j := by
      rw [Matrix.IsHermitian.eigenvalues, measurableEigenvalues_def]
      change (isHermitian_symmPart A).eigenvalues₀ (e k) =
        (isHermitian_symmPart A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
      rw [e.apply_symm_apply]
    simpa only [heq, Real.norm_eq_abs] using
      norm_le_pi_norm (isHermitian_symmPart A).eigenvalues k
  exact heig.trans ((isHermitian_symmPart A).l2_opNorm_eq_norm_eigenvalues ▸ hsym_norm)

/-- Every ordered eigenvalue of a positive semi-definite matrix `Q : Matrix (Fin n) (Fin n) ℝ` is
bounded above by the Euclidean operator norm `‖Q‖`. -/
theorem PosSemidef.measurableEigenvalues_le_l2OpNorm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (j : Fin n) : measurableEigenvalues Q j ≤ ‖Q‖ := by
  rw [← abs_of_nonneg (hQ.measurableEigenvalues_nonneg j)]
  exact abs_measurableEigenvalues_le_l2OpNorm Q j

/-- Operator-norm quadratic form bound `‖(CFC.sqrt Q).toEuclideanLin ξ‖ ^ 2 ≤ ‖Q‖ * ‖ξ‖ ^ 2`
for positive semi-definite `Q`. -/
theorem PosSemidef.norm_toEuclideanLin_cfc_sqrt_sq_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖(CFC.sqrt Q).toEuclideanLin ξ‖ ^ 2 ≤ ‖Q‖ * ‖ξ‖ ^ 2 := by
  rw [norm_toEuclideanLin_cfc_sqrt_sq hQ ξ]
  calc ∑ j : Fin n, ⟪ξ, measurableEigenvector Q j⟫_ℝ ^ 2 * measurableEigenvalues Q j
      ≤ ∑ j : Fin n, ⟪ξ, measurableEigenvector Q j⟫_ℝ ^ 2 * ‖Q‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hQ.measurableEigenvalues_le_l2OpNorm j) (sq_nonneg _)
    _ = (∑ j : Fin n, ⟪ξ, measurableEigenvector Q j⟫_ℝ ^ 2) * ‖Q‖ := by
          rw [← Finset.sum_mul]
    _ = ‖Q‖ * ‖ξ‖ ^ 2 := by
          rw [sum_inner_measurableEigenvector_sq hQ.isHermitian, mul_comm]

end L2OperatorBounds

end PosSemidefSqrt

/-! ### Non-Constant Rank-Degenerate `Fin 2` Witness -/

section Witness

/-- Concrete rank-one positive semi-definite matrix field
`x ↦ (x i * x j)_{i, j}` on `EuclideanSpace ℝ (Fin 2)`. Its rank drops from
`1` away from the origin to `0` at the origin, while remaining everywhere positive semi-definite
and Borel measurable. -/
def rankOneVecMatrixField (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ x i * x j

/-- Entrywise evaluation of `Matrix.rankOneVecMatrixField`. -/
@[simp, grind =]
lemma rankOneVecMatrixField_apply (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    rankOneVecMatrixField x i j = x i * x j :=
  rfl

/-- `Matrix.rankOneVecMatrixField x` is positive semi-definite for every `x`. -/
theorem posSemidef_rankOneVecMatrixField (x : EuclideanSpace ℝ (Fin 2)) :
    (rankOneVecMatrixField x).PosSemidef := by
  let v : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  have heq : rankOneVecMatrixField x = v * vᴴ := by
    ext i j
    simp [v, Matrix.mul_apply]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose v

/-- `Matrix.rankOneVecMatrixField x` has determinant `0` everywhere (rank-degenerate). -/
theorem det_rankOneVecMatrixField (x : EuclideanSpace ℝ (Fin 2)) :
    (rankOneVecMatrixField x).det = 0 := by
  simp [Matrix.det_fin_two]
  ring

/-- `Matrix.rankOneVecMatrixField` is Borel measurable. -/
@[fun_prop]
theorem measurable_rankOneVecMatrixField : Measurable rankOneVecMatrixField := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [rankOneVecMatrixField_apply]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).measurable)

/-- Joint witness verification for `Matrix.rankOneVecMatrixField`: positive semi-definiteness,
non-constancy and rank degeneracy, Borel measurability of the matrix field, square root,
eigenvalues, and eigenvectors, together with spectral diagonalization and quadratic form
decomposition. -/
theorem rankOneVecMatrixField_witness :
    (∀ x, (rankOneVecMatrixField x).PosSemidef) ∧
    (∀ x, (rankOneVecMatrixField x).det = 0) ∧
    rankOneVecMatrixField 0 = 0 ∧
    rankOneVecMatrixField (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≠ 0 ∧
    Measurable rankOneVecMatrixField ∧
    Measurable (fun x ↦ CFC.sqrt (rankOneVecMatrixField x)) ∧
    (∀ j : Fin 2, Measurable (fun x ↦ measurableEigenvalues (rankOneVecMatrixField x) j)) ∧
    (∀ j : Fin 2, Measurable (fun x ↦ measurableEigenvector (rankOneVecMatrixField x) j)) ∧
    (∀ x, rankOneVecMatrixField x =
      measurableEigenvectorMatrix (rankOneVecMatrixField x) *
        Matrix.diagonal (measurableEigenvalues (rankOneVecMatrixField x)) *
        (measurableEigenvectorMatrix (rankOneVecMatrixField x))ᵀ) ∧
    (∀ x ξ : EuclideanSpace ℝ (Fin 2),
      ‖(CFC.sqrt (rankOneVecMatrixField x)).toEuclideanLin ξ‖ ^ 2 =
        ∑ j : Fin 2,
          ⟪ξ, measurableEigenvector (rankOneVecMatrixField x) j⟫_ℝ ^ 2 *
            measurableEigenvalues (rankOneVecMatrixField x) j) := by
  refine ⟨posSemidef_rankOneVecMatrixField, det_rankOneVecMatrixField, ?_, ?_,
    measurable_rankOneVecMatrixField, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · exact Matrix.measurable_cfc_sqrt.comp measurable_rankOneVecMatrixField
  · intro j
    exact (measurable_measurableEigenvalues j).comp measurable_rankOneVecMatrixField
  · intro j
    exact (measurable_measurableEigenvector j).comp measurable_rankOneVecMatrixField
  · intro x
    exact eq_measurableEigenvectorMatrix_mul_diagonal_mul_transpose
      (posSemidef_rankOneVecMatrixField x).isHermitian
  · intro x ξ
    exact norm_toEuclideanLin_cfc_sqrt_sq (posSemidef_rankOneVecMatrixField x) ξ

end Witness

end Matrix
