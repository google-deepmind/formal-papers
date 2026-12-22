/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import PaperLib.Probability.RandomMatrix.OrderedVandermondeIntegral
import PaperLib.Probability.RandomMatrix.SymmetricMatrixWeyl
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Joint Eigenvalue Measure on Real Symmetric and Wishart Matrices

This module formalizes the joint eigenvalue pushforward measure on the space
`selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` of real symmetric `m × m` matrices equipped
with Lebesgue measure `TauCeti.symmetricLebesgue m` on upper-triangular entries, together with
Weyl-chamber symmetrization for orthogonally invariant functions on the positive-definite cone and
the induced joint eigenvalue law of the standard nonsingular Wishart distribution
`TauCeti.Probability.nonsingularWishartMeasure n 1`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Decreasing eigenvalue map and Weyl chambers**: `orderedSymmetricEigenvalues m`,
  `diagonalSelfAdjoint`, `orderedSymmetricChamber m`, `orderedPosDefChamber m`, and the orthogonal
  Haar-Jacobian constant `symmetricEigenvalueNormConst m = π ^ (m ^ 2 / 2) / Γ_m(m / 2)`.
* **Joint eigenvalue pushforward theorem** (`map_orderedSymmetricEigenvalues_symmetricLebesgue`,
  Muirhead 1982, Theorem 3.2.17, p. 104; Anderson 2003, Theorem 13.3.1, p. 538): pushing
  `TauCeti.symmetricLebesgue m` forward by `orderedSymmetricEigenvalues m` yields Lebesgue measure
  on `orderedSymmetricChamber m` weighted by
  `symmetricEigenvalueNormConst m * ∏_{i < j} (x_i - x_j)`, proved unconditionally by combining
  Weyl pushforward proportionality (`PaperLib.Probability.RandomMatrix.SymmetricMatrixWeyl`),
  the ordered-chamber Laguerre–Pfaffian integral and Gauss–Legendre duplication identity
  (`PaperLib.Probability.RandomMatrix.OrderedVandermondeIntegral`), and unit total mass of the
  standard Wishart law `W_m(m + 1, I_m)`.
* **Base cases and Vandermonde sharpness**: direct proofs of the `m = 0` and `m = 1` pushforward
  identities (`map_orderedSymmetricEigenvalues_symmetricLebesgue_zero` and
  `map_orderedSymmetricEigenvalues_symmetricLebesgue_one`) and an explicit evaluation in dimension
  `m = 2`, degree `n = 3` (`wishartNormIntegral_without_vandermonde_eq_one_half` and
  `wishartNormIntegral_without_vandermonde_ne_one`) showing that omitting the Vandermonde factor
  `|x 0 - x 1|` changes the total mass from `1` to `1 / 2 ≠ 1`.
* **Positive-definite Weyl symmetrization and Wishart eigenvalue corollaries**: restriction to the
  positive-definite cone (`map_orderedSymmetricEigenvalues_symmetricLebesgue_posDef`), `ℝ≥0∞` and
  Bochner Weyl integration formulas (`lintegral_posDef_of_orthogonallyInvariant` and
  `integral_posDef_of_orthogonallyInvariant`), and the ordered and symmetrized joint eigenvalue
  laws of `TauCeti.Probability.nonsingularWishartMeasure n 1`
  (`map_orderedSymmetricEigenvalues_nonsingularWishartMeasure_one`,
  `lintegral_nonsingularWishartMeasure_one_eigenvalues`,
  `integral_nonsingularWishartMeasure_one_eigenvalues`, and
  `lintegral_wishartEigenvalueDensity_eq_one`).

## Main declarations

* **Canonical carriers and spectral API**:
  `ProbabilityTheory.orderedSymmetricEigenvalues`,
  `ProbabilityTheory.diagonalSelfAdjoint`,
  `ProbabilityTheory.orderedSymmetricChamber`,
  `ProbabilityTheory.orderedPosDefChamber`,
  `ProbabilityTheory.symmetricEigenvalueNormConst`,
  `ProbabilityTheory.orderedSymmetricEigenvalues_antitone`,
  `ProbabilityTheory.continuous_orderedSymmetricEigenvalues`,
  `ProbabilityTheory.measurable_orderedSymmetricEigenvalues`,
  `ProbabilityTheory.orderedSymmetricEigenvalues_conj_orthogonal`,
  `ProbabilityTheory.exists_mem_orthogonalGroup_conj_diagonalSelfAdjoint`,
  `ProbabilityTheory.prod_orderedSymmetricEigenvalues_eq_det`,
  `ProbabilityTheory.sum_orderedSymmetricEigenvalues_eq_trace`,
  `ProbabilityTheory.posDef_iff_orderedSymmetricEigenvalues_pos`.
* **Joint eigenvalue pushforward, base cases, and sharpness theorems**:
  `ProbabilityTheory.map_orderedSymmetricEigenvalues_symmetricLebesgue`,
  `ProbabilityTheory.map_orderedSymmetricEigenvalues_symmetricLebesgue_zero`,
  `ProbabilityTheory.map_orderedSymmetricEigenvalues_symmetricLebesgue_one`,
  `ProbabilityTheory.wishartNormIntegral_without_vandermonde_eq_one_half`,
  `ProbabilityTheory.wishartNormIntegral_without_vandermonde_ne_one`.
* **Positive-definite Weyl symmetrization and Wishart eigenvalue corollaries**:
  `ProbabilityTheory.map_orderedSymmetricEigenvalues_symmetricLebesgue_posDef`,
  `ProbabilityTheory.lintegral_posDef_of_orthogonallyInvariant`,
  `ProbabilityTheory.integral_posDef_of_orthogonallyInvariant`,
  `ProbabilityTheory.map_orderedSymmetricEigenvalues_nonsingularWishartMeasure_one`,
  `ProbabilityTheory.lintegral_nonsingularWishartMeasure_one_eigenvalues`,
  `ProbabilityTheory.integral_nonsingularWishartMeasure_one_eigenvalues`,
  `ProbabilityTheory.lintegral_wishartEigenvalueDensity_eq_one`.

## Formalization notes

None.

## References

* Armine Bagyan, Donald Richards, *Hoffmann-J{\o}rgensen Inequalities for Random Walks on the
  Cone of Positive Definite Matrices*, arXiv:2206.10138 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Section 1: Decreasing Eigenvalue Map, Weyl Chambers, and Normalizing Constant -/

section BasicAPI

/-- The eigenvalues of a real symmetric `m × m` matrix arranged in nonincreasing order
`λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{m - 1}`. -/
noncomputable def orderedSymmetricEigenvalues (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : Fin m → ℝ :=
  fun i ↦ (selfAdjoint.isHermitian_coe A).eigenvalues₀ (i.cast (Fintype.card_fin m).symm)

theorem orderedSymmetricEigenvalues_def (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    orderedSymmetricEigenvalues m A =
      fun i ↦ (selfAdjoint.isHermitian_coe A).eigenvalues₀ (i.cast (Fintype.card_fin m).symm) := by
  rfl

@[simp]
theorem orderedSymmetricEigenvalues_apply (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) (i : Fin m) :
    orderedSymmetricEigenvalues m A i =
      (selfAdjoint.isHermitian_coe A).eigenvalues₀ (i.cast (Fintype.card_fin m).symm) := by
  rfl

/-- The ordered eigenvalue vector of a real symmetric matrix is antitone (`i ≤ j → λ_j ≤ λ_i`). -/
theorem orderedSymmetricEigenvalues_antitone (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    Antitone (orderedSymmetricEigenvalues m A) := fun _ _ hij ↦
  (selfAdjoint.isHermitian_coe A).eigenvalues₀_antitone ((Fin.cast_le_cast _).mpr hij)

/-- Continuity of the nonincreasing eigenvalue map on real symmetric matrices. -/
theorem continuous_orderedSymmetricEigenvalues (m : ℕ) :
    Continuous (orderedSymmetricEigenvalues m) := by
  let toHerm : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) →
      {M : Matrix (Fin m) (Fin m) ℝ // M.IsHermitian} :=
    fun A ↦ ⟨(A : Matrix (Fin m) (Fin m) ℝ), selfAdjoint.isHermitian_coe A⟩
  have hcont : Continuous (fun A ↦ (toHerm A).property.eigenvalues₀) :=
    Matrix.continuous_eigenvalues₀.comp (continuous_subtypeVal.subtype_mk _)
  exact continuous_pi fun i ↦ (continuous_apply (i.cast (Fintype.card_fin m).symm)).comp hcont

/-- Measurability of the nonincreasing eigenvalue map on real symmetric matrices. -/
theorem measurable_orderedSymmetricEigenvalues (m : ℕ) :
    Measurable (orderedSymmetricEigenvalues m) :=
  (continuous_orderedSymmetricEigenvalues m).measurable

/-- The real symmetric `m × m` diagonal matrix with diagonal entries `x : Fin m → ℝ`, bundled in
`selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`. -/
def diagonalSelfAdjoint {m : ℕ} (x : Fin m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  ⟨Matrix.diagonal x, by
    change Matrix.diagonal x ∈ selfAdjoint (Matrix (Fin m) (Fin m) ℝ)
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      star_trivial]⟩

theorem diagonalSelfAdjoint_def {m : ℕ} (x : Fin m → ℝ) :
    (diagonalSelfAdjoint x : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal x := by
  rfl

@[simp]
theorem coe_diagonalSelfAdjoint {m : ℕ} (x : Fin m → ℝ) :
    (diagonalSelfAdjoint x : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal x := by
  rfl

/-- Continuity of the diagonal embedding into real symmetric matrices. -/
theorem continuous_diagonalSelfAdjoint (m : ℕ) :
    Continuous (diagonalSelfAdjoint (m := m)) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.diagonal] using continuous_apply i
  · simpa [Matrix.diagonal, hij] using continuous_const

/-- Measurability of the diagonal embedding into real symmetric matrices. -/
theorem measurable_diagonalSelfAdjoint (m : ℕ) :
    Measurable (diagonalSelfAdjoint (m := m)) :=
  (continuous_diagonalSelfAdjoint m).measurable

/-- A real diagonal symmetric matrix is positive definite if and only if all diagonal entries are
strictly positive. -/
theorem posDef_diagonalSelfAdjoint_iff {m : ℕ} {x : Fin m → ℝ} :
    (diagonalSelfAdjoint x : Matrix (Fin m) (Fin m) ℝ).PosDef ↔ ∀ i : Fin m, 0 < x i := by
  rw [coe_diagonalSelfAdjoint, Matrix.posDef_diagonal_iff]

private noncomputable def eigIndexEquiv (m : ℕ) : Fin m ≃ Fin m :=
  (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))

private lemma eigenvalues_eigIndexEquiv (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) (i : Fin m) :
    (selfAdjoint.isHermitian_coe A).eigenvalues (eigIndexEquiv m i) =
      orderedSymmetricEigenvalues m A i :=
  (selfAdjoint.isHermitian_coe A).eigenvalues_apply_equivOfCardEq
    (i.cast (Fintype.card_fin m).symm)

private lemma permMatrix_mem_orthogonalGroup (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  change σ.toPEquiv.toMatrix * (σ.toPEquiv.toMatrix)ᵀ = 1
  rw [← PEquiv.toMatrix_symm, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_symm,
    ← Equiv.toPEquiv_trans, Equiv.self_trans_symm]
  ext i j
  simp [PEquiv.toMatrix, Matrix.one_apply]

private lemma symmetricCongruenceLinearMap_permMatrix_diagonal (m : ℕ) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) :
    Matrix.symmetricCongruenceLinearMap (σ.permMatrix ℝ) (diagonalSelfAdjoint x) =
      diagonalSelfAdjoint (x ∘ σ) := by
  apply Subtype.ext
  rw [Matrix.coe_symmetricCongruenceLinearMap_permMatrix_apply, coe_diagonalSelfAdjoint,
    coe_diagonalSelfAdjoint]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.submatrix, Matrix.diagonal]
  · simp [Matrix.submatrix, Matrix.diagonal, hij]

/-- Orthogonal congruence `A ↦ Q A Qᵀ` preserves the ordered eigenvalue vector. -/
theorem orderedSymmetricEigenvalues_conj_orthogonal (m : ℕ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    orderedSymmetricEigenvalues m (Matrix.symmetricCongruenceLinearMap Q A) =
      orderedSymmetricEigenvalues m A := by
  have hQ_mul : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  let B := Matrix.symmetricCongruenceLinearMap Q A
  have hchar : (B : Matrix (Fin m) (Fin m) ℝ).charpoly =
      (A : Matrix (Fin m) (Fin m) ℝ).charpoly := by
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply,
      Matrix.charpoly_mul_comm (Q * (A : Matrix (Fin m) (Fin m) ℝ)) Qᵀ, ← Matrix.mul_assoc,
      hQ_mul, Matrix.one_mul]
  have hlist : List.ofFn (selfAdjoint.isHermitian_coe B).eigenvalues₀ =
      List.ofFn (selfAdjoint.isHermitian_coe A).eigenvalues₀ := by
    rw [← (selfAdjoint.isHermitian_coe B).sort_roots_charpoly_eq_eigenvalues₀,
      ← (selfAdjoint.isHermitian_coe A).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have heig0 := List.ofFn_injective hlist
  funext i
  exact congr_fun heig0 (i.cast (Fintype.card_fin m).symm)

/-- Every real symmetric `m × m` matrix is orthogonally conjugate to the diagonal matrix of its
ordered eigenvalues. -/
theorem exists_mem_orthogonalGroup_conj_diagonalSelfAdjoint (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      Matrix.symmetricCongruenceLinearMap Q
        (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A)) = A := by
  let hA := selfAdjoint.isHermitian_coe A
  let U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ := hA.eigenvectorUnitary.property
  let σ : Equiv.Perm (Fin m) := (eigIndexEquiv m).symm
  let P : Matrix (Fin m) (Fin m) ℝ := σ.permMatrix ℝ
  have hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ := permMatrix_mem_orthogonalGroup m σ
  refine ⟨U * P, Submonoid.mul_mem _ hU hP, Subtype.ext ?_⟩
  rw [Matrix.coe_symmetricCongruenceLinearMap_apply, Matrix.transpose_mul]
  have hassoc : U * P * (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A) :
      Matrix (Fin m) (Fin m) ℝ) * (Pᵀ * Uᵀ) =
      U * (P * (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A) :
        Matrix (Fin m) (Fin m) ℝ) * Pᵀ) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  have hPdiag : P * (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A) :
      Matrix (Fin m) (Fin m) ℝ) * Pᵀ = Matrix.diagonal hA.eigenvalues := by
    have hconj := congr_arg Subtype.val
      (symmetricCongruenceLinearMap_permMatrix_diagonal m σ (orderedSymmetricEigenvalues m A))
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply, coe_diagonalSelfAdjoint,
      coe_diagonalSelfAdjoint] at hconj
    rw [coe_diagonalSelfAdjoint]
    change σ.permMatrix ℝ * Matrix.diagonal (orderedSymmetricEigenvalues m A) *
        (σ.permMatrix ℝ)ᵀ = Matrix.diagonal hA.eigenvalues
    rw [hconj]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    have heq := eigenvalues_eigIndexEquiv m A (σ i)
    simp only [σ, Equiv.apply_symm_apply] at heq
    exact heq.symm
  rw [hPdiag]
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    hA.spectral_theorem.symm

/-- The product of the ordered eigenvalues of a real symmetric matrix equals its determinant. -/
theorem prod_orderedSymmetricEigenvalues_eq_det (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    ∏ i : Fin m, orderedSymmetricEigenvalues m A i = (A : Matrix (Fin m) (Fin m) ℝ).det := by
  calc ∏ i : Fin m, orderedSymmetricEigenvalues m A i
      = ∏ i : Fin m, (selfAdjoint.isHermitian_coe A).eigenvalues (eigIndexEquiv m i) :=
          Finset.prod_congr rfl fun i _ ↦ (eigenvalues_eigIndexEquiv m A i).symm
    _ = ∏ j : Fin m, (selfAdjoint.isHermitian_coe A).eigenvalues j :=
          Equiv.prod_comp (eigIndexEquiv m) _
    _ = (A : Matrix (Fin m) (Fin m) ℝ).det :=
          (selfAdjoint.isHermitian_coe A).det_eq_prod_eigenvalues.symm

/-- The sum of the ordered eigenvalues of a real symmetric matrix equals its trace. -/
theorem sum_orderedSymmetricEigenvalues_eq_trace (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    ∑ i : Fin m, orderedSymmetricEigenvalues m A i = (A : Matrix (Fin m) (Fin m) ℝ).trace := by
  calc ∑ i : Fin m, orderedSymmetricEigenvalues m A i
      = ∑ i : Fin m, (selfAdjoint.isHermitian_coe A).eigenvalues (eigIndexEquiv m i) :=
          Finset.sum_congr rfl fun i _ ↦ (eigenvalues_eigIndexEquiv m A i).symm
    _ = ∑ j : Fin m, (selfAdjoint.isHermitian_coe A).eigenvalues j :=
          Equiv.sum_comp (eigIndexEquiv m) _
    _ = (A : Matrix (Fin m) (Fin m) ℝ).trace :=
          (selfAdjoint.isHermitian_coe A).trace_eq_sum_eigenvalues.symm

/-- A real symmetric matrix is positive definite if and only if all of its ordered eigenvalues are
strictly positive. -/
theorem posDef_iff_orderedSymmetricEigenvalues_pos (m : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    (A : Matrix (Fin m) (Fin m) ℝ).PosDef ↔ ∀ i : Fin m, 0 < orderedSymmetricEigenvalues m A i := by
  rw [(selfAdjoint.isHermitian_coe A).posDef_iff_eigenvalues_pos]
  refine ⟨fun h i ↦ eigenvalues_eigIndexEquiv m A i ▸ h (eigIndexEquiv m i), fun h j ↦ ?_⟩
  have hj := h ((eigIndexEquiv m).symm j)
  rw [← eigenvalues_eigIndexEquiv m A, Equiv.apply_symm_apply] at hj
  exact hj

/-- The open decreasing Weyl chamber `{x : Fin m → ℝ | StrictAnti x}` of strictly decreasing
eigenvalue vectors `x 0 > x 1 > ⋯ > x (m - 1)`. -/
def orderedSymmetricChamber (m : ℕ) : Set (Fin m → ℝ) :=
  {x | StrictAnti x}

theorem orderedSymmetricChamber_def (m : ℕ) :
    orderedSymmetricChamber m = {x : Fin m → ℝ | StrictAnti x} := by
  rfl

@[simp]
theorem mem_orderedSymmetricChamber {m : ℕ} {x : Fin m → ℝ} :
    x ∈ orderedSymmetricChamber m ↔ StrictAnti x := by
  rfl

/-- Openness of the strictly decreasing Weyl chamber `orderedSymmetricChamber m`. -/
theorem isOpen_orderedSymmetricChamber (m : ℕ) :
    IsOpen (orderedSymmetricChamber m) := by
  have heq : orderedSymmetricChamber m =
      ⋂ p : {q : Fin m × Fin m // q.1 < q.2}, {x : Fin m → ℝ | x p.val.2 < x p.val.1} := by
    ext x
    simp only [mem_orderedSymmetricChamber, StrictAnti, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.val.2)
      (continuous_apply p.val.1)

/-- Measurability of the strictly decreasing Weyl chamber `orderedSymmetricChamber m`. -/
theorem measurableSet_orderedSymmetricChamber (m : ℕ) :
    MeasurableSet (orderedSymmetricChamber m) :=
  (isOpen_orderedSymmetricChamber m).measurableSet

/-- The open positive-definite Weyl chamber `{x : Fin m → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}` of
strictly decreasing positive eigenvalue vectors `x 0 > x 1 > ⋯ > x (m - 1) > 0`. -/
def orderedPosDefChamber (m : ℕ) : Set (Fin m → ℝ) :=
  {x | StrictAnti x ∧ ∀ i : Fin m, 0 < x i}

theorem orderedPosDefChamber_def (m : ℕ) :
    orderedPosDefChamber m = {x : Fin m → ℝ | StrictAnti x ∧ ∀ i : Fin m, 0 < x i} := by
  rfl

@[simp]
theorem mem_orderedPosDefChamber {m : ℕ} {x : Fin m → ℝ} :
    x ∈ orderedPosDefChamber m ↔ StrictAnti x ∧ ∀ i : Fin m, 0 < x i := by
  rfl

/-- Decomposition of `orderedPosDefChamber m` as the intersection of `orderedSymmetricChamber m`
with the open positive orthant. -/
theorem orderedPosDefChamber_eq_inter (m : ℕ) :
    orderedPosDefChamber m =
      orderedSymmetricChamber m ∩ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) := by
  ext x
  simp [orderedPosDefChamber_def, orderedSymmetricChamber_def]

/-- Openness of the strictly decreasing positive Weyl chamber `orderedPosDefChamber m`. -/
theorem isOpen_orderedPosDefChamber (m : ℕ) :
    IsOpen (orderedPosDefChamber m) := by
  rw [orderedPosDefChamber_eq_inter]
  exact (isOpen_orderedSymmetricChamber m).inter
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)

/-- Measurability of the strictly decreasing positive Weyl chamber `orderedPosDefChamber m`. -/
theorem measurableSet_orderedPosDefChamber (m : ℕ) :
    MeasurableSet (orderedPosDefChamber m) :=
  (isOpen_orderedPosDefChamber m).measurableSet

/-- The spectral Jacobian normalizing constant `π ^ (m ^ 2 / 2) / Γ_m(m / 2)` appearing in the
joint eigenvalue density of real symmetric `m × m` matrices. -/
noncomputable def symmetricEigenvalueNormConst (m : ℕ) : ℝ :=
  Real.pi ^ (((m : ℝ) ^ 2) / 2) / TauCeti.multivariateGamma m ((m : ℝ) / 2)

theorem symmetricEigenvalueNormConst_def (m : ℕ) :
    symmetricEigenvalueNormConst m =
      Real.pi ^ (((m : ℝ) ^ 2) / 2) / TauCeti.multivariateGamma m ((m : ℝ) / 2) := by
  rfl

/-- Strict positivity of `symmetricEigenvalueNormConst m` for all `m : ℕ`. -/
theorem symmetricEigenvalueNormConst_pos (m : ℕ) :
    0 < symmetricEigenvalueNormConst m := by
  rw [symmetricEigenvalueNormConst_def]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (TauCeti.multivariateGamma_pos (by linarith))

@[simp]
theorem symmetricEigenvalueNormConst_zero :
    symmetricEigenvalueNormConst 0 = 1 := by
  simp [symmetricEigenvalueNormConst_def, TauCeti.multivariateGamma_zero]

@[simp]
theorem symmetricEigenvalueNormConst_one :
    symmetricEigenvalueNormConst 1 = 1 := by
  rw [symmetricEigenvalueNormConst_def, Nat.cast_one, one_pow, TauCeti.multivariateGamma_one,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  exact div_self (Real.rpow_pos_of_pos Real.pi_pos _).ne'

/-- In dimension `m = 2`, the symmetric spectral normalizing constant equals `π`. -/
theorem symmetricEigenvalueNormConst_two :
    symmetricEigenvalueNormConst 2 = Real.pi := by
  rw [symmetricEigenvalueNormConst_def]
  have hnum : Real.pi ^ (((2 : ℕ) : ℝ) ^ 2 / 2) = Real.pi ^ 2 := by
    norm_num
  have hden : TauCeti.multivariateGamma 2 (((2 : ℕ) : ℝ) / 2) = Real.pi := by
    calc TauCeti.multivariateGamma 2 (((2 : ℕ) : ℝ) / 2)
        = TauCeti.multivariateGamma (1 + 1) (1 : ℝ) := by norm_num
      _ = Real.pi ^ (((1 : ℕ) : ℝ) / 2) * TauCeti.multivariateGamma 1 1 *
            Real.Gamma (1 - ((1 : ℕ) : ℝ) / 2) := TauCeti.multivariateGamma_succ 1 1
      _ = Real.pi := by
          rw [TauCeti.multivariateGamma_one, Real.Gamma_one, mul_one,
            show (1 : ℝ) - ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
            Real.sqrt_eq_rpow, show ((1 : ℕ) : ℝ) / 2 = (1 : ℝ) / 2 by norm_num,
            ← Real.rpow_add Real.pi_pos]
          norm_num
  rw [hnum, hden, sq, mul_div_cancel_right₀ _ Real.pi_ne_zero]

end BasicAPI

/-! ### Section 2: Base Cases (`m = 0, 1`), General Pushforward Theorem, and Sharpness -/

section Pushforward

/-- Unconditional `m = 0` case of the symmetric eigenvalue pushforward measure, proved directly
from `TauCeti.symmetricLebesgue_zero` under standard Lean axioms. -/
theorem map_orderedSymmetricEigenvalues_symmetricLebesgue_zero :
    (TauCeti.symmetricLebesgue 0).map (orderedSymmetricEigenvalues 0) =
      (MeasureTheory.volume.restrict (orderedSymmetricChamber 0)).withDensity fun x ↦
        ENNReal.ofReal (symmetricEigenvalueNormConst 0 *
          ∏ i : Fin 0, ∏ j ∈ Finset.Ioi i, (x i - x j)) := by
  have hch : orderedSymmetricChamber 0 = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ i ↦ Fin.elim0 i⟩
  rw [TauCeti.symmetricLebesgue_zero,
    Measure.map_dirac (0 : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ)),
    hch, Measure.restrict_univ]
  have hdens : (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal (symmetricEigenvalueNormConst 0 *
      ∏ i : Fin 0, ∏ j ∈ Finset.Ioi i, (x i - x j))) = 1 := by
    funext x
    simp
  rw [hdens, withDensity_one]
  refine Measure.ext_of_singleton fun x ↦ ?_
  have huniv : ({x} : Set (Fin 0 → ℝ)) = Set.univ := by
    ext y
    simp [Subsingleton.elim y x]
  have hmem : orderedSymmetricEigenvalues 0 0 ∈ ({x} : Set (Fin 0 → ℝ)) := by
    simp [Subsingleton.elim (orderedSymmetricEigenvalues 0 0) x]
  rw [Measure.dirac_apply' _ (MeasurableSet.singleton x), Set.indicator_of_mem hmem, Pi.one_apply,
    huniv]
  change (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin 0 ↦ (MeasureTheory.volume : Measure ℝ)) Set.univ
  rw [Measure.pi_univ]
  simp

/-- Unconditional `m = 1` case of the symmetric eigenvalue pushforward measure, proved directly
from `TauCeti.measurePreserving_symmetricFinOneEquiv` and trace-eigenvalue equality under standard
Lean axioms. -/
theorem map_orderedSymmetricEigenvalues_symmetricLebesgue_one :
    (TauCeti.symmetricLebesgue 1).map (orderedSymmetricEigenvalues 1) =
      (MeasureTheory.volume.restrict (orderedSymmetricChamber 1)).withDensity fun x ↦
        ENNReal.ofReal (symmetricEigenvalueNormConst 1 *
          ∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, (x i - x j)) := by
  have hch : orderedSymmetricChamber 1 = Set.univ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ i j hij ↦ ?_⟩
    exact False.elim (hij.ne (Subsingleton.elim i j))
  have heq_map : orderedSymmetricEigenvalues 1 =
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ∘ TauCeti.symmetricFinOneEquiv := by
    funext A i
    fin_cases i
    have htr := sum_orderedSymmetricEigenvalues_eq_trace 1 A
    simp only [Fin.sum_univ_one, Matrix.trace_fin_one] at htr
    simpa [TauCeti.symmetricFinOneEquiv_apply] using htr
  have hmp : MeasurePreserving (orderedSymmetricEigenvalues 1)
      (TauCeti.symmetricLebesgue 1) MeasureTheory.volume := by
    rw [heq_map]
    exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.comp
      TauCeti.measurePreserving_symmetricFinOneEquiv
  rw [hmp.map_eq, hch, Measure.restrict_univ]
  simp

/-- **Joint Eigenvalue Measure on Real Symmetric Matrices** (Muirhead 1982, Theorem 3.2.17,
p. 104; Anderson 2003, Theorem 13.3.1, p. 538): for every `m : ℕ`, the pushforward of
`TauCeti.symmetricLebesgue m` under `orderedSymmetricEigenvalues m` equals Lebesgue measure
restricted to `orderedSymmetricChamber m` weighted by
`symmetricEigenvalueNormConst m * ∏_{i < j} (x_i - x_j)`. -/
theorem map_orderedSymmetricEigenvalues_symmetricLebesgue (m : ℕ) :
    (TauCeti.symmetricLebesgue m).map (orderedSymmetricEigenvalues m) =
      (MeasureTheory.volume.restrict (orderedSymmetricChamber m)).withDensity fun x ↦
        ENNReal.ofReal (symmetricEigenvalueNormConst m *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) := by
  cases m with
  | zero => exact map_orderedSymmetricEigenvalues_symmetricLebesgue_zero
  | succ k =>
      set m := k + 1
      have hm : 1 ≤ m := Nat.succ_pos k
      obtain ⟨K, ⟨_, _⟩, hK⟩ :=
        exists_pos_lintegral_orderedEigenvalues_symmetricLebesgue hm
      let P : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
      have hP_meas : MeasurableSet P := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
      let F₀ : (Fin m → ℝ) → ℝ≥0∞ :=
        P.indicator fun x ↦ ENNReal.ofReal (∏ i : Fin m, Real.exp (-(x i) / 2))
      have hF₀_meas : Measurable F₀ :=
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
          Real.measurable_exp.comp ((measurable_pi_apply i).neg.div_const 2))).indicator hP_meas
      let n : ℝ := (m : ℝ) + 1
      have hn : (m : ℝ) - 1 < n := by dsimp [n]; linarith
      let D : ℝ := (2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2)
      have hD_pos : 0 < D := mul_pos (Real.rpow_pos_of_pos two_pos _)
        (TauCeti.multivariateGamma_pos (by dsimp [n]; linarith))
      have hPDF_eq : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
          F₀ (orderedSymmetricEigenvalues m A) =
            ENNReal.ofReal D *
              TauCeti.Probability.nonsingularWishartPDF n (1 : Matrix (Fin m) (Fin m) ℝ) A := by
        intro A
        by_cases hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef
        · have heig_pos : ∀ i : Fin m, 0 < orderedSymmetricEigenvalues m A i :=
            (posDef_iff_orderedSymmetricEigenvalues_pos m A).mp hA
          have hmem : orderedSymmetricEigenvalues m A ∈ P := by
            simpa [P] using heig_pos
          dsimp only [F₀]
          rw [Set.indicator_of_mem hmem,
            TauCeti.Probability.nonsingularWishartPDF_of_posDef n 1 hA]
          have hexp_eq :
              (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((n - (m : ℝ) - 1) / 2) *
                Real.exp (-Matrix.trace ((1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
                  (A : Matrix (Fin m) (Fin m) ℝ)) / 2) /
                ((2 : ℝ) ^ (n * (m : ℝ) / 2) *
                  (1 : Matrix (Fin m) (Fin m) ℝ).det ^ (n / 2) *
                  TauCeti.multivariateGamma m (n / 2)) =
              (∏ i : Fin m, Real.exp (-(orderedSymmetricEigenvalues m A i) / 2)) / D := by
            have hpow0 : (n - (m : ℝ) - 1) / 2 = 0 := by dsimp [n]; ring
            have htr : Real.exp (-Matrix.trace ((1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
                (A : Matrix (Fin m) (Fin m) ℝ)) / 2) =
                ∏ i : Fin m, Real.exp (-(orderedSymmetricEigenvalues m A i) / 2) := by
              rw [inv_one, Matrix.one_mul, ← sum_orderedSymmetricEigenvalues_eq_trace m A,
                neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
              exact Finset.prod_congr rfl fun i _ ↦ by rw [neg_div]
            rw [hpow0, Real.rpow_zero, one_mul, Matrix.det_one, Real.one_rpow, mul_one, htr]
            dsimp only [D]
            ring_nf
          rw [hexp_eq, ← ENNReal.ofReal_mul hD_pos.le, mul_div_cancel₀ _ hD_pos.ne']
        · have hnot : orderedSymmetricEigenvalues m A ∉ P := fun hp ↦
            hA ((posDef_iff_orderedSymmetricEigenvalues_pos m A).mpr fun i ↦ by
              simpa [P] using hp i)
          dsimp only [F₀]
          rw [Set.indicator_of_notMem hnot,
            TauCeti.Probability.nonsingularWishartPDF_of_not_posDef n 1 hA, mul_zero]
      have hLHS :
          ∫⁻ A, F₀ (orderedSymmetricEigenvalues m A) ∂(TauCeti.symmetricLebesgue m) =
            ENNReal.ofReal D := by
        simp_rw [hPDF_eq]
        rw [lintegral_const_mul _ (TauCeti.Probability.measurable_nonsingularWishartPDF n 1)]
        have hmass : ∫⁻ A, TauCeti.Probability.nonsingularWishartPDF n
            (1 : Matrix (Fin m) (Fin m) ℝ) A ∂(TauCeti.symmetricLebesgue m) = 1 := by
          have hw := TauCeti.Probability.nonsingularWishartMeasure_of_posDef
            (p := m) Matrix.PosDef.one hn
          have hprob := TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
            (p := m) Matrix.PosDef.one hn
          calc ∫⁻ A, TauCeti.Probability.nonsingularWishartPDF n
                (1 : Matrix (Fin m) (Fin m) ℝ) A ∂(TauCeti.symmetricLebesgue m)
              = ((TauCeti.symmetricLebesgue m).withDensity
                  (TauCeti.Probability.nonsingularWishartPDF n
                    (1 : Matrix (Fin m) (Fin m) ℝ))) Set.univ := by
                  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            _ = (TauCeti.Probability.nonsingularWishartMeasure n
                  (1 : Matrix (Fin m) (Fin m) ℝ)) Set.univ := by rw [← hw]
            _ = 1 := hprob.measure_univ
        rw [hmass, mul_one]
      let V : ℝ := (2 : ℝ) ^ m * ∏ j : Fin m, (Nat.factorial j.val : ℝ)
      have hV_pos : 0 < V := mul_pos (pow_pos two_pos m)
        (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j.val))
      have hRHS_int :
          ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
            ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) * F₀ x ∂volume =
            ENNReal.ofReal V := by
        let C : Set (Fin m → ℝ) := {x : Fin m → ℝ | StrictAnti x ∧ ∀ i : Fin m, 0 < x i}
        have hC_meas : MeasurableSet C := measurableSet_orderedPosDefChamber m
        have hcongr :
            {x : Fin m → ℝ | StrictAnti x}.indicator
              (fun x ↦ ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) * F₀ x) =
            C.indicator fun x ↦ ENNReal.ofReal
              ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
                ∏ i : Fin m, Real.exp (-(x i) / 2)) := by
          funext x
          by_cases hx : x ∈ C
          · have hx1 : StrictAnti x := hx.1
            have hx2 : x ∈ P := by simpa [P] using hx.2
            rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx]
            dsimp only [F₀]
            rw [Set.indicator_of_mem hx2, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
              Finset.prod_nonneg fun j hj ↦ (sub_pos.mpr (hx1 (Finset.mem_Ioi.mp hj))).le)]
          · have hnot : ¬ (StrictAnti x ∧ x ∈ P) := fun ⟨h1, h2⟩ ↦
              hx ⟨h1, fun i ↦ by simpa [P] using h2 i⟩
            rw [Set.indicator_of_notMem hx]
            by_cases h1 : StrictAnti x
            · have h2 : x ∉ P := fun hp ↦ hnot ⟨h1, hp⟩
              rw [Set.indicator_of_mem h1]
              simp [F₀, h2]
            · rw [Set.indicator_of_notMem h1]
        have hS_meas : MeasurableSet {x : Fin m → ℝ | StrictAnti x} :=
          measurableSet_orderedSymmetricChamber m
        rw [← lintegral_indicator hS_meas, hcongr, lintegral_indicator hC_meas]
        exact lintegral_orderedAntiSimplex_vandermonde_exp_half m
      have hK_eq : K = ENNReal.ofReal (symmetricEigenvalueNormConst m) := by
        have hprod : K * ENNReal.ofReal V =
            ENNReal.ofReal (symmetricEigenvalueNormConst m) * ENNReal.ofReal V := by
          calc K * ENNReal.ofReal V
              = K * ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
                  ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
                    F₀ x ∂volume := by rw [hRHS_int]
            _ = ∫⁻ A, F₀ (orderedSymmetricEigenvalues m A) ∂(TauCeti.symmetricLebesgue m) :=
                  (hK hF₀_meas).symm
            _ = ENNReal.ofReal D := hLHS
            _ = ENNReal.ofReal (symmetricEigenvalueNormConst m * V) := by
                  congr 1
                  simpa [symmetricEigenvalueNormConst_def, V, D, n] using
                    (symmetricEigenvalueNormConst_mul_chamberIntegral m).symm
            _ = ENNReal.ofReal (symmetricEigenvalueNormConst m) * ENNReal.ofReal V :=
                  ENNReal.ofReal_mul (symmetricEigenvalueNormConst_pos m).le
        exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hV_pos).ne'
          ENNReal.ofReal_ne_top).mp hprod
      refine Measure.ext fun E hE ↦ ?_
      rw [Measure.map_apply (measurable_orderedSymmetricEigenvalues m) hE,
        withDensity_apply _ hE, ← lintegral_indicator hE]
      have hind1 : (TauCeti.symmetricLebesgue m) (orderedSymmetricEigenvalues m ⁻¹' E) =
          ∫⁻ A, (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (orderedSymmetricEigenvalues m A)
            ∂(TauCeti.symmetricLebesgue m) := by
        rw [← lintegral_indicator_one (hE.preimage (measurable_orderedSymmetricEigenvalues m))]
        refine lintegral_congr fun A ↦ ?_
        by_cases hA : orderedSymmetricEigenvalues m A ∈ E <;> simp [hA]
      have hmeas_w : Measurable fun x : Fin m → ℝ ↦
          ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) :=
        ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
          Finset.measurable_prod _ fun j _ ↦ (measurable_pi_apply i).sub (measurable_pi_apply j))
      have hK_ind :
          ∫⁻ A, (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (orderedSymmetricEigenvalues m A)
              ∂(TauCeti.symmetricLebesgue m) =
            K * ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
              ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
                E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume :=
        hK (measurable_const.indicator hE)
      have hmul_const :
          ENNReal.ofReal (symmetricEigenvalueNormConst m) *
              ∫⁻ x in orderedSymmetricChamber m,
                ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
                  E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume =
            ∫⁻ x in orderedSymmetricChamber m,
              ENNReal.ofReal (symmetricEigenvalueNormConst m) *
                (ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
                  E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂volume :=
        (lintegral_const_mul _ (hmeas_w.mul (measurable_const.indicator hE))).symm
      rw [hind1, hK_ind, hK_eq, ← orderedSymmetricChamber_def m, hmul_const]
      refine setLIntegral_congr_fun (measurableSet_orderedSymmetricChamber m) fun x _ ↦ ?_
      by_cases hxE : x ∈ E
      · simp only [Set.indicator_of_mem hxE, mul_one]
        exact (ENNReal.ofReal_mul (symmetricEigenvalueNormConst_pos m).le).symm
      · simp [Set.indicator_of_notMem hxE]

/-- Exact evaluation under standard Lean axioms showing that in dimension `m = 2` and degree
`n = 3`, omitting the Vandermonde factor `|x 0 - x 1|` from the symmetrized `W_2(3, I_2)` eigenvalue
density on `(0, ∞)^2` yields total integral `1 / 2`. -/
theorem wishartNormIntegral_without_vandermonde_eq_one_half :
    (symmetricEigenvalueNormConst 2 /
        ((Nat.factorial 2 : ℝ) *
          ((2 : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) * TauCeti.multivariateGamma 2 ((3 : ℝ) / 2)))) *
      ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        (∏ i : Fin 2, (x i) ^ (((3 : ℝ) - (2 : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) =
      (1 : ℝ) / 2 := by
  have hgamma : TauCeti.multivariateGamma 2 ((3 : ℝ) / 2) = Real.pi / 2 := by
    calc TauCeti.multivariateGamma 2 ((3 : ℝ) / 2)
        = Real.pi ^ (((1 : ℕ) : ℝ) / 2) * TauCeti.multivariateGamma 1 ((3 : ℝ) / 2) *
            Real.Gamma ((3 : ℝ) / 2 - ((1 : ℕ) : ℝ) / 2) :=
          TauCeti.multivariateGamma_succ 1 ((3 : ℝ) / 2)
      _ = Real.pi / 2 := by
          have hg32 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * √Real.pi := by
            rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
              Real.Gamma_one_half_eq]
          rw [TauCeti.multivariateGamma_one, hg32,
            show (3 : ℝ) / 2 - ((1 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
            show ((1 : ℕ) : ℝ) / 2 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
          calc √Real.pi * ((1 / 2) * √Real.pi)
              = (√Real.pi * √Real.pi) / 2 := by ring
            _ = Real.pi / 2 := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  have hconst : symmetricEigenvalueNormConst 2 /
      ((Nat.factorial 2 : ℝ) *
        ((2 : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) * TauCeti.multivariateGamma 2 ((3 : ℝ) / 2))) =
      (1 : ℝ) / 8 := by
    rw [symmetricEigenvalueNormConst_two, hgamma, show (Nat.factorial 2 : ℝ) = 2 by norm_num,
      show (2 : ℝ) * ((3 : ℝ) / 2) = (3 : ℝ) by ring,
      show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have h1d : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / 2) = 2 := by
    have hexp : (fun t : ℝ ↦ Real.exp (-t / 2)) =
        fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ (1 : ℝ)) := by
      funext t
      rw [Real.rpow_one]
      ring_nf
    rw [hexp, integral_exp_neg_mul_rpow one_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have h2d : ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
      (∏ i : Fin 2, (x i) ^ (((3 : ℝ) - (2 : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) = 4 := by
    have hfun : (fun x : Fin 2 → ℝ ↦
        ∏ i : Fin 2, (x i) ^ (((3 : ℝ) - (2 : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) =
        fun x : Fin 2 → ℝ ↦ Real.exp (-x 0 / 2) * Real.exp (-x 1 / 2) := by
      funext x
      rw [Fin.prod_univ_two, show ((3 : ℝ) - (2 : ℝ) - 1) / 2 = 0 by ring, Real.rpow_zero,
        Real.rpow_zero, one_mul, one_mul]
    rw [hfun]
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hpre : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
        Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)) := by
      ext x
      simp [e, Fin.forall_fin_two]
    have hmp_rest : MeasurePreserving e
        (MeasureTheory.volume.restrict (Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ))))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
      rw [← hpre]
      exact hmp.restrict_preimage_emb e.measurableEmbedding (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
    have hint : ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        Real.exp (-x 0 / 2) * Real.exp (-x 1 / 2) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2) := by
      have heval : ∀ x : Fin 2 → ℝ,
          Real.exp (-x 0 / 2) * Real.exp (-x 1 / 2) =
            Real.exp (-(e x).1 / 2) * Real.exp (-(e x).2 / 2) := fun x ↦ by
        simp [e]
      calc ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
            Real.exp (-x 0 / 2) * Real.exp (-x 1 / 2)
          = ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
              Real.exp (-(e x).1 / 2) * Real.exp (-(e x).2 / 2) :=
              setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
                fun x _ ↦ heval x
        _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
              Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2) :=
              hmp_rest.integral_comp e.measurableEmbedding
                (fun p : ℝ × ℝ ↦ Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2))
    have hprod_vol : (MeasureTheory.volume : Measure (ℝ × ℝ)).restrict
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
          (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      rw [Measure.prod_restrict]
      rfl
    rw [hint, hprod_vol,
      integral_prod_mul (L := ℝ) (fun t : ℝ ↦ Real.exp (-t / 2))
        (fun t : ℝ ↦ Real.exp (-t / 2)), h1d]
    norm_num
  rw [hconst, h2d]
  norm_num

/-- Sharpness of the Vandermonde factor under standard Lean axioms: omitting `|x 0 - x 1|` from the
symmetrized `W_2(3, I_2)` eigenvalue integral on `(0, ∞)^2` breaks unit normalization (`≠ 1`). -/
theorem wishartNormIntegral_without_vandermonde_ne_one :
    (symmetricEigenvalueNormConst 2 /
        ((Nat.factorial 2 : ℝ) *
          ((2 : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) * TauCeti.multivariateGamma 2 ((3 : ℝ) / 2)))) *
      ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        (∏ i : Fin 2, (x i) ^ (((3 : ℝ) - (2 : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) ≠ 1 := by
  rw [wishartNormIntegral_without_vandermonde_eq_one_half]
  norm_num

end Pushforward

/-! ### Section 3: Positive-Definite Weyl Symmetrization & Wishart Eigenvalue Corollaries -/

section Corollaries

private lemma measurable_coord (m : ℕ) (i : Fin m) :
    Measurable fun x : Fin m → ℝ ↦ x i :=
  measurable_pi_apply i

private lemma measurable_abs_vandermonde (m : ℕ) :
    Measurable fun x : Fin m → ℝ ↦ ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| :=
  Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
    continuous_abs.measurable.comp ((measurable_coord m i).sub (measurable_coord m j))

private lemma measurable_ordered_vandermonde (m : ℕ) :
    Measurable fun x : Fin m → ℝ ↦ ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) :=
  Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
    (measurable_coord m i).sub (measurable_coord m j)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma abs_vandermonde_comp_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x (σ i) - x (σ j)|) =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| := by
  have hsq : ∀ y : Fin m → ℝ,
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |y i - y j|) ^ 2 =
        ∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, |y p.1 - y p.2| := by
    intro y
    have hsplit : (Finset.univ : Finset (Fin m)).offDiag =
        ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.1 < p.2)) ∪
          ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.2 < p.1)) := by
      ext p
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter]
      exact ⟨fun hne ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hne, h⟩) (fun h ↦ ⟨hne, h⟩),
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.1 < p.2))
        ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hlt_eq : (∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.1 < p.2),
        |y p.1 - y p.2|) = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |y i - y j| := by
      rw [Finset.prod_sigma' (Finset.univ : Finset (Fin m)) (fun i ↦ Finset.Ioi i)
        (fun i j ↦ |y i - y j|)]
      refine Finset.prod_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
        simp [Finset.mem_sigma, hp.2]
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hq
        refine ⟨(q.1, q.2), ?_, rfl⟩
        simp [Finset.mem_offDiag, hq.ne, hq]
    have hgt_eq : (∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.2 < p.1),
        |y p.1 - y p.2|) =
        ∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.1 < p.2),
          |y p.1 - y p.2| := by
      refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, Prod.mk.eta⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2⟩
      · intro p _
        exact abs_sub_comm (y p.1) (y p.2)
    rw [hsplit, Finset.prod_union hdisj, hgt_eq, hlt_eq, sq]
  have hoff : (∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, |x (σ p.1) - x (σ p.2)|) =
      ∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, |x p.1 - x p.2| := by
    refine Finset.prod_bij (fun p _ ↦ (σ p.1, σ p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact σ.injective.ne hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (σ.injective (Prod.mk.inj h).1) (σ.injective (Prod.mk.inj h).2)
    · intro p hp
      refine ⟨(σ.symm p.1, σ.symm p.2), ?_, by simp⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact σ.symm.injective.ne hp
  have hsq_eq : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x (σ i) - x (σ j)|) ^ 2 =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^ 2 := by
    have h1 := hsq (x ∘ σ)
    simp only [Function.comp_apply] at h1
    rw [h1, hsq x, hoff]
  exact (sq_eq_sq₀
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq_eq

/-- Pushforward of `TauCeti.symmetricLebesgue m` restricted to the positive-definite cone under
`orderedSymmetricEigenvalues m` equals Lebesgue measure on `orderedPosDefChamber m` weighted by
`symmetricEigenvalueNormConst m * ∏_{i < j} (x_i - x_j)`. -/
theorem map_orderedSymmetricEigenvalues_symmetricLebesgue_posDef (m : ℕ) :
    ((TauCeti.symmetricLebesgue m).restrict
        {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
          (A : Matrix (Fin m) (Fin m) ℝ).PosDef}).map
      (orderedSymmetricEigenvalues m) =
      (MeasureTheory.volume.restrict (orderedPosDefChamber m)).withDensity fun x ↦
        ENNReal.ofReal (symmetricEigenvalueNormConst m *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) := by
  let P : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
  have hP_meas : MeasurableSet P := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hpre : {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef} = orderedSymmetricEigenvalues m ⁻¹' P := by
    ext A
    simp [P, posDef_iff_orderedSymmetricEigenvalues_pos]
  rw [hpre, ← Measure.restrict_map (measurable_orderedSymmetricEigenvalues m) hP_meas,
    map_orderedSymmetricEigenvalues_symmetricLebesgue m, restrict_withDensity hP_meas,
    Measure.restrict_restrict hP_meas, Set.inter_comm, ← orderedPosDefChamber_eq_inter]

/-- **Weyl Integration Formula on the Positive-Definite Cone (`ℝ≥0∞` form)**: for any measurable
function `f` on real symmetric `m × m` matrices that is invariant under orthogonal congruence on
the positive-definite cone, its Lebesgue integral over the positive-definite cone equals
`(symmetricEigenvalueNormConst m / m!)` times the symmetrized eigenvalue integral over `(0, ∞)^m`
weighted by `∏_{i < j} |x_i - x_j|`. -/
theorem lintegral_posDef_of_orthogonallyInvariant (m : ℕ)
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ (Q : Matrix (Fin m) (Fin m) ℝ), Q ∈ Matrix.orthogonalGroup (Fin m) ℝ →
      ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef →
          f (Matrix.symmetricCongruenceLinearMap Q A) = f A) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}, f A ∂(TauCeti.symmetricLebesgue m) =
      ENNReal.ofReal (symmetricEigenvalueNormConst m / (Nat.factorial m : ℝ)) *
        ∫⁻ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          f (diagonalSelfAdjoint x) *
            ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|)
            ∂MeasureTheory.volume := by
  let S := {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
    (A : Matrix (Fin m) (Fin m) ℝ).PosDef}
  have hS_meas : MeasurableSet S := TauCeti.measurableSet_posDefMatrix m
  have hf_diag : ∀ A ∈ S,
      f A = f (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A)) := fun A hA ↦ by
    rcases exists_mem_orthogonalGroup_conj_diagonalSelfAdjoint m A with ⟨Q, hQ, hQA⟩
    have hdiag_pos : (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A) :
        Matrix (Fin m) (Fin m) ℝ).PosDef :=
      posDef_diagonalSelfAdjoint_iff.mpr ((posDef_iff_orderedSymmetricEigenvalues_pos m A).mp hA)
    calc f A
        = f (Matrix.symmetricCongruenceLinearMap Q
            (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A))) :=
          congr_arg f hQA.symm
      _ = f (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A)) :=
          hinv Q hQ _ hdiag_pos
  have hf_comp_meas : Measurable (fun x : Fin m → ℝ ↦ f (diagonalSelfAdjoint x)) :=
    hf.comp (measurable_diagonalSelfAdjoint m)
  have hstep1 : ∫⁻ A in S, f A ∂(TauCeti.symmetricLebesgue m) =
      ∫⁻ x, f (diagonalSelfAdjoint x)
        ∂(((TauCeti.symmetricLebesgue m).restrict S).map (orderedSymmetricEigenvalues m)) := by
    rw [setLIntegral_congr_fun hS_meas fun A hA ↦ hf_diag A hA]
    exact (lintegral_map hf_comp_meas (measurable_orderedSymmetricEigenvalues m)).symm
  let w : (Fin m → ℝ) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (symmetricEigenvalueNormConst m *
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y i - y j))
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_ordered_vandermonde m))
  rw [hstep1, map_orderedSymmetricEigenvalues_symmetricLebesgue_posDef m,
    lintegral_withDensity_eq_lintegral_mul _ hw_meas hf_comp_meas]
  let ψ : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦
    f (diagonalSelfAdjoint x) * ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|)
  have hψ_meas : Measurable ψ :=
    hf_comp_meas.mul (ENNReal.measurable_ofReal.comp (measurable_abs_vandermonde m))
  have hch_congr : ∫⁻ x in orderedPosDefChamber m,
      (w * fun y ↦ f (diagonalSelfAdjoint y)) x ∂MeasureTheory.volume =
      ENNReal.ofReal (symmetricEigenvalueNormConst m) *
        ∫⁻ x in orderedPosDefChamber m, ψ x ∂MeasureTheory.volume := by
    rw [← lintegral_const_mul _ hψ_meas]
    refine setLIntegral_congr_fun (measurableSet_orderedPosDefChamber m) fun x hx ↦ ?_
    have hvand : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦
        (abs_of_pos (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj)))).symm
    dsimp only [Pi.mul_apply, w, ψ]
    rw [hvand, ENNReal.ofReal_mul (symmetricEigenvalueNormConst_pos m).le]
    ring
  rw [hch_congr]
  have hψ_symm : ∀ (σ : Equiv.Perm (Fin m)) {x : Fin m → ℝ},
      (∀ i : Fin m, 0 < x i) → ψ (x ∘ σ) = ψ x := by
    intro σ x hx
    have hf_eq : f (diagonalSelfAdjoint (x ∘ σ)) = f (diagonalSelfAdjoint x) := by
      rw [← symmetricCongruenceLinearMap_permMatrix_diagonal m σ x,
        hinv (σ.permMatrix ℝ) (permMatrix_mem_orthogonalGroup m σ) (diagonalSelfAdjoint x)
          (posDef_diagonalSelfAdjoint_iff.mpr hx)]
    simp only [ψ, Function.comp_apply, hf_eq, abs_vandermonde_comp_perm m σ x]
  have hsym_int := lintegral_posOrthant_eq_factorial_mul_strictAnti m hψ_meas hψ_symm
  rw [← orderedPosDefChamber_def m] at hsym_int
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hc_split : ENNReal.ofReal (symmetricEigenvalueNormConst m) =
      ENNReal.ofReal (symmetricEigenvalueNormConst m / (Nat.factorial m : ℝ)) *
        (Nat.factorial m : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (div_nonneg (symmetricEigenvalueNormConst_pos m).le hfact_pos.le),
      div_mul_cancel₀ _ hfact_pos.ne']
  rw [hc_split, mul_assoc, ← hsym_int]

/-- **Weyl Integration Formula on the Positive-Definite Cone (Bochner form)**: for any measurable
real-valued function `g` on real symmetric `m × m` matrices that is invariant under orthogonal
congruence on the positive-definite cone, its Bochner integral over the positive-definite cone
equals `(symmetricEigenvalueNormConst m / m!)` times the symmetrized eigenvalue integral over
`(0, ∞)^m` weighted by `∏_{i < j} |x_i - x_j|`. -/
theorem integral_posDef_of_orthogonallyInvariant (m : ℕ)
    {g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ} (hg : Measurable g)
    (hinv : ∀ (Q : Matrix (Fin m) (Fin m) ℝ), Q ∈ Matrix.orthogonalGroup (Fin m) ℝ →
      ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef →
          g (Matrix.symmetricCongruenceLinearMap Q A) = g A) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}, g A ∂(TauCeti.symmetricLebesgue m) =
      (symmetricEigenvalueNormConst m / (Nat.factorial m : ℝ)) *
        ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          g (diagonalSelfAdjoint x) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) ∂MeasureTheory.volume := by
  let S := {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
    (A : Matrix (Fin m) (Fin m) ℝ).PosDef}
  have hS_meas : MeasurableSet S := TauCeti.measurableSet_posDefMatrix m
  have hg_diag : ∀ A ∈ S,
      g A = g (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A)) := fun A hA ↦ by
    rcases exists_mem_orthogonalGroup_conj_diagonalSelfAdjoint m A with ⟨Q, hQ, hQA⟩
    have hdiag_pos : (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A) :
        Matrix (Fin m) (Fin m) ℝ).PosDef :=
      posDef_diagonalSelfAdjoint_iff.mpr ((posDef_iff_orderedSymmetricEigenvalues_pos m A).mp hA)
    calc g A
        = g (Matrix.symmetricCongruenceLinearMap Q
            (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A))) :=
          congr_arg g hQA.symm
      _ = g (diagonalSelfAdjoint (orderedSymmetricEigenvalues m A)) :=
          hinv Q hQ _ hdiag_pos
  have hg_comp_meas : Measurable (fun x : Fin m → ℝ ↦ g (diagonalSelfAdjoint x)) :=
    hg.comp (measurable_diagonalSelfAdjoint m)
  have hstep1 : ∫ A in S, g A ∂(TauCeti.symmetricLebesgue m) =
      ∫ x, g (diagonalSelfAdjoint x)
        ∂(((TauCeti.symmetricLebesgue m).restrict S).map (orderedSymmetricEigenvalues m)) := by
    rw [setIntegral_congr_fun hS_meas fun A hA ↦ hg_diag A hA]
    exact (integral_map (measurable_orderedSymmetricEigenvalues m).aemeasurable
      hg_comp_meas.aestronglyMeasurable).symm
  let w : (Fin m → ℝ) → ℝ := fun x ↦
    symmetricEigenvalueNormConst m * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)
  have hw_meas : Measurable w := measurable_const.mul (measurable_ordered_vandermonde m)
  have hw_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (orderedPosDefChamber m)] w := by
    refine ae_restrict_of_forall_mem (measurableSet_orderedPosDefChamber m) fun x hx ↦ ?_
    exact mul_nonneg (symmetricEigenvalueNormConst_pos m).le
      (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
        (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj))).le)
  rw [hstep1, map_orderedSymmetricEigenvalues_symmetricLebesgue_posDef m,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hw_meas.aemeasurable hw_nonneg]
  let φ : (Fin m → ℝ) → ℝ := fun x ↦
    g (diagonalSelfAdjoint x) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|)
  have hch_congr : ∫ x in orderedPosDefChamber m,
      w x • g (diagonalSelfAdjoint x) ∂MeasureTheory.volume =
      symmetricEigenvalueNormConst m *
        ∫ x in orderedPosDefChamber m, φ x ∂MeasureTheory.volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_orderedPosDefChamber m) fun x hx ↦ ?_
    have hvand : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦
        (abs_of_pos (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj)))).symm
    simp only [w, φ, hvand, smul_eq_mul]
    ring
  rw [hch_congr]
  have hφ_symm : ∀ (σ : Equiv.Perm (Fin m)) {x : Fin m → ℝ},
      (∀ i : Fin m, 0 < x i) → φ (x ∘ σ) = φ x := by
    intro σ x hx
    have hg_eq : g (diagonalSelfAdjoint (x ∘ σ)) = g (diagonalSelfAdjoint x) := by
      rw [← symmetricCongruenceLinearMap_permMatrix_diagonal m σ x,
        hinv (σ.permMatrix ℝ) (permMatrix_mem_orthogonalGroup m σ) (diagonalSelfAdjoint x)
          (posDef_diagonalSelfAdjoint_iff.mpr hx)]
    dsimp only [φ, Function.comp_apply]
    rw [hg_eq, abs_vandermonde_comp_perm m σ x]
  have hsym_int := integral_posOrthant_eq_factorial_mul_strictAnti m hφ_symm
  rw [← orderedPosDefChamber_def m] at hsym_int
  have hfact_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hsym_int]
  field_simp

/-- **Ordered Wishart Joint Eigenvalue Measure** (Muirhead 1982; Anderson 2003): for
`(m : ℝ) - 1 < n`, pushing `TauCeti.Probability.nonsingularWishartMeasure n 1` forward by
`orderedSymmetricEigenvalues m` yields Lebesgue measure on `orderedPosDefChamber m` with the
classical Wishart ordered eigenvalue density. -/
theorem map_orderedSymmetricEigenvalues_nonsingularWishartMeasure_one (m : ℕ) {n : ℝ}
    (hn : (m : ℝ) - 1 < n) :
    (TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (orderedSymmetricEigenvalues m) =
      (MeasureTheory.volume.restrict (orderedPosDefChamber m)).withDensity fun x ↦
        ENNReal.ofReal
          ((symmetricEigenvalueNormConst m /
              ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2))) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
            (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2))) := by
  let S := {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
    (A : Matrix (Fin m) (Fin m) ℝ).PosDef}
  let g : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) /
      ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2)))
  have hg_meas : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    exact Finset.measurable_prod _ fun i _ ↦
      ((measurable_coord m i).pow_const _).mul
        (Real.measurable_exp.comp ((measurable_coord m i).neg.div_const 2))
  have hw_eq : TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin m) (Fin m) ℝ) =
      ((TauCeti.symmetricLebesgue m).restrict S).withDensity
        (g ∘ orderedSymmetricEigenvalues m) := by
    rw [TauCeti.Probability.nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hn]
    refine Measure.ext fun E hE ↦ ?_
    rw [withDensity_apply _ hE, withDensity_apply _ hE, Measure.restrict_restrict hE]
    have hcompl : ∫⁻ A in E \ S,
        TauCeti.Probability.nonsingularWishartPDF n (1 : Matrix (Fin m) (Fin m) ℝ) A
          ∂(TauCeti.symmetricLebesgue m) = 0 := by
      refine (setLIntegral_eq_zero_iff (hE.diff (TauCeti.measurableSet_posDefMatrix m))
        (TauCeti.Probability.measurable_nonsingularWishartPDF n 1)).mpr ?_
      exact ae_of_all _ fun A hA ↦
        TauCeti.Probability.nonsingularWishartPDF_of_not_posDef n 1 hA.2
    have hsplit : E = (E ∩ S) ∪ (E \ S) := (Set.inter_union_sdiff E S).symm
    have hdisj : Disjoint (E ∩ S) (E \ S) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hsum : ∫⁻ A in E,
        TauCeti.Probability.nonsingularWishartPDF n (1 : Matrix (Fin m) (Fin m) ℝ) A
          ∂(TauCeti.symmetricLebesgue m) =
        ∫⁻ A in E ∩ S,
          TauCeti.Probability.nonsingularWishartPDF n (1 : Matrix (Fin m) (Fin m) ℝ) A
            ∂(TauCeti.symmetricLebesgue m) := by
      conv_lhs => rw [hsplit]
      rw [lintegral_union (hE.diff (TauCeti.measurableSet_posDefMatrix m)) hdisj, hcompl,
        add_zero]
    rw [hsum]
    refine setLIntegral_congr_fun (hE.inter (TauCeti.measurableSet_posDefMatrix m)) fun A hA ↦ ?_
    rw [TauCeti.Probability.nonsingularWishartPDF_of_posDef n 1 hA.2]
    simp only [Function.comp_apply, g]
    congr 1
    have hpos_eig : ∀ i : Fin m, 0 < orderedSymmetricEigenvalues m A i :=
      (posDef_iff_orderedSymmetricEigenvalues_pos m A).mp hA.2
    have hdet : (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((n - (m : ℝ) - 1) / 2) =
        ∏ i : Fin m, (orderedSymmetricEigenvalues m A i) ^ ((n - (m : ℝ) - 1) / 2) := by
      rw [← prod_orderedSymmetricEigenvalues_eq_det m A,
        finset_prod_rpow _ _ _ fun i _ ↦ (hpos_eig i).le]
    have htr : Real.exp
        (-Matrix.trace ((1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)) / 2) =
        ∏ i : Fin m, Real.exp (-(orderedSymmetricEigenvalues m A i) / 2) := by
      rw [inv_one, Matrix.one_mul, ← sum_orderedSymmetricEigenvalues_eq_trace m A,
        neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [neg_div]
    rw [hdet, htr, ← Finset.prod_mul_distrib, Matrix.det_one, Real.one_rpow, mul_one,
      show n * (m : ℝ) / 2 = (m : ℝ) * (n / 2) by ring]
  have hmap_wd : (((TauCeti.symmetricLebesgue m).restrict S).withDensity
      (g ∘ orderedSymmetricEigenvalues m)).map (orderedSymmetricEigenvalues m) =
      (((TauCeti.symmetricLebesgue m).restrict S).map (orderedSymmetricEigenvalues m)).withDensity
        g := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply (measurable_orderedSymmetricEigenvalues m) hE,
      withDensity_apply _ (hE.preimage (measurable_orderedSymmetricEigenvalues m)),
      withDensity_apply _ hE,
      ← lintegral_indicator (hE.preimage (measurable_orderedSymmetricEigenvalues m)) _,
      ← lintegral_indicator hE _]
    have hind : (orderedSymmetricEigenvalues m ⁻¹' E).indicator
        (g ∘ orderedSymmetricEigenvalues m) = (E.indicator g) ∘ orderedSymmetricEigenvalues m := by
      funext A
      by_cases hA : orderedSymmetricEigenvalues m A ∈ E <;> simp [hA]
    rw [hind]
    exact (lintegral_map (hg_meas.indicator hE) (measurable_orderedSymmetricEigenvalues m)).symm
  have hw1_meas : Measurable fun x : Fin m → ℝ ↦
      ENNReal.ofReal (symmetricEigenvalueNormConst m *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_ordered_vandermonde m))
  rw [hw_eq, hmap_wd, map_orderedSymmetricEigenvalues_symmetricLebesgue_posDef m,
    ← withDensity_mul _ hw1_meas hg_meas]
  refine withDensity_congr_ae ?_
  refine ae_restrict_of_forall_mem (measurableSet_orderedPosDefChamber m) fun x hx ↦ ?_
  simp only [Pi.mul_apply, g]
  have hc1_nonneg : 0 ≤ symmetricEigenvalueNormConst m *
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) :=
    mul_nonneg (symmetricEigenvalueNormConst_pos m).le
      (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
        (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj))).le)
  rw [← ENNReal.ofReal_mul hc1_nonneg]
  congr 1
  ring

/-- **Symmetrized Wishart Eigenvalue Expectation (`ℝ≥0∞` form)**: for `(m : ℝ) - 1 < n` and any
measurable permutation-invariant function `φ : (Fin m → ℝ) → ℝ≥0∞`, the expectation of
`φ (orderedSymmetricEigenvalues m A)` under `nonsingularWishartMeasure n 1` equals the symmetrized
Laguerre-Wishart integral over `(0, ∞)^m`. -/
theorem lintegral_nonsingularWishartMeasure_one_eigenvalues (m : ℕ) {n : ℝ}
    (hn : (m : ℝ) - 1 < n) {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hφ_symm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ), φ (x ∘ σ) = φ x) :
    ∫⁻ A, φ (orderedSymmetricEigenvalues m A)
        ∂(TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin m) (Fin m) ℝ)) =
      ENNReal.ofReal (symmetricEigenvalueNormConst m /
          ((Nat.factorial m : ℝ) *
            ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2)))) *
        ∫⁻ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          φ x * ENNReal.ofReal
            ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
              (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)))
          ∂MeasureTheory.volume := by
  rw [← lintegral_map hφ (measurable_orderedSymmetricEigenvalues m),
    map_orderedSymmetricEigenvalues_nonsingularWishartMeasure_one m hn]
  let C : ℝ := symmetricEigenvalueNormConst m /
    ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2))
  have hC_pos : 0 < C := div_pos (symmetricEigenvalueNormConst_pos m)
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (TauCeti.multivariateGamma_pos (by linarith)))
  let w : (Fin m → ℝ) → ℝ := fun x ↦
    C * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2))
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w x)) := by
    refine ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_ordered_vandermonde m)).mul ?_)
    exact Finset.measurable_prod _ fun i _ ↦
      ((measurable_coord m i).pow_const _).mul
        (Real.measurable_exp.comp ((measurable_coord m i).neg.div_const 2))
  rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hφ]
  let ψ : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦ φ x * ENNReal.ofReal
    ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
      (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)))
  have hψ_meas : Measurable ψ := by
    refine hφ.mul (ENNReal.measurable_ofReal.comp ((measurable_abs_vandermonde m).mul ?_))
    exact Finset.measurable_prod _ fun i _ ↦
      ((measurable_coord m i).pow_const _).mul
        (Real.measurable_exp.comp ((measurable_coord m i).neg.div_const 2))
  have hch_congr : ∫⁻ x in orderedPosDefChamber m,
      ((fun y ↦ ENNReal.ofReal (w y)) * φ) x ∂MeasureTheory.volume =
      ENNReal.ofReal C * ∫⁻ x in orderedPosDefChamber m, ψ x ∂MeasureTheory.volume := by
    rw [← lintegral_const_mul _ hψ_meas]
    refine setLIntegral_congr_fun (measurableSet_orderedPosDefChamber m) fun x hx ↦ ?_
    have hvand : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦
        (abs_of_pos (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj)))).symm
    dsimp only [Pi.mul_apply, w, ψ]
    rw [hvand, mul_assoc, ENNReal.ofReal_mul hC_pos.le]
    ring
  rw [hch_congr]
  have hψ_symm : ∀ (σ : Equiv.Perm (Fin m)) {x : Fin m → ℝ},
      (∀ i : Fin m, 0 < x i) → ψ (x ∘ σ) = ψ x := by
    intro σ x _
    have hprod_perm : (∏ i : Fin m, (x (σ i)) ^ ((n - (m : ℝ) - 1) / 2) *
        Real.exp (-(x (σ i)) / 2)) =
        ∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2) :=
      Equiv.prod_comp σ fun i ↦ (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)
    dsimp only [ψ, Function.comp_apply]
    rw [hφ_symm σ x, abs_vandermonde_comp_perm m σ x, hprod_perm]
  have hsym := lintegral_posOrthant_eq_factorial_mul_strictAnti m hψ_meas hψ_symm
  rw [← orderedPosDefChamber_def m] at hsym
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hc_split : ENNReal.ofReal C =
      ENNReal.ofReal (symmetricEigenvalueNormConst m /
          ((Nat.factorial m : ℝ) *
            ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2)))) *
        (Nat.factorial m : ℝ≥0∞) := by
    have hdiv : symmetricEigenvalueNormConst m /
        ((Nat.factorial m : ℝ) *
          ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2))) =
        C / (Nat.factorial m : ℝ) := by
      simp only [C]
      ring
    rw [hdiv, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (div_nonneg hC_pos.le hfact_pos.le), div_mul_cancel₀ _ hfact_pos.ne']
  rw [hc_split, mul_assoc, ← hsym]

/-- **Symmetrized Wishart Eigenvalue Expectation (Bochner form)**: for `(m : ℝ) - 1 < n` and any
measurable permutation-invariant function `φ : (Fin m → ℝ) → ℝ`, the expectation of
`φ (orderedSymmetricEigenvalues m A)` under `nonsingularWishartMeasure n 1` equals the symmetrized
Laguerre-Wishart Bochner integral over `(0, ∞)^m`. -/
theorem integral_nonsingularWishartMeasure_one_eigenvalues (m : ℕ) {n : ℝ}
    (hn : (m : ℝ) - 1 < n) {φ : (Fin m → ℝ) → ℝ} (hφ : Measurable φ)
    (hφ_symm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ), φ (x ∘ σ) = φ x) :
    ∫ A, φ (orderedSymmetricEigenvalues m A)
        ∂(TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin m) (Fin m) ℝ)) =
      (symmetricEigenvalueNormConst m /
          ((Nat.factorial m : ℝ) *
            ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2)))) *
        ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          φ x * ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
            (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)))
          ∂MeasureTheory.volume := by
  rw [← integral_map (measurable_orderedSymmetricEigenvalues m).aemeasurable
      hφ.aestronglyMeasurable,
    map_orderedSymmetricEigenvalues_nonsingularWishartMeasure_one m hn]
  let C : ℝ := symmetricEigenvalueNormConst m /
    ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2))
  have hC_pos : 0 < C := div_pos (symmetricEigenvalueNormConst_pos m)
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (TauCeti.multivariateGamma_pos (by linarith)))
  let w : (Fin m → ℝ) → ℝ := fun x ↦
    C * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2))
  have hw_meas : Measurable w := by
    refine (measurable_const.mul (measurable_ordered_vandermonde m)).mul ?_
    exact Finset.measurable_prod _ fun i _ ↦
      ((measurable_coord m i).pow_const _).mul
        (Real.measurable_exp.comp ((measurable_coord m i).neg.div_const 2))
  have hw_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (orderedPosDefChamber m)] w := by
    refine ae_restrict_of_forall_mem (measurableSet_orderedPosDefChamber m) fun x hx ↦ ?_
    exact mul_nonneg
      (mul_nonneg hC_pos.le
        (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
          (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj))).le))
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx.2 i).le _)
        (Real.exp_nonneg _))
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hw_meas.aemeasurable hw_nonneg]
  let ψ : (Fin m → ℝ) → ℝ := fun x ↦ φ x *
    ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
      (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)))
  have hch_congr : ∫ x in orderedPosDefChamber m,
      w x • φ x ∂MeasureTheory.volume =
      C * ∫ x in orderedPosDefChamber m, ψ x ∂MeasureTheory.volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_orderedPosDefChamber m) fun x hx ↦ ?_
    have hvand : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦
        (abs_of_pos (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj)))).symm
    simp only [w, ψ, hvand, smul_eq_mul]
    ring
  rw [hch_congr]
  have hψ_symm : ∀ (σ : Equiv.Perm (Fin m)) {x : Fin m → ℝ},
      (∀ i : Fin m, 0 < x i) → ψ (x ∘ σ) = ψ x := by
    intro σ x _
    have hprod_perm : (∏ i : Fin m, (x (σ i)) ^ ((n - (m : ℝ) - 1) / 2) *
        Real.exp (-(x (σ i)) / 2)) =
        ∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2) :=
      Equiv.prod_comp σ fun i ↦ (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)
    dsimp only [ψ, Function.comp_apply]
    rw [hφ_symm σ x, abs_vandermonde_comp_perm m σ x, hprod_perm]
  have hsym := integral_posOrthant_eq_factorial_mul_strictAnti m hψ_symm
  rw [← orderedPosDefChamber_def m] at hsym
  have hfact_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hsym]
  simp only [C]
  field_simp

/-- With the Vandermonde factor `∏_{i < j} |x_i - x_j|` included, the symmetrized Wishart
eigenvalue density integrates to `1` over `(0, ∞)^m` for every `m : ℕ` and `(m : ℝ) - 1 < n`. -/
theorem lintegral_wishartEigenvalueDensity_eq_one (m : ℕ) {n : ℝ} (hn : (m : ℝ) - 1 < n) :
    ENNReal.ofReal (symmetricEigenvalueNormConst m /
        ((Nat.factorial m : ℝ) *
          ((2 : ℝ) ^ ((m : ℝ) * (n / 2)) * TauCeti.multivariateGamma m (n / 2)))) *
      ∫⁻ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
        ENNReal.ofReal
          ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
            (∏ i : Fin m, (x i) ^ ((n - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)))
        ∂MeasureTheory.volume = 1 := by
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  have h := lintegral_nonsingularWishartMeasure_one_eigenvalues m hn
    (φ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const (fun _ _ ↦ rfl)
  simpa [lintegral_const, measure_univ] using h.symm

end Corollaries

end ProbabilityTheory
