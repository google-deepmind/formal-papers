/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.FrobeniusAPI

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rayleigh Quotients, Extreme Eigenvalues, Courant–Fischer, and Cauchy Interlacing

This module provides a unified, universe-polymorphic API over any `[RCLike 𝕜]` for the
variational eigenvalue theory of finite Hermitian matrices `hA : A.IsHermitian` (complementing
the Gram-matrix positivity and Hadamard determinant theory in
`Mathlib.Analysis.InnerProductSpace.GramMatrix` and
`TauCeti.Analysis.InnerProductSpace.Gram.Hadamard`):

1. **Rayleigh quotients and extreme eigenvalues**: `PaperLib.Matrix.IsHermitian.rayleighQuot`,
   `PaperLib.Matrix.IsHermitian.minEigenval`, and `PaperLib.Matrix.IsHermitian.maxEigenval`,
   sharp Rayleigh bounds `minEigenval hA * ‖x‖² ≤ Re ⟪x, A x⟫ ≤ maxEigenval hA * ‖x‖²` with
   unit-eigenvector attainment, variational infimum/supremum formulas, positive (semi)definiteness
   criteria, and the Hermitian operator-norm formula `‖A‖ = max |λ_min(A)| |λ_max(A)|`.
2. **Weyl monotonicity and Frobenius stability**: eigenvalue monotonicity in the Loewner order
   `A ≤ B` and Frobenius-norm Weyl perturbation against `Matrix.frobNormOf`.
3. **Courant–Fischer and Cauchy interlacing**: both the max–min and min–max Courant–Fischer
   theorems for `hA.eigenvalues₀`, and Cauchy's principal-submatrix interlacing theorem along
   arbitrary index embeddings `f : m ↪ n` (via `TauCeti.Analysis.Matrix.Eigenvalues.Interlacing`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.IsHermitian.rayleighQuot`: Rayleigh quotient `Re ⟪x, A x⟫ / ‖x‖²` of a
  Hermitian matrix `A` at `x : EuclideanSpace 𝕜 n`.
* `PaperLib.Matrix.IsHermitian.minEigenval`: smallest eigenvalue `λ_min(A)` of a Hermitian matrix
  on a nonempty finite index type.
* `PaperLib.Matrix.IsHermitian.maxEigenval`: largest eigenvalue `λ_max(A)` of a Hermitian matrix
  on a nonempty finite index type.

## Main results

* `PaperLib.Matrix.IsHermitian.minEigenval_mul_sq_norm_le_re_inner`,
  `PaperLib.Matrix.IsHermitian.re_inner_le_maxEigenval_mul_sq_norm`,
  `PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval`,
  `PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_maxEigenval`,
  `PaperLib.Matrix.IsHermitian.minEigenval_eq_iInf_rayleighQuot`,
  `PaperLib.Matrix.IsHermitian.maxEigenval_eq_iSup_rayleighQuot`: sharp Rayleigh bounds,
  unit-eigenvector attainment, and variational infimum/supremum formulas.
* `PaperLib.Matrix.IsHermitian.posSemidef_iff_minEigenval_nonneg`,
  `PaperLib.Matrix.IsHermitian.posDef_iff_minEigenval_pos`,
  `PaperLib.Matrix.IsHermitian.l2OpNorm_eq_max_abs_extremeEigenvals`: positive (semi)definiteness
  criteria and the Hermitian Euclidean operator-norm formula.
* `PaperLib.Matrix.IsHermitian.eigenvalues₀_mono_of_le`,
  `PaperLib.Matrix.IsHermitian.minEigenval_le_of_le`,
  `PaperLib.Matrix.IsHermitian.maxEigenval_le_of_le`,
  `PaperLib.Matrix.IsHermitian.abs_eigenvalues₀_sub_le_frobNormOf`: Weyl monotonicity in the Loewner
  order and Frobenius-norm spectral stability.
* `PaperLib.Matrix.IsHermitian.courant_fischer_maxMin`,
  `PaperLib.Matrix.IsHermitian.courant_fischer_minMax`: Courant–Fischer variational
  characterizations of all sorted eigenvalues.
* `PaperLib.Matrix.IsHermitian.submatrix_interlacing_eigenvalues₀`,
  `PaperLib.Matrix.IsHermitian.submatrix_minEigenval_maxEigenval_bounds`: Cauchy principal-submatrix
  interlacing and extreme-eigenvalue contraction.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, Theorems 4.2.2, 4.2.6, 4.3.1, and 4.3.28.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  ISBN 978-0-387-94846-1, Chapter III.
* William M. Kirby, Andrew Tranter, Peter J. Love, *Contextual Subspace Variational Quantum
  Eigensolver*, arXiv:2011.10027 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace PaperLib.Matrix

/-! ### Rayleigh quotient and extreme eigenvalues of Hermitian matrices -/

namespace IsHermitian

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : _root_.Matrix n n 𝕜}

/-- The Rayleigh quotient `R_A(x) = Re ⟪x, A x⟫ / ‖x‖²` of a Hermitian matrix `A` evaluated at
`x : EuclideanSpace 𝕜 n`. -/
def rayleighQuot (_hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) : ℝ :=
  RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 / ‖x‖ ^ 2

/-- Definitional unfolding of `PaperLib.Matrix.IsHermitian.rayleighQuot`. -/
theorem rayleighQuot_def (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    rayleighQuot hA x = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 / ‖x‖ ^ 2 := by
  rfl

/-- Equivalent form of `PaperLib.Matrix.IsHermitian.rayleighQuot` with `A x` in the first
inner-product argument. -/
theorem rayleighQuot_eq_re_inner_left (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    rayleighQuot hA x = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 / ‖x‖ ^ 2 := by
  rw [rayleighQuot_def, ← inner_conj_symm (A.toEuclideanLin x) x, RCLike.conj_re]

@[simp]
theorem rayleighQuot_zero (hA : A.IsHermitian) :
    rayleighQuot hA 0 = 0 := by
  simp [rayleighQuot_def]

/-- Scale invariance of the Rayleigh quotient for nonzero scalars. -/
theorem rayleighQuot_smul (hA : A.IsHermitian) {c : 𝕜} (hc : c ≠ 0) (x : EuclideanSpace 𝕜 n) :
    rayleighQuot hA (c • x) = rayleighQuot hA x := by
  rw [rayleighQuot_def, rayleighQuot_def, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.real_smul_eq_coe_mul,
    RCLike.smul_re, norm_smul, mul_pow]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  exact mul_div_mul_left _ _ hc2

/-- Negating the matrix negates the Rayleigh quotient. -/
theorem rayleighQuot_neg_matrix (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    rayleighQuot hA.neg x = -rayleighQuot hA x := by
  rw [rayleighQuot_def, rayleighQuot_def, map_neg, LinearMap.neg_apply, inner_neg_right, map_neg,
    neg_div]

/-- Additivity of the Rayleigh quotient in the Hermitian matrix argument. -/
theorem rayleighQuot_add (hA : A.IsHermitian) (hB : B.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    rayleighQuot (hA.add hB) x = rayleighQuot hA x + rayleighQuot hB x := by
  rw [rayleighQuot_def, rayleighQuot_def, rayleighQuot_def, map_add, LinearMap.add_apply,
    inner_add_right, map_add, add_div]

/-- On unit vectors, the Rayleigh quotient equals `Re ⟪x, A x⟫`. -/
theorem rayleighQuot_of_norm_eq_one (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n}
    (hx : ‖x‖ = 1) :
    rayleighQuot hA x = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [rayleighQuot_def, hx]
  simp

/-- The smallest eigenvalue `λ_min(A)` of a Hermitian matrix `A` on a nonempty finite index type. -/
def minEigenval [Nonempty n] (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `PaperLib.Matrix.IsHermitian.minEigenval`. -/
theorem minEigenval_def [Nonempty n] (hA : A.IsHermitian) :
    minEigenval hA =
      hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rfl

/-- The largest eigenvalue `λ_max(A)` of a Hermitian matrix `A` on a nonempty finite index type. -/
def maxEigenval [Nonempty n] (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional unfolding of `PaperLib.Matrix.IsHermitian.maxEigenval`. -/
theorem maxEigenval_def [Nonempty n] (hA : A.IsHermitian) :
    maxEigenval hA = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- Every sorted eigenvalue is at least `minEigenval`. -/
theorem minEigenval_le_eigenvalues₀ [Nonempty n] (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    minEigenval hA ≤ hA.eigenvalues₀ k := by
  rw [minEigenval_def]
  exact hA.eigenvalues₀_antitone (by
    change (k : ℕ) ≤ Fintype.card n - 1
    have := k.isLt
    omega)

/-- Every sorted eigenvalue is at most `maxEigenval`. -/
theorem eigenvalues₀_le_maxEigenval [Nonempty n] (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k ≤ maxEigenval hA := by
  rw [maxEigenval_def]
  exact hA.eigenvalues₀_antitone (Nat.zero_le _)

/-- Every eigenvalue `hA.eigenvalues i` is at least `minEigenval`. -/
theorem minEigenval_le_eigenvalues [Nonempty n] (hA : A.IsHermitian) (i : n) :
    minEigenval hA ≤ hA.eigenvalues i :=
  minEigenval_le_eigenvalues₀ hA _

/-- Every eigenvalue `hA.eigenvalues i` is at most `maxEigenval`. -/
theorem eigenvalues_le_maxEigenval [Nonempty n] (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ maxEigenval hA :=
  eigenvalues₀_le_maxEigenval hA _

/-- `minEigenval ≤ maxEigenval` on any nonempty finite index type. -/
theorem minEigenval_le_maxEigenval [Nonempty n] (hA : A.IsHermitian) :
    minEigenval hA ≤ maxEigenval hA :=
  minEigenval_le_eigenvalues₀ hA ⟨0, Fintype.card_pos⟩

/-- `minEigenval` equals the finite infimum of `hA.eigenvalues`. -/
theorem minEigenval_eq_inf' [Nonempty n] (hA : A.IsHermitian) :
    minEigenval hA = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun i _ ↦ minEigenval_le_eigenvalues hA i
  · let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hi₀ : hA.eigenvalues i₀ = minEigenval hA := by
      rw [minEigenval_def]
      exact hA.eigenvalues_apply_equivOfCardEq _
    rw [← hi₀]
    exact Finset.inf'_le _ (Finset.mem_univ i₀)

/-- `maxEigenval` equals the finite supremum of `hA.eigenvalues`. -/
theorem maxEigenval_eq_sup' [Nonempty n] (hA : A.IsHermitian) :
    maxEigenval hA = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  apply le_antisymm
  · let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩
    have hi₀ : hA.eigenvalues i₀ = maxEigenval hA := by
      rw [maxEigenval_def]
      exact hA.eigenvalues_apply_equivOfCardEq _
    rw [← hi₀]
    exact Finset.le_sup' _ (Finset.mem_univ i₀)
  · exact Finset.sup'_le _ _ fun i _ ↦ eigenvalues_le_maxEigenval hA i

/-- Parseval identity for the sorted eigenbasis representation of `A`. -/
private theorem sum_sq_norm_eigenvectorBasis_repr (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 n) :
    ∑ i : Fin (Fintype.card n),
      ‖((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).repr
        x i‖ ^ 2 = ‖x‖ ^ 2 := by
  let b := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  change ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2
  simp_rw [b.repr_apply_apply]
  exact b.sum_sq_norm_inner_right x

/-- Helper relating `Re ⟪x, A x⟫` to the sorted eigenbasis sum. -/
private theorem re_inner_eq_sum_eigenvalues₀_mul_sq (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
      ∑ i : Fin (Fintype.card n),
        hA.eigenvalues₀ i *
          ‖((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).repr
            x i‖ ^ 2 := by
  have hre : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
    rw [← inner_conj_symm (A.toEuclideanLin x) x, RCLike.conj_re]
  rw [hre]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).re_inner_apply_self_eq_sum_eigenvalues_mul_sq
    finrank_euclideanSpace x

/-- **Sharp Rayleigh lower bound**: `λ_min(A) ‖x‖² ≤ Re ⟪x, A x⟫` for all `x`. -/
theorem minEigenval_mul_sq_norm_le_re_inner [Nonempty n] (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 n) :
    minEigenval hA * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [re_inner_eq_sum_eigenvalues₀_mul_sq hA x, ← sum_sq_norm_eigenvectorBasis_repr hA x,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (minEigenval_le_eigenvalues₀ hA i) (sq_nonneg _)

/-- **Sharp Rayleigh upper bound**: `Re ⟪x, A x⟫ ≤ λ_max(A) ‖x‖²` for all `x`. -/
theorem re_inner_le_maxEigenval_mul_sq_norm [Nonempty n] (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ maxEigenval hA * ‖x‖ ^ 2 := by
  rw [re_inner_eq_sum_eigenvalues₀_mul_sq hA x, ← sum_sq_norm_eigenvectorBasis_repr hA x,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues₀_le_maxEigenval hA i) (sq_nonneg _)

/-- Every nonzero vector satisfies `λ_min(A) ≤ R_A(x)`. -/
theorem minEigenval_le_rayleighQuot [Nonempty n] (hA : A.IsHermitian)
    {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) :
    minEigenval hA ≤ rayleighQuot hA x := by
  rw [rayleighQuot_def, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)]
  exact minEigenval_mul_sq_norm_le_re_inner hA x

/-- Every nonzero vector satisfies `R_A(x) ≤ λ_max(A)`. -/
theorem rayleighQuot_le_maxEigenval [Nonempty n] (hA : A.IsHermitian)
    {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) :
    rayleighQuot hA x ≤ maxEigenval hA := by
  rw [rayleighQuot_def, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)]
  exact re_inner_le_maxEigenval_mul_sq_norm hA x

/-- Attainment of any sorted eigenvalue `hA.eigenvalues₀ idx` by a unit eigenvector. -/
private theorem exists_unit_eigenvector_eigenvalues₀ (hA : A.IsHermitian)
    (idx : Fin (Fintype.card n)) :
    ∃ v : EuclideanSpace 𝕜 n,
      ‖v‖ = 1 ∧
      A.toEuclideanLin v = (hA.eigenvalues₀ idx : 𝕜) • v ∧
      rayleighQuot hA v = hA.eigenvalues₀ idx := by
  let b := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  have hv1 : ‖b idx‖ = 1 := b.orthonormal.1 idx
  have hveig : A.toEuclideanLin (b idx) = (hA.eigenvalues₀ idx : 𝕜) • b idx :=
    (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace idx
  refine ⟨b idx, hv1, hveig, ?_⟩
  rw [rayleighQuot_of_norm_eq_one hA hv1, hveig, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hv1]
  simp

/-- **Min-eigenvalue attainment**: there exists a unit eigenvector `v` of `A` with eigenvalue
`minEigenval hA` attaining `rayleighQuot hA v = minEigenval hA`. -/
theorem exists_unit_eigenvector_minEigenval [Nonempty n] (hA : A.IsHermitian) :
    ∃ v : EuclideanSpace 𝕜 n,
      ‖v‖ = 1 ∧
      A.toEuclideanLin v = (minEigenval hA : 𝕜) • v ∧
      rayleighQuot hA v = minEigenval hA := by
  rw [minEigenval_def]
  exact exists_unit_eigenvector_eigenvalues₀ hA
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- **Max-eigenvalue attainment**: there exists a unit eigenvector `v` of `A` with eigenvalue
`maxEigenval hA` attaining `rayleighQuot hA v = maxEigenval hA`. -/
theorem exists_unit_eigenvector_maxEigenval [Nonempty n] (hA : A.IsHermitian) :
    ∃ v : EuclideanSpace 𝕜 n,
      ‖v‖ = 1 ∧
      A.toEuclideanLin v = (maxEigenval hA : 𝕜) • v ∧
      rayleighQuot hA v = maxEigenval hA := by
  rw [maxEigenval_def]
  exact exists_unit_eigenvector_eigenvalues₀ hA ⟨0, Fintype.card_pos⟩

/-- Variational formula: `λ_min(A) = ⨅ x ≠ 0, R_A(x)`. -/
theorem minEigenval_eq_iInf_rayleighQuot [Nonempty n] (hA : A.IsHermitian) :
    minEigenval hA = ⨅ x : {x : EuclideanSpace 𝕜 n // x ≠ 0}, rayleighQuot hA x := by
  obtain ⟨v, hv1, -, hvq⟩ := exists_unit_eigenvector_minEigenval hA
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv1
    exact zero_ne_one hv1
  have : Nonempty {x : EuclideanSpace 𝕜 n // x ≠ 0} := ⟨⟨v, hv0⟩⟩
  have hbdd : BddBelow (Set.range fun x : {x : EuclideanSpace 𝕜 n // x ≠ 0} ↦
      rayleighQuot hA x) :=
    ⟨minEigenval hA, by rintro _ ⟨x, rfl⟩; exact minEigenval_le_rayleighQuot hA x.property⟩
  refine le_antisymm (le_ciInf fun x ↦ minEigenval_le_rayleighQuot hA x.property) ?_
  calc
    ⨅ x : {x : EuclideanSpace 𝕜 n // x ≠ 0}, rayleighQuot hA x
        ≤ rayleighQuot hA v := ciInf_le hbdd ⟨v, hv0⟩
    _ = minEigenval hA := hvq

/-- Variational formula: `λ_max(A) = ⨆ x ≠ 0, R_A(x)`. -/
theorem maxEigenval_eq_iSup_rayleighQuot [Nonempty n] (hA : A.IsHermitian) :
    maxEigenval hA = ⨆ x : {x : EuclideanSpace 𝕜 n // x ≠ 0}, rayleighQuot hA x := by
  obtain ⟨v, hv1, -, hvq⟩ := exists_unit_eigenvector_maxEigenval hA
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv1
    exact zero_ne_one hv1
  have : Nonempty {x : EuclideanSpace 𝕜 n // x ≠ 0} := ⟨⟨v, hv0⟩⟩
  have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace 𝕜 n // x ≠ 0} ↦
      rayleighQuot hA x) :=
    ⟨maxEigenval hA, by rintro _ ⟨x, rfl⟩; exact rayleighQuot_le_maxEigenval hA x.property⟩
  refine le_antisymm ?_ (ciSup_le fun x ↦ rayleighQuot_le_maxEigenval hA x.property)
  calc
    maxEigenval hA = rayleighQuot hA v := hvq.symm
    _ ≤ ⨆ x : {x : EuclideanSpace 𝕜 n // x ≠ 0}, rayleighQuot hA x := le_ciSup hbdd ⟨v, hv0⟩

/-- Positive semidefiniteness of a Hermitian matrix is equivalent to `0 ≤ λ_min(A)`. -/
theorem posSemidef_iff_minEigenval_nonneg [Nonempty n] (hA : A.IsHermitian) :
    A.PosSemidef ↔ 0 ≤ minEigenval hA := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h
    rw [minEigenval_eq_inf' hA]
    exact Finset.le_inf' _ _ fun i _ ↦ h i
  · intro h i
    exact h.trans (minEigenval_le_eigenvalues hA i)

/-- Positive definiteness of a Hermitian matrix is equivalent to `0 < λ_min(A)`. -/
theorem posDef_iff_minEigenval_pos [Nonempty n] (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < minEigenval hA := by
  rw [hA.posDef_iff_eigenvalues_pos]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
    rw [minEigenval_eq_inf' hA, hi]
    exact h i
  · intro h i
    exact h.trans_le (minEigenval_le_eigenvalues hA i)

open scoped _root_.Matrix.Norms.L2Operator in
/-- For a Hermitian matrix on a nonempty finite index type, the Euclidean operator norm equals
`max |λ_min(A)| |λ_max(A)|`. -/
theorem l2OpNorm_eq_max_abs_extremeEigenvals [Nonempty n] (hA : A.IsHermitian) :
    ‖A‖ = max |minEigenval hA| |maxEigenval hA| := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hmin := minEigenval_le_eigenvalues hA i
    have hmax := eigenvalues_le_maxEigenval hA i
    constructor
    · linarith [neg_abs_le (minEigenval hA), le_max_left |minEigenval hA| |maxEigenval hA|]
    · linarith [le_abs_self (maxEigenval hA), le_max_right |minEigenval hA| |maxEigenval hA|]
  · refine max_le ?_ ?_
    · let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      have hi₀ : hA.eigenvalues i₀ = minEigenval hA := by
        rw [minEigenval_def]
        exact hA.eigenvalues_apply_equivOfCardEq _
      rw [← hi₀, ← Real.norm_eq_abs]
      exact norm_le_pi_norm hA.eigenvalues i₀
    · let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩
      have hi₀ : hA.eigenvalues i₀ = maxEigenval hA := by
        rw [maxEigenval_def]
        exact hA.eigenvalues_apply_equivOfCardEq _
      rw [← hi₀, ← Real.norm_eq_abs]
      exact norm_le_pi_norm hA.eigenvalues i₀

/-! ### Weyl monotonicity in Loewner order and Frobenius perturbation -/

/-- **Weyl monotonicity in the Loewner order**: if `A ≤ B` (i.e., `B - A` is positive semidefinite),
then every sorted eigenvalue satisfies `λ_k(A) ≤ λ_k(B)`. -/
theorem eigenvalues₀_mono_of_le (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  have hpsd : (B - A).PosSemidef := _root_.Matrix.le_iff.mp hAB
  refine (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalue_mono
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x ↦ ?_) k
  have hnonneg : 0 ≤ RCLike.re (star x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp)) :=
    hpsd.re_dotProduct_nonneg x.ofLp
  have hre (M : _root_.Matrix n n 𝕜) :
      RCLike.re ⟪M.toEuclideanLin x, x⟫_𝕜 = RCLike.re (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := by
    rw [← inner_conj_symm (M.toEuclideanLin x) x, RCLike.conj_re]
    simp only [toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hre A, hre B]
  rw [sub_mulVec, dotProduct_sub, map_sub] at hnonneg
  linarith

/-- Loewner monotonicity for the smallest eigenvalue. -/
theorem minEigenval_le_of_le [Nonempty n] (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) :
    minEigenval hA ≤ minEigenval hB :=
  eigenvalues₀_mono_of_le hA hB hAB _

/-- Loewner monotonicity for the largest eigenvalue. -/
theorem maxEigenval_le_of_le [Nonempty n] (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) :
    maxEigenval hA ≤ maxEigenval hB :=
  eigenvalues₀_mono_of_le hA hB hAB _

/-- **Frobenius-norm Weyl perturbation bound**: `|λ_k(A) - λ_k(B)| ≤ ‖A - B‖_F` for all sorted
eigenvalues of Hermitian matrices `A, B`. -/
theorem abs_eigenvalues₀_sub_le_frobNormOf (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card n)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ _root_.Matrix.frobNormOf (A - B) := by
  open scoped _root_.Matrix.Norms.L2Operator in
  exact (hA.abs_eigenvalues₀_sub_le_norm hB k).trans (_root_.Matrix.l2OpNorm_le_frobNormOf (A - B))

/-! ### Courant–Fischer max–min and min–max theorems -/

/-- **Courant–Fischer max–min theorem**: the `k`-th largest eigenvalue of a Hermitian matrix `A`
equals the supremum over `(k + 1)`-dimensional subspaces of the infimum of the Rayleigh quotient
on unit vectors. -/
theorem courant_fischer_maxMin (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k =
      ⨆ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 n) // Module.finrank 𝕜 V = (k : ℕ) + 1},
        ⨅ x : {x : EuclideanSpace 𝕜 n // x ∈ (V : Submodule 𝕜 _) ∧ ‖x‖ = 1},
          rayleighQuot hA x := by
  have hcf := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_iSup_iInf_re_inner
    finrank_euclideanSpace k
  refine hcf.trans ?_
  refine iSup_congr fun V ↦ iInf_congr fun x ↦ ?_
  rw [rayleighQuot_eq_re_inner_left hA, x.property.right]
  simp

/-- Helper relating the sorted eigenvalues of `-A` to the reversed negated sorted eigenvalues of
`A`. -/
private theorem eigenvalues₀_neg (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    hA.neg.eigenvalues₀ j = -hA.eigenvalues₀ j.rev := by
  let b := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  let w : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
    b.reindex Fin.revPerm
  let μ : Fin (Fintype.card n) → ℝ := fun i ↦ -hA.eigenvalues₀ i.rev
  have hμ : Antitone μ := by
    intro i₁ i₂ hle
    dsimp [μ]
    exact neg_le_neg (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hle))
  have hw : ∀ i, (-A).toEuclideanLin (w.toBasis i) = (μ i : 𝕜) • w.toBasis i := by
    intro i
    have hwi : w.toBasis i = b i.rev := by simp [w]
    rw [hwi, map_neg, LinearMap.neg_apply,
      (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace i.rev]
    change -((hA.eigenvalues₀ i.rev : 𝕜) • b i.rev) = _
    simp [μ]
  have heq := (isSymmetric_toEuclideanLin_iff.mpr hA.neg).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace w.toBasis hμ hw
  exact congrFun heq j

open scoped Pointwise in
/-- Unconditional negation identity for `iInf` on `ℝ` via `Real.sInf_neg`. -/
private theorem iInf_neg_eq_neg_iSup {α : Type*} (f : α → ℝ) :
    (⨅ a, -f a) = -(⨆ a, f a) := by
  have hr : Set.range (fun a ↦ -f a) = -(Set.range f) := by
    ext y
    simp [neg_eq_iff_eq_neg]
  change sInf (Set.range fun a ↦ -f a) = -sSup (Set.range f)
  rw [hr, Real.sInf_neg]

open scoped Pointwise in
/-- Unconditional negation identity for `iSup` on `ℝ` via `Real.sSup_neg`. -/
private theorem iSup_neg_eq_neg_iInf {α : Type*} (f : α → ℝ) :
    (⨆ a, -f a) = -(⨅ a, f a) := by
  have hr : Set.range (fun a ↦ -f a) = -(Set.range f) := by
    ext y
    simp [neg_eq_iff_eq_neg]
  change sSup (Set.range fun a ↦ -f a) = -sInf (Set.range f)
  rw [hr, Real.sSup_neg]

/-- **Courant–Fischer min–max theorem**: the `k`-th largest eigenvalue of a Hermitian matrix `A`
equals the infimum over `(card n - k)`-dimensional subspaces of the supremum of the Rayleigh
quotient on unit vectors. -/
theorem courant_fischer_minMax (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k =
      ⨅ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 n) //
          Module.finrank 𝕜 V = Fintype.card n - (k : ℕ)},
        ⨆ x : {x : EuclideanSpace 𝕜 n // x ∈ (V : Submodule 𝕜 _) ∧ ‖x‖ = 1},
          rayleighQuot hA x := by
  -- Step 1: Apply max–min to `-A` at the reversed index `k.rev`.
  have hdimEq : (k.rev : ℕ) + 1 = Fintype.card n - (k : ℕ) := by
    have := k.isLt
    simp only [Fin.val_rev]
    omega
  have hneg := courant_fischer_maxMin hA.neg k.rev
  rw [eigenvalues₀_neg hA k.rev, Fin.rev_rev] at hneg
  -- Step 2: Reindex the outer subspace supremum using `(k.rev : ℕ) + 1 = |n| - k`.
  let eSub :
      {V : Submodule 𝕜 (EuclideanSpace 𝕜 n) // Module.finrank 𝕜 V = (k.rev : ℕ) + 1} ≃
      {V : Submodule 𝕜 (EuclideanSpace 𝕜 n) //
        Module.finrank 𝕜 V = Fintype.card n - (k : ℕ)} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [hdimEq]
  have hreindex :
      (⨆ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 n) // Module.finrank 𝕜 V = (k.rev : ℕ) + 1},
        ⨅ x : {x : EuclideanSpace 𝕜 n // x ∈ (V : Submodule 𝕜 _) ∧ ‖x‖ = 1},
          rayleighQuot hA.neg x) =
      ⨆ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 n) //
          Module.finrank 𝕜 V = Fintype.card n - (k : ℕ)},
        ⨅ x : {x : EuclideanSpace 𝕜 n // x ∈ (V : Submodule 𝕜 _) ∧ ‖x‖ = 1},
          -rayleighQuot hA x := by
    rw [← Equiv.iSup_comp (g := fun V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 n) //
        Module.finrank 𝕜 V = Fintype.card n - (k : ℕ)} ↦
      ⨅ x : {x : EuclideanSpace 𝕜 n // x ∈ (V : Submodule 𝕜 _) ∧ ‖x‖ = 1},
        -rayleighQuot hA x) eSub]
    exact iSup_congr fun V ↦ iInf_congr fun x ↦ rayleighQuot_neg_matrix hA x
  -- Step 3: Pull negation out of the inner `⨅` and outer `⨆`.
  simp_rw [hreindex, iInf_neg_eq_neg_iSup, iSup_neg_eq_neg_iInf] at hneg
  linarith

/-! ### Cauchy principal-submatrix interlacing -/

/-- **Cauchy principal-submatrix interlacing theorem**: for any Hermitian matrix `A` and any
injective index map `f : m ↪ n`, the decreasingly sorted eigenvalues of the principal submatrix
`A.submatrix f f` interlace those of `A`:
`λ_{k + (|n| - |m|)}(A) ≤ λ_k(A_{f, f}) ≤ λ_k(A)`. -/
theorem submatrix_interlacing_eigenvalues₀ [Fintype m] [DecidableEq m]
    (hA : A.IsHermitian) (f : m ↪ n) (k : Fin (Fintype.card m)) :
    hA.eigenvalues₀
        ⟨(k : ℕ) + (Fintype.card n - Fintype.card m),
          by have := Fintype.card_le_of_injective f f.injective; omega⟩ ≤
      (hA.submatrix f).eigenvalues₀ k ∧
    (hA.submatrix f).eigenvalues₀ k ≤
      hA.eigenvalues₀
        ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Fintype.card_le_of_injective f f.injective)⟩ :=
  ⟨hA.eigenvalues₀_le_eigenvalues₀_submatrix f k, hA.eigenvalues₀_submatrix_le f k⟩

/-- Extreme-eigenvalue contraction under taking any nonempty principal submatrix:
`λ_min(A) ≤ λ_min(A_{f, f})` and `λ_max(A_{f, f}) ≤ λ_max(A)`. -/
theorem submatrix_minEigenval_maxEigenval_bounds [Fintype m] [DecidableEq m] [Nonempty m]
    [Nonempty n] (hA : A.IsHermitian) (f : m ↪ n) :
    minEigenval hA ≤ minEigenval (hA.submatrix f) ∧
      maxEigenval (hA.submatrix f) ≤ maxEigenval hA := by
  have h0 := submatrix_interlacing_eigenvalues₀ hA f ⟨0, Fintype.card_pos⟩
  have hlast := submatrix_interlacing_eigenvalues₀ hA f
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  exact ⟨(minEigenval_le_eigenvalues₀ hA _).trans hlast.1,
    h0.2.trans (eigenvalues₀_le_maxEigenval hA _)⟩

end IsHermitian

/-! ### Non-degenerate strictness and sharpness examples -/

section Examples

private lemma norm_sq_eq_one_fin_two {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

-- Example 1: strict Hadamard determinant inequality `0 < det(G(v)) < ∏ i, ‖v i‖²` for
-- `v 0 = (1, 0)`, `v 1 = (1, 1)` in `ℝ²` (using Mathlib's `Matrix.gram` and TauCeti's
-- `Matrix.re_det_gram_le_prod_norm_sq`).
example :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ v ∧
      0 < (_root_.Matrix.gram ℝ v).det ∧
      (_root_.Matrix.gram ℝ v).det < ∏ i : Fin 2, ‖v i‖ ^ 2 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  have hG : _root_.Matrix.gram ℝ v = _root_.Matrix.of ![![(1 : ℝ), 1], ![1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [_root_.Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_two]
       simp only [v, _root_.Matrix.of_apply, RCLike.inner_apply, conj_trivial]
       norm_num)
  have hdet : (_root_.Matrix.gram ℝ v).det = 1 := by
    rw [hG, det_fin_two]
    norm_num
  have hli : LinearIndependent ℝ v :=
    (_root_.Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mp (by linarith)
  have hle : (_root_.Matrix.gram ℝ v).det ≤ ∏ i : Fin 2, ‖v i‖ ^ 2 := by
    simpa using _root_.Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) v
  have hprod : (∏ i : Fin 2, ‖v i‖ ^ 2) = 2 := by
    rw [Fin.prod_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [v, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, WithLp.ofLp_toLp,
      Real.norm_eq_abs, sq_abs]
    norm_num
  refine ⟨v, hli, by linarith, by linarith [hle]⟩

-- Example 2: a positive semidefinite but non-positive-definite Gram matrix for linearly dependent
-- nonzero vectors `w 0 = (1, 0)`, `w 1 = (2, 0)` in `ℝ²`.
example :
    ∃ w : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i, w i ≠ 0) ∧
      (_root_.Matrix.gram ℝ w).PosSemidef ∧
      ¬ (_root_.Matrix.gram ℝ w).PosDef := by
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]]
  have hG : _root_.Matrix.gram ℝ w = _root_.Matrix.of ![![(1 : ℝ), 2], ![2, 4]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [_root_.Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_two]
       simp only [w, _root_.Matrix.of_apply, RCLike.inner_apply, conj_trivial]
       norm_num)
  have hdet : (_root_.Matrix.gram ℝ w).det = 0 := by
    rw [hG, det_fin_two]
    norm_num
  have hne : ∀ i : Fin 2, w i ≠ 0 := by
    intro i hi
    fin_cases i
    · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hi
      norm_num [w] at h0
    · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hi
      norm_num [w] at h0
  have hnot : ¬ (_root_.Matrix.gram ℝ w).PosDef := by
    intro hpd
    exact (_root_.Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ) |>.mpr
      (_root_.Matrix.posDef_gram_iff_linearIndependent.mp hpd)) hdet
  exact ⟨w, hne, _root_.Matrix.posSemidef_gram ℝ w, hnot⟩

-- Example 3: irreducible `3 × 3` symmetric tridiagonal matrix with eigenvalues `4 > 3 > 1`
-- exhibiting strict Rayleigh bounds and strict Cauchy principal-submatrix interlacing.
example :
    ∃ (A : _root_.Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin 3)),
      x ≠ 0 ∧
      IsHermitian.minEigenval hA = 1 ∧
      IsHermitian.maxEigenval hA = 4 ∧
      IsHermitian.minEigenval hA < IsHermitian.rayleighQuot hA x ∧
      IsHermitian.rayleighQuot hA x < IsHermitian.maxEigenval hA ∧
      IsHermitian.minEigenval hA < IsHermitian.minEigenval (hA.submatrix Fin.castSuccEmb) ∧
      IsHermitian.maxEigenval (hA.submatrix Fin.castSuccEmb) < IsHermitian.maxEigenval hA := by
  let A : _root_.Matrix (Fin 3) (Fin 3) ℝ :=
    _root_.Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hquadA (u : EuclideanSpace ℝ (Fin 3)) :
      RCLike.re ⟪u, A.toEuclideanLin u⟫_ℝ =
        3 * u 0 ^ 2 + 2 * u 0 * u 1 + 2 * u 1 ^ 2 + 2 * u 1 * u 2 + 3 * u 2 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three, A, of_apply,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  have hnormA (u : EuclideanSpace ℝ (Fin 3)) :
      ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hA_ge_one (u : EuclideanSpace ℝ (Fin 3)) :
      1 * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_ℝ := by
    rw [hquadA u, hnormA u]
    nlinarith [sq_nonneg (2 * u 0 + u 1), sq_nonneg (u 1 + 2 * u 2)]
  have hA_le_four (u : EuclideanSpace ℝ (Fin 3)) :
      RCLike.re ⟪u, A.toEuclideanLin u⟫_ℝ ≤ 4 * ‖u‖ ^ 2 := by
    rw [hquadA u, hnormA u]
    nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2)]
  let vMin : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -2, 1]
  have hvMin_ne : vMin ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h
    norm_num [vMin] at h0
  have hvMin_q : IsHermitian.rayleighQuot hA vMin = 1 := by
    rw [IsHermitian.rayleighQuot_def, hquadA vMin, hnormA vMin]
    norm_num [vMin]
  let vMax : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hvMax_ne : vMax ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h
    norm_num [vMax] at h0
  have hvMax_q : IsHermitian.rayleighQuot hA vMax = 4 := by
    rw [IsHermitian.rayleighQuot_def, hquadA vMax, hnormA vMax]
    norm_num [vMax]
  have hmin_eq : IsHermitian.minEigenval hA = 1 := by
    apply le_antisymm
    · exact (IsHermitian.minEigenval_le_rayleighQuot hA hvMin_ne).trans_eq hvMin_q
    · obtain ⟨u, hu1, -, huq⟩ := IsHermitian.exists_unit_eigenvector_minEigenval hA
      rw [← huq, IsHermitian.rayleighQuot_of_norm_eq_one hA hu1]
      simpa [hu1] using hA_ge_one u
  have hmax_eq : IsHermitian.maxEigenval hA = 4 := by
    apply le_antisymm
    · obtain ⟨u, hu1, -, huq⟩ := IsHermitian.exists_unit_eigenvector_maxEigenval hA
      rw [← huq, IsHermitian.rayleighQuot_of_norm_eq_one hA hu1]
      simpa [hu1] using hA_le_four u
    · exact hvMax_q.symm.trans_le (IsHermitian.rayleighQuot_le_maxEigenval hA hvMax_ne)
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx_ne : x ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h
    norm_num [x] at h0
  have hx_q : IsHermitian.rayleighQuot hA x = 3 := by
    rw [IsHermitian.rayleighQuot_def, hquadA x, hnormA x]
    norm_num [x]
  have hquadB (u : EuclideanSpace ℝ (Fin 2)) :
      RCLike.re ⟪u, (A.submatrix Fin.castSuccEmb Fin.castSuccEmb).toEuclideanLin u⟫_ℝ =
        3 * u 0 ^ 2 + 2 * u 0 * u 1 + 2 * u 1 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
      submatrix_apply, Fin.castSuccEmb_apply, Fin.castSucc_zero, Fin.castSucc_one, A, of_apply,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  have hsub_min : 1 < IsHermitian.minEigenval (hA.submatrix Fin.castSuccEmb) := by
    obtain ⟨u, hu1, -, huq⟩ :=
      IsHermitian.exists_unit_eigenvector_minEigenval (hA.submatrix Fin.castSuccEmb)
    rw [← huq, IsHermitian.rayleighQuot_of_norm_eq_one (hA.submatrix Fin.castSuccEmb) hu1,
      hquadB u]
    have hnorm1 := norm_sq_eq_one_fin_two hu1
    nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0)]
  have hsub_max : IsHermitian.maxEigenval (hA.submatrix Fin.castSuccEmb) < 4 := by
    obtain ⟨u, hu1, -, huq⟩ :=
      IsHermitian.exists_unit_eigenvector_maxEigenval (hA.submatrix Fin.castSuccEmb)
    rw [← huq, IsHermitian.rayleighQuot_of_norm_eq_one (hA.submatrix Fin.castSuccEmb) hu1,
      hquadB u]
    have hnorm1 := norm_sq_eq_one_fin_two hu1
    nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1)]
  exact ⟨A, hA, x, hx_ne, hmin_eq, hmax_eq, by linarith, by linarith, by linarith, by linarith⟩

end Examples

end PaperLib.Matrix

end
